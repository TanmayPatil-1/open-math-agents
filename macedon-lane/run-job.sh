#!/usr/bin/env bash
# Macedon GH Actions compile lane — job adapter v4 (FC-LANE EXTENSION).
#
# v4 changes vs v3: per-job environment routing via macedon-lane/jobs/<id>/
# env.txt (single line: "mathlib" or "fc"; a MISSING env.txt defaults to
# "mathlib" so the already-placed v3 job keeps working unchanged).
#   - mathlib path: exactly the v3 behavior (pinned lean-env skeleton,
#     Mathlib v4.36.0, Lean 4.36.0).
#   - fc path: FormalConjectures environment — the FC tree at pin
#     9097e2f90e66d2f6244209cb1c07f7120d17ec53 (Lean v4.33.1, Mathlib
#     v4.33.1), mirrored to $HOME/workspace/lefttosolve/event-nov28/
#     lean-proj/formal-conjectures exactly as the VM compile-queue
#     wrappers expect. The tree is obtained at run time (pristine clone
#     restored from the workflow's actions/cache step when present, else
#     fetched from https://github.com/google-deepmind/formal-conjectures
#     — the origin recorded in the vendored clone's git config), the
#     fc-proj project files are overlaid, the FC Mathlib cache is fetched,
#     the payload's import closure is built with `lake build` (this is
#     what cures the dep-build-held rows: their oleans were absent on the
#     VM; here the imports are built before compiling), then the payload
#     is compiled from the tree root and axiom-audited, mirroring the
#     queue wrappers' pattern.
# v4 also generalizes audit.txt to MULTIPLE declaration lines (one
# `#print axioms` per line; the v3 single-line files are the 1-line case).
#
# Security posture (unchanged from Packet 6C / v2 / v3): the job argument
# is validated BEFORE any filesystem use (strict identifier pattern +
# allowlist file exact match + canonical-directory check); dispatch
# inputs reach this script only as a quoted argv entry; install /
# cache-fetch / pin-verification failures fail closed with distinct exit
# codes (95 infra, 96 validation, 97 job shape, 94 FC closure build —
# deliberately distinct from a compile verdict so a closure failure or
# timeout is never misread as a draft FAIL).
#
# Verdict lines (exact format, also documented in macedon-lane/README.md):
#   <PREFIX> COMPILE EXIT: <n>
#   <PREFIX> AUDIT EXIT: <n>          (or "... AUDIT EXIT: SKIPPED" for
#                                      jobs whose source wrapper has no
#                                      axiom audit)
#   <PREFIX> CLOSURE BUILD EXIT: <n>  (fc path only, printed BEFORE the
#                                      compile lines)
# where <PREFIX> is the job ID uppercased with dashes replaced by spaces.
# Verdicts are judged from the FULL LOG by log content, never from the
# exit column alone. The full log is written to the FIXED path
# $REPO_ROOT/macedon-lane-log.txt and uploaded as a workflow artifact.
set -euo pipefail

JOB="${1:?usage: run-job.sh <job-name>}"

# --- Job-ID validation (before touching the filesystem) -------------------
if [[ ! "$JOB" =~ ^[a-z0-9][a-z0-9-]*$ ]]; then
  echo "LANE ERROR: job id '$JOB' fails the strict identifier pattern" >&2
  exit 96
fi

LANE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
REPO_ROOT="$(cd "$LANE_DIR/.." && pwd -P)"

# --- Allowlist file (exact line match; fail closed) -----------------------
ALLOWLIST="$LANE_DIR/jobs-allowlist.txt"
if [ ! -f "$ALLOWLIST" ]; then
  echo "LANE ERROR: allowlist file missing ($ALLOWLIST)" >&2
  exit 96
fi
if ! grep -Fxq -- "$JOB" "$ALLOWLIST"; then
  echo "LANE ERROR: job id '$JOB' is not in the lane allowlist" >&2
  exit 96
fi

JOBS_ROOT="$(cd "$LANE_DIR/jobs" && pwd -P)"
JOB_DIR="$(cd "$LANE_DIR/jobs/$JOB" 2>/dev/null && pwd -P)" || {
  echo "LANE ERROR: unknown job '$JOB' (no directory $LANE_DIR/jobs/$JOB)" >&2
  exit 97
}
if [ "$JOB_DIR" != "$JOBS_ROOT/$JOB" ]; then
  echo "LANE ERROR: job dir '$JOB_DIR' does not canonicalize to '$JOBS_ROOT/$JOB'" >&2
  exit 97
fi

# --- Job payload shape (fail closed) --------------------------------------
PAYLOAD_DIR="$JOB_DIR/payload"
if [ ! -d "$PAYLOAD_DIR" ]; then
  echo "LANE ERROR: job '$JOB' has no payload directory" >&2
  exit 97
fi
shopt -s nullglob
LEAN_FILES=("$PAYLOAD_DIR"/*.lean)
shopt -u nullglob
if [ "${#LEAN_FILES[@]}" -ne 1 ]; then
  echo "LANE ERROR: job '$JOB' payload must contain exactly one .lean file (found ${#LEAN_FILES[@]})" >&2
  exit 97
fi
SRC_FILE="${LEAN_FILES[0]}"

# --- Audit declarations (audit.txt: one decl per line; may be absent) -----
DECLS=()
if [ -f "$JOB_DIR/audit.txt" ]; then
  while IFS= read -r line || [ -n "$line" ]; do
    d="$(printf '%s' "$line" | tr -d '[:space:]')"
    [ -z "$d" ] && continue
    # Denylist validation: the name is only ever emitted into a generated
    # .lean file via printf '%s'; reject whitespace (already stripped) and
    # every shell/Lean metacharacter that could break out of that use.
    if [[ "$d" =~ [\'\"\`\$\\\;\&\|\>\<\(\)\{\}\/\*\#] ]]; then
      echo "LANE ERROR: audit declaration '$d' fails validation" >&2
      exit 97
    fi
    DECLS+=("$d")
  done < "$JOB_DIR/audit.txt"
  if [ "${#DECLS[@]}" -eq 0 ]; then
    echo "LANE ERROR: job '$JOB' audit.txt present but contains no valid declaration" >&2
    exit 97
  fi
fi

# --- Environment routing (env.txt; missing = mathlib, v3 compat) ----------
ENV_KIND="mathlib"
if [ -f "$JOB_DIR/env.txt" ]; then
  ENV_KIND="$(tr -d '[:space:]' < "$JOB_DIR/env.txt")"
fi
if [ "$ENV_KIND" != "mathlib" ] && [ "$ENV_KIND" != "fc" ]; then
  echo "LANE ERROR: job '$JOB' env.txt must be 'mathlib' or 'fc' (got '$ENV_KIND')" >&2
  exit 97
fi

PREFIX="$(printf '%s' "$JOB" | tr 'a-z-' 'A-Z ')"
LOG="$REPO_ROOT/macedon-lane-log.txt"
MIRROR="$HOME/workspace/lefttosolve"
mkdir -p "$MIRROR"

elan_setup() {
  # $1 = ELAN_HOME to install/use. Fail closed on any install failure.
  local home="$1"
  export ELAN_HOME="$home"
  if [ ! -x "$ELAN_HOME/bin/lean" ]; then
    curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
    sh /tmp/elan-init.sh -y --default-toolchain none
  fi
  if [ ! -x "$ELAN_HOME/bin/elan" ] || [ ! -x "$ELAN_HOME/bin/lean" ]; then
    echo "LANE ERROR: elan installation failed (binaries missing under $ELAN_HOME/bin)" >&2
    exit 95
  fi
  export PATH="$ELAN_HOME/bin:$PATH"
}

# ==========================================================================
# mathlib path — v3 behavior, verbatim in substance.
# ==========================================================================
run_mathlib() {
  mkdir -p "$MIRROR/lean-env/proj"
  cp -r "$LANE_DIR/proj/." "$MIRROR/lean-env/proj/"
  elan_setup "$MIRROR/lean-env/elan"
  TOOLCHAIN="$(cat "$MIRROR/lean-env/proj/lean-toolchain")"
  echo "LANE: installing toolchain $TOOLCHAIN"
  elan toolchain install "$TOOLCHAIN"
  cd "$MIRROR/lean-env/proj"
  echo "LANE: fetching Mathlib cache (lake exe cache get)"
  if ! lake exe cache get; then
    echo "LANE ERROR: Mathlib cache fetch failed" >&2
    exit 95
  fi
  if [ ! -d "$MIRROR/lean-env/proj/.lake/packages/mathlib" ]; then
    echo "LANE ERROR: Mathlib package missing after cache fetch" >&2
    exit 95
  fi
  set +e
  {
    echo "LANE: job $JOB (env mathlib)"
    echo "LANE: source file $SRC_FILE"
    md5sum "$SRC_FILE"
    sha256sum "$SRC_FILE"
    cd "$MIRROR/lean-env/proj" || exit 99
    lake env lean "$SRC_FILE"
    rc=$?
    echo "$PREFIX COMPILE EXIT: $rc"
    if [ $rc -ne 0 ]; then exit $rc; fi
    if [ "${#DECLS[@]}" -eq 0 ]; then
      echo "$PREFIX AUDIT EXIT: SKIPPED"
      exit 0
    fi
    TMP="$(mktemp -d)" || exit 98
    base="$(basename "$SRC_FILE" .lean)"
    cp "$SRC_FILE" "$TMP/${base}_audit.lean" || exit 98
    for d in "${DECLS[@]}"; do
      printf '\n#print axioms %s\n' "$d" >> "$TMP/${base}_audit.lean"
    done
    lake env lean "$TMP/${base}_audit.lean"
    rc=$?
    echo "$PREFIX AUDIT EXIT: $rc"
    rm -rf "$TMP"
    exit $rc
  } 2>&1 | tee "$LOG"
  rc=${PIPESTATUS[0]}
  set -e
  echo "LANE: job exit code $rc (verdict is judged from the log content above, not this code alone)" | tee -a "$LOG"
  exit $rc
}

# ==========================================================================
# fc path — FormalConjectures pin 9097e2f, Lean v4.33.1.
# ==========================================================================
FC_PIN="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
FC_REPO_URL="https://github.com/google-deepmind/formal-conjectures"

run_fc() {
  local t0 t1
  FC_PROJ="$LANE_DIR/fc-proj"
  if [ ! -f "$FC_PROJ/lakefile.toml" ] || [ ! -f "$FC_PROJ/lean-toolchain" ] || [ ! -f "$FC_PROJ/lake-manifest.json" ]; then
    echo "LANE ERROR: fc-proj project files missing under $FC_PROJ" >&2
    exit 97
  fi
  FC_WORK="$MIRROR/event-nov28/lean-proj/formal-conjectures"
  FC_CACHE="$HOME/.cache/macedon/fc-tree-$FC_PIN"
  mkdir -p "$MIRROR/event-nov28/lean-proj" "$FC_WORK" "$(dirname "$FC_CACHE")"

  # (a) Obtain the pristine FC tree at the pin. The workflow restores
  #     $FC_CACHE via actions/cache when available; otherwise fetch the
  #     pinned commit directly (GitHub serves arbitrary SHAs), with a
  #     full clone as fallback. Pin is VERIFIED either way; mismatch
  #     fails closed.
  t0=$SECONDS
  if [ ! -d "$FC_CACHE/.git" ]; then
    echo "LANE FC: no cached tree; fetching pin $FC_PIN from $FC_REPO_URL"
    rm -rf "$FC_CACHE"
    mkdir -p "$FC_CACHE"
    git -C "$FC_CACHE" init -q
    git -C "$FC_CACHE" remote add origin "$FC_REPO_URL"
    if ! git -C "$FC_CACHE" fetch -q --depth 1 origin "$FC_PIN"; then
      echo "LANE FC: depth-1 SHA fetch failed; falling back to full clone"
      rm -rf "$FC_CACHE"
      git clone -q "$FC_REPO_URL" "$FC_CACHE"
    fi
    git -C "$FC_CACHE" checkout -q --detach "$FC_PIN" 2>/dev/null || git -C "$FC_CACHE" checkout -q "$FC_PIN"
  else
    echo "LANE FC: using cached tree at $FC_CACHE"
  fi
  HEAD_NOW="$(git -C "$FC_CACHE" rev-parse HEAD)"
  if [ "$HEAD_NOW" != "$FC_PIN" ]; then
    echo "LANE ERROR: FC tree HEAD $HEAD_NOW does not match pin $FC_PIN" >&2
    exit 95
  fi
  echo "LANE FC: pin verified $HEAD_NOW (obtain took $((SECONDS-t0))s)"

  # Materialize the work tree AROUND any workflow-restored .lake/build
  # (the tar excludes .lake and .git, so restored build artifacts and
  # their oleans survive untouched).
  t0=$SECONDS
  ( cd "$FC_CACHE" && tar --exclude=./.lake --exclude=./.git -cf - . ) | ( cd "$FC_WORK" && tar -xf - )
  echo "LANE FC: work tree materialized at $FC_WORK (took $((SECONDS-t0))s)"

  # (b) Overlay the fc-proj project files (the fleet's working copies:
  #     lakefile.toml additionally declares the OMAReductions /
  #     OMAStatements libs, exactly as in the vendored VM tree).
  cp "$FC_PROJ/lakefile.toml" "$FC_PROJ/lean-toolchain" "$FC_PROJ/lake-manifest.json" "$FC_WORK/"

  # Per-job fleet-local dependency sources (jobs/<id>/deps/<tree-relative
  # path>), e.g. OMAReductions modules a fresh clone does not carry.
  if [ -d "$JOB_DIR/deps" ]; then
    ( cd "$JOB_DIR/deps" && tar -cf - . ) | ( cd "$FC_WORK" && tar -xf - )
    echo "LANE FC: job dependency sources overlaid from $JOB_DIR/deps"
  fi

  # Toolchain: FC elan home, mirroring the VM layout.
  elan_setup "$MIRROR/event-nov28/lean-proj/elan"
  TOOLCHAIN="$(cat "$FC_WORK/lean-toolchain")"
  echo "LANE FC: installing toolchain $TOOLCHAIN"
  elan toolchain install "$TOOLCHAIN"

  cd "$FC_WORK"

  # (c) Mathlib cache for the FC pin (Mathlib v4.33.1). Fail closed.
  t0=$SECONDS
  echo "LANE FC: fetching Mathlib cache (lake exe cache get)"
  if ! lake exe cache get; then
    echo "LANE ERROR: FC Mathlib cache fetch failed" >&2
    exit 95
  fi
  if [ ! -d "$FC_WORK/.lake/packages/mathlib" ]; then
    echo "LANE ERROR: FC Mathlib package missing after cache fetch" >&2
    exit 95
  fi
  echo "LANE FC: cache get took $((SECONDS-t0))s"

  # (d) Closure build: every non-Mathlib module the payload imports.
  #     Lake resolves transitive in-tree dependencies itself. A failure
  #     here exits 94 (infra/closure), BEFORE any compile verdict line.
  mapfile -t MODS < <( grep -E '^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+' "$SRC_FILE" \
    | sed -E 's/^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+//' \
    | awk '{print $1}' \
    | grep -E '^(FormalConjectures|FormalConjecturesUtil|FormalConjecturesForMathlib|OMAStatements|OMAReductions)(\.|$)' \
    | sort -u )
  set +e
  {
    echo "LANE: job $JOB (env fc)"
    echo "LANE: source file $SRC_FILE"
    md5sum "$SRC_FILE"
    sha256sum "$SRC_FILE"
    cd "$FC_WORK" || exit 99
    if [ "${#MODS[@]}" -gt 0 ]; then
      echo "LANE FC: closure build modules: ${MODS[*]}"
      t1=$SECONDS
      lake build "${MODS[@]}"
      rc=$?
      echo "LANE FC: closure build took $((SECONDS-t1))s"
      echo "$PREFIX CLOSURE BUILD EXIT: $rc"
      if [ $rc -ne 0 ]; then exit 94; fi
    else
      echo "$PREFIX CLOSURE BUILD EXIT: 0 (no non-Mathlib imports)"
    fi

    # (e) Compile the payload from the tree root under a scratch name
    #     (the queue wrappers' pattern; scratch names are arbitrary —
    #     VM precedent: Ns01H3Draft.lean, Erdos939Euler.lean, ...).
    SCRATCH="MacedonLane$(printf '%s' "$JOB" | awk -F- '{for(i=1;i<=NF;i++){printf "%s%s", toupper(substr($i,1,1)), substr($i,2)}}').lean"
    cp "$SRC_FILE" "./$SCRATCH" || exit 98
    t1=$SECONDS
    lake env lean "./$SCRATCH"
    rc=$?
    echo "LANE FC: compile took $((SECONDS-t1))s"
    echo "$PREFIX COMPILE EXIT: $rc"
    if [ $rc -ne 0 ]; then rm -f "./$SCRATCH"; exit $rc; fi

    # (f) Axiom audit on a copy, one #print axioms per audit.txt line.
    if [ "${#DECLS[@]}" -eq 0 ]; then
      echo "$PREFIX AUDIT EXIT: SKIPPED"
      rm -f "./$SCRATCH"
      exit 0
    fi
    AUDIT_NAME="${SCRATCH%.lean}_audit.lean"
    cp "$SRC_FILE" "./$AUDIT_NAME" || exit 98
    for d in "${DECLS[@]}"; do
      printf '\n#print axioms %s\n' "$d" >> "./$AUDIT_NAME"
    done
    t1=$SECONDS
    lake env lean "./$AUDIT_NAME"
    rc=$?
    echo "LANE FC: audit took $((SECONDS-t1))s"
    echo "$PREFIX AUDIT EXIT: $rc"
    rm -f "./$SCRATCH" "./$AUDIT_NAME"
    exit $rc
  } 2>&1 | tee "$LOG"
  rc=${PIPESTATUS[0]}
  set -e
  echo "LANE: job exit code $rc (verdict is judged from the log content above, not this code alone)" | tee -a "$LOG"
  exit $rc
}

if [ "$ENV_KIND" = "fc" ]; then
  run_fc
else
  run_mathlib
fi

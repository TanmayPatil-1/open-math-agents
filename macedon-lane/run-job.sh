#!/usr/bin/env bash
# Macedon GH Actions compile lane — job adapter v3 (GH-ACTIONS-LANE-3,
# verification-batch generalization of GH-ACTIONS-LANE-2 / Packet 6C).
#
# v3 changes vs v2: (1) the hardcoded single-job allowlist is replaced by
# an allowlist FILE (macedon-lane/jobs-allowlist.txt, one job ID per
# line, exact match, fail closed if the file or the entry is missing);
# (2) job execution is generic — each job folder carries exactly one
# source file under payload/ plus an audit.txt naming the single theorem
# whose axioms are printed — instead of a per-job queue wrapper copied
# verbatim. The v2 security posture is unchanged: the job argument is
# validated BEFORE any filesystem use (strict identifier pattern +
# allowlist + canonical-directory check), and install / cache-fetch
# failures fail closed.
#
# Environment: the lane project skeleton under macedon-lane/proj/ is the
# pinned lean-env project (Mathlib v4.36.0, Lean 4.36.0,
# leanprover/lean4:v4.36.0), mirrored to $HOME/workspace/lefttosolve/
# lean-env/proj inside the runner, exactly as in v2.
#
# Verdict lines (exact format, also documented in macedon-lane/README.md):
#   <PREFIX> COMPILE EXIT: <n>
#   <PREFIX> AUDIT EXIT: <n>
# where <PREFIX> is the job ID uppercased with dashes replaced by
# spaces, e.g. job "lemma-tier2-card-offdiag-sum" prints
# "LEMMA TIER2 CARD OFFDIAG SUM COMPILE EXIT: 0". Verdicts are judged
# from the FULL LOG by log content, never from the exit column alone.
# The full log is written to the FIXED path $REPO_ROOT/macedon-lane-log.txt
# and uploaded as a workflow artifact by .github/workflows/macedon-compile.yml.
set -euo pipefail

JOB="${1:?usage: run-job.sh <job-name>}"

# --- Job-ID validation (before touching the filesystem) -------------------
# Strict pattern: lowercase alnum start, then lowercase alnum or hyphens.
# This rejects path traversal ("..", "/"), whitespace, and shell metachars.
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
# Canonical prefix check: the resolved job dir must be exactly the
# allowlisted child of the jobs root (defeats symlink/traversal escapes).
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

AUDIT_FILE="$JOB_DIR/audit.txt"
if [ ! -f "$AUDIT_FILE" ]; then
  echo "LANE ERROR: job '$JOB' has no audit.txt" >&2
  exit 97
fi
THEOREM="$(tr -d '[:space:]' < "$AUDIT_FILE")"
if [[ ! "$THEOREM" =~ ^[A-Za-z0-9_.]+$ ]]; then
  echo "LANE ERROR: audit theorem name '$THEOREM' fails validation" >&2
  exit 97
fi

# Verdict-line prefix: job ID uppercased, dashes replaced by spaces.
PREFIX="$(printf '%s' "$JOB" | tr 'a-z-' 'A-Z ')"

MIRROR="$HOME/workspace/lefttosolve"
mkdir -p "$MIRROR/lean-env/proj"

# 1. Project skeleton (pinned lean-env project: lean-toolchain,
#    lakefile.toml, lake-manifest.json + minimal lib skeleton sources).
cp -r "$LANE_DIR/proj/." "$MIRROR/lean-env/proj/"

# 2. elan at the mirrored ELAN_HOME. Fail closed: any install failure
#    aborts the run (set -e + explicit checks).
export ELAN_HOME="$MIRROR/lean-env/elan"
if [ ! -x "$ELAN_HOME/bin/lean" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
  sh /tmp/elan-init.sh -y --default-toolchain none
fi
if [ ! -x "$ELAN_HOME/bin/elan" ] || [ ! -x "$ELAN_HOME/bin/lean" ]; then
  echo "LANE ERROR: elan installation failed (binaries missing under $ELAN_HOME/bin)" >&2
  exit 95
fi
export PATH="$ELAN_HOME/bin:$PATH"
TOOLCHAIN="$(cat "$MIRROR/lean-env/proj/lean-toolchain")"
echo "LANE: installing toolchain $TOOLCHAIN"
elan toolchain install "$TOOLCHAIN"

# 3. Mathlib cache for the exact lake-manifest rev (v4.36.0).
#    Fail closed: a failed cache fetch aborts before the job runs.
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

# 4. Generic compile + axiom audit; full log at a fixed path.
LOG="$REPO_ROOT/macedon-lane-log.txt"
set +e
{
  echo "LANE: job $JOB"
  echo "LANE: source file $SRC_FILE"
  md5sum "$SRC_FILE"
  sha256sum "$SRC_FILE"
  cd "$MIRROR/lean-env/proj" || exit 99
  lake env lean "$SRC_FILE"
  rc=$?
  echo "$PREFIX COMPILE EXIT: $rc"
  if [ $rc -ne 0 ]; then exit $rc; fi
  TMP="$(mktemp -d)" || exit 98
  base="$(basename "$SRC_FILE" .lean)"
  cp "$SRC_FILE" "$TMP/${base}_audit.lean" || exit 98
  printf '\n#print axioms %s\n' "$THEOREM" >> "$TMP/${base}_audit.lean"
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

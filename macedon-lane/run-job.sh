#!/usr/bin/env bash
# Macedon GH Actions compile lane — job adapter (GH-ACTIONS-LANE-2,
# Packet 6C revision of GH-ACTIONS-LANE-1).
#
# Mirrors the VM directory layout that the compile-queue wrappers hardcode
# ($HOME/workspace/lefttosolve/...) inside the Actions runner, installs elan
# at the mirrored ELAN_HOME, fetches the pinned Mathlib cache, then runs the
# job's queue wrapper VERBATIM (wrapper logic is never rewritten here).
#
# Verdicts are judged from the FULL LOG by log content (the wrapper's own
# PASS markers), never from the exit column alone. The full log is written
# to the FIXED path $REPO_ROOT/macedon-lane-log.txt and uploaded as a
# workflow artifact by .github/workflows/macedon-compile.yml.
#
# Security (Packet 6C fix): the job argument is validated BEFORE any
# filesystem use — it must match a strict identifier pattern AND appear
# in the explicit allowlist below, and its directory must canonicalize
# to exactly $LANE_DIR/jobs/<job>. Anything else is rejected. Install
# and cache-fetch failures fail closed (set -e + explicit checks).
set -euo pipefail

JOB="${1:?usage: run-job.sh <job-name>}"

# --- Job-ID validation (before touching the filesystem) -------------------
# Strict pattern: lowercase alnum start, then lowercase alnum or hyphens.
# This rejects path traversal ("..", "/"), whitespace, and shell metachars.
if [[ ! "$JOB" =~ ^[a-z0-9][a-z0-9-]*$ ]]; then
  echo "LANE ERROR: job id '$JOB' fails the strict identifier pattern" >&2
  exit 96
fi
# Explicit allowlist of approved job IDs. Add an entry here (in the same
# commit that adds the job folder) before dispatching a new job.
case "$JOB" in
  fill-lemma-sq-inj-nat) ;;
  *)
    echo "LANE ERROR: job id '$JOB' is not in the adapter allowlist" >&2
    exit 96
    ;;
esac

LANE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
REPO_ROOT="$(cd "$LANE_DIR/.." && pwd -P)"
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

MIRROR="$HOME/workspace/lefttosolve"
mkdir -p "$MIRROR/lean-env/proj" "$MIRROR/throughput/compile-queue/scripts"

# 1. Project skeleton (pinned copies of lean-env/proj: lean-toolchain,
#    lakefile.toml, lake-manifest.json + minimal lib skeleton sources).
cp -r "$LANE_DIR/proj/." "$MIRROR/lean-env/proj/"

# 2. Job payload: source file(s) at their mirrored VM paths + wrapper copy.
if [ -d "$JOB_DIR/payload" ]; then
  ( cd "$JOB_DIR/payload" && find . -type f -print0 ) | while IFS= read -r -d '' f; do
    mkdir -p "$MIRROR/$(dirname "$f")"
    cp "$JOB_DIR/payload/$f" "$MIRROR/$f"
  done
fi
cp "$JOB_DIR/wrapper.sh" "$MIRROR/throughput/compile-queue/scripts/$JOB.sh"

# 3. elan at the mirrored ELAN_HOME (the wrapper prepends this to PATH).
#    Fail closed: any install failure aborts the run (set -e + checks).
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

# 4. Mathlib cache for the exact lake-manifest rev (mathlib fc4f59e5..., v4.36.0).
#    Fail closed: a failed cache fetch aborts before the wrapper runs.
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

# 5. Run the wrapper verbatim; capture the full log at a fixed path.
LOG="$REPO_ROOT/macedon-lane-log.txt"
set +e
bash "$MIRROR/throughput/compile-queue/scripts/$JOB.sh" 2>&1 | tee "$LOG"
rc=${PIPESTATUS[0]}
set -e
echo "LANE: wrapper exit code $rc (verdict is judged from the log content above, not this code alone)" | tee -a "$LOG"
exit $rc

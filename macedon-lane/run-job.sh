#!/usr/bin/env bash
# Macedon GH Actions compile lane — job adapter (GH-ACTIONS-LANE-1).
#
# Mirrors the VM directory layout that the compile-queue wrappers hardcode
# ($HOME/workspace/lefttosolve/...) inside the Actions runner, installs elan
# at the mirrored ELAN_HOME, fetches the pinned Mathlib cache, then runs the
# job's queue wrapper VERBATIM (wrapper logic is never rewritten here).
#
# Verdicts are judged from the FULL LOG by log content (the wrapper's own
# PASS markers), never from the exit column alone. The full log is written
# to $REPO_ROOT/macedon-lane-log-<job>.txt and uploaded as a workflow
# artifact by .github/workflows/macedon-compile.yml.
set -uo pipefail

JOB="${1:?usage: run-job.sh <job-name>}"
LANE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$LANE_DIR/.." && pwd)"
JOB_DIR="$LANE_DIR/jobs/$JOB"
if [ ! -d "$JOB_DIR" ]; then
  echo "LANE ERROR: unknown job '$JOB' (no directory $JOB_DIR)"
  exit 97
fi

MIRROR="$HOME/workspace/lefttosolve"
mkdir -p "$MIRROR/lean-env/proj" "$MIRROR/throughput/compile-queue/scripts"

# 1. Project skeleton (pinned copies of lean-env/proj: lean-toolchain,
#    lakefile.toml, lake-manifest.json + lib skeleton sources).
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
export ELAN_HOME="$MIRROR/lean-env/elan"
if [ ! -x "$ELAN_HOME/bin/lean" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
  sh /tmp/elan-init.sh -y --default-toolchain none
fi
export PATH="$ELAN_HOME/bin:$PATH"
TOOLCHAIN="$(cat "$MIRROR/lean-env/proj/lean-toolchain")"
echo "LANE: installing toolchain $TOOLCHAIN"
elan toolchain install "$TOOLCHAIN"

# 4. Mathlib cache for the exact lake-manifest rev (mathlib fc4f59e5..., v4.36.0).
cd "$MIRROR/lean-env/proj"
echo "LANE: fetching Mathlib cache (lake exe cache get)"
lake exe cache get

# 5. Run the wrapper verbatim; capture the full log.
LOG="$REPO_ROOT/macedon-lane-log-$JOB.txt"
bash "$MIRROR/throughput/compile-queue/scripts/$JOB.sh" 2>&1 | tee "$LOG"
rc=${PIPESTATUS[0]}
echo "LANE: wrapper exit code $rc (verdict is judged from the log content above, not this code alone)" | tee -a "$LOG"
exit $rc

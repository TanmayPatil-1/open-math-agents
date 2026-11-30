# Macedon compile lane (GH-ACTIONS-LANE-1)

Off-VM compile lane for the Macedon research fleet's compile queue, built
under the owner's direct order (Nov 30 2026 ~17:05 ET: "solve the dang
problem") so queue verdicts no longer wait on the VM's memory windows.
Verification only — no publication, no submission, all program gates
unchanged.

## How it works

- Workflow: `.github/workflows/macedon-compile.yml` (`workflow_dispatch`,
  input `job` = a folder name under `macedon-lane/jobs/`).
- `run-job.sh <job>` mirrors the VM layout the queue wrappers hardcode
  (`$HOME/workspace/lefttosolve/...`) inside the runner, installs elan at
  the mirrored `ELAN_HOME`, fetches the pinned Mathlib cache
  (`lake exe cache get`; mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  tag v4.36.0, toolchain `leanprover/lean4:v4.36.0`), then runs the job's
  queue wrapper **verbatim** (copied byte-identically into
  `jobs/<job>/wrapper.sh`; wrapper logic is never edited for the lane).
- Each job folder carries a `payload/` tree whose files are copied to
  their mirrored VM paths before the run (e.g. the canary's source lands
  at `contribution-lane/work-132-two-lines/lean/reusable-tier1/SqInjNat.lean`).
- The full log is uploaded as a workflow artifact
  (`macedon-log-<job>-<run_id>`) and its tail is printed in the run
  summary. **Verdicts are judged from log content** (each wrapper's own
  PASS markers), never from the exit column alone, and are recorded back
  into the fleet's queue/results pipeline by the queue-master.

## Canary

`fill-lemma-sq-inj-nat` — Tier-1 reusable lemma `ThreeLinesL8.sq_inj_nat`
(source md5 `b388cf9a73c75213921bd3792d26a492`). PASS condition (from the
wrapper): log contains `FILL-LEMMA SQ-INJ-NAT COMPILE EXIT: 0` and
`FILL-LEMMA SQ-INJ-NAT AUDIT EXIT: 0`, no `error:` lines, and the
`#print axioms ThreeLinesL8.sq_inj_nat` line lists only
propext / Classical.choice / Quot.sound (no sorryAx).

## Adding a job

Create `jobs/<queue-job-name>/` with `wrapper.sh` (byte-identical copy of
the queue wrapper from `throughput/compile-queue/scripts/`) and a
`payload/` tree mirroring every file the wrapper reads, at its VM path
relative to `~/workspace/lefttosolve/`. Jobs whose wrappers target the
FormalConjectures project (Lean v4.33.1) need a second project skeleton —
only the lean-env (v4.36.0) skeleton is staged so far.

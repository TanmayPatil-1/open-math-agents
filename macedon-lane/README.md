# Macedon compile lane (GH-ACTIONS-LANE-3)

Off-VM compile lane for the Macedon research fleet's compile queue, built
under the owner's direct order (Nov 30 2026 ~17:05 ET: "solve the dang
problem") so queue verdicts no longer wait on the VM's memory windows.
Verification only — no publication, no submission, all program gates
unchanged.

This is the Packet 6C revision: the payload is **canary-only and minimal**
(only the files the canary build actually needs — the canary source
imports Mathlib and nothing else from the project tree), the workflow no
longer interpolates the dispatch input into shell text, and the adapter
enforces a strict job-ID allowlist. The full exclusion list and the
dependency justification live in the fleet-side manifest that accompanies
the payload JSON (`payload-v2-MANIFEST.md`, not part of the repo tree).

## How it works

- Workflow: `.github/workflows/macedon-compile.yml` (`workflow_dispatch`,
  input `job` = a folder name under `macedon-lane/jobs/`). The input is
  passed to steps only via `env:` and used as a quoted shell variable —
  it is never substituted into a `run:` script. Checkout does not persist
  credentials; workflow permissions are `contents: read`; runtime is
  bounded by `timeout-minutes`.
- `run-job.sh <job>` validates the job ID **before touching the
  filesystem**: it must match `^[a-z0-9][a-z0-9-]*$` and appear in the
  adapter's explicit allowlist, and its directory must canonicalize to
  exactly `macedon-lane/jobs/<job>`. It then mirrors the VM layout the
  queue wrappers hardcode (`$HOME/workspace/lefttosolve/...`) inside the
  runner, installs elan at the mirrored `ELAN_HOME`, fetches the pinned
  Mathlib cache (`lake exe cache get`; mathlib rev
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, tag v4.36.0, toolchain
  `leanprover/lean4:v4.36.0`), and runs the job's queue wrapper
  **verbatim** (copied byte-identically into `jobs/<job>/wrapper.sh`;
  wrapper logic is never edited for the lane). Toolchain-install and
  cache-fetch failures fail closed — the wrapper never runs against a
  partial environment.
- Each job folder carries a `payload/` tree whose files are copied to
  their mirrored VM paths before the run (e.g. the canary's source lands
  at `contribution-lane/work-132-two-lines/lean/reusable-tier1/SqInjNat.lean`).
- The full log is written to the fixed path `macedon-lane-log.txt`,
  uploaded as the workflow artifact `macedon-log-<run_id>` (fixed name;
  the run id is GitHub-generated), and its tail is printed in the run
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
relative to `~/workspace/lefttosolve/`, **and add the job ID to the
allowlist in `run-job.sh`** in the same change — the adapter rejects any
job that is not allowlisted. Jobs whose wrappers target the
FormalConjectures project (Lean v4.33.1) need a second project skeleton —
only the lean-env (v4.36.0) skeleton is staged so far.

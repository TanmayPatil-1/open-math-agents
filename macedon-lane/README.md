# Macedon compile lane — v4 (FC extension)

Off-VM verification lane on GitHub Actions (TanmayPatil-1/open-math-agents,
workflow `macedon-compile`). Verification only — no publication, no
submission. Verdicts are judged from the uploaded full log by log content,
never from exit codes alone.

## Job layout

`macedon-lane/jobs/<job-id>/`:

- `payload/<File>.lean` — exactly one source file, byte-identical to the
  compile-queue job's draft (md5 recorded in the tranche audit).
- `audit.txt` — zero or more declaration names, one per line; the audit
  copy gets one `#print axioms <decl>` per line. Absent = no audit in the
  source wrapper (compile-only job; the log prints `AUDIT EXIT: SKIPPED`).
- `env.txt` — `mathlib` or `fc`. Absent defaults to `mathlib` (v3 compat).
- `deps/` — optional; fleet-local dependency sources at tree-relative
  paths (e.g. `deps/OMAReductions/<M>.lean`), overlaid into the FC tree
  before building. Only for modules a fresh FC clone does not carry.

`macedon-lane/jobs-allowlist.txt` is the single allowlist (exact line
match, fail closed). The FC tranche's additions are staged in
`jobs-allowlist-v4.txt` and merged into `jobs-allowlist.txt` at placement
time by the parent.

## Environments

- **mathlib** (v3 behavior): pinned lean-env skeleton under
  `macedon-lane/proj/` (Mathlib v4.36.0, Lean 4.36.0), mirrored to
  `$HOME/workspace/lefttosolve/lean-env/proj`; elan at the mirrored
  ELAN_HOME; `lake exe cache get`; compile + audit.
- **fc** (new in v4): FormalConjectures at pin
  `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean v4.33.1, Mathlib
  v4.33.1), mirrored to `$HOME/workspace/lefttosolve/event-nov28/
  lean-proj/formal-conjectures` — the exact layout the VM compile-queue
  wrappers use. Project files come from `macedon-lane/fc-proj/`
  (byte-identical to the vendored tree's working copies; the lakefile
  additionally declares the fleet's OMAReductions / OMAStatements libs).
  The pristine tree is restored from the workflow cache
  (`~/.cache/macedon/fc-tree-<pin>`) or fetched from
  `https://github.com/google-deepmind/formal-conjectures` (the vendored
  clone's recorded origin) and pin-verified. Then: `lake exe cache get`,
  a **closure build** (`lake build` of every non-Mathlib module the
  payload imports — this produces the oleans whose absence held 11 queue
  rows on the VM), compile from the tree root under a scratch name, and
  the axiom audit. Built oleans persist across runs via the workflow's
  accumulating `.lake/build` cache.

## Verdict lines

`<PREFIX> COMPILE EXIT: <n>` · `<PREFIX> AUDIT EXIT: <n>` (fc jobs also
print `<PREFIX> CLOSURE BUILD EXIT: <n>` first), where `<PREFIX>` is the
job ID uppercased with dashes replaced by spaces. Adapter exit codes:
94 = FC closure-build failure (infra, NOT a draft verdict), 95 = infra
(elan/cache/pin), 96 = job-ID/allowlist validation, 97 = job shape,
99 = internal. Stage timings are echoed as `LANE FC: ... took <n>s` so a
closure-build timeout is distinguishable from a compile FAIL.

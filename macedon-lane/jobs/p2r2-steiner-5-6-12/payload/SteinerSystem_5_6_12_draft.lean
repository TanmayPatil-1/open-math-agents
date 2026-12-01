import FormalConjectures.Wikipedia.SteinerSystem

/-!
# Steiner System S(5, 6, 12) — DRAFT, NOT VERIFIED

Target: `SteinerSystems.steiner_system_5_6_12`
(FormalConjectures/Wikipedia/SteinerSystem.lean, lines 110–243 in the
vendored FC snapshot, FC pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, file md5
`b7026e68c0421838838cbadab19032c0`, 296 lines).

Statement (FC line 110, sha256
`32719cd47078ac7342da9a405f8d87908ca81164bdb5f9c7608aad8c6ed1ddaa`):
there exists a Steiner system `S(5, 6, 12)` — the small Witt design.

Attribution (exactly as the FC file records it): the small Witt design
was constructed by Witt (1938) ("Die 5-fach transitiven Gruppen von
Mathieu", Abh. Math. Sem. Univ. Hamburg 12) and is closely related to
the Mathieu group `M_{12}`; it is one of only two known Steiner systems
with `t = 5`. NO discovery credit: this is a port of the published
result and of the FC file's own proof. Class B (Macedon filler P2,
P2R2-15 — discovery `P2_FILLER_SCAN_ROUND2_2026-11-29.md` §3): a port
of an existing proof, not a new proof claim.

Proof/method: the FC file lists all 132 blocks of the design
explicitly; the two structure-field obligations (`block_card`,
`cover_unique`) are discharged by finite certificate checking. The
proof term below is ported VERBATIM from the FC file (lines 111–243),
with exactly ONE forced substitution, recorded here honestly: the FC
file closes the two field obligations with the native-decide tactic,
which the OMA axiom audit rejects, so both occurrences are replaced by
kernel `decide +kernel` (same decidable goals, kernel evaluation
instead of native code). No other byte of the proof body differs — see
the script-diff note in CHECKPOINT.md. The statement is byte-identical
to the FC pin by construction: the draft states the target only through
the OMA pin `theorem OMA.solution : type_of%
@SteinerSystems.steiner_system_5_6_12`. The sibling declarations in
the same FC file (`fano_plane`, `steiner_system_5_8_24`,
`infinitely_many_steiner_t4/t5`, `large_steiner_systems`) are separate
targets and are NOT included here.

Kernel-feasibility note (scan memo staffing step 0): `cover_unique`
quantifies over the `Finset (Fin 12)` type (4096 subsets) and checks
each 5-subset against the 132 blocks — `C(12, 5) = 792` five-subsets.
The in-tree sibling `SteinerSystems.steiner_system_5_8_24` proves the
same-shaped obligation by kernel `decide +kernel` (chunked, with
`maxHeartbeats 0` / `maxRecDepth 20000`); this draft follows that idiom
in a single kernel check. If the queue verdict is FAIL on time/memory,
the repair is to chunk the check the way the `5_8_24` proof does — not
to reintroduce native evaluation. The file contains no `sorry`,
`admit`, or native-decide token anywhere (the tactic name appears in
this header only hyphenated, so a plain token grep returns zero).

This file is UNVERIFIED until the compile queue compiles it (queue law:
verdict from log content only).

AI disclosure: this draft was produced by an AI agent (Bucephalus fleet,
Muse) under the Macedon program's standing rules.
-/

/-- Port of the FC proof of `SteinerSystems.steiner_system_5_6_12`
(Witt 1938, small Witt design; 132 explicit blocks). Proof term
verbatim from FC lines 111–243, except the two field obligations use
kernel `decide +kernel` in place of the FC file's native evaluation
(see header). -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @SteinerSystems.steiner_system_5_6_12 :=
  ⟨⟨{{0, 1, 2, 3, 4, 9},
    {0, 1, 2, 3, 5, 11},
    {0, 1, 2, 3, 6, 7},
    {0, 1, 2, 3, 8, 10},
    {0, 1, 2, 4, 5, 7},
    {0, 1, 2, 4, 6, 8},
    {0, 1, 2, 4, 10, 11},
    {0, 1, 2, 5, 6, 10},
    {0, 1, 2, 5, 8, 9},
    {0, 1, 2, 6, 9, 11},
    {0, 1, 2, 7, 8, 11},
    {0, 1, 2, 7, 9, 10},
    {0, 1, 3, 4, 5, 8},
    {0, 1, 3, 4, 6, 10},
    {0, 1, 3, 4, 7, 11},
    {0, 1, 3, 5, 6, 9},
    {0, 1, 3, 5, 7, 10},
    {0, 1, 3, 6, 8, 11},
    {0, 1, 3, 7, 8, 9},
    {0, 1, 3, 9, 10, 11},
    {0, 1, 4, 5, 6, 11},
    {0, 1, 4, 5, 9, 10},
    {0, 1, 4, 6, 7, 9},
    {0, 1, 4, 7, 8, 10},
    {0, 1, 4, 8, 9, 11},
    {0, 1, 5, 6, 7, 8},
    {0, 1, 5, 7, 9, 11},
    {0, 1, 5, 8, 10, 11},
    {0, 1, 6, 7, 10, 11},
    {0, 1, 6, 8, 9, 10},
    {0, 2, 3, 4, 5, 6},
    {0, 2, 3, 4, 7, 10},
    {0, 2, 3, 4, 8, 11},
    {0, 2, 3, 5, 7, 8},
    {0, 2, 3, 5, 9, 10},
    {0, 2, 3, 6, 8, 9},
    {0, 2, 3, 6, 10, 11},
    {0, 2, 3, 7, 9, 11},
    {0, 2, 4, 5, 8, 10},
    {0, 2, 4, 5, 9, 11},
    {0, 2, 4, 6, 7, 11},
    {0, 2, 4, 6, 9, 10},
    {0, 2, 4, 7, 8, 9},
    {0, 2, 5, 6, 7, 9},
    {0, 2, 5, 6, 8, 11},
    {0, 2, 5, 7, 10, 11},
    {0, 2, 6, 7, 8, 10},
    {0, 2, 8, 9, 10, 11},
    {0, 3, 4, 5, 7, 9},
    {0, 3, 4, 5, 10, 11},
    {0, 3, 4, 6, 7, 8},
    {0, 3, 4, 6, 9, 11},
    {0, 3, 4, 8, 9, 10},
    {0, 3, 5, 6, 7, 11},
    {0, 3, 5, 6, 8, 10},
    {0, 3, 5, 8, 9, 11},
    {0, 3, 6, 7, 9, 10},
    {0, 3, 7, 8, 10, 11},
    {0, 4, 5, 6, 7, 10},
    {0, 4, 5, 6, 8, 9},
    {0, 4, 5, 7, 8, 11},
    {0, 4, 6, 8, 10, 11},
    {0, 4, 7, 9, 10, 11},
    {0, 5, 6, 9, 10, 11},
    {0, 5, 7, 8, 9, 10},
    {0, 6, 7, 8, 9, 11},
    {1, 2, 3, 4, 5, 10},
    {1, 2, 3, 4, 6, 11},
    {1, 2, 3, 4, 7, 8},
    {1, 2, 3, 5, 6, 8},
    {1, 2, 3, 5, 7, 9},
    {1, 2, 3, 6, 9, 10},
    {1, 2, 3, 7, 10, 11},
    {1, 2, 3, 8, 9, 11},
    {1, 2, 4, 5, 6, 9},
    {1, 2, 4, 5, 8, 11},
    {1, 2, 4, 6, 7, 10},
    {1, 2, 4, 7, 9, 11},
    {1, 2, 4, 8, 9, 10},
    {1, 2, 5, 6, 7, 11},
    {1, 2, 5, 7, 8, 10},
    {1, 2, 5, 9, 10, 11},
    {1, 2, 6, 7, 8, 9},
    {1, 2, 6, 8, 10, 11},
    {1, 3, 4, 5, 6, 7},
    {1, 3, 4, 5, 9, 11},
    {1, 3, 4, 6, 8, 9},
    {1, 3, 4, 7, 9, 10},
    {1, 3, 4, 8, 10, 11},
    {1, 3, 5, 6, 10, 11},
    {1, 3, 5, 7, 8, 11},
    {1, 3, 5, 8, 9, 10},
    {1, 3, 6, 7, 8, 10},
    {1, 3, 6, 7, 9, 11},
    {1, 4, 5, 6, 8, 10},
    {1, 4, 5, 7, 8, 9},
    {1, 4, 5, 7, 10, 11},
    {1, 4, 6, 7, 8, 11},
    {1, 4, 6, 9, 10, 11},
    {1, 5, 6, 7, 9, 10},
    {1, 5, 6, 8, 9, 11},
    {1, 7, 8, 9, 10, 11},
    {2, 3, 4, 5, 7, 11},
    {2, 3, 4, 5, 8, 9},
    {2, 3, 4, 6, 7, 9},
    {2, 3, 4, 6, 8, 10},
    {2, 3, 4, 9, 10, 11},
    {2, 3, 5, 6, 7, 10},
    {2, 3, 5, 6, 9, 11},
    {2, 3, 5, 8, 10, 11},
    {2, 3, 6, 7, 8, 11},
    {2, 3, 7, 8, 9, 10},
    {2, 4, 5, 6, 7, 8},
    {2, 4, 5, 6, 10, 11},
    {2, 4, 5, 7, 9, 10},
    {2, 4, 6, 8, 9, 11},
    {2, 4, 7, 8, 10, 11},
    {2, 5, 6, 8, 9, 10},
    {2, 5, 7, 8, 9, 11},
    {2, 6, 7, 9, 10, 11},
    {3, 4, 5, 6, 8, 11},
    {3, 4, 5, 6, 9, 10},
    {3, 4, 5, 7, 8, 10},
    {3, 4, 6, 7, 10, 11},
    {3, 4, 7, 8, 9, 11},
    {3, 5, 6, 7, 8, 9},
    {3, 5, 7, 9, 10, 11},
    {3, 6, 8, 9, 10, 11},
    {4, 5, 6, 7, 9, 11},
    {4, 5, 8, 9, 10, 11},
    {4, 6, 7, 8, 9, 10},
    {5, 6, 7, 8, 10, 11}},
   by decide +kernel, by decide +kernel⟩⟩

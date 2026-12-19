# Operational word-RAM refinement of the whole guard assembly, part 13: porting the `Runs` chain to `SBw n L` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM33.lean`; the first part of the `SBw` port of the
`Runs` chain is done, the E43 theorem is not**.  Session 50, 2026-12-19,
branch `research/506-s50-leanq39-20261219`, based on `origin/optimal-noisy`
(tip `e490135d`).  Exactly `epsilon = 1/20`; no other noise rate is
considered.  No milestone completion, `(GUARD)`, Theorem SG/SP or general
lower bound is claimed, and **E43 remains OPEN** as a milestone item
(Section 4).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q38-506.md](lean-506-guard-q38-506.md) (the
width-dependent bundle is inhabited) and its review
[lean-506-guard-q38-review-506.md](lean-506-guard-q38-review-506.md) (PASS
with documentation repairs; E43 stays OPEN),
[lean-506-guard-q37-506.md](lean-506-guard-q37-506.md) (the assembled
`Runs` with `C = 800008` over the fixed `SB` bundle),
[lean-506-guard-q36-506.md](lean-506-guard-q36-506.md),
[lean-506-guard-q35-506.md](lean-506-guard-q35-506.md),
[lean-506-guard-q34-506.md](lean-506-guard-q34-506.md),
[lean-506-guard-q33-506.md](lean-506-guard-q33-506.md),
[lean-506-guard-q27-506.md](lean-506-guard-q27-506.md) (`SBw` and the
width-dependent layout) and
[lean-506-guard-q25-506.md](lean-506-guard-q25-506.md) (the fixed-`SB`
obstruction).  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier: [verify_506_guard_q39.py](verify_506_guard_q39.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations instead of matching by substring and rejects a
statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Port the `SB`-dependent `Runs` chain to `SBw n L` | **PARTIAL.** Ported: the setup blocks and their specs, the bundle transfers, the mid assembly (`guardMid_runsW`), the `(BND)` assembly (`bndGuard_runsW`), the `(S)` branch (`sBranch_runsW`), the `L`-conditional guard (`lGuard_runsW`) and the large-`L` branch (`bigCode_runsW`). Not ported: the eight `Noisy5BLGuardRAM29` small-`L` stages and `smallCode`. |
| (2) Restate `e43_runs` over the inhabited `SBw` bundle | **NOT DONE.** `e43_runs` with `C = 800008` is still stated over the fixed-`SB` `GuardIn20` bundle (`Noisy5BLGuardRAM31`). |
| (3) Build the derived tables inside the guard in `O(nL)` | **NOT DONE.** They remain prepared inputs. |
| (4) The exact E43 theorem for `SBw` | **NOT DONE.** It needs the missing `Noisy5BLGuardRAM29` port of item (1); the inhabited bundle alone is not the theorem. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `GuardInW.of_mem_eq`, `GuardIn20W.of_mem_eq`,
`GuardInW.of_frame`, `qSetupW_spec`, `vumSetupW_spec`, `primSetupW_spec`,
`bndSetup20W_spec`, `guardLdW_spec`, `afterPrim_runsW`, `afterVum_runsW`,
`afterQ_runsW`, `guardMid_runsW`, `tail_runsW`, `bndGuard_runsW`,
`bumpUW_spec`, `sBranch_runsW`, `lGuard_runsW`, `uSetupW_spec` and
`bigCode_runsW`; the code values `guardMidCodeW`, `bndGuardCodeW`,
`lGuardCodeW` and `bigCodeW` are registered with `#print`.

## 1. The ported setup blocks and bundle transfers

The fixed base is `SB = 2^100`; the width-dependent base is
`SBw n L = Pw n L ^ 2` (`Noisy5BLGuardRAM27`).  The q39 module redefines the
setup lists at `SBw n L`, keeping every old fixed-`SB` declaration untouched
in its earlier module:

* `qSetupW n L = [(10, SBw n L + 2)]`, `vumSetupW n L` (5 loads),
  `primSetupW n L = [(2, SBw n L + 1)]`;
* `bndLdW n L` (15 loads) and `bndSetup20W n L = ldList (bndLdW n L) ++
  [.mov rBi 7]` (31 instructions);
* `guardLdW n L = [(0, cellN), (1, SBw n L + 16)]`;
* `bumpUW n L` (8 instructions, the exponent bump `u -> u + 34` and the
  reload of register `17` from `SBw n L + 0`);
* `uSetupW n L` (3 loads of the `(U')` register inputs).

Each spec is proved from the generic `ldList_spec` (or instruction-by-
instruction for `bumpUW`) with the address fit from
`Noisy5BLGuardRAM32.SBw_add_lt_width hLa (k <= 16)`; `hLa : LayoutW n L u`
is carried as a bundled hypothesis.  No proof unfolds `Pw = 2^W`.

The bundle transfers are `GuardInW.of_mem_eq` (a memory image plus the two
register values), `GuardIn20W.of_mem_eq` (the same for the `(BND)` extension,
built by extending the `GuardInW` result field by field) and
`GuardInW.of_frame` (a table write that avoids every region; it needs
`SBw n L + 32 <= bndBase`, which is `LayoutW.hSB`).  Note the direction: for
the fixed `SB` the scratch cells were *above* the table
(`bndBase + 2 GB L <= SB`), for `SBw` they are *below* it
(`SBw n L + 32 <= bndBase`).

## 2. The ported `Runs` chain

All statements are over `GuardInW`/`GuardIn20W` plus the unchanged `SupIn`
(which mentions no `SB` cell), parameterized by `hLa : LayoutW n L u`.

| Endpoint | Cost bound | Output |
|---|---|---|
| `afterPrim_runsW` | `64 (nL) + 200` | `primOK` |
| `afterVum_runsW` | `64 (nL) + 800` | `(V) && (UM) && prim` |
| `afterQ_runsW` | `3400 (nL) + 4000` | `(Q) && …` |
| `guardMid_runsW` | `4000 (nL + 1)` | `midOK` |
| `tail_runsW` | `4006 (nL + 1)` | `midOK && (BND)` |
| `bndGuard_runsW` | `7000 (nL + 1)` | `allOK` |
| `sBranch_runsW` | `200000 (nL + 1)` | `SconjSmall` at `u + 34` |
| `lGuard_runsW` | `400000 (nL + 1)` | `L`-conditional bit |
| `bigCode_runsW` | `800000 (nL + 1)` | `psiOK` for `18 <= L` |

The proofs are the q21-q34 proofs replayed against the `SBw` bundles: the
late stages (`gateCode`, `qCode6`, `vumCode`, `primCode`, `sConjCode`,
`uCode`) are unchanged code, and only the setup blocks, the scratch-cell
hypotheses and the frame transfers change.  `bigCode_runsW` needs the weak
gate at `u + 34` (`gateSmall_at_u34_of_gate`, `Noisy5BLGuardRAM26`), which is
derived from the strong gate.

## 3. What remains in the port inventory

The remaining `SB`-dependent declarations of the q38 appendix inventory are
the eight `Noisy5BLGuardRAM29` stages (`restore_spec`,
`restore_sBranch_runs`, `primTail_runs`, `uThenS_runs`, `uSPrim_runs`,
`vThen_runs`, `gThen_runs`, `smallCode_runs`) and the `smallCode` assembly;
after those, `e43CodeW = testL17; if L < 18 then smallCodeW else bigCodeW`
can be stated and `e43_runs` re-proved over the inhabited `SBw` bundle with
the same constant `C = 800008` (small branch `200600 (nL + 1)`, large branch
`800000 (nL + 1)`).  The derived tables (flat read region, genome region,
count table, letter accumulators, `(Q)` table, genome copy, derived scratch
constants and `B2`) are still prepared inputs, exactly as in q31-q38.

## 4. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model.  The exact runtime statement with an explicit constant
over the fixed-`SB` bundle is `Noisy5BLGuardRAM31.e43_runs`
(`e43Code = testL17; if L < 18 then smallCode else bigCode` costs at most
`800008 * (nL + 1)` and outputs exactly `psiOK`).  This packet ports the
chain up to `bigCode_runsW`, but not the small-`L` branch, so the `SBw`
theorem is not yet available and E43 stays OPEN.

STATUS: <<E43 stays OPEN as a milestone item: Noisy5BLGuardRAM33 ports the SB-dependent Runs chain from SB = 2^100 to SBw n L for the mid assembly (guardMid_runsW, at most 4000 (nL + 1) steps), the (BND) assembly (bndGuard_runsW, at most 7000 (nL + 1)), the (S) branch (sBranch_runsW, at most 200000 (nL + 1)), the L-conditional guard (lGuard_runsW, at most 400000 (nL + 1)) and the large-L branch (bigCode_runsW, at most 800000 (nL + 1)), all over GuardInW/GuardIn20W plus SupIn, with the setup blocks redefined at SBw n L and the old fixed-SB statements kept unchanged. The Noisy5BLGuardRAM29 small-L stages (restore, primTail, uThenS, uSPrim, vThen, gThen, smallCode) are not yet ported, so e43_runs (C = 800008) is still stated only over the fixed-SB bundle, and the derived tables remain prepared inputs.>>

## 5. What the verifier checks

[verify_506_guard_q39.py](verify_506_guard_q39.py) parses the sources
(comments stripped, whitespace normalised) and checks, with exact integer
arithmetic:

* the exact setup lists (`qSetupW`, `vumSetupW`, `primSetupW`, `bndLdW`,
  `guardLdW`, `uSetupW`, `bumpUW`) as address/value pairs, compared whole
  list, not by substring;
* the exact whole-statement declarations (binders and type, so an added or
  removed hypothesis is caught) of the four setup specs `qSetupW_spec`,
  `vumSetupW_spec`, `primSetupW_spec`, `bumpUW_spec` and of the nine `Runs`
  endpoints; the other registered declarations (`GuardInW.of_mem_eq`,
  `GuardIn20W.of_mem_eq`, `GuardInW.of_frame`, `bndSetup20W_spec`,
  `guardLdW_spec`, `uSetupW_spec`) are covered by the axiom registration and
  the build, not by a whole-statement comparison;
* the cost constants of the nine `Runs` endpoints in the table of
  Section 2 (each parsed from the statement, not matched as a substring);
* that each `SBw` setup address lies in `SBw n L + {0..16}` and that no
  ported declaration mentions `SB +` (the fixed base) - a syntactic
  separation of the two worlds;
* the exact ordered registration list of the `RAM33` lines in
  `AssemblyP1.lean`, appended after the unchanged `RAM32` block;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in the module;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note's Section 4, and the `STATUS`
  quote is the one in Section 4;
* a mutation suite (statement-level, cost, address, code-definition,
  registration and gap-map mutations) is rejected.

It checks no proof term; those are checked by `lake build`.

The q38 verifier pins the E43 `NOTE` to the q38 note and therefore reports
`FAIL` on that one citation check after this packet's gap-map update (the
same behaviour the q38 note documents for the q37 verifier); the repository
checkers (`verify_506_m2_gap_map.py`, `check-research-docs.py`) pass, and
the E43 `NOTE` now correctly cites this note.

## Appendix: remaining port inventory

| Module | Declarations still at fixed `SB` |
|---|---|
| `Noisy5BLGuardRAM29` | `restore_spec`, `restore_sBranch_runs`, `primTail_runs`, `uThenS_runs`, `uSPrim_runs`, `vThen_runs`, `gThen_runs`, `smallCode_runs` |
| `Noisy5BLGuardRAM30`/`31` | the E43 assembly `e43Code`, `e43_runs` (over `GuardIn20`) |

The `(S)`-chain stage theorems of `Noisy5BLGuardRAM15`-`18` are `SupIn`-
based and do not mention `SB`; they were reused unchanged.

## Status

- **Done.** Packet item (1) in part: the `SBw` setup blocks, the bundle
  transfers, the mid assembly, the `(BND)` assembly, the `(S)` branch, the
  `L`-conditional guard and the large-`L` branch.  `lake build` is clean for
  `Noisy5BLGuardRAM33` and `AssemblyP1`, and every new endpoint reports only
  subsets of `[propext, Classical.choice, Quot.sound]`.
- **Not done.** Packet items (2), (3) and (4); the `Noisy5BLGuardRAM29`
  small-`L` port.
- **Exact next step.** Port the eight `Noisy5BLGuardRAM29` stages to `SBw n
  L` (starting with `restore_spec`/`restore_sBranch_runs`), define
  `smallCodeW` and `e43CodeW`, re-prove `e43_runs` over `GuardIn20W` with
  `C = 800008`, and then attack the derived tables (item (3)).

## Ledger

- **Question.** Can the fixed-`SB` `Runs` chain of the guard be ported to
  the inhabited width-dependent bundle `GuardIn20W` at `SBw n L`, and can
  `e43_runs` be restated there?
- **Result.** Partially: nine `Runs` endpoints (mid, `(BND)`, `(S)`,
  `L`-conditional, large-`L` branch) plus all their setup blocks and bundle
  transfers are proved at `SBw n L` in `Noisy5BLGuardRAM33`; the small-`L`
  branch is not ported, so `e43_runs` is not yet restated.
- **Epistemic class.** Kernel-checked Lean (`lake build` clean for the
  module and for `AssemblyP1`; every new endpoint reports only subsets of
  `[propext, Classical.choice, Quot.sound]`), plus a structural,
  statement-level and mutation check of the parsed declarations in the
  verifier.  Not independently reviewed.
- **Assumptions.** Exactly `epsilon = 1/20`; `LayoutW n L u` (supplied by
  `layoutW_facts` from `GateFacts n L u` and `2 <= L`), the bundles'
  hypotheses and the explicit gate hypotheses of each endpoint.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM33.lean`, the registrations in
  `AssemblyP1.lean`, [verify_506_guard_q39.py](verify_506_guard_q39.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) Reusing the fixed-`SB` stage theorems by
  converting `GuardInW` to `GuardIn`: impossible, the two bundles concern
  different scratch addresses.  (b) `by decide` for the list side
  conditions of the `SBw` setup lists: the list terms contain the free
  variables `n L`, so `decide` rejects the expected type; the proofs use
  `simp` (and `decide` only after `simp` has removed the free variables).
  (c) Proving `preservesInstr` goals for the `SBw` bump block with `simp`
  alone: `preservesInstr` is not a simp lemma and must be unfolded
  explicitly.
- **Recommended next packet.** Port `Noisy5BLGuardRAM29` to `SBw` (the
  eight stages), assemble `smallCodeW`/`e43CodeW` and re-prove `e43_runs`
  over the inhabited bundle; then build the derived tables in-program.
- **Branch and commit.** `research/506-s50-leanq39-20261219`, based on
  `origin/optimal-noisy` (`e490135d`).  Lean commits: `c837f273`,
  `a9c47ebf`, `7da67286`, `a17e791c`, `9f528249`; documentation commit
  `b65224d2`; merge of `origin/optimal-noisy` (`243611a0`) at `a7df0bd1`.

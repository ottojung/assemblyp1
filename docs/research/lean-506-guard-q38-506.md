# Operational word-RAM refinement of the whole guard assembly, part 12: inhabiting the width-dependent bundle (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM32.lean`; the width-dependent guard bundle is
now inhabited for every admissible input**.  Session 50, 2026-12-19, branch
`research/506-s50-leanq38-20261219`, based on `origin/optimal-noisy` (tip
`d1d12619`).  Exactly `epsilon = 1/20`; no other noise rate is considered.
No milestone completion, `(GUARD)`, Theorem SG/SP or general lower bound is
claimed, and **E43 remains OPEN** as a milestone item (Section 4).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q37-506.md](lean-506-guard-q37-506.md) (the
assembled `Runs` with `C = 800008`) and its review
[lean-506-guard-q37-review-506.md](lean-506-guard-q37-review-506.md) (PASS
with repairs R1-R4; the inhabitation was confirmed to be an elaboration
limit, not a missing ingredient),
[lean-506-guard-q36-506.md](lean-506-guard-q36-506.md) (small branch),
[lean-506-guard-q34-506.md](lean-506-guard-q34-506.md) (large branch),
[lean-506-guard-q33-506.md](lean-506-guard-q33-506.md) (`GateFacts`,
`psiOK_small_iff`/`psiOK_big_iff`),
[lean-506-guard-q27-506.md](lean-506-guard-q27-506.md) (`SBw` and the
width-dependent address layout) and
[lean-506-guard-q25-506.md](lean-506-guard-q25-506.md) (the fixed-`SB`
obstruction).  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier: [verify_506_guard_q38.py](verify_506_guard_q38.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations rather than matching by substring, and rejects a
statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Assemble `GuardIn20W`/`SupIn` at `guardState` and prove `exists_guardIn20W` | **DONE.** `Noisy5BLGuardRAM32.exists_guardIn20W`: for every `GateFacts n L u`, `2 <= L`, `B2 < 2^width n L`, genome read `g` and reads `rr`, the state `guardState` at the concrete layout satisfies `GuardIn20W` **and** `SupIn` (Section 1). |
| (2) Port the `(BND)`/`L`-conditional `Runs` chain from `SB` to `SBw` | **NOT DONE.** The chain is still stated over the fixed-`SB` bundles (Section 3). |
| (3) Build the derived tables inside the guard in `O(nL)` | **NOT DONE.** They remain prepared inputs (Section 3). |
| (4) The exact E43 theorem for the inhabited bundle | **NOT DONE.** The exact statement with `C = 800008` is proved over the fixed-`SB` `GuardIn20` bundle (`Noisy5BLGuardRAM31.e43_runs`, q37), but it is not joined to the inhabited `SBw` bundle; the `SBw` analogue of the input bundle being inhabited is not the theorem (Section 4). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`):
`Noisy5BLGuardRAM32.memVal_scratch`, `memVal_h0`, `memVal_0`, `reads_at`,
`qtab_at`, `guardInW_at`, `guardIn20W_at`, `supIn_at`,
`exists_guardIn20W` and `exists_guardIn20W_small` (the same inhabitant with
`B2 = 2 * 56^(L-1)`, for `L <= 17`).

## 1. The inhabited bundle (packet item 1)

`Noisy5BLGuardRAM30` defines the width-dependent bundles `GuardInW`
(19 fields, `GuardIn` re-based at `SBw n L`) and `GuardIn20W` (25 more
fields, `GuardIn20High` re-based at `SBw n L`), the region memory
`guardMem`, the state `guardState`, the value lemmas of the regions, and
`LayoutW` with `layoutW_facts : LayoutW n L u` for every `GateFacts n L u`
and `2 <= L`.  What was missing was the theorem that the record is
inhabited.

`Noisy5BLGuardRAM32` proves it field group by field group.  Its structure:

* **Layout facts as a bundled hypothesis.**  Every lemma takes
  `hLa : LayoutW n L u` (obtained once, by `layoutW_facts`, in each bundle
  assembly).  Consequences used by the scratch cells are separate small
  lemmas: `SBw_add_lt_width`, `SBw_add_lt_rbW`, `SBw_add_lt_gbW`,
  `cbW_add4_le_SBw_add`, `nL_add12_le_SBw_add`, `qBaseW_add_le_SBw_add`,
  `gBaseW_add_le_SBw_add`, and `SBw_ge_21` (`Pw >= 2^35` under the gate, so
  `21 <= SBw`; this one is not in `LayoutW` and is proved from `hW`).
* **The 16 high scratch cells and the 5 low cells.**  `memVal_scratch`
  turns a `scratchVal` value into a `memVal` fact of `guardState` from the
  six region exclusions, the address fit and the value fit;
  `memVal_h0 .. memVal_h5, memVal_h7 .. memVal_h16` and
  `memVal_0 .. memVal_4` are the 21 cells.  Each exclusion is closed in a
  small context (`omega` with one layout hypothesis), never by unfolding
  `Pw = 2^W`.
* **The six data regions.**  `reads_at` (`ReadsFlat`), `genome_at`
  (`GenomeFlat`), `gmem_at` (`GMem`), `cnt_at` (`CntMem`), `acc_at`
  (`AccMem`) and `qtab_at` (`QTabMem`) are each proved at `guardState` from
  the corresponding `guardMem_*` region lemma and the region value lemma,
  with the address fits of `Noisy5BLGuardRAM30` (`reads_fit`, `genome_fit`,
  `cnt_fit`, `acc_fit`, `acc_fit2`, `qtab_fit`, `gmem_fit`).  The `(Q)`
  field rewrites the address into the exact argument shape of
  `guardMem_q`/`qOff_*` (`ring` for the associativity of `+`), because the
  rewrite is syntactic.
* **The three bundles.**  `guardInW_at` (19 fields), `guardIn20W_at`
  (44 fields) and `supIn_at` (10 fields) are record literals whose field
  terms are the proved lemmas.  The literal assembly itself is cheap when
  no heavy field is proved inline (the five disjunction fields are closed
  by `omega` in a one-hypothesis context); the q37 timeout came from the
  heavy field proofs being elaborated inside the literal.
* **Inhabitation.**  `exists_guardIn20W` bundles them:
  `∃ st rb gb cb gBase qbase bndBase, GuardIn20W st L n u B2 rb gb cb
  gBase qbase bndBase g rr ∧ SupIn st L n u B2 rb gb g rr`, with the
  witnesses `guardState` and `rbW, gbW, cbW, gBaseW, qBaseW, bndBaseW`.
  The hypothesis on `B2` is exactly `B2 < 2^width n L` (it is what
  `memVal` of cell `2` needs); `B2` is otherwise unconstrained.
  `exists_guardIn20W_small` is the instance with the exact `B2` of the
  small-`L` branch: `B2 = 2 * 56^(L-1)` fits a word when `L <= 17`
  (`Noisy5BLGuardRAM15.b2_lt_width`).  For large `L` that `B2` does not
  necessarily fit a word, which is one reason the port of the chain needs
  the general `B2` form.

No global heartbeat limit is raised in the module, and no proof unfolds
`Pw = 2^W`: the `Pw`-level work is in the predecessors'
`layoutW_facts`, `nL_ge`, `gBaseW_add_le_pw2` and the width lemmas, and the
new module only combines their conclusions.

**Non-vacuity.**  The record is a full 44-field structure literal plus the
10-field `SupIn` literal, so the clean `lake build --wfail` is the proof
that no field is missing; the fields are statements about concrete
addresses (`SBw + k`, `rbW`, `gbW`, `cbW`, `gBaseW`, `qBaseW`, `bndBaseW`)
and concrete memory values, not `True`.

## 2. Width and overflow

Every address used is below `2^width n L` from `LayoutW` (`hRbW`,
`hGbW`, `hBndW`, `hQw`, `hGw`, `hAccW`, `hCb4`, `hnL4W`, `hnL8W`, `hu2W`,
`h3481W`, `h59W`, `hbTW`, `hbDenW`, `hGBW`, `hPw2W`) and `hbndW`/`hSB` for
the scratch cells.  The values stored at the scratch cells are below
`2^width` by the same fields (`hCbW`, `hgW`, `hqbW`, `hnL4W`, `hnL8W`,
`hu2W`, `hbndW`, ...) and by the hypothesis `B2 < 2^width`.

## 3. The `Runs` port and the derived tables (packet items 2 and 3)

Not done.  The `(BND)`/`L`-conditional `Runs` chain (`guardLd`,
`qSetup`, `vumSetup`, `primSetup`, `bndSetup20`, the stage theorems of
`Noisy5BLGuardRAM21`-`Noisy5BLGuardRAM29`, and the assembled branches) is
proved over `GuardIn`/`GuardIn20`/`SupIn` at the fixed `SB = 2^100`, and
the setup blocks are instruction lists whose immediate operands are
`SB + k`.  Porting it means redefining those blocks at `SBw n L` and
re-proving every stage theorem for the changed code; it is a mechanical
but large redo of the q21-q37 chain, not a single missing lemma.  The
derived tables (flat read region, genome region, count table, letter
accumulators, `(Q)` table, genome copy, derived scratch constants and
`B2`) are still prepared inputs, exactly as in q31/q33/q34/q36/q37.  What
this packet adds is that the bundle those tables feed is now known to be
inhabitable.

## 4. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model.  The exact runtime statement with an explicit
constant over the fixed-`SB` bundle is `Noisy5BLGuardRAM31.e43_runs`
(q37): `e43Code = testL17; if L < 18 then smallCode else bigCode` costs at
most `800008 * (nL + 1)` and outputs exactly `psiOK`.  This packet proves
that the `SBw` analogue of its input bundle is inhabited, but the theorem
is not yet stated over that bundle, so it does not yet apply to the
inhabited state.  E43 stays OPEN.

STATUS: <<E43 stays OPEN as a milestone item: Noisy5BLGuardRAM32.exists_guardIn20W inhabits the width-dependent bundle for every admissible n, L (GateFacts n L u), every 2 <= L, every B2 that fits a word, every genome read g and reads rr, proving GuardIn20W and SupIn at guardState with rb = rbW, gb = gbW, cb = cbW, gBase = gBaseW, qbase = qBaseW, bndBase = bndBaseW (guardIn20W_at, supIn_at, from per-field lemmas with no Pw unfolding). The exact E43 statement with C = 800008 (Noisy5BLGuardRAM31.e43_runs, small branch 200600 (nL + 1), large branch 800000 (nL + 1)) is still stated over the fixed-SB GuardIn20 bundle and has not been ported to the SBw bundles, and the derived tables remain prepared inputs.>>

## 5. What the verifier checks

[verify_506_guard_q38.py](verify_506_guard_q38.py) parses the sources
(comments stripped, whitespace normalised) and checks, with exact integer
arithmetic:

* the exact declarations (binders and type) of the new endpoints
  `memVal_scratch`, `memVal_h16`, `memVal_4`, `reads_at`, `qtab_at`,
  `guardInW_at`, `guardIn20W_at`, `supIn_at` and `exists_guardIn20W`,
  compared whole-statement;
* that the scratch-cell lemmas cover exactly the cells
  `SBw + {0..5, 7..16}` and `{0..4}` - a set equality on the parsed
  addresses, not a substring check - and that each cell lemma's value is
  the corresponding `scratchVal` entry of `Noisy5BLGuardRAM30`;
* that `exists_guardIn20W`'s conclusion is the parsed `guardIn20W_at` and
  `supIn_at` conjunction at the same state and witnesses (the witness list
  is parsed and matched field by field);
* that every data-region endpoint's base is the layout base of the same
  region (`reads_at` at `rbW`, `genome_at` at `gbW`, `gmem_at` at
  `gBaseW`, `cnt_at` at `cbW`, `acc_at` at `n * L + 4`/`n * L + 8`,
  `qtab_at` at `qBaseW`);
* that `Noisy5BLGuardRAM30`'s `guardMem`, `GuardInW` and `GuardIn20W` are
  unchanged (the q37 verifier's golden values are re-checked here);
* the exact ordered registration list of the `RAM32` lines in
  `AssemblyP1.lean`, appended after the unchanged `RAM31` block;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in the module;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE`
  and `STATUS` line, the `NOTE` cites this note, and the `STATUS` quote is
  the one in Section 4;
* a mutation suite (statement-level, witness, cell-address, region-base,
  registration and gap-map mutations) is rejected.

It checks no proof term; those are checked by `lake build --wfail`.

The q37 verifier pins the E43 `NOTE` to the q37 note and therefore reports
`FAIL` on that one citation check after this packet's gap-map update; the
repository checkers (`verify_506_m2_gap_map.py`, `check-research-docs.py`)
pass, and the E43 `NOTE` now correctly cites this note.

## Appendix: the port inventory

The `SB`-dependent stage theorems that the port of packet item (2) has to
re-prove against `GuardInW`/`GuardIn20W`/`SupIn` (each with the setup
blocks redefined at `SBw n L`):

| Module | Theorems |
|---|---|
| `Noisy5BLGuardRAM21` | `tail_runs`, `bndGuard_runs` |
| `Noisy5BLGuardRAM22` | `sBranch_runs`, `lGuard_runs` |
| `Noisy5BLGuardRAM24` | `sBranch_runsW`, `lGuard_runsW` |
| `Noisy5BLGuardRAM25` | `bndGuard_runsHigh`, `lGuard_runsWHigh` |
| `Noisy5BLGuardRAM26` | `bigCode_runs` |
| `Noisy5BLGuardRAM29` | `restore_spec`, `restore_sBranch_runs`, `primTail_runs`, `uThenS_runs`, `uSPrim_runs`, `vThen_runs`, `gThen_runs`, `smallCode_runs` |

Also stated at the fixed `SB` and needing the same re-proving (they are not
`Runs` theorems, so they are not in the table): the block definition and
specs `bumpU`, `execBlock_bumpU_eq`, `bumpU_spec` (`Noisy5BLGuardRAM22`);
`bndSetup20_specHigh` (`Noisy5BLGuardRAM25`); `uSetup`, `uSetup_spec`
(`Noisy5BLGuardRAM26`); the `ScratchBelowLayout` layout and
`exists_scratchBelowLayout` of `Noisy5BLGuardRAM24`/`25`; and the frame
facts `SB16_not_mem_one_five`, `sBranch_memVal_SB16`
(`Noisy5BLGuardRAM28`).  The fixed-`SB` obstruction
`GuardIn20.not_of_SB_lt` (`Noisy5BLGuardRAM22`) is the statement the `SBw`
layout is designed to evade.

## Status

- **Done.** Packet item (1): `exists_guardIn20W`.  `lake build --wfail` is
  clean for `Noisy5BLGuardRAM32` and `AssemblyP1`, and every new endpoint
  reports only subsets of `[propext, Classical.choice, Quot.sound]`.
- **Not done.** Packet item (4): the exact E43 statement with `C = 800008`
  exists over the fixed-`SB` bundle (q37), but it is not joined to the
  inhabited `SBw` bundle.
- **Not done.** Packet items (2) and (3).
- **Exact next step.** Port the `(BND)`/`L`-conditional `Runs` chain from
  `SB` to `SBw`: redefine the setup blocks (`qSetup`, `vumSetup`,
  `primSetup`, `bndLd`, `restoreLd`, ...) at `SBw n L` and re-prove the
  stage theorems of `Noisy5BLGuardRAM21`-`Noisy5BLGuardRAM29` against
  `GuardInW`/`GuardIn20W`/`SupIn`; then `e43_runs` can be re-stated over
  the inhabited bundle.

## Ledger

- **Question.** Can the width-dependent guard bundle `GuardIn20W` plus the
  `(S)`-chain input `SupIn` be inhabited for every admissible `n, L`,
  resolving the q37 elaboration blocker?
- **Result.** Yes.  `exists_guardIn20W` proves it at `guardState` with the
  concrete layout; the 44-field and 10-field records are assembled from
  per-field lemmas, and no proof unfolds `Pw = 2^W`.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  `Noisy5BLGuardRAM32` and `AssemblyP1`; the new endpoints report only
  subsets of `[propext, Classical.choice, Quot.sound]`), plus a structural,
  statement-level and mutation check of the parsed declarations in the
  verifier.  Not independently reviewed.
- **Assumptions.** Exactly `epsilon = 1/20`; for `exists_guardIn20W`:
  `GateFacts n L u`, `2 <= L`, `B2 < 2 ^ width n L`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM32.lean`, the registrations in
  `AssemblyP1.lean`, [verify_506_guard_q38.py](verify_506_guard_q38.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) Proving the fields inline in the record
  literal (the q37 attempt): a single field's `rw`/`exact` chain leaves the
  unifier to compare large `guardState` applications and times out at
  200000 and even at 1000000 heartbeats (the packet's measurements; the
  q37 review independently reproduced the timeout at 1.6M heartbeats).
  (b) `cbW + 4 <= SBw + k` from
  `17 <= SBw`: false for small `k`; the module proves `21 <= SBw` from
  `Pw >= 2^35` instead.  (c) `rw` with `guardMem_q`/`qOff_*` directly on
  the goal: the addresses are equal only up to associativity of `+`, so the
  module rewrites with an explicit `ring` equality first.
- **Recommended next packet.** Port the `Runs` chain to `SBw` (Section 3),
  starting with the setup blocks and the `restore`/`(U')` stage of
  `Noisy5BLGuardRAM29`, then the `(BND)` stages, and re-state `e43_runs`
  over `GuardIn20W`.
- **Branch and commit.** `research/506-s50-leanq38-20261219`, based on
  `origin/optimal-noisy` (`d1d12619`).  Lean commit: `102d4c1e`
  (`Noisy5BLGuardRAM32`, registrations).

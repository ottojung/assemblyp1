# Operational word-RAM refinement of the whole guard assembly, part 11: the E43 runtime theorem for the assembled guard (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean modules
`AssemblyP1/Noisy5BLGuardRAM30.lean` and
`AssemblyP1/Noisy5BLGuardRAM31.lean`; the assembled guard is now one `Runs`
with an explicit constant, and the width-dependent bundle is defined but not
yet inhabited**.  Session 50, 2026-12-19, branch
`research/506-s50-leanq37-20261219`, based on `origin/optimal-noisy` (tip
`6a2847b2`).  Exactly `epsilon = 1/20`; no other noise rate is considered.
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

Predecessors: [lean-506-guard-q36-506.md](lean-506-guard-q36-506.md) (the
small-`L` branch as one `Runs`) and its review
[lean-506-guard-q36-review-506.md](lean-506-guard-q36-review-506.md),
[lean-506-guard-q34-506.md](lean-506-guard-q34-506.md) (the large-`L`
branch as one `Runs`), [lean-506-guard-q33-506.md](lean-506-guard-q33-506.md)
(`GuardIn20`, `GateFacts`, `psiOK_small_iff`/`psiOK_big_iff`),
[lean-506-guard-q27-506.md](lean-506-guard-q27-506.md) (`SBw` and the
width-dependent address layout; the module is
`AssemblyP1/Noisy5BLGuardRAM27.lean`) and
[lean-506-guard-q25-506.md](lean-506-guard-q25-506.md) (the fixed-`SB`
obstruction `GuardIn20High.not_inhabited_at`).  The clean operational model
is that of `AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier: [verify_506_guard_q37.py](verify_506_guard_q37.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations rather than matching by substring, and rejects a
statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Re-parameterise `GuardIn20` to `SBw n L` and construct an inhabited state for every admissible `n, L` | **PARTIAL.** `Noisy5BLGuardRAM30` defines the width-dependent bundles `GuardInW` and `GuardIn20W` (all fields of `GuardIn`/`GuardIn20High` re-based at `SBw n L = Pw^2`), an explicit state `guardState` whose memory is a chain of regions, the 21 scratch-cell lemmas, the region lemmas at every data region, and `LayoutW`; `layoutW_facts` proves `LayoutW n L u` for every admissible `n, L`.  The inhabited-bundle theorem `exists_guardIn20W` is **NOT DONE**: assembling the 44-field record at `guardState` exceeds the elaboration budget (Section 2). |
| (2) Build the derived tables inside the guard in `O(nL)` | **NOT DONE.** They remain prepared inputs; Section 3 states exactly which. |
| (3) The exact E43 theorem with an explicit `C` | **DONE for the `GuardIn20` bundle.** `Noisy5BLGuardRAM31.e43_runs`: `e43Code = testL17; if L < 18 then smallCode else bigCode` computes exactly `psiOK` in at most `800008 * (nL + 1)` steps. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`):
`Noisy5BLGuardRAM30.readsVal_read`, `Noisy5BLGuardRAM30.mem_guardState`,
`Noisy5BLGuardRAM30.guardMem_reads`, `Noisy5BLGuardRAM30.guardMem_q`,
`Noisy5BLGuardRAM30.guardMem_scratch`, `Noisy5BLGuardRAM30.qOff_card` and
`Noisy5BLGuardRAM31.e43_runs` (plus the `#print` of the program
`Noisy5BLGuardRAM31.e43Code`).

## 1. The E43 runtime theorem (packet item 3)

`e43Code` is the `L`-conditional whole guard

```
def e43Code : Code := .seq (block testL17) (.branch rLt smallCode bigCode)
```

where `testL17` (q30) writes `1` into register `rLt` exactly when `L < 18`,
`smallCode` is the q36 small-`L` assembly and `bigCode` is the q34 large-`L`
assembly.  `e43_runs` proves, for `0 < n`, `0 < L`, `2 <= L`, `3 <= u`,
`6 <= u`, the strong gate `gate L u n`, the small gate
`gateSmall L (u + 34) n`, a state `st` with `GuardIn`, `GuardIn20` and
`SupIn`, `B2 = 2 * 56^(L-1)`, `1 < cb`, `6 <= gBase` and
`u + 34 < 2^width n L`:

```
∃ t K, Runs e43Code st t K ∧ K ≤ 800008 * (n * L + 1) ∧
  regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)
```

The constant is explicit and recomputed from the named parts:

| Part | Cost |
|---|---|
| sequence | `1` |
| `testL17` | `5` |
| branch dispatch | `1` |
| small branch (`smallCode_runs`, q36) | at most `200600 * (nL + 1)` |
| large branch (`bigCode_runs`, q34) | at most `800000 * (nL + 1)` |

so the total is `7 + K` with `K <= 800000 * (nL + 1)` on both sides of the
split, and `7 + 800000 (nL + 1) <= 800008 (nL + 1)` since `nL + 1 >= 1`.
The output is exactly `psiOK` because both branch theorems conclude
`regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)`.

What this is: the exact runtime statement of the guard `Psi_U'` in the clean
word-RAM model of `AssemblyP1/CleanRAMMachine.lean`, with one explicit `C`,
including the control dispatch, over the `GuardIn20` bundle.  What it is
not: it is not joined to the width-dependent inhabited bundle of
`Noisy5BLGuardRAM30` (the port of this chain from `SB` to `SBw` is not
done), so it does not by itself establish that the hypotheses are
inhabitable for every admissible `n, L`.  E43 stays OPEN as a milestone
item.

## 2. The width-dependent bundle (packet item 1)

The fixed base `SB = 2^100` of `GuardIn20`/`GuardIn20High` is not inhabitable
for every admissible `n, L`: at `n = 1`, `L = 2^100 - 1` the cell `SB + 3`
and the first letter accumulator `n L + 4` coincide, and `GuardIn20High`
demands two values of one cell
(`GuardIn20High.not_inhabited_at`, q25).  q27 proved the arithmetic that
`SBw n L = Pw n L ^ 2` avoids this (`SBw_ne_acc`) and that the high cells
`SBw + k`, `k < 32`, fit the word (`SBw_add_lt_width`), but not that the
bundle is inhabited.

This packet adds `AssemblyP1/Noisy5BLGuardRAM30.lean`:

* `GuardInW`: `GuardIn` field for field, with `SBw n L + k` in place of
  `SB + k` (19 fields: the scratch cells, the flat read and genome regions,
  the genome copy, the count table, the letter accumulators, the `(Q)`
  table and the address fits).
* `GuardIn20W`: `GuardInW` extended with the `(BND)` scratch cells
  `SBw + 8 .. SBw + 16` and the address layout of `GuardIn20High` (scratch
  region below the `(BND)` table).
* `guardState`: an explicit state whose memory is a chain of regions
  (`region b k f rest x = if b <= x and x < b + k then f (x - b) else rest x`):
  reads at `rb`, genome at `gb`, count table at `cb`, letter sums at
  `nL + 4`, squared sums at `nL + 8`, `(Q)` table at `qbase`, genome copy at
  `gBase`, and the scratch cells.  Its registers are `0 = n` and `1 = L`.
* The 21 scratch-cell lemmas `scratchVal_*`, the region value lemmas
  (`readsVal_read`, `genomeVal_genome`, `cntVal_cnt`, `sumVal_sum`,
  `sqVal_sq`, `gVal_genome`, `qOff_*`) and the address lemmas
  `guardMem_reads`, `guardMem_genome`, `guardMem_cnt`, `guardMem_sum`,
  `guardMem_sq`, `guardMem_q`, `guardMem_g`, `guardMem_scratch`.
* `LayoutW`: the numeric layout facts (38 fields), and the arithmetic
  bounds of the region layout (§3 of the module: `bndBaseW + 2 GB <= Pw^4`,
  `rbW + nL + L <= Pw^5`, `gbW + L <= Pw^5`, `qBaseW + 9 GQ <= Pw^2`,
  `gBaseW + 2 L <= Pw^2`).  `layoutW_facts` proves all 38 fields for every
  `GateFacts n L u` and `2 <= L`, using standalone width lemmas
  (`bndBaseW_lt_width`, `rbW_lt_width`, `gbW_lt_width`,
  `qBaseW_lt_width`, `gBaseW_lt_width` and the corresponding strict
  forms) that keep the `Pw`-unification in a small context.

The explicit layout used is `cb = 17`, `qbase = n L + 16`,
`gBase = n L + 16 + 9 GQ u` (the `(Q)` table and the genome copy above the
letter accumulators; the q27 layout put them below `SBw` but did not
separate them from each other), `bndBase = SBw + 32 + (nL + 16) + (2L + 32) +
(22 + 9 GQ u)`, `rb = bndBase + 2 GB L`, `gb = rb + n L`.

**What is missing.**  The inhabited-bundle theorem.  `LayoutW` is proven
(`layoutW_facts`), but assembling the `GuardIn20W` record at `guardState`
still exceeds the elaboration budget: Lean's `whnf`/`isDefEq` on the layout
terms repeatedly unfolds `SBw = Pw^2 = (2^W)^2`, and a single unification of
`A <= A + n L` with `A = bndBaseW n L u + 2 GB L` can time out.  The
inhabitation attempt is kept out of the tree; the module contains the
bundle, the memory and the layout.  The fixed-`SB` obstruction is resolved
at the level of the design (`SBw_ne_acc`) and of the definitions, but not
yet by a finished inhabitation proof.

## 3. The derived tables (packet item 2)

Not built.  Exactly these remain prepared inputs, as in q31/q33/q34/q36:
the flat read region `[rb, rb + nL)`, the genome region `[gb, gb + L)`, the
count table `[cb, cb + 4)`, the letter accumulators `[nL + 4, nL + 12)`,
the `(Q)` table `[qbase, qbase + 9 GQ u)`, the genome copy
`[gBase, gBase + L)` and the derived scratch constants at the high cells;
`B2 = 2 * 56^(L-1)` is an input, as in q28.

## 4. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model.  This packet proves the exact runtime statement for the
assembled guard with an explicit constant (`e43_runs`, Section 1) and
resolves the fixed-`SB` obstruction at the level of the bundle definitions
(Section 2), but the inhabited bundle and the derived tables are not
finished.  E43 stays OPEN as a milestone item.

STATUS: <<E43 stays OPEN as a milestone item: Noisy5BLGuardRAM31.e43_runs proves the exact runtime statement for the assembled guard, e43Code = testL17; branch smallCode bigCode, with an explicit C = 800008: from GuardIn20, GuardIn, SupIn and the strong gate at u, one run costs at most 800008 (nL + 1) steps and leaves exactly psiOK in outOK, combining smallCode_runs (200600 (nL + 1)) and bigCode_runs (800000 (nL + 1)) on the L <= 17 / 18 <= L split. It is not yet joined to an inhabited bundle: GuardInW/GuardIn20W at SBw n L = Pw^2 are defined in Noisy5BLGuardRAM30 with the region memory, its lemmas and the proven LayoutW (layoutW_facts), but the inhabitation theorem is not finished, and the derived tables remain prepared inputs.>>

## 5. What the verifier checks

[verify_506_guard_q37.py](verify_506_guard_q37.py) parses the sources
(comments stripped, whitespace normalised) and checks, with exact integer
arithmetic:

* the exact definition of `e43Code` and the exact declaration (binders and
  type) of `e43_runs`, compared whole-statement;
* the cost constant `C = 800008` parsed out of `e43_runs`, and the internal
  consistency `C >= 7 + max(cost of smallCode_runs, cost of bigCode_runs)`
  with the two branch costs parsed out of their own statements;
* the exact field lists of `GuardInW` and `GuardIn20W` (names and types, in
  order, `GuardIn20W` extending `GuardInW`), the exact definition of
  `guardMem` and the exact layout functions (`bndBaseW`, `rbW`, `gbW`,
  `cbW`, `qBaseW`, `gBaseW`);
* the exact signatures of the six registered `RAM30` endpoints;
* the exact ordered registration list of the `RAM30`/`RAM31` lines in
  `AssemblyP1.lean`, appended after the unchanged `RAM29` block;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in either module;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note, and the `STATUS` quote is the
  one in Section 4;
* a mutation suite (statement-level, cost, program, field-list and
  registration mutations) is rejected.

It checks no proof term; those are checked by `lake build --wfail`.

## Status

- **Done.** Packet item (3) for the `GuardIn20` bundle: `e43_runs` is the
  exact E43 runtime statement with `C = 800008`.  `lake build --wfail` is
  clean for `Noisy5BLGuardRAM30`, `Noisy5BLGuardRAM31` and `AssemblyP1`, and
  every new endpoint reports only subsets of
  `[propext, Classical.choice, Quot.sound]`.
- **Partial.** Packet item (1): the width-dependent bundles, the region
  memory, the scratch cells, the region lemmas, `LayoutW` and its
  inhabitation (`layoutW_facts`) are in `Noisy5BLGuardRAM30`; the
  inhabited-bundle theorem is not done.
- **Not done.** Packet item (2) (the derived tables remain prepared
  inputs).
- **Exact next step.** Assemble `GuardIn20W` and `SupIn` at `guardState`
  (the elaboration of the 44-field record is the blocker; the region
  lemmas, the scratch cells and the address fits are in the module, and the
  value-fit bounds for the accumulators and the `(Q)` table, not packaged
  there, follow from `letterSum_le`, `letterSqSum_le`, `groupLetterSum_le`,
  `groupLetterSqSum_le` and `qGroup_card`), and port the `(BND)`/`L`-conditional `Runs` chain from `SB`
  to `SBw` so that `e43_runs` applies to the inhabited bundle.

## Ledger

- **Question.** Can the guard be assembled into one `Runs` with an explicit
  `O(nL)` constant, and can the `SBw`-based guard bundle be inhabited for
  every admissible `n, L`?
- **Result.** The first is proved for the `GuardIn20` bundle:
  `e43_runs` with `C = 800008` (small branch `200600 (nL + 1)`, large
  branch `800000 (nL + 1)`, dispatch `7`).  The second is partial: the
  width-dependent bundles `GuardInW`/`GuardIn20W`, the region memory and
  its lemmas are defined and checked; the inhabitation theorem is not
  finished.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  `Noisy5BLGuardRAM30`, `Noisy5BLGuardRAM31` and `AssemblyP1`; the new
  endpoints report only subsets of
  `[propext, Classical.choice, Quot.sound]`), plus a structural,
  statement-level and mutation check of the parsed declarations in the
  verifier.  Not independently reviewed.
- **Assumptions.** Exactly `epsilon = 1/20`; for `e43_runs`: `0 < n`,
  `0 < L`, `2 <= L`, `3 <= u`, `6 <= u`, `gate L u n`,
  `gateSmall L (u + 34) n`, `GuardIn20`, `GuardIn`, `SupIn`,
  `B2 = 2 * 56^(L - 1)`, `1 < cb`, `6 <= gBase`,
  `u + 34 < 2^width n L`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM30.lean`,
  `AssemblyP1/Noisy5BLGuardRAM31.lean`, the registrations in
  `AssemblyP1.lean`, [verify_506_guard_q37.py](verify_506_guard_q37.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) Proving `LayoutW` field by field with `omega`
  after `simp only`: `omega` unfolds `SBw = Pw^2` and `Pw = 2^W` and loses
  the heartbeat budget even on `A <= A + n L`.  (b) `set`/`generalize` of the
  layout values inside the main proof: the field proofs then still carry the
  whole context, and `omega` fails on negated-conjunction goals once the
  context is large (measured with a bisect: the same goal is proved in a
  small context and fails in the full one).  (c) A `macro`-based scratch-cell
  walker with a recursive call: a macro cannot reference itself in its own
  quotation; an `elab` with a fuel-recursive loop is used instead.
- **Recommended next packet.** Assemble the inhabited `GuardIn20W` and
  `SupIn` at `guardState` (package the value-fit bounds above; the record
  elaboration is the blocker), and port the `(BND)`/`L`-conditional chain to
  `SBw` so that `e43_runs` applies to the inhabited bundle.
- **Branch and commit.** `research/506-s50-leanq37-20261219`, based on
  `origin/optimal-noisy` (`6a2847b2`).  Lean commits: `6caae848`
  (`Noisy5BLGuardRAM30`) and `d4d37f39` (`Noisy5BLGuardRAM31`,
  registrations).

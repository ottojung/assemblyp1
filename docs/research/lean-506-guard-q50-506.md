# The reduced bundle and the global E43 theorem (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM45.lean`; the input bundle is reduced to
`GuardIn20W0` (no `hAcc`, no `hQTab`), `b2Code` builds `B2`, `letterAccCode`
rebuilds the letter accumulators, `qTabCode` builds the `(Q)` table,
`preCodeW` refills the genome copy and the count table, and the global E43
theorem `e43_global_runsW` bounds the whole pipeline
`b2Code; letterAccCode; qTabCode; preCodeW; e43CodeW` by
`803542 * (nL + 1)` with the explicit total constant `C = 803542`.  E43
stays OPEN because `GuardIn20W0` still describes the algorithm's input
layout (scratch cells, registers, the read and genome memory), `hCnt`,
`hGMem` and the `B2` word fit are still bundle inputs, and no outer setup
program that writes the layout is formalized.**

Session 50, 2026-12-21, branch `research/506-s50-leanq50-20261221`
(based on `origin/optimal-noisy`, `a14a34a7` at creation; merged with
`origin/optimal-noisy` before the final push).  Exactly `epsilon = 1/20`;
no other noise rate is considered.  No milestone completion, `(GUARD)`,
Theorem SG/SP or general lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q49-506.md](lean-506-guard-q49-506.md) and its
review [lean-506-guard-q49-review-506.md](lean-506-guard-q49-review-506.md)
(PASS; the group body, group loop and concrete `(Q)` builder; E43 stays
OPEN), [lean-506-guard-q48-506.md](lean-506-guard-q48-506.md) and the
earlier q-notes.  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier: [verify_506_guard_q50.py](verify_506_guard_q50.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations, the programs and the costs instead of matching
substrings, and rejects a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) A reduced bundle without `hAcc`/`hQTab` | **Done for the two fields.**  `GuardIn20W0` repeats every field of `GuardIn20W` except `hAcc : AccMem ...` and `hQTab : QTabMem ...`; `GuardIn20W.toGuardIn20W0` and `GuardIn20W0.toGuardIn20W` convert in both directions, and `GuardIn20W0.of_mem_eq_at_two` transports it across a write at cell `2`. |
| (2) `b2Code`, the `(Q)` builder, `letterAccCode; preCodeW` | **Done.**  `b2Code` runs in `6 L + 11` and stores `B2 = 2 * 56^(L-1)` in cell `2`.  `letterAcc_reduced_runs` rebuilds `AccMem (letterSum rr) (letterSqSum rr)` from `GuardIn20W0` in `16 (nL) + 136 n + 105` steps.  `qTabCode_memEqExcept` builds `QTabMem` in `(16 L + 136) n + 96 GQ u + 55` steps and changes nothing outside the `(Q)` table and the count table.  `preCodeW` refills the genome copy and the count table in `30 L + 43` steps.  `guardIn20W_frame_of` then reassembles the full `GuardIn20W`. |
| (3) The global E43 theorem with an explicit total constant | **Done.**  `e43_global_runsW`: from `GuardIn20W0` and the `B2` word fit, `Runs (globalCode n L) st t K` with `K <= 803542 * (nL + 1)` and `outOK = psiOK`.  The proof's exact form is `K = 1 + Kpre + Kg` with `Kpre = 32 nL + 272 n + 96 GQ u + 36 L + 217` and `Kg <= 800008 (nL + 1)`; `pre_cost_bound` gives `Kpre <= 3533 (nL + 1)`. |
| (4) What must remain a prepared input | `GuardIn20W0` still contains the input layout: the scratch cells at `SBw n L + k`, the low cells `0, 1, 3, 4`, `regVal 0 = n`, `regVal 1 = L`, the read family, the genome copy (`hGMem`), the count table (`hCnt`) and the arithmetic width fields.  The `B2` word fit `2 * 56^(L-1) < 2^width` is an explicit hypothesis (`b2_lt_width` discharges it for `L <= 17`).  No setup program turning the raw input into this layout is formalized, so E43 stays OPEN. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `GuardIn20W0`, `GuardIn20W0.toGuardIn20W`,
`GuardIn20W0.of_mem_eq_at_two`, `qBody_memEqExcept`, `qTabLoop_aux_frame`,
`qTabCode_memEqExcept`, `guardIn20W_frame_of`, `zeroAll_reduced_runs`,
`letterAcc_reduced_runs`, `e43_global_runsW`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM45.lean`:

* **The reduced bundle.**  `GuardIn20W0` is `GuardIn20W` without the two
  derived-table fields.  The conversions are field-for-field records, and
  `GuardIn20W0.of_mem_eq_at_two` is the transport across a memory write at
  cell `2` (no field reads cell `2`).
* **The `(Q)` builder's frame.**  `qBody_memEqExcept` composes the frames of
  `qPreCode_runs` and `qReadAdv_runs`; `qTabLoop_aux_frame` is the induction
  of `qTabLoop_aux` with the frame carried as an extra conjunct;
  `qTabCode_memEqExcept` composes the loads, the arithmetic, the zeroing
  and the loop into `MemEqExcept s t (table ∪ count table)` and also
  records that `rL` and `rN` are preserved.
* **The reduced letter pass.**  `zeroAll_reduced_runs` is `zeroAll_runs`
  from `GuardIn20W0` (`hAcc`/`hQTab` are not read by the zeroing), and
  `letterAcc_reduced_runs` is `letterAcc_runs` from `GuardIn20W0`: the frame
  is stated outside the accumulator region as well, because without an
  input `hAcc` the old accumulator contents cannot be compared; the
  accumulators themselves are rebuilt from the reads.
* **The reassembly.**  `guardIn20W_frame_of` takes the reduced bundle, a
  frame that avoids the `gBase`, count-table, accumulator and `(Q)`-table
  regions, and the `GMem`, count table, `AccMem` and `QTabMem` produced by
  the passes; it returns the full `GuardIn20W`.
* **The global theorem.**  `preCode n L` is
  `(b2Code; letterAccCode); (qTabCode; preCodeW)` and
  `globalCode n L = preCode; e43CodeW`.  `e43_global_runsW` runs
  `b2Code`, transports the bundle across cell `2`, runs the reduced letter
  pass, the `(Q)` builder and the genome pass, reassembles `GuardIn20W` and
  `SupIn`, applies `e43_after_pre_runs`, and bounds the total by
  `803542 (nL + 1)` with `pre_cost_bound`
  (`32 nL + 272 n + 96 GQ u + 36 L + 217 <= 3533 (nL + 1)`, using
  `u <= n` from `GateFacts`).

The order is `b2Code; letterAccCode; qTabCode; preCodeW` rather than
`b2Code; qTabCode; letterAccCode; preCodeW`: the letter pass does not need
the `(Q)` table, and the `(Q)` builder zeroes the count table, so it must
run before the final `preCodeW`.  The packet's item (2) is therefore
realized with the two middle passes exchanged; both are run exactly once.

## 2. What remains, and why

* **The outer setup.**  `GuardIn20W0` is still a record about an already
  laid-out memory.  The scratch cells, the low cells and the registers are
  written by no program in this development; `guardState` is only an
  explicit inhabitant.  Until a setup program establishes `GuardIn20W0`
  from the raw input, E43 is not a closed runtime statement for `Psi_U'`.
* **`hCnt`, `hGMem` and the `B2` fit.**  The reduced bundle still carries
  the count table and the genome copy (the pipeline rebuilds both, so a
  later packet can drop them), and `e43_global_runsW` takes
  `2 * 56^(L-1) < 2^width` as a hypothesis (`b2_lt_width` gives it for
  `L <= 17`).
* **The gate parameters.**  `GateFacts n L u`, the concrete `LayoutW` and
  `gate L u n = true` are arithmetic inputs, as in the q49 endpoints.

This is formalization work, not a mathematical obstruction.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet
proves the global composition theorem for the pipeline that builds `B2`,
the letter accumulators, the `(Q)` table, the genome copy and the count
table before the guard, with the explicit total constant `C = 803542`, but
the bundle's input layout (and the outer setup program) is still prepared,
so the milestone item remains open.

STATUS: <<E43 stays OPEN: Noisy5BLGuardRAM45 proves the reduced bundle GuardIn20W0 (no hAcc/hQTab), b2Code (6L+11), letterAcc_reduced_runs (16(nL)+136n+105), qTabCode_memEqExcept ((16L+136)n+96GQ u+55, with its memory frame), guardIn20W_frame_of and the global e43_global_runsW with C = 803542, but the input layout (scratch cells, registers, reads, genome, hCnt/hGMem) and the B2 word fit remain prepared inputs and no outer setup program is formalized.>>

## 4. What the verifier checks

[verify_506_guard_q50.py](verify_506_guard_q50.py) parses the source
(comments stripped, whitespace normalised) and checks by exact comparison
of the normalised text:

* the exact whole-statement declarations of every declaration of
  `Noisy5BLGuardRAM45` (binders and type up to the proof), with a
  completeness check that rejects a new unpinned declaration of any form;
* the exact program bodies of `preCode` and `globalCode`;
* the exact cost expressions parsed out of the `Runs` statements of
  `zeroAll_reduced_runs` (`73`), `letterAcc_reduced_runs`
  (`16 * (n * L) + 136 * n + 105`) and `qTabCode_memEqExcept`
  (`(16 * L + 136) * n + 96 * GQ u + 55`), and the explicit constant
  `803542 * (n * L + 1)` in the statement of `e43_global_runsW`;
* no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in the module;
* the exact ordered registration list of the `RAM45` lines in
  `AssemblyP1.lean` and the import of the module;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note's Section 3, the `STATUS` quote
  is the one in Section 3 and the label is still `OPEN`;
* the note still marks the remaining prepared inputs as not done and its
  opening status still says E43 stays OPEN;
* a mutation suite (statement, cost, program, registration, gap-map and
  note mutations) is rejected.

It checks no proof term; those are checked by the build.

## 5. Build and environment

The reference prefix `/home/lubko/ap1-506/check` stops at
`Noisy5BLGuardRAM21`.  In this session I copied `.lake/build` and the
config into my own worktree, symlinked the read-only `.lake/packages`, and
built the missing prefix in dependency order, one module per Lake
invocation with `LEAN_NUM_THREADS=1` and `LAKE_JOBS=1`, from
`Noisy5BLGuardRAM22` to `Noisy5BLGuardRAM44`.  `Noisy5BLGuardRAM45` was
then built with `lake build ... --wfail`: the only warning is the
pre-existing unused-variable warning of the replayed
`Noisy5BLGuardRAM43` (not modified by this packet), and the module itself
is warning-free.  The library root `AssemblyP1.lean` (including the ten
`RAM45` registrations) builds successfully (10096 jobs), and every
registered endpoint reports exactly
`[propext, Classical.choice, Quot.sound]`.

## Ledger

- **Question.** Can the last two prepared table inputs `hAcc` and `hQTab`
  be removed from the guard bundle, the `B2`/`(Q)`/letter/genome
  preprocessings be composed, and the global E43 theorem be proved with an
  explicit total constant?
- **Result.** Yes for the composition: `GuardIn20W0` (no `hAcc`/`hQTab`),
  `b2Code` (`6L+11`), `letterAcc_reduced_runs`
  (`16(nL)+136n+105`), `qTabCode_memEqExcept`
  (`(16L+136)n+96GQ u+55` plus its frame), `guardIn20W_frame_of` and
  `e43_global_runsW` with `C = 803542` are kernel-checked.  E43 stays OPEN
  because the input layout and the outer setup program remain.
- **Epistemic class.** Kernel-checked Lean for `Noisy5BLGuardRAM45`
  (built against a locally built prefix; warning-free apart from the
  pre-existing RAM43 warning; every registered endpoint reports exactly
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  statement-level check of the parsed declarations in the verifier.  Not
  reviewed in this packet.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).  In the
  assembled statements the concrete layout `LayoutW n L u`, the gate facts
  `GateFacts n L u`, `gate L u n = true`, and the `B2` word fit.
- **Evidence.** [Noisy5BLGuardRAM45.lean](../../AssemblyP1/Noisy5BLGuardRAM45.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q50.py](verify_506_guard_q50.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) A single composite frame with only the
  `gBase` and count-table exceptions is false: the `(Q)` builder writes the
  table, so the table region must be an explicit exception of the composite
  frame.  (b) `omega` (and then `nlinarith`) could not prove the final cost
  bound in the large local context; `pre_cost_bound` isolates it in a small
  context, and the total is finished with explicit `Nat.add_le_add` and
  `ring` steps.  (c) The first reassembly omitted the extra `(Q)`-table
  exception and the `(Q)`-table preservation through the letter pass.
- **Recommended next packet.** Formalize the outer setup program that
  writes `GuardIn20W0`'s layout from the raw input, drop `hCnt`/`hGMem`
  from the reduced bundle (both are rebuilt), and discharge the `B2` word
  fit (or restrict to the `L <= 17` branch where `b2_lt_width` applies).
- **Branch and commit.** `research/506-s50-leanq50-20261221`, based on
  `origin/optimal-noisy` (`a14a34a7` at creation, merged with
  `origin/optimal-noisy` before the final push).

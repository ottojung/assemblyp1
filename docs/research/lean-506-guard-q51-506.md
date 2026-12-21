# The outer setup, part 1: `SBw` from `n` and `L` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM46.lean`; it formalizes the first part of the
outer setup program: `powCode` computes the layout base
`SBw n L = Pw n L ^ 2` from `n` and `L` in
`11 * Nat.log 2 (n*L+L+2) + 36` steps, and it proves that the `B2` word fit
`2 * 56^(L-1) < 2^width` is false in general - even for gate-admissible
parameters - so `L <= 17` is the only proved discharge.  E43 stays OPEN: the sixteen scratch cells at `SBw n L + k` are not yet
written by any program, and the input layout (registers, reads, genome,
`hCnt`/`hGMem`) and the `B2` word fit remain prepared inputs.**

Session 51, 2026-12-21, branch `research/506-s50-leanq51-20261221` (based on
`origin/optimal-noisy`, `f999ccd5`).  Exactly `epsilon = 1/20`; no other
noise rate is considered.  No milestone completion, `(GUARD)`, Theorem SG/SP
or general lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q50-506.md](lean-506-guard-q50-506.md) and its
review [lean-506-guard-q50-review-506.md](lean-506-guard-q50-review-506.md)
(PASS; the reduced bundle `GuardIn20W0`, the `(Q)` builder, the reduced
letter pass, `guardIn20W_frame_of` and `e43_global_runsW` with
`C = 803542`; E43 stays OPEN), and the earlier q-notes.

Companion finite verifier: [verify_506_guard_q51.py](verify_506_guard_q51.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations, the programs and the costs instead of matching
substrings, and rejects a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) The outer setup program | **Partly done.**  `powCode = powSetup; powLoop; powFinish` computes the layout base `SBw n L = Pw n L ^ 2` from `n` and `L` (`powCode_runs`, cost `11 * Nat.log 2 (n*L+L+2) + 36`, preserving `n`, `L` and the memory).  The sixteen scratch cells at `SBw n L + k` are **not** written yet; no complete setup from the raw input is formalized. |
| (2) Drop `hCnt`/`hGMem` from the bundle | **Not done.**  `GuardIn20W0` (`Noisy5BLGuardRAM45`) still carries `hCnt : CntMem ...` and `hGMem : GMem ...`; removing them needs the early passes (`letterAccCode`, `qTabCode`) reproved from the smaller bundle, which this packet does not do. |
| (3) The `B2` word fit | **No general discharge exists.**  `b2_fit_fails` proves `¬ (2 * 56 ^ (40 - 1) < 2 ^ width 2 40)` and `b2_fit_fails_gated` proves that even some `GateFacts n L u` triples have `¬ (2 * 56 ^ (L - 1) < 2 ^ width n L)`, so the fit is not a consequence of the gate either; `b2_lt_width` (`Noisy5BLGuardRAM15`) proves it for `L <= 17`, and that is the only proved branch. |
| (4) What must remain a prepared input | The scratch cells `SBw n L + k`, the registers, the read family, the genome copy, the count table, and the `B2` word fit; see Section 2. E43 stays OPEN. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `powLoop_runs`, `powSetup_runs`, `powFinish_runs`,
`powCode_runs`, `b2_fit_fails`, `b2_fit_fails_gated`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM46.lean`, in the clean word-RAM of
`AssemblyP1/CleanRAMMachine.lean`:

* **The doubling loop** (`powLoop_runs`).  With `m + m < 2^w` and
  `1 < 2^w`, from `p = 2^i`, flag `(2^i <= m)` and
  `2^(i+j) <= m < 2^(i+j+1)`, the loop `powLoop` runs `11 j + 10` steps and
  leaves `p = 2^(i+j)` and the flag cleared.  The loop always performs one
  final iteration that observes `2p > m` without changing `p`; the cost
  `11 j + 10` counts it.
* **The setup block** (`powSetup_runs`).  From `n` in register `rN = 0` and
  `L` in `rL = 1`, the eight instructions write `m = n*L + L + 2`,
  `m + 1`, `p = 1` and the flag `1` in `17` steps, preserving `n`, `L` and
  the memory.
* **The finish block** (`powFinish_runs`).  From `p` with
  `p * 256 = Pw n L`, the three instructions write `Pw = 256 p` and
  `SBw = Pw * Pw`, in `7` steps.
* **The whole computation** (`powCode_runs`).  Under `GateFacts n L u` and
  `2 <= L`, from `n` and `L` in registers `0` and `1`, `powCode` runs in
  `11 * Nat.log 2 (n*L+L+2) + 36` steps, leaves `Pw n L` and `SBw n L` in
  its registers, preserves registers `0` and `1`, and leaves the memory
  unchanged.  Since `Nat.log 2 (n*L+L+2) + 8 = W n L`, this is
  `O(log(nL))` steps, hence `O(nL)`.
* **The `B2` word fit is not free** (`b2_fit_fails`):
  `¬ (2 * 56 ^ (40 - 1) < 2 ^ width 2 40)`, because `width 2 40 = 224`
  while `2 * 56^39 > 2^224`.  Even with the gate facts it can fail
  (`b2_fit_fails_gated`): at `n = 10^7 * 200 * 14`, `L = 200`, `u = 3` the
  gate facts hold (`n` is the gate's minimum
  `10^7 * L * (u + ceilLog2 L + 3)`), the width is `800` bits and
  `2 * 56^199 > 2^800`.  The fit can only be assumed or proved on a
  restricted range (`L <= 17` via `b2_lt_width`).

The computation is exactly the address base of the layout:
`SBw n L = Pw n L ^ 2` and `Pw n L = 2 ^ W n L` with
`W n L = Nat.log 2 (n*L+L+2) + 8`; the program finds the largest power of
two `p <= m` by doubling, multiplies by `256 = 2^8`, and squares.

## 2. What remains, and why

* **The scratch-cell writes.**  `GuardIn20W0` requires sixteen high cells
  `SBw n L + k` (`k in {0,1,2,3,4,5,7,8,9,10,11,12,13,14,15,16}`) with the
  values `cb, gBase, qbase, nL+4, nL+8, u+2, 1, bndBase, 3481 L, 59 L,
  bT L u, bDen n L, GB L, 0, 1, L` and registers `0 = n`, `1 = L`.  The
  base `SBw` is now computable in-program, but the store phase (sixteen
  computed values and their word fits) is not yet formalized.
* **`hCnt`, `hGMem`.**  They are still fields of the reduced bundle.  The
  pipeline rebuilds both (`preCodeW`), but the early passes are stated over
  the full `GuardIn20W`, so dropping them requires reproving those passes
  from the smaller bundle.
* **The `B2` word fit.**  It cannot be discharged in general
  (`b2_fit_fails`), not even under the gate (`b2_fit_fails_gated`); only
  the `L <= 17` branch is proved (`b2_lt_width`).
* **The gate parameters.**  `GateFacts n L u` and `gate L u n = true` are
  arithmetic inputs, as in the q49 endpoints.

This is formalization work, not a mathematical obstruction.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet
proves the first part of the outer setup (the layout base `SBw` from `n`
and `L`, `O(log(nL))` steps) on top of q50's global pipeline theorem with
`C = 803542`, but the scratch-cell writes and the input layout remain
prepared, so the milestone item remains open.

STATUS: <<E43 stays OPEN: Noisy5BLGuardRAM45 proves the reduced bundle GuardIn20W0 (no hAcc/hQTab), b2Code (6L+11), letterAcc_reduced_runs (16(nL)+136n+105), qTabCode_memEqExcept ((16L+136)n+96GQ u+55, with its memory frame), guardIn20W_frame_of and the global e43_global_runsW with C = 803542; Noisy5BLGuardRAM46 adds powCode, computing SBw n L = Pw n L ^ 2 from n and L in 11 * Nat.log 2 (n * L + L + 2) + 36 steps, and proves the B2 word fit is false in general and even for some gate-admissible parameters (b2_fit_fails, b2_fit_fails_gated), but the sixteen scratch cells at SBw n L + k are not yet written by any program, the input layout (registers, reads, genome, hCnt/hGMem) and the B2 word fit remain prepared inputs, and no complete outer setup program is formalized.>>

## 4. What the verifier checks

[verify_506_guard_q51.py](verify_506_guard_q51.py) parses the source
(comments stripped, whitespace normalised) and checks by exact comparison
of the normalised text:

* the exact whole-statement declarations of every declaration of
  `Noisy5BLGuardRAM46` (binders and type up to the proof for theorems, the
  whole body for definitions), with a completeness check that rejects a new
  unpinned declaration of any form and a duplicate-name check;
* the exact program bodies of `powSetup`, `powBody`, `powLoop`,
  `powFinish` and `powCode`;
* the exact cost expressions parsed out of the `Runs` statements of
  `powLoop_runs` (`11 * j + 10`), `powSetup_runs` (`17`),
  `powFinish_runs` (`7`) and `powCode_runs`
  (`11 * Nat.log 2 (n * L + L + 2) + 36`);
* the exact statement of `b2_fit_fails` with its two numerals `40` and `2`;
* no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in the module;
* the exact ordered registration list of the `RAM46` lines in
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
rebuilt the missing prefix in dependency order, one module per Lake
invocation with `LEAN_NUM_THREADS=1` and `LAKE_JOBS=1`, from
`Noisy5BLGuardRAM22` to `Noisy5BLGuardRAM45` (the first `RAM22` attempt was
killed by the shared machine's memory pressure and was retried
successfully).  `Noisy5BLGuardRAM46` then built, the library root
`AssemblyP1` builds (`10097` jobs), and every registered `RAM46` endpoint
reports only axioms among `[propext, Classical.choice, Quot.sound]`
(`powLoop_runs`, `powSetup_runs`, `powFinish_runs` and `powCode_runs` report
exactly that set; `b2_fit_fails` and `b2_fit_fails_gated` report exactly
`[propext]`).  `lake build
... --wfail` reports only the pre-existing unused-variable warning of the
already reviewed `Noisy5BLGuardRAM43`; the new module itself is
warning-free.

## Ledger

- **Question.** Can the outer setup program that writes `GuardIn20W0`'s
  layout from the raw input be formalized, can `hCnt`/`hGMem` be dropped,
  and can the `B2` word fit be discharged?
- **Result.** Partly.  The layout base is now computed in-program:
  `powCode_runs` gives `SBw n L = Pw n L ^ 2` from `n` and `L` in
  `11 * Nat.log 2 (n*L+L+2) + 36` steps, preserving `n`, `L` and the
  memory.  The `B2` word fit is proved **not** to be a general consequence
  (`b2_fit_fails`), not even under the gate (`b2_fit_fails_gated`), so the
  `L <= 17` branch (`b2_lt_width`) is the only proved discharge.  The scratch-cell writes, the removal of
  `hCnt`/`hGMem` and the complete outer setup are not done; E43 stays
  OPEN.
- **Epistemic class.** Kernel-checked Lean for `Noisy5BLGuardRAM46`
  (built against a locally rebuilt prefix; the module is warning-free;
  every registered endpoint reports only axioms among
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  statement-level check of the parsed declarations in the verifier.  Not
  reviewed in this packet.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); in the
  assembled statements `GateFacts n L u` and `2 <= L`; the `B2` word fit
  remains an assumption of `e43_global_runsW`.
- **Evidence.** [Noisy5BLGuardRAM46.lean](../../AssemblyP1/Noisy5BLGuardRAM46.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q51.py](verify_506_guard_q51.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) Stating `powCode_runs` for an arbitrary
  `State w` made elaboration time out, because unifying the arithmetic
  bound `2 ^ width n L` with `2 ^ w` is expensive; the statement is at
  `State (width n L)`, like the rest of the guard development.  (b)
  Destructuring a seven-conjunct `Exists` (`obtain` on `powSetup_runs`'s
  old statement) timed out; the helper theorems now conclude about
  `execBlock` and are projected instead.  (c) `decide` on
  `CodeWritesOnly ∅ powCode` does not synthesize a `Decidable` instance and
  is too expensive; a `NoStore` predicate with an induction over `Runs`
  replaces it.  (d) The first `RAM22` build was killed by the shared
  machine's memory pressure.
- **Recommended next packet.** Formalize the scratch-cell store phase on
  top of `powCode_runs` (the sixteen high cells and the registers), then
  drop `hCnt`/`hGMem` from the reduced bundle by reproving the early passes
  from the smaller bundle, and keep the `B2` word fit restricted to
  `L <= 17`.
- **Branch and commit.** `research/506-s50-leanq51-20261221`, based on
  `origin/optimal-noisy` (`f999ccd5`).

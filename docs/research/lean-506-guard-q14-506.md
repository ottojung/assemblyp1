# Operational word-RAM refinement of the guard's gate test (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM4.lean`, partial stage refinement**
(independently reviewed in
[lean-506-guard-q14-review-506.md](lean-506-guard-q14-review-506.md);
E43 remains OPEN). Session 50, 2026-12-16, branch
`research/506-s50-leanq14-20261216`, based on
`origin/research/506-s50-leanq13chk-20261216` (tip `77fa3f0a`) and merged
with `origin/optimal-noisy` (`3fb451f3`). Exactly `epsilon = 1/20`; no
other noise rate is considered. No milestone completion, `(GUARD)`,
Theorem SG/SP, whole-guard runtime theorem or general lower bound is
claimed, and **E43 remains OPEN** (Section 2).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q13-506.md](lean-506-guard-q13-506.md)
(primitivity stage `primCode_runs`) and its
[review](lean-506-guard-q13-review-506.md) (PASS with repairs R1-R4),
[lean-506-guard-q12-506.md](lean-506-guard-q12-506.md) (the
`(V)`/`(UM)` stage `vumCode_runs` 525),
[lean-506-guard-q11-506.md](lean-506-guard-q11-506.md) and
[lean-506-guard-q9-506.md](lean-506-guard-q9-506.md) (the letter pass,
`(U')`, and the corrected accounting charges for the uncovered stages).
The clean operational model and building blocks are those of
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`),
`AssemblyP1/CleanRAMRegisterFrame.lean` (`preserves`, `run_frame`) and
`AssemblyP1/CleanRAMSparseAccum.lean` (`regVal`, `at_put_same`,
`at_put_other`, `get_of_regVal`), with the instruction helpers
`imm_val`, `bin_add_val`, `bin_sub_val`, `bin_lt_val`,
`execBlock_take_drop`, `mem_execBlock_of_all`, `regVal_execBlock_of_preserves`
from `AssemblyP1/Noisy5BLGuardRAM2.lean`.

Companion finite verifier:
[verify_506_guard_q14.py](verify_506_guard_q14.py) (standard library only;
exact integer arithmetic; exhaustive small grids and a fixed deterministic
sample; no randomness).

## 0. Result

This packet refines the gate test, the first conjunct of `psiOK`.

| Packet item | State in this note |
|---|---|
| (1) `(Q)` at cost `16u+64` | **NOT DONE**: `(Q)` still has only the q9 accounting charge (`16u+64`, a charge, not a proved `Runs` cost). |
| (2) `(BND)` at cost `64(nL)+64L^2+64` | **NOT DONE**: still only the q9 accounting charge. |
| (3) the gate test as a fixed `Code` with its `Runs` derivation | **PROVED**: `gateCode` (a 16-instruction setup block, a 4-instruction ceil-halving body in one loop, a 6-instruction finish block) with `gateCode_runs`, cost `K = 10 * Nat.clog 2 L + 49 <= 10 * (n * L) + 49`, output register `rOK = (if gate L u n then 1 else 0)`. `gate_iff_fails` proves the four register comparisons equivalent to `gate L u n` without overflow. |
| (4) the `(S)` branch | **NOT DONE**. |
| (5) short-circuit assembly with `(U')`, `(V)`/`(UM)` and primitivity | **NOT DONE**. |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only
`[propext, Classical.choice, Quot.sound]`): `gate_iff_fails`,
`clogLoop_runs`, `gateCode_runs`. Supporting module-checked (not separately
registered) endpoints include `s_le_iff`, `ite_one_eq_zero`,
`execBlock_succ`, `regVal_carry`, `runs_frame_val`, `clogLoop_preserves`,
`bin_div_val`, `mov_val`, `gateSetup_runs` (with the `GateInv` bundle),
`clogBody_step` (with the `ClogInv` invariant), `finish_value` and
`gateFinish_runs`.

## 1. The gate and the fixed program

**The decision.** `AssemblyP1.Noisy5BLGuardPsi.gate L u n` is
`decide (10^7 * L * (u + ceilLog2 L + 3) <= n)` with
`ceilLog2 L = Nat.clog 2 L` (`ClogL2`), the first conjunct of `psiOK`
(`psiOK = gate L u n && ...`, `Noisy5BLGuardExact.lean`). The gate is not an
arithmetic identity: it is the guard's own precondition on the input size.

**Why the program does not evaluate the product.** The product
`10^7 * L * (u + clog 2 L + 3)` can exceed `2^w` even when all of `n`, `L`,
`u` fit in a word, so a modular multiplication followed by one comparison
could be wrong. The program instead decides the equivalent chain, using
only exact divisions and saturated subtractions:

* `10^7 * L * s <= n  <->  L * s <= q` with `q = n / 10^7`
  (`Nat.le_div_iff_mul_le`, `10^7 > 0`);
* `L * s <= q  <->  L <= q  and  s <= q / L` (for `L > 0`; forward: `s >= 1`;
  backward: `L * (q/L) <= q` by `Nat.div_mul_le_self`);
* `s <= d` with `s = u + c + 3`, `d = q / L`:
  `s_le_iff` proves `u + c + 3 <= d <-> d >= 3  and  u <= d - 3  and
  c <= d - 3 - u` (the three truncated comparisons, `omega`).

Every division is `CleanRAMArithmetic.div_exact` (division by a nonzero word
is the exact `Nat` division) and every subtraction is
`CleanRAMArithmetic.sub_exact` (saturated at zero, `if a < b then 0 else a-b`),
so no intermediate wraps: `q <= n`, `d <= q`, and the subtractions are guarded
by the comparisons that precede them. The equivalence is a statement about all
`Nat` inputs, not only those with a small product.

**The program.** `gateCode` is the fixed `Code`
`.seq (block gateSetup) (.seq clogLoop (block gateFinish))`.

* `gateSetup` (16 instructions): constants `10^7, 3, 2, 1, 0` and `rOK = 0`;
  `q := n / 10^7`; `b1 := (q < L)`; `d := q / L`; `b2 := (d < 3)`;
  `e := d - 3`; `b3 := (e < u)`; `f := e - u`; `x := L`; `c := 0`;
  `cond := (1 < x)`.
* `clogLoop` = `.loop rCond (block clogBody)` with `clogBody` (4):
  `tmp := x + 1`, `x := tmp / 2`, `c := c + 1`, `cond := (1 < x)`.
  The invariant `ClogInv` is `c + Nat.clog 2 x = T`, `x >= 1`, the constants
  intact and `cond = (1 < x)`; the step is `Nat.clog_of_two_le`
  (`clog 2 x = clog 2 ((x+1)/2) + 1` for `x >= 2`), and `(x+1)/2 < x`
  terminates.
* `gateFinish` (6): `b4 := (f < c)`; `bad := (0 < b1+b2+b3+b4)`;
  `ok := 1 - bad`. `finish_value` proves this is `1` exactly when all four
  failure bits are zero.

Registers: `rN = 0`, `rL = 1`, `rU = 2` are inputs, `rOK = 3` is the output;
the other 20 registers are internal. As with the earlier stages, the guard
stages reuse registers, so the assembled guard must re-establish them
between stages; this stage is a separate `Code`, not an assembly.

## 2. Runtime

What is refined operationally, with an exact `Runs` derivation:
`gateCode_runs` gives `Runs gateCode s t K` with
`K = 10 * Nat.clog 2 L + 49 <= 10 * (n * L) + 49` for `n >= 1`, `L >= 2`,
at word width `width n L`, from `regVal s rN = n`, `regVal s rL = L`,
`regVal s rU = u`. The bound is `O(log L)`, hence `O(nL)` for `n >= 1`:
`Nat.clog 2 L <= L <= n * L` (`Nat.clog_le_of_le_pow`, `L <= 2^L`).

The accounting inside the proof: setup `2*16+1 = 33`; the loop is
`10 * clog 2 L + 1` (nine for the body, one dispatch per iteration plus the
final dispatch); finish `2*6+1 = 13`; two `seq` dispatches add `2`:
`33 + (10 c + 1) + 13 + 2 = 10 c + 49`.

What remains: primitivity is refined (q13, cost `64(nL)+64`); `(U')` and the
letter pass are refined (q9, `<= 256(nL)+64`); `(V)`/`(UM)` are refined (q12,
`vumCode_runs` 525). Still not refined: `(Q)` at the q9 accounting charge
`16u+64`, `(BND)` at the q9 charge `64(nL)+64L^2+64`, the `(S)` branch, and
the short-circuit assembly of `psiOK` combining the stage bits (with the
register re-establishment between stages).

STATUS: <<E43 stays OPEN: this packet refines the gate test (`gateCode_runs`, cost `10 * clog 2 L + 49 <= 10 * (n L) + 49`, decision bit `gate L u n`) with `gate_iff_fails`, while the earlier q13 primitivity stage remains the audited `primCode_runs` (cost at most `64 (n L) + 64`, decision bit `primOK`); `(Q)`, `(BND)`, the `(S)` branch and the short-circuit assembly of the whole guard `psiOK` are still not refined, so the whole-guard `O(nL)` runtime is not proved. The gate stage of this packet is not yet independently audited.>>

## 3. What the verifier checks

[verify_506_guard_q14.py](verify_506_guard_q14.py) parses `gateSetup`
(16), `clogBody` (4) and `gateFinish` (6) from the module, checks the lengths,
that every register index is a `Fin 32` register, that the register table has
no duplicate index and that only modelled instructions and operations are
used; recomputes the block costs (`2k+1`), the exact whole cost
`10 * clog2 L + 49` and the bound `<= 10 * (n L) + 49` for `L = 2..299` and
several `n`; checks `gate_iff_fails` exactly (with `Nat` truncated
subtraction modeled explicitly, not from the Lean proof) on an exhaustive
box of 9160 cases including `n` around `k * 10^7`, and simulates the whole
`gateCode` tree exactly (registers, mod-`2^32` word arithmetic, control
flow, dispatch and step count) on 804 deterministic inputs, checking the
decision against `gate L u n`, the step count against
`10 * clog2 L + 49` and the loop against exactly `clog2 L` iterations. The
grid contains both accepting and rejecting inputs: for `L` in
`2, 3, 4, 5, 7, 16, 17` and `u` in `0, 1` it includes the gate threshold
`10^7 * L * (u + clog2 L + 3)` and its two neighbours (when they fit in 32
bits), so both branches of the decision bit are exercised. It reports
`OK: 14072 checks passed (arithmetic cases: 9160, simulated inputs: 804)`.
Its limits are honest: it reconstructs the tree from the Lean definitions
(it does not extract it), and it checks no proof term - the build does. It is
not a proof of the general theorem, which is `gateCode_runs`.

## Ledger

- **Question.** Does the guard `Psi_U'` of #506 milestone 3 have an
  operational worst-case `O(nL)` word-RAM runtime in the clean cost model
  (E43), and can the gate test be refined as a fixed program?
- **Result.** Partial, gate stage complete. `gateCode_runs` is a real
  `Runs` of a fixed 26-instruction program with one loop, cost
  `10 * clog 2 L + 49 <= 10 * (n L) + 49`, output bit `gate L u n`;
  `gate_iff_fails` proves the overflow-free comparison chain equivalent to
  the gate. `(Q)`, `(BND)`, `(S)` and the assembly are not refined, so E43
  stays OPEN.
- **Epistemic class.** Kernel-checked Lean for the arithmetic equivalence
  and the `Runs` derivation (`lake build --wfail` clean for the module and
  for `AssemblyP1`; registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`), plus an exact finite
  simulation of the program and of the comparison chain in the verifier.
  Independently reviewed in
  [lean-506-guard-q14-review-506.md](lean-506-guard-q14-review-506.md)
  (PASS with repairs, E43 still OPEN).
- **Assumptions.** Exactly `epsilon = 1/20` (the stage is combinatorial and
  does not use the noise rate); `n >= 1`, `L >= 2`; word width `width n L`;
  `regVal s rN = n`, `regVal s rL = L`, `regVal s rU = u`. The gate
  predicate itself is not assumed: the program decides it.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM4.lean`; `AssemblyP1.lean`
  registration; [verify_506_guard_q14.py](verify_506_guard_q14.py)
  (`OK: 13944 checks passed`); [m2-gap-map-506.md](m2-gap-map-506.md) entry
  E43; `python3 docs/research/verify_506_m2_gap_map.py` (`OK`);
  `python3 scripts/check-research-docs.py` (pass).
- **Failed approaches.** (1) A naive plan evaluating
  `10^7 * L * (u + clog 2 L + 3)` in one register and comparing to `n` is
  unsound: the product need not fit in a word even when `n`, `L`, `u` do,
  and `CleanRAMArithmetic.mul` is modular. The equivalence chain with
  divisions and guarded subtractions avoids any overflow hypothesis.
  (2) Computing `clog 2 L` as `log2 (L-1) + 1` or by `x := x/2` is wrong for
  non-powers of two (`x := x/2` counts `floor`, not `ceil`); the ceil-halving
  `x := (x+1)/2` matches `Nat.clog_of_two_le` exactly. (3) `x - x/2` as a
  ceil-halving step needs the identity `x - x/2 = (x+1)/2`, whose first
  proof by rewriting `x = 2*(x/2) + x%2` rewrote `x` inside `x/2`; the
  program uses `add` then `div` instead. (4) In `regVal_carry` chains the
  start index must be *after* the last write of the register (a carry from
  the writing instruction itself fails the `by decide` frame check); the
  index bookkeeping `j <= k` is easy to get wrong when a value is used by
  several later instructions. (5) `List.take_of_length_le` takes
  `length <= n`, not `n <= length`: `take 16 gateSetup = gateSetup` holds
  but `take 15 gateSetup = gateSetup` does not, so frame facts must go
  through `regVal_carry`, not a `take` rewrite.
- **Recommended next packet.** `(Q)` as a fixed `Code` with a `Runs`
  derivation: the median test over the `G_Q = 6u+25` groups, either with the
  per-group statistics prepared in memory (following the q10-q12 pattern of
  accumulator inputs) or fused with a letter pass, keeping the honest cost
  (the q9 `16u+64` is a lower-bound charge, not a proved cost of a faithful
  per-group computation); then `(BND)`, the `(S)` branch, and finally the
  short-circuit assembly with `(U')`, `(V)`/`(UM)` and primitivity into one
  whole-guard `Runs` with an `O(nL)` bound and output bit `psiOK`.
- **Branch and commit.** `research/506-s50-leanq14-20261216`, based on
  `origin/research/506-s50-leanq13chk-20261216` (`77fa3f0a`) merged with
  `origin/optimal-noisy` (`3fb451f3`); Lean phase commit `ee5f4952`
  (`gateCode` with `Runs` and cost); the note, verifier and gap-map update
  follow.

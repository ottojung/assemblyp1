# Operational word-RAM refinement of the guard's letter pass and `(U')` stage (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM.lean`, PROVED-UNAUDITED** (no independent
review of this packet yet). Session 50, 2026-12-15, branch
`research/506-s50-leanq9-20261215`, based on `origin/optimal-noisy`
(tip `cd2c8741` merged in). Exactly `epsilon = 1/20`; no other noise
rate is considered. No milestone completion, `(GUARD)`, Theorem SG/SP,
whole-guard runtime theorem or general lower bound is claimed, and
**E43 remains OPEN** (Section 2).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output). This note changes no goal and proves no
general lower bound.

Predecessors: [lean-506-guard-q8-506.md](lean-506-guard-q8-506.md)
(the exact integer guard `psiOK`, its `psiOK_iff`, and the model-level
`guardCost` accounting) and
[lean-506-guard-q8-review-506.md](lean-506-guard-q8-review-506.md)
(PASS with repairs R1-R3: `guardCost` has no `Runs` link, the `(Q)`
charge `8u+8` is below `G_Q = 6u+25` for `u <= 8`, and the `(BND)`
constant is optimistic). The clean operational model and building
blocks are those of `AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`),
`AssemblyP1/CleanRAMRegisterFrame.lean`, and
`AssemblyP1/CleanRAMSparseAccum.lean`, in the style of
`AssemblyP1/CleanBalanceScanRAM.lean`; the word fits are proved from
`AssemblyP1.Noisy5BLGuardCost.gate_facts` in the same `Pw`-power style
as that module's `*Fit` theorems.

Companion finite verifier: [verify_506_guard_q9.py](verify_506_guard_q9.py)
(standard library only; exact integer arithmetic; no randomness).

## 0. Result

This packet gives a fixed `CleanRAMMachine.Code` program for **two
named stages** of the guard `Psi_U'` of
`AssemblyP1/Noisy5BLGuardExact`: the shared letter pass that computes
`letterSum r a` and `letterSqSum r a` for the four letters, and the
`(U')` decision `uOK r` built from them. It proves termination of the
program on every flat input of `n` reads of length `L` with the
specified initial register/memory layout, that the accumulator memory
at the end holds exactly `letterSum`/`letterSqSum`, that the decision
register `rOK` holds `1` iff `uOK r = true`, and that the derivation
costs at most `256 * (n * L) + 64` primitive RAM steps under the gate.

| Packet item | State in this note |
|---|---|
| `CleanRAMMachine.Code` program for `psiOK` or an explicitly named set of stages, with a `Runs` derivation proving the same accept/reject on every input | **DONE for the letter pass and `(U')`**: `letterPass` + `uCode`, headline `guardLetterUOK_runs`. The remaining stages are listed in Section 2; the whole guard is **not** covered. |
| Cost bound `cost <= C (nL) + overheads` with corrected stage costs | **PROVED for the covered stages**: `<= 256 * (nL) + 64` (`n >= 2`, `L >= 2`, under the gate). Corrected accounting charges for the uncovered stages are stated in Section 2 (`(Q)` at least `16u+64`; honest `(BND)` at least `64(nL) + 64L^2 + 64`); those two charges are accounting requirements, not proved `Runs` costs. |
| Word sizes | **PROVED under the gate**: every counter, product and comparison intermediate of the covered program is `< 2 ^ (width n L)` with `width n L = 16 * W n L` (`uWordFits_of_gate`, `uStatFits_of_gate`). |
| E43 | **stays OPEN** (Section 2): only the letter pass and `(U')` are operationally refined. |

New kernel-checked endpoints, registered with `#print axioms` in
`AssemblyP1.lean` (each reports only
`[propext, Classical.choice, Quot.sound]`):
`guardLetterUOK_runs`, `letterPass_runs`, `uCode_runs`, `uOK_iff_nat`.
Supporting module-checked (not separately registered) endpoints
include `innerCode_runs`, `afterCode_runs`, `outerBody_runs`,
`uBody_runs`, `uFinal_runs`, `setup_runs`, `uWordFits_of_gate`,
`uStatFits_of_gate` and `uOK_value`.

## 1. The program and its input encoding

`AssemblyP1/Noisy5BLGuardRAM.lean` defines, over the existing
`CleanRAMMachine` (`Reg = Fin 32`, `State w` with registers, a memory
function and a bit tape; every `Instr` and control dispatch costs 1):

* registers: `rN=0` (`n`), `rL=1` (`L`), `rI=2` (reads remaining),
  `rJ=3` (letters remaining), `rPtr=4` (read pointer), `rBase=5`,
  `rCnt=6`, `rTmp=7`, `rA=8`, `rAdr=9`, `rOne=10`, `rTmp2=11`,
  `rOK=12` (the `(U')` decision), `rA2=13` (accumulation index),
  `rAdr2=14`, `rSumBase=15`, `rSqBase=16`, `rLHS=17`, `rRHS=18`,
  `rU=19`;
* `letterPass = .seq setupCode outerCode`, where `setupCode` (5
  instructions) copies `rN/rL/rBase` into the loop registers and loads
  the constant `1`, `outerCode` is `.loop rI outerBody`, and each
  `outerBody` resets `rJ`, runs the inner counting loop `innerCode`
  (`.loop rJ innerBody`, 7-instruction body: load letter, load and
  increment its counter, store, advance pointer, decrement), then
  runs `afterCode` (`.loop rA2 afterBody`, 14-instruction body adding
  each counter to the sum memory, its square to the square-sum memory,
  and resetting the counter), then decrements `rI`;
* `uCode`: zero `rLHS`, `rRHS`, set `rA2=4`; loop `uLoop` (8-instruction
  body adding `sqs a` to `rLHS` and `(sums a)^2` to `rRHS` for
  `a = 3,2,1,0`); then `uFinal` (14 instructions) computing
  `180 * (n * LHS)` and `37 * (L * (n-1) * n) + 180 * RHS` and setting
  `rOK` to `(LHS' < RHS') + (LHS' = RHS')` as a 0/1 word, without any
  subtraction of the scaled sides.

Input layout (initial state `s` at word width `width n L`):
`rN = n`, `rL = L`, `rBase = 0`, `rCnt = n * L`, `rSumBase = n * L + 4`,
`rSqBase = n * L + 8`; the flat reads occupy addresses `0 .. n*L-1`
with letter `j` of read `i` at address `i * L + j` holding the numeric
value `(r i j).val` (`ReadsFlat s 0 r`); the four counters at
`n*L .. n*L+3` and the four sum and square-sum words at
`n*L+4 .. n*L+11` start at zero. The zeroed counter/accumulator
regions are part of the input layout (preprocessing in the clean
pipeline's prepared-input sense); `setupCode` itself only initializes
the loop registers, and this assumption is explicit in
`guardLetterUOK_runs`.

Output: `AccMem` at the same bases holds `letterSum r` and
`letterSqSum r`, the counters are zero again, and
`regVal t rOK = if uOK r then 1 else 0`. The equivalence
`uOK_value` restates the register comparison in natural-number form,
and `uOK_iff_nat` proves that form equivalent to the integer decision
`uOK` of `AssemblyP1.Noisy5BLGuardExact`
(`180 * sum_a (n * letterSqSum r a - (letterSum r a)^2) <=
37 * L * n * (n-1)`), so the program decides the same `(U')` bit as
the `(U')` stage of `psiOK` (which `uOK_iff` there identifies with
`Udecide`).

Termination and cost (all by `Runs` derivations; verifier [A]):
`innerCode` costs `16 * L + 1` (body `2*7+1 = 15`, plus one dispatch
per iteration); `afterCode` costs `121` (`4 * (1 + 29) + 1`);
`letterPass` costs `16 * (n * L) + 136 * n + 13`; `uCode` costs `111`
(block of 3, loop `4 * (1 + 17) + 1 = 73`, final block of 14, plus
sequence overheads). Hence
`cost = 1 + (16 * (n * L) + 136 * n + 13) + 111 <= 256 * (n * L) + 64`
for `n >= 2`, `L >= 2` (the extremal case is `L = 2`).

## 2. Runtime

Word fits. Under the gate (`gate L u n = true`, `L >= 2`, `u >= 3`),
`gate_facts` gives `W n L >= 35` and `n`, `L`, `n * L`, `u <= Pw n L`
where `Pw n L = 2 ^ (W n L)`. Every intermediate of the covered
program is bounded by a `Pw` power with exponent `< 16`
(`letterSum <= Pw`, `letterSqSum <= Pw^2`, the two `(U')` sums
`<= Pw^4`, `L * (n-1) * n <= Pw^3`, the final scaled sides
`<= Pw^6`), and `Pw^k < 2 ^ (16 * W n L) = 2 ^ (width n L)` for
`k < 16` (`pw_pow_lt_width`); the thresholds `180` and `37` fit since
`180, 37 <= Pw` under `W >= 35`. These are the fits
`uWordFits_of_gate` and `uStatFits_of_gate`, proved in Lean; verifier
[D] checks the exponent pattern.

What remains for E43. The following stages of `psiOK` have **no**
`CleanRAMMachine.Code`/`Runs` refinement in this packet:

* the gate test itself (currently assumed true; its arithmetic on
  `n`, `L`, `u` is not executed by the program);
* primitivity `primOK` (trial division over the divisors of `L`);
* `(V)` `vConjOK` and `(UM)` `umConjOK` (their inputs
  `letterSum`/`letterSqSum` are exactly what this packet produces,
  but the per-letter comparisons are not executed);
* `(BND)` `bndConjOK` (needs the candidate `g`'s lag counts and the
  per-coordinate `xi` sums; an honest charge must count, per
  read/coordinate, the two `mInt` lookups and adds of each `xiInt`
  plus the several word multiplications of the exact comparison, so
  the Q8 charge `16(nL) + 16L^2 + 8` is optimistic; at least
  `64 * (n * L) + 64 * (L * L) + 64` should be charged);
* `(Q)` `qConjOK` (per-group accumulators over `G_Q = 6u+25` groups
  plus a median selection; the Q8 charge `8u+8` is below `G_Q` for
  `u <= 8`, so at least `16u+64` must be charged; verifier [B]);
* `(S)` `smallConjOK` for `L <= 17` (support `k`-mer counts);
* the short-circuit assembly of `psiOK` combining the stage bits.

With those corrected charges, the accounting total (proved part plus
the charges above and the Q8 `(S)` allowance `200(nL)+4`) is at most
`2048 * (n * L) + L + 1024` under the gate consequences `L <= n` and
`u <= n` (verifier [C]); this corrected total is an accounting
statement, not a proved `Runs` cost, until the remaining stages are
implemented.

E43 stays OPEN: the letter pass and `(U')` stage now have a `CleanRAMMachine.Code` program with a `Runs` derivation and cost `<= 256 * (n * L) + 64` under the gate (`AssemblyP1/Noisy5BLGuardRAM`), but the remaining stages (gate, primitivity, `(V)`, `(UM)`, `(BND)`, `(Q)`, `(S)`) have no such refinement, so the whole-guard `O(nL)` runtime is not yet operationally refined.

## Ledger

- **Question.** Does the guard `Psi_U'` of #506 milestone 3 have an
  operational worst-case `O(nL)` word-RAM runtime in the clean cost
  model (E43), by a `CleanRAMMachine.Code` program with a `Runs`
  derivation?
- **Result.** For the shared letter pass and the `(U')` stage, yes:
  `guardLetterUOK_runs` proves termination with `letterSum`/
  `letterSqSum` in accumulator memory and `rOK = if uOK r then 1
  else 0`, at cost `<= 256 * (n * L) + 64` under the gate. The
  remaining stages (gate, primitivity, `(V)`, `(UM)`, `(BND)`,
  `(Q)`, `(S)`, assembly) are not implemented at that level; E43
  stays OPEN.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` of
  the module and of `AssemblyP1` clean; the four registered endpoints
  report only `[propext, Classical.choice, Quot.sound]`) plus exact
  finite arithmetic in the verifier. The corrected charges for the
  uncovered stages are accounting requirements, not theorems.
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 2`, `L >= 2`,
  `u >= 3`; the gate `gate L u n = true` for the word fits; the flat
  input layout of Section 1 (reads at `0`, zeroed counter/accumulator
  regions at `n*L`, `n*L+4`, `n*L+8`); word width `width n L`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM.lean`;
  `AssemblyP1.lean` registration; [verify_506_guard_q9.py](verify_506_guard_q9.py)
  (`OK`); `verify_506_m2_gap_map.py` after the E43 update;
  `scripts/check-research-docs.py`.
- **Failed approaches.** A first version of the accumulation stage
  kept the four sums in registers; the parameterized-register frame
  proofs timed out in elaboration and were replaced by accumulator
  *memory* with a fixed-register loop (the form proved here). Two
  word-fit proof terms (`pow_one … ▸ h` rewrites and `mul_le_pw`
  applications unifying plain `Pw` against `Pw^1`/`Pw^a * Pw^b`)
  caused `whnf` timeouts by unfolding `Pw = 2 ^ W`; both were
  replaced by `by rw [pow_one]` forms and direct
  `Nat.mul_le_mul`/`ring` power bounds (this is a proof-engineering
  observation about the elaborator, not a mathematical claim).
- **Recommended next packet.** Operational refinement of the
  remaining `(V)` and `(UM)` comparisons (their inputs are produced
  here, so this is the cheapest next stage: four exact comparisons
  over the accumulator memory, following the `uFinal` pattern), then
  primitivity, then `(Q)` at the corrected `16u+64` charge and
  `(BND)` at the honest charge above; assemble into a single
  short-circuit `psiOK` program and only then reconsider E43.
- **Branch and commit.** `research/506-s50-leanq9-20261215`, based on
  `origin/optimal-noisy` (`3770b425`, tip `cd2c8741` merged in).

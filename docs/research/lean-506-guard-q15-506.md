# Operational word-RAM refinement of the guard's `(Q)` stage (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM5.lean`, partial stage refinement** (reviewed in
[lean-506-guard-q15-review-506.md](lean-506-guard-q15-review-506.md): PASS
with repairs R1-R2; E43 remains OPEN). Session 50, 2026-12-16, branch
`research/506-s50-leanq15-20261216`, based on
`origin/research/506-s50-leanq14-20261216` (tip `f11e2d2f`). Exactly
`epsilon = 1/20`; no other noise rate is considered. No milestone
completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime theorem or
general lower bound is claimed, and **E43 remains OPEN** (Section 2).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q14-506.md](lean-506-guard-q14-506.md)
(gate test `gateCode_runs`) and its predecessors
[lean-506-guard-q13-506.md](lean-506-guard-q13-506.md) (primitivity
`primCode_runs`), [lean-506-guard-q12-506.md](lean-506-guard-q12-506.md)
(`(V)`/`(UM)` `vumCode_runs` 525), [lean-506-guard-q11-506.md](lean-506-guard-q11-506.md),
[lean-506-guard-q10-506.md](lean-506-guard-q10-506.md) and
[lean-506-guard-q9-506.md](lean-506-guard-q9-506.md) (letter pass,
`(U')`, and the corrected accounting charges for the uncovered stages).
The clean operational model is that of `AssemblyP1/CleanRAMMachine.lean`
(`Code`, `Runs`, `Instr`, `Bin`), with the register frame
`AssemblyP1/CleanRAMRegisterFrame.lean` and the accumulator helpers of
`AssemblyP1/CleanRAMSparseAccum.lean`.

Companion finite verifier:
[verify_506_guard_q15.py](verify_506_guard_q15.py) (standard library only;
exact integer arithmetic; no randomness).

## 0. Result

This packet starts the operational refinement of `(Q)`, the
median-of-means letter statistic over `G_Q = 6u+25` groups
(`qConjOK`, `AssemblyP1/Noisy5BLGuardExact.lean` Section 8).

| Packet item | State in this note |
|---|---|
| (1) `(Q)` as a fixed `Code` with a `Runs` derivation | **PARTIAL**: the prelude `qPre_runs` (45 steps: `G = 6u+25`, `half = 3u+13`, `T = 49 L^2 (u+2)`, table pointer, remaining groups, passing count) and the eight per-group body segments `qSeg1a_runs` (21), `qSeg1b_runs` (17), `qSeg2a_runs` (15), `qSeg2b_runs` (5), `qSeg3a_runs` (15), `qSeg3b_runs` (5), `qSeg4_runs` (17), `qSeg5_runs` (17) are proved. The composed per-group `Runs`, the `G_Q`-group loop, the final median comparison and the bridge `groupBit_eq` to `groupOK` are **NOT DONE**. |
| (2) `(BND)` with a `Runs` derivation | **NOT DONE** (still only the q9 accounting charge). |
| (3) the `(S)` branch | **NOT DONE**. |
| (4) short-circuit assembly of `psiOK` | **NOT DONE**. |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only
`[propext, Classical.choice, Quot.sound]`): `qPre_runs`, `qSeg2a_runs`,
`qSeg5_runs`. Supporting module-checked (not separately registered)
endpoints include `qFits_of_gate`, the `QFits` bound helpers (`sqPw`,
`sqLt`, `sum2Le`, `sum4Le`, `sum4Le3`, `mulCardQ`, `add4Le3`, `addPow`,
`le_pow`, `const_le_pow`), `qPre1_runs`-`qPre4_runs`, `qSeg1a_runs`,
`qSeg1b_runs`, `qSeg2b_runs`, `qSeg3a_runs`, `qSeg3b_runs`,
`qSeg4_runs`, the per-segment preservation lemmas and
`qPre_eq_segments`/`qBody_eq_segments`.

## 1. The program

**The decision.** `qConjOK hn u r` is
`decide (G_Q/2 + 1 <= #{j : Fin G_Q | groupOK j})` where
`groupOK j` is the exact integer test
`(groupDiff r (qGroup n G_Q j) _).leSqrt (tauQSq L n u hn)`: the `leSqrt`
test is `num <= 0` or `num^2 * n <= 49 L^2 (u+2) * den^2` with
`num = 300 * sum_a (card * sqs_a - sum_a^2) - 29 L card^2` and
`den = 300 card^2` (`AssemblyP1/Noisy5BLGuardExact.lean`).

**Input layout.** As in the q9-q12 stages, the per-group statistics are
prepared in memory (the letter pass of the pipeline would produce them):
for group `j` nine consecutive words at `base + 9j` hold the group
cardinality, the four group letter sums and the four group squared letter
sums. The table layout is a hypothesis of the per-group segment theorems
(the composed `qBody_runs` with the finitely many `QTabMem` reads is not
yet proved).

**The fixed blocks.** `AssemblyP1/Noisy5BLGuardRAM5.lean` defines

* the prelude `qPre = qPre1 ++ qPre2 ++ qPre3a ++ qPre3b ++ qPre4`
  (18 instructions) and `qPreCode` (its nested `Code`);
* the per-group body as the concatenation
  `qBody = qSeg1a ++ qSeg1b ++ qSeg2a ++ qSeg2b ++ qSeg3a ++ qSeg3b ++ qSeg4 ++ qSeg5`
  (52 instructions, `qBody_eq_segments`), with
  `qSeg1a`/`qSeg1b` the nine table loads and pointer increments,
  `qSeg2a`/`qSeg2b` the sum of squares `X = sum_a sum_a^2` scaled by
  `300`, `qSeg3a`/`qSeg3b` the sum `A = sum_a card * sqs_a` scaled by
  `300`, `qSeg4` the denominator `c2 = card^2`, `B = 29 L c2 + X`,
  `D = A - B` (saturated) and `lhs = D^2 n`, and `qSeg5` the squared
  denominator `den = c2^2 * 90000`, `rhs = den * T`, the exact comparison
  bit `lhs <= rhs`, its accumulation into the passing count and the
  decrement of the remaining-group counter;
* `qFin` (2 instructions) and the design definitions `qLoop` (the loop
  over `rRem`) and `qCode`.

The comparison is decided without overflow: `D` is the saturated
difference `A - B`, and when `A <= B` the `(Q)` bit is already true
(`leZero`) while the word comparison `0^2 * n <= T * den^2` is true as
well; when `A > B` the saturated difference is exact. The formal bridge
of this case split to `groupOK` is **not yet in Lean** (it is the
`groupBit_eq` item below).

## 2. Runtime

What is refined operationally, with exact `Runs` derivations (word width
`width n L`, `n >= 1`, `L >= 2`, `u >= 3`, under the gate):

* `qPre_runs`: `Runs qPreCode s t 45` establishing `QPreInv` (the
  constants and the three loop registers).
* per group, eight segments with `Runs` costs
  `21 + 17 + 15 + 5 + 15 + 5 + 17 + 17 = 112` and exact final register
  values: after the segments the body leaves `rCount` increased by the
  `(Q)` bit of the group and `rRem` decremented. The 112 is the plain sum
  of the eight separate block costs: composing them with `Runs.seq` would
  cost `112 + 7 = 119` (one dispatch per `seq`), running `qBody` as one
  block of 52 instructions costs `2*52+1 = 105`, and each loop iteration
  adds one more (`Runs.loop` costs `1 + body + rest`).

The word-fit bundle `QFits` (proved from `gate_facts` by
`qFits_of_gate`) records `n, L, nL, u <= Pw = 2^(W n L)`, `2 <= Pw`, and
`Pw^k < 2^(width n L)` for all `k < 16`; every multiplication and addition
of the segments is discharged against it, so no intermediate wraps.

Not proved: the composed `qBody_runs` (one group as a single `Runs`), the
loop `qLoop_runs` over the `G_Q` groups with the invariant
`count = sum of the decided group bits`, the final `qFin` comparison, the
arithmetic bridge `groupBit_eq` from the word comparison to `groupOK`,
and the short-circuit assembly with the other stages. The q9 charge
`16u+64` remains a lower-bound accounting charge, not the cost of a
faithful program: the proved per-group body alone costs at least 105 steps
(112 as eight separate blocks, 119 when nested), so the honest charge is
larger than `16u+64`; no total `(Q)` cost is claimed.

STATUS: <<E43 stays OPEN: this packet refines the (Q) stage only partially - the prelude (qPre_runs, 45 steps) and the eight per-group body segments qSeg1a/qSeg1b/qSeg2a/qSeg2b/qSeg3a/qSeg3b/qSeg4/qSeg5 (112 steps per group) each have a Runs derivation with exact register values, but the per-group composition qBody_runs, the G_Q-group loop, the final median comparison, the arithmetic bridge from the word comparison to groupOK, and the short-circuit assembly of psiOK are not refined, so the whole-guard O(nL) runtime is not proved.>>

## 3. What the verifier checks

[verify_506_guard_q15.py](verify_506_guard_q15.py) parses the register
table and the instruction lists `qPre1`, `qPre2`, `qPre3a`, `qPre3b`,
`qPre4`, `qSeg1a`, `qSeg1b`, `qSeg2a`, `qSeg2b`, `qSeg3a`, `qSeg3b`,
`qSeg4`, `qSeg5` from the module, checks the lengths
(18 = 5+4+3+3+3 and 52 = 10+8+7+2+7+2+8+8), that the 32 register indices
are exactly `0..31` with no duplicate, that only modelled instructions
are used, recomputes the block costs (`2k+1`) and the prelude cost
`45 = 1+11+(1+9+(1+7+(1+7+7)))` and the per-group sum `112`, and checks
that the module contains no `sorry`, `admit` or `axiom`. It checks no
proof term; those are checked by `lake build`.

## Ledger

- **Question.** Does the guard `Psi_U'` of #506 milestone 3 have an
  operational worst-case `O(nL)` word-RAM runtime in the clean cost model
  (E43), and can the `(Q)` stage be refined as a fixed program?
- **Result.** Partial. The `(Q)` prelude is a proved 45-step `Runs`
  establishing `G = 6u+25`, `half = 3u+13`, `T = 49 L^2 (u+2)` and the
  loop registers, and the eight per-group body segments (112 steps) have
  `Runs` derivations with exact values. The group loop, the median bit,
  the `groupOK` bridge and the assembly are not refined, so E43 stays
  OPEN.
- **Epistemic class.** Kernel-checked Lean for the word-fit bundle and the
  segment `Runs` derivations (`lake build --wfail` clean for the module
  and for `AssemblyP1`; registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`), plus a structural check of
  the program text and costs in the verifier. Independently reviewed in
  [lean-506-guard-q15-review-506.md](lean-506-guard-q15-review-506.md)
  (PASS with repairs R1-R2).
- **Assumptions.** Exactly `epsilon = 1/20` (the stage is combinatorial
  and does not use the noise rate); `n >= 1`, `L >= 2`, `u >= 3`; word
  width `width n L`; the input register values and, for the per-group
  segments, the nine table words of the group (prepared-input sense).
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM5.lean`; `AssemblyP1.lean`
  registration; [verify_506_guard_q15.py](verify_506_guard_q15.py);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) Stating word bounds as `Pw` powers and letting
  unification mix the forms `Pw` and `Pw^1` (or `Pw^(1+1)` with `Pw^2`)
  makes `whnf` unfold `Pw = 2 ^ W` and `W = Nat.log ... + 8`, which is
  prohibitively expensive; the fix is to keep every bound in a single
  `Pw^k` form (or `rw [pow_one]`/`rw [pow_two]` explicitly) and to prove
  generic bound helpers once. (2) `Nat.pow_le_pow_right` has the base
  positivity as its first argument, not the exponent monotonicity; passing
  `2 <= Pw` there silently elaborates against `0 < ?n` and explodes.
  (3) Long `simpa [a_k, ..., Instr.exec, at_put_other]` chains through many
  intermediate states are fragile and slow; carrying one value per step
  or using `regVal_carry` from the last write is cheaper. (4) `decide`
  on a frame condition can hit the recursion-depth limit in a large
  context; the final values were re-derived by short `simpa` chains
  instead. (5) Local `have` names that shadow numeric parameters (`q1` as
  both a letter sum and a pointer value) silently changed the meaning of
  later terms.
- **Recommended next packet.** Compose `qBody_runs` from the eight
  segments with a `QTabMem` layout predicate, then the `G_Q`-group loop
  `qLoop_runs` with the count invariant, then `qFin` and `groupBit_eq`
  (the arithmetic bridge from the saturated-difference comparison to
  `groupOK`); after that `(BND)`, the `(S)` branch and the assembly.
- **Branch and commit.** `research/506-s50-leanq15-20261216`, based on
  `origin/research/506-s50-leanq14-20261216` (`f11e2d2f`). Lean commits:
  program skeleton and word-fit core; prelude `Runs`; table-load
  segments; sum-of-squares segments; `card*sqs` segments; denominator and
  comparison segments.

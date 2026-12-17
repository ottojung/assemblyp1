# Operational word-RAM refinement of the guard's `(Q)` stage, composed (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM6.lean`, partial stage refinement**
(independently reviewed in
[lean-506-guard-q16-review-506.md](lean-506-guard-q16-review-506.md):
PASS with repairs R1-R3; E43 remains OPEN). Session 50, 2026-12-17, branch
`research/506-s50-leanq16-20261217`, based on
`origin/research/506-s50-leanq15-20261216` (tip `3fae82a3`), with
`origin/optimal-noisy` merged in. Exactly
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

Predecessors: [lean-506-guard-q15-506.md](lean-506-guard-q15-506.md) (the
`(Q)` prelude and the eight per-group body segments), and through it the
q14 gate test, the q13 primitivity test, the q12 `(V)`/`(UM)` stages, and
the q9-q11 letter pass / `(U')` stages. The clean operational model is that
of `AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`), with
the register frame `AssemblyP1/CleanRAMRegisterFrame.lean` and the
accumulator helpers of `AssemblyP1/CleanRAMSparseAccum.lean`.

Companion finite verifier:
[verify_506_guard_q16.py](verify_506_guard_q16.py) (standard library only;
exact integer arithmetic; no randomness).

## 0. Result

This packet composes the q15 segments into the whole `(Q)` stage, the
median-of-means letter statistic over `G_Q = 6u+25` groups (`qConjOK`,
`AssemblyP1/Noisy5BLGuardExact.lean` Section 8).

| Packet item | State in this note |
|---|---|
| (1) `(Q)` as a fixed `Code` with a `Runs` derivation | **DONE for the `(Q)` stage**: `QTabMem` table layout, `qBody_runs` (one group, 105 steps), `qLoop_runs` (`G_Q` groups, 106 steps per group plus the final test, passing-count invariant), `qFin_runs` (5 steps), `qCode_runs` (exact cost `636u+2703`, at most `3339*(n*L)` under the gate) |
| (2) the `(Q)` output bit is the `(Q)` predicate of `psiOK` | **DONE**: `groupBit_eq` (word comparison = `groupOK`), `qCode_conj` (`rOK = 1` iff `Qconj`) |
| (3) `(BND)` with a `Runs` derivation | **NOT DONE** (still only the q9 accounting charge). |
| (4) the `(S)` branch | **NOT DONE**. |
| (5) short-circuit assembly of `psiOK` | **NOT DONE**. |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only
`[propext, Classical.choice, Quot.sound]`): `qBody_runs`, `groupBit_eq`,
`qLoop_runs`, `qFin_runs`, `qCode_runs`, `qCode_conj`. Supporting
module-checked (not separately registered) endpoints include `Runs.det`,
`Runs.mem_eq`, `execBlock_append`, `agree_trans`, `QTabMem` with its
accessors, `sum4_eq`, `qGroupWords`, `GQ_le_pw2`, `filter_count_succ`,
`half_eq` and `QLoopInv`.

## 1. The program

**The decision.** `qConjOK hn u r` is
`decide (G_Q/2 + 1 <= #{j : Fin G_Q | groupOK j})` where `groupOK j` is the
exact integer test
`(groupDiff r (qGroup n G_Q j) _).leSqrt (tauQSq L n u hn)`:
`leSqrt = leZero || sqLe` with `leZero = decide (num <= 0)` and
`sqLe = decide (num^2 * n <= 49 L^2 (u+2) * den^2)`, where
`num = 300 * sum_a (card * sqs_a - sum_a^2) - 29 L card^2` and
`den = 300 card^2` (`AssemblyP1/Noisy5BLGuardExact.lean`).

**Input layout (`QTabMem`).** For group `j`, nine consecutive words at
`base + 9j` hold the cardinality of `qGroup n G_Q j`, the four group letter
sums and the four group squared letter sums. This is the prepared-input
sense: the table is already in memory as a hypothesis on the input state
(`QTabMem`), and this program only reads it; it does not compute the
statistics. The address space hypothesis is `base + 9 G_Q < 2^width`. The
table is read-only for the whole stage (`Runs.mem_eq`).

**The composed blocks.** `AssemblyP1/Noisy5BLGuardRAM6.lean` proves, in the
word width `width n L`:

* `qBody_runs`: the flat 52-instruction block `qBody` (the eight q15
  segments) as a single `Runs` with cost `105 = 2*52+1`; it leaves
  `rPtr = p+9`, `rCount` increased by the word bit
  `1 - (if rhs < lhs then 1 else 0)` with `lhs = D^2 n`, `D = A - B`
  (saturated) and `rhs = (card^2)^2 * 90000 * T`, `T = 49 L^2 (u+2)`, and
  `rRem` decremented. The cost is exactly the flat block's cost: the
  segment derivations are transported to the flat final state with
  `Runs.det` (determinism of the operational derivation);
* `groupBit_eq`: the word bit equals `groupOK`. An empty group passes (its
  sums are zero); for a nonempty group `num = A - B` as integers, so
  `A <= B` gives `leZero` and `D = 0`, while `B < A` gives the exact
  saturated difference and `sqLe` is the word comparison
  `D^2 n <= T * (300 card^2)^2` (both sides `90000 card^4 T`);
* `qLoop_runs`: the loop over `rRem` with the invariant
  `count = #{i < j | groupOK i}`, `rem = G_Q - j`, `ptr = base + 9j`,
  costing `106` per group (one dispatch plus the body) and one final test;
* `qFin_runs`: `OK = 1 - (count < half) = (half <= count)` with
  `half = 3u+13 = G_Q/2 + 1` (`half_eq`);
* `qCode6 = .seq qPreCode (.seq qLoop (block qFin))` and `qCode_runs`:
  output bit `qConjOK`, exact cost `636u + 2703`; `qCode_conj`: the output
  bit is `1` iff `Qconj` (`qConjOK_iff`).

`qCode6` performs the same instruction sequence as `qCode` of
`AssemblyP1/Noisy5BLGuardRAM5.lean`; the prelude is kept as the nested
`qPreCode` whose 45-step `Runs` is proved (the flat block would cost 37).

## 2. Runtime

What is refined operationally, with exact `Runs` derivations (word width
`width n L`, `n >= 1`, `L >= 2`, `u >= 3`, under the gate):

* prelude `qPreCode`: `45` steps (`G = 6u+25`, `half = 3u+13`,
  `T = 49 L^2 (u+2)`, table pointer, remaining groups, passing count);
* loop: `G_Q` groups at `1 + 105 = 106` steps each plus the final test, so
  `106 * G_Q + 1 = 636u + 2651`;
* final comparison: `5` steps;
* two `seq` nodes: `2` steps.

Total: `45 + (636u + 2651) + 5 + 2 = 636u + 2703` exactly. Under the gate
`u <= n` and `n <= nL`, and `1 <= nL`, so
`636u + 2703 <= 636(nL) + 2703(nL) = 3339(nL)`: the `(Q)` stage is
`O(nL)` worst-case in the clean word-RAM model. There is no `L^2` term:
the table has `G_Q` groups of nine words each, and the only non-constant
factors are `u` (bounded by `nL` under the gate) and the constant `2703`.

Not proved: the `(BND)` stage, the `(S)` branch and the short-circuit
assembly of all stages into one `Runs` for the whole guard. The q9 charge
`16u+64` for `(Q)` is superseded for this stage by the exact `636u+2703`
of the faithful program.

STATUS: <<E43 stays OPEN: the (Q) stage is now refined end to end - QTabMem table layout, the composed per-group qBody_runs (105 steps), the G_Q-group loop qLoop_runs with the passing-count invariant (106 steps per group), the median comparison qFin_runs, the arithmetic bridge groupBit_eq to groupOK, and the assembled qCode_runs with exact cost 636u+2703 <= 3339*(nL) under the gate and output bit qConjOK (the Qconj predicate) - but the (BND) stage, the (S) branch and the short-circuit assembly of psiOK are not refined, so the whole-guard O(nL) runtime is not proved.>>

## 3. What the verifier checks

[verify_506_guard_q16.py](verify_506_guard_q16.py) parses the module and
checks with exact integer arithmetic: the register table of
`AssemblyP1/Noisy5BLGuardRAM5.lean` (32 registers, `0..31`), the
instruction lists of the reused segments (`qPre*` 18, `qSeg*` 52 in
total) with the concatenation identities `qBody = qSeg1a ++ ... ++ qSeg5`
and `qPre = qPre1 ++ ... ++ qPre4`, the block-cost arithmetic (`2k+1` for a block of `k`
instructions: the flat body `105`, the final block `5`, the prelude `45`),
the loop cost `106 = 1 + 105` per group and the total
`636u + 2703 = 2 + 45 + (636u + 2651) + 5` for a range of `u`, the bound
`636u + 2703 <= 3339*(nL)` under `u <= nL` and `1 <= nL`, the identities
`G_Q = 6u+25` odd, `G_Q/2 + 1 = 3u+13`, the count step of
`filter_count_succ` exhaustively for small `G`, the median arithmetic
`1 - (count < half) = (half <= count)`, the bridge identity
`(300 card^2)^2 = card^4 * 90000` and the case split of the word bit
against the `leSqrt` decision on samples that exercise both outcomes
(2548 passing and 454 rejecting among the fixed deterministic samples),
including the empty group and a boundary sample with `rhs = lhs` exactly,
and that the module contains no `sorry`, `admit` or `axiom`. It checks no proof term;
those are checked by `lake build`.

## Ledger

- **Question.** Does the guard `Psi_U'` of #506 milestone 3 have an
  operational worst-case `O(nL)` word-RAM runtime in the clean cost model
  (E43), and can the `(Q)` stage be refined end to end as a fixed program?
- **Result.** Partial but the `(Q)` stage is complete: `qBody_runs`
  (105 steps per group with the `QTabMem` layout), `qLoop_runs` (106 per
  group, passing-count invariant), `qFin_runs`, `groupBit_eq`, and
  `qCode_runs` with exact cost `636u+2703 <= 3339*(nL)` and output bit
  `qConjOK = the Qconj predicate`. `(BND)`, `(S)` and the assembly are not
  refined, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for the fits, the segment
  composition, the loop, the bridge and the assembled stage
  (`lake build --wfail` clean for the module and for `AssemblyP1`;
  registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  arithmetic check of the program text and costs in the verifier.
  Independently reviewed in
  [lean-506-guard-q16-review-506.md](lean-506-guard-q16-review-506.md)
  (PASS with repairs R1-R3).
- **Assumptions.** Exactly `epsilon = 1/20` (the stage is combinatorial
  and does not use the noise rate); `n >= 1`, `L >= 2`, `u >= 3`; word
  width `width n L`; input register values `n`, `L`, `u`, `base`; the
  `QTabMem` group table and the address bound `base + 9 G_Q < 2^width`
  (prepared-input sense).
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM6.lean`; the six `#print
  axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q16.py](verify_506_guard_q16.py);
  [verify_506_guard_q16_review_instance.lean](verify_506_guard_q16_review_instance.lean);
  [lean-506-guard-q16-review-506.md](lean-506-guard-q16-review-506.md);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) The composed body was first attempted as a
  nested `Runs.seq` derivation; its cost (`119`) is not the flat block's
  (`105`), so the exact loop cost would not have been faithful to
  `qLoop`. Proving `Runs` determinism (`Runs.det`) lets the segment
  derivation be transported to the flat final state, keeping the exact
  `2*52+1` cost. (2) `qSeg2b_runs` and `qSeg3b_runs` return no
  `AgreeExcept`; the missing frame facts were recovered from the
  per-segment `preserves` lemmas (`regVal_of_preserves`). (3) Carrying
  `AgreeExcept` chains through `.trans` fails because the existing
  `AgreeExcept.trans` requires the same register list on both sides; a
  concatenating `agree_trans` was added. (4) Rewriting `↑(ℕ-expression)`
  into `ℤ` is fragile: with the expected type `ℤ` the coercion's argument
  is elaborated at `ℤ` and a product of `ℕ`s fails with
  `HMul ℕ ℕ ℤ`; the fix is to keep every cast argument at type `ℕ`
  (`Int.ofNat`), and to prove the integer comparison by casting both
  sides of the `Nat` comparison (`Int.ofNat_le`). (5) `omega` does not
  reduce `(⟨j, hj⟩ : Fin G).val` to `j` reliably, and structure fields are
  not visible to it; the code extracts the fields first and uses
  `Nat.not_le.mp` instead of `omega` for the negated comparison.
- **Recommended next packet.** The `(BND)` stage with a `Runs` derivation
  (the boundary comparison is the next unrefined stage), then the `(S)`
  branch, then the short-circuit assembly of all stages into one `Runs`
  for the whole guard with an `O(nL)` total cost and output bit
  `psiOK`.
- **Branch and commit.** `research/506-s50-leanq16-20261217`, based on
  `origin/research/506-s50-leanq15-20261216` (`3fae82a3`). Lean commits:
  `Runs` determinism, `QTabMem` and `qBody_runs`; `groupBit_eq`;
  `qLoop_runs`; `qFin_runs` and `qCode_runs`; registration.

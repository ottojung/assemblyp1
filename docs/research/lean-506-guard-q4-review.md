# Independent review of the guard `(Q)` chain, items 1-4 (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **PASS with repairs for items 1-4; items 5-6 (`Qconj_tail`, discharge
of `hQ`) correctly remain OPEN and are NOT formalized.** Session 50,
2026-12-15, review branch `research/506-s50-leanq4chk-20261215`, based on
`origin/research/506-s50-leanq4-20261215` (`9566fd14`) with current
`origin/optimal-noisy` merged in. The reviewed source commit is `9566fd14`
(new module `AssemblyP1/Noisy5BLGuardQ4.lean`, note
[lean-506-guard-q4-506.md](lean-506-guard-q4-506.md), gap-map entry E40).
Exactly `epsilon = 1/20`; no other noise rate is considered. No milestone
completion, `(GUARD)`, Theorem SG/SP, runtime or general lower-bound claim is
made or implied.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
exactly `eps = 1/20`; `h >= L >= 2`; estimator gets neither `h` nor `B`).
This review changes no goal.

Independent checker: [verify_506_guard_q4_review.py](verify_506_guard_q4_review.py)
(pure `fractions.Fraction`/integer arithmetic; finite checks [A]-[C] below).

## Verdicts

| Packet check | Verdict | Evidence |
|---|---|---|
| (1) Build new module and root with `lake --wfail` | **PASS** | Module: `Built AssemblyP1.Noisy5BLGuardQ4 (192s)`, 9162 jobs. Root: 10046 jobs. Both `--wfail`, `LEAN_NUM_THREADS=1`, one target at a time. |
| (2) `#print axioms` on every new endpoint | **PASS** | 13 endpoints at `AssemblyP1.lean:1886-1898`; each `[propext, Classical.choice, Quot.sound]` only. |
| (3) Forbidden constructs | **PASS** | Literal grep hits only the doc comment (`Noisy5BLGuardQ4.lean:17-18`); no code occurrence of `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe`/`opaque`/`extern`. |
| (4) Statements mean what the note says; hypotheses non-vacuous at the guard | **PASS with repair** | Semantics match (Section 3). Repairs: item-3 table cell now lists all hypotheses; non-vacuity under the gate checked independently ([C], Section 3), while its Lean discharge for `qGroup` remains part of open item 5, as the note already states. |
| (5) `binom_tail_le` for all `u >= 3`, actual `G_Q` and `q`; exact numeric content `u = 3..200` | **PASS** | Lean statement at `Noisy5BLGuardQ4.lean:357`. Independent exact check [A] passes for `u = 3..200`; tightest at `u = 3` (margin factor `1253.607807`). Ingredients checked in [B]. |
| (6) Docs/gap map honest; `hQ` still a hypothesis | **PASS with repairs** | Source note Sections 0/5/7 and E40 `OPEN` are honest. Repairs R1-R4 below (count/lines, table hypotheses, reviewed pointer, E40 audit status). `hQ` confirmed at `Noisy5BLGuardLag.lean:226`. |

Overall for merge into `optimal-noisy`: **PASS with repairs** (repairs applied
on this review branch). Nothing in items 5-6 is proved by this review.

## 1. Builds and axioms (checks 1-3)

Independent rerun on `billy-dev` (Lean `v4.34.0`, `LEAN_NUM_THREADS=1`;
Mathlib from the copied `.lake` cache, not built from source):

* `lake build --wfail AssemblyP1.Noisy5BLGuardQ4` -- success, 9162 jobs
  (`Built AssemblyP1.Noisy5BLGuardQ4 (192s)`), matching the note's count.
* `lake build --wfail AssemblyP1` -- success, 10046 jobs, matching the note.

The root build prints, for lines 1886-1898 of `AssemblyP1.lean`, exactly:

`avgP_congr`, `sum_sq_sub_mean_le`, `groupQhat_le_groupA`, `Qhat_le_groupA`,
`groupAvg_sub_const`, `avgP_groupAvg_centered_sq`,
`avgP_noisy_groupA_centered_sq`, `eventProb_eq_avgP`, `avgP_le`,
`avgP_indicator_le`, `avgP_bad_group_le`, `GQ_div_le_quarter`,
`binom_tail_le` -- each depending only on
`[propext, Classical.choice, Quot.sound]` (standard axioms only).

This independently confirms the note's "kernel-checked" claim for items 1-4.
(No `sorryAx` appears.)

## 2. Forbidden constructs (check 3)

`grep -nE '\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|opaque|extern)\b'`
on `AssemblyP1/Noisy5BLGuardQ4.lean` returns only lines 17-18, the module
doc comment saying none is used. No code occurrence exists.

## 3. Semantics and non-vacuity (check 4)

The Lean objects are the ones the note describes:

* `GQ u = 6u+25` (`Noisy5BLGuardPsi.lean:382`);
  `qGroup n G j = {i : j*n/G <= i < (j+1)*n/G}` (line 392), the balanced
  consecutive partition whose block sizes are `floor(n/G)` or `ceil(n/G)`.
* `Qhat u r j = groupQhat r (qGroup n (GQ u) j)` (lines 407-408), and
  `groupQhat` is `(1/m) sum_i sum_a (X_{ia} - Xbar_a)^2` (lines 402-404).
* `A_j` is new in Q4: `groupA S r s = groupAvg (Zstar S) r s`
  (`Noisy5BLGuardQ4.lean:58-60`), i.e. `(1/m) sum_{i in s} Z*_i` with
  `Z* y = sum_a (readCount y a - mLetter S L a)^2`
  (`Noisy5BLGuardQ2.lean:43`). `Qhat_le_groupA` (line 136) is the pointwise
  `Qhat_j <= A_j`, and handles the empty-group case separately, so no
  nonemptiness hypothesis is hidden.
* `tauQ L n u = sqrt(49 L^2 (u+2)/n)` (`Noisy5BLGuardPsi.lean:411-412`),
  `tauQ^2 = 49 L^2 (u+2)/n` (line 414).
* The read law is the literal repository law: `noisy5Law S L =
  noisyLaw (1/20) S L` (`Noisy5AdjacentLower.lean:52`), the uniform-start
  rotation-window law through the 5% symmetric product channel. `avgP`
  (`Noisy5BLGuardRandomRepair.lean:1476`) is expectation under the product
  of coordinate laws; with the constant family `fun _ => noisy5Law S L` it
  is the iid law, and `eventProb_eq_avgP` (Q4 line 241) identifies it with
  `eventProb` (`FiniteReadRecovery.lean:93`). Hence the probability in
  `avgP_bad_group_le` (Q4 lines 290-293) is under the literal read law, at
  `h = L` via hypothesis `hSL : S.len = L`, with centre `29L/300 = E Z*`
  (`expect_Zstar` at `h = L`) and variance input `Var(Z*) <= L^2/2`
  (`varNoisy_Zstar_le`, Q3). The second-moment identity
  `avgP_noisy_groupA_centered_sq` (lines 223-227) is exactly
  `E[(A_j - 29L/300)^2] = Var(Z*)/m`.

Hypotheses of `avgP_bad_group_le` are `m != 0`, `n > 0`, `n <= 2 G_Q m`
(plus `hSL`). They are not vacuous where the guard applies: the guard gate
(`Noisy5BLGuardPsi.lean:58-59`) requires
`n >= 10^7 * L * (u + ceil(log2 L) + 3)`, and `PsiUc_accept_large_rotate`
uses `L >= 18`, `u >= 3`. Writing `n = q0 * G + r` (`0 <= r < G`), the gate
gives `q0 >= 1` (already `10^7 * 18 * (u+8) > 6u+25`), every `qGroup` block
has size at least `q0 >= 1`, and `2*G*q0 - n = G*q0 - r > 0`, i.e.
`n <= 2 G m` for every block. Checker part [C] verifies this exactly
(including the boundary blocks) for `L` in `18..40, 64, 100, 1000, 10^6`
and `u` in `3,4,5,10,100,10^3,10^6` at the smallest gate-allowed `n`
(945 blocks). This arithmetic is **not** formalized in Q4: per the note's
Section 7 and this review, proving `qGroup` satisfies the size hypothesis
in Lean is part of the open item-5 assembly. The finite check shows the
hypotheses are genuinely satisfiable at the guard parameters; it does not
discharge them in the kernel.

## 4. The binomial tail (check 5)

`binom_tail_le` (Q4 line 357) states, for every `u >= 3`, with the guard's
`G_Q = 6u+25` and `q = G_Q/(49(u+2))` (the one-group bound of item 3):

`C(G_Q, G_Q/2+1) * q^(G_Q/2+1) <= 2^-(u+2)`.

The Lean proof (crude but valid) uses `C(G,k) <= 2^G`, `q <= 43/245`, and
`2^(7u+27) <= (245/43)^(3u+13)` by induction from `u = 3`. Checker [A]
recomputes `C(G,k) q^k <= 2^-(u+2)` exactly for `u = 3..200` (all pass;
tightest at `u = 3`, where `2^-(u+2)/(C q^k) = 1253.607807`), and [B]
verifies `q <= 43/245`, `C(G,k) <= 2^G`, `2^48 <= (245/43)^22`,
`2^7 <= (245/43)^3` and the propagated inequality. The kernel-checked
theorem covers all `u >= 3`; the finite range is an independent cross-check
of the numeric content, not a substitute for the universal proof.

## 5. Docs, gap map and `hQ` (check 6)

Honest as written, with repairs R1-R4 applied on this branch:

* R1: Q4 note Section 6 said "all 12 Q4 theorems (lines 1885-1899)";
  corrected to 13 theorems, lines 1886-1898 (confirmed by grep and build).
* R2: mapping-table item 3 now lists all hypotheses
  (`m != 0`, `n > 0`, `n <= 2 G_Q m`, `h = L`).
* R3: "has not been independently reviewed" replaced by a pointer to this
  review.
* R4: gap-map E40 gains `AUDIT`/`AUDIT-STATUS` lines; label stays `OPEN`.

Confirmed directly in source: `PsiUc_accept_large_rotate` still takes
`hQ : 1 - BQ <= eventProb (noisy5Law S L) n (fun r => Qconj u r)` as a
hypothesis (`Noisy5BLGuardLag.lean:226`; docstring lines 217-218). The Q4
note (Sections 0, 5, 7) and E40 both state `Qconj_tail` and the `hQ`
discharge are NOT formalized, missing exactly the factorization of a
conjunction over disjoint `qGroup` blocks of the iid product measure. No
claim about `(GUARD)`, Theorem SG, Proposition SP, runtime, or any other
noise rate appears.

## Ledger

- **Question.** Independently review the new Lean work for #506 milestone 3
  at exactly `epsilon = 1/20` (branch `origin/research/506-s50-leanq4-20261215`
  at `9566fd14`) before merging into `optimal-noisy`: builds, axioms,
  forbidden constructs, statement semantics and non-vacuity of hypotheses,
  the all-`u` binomial tail, and docs/gap-map honesty.
- **Result.** PASS with repairs for items 1-4 (`Qhat_le_groupA`,
  `avgP_noisy_groupA_centered_sq`, `avgP_bad_group_le`/`GQ_div_le_quarter`,
  `binom_tail_le`); items 5-6 confirmed OPEN and correctly described as not
  formalized. Repairs R1-R4 applied as signed commits on the review branch.
- **Epistemic class.** Kernel-checked Lean (independent rebuild + axiom
  printout); exact finite computation for `u = 3..200` and the gate
  non-vacuity grid; source inspection for semantics and `hQ`.
- **Assumptions.** Repository read model at exactly 5% symmetric
  substitution; `h = L` where the theorems require it; guard parameters
  `L >= 18`, `u >= 3` and the gate bound when assessing non-vacuity.
- **Evidence.** Independent `lake build --wfail` (9162 and 10046 jobs);
  `#print axioms` lines 1886-1898 all standard; grep clean in code;
  [verify_506_guard_q4_review.py](verify_506_guard_q4_review.py) parts
  [A]-[C] all pass.
- **Failed approaches.** None for items 1-4. One self-inflicted background
  wait loop matched its own command line and was killed before the first
  build attempt; the build was then rerun cleanly (no effect on results).
  Items 5-6 were not attempted: the block-factorization lemma for
  conjunctions over arbitrary disjoint `qGroup` blocks is still missing.
- **Recommended next packet.** Prove the missing block-factorization lemma
  for `eventProb`/`avgP` over the consecutive `qGroup` partition (including
  the Lean discharge of `m != 0` and `n <= 2 G_Q m` under the gate), assemble
  `Qconj_tail` by the union bound with items 3-4, then remove `hQ` from
  `PsiUc_accept_large_rotate`.
- **Branch and commit.** `research/506-s50-leanq4chk-20261215`, based on
  `origin/research/506-s50-leanq4-20261215` (`9566fd14`) merged with
  `origin/optimal-noisy`; this note and repairs are in the signed commits at
  the head of that branch (see `git log`).

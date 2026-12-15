# Independent review of the guard `(Q)` chain, items 5-6 (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **PASS with repairs R1-R3 for the `(Q)` chain.** Session 50,
2026-12-15, review branch `research/506-s50-leanq5chk-20261215`, based on
`origin/research/506-s50-leanq5-20261215` (`ec577415`, already merged with
`origin/optimal-noisy`) and re-merged with the current `origin/optimal-noisy`.
The reviewed source commits are `4045414c` (module
`AssemblyP1/Noisy5BLGuardQ5.lean` plus the root registration) and `7e225976`
(note [lean-506-guard-q5-506.md](lean-506-guard-q5-506.md) and the E40
update), both contained in `ec577415`. Exactly `epsilon = 1/20`; no other
noise rate is considered. No milestone completion, `(GUARD)`, Theorem SG/SP,
runtime or general lower-bound claim is made or implied.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
exactly `eps = 1/20`; `h >= L >= 2`; estimator gets neither `h` nor `B`;
uniform-in-`B` sample target; `O(nL)` worst-case word-RAM). This review changes
no goal and proves no new general statement: every mathematical claim cited
here is either kernel-checked in the reviewed module or an exact finite
computation.

Independent checker: [verify_506_guard_q5_review.py](verify_506_guard_q5_review.py)
(pure `fractions.Fraction`/integer arithmetic; finite checks [A]-[F] below).

## Verdicts

| Packet check | Verdict | Evidence |
|---|---|---|
| (1) Build new module and root with `lake --wfail` | **PASS** | Module: `Built AssemblyP1.Noisy5BLGuardQ5 (226s)`, 9163 jobs. Root: 10047 jobs. Both `--wfail`, `LEAN_NUM_THREADS=2`, one target at a time; no warnings. Counts match the note. |
| (2) `#print axioms` on every new endpoint | **PASS** | 12 endpoints at `AssemblyP1.lean:1900-1911`; each reports only `[propext, Classical.choice, Quot.sound]`. No `sorryAx`. |
| (3) Forbidden constructs | **PASS** | Grep hits only the module doc comment (`Noisy5BLGuardQ5.lean:18-19`); no code occurrence of `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe`/`opaque`/`extern`. |
| (4) Statements mean what the note says; non-vacuous at the guard | **PASS** | Semantics match (Section 3). Independence is stated for the literal repository read law and uses disjointness essentially; the union-bound event is the one `Qconj` needs; `PsiUc_accept_large_rotate_noQ` has no `hQ`-type hypothesis and its hypotheses are satisfiable at `L = 18`, `u = 3`, `n = 10^11` ([E]). |
| (5) Composed probability bound matches the note, exactly for `u = 3..200` | **PASS** | Total failure is exactly `9*2^-(u+3) = (9/8)*2^-u` ([A]), with the `(Q)` tail `2^-(u+2)` exact ([B]); accept constant at `u = 3` is `55/64`. |
| (6) Docs and gap map honest; E40 label justified | **PASS with repairs** | Source note and E40 are substantively honest. Repairs R1-R3: the "every theorem" count, the stale audit pointers, and the stale E40 `AUDIT` field inherited from the Q4 review. |

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (repairs applied on this review branch); every packet item passes after the repairs.

The label applies to the `(Q)` chain only: the accept side still leaves the
`(S)` conjunct (abstract `Sconj`) and the runtime statement unformalized, and
this review does not claim them.

## 1. Builds and axioms (checks 1-3)

Independent rerun on `billy-dev` (Lean `v4.34.0`, `LEAN_NUM_THREADS=2`;
`.lake/packages` and `.lake/build` copied from `/home/lubko/ap1-506/check`
with `cp -a`, so Mathlib was not built from source and the originals were not
modified):

* `lake build --wfail AssemblyP1.Noisy5BLGuardQ5` -- success, 9163 jobs
  (`Built AssemblyP1.Noisy5BLGuardQ5 (226s)`), matching the note's count.
* `lake build --wfail AssemblyP1` -- success, 10047 jobs, matching the note.

The root build prints, at `AssemblyP1.lean:1900-1911`, exactly the twelve
registered endpoints `avgP_mul_indep`, `avgP_prod_indep`, `qGroup_card`,
`sum_qGroup_card`, `qGroup_card_pos`, `qGroup_card_ge`, `disjoint_qGroup`,
`card_qBad_of_not_Qconj`, `eventProb_card_qBad_le`, `Qconj_tail`,
`Qconj_accept`, `PsiUc_accept_large_rotate_noQ`, each depending only on
`[propext, Classical.choice, Quot.sound]` (standard axioms only). This
independently confirms the kernel-checked claim for the endpoints the packet
names.

## 2. Forbidden constructs (check 3)

`grep -nE '\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|opaque|extern)\b'`
on `AssemblyP1/Noisy5BLGuardQ5.lean` returns only lines 18-19, the module doc
comment saying none is used. No code occurrence exists.

## 3. Semantics and non-vacuity (check 4)

The Lean objects are the ones the note describes:

* The read law is the literal repository law: `noisy5Law S L =
  noisyLaw (1/20) S L` (`Noisy5AdjacentLower.lean:52`), the circular
  uniform-start oriented read law through the 5% symmetric product channel
  (`NoisyReadModel.lean:136`). `avgP` (`Noisy5BLGuardRandomRepair.lean:1476`)
  is expectation under a product of coordinate laws; with the constant
  family `fun _ => noisy5Law S L` it is the iid read law, and
  `eventProb_eq_avgP` (`Noisy5BLGuardQ4.lean:241`) identifies it with
  `eventProb` (`FiniteReadRecovery.lean:93`).
* `avgP_mul_indep` (`Noisy5BLGuardQ5.lean:98`) is a general product-measure
  statement for arbitrary coordinate pmfs `p`, not a statement about a
  special law. `eventProb_card_qBad_le` applies it literally with
  `p = fun _ : Fin n => noisy5Law S L`, so the independence used is iid over
  reads. The disjointness hypothesis is used essentially (the case `0 in s`
  requires `0 notin t`); it is not decorative: at `n = 1`, `s = t = {0}`,
  `f = g = r_0` and uniform `p`, `E[f*g] = 1/2` while `E f * E g = 1/4`
  (checker [D]).
* `qGroup n G j = {i : j*n/G <= i < (j+1)*n/G}` (`Noisy5BLGuardPsi.lean:392`)
  is the balanced consecutive partition. The module proves
  `qGroup_card`, `qGroup_lt`, `disjoint_qGroup`, `sum_qGroup_card`,
  `qGroup_card_pos` and `qGroup_card_ge` with the stated hypotheses
  (`j < G`, `G <= n`); the last two supply exactly `m != 0` and
  `n <= 2 G m` to `avgP_bad_group_le`. Checker [C] exhausts the partition
  facts for `n = 1..150`, `G = 1..n` (573800 blocks).
* The union-bound event is the one `Qconj` needs. `Qconj u r` is
  `G_Q/2+1 <= #{j | Qhat_j <= 29L/300 + tau_Q}` (`Noisy5BLGuardPsi.lean:425`),
  `qBad S u r j` is `29L/300 + tau_Q < A_j` (`Noisy5BLGuardQ5.lean:430`), and
  `Qhat_j <= A_j` (`Noisy5BLGuardQ4.lean:136`). Hence `not Qconj` gives at
  most `G_Q/2` groups good for `Qhat`, hence at most that many good for `A`,
  hence at least `G_Q/2+1` bad groups, using `G_Q = 6u+25` odd:
  `card_qBad_of_not_Qconj` (`Noisy5BLGuardQ5.lean:447`), the exact counting
  step checked in [F]. `Qconj_tail` then applies `eventProb_mono` to this
  event, the union bound and the Q4 binomial tail.
* `eventProb_card_qBad_le` (`Noisy5BLGuardQ5.lean:494`) bounds exactly
  `Pr[G_Q/2+1 <= #bad]` by `C(G_Q, G_Q/2+1) q^(G_Q/2+1)` with
  `q = G_Q/(49(u+2))`; the proof is the indicator union bound over
  `k`-subsets, product factorization by the disjoint `qGroup` blocks, and
  `avgP_bad_group_le` per block.
* `PsiUc_accept_large_rotate_noQ` (`Noisy5BLGuardQ5.lean:661`) has the same
  hypotheses as `PsiUc_accept_large_rotate` (`Noisy5BLGuardLag.lean:219`)
  except that `BQ` and `hQ : 1 - BQ <= Pr[Qconj]` are gone; `BQ` is
  instantiated to `2^-(u+2)` and `hQ` is supplied by `Qconj_accept`. There is
  no remaining hypothesis that restates `Qconj_tail` in other words: `hL`,
  `hn`, `hu`, the two thresholds, `hg`, `Sconj`, `hgate` and `hprim` are all
  hypotheses of the original theorem, and `GQ u <= n` is derived from
  `hgate` by `GQ_le_of_gate` (which needs `1 <= L`, here `18 <= L`). The
  original statement is unchanged: the branch diff against
  `origin/optimal-noisy` touches only `AssemblyP1.lean`, the new Q5 module,
  the Q5 note and the gap map.

Non-vacuity at the guard parameters. The guard regime is `L >= 18`,
`u >= 3`, `gate L u n = true` (`n >= 10^7 L (u + ceil(log2 L) + 3)`), plus
the two thresholds. Checker [E] verifies the witness `L = 18`, `u = 3`,
`n = 10^11` exactly: `ceilLog2 18 = 5`, `gate = 1.98e9 <= n`,
`2^28*18*(3+2+log 18) <= n` and `2^29*18*(3+log 18) <= n` (using the rigorous
bound `log 18 < 3`, justified by the partial exponential series being below
`e^3`), `GQ 3 = 43 <= n`, and the accept constant `1 - 9/64 = 55/64 > 0`.
The candidate data are also satisfiable: `g = S`, `d = 0` is a rotation of
`S` (`cycIdx` of an index below `S.len` is that index), `Sconj := fun _ =>
True`, and `S = A^17 C` is primitive because a single `C` rules out every
period `H < 18` with `H | 18`; the repository's
`primitive_of_one_count` (`DeBruijnLoop.lean:183`) is the formal route for
that last step. The primitive/rotation part is a mathematical argument, not
a kernel check in this review; the numeric hypotheses are exact finite
computations. Given the kernel-checked theorem, a witness of all hypotheses
with a positive conclusion rules out vacuity.

## 4. The composed probability bound (check 5)

Substituting `BQ = 2^-(u+2)` (the `Qconj` tail) into the conclusion of
`PsiUc_accept_large_rotate` gives the total failure term

`((2^-(u+2) + 2^-(u+2) + 2^-(u+3) + 2^-(u+2)) + 2^-(u+2))`,

the expression displayed in the note and in the Lean statement at
`Noisy5BLGuardQ5.lean:669-670`. Checker [A] computes it with exact fractions
for `u = 3..200`: it equals `4*2^-(u+2) + 2^-(u+3) = 9*2^-(u+3) =
(9/8)*2^-u`, lies strictly between `2^-u` and `2^-(u-1)`, and the accept bound
`1 - 9*2^-(u+3)` is positive (largest total failure at `u = 3`, `9/64`; accept
`55/64`). In particular the composed bound is `1 - 1.125*2^-u`, slightly above
`1 - 2^-u`; neither the note nor the Lean statement claims `2^-u`.

Checker [B] independently recomputes the `(Q)` input
`C(G,k) q^k <= 2^-(u+2)` with `G = 6u+25`, `k = G//2+1 = 3u+13`,
`q = G/(49(u+2))` for `u = 3..200` (all pass; tightest at `u = 3`,
`2^-(u+2)/(C q^k) = 1253.607807`). The universal statement is the
kernel-checked `binom_tail_le` (`Noisy5BLGuardQ4.lean:357`, audited in the Q4
review); the finite range is only an independent cross-check.

## 5. Docs, gap map and honesty (check 6)

The note's mapping table matches the registered endpoints, its Section 5
("what is and is not formalized") is honest, and it names the remaining
accept-side gaps: the `(S)` conjunct (abstract `Sconj`), the runtime
statement, the strong `(GUARD)` as a whole, Theorem SG-2L, Theorem SG,
Proposition SP, lower bounds, other noise rates and milestone completion.
The E40 label change is justified in the narrow sense of E40's node,
"Psi_U accept-side (Q) chain": the chain is now closed under the stated
hypotheses (`h = L`, `u >= 3`, `G_Q <= n`, and the remaining hypotheses of
`PsiUc_accept_large_rotate`), and the note does not claim the rest of the
accept side.

Three documentation defects were repaired:

* **R1 (count).** The note said "Every theorem of the module is printed with
  `#print axioms` in `AssemblyP1.lean`". The module has 31 theorems but only
  the 12 endpoints at `AssemblyP1.lean:1900-1911` are printed. Corrected to
  the registered endpoints (the sentence now matches the later, accurate
  "all 12 registered Q5 theorems").
* **R2 (audit pointers).** The note's Status, Section 5, Section 7 and Ledger
  still said "no independent audit yet". They now point to this review.
* **R3 (E40).** Before this review E40's `AUDIT` field still cited
  [lean-506-guard-q4-review.md](lean-506-guard-q4-review.md), whose Section 5
  says items 5-6 are *not* formalized, while E40's `STATUS` already claimed
  Q5 proved. That was stale. E40 now cites this review, and its label is
  `PROVED-AUDITED`; the tree line is updated to agree.

`python3 docs/research/verify_506_m2_gap_map.py` prints `OK`, and
`python3 scripts/check-research-docs.py` passes on this branch.

## Repairs

All repairs are on this review branch as signed commits:

* R1: `docs/research/lean-506-guard-q5-506.md` Section 0, "every theorem"
  corrected to the twelve registered endpoints.
* R2: the same note's Status, Section 5, Section 7 and Ledger now cite this
  review instead of saying that no audit has happened.
* R3: `docs/research/m2-gap-map-506.md` E40 `AUDIT`/`AUDIT-STATUS` now cite
  this review, `LABEL` is `PROVED-AUDITED`, and the tree line agrees.

## Ledger

- **Question.** Independently review the new Lean work for #506 milestone 3
  at exactly `epsilon = 1/20` (branch
  `origin/research/506-s50-leanq5-20261215` at `ec577415`, module
  `AssemblyP1/Noisy5BLGuardQ5.lean`, note `lean-506-guard-q5-506.md`, E40)
  before merging into `optimal-noisy`: builds, axioms, forbidden constructs,
  statement semantics and non-vacuity, the composed probability bound, and
  docs/gap-map honesty.
- **Result.** PASS with repairs R1-R3. All twelve endpoints are
  kernel-checked with standard axioms only; the independence lemma is the
  literal iid read law and needs disjointness; the union bound is the event
  `Qconj` needs; `PsiUc_accept_large_rotate_noQ` has no `hQ`-type hypothesis
  and is non-vacuous at the guard parameters; the composed constant is
  exactly `9*2^-(u+3)`. E40 is `PROVED-AUDITED` for the `(Q)` chain.
- **Epistemic class.** Kernel-checked Lean (independent rebuild and axiom
  printout); exact finite computation for the numeric content and small
  instances; source inspection for semantics and hypotheses. No new proof
  and no independent audit of the Q4/Q3/Q2 foundations is claimed here.
- **Assumptions.** The repository read model at exactly 5% symmetric
  substitution; `h = L` where the source theorems require it; guard
  parameters `L >= 18`, `u >= 3`, the gate bound and the two `n`-thresholds
  when assessing non-vacuity; the primitive-candidate promise is satisfiable
  (argued, not kernel-checked in this review).
- **Evidence.** Independent `lake build --wfail` (9163 and 10047 jobs);
  `#print axioms` at `AssemblyP1.lean:1900-1911` all standard; grep clean in
  code; [verify_506_guard_q5_review.py](verify_506_guard_q5_review.py)
  parts [A]-[F] all pass; `verify_506_m2_gap_map.py` prints `OK`;
  `check-research-docs.py` passes.
- **Failed approaches.** None of the packet checks failed. The first version
  of the [D] helper asserted dependence instead of testing it; it was
  corrected to return a Boolean, and no result changed. A kernel-checked
  non-vacuity witness was not attempted: it would need a concrete
  `primitiveOk` instance, for which `primitive_of_one_count` is the known
  route; the finite witness is documented instead.
- **Recommended next packet.** Extend the accept side beyond the `(Q)`
  chain: formalize the `(S)` conjunct and the runtime statement, then
  assemble `(GUARD)` and feed `PsiUc_accept_large_rotate_noQ` into it. No
  lower bound or milestone completion follows from this packet.
- **Branch and commit.** `research/506-s50-leanq5chk-20261215`, based on
  `origin/research/506-s50-leanq5-20261215` (`ec577415`) merged with
  `origin/optimal-noisy`; this note, the checker and the repairs are in the
  signed commits at the head of that branch (see `git log`).

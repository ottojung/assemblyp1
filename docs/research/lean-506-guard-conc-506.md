# Concentration inputs of `Psi_U'` in Lean: `(V)`, `(UM)`, `(BND)` and the accept-side discharge (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **research note plus kernel-checked Lean module, positive partial result.**
Session 50, 2026-12-14, branch `research/506-s50-leanconc-20261214`, based on
`origin/optimal-noisy` at `b5106010`. Author's note; not independently
audited. Exactly `epsilon = 1/20`; no other noise rate is considered. No
milestone completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).  This note changes no goal and
proves no general lower bound.

Predecessors: the candidate guard and its note
[lean-506-guard-psi-506.md](lean-506-guard-psi-506.md), the independent review
[lean-506-guard-psi-review.md](lean-506-guard-psi-review.md) (PASS with repair
R-1, which introduced `Varhat`), the mapping
[lean-506-guard-random.md](lean-506-guard-random.md), and the source notes
[full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md)
(`Psi_U'`, Lemma CV_cond, Lemma VE) and
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md)
(Proposition V-EVENT, `(I-VC)` completeness only, Theorem SG-LONG).

## 0. Result

`AssemblyP1/Noisy5BLGuardConc.lean` (namespace
`AssemblyP1.Noisy5BLGuardConc`) proves the **accept-side (completeness)
concentration** of the statistical conjuncts of `Psi_U'` at `h = L`, at the
source notes' exponents, in the repository's read law `noisy5Law`:

| Conjunct | Lean endpoint | Statement | Failure |
|---|---|---|---|
| `(V)` at `u+2` | `Vconj_tail` | `S.len = L`, `g` with `readCount g a = genomeCount S a`, `n >= 2^28 L (u+2+ln L)` | `Pr[not (V)] <= 2^{-(u+2)}` |
| `(UM)` | `UMconj_tail` | same `S`, `g`, `n >= 2^29 L (u+ln L)` | `Pr[not (UM)] <= 2^{-(u+2)}` |
| `(BND)` | `BNDconj_tail` | same `S`, `n >= 2^29 L (u+ln L)`, plus the cyclic lag identity `hlag` | `Pr[not (BND)] <= 2^{-(u+3)}` |
| accept assembly | `otherConj_accept_large` | `L >= 18`, all of the above, plus an accept bound for `(Q)` | `1 - A <= Pr[V and UM and BND and Q]` |
| `PsiUc` accept | `PsiUc_accept_large` | the above, the gate and primitivity, feeding `PsiUc_accept_strong` | `1 - (A + 2^{-(u+2)}) <= Pr[PsiUc accepts]` |

All are kernel-checked with `#print axioms` reported in `AssemblyP1.lean`
(only `propext`, `Classical.choice`, `Quot.sound` or no axioms).  They are
general statements for every `L`, `n`, `u`, genome and candidate satisfying the
hypotheses, not finite computations.

The accept assembly discharges the accept-side hypotheses that
[lean-506-guard-psi-506.md](lean-506-guard-psi-506.md) left explicit, except
for the `(Q)` accept bound; the `(S)` conjunct is vacuous for `L >= 18`
(`Sconj` stays an abstract parameter of the test, with no hypothesis on it in
`PsiUc_accept_large`).  The
`(V)` endpoints are the completeness half of the source input `(I-VTEST)`, now
`(I-VC)` in the long note after its re-audit.

## 1. What is not formalized, and why

- **The soundness clause of `(I-VTEST)` is not formalized, because it is not
  established.**  The source's `(V)` strong soundness for `h >= 2L` (guard2
  Proposition 3.2) was re-audited in
  [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) Section 8:
  its variance inputs Lemma 3.1(1), (2), (4) fail for contiguous windows
  (exact instances `A^13 C^14`, `A^18 C^18`, `A^200 C^201`, `AAACAGGC`), the
  standalone soundness statement of the variance-only test is **not
  established** by audited inputs (neither asserted nor refuted), and the
  repair note records the same in its R-5 ("`(I-VTEST)`'s soundness clause is
  not usable").  A Lean theorem cannot be stated for a claim that is not
  established.  What *is* available is Proposition V-EVENT of the long note
  (the `(V)` sum-of-margins event under `D <= L/4`), which uses Lemma MU4cond;
  the per-letter mean and variance ingredients it needs are in this module
  (`avg_Varhat`, `expect_centered_sq`, `expect_centered_fourth_le`,
  `expect_centered_sq_sub_var_sq_le`, `varNoisy_le_self`), but MU4cond and the
  sum argument are not formalized here.
- **`(Q)`.**  The per-group concentration is a Bernstein bound on the
  group-centred second moment `Qhat_j`; its variance needs `Var(Z) = O(L^2)`
  for `Z = sum_a (X_a - E X_a)^2`, which is the multinomial fourth-moment
  computation (the crude range route gives `O(L^3)` and a `1/L` exponent that
  fails for large `L`), and the median step `(I-LET2)` needs the group
  indicators to factor over disjoint read blocks.  Neither is formalized; the
  `(Q)` accept bound is the hypothesis `hQ` of `otherConj_accept_large`.
- **`(S)`** stays the explicit abstract predicate `Sconj` of
  [lean-506-guard-psi-506.md](lean-506-guard-psi-506.md); its concentration is
  the imported small-`L` test.
- **The cyclic lag identity** `hlag : lagRead g (s+1) b a = lagGenome S (L-(s+1)) a b`
  for `g` a rotation of `S` at `h = L` is a hypothesis of `BNDconj_tail`.  It is
  the composition of rotation invariance of `lagRead` and the cyclic symmetry
  `R_S(d;a,b) = R_S(h-d;b,a)`.  **Now formalized** in
  [lean-506-guard-q-506.md](lean-506-guard-q-506.md) /
  `AssemblyP1/Noisy5BLGuardLag.lean` (`lagGenome_cyclic`, `lagRead_rotate`,
  `hlag_of_rotate`), with the assembled `_rotate` forms of `BNDconj_tail`,
  `otherConj_accept_large` and `PsiUc_accept_large` that take no `hlag`.
  Note that as stated with only the letter-count hypothesis `hg`, `hlag` is
  false (`S = AACC`, `g = ACAC`, `L = 4`); the rotation hypothesis is the
  correct one.
- **Theorem SG-2L, Theorem SG, Proposition SP, the `O(nL)` runtime proof**
  and the `h >= 2L` long-guard regime are untouched.

## 2. The `(V)` concentration, precisely

Reads are `Y_1..Y_n` iid from `noisy5Law S L`; `X_{i,a} = readCount (Y_i) a`,
`Xbar_a = (1/n) sum_i X_{i,a}`, `m_a = E X_a = L/60 + lam5 L p_a` (`mLetter`),
`sigma_a^2 = Var(X_a)`, and the guard statistic is guard2's divisor-`n`
empirical variance

```
Varhat_a = (1/n) sum_i (X_{i,a} - Xbar_a)^2 .
```

The kernel-checked chain in the module is:

1. `sum_readCount_sub_Xbar`, `Varhat_eq`: for every centre `m`,
   `Varhat_a = (1/n) sum_i (X_{i,a} - m)^2 - (Xbar_a - m)^2`; hence
   `Varhat_le_mean_sq`: `Varhat_a <= (1/n) sum_i (X_{i,a} - m)^2` (R-1's
   statistic, with the nonnegative centring correction dropped).
2. `Varhat_eq_ratio_Vhat`, `avg_Varhat`: `Varhat = (n-1)/n Vhat` and
   `E[Varhat_a] = (n-1)/n Var(X_a)`.
3. `varNoisy_le_self`: at `h = L`, `Var(X_a) <= 171 L/3600`.  This uses
   `varNoisy_eq`, `Wblock = 0` at `h = L` (`Wblock_eq_zero_of_len_eq`,
   `varWindow_le_Wblock`) and `genomeFreq <= 1`.
4. `expect_centered_sq`: `E[(X_a - m_a)^2] = Var(X_a)`;
   `expect_centered_fourth_le`: `E[(X_a - m_a)^4] <= L^2 Var(X_a)` (from
   `|X_a - m_a| <= L`); `expect_centered_sq_sub_var_sq_le`: the centred square
   has second moment at most `L^2 Var(X_a)`.
5. Bernstein (`Noisy5BLTail.bernstein_one_sided`) on
   `Y_i = (X_{i,a} - m_a)^2 - Var(X_a)` with range `L^2`, variance proxy
   `L^2 * 171 L/3600`, deviation `tau/2`, `tau = tauV L n (u+2)`;
   `V_exponent_core` shows the exponent is at least `(u+4) ln 2` at
   `n >= 2^28 L (u+2+ln L)`:
   ```
   E = 0.45 (u+2) / (171/1800 + 2 sqrt(0.05 L (u+2)/n))
     >= 0.45 (u+2) / (171/1800 + 1/35000) >= (u+4) ln 2 ,
   ```
   using `sqrt(0.05 L (u+2)/n) <= 1/70000` from the sample threshold and
   `ln 2 <= 7/10`.  The union over the four letters is an inline union bound
   in `Vconj_tail` (`eventProb_exists_le` is proved in the module as a general
   lemma but is not used here), and `4 * 2^{-(u+4)} = 2^{-(u+2)}`
   (`four_mul_half_pow`).
6. `Va_eq_varNoisy`: at `h = L` and `g` with the truth's letter counts,
   `V_a(g) = Var(X_a)` (so the test centre is the true variance).

The `n >= 2^28` threshold is the source's `(V)` threshold
`2^28 L (v + ln L)` at `v = u+2` (the strong note's `(I-VTEST)` completeness
line), and it is implied by the guard gate plus `2^29 L (u + ln L)` as in the
source (`2(u+ln L) >= u+2+ln L`).

## 3. `(UM)` and `(BND)`

`(UM)`.  `UMconj_tail` applies `bernstein_two_sided` to
`((readCount (Y_i) a) - m_a)/L`, range `1`, variance proxy
`(171 L/3600)/L^2 = 171/(3600 L)`, deviation `tauUM`, using the population
centre `m_a/L = lam5 p_a + 1/60` when the letter frequencies agree (`hmfrac`;
the same identity as the imported `avg_Xbar_div`, which is not used here).  `UM_exponent_core` gives the exponent at least
`(u+6) ln 2` (from `(u+3) <= 2u` and `n >= 2^29 L (u+ln L)`), so the union
over four letters is `4 * 2 * 2^{-(u+6)} = 2^{-(u+2)}`.

`(BND)`.  For each of the `16(L-1)` coordinates
`(s,a,b)`, `xi_{s,a,b}(Y) = M(a,Y_0) M(b,Y_{L-s-1})` has
`|xi| <= alpha5^2` (`alpha5 = 59/56`, `xi_abs_le`),
`Var(xi) <= alpha5^4` (`xi_centered_second_moment`), and mean
`R_S(L-(s+1);a,b)` (`expect_xi`).  `BNDconj_tail` applies
`bernstein_two_sided` with range `2 alpha5^2`, variance proxy `alpha5^4`,
deviation `tauB`.  `BND_exponent_core` gives the exponent at least
`(u+8+ceil(log2(16L))) ln 2` at `n >= 2^29 L (u+ln L)`, using
`ceilLog2 (16L) <= 16L` (`ceilLog2_le`, `le_two_pow`) to bound `tauB <= 1/500`
(`tauB_le`); the per-coordinate failure is `2^{-(u+7)}/(L-1)`, whose
`16(L-1)`-fold sum is `2^{-(u+3)}`.

## 4. The accept assembly

`otherConj_accept_large` combines the three tails and an accept bound
`hQ : 1 - BQ <= Pr[Q]` by the four-way conjunction lemma
`eventProb_four_and_ge` (proved by unfolding `eventProb`: the pointwise
inequality `(if all four then p else 0) >= sum of the four indicators minus 3`,
since at most three of the four indicators can vanish).  Feeding
`otherConj_accept_large` into `PsiUc_accept` (with
`eventProb_OtherFull_eq` and `eventProb_congr` for `otherConj` at `L >= 18`)
leaves exactly the `(Q)` accept bound (`(S)` is vacuous for `L >= 18`);
`PsiUc_accept_large` is that corollary, proved by `PsiUc_accept_strong`.

## 5. Build and axiom evidence

Environment: billy-dev, Lean `v4.34.0`, `LEAN_NUM_THREADS=2`, one build at a
time.  The worktree `.lake` was populated by copying the package tree and
compiled artifacts from an already-built checkout (`cp -a`; the originals were
not modified), so Mathlib was not built from source.

Every declaration of the module is printed with `#print axioms` in
`AssemblyP1.lean` after the `Noisy5BLGuardPsi` block.  Each reports either no
axioms or only `[propext, Classical.choice, Quot.sound]`; none reports
`sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`.  No `sorry`, `admit`,
`axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` or `opaque`
occurs in the module.

## 6. Limitations

- Author's note; the module has not been independently reviewed or audited.
- The `(V)` result is the completeness half only; the soundness half is not
  established in the source (Section 1), so no `(V)` soundness theorem is
  claimed.
- `hlag` is an explicit hypothesis, and the `(Q)` accept bound and `(S)` are
  explicit hypotheses of the assembly.
- No claim about the strong `(GUARD)` as a whole, Theorem SG-2L, Theorem SG,
  Proposition SP, runtime, or any other noise rate.

## Ledger

- **Question.** For #506 milestone 3 at exactly `epsilon = 1/20`, formalize the
  concentration inputs of the random-half guard `Psi_U'`: `(V)` for the
  divisor-`n` statistic `Varhat`, then `(UM)` and `(BND)` from the
  kernel-checked mean identities, then `(Q)`, and discharge the corresponding
  explicit hypotheses of `PsiUc_accept` / `PsiUc_accept_strong`.
- **Result.** `(V)` completeness (`2^{-(u+2)}` at `n >= 2^28 L (u+2+ln L)`),
  `(UM)` (`2^{-(u+2)}`) and `(BND)` (`2^{-(u+3)}`, under the lag identity) are
  kernel-checked at the source exponents, together with the accept assembly
  for `L >= 18` up to the `(Q)` accept bound.  `(V)` soundness is not
  formalized because it is not established under the contiguous-window model;
  `(Q)`'s median step and variance bound, `(S)`, and the lag symmetry remain
  open.
- **Epistemic class.** Kernel-checked Lean (positive partial result) for the
  listed endpoints; source-level scope statements for the rest.  Author's
  note, not an independent audit.
- **Assumptions.** The repository read model and 5% channel (`noisy5Law`,
  `readChannel`, `baseChannel (1/20)`, `lam5 = 14/15`, contiguous circular
  uniform-start `window`), `L >= 2`, `u >= 3`; the hypotheses displayed in
  each theorem; no new modelling assumption and no new axiom.
- **Evidence.** `AssemblyP1/Noisy5BLGuardConc.lean`; the `--wfail` builds of
  the module and root; the `#print axioms` block in `AssemblyP1.lean`.
- **Failed approaches.** None of the attempted statements failed; the
  obstacles are the unestablished `(V)` soundness clause (documented, not a
  failed proof) and the `(Q)` median factorization, which needs a block
  marginalization not present in the repository.
- **Recommended next packet.** Prove the multinomial fourth moment
  `Var(sum_a (X_a - E X_a)^2) <= L^2` and the block factorization
  `avg` over a read block, closing `(Q)`; then the cyclic lag symmetry, then
  the `(V)` sum-of-margins event (Proposition V-EVENT, needs Lemma MU4cond).
- **Branch and commit.** Branch `research/506-s50-leanconc-20261214`, based on
  `origin/optimal-noisy` at `b5106010`; signed commits on that branch.

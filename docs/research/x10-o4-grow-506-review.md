# Independent audit of `x10-o4-grow-506.md`: kind DS, Lemma LT, and the growing-lag impossibility `GROW-IMP` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs R-A1-R-A8 (applied on
this review branch); not Lean-checked; no milestone completion; no
general lower bound.** Session 50, 2026-12-15, branch
`research/506-s50-o4growaudit-20261215`, based on
`origin/research/506-s50-o4grow-20261215` (`0e8b14ce`) with
`origin/optimal-noisy` (`81fa301a`) merged first. I did not write the
audited note and I did not reuse its verifier code. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is
considered.

Audited note: [x10-o4-grow-506.md](x10-o4-grow-506.md), author
verifier [`verify_506_x10_o4_grow.py`](verify_506_x10_o4_grow.py)
(`57` recorded checks, all passing on this branch; left unchanged).

Companion finite verifier of this audit:
[`verify_506_x10_o4_grow_audit.py`](verify_506_x10_o4_grow_audit.py)
(written from the definitions, sharing no code with the author's
verifier; standard library and `fractions.Fraction` only; exact
integer and rational arithmetic; no randomness; no floating point in
any decision; `63` checks, all passing on this branch).

Labels as in the audited note: **proved**, **imported audited**,
**verified finite** (exact bounded computation; evidence only for the
displayed instances), **repair**, **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Definition of kind DS: precision; inclusion of `PAIRWG2` at lag bound `2000` (tag `15`, `FULLREAD`); work accounting | **PASS with repair R-A1** (the definition is precise under its literal cost model, but it needs `1 <= d < L`, `r_d >= 1`, an explicit "no position-list skipping" clause, and the observation that `PAIRWG2`'s guard is a post-decision filter; the work accounting `sum_d r_d (L-d)` is then correct) |
| 2 | Lemma LT: failure probability at the true lag, Fourier atom, fourth moment, Paley--Zygmund, tilting constants, 200-interval Riemann tail | **PASS with repairs R-A2-R-A4** (the Fourier-atom strategy and the fourth-moment algebra are sound; the display constant `1/7` is not proved and is corrected to `1/2000`; the small-`R` Paley--Zygmund branch is not established and is narrowed away; the Gaussian Taylor sum `2332/945` is an *upper* bound, not a lower bound; the tail exponent has `y` misplaced; the good/removed factorisation needs a buffer) |
| 3 | Lemmas V, M, TILT and `E[r_d] >= (49/12500) L u` | **PASS with repair R-A5** (all constants reproduce exactly; the tilting maximiser is `435.56`, not `436.4`) |
| 4 | Theorem GROW-IMP: quantifiers, Definition P, `L >= 20000`, `B(L) <= L/4`, imports (`X5(3)` `15000 L(u+ln L)`, slice mean law, `PAIRWG2` registration) | **PASS with repairs R-A6, R-A8** (the quantifier structure is correct; the case `r_d = 0` was not handled, and the final-constant display was miscomputed although the bound itself is right) |
| 5 | Scope: no general lower bound; convolution, content-adaptive and position-sampling variants open; O4 OPEN with unchanged label; no other leaf upgraded | **PASS** |
| 6 | The verifier: rerun, `57` checks, non-vacuous | **PASS with repairs R-A7, R-A8** (all `57` pass and most are exact non-trivial computations, but one check verifies the wrong direction of the Taylor remainder, one check of `K <= 6*10^6` is vacuous, the atom-prefactor check only tests `1/2000` rather than the stated `1.04`, and no check covers the `1/7` display or the small-`R` branch) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-A1-R-A8 (applied on this review branch); every packet item passes after the repairs.>>

## 1. Method and scope

I read the audited note in full and its companion verifier, the goal
scope lock ([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)),
Definition P and Definition V in
[composition3-promise-506.md](composition3-promise-506.md) §3.2, the O4
statement and entry of [m2-gap-map-506.md](m2-gap-map-506.md), and the
notes this packet builds on:

* [x10-o4-next-506.md](x10-o4-next-506.md) with its audit
  [x10-o4-next-review-506.md](x10-o4-next-review-506.md) (PASS with
  repairs R1-R4), which supply `PAIRWG2`, `PAIRW2`, Theorems
  GCW2/GSW2/REG2 and Proposition 8.1 (`PAIRW2` stage `<= 20000 nL`);
* [x10-o4-reg-506.md](x10-o4-reg-506.md) with its audit
  [x10-o4-reg-review-506.md](x10-o4-reg-review-506.md) (PASS with
  repair R1), which supply the tag-`15` `FULLREAD` registration at
  `C = 2^4149`;
* [x10-o4-nonloc-506.md](x10-o4-nonloc-506.md) with its audit
  [x10-o4-nonloc-review-506.md](x10-o4-nonloc-review-506.md)
  (PASS with repair R1), which supply the slice mean law
  `E[Z_d^{a,c}] = (1/L)[alpha^2 L + alpha beta (m_a+m_c) + beta^2 N_d]`;
* [x10-o4-wide-506.md](x10-o4-wide-506.md) and
  [composition3-audit-506.md](composition3-audit-506.md) for the
  `PAIRW` context and the `X5` yardstick.

Then I re-derived every new statement from the definitions and
recomputed the exact claims with my own code
([`verify_506_x10_o4_grow_audit.py`](verify_506_x10_o4_grow_audit.py)):
the channel and slice-mean identities; the untilted and tilted variance
numerators as exact linear forms in `y`; the mgf coefficient; the
tilting point, shift and Cramer rate; the Gaussian integral with its
alternating remainder; the Riemann tail integral; the gate arithmetic
in both `L` regimes; the final constant; the literal `H_d` present sets
at `L = 20000`; the `D = 2000` obstruction; and an independent scaled
present-set decision logic.

## 2. Item 1: the kind DS (PASS with repair R-A1)

**What is right.** Definition DS names a genuinely restricted family:
letter frequencies over all reads, per-lag pair frequencies computed by
an explicit double loop over read subsets `R_d` whose choice does not
depend on read contents, and candidates from letter tests plus
present-set patterns plus gap constraints. Under that literal cost
model the accounting is correct: scanning one ordered pair at lag `d`
over `R_d` inspects `r_d (L-d)` summands, so the stage costs at least
`sum_d r_d (L-d)` (more if several pairs are scanned per lag), and this
is the only inequality Theorem GROW-IMP uses.

**`PAIRWG2` is included at the `PAIRW2` stage.** `PAIRW2`
(x10-o4-next Definition 3.2) has `R_d` = all `n` reads,
`D(L) = 1000` for `2000 <= L < 4000` and `D(L) = 2000` for `L >= 4000`,
uses only letter and pair frequencies, and its candidates are exactly
the A/R/B/BG present-set patterns. Its pair stage is `<= 20000 nL`
(Proposition 8.1 there), and tag `15` is the audited `FULLREAD` slot at
`C = 2^4149` (`x10-o4-reg` §2; Theorem REG2). `PAIRWG2` is `PAIRW2`
composed with `Psi_long`, but the guard only rejects an already produced
candidate, so it cannot create one: a `(P-complete)` guarded branch
forces its `PAIRW2` stage to produce the correct candidate.

**Repairs.** (i) The scanned lags must satisfy `1 <= d < L` (the inner
sum over `i < L-d` and the cost `L-d` are only meaningful there), and
`r_d >= 1` (the displayed quotient divides by `r_d (L-d)`). (ii) The
"explicit double loop" clause is load-bearing: a direct scan that
iterates only over the precomputed positions of one letter computes the
same `Zbar` at cost `r_d * m_a` instead of `r_d (L-d)` (on `H_d`,
`m_T = 1`), and escapes the lower bound; the note now says this
explicitly and lists it as excluded. (iii) The step "(P-complete)
implies (1)" argued only that the type-`R` pattern is a different
rotation class; the type-`B`/`BG` candidates carry multiplicity vectors
`B*`/`BG*` and cannot be rotations of `H_d` either. With that, a correct
output on `H_d` must be the type-`A` candidate, which requires the
`(T,C)` present set at lag `d` to be `{d}`; hence
`Pr[Zbar_d^{T,C} > thr] >= 1 - 2^-u`.

## 3. Item 2: Lemma LT (PASS with repairs R-A2-R-A4)

**The Fourier-atom strategy is sound.** Tilt at `theta*` with
`E_{theta*}[Z] = thr`, restrict the tilted expectation to the atom
`k0 = floor(R thr y)/y` just below the mean, and estimate the atom by
Fourier inversion. The fourth-moment algebra `E[X_R^4] = sum E Delta^4
+ 6 sum_{i<j} E Delta_i^2 Delta_j^2 <= 5R + 3(0.35R)^2 = 5R +
0.3675R^2` is correct, and the removed factor
`1 - 0.192 - 0.16 = 0.648` follows from it with
`t^2 <= 4*4100/(Ry)`.

**Verified constants (my verifier).** Lemma V(a): the numerator at
`y = 15000` is `4.1015`, i.e. `0.0474` above `y/3700` (and the excess
grows with `y`). Lemma V(b): `4.0266`, i.e. `0.2766` above `y/4000`.
Lemma M: the
coefficient is `0.0004316 <= 1/2000`, and the identity
`4(19/2400 + 1/16)(16/9) = 338/675` is exact. Lemma TILT: the shift at
`theta = 2000` is `1866.67 >= 1742.22 = 4000*98/225`; the rate is
`94.854 <= 95`.

**Repairs.**
*R-A2 (display and range).* The lemma printed `min{1/(7 sqrt(LR)),
5*10^-5}` while the introduction, the ledger and the proof's small-`R`
case all use `1/(2000 sqrt(LR))`; the `1/7` is not proved. In the
`R < 467` branch the written Paley--Zygmund step bounds
`E|Z_{theta*}-thr|^4` but never derives the one-sided probability
`Pr_{theta*}[S_R <= R thr]` (the needed sign or symmetry argument is
missing), and the constants `0.04/sqrt(LR)`, `(1/2000)/sqrt(LR)` are not
derived. The lemma is now stated for `R >= 467` with `1/2000`; this
loses nothing, because Theorem GROW-IMP has `r_d >= 288000`.
*R-A3 (the Gaussian integral and the tail exponent).* The alternating
Taylor series for `int_{-2}^2 e^{-s^2/2} ds` has decreasing terms, so
the `s^8` partial sum `2332/945` is an **upper** bound; the lower bound
is `538588/225225 >= 2.391` (partial sum to `s^14`). The note's
`0.3926/sqrt(lambda_g)` therefore does not follow. Also, the printed
exponent `exp(-R t^2/(11500 y))` does not match the substitution
`s = t sqrt(Ry/5750)` that the verifier's Riemann check uses (and that
the small-`t` bound `1 - cos t >= t^2/2 - t^4/24` gives); the correct
form is `exp(-R y t^2/11500)`. With the corrected Gaussian lower bound
and the note's own (loose) tail bound `5.55`, the central part is still
`>= 6.21/sqrt(Ry)` and the net atom is at least `1/2/sqrt(Ry)` (the
printed `1.04 = 6.59 - 5.55` inherited the wrong Gaussian constant).
The final `(1/2000)/sqrt(LR)` conclusion is unaffected.
*R-A4 (the good/removed split).* The characteristic function factorises
only if the good and removed index sets are independent, i.e. at chain
distance at least two. With "bad indices and their chain neighbours"
removed, a good index at distance two from a bad one is dependent on a
removed neighbour. Putting the second neighbours in a buffer (in
neither sum) restores independence; the buffer costs four good indices,
absorbed by the slack in Lemma V.

**The 200-interval Riemann tail bound.** I recomputed
`int_{1.371}^inf e^{-s^2/2} ds` with `400` left rectangles and a
different (fourth-order Taylor) upper bound for `e^{-x}`, plus the tail
beyond `4`, and got `<= 0.23` again. The check is genuine; note that
with `1/(2pi)` the resulting tail constant is `2.78`, so the printed
`5.55` (which effectively uses `1/pi`) is loose but valid.

## 4. Item 3: Lemmas V, M, TILT and the gate necessity (PASS with repair R-A5)

Lemma V(a)-(b), Lemma M and Lemma TILT are correct as re-derived above;
the only slip is the printed maximiser `436.4` (it is
`(98/225)*1000 = 435.56`), which does not affect the rate
`(9604/50625)*500 = 94.854 <= 95`. From `q_d <= 1/50` the note gets
`E[r_d] >= c0 L u (49/50)` with `c0 = 1/250`, i.e.
`E[r_d] >= (49/12500) L u`; the coefficient identity is exact.

## 5. Item 4: Theorem GROW-IMP (PASS with repairs R-A6, R-A8)

**Quantifiers.** The theorem fixes `L >= 20000` and instantiates
`u = max(3600, ceil(6 ln L))`; since `C_w` and `c_q` are absolute and the
home class is fixed independently of `u`, the resulting
`B(L) <= 6*10^6 C_w c_q` is uniform in `u`, and the fixed-`u` display
`(20000 C_w c_q/c0)(1 + (ln L)/u)(50/49)` is the same computation
without the `7/6` step. The use of Definition P is correct: `(P-
complete)` on the fixed home class at the gate `N_q(L,L,u) <=
c_q N*(L,L,2^-u)`, and the words `H_d(L)` have `|S| = L`, so `B = L` is
allowed.

**Assumptions.** `L >= 20000` and `d <= B(L) <= L/4` give
`y = L-d >= 3L/4 >= 15000`, which is exactly what Lemma V and Lemma LT
need; the note's remark that `L < 20000` is trivially covered by
`B(L) <= L/4 < 5000` is correct.

**Imports.** (I-X5) is `X5(3)`'s upper bound
`N*(L,L,delta) <= 15000 L(t + ln L)` at `t = u`
(composition3 §X5 item 3, audited PASS). (I-MEAN) is Lemma 2.1 of
`x10-o4-nonloc` at `h = L` (audited). (I-PAIRW2) is `PAIRWG2`'s
`(P-complete)` on `WIDE2`, its `(P-sound)`, `20000 nL` stage and tag-`15`
registration (`x10-o4-next` Theorems GCW2/GSW2/REG2, Proposition 8.1,
audit PASS R1-R4); the theorem itself only needs the gate and the
work constant, and the tag-`15` corollary only needs the registration.
The final constant is correct: `(20000/c0)(50/49)(7/6) =
20000*250*50*7/(49*6) = 5.952*10^6 <= 6*10^6`. The note's printed
quotient `20000*7*50/(6*4*49)` is `5952.4`, not `5.95*10^6`, and the
author's verifier checks exactly that vacuous inequality (repair R-A8).

**Repair R-A6.** On `{r_d = 0}` the present test cannot succeed, so the
failure probability is `1 >= g(c0Lu)`; Lemma LT is applied only on
`{r_d >= 1}`.

## 6. Item 5: scope (PASS)

The note claims no general lower bound and no milestone completion. It
explicitly leaves convolution (`O(nL log L)`), content-adaptive
subset/lag choice, position sampling, whole-read likelihoods and
sequential elimination open, and it says that only a method
obstruction for kind DS is proved. The gap-map change of the audited
branch is a single progress paragraph under O4; the O4 label stays
`OPEN` and no other leaf is touched. I confirm the label and the scope
lock: exactly `eps = 1/20`, no other noise rate, no claim of milestone
completion.

## 7. Item 6: the author's verifier (PASS with repairs R-A7, R-A8)

I reran `python3 docs/research/verify_506_x10_o4_grow.py`: `57/57`
checks pass, `OK`. The checks are exact `Fraction`/integer computations,
not vacuous overall: the variance/mgf/tilting constants, the gate power
comparisons, the fourth-moment and Fourier prefactors, the scaled
present-set logic, the literal `H_d` members and the `D = 2000`
obstruction. Three qualifications:

* check `gsum * F(7,44) >= F(392,1000)` verifies `2332/945 * 7/44 >=
  0.392`, but `2332/945` is an upper bound of the Gaussian integral, so
  the check does not establish the note's lower bound (R-A3); my
  verifier checks `538588/225225 * 7/44 >= 0.38` and also that the
  author's value is *not* a valid lower bound;
* the derivative check `F(1,100)/F(138,10) <= F(878,1000)` does not
  establish the claimed monotonicity of
  `(3.8 + 0.01 x) x^{-0.878}` (which in fact only holds for
  `x <= 2734`, and the relevant range is `x <= 960`); the rest of the
  `q_d` computation is exact;
* the final-constant check `F(20000*7*50, 6*4*49) <= 6000000` compares
  `5952.4` with `6*10^6` and is vacuous; the intended constant
  `20000*250*50*7/(49*6) = 5.952*10^6` is still `<= 6*10^6` (R-A8).

The atom-prefactor check also only tests the `1/2000` conclusion, not
the printed `1.04`, and no check covers the `1/7` display or the
small-`R` branch. The verifier is left unchanged; R-A7 and R-A8 record
these limits.

## 8. Repairs applied

All repairs are inline in [x10-o4-grow-506.md](x10-o4-grow-506.md) with a
dated "Repairs from the independent audit" section:

* **R-A1** (Section 2): `1 <= d < L`, `r_d >= 1`, explicit full double
  loop (position-list scanning excluded), guard-as-post-decision, and
  the type-`B`/`BG` multiplicity argument for (1).
* **R-A2** (Section 4): Lemma LT narrowed to `R >= 467`, display
  constant `1/7` corrected to `1/2000`, small-`R` branch recorded as not
  established and not used.
* **R-A3** (Section 4): Gaussian lower bound `538588/225225`, tail
  exponent `R y t^2/11500`, central constant `6.21`, net atom `1/2`.
* **R-A4** (Section 4): second-neighbour buffer for the good/removed
  factorisation.
* **R-A5** (Section 3): maximiser `435.56`.
* **R-A6** (Section 5): `r_d = 0` case.
* **R-A7** (Section 7): recorded verifier limits; the author's verifier
  is not modified.
* **R-A8** (Section 5): final-constant display corrected to
  `20000*250*50*7/(49*6) = 5.952*10^6`; the printed quotient was
  `5952.4` and its verifier check was vacuous.

No repair changes a theorem statement, a proved constant of Theorem
GROW-IMP, a class, or a label. The repaired note is not re-audited.

## Ledger

- **Question.** Is the growing-lag impossibility `GROW-IMP` for kind DS
  correct, are its imports real, does it include `PAIRWG2`, and is its
  verifier genuine?
- **Result.** Yes, with repairs R-A1-R-A8. The theorem, its quantifiers,
  the `49/12500 L u` gate necessity and the final constants are correct;
  Lemma LT's used range (`R >= 288000`) is sound. The repairs narrow
  Lemma LT (small `R`), correct the Gaussian/Taylor direction, the tail
  exponent and the `1/7` display, and sharpen the kind-DS definition.
- **Epistemic class.** Independent audit of an analytical research note;
  exact finite verification with my own code; not Lean-checked; the
  repaired note is not re-audited.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; Definition
  P/V; `L >= 20000`, `d <= B(L) <= L/4`, `u >= 3`; the audited imports
  listed in Section 1.
- **Evidence.** This review; `verify_506_x10_o4_grow_audit.py` (`63`
  checks: channel/mean identities, exact variance linear forms, mgf,
  tilting, Gaussian and Riemann constants, gate arithmetic, literal
  `H_d` facts, scaled decision logic, repaired-note text); the author's
  verifier rerun (`57/57`).
- **Failed approaches.** Reading `2332/945` as a lower bound (it is the
  `s^8` upper bound); using the note's `1/7` display (unproved); the
  one-sided Paley--Zygmund step at `R < 467` (no sign/symmetry
  argument); factorising good/removed without a buffer; reading
  `PAIRWG2`'s guard as part of the kind-DS decision stage; reading the
  `sum_d r_d(L-d)` cost as applying to position-list iteration.
- **Recommended next packet.** A growing-lag front end outside kind DS
  (a genuinely new `O(nL)` idea, since convolution is `O(nL log L)`), or
  a bandit-style lower bound for content-adaptive sequential
  elimination, or a decoder for another named subclass of
  `U \ E_16` outside `WIDE2`.
- **Branch and commit.** `research/506-s50-o4growaudit-20261215`, based
  on `origin/research/506-s50-o4grow-20261215` (`0e8b14ce`) with
  `origin/optimal-noisy` (`81fa301a`) merged first; signed commits per
  `AGENTS.md`, pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**

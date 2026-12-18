# X10 O7 anti4/anti5 audit: the `L = 465` ledger and the two-dimensional Berry-Esseen chain reproduce exactly; Lemma 2.2's forward direction and Theorem 1's displayed constants are repaired

Status: **independent audit; PASS with repairs R-O7A5-1--R-O7A5-6,
2026-12-18.** Session 50, 2026-12-18, branch
`research/506-s50-o7anti5audit-20261218`, based on
`origin/research/506-s50-o7anti5-20261218` at `2774d806` with
`origin/optimal-noisy` merged in (already contained). It audits
[x10-o7-anti4-506.md](x10-o7-anti4-506.md) (packet verifier
[verify_506_x10_o7_anti4.py](verify_506_x10_o7_anti4.py), `81` exact
checks) and [x10-o7-anti5-506.md](x10-o7-anti5-506.md) (packet verifier
[verify_506_x10_o7_anti5.py](verify_506_x10_o7_anti5.py), `76` exact
checks) at the scale of their own claims. It does **not** settle `(6.1)`
at `L = 465` or `(6.1*)`, does not prove Lemma W, does not close O7 (O7
stays **OPEN**, E27 keeps its label), proves no general lower bound and
claims no milestone completion. Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); the box
normal form LLT-1, the Hellinger criterion LLT-2 and the per-read law
LLT-3 in [lemmaw-llt-506.md](lemmaw-llt-506.md); the coefficient saddle
and `(6.1*)` in [lemmaw-saddle-506.md](lemmaw-saddle-506.md); the exact
support J1 and the product-law obstruction J2 in
[x10-o7-joint-506.md](x10-o7-joint-506.md); the band reduction A3 and the
marginal obstruction A4 in [x10-o7-anti-506.md](x10-o7-anti-506.md);
`(H-cov)` and M1--M5 in [lemmaw-multi-506.md](lemmaw-multi-506.md);
`B_L`, `n_L` in [lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2.

Companion verifier of this audit:
[verify_506_x10_o7_anti5_audit.py](verify_506_x10_o7_anti5_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; no code shared with either packet
verifier or with any other 506 verifier; `OK (690 exact checks)`
in about 20 s, peak RSS 18 MB).

Labels: **proved here**, **imported audited**, **imported standard**,
**verified finite**, **evidence**, **open**.

## 0. Verdicts

AUDIT-STATUS: <<item 1 **PASS with repairs** (the anti4 window ledger, moment tables, exact variances/covariances, `x`, `y`, `d_1`, `d_2`, correlation brackets and two-coordinate caps reproduce independently; R-O7A5-1: Theorem 2 and Lemma 2.2 overclaim - containment proves only `Pr_g[two] >= 7/8`, and `Pr_S[two] >= Pr_S[all]` gives no upper bound, so `Pr_S[two] <= 1/8` does not follow; with anti5 Theorem 2 the claimed equivalence would refute `(6.1)` at `L = 465`, which neither note claims; a two-coordinate witness is sufficient, not necessary; R-O7A5-4: the verifier does not test this direction); item 2 **PASS with repairs** (anti5's re-check of anti4, Theorem 2 and the status sections are correct; R-O7A5-2: Theorem 1 has `(5/6) tr(Sigma)` and `E|X|^4/(15n)` in §0 but `(5/12)` and `13/75` in §3/§4/§8 (verifier `13/150`), so §0 must match the proved bound; R-O7A5-3: Lemma 3.1's final `d/dt` display is not the integral of its Taylor terms - recomputing gives `(1/6) rho`, `(1/3) tr(Sigma) rho^{1/3}` and `(1/24) E|X|^4`, all tighter, so `E <= 71/10000` is unaffected; R-O7A5-6: `0.0913` and `0.0081` are the chain at the upper `q` bracket, the certified lower bounds are `0.0891` and `0.0076`, and the non-exclusions still hold); item 3 **PASS with repairs** (R-O7A5-1; the converse two-coordinate to full witness is complete); item 4 **PASS with repairs** (Lemma 3.1's Stein, exchangeability and Taylor steps are correct up to R-O7A5-3; Lemma 3.2 is correct; Lemma 3.3's constants hold, with suprema `0.39894`, `0.24197`, `0.39894`, `0.55059`, `1.19683`, and the `nabla^3` display mis-attributes `(3/5)(2/5)` where the term is `(2/5)(2/5)`, R-O7A5-5); item 5 **PASS with repairs** (the chain reproduces: `Phi(111/100) < 7/8 - 71/10000 <= Phi(113/100)`, the `d_1`, `d_2` fine brackets, `|rho_S|/5`, final `> 0.2287 > 22/100` for `u = 3` and `> 1/16` for `u = 4`; the exact `rho_S` bracket is essential, `2/1000` gives only `0.228632`; R-O7A5-6 for the displayed `u = 2, 1` values); item 6 **PASS** (`(6.1)` at `L = 465` stays OPEN and conjectured false; `(6.1*)`, `(H-cov)` and `(6.1)` in general stay open; `[4,464]` unchanged; `u <= 2` not excluded; no merged statement depends on `465`); item 7 **PASS** (the remaining gap is exactly a multi-coordinate orthant lower bound under `Pr_g >= 7/8`, or an explicit witness; the Toeplitz/DFT route rests on the audited Lemma E5; anti4's two-dimensional Berry-Esseen recommendation is delivered by anti5); item 8 **PASS** (exactly `epsilon = 1/20`, circular singleton own-length fibre, `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`, worst-case `O(nL)`; O7 OPEN, E27 keeps its label, no Lean); item 9 **PASS with repairs** (both packet verifiers rerun `OK (81)` and `OK (76)` and their mutations are real and killed; R-O7A5-4: the anti4 verifier does not test the Lemma 2.2 direction and the anti5 verifier does not pin the §0 constants; the independent audit verifier `OK (690 exact checks)` in about 20 s at 18 MB, no shared code)>>

| # | Claim | Verdict |
|---|---|---|
| 1 | anti4 note and its verifier | **PASS with repairs** (R-O7A5-1, R-O7A5-4) |
| 2 | anti5 note and its verifier | **PASS with repairs** (R-O7A5-2, R-O7A5-3, R-O7A5-4, R-O7A5-6) |
| 3 | Lemma 2.2 direction check | **PASS with repairs** (R-O7A5-1) |
| 4 | anti5 Theorem 1 and Lemmas 3.1--3.3 | **PASS with repairs** (R-O7A5-2, R-O7A5-3, R-O7A5-5) |
| 5 | anti5 Theorem 2 and the certified chain | **PASS with repairs** (R-O7A5-6, display of the non-excluded pairs) |
| 6 | Status of `(6.1)` at `L = 465` | **PASS** |
| 7 | Recommended next step soundness | **PASS** |
| 8 | Scope, O7/E27 | **PASS** |
| 9 | Verifier reruns and mutation testing | **PASS with repairs** (R-O7A5-4) |

**The repairs.**

- **R-O7A5-1** (anti4 Section 0 Theorem 2, Section 3 Lemma 2.2, Section
  6): the forward direction of Lemma 2.2 is not proved. Joint-event
  containment gives `Pr_g[w_1,w_2] >= Pr_g[all] >= 7/8` and
  `Pr_S[w_1,w_2] >= Pr_S[all]`, so `Pr_S[w_1,w_2] <= 1/8` does not follow.
  The correct statement is that a two-coordinate witness is *sufficient*
  for a full witness (that converse is proved and complete); it is not
  necessary. The sentence "exactly the two-coordinate lower-orthant
  question" and Section 6's "exact box/witness/two-coordinate
  equivalences" must be narrowed accordingly. There is a logical tension
  worth recording: anti5 Theorem 2 proves that no two-coordinate
  `(7/8,1/8)` witness exists at `L = 465`; if the claimed equivalence were
  true, `(6.1)` would be *refuted* at `L = 465`, which neither note claims
  and which no Gaussian comparison alone can establish.
- **R-O7A5-2** (anti5 Section 0 Theorem 1): the headline statement displays
  `(5/6) tr(Sigma)` and `E|X|^4/(15 n)`, but Section 3's proof, Section 4's
  display and Section 8's ledger have `(5/12) tr(Sigma)` and
  `(13/75) E|X|^4/n`, and the verifier uses `(5/12)` and `(13/150)`. With
  Lemma 3.3's `sup|nabla^3 Phi_eps| <= 1/2` and
  `sup|nabla^4 Phi_eps| <= 13/10`, Lemma 3.1 gives `(5/12)` and `(13/150)`;
  `13/75` is a conservative doubling. Section 0 must be made consistent
  with the proved bound.
- **R-O7A5-3** (anti5 Section 3, Lemma 3.1 proof): the final `d/dt`
  display is not the integral of the Taylor terms above it. Recomputing
  the three contributions gives `(1/6) rho sup|nabla^3 g|/sqrt(n)`,
  `(1/3) tr(Sigma) rho^{1/3} sup|nabla^3 g|/sqrt(n)` and
  `(1/24) rho_4 sup|nabla^4 g|/n`, not `(1/3)`, `(5/6)`, `(1/15)`. The
  corrected constants are smaller, so the Lemma is provable with them;
  the downstream `E <= 71/10000` is unaffected because it is dominated by
  the boundary term `0.0055228`.
- **R-O7A5-4** (verifier coverage): the anti4 verifier has no check of the
  Lemma 2.2 direction or of the claimed two-coordinate equivalence (its
  block [E] only checks the linear cap), and the anti5 verifier pins the
  Section 3/8 constants but not the Section 0 display. A named check of the
  containment inequality and a pin of the headline constants would catch
  R-O7A5-1 and R-O7A5-2.
- **R-O7A5-5** (anti5 Section 3, Lemma 3.3 proof, editorial): the
  `nabla^3` display uses `(3/5)(2/5)` for the `A'' A` term, but
  `|A''| <= sup|phi''| = 1/sqrt(2 pi) < 2/5`, so the term is
  `(2/5)(2/5)`; the final `0.16 + 0.212 < 1/2` still holds. The displayed
  `0.24 + 0.22` is conservative. The `nabla^4` bound `1.14 < 13/10` is
  correct.
- **R-O7A5-6** (anti5 Section 0 and Section 8): the values `0.0913`
  (`u = 2`) and `0.0081` (`u = 1`) are the chain evaluated at the *upper*
  end of the `q` bracket, not certified lower bounds. The certified lower
  bounds are `0.0891...` and `0.0076...` (the verifier checks both ends).
  The non-exclusion statements (`< 1/4`, `< 1/2`) hold a fortiori and the
  conclusion is unchanged.

## 1. Target, inputs and method

I did not write either target. I read the scope lock, the O7 and E27
entries of the gap map, both target notes and their verifiers, the earlier
`x10-o7-*` notes and reviews they cite (with their repairs in force), and
the audited imports they use: LLT-1--3 of
[lemmaw-llt-506.md](lemmaw-llt-506.md), (JC) of
[lemmaw-chern-506.md](lemmaw-chern-506.md), (JMU) of
[lemmaw-mu-506.md](lemmaw-mu-506.md), `(H-cov)` and M1--M5 of
[lemmaw-multi-506.md](lemmaw-multi-506.md), (JSAD) of
[lemmaw-saddle-506.md](lemmaw-saddle-506.md), (JANTI) of
[x10-o7-anti-506.md](x10-o7-anti-506.md), (JA2) of
[x10-o7-anti2-506.md](x10-o7-anti2-506.md), (JJOINT) of
[x10-o7-joint-506.md](x10-o7-joint-506.md), (JNEAR) of
[lemmaw-near-506.md](lemmaw-near-506.md).

I re-derived every theorem by hand and wrote an independent exact verifier
with a different internal route from both packets: the per-read moments are
direct binomial double sums (the packets use their own series), the joint
second moments use my own class decomposition and an exact two-dimensional
kernel at the special positions (validated by brute force over all `4^L`
reads at `L = 4, 5`), the square root and `Phi` brackets are my own
alternating-series/Mills-ratio and integer-bisection code, and the chain is
re-evaluated with `Fraction` arithmetic. No line of either packet verifier
is imported.

## 2. Item 1: the anti4 note and its verifier (PASS with repairs, R-O7A5-1)

**What is right.** Theorem 1 (the exact window ledger) reproduces
independently: the four profiles
`p_S(A^L) = (2/157, 155/157)`, `p_g(A^L) = (13/942, 464/471, 1/942)`,
`p_S(2C) = (2/471, 2/157, 463/471)`,
`p_g(2C) = (1/942, 1/471, 13/942, 463/471)` (second derivation by class
enumeration), `min p_g = 1/942 > eta_L`, `x = 3.93941263693...e-9`,
`y = 8.93806122899...e-7`, `y/x = 226.8881697...`, `Delta > 0` exactly at
the two windows `A^L` and `C A^{L-2} C`, every middle window at `-y` and
the two endpoints at `-x`. The variance and covariance table reproduces:
`Var_S = (0.047211698409..., 0.028012500704...)`,
`Var_g = (0.047211675577..., 0.028012477712...)`,
`Cov_S = 5.9226...e-5`, `Cov_g = -3.2876...e-5`, hence
`rho_S = 0.0016286...`, `rho_g = -0.000904...`. Theorem 3's cap
reproduces: `Q_g(x,x) = 1.314814650978...`,
`Q_S(x,x) = 1.311599280977...`, `Q_g(x/2,x/2) = 0.328703662744...`,
`Q_S(x/2,x/2) = 0.327899820244...`, `Q(x,0) = 0.489191951996...` and
`0.489192613148...`. Theorem 4 is correctly labelled evidence only, and
Section 6 correctly keeps `(6.1)` open.

**What is wrong.** Theorem 2 is stated as an exact equivalence (R-O7A5-1).
Lemma 2.1 (box = lower-orthant witness) is correct and complete. Lemma 2.2
proves only the converse (two coordinates -> full witness); the forward
direction's `Pr_S` half is the wrong direction of containment. Section 0's
bullet "that is equivalent to the same two-sided statement for the **two**
coordinates" and Section 6's "exact box/witness/two-coordinate
equivalences" are therefore not established.

**The verifier.** `OK (81 exact checks)` in about 4 s; the mutation block
is real (each of `K_L -> K_L+1`, `a_d -> -a_d`, the second `C` of `g`
moved to `L-2`, `2 Cov`, `n -> 2n`, `21/10 -> 1/2` and the `eta_L`
exponent is fed back and killed by a pinned check). It does not test
Lemma 2.2's direction (R-O7A5-4).

## 3. Item 2: the anti5 note and its verifier (PASS with repairs, R-O7A5-2, R-O7A5-3, R-O7A5-4, R-O7A5-6)

**What is right.** The re-check of anti4 (Section 2) is correct, including
the Lemma 2.2 correction and the ledger. Theorem 2 and its certified chain
reproduce exactly (Section 6). Sections 5 and 6 keep `(6.1)` open, do not
upgrade any leaf, and state the remaining gap faithfully. The verifier
(`OK (76 exact checks)` in about 82 s) tests the actual claims, and its
mutations are real (each of `K_L -> K_L+1`, `n -> 2n`, `rho_S -> -rho_S`,
the `q` bracket, `2 Var_S1`, `Var_S1 + 10^{-9}`, `E -> 1/2`, `d_1 + 1`
and the `eta_L` exponent is fed back and killed).

**What is wrong.** The headline Theorem 1 in Section 0 disagrees with
Sections 3, 4 and 8 (R-O7A5-2), Lemma 3.1's integration constants are not
derived (R-O7A5-3), and the `u = 2, 1` values in Sections 0 and 8 are not
lower bounds (R-O7A5-6). None of these affects the certified value of `E`
or the `u = 3, 4` exclusions.

## 4. Item 3: Lemma 2.2's direction (PASS with repairs, R-O7A5-1)

Write `E_two = {A(w_1) >= ell_{w_1}} cap {A(w_2) >= ell_{w_2}}` and
`E_all = {forall w: A(w) >= ell_w}`. Then `E_all subset E_two`, so
`Pr_g[E_two] >= Pr_g[E_all] >= 7/8` and `Pr_S[E_two] >= Pr_S[E_all]`; the
last inequality gives no upper bound on `Pr_S[E_two]`, which is what the
claimed `Pr_S[E_two] <= 1/8` needs. The converse is correct: if
`Pr_g[E_two] >= 7/8` and `Pr_S[E_two] <= 1/8`, set `ell_w = -eta_L` for the
other coordinates; `A(w) >= -eta_L` pointwise (JC), so `E_two subset E_all`
and the two probabilities transfer. A suggested repair sentence:
*"Lemma 2.2 (two-coordinate sufficiency). Any two-coordinate witness
extends to a full witness. Conversely a full witness gives
`Pr_g[E_two] >= 7/8` and `Pr_S[E_two] >= Pr_S[E_all]`; no upper bound on
`Pr_S[E_two]` follows."* At `L = 465` Theorem 2 of anti5 shows that no
two-coordinate `(7/8,1/8)` witness exists at all, so the sufficient route
is closed; this is exactly why the missing forward implication matters for
deciding `(6.1)`.

## 5. Item 4: Theorem 1 and Lemmas 3.1--3.3 (PASS with repairs, R-O7A5-2, R-O7A5-3, R-O7A5-5)

**Lemma 3.1.** The Gaussian Stein step
`E[Z . nabla g(W_t)] = sqrt(1-t) E[tr(Sigma nabla^2 g(W_t))]`, the
exchangeability step `E[S . nabla g(W_t)] = sqrt(n) E[X_1 . nabla g(W_t)]`
and the Taylor expansion with Lagrange remainder are correct. The last
display and its integrals are not (R-O7A5-3): with
`W_t = W^{(1)} + sqrt(t/n) X_1` and `W^{(1)}` independent of `X_1`, the
`(X_1 . nabla)^3` term enters as `sqrt(t)/(4 sqrt(n)) rho sup|nabla^3 g|`
(integral `1/6`), the smoothing difference as
`sqrt(t)/(2 sqrt(n)) tr(Sigma) rho^{1/3} sup|nabla^3 g|` (integral `1/3`)
and the fourth-order remainder as `t/(12 sqrt(n)) rho_4 sup|nabla^4 g|`
(integral `1/24`). All three are below the note's displayed values, so the
Lemma is true with the tighter constants; the proof should use them.

**Lemma 3.2.** Correct: the two-sided smoothing inequality is re-derived
from `mu((-inf,z]) <= (mu*lambda)((-inf,z+eps])` and
`nu((-inf,z]) >= (nu*lambda)((-inf,z])`, and the swap of `mu, nu`.

**Lemma 3.3.** The constants hold: a dense scan with refinement gives
`sup|phi| = sup|phi''| = 0.39894228... < 2/5`,
`sup|phi'| = 0.24197072... < 1/4`,
`sup|phi'''| = 0.55058783... < 3/5` and
`sup|phi''''| = 1.19682684... < 3/2`; the resulting `nabla^3` bound is
`0.16 + 0.2121 < 1/2` (the display's `0.24 + 0.22` is conservative and
mis-attributes `3/5` to `A''`, R-O7A5-5) and the `nabla^4` bound is
`0.6 + 0.3 + 0.24 = 1.14 < 13/10`.

**Theorem 1's constants (R-O7A5-2).** Section 0: `(5/6)` and `1/15`.
Section 3 end: `(5/12)` and `13/75`. Section 8: `(5/12)` and `13/75`.
Verifier: `(5/12)` and `13/150`. With Lemma 3.3's suprema the Lemma gives
`(5/12)` and `(13/150)`; the `13/75` is conservative. The numeric `E` is
unaffected: the boundary term `0.0055228` dominates and even the doubled
smooth terms stay below `0.005525 < 0.0071`.

## 6. Item 5: Theorem 2 and the certified chain (PASS with repairs, R-O7A5-6)

Everything is exact rational arithmetic. With `E <= 71/10000`,
`c_3 = 7/8 - 71/10000 = 0.8679` and
`Phi(111/100) = 0.8665004867572528 < c_3 <= 0.8707618877599821 = Phi(113/100)`,
so `q > 111/100`; `s_{g,1} >= 9999/10000` gives
`d_1 - z_1 > (111/100)(9999/10000) = 1.109889`, and the same for `z_2`.
The normal comparison
`|Phi_2(x,y;rho) - Phi(x)Phi(y)| <= |rho|/5` is standard (the mixed
derivative is the bivariate density, at most `1/(2 pi) < 1/5`). With
`Phi_bracket` I reproduce `Phi(1.109889-d_1) = 0.54805...`,
`Phi(1.109889-d_2) = 0.43084...`, `|rho_S|/5 = 0.0003257...`, hence the
certified `0.2287+ > 22/100` for `u = 3` and
`0.3853... > 1/16` for `u = 4`. The margin over `0.2287` is about
`6e-6`: the coarse `|rho_S| <= 2/1000` gives only `0.228632...`, so the
exact correlation upper bracket is essential to the displayed value (the
verifier records both). The displayed
`0.54805 * 0.43084 - 0.000326 - 0.0071` truncates to `0.228699...`, just
below `0.2287`; the exact brackets, not the truncated display, certify the
value.

For the weaker pairs the direction matters (R-O7A5-6): with `q` at the
*certified lower* end of its bracket the chain gives `0.089149...`
(`u = 2`) and `0.007609...` (`u = 1`); the values `0.0913` and `0.0081`
displayed in Sections 0 and 8 are the chain at the *upper* end
(`0.091356...`, `0.008113...`). Both are below `1/4` and `1/2`, so the
documented non-exclusion is correct, but only the smaller numbers are
certified lower bounds.

## 7. Item 6: status of `(6.1)` at `L = 465` (PASS)

Both notes keep `(6.1)` at `L = 465` **OPEN** and label the Gaussian evidence
(anti4 `inf P_S ~ 0.409`) as a conjecture only. `(6.1*)` outside `[4,464]`,
`(H-cov)` in general and `(6.1)` in general stay open; the exact range
`[4,464]` stays valid; no merged statement depends on `(6.1)` at `465`
(the downstream uses are at their audited scopes). The `u <= 2` pairs are
correctly not excluded. The only status-level repair is anti4's
"exactly" wording (R-O7A5-1); anti5 Sections 2, 5 and 6 already state the
correct logic.

## 8. Item 7: recommended next step soundness (PASS)

anti4's recommendation (i), a two-dimensional Berry-Esseen/Edgeworth bound
with explicit constant, is delivered by anti5 Theorem 1. anti5's
recommendation (i) - a multi-coordinate lower bound for
`Pr_S[forall w: A(w) >= ell_w]` at band thresholds under `Pr_g >= 7/8`,
or an explicit multi-coordinate witness - is exactly the remaining gap:
it is the only statement that decides `(6.1)` at `L = 465` once the
two-coordinate sufficient route is closed, and it does not assume the
unproved forward direction. The Toeplitz/DFT remark is grounded in Lemma
E5 (audited: the middle-block entry depends only on the cyclic
separation). Recommendation (ii) (`sup Gap >= 1/2` vs `< 1/2`) and (iii)
(`(H-cov)` in general via the middle-block DFT) are also correctly scoped.
No recommendation claims more than a possible route.

## 9. Item 8: scope, O7/E27 (PASS)

Both notes carry the scope lock verbatim: exactly `epsilon = 1/20`
(`epsilon = 0` excluded by scope), primitive circular singleton own-length
fibre truths, `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. Neither uses Lean, an
`axiom`, `sorry` or `admit`. Both keep O7 **OPEN**, E27's label unchanged,
Lemma W untouched, and upgrade no leaf; no claim removed by an earlier
audit is reintroduced.

## 10. Item 9: verifier reruns and mutation testing (PASS with repairs, R-O7A5-4)

- anti4 packet verifier: reruns `OK (81 exact checks)` in about 4 s;
  mutations real and killed; no check of Lemma 2.2's direction (R-O7A5-4).
- anti5 packet verifier: reruns `OK (76 exact checks)` in about 82 s;
  mutations real and killed; it pins the Section 3/8 constants but not the
  Section 0 display (R-O7A5-4).
- independent audit verifier
  [verify_506_x10_o7_anti5_audit.py](verify_506_x10_o7_anti5_audit.py):
  `OK (690 exact checks)` in about 20 s, peak RSS 18 MB
  (well under 2 GB, well under 20 min), no shared code, blocks [A]
  profiles, [B] per-read moments and brute force, [C] joint moments with
  brute-force validation, [D] exact `Delta` ledger and Bernstein caps,
  [E] every Theorem 1 constant and `E <= 71/10000`, [F] the certified
  chain for `u = 3, 4, 2, 1`, [G] statement-level mutations each fed back
  into a named check.

## 11. Ledger

**Question.** Are the anti4 two-coordinate reduction and the anti5
two-dimensional Berry-Esseen certificate correct and honestly scoped, do
they decide `(6.1)` at `L = 465`, and is the recommended next step sound?

**Result.** `(6.1)` at `L = 465` is **not decided**; the two-coordinate
sufficient route is excluded. The anti4 ledger, moments, caps and the
anti5 Theorem 2 chain reproduce exactly with independent code; Lemma 2.2's
forward direction is not proved (R-O7A5-1), anti5 Theorem 1's display is
inconsistent across its own sections (R-O7A5-2) with a constant
re-derivation needed in Lemma 3.1 (R-O7A5-3), and the displayed `u = 2, 1`
values are not lower bounds (R-O7A5-6). The certified chain gives
`Pr_S >= 0.2287 > 1/8` (resp. `0.3853 > 1/16`) whenever the
`g`-probability at the two coordinates is `>= 7/8` (resp. `15/16`), and
does not exclude `u <= 2`.

**Epistemic class.** Proved here: the recomputation of the ledger,
moments, caps and chain; the containment argument correcting Lemma 2.2;
the re-derivation of Lemma 3.1's constants. Verified finite exact: all the
pinned values with my own brackets. Imported audited: the notes' audited
imports at their scopes. Imported standard: Stein's lemma, Taylor with
Lagrange remainder, the one-dimensional Berry-Esseen constant `0.4748`,
Mills ratio bounds. No claim is upgraded.

**Assumptions.** The scope lock; exactly `epsilon = 1/20`; the two-run
pair `S_L = A^{L+5}C`, `g_L = A^{L+12}C A^{L-2}C`; `B_L`, `n_L` of
(JNEAR) with `C0 = 1`; `L = 465`; the audited imports at their scopes.

**Evidence.** Sections 2--6; both packet verifiers (`OK (81)` and
`OK (76)`) and
[verify_506_x10_o7_anti5_audit.py](verify_506_x10_o7_anti5_audit.py)
(`OK (690 exact checks)`).

**Failed approaches.**
- *The two-coordinate reduction as an equivalence.* The forward direction
  fails by containment; at `L = 465` no two-coordinate witness exists
  (anti5 Theorem 2), so the equivalence would already refute `(6.1)` -
  not claimed, not proved.
- *The Gaussian comparison without an exact error.* Now supplied at the
  two-coordinate level by Theorem 1, but it remains a two-coordinate bound.
- *One-coordinate Chernoff/Bernstein.* Fails at `L = 465` (anti3/anti4).
- *The band/min-statistic shortcut.* Containment gives the wrong direction
  of `Pr_S`.
- *Exact lower-orthant computation.* Exponential in `3^L` at
  `n_L = 2976428202914880`.

**Recommended next packet.** (i) The multi-coordinate orthant lower bound
at band thresholds (Toeplitz middle block via the DFT), or an explicit
multi-coordinate witness; (ii) `sup Gap >= 1/2` vs `< 1/2`; (iii) `(H-cov)`
in general. Repair R-O7A5-1 before any downstream use of the two-coordinate
equivalence, and R-O7A5-2/R-O7A5-3 before quoting Theorem 1's constants.

**Branch and commit.** `research/506-s50-o7anti5audit-20261218`, based on
`origin/research/506-s50-o7anti5-20261218` at `2774d806` with
`origin/optimal-noisy` merged; this review, the audit verifier and the O7
gap-map AUDIT-STATUS are committed there (signed). Not merged into
`optimal-noisy` or `main` by this packet.

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-O7A5-1--R-O7A5-6 documented here; O7 remains OPEN)

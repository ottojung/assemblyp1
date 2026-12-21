# Independent audit of the centered-weight `TB` packet (#506, milestone 2, leaf O1, `X7'` on `R3`, gap-map entry E10)

Status: **independent audit; PASS with repairs R-O1TB2-1-R-O1TB2-5,
applied on this branch to [x10-o1-tb2-506.md](x10-o1-tb2-506.md) and the O1
entry of [m2-gap-map-506.md](m2-gap-map-506.md); no Lean; no manuscript
change.** Session 50, 2026-12-21, branch
`research/506-s50-o1tb2audit-20261221`, based on
`origin/research/506-s50-o1tb2-20261221` at `3ab63ac8`, with
`origin/optimal-noisy` at `0e052c9a` merged first (it is the branch's base;
both sides of the gap map kept). Exactly `epsilon = 1/20` symmetric
substitution; no other noise rate. Milestone 2 is **not** claimed, no general
lower bound is proved, and leaf O1 stays **OPEN**.

Audited target: [x10-o1-tb2-506.md](x10-o1-tb2-506.md) with its exact
verifier [verify_506_x10_o1_tb2.py](verify_506_x10_o1_tb2.py), and the O1
paragraph it added to [m2-gap-map-506.md](m2-gap-map-506.md).

Inputs read on `origin/optimal-noisy`, the target branch and this branch, at
their audited scope: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O1 and
E10 entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all
`AUDIT-STATUS` paragraphs; [x10-o1-pair-506.md](x10-o1-pair-506.md) /
[x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) (R-O1P-1-R-O1P-3);
[x10-o1-rig2-506.md](x10-o1-rig2-506.md) /
[x10-o1-rig2-506-review.md](x10-o1-rig2-506-review.md) (R-O1R2-1-R-O1R2-3);
[x10-o1-rig-506.md](x10-o1-rig-506.md) /
[x10-o1-rig-506-review.md](x10-o1-rig-506-review.md) (R-O1R-1-R-O1R-6);
[x10-o1-lens-506.md](x10-o1-lens-506.md) /
[x10-o1-lens-506-review.md](x10-o1-lens-506-review.md) (R-O1L-1-R-O1L-7);
[x10-o1-d0-506.md](x10-o1-d0-506.md) /
[x10-o1-d0-506-review.md](x10-o1-d0-506-review.md) (R-O1D-1-R-O1D-3);
[x10-o1-tbdec-506.md](x10-o1-tbdec-506.md) /
[x10-o1-tbdec-506-review.md](x10-o1-tbdec-506-review.md) (R-O1T-1-R-O1T-8);
[x10-o1-jp-506.md](x10-o1-jp-506.md) /
[x10-o1-jp-506-review.md](x10-o1-jp-506-review.md) (R-O1JP-1-R-O1JP-7);
[x7-q3-506.md](x7-q3-506.md) / [x7-q3-audit-506.md](x7-q3-audit-506.md)
(R1-R5, branch constants and cost); the earlier O1 packets --
[x7-o1-arm-506.md](x7-o1-arm-506.md),
[x7-o1-tag0-506.md](x7-o1-tag0-506.md),
[x7-o1-tb-506.md](x7-o1-tb-506.md) with
[x7-o1-tb-review-506.md](x7-o1-tb-review-506.md) (R-TB1-R-TB7),
[x7-o1-r0-506.md](x7-o1-r0-506.md),
[x10-o1-share-506.md](x10-o1-share-506.md),
[x10-o1-fibre-506.md](x10-o1-fibre-506.md) and
[x10-o1-l5-506.md](x10-o1-l5-506.md); and
[x7-q3-506.md](x7-q3-506.md) with
[x7-q3-audit-506.md](x7-q3-audit-506.md) for the chain structure. Only
repaired forms are used; every earlier repair stays in force.

Independent verifier written for this audit:
[verify_506_x10_o1_tb2_audit.py](verify_506_x10_o1_tb2_audit.py) (no code
reuse; standard library only; exact integers and `Fraction`s, no floating
point in any decision; `135815` checks with a pinned total, about `22` s,
about `16` MB peak RSS). It recomputes the kernels from `K` with `M` inverted
by exact linear algebra, the centered kernels over *every* pattern of degree
1..4, the tensor expansion, the isolation identity on three instances with
brute-forced minimality and marginal vanishing, the chain bound on random
words and on a genuine word chain, the `L = 400` constants and crossovers,
the `L = 465` comparison, the cost/band endpoints, and it runs `15` mutations
of the packet verifier on copies.

## 0. Verdicts

| # | Packet item | Audit verdict |
|---|---|---|
| 1 | Lemma 2.1: centered kernel `G_2^v = (15/14) v_i v_{i'} + (15/784) Q`, exact maximum `mu = 1935/3136 < V` | **PASS** (the closed form is re-derived from the raw kernel; `mu` is the exact maximum and `< V`) |
| 2 | Lemma 2.2: `N_v = N_phi >= 1`, no cancellation below `r0` | **PASS** (every step re-derived; the tensor expansion is checked as a function and the identity on three instances) |
| 3 | Lemma 2.3: chain maximum `Sigma_v(k) <= mu^{r0}` | **PASS** (the per-placement product count and the averaging are correct; checked on random words and a word chain) |
| 4 | Theorem 3.1: `S in J*` whenever `560 L mu^{r0} <= C_eff`, constant `560` | **PASS** (`560 = 60*28/3` recomputed from (T3) and the absorption; the `J*` threshold is the audited Definition 5.2) |
| 5 | Corollaries 3.2-3.4: `TB cap {r0 = L}` and `TB cap {r0 = L-1}` inside `J*` for every `L >= 400`, `C_eff >= C'`; the `d0` extension and the `L = 465` factor | **PASS with repairs** R-O1TB2-1 (monotonicity range) and R-O1TB2-2 (vertex numerator only `>= 1`); the corollary conclusions are unchanged |
| 6 | `O(nL)` condition `r0 (L - span A) = O(L)` and the band `17 <= r0 <= L-2` | **PASS with repairs** R-O1TB2-3 (the `r0 <= 16` exclusion at large `L` is the import, not Corollary 3.4) and R-O1TB2-4 (the `r0 = 17` threshold crossover); the endpoints follow |
| 7 | Imports at their audited scope, in repaired form; no removed claim reintroduced | **PASS** (all eight import rows are used as repaired; `r0 <= L-1` stays OPEN and the circulation argument is not retried) |
| 8 | Scope: O1 OPEN, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`, no new axiom/`sorry`/`admit` | **PASS** |
| 9 | The verifier: rerun, `382` checks, counts pinned, fatal blocks, exact parsing, non-vacuous, at least `10` further mutations | **PASS with caveats** (rerun `OK` at `382` checks; `15` mutations tried, `14` caught, one weakening survives - see Sec. 9) |
| 10 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair** R-O1TB2-4 (the threshold phrase now carries the `L` range); no label is upgraded |

The honest summary: the new mathematics of the packet is correct after the
repairs. The centered kernel's exact maximum is really `mu = 1935/3136`, the
interaction expansion really cancels every term below `r0` so that the
centered numerator equals the separating pattern's, and the chain bound
`<= mu^{r0}` is a correct per-placement count. The constant `560` is
`60*28/3` from the audited (T3) and the absorption, and the two corollaries
do put the `r0 = L` and `r0 = L-1` bands of `TB` in `J*` for every
`L >= 400` at `C_eff >= C'`. The defects are local: a monotonicity range that
is false at `L = 1` (the application is at `L >= 400`), a vertex-numerator
lower bound `>= p` that is only `>= 1`, a band justification that silently
uses the import beyond the range of Corollary 3.4, an over-broad threshold
phrase for the `r0 = 17` band, and an interaction-order sentence in the
failed-approach record. No label is upgraded: `J* = TB` is not proved,
`TB` stays neither shown empty nor nonempty, and `O1` stays **OPEN**.

## 1. The centered kernel (item 1) -- PASS

`K(x,y) = 19/20` at `x = y` and `1/60` otherwise; I invert the `4 x 4` matrix
exactly and get `M(a,y) = 59/56` at `a = y` and `-1/56` otherwise (the
inversion is done by Gauss-Jordan over the rationals, not taken from the
note). Then:

* `G_1(x;a) = sum_y K(x,y)M(a,y) = 1[x = a]`, and `G_2(x;a,b)` reproduces
  the four values of the jp note: `V` at `a = b = x`, `59/3136` at `a = b != x`,
  `-57/3136` for `a != b` and `x in {a,b}`, `-1/3136` otherwise;
* `G_1^v(x) = v_i(x)` and the closed form
  `G_2^v(x) = (15/14) v_i(x) v_{i'}(x) + (15/784) Q_{ii'}` is checked against
  the raw double sum `sum_{a,b} v_i(a) v_{i'}(b) G_2(x;a,b)` for **every**
  pattern `phi` of degree `1..4` over the four-letter alphabet, every letter
  `x` and every index pair `(i,i')` - `4^1 + ... + 4^4` patterns. Since the
  configuration of `(v_i(x), v_{i'}(x), Q_{ii'})` is determined locally by
  whether `phi(i) = phi(i') = x`, one of them equals `x`, or neither, the
  degree-`4` sweep covers every possible configuration.
* The achievable value set is exactly
  `{1935/3136, -645/3136, 195/3136, 255/3136}`; the maximum of the absolute
  value is `mu = 1935/3136`; `mu < V` (`1935 < 3307`).
* The grouping algebra is right: `V + 53/3136 = 3360/3136 = 15/14` and
  `60/3136 = 15/784`; at the maximum `v_i v_{i'} = 9/16` and `Q = 3/4`
  gives `135/224 + 45/3136 = 1935/3136`.

The two impossible combinations `(9/16, -1/4)` and `(-3/16, 3/4)` cannot
occur, so no other value exists; the four listed ones do occur already at
degree `2`.

## 2. The isolation identity (item 2) -- PASS

Every step is re-derived and checked:

* **Tensor expansion.** `tensor_i (delta_{phi(i)} - 1/4)
  = sum_{T subset A} (-1/4)^{r-|T|} delta_{phi|T}`; checked as a function on
  all letter words of length `r` for every `phi` with `r <= 4`.
* **Marginals below `r0`.** For `|T| < r0` the balance of `S` against `C`
  gives `<E, delta_{phi|T}> = T_T(S)(phi|T) - (h/p) T_T(C)(phi|T) = 0`;
  brute-forced on every offset set below the minimal degree for three
  instances (see below).
* **The only surviving term.** `T = A` has coefficient
  `(-1/4)^{r0-r0} = 1`, and
  `T_A(E)(phi) = T_A(S)(phi) - (h/p) T_A(C)(phi)
  = (1/p)(p d_h(phi) - h e_phi)`.
* **Conclusion.** `N_v = p |<E, tensor v>| = |p d_h(phi) - h e_phi| = N_phi`;
  it is a nonzero integer because `A` separates, hence `>= 1`.

Instances checked with `r0` and the marginals re-derived by brute force:
`L = 2`, `S = 001`, `C = 01` (`r0 = 1 < L`); `L = 3`, `S = 000011`,
`C = 001` (`r0 = 2 < L`); and the `L = 3`, `r0 = L` instance of
[x10-o1-tbdec-506.md](x10-o1-tbdec-506.md) Proposition 4.3 (`S = C W`,
`|S| = 14`, `p = 7`), where the full-window identity `N_e = p|D(e)|` is
also checked. The proof uses no simplicity of `C`, no pair condition and no
singleton fibre, as the note says.

## 3. The chain maximum (item 3) -- PASS

For one placement pair `(j,j')` with `d = j - j'`, a read position is used by
both placements exactly when it is `a + j = a' + j'`, i.e. `a' = a + d`, so
the number of shared positions is `s = |A cap (A + d)|`; the other
`2(r-s)` positions are used by exactly one placement. Each shared position
contributes `|G_2^v| <= mu` and each single position `|G_1^v| <= 3/4`, so the
product is at most
`mu^s (3/4)^{2(r-s)} = mu^s (9/16)^{r-s} <= mu^r` because `9/16 < mu`.
Averaging over the `H_k` windows (`sum_w c_{H_k}(w) = H_k`) and over the
`q^2` placements gives `E[Z_v^2] <= mu^r`, and
`Sigma_v(k) = E[Z_v^2] - (E Z_v)^2 <= E[Z_v^2]`. No property of the truth is
used.

My verifier checks this on six pseudo-random exact words (lengths `2L+1` to
`4L`, offset sets of size `1..4`, all letters): for every window and every
placement pair `|prod g_t| <= mu^r`, the window average of `|prod g_t|` is
`<= mu^r`, and `Sigma_v(k) <= mu^r` from the support-sum covariance formula.
On a genuine word chain (`C = 0100`, `W = 110`, `L = 4`, `H_k = C^{2+k}W`)
the window counts satisfy `c_{H_k} = c_{H_-} + k c_C` directly from the
words, the rational form holds at every `k`, the derivative numerator equals
its linear display, the exact grid maximum is at `k = 0`, and the candidate
set of Theorem 4.2 attains it.

## 4. Theorem 3.1 and the constant 560 (item 4) -- PASS

* **`560` recomputed.** (T3) of the jp note is `m G_v^2 >= 60 V_v U^4`;
  the absorption is `m >= 3 C_eff U^4/(28L)`. Dividing gives
  `G_v^2 >= 60 * 28/3 * L V_v / C_eff = 560 L V_v / C_eff`
  (`60*28/3 = 560` exactly). The number is not taken from the note.
* **`J*` threshold.** Definition 5.2 of the jp note is
  `G_v^2 >= (560 L/C_eff) V_v`, the same form with `G_v = c_v N_v` and
  `c_v = 1` for the centered weight; the weight has entries `3/4, -1/4` and
  is training-computable.
* **The proof.** On the training event `E`, the training numerator equals
  `|p F_v(h) - h F_v(C)|` (jp Lemma 3.3), which is `N_phi >= 1` by Lemma 2.2;
  and `V_v <= mu^{r0}` by Lemma 2.3. Hence
  `G_v^2 >= 1 >= (560 L/C_eff) mu^{r0} >= (560 L/C_eff) V_v` whenever
  `560 L mu^{r0} <= C_eff`.

## 5. The corollaries (item 5) -- PASS with repairs R-O1TB2-1, R-O1TB2-2

* **Corollary 3.2 (`r0 = L`).** At `r0 = L` the truth is `(L-1)`-balanced, so
  Theorem 2.1 of [x10-o1-tbdec-506.md](x10-o1-tbdec-506.md) gives an integer
  `h/p` and `D = c_S - (h/p)c_C` a nonzero integer circulation; the full
  window separates with `N_e = p|D(e)| >= p`. The threshold is
  `560 L mu^L <= C'`: at `L = 400` it is `2.966...*10^{-79} <= C'`, and
  `L mu^L` is decreasing for `L >= 2`.
  **R-O1TB2-1:** the note said "decreasing for `L >= 1`", which is false at
  `L = 1` (`2 mu^2 > mu`); the exact step is `mu < 2/3 <= L/(L+1)` for
  `L >= 2`. The conclusion (`L >= 400`) is unchanged.
* **Corollary 3.3 (`r0 = L-1`), case 2** (`A_v` does not separate): the vertex
  marginals agree, so every offset set inside `[0,L-2]` is balanced; a
  separating `A` of size `L-1` must contain `L-1`, hence has span `L-1` and
  `q = 1`. The threshold `560*400*mu^399 = 4.807...*10^{-79} <= C'` holds and
  `L mu^{L-1}` is decreasing for `L >= 2`.
* **Corollary 3.3, case 1** (`A_v` separates): the conclusion `N_v >= 1`
  holds, but the displayed justification `N_v = N_phi >= p` is not valid.
  **R-O1TB2-2:** `N_u = |p d_h(u) - h e_u|` is a nonzero integer, hence
  `>= 1`; for `e_u = 0` it is `p d_h(u) >= p`, but for `e_u = 1` it is
  `|p c_S(u) - h|`, which need not be a multiple of `p`: `C = 0010`,
  `W = 1`, `L = 4` (so `C` is simple), `u = 1` occurs once, `S = C W`,
  `h = 5`, `p = 4`, `N_u = |8 - 5| = 3`. Theorem 3.1 only needs
  `N_v >= 1`, so the corollary is unchanged.
* **Corollary 3.4 (`r0 <= 16`).** `560 L mu^16 <= C'` iff
  `L <= 5067339331`: the crossover is exact and sharp
  (`560*5067339331*mu^16 <= C' < 560*5067339332*mu^16`). It reproduces the
  audited fixed-degree coverage and is explicitly not an upgrade.
* **The `d0` extension and the `L = 465` factor.** At `L = 465`, `p = L`,
  `|D(e*)| = 1`, `C_eff = C'`:
  `(560*465/C') V^465 (1/465 + 59/3307) = 219116.36... > 216225 = 465^2`,
  the ratio is `1.013372...` (first five digits `1.0133`), and it holds at
  `L = 464`; the centered comparison is
  `560*465*mu^465/C' = 6.450...*10^{-102} <= 1`. So the `r0 = L` band is
  covered for all `L`, not only to `464`.

## 6. Cost and the remaining band (item 6) -- PASS with repairs R-O1TB2-3, R-O1TB2-4

* **Cost.** With one weight (`P = 1`), offsets of size `r = r0` and `q`
  placements, the reads cost `r0 q n`, and `r0 (L - span A) = O(L)` is
  exactly `r0 q = O(L)`. Training is `q^2 r0 <= L^3 <= 2^28 U^3`, so the
  audited group guard covers it. `q = L - span A <= L - r0 + 1`, so
  `r0 q <= r0 (L - r0 + 1)`, maximized at `L = 400` at `r0 = 200` or `201`
  with `40200 = 100.5 L`; `r0 = 17`, span `16` gives `17*384 = 6528 = 16.32 L`.
* **Upper endpoint `r0 <= L-2`.** `r0 <= L` is imported; `r0 = L` and
  `r0 = L-1` are excluded by Corollaries 3.2-3.3 for every `L >= 400`.
* **Lower endpoint `r0 >= 17`.** **R-O1TB2-3:** the note said "after
  Corollaries 3.2-3.4", but Corollary 3.4 only reaches
  `L = 5067339331` at `C_eff = C'`; for larger `L` the exclusion of
  `r0 <= 16` is the imported fixed-degree coverage
  ([x10-o1-pair-506.md](x10-o1-pair-506.md) Proposition 5.7, valid for every
  `L >= 400`, and `Ar* subset J*` by jp Corollary 5.4). The qualifier is
  added.
* **Threshold in the band.** **R-O1TB2-4:** since `r0 >= 17` and `mu < 1`,
  the `mu^{r0}` bound certifies (3.1) only when `560 L mu^17 <= C'`, i.e.
  `L <= 8212494130` (exact crossover, sharp). The note's "(for `L` in the
  range of Sec. 3.3)" is made exact.

## 7. Imports (item 7) -- PASS

Each import is used at its audited scope and in its repaired form:

* jp Theorems 2.2, 3.2, 4.1, 4.2 (moments, product-weight covariance, chain
  form and exact maximum): used in Lemmas 2.1-2.3 and Theorem 3.1;
* jp Definition 5.2, Theorems 5.1, 5.3, 6.1 (the `J*` threshold, soundness,
  completeness on `J*`, cost): used in Theorem 3.1 and Sec. 4.1;
* jp Corollary 5.4 (searched single-pattern active parts contained in `J*`):
  used for the `r0 <= 16` band together with the pair import;
* tb Corollary 4.3 (R-TB1) and pair Corollary 4.2 (R-O1P-1) in the repaired
  form `r0 <= L`, `r0 in [4,L]` for triple-balanced truths, `r0 >= 3` in
  general: the note states exactly that and never `r0 <= L-1`;
* tbdec Theorem 2.1 and Corollary 2.2 (R-O1T-1..8): the vertex-degree
  structure used in Corollary 3.2;
* x7-q3 Secs. 2-5 with R1-R5 (branch constants `C' = 1252698796`,
  `C_eff`, `52500 C_eff`, `105000 C_eff`, group guard, `O(nL)`): the
  constants are the standing ones;
* x7-q3 chain structure and tag-0 Sec. 2.1: the eligible chain;
* pair Sec. 5 Proposition 5.7 and tb Theorems 2.4-2.5 (fixed-degree
  coverage of `TB` at `r0 <= 16`): used in Sec. 4.2.

No claim removed by an earlier audit is reintroduced: `r0 <= L-1` is
labelled OPEN and the circulation nonnegativity argument is not retried
(R-O1P-1); `TB` is kept as `PB1 \ A3*` and `r0 in [4,L]` is qualified to
triple-balanced truths (R-TB1, R-O1JP-4); the full-window base is `V^L`
(R-O1T-2); the base-bound comparison is made at `C_eff = C'` only (R-O1T-2);
the two-petal bound keeps its edge-disjoint hypothesis (R-F1); the
`B(2,6)`/census statements are not used (R-O1R2-1..3).

## 8. Scope (item 8) -- PASS

The note keeps `O1` **OPEN**, proves no `J* = TB`, upgrades no leaf
(`TB` is neither shown empty nor nonempty), does not claim milestone 2, and
states exactly `epsilon = 1/20` (`K(a,a) = 19/20`, `K(a,b) = 1/60`,
`lambda = 14/15`, `alpha = 59/56`). It changes no selector or constant
(`Q <= 1021`, `C = 2^4149`) and contains no `axiom`, `sorry` or `admit`
(the words do not occur in the note or the verifier, and no Lean file is
touched).

## 9. The verifier (item 9) -- PASS with caveats

Rerun: `python3 docs/research/verify_506_x10_o1_tb2.py` prints
`382 exact checks` and `OK` in about `0.06` s. The total is pinned
(`CHECKS_PINNED = 382`, asserted at the end), every block failure raises
`AssertionError`, and every decision is an exact `==` on integers,
`Fraction`s, tuples or sets (no substring tests). It is non-vacuous: I
reproduced every pin independently - the four kernel values and `mu`, the
`L = 3` tbdec isolation instance and its `N_e = p|D(e)|`, the chain maximum
`133425/19668992` at `k = 0` (the chain counts are genuine word counts of
`H C^k`, checked directly), the `L = 400` rows, the crossovers
`9522344 / 15432595 / 5067339331`, and the `L = 465` comparison.

Further mutations on copies (`15` tried, statement-level ones included):

* caught (`14`): `MU` to `1935/3137`; `mu < V` reversed; `C'` plus one; the
  `G_2^v` coefficient `15/14` to `15/13`; the isolation instance `0011` to
  `0010`; the isolation numerator pin `2` to `3`; one digit of the chain
  maximum; the `r = 3` crossover pin; the `r = 16` crossover pin; `L = 465`
  to `464`; the failure-factor digits; the threshold `600` to `560`; the
  pinned total `382` to `381`; and the statement-level negation
  `direct == closed` to `direct != closed`;
* survived (`1`): the chain bound `rational <= MU**r` weakened to
  `rational <= MU**(r+1)` - a weakening, since `MU < 1`, not a false
  statement; the true bound is checked by my verifier.

Caveats (not failures): the `[B]` instance's separating pattern is taken from
set iteration order, so the pinned `phi` is interpreter-order dependent (the
degree and offset set are pinned correctly); and weakening or deleting an
assertion can survive, as in every verifier of this chain. The verifier
checks no analytical proof.

## 10. The gap-map update (item 10) -- PASS with repair R-O1TB2-4

The O1 paragraph states the counts (`382`, pinned total, fatal blocks,
semantic mutations, under 1 s), the kernel maximum, the isolation identity,
the chain bound, the `560 L mu^{r0}` criterion, the `r0 = L` / `r0 = L-1`
coverage, the `d0` extension with the `1.0134...` factor and the
`6.45*10^{-102}` centered value, the `O(nL)` condition and the band. It is
labelled "not independently audited" (true of the packet before this audit)
and upgrades no label: `O1` stays **OPEN**, and ENTRY E10 stays
`LABEL: OPEN`. One phrase is narrowed under R-O1TB2-4: "there the weight still
meets the `J*` threshold" is certified by the `mu^{r0}` bound only for
`L <= 8212494130` at `C_eff = C'`. An `AUDIT-STATUS` paragraph is appended to
the O1 entry.

## Repairs applied (2026-12-21)

* **R-O1TB2-1 (Corollary 3.2 proof).** `L mu^L` is decreasing for `L >= 2`
  (`mu < 2/3 <= L/(L+1)`), not for `L >= 1`: at `L = 1` it increases
  (`2 mu^2 > mu`). The conclusion at `L >= 400` is unchanged.
* **R-O1TB2-2 (Corollary 3.3 case 1).** The bound `N_v = N_phi >= p` is
  replaced by `N_v = N_phi >= 1`: `N_u` is a nonzero integer; it is
  `p d_h(u) >= p` when `e_u = 0`, but `|p c_S(u) - h|` when `e_u = 1`, which
  need not be a multiple of `p` (`C = 0010`, `W = 1`: `N_u = 3`, `p = 4`).
  Theorem 3.1 needs only `>= 1`, so the corollary is unchanged.
* **R-O1TB2-3 (Sec. 4.2).** The band `17 <= r0 <= L-2` uses the imported
  fixed-degree coverage at `r0 <= 16` for every `L >= 400`; Corollary 3.4
  reproduces it only up to `L = 5067339331` at `C_eff = C'`. The qualifier is
  added; nothing else changes.
* **R-O1TB2-4 (Sec. 4.2 and the O1 gap-map paragraph).** The `J*`-threshold
  sentence is made exact: by `mu^{r0} <= mu^{17}` it is certified for
  `L <= 8212494130` at `C_eff = C'` (the `r0 = 17` crossover), not for every
  `L`.
* **R-O1TB2-5 (Failed approaches (ii)).** The first surviving term of the
  interaction expansion after enlarging `A` is at order `r0` (the subset `A`
  itself, coefficient `-1/4`), not at order `r0+1`; the obstruction is
  unchanged.

**AUDIT-STATUS (2026-12-21, O1 `TB` centered-weight audit).** Independent audit [x10-o1-tb2-506-review.md](x10-o1-tb2-506-review.md) §0. Verdicts of [x10-o1-tb2-506.md](x10-o1-tb2-506.md) (verifier written for the audit, [verify_506_x10_o1_tb2_audit.py](verify_506_x10_o1_tb2_audit.py), `135815` exact checks with a pinned total, about `22` s and `16` MB peak RSS; the packet verifier reruns green at `382` checks, about `0.06` s): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1TB2-1-R-O1TB2-5 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**. Lemma 2.1 is exact (`mu = 1935/3136` is the kernel maximum and is `< V`), Lemma 2.2's isolation `N_v = N_phi >= 1` and Lemma 2.3's chain maximum `<= mu^{r0}` are re-derived, and `560 = 60*28/3` is recomputed from (T3) and the absorption. The repairs are: R-O1TB2-1 `L mu^L` decreases for `L >= 2`, not `L >= 1`; R-O1TB2-2 Corollary 3.3's vertex numerator is only `>= 1` when `e_u = 1` (it need not be a multiple of `p`; exact example `C = 0010`, `W = 1`, `N_u = 3`), not `>= p`; R-O1TB2-3 the band `17 <= r0 <= L-2` uses the imported `r0 <= 16` coverage for every `L`, since Corollary 3.4 reproduces it only to `L = 5067339331` at `C_eff = C'`; R-O1TB2-4 the threshold sentence is certified by `mu^{r0}` only for `L <= 8212494130` at `C_eff = C'`; R-O1TB2-5 the first surviving interaction term after enlarging `A` is at order `r0`, not `r0+1`. Nothing is upgraded: `J* = TB` is not proved, `TB ∩ C_506` is neither shown empty nor nonempty, `r0 <= L-1` stays OPEN, no branch, selector or constant changes, and O1 stays **OPEN** on `Res400`.

## Verifier

`python3 docs/research/verify_506_x10_o1_tb2_audit.py` (`135815` checks with a
pinned total; about `22` s; about `16` MB peak RSS; standard library only;
every decision exact; the first failure aborts). It checks, independently:
`[A]` the kernels from `K` with `M` inverted exactly, the centered closed form
over every pattern of degree `1..4`, the four values, `mu` and `mu < V`;
`[B]` the tensor expansion, three isolation instances with brute-forced
minimality and marginal vanishing, the full-window `p|D(e)|` identity, the
counterexample to the `e_u = 1` multiple-of-`p` subclaim, and the first
surviving interaction order after enlarging `A`; `[C]` the per-placement
product bound and `Sigma <= mu^r` on random exact words, and on a genuine
word chain the rational form, affinity, linear derivative numerator, exact
maximum and candidate set; `[D]` `560 = 60*28/3`, the `L = 400` rows, the
`mu^400` bounds, the crossovers with sharpness, `L mu^L` monotonicity
(including its failure at `L = 1`) and the Corollaries 3.2-3.4 comparisons;
`[E]` the `L = 465` comparison, the exact failure factor and the centered
value; `[F]` the cost maximum `40200 = 100.5 L`, the `r0 = 17` extreme
`6528 = 16.32 L` and the `r0 = 17` crossover `8212494130`; `[G]` the `15`
mutations of the packet verifier with their expected outcomes. It checks no
analytical proof, and its exhaustive statements are complete only for the
stated bounds.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1TB2-1-R-O1TB2-5 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**.

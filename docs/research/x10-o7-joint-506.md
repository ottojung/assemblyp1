# X10 O7 joint: the box (product) comparison at the two-run pair is obstructed, exactly

Status: **research note; independently audited in
[x10-o7-joint-506-review.md](x10-o7-joint-506-review.md) §0 (PASS with
repairs R-J1--R-J4, 2026-12-17, applied inline; see Section 9).** Session 50, 2026-12-17, branch
`research/506-s50-o7joint-20261217`, based on `origin/optimal-noisy`. It
attacks `(6.1*)` of [lemmaw-saddle-506.md](lemmaw-saddle-506.md) Section 5
(as repaired, R-SAD-6) using the box normal form LLT-1, the Hellinger
criterion LLT-2 and the exact per-read law LLT-3 of
[lemmaw-llt-506.md](lemmaw-llt-506.md) as repaired R-LLT-1--R-LLT-7 and
audited in [lemmaw-llt-506-review.md](lemmaw-llt-506-review.md), and the
covariance material of [lemmaw-multi-506.md](lemmaw-multi-506.md) as
repaired R-AUD1--R-AUD7. It does **not** settle (6.1), does not prove
Lemma W, does not close O7 (O7 stays **OPEN**, E27 keeps its label),
proves no general lower bound and claims no milestone completion.
Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); Lemma W
in [b-gt-l-width9-506.md](b-gt-l-width9-506.md); the box normal form and
the Hellinger criterion in [lemmaw-llt-506.md](lemmaw-llt-506.md) (audited
in [lemmaw-llt-506-review.md](lemmaw-llt-506-review.md)); the coefficient
saddle and `(6.1*)` in [lemmaw-saddle-506.md](lemmaw-saddle-506.md)
(audited in [lemmaw-saddle-506-review.md](lemmaw-saddle-506-review.md));
the multi-coordinate covariances and `(H-cov)` in
[lemmaw-multi-506.md](lemmaw-multi-506.md) (audited in
[lemmaw-multi-506-review.md](lemmaw-multi-506-review.md)).

Companion finite verifier:
[`verify_506_x10_o7_joint.py`](verify_506_x10_o7_joint.py) (standard
library only; integers and `Fraction`s only; no randomness; no floating
point in any decision; no code shared with any other 506 verifier;
`OK (10939 exact checks)` in about 45 s).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **imported standard** (textbook inequality in
explicit form), **verified finite** (exact bounded computation; listed
instances only), **evidence** (non-exact or non-uniform computation),
conjectures labelled **open**.

## 0. Result

Fix `L >= 2`, `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`K_L = floor(L/25)`, `eta_L = (59/56)^L 59^{-(K_L+1)}`. The two-run pair is
`S_L = A^{L+5}C` (length `L+6`) and `g_L = A^{L+12}CA^{L-2}C` (length
`2L+12`), `w = A^L`, and `T(g_L)` is the set of length-`L` windows of
`g_L`; `|T(g_L)| = L+2` (verified finite, block [A]; it is
`{A^L} u {A^a C A^{L-1-a} : 0 <= a <= L-1} u {C A^{L-2} C}`).

For a read `Y`, `k(Y,w) = #{i : Y_i != w_i}`, `T_w(Y) =
(59/56)^L(-1/59)^{k(Y,w)}`, `F_w(Y) = T_w(Y) 1[k(Y,w) > K_L]` and
`A(w) = (1/n) sum_i F_w(Y_i)`. Let `P_x` be the per-read joint law of
`(F_w)_{w in T(g)}` under truth `x`, and `Q_x = tensor_{w in T(g)} P_{x,w}`
the product of its one-dimensional marginals (the "box law").

**Theorem J1 (exact support; proved here).** *For every `L >= 2` and both
truths `x in {S_L, g_L}`, the per-read count vector `(k(Y,w))_{w in T(g)}`
takes exactly `3^L` values, parametrised injectively by
`t in {1,0,-1}^L`: with `D = #{i : t_i != 1}` (the mismatch count at
`A^L`),*

```
(k(Y,A^L), k(Y,A^a C A^{L-1-a}), k(Y,C A^{L-2}C))
   = (D, D + t_a (a = 0..L-1), D + t_0 + t_{L-1}),
```

*where `t_i = 1` for `Y_i = A`, `-1` for `Y_i = C` and `0` otherwise, and
`D = #{i : t_i in {0,-1}}`.*

**Theorem J2 (the product comparison is obstructed).** *Let `H^2` be the
squared Hellinger distance of `(P_x, Q_x)` in the standard normalisation
`H^2 = 2 - 2 sum sqrt(p q)`.*

- *(a) Verified finite (exact), `L = 4..8`, truth `x = g_L`:*
  `TV(P_x,Q_x) >= 19/20`, the product law puts mass `<= 1/20` on the joint
  support, and `H^2 >= 8/5` (`H^2 >= 1.6309` at `L = 4`, exact rational
  bracket). The same holds for `x = S_L` at `L = 4, 5`.
- *(b) Proved here for `L >= 10^5`, both truths:*
  `TV(P_x,Q_x) >= 91/100` and `H^2 >= 7/5`.

**Corollary J3 (n-fold comparison error).** *For every `n >= 1`, with
`H_n^2 = 2 - 2(1-H^2/2)^n` the `n`-fold Hellinger distance:*

```
TV(P_x^{tensor n}, Q_x^{tensor n}) >= H_n^2/2 >= 1 - (1/5)^n    (L = 4, H^2 >= 8/5),
TV(P_x^{tensor n}, Q_x^{tensor n}) >= 1 - (3/10)^n            (L >= 10^5, H^2 >= 7/5).
```

*At `n >= 128 L^5` (which holds for `n = n_L` with `C0 >= 1` and `B_L`)
the right sides exceed `1 - 10^{-100}`.*

**Theorem J4 (mixed correlations; verified finite `L = 4..8`).** *The
exact per-read covariance matrix of `(F_w)_{w in T(g)}` under `g` has a
pair with correlation `>= 4/5` and a pair with correlation `<= -2/3`
(exact rational comparisons of `Cov^2` against `(4/5)^2 Var Var` and
`(2/3)^2 Var Var`).*

**Lemma J5 (Hellinger product identity; proved here, correcting Lemma 4.1
of the LLT note).** *For `H^2 = 2 - 2 aff` the `n`-fold value is
`H_n^2 = 2 - 2(1-H^2/2)^n`, not `1-(1-H^2)^n`; the latter is the identity
for the alternative normalisation `H^2 = 1 - aff`. In particular
`H_n^2 <= n H^2` (Bernoulli) still holds, so LLT-2's criterion
`n H^2 < 9/16 => (6.1) false` is unchanged, and `H_n^2 -> 1` must be read
as `H_n^2 -> 2` (`H_n -> sqrt 2`). The saddle note's conclusion `TV_n -> 1`
is unchanged (it follows from `H_n^2 -> 2` and `TV >= H^2/2`).*

**What this does and does not settle.** It documents exactly where the box
comparison of `(6.1*)` loses: the per-read joint law of the counts is not
close to the product of its marginals (TV `>= 19/20` finite, `>= 91/100`
proved at large `L`; the proved statement is about that product law, not
about every product law, R-J2), so the `n`-fold comparison error is `1-o(1)` at the target `n = n_L`,
of the same size as the entire gap `(6.1*)` asks about; and the exact
`n = 1` table (Section 4) shows the product gap exceeding the joint gap by
more than `1/50`. It does **not** decide `(6.1*)`: neither
`sup_ell Gap(ell) >= 1/2` nor `< 1/2` is proved. It is not a general lower
bound and does not upgrade O7; O7 stays **OPEN** and E27 keeps its label.

## 1. Setting and imports

Benchmark, read law, `C_506`, `N*`, `U`, Definition P/V and Lemma W are as
in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) Sections 0--1 and
[composition3-promise-506.md](composition3-promise-506.md) Sections 1--3
(imported at their audited scopes). Class DF0 is class DF of
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.1.

Imported audited inputs, at their stated scopes:

- (JLLT) LLT-1 (box normal form), LLT-2 (Hellinger criterion
  `n H^2 < 9/16 => (6.1) false`) and LLT-3 (per-read law, atoms, mean
  identity) of [lemmaw-llt-506.md](lemmaw-llt-506.md), as repaired
  R-LLT-1--R-LLT-7 and audited PASS with repairs in
  [lemmaw-llt-506-review.md](lemmaw-llt-506-review.md).
- (JSAD) `S(L) = Theta(L^-2)` exactly, `h^2 = Theta(L^-4)` and
  `n_L h^2 >= 27 L` of [lemmaw-saddle-506.md](lemmaw-saddle-506.md)
  (Theorem S2, Theorem S3, Corollary S4), as repaired R-SAD-1--R-SAD-8 and
  audited in [lemmaw-saddle-506-review.md](lemmaw-saddle-506-review.md).
- (JMULTI) Theorems M1--M5 of [lemmaw-multi-506.md](lemmaw-multi-506.md)
  as repaired R-AUD1--R-AUD7 (audited), in particular the exact covariance
  `M_x(w,w') = Cov_x(F_w,F_{w'})` and `(H-cov)`.
- (JNEAR) `B_L = 2L+12`, `n_L = ceil(4 C0 B_L^4 (B_L+3))`, hence
  `n_L >= 128 C0 L^5` and `n_L <= 5121 max(C0,1) L^5` for `L >= 10`, from
  [lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2 (audited).

Imported standard: `TV <= H`, `H^2/2 <= TV`, `H^2 = 2 - 2 aff` with
affinity `aff = sum sqrt(p q)`; affinity is multiplicative over product
laws; `sum sqrt(p_i q_i) <= sqrt(sum_{supp} q_i)` (Cauchy-Schwarz);
`1-cos t >= 2t^2/pi^2` on `[-pi,pi]`; `sqrt(pi) <= 2`.

## 2. The exact support (Theorem J1)

**Proof of Theorem J1.** Let `Y` be any read word and `t_i` its ternary
class relative to the letters `A, C` (`t_i = 1` if `Y_i = A`, `-1` if
`Y_i = C`, `0` otherwise). Since every window of `T(g)` is `A` at all
positions except at the positions carrying a `C` of the window,

```
k(Y, A^L) = D := #{i : Y_i != A},
k(Y, A^a C A^{L-1-a}) = D + [Y_a = A] - [Y_a = C] = D + t_a,
k(Y, C A^{L-2} C) = D + t_0 + t_{L-1}.
```

The coordinates `2..L+1` include `D + t_a` for every `a`, so from the
vector one recovers `D` (first coordinate) and then every `t_a`; the map
`t -> vector` is injective. Every `t in {1,0,-1}^L` is realised by the word
with `Y_i = A, C, G` for `t_i = 1, -1, 0`. Hence the image has exactly
`3^L` elements, and it is the full support of `P_x` (every atom has
positive probability). []

The verifier checks the parametrisation for every `t` at `L = 4..6`
(block [B]) and identifies the support of the exact law at `L = 4` for both
truths with the ternary image (block [C]). The same argument applies to
`(F_w)`, since `k -> F` is injective at `K_L = 0` (in particular for `L <= 24`, the finite range used).

## 3. The product comparison (Theorem J2, Corollary J3)

Throughout this section `x` is either `S_L` or `g_L`, a read has start
window `v` uniform over the `h = |x|` circular windows, and for
`w = A^L` the mismatch indicators are independent given `v` with
parameters `r_i = 1/20` if `v_i = A` and `59/60` otherwise. Let `P_D` be
the law of `D = k(Y,A^L)`. Since `x` has exactly one or two `C`s in a
circular word of length `L+6` or `2L+12`, at most two positions of every
window `v` are not `A`.

**Lemma 3.1 (collision bound; proved here).** *For `L >= 13`,*

```
sum_k P_D(k)^2 <= 5/(2 sqrt L).
```

*Proof.* `sum_k P_D(k)^2 = (1/2pi) int_{-pi}^{pi} prod_i |1-r_i+r_i e^{i theta}|^2 d theta`
(Fourier inversion for a sum of independent Bernoullis) and
`|1-r+r e^{it}|^2 = 1 - 2r(1-r)(1-cos t)`. With at most two positions of
`v` non-`A`, `sum_i r_i(1-r_i) >= (L-2)(19/400) >= L/25` for `L >= 13`.
Using `1-cos t >= 2t^2/pi^2`,

```
sum_k P_D(k)^2 <= (1/2pi) int exp(-4t^2 sum_i r_i(1-r_i)/pi^2) dt
   <= (1/2pi) * pi^{3/2}/(2 sqrt(L/25)) = 5 sqrt(pi)/(4 sqrt L) <= 5/(2 sqrt L). []
```

**Proof of Theorem J2(b).** Let `w' = C A^{L-2} C in T(g)`. For every read,
`k(Y,w') - k(Y,w) = t_0 + t_{L-1} in {-2,...,2}` (Section 2). So `P_x`
is supported on the band `{|X-Y| <= 2}` in the two coordinates
`(k_w, k_{w'})`. For `Q_x` (independent coordinates, `X ~ P_D` and
`Y ~ law of (D+s)` with `s = t_0+t_{L-1}`) and `D'` an independent copy of `D`,

```
Q_x(band) = sum_s Pr[s] Pr[|D-D'-s| <= 2] <= Pr[|D-D'| <= 4]
   = sum_{r=-4}^{4} sum_k P_D(k) P_D(k-r) <= 9 sum_k P_D(k)^2 <= 45/(2 sqrt L),
```

using `sum_k P_D(k)P_D(k-r) <= sum_k P_D(k)^2` (Cauchy-Schwarz). At
`L >= 10^5` this is `<= 9/100`, since `45/(2 sqrt L) <= 9/100` iff
`sqrt L >= 250`, i.e. `L >= 62500`; the verifier checks the weaker exact
form `23/sqrt(L) <= 9/100` at `L = 10^5` (by squaring,
`2300^2 <= 81 * 10^5`). Then

```
TV(P_x,Q_x) >= 1 - Q_x(supp P_x) >= 1 - Q_x(band) >= 91/100,
H^2(P_x,Q_x) = 2 - 2 sum sqrt(p q) >= 2 - 2 sqrt(Q_x(supp P_x)) >= 7/5, []
```

the last step because `Q_x(supp P_x) <= 9/100` and `sqrt(9/100) = 3/10`.

The full vector in `T(g)` is at least as far: Hellinger and TV are monotone
under pushforward (projection to the two coordinates), so Theorem J2(b)
holds for the full `(F_w)_{w in T(g)}` as stated.

**Proof of Corollary J3.** Affinity is multiplicative over product laws,
so `aff_n = aff^n` and `H_n^2 = 2 - 2(1-H^2/2)^n`. Since `TV >= H^2/2`
on every pair, `TV_n >= H_n^2/2`. With `H^2 >= 8/5` (finite, `L = 4`),
`1-H^2/2 <= 1/5`; with `H^2 >= 7/5` (proved, `L >= 10^5`),
`1-H^2/2 <= 3/10`. Finally `n_L >= 128 C0 L^5` from (JNEAR), and
`(3/10)^{128 L^5} <= 10^{-100}` for `L >= 4` since `(3/10)^{200} <=
10^{-100}` (as `3^{200} <= 10^{100}`, exact) and `128 L^5 >= 200`
(similarly `(1/5)^n <= 10^{-100}` for `n >= 144`). []

**Theorem J2(a) (verified finite).** The table below is exact rational
arithmetic in the verifier (blocks [C]--[E]), truth `g_L`; `TV` is
`TV(P_x,Q_x)`, `q_in` the product mass on the joint support and `H^2_low`
a rigorous rational lower bracket of `H^2` (40-digit `isqrt` brackets of
the atom square roots; R-J1: the packet verifier's [E] block now brackets
in this direction and covers `L = 4..8`). The last two columns are the largest positive and
the most negative pairwise correlations of `(F_w)` (block [I]); decimals
are renderings of exact rationals.

| `L` | `|T(g)|` | `TV >=` | `q_in <=` | `H^2 >=` | max corr `>=` | min corr `<=` |
|---|---|---|---|---|---|---|
| 4 | 6 | 19/20 | 1/20 | 8/5 | 4/5 | -4/5 |
| 5 | 7 | 19/20 | 1/20 | 8/5 | 4/5 | -4/5 |
| 6 | 8 | 19/20 | 1/20 | 8/5 | 4/5 | -2/3 |
| 7 | 9 | 19/20 | 1/20 | 8/5 | 4/5 | -2/3 |
| 8 | 10 | 19/20 | 1/20 | 8/5 | 4/5 | -2/3 |

(Exact decimal renderings: `TV = 0.95244...` and `H^2_low = 1.6309...` at
`L = 4`; `TV = 0.98481...`, `H^2_low = 1.7983...` at `L = 5`;
`TV = 0.99370...`, `H^2_low = 1.8826...` at `L = 6`; `TV = 0.99659...`,
`H^2_low = 1.9252...` at `L = 7`; `TV = 0.99801...`, `H^2_low = 1.9488...`
at `L = 8`.) At `L = 4..8` the product atom is dominated by the joint atom
on the joint support, so `TV = 1 - q_in` exactly.

## 4. Where the comparison loses: the box functional itself

The finite `n = 1` table of block [J] (`L = 4`, truth pair
`(S_4, g_4)`, all `5^6` threshold vectors `ell` over the coordinate value
sets, exact rationals) is:

```
sup_ell [Pr_g(forall w: A(w) >= ell_w) - Pr_S(forall w: A(w) >= ell_w)]
    = 931/12500 = 0.07448            (joint law),
sup_ell [prod_w Pr_g(A(w) >= ell_w) - prod_w Pr_S(A(w) >= ell_w)]
    = 3635989777/33750000000 = 0.107733...   (box/product law).
```

The first supremum is attained at a box no better than the best single
coordinate (exactly `931/12500`), while the product law predicts an
additive gain of a factor `1.45` from combining coordinates. So the
comparison does not merely have an uncontrolled error: at `n = 1` it
already overstates the achievable box gap by more than `1/50`. This is
the finite shadow of Theorem J2: the coordinates are strongly dependent
(Theorem J4), in both directions, so the product-of-marginals law cannot
track the lower orthants (R-J2: other product laws are not excluded by the
proved bound).

For completeness: the exact values of the per-read `H^2` in the table are
consistent with the limit `H^2 -> 2` (mutual singularity); no asymptotic
rate is claimed and the middle range `9 <= L < 10^5` is not verified.

## 5. The Hellinger product identity (Lemma J5)

The LLT note states (Lemma 4.1) `H_n^2 = 1-(1-H^2)^n`. With the standard
`H^2 = 2-2 aff` used in its Lemma 4.2 (`H^2/2 <= TV <= H`) this is not
correct: `aff_n = aff^n` gives `H_n^2 = 2-2(1-H^2/2)^n`. The two formulas
agree to first order in `H^2` and differ at second order; the identity
`1-(1-H^2)^n` is the correct one for the normalisation `H^2 = 1-aff`.
Exact two-atom witness: `P = (1/2,1/2)`, `Q = (1,0)`, `H^2 = 2-sqrt 2`.
Then `H_2^2 = 2-2(1/2) = 1` exactly (affinity `1/sqrt 2`), while
`1-(1-H^2)^2 = 0.8284...`, a difference of `> 1/10` (verified exactly with
square-root brackets, block [F]). Concretely the wrong form occurs at
[lemmaw-llt-506.md](lemmaw-llt-506.md) lines 89 (LLT-2 statement), 310
(Lemma 4.1) and 324 (its proof), in
[lemmaw-llt-506-review.md](lemmaw-llt-506-review.md) line 85, and in
[lemmaw-saddle-506.md](lemmaw-saddle-506.md) line 377 (R-J3).

This affects no conclusion: LLT-2 uses only `H_n^2 <= n H^2`, which
Bernoulli's inequality still gives; and in the saddle note `n_L h^2 -> infty`
now gives `H_n^2 -> 2` instead of `-> 1`, so `TV_n -> 1` holds a fortiori.
The finite table of [lemmaw-llt-506.md](lemmaw-llt-506.md) Section 5 and
its audit are unaffected (they bracket `H^2`, not `H_n^2`).

## 6. What remains open (precise)

1. **`(6.1*)` itself.** Neither `sup_ell Gap(ell) >= 1/2` nor `< 1/2` is
   proved at the two-run pair. Theorem J2 shows the product comparison
   cannot decide it; the exact `n = 1` table shows where the box functional
   departs from the product functional. A proof of either side needs a
   joint-law statement that is not of product type (a lower-orthant
   anti-concentration bound, or an explicit `(7/8,1/8)` box).
2. **The intermediate range.** Theorem J2 is proved for `L >= 10^5` and
   verified exactly for `L = 4..8`; `9 <= L < 10^5` is not covered.
3. **`(H-cov)` in general** (question 2 of this packet) was not reached:
   this packet followed the ordered rule and stopped at the first
   well-documented obstruction. It remains open; the middle-block formula
   is `d-c >= 1/(24L)` necessary only, verified finite `L = 4..16`
   (R-LLT-4).
4. Unchanged residues: Blind pairs at own `B = h`; read-dependent
   thresholds/subsets (outside DF0); cross-length `lcm`; out-of-class
   candidates; `U < L` completeness.

No general lower bound is claimed. O7 stays **OPEN**.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o7_joint.py` (exact
integer/`Fraction` arithmetic; square roots bracketed with `isqrt` at 40
decimal digits; no randomness; independent code), `OK (10939 exact
checks)` in about 45 s, peak memory well below 2 GB:

- [A] `|T(g)| = L+2` and the explicit window shape, `L = 4..8`;
- [B] the ternary parametrisation for every `t`, `L = 4..6`, with `3^L`
  distinct vectors;
- [C] the exact per-read joint law at `L = 4, 5` for both truths, by
  position convolution and by brute force over all `4^L` reads (equal
  dictionaries, normalised), and the support identity at `L = 4`;
- [D] `TV >= 19/20`, `q_in <= 1/20` and `TV = 1-q_in` when the product
  atom is dominated, `L = 4..8`;
- [E] the exact Hellinger lower bracket `>= 8/5`, `L = 4..8` (R-J1);
- [F] the two-atom witness: `H_2^2 = 1` exactly, the alternative formula off
  by `>= 1/10`, and the `L = 4` bracket fed through the correct formula;
- [G] the band `|k(Y,C A^{L-2} C) - k(Y,A^L)| <= 2` for every ternary `t`,
  `L = 4..8`;
- [H] the arithmetic of the general theorem: `23/sqrt(L) <= 9/100` at
  `L = 10^5`, `3^{200} <= 10^{100}`, and `n_L >= 128 L^5 >= 200` at
  `L = 4..8`;
- [I] exact pairwise correlations: some pair `>= 4/5` and some pair
  `<= -2/3`, `L = 4..8`;
- [J] the exact `n = 1` box-gap table at `L = 4` (`931/12500` joint,
  `3635989777/33750000000` product, product exceeds joint by `> 1/50`, no
  box beats the best single coordinate).

## 8. Ledger

**Question.** At the two-run pair, can `(6.1*)` be settled by comparing
the joint law of the counts `(k(Y,w))_{w in T(g)}` with a box (product)
law? If not, exactly where does the comparison lose too much?

**Result.** No for the comparison, and the loss is documented exactly.
Proved here: the exact support theorem J1 (`3^L` atoms, injective ternary
parametrisation); for `L >= 10^5` the pair-coordinate comparison has
`TV >= 91/100` and `H^2 >= 7/5`, hence `n`-fold comparison error
`>= 1-(3/10)^n`; and the corrected Hellinger product identity (Lemma J5,
with the exact two-atom witness). Verified finite exactly: `TV >= 19/20`,
`q_in <= 1/20`, `H^2 >= 8/5`, mixed correlations `>= 4/5` and `<= -2/3`
at `L = 4..8`, and the `n = 1` box-gap table at `L = 4` (product sup
`0.10773` against joint sup `0.07448`). `(6.1*)`, `(H-cov)` in general and
`(6.1)` remain open; O7 stays OPEN.

**Epistemic class.** Proved here: Theorem J1, Theorem J2(b), Corollary J3,
Lemma J5, Lemma 3.1 (with standard inequalities and the audited imports
(JLLT), (JSAD), (JMULTI), (JNEAR)). Verified finite (exact): Theorem
J2(a), Theorem J4, the support identity at `L = 4`, and the `n = 1` box
table. No statement here is evidence-only or conjectural except the open
items explicitly labelled.

**Assumptions.** The scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon = 1/20`; the two-run pair `S_L = A^{L+5}C`,
`g_L = A^{L+12}CA^{L-2}C`; `B_L = 2L+12`, `n_L` of (JNEAR); `C0 >= 1`
for the numerical `n_L` bounds; the audited imports at their scopes.

**Evidence.** Sections 2--5 proofs; `verify_506_x10_o7_joint.py` blocks
[A]--[J].

**Failed approaches.**
- *Box comparison via the product of marginals.* Obstructed exactly: the
  per-read joint law is at TV `>= 19/20` (finite) and `>= 91/100` (proved)
  from the product law, so the `n`-fold comparison error is `1-o(1)`. The
  exact `n = 1` table shows the product functional overstating the gap.
- *Association (FKG) or negative association.* Not available: the exact
  correlations are strongly positive for some pairs and strongly negative
  for others (Theorem J4), so the vector is neither positively nor
  negatively associated in the pairwise sense.
- *Hellinger/TV certificate for `(6.1)`.* Already closed for this family by
  Corollary S4 of [lemmaw-saddle-506.md](lemmaw-saddle-506.md) (repaired
  R-SAD-1--R-SAD-3); the corrected product identity only strengthens the
  closure.

**Recommended next packet.** (i) A joint-law lower-orthant
anti-concentration bound for `A` at the two-run pair that is not routed
through a product law (for example an exact multivariate saddle-point rate
for `Pr_x[forall w: A(w) >= ell_w]`, or an explicit `(7/8,1/8)` box), which
is the remaining content of `(6.1*)`. (ii) `(H-cov)` in general via the
middle-block formula, which this packet did not reach.

**Branch and commit.** `research/506-s50-o7joint-20261217`, based on
`origin/optimal-noisy`; this note, its verifier and the O7 gap-map entry
are committed on it (signed; see branch history). Not merged into
`optimal-noisy` or `main` by this packet.

## 9. Audit repairs (2026-12-17)

Independent audit: [x10-o7-joint-506-review.md](x10-o7-joint-506-review.md)
§0 (verifier
[verify_506_x10_o7_joint_audit.py](verify_506_x10_o7_joint_audit.py),
18557 exact checks, no shared code). The repairs applied inline are:

- **R-J1** (Theorem J2(a), Section 7 block [E]). In the packet verifier
  `hellinger2_lower` summed `sqrt_lower(p q)`, so it returned
  `2 - 2 aff_lower >= H^2`: an *upper* bracket of `H^2`, not a lower one;
  and [E] covered only `L = 4..6` while the table claims `H^2 >= 8/5` at
  `L = 4..8`. Repaired to `sqrt_upper` (a rigorous lower bracket) and to
  `L = 4..8`; the check count is 10939. No value changes.
- **R-J2** (Section 0, Section 4). "Not close to any product law" is
  narrowed to the product of the marginals `Q_x = tensor_w P_{x,w}`. A
  point mass is a product law and is at exact TV `671431/1440000 =
  0.46627...` from the `L = 4` joint law under `g`, so the literal "any"
  is false; only `Q_x` is bounded.
- **R-J3** (Lemma J5, Section 5). The wrong form `1-(1-H^2)^n` is not only
  in Lemma 4.1 of the LLT note: it is at
  [lemmaw-llt-506.md](lemmaw-llt-506.md) lines 89 (LLT-2 statement), 310
  (Lemma 4.1) and 324 (its proof), in
  [lemmaw-llt-506-review.md](lemmaw-llt-506-review.md) line 85, and in
  [lemmaw-saddle-506.md](lemmaw-saddle-506.md) line 377. The LLT note is
  repaired on this branch (R-J5 there, its Section 10). Effects: LLT-2's
  criterion is unaffected (`H_n^2 <= n H^2` holds in either form); the
  saddle note's displayed limit `H_n^2 -> 1` should read `H_n^2 -> 2`,
  while its conclusion `TV_n -> 1` is unaffected (it is proved from the
  affinity product in the same bullet, R-SAD-7); the LLT review's verdict
  is unaffected.
- **R-J4** (Status). The Status line records this audit.

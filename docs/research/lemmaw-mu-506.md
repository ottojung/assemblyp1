# The DF window near `B ~ L`: far-conditional means are at most
# `e^{-gamma L}` with `gamma = ln 56 - (24/25) ln 59 > 1/10`, so the
# `mu`-condition fails at `C N*` on the polynomial-`B` slice
# (#506, milestone 2, leaf O7)

Status: **research note; independently audited 2026-12-16, PASS with
repairs R-MU-1--R-MU-9 in
[lemmaw-mu-506-review.md](lemmaw-mu-506-review.md). Proved here modulo
the audited imports of Section 1.** Session 50, 2026-12-16, branch
`research/506-s50-o7mu-20261216`, based on `origin/optimal-noisy`. It
attacks gap-map leaf O7 (Lemma W outside `F_A`, at `B` near `L`) and the
open `mu`-condition left by Theorem NearDF of
[lemmaw-near-506.md](lemmaw-near-506.md) (audited PASS with repairs
R-NEAR-1--R-NEAR-5 in [lemmaw-near-506-review.md](lemmaw-near-506-review.md)).
It does **not** prove Lemma W in general, does not close O7 (O7 stays
**OPEN**, E27 keeps its label), proves no general lower bound, and claims
no milestone completion. Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); Lemma W
in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) Section 0; Theorem SpanPos /
Theorem SpanObs / Lemma Typ / Lemma F2 in
[lemmaw-span-506.md](lemmaw-span-506.md) (audited PASS with repairs
R-SPAN-1--R-SPAN-6 in [lemmaw-span-506-review.md](lemmaw-span-506-review.md));
Theorem Blind / Theorem Imp-F in [lemmaw-select-506.md](lemmaw-select-506.md)
(audited PASS with repairs R1--R4 in
[lemmaw-select-506-review.md](lemmaw-select-506-review.md)); Theorems
NearNF / NearDF / NearPos in [lemmaw-near-506.md](lemmaw-near-506.md)
(audited PASS with repairs R-NEAR-1--R-NEAR-5); `X2'(c)`, `X5(2)` and
Lemma Upoly in [composition3-promise-506.md](composition3-promise-506.md)
and [psound-wide-506.md](psound-wide-506.md) (audited).

Companion finite verifier:
[`verify_506_lemmaw_mu.py`](verify_506_lemmaw_mu.py) (standard library
only; integers and `Fraction`s only; no randomness; no floating point in
any decision).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **verified finite** (exact bounded
computation; listed instances only), **evidence**, conjectures labelled
**open**.

## 0. Result

Fix `L >= 2`, `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^{-1}`, `a = ln(59/56)`, and

```
gamma = ln 56 - (24/25) ln 59 = 0.1109157445...  >= 11/100 > 1/10.
```

For a circular truth `x` of length `h >= L` and a width-`L` word `w`, let
`T_w(Y) = prod_{i=0}^{L-1} M(w_i, Y_i)`, `k(Y,w) = #{i : Y_i != w_i}`,
`p_x(w) = D_w(x)/h`, `q_x` the noisy width-`L` marginal of one read, and
(the object left open by Theorem NearDF)

```
mu_x(w) = E_x[T_w(Y) | k(Y,w) > L/25],
eps_L = e^{-L/10}.
```

**Theorem MU (proved here).** *For every `L >= 2`, every circular word
`x` of length `h >= L`, every width-`L` word `w`, and `K_L = floor(L/25)`:*

```
|E_x[ T_w(Y) 1[k > L/25] ]| <= e^{-gamma L},
|mu_x(w)| <= e^{-gamma L} / Pr_x[k > L/25]
          <= e^{-gamma L} / (1 - e^{-L/1250}).
```

*So for `L >= 2880`, `|mu_x(w)| <= (10/9) e^{-gamma L}
= e^{-L/10} e^{-(gamma - 1/10)L + ln(10/9)}`. The denominator bound uses
only the imported Lemma Typ `Pr_x[k <= L/25] <= e^{-L/1250}`.*

Since `gamma > 1/10`, `mu` is smaller than the window width `eps_L` by an
exponential factor `e^{-(gamma - 1/10)L}`; precisely
`|mu| <= (10/9) e^{-gamma L}` with `gamma > 0.11091`, so the exponent is at
most `-0.11091 L` up to the `10/9` prefactor.

**Corollary MU-obs (proved here; the `mu`-route obstruction).** Let
`C >= 1`, `B >= L`, `u >= 3`, `delta = 2^{-u}` and
`n >= C N*(B,L,delta)`. By the imported Lemma Upoly,
`C N* <= 4 C B^4 (B+u)`, so the interval below is nonempty. Assume
(E-obs) of Section 4. Then for `L >= L1 := 5000`, `B <= 4L` and
`C <= 10^13`, every pair `(S,g)` with `|S|, |g| >= L`, every width-`L` `w`
and every `n'` with `C N*(B,L,delta) <= n' <= 4 C B^4 (B+u)` satisfy

```
|mu_g(w) - mu_S(w)| <= (20/9) e^{-gamma L}
                    <= 2 e^{-L/10} sqrt(32/n'),
```

i.e. the sufficient `mu`-separation condition of Theorem NearDF
(`mu_g(w) - mu_S(w) > 2 eps_L sqrt(32/n')`) **cannot hold** at `n' = C N*`
on the polynomial-`B` slice (nor at any `n'` up to the Lemma Upoly ceiling).
The comparison is an exact integer inequality at `L = 5000` (Taylor lower
bound `e^t >= t^50/50!`) plus monotonicity; verified finite in verifier
block [E]. The same holds for every
`u <= (e^{0.01L}/((40 sqrt 2/9) sqrt(C) L^2))^2 - 4L` (e.g. `u <= 10^24`
at `L = 5000`, `C = 1`), so in particular at `delta = 1/8`.

Consequently route (a) of this packet ("prove the `mu`-condition on a class
beyond `H2^{sl}`") is **impossible at `C N*` for all in-class pairs** in
that range: no choice of pair, window or threshold makes the `mu`-route a
uniform Lemma W proof. This is the precise negative answer to the
`mu`-window question; it is **not** an obstruction to DF checks
themselves (Section 6: `mu` is sufficient, not necessary).

**Structure behind Theorem MU (proved here, Section 2).** With
`P_v(k)` the Poisson-binomial law of `L` Bernoulli variables with
parameter `1/20` where `v_i = w_i` and `59/60` where `v_i != w_i`, and
`S_v = sum_{k<=K_L} P_v(k)(-1/59)^k`, one has the exact identities

```
E_x[T_w] = p_x(w)                                    (mean identity),
E_x[T_w 1[k>L/25]] = e^{a L} sum_{v} p_x(v) G_v,
G_v = sum_{k>K_L} P_v(k)(-1/59)^k,   |G_v| <= 59^{-(K_L+1)},
sum_k P_v(k)(-1/59)^k = (56/59)^L if v = w, and 0 if v != w.
```

So the far mean is a weighted alternating sum over the whole width-`L`
window spectrum of `x` with weights that decay in the Hamming distance
`d(v,w)`; it is **not** proportional to `p_x(w)` (verified finite: at
`L = 4..24` the exact ratio `mu_x(w)/(p_x(w) R_L/Pr[k>L/25])` is far from
`1` for the two-run family; verifier block [C]). The exponent `gamma` is
the saddle point at `k = L/25`: `e^{aL} 59^{-L/25} = e^{-gamma L}`.

**Blind pairs and order-2-equal pairs (Section 5).**
- *Distinct same-length in-class pairs have different width-`L` spectra*
  (proved here): if `p_S = p_g` then `q_S = q_g`, and since both are in
  `C_506(L)` (singleton own-length fibre) this forces `g in [S]`.
  For the Theorem Blind pairs `h` is prime, so `|p_S(w) - p_g(w)|` is
  `0` or at least `1/h` at every `w`.
- Theorem MU is uniform in `(x,w)`, hence applies verbatim to the Blind
  pairs and to the order-2-equal pairs that `Psi_{lag1}` is blind to
  (`AACACC`/`AACCAC` at `L = 4,5`, imported audited). At `B = O(L)` the
  `mu`-condition fails for them too. For the Blind pairs at `B = h =
  Theta(2^L)` the bound is not enough to exclude `mu`-separation (N* is
  exponentially large in L there), but Lemma W is uniform in `B`, and
  the same check must also work at `B = L+1` where the condition is
  excluded: the Blind pairs do not rescue the `mu`-route either.

**What stays open (Section 6, labelled).** Whether DF checks can separate
inside the window through the *near* event (`k <= L/25`, one read with a
small mismatch count and a huge `T_w`), where `mu` is irrelevant. This
note does not decide it; it gives the exact per-read form, explains why
`mu` is not the right criterion there, and labels the resulting
conjecture **open**.

## 1. Setting, definitions, imports

Benchmark, read law, `C_506`, `N*`, `U`, Definition P/V and Lemma W are
as in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) Sections 0--1 and
[composition3-promise-506.md](composition3-promise-506.md) Sections 1--3
(imported at their audited scopes). Lemma W asks for an absolute `C` and
a deterministic `O(nL)` predicate correct and sound uniformly in
`B > L`, `0 < delta <= 1/8`, against read-dependent candidates
`L <= |g| <= U`; it remains **OPEN**.

Notation: `x, S` are circular DNA truths (`h = |x| >= L`), `g` a candidate
(`m = |g|`), `w` a width-`L` DNA word, `D_w(x)` the number of starts of
`x` whose width-`L` window is `w`, `p_x(w) = D_w(x)/h` (so
`sum_w p_x(w) = 1`), `q_x(w)` the noisy width-`L` marginal,
`K(a,b) = 19/20` if `a = b` else `1/60`, `M = K^{-1}`.

Imported audited inputs, at their stated scopes:

- (J10) Lemma Typ of [lemmaw-span-506.md](lemmaw-span-506.md) Section 3
  (audited): for any circular truth `x`, read `Y`, pattern `w`, with
  `k = #{i : Y_i != w_i}`: `Pr[k <= L/25] <= exp(-L/1250)`; and on
  `{k > L/25}`, `|T_w(Y)| <= exp(-L/10)`; and `q_x(w) <= (19/20)^L`.
- (J5) Lemma Upoly of [psound-wide-506.md](psound-wide-506.md) Section 4.1
  (audited): `N*(B,L,2^{-u}) <= 4 B^4 (B+u)` for all `B >= L >= 2`,
  `u >= 3`; for general `0 < delta <= 1/8` the same bound holds with
  `u = ceil(log2(1/delta))` (monotonicity of `N*` in `delta`, as in
  [lemmaw-near-506.md](lemmaw-near-506.md) Section 5).
- (J12) Theorem NearDF of [lemmaw-near-506.md](lemmaw-near-506.md)
  Sections 3.3--3.4 (audited PASS with repairs R-NEAR-1--R-NEAR-5): the
  in-window `mu`-separation condition
  `mu_g(w) - mu_S(w) > 2 eps_L sqrt(32/n)` is sufficient; the exact
  constant is not claimed (R-NEAR-3).
- (J13) Theorem Blind of [lemmaw-select-506.md](lemmaw-select-506.md)
  (audited): for every `L >= 32` there are primitive same-length in-class
  pairs in distinct rotation classes with identical order-`<=4` profiles.
- (J14) The order-2 equality of `AACACC`/`AACCAC` at `L = 4,5` in
  [psound-lag-506.md](psound-lag-506.md) Section 5 (audited PASS with
  repair R-L2): all lag-pair marginals agree and the minimal subset-size
  order is `3`.
- (J8) `N*` exponent-shift stability (`X2'(c)` of
  [composition3-promise-506.md](composition3-promise-506.md) Section X2',
  PROVED and audited) is not used here.

Everything else is proved here or is finite (verifier).

## 2. Exact structure of the far-conditional mean

**Lemma 2.1 (channel inverse; proved here).** `K = (14/15) I + (1/60) J`
(`J` the all-ones matrix), `M = K^{-1} = (15/14) I - (1/56) J`, and

```
M(a,a) = 59/56,  M(a,b) = -1/56 (a != b),  T_w(Y) = (59/56)^L (-1/59)^{k(Y,w)}.
```

*Proof.* `(14/15) + 4(1/60) = 1`, `(15/14) - 4(1/56) = 1`, and
`(15/14)(14/15) = 1`, `-(1/56)(14/15) + (15/14)(1/60) - 4(1/56)(1/60)
= -1/60 + 1/56 - 1/840 = 0`. The product form is immediate. []

**Lemma 2.2 (mean identity; proved here).** *For every circular `x` with
`h >= L` and every width-`L` `w`: `E_x[T_w] = p_x(w)`.*

*Proof.* `E_x[T_w] = sum_y q_x(y) T_w(y)` and
`q_x(y) = (1/h) sum_r prod_i K(x_{r+i}, y_i)`. Summing over `y`:
`prod_i sum_{y_i} K(x_{r+i}, y_i) M(w_i, y_i) = prod_i (K M^T)(x_{r+i}, w_i)
= prod_i 1[x_{r+i} = w_i]` because `K` is symmetric and `M = K^{-1}`. So
`E_x[T_w] = (1/h) # {r : x_{r..r+L-1} = w} = p_x(w)`. []

**Lemma 2.3 (window decomposition; proved here).** *For `v` a width-`L`
word let `P_v` be the law of `sum_i Bernoulli(r_i)` with `r_i = 1/20` if
`v_i = w_i` and `r_i = 59/60` otherwise. Then for every `x` and every
`0 <= k <= L`: `Pr_x[k(Y,w) = k] = sum_v p_x(v) P_v(k).`*

*Proof.* Condition on the clean window `v` of the read (start uniform,
probability `p_x(v)` for `v`); given `v`, each position is independently
mismatched from `w` with probability `1/20` (if `v_i = w_i`) or `59/60`
(if `v_i != w_i`), since the noisy letter equals `w_i` with probability
`19/20` resp. `1/60`. []

**Lemma 2.4 (alternating transform; proved here).** *For each window
`v`, with `d = d_H(v,w)`: `sum_k P_v(k)(-1/59)^k = (56/59)^L` if `d = 0`,
and `0` if `d >= 1`.*

*Proof.* `sum_k P_v(k) z^k = prod_i ((1-r_i) + r_i z)`; at `z = -1/59`
a match position contributes `19/20 - 1/(20*59) = (19/20)(58/59) = 56/59`
and a mismatch position contributes `1/60 - (59/60)(1/59) = 0`. []

**Theorem 2.5 (exact far-mean decomposition; proved here).** *With
`K_L = floor(L/25)`, `a = ln(59/56)`, `S_v = sum_{k<=K_L} P_v(k)(-1/59)^k`
and `G_v = sum_{k>K_L} P_v(k)(-1/59)^k`:*

```
E_x[T_w 1[k > L/25]] = e^{a L} sum_v p_x(v) G_v ,
mu_x(w)             = e^{a L} sum_v p_x(v) G_v / Pr_x[k > L/25] .
```

*Proof.* `T_w 1_far = (59/56)^L (-1/59)^k 1[k > K_L]` by Lemma 2.1;
average by Lemma 2.3 and exchange the finite sums. []

*Remark.* `G_w = (56/59)^L - S_w` and `G_v = -S_v` for `v != w`
(Lemma 2.4). The last included term of `S_v` has sign `(-1)^{K_L}` and the
first tail term of `G_w` has sign `(-1)^{K_L+1}`. No termwise domination is
claimed: since `K_L < L/20`, the pmf can still be increasing at `K_L`
(e.g. `L = 24`, `v = w`: `P(0) = 0.292 < P(1) = 0.369`), so `S_v` is not
dominated by its `k = K_L` term in general. Heuristically the weights are
largest for windows `v` at small Hamming distance from `w`; `mu_x(w)` is
an order-`L` spectral functional and is not proportional to `p_x(w)`
(verified finite: the exact ratio `mu_x(w)/(p_x(w) R_L / Pr[k>L/25])`
exceeds `2` and differs between the two members of the two-run family for
every `L = 4..24`; verifier block [C]). Whether `mu_x(w)` is a function of
`p_x(w)` alone is not decided here.

## 3. Theorem MU: the uniform bound

**Theorem 3.1 (MU; proved here).** *For every `L >= 2`, every circular
`x` with `h >= L` and every width-`L` `w`:*

```
|E_x[T_w 1[k > L/25]]| <= e^{-gamma L},     gamma = ln 56 - (24/25) ln 59,
|mu_x(w)| <= e^{-gamma L} / (1 - e^{-L/1250}).
```

*Proof.* By Theorem 2.5 and `|G_v| <= sum_{k>K_L} P_v(k) 59^{-k}
<= 59^{-(K_L+1)}` (as `sum_k P_v(k) <= 1`),

```
|E_x[T_w 1_far]| <= e^{a L} 59^{-(K_L+1)}.
```

Now `a L - (K_L+1) ln 59 = -gamma L + (L/25 - K_L - 1) ln 59` by
`gamma = ln 59 /25 - ln(59/56)`, and `L/25 - K_L - 1 <= 0` because
`K_L >= L/25 - 24/25`. Hence `|E_x[...]| <= e^{-gamma L}`. The denominator:
`Pr_x[k > L/25] = 1 - Pr_x[k <= L/25] >= 1 - e^{-L/1250}` by (J10). []

**Corollary 3.2 (numerical form; proved here + finite).**
`gamma = 0.1109157445... >= 11/100`; for `L >= 2880`,
`|mu_x(w)| <= (10/9) e^{-gamma L}`.

*Proof.* `1 - e^{-L/1250} >= 9/10` at `L >= 2880`: `e^{-2304/1000} <= 1/10`
because `e^{2304/1000} >= 10`, checked exactly from
`e >= E20 := sum_{j=0}^{20} 1/j!` by the integer inequality
`E20^{2304} >= 10^{1000}` (verifier block [B]; the weaker
`E20^{2304} >= 10` does not imply `e^{2.304} >= 10`). `gamma >= 11/100`: by
`gamma = ln 56 - (24/25) ln 59` this is `56^25/59^24 >= e^{11/4}`, and
`e^{11/4} <= 16` (partial sum plus remainder bound), so the exact
integer inequality `56^25 >= 16 * 59^24` suffices (verifier block [B];
margin `56^25/59^24 = 16.004879...`). []

**Remark 3.3 (sharpness of the exponent; evidence).** The exponent
`gamma` is exact as a saddle point: `e^{aL} 59^{-L/25} = e^{-gamma L}`.
The true `|mu|` is of the same exponential order for generic `x, w`
(evidence only: for `R_L = sum_{k>K_L} Bin(L,1/20)(k)(-1/59)^k`,
`ln|R_L|/L` is still increasing at accessible `L` and below `-gamma`
(exact values `-0.471` at `L = 10`, `-0.160` at `L = 24`, `-0.128` at
`L = 400`, `-0.120` at `L = 800`, `-0.116` at `L = 1600`); the limit is
not computed; and `mu` is bounded below by the `v = w` term). No matching
lower bound is proved here.

## 4. The `mu`-condition at `C N*`

Theorem NearDF (imported audited) reduces in-window DF separation to

```
mu_g(w) - mu_S(w) > 2 eps_L sqrt(32/n)                        (mu-sep)
```

as a *sufficient* condition, with the exact constant left open
(R-NEAR-3). Theorem MU bounds the left side uniformly.

**Corollary 4.1 (MU-obs; proved here).** *Let `C >= 1`, `u >= 3`,
`0 < delta <= 1/8` with `u = ceil(log2(1/delta))`, `B >= L`,
`n >= C N*(B,L,delta)`, `B <= 4L` and `L >= 2880`. If*

```
e^{L/100} >= (40 sqrt 2/9) sqrt(C) L^2 sqrt(4L+u)                (E-obs)
```

*then (mu-sep) fails at every `w`, every pair `(S,g)` with `|S|, |g| >= L`
and every `n'` with `C N*(B,L,delta) <= n' <= 4 C B^4 (B+u)`. Condition
(E-obs) holds for all
`L >= 5000` when `C <= 10^13` and `u <= (e^{0.01L}/((40 sqrt 2/9) sqrt(C)
L^2))^2 - 4L` (e.g. `u <= 10^24` at `L = 5000`, `C = 1`).*

*Proof.* By Lemma Upoly, `C N* <= 4 C B^4 (B+u)`; for every
`n' <= 4 C B^4 (B+u)` we have `n' <= 4 C (4L)^4 (4L+u)`, so
`sqrt(32/n') >= sqrt(2)/(8 sqrt(C) L^2 sqrt(4L+u))`; the top of the
interval is the worst case, since larger `n'` only decreases the right
side. The left side of
(mu-sep) is at most `2 (10/9) e^{-gamma L} <= 2 (10/9) e^{-L/10} e^{-L/100}`
by Corollary 3.2, so (mu-sep) would force
`e^{L/100} < (40 sqrt 2/9) sqrt(C) L^2 sqrt(4L+u)`, contradicting
(E-obs). For `L >= 5000`, `C <= 10^13`, `u >= 3` the inequality (E-obs) is
checked exactly with `e^t >= t^{50}/50!` at `t = 50` and monotonicity of
`e^{L/100}/(L^2 sqrt(4L+u))` in `L` for `L >= 5000` (its log-derivative is
`1/100 - 2/L - 2/(4L+u) >= 1/100 - 2/5000 - 2/20000 > 0`; verifier
block [E]). []

**What Corollary 4.1 says and does not say.** It says: the `mu`-condition,
the only stated sufficient criterion inside the window, is *false* at
`n = C N*` for all pairs near `B ~ L` once `L` is large. Hence no
same-length Lemma W proof near `B ~ L` can be built on the `mu`-condition
(route (a) of this packet is impossible in that range). It does **not**
say that DF checks fail: `mu` is not a necessary condition (Section 6).

## 5. Blind pairs and order-2-equal pairs

**Lemma 5.1 (width-`L` spectra of distinct in-class same-length pairs
differ; proved here).** *Let `S, g` be primitive circular words of the same
length `h >= L`, both in `C_506(L)` (singleton own-length `L`-spectrum
fibre), in distinct rotation classes. Then `p_S != p_g` as width-`L`
spectra.*

*Proof.* If `p_S = p_g` then `q_S = q_g`, since `q = K^{tensor L} p` and
`K` is invertible. But `p_S = p_g` means `D_L(S) = D_L(g)`, so `g` lies in
the own-length fibre of `S`, which is the singleton `[S]`: contradiction. []

*Consequence.* For such pairs, `|p_S(w) - p_g(w)| >= 1/h` at some `w`
(multiples of `1/h`). In particular for the pairs of Theorem Blind
(`h` prime, `2^{L-2} < h < 2^{L-1}`, order-`<=4` profiles identical,
imported audited from [lemmaw-select-506.md](lemmaw-select-506.md)), the
width-`L` spectra differ by at least `1/h` although all order-`<=4`
profiles agree.

**Theorem MU applied.**
- *Blind pairs.* Theorem MU is uniform in `(x,w)`: `|mu_x(w)| <=
  (10/9)e^{-gamma L}` for `L >= 2880`. At `B = h = Theta(2^L)` the
  threshold `2 eps_L sqrt(32/n)` is far below `e^{-gamma L}` (since
  `N* >= c_B B^4 u/L` is exponentially large in `L`), so the bound
  does **not** exclude `mu`-separation there; it remains **open** for the
  Blind pairs at their own `B`. Lemma W is uniform in `B >= L`, and on
  the polynomial-`B` slice (`B <= 4L`) Corollary 4.1 excludes the
  `mu`-condition for every pair in the class; the Blind pair itself has
  `h = Theta(2^L) > B` there, so it is not an instance at `B = L+1`.
  Hence the Blind pairs give no `mu`-route on the polynomial-`B` slice,
  while a `mu`-route at `B >= h` is not decided by this note.
- *Order-2-equal pairs.* For `S = AACACC`, `g = AACCAC` at `L = 4`
  (`h = 6`, both in class, order-2 profiles equal: imported audited from
  [psound-lag-506.md](psound-lag-506.md) Section 5), the width-4 spectra
  differ at 8 of the 10 window values and the exact far means are, e.g.
  at `w = AACC`: `mu_g = -8.705783 x 10^{-4}`,
  `mu_S = -6.052916 x 10^{-3}` (difference `5.18 x 10^{-3}`);
  at L = 5 the widest difference is `2.18 x 10^{-3}` (verifier block [D]).
  These are finite instances at `L = 4,5`, where Corollary 4.1
  (`L >= 2880`) does not apply; no uniform conclusion is drawn from them
  beyond Theorem MU itself.

## 6. What is not decided: the near-event loophole

This section is **not proved** and is clearly separated from Sections 2--5.

Theorem NearDF's window analysis conditions on the far event. But a DF
check accepts at `w` iff `|Pdec(w) - p_g(w)| <= tau_w` with
`Pdec(w) = (1/n) sum_i T_w(Y_i)`, and `T_w` on the *near* event can vastly
exceed `eps_L`: a single read with `k = 0` contributes `(59/56)^L =
e^{0.052 L}`. So `mu` controls only the typical-event route; separation
can also come from one near read.

Exact per-read form: with `P_x(k)` of Lemma 2.3 and
`c_k = (59/56)^L (-1/59)^k`, `Pdec(w)` is the average of `n` iid copies of
`c_{k(Y,w)}` under truth `x`. At an in-window threshold
`tau_w = p_g(w) - ell`, `0 <= ell <= eps_L`, acceptance is

```
ell <= Pdec(w) <= 2 p_g(w) - ell.
```

Since `P_x(k)` for `k <= L/25` has the Poisson-binomial form of
Lemma 2.3, `Pr_x[Pdec >= ell]` is (heuristically) `1 - exp(-n p_x(w) F)`
with `F = Pr[Bin(L,1/20) <= k_0]`,
`k_0 = floor((a L - ln(n ell)) / ln 59)`; `F` ranges continuously from `~1/2` down to `e^{-0.0019 L}` as
`ell` goes from `e^{-0.15 L}/sqrt(n)` up to `eps_L`.

**Conjecture (open, heuristic).** DF checks can separate inside the
window at `n = C N*` for pairs with `p_g(w) >= 20 p_S(w)` at a tested `w`
and `L` in a range where `n p_g(w) F(eps_L) >= 3`, even though (mu-sep)
fails there by Corollary 4.1. Conversely, when
`n p_g(w) F(eps_L) < 3`, no in-window DF check at that coordinate can be
complete for `g`.

This would show that `mu` is the wrong criterion in both directions and
that the DF window is not decided by Corollary 4.1. It is consistent with
(not contradicted by) Theorem NearDF, which leaves the window open. A
rigorous treatment (exact Chernoff bounds for the heavy-tailed `Pdec`
under both truths, and the upper acceptance bound `Pdec <= 2p_g - ell`)
is left to a future packet; no claim is made here.

**Order-3 remark (labelled, not attempted here).** For the uniform
order-3 selector alternative of the packet: the audited order-3
obstruction pair of [psound-triple-506.md](psound-triple-506.md)
(`AAACAACCCACC`/`AAACCACCCAAC`, identical triple marginals at every lag
triple) shows that any fixed `O(1)` set of single-offset triples fails on
some in-class pair, and all-triples costs `Theta(nL^2)`; an `O(nL)`
growing-order selector is outside the models proved here. No new order-3
result is claimed in this packet.

## 7. Finite verifier

`python3 docs/research/verify_506_lemmaw_mu.py` (exact integer/`Fraction`
arithmetic; no randomness; no floating point in any decision):

- [A] Channel algebra: `K M = I_4` entrywise; `K = (14/15)I + (1/60)J`;
  `M(a,a) = 59/56`, `M(a,b) = -1/56`; the eigenvalue identity on sum-zero
  vectors `||K Delta|| >= (14/15)||Delta||`.
- [B] Constants: the two forms of `gamma` agree by `1/25 - 1 = -24/25`;
  `gamma >= 11/100` via `e^{11/4} <= 16` (exact rational series) and the
  integer inequality `56^25 >= 16 * 59^24`; `e^{-2304/1000} <= 1/10` via
  `e >= E20 = sum_{j<=20} 1/j!` and the exact integer power comparison
  `E20^{2304} >= 10^{1000}`; `K_L >= L/25 - 24/25` for `L = 2..10^4`.
- [C] Exact instances `L = 4..24`, two-run family
  `S_L = A^{L+5}C`, `g_L = A^{L+12}CA^{L-2}C`, `w = A^L`: mean identity
  `E_x[T_w] = p_x(w)`; `sum_v p_x(v) = 1`; the exact far mean equals
  `e^{aL} sum_v p_x(v) G_v` (Theorem 2.5 re-evaluated); the sign of `mu`
  equals `(-1)^{K_L+1}`; `|mu| <= e^{-gamma L}/Pr[k>L/25]`
  (Theorem 3.1; exact rational comparison with a rational lower bound
  for `e^{-gamma L}`); the ratio `mu/(p R_L/Pr)` is far from 1.
- [D] Pairs: `AACACC`/`AACCAC` at `L = 4,5` (order-2-equal, imported
  audited): both in class by exhaustive Parikh-fibre enumeration; width-`L`
  spectra differ; exact `mu_g, mu_S` at every differing window; the
  maximum `|mu_g - mu_S|` recorded (Section 5).
- [E] The obstruction comparison: exact integer check of
  `(L/100)^{50}/50! >= (40 sqrt(2)/9) sqrt(C) L^2 sqrt(4L+u)` at
  `L = 5000`, `u = 3`, `C in {1, 10^6, 10^13}` by integer arithmetic on
  powers and factorials (squaring to remove the square roots);
  monotonicity in `L` and `C`.
- [F] `R_L` finite values `L = 2..24` and `|R_L| < e^{-L/10}`
  (integer comparison `(65/24)^L <= 1/|R_L|^{10}`; `e >= 65/24` exact by
  series).

The computations are the finite instances and exact constants listed; the
all-parameter statements are Theorem 2.5, Theorem 3.1, Corollary 3.2,
Corollary 4.1, Lemma 5.1.

Independently audited: [`verify_506_lemmaw_mu_audit.py`](verify_506_lemmaw_mu_audit.py)
(10,676 exact checks, no shared code with the verifier above) in
[lemmaw-mu-506-review.md](lemmaw-mu-506-review.md).

## 8. Ledger

**Question.** At exactly `epsilon = 1/20`, near `B ~ L`: decide the DF
`mu`-window left open by Theorem NearDF -- does the far-conditional-mean
condition `mu_g(w) - mu_S(w) > 2 e^{-L/10} sqrt(32/n)` hold on some in-class
class beyond `H2^{sl}` at `n = C N*` (giving a same-length `O(nL)` Lemma W
there), or do in-class pairs have `mu` vanishing/too small (obstruction)?
Specifically for the Theorem Blind pairs and the order-2-equal pairs that
`Psi_{lag1}` is blind to.

**Result.** `mu_x(w)` is bounded and structured: exactly
`mu_x(w) = e^{aL} sum_v p_x(v) G_v / Pr[k > L/25]` (weighted alternating
window spectrum; the weights are heuristically concentrated at small
`d(v,w)`), and uniformly
`|mu_x(w)| <= e^{-gamma L}/(1 - e^{-L/1250})` with
`gamma = ln 56 - (24/25) ln 59 = 0.110915... > 1/10`. Hence `mu` is
exponentially below the window width `e^{-L/10}`, and the `mu`-condition
fails at `n = C N*` for every pair when `B <= 4L`, `C <= 10^13`,
`L >= 5000`, `u` in the verified range (E-obs; e.g. `u <= 10^24` at
`C = 1`; Corollary 4.1). Route (a) of the packet is impossible on the
polynomial-`B` slice; the answer is the negative horn (b) for the
`mu`-route. DF checks themselves are not obstructed (Section 6: `mu` is
sufficient, not necessary; near-event separation is labelled open).
Blind pairs: width-`L` spectra differ though order-`<=4` profiles agree;
the uniform bound applies; at `B = h` the condition is not excluded, and
a `mu`-route there is not decided. Order-2-equal pairs: exact far-mean
values at `L = 4,5` recorded.

**Epistemic class.** Proved here modulo audited imports: Lemmas 2.1--2.4,
Theorem 2.5, Theorem 3.1, Corollary 3.2 (finite part in verifier),
Corollary 4.1, Lemma 5.1. Imported audited: Lemma Typ (J10), Lemma Upoly
(J5), Theorem NearDF's window statement (J12), Theorem Blind (J13) and the
`AACACC`/`AACCAC` order-2 equality (J14). Verified finite: verifier blocks
[A]--[F]; independently re-verified in
[lemmaw-mu-506-review.md](lemmaw-mu-506-review.md) by
`verify_506_lemmaw_mu_audit.py`. Heuristic/conjecture: the near-event
criterion and the order-3 remark (Section 6), explicitly open.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon = 1/20`; Lemma W quantifiers of Section 1; the `mu`
condition as stated (sufficient form of Theorem NearDF, constant not
claimed exact); `B <= 4L` (the polynomial-`B` slice) for the Lemma Upoly
comparison.

**Evidence.** Sections 2--5 proofs; `verify_506_lemmaw_mu.py` blocks
[A]--[F] and the independent
`verify_506_lemmaw_mu_audit.py` (exact rational/integer arithmetic).

**Failed approaches.**
- *Proportionality of `mu` to `p_x(w)`.* False at moderate `L`:
  heuristically windows `v` at small Hamming distance from `w` dominate
  the weighted sum, and
  the exact ratio `mu_x(w)/(p_x(w) R_L/Pr[k>L/25])` exceeds `2` and differs
  between the two members of the two-run family for every `L = 4..24`
  (block [C]); `mu` is an order-`L` spectral functional.
- *A matching lower bound `|mu| >= e^{-gamma L}/poly`.* Not proved; the
  alternating sums can cancel and the lower bound would need the
  `k = L/25` term to dominate, which is plausible but not shown.
- *Closing the DF window by `mu` alone.* The `mu`-condition is
  sufficient, not necessary: one near read with small `k` can push
  `Pdec` above any in-window threshold; hence Corollary 4.1 obstructs
  the route, not the check (Section 6, labelled open).
- *Order-3 `O(nL)` selector.* Not attempted beyond the labelled remark;
  the audited order-3 obstruction pair and the `Theta(nL^2)` all-triples
  cost are the known boundaries.

**Recommended next packet.** (i) Decide the near-event criterion
rigorously: exact Chernoff upper/lower bounds for `Pdec(w)` under both
truths at in-window thresholds; either prove a DF check on an explicit
class (beyond `H2^{sl}`, via near-event separation) with an explicit `C`,
or extend the obstruction to all DF checks. (ii) Cross-length
`{lcm > Lambda}` residual with `h_min` recovery, or a sharper `N*` lower
bound at minimum-gap pairs. (iii) Out-of-class candidate gate (`Phi_L`
decision in `O(mL)`), unchanged.

**Branch and commit.** `research/506-s50-o7mu-20261216`, based on
`origin/optimal-noisy`; this note, `verify_506_lemmaw_mu.py` and the O7
gap-map update are committed on it (signed; see branch history). Not
merged into `optimal-noisy` or `main` by this packet.

## 9. Audit repairs (2026-12-16)

Applied by the independent audit
[lemmaw-mu-506-review.md](lemmaw-mu-506-review.md) (PASS with repairs
R-MU-1--R-MU-9); the audit's independent verifier is
[`verify_506_lemmaw_mu_audit.py`](verify_506_lemmaw_mu_audit.py) (no shared
code with `verify_506_lemmaw_mu.py`).

- **R-MU-1 (constant certificate, §3.2 and §7 [B]).** `E20^{2304} >= 10`
  does not imply `e^{2.304} >= 10` (it gives only
  `e^{2.304} >= 10^{1/1000}`). Replaced by the exact
  `E20^{2304} >= 10^{1000}`, which does; it holds with margin
  `E20^{2304} = 10^{1000.614...}`.
- **R-MU-2 (§3.2 margin).** `56^25/59^24 = 16.004879...`, not
  `16.0057...`.
- **R-MU-3 (§0 exponent).** Since `gamma = 0.1109157445... < 0.11092`, the
  bound `|mu| <= e^{-0.11092 L}` is false; replaced by
  `|mu| <= (10/9)e^{-gamma L}` with `gamma > 0.11091`.
- **R-MU-4 (§0 and §4, Corollary MU-obs).** (i) The summary omitted
  condition (E-obs); it is now carried explicitly and the `u` bound is
  stated as a sufficient range for it. (ii) `n >= C N*` plus Lemma Upoly
  does **not** give `n <= 4 C B^4(B+u)`; it gives that
  `C N* <= 4 C B^4(B+u)` (so the interval is nonempty), and the
  obstruction is stated for `n'` in `[C N*, 4 C B^4(B+u)]`; beyond the
  top of the interval it is not claimed (the threshold decreases). (iii)
  The displayed comparison is `<=`, not `<`, at exact
  equality in (E-obs); since (mu-sep) is strict, `<=` suffices. (iv)
  Corollary 4.1 uses Corollary 3.2 and therefore needs `L >= 2880`; the
  hypothesis is now explicit (the applications use `L >= 5000`). (v) The
  pairs are restricted to `|S|, |g| >= L`, where `mu` is defined. The
  conclusion is unchanged: it concerns the stated `mu`-separation
  condition, not DF checks and not Lemma W.
- **R-MU-5 (§5, Blind and order-2 pairs).** At `B = L+1` the Blind pair
  (length `h = Theta(2^L)`) is not in the Lemma W class `|S| <= B`, so it
  cannot be an instance there; and the `AACACC`/`AACCAC` instances are at
  `L = 4,5`, below Corollary 4.1's `L >= 2880`. The paragraph now claims
  only what the quantifiers give: no `mu`-route on the polynomial-`B`
  slice from the Blind pairs, and a `mu`-route at `B >= h` is undecided.
- **R-MU-6 (§2 Remark).** The termwise domination of `S_v` by its
  `k = K_L` term is false in general: `K_L < L/20` is below the mode, and
  at `L = 24`, `v = w`, `P(0) = 0.292 < P(1) = 0.369`. The remark now says
  only what Lemma 2.4 gives, states the decay in `d(v,w)` as a heuristic,
  and replaces "not a function of `p_x(w)` alone" by the proved finite
  statement "not proportional to `p_x(w)`" (whether it is a function of
  `p_x(w)` alone is not decided).
- **R-MU-7 (§1 imports).** Theorem NearDF (J12), Theorem Blind (J13) and
  the `AACACC`/`AACCAC` order-2 equality (J14) were used but not listed as
  imported audited inputs; they are listed now, so "everything else is
  proved here or finite" is correct.
- **R-MU-8 (Remark 3.3).** The claim `ln|R_L|/L -> -gamma`, "slowly from
  above", is not computed and is not supported: the exact values are
  `-0.471` (`L = 10`), `-0.160` (`24`), `-0.128` (`400`), `-0.120` (`800`),
  `-0.116` (`1600`), all below `-gamma` and still increasing; the limit is
  not computed. The remark is now labelled evidence with those finite
  values.
- **R-MU-9 (Lemma 2.1 proof).** The arithmetic slip
  `-1/60 + 1/56 - 1/210 = 0` is corrected to
  `-1/60 + 1/56 - 1/840 = 0` (`4(1/56)(1/60) = 1/840`).

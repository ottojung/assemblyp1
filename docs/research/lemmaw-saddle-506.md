# The coefficient saddle near `B ~ L`: exact per-read rate of the two-run pair and closure of the Hellinger certificate for (6.1)

Status: **research note; independently audited in
[lemmaw-saddle-506-review.md](lemmaw-saddle-506-review.md) §0 (PASS with
repairs R-SAD-1--R-SAD-8, 2026-12-17, applied inline; see Section 9).**
Session 50, 2026-12-17, branch
`research/506-s50-o7saddle-20261217`, based on `origin/optimal-noisy`.
It attacks the coefficient-saddle question of
[lemmaw-llt-506.md](lemmaw-llt-506.md) Section 7 item 1 (the LLT in
explicit coefficient form) for gap-map leaf O7 (Lemma W near `B ~ L`).
It does **not** settle (6.1), does not prove Lemma W in general, does not
close O7 (O7 stays **OPEN**, E27 keeps its label), proves no general lower
bound and claims no milestone completion. Exactly `epsilon = 1/20`; no
Lean.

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
the Hellinger criterion (LLT-1, LLT-2) with the exact per-read law
(LLT-3) in [lemmaw-llt-506.md](lemmaw-llt-506.md) as repaired
R-LLT-1--R-LLT-7 and audited in
[lemmaw-llt-506-review.md](lemmaw-llt-506-review.md) (PASS with
repairs); the multi-coordinate bounds M1--M5 and `(H-cov)` in
[lemmaw-multi-506.md](lemmaw-multi-506.md) (audited PASS with repairs
R-AUD1--R-AUD7, in particular R-AUD3 excluding mean-variance tests); the
class DF0 and the near window in [lemmaw-near-506.md](lemmaw-near-506.md).

Companion finite verifier:
[`verify_506_lemmaw_saddle.py`](verify_506_lemmaw_saddle.py) (standard
library only; integers and `Fraction`s only; no randomness; no floating
point in any decision; no code shared with any other 506 verifier;
`OK (1752 exact checks)`).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **imported standard** (textbook inequality in
explicit form), **verified finite** (exact bounded computation; listed
instances only), **evidence** (non-exact or non-uniform computation),
conjectures labelled **open** or **conjectured**.

## 0. Result

Fix `L >= 2`, `eps = 1/20`, `K(a,a)=19/20`, `K(a,b)=1/60` (`a != b`),
`K_L = floor(L/25)`, `eta_L = (59/56)^L 59^{-(K_L+1)}`,
`P_d(k) = [z^k] (19+z)^{L-d}(1+59z)^d/(20^{L-d}60^d)`, and
`T_w(Y) = (59/56)^L (-1/59)^{k(Y,w)}`, `F_w = T_w 1[k(Y,w) > K_L]`,
`A(w) = (1/n) sum_i F_w(Y_i)`. The two-run pair is
`S_L = A^{L+5}C` (length `L+6`) and `g_L = A^{L+12}CA^{L-2}C` (length
`2L+12`), and `w = A^L in T(g_L)`. At `w`, the start-distance profile under
the truth is `p_S = (6 P_0 + L P_1)/(L+6)` and
`p_g = p_S + u_L (P_0 - 2 P_1 + P_2)` with `u_L = 1/(2L+12)` (the
four-word form of [lemmaw-multi-506.md](lemmaw-multi-506.md) Section 0).
Write

```
R = P_0 - 2 P_1 + P_2 ,        Q = P_S ,
S(L) = sum_{k=0}^{L} R(k)^2 / Q(k) ,     chi^2 = u_L^2 S(L) .
```

`u_L^2 S(L)` is exactly the per-read chi-square `chi^2` of the pair, in the
explicit coefficient form asked for by the LLT note Section 7 item 1.

**Theorem S1 (exact saddle evaluation; proved here).** *For every `L >= 2`*

```
S(L) = C_L * E_{K ~ Bin(L,1/20)} [ Q2(K)^2 / (L + 1120 K + 342) ],
C_L = 57 (L+6) (3136/3249)^2 / (L^2 (L-1)^2),
Q2(k) = 400 (k - L/20)^2 - 360 k - L .
```

**Theorem S2 (two-sided saddle bounds; proved here).** *With
`K1 = 57*722*(3136/3249)^2 = 19668992/513` and using
`E[Q2(K)^2] = 722 L(L-1)` (Lemma 2), for every `L >= 2`:*

```
K1 (L+6) / (L (L-1) (1121 L + 342))  <=  S(L)
                                    <=  K1 (L+6) / (L (L-1) (L + 342)).
```

*In particular `S(L) = Theta(L^{-2})`: `S(L) >= K1/(1122 L^2)` for
`L >= 342` and `S(L) <= 8 K1/L^2` for `L >= 2`.*

**Theorem S3 (per-read Hellinger rate; proved here).** *Let
`H_k^2 = sum_k (sqrt(P_g(k)) - sqrt(Q(k)))^2` be the squared Hellinger
distance of the laws of `k(Y,w)`, and `h^2` the squared Hellinger distance
of the per-read laws of the single coordinate `F_w`, `w = A^L`. Then
`h^2 <= H_k^2`, and for `L >= 20000`*

```
K1/(89760 L^4)  <=  H_k^2  <=  K1/(2 L^4),
```

*while for `L >= 10^5`*

```
K1/(179520 L^4)  <=  h^2  <=  K1/(2 L^4),
```

*i.e. `0.2135/L^4 <= h^2 <= 19171/L^4` (decimals rounded outward;
`K1/179520 = 0.213575...`; audit repair R-SAD-1). The lower bound
for `h^2` holds for the vector law `(F_w)_{w in T(g_L)}` as well.*

**Corollary S4 (the Hellinger certificate is closed; proved here).**
*At `n = n_L` and `B = B_L = 2L+12`, with `C0 >= 1` and `L >= 10^5`,*

```
n_L h^2 >= 27 L ,      hence      n_L h^2 > 9/16 .
```

*So the criterion `n_L H^2 < 9/16 => (6.1) false` of LLT-2 can never be
satisfied in this family, for the single coordinate or for the full vector.
This is a proved obstruction to the Hellinger family of certificates, not a
resolution of (6.1) and not a general lower bound.*

What remains is stated exactly in Section 6: the inequality
`sup_ell (Pr_g[A >= ell] - Pr_S[A >= ell]) >= 1/2` (necessary for (6.1))
and the `(7/8, 1/8)` witness (sufficient for (6.1); `Gap >= 3/4` alone is
not sufficient, audit repair R-SAD-6). The evidence recorded there points
weakly against (6.1) for this family; nothing is proved either way.

## 1. Setting and imports

Benchmark, read law, `C_506`, `N*`, `U`, Definition P/V and Lemma W are
as in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) Sections 0--1 and
[composition3-promise-506.md](composition3-promise-506.md) Sections 1--3
(imported at their audited scopes). Class DF0 is class DF of
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.1.

Imported audited inputs, at their stated scopes:

- (JS) Lemma 3.5 of [lemmaw-llt-506.md](lemmaw-llt-506.md) (the
  second-difference collapse)
  `P_0 - 2P_1 + P_2 = 20^{-L}(56^2/9)(19+z)^{L-2}(1-z)^2`, and LLT-2
  (`n H^2 < 9/16 => (6.1) false`), LLT-1 (box normal form), all as
  repaired R-LLT-1--R-LLT-7 and audited PASS.
- (JMULTI) Theorems M1--M5 of [lemmaw-multi-506.md](lemmaw-multi-506.md)
  as repaired R-AUD1--R-AUD7, in particular M3 (exact-scale single
  coordinate obstruction) and M5 (oracle gain `<= 1.36` at `L = 4..10`).
- (JNEAR) `B_L = 2L+12`, `n_L = ceil(4 C0 B_L^4 (B_L+3))`,
  `n_L <= 5121 max(C0,1) L^5` for `L >= 10`, and the (T-D) regime of
  [lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2 (audited).

Imported standard: `(p-q)^2/(2(p+q)) <= (sqrt p - sqrt q)^2` and
`H^2 <= chi^2` (elementwise, summed); `TV <= H`; the binomial central
moments used in Lemma 2.

## 2. Exact coefficient ratios

Throughout, `P_g` is the law of `k(Y,w)` under truth `g`, `Q = P_S`, `R`
as in Section 0, and `Q2(k) = 400(k-L/20)^2 - 360k - L`.

**Lemma 1 (exact ratios; proved here).** *For every `L >= 2` and
`0 <= k <= L`:*

```
Q(k)/P_0(k) = (L + 1120 k + 342) / (57 (L + 6)) ,
R(k)/P_0(k) = (3136/3249) * Q2(k) / (L (L-1)) .
```

*Proof.* `P_1(k)/P_0(k)`: the coefficient of `z^k` in
`(19+z)^{L-1}(1+59z)` is
`19^{L-1-k} binom(L-1,k) + 59 * 19^{L-k} binom(L-1,k-1)`; dividing by
`19^{L-k} binom(L,k)` and by `3` gives
`(1/3)[19^{-1}(L-k)/L + 59 k/L] = (L + 1120 k)/(57 L)`. Since
`Q = (6 P_0 + L P_1)/(L+6)`, the first identity follows. For the second,
`[z^k] (19+z)^{L-2}(1-z)^2 = 19^{L-2-k}[binom(L-2,k)
- 2*19 binom(L-2,k-1) + 19^2 binom(L-2,k-2)]`; dividing by
`19^{L-k} binom(L,k)` and multiplying by `(56^2/9)` (JS) gives
`(3136/3249)[A - 38 B + 361 C]` with
`A = binom(L-2,k)/binom(L,k) = (L-k)(L-k-1)/(L(L-1))`,
`B = k(L-k)/(L(L-1))`, `C = k(k-1)/(L(L-1))`, whose numerator is
`(L-k)(L-k-1) - 38 k(L-k) + 361 k(k-1) = Q2(k)`. []

The verifier checks both identities for every `k` at `L = 4..24` from the
exact law `P_d` (block [A]).

## 3. The saddle evaluation and the exact second moment

**Proof of Theorem S1.** By Lemma 1,
`R(k)^2/Q(k) = P_0(k) [(3136/3249) Q2(k)/(L(L-1))]^2
* 57(L+6)/(L+1120k+342)`, and
`P_0(k) = binom(L,k)(1/20)^k(19/20)^{L-k}` is the `Bin(L,1/20)` law. []

The verifier checks the identity against the direct rational sum
`sum_k R(k)^2/Q(k)` for `L = 4..30` (block [B]). Float evidence from the
same expectation (not exact, not in the verifier; recomputed in the
audit): `L^2 S(L)` is `405.4` at `L = 10`, `1579.5` at `L = 100`,
`713.642` at `L = 1000` and `692.515` at `L = 2000` (these two exact, from
the audit verifier), `676.5` at `L = 10^4`, `673.0` at `L = 10^5` and
`672.7` at `L = 10^6`, consistent with the limit
`722 (3136/3249)^2 = 672.66...`; the value is inside the proved bracket
`[34.2/L^2, 306729/L^2]` (**evidence**; audit repair R-SAD-5: the earlier
`9826` at `L = 10^5` is wrong by a factor `~14.6`).

**Lemma 2 (binomial moments; proved here).** *For `K ~ Bin(L,1/20)` and
`W = K - L/20`: `E W = 0`, `E W^2 = 19L/400`,
`E W^3 = 171L/4000`, `E W^4 = 19L/400 + 3*361 L(L-2)/160000`, and*

```
E[Q2(K)^2] = 722 L (L-1) .
```

*Proof.* The central moments are the standard binomial ones
(`E W^3 = L p(1-p)(1-2p)`,
`E W^4 = Lp(1-p)[1 + 3(L-2)p(1-p)]` with `p = 1/20`). Expanding
`Q2 = 400 W^2 - 360 W - 19 L` gives

```
E[Q2^2] = 160000 E W^4 - 288000 E W^3 + (129600 - 15200 L) E W^2 + 361 L^2
        = 722 L (L-1) .
```

[]

**Proof of Theorem S2.** Theorem S1 gives
`S(L) = 57(L+6)(3136/3249)^2/(L^2(L-1)^2) * E[Q2(K)^2/(L+1120K+342)]`.
Since `0 <= K <= L`, the denominator lies in `[L+342, 1121L+342]`; apply
Lemma 2. The final estimates use `(L+6)/(L-1) >= 1`, `1121L+342 <= 1122L`
for `L >= 342`, and `(L+6)/(L-1) <= 8` for `L >= 2`. []

The verifier checks `E[Q2^2] = 722 L(L-1)` exactly for `L = 2..200`
(block [C]; `E[Q2^2]` is a polynomial in `L` of degree 2, so three values
already prove the identity for all `L`, and the verifier checks
`L = 2..200` directly) and the two-sided bounds for `L = 4..40`.

## 4. The Hellinger rate and the closure of the certificate

Recall `H_k^2 = sum_k (sqrt(P_g(k)) - sqrt(Q(k)))^2` for the mismatch
count at the single coordinate `w = A^L`, `h^2` for the pushed-forward law
of `F_w`, and `u_L = 1/(2L+12)`.

**Lemma 3 (uniform ratio; proved here).** *For `L >= 20000` and every
`k in [0,L]`, `P_g(k)/Q(k) <= 3/2`.*

*Proof.* `P_g/Q = 1 + u_L (R/P_0)/(Q/P_0)`, and by Lemma 1

```
u_L (R/P_0)/(Q/P_0)
  = (3136/3249) * 57 (L+6) Q2(k) / (L(L-1)(2L+12)(L+1120k+342)) .
```

`Q2` is convex in `k` with `Q2(0) = L(L-1)` and
`Q2(L) = 361 L(L-1)`, so `max Q2 = 361 L(L-1)` on `[0,L]`, while the
vertex value is `Q2 >= -19L - 81 >= -361 L(L-1)` for `L >= 2`; hence
`|Q2(k)| <= 361 L(L-1)` on `[0,L]` (audit repair R-SAD-4: the interior
minimum needs this line); also
`L+1120k+342 >= L+342`. Hence the ratio is at most

```
(3136/3249) * 361 * 57 * (L+6) / ((2L+12)(L+342)) <= 1/2
```

for `L >= 20000`: since `2L+12 = 2(L+6)`, the last expression equals
`9931/(L+342)` (up to the exact rational factor, which is
`(3136/3249)*361*57/2 = 9930.666... < 9931`), and that is at most `1/2`
as soon as `L+342 >= 19862`, i.e. `L >= 19520`. []

The verifier checks the ratio bound and the two exact endpoint values
`max Q2 = 361 L(L-1)`, `min Q2 >= -38 L` at `L = 20000, 30000, 40000,
10^5` (block [D]).

**Lemma 4 (pushforward to `F`; proved here).** *Let `a = P_g(k <= K_L)` and
`b = Q(k <= K_L)`. Then `h^2 >= H_k^2 - (a+b)`. In particular, with
`a+b <= 2 e^{-L/1250}` (the per-read near bound of (JNEAR) under every
truth), `h^2 >= H_k^2 - 2 e^{-L/1250}`.*

*Proof.* `F` is injective on `{k > K_L}` and maps all `{k <= K_L}` to the
atom `0`. Hence `h^2 = sum_{k>K_L} (sqrt(P_g)-sqrt(Q))^2 + (sqrt a - sqrt b)^2`
and `(sqrt a - sqrt b)^2 <= a+b`, while
`sum_{k<=K_L} (sqrt(P_g)-sqrt(Q))^2 <= sum_{k<=K_L}(P_g+Q) = a+b`. []

**Proof of Theorem S3.** `h^2 <= H_k^2 <= chi^2 = u_L^2 S(L)` is
elementary (`(sqrt p - sqrt q)^2 <= (p-q)^2/q`, and data processing for
the pushforward). For the lower bound on `H_k^2` use
`(sqrt p - sqrt q)^2 >= (p-q)^2/(2(p+q))`: by Lemma 3,
`p+q <= (5/2) q`, so `H_k^2 >= (1/2)(2/5) chi^2 = chi^2/5`. Then
`u_L^2 >= 1/(16L^2)` for `L >= 6`, `S(L) >= K1/(1122L^2)` for
`L >= 342`, so `H_k^2 >= K1/(5*16*1122 L^4) = K1/(89760 L^4)`; and
`u_L^2 S(L) <= K1/(4(L+6)L(L-1)(L+342)) <= K1/(2L^4)` because
`2(L+6)(L-1)(L+342) = L^3 + 694L^2 + 3408L - 4104 >= L^3` for `L >= 2`
(audit repair R-SAD-2: the earlier display `u_L^2 <= 1/(4L^2)` with
`S(L) <= 8K1/L^2` gives only `2K1/L^4`, not the claimed `K1/(2L^4)`).
For `h^2` subtract `2e^{-L/1250}` (Lemma 4): at `L >= 10^5`,
`2e^{-L/1250} <= 2e^{-80} < K1/(179520 L^4)`; the middle inequality is
checked at `L = 10^5`, and since `e^{-L/1250} L^4` is decreasing for
`L >= 5000` it holds for every `L >= 10^5` (audit repair R-SAD-3: the
literal chain `2e^{-80} < K1/(179520L^4)` fails for `L > 2.8*10^8`). []

The verifier brackets `H_k^2` with integer square roots at `L = 4..60`
(block [E]) and checks `H_k^2 <= chi^2`, `TV^2 <= H_k^2`,
`H_k^2/chi^2 >= 1/5`, `L^4 H_k^2 in [1,100]` for `L = 10..60`, and the
pushforward inequality `h^2 >= H_k^2 - (a+b)` together with `h^2 > 0`.
The ratio `H_k^2/chi^2` lies in `[1/5,1]` at `L = 4..60` (verified finite)
and for `L >= 20000` (proved); for laws of bounded ratio it is
`Theta(1)` times `chi^2`, so the per-read Hellinger rate is exactly the
chi-square rate `Theta(L^{-4})` in the proved regime. The intermediate
range is not covered by either and is not needed for the asymptotic
conclusion.

**Proof of Corollary S4.** For `C0 >= 1`,
`n_L = ceil(4 C0 B_L^4 (B_L+3)) >= 4 (2L)^4 (2L) = 128 L^5`. With
`h^2 >= K1/(179520 L^4)`, `n_L h^2 >= 128 K1 L/179520 > 27 L`. This
exceeds `9/16` for every `L >= 1`. Since `T(g_L)` contains `w = A^L` and
Hellinger distance is monotone under pushforward (dropping coordinates),
the vector `H^2` is at least the single-coordinate value, so the same
conclusion holds for the vector law. []

The verifier checks `n_L >= 128 C0 L^5`, `n_L <= 5121 max(C0,1) L^5`,
`n_L H_k^2 >= 54 L` at sampled `L`, and `n_L h^2 >= 27 L` at `L = 10^5`
(block [F]).

**What Corollary S4 means.** The Hellinger/TV sufficient condition of
LLT-2 is not merely unproved for this pair: it is false at the only scale
available (`n = n_L`, `B = B_L`). No refinement of the Hellinger or
TV-from-Hellinger bound can prove (6.1) false here, and the KL variant of
LLT-2 (remark (ii) of its proof) is closed too, since `KL >= H^2`
(imported standard). This closes the
"information-theoretic certificate" family of approaches for the two-run
pair; it says nothing about the truth of (6.1).

## 5. Vector Hellinger and the box direction

**Vector Hellinger (proved negative).** For the vector law over `T(g_L)`
(`|T(g_L)| = L+2`, verified finite in block [G]) the lower bound of
Theorem S3 is inherited, so `n_L H^2_vector > 9/16`. The matching upper bound of the same polynomial order per coordinate is
only verified finite (`L = 4..10`, block [G]); it is not proved in general.
The exact covariance computations of
[lemmaw-multi-506.md](lemmaw-multi-506.md) M5 with `(H-cov)` are the only
audited multi-coordinate input. Since `H^2_vector >= H^2_w` for every
coordinate, the vector Hellinger certificate is closed whether or not
`(H-cov)` holds.

**The box direction.** By LLT-1 (box normal form), for `n = n_L`,
`B = B_L` and `m' <= 2L+12`, (6.1) is equivalent up to an explicit `1/8`
far-event slack to the existence of `ell` with

```
Pr_g[ A(w) >= ell_w for all w in T(g) ] >= 7/8
and Pr_S[ A(w) >= ell_w for all w in T(g) ] <= 1/8 .
```

Writing `Gap(ell) = Pr_g[A >= ell] - Pr_S[A >= ell]`, LLT-1 gives:
`(6.1) => sup_ell Gap(ell) >= 1/2`, and
`(exists ell: Pr_g[A >= ell] >= 7/8 and Pr_S[A >= ell] <= 1/8) => (6.1)`
(audit repair R-SAD-6: `Gap(ell) >= 3/4` alone gives only
`Pr_g[A >= ell] >= 3/4` and `Pr_S[A >= ell] <= 1/4`, which is the
necessary side, not LLT-1(ii); explicit survival functions with
`sup Gap = 3/4` and no `(7/8, 1/8)` witness are checked in the audit
verifier). The remaining open inequality is therefore

```
(6.1*)   is   sup_ell Gap(ell) >= 1/2   or   < 1/2 ?
```

(a proof of `sup Gap < 1/2` would refute (6.1) for this pair; a proof of a
`(7/8, 1/8)` witness would prove it). No proof of either side is given
here.

Evidence recorded, each in its own class:

- **Proved (M3; M5 is verified finite), both imported audited:** at the
  exact scale of `A(w)` the
  single-coordinate mean shift is below the spread
  (`Delta^2/Var_g <= 256 L e^{-L/5500}`, `SNR^2 < 1` beyond
  `L = 600000`, the `C0 = 1` slice of (JNEAR)), and the finite
  multi-coordinate oracle gain over the best
  single window is at most `1.36` at `L = 4..10`; a mean-variance test is
  excluded (R-AUD3).
- **Proved here:** the per-read Hellinger and chi-square are both
  `Theta(L^{-4})`; `n_L h^2 -> infinity`; hence `H_n^2 = 1-(1-h^2)^n -> 1`
  for the `n`-fold product. This does **not** give a separation bound for
  the scalar statistic `A`: in fact `min(x,1) <= sqrt(x)` and
  `E_Q[sqrt(dP/dQ)] = 1 - H^2/2` give
  `1 - TV_n <= prod (1 - H_i^2/2) <= exp(-n h^2/2) -> 0`, so the `n`-fold
  laws are also far in total variation (audit repair R-SAD-7: the earlier
  Gaussian parenthetical claimed the opposite, which is impossible for
  product laws). What fails is the step from the full product law to
  `Gap`, which concerns one statistic `A`; the Hellinger data are
  therefore uninformative about `Gap`.
- **Verified finite:** for every `w in T(g_L)` at `L = 4..10`, the
  per-coordinate `H_k^2` and `chi^2` are positive with
  `H_k^2/chi^2 >= 1/20` and `L^4 H_k^2 in [1,200]` (block [G]); all coordinates
  are of the same polynomial order.
- **Evidence (float, not exact):** the ratio `P_g/Q` stays bounded and the
  exact-law computations at `L = 4..60` give `H^2/chi^2` in `[1/5,1]`
  (verified finite); the mean part of `Gap` is below the spread by M3/M5.
  Together these point weakly against (6.1) for this family, but the
  heavy-tailed `F_w` make any Gaussian comparison non-uniform (LLT note
  Section 7 item 2), so no weight beyond "evidence" is claimed.
- **Conjectured:** `(6.1) is false for the two-run pair at B_L = 2L+12`
  (no proof; the opposite is also not excluded).

No box satisfying (6.1) is constructed, and no impossibility proof beyond
Corollary S4 is given.

## 6. What remains open (precise)

1. **The box gap (6.1*).** Decide whether `sup_ell Gap(ell) >= 1/2`
   (necessary for (6.1), not sufficient) or `< 1/2` (then (6.1) is
   refuted for this pair); a `(7/8, 1/8)` witness would prove (6.1)
   (audit repair R-SAD-6). A proof of `< 1/2` needs a joint-law
   comparison of order-statistic type; the Hellinger/TV-from-Hellinger
   route is closed by Corollary S4.
2. **The general pair.** Nothing here is uniform over all in-class pairs:
   the computation is for the two-run pair `S_L, g_L` at `w = A^L` (with
   the per-coordinate table at `L = 4..10`). Lemma W and O7 stay **OPEN**.
3. **`(H-cov)` in general** remains open (unchanged from the LLT and multi
   notes).
4. Unchanged residues: Blind pairs at own `B = h`; read-dependent
   thresholds/subsets (outside DF0); cross-length `lcm`; out-of-class
   candidates; `U < L` completeness.

No general lower bound is claimed. O7 stays **OPEN**.

## 7. Finite verifier

`python3 docs/research/verify_506_lemmaw_saddle.py` (exact
integer/`Fraction` arithmetic; square roots bracketed with `isqrt` at 40
decimal digits; no randomness; independent code), `OK (1752 exact checks)`:

- [A] the coefficient ratios `Q/P_0`, `R/P_0` for all `k`, `L = 4..24`;
- [B] the saddle evaluation against the direct rational sum, `L = 4..30`;
- [C] `E[Q2(K)^2] = 722L(L-1)` for `L = 2..200`; the two-sided `S` bounds
  for `L = 4..40`;
- [D] the ratio bound `P_g/Q <= 3/2` and the exact `Q2` endpoint values at
  `L = 20000, 30000, 40000, 10^5`;
- [E] rigorous `H_k^2` brackets at `L = 4..60`: `H_k^2 <= chi^2`,
  `TV^2 <= H_k^2`, `H_k^2/chi^2 >= 1/5`, `L^4 H_k^2 in [1,100]` for
  `L >= 10`; the pushforward bound `h^2 >= H_k^2 - (a+b)` with `h^2 > 0`;
- [F] `n_L` arithmetic, the chain `n_L H_k^2 >= 54 L` at sampled `L`,
  and the chain `n_L h^2 >= 27 L` at `L = 10^5`;
- [G] every coordinate `w in T(g_L)` at `L = 4..10`: `|T(g)| = L+2`,
  `0 < H_k^2 <= chi^2`, `20 H_k^2 >= chi^2`, `L^4 H_k^2 in [1,200]`.

The computations are the finite instances and exact constants listed; the
all-parameter statements are the lemmas and theorems of Sections 2--4.

## 8. Ledger

**Question.** For the two-run pair near `B ~ L`, with the exact `R, Q` of
the LLT note, what is the order of the per-read chi-square/Hellinger rate
`S(L) = sum_k R(k)^2/Q(k)`, and does the Hellinger criterion
`n_L H^2 < 9/16` of LLT-2 settle (6.1) negatively?

**Result.** `S(L) = Theta(L^{-2})` exactly (Theorem S2, from the exact
saddle evaluation S1 and `E[Q2^2] = 722L(L-1)`); the per-read Hellinger and
chi-square are `Theta(L^{-4})` with explicit constants (Theorem S3); hence
`n_L h^2 >= 27 L -> infinity` and the Hellinger certificate of LLT-2 is
closed for this family, single coordinate and vector (Corollary S4). (6.1)
itself is not settled; it is narrowed to (6.1*).

**Epistemic class.** Proved here: S1, S2, Lemma 1, Lemma 2, Lemma 3,
Theorem S3, Corollary S4 (with standard inequalities and the audited (JS),
(JMULTI), (JNEAR) imports). Verified finite: blocks [A]--[G] of the
verifier. Evidence only (float): the `L^2 S(L)` limit and the Gaussian
box heuristics. Open/conjectured: (6.1*) and the truth of (6.1).

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon = 1/20`; the two-run pair `S_L = A^{L+5}C`, `g_L = A^{L+12}CA^{L-2}C`
with `w = A^L`; `n_L` and `B_L` of (JNEAR); `C0 >= 1` for the numerical
`n_L` lower bound (for `0 < C0 < 1` the same chain gives
`n_L h^2 >= 27 C0 L`); the audited imports at their scopes.

**Evidence.** Sections 2--5 proofs; `verify_506_lemmaw_saddle.py` blocks
[A]--[G]; the float values are marked evidence and enter no proof.

**Failed approaches.**
- *Exponential decay of the per-read rate.* The exact evaluation shows the
  saddle is polynomial: `S(L) = Theta(L^{-2})` and `H^2 = Theta(L^{-4})`.
  The earlier exact brackets `H^2 <= (6/5)/L^2` were for the conditional
  far law; for the actual law the exponent is `4`, not exponential.
- *Hellinger/TV certificate for (6.1).* Closed by Corollary S4: at
  `n = n_L` the product Hellinger distance tends to `1`, so no Hellinger
  bound can force `TV <= 3/4`. The pushforward `k -> F` loses at most
  `2 e^{-L/1250}` in Hellinger (Lemma 4), so the closure is for the actual
  per-read law of `F_w`, not only for the mismatch count.
- *Mean-variance tests.* Already excluded by audit R-AUD3 and M3/M4; not
  repeated.
- *Gaussian box comparison.* The exact covariance is only known at finite
  `L`, `(H-cov)` is open, and the Berry-Esseen error is not controlled for
  the heavy-tailed `F_w`; no uniform box bound is obtained.

**Recommended next packet.** (i) The joint-law comparison for `(6.1*)`
at the two-run pair: an exact large-deviation/anti-concentration bound for
the lower-orthant probabilities of `A`, or an explicit box construction.
(ii) `(H-cov)` in general via the middle-block formula. (iii) The Blind
pair at its own `B = h`, where the far-average regime is vacuous.

**Branch and commit.**
`research/506-s50-o7saddle-20261217`, based on `origin/optimal-noisy`;
this note, its verifier and the O7 gap-map entry are committed on it
(signed; see branch history). Not merged into `optimal-noisy` or `main` by
this packet.

## 9. Audit repairs (2026-12-17)

Independent audit: [lemmaw-saddle-506-review.md](lemmaw-saddle-506-review.md)
§0 (verifier
[verify_506_lemmaw_saddle_audit.py](verify_506_lemmaw_saddle_audit.py),
2278 exact checks, no shared code).  The verdicts and the evidence are in
the review; the repairs applied inline are:

- **R-SAD-1** (Theorem S3): the decimal `0.214/L^4` is not implied by
  `K1/179520 = 0.213575...`; a lower bound rounds down, so it now reads
  `0.2135/L^4`.
- **R-SAD-2** (proof of Theorem S3): the displayed `u_L^2 <= 1/(4L^2)`
  and `S(L) <= 8K1/L^2` give only `H_k^2 <= 2K1/L^4`.  The stated
  `K1/(2L^4)` follows from the sharp upper bound
  `u_L^2 S <= K1/(4(L+6)L(L-1)(L+342))` and
  `2(L+6)(L-1)(L+342) >= L^3`.
- **R-SAD-3** (proof of Theorem S3): the literal chain
  `2e^{-80} < K1/(179520L^4)` fails for `L > 2.8*10^8`; since
  `e^{-L/1250} L^4` is decreasing for `L >= 5000`, the inequality at
  `L = 10^5` gives it for every `L >= 10^5`.
- **R-SAD-4** (Lemma 3): the interior minimum `Q2 >= -19L-81` is needed
  for `|Q2| <= 361L(L-1)`; and `(3136/3249)*361*57/2 = 9930.666...`, not
  `9930.55...` (both still `< 9931`).
- **R-SAD-5** (Section 3, float evidence): `L^2 S(L)` at `L = 10^5` is
  `673.0`, not `9826`; exact values `713.642` at `L = 1000` and `692.515`
  at `L = 2000`; the limit is `722(3136/3249)^2 = 672.66...`.
- **R-SAD-6** (Section 0, Section 5, Section 6 item 1): `Gap(ell) >= 3/4`
  does not imply (6.1).  LLT-1(ii) needs a `(7/8, 1/8)` witness;
  `Gap >= 3/4` gives only `Pr_g >= 3/4`, `Pr_S <= 1/4` (explicit
  survival-function counterexample in the audit verifier).
- **R-SAD-7** (Section 5): for product laws `H_n -> 1` forces
  `TV_n -> 1` (`min(x,1) <= sqrt(x)`), so the Gaussian parenthetical was
  false; what is uninformative is the step to the scalar statistic `A`.
- **R-SAD-8** (Section 5): M5 is verified finite, not proved; the bullet
  is relabelled.

No statement of O7's status changed: Lemma W and O7 stay **OPEN** and
E27 keeps its label.

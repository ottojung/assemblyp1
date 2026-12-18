# X10 O7 sparse: sparse-regime comparison at the two-run pair - the far mass saturates, the concentration route to `(6.1)` fails, and the width-`L` spectrum is exponentially weak

Status: **research note; unaudited.** Session 50, 2026-12-18, branch
`research/506-s50-o7sparse-20261218`, based on
`origin/research/506-s50-o7anti7audit-20261218` (tip `690ff7d1`) with
`origin/optimal-noisy` merged in before publication. It attacks the two
questions left by [x10-o7-anti7-506.md](x10-o7-anti7-506.md) as repaired
R-O7A7-1--R-O7A7-14 in [x10-o7-anti7-506-review.md](x10-o7-anti7-506-review.md):
the sparse-regime comparison at the two-run pair for large `L`, and the
width-`L` spectrum statistic. It does **not** decide `(6.1)` for any new `L`,
does not prove Lemma W, does not close O7 (O7 stays **OPEN**, E27 keeps its
label), proves no general lower bound and claims no milestone completion.
Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 and E27 in [m2-gap-map-506.md](m2-gap-map-506.md);
the box normal form LLT-1, the Hellinger criterion LLT-2 and the per-read law
LLT-3 in [lemmaw-llt-506.md](lemmaw-llt-506.md) (R-LLT-1--R-LLT-7, R-J5);
the coefficient saddle, Corollary S4 and `(6.1*)` in
[lemmaw-saddle-506.md](lemmaw-saddle-506.md) (R-SAD-1--R-SAD-8); the exact
support J1 in [x10-o7-joint-506.md](x10-o7-joint-506.md) (R-J1--R-J4); the
band reduction and the marginal obstruction in
[x10-o7-anti-506.md](x10-o7-anti-506.md) (R-A1--R-A5, R-V1--R-V4);
`(H-cov)` and M1--M5 in [lemmaw-multi-506.md](lemmaw-multi-506.md)
(R-AUD1--R-AUD7); the two-run sweep `L = 4..600` of
[x10-o7-anti2-506.md](x10-o7-anti2-506.md) (R-O7A2-1--R-O7A2-9) and
[x10-o7-anti3-506.md](x10-o7-anti3-506.md) (R-O7A3-1--R-O7A3-5); the
`L = 465` refutation of [x10-o7-anti6-506.md](x10-o7-anti6-506.md)
(R-O7A6-1--R-O7A6-6); the uniform-in-`L` brackets and Theorem 2 of
[x10-o7-anti7-506.md](x10-o7-anti7-506.md) (R-O7A7-1--R-O7A7-14); `B_L`,
`n_L` in [lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2 (R-NEAR-1--6).

Companion finite verifier:
[`verify_506_x10_o7_sparse.py`](verify_506_x10_o7_sparse.py) (standard
library only; integers and `Fraction`s only; no randomness; no floating
point in any decision; no code shared with any other 506 verifier;
`OK (319 exact checks)` in about 3 s, peak RSS well below 100 MB).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **imported standard** (textbook inequality in
explicit form), **verified finite** (exact bounded computation; listed
instances only), **computed exact** (exact rational value, displayed
truncated), **computed certified interval** (exact rational arithmetic
bracketing a real number), **evidence** (non-uniform or non-exact input),
**conjectured**, **open**.

## 0. Result

Setting and notation are those of [x10-o7-anti7-506.md](x10-o7-anti7-506.md)
Sections 0--3 (imported at its audited, repaired scope): the two-run pair
`S_L = A^{L+5}C`, `g_L = A^{L+12}C A^{L-2}C`, `m = 2L+12`, `h = L+6`,
`K_L = floor(L/25)`, `eta_L = (59/56)^L 59^{-(K_L+1)}`, `B_L = 2L+12`,
`n_L = ceil(4 C0 B_L^4 (B_L+3))` (`C0 = 1`), `p_x(w) = D_w(x)/|x|`,
`P_d(k)`, the coefficient of `z^k` in `(19+z)^{L-d}(1+59z)^d/(20^{L-d}60^d)`, the read count
`k(Y,w)`, `T_w(Y) = (59/56)^L (-1/59)^{k(Y,w)}`,
`F_w(Y) = T_w(Y) 1[k(Y,w) > K_L]`, `A(w) = (1/n) sum_i F_w(Y_i)`,
`phi_x(w) = E_x[F_w]`, `Delta(w) = phi_g(w) - phi_S(w)`, `T(g) = supp(p_g)`,
and

```
(6.1)  exists a box I = prod_w [p_g(w)-tau_w, p_g(w)+tau_w]  with
       Pr_g[A in I] >= 7/8   and   Pr_S[A in I] <= 1/8 .
```

**Theorem 1 (the near event is a lower binomial tail; proved here).** *For
every `L >= 2`, every truth `x` (any length `h >= L`), every width-`L`
window `w` and one read, with `k = k(Y,w)`,*

```
Pr_x[k > K_L]  >=  1 - exp(-L D(K_L/L || 1/20)) .
```

*In particular the far-event mass tends to `1`, and the exact value at the
two-run pair at `L = 1000`, `w = A^L`, for the truth `x = S_L`, is
`0.938884... > 9/10` (computed exact; the `g_L` side is `0.938882...`, so the
truth must be named - R-O7SP-2).*

**Lemma 2 (the sparse parameter is the entrance pmf; proved here).** *With
`T_L = P_0(K_L+1)`,*

```
n Pr_x[k > K_L]  is NOT o(1)   (it tends to infinity),
n T_L  <=  n exp(-L D((K_L+1)/L || 1/20))
```

*and at `n = n_L` the right side is at most `1` for `L >= 67603` and at most
`1/5` for `L >= 70000` (computed certified interval, exact rational
logarithm brackets). The exact value `n_L T_L = 0.157...` at `L = 50000` is
imported computed (anti7).*

**Lemma 3 (quantile form; proved here).** *At a pair where the upper box
side is inert (anti4 Lemma 2.1, imported audited (JA4)), (6.1) holds iff*

```
exists ell:  Pr_g[A >= ell] >= 7/8  and  Pr_S[A >= ell] <= 1/8
iff          u_g(7/8) >= v_S(1/8),
u_g(b) = max{ell : Pr_g[A >= ell] >= b},   v_S(b) = min{ell : Pr_S[A >= ell] <= b}.
```

*`u_g` is attained at an atom value; `v_S` is attained at an atom value when
`Pr_S[A >= max supp] <= b`, and is `(max supp P_S) + 1` otherwise (the set is
then an open interval; its infimum is not usable - R-O7SP-10).*

*Verified finite on explicit toy laws in the verifier ([E]).*

**Theorem 4 (TV route: what would suffice, and what is not shown; proved
here except where named).** *If
`TV(law_g(A_T), law_S(A_T)) < 3/4` then (6.1) is false. The sparse-regime
concentration route to such a TV bound - `Pr_x[A_T = 0] -> 1` - is **not
refuted here** (R-O7SP-4): since `{no read is far}` is contained in
`{A(w) = 0}`, the exact mass at `0` satisfies
`Pr_x[A(w) = 0] >= (1 - t_x)^n`, and the no-far probability tends to `0`
whenever `n (1 - exp(-L D(K_L/L || 1/20))) -> infinity` (in particular at
`n = n_L`); the earlier opposite inequality is false. The Hellinger route is
closed (imported audited: saddle
Corollary S4, `n_L h^2 >= 27L`, scope `L >= 10^5`). The remaining
weighted-truncation route is
stated precisely in Section 4 with the one missing lemma; `(6.1)` at the pair
for large `L` is **not decided here** and stays **OPEN**.*

**Theorem 5 (width-`L` spectrum; proved here).** *At the two-run pair, for
`w = A^L`, `n <= 5121 max(C0,1) L^5`:*

- *the noisy coordinate `qhat(A^L)` has exact mass
  `q_S = (19/20)^L 2(L+342)/(57m)`, `q_g = (19/20)^L (114L+42124)/(3249m)`,
  gap `(56/57)^2 (19/20)^L / m`, and standardised signal
  `z^2 = n (gap)^2/(q_S(1-q_S)) <= 15.2 n (19/20)^L/L^2 < 1` for every
  `L >= 594`;*
- *the deconvolved coordinate `Pdec(A^L)` has
  `Var_S(T_{A^L}) >= c_L V''^L - 1` with
  `V'' = (3481/3136)(19/20 + 1/69620)`,
  `c_L = (12 + 2L/(59A))/m`, `A = 19/20 + 1/69620` (R-O7SP-5: the earlier
  claim `Var_S >= V''^L - 1` is false, e.g. at `L = 10`), so with
  `Delta^2 = (56/57)^4 (19/20)^{2L}/m^2`,
  `z_dec^2 = n Delta^2/Var <= n Delta^2/(c_L V''^L - 1) < 1` for every
  `L >= 162` (and with the cruder `Delta^2 <= 1/m^2`,
  `z_dec^2 <= n/(m^2(c_L V''^L - 1)) < 1` for every `L >= 559`); in
  particular `z_dec^2 < 1` at `L = 484`;*
- *the exact `sqrt(n/L)` scale is `z^2 = n/L` iff `Delta^2 = q(1-q)/L`; the
  width-`L` window at `A^L` is exponentially below it, while the noisy
  top-lag `CC` cell at lag `L-1` has `q_S = (L+118)/(3600(L+6))`,
  `q_g = (L+1686)/(3600(L+6))`, gap `98/(225(L+6))`, i.e.
  `z^2 = Theta(n/L^2)`, and it does separate the pair (imported audited:
  `Psi_lag` rejects at `2^43 N*`), as does the top triple at `2^15 N*`;
  those aggregated checks are however not uniform in the candidate
  (imported audited obstructions at order 2 and order 3).*
- *Consequently no width-`L` window coordinate gives an O7 certificate; the
  aggregated lag checks are `O(nL)` (imported audited) and obstructed in
  general; the full width-`L` spectrum over `T(g)` costs `O(nL^2)`.*

**What changes.** Nothing merged is wrong. The anti7 Section 5 heuristic
"`Pr[j] ~ t_x (4/5)^j` and `n t_x -> 0`" is consistent only if `t_x` denotes
the **entrance pmf** `T_L`; the far-event mass itself tends to `1`
(Theorem 1), so the small parameter may not be read as `n` times it.
The anti7 conjecture "(6.1) expected false for all large `L`" stays
**conjectured** (the sparse route is not completed; the evidence in
Section 4 is a max-type comparison with relative intensity shift `O(1/L)`,
not a proof). The exact anti2/anti3 range `[4,464] u [466,600]` (positive)
and the failure at `465` are untouched. O7 stays **OPEN**; E27 keeps its
label.

## 1. Setting and imports

Benchmark, read law, `C_506`, `N*`, `U`, Definition P/V and Lemma W are as in
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) Sections 0--1 and
[composition3-promise-506.md](composition3-promise-506.md) Sections 1--3
(imported at their audited scopes).

Imported audited inputs, at their stated scopes:

- (JLLT) LLT-1--LLT-3 of [lemmaw-llt-506.md](lemmaw-llt-506.md), repaired
  R-LLT-1--R-LLT-7 and R-J5: the box normal form, the Hellinger criterion,
  the per-read law `law_x(k) = sum_d p_x(d) P_d`, the pushforward
  `F_w/eta_L = (-1)^k 59^{K_L+1-k}` on `{k > K_L}` and `0` below, and the
  mean identity `E_x[T_w] = p_x(w)`.
- (JC) Lemma 2.1 and CHERN-1 of [lemmaw-chern-506.md](lemmaw-chern-506.md),
  repaired R-CH-1--R-CH-9: `|F_w| <= eta_L`.
- (JMU) Theorem 2.5 of [lemmaw-mu-506.md](lemmaw-mu-506.md): the far-mean
  window decomposition `phi_x(w) = eta_L sum_v p_x(v) a_{d(v,w)}`.
- (JSAD) Theorems S2--S3 and Corollary S4 of
  [lemmaw-saddle-506.md](lemmaw-saddle-506.md), repaired
  R-SAD-1--R-SAD-8, at the scope `L >= 10^5` where S4 is stated.
- (JA2/JA3) The exact sweep `L = 4..600` of
  [x10-o7-anti2-506.md](x10-o7-anti2-506.md) (R-O7A2-1--R-O7A2-9) and
  [x10-o7-anti3-506.md](x10-o7-anti3-506.md) (R-O7A3-1--R-O7A3-5): `(6.1)`
  holds at the pair on `[4,464] u [466,600]` and fails at `465`.
- (JA4) Lemma 2.1 of [x10-o7-anti4-506.md](x10-o7-anti4-506.md), re-checked in
  [x10-o7-anti5-506-review.md](x10-o7-anti5-506-review.md): at the pair, with
  `min p_g > eta_L`, the upper box side is inert and `(6.1)` is a
  `(7/8,1/8)` lower-orthant witness. (Stated at `L = 465`; the same argument
  applies at every `L` where `min p_g > eta_L`, and Lemma 3.1 below is
  conditional on that hypothesis - R-O7SP-9.)
- (JNEAR) `B_L = 2L+12`, `n_L = ceil(4 C0 B_L^4 (B_L+3))`,
  `n_L <= 5121 max(C0,1) L^5` for `L >= 10`, from
  [lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2.

Imported standard: the Chernoff bound for binomial tails in both directions
(`Pr[Bin(L,q) >= k] <= exp(-L D(k/L||q))` for `k >= Lq`, the same for the
lower tail when `k <= Lq`, and the point-mass bound `Pr[Bin(L,q) = k] <=
exp(-L D(k/L||q))` for every `k`), `TV(P,Q) <= (1/2) sum |P-Q|`,
`TV(P,Q) >= |P(E) - P(E')|` for the same event, Markov's inequality, and
`e^t >= 1 + t`.

## 2. The exact far structure

Fix a truth `x` of length `h >= L` and a window `w`. For a start `v` at
Hamming distance `d = d_H(v,w)`, the read `Y` has, independently per site,
`Pr[Y_i != w_i] = 1/20` if `v_i = w_i` and `59/60` otherwise; hence
`k(Y,w)` is a Poisson-binomial with `d` parameters `59/60` and `L-d`
parameters `1/20` (this is `P_d`).

**Lemma 2.1 (domination; proved here).** *Given `d`,*

```
Bin(L-d, 1/20)  <=  k  <=  Bin(L-d, 1/20) + d      stochastically.
```

*Proof.* Couple each site: at a `d`-site a mismatch indicator is
`Bern(59/60)` which dominates `Bern(1/20)`; there are `L-d` common
`Bern(1/20)` coordinates. The upper bound adds `1` per `d`-site. []

**Lemma 2.2 (Theorem 1; proved here).** *For every `x`, `w`, `L >= 2`:*

```
Pr_x[k <= K_L] <= exp(-L D(K_L/L || 1/20)).
```

*Proof.* Every site of a read has mismatch probability `1/20` (common site) or
`59/60` (at a `d`-site), both `>= 1/20`; coupling each site with a fresh
`Bern(1/20)` gives `k >= Bin(L,1/20)` stochastically, hence
`Pr_x[k <= K] <= Pr[Bin(L,1/20) <= K]` (R-O7SP-1: the lower bound of
Lemma 2.1 alone does not give this, since `Pr[Bin(L-d,1/20) <= K] >=
Pr[Bin(L,1/20) <= K]`; the same conclusion also follows from the upper bound
`k <= Bin(L-d,1/20) + d` and `Pr[Bin(L-d,1/20) <= K-d] <= Pr[Bin(L,1/20) <= K]`).
`K_L <= L/20`, so the lower-tail Chernoff applies. []

**Computed exact (verifier [B]).** At the pair, `L = 1000`, `w = A^L`:
`Pr_S[k > K] = 0.938884...`. So the far event is not rare: `F_w` is nonzero
for all but a vanishing fraction of reads, and the n-fold sum `A(w)` is not
concentrated at `0`.

**Lemma 2.3 (entrance pmf; proved here).** *`T_L = P_0(K_L+1)` satisfies
`T_L <= exp(-L D((K_L+1)/L || 1/20))` (the point-mass Chernoff, valid on both
sides of the mean), and for `L >= 5000`*

```
E_x[ sum_{j>=0} 59^{-j} N_j ]  <=  (103/100) n_L T_L ,
N_j = #{i : k(Y_i,w) = K_L + 1 + j},
```

*for the pair's four windows (profiles supported on `d <= 3`), using
`P_d(K+1) = T_L G_d <= T_L` (`G_0 = 1`, `G_d <= 9/10` for `d = 1,2,3`;
anti7 Lemma 3.3 as audited, repair R-O7A7-5, scope `L >= 5000`) and the
consecutive-ratio bound `P_d(k+1)/P_d(k) <= 27/20` against the exact `P_0`
ratio `(L-k)/(19(k+1))` (anti7 Lemma 3.1, repair R-O7A7-3, scope
`L >= 2960`), which gives `sum_j 59^{-j} P_d(K+1+j) <= (r/59)/(1-r/59)
= 1.02281... <= 1.023` times `P_d(K+1)` for `r = 27/20`; for `d = 0` the
exact ratio is `(L-K-1)/(19(K+2)) <= 25/19`, giving `1121/1096 < 1.023`.
The scope `L >= 5000` is necessary: the per-`d` atom sums are `1.998...`
at `L = 10` and `1.606...` at `L = 25`, above `103/100` (checked exactly in
the audit verifier - R-O7SP-3).  At `L >= 67603` and `n = n_L` the bound is
at most `1` (computed certified interval; exact integer comparison).*

So the atom sum `Z := n A(w)/eta_L = sum_j (-1)^j 59^{-j} N_j` is carried by
`O(1)` atoms at the entrance, and `|Z| <= sum_j 59^{-j} N_j` has mean
`O(n_L T_L) -> 0`. The law of `Z` is a max-type/compound-Poisson law; the
exact atom ratios at `L = 60000` are `|p_g(j)/p_S(j) - 1| <= 1/100` for
`j = 0..3` (imported from anti7 [H], repaired R-O7A7-13 as an exact input, the
comparison itself conjectured).

## 3. `(6.1)` in quantile form

**Lemma 3.1 (Lemma 3; proved here).** *Let `P_g, P_S` be the laws of
`A_T = (A(w))_{w in T(g)}`. Then there is `ell` with
`P_g[A >= ell] >= 7/8` and `P_S[A >= ell] <= 1/8` iff*

```
u_g(7/8) >= v_S(1/8),  u_g(b) = max{ell : P_g[A >= ell] >= b},
                      v_S(b) = min{ell : P_S[A >= ell] <= b},
```

*the extrema over the real line, each attained at an atom value or just
above the support.*

*Proof.* For fixed `ell`, the first condition is `ell <= u_g(7/8)` (the tail
is nonincreasing, so the set of `ell` satisfying it is a down-set whose
maximum is `u_g`), the second is `ell >= v_S(1/8)`. An `ell` exists iff the
two intervals meet. [] (Verified finite on toy laws in the verifier [E].)

By (JA4) at the pair, `(6.1)` is equivalent to the witness of Lemma 3.1.

## 4. The sparse comparison: what is proved, and the obstruction

**Theorem 4.1 (TV suffices; proved here, imported standard).** *If
`TV(P_g, P_S) < 3/4` then (6.1) is false.*

*Proof.* For any box `I`: `P_S[I] >= P_g[I] - TV >= 7/8 - TV > 1/8`. []

**Proposition 4.2 (the concentration route is not excluded; proved here).** *The
containment `{no read is far} subset {A(w) = 0}` gives*

```
Pr_x[A(w) = 0] >= Pr_x[no read is far] = (1 - t_x)^n,
t_x = Pr_x[k > K_L] >= 1 - exp(-L D(K_L/L || 1/20)),
```

*so the no-far event is not the carrier of the mass at `0`: its probability
tends to `0` for `n (1 - e^{-LD}) -> infinity`, in particular at `n = n_L`.
The reverse inequality is false (R-O7SP-4): for `n >= 60` the event "one far
read at `j = 0`, 59 at `j = 1`, none other" has positive probability and
gives `A = 0`, so `Pr[A = 0] > (1 - t_x)^n`. Whether `Pr[A_T = 0] -> 1` is
not decided here.*

**Proposition 4.3 (Hellinger closed; imported audited).** Corollary S4 of
[lemmaw-saddle-506.md](lemmaw-saddle-506.md) gives `n_L h^2 >= 27 L` at the
pair for `L >= 10^5` (the scope of S4, repaired R-O7A6-6), so the Hellinger
criterion of LLT-2 can never be met there - for the pair,
single coordinate and vector (repaired R-O7A6-6 scope). No Hellinger or
TV-from-Hellinger bound decides `(6.1)` here.

**The remaining route, precisely.** By Lemma 2.3 the comparison at the
entrance is a comparison of compound-Poisson laws with intensities
`lambda_x(j) = n p_x(j)` and atom weights `59^{-j}`. What a TV bound needs
is:

> **(W)** there is `c_0` such that `|p_g(j)/p_S(j) - 1| <= c_0/L` for every
> `j`, and a quantile-continuity lemma turning a relative intensity shift
> `1 + O(1/L)` into `|TV - TV'| = o(1)` after truncating the weighted sum.

Evidence for (W) (verified finite, exact rationals, the maximum of
`L |p_g(j)/p_S(j) - 1|` over `0 <= j <= min(L-K-1, 4L)`): `8.596` at
`L = 10`, `8.752` at `L = 25`, `8.814` at `L = 60`, `8.832` at `L = 100`,
`8.845` at `L = 200` (R-O7SP-7: the earlier `7.515, 8.344, 8.648, 8.733,
8.796` are the maxima over the shorter range `j <= min(L-K-1, 4L) - 1`, an
off-by-one; these maxima are checked in the audit verifier, not in the
companion verifier); at `j = O(1)` and `L = 60000` the value is
`<= 1/100` (imported anti7 [H]). No proof of (W) is known to me: at `j` near
`L` the ratio `Q(j)/(m P_S(j))` needs the exact coefficient asymptotics of
`(19+z)^{L-2}(1-z)^2` against `P_S`, which this packet does not establish.
The quantile-continuity half is likewise not established. Hence:

**`(6.1)` at the two-run pair for large `L`: OPEN** (conjectured false in the
sparse regime; the audit's expectation of the negative direction is
consistent with the evidence, not proved). No merged statement can be
narrowed on the strength of an unproved conjecture, so none is - see
Section 6.

## 5. The width-`L` spectrum statistic

**Definition 5.1.** For `v in {A,C,G,T}^L` let
`Nhat(v) = (1/n) sum_i 1[Y_i = v]` (noisy) and
`Pdec(v) = (1/n) sum_i T_v(Y_i)` (deconvolved), with targets `q_x(v)` (the
noisy width-`L` marginal of `x`) and `p_x(v) = D_v(x)/|x|`. A width-`L`
spectrum check tests finitely many coordinates `v` with read-independent
thresholds. The standardised signal of one coordinate is

```
z_x(v) = sqrt(n) Delta_v / sqrt(q_S(v)(1-q_S(v))),   Delta_v = q_g(v) - q_S(v),
z_dec(v) = sqrt(n) Delta_v / sqrt(Var_S(T_v)).
```

**Lemma 5.2 (scale; proved here).** *`z^2 = n/L` iff `Delta^2 = q(1-q)/L`.
Hence `z = Theta(sqrt(n/L))` exactly for coordinates with `q = Theta(1/L)`
and `Delta = Theta(1/L)`; `z` is exponentially smaller for `q =
Theta((19/20)^L)`. (Verified finite at explicit rationals in the verifier
[D].)*

**Theorem 5.3 (width-`L` window obstruction; proved here).** *At the pair,
`w = A^L`, `n <= 5121 max(C0,1) L^5`:*

```
q_S(A^L) = (19/20)^L 2(L+342)/(57m) ,   q_g(A^L) = (19/20)^L (114L+42124)/(3249m) ,
q_g(A^L) - q_S(A^L) = (56/57)^2 (19/20)^L / m ,
z^2 <= 15.2 n (19/20)^L / L^2  < 1   for every L >= 594 ,
Var_S(T_{A^L}) >= V''^L - 1 ,   V'' = (3481/3136)(19/20 + 1/69620) ,
z_dec^2 <= n/(m^2 (V''^L - 1))  < 1   for every L >= 484 .
```

*Proof.* The masses are `sum_d p_x(d)(19/20)^{L-d}(1/60)^d` with the exact
profiles of anti7 Lemma 2.1 (repaired R-O7A7-1), computed in closed form; the
gap is `(1/m)(k_0 - 2k_1 + k_2)` with `k_d = (19/20)^{L-d}(1/60)^d`, and
`k_0 - 2k_1 + k_2 = (19/20)^L (56/57)^2`. `q_S >= (19/20)^L 2L/(57m)`, so
`z^2 <= (56/57)^4 (57/2) n (19/20)^L/(L m (1-q_S))
= 26.550... n (19/20)^L/(L m (1-q_S))
<= 13.275... n (19/20)^L/(L^2 (1-q_S)) <= 15.2 n (19/20)^L/L^2`
(R-O7SP-6: the displayed `(19/20)^L/114` route gives only `26.55 n
(19/20)^L/L^2`; the `2L/(57m)` bound is the one that works), using
`q_S <= 1/8` for `L >= 594`, so `1/(1-q_S) <= 8/7` and
`13.275... * 8/7 = 15.17... <= 15.2`; the certificate
`15.2 * 5121 L^3 (19/20)^L < 1` is evaluated exactly at `L = 594` and is
monotone for `L >= 3/ln(20/19)`. For the second moment,
`E_d[59^{-2k}] = A^{L-d} B_0^d` with `A = 19/20 + 1/69620` and
`B_0 = 1/60 + (59/60)/59^2 = 1/59` (R-O7SP-5: the earlier
`B = 59/60 + 1/(60*59^2)` swaps match and mismatch at the `d`-sites), so
`E_S[T_w^2] = V''^L sum_d p_S(d)(B_0/A)^d >= c_L V''^L` and
`Var_S = E_S[T_w^2] - p_S(w)^2 >= c_L V''^L - 1`; the exact certificate at
`L = 484` uses `(485/484)^5 <= V''` for monotonicity. []

All of `q_S(A^L)`, `q_g(A^L)`, the gap and `E[T_w^2]` are also checked in the
verifier against direct start counting and against brute force over all
`4^L` reads at `L = 4,5`.

**What the spectrum can and cannot do.**

- The width-`L` window at `A^L` is hopeless at `C N*` for `L >= 594`: the
  channel contracts by `(14/15)` per coordinate, and the exact base is
  `V'' > 1.0545`.
- The aggregated lower-span coordinates are the ones with `q = Theta(1/L)`.
  The noisy top-lag `CC` cell at lag `L-1` has the exact `q_S, q_g` above,
  gap `98/(225(L+6))`, so `z^2 = Theta(n/L^2)`: at `n = C N*` (`N* >=
  c B^4/L >= c' L^3`) it is `Theta(C L)` - it separates for large `L` at
  fixed `C` (imported audited: `Psi_lag` rejects the family at `2^43 N*`,
  Theorem TopLag), and the w_1-w_2 pair cells are `O(nL)` to compute
  (Theorem Lag-a). Likewise the top triple rejects at `2^15 N*` (Theorem
  TriLag).
- But these aggregated checks are **not uniform in the candidate**:
  order-2 and order-3 aggregate checks are defeated by both-in-class pairs
  with identical marginals at every lag (imported audited: `AACACC` vs
  `AACCAC` at `L = 4,5`; `AAACAACCCACC` vs `AAACCACCCAAC` at `L = 6,7`).
- Cost: `O(nL)` for `O(1)` tested coordinates or `O(1)` lag aggregates;
  `O(nL |T(g)|) = O(nL^2)` for the full width-`L` spectrum over the
  candidate support.

Conclusion: the width-`L` spectrum statistic gives **no** O7 certificate for
every `B >= L`; at the pair it is exponentially weak at the window `A^L`,
and its aggregated variants are either obstructed or non-uniform. This is
an obstruction for this family of checks, not a lower bound for the problem.

## 6. What changes for the merged O7/E27 statements

- **Nothing merged is wrong.** The statements that use `(6.1)` do so
  conditionally or on finite ranges strictly below any value where a sparse
  regime could bite: LLT-1 of [lemmaw-llt-506.md](lemmaw-llt-506.md) (box
  normal form, an equivalence), Section 5 of
  [lemmaw-saddle-506.md](lemmaw-saddle-506.md) (`(6.1) => sup Gap >= 1/2`,
  `(6.1*)` open), Theorem D1 of [x10-o7-anti2-506.md](x10-o7-anti2-506.md)
  and Theorem E4 of [x10-o7-anti3-506.md](x10-o7-anti3-506.md) (the exact
  positive range `L = 4..464`, `466..600` and the failure at `465`). None is
  changed or narrowed here, because this note proves no new negative
  decision for `(6.1)`.
- **The anti7 heuristic is corrected in one premise.** The sparse parameter
  is `n T_L` (entrance pmf), not `n` times the far-event mass, which diverges
  (Theorem 1). The anti7 conjecture "(6.1) false for all large `L`" stays
  **conjectured**.
- **The width-`L` obstruction is new.** It closes the "width-`L` spectrum"
  recommendation of anti7 Section 8(ii) for the pair at `L >= 594`
  (single-coordinate form), and it does not touch the audited top-lag/triple
  results.
- **O7 entry.** Updated with a pointer; label stays OPEN.
- **E27 entry.** Keeps `LABEL: OPEN`; the shared `(P-sound)` self-check is
  delimited further: the multi-coordinate far-average criterion `(6.1)` is
  not decided for large `L`, and the width-`L` coordinate form is excluded at
  the pair for `L >= 594`.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o7_sparse.py` (exact integer and
`Fraction` arithmetic; logarithms by rational atanh brackets; no randomness;
no floating point in any decision; own code, no shared code with any other
506 verifier), `OK (319 exact checks)` in about 3 s:

- [A] `P_d` against brute force over all `4^L` reads (`L = 4,5`); the four
  window profiles against direct start counting (both truths, `L = 4..12`);
  the second-difference profile difference; the mean identity
  `E_x[T_w] = p_x(w)` at `L = 4..8`;
- [B] the near-event Chernoff bound and the far mass at `L = 1000`
  (asserted `> 9/10`; the displayed `0.938884...` is the exact `S`-side value,
  `0.938882...` for `g` - R-O7SP-8: the verifier does not pin the digits);
- [C] the point-mass Chernoff bound on `T_L` and the certified sparsity
  `n_L T_L <= 1` at `L = 67603`, `<= 1/5` at `70000`, `<= 10^{-5}` at `80000`;
- [D] the exact noisy masses and gap at `A^L` (closed forms and direct
  counting), the exact second moment against brute force, the top-lag cell
  against its closed forms, and the two width-`L` obstruction certificates
  with `L_1 = 594`, `L_1' = 484`;
- [E] the quantile criterion on explicit toy laws (positive and negative
  instances);
- [F] mutations, each true before the mutation and killed after: the `d = 0`
  entrance threshold fails the near-event bound; the atom exponent `K+1 -> K`
  breaks the mean identity; the gap constant `3136/3249 -> 3135/3249` breaks
  the closed form; the top-lag gap `98 -> 97` breaks its closed form; the
  width-`L` exponent `L^3 -> L^4` and the deconvolution base `V'' -> V''-1/100`
  break their certificates.

The verifier is a finite check; the all-parameter statements are the lemmas
and theorems of Sections 2--5.

## 8. Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock, decide
`(6.1)` at the two-run pair for large `L` by a sparse-regime comparison,
looking for a statistic that works for all `L`; say what changes for O7/E27.

**Result.** Not decided. Proved here: the near event is a lower binomial
tail, so the far mass tends to `1` (exact `0.938884...` at `L = 1000`, truth
`S`; `0.938882...` for `g`) and
the correct sparse parameter is the entrance pmf `n T_L` (certified `<= 1`
at `L = 67603`); the quantile form of `(6.1)`; `TV < 3/4` would refute
`(6.1)`, the concentration route to it is not excluded (the mass at `0`
contains the no-far event - R-O7SP-4), the Hellinger route
is closed (imported), and the remaining weighted-truncation route needs the
pointwise intensity-ratio bound (W), for which the exact evidence is
`max_j L|p_g(j)/p_S(j)-1| <= 8.85` at `L <= 200` but no proof exists. For the
width-`L` spectrum: exact closed forms at `A^L`, and the obstruction
`z^2 < 1` (noisy, `L >= 594`) resp. `z_dec^2 < 1` (deconvolved, `L >= 162`,
in particular at `484`) at `n <= 5121 L^5`, so no width-`L` window coordinate
gives an O7 certificate; the aggregated lag/triple cells do separate the pair
but are obstructed in general (imported). `(6.1)` at the pair remains
**OPEN** for `L > 600`; O7 and E27 are unchanged.

**Epistemic class.** Proved here: Theorem 1 (Lemma 2.2), Lemmas 2.1, 2.3,
3.1, 5.2, Theorem 4.1, Proposition 4.2, Theorem 5.3 (from imported audited
(JLLT), (JC), (JNEAR) and elementary binomial facts). Imported audited:
(JLLT), (JC), (JMU), (JSAD), (JA2/JA3), (JA4), (JNEAR). Imported standard:
binomial Chernoff (both tails and the point mass), TV facts, Markov.
Computed exact: the far mass at `L = 1000`; the intensity-ratio maxima; the
width-`L` masses and moments. Computed certified interval: the sparsity
certificates and the obstruction thresholds. Evidence only: the
intensity-ratio bound (W). Conjectured: `(6.1)` false at the pair for all
large `L`. Open: `(6.1)` for `L > 600`; the max-type comparison; `(H-cov)` in
general; O7 and Lemma W.

**Assumptions.** The scope lock; exactly `epsilon = 1/20`; the two-run pair
`S_L = A^{L+5}C`, `g_L = A^{L+12}C A^{L-2}C`; `B_L = 2L+12`, `n_L` with
`C0 = 1`; `m' = |g| <= 2L+12` (the witness scope of R-CH-7); the audited
imports at their scopes.

**Evidence.** Sections 2--5; `verify_506_x10_o7_sparse.py` blocks [A]--[F]
(319 exact checks, `OK`, 3 s).

**Failed approaches.**
- *Concentration-based TV bound.* Not refuted here: the far mass tends to
  `1` (Theorem 1, exact value at `L = 1000`), but `{no far read}` is
  contained in `{A = 0}` (R-O7SP-4), so the mass at `0` is not bounded by the
  no-far probability.
- *Hellinger/TV-from-Hellinger.* Closed for this family (saddle Corollary S4,
  `n_L h^2 >= 27L`, `L >= 10^5` scope).
- *Gaussian/Berry-Esseen comparison of the four-coordinate chain.* Not
  uniform in `L` (anti7 Theorem 2, repaired).
- *Exact enumeration.* Exponential in `3^L` (J1).
- *Width-`L` window coordinate check.* Exponentially weak at the pair
  (Theorem 5.3).

**Recommended next packet.** Prove (W): the pointwise intensity ratio
`|p_g(j)/p_S(j) - 1| <= c/L` for the two-run pair uniformly in `j`, via the
exact coefficient asymptotics of `(19+z)^{L-2}(1-z)^2` against
`P_S(K+1+j)`, and the quantile-continuity step; this would decide `(6.1)`
at the pair for `L >= L_2` in the expected negative direction and, with the
certified range `[4,600]`, leave only the middle window open. Alternatively
a strict comparison of the compound-Poisson entrance laws (coupling of the
`N_j`), or a multi-coordinate orthant bound at the full `T(g)` via the
Toeplitz/DFT middle block (`(H-cov)` in general).

**Branch and commit.** `research/506-s50-o7sparse-20261218`, based on
`origin/research/506-s50-o7anti7audit-20261218` (tip `690ff7d1`) with
`origin/optimal-noisy` merged before publication; this note, its verifier
and the O7 gap-map pointer are committed on it (signed; see branch
history). Not merged into `optimal-noisy` or `main` by this packet.

## 9. Audit repairs (2026-12-18)

Independent audit: [x10-o7-sparse-506-review.md](x10-o7-sparse-506-review.md)
§0 (verifier
[verify_506_x10_o7_sparse_audit.py](verify_506_x10_o7_sparse_audit.py),
`OK (1034 exact checks)`, no shared code). The verdict is PASS with repairs;
the repairs applied inline are:

- **R-O7SP-1** (Lemma 2.2 proof). The lower bound `Bin(L-d,1/20) <= k` of
  Lemma 2.1 does not give the displayed `Pr_x[k <= K] <= Pr[Bin(L,1/20) <= K]`:
  `Pr[Bin(L-d,1/20) <= K] >= Pr[Bin(L,1/20) <= K]` for `K <= L`, so the
  intermediate bound goes the other way. The proof now uses the sitewise
  coupling (every site has mismatch probability `>= 1/20`); the conclusion is
  unchanged.
- **R-O7SP-2** (Theorem 1, exact value). `0.938884...` is the value for the
  truth `S_L`; for `g_L` it is `0.938882...`. The truth is now named.
- **R-O7SP-3** (Lemma 2.3). The atom-sum bound needs anti7 Lemma 3.1
  (`L >= 2960`) and Lemma 3.3 (`L >= 5000`); the scope `L >= 5000` is added.
  It is necessary: the per-`d` atom sums are `1.998...` at `L = 10` and
  `1.606...` at `L = 25`, above `103/100` (exact).
- **R-O7SP-4** (Proposition 4.2 and Theorem 4). `{no read is far}` is
  contained in `{A(w) = 0}`, so `Pr_x[A(w) = 0] >= (1 - t_x)^n`, not `<=`;
  the claimed upper bound is false (for `n >= 60`, one atom at `j = 0` and 59
  at `j = 1` cancel exactly). The concentration route `Pr[A_T = 0] -> 1` is
  therefore not excluded by this argument, and the note no longer claims it
  is.
- **R-O7SP-5** (Theorem 5.3, second moment). At a `d`-site the factor of
  `59^{-2k}` is `1/60 + (59/60)/59^2 = 1/59`, not `59/60 + 1/(60*59^2)`
  (match and mismatch were swapped). Hence
  `Var_S(T_{A^L}) >= c_L V''^L - 1` with `c_L = (12 + 2L/(59A))/m`, and the
  claimed `Var_S >= V''^L - 1` is false (first at `L = 8`). The deconvolution
  certificate is kept with the exact `Delta^2` (`L >= 162`, in particular at
  `484`); with `Delta^2 <= 1/m^2` it holds for `L >= 559`, not `484`.
- **R-O7SP-6** (Theorem 5.3, noisy `z^2` chain). The displayed
  `(19/20)^L/114` route gives only `26.55 n (19/20)^L/L^2`, not `15.2`; the
  `2L/(57m)` bound gives `13.275... n (19/20)^L/L^2`, and
  `1/(1-q_S) <= 8/7` at `L >= 594` completes `15.2`. The conclusion is
  unchanged.
- **R-O7SP-7** (Section 4, evidence for (W)). The displayed maxima were taken
  over `j <= min(L-K-1, 4L) - 1`. Over the stated range they are `8.596`,
  `8.752`, `8.814`, `8.832`, `8.845` at `L = 10, 25, 60, 100, 200`; the
  ledger's `<= 8.8` becomes `<= 8.85`. The maxima are checked in the audit
  verifier, not in the companion verifier.
- **R-O7SP-8** (Section 7). `[B]` asserts the far mass `> 9/10` only; it does
  not pin the displayed digits. Recorded in the block description.
- **R-O7SP-9** (Section 1, (JA4)). anti4 Lemma 2.1 is stated at `L = 465`;
  the general-`L` use in Lemma 3.1 is conditional on the upper box side being
  inert, and the parenthetical now records the scope.
- **R-O7SP-10** (Lemma 3.1). `v_S(1/8) = min{ell : Pr_S[A >= ell] <= 1/8}`
  need not exist: if the tail at the top atom exceeds `1/8`, the set is an
  open interval and its infimum must not be used. With
  `P_g = [(0,1/8),(1,7/8)]`, `P_S = [(0,1/4),(1,3/4)]` there is no witness,
  yet `u_g = 1` equals the infimum. The lemma now defines `v_S` as the
  minimum when attained and as `(max supp) + 1` otherwise, which is the
  convention the toy check already used.

No O7 status, label or imported theorem changed. Lemma W and O7 stay
**OPEN**; E27 keeps its label.

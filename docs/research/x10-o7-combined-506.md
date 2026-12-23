# X10 O7 combined: the exact read-law ratio for the `B = L` reversal pair, and non-separation with `o(L)` reads

Status: **research note, new partial result (an exact structural reduction for
the `B = L` reversal pair, an exact mean constant, and a proved `O(1/L)` upper
bound on its KL divergence which answers the open question of the o7interior
Remark 6.1 - `O(1)` reads do not separate it); not yet independently audited.
O7 stays OPEN and E27 keeps its label; no milestone completion is claimed.**
Session 51, 2026-12-23, branch `research/506-s50-o7combined-20261223`, based on
`origin/optimal-noisy` (`55a93efb`). It takes branch (b) of the next packet
recommended by the merged o7-interior audit (R-O7IN-1--R-O7IN-5): "the exact
KL divergence of the `B = L` reversal pair as `L -> infinity` (whether `O(1)`
reads separate)". The results are: (1) at `h = L` the exact read-law ratio is
`q_x(y)/q_g(y) = T(y)/T(rev y)`, where `T` is a weighted sum of adjacent pairs
with weights `57^{-[u=A]-[v=A]+[u=C]+[v=G]}` and the `A`-count cancels exactly
(Lemma 2.2); (2) `E_x[T - T^rev] = 36264704/12825`, independent of `L`
(Lemma 3.1); (3) `KL(q_x||q_g) <= 3249^2 E_g[(T-T^rev)^2]/L^2` and
`E_g[(T-T^rev)^2] <= 10^9 L`, hence `KL <= 1.06 x 10^16 / L` and
`o(L)` reads do not separate the pair - in particular `O(1)` reads do not
(Theorem 4.2, Corollary 4.4); (4) the exact KL is pinned for `L = 3..9`
(rigorous rational enclosures, strictly decreasing from `KL(3) = 6.130995...` to
`KL(9) = 5.951200...`)
and `Var_g(T-T^rev) = 2 a L + c_0` exactly on `L = 4..9`; (5) the reduction is
`B = L`-specific: at the antipodal family and at the ZC pair the ratio is not a
function of the adjacent-pair multiset (explicit witness). Exactly
`epsilon = 1/20` symmetric substitution; no Lean; no manuscript change.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
No other noise rate is considered.

Open-leaf context: O7 and E27 in [m2-gap-map-506.md](m2-gap-map-506.md);
Definition P/V in [composition3-promise-506.md](composition3-promise-506.md)
§3.2 and the shared verifier interface in
[shared-verify-composition-506.md](shared-verify-composition-506.md).

Sources read (repaired/audited forms, on `origin/optimal-noisy`): the scope
lock above; the O7/E27 entry; [x10-o7-interior-506.md](x10-o7-interior-506.md)
and [x10-o7-interior-506-review.md](x10-o7-interior-506-review.md)
(R-O7IN-1--R-O7IN-5: the soundness Chernoff exponent has no `(L-1)` factor,
the `2^-95` pin is at `h = 38722` only, Theorem 1 proof prose, the `B = L` pin,
Theorem 3 wording); [x10-o7-orient-506.md](x10-o7-orient-506.md) and
[x10-o7-orient-506-review.md](x10-o7-orient-506-review.md)
(R-O7OR-1--R-O7OR-6: the reversal boundary, the antipodal endpoint
obstruction, antisymmetric mean-blindness at ZC); [x10-o7-agg-506.md](x10-o7-agg-506.md)
and [x10-o7-agg-506-review.md](x10-o7-agg-506-review.md)
(R-O7AG-1--R-O7AG-5: the exact ZC endpoint structure, the endpoint
separation, the reversal boundary for per-read aggregates);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(Definition V). No `BTAG`, Lemma SEP, fixed-order/sub-`L/8`, `T(g)`- or
`W_r(g)`-projection and no endpoint-only reversal-invariant aggregate is
retried.

Companion finite verifier:
[verify_506_x10_o7_combined.py](verify_506_x10_o7_combined.py) (standard
library only; integers and `Fraction`s; no randomness; no floating point in
any decision; no substring tests; own code). Default run:
`OK (x10-o7-combined-506, 15579 checks)`; `--mutate` adds eight semantic
mutation checks: `OK (x10-o7-combined-506, 15587 checks, mutations included)`.
About 47 s, 24 MB peak.

Labels: **proved here**, **imported audited** (named note with an independent
PASS audit, at that scope), **imported standard**, **verified finite** (exact
bounded computation; listed instances only), **computed exact**, **open**.

## 0. Result

Setting: `Sigma = {A,C,G,T}`, `epsilon = 1/20`, `K(a,a) = 19/20`,
`K(a,b) = 1/60` for `a != b`, `p_x(w) = D_w(x)/|x|` the normalised length-`L`
window spectrum of the circular word `x`, `q_x = K^{tensor L} p_x`,
`C_506(L)` the truth class of the scope lock, `N*` the minimax sample
requirement. A read is `y in Sigma^L`, `rev(y) = y_{L-1} ... y_0`.

**The pair.** `x = x_L = A^{L-2}CG` and `g = g_L = rev(x) = G C A^{L-2}`, both
of length `h = m = L`, so `B = L` and the read covers the whole genome.

1. **Lemma 2.1 (membership at `B = L`; proved here).** For every `L >= 3`,
   `x_L` and `g_L` are primitive, lie in `C_506(L)`, and are in distinct
   rotation classes. (At `L = 2`, `x = CG` and `g = GC` are rotations of each
   other, so the pair is not a pair.)

2. **Lemma 2.2 (exact read-law ratio; proved here).** For every read `y`,
   ```
   q_x(y) = (1/L) 60^{-L} 57^{n_A(y)} T(y) ,   q_g(y) = (1/L) 60^{-L} 57^{n_A(y)} T(rev y) ,
   T(y) = sum_{j=0}^{L-1} t(y_j, y_{j+1}) ,    t(u,v) = 57^{-[u=A]-[v=A]+[u=C]+[v=G]} ,
   hence  q_x(y)/q_g(y) = T(y)/T(rev y) .
   ```
   In particular `q_g = rev_* q_x`, the ratio depends on `y` only through its
   ordered adjacent-pair multiset, and `T(y), T(rev y) >= L/3249`.

3. **Lemma 3.1 (the exact mean constant; proved here, computed exact).**
   ```
   E_x[T - T^rev] = sum_{u,v} t(u,v) G(u,v) = 36264704/12825 = 2827.657231... ,
   G(u,v) = sum_{a,b} (m^x_{ab} - m^g_{ab}) K(u|a) K(v|b) ,
   ```
   with `m^x, m^g` the adjacent-pair counts of `x` and `g`. `G` does not
   depend on `L`, so the constant does not either; it is the same for every
   `L >= 3` (verified finite at `L = 3..6` against the brute-force
   expectation and at `L = 10,100,1000` against the formula).

4. **Theorem 4.2 (upper bound; proved here).** `KL(q_x||q_g) <= chi^2(q_x||q_g)
   = E_g[((T-T^rev)/T^rev)^2] <= 3249^2 E_g[(T-T^rev)^2]/L^2`, and
   `E_g[(T-T^rev)^2] <= 10^9 L` (Lemma 4.3), so
   ```
   KL(q_x||q_g) <= 1.06 x 10^16 / L      (all L >= 3) .
   ```
   The constant is not optimized; the rate is what is claimed.

5. **Corollary 4.4 (no `o(L)` reads; answers the open question of the
   o7interior Remark 6.1; proved here).** For `n` reads the optimal error
   exponent of the simple-vs-simple test is `n KL` (Chernoff for two
   points); the smallest possible sum
   error over all tests is at least `1 - TV >= 1 - sqrt(n KL/2)`. With
   `n = o(L)`, `n KL -> 0` and the error tends to `1/2`: **`O(1)` reads (indeed
   any `o(L)` reads) do not separate the `B = L` reversal pair** at any
   constant error. In particular the "`O(1)` reads would suffice if it stayed
   bounded below" of [x10-o7-interior-506.md](x10-o7-interior-506.md)
   Remark 6.1 is settled negatively. This is not in tension with the audited
   Corollary 6 there (`2^20 L (t+2)` reads separate the pair): the gap is
   `[omega(1), 2^20 L (t+2)]` reads.

6. **Verified finite (exact enclosures; not a claim about the limit).** The
   exact KL, enclosed by rational arithmetic:
   ```
   L :      3        4        5        6        7        8        9
   KL:  6.130995 6.010866 6.000537 5.988037 5.975672 5.963393 5.951200
   ```
   (each to six decimals, with an enclosure width below `2^-80`), strictly
   decreasing, and `L KL(L) = 18.39, 24.04, 30.00, 35.93, 41.83, 47.71,
   53.56` - far from the asymptotic regime, so these values neither support
   nor refute a positive limit of `L KL`. Also computed exact on `L = 4..9`:
   `Var_g(T - T^rev) = 2 a L + c_0` with `a` of Lemma 3.1 and
   `c_0 = 195452779741184/164480625` (an observed exact identity; it is not
   proved for general `L`).

7. **Applicability (ZC and the antipodal family; verified finite).** Lemma 2.2
   uses `h = L`: the read is the whole genome, so `p_x` is uniform on the `L`
   rotations and the only non-`A` letters of the window are the `C, G` of `x`.
   At the antipodal family (`h = 2L-2`, `L = h/2+1`) and at the ZC pair
   (`h = L+6`, `m = 2L+12`) neither holds, and the ratio is **not** a function
   of the adjacent-pair multiset: the words `AAAC` and `AACA` (equal pair
   multisets) have different ratios at both instances (`L = 4`:
   `94279/4903` vs `1` at the antipodal pair, `1797/1013` vs `102429/103213`
   at ZC), while at the `B = L` instance the ratio is pair-class on every
   read (`L = 3..6`). Nothing here transfers to those stress instances.

8. **Not done.** The exact limit `lim L KL` is **not** determined: only
   `KL <= 1.06 x 10^16/L` is proved. A matching lower bound `KL >= c/L` (which
   would answer whether `Theta(L)` reads are necessary) is **open**, as is any
   claim of the exact constant; a floating-point Monte Carlo (evidence only,
   not shipped) points to `L KL` of order `10^3` at large `L`, which is
   neither proved nor relied on. No shared `(P-sound)`
   certificate is constructed; O7/E27 remain **OPEN**.

## 1. Setting and elementary facts

As in [x10-o7-orient-506.md](x10-o7-orient-506.md) §1:
`K(a|z) = (1/60)(1 + 56 [a=z])`, `K^{tensor L}(y|w) = 60^{-L} 57^{d(y,w)}` with
`d` the number of matching positions. For a circular word `x` of length `h`,
`D_w(x) = #{s : x_{s..s+L-1} = w}` and `p_x(w) = D_w(x)/h`.

**Fact 1.1 (reflection; proved here).** `q_{rev x}(y) = q_x(rev y)`.
*Proof.* `D_w(rev x) = D_{rev w}(x)`, so `p_{rev x}(y) = p_x(rev y)`; and
`K^{tensor L}(y|w) = 60^{-L}57^{d(y,w)} = 60^{-L}57^{d(rev y, rev w)}
= K^{tensor L}(rev y|rev w)`. `.`

**Fact 1.2 (fibre at `h = L`; standard).** If `x` is primitive of length `L`,
its `L` windows are exactly its `L` rotations, all distinct, so
`p_x(rot_i x) = 1/L` and `C_506(L)` contains `x`. (The truth class is the
singleton-fibre class, so a primitive word is in it.)

Imported standard: `ln(1+z) <= z` for `z > -1`; Jensen's inequality;
`KL(P||Q) <= ln(1 + chi^2(P||Q))` with `chi^2(P||Q) = sum_y p(y)^2/q(y) - 1`;
Pinsker `KL >= 2 TV^2`.

## 2. The exact ratio

**Lemma 2.1 (membership; proved here).** *For `L >= 3`, `x_L = A^{L-2}CG` and
`g_L = rev x_L` are primitive, in `C_506(L)`, in distinct classes.*

*Proof.* `x_L` has exactly one `C`; a period `d` maps that position to itself,
so `L | d`, and `x_L` is primitive. Same for `g_L`. Fact 1.2 gives membership.
Non-rotation: `x_L` contains the adjacent pair `CG`, `g_L = GCA^{L-2}` does not
for `L >= 3`; rotations preserve adjacent pairs. At `L = 2`, `g = GC` is the
rotation of `CG` by one. `.`

**Lemma 2.2 (exact ratio; proved here).** *For `L >= 3` and every
`y in Sigma^L`, the displays of §0 item 2 hold.*

*Proof.* By Lemma 2.1 and Fact 1.2, `p_x` is `1/L` on each rotation of `x`.
Since `x = A^{L-2}CG`, `rot_i x` has `A` at every position except `i+L-2`
(where it is `C`) and `i+L-1` (where it is `G`). Hence
`d(y, rot_i x) = n_A(y) - [y_{i+L-2}=A] - [y_{i+L-1}=A] + [y_{i+L-2}=C]
+ [y_{i+L-1}=G]`, and summing `60^{-L}57^{d}` over `i` with `j = i+L-2` gives
`q_x(y) = (1/L)60^{-L}57^{n_A(y)}T(y)`. For `g = GCA^{L-2}` the non-`A`
letters are `G` at `i` and `C` at `i+1`, so the same computation gives
`q_g(y) = (1/L)60^{-L}57^{n_A(y)} T'(y)` with
`T'(y) = sum_j 57^{-[y_j=A]-[y_{j+1}=A]+[y_j=G]+[y_{j+1}=C]}`; and
`T(rev y) = sum_j t(y_{L-1-j}, y_{L-2-j}) = sum_j t(y_j, y_{j-1})`, which after
`j -> j+1` is exactly `T'(y)`. The ratio follows since `60^{-L}57^{n_A}/L > 0`.
Finally each of the `L` terms of `T` is at least `57^{-2} = 1/3249`. `.`

**Remark 2.3.** The ratio is a function of the ordered adjacent-pair multiset
of `y` (through `T` and `T(rev y)`), and of nothing else. This is exactly what
§0 item 7 shows to fail when `h > L`.

## 3. The mean constant

**Lemma 3.1 (proved here; computed exact).** *With `z = T - T^rev` and
`m^x_{ab}` the number of `j` with `(x_j,x_{j+1}) = (a,b)`,*

```
E_x[z] = sum_{u,v} t(u,v) G(u,v) = 36264704/12825 ,
G(u,v) = sum_{a,b} (m^x_{ab} - m^g_{ab}) K(u|a) K(v|b) ,
```

*independent of `L`.*

*Proof.* `z = sum_j (t(y_j,y_{j+1}) - t(y_j,y_{j-1}))
= sum_{u,v} (M_{u,v} - M_{v,u}) t(u,v)` with `M` the ordered pair counts of
`y`. The read is circular and `q_x` is invariant under cyclic shifts of the
read, so `E_x[M_{u,v}] = L P_{u,v}` with `P_{u,v} = Pr_{q_x}[Y_0=u,Y_1=v]
= (1/L) sum_{a,b} m^x_{ab}K(u|a)K(v|b)`. By Fact 1.1,
`P^g_{u,v} = Pr_{q_g}[Y_0=u,Y_1=v] = Pr_{q_x}[Y_0=v,Y_1=u] = P^x_{v,u}`, so
`E_x[M_{u,v} - M_{v,u}] = L(P^x_{u,v} - P^x_{v,u}) = sum_{a,b} (m^x_{ab} - m^g_{ab})
K(u|a)K(v|b) = G(u,v)`. For `x_L`: `m^x` is `(A,A): L-3`, `(A,C), (C,G),
(G,A): 1`; `m^g` is `(A,A): L-3`, `(G,C), (C,A), (A,G): 1`; the difference has
no `L`-dependent entry. The rational value is a finite sum of 256 terms
computed exactly in the verifier. `.`

## 4. The upper bound

**Lemma 4.1 (proved here).** `E_g[T/T^rev] = 1`.

*Proof.* `sum_y q_g(y) T(y)/T^rev(y) = sum_y q_x(y) = 1` by Lemma 2.2. `.`

**Theorem 4.2 (proved here).** *For `L >= 3`, with `z = T - T^rev`,*

```
KL(q_x||q_g) <= chi^2(q_x||q_g) = E_g[(z/T^rev)^2] <= 3249^2 E_g[z^2]/L^2 .
```

*Proof.* `KL <= ln(1+chi^2) <= chi^2` (imported standard), and
`chi^2(q_x||q_g) = E_g[(T/T^rev)^2] - 1 = 2E_g[T/T^rev - 1] + E_g[(T/T^rev-1)^2]
= E_g[(z/T^rev)^2]` by Lemma 4.1. Since `T^rev >= L/3249` (Lemma 2.2),
`(z/T^rev)^2 <= 3249^2 z^2/L^2`. `.`

**Lemma 4.3 (proved here).** `E_g[z^2] <= 10^9 L` for every `L >= 3`.

*Proof.* Write the hidden rotation `i` (uniform) and `U_j = x_{i+j}`, so that
`Y_j = U_j` w.p. `19/20` and is uniform among the other three letters
otherwise; **given `i` the letters `Y_0..Y_{L-1}` are independent** with
`Pr[Y_j = u] = 1/60 + (14/15)[u = U_j]`. Let
`xi_j = t(Y_j,Y_{j+1}) - t(Y_j,Y_{j-1})`, so `z = sum_j xi_j` and `xi_j`
depends only on `Y_{j-1},Y_j,Y_{j+1}`: given `i` the sequence is `2`-dependent,
so `Var_i(z) <= 5 L max_j Var_i(xi_j)`.
`Var_i(xi_j) <= E_i[xi_j^2] <= 2E[t(Y_j,Y_{j+1})^2] + 2E[t(Y_j,Y_{j-1})^2]`,
and for letters `alpha, beta`
`E[t(Y_0,Y_1)^2 | U_0 = alpha, U_1 = beta]
= sum_{u,v} (1/60+(14/15)[u=alpha])(1/60+(14/15)[v=beta]) t(u,v)^2`
`= S2/3600 + (14/15)(1/60)(sum_v t(alpha,v)^2 + sum_u t(u,beta)^2)
+ (14/15)^2 t(alpha,beta)^2 <= 2936 + 328612 + 9195450 <= 2.8 x 10^7`,
where `S2 = sum t^2 = 111566406250000/10556001 <= 1.06 x 10^7` and
`max_u sum_v t(u,v)^2 <= 10562501` (at `u = C`), `t^2 <= 57^4 = 10556001`
(all computed exact). So
`Var_i(z) <= 5L x 4 x 2.8 x 10^7 = 5.6 x 10^8 L`. Also `E_i[z] = a` for every
`i`: `E_i[z] = sum_j (E_i[t(Y_j,Y_{j+1})] - E_i[t(Y_j,Y_{j-1})])`, each pair
sum expanded as above, and the terms `A(alpha_j) - A(beta_j)` telescope around
the cycle (`A(u) = sum_v (t(u,v) - t(v,u))`, `sum_u A(u) = 0`), leaving
`E_i[z] = (14/15)^2 sum_j (t(U_j,U_{j+1}) - t(U_{j+1},U_j)) = a`, independent
of `i` (verified finite at `L = 3..6`). Hence, using
`E_g[z^2] = E_x[z^2]` (because `q_g = rev_* q_x` and `z(rev y) = -z(y)`),
`E_g[z^2] = a^2 + E_i[Var_i(z)] <= 8 x 10^6 + 5.6 x 10^8 L <= 10^9 L`. `.`

*Constants.* `a = 2827.657...`, `a^2 = 7995645.09...`; `5.6 x 10^8 L` and
`10^9 L` are rounded up. The exact `E_g[z^2]` is `9.2 x 10^6`-ish on
`L = 3..9` (it grows with exact slope `2a`, §0 item 6), so the analytic
constant is about `10^2`-`10^8` loose depending on `L`; it is not optimized.

**Corollary 4.4 (no `o(L)` reads; proved here).** *Let `n = n(L)` and let
`V_n` be any test of `q_x^{tensor n}` against `q_g^{tensor n}`. Its sum error
satisfies `Pr_x[V_n accepts] + Pr_g[V_n rejects] >= 1 - sqrt(n KL/2)
>= 1 - sqrt(n x 5.3 x 10^15 / L)`. Hence if `n = o(L)` the error tends to
`1/2`: no `o(L)` reads separate the pair, and in particular no `O(1)` reads
do.*

*Proof.* `KL` tensorises, Pinsker gives `TV <= sqrt(KL_n/2)`, and
`min over tests of the sum error = 1 - TV`. Theorem 4.2 and Lemma 4.3 give
`KL_n = n KL <= n x 3249^2 x 10^9 / L <= n x 1.06 x 10^16 / L`. `.`

## 5. Finite exact values

The verifier sums the exact masses `q_x(y)` grouped by the exact rational ratio
`T(y)/T(rev y)` and encloses `ln` of each ratio by rational arithmetic
(`2 atanh` series after a power-of-two reduction, with the geometric tail).
Values are in §0 item 6. Number of distinct ratios: `5, 17, 49, 115, 267, 525,
1001` for `L = 3..9`. The exact KL is strictly decreasing on the range.

At `L <= 6` the same grouped masses are also computed from the naive spectrum
route, independently of the `T` formula, and agree exactly (block `[A]`); the
exact identity `q_x(y)/q_g(y) = T(y)/T(rev y)` is checked pointwise on all
`4^L` reads at `L = 3..6`.

## 6. ZC and the antipodal family

The reduction of §2 is a `B = L` statement. At `h > L` the read is a proper
window of the genome, `p_x` is not uniform over rotations, and the non-`A`
letters of a window depend on the window's position. The verifier checks this
concretely: `AAAC` and `AACA` have the same adjacent-pair multiset but
different ratios `q_x/q_g` at the antipodal instances (`h = 6, L = 4`:
`94279/4903` vs `1`; `h = 8, L = 5`) and at the ZC instances (`L = 4`:
`1797/1013` vs `102429/103213`; `L = 5`), while at `h = L` the ratio is
pair-class on every read (`L = 3..6`). So the ZC interior mean-blindness
(o7interior Theorem 4, imported audited) and the antipodal endpoint
obstruction (o7orient Theorem 3, imported audited) are separate phenomena,
and nothing here contradicts or extends them.

At the benchmark budget: for `B = L` the budget is `n >= C_0 N*(L,L,delta)`
with `N* >= 10^{-8} L(t + ln L)` (imported audited, `X5(4)`). Corollary 4.4
says the pair needs `omega(1)` reads and the audited Corollary 6 of o7interior
says `2^20 L (t+2)` reads separate it, so both are consistent at the budget
`n = 4 C_0 L^4 (L+3)` for every fixed `C_0 >= 1` and `t` once `L` is large
enough (at `C_0 = 1`, `t = 3` already `L >= 34`: `4 L^3 (L+3) >= 2^20 (t+2)`
is exactly the comparison), and this `n` is far above `L`. No
Definition P/V label is changed by this note.

## 7. What this does not give

No matching lower bound (`KL >= c/L`) is proved, so whether `Theta(L)` reads
are necessary, and the exact value of `lim L KL` (if it exists), remain
**open**. The rate could be as small as `1/L^2` a priori; the finite values and
the exact `Var_g = 2aL + c_0` are consistent with a positive limit of `L KL`
but prove nothing. No shared `(P-sound)` certificate is constructed, no
`B`-scaled separation lemma uniform over all truths and candidates is proved,
and `(O3)`, Lemma W in general, `(H-cov)`, `(6.1)`, the pair form and O7/E27
remain **OPEN**. No lower bound for the benchmark, no milestone completion and
no statement for any noise rate other than `1/20`.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_o7_combined.py` (exact, own code):

- `[A]` the pointwise ratio identity and the `q_x` closed form on every read
  at `L = 3..6`, the agreement of the grouped masses between the naive and
  the `T` routes, and normalisation.
- `[B]` `E_x[T-T^rev]`: brute force at `L = 3..6` and the pair-marginal
  formula at `L = 3..6, 10, 100, 1000`, all equal to `36264704/12825`.
- `[C]` the conditional mean `E_i[z] = a` for every hidden rotation
  (`L = 3..6`), the two routes agreeing, `E_g[z^2] <= 10^9 L + a^2` at
  `L = 3..9`, and the exact identity `E_g[z^2] - a^2 - 2aL = c_0` at
  `L = 4..9` with `c_0` pinned.
- `[D]` the KL enclosures at `L = 3..9` (width `< 2^-90`), their strict
  decrease, and `L KL <= 3249^2 (10^9 L + a^2)/L`.
- `[E]` `E_g[T/T^rev] = 1` and `E_g[z/T^rev] = 0` exactly at `L = 3..5`.
- `[F]` the pair-class property at `h = L` and the `AAAC`/`AACA` witnesses at
  the antipodal and ZC instances.
- `[G]` (`--mutate` only) eight semantic mutations, each detected: the wrong
  base in `t`, `T` and `T^rev` swapped, the uniform channel in the mean
  formula, a too short log series, the KL sign under truth swap, and the
  instance-specificity of the witness.

Peak memory 24 MB, default run about 47 s.

## Ledger

**Question.** For the `B = L` reversal pair `x = A^{L-2}CG`, `g = rev(x)`
(both in `C_506(L)` for `L >= 3`), what is the exact KL divergence
`KL(q_x||q_g)` as `L -> infinity`, and in particular do `O(1)` reads separate
the pair? (Next packet (b) of the merged o7interior audit, at exactly
`epsilon = 1/20`, without retrying the ruled-out classes.)

**Result.** (i) The exact read-law ratio is `q_x(y)/q_g(y) = T(y)/T(rev y)`
with `T(y) = sum_j 57^{-[y_j=A]-[y_{j+1}=A]+[y_j=C]+[y_{j+1}=G]}`: the
`A`-count cancels, so the pair is decided by the ordered adjacent-pair
multiset (Lemma 2.2). (ii) `E_x[T - T^rev] = 36264704/12825`, independent of
`L` (Lemma 3.1). (iii) `KL <= 3249^2 E_g[(T-T^rev)^2]/L^2 <= 1.06 x 10^16/L`
(Theorem 4.2, Lemma 4.3), so `n KL -> 0` for `n = o(L)` and **`O(1)` reads do
not separate the pair** (Corollary 4.4) - the open question of o7interior
Remark 6.1 is answered negatively. (iv) The exact KL is pinned at
`L = 3..9`: `6.130995, 6.010866, 6.000537, 5.988037, 5.975672, 5.963393,
5.951200`; `Var_g(T-T^rev) = 2aL + c_0` exactly at `L = 4..9`. (v) The
reduction is `B = L`-specific: at the antipodal and ZC instances the ratio is
not pair-class (`AAAC`/`AACA` witnesses). The exact limit constant and a
matching lower bound stay **OPEN**, as does O7/E27.

**Epistemic class.** Proved here: Lemma 2.1, Lemma 2.2, Fact 1.1, Lemma 3.1,
Lemma 4.1, Theorem 4.2, Lemma 4.3, Corollary 4.4. Imported audited: the
benchmark facts `X5(4)`/`(NS)` and Corollary 6 of o7interior, and the
ZC/antipodal statements of o7orient/o7agg at their scopes (cited only for
comparison). Imported standard: `ln(1+z) <= z`, Jensen,
`KL <= ln(1+chi^2)`, Pinsker. Verified finite: the pointwise ratio at
`L = 3..6`, the mean constant at `L = 3..6` (brute force) and `L = 10,100,1000`
(formula), `E_g[z^2]` at `L = 3..9`, the KL enclosures at `L = 3..9`, the
variance identity at `L = 4..9`, the pair-class and witness checks. Computed
exact: `a = 36264704/12825`, `c_0 = 195452779741184/164480625`. Open: the
matching lower bound, the exact limit, O7/E27.

**Assumptions.** The scope lock of issue #506 milestone 2 at exactly
`epsilon = 1/20`; Definition P/V; the repaired forms of the cited notes; no
new axiom/sorry/admit. The constants in Theorem 4.2 and Lemma 4.3 are
deliberately unoptimized.

**Evidence.** This note; `verify_506_x10_o7_combined.py` (`15579` checks
default, `15587` with mutations, about 47 s, 24 MB peak, no shared code); the
audited sources named in the header.

**Failed approaches.** Nothing already ruled out was retried (`BTAG` band,
Lemma SEP, fixed-order/sub-`L/8` families, `T(g)`- and `W_r(g)`-projections,
endpoint-only reversal-invariant aggregates). Within this packet: the exact
limit constant is not accessible by the crude `chi^2` route (the constant is
loose by orders of magnitude), and the naive lower-bound routes
(`KL >= 2TV^2`, mean-variance TV bounds) give only `Omega(1/L^2)` - a genuine
lower bound needs a local-expansion or martingale argument for the pair-count
functional, which was not completed.

**Recommended next packet.** An independent audit of this note. Then a
matching lower bound `KL >= c/L` for the `B = L` reversal pair (e.g. via a
Freedman/Bernstein martingale bound for `Z = M_{CG} - M_{GC}` with the exact
conditional variances of the 16-state hidden chain, or a local expansion of
the pair-count law), which would settle whether `Theta(L)` reads are
necessary; or the same question for the antipodal family, where the
interior aggregate's worst case is still open. Every candidate should still
be checked against ZC and the antipodal family, and against Definition P/V at
the benchmark budget.

**Branch and commit.** `research/506-s50-o7combined-20261223`, based on
`origin/optimal-noisy` (`55a93efb`); commits signed per `AGENTS.md`.

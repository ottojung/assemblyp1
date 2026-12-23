# X10 O7 variance: Bennett per block with the exact variance raises the KL lower constant from `1/4` to `a/8` (and to `a/4`, with `liminf a^2/kappa`)

Status: **research note, new partial result (a variance-aware refinement of the
audited o7klbound `KL >= 1/(4L)` bound for the `B = L` reversal pair); not yet
independently audited.** O7 stays **OPEN** and E27 keeps its label; no
milestone completion is claimed. Session 51, 2026-12-23, branch
`research/506-s50-o7variance-20261223`, based on `origin/optimal-noisy`
(branched at `e08896f9`; `0aa2240a` merged before the push). It answers the "variance-aware refinement" recommendation of the
merged o7klbound audit (R-O7KL-3, "the Freedman/Bernstein and pair-count
expansion routes ... stay future work"): the exact variance of the pair
statistic `z` is `Var_x[z] = 2aL + c_0` for every `L >= 4` (Lemma 2.2), and a
Bennett bound per block of consecutive terms, combined with a two-class
Hoelder step, replaces the range proxy `(5/2)57^4 L` of the audited note by
`C_L <= kappa L + lambda` with `kappa = 5759.847...` (Lemma 3.3, Theorem 4.1).
The explicit constant becomes `c >= a/8 = 353.457...` for every `L >= 8000`,
`c >= a/4 = 706.914...` for every `L >= 12000`, and
`liminf L KL >= a^2/kappa = 1388.169...`, against the audited `1/4`
(Corollary 4.2). Exactly `epsilon = 1/20` symmetric substitution; no Lean; no
manuscript change.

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
lock above; the O7/E27 entry; [x10-o7-klbound-506.md](x10-o7-klbound-506.md)
and [x10-o7-klbound-506-review.md](x10-o7-klbound-506-review.md)
(R-O7KL-1--R-O7KL-4; the mean constant `a`, the 5-colouring/Hoeffding/Hoelder
mgf bound and `KL >= 2a^2/(5·57^4 L) >= 1/(4L)`); [x10-o7-combined-506.md](
x10-o7-combined-506.md) and [x10-o7-combined-506-review.md](
x10-o7-combined-506-review.md) (R-O7CO-1--R-O7CO-4; the exact `B = L`
read-law ratio, the mean constant, `KL <= 1.06 x 10^16/L`,
`Var_g(T-T^rev) = 2aL + c_0` at `L = 4..9`, no `o(L)` reads);
[x10-o7-interior-506.md](x10-o7-interior-506.md) and
[x10-o7-interior-506-review.md](x10-o7-interior-506-review.md)
(R-O7IN-1--R-O7IN-5; antipodal membership for every even `h`, ZC interior
mean-blindness); [shared-verify-composition-506.md](
shared-verify-composition-506.md) (Definition V, `C_BL`, `c_`, `c_B`).
No ruled-out class is retried: this note is about one explicit `B = L` pair
and one explicit antipodal family, and about an information bound.

Companion finite verifier:
[verify_506_x10_o7_variance.py](verify_506_x10_o7_variance.py) (standard
library only; exact integers and `Fraction`s; no randomness; no floating
point in any decision; no substring tests; own code).

Labels: **proved here**, **imported audited** (named note with an independent
PASS audit, at that scope), **imported standard**, **verified finite** (exact
bounded computation; listed instances only), **computed exact**, **open**,
**conditional** (explicit hypothesis).

## 0. Result

Setting as in §1: `Sigma = {A,C,G,T}`, `epsilon = 1/20`,
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`p_x(w) = D_w(x)/|x|`, `q_x = K^{tensor L} p_x`, `C_506(L)` the truth class of
the scope lock, `N*` the minimax sample requirement. Reads are circular words
`y in Sigma^L` (indices mod `L`). The pair is `x = x_L = A^{L-2}CG`,
`g = g_L = rev(x) = GCA^{L-2}`, of length `h = m = L`; membership in
`C_506(L)` and non-rotation for `L >= 3` is imported audited (o7combined
Lemma 2.1). With `t(u,v) = 57^{-[u=A]-[v=A]+[u=C]+[v=G]}`,
`f(u,v) = t(u,v) - t(v,u)` and `z(y) = sum_j f(y_j, y_{j+1}) = T(y) - T(rev y)`
(indices of `y` mod `L`), write `a = 36264704/12825`,
`R_0 = 57^2 - 57^{-2}`, `kappa = 73870048/12825`,
`lambda = 199967165076224/164480625`, `beta = 20 R_0/3`.

1. **Lemma 2.1 (local decomposition; proved here).** Under the hidden
   rotation law `P_i` (`U_j = x_{i+j}`, letters independent), with
   `G_2(p,q) = Var(f(Y_p,Y_q))` and `G_3(p,q,r) = Cov(f(Y_p,Y_q), f(Y_q,Y_r))`
   for independent `Y`'s,
   ```
   Var_i[z] = sum_j [ G_2(U_j,U_{j+1}) + 2 G_3(U_j,U_{j+1},U_{j+2}) ] ,
   ```
   and the same with `E_i[z] = sum_j E f(Y_j,Y_{j+1})`. For the `B = L` pair
   both cyclic multisets of `x` are rotation invariant, so `Var_i[z]` is
   `i`-independent, and `E_i[z] = a` for every `i` (proved in §2).

2. **Lemma 2.2 (exact variance; proved here).** For every `L >= 4`,
   ```
   Var_x[z] = Var_i[z] = 2aL + c_0 ,   c_0 = 195452779741184/164480625
            = 1188302.7544... .
   ```
   This upgrades the audited finite identity `Var_g(T-T^rev) = 2aL + c_0` at
   `L = 4..9` (o7combined) to every `L` and pins `c_0`. The second-moment sum
   is `S_f := sum_j Var(f_j) = (75210688/12825)L + sigma_0`,
   `sigma_0 = 204481550411264/164480625`, and
   `V' := (S_f + Var_x[z])/2 = kappa L + lambda`.

3. **Lemma 3.1 (block partition; proved here).** For every `L >= 8` there is
   a partition of `Z_L` into consecutive blocks of size `2..5`, with an even
   number of blocks, such that blocks of the same parity class are functions
   of disjoint `Y`-sets. The sum of the block variances is `C_L <= kappa L
   + lambda`.

4. **Lemma 3.3 (Bennett per block, Hoelder over two classes; proved here).**
   For every `L >= 8` and every real `t` with `|t| < 1/beta`,
   ```
   log E_x exp(t(z-a)) <= C_L t^2/(1 - beta |t|) .
   ```

5. **Theorem 4.1 (KL lower bound; proved here).** For every `L >= 8`,
   ```
   KL(q_x||q_g) >= g_L := sup_{0<=t<1/beta} [2at - C_L t^2/(1-beta t)]
                 = (D_L - C_L)^2/(C_L beta^2) ,  D_L = sqrt(C_L^2 + 2a C_L beta) .
   ```

6. **Corollary 4.2 (explicit constants; proved here).** For every `L >= 8000`,
   `KL(q_x||q_g) >= (a/8)/L = 353.457.../L`; for every `L >= 12000`,
   `KL >= (a/4)/L = 706.914.../L`; and `liminf_{L} L KL >= a^2/kappa =
   1388.169...`. The audited bound is `KL >= (1/4)/L` (o7klbound Theorem 4.1);
   the improvement factor at the limit is `4a^2/kappa = 5552.7...`. Exact
   certified pins: `L g_L >= 500, 915, 1090, 1250` at `L = 5000, 19362, 38722,
   100000`.

7. **Antipodal family (§5; verified finite + conditional).** For
   `x = A^{h-2}CG`, `g = rev(x)`, `h` even, `L = h/2+1` (membership imported
   audited, o7interior Theorem 1): for `h = 6..30`, `E_i[z]` is `a` for exactly
   `h/2` rotations and `0` for the other `h/2`, and
   `min_i Var_i[z] = 2aL`, `max_i Var_i[z] = 2aL + c_0`. With the explicit
   hypothesis `max_i sum_k Var_i(B_k) <= kappa L + lambda` (H-bvar; verified
   finite for `h = 6..30`, tight at `h = 30`, not proved for all `h`), the
   same argument gives `KL(q_x||q_g) >= c_anti/L` with
   `c_anti` approaching `a^2/(4 kappa) = 347.04...`. The all-`h` block-variance
   bound is **not** proved here.

8. **Not done.** No shared `(P-sound)` certificate, no `B`-scaled separation
   lemma uniform over truths and candidates, no general lower bound on `N*`,
   no exact limit `lim L KL`, no all-`h` antipodal variance bound. `(O3)`,
   Lemma W in general, `(H-cov)`, `(6.1)`, the pair form and O7/E27 remain
   **OPEN**. No Definition P/V label changes.

## 1. Setting

`Sigma = {A,C,G,T}`, `epsilon = 1/20`,
`K(a|z) = (1/60)(1 + 56[a=z])`, `K^{tensor L}(y|w) = 60^{-L} 57^{d(y,w)}`
with `d` the number of matching positions. For a circular word `x` of length
`h`, `D_w(x) = #{s : x_{s..s+L-1} = w}` and `p_x(w) = D_w(x)/h`,
`q_x = K^{tensor L} p_x`. A read `y` is a circular word of length `L`. The
pair is `x = A^{L-2}CG`, `g = rev(x)`, both of length `h = L` (`B = L`).

On reads define `t(u,v) = 57^{-[u=A]-[v=A]+[u=C]+[v=G]}`, `f(u,v) = t(u,v) -
t(v,u)` and
```
T(y) = sum_j t(y_j,y_{j+1}) ,   T^rev(y) = sum_j t(y_j,y_{j-1}) ,
z(y) = T(y) - T^rev(y) = sum_j f(y_j,y_{j+1}) .
```
(Reindexing `sum_j t(y_j,y_{j-1}) = sum_j t(y_{j+1},y_j)`.) The pair-class
ratio `q_x(y)/q_g(y) = T(y)/T(rev y)` is imported audited (o7combined
Lemma 2.2).

**Fact 1.1 (hidden window; imported standard + proved here).** For `h = L`,
`x` is primitive (o7combined Lemma 2.1), so `q_x(y) = (1/L) sum_i P_i(y)`
with `P_i(y) = prod_j K(y_j|x_{i+j}) = 60^{-L}57^{d(y,rot_i x)}`. Under `P_i`
the letters `Y_0,...,Y_{L-1}` are independent with
`Pr[Y_j = u] = 1/60 + (14/15)[u = U_j]`, `U_j = x_{i+j}` (read index `j`
mod `L`, genome index `i+j` mod `L`). Write `E_i` for the mean under `P_i`.
For a general genome `x` of length `h` and a read of length `L` the same
display holds with `U_j = x_{(i+j) mod h}` and read indices mod `L`; the two
periods are different when `h != L`, which is the only structural difference
used below.

**Fact 1.2 (reflection; imported audited).** `q_{rev x}(y) = q_x(rev y)` and
`z(rev y) = -z(y)` (o7combined/klbound), hence `E_g[f(z)] = E_x[f(-z)]` and
`E_g[z] = -E_x[z]`.

## 2. The exact variance

**Lemma 2.1 (local decomposition; proved here).** Under `P_i`,
```
E_i[z]  = sum_j E[f(Y_j,Y_{j+1})] ,
Var_i[z] = sum_j Var(f(Y_j,Y_{j+1}))
         + 2 sum_j Cov(f(Y_j,Y_{j+1}), f(Y_{j+1},Y_{j+2})) .
```
With `G_2(p,q) = Var(f(Y_p,Y_q))` and
`G_3(p,q,r) = Cov(f(Y_p,Y_q), f(Y_q,Y_r))` (`Y_p, Y_q, Y_r` independent with
hidden letters `p, q, r`), the display is
`Var_i[z] = sum_j [G_2(U_j,U_{j+1}) + 2G_3(U_j,U_{j+1},U_{j+2})]`.

*Proof.* `z = sum_j f(Y_j,Y_{j+1})`. The term `f(Y_j,Y_{j+1})` depends on
`(Y_j,Y_{j+1})`, so two terms are independent whenever their index pairs are
disjoint, i.e. for circular distance `>= 2` (for `L >= 3`). Hence only the
diagonal and the adjacent pairs contribute to the covariance sum. `.`

For `h = L` the pair `(U_j,U_{j+1})` runs over the cyclic adjacent-pair
multiset of `x` and `(U_j,U_{j+1},U_{j+2})` over the cyclic triple multiset,
both independently of `i`. For `x_L = A^{L-2}CG` and `L >= 5` these are
`(AA)^{L-3} + AC + CG + GA` and `(AAA)^{L-4} + AAC + ACG + CGA + GAA`
(checked exactly in the verifier for `L = 5..9`). The mean is the same
multiset sum with `f` in place of `G_2`,
`E_i[z] = (14/15)^2 (f(A,C) + f(C,G) + f(G,A)) = a` (the audited o7klbound
Lemma 2.1; recomputed in the verifier for every `i` at `L = 4..10`).

**Lemma 2.2 (exact variance; proved here).** *For every `L >= 4`,*
```
Var_x[z] = Var_i[z] = 2aL + c_0 ,  c_0 = 195452779741184/164480625 .
```
*Also `S_f := sum_j Var(f_j) = (75210688/12825)L + sigma_0`,
`sigma_0 = 204481550411264/164480625`, and
`V' := (S_f + Var_x[z])/2 = kappa L + lambda`.*

*Proof.* `G_2(AA) + 2G_3(AAA) = 2a` and `G_2(AA) = 75210688/12825` are exact
rational identities (verifier). Summing the local terms over the multisets
gives, for `L >= 5`,
```
Var_i[z] = (L-3)G_2(AA) + b_2 + 2((L-4)G_3(AAA) + b_3)
         = L(G_2(AA)+2G_3(AAA)) + c_0 = 2aL + c_0 ,
```
with `b_2 = G_2(AC)+G_2(CG)+G_2(GA)`,
`b_3 = G_3(AAC)+G_3(ACG)+G_3(CGA)+G_3(GAA)` and
`c_0 = -3G_2(AA) + b_2 - 8G_3(AAA) + 2b_3`. `L = 4` is checked directly. The
`S_f` display is the same sum with `G_2` only; `V'` follows. `.`

The audited o7combined note computed `Var_g(T-T^rev) = 2aL + c_0` exactly at
`L = 4..9`; this note identifies the constant and proves the identity for
every `L`.

**Remark 2.3 (16-state chain).** The pair process `(Y_j,Y_{j+1})` under `P_i`
is a Markov chain on the `16` letter pairs (deterministic slide, fresh draw),
and `z` is an additive functional of it. Lemma 2.1 computes its exact total
variance from the local transition structure; a Freedman route would instead
need the a.s. predictable variation `sum_j E[d_j^2|F_{j-1}]`, which is a
function on the same chain and is not controlled here (see §7).

## 3. Block partition and the Bennett bound

**Lemma 3.1 (partition; proved here).** *For every `L >= 8` there is a
partition of `Z_L` into consecutive blocks of sizes `m_1,...,m_s in {2,3,4,5}`
with `s` even, such that for each `r in {0,1}` the blocks `B_k`, `k = r mod 2`,
are functions of pairwise disjoint sets of `Y`'s. For `L` even take pairs
(and a block of `4` when `L/2` is odd); for `L` odd take pairs plus a block of
`3` (or `5`) chosen so that `s` is even.*

*Proof.* Block `k` covers `Y`-indices `[s_k - 1, e_k + 1]`. Two blocks of the
same class at distance two, `k` and `k+2`, are disjoint iff the block between
them has length `m_{k+1} >= 2`; all blocks have length `>= 2`. Circularly, the
only wrap-adjacent same-class pairs are `(s-1, 1)` and `(s-2, 0)`; with `s`
even these are separated by a block of length `>= 2` (checked exactly for
`L = 8..64`; the argument is uniform in `L` because only the two end blocks
and the first two are involved). `.`

**Lemma 3.2 (Bennett per block).** *For independent centred `X_1,...,X_v`
with `|X_k| <= b` and `v_k = E X_k^2`, `v = sum v_k`, and `|s| b < 3`:*
```
log E exp(s sum X_k) <= (v/b^2)(e^{sb} - 1 - sb) <= v s^2/(2(1 - |s|b/3)) .
```
(Imported standard: Bennett's inequality. The second step is
`e^u - 1 - u <= u^2/(2(1-|u|/3))` for `u >= 0`; for `u < 0` use
`e^u - 1 - u <= e^{|u|} - 1 - |u|`. It follows coefficientwise from
`e^u - 1 - u = sum_{k>=2} u^k/k!` and
`1/(m+2)! <= (1/2)3^{-m}`, which holds for every `m >= 0` by induction from
the equality at `m = 0` and the ratio `(m+3)/3 >= 1`.)

**Lemma 3.3 (mgf bound; proved here).** *For every `L >= 8` and every real
`t` with `|t| < 1/beta`,*
```
log E_x exp(t(z-a)) <= C_L t^2/(1 - beta|t|) ,
C_L = sum_k Var(B_k) <= kappa L + lambda ,   beta = 20R_0/3 .
```

*Proof.* Fix `i`. The blocks of one class are independent under `P_i`
(Lemma 3.1), and `|B_k - E_iB_k| <= range(B_k) <= 2m_k R_0 <= 10R_0`. Bennett
at `s = 2t` gives, with `v_k = Var(B_k)`,
`log E_i e^{2t(B_k-E_iB_k)} <= v_k (2t)^2/(2(1-|2t|10R_0/3))
= 2v_k t^2/(1-beta|t|)`. Summing over the blocks of class `r` gives
`2C_r t^2/(1-beta|t|)`, `C_r = sum_{k in r} v_k`. Generalized Hoelder with the
two positive factors `e^{t(G_r-E_iG_r)}`, `G_r = sum_{k in r} B_k`, gives
```
E_i e^{t(z-E_iz)} <= prod_r (E_i e^{2t(G_r-E_iG_r)})^{1/2}
                  <= exp((C_0+C_1)t^2/(1-beta|t|)) = exp(C_L t^2/(1-beta|t|)) .
```
Since `E_i[z] = a` (Lemma 2.1), averaging over `i` gives the display with
`C_L = C_0+C_1`. Finally `C_L - kappa L` is 4-periodic in `L` (shifting `L` by
`4` shifts the boundary by two blocks and keeps the partition pattern), so
`C_L <= kappa L + lambda` with `lambda` the maximum over one period, computed
exactly at `L = 8..11` (verifier checks the periodicity at `L = 8..60`). `.`

## 4. The KL lower bound and the constants

**Theorem 4.1 (proved here).** *For every `L >= 8`,*
```
KL(q_x||q_g) >= g_L := sup_{0<=t<1/beta} [2at - C_L t^2/(1-beta t)]
              = (D_L - C_L)^2/(C_L beta^2) ,  D_L = sqrt(C_L^2 + 2a C_L beta) .
```

*Proof.* Donsker-Varadhan (imported standard):
`KL(P||Q) = sup_f (E_P f - log E_Q e^f)`. Take `f = t(z+a)`, `t >= 0`. Then
`E_x f = 2at` and, by Fact 1.2, `log E_g e^f = log E_x e^{-t(z-a)}`, which is
at most `C_L t^2/(1-beta t)` by Lemma 3.3 with `-t` (`|-t| < 1/beta`).
So `KL >= 2at - C_L t^2/(1-beta t)`. The supremum: with `u_L = 2abeta/C_L`,
`g_L = C_L(sqrt(1+u_L)-1)^2/beta^2`, attained at
`t_L = (2abeta + C_L - D_L)/(beta(2abeta + C_L)) < 1/beta`. `.`

**Corollary 4.2 (explicit constants; proved here).** For `u = u_L`:
```
g_L >= (a^2/C_L)(3-u)/(4-u)   (at t_0 = a/(2C_L), valid for u < 3) ,
g_L >= 16 a^2/(C_L (4+u)^2)   (for every u >= 0) .
```
Hence `L g_L >= a/8 = 353.457...` for every `L >= 8000`, `L g_L >= a/4 =
706.914...` for every `L >= 12000`, and
`liminf L g_L >= a^2/kappa = 1388.169...`. Also `L g_L >= 500, 915, 1090,
1250` at `L = 5000, 19362, 38722, 100000` (exact certified square-root
brackets).

*Proof.* The first display is the exact value at `t_0`:
`2at_0 - C t_0^2/(1-beta t_0) = (a^2/C)(3-u)/(4-u)` with `u = 2abeta/C`. The
second uses `sqrt(1+u)-1 = u/(sqrt(1+u)+1) >= u/(2+u/2)` and `u = 2abeta/C`.
Both factors of `L(a^2/C_L)(3-u)/(4-u)` are increasing in `L`
(`a^2L/C_L = a^2L/(kappa L + lambda)`, and `(3-u)/(4-u)` increases when `u`
decreases), which gives the uniform thresholds; `16a^2 L/(C_L(4+u)^2) ->
16a^2/(kappa·16) = a^2/kappa`. The pins are exact rational lower bounds
`(D^lb_L - C_L)^2/(C_L beta^2)` with `D^lb_L = isqrt(PQ)/Q <= sqrt(P/Q) = D_L`
for `D_L^2 = P/Q`. `.`

Old vs new: audited `2a^2/(5·57^4) = 0.302980... >= 1/4`; new
`a/8 = 353.457...` (all `L >= 8000`), `a/4 = 706.914...` (all `L >= 12000`),
`liminf a^2/kappa = 1388.169...`. Against the audited upper bound
`KL <= 1.06 x 10^16/L` all are consistent, and the exact limit stays open.

## 5. The antipodal family

`x = A^{h-2}CG`, `g = rev(x)`, `h` even `>= 6`, `L = h/2+1`; both are in
`C_506(L)` in two distinct classes (imported audited, o7interior Theorem 1).
Here `h != L`, so the read's wrap pair connects `U_{L-1} = x_{i+L-1}` to
`U_0 = x_i` instead of a genome-adjacent pair.

**Fact 5.1 (verified finite, `h = 6..30`).** `E_i[z] = a` for exactly `h/2`
rotations `i` and `E_i[z] = 0` for the other `h/2`; `min_i Var_i[z] = 2aL`
and `max_i Var_i[z] = 2aL + c_0 = V(L)`. (Structural reason for the two
values: `E_i[z] = (14/15)^2 W_i`, `W_i` the sum of `f` over the read cycle,
which is the full-cycle sum minus the missed arc plus one wrap pair; the
exact cancellation giving only the two values is not analysed here beyond
the finite check.)

**Proposition 5.2 (conditional; proved here).** *Assume, for every even `h`,
that `sum_k Var_i(B_k) <= C` for every rotation `i` (H-bvar) - the block
variance sum of the partition of Lemma 3.1, not the total variance - and
that `E_i[z]` is `a` for exactly `h/2` rotations and `0` for the other `h/2`
(H-mean). Then for the antipodal pair*
```
KL(q_x||q_g) >= sup_{0<=t<1/beta} [a t - log cosh(a t/2) - C t^2/(1-beta t)] ,
```
*which is at least `a^2/(4C) - O(1/L^2)`. With `C = kappa L + lambda` this
gives `c_anti` approaching `a^2/(4 kappa) = 347.04...`.*

*Proof.* `E_x[z] = a/2` and `E_g[z] = -a/2`, and `E_i[z]` is `a` or `0`, so
`E_i[z] - a/2 = +-a/2`. The block argument of Lemma 3.3 under `P_i` (the
blocks are consecutive read positions, so the same-class independence is the
one of Lemma 3.1 and the range bound is unchanged) gives
`E_i e^{-t(z-E_iz)} <= e^{C_i t^2/(1-beta t)}` with `C_i = sum_k Var_i(B_k)`,
which is at most `e^{C t^2/(1-beta t)}` by (H-bvar). Averaging over `i` and
using `(1/h)sum_i e^{t(E_iz-a/2)} = cosh(at/2)`:
`log E_x e^{-t(z-a/2)} <= log cosh(at/2) + C t^2/(1-beta t)`. With
`f = t(z+a)`: `E_x f = 3at/2` and `log E_g e^f = log E_x e^{-t(z-a)} <=
at/2 + log cosh(at/2) + C t^2/(1-beta t)` (the `+at` from `e^{tz+at}` and
the `-at/2` from `e^{-t(z-a/2)}e^{-at/2}` leave `+at/2`). Subtract. The quadratic bound
uses `log cosh(w) <= w^2/2` and optimizes `a t - (C + a^2/8)t^2`. `.`

(H-bvar) and (H-mean) are verified finite for `h = 6..30` but not proved for
all even `h`; (H-bvar) is tight at `h = 30` (some rotation reaches exactly
`kappa L + lambda`). It is strictly stronger than the total-variance bound
`Var_i[z] <= C`: the covariances between blocks of different classes can be
negative, and the verifier records rotations with
`sum_k Var_i(B_k) > Var_i[z]`. Without them the range bound
`Var_i[z] <= L R_0^2` only gives a constant below `1/4`. This is the sharpest
honest antipodal statement of this packet.

## 6. ZC, Definition P/V, benchmark budget

ZC pair `S_L = A^{L+5}C`, `g_L = A^{L+12}CA^{L-2}C`: the mean-difference route
is empty there, `E_S[z] = E_g[z] = 0` (consistent with the audited ZC interior
mean-blindness, o7interior Theorem 4); this note makes no ZC claim. No
certificate, verifier or selector is constructed, so no Definition P/V label
changes; Theorem 4.1 is a pairwise information bound, not a
`(P-sound)`/`(P-complete)` claim. At the benchmark budget: with the audited
`N* >= 10^{-8} L (t + ln L)` (`(X5)(4)`) and `C = 3 x 10^14` (`C_BL`),
`ln 19362 > 9` gives `N* >= 10^{-8} · 19362 · 12 > 2.3 x 10^{-3}` and
`C N* > 6.9 x 10^{11}` at `L = 19362`, `t = 3`, far above the pair-level test
counts of this note, so the pair result does not constrain the benchmark (as
in the o7klbound note).

## 7. What this does not give

The exact limit `lim L KL` is **not** determined: only
`max(1/4, 353.457...)/L <= KL <= 1.06 x 10^16/L` for `L >= 8000`. The
variance-aware constant is still far from the upper bound. A sharper route
would be a Freedman/self-normalized bound with the a.s. predictable variation
of the 16-state chain, or a direct expansion of the pair-count law; both stay
open. No shared `(P-sound)` certificate, no `B`-scaled separation lemma
uniform over truths and candidates, no all-`h` antipodal variance bound and
no general lower bound on `N*` is proved. `(O3)`, Lemma W in general,
`(H-cov)`, `(6.1)`, the pair form and O7/E27 remain **OPEN**. No claim is made
for any noise rate other than `1/20`, and no milestone is claimed.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_o7_variance.py` (exact, own code;
`--mutate` for semantic wrong variants). Blocks and pinned counts:
`[A] 16`, `[B] 69`, `[C] 5016`, `[D] 246`, `[E] 918`, `[F] 263`; total
`6528` checks, `9` mutations, about 4 s and well under 1.5 GB.

- `[A]` the substitution table, `a`, `c_0`, `R_0`, `kappa = G_2(AA)+G_3(AAA)`,
  `G_2(AA)+2G_3(AAA) = 2a`, `V' = (S_f+V)/2`.
- `[B]` the cyclic pair/triple multisets, `Var_x[z] = 2aL+c_0` at `L = 4..12`
  by the local sum, the closed form, `E_i[z] = a` and `Var_i[z] = V(L)` for
  every `i` at `L = 4..10`, brute force over all reads at `L = 4..6`, the
  exact pair-class ratio at `L = 3..5`, `S_f` and `V'`.
- `[C]` the partition at `L = 8..64`: covering, block sizes, even block
  count, same-class disjointness, `C_L <= kappa L + lambda`, the
  `4`-periodicity `C_{L+4} - C_L = 4 kappa`, and `C_L = V'(L)` at `L = 0 mod 4`.
- `[D]` the Bennett remainder coefficients `1/(m+2)! <= (1/2)3^{-m}`, the
  Hoelder/Bennett exponent inequality on the actual partition at sample `t`,
  the `t_0` closed form, and the certified lower/upper sandwich of the exact
  optimum (width `<= 1`) at `L = 8..79`.
- `[E]` `1/4 < a/8 < a/4`, `L g_L >= a/8` at `L = 8000`, `>= a/4` at
  `L = 12000`, monotonicity of the explicit bound at `8000..8149` and
  `12000..12149`, exact pins at `L = 5000, 19362, 38722, 100000`, and the
  limit bound.
- `[F]` the antipodal facts at `h = 6..30` (two-point `E_i`, sum `(h/2)a`,
  variance range), the `cosh` coefficient inequality `1/(2k)! <= 1/(2^k k!)`,
  and the conditional constant `a^2/(4 kappa) > 1/4`.
- mutations: `c_0` off by one, `R_0 = 57^2`, doubled mean, `kappa` without
  `G_3`, partition coefficient replaced by `V`, halved range, single-block
  partition, `beta = 2R_0`, collapsed antipodal variance; each is rejected in
  the named block.

## Ledger

**Question.** Does a variance-aware Bernstein/Bennett bound with the exact
variance of the `B = L` reversal-pair statistic raise the explicit constant
`c` in `KL(q_x||q_g) >= c/L` above the audited `1/4` (and what happens for the
antipodal family with a controlled `E_i[z]` fluctuation)? (O7/E27 refinement
recommended by the merged o7klbound audit, exactly `epsilon = 1/20`.)

**Result.** Yes for the `B = L` pair: `Var_x[z] = 2aL + c_0` exactly for every
`L >= 4`, and Bennett per block plus a two-class Hoelder step gives
`KL >= g_L` with `g_L = (D_L-C_L)^2/(C_L beta^2)`, `C_L <= kappa L + lambda`.
Explicitly `c >= a/8 = 353.457...` for all `L >= 8000`, `c >= a/4 =
706.914...` for all `L >= 12000`, and `liminf c >= a^2/kappa = 1388.169...`,
against the audited `1/4` (factor `5552.7...` at the limit). For the
antipodal family, `E_i[z]` is `a` or `0` (half each) and `Var_i[z]` lies in
`[2aL, 2aL+c_0]` for `h = 6..30` (verified finite); conditionally on the
all-`h` block-variance bound the same argument gives `c_anti -> a^2/(4kappa) =
347.04...`. The exact limit and the all-`h` block-variance bound stay open.

**Epistemic class.** Proved here: Lemma 2.1, Lemma 2.2, Lemma 3.1, Lemma 3.2
(second step), Lemma 3.3, Theorem 4.1, Corollary 4.2, Proposition 5.2
(conditional on (H-bvar)). Imported audited: `B = L` membership and
pair-class ratio (o7combined), `a` and the upper bound
`KL <= 1.06 x 10^16/L` (o7combined), the old `KL >= 1/(4L)`
(o7klbound), antipodal membership (o7interior), `C_BL`/`(X5)(4)`
(shared-verify-composition). Imported standard: Bennett, Hoelder,
Donsker-Varadhan. Verified finite: the antipodal facts at `h = 6..30`, the
partition and multisets at pinned `L`, brute-force variances at `L = 4..6`.
Computed exact: `c_0`, `kappa`, `lambda`, `beta`, the pins. Open:
(H-bvar) for all `h`, the exact limit, O7/E27.

**Assumptions.** The scope lock of issue #506 milestone 2 at exactly
`epsilon = 1/20`; Definition P/V; the repaired forms of the cited notes; no
new axiom/sorry/admit. (H-bvar) is an explicit hypothesis of Proposition 5.2,
not assumed silently.

**Evidence.** This note; [verify_506_x10_o7_variance.py](
verify_506_x10_o7_variance.py) (exact checks listed in §8); the audited
sources named in the header.

**Failed approaches.** The plain sub-Gaussian range bound (audited) loses a
factor of about `4.6 x 10^3` against the exact variance. A direct Freedman
bound needs an a.s. bound on the predictable variation of the 16-state chain,
which is about `7400` times its mean by the range bound and is not controlled
here. The exact-optimum value with the parity-only partition is slightly
below the block partition (the parity decomposition has coefficient `S_f`
instead of `V'`). For the antipodal family, `E_i[z]` is not constant in `i`,
so the `B = L` averaging step does not transfer directly; the exact two-point
mixture is what repairs it, and the all-`h` variance bound is missing.

**Recommended next packet.** An independent audit of this note. Then a
self-normalized (Freedman) refinement with a concentration bound for the
predictable variation, and the all-`h` antipodal variance bound (a finite case
analysis on the O(1) boundary configurations); every candidate should still
be checked against ZC and against Definition P/V at the benchmark budget.

**Branch and commit.** `research/506-s50-o7variance-20261223`, branched from
`origin/optimal-noisy` at `e08896f9` (`0aa2240a` merged before the push);
commits signed per `AGENTS.md`.

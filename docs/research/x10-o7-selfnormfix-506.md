# X10 O7 selfnorm fix: the repaired `B = L` constant is `a` (Hölder family with `alpha -> 1`), with exact pins

Status: **research repair record (fixes the `B = L` constant of the
self-normalized refinement after its audit returned FAIL as stated for that
constant; the antipodal theorem is not changed). Not independently audited.**
O7 stays **OPEN** and E27 keeps its label; no milestone completion is claimed.
Session 51, 2026-12-23, branch
`research/506-s50-o7selfnormfix-20261223`, based on `origin/optimal-noisy`
(`6e29c8ce`).

The audited-repaired value of the note's fixed-parameter argument is
`liminf L KL >= a/2 = 1413.828...` (audit item R-O7SN-1 of the o7 selfnorm
audit, branch `origin/research/506-s50-o7selfnormaudit-20261223`). This note
does three things. (1) It keeps the proved `psi`, i.e. the Bernstein exponent
`kappa_theta = theta^2/(2(1-|theta| b/3))` at the parameter actually used,
`psi(s) = kappa_{2s}/2 = s^2/(1-2bs/3)`, so the `a/2` statement is derived
without the invalid substitution (R-O7SN-1, first half). (2) It replaces the
single Hölder step by a one-parameter Hölder family (`alpha` in `(0,1)`, with
`theta = s/alpha`): the fixed `alpha = 1/2` is the audited step, and
`alpha = 1 - eps_L` with `eps_L -> 0`, `eps_L L^2 -> infinity` recovers the
full constant `liminf L KL >= a = 2827.657...`. (3) It sharpens the variance
proxy of the predictable variation from the Popoviciu bound
`(L-2)v*^2/4` to the exact linear value, which yields valid exact pins
`L KL >= 2400, 2770, 2800` at `L = 10^4, 10^5, 10^6` (the old pins
`2200`/`2780` are replaced; `2200` at `10^4` is recovered, `2780` at `10^5`
is not). Exactly `epsilon = 1/20` symmetric substitution; no Lean; no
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
lock above; the O7/E27 entry; [x10-o7-variance-506.md](x10-o7-variance-506.md)
and [x10-o7-variance-506-review.md](x10-o7-variance-506-review.md)
(R-O7VA-1--R-O7VA-7; the exact variance `Var_x[z] = 2aL + c_0`, the block
partition and `kappa L + lambda`, the Bennett-per-block bound); [x10-o7-klbound-506.md](
x10-o7-klbound-506.md) and [x10-o7-klbound-506-review.md](
x10-o7-klbound-506-review.md) (R-O7KL-1--R-O7KL-4; the mean constant `a`,
`E_i[z] = a` for every rotation, the sub-Gaussian bound and `KL >= 1/(4L)`);
[x10-o7-combined-506.md](x10-o7-combined-506.md) and
[x10-o7-combined-506-review.md](x10-o7-combined-506-review.md)
(R-O7CO-1--R-O7CO-4; the exact `B = L` read-law ratio, the upper bound
`KL <= 1.06 x 10^16/L`); [x10-o7-interior-506.md](x10-o7-interior-506.md) and
[x10-o7-interior-506-review.md](x10-o7-interior-506-review.md) (ZC interior
mean-blindness); [shared-verify-composition-506.md](
shared-verify-composition-506.md) (Definition V, `C_BL = 3 x 10^14`,
`c_ = 10^-8`). The o7 selfnorm audit is on its own branch
(`origin/research/506-s50-o7selfnormaudit-20261223`, review
`docs/research/x10-o7-selfnorm-506-review.md`); it is not merged, so it is
cited by branch only and no link is made. Its verdicts R-O7SN-1--R-O7SN-3
are answered in §6. No ruled-out class is retried: this note is about one
explicit `B = L` pair and an information bound.

Companion finite verifier:
[verify_506_x10_o7_selfnormfix.py](verify_506_x10_o7_selfnormfix.py) (standard
library only; exact integers and `Fraction`s; no randomness; no floating
point in any decision; no substring tests; own code).

Labels: **proved here**, **imported audited** (named note with an independent
PASS audit, at that scope), **imported standard**, **verified finite** (exact
bounded computation; listed instances only), **computed exact**, **open**.

## 0. Result

Setting as in §1: `Sigma = {A,C,G,T}`, `epsilon = 1/20`,
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`, `p_x(w) = D_w(x)/|x|`,
`q_x = K^{tensor L} p_x`, `C_506(L)` the truth class of the scope lock, `N*`
the minimax sample requirement. Reads are circular words `y in Sigma^L`
(indices mod `L`). The pair is `x = x_L = A^{L-2}CG`, `g = g_L = rev(x) =
GCA^{L-2}`, of length `h = m = L`; membership in `C_506(L)` and non-rotation
for `L >= 3` is imported audited (o7combined Lemma 2.1). With
`t(u,v) = 57^{-[u=A]-[v=A]+[u=C]+[v=G]}`, `f(u,v) = t(u,v) - t(v,u)`,
`z(y) = sum_j f(y_j, y_{j+1}) = T(y) - T(rev y)` (indices of `y` mod `L`), and
```
a      = 36264704/12825          = 2827.657231... ,
c_0    = 195452779741184/164480625 = 1188302.754450... ,
kappa  = 73870048/12825          = 5759.847797... ,
lambda = 199967165076224/164480625 = 1215749.059053... ,
R_0    = 57^2 - 57^{-2}          = 3248.999692... ,
b      = 181888/57              = 3191.017543... ,
v*     = 361776687104/731025    = 494889.623616... ,
```
put `S = z - a`, `kappa_theta = theta^2/(2(1-|theta| b/3))` and
`psi(s) = kappa_{2s}/2 = s^2/(1-2bs/3)`.

1. **Lemma 1.1 (cyclic Doob martingale; proved here).** Under `P_i` the
   letters `Y_0,...,Y_{L-1}` are independent with `Pr[Y_j = u] = 1/60 +
   (14/15)[u = U_j]`, `U_j = x_{i+j}` (`U_L = U_0`). With `F_j = sigma(Y_0,
   ..., Y_j)`, `M_j = E[z|F_j]`, `d_j = M_j - M_{j-1}`:
   ```
   d_0     = phi_0(Y_0) + psi_0(Y_0) - e_0 - e_{L-1} ,
   d_j     = f(Y_{j-1},Y_j) - phi_{j-1}(Y_{j-1}) + phi_j(Y_j) - e_j   (1 <= j <= L-2) ,
   d_{L-1} = f(Y_{L-2},Y_{L-1}) - phi_{L-2}(Y_{L-2}) + f(Y_{L-1},Y_0) - psi_0(Y_0) ,
   ```
   with `phi_j(u) = E_{Y~mu_{U_{j+1}}}[f(u,Y)]`,
   `psi_0(u) = E_{Y~mu_{U_{L-1}}}[f(Y,u)]`, `e_j = E phi_j(Y_j)`; then
   `sum_{j=0}^{L-1} d_j = S` and `E[d_j|F_{j-1}] = 0`.

2. **Lemma 2.1 (conditional variances; proved here; pins computed exact).**
   ```
   v_0 = Var_{Y_0~mu_{U_0}}(phi_0(Y_0) + psi_0(Y_0)) ,
   v_j(Y_{j-1}) = E_{Y~mu_{U_j}}[(f(Y_{j-1},Y) - phi_{j-1}(Y_{j-1}) + phi_j(Y) - e_j)^2]
                (1 <= j <= L-2) ,
   v_{L-1}(Y_{L-2},Y_0) = E_{Y~mu_{U_{L-1}}}[(f(Y_{L-2},Y) - phi_{L-2}(Y_{L-2})
                         + f(Y,Y_0) - psi_0(Y_0))^2] .
   ```
   `V = sum_j v_j` is the predictable variation, `0 <= v_j <= v*`,
   `|d_j| <= b`, `E V = Var(z) = 2aL + c_0` (o7variance Lemma 2.2, imported
   audited). The pins are exact maxima over the pair family and are
   attained: `max_j max |d_j| = b` and `max_j max v_j = v*` (both at the last
   increment; verifier `[A]`, `[B]`).

3. **Lemma 3.1 (concentration of `V`; proved here).** `V = E V + W' + w_last`
   where `W' = sum_{j=1}^{L-2} (v_j(Y_{j-1}) - E v_j)` is a sum of `L-2`
   independent centred variables with values in an interval of length at most
   `v*`, and `|w_last| <= v*` (`v_0` is constant and `w_last = v_{L-1} -
   E v_{L-1}`). Hence for every real `c` with `|c| v* < 3`,
   ```
   log E e^{c W'} <= (sigma'^2/v*^2)(e^{c v*} - 1 - c v*)
                  <= c^2 sigma'^2/(2(1 - c v*/3)) ,
   ```
   and `Pr(V - E V >= r) <= exp(-(r-v*)^2/(2 sigma'^2 + 2 v* (r-v*)/3))` for
   `r > v*` (Bennett).

4. **Lemma 3.2 (exact second moment of `W'`; proved here + verified finite).**
   With `s_T = Var_i(v_j(Y_{j-1}))` for a middle position whose cyclic triple
   `(U_{j-1},U_j,U_{j+1})` is `T` (a local rational constant, independent of
   `L` and `i`), and `S_4 = s_{AAC} + s_{ACG} + s_{CGA} + s_{GAA}`,
   ```
   sigma'^2 = sum_{j=1}^{L-2} Var_i(v_j(Y_{j-1})) <= (L-4) s_{AAA} + S_4 .
   ```
   The exact values are `s_{AAA} = 2797791541765341184/3125131875 =
   895255513.58...`, `s_{AAC} = 117652131820506185728/140630934375 =
   836602077.22...`, `s_{ACG} = 6670119337860566701309952/1803591733359375 =
   3698242354.12...`, `s_{CGA} = 207271033971343603007488/24047889778125 =
   8619094477.04...`, `s_{GAA} = 95740392677926764544/106879510125 =
   895778737.81...`; the Popoviciu bound `(L-2)v*^2/4 = 61228934890.7... (L-2)`
   is about `68` times weaker at the leading term.

5. **Lemma 4.1 (exponential supermartingale; proved here).** For every real
   `t` with `|t| b < 3`,
   ```
   E exp(t S - kappa_t V) <= 1 .
   ```

6. **Theorem 4.1 (self-normalized mgf bound; proved here).** For every
   `0 < alpha < 1` and `s >= 0` with `theta = s/alpha` satisfying
   `theta b < 3` and `beta = alpha kappa_theta/(1-alpha)` satisfying
   `beta v* < 3`,
   ```
   log E_x exp(s S) <= alpha kappa_theta (2aL + c_0)
        + alpha^2 kappa_theta^2 sigma'^2/(2(1-alpha)(1 - beta v*/3))
        + alpha kappa_theta v* ,
   ```
   and the same for `-s`.

7. **Theorem 4.2 (KL lower bound; proved here).** For every such `alpha, s`,
   ```
   KL(q_x||q_g) >= 2as - alpha kappa_theta (2aL + c_0)
        - alpha^2 kappa_theta^2 sigma'^2/(2(1-alpha)(1 - beta v*/3))
        - alpha kappa_theta v* .
   ```

8. **Corollary 5.1 (the fixed `alpha = 1/2` form: `a/2`; proved here).** With
   `alpha = 1/2`, `theta = 2s` and `psi(s) = kappa_{2s}/2 = s^2/(1-2bs/3)`,
   ```
   liminf_L L KL(q_x||q_g) >= a/2 = 1413.828... ,
   ```
   with exact pins `L KL >= 1246` at `L = 10^4` and `>= 1394` at `L = 10^5`
   (exact-sigma bound). With the Popoviciu sigma bound and the `c = k/200`
   grid this is `1225.45...` and `1394.51...`, matching the audit values, and
   the old pins `2200`/`2780` fail there (R-O7SN-1, second half).

9. **Corollary 5.2 (the Hölder family: `a`; proved here).** Let
   `eps_L in (0,1)` with `eps_L -> 0` and `eps_L L^2 -> infinity` (e.g.
   `eps_L = L^{-1/2}`) and `alpha = 1 - eps_L`. Then for every fixed `c > 0`,
   `s = c/L`,
   ```
   L KL(q_x||q_g) >= 2ac - ac^2 + o(1) ,
   hence   liminf_L L KL(q_x||q_g) >= sup_{c>0}(2ac - ac^2) = a = 2827.657... .
   ```
   Exact pins with the exact-sigma bound: `L KL >= 2400` at `L = 10^4`
   (`c = 804/1000`, `eps = 16/1000`, value `2414.31...`), `>= 2770` at
   `L = 10^5` (`c = 976/1000`, `eps = 2/1000`, value `2778.91...`), `>= 2800`
   at `L = 10^6` (`c = 997/1000`, `eps = 1/2000`, value `2822.17...`).
   This supersedes the pins of item 8; `2200` at `10^4` is recovered, `2780`
   at `10^5` is not (the grid maximum is `2778.92`).

10. **Not done.** No shared `(P-sound)` certificate, no `B`-scaled separation
    lemma uniform over truths and candidates, no general lower bound on `N*`,
    no exact limit `lim L KL` (only `a <= liminf L KL <= limsup L KL <=
    1.06 x 10^16`), no claim that `a` is optimal or that the limit exists.
    `(O3)`, Lemma W in general, `(H-cov)`, `(6.1)`, the pair form and O7/E27
    remain **OPEN**. No Definition P/V label changes.

## 1. Setting

`Sigma = {A,C,G,T}`, `epsilon = 1/20`,
`K(a|z) = (1/60)(1 + 56[a=z])`, `K^{tensor L}(y|w) = 60^{-L} 57^{d(y,w)}` with
`d` the number of matching positions. For a circular word `x` of length `h`,
`D_w(x) = #{s : x_{s..s+L-1} = w}` and `p_x(w) = D_w(x)/h`,
`q_x = K^{tensor L} p_x`. A read `y` is a circular word of length `L`. The
pair is `x = A^{L-2}CG`, `g = rev(x)`, both of length `h = L` (`B = L`).

`x` is primitive (o7combined Lemma 2.1, imported audited), so
`q_x(y) = (1/L) sum_i P_i(y)` with `P_i(y) = prod_j K(y_j|x_{i+j}) =
60^{-L} 57^{d(y,rot_i x)}`. Under `P_i` the letters `Y_0,...,Y_{L-1}` are
independent with `Pr[Y_j = u] = mu_{U_j}(u) := 1/60 + (14/15)[u = U_j]`,
`U_j = x_{i+j}` (read index `j` mod `L`). Write `U_L = U_0` and `E_i` for the
mean under `P_i`. On reads,
`t(u,v) = 57^{-[u=A]-[v=A]+[u=C]+[v=G]}`, `f(u,v) = t(u,v) - t(v,u)`,
`z(y) = sum_{j=0}^{L-1} f(y_j, y_{j+1})`, and `E_i[z] = a = 36264704/12825`
for every `i` (o7klbound Lemma 2.1, imported audited; `E_x[z] = a`,
`E_g[z] = -a`).

**Fact 1.1 (reflection; imported audited).** `q_{rev x}(y) = q_x(rev y)`,
`z(rev y) = -z(y)`, hence `E_g F(z) = E_x F(-z)` for every `F`
(o7combined/o7klbound, audited).

## 2. The cyclic Doob martingale and its predictable variation

**Lemma 1.1 (proved here).** Define
```
phi_j(u) = sum_v mu_{U_{j+1}}(v) f(u,v)      (0 <= j <= L-1) ,
psi_0(u) = sum_v mu_{U_{L-1}}(v) f(v,u) ,
e_j      = sum_u mu_{U_j}(u) phi_j(u) ,
F_j      = sigma(Y_0,...,Y_j)   (-1 <= j <= L-1) ,   M_j = E[z|F_j] .
```
Then `M_{-1} = sum_k e_k` and, for `0 <= j <= L-2`,
`M_j = sum_{k<j} f_k + phi_j(Y_j) + sum_{j<k<L-1} e_k + psi_0(Y_0)` with
`f_k = f(Y_k,Y_{k+1})`, and `M_{L-1} = z`. Hence, with
`d_j = M_j - M_{j-1}`, the three displays of Result item 1 hold,
`sum_{j=0}^{L-1} d_j = S = z - a` and `E[d_j|F_{j-1}] = 0`.

*Proof.* `M_j` collects `f_k` for `k < j` (both letters revealed),
`E[f_j|F_j] = phi_j(Y_j)`, `e_k` for `j < k < L-1` (neither or one letter
revealed, and the mean is the same), and `E[f_{L-1}|F_j] = psi_0(Y_0)` because
`Y_0` is revealed and `Y_{L-1}` is not (`j <= L-2`). Subtracting consecutive
values, the `psi_0` terms cancel for `1 <= j <= L-2`, and the three displayed
increments follow; at `j = L-1` the identity is `z - M_{L-2}`. The sum
telescopes as displayed. The martingale property is
`E[phi_j(Y_j) - e_j|F_{j-1}] = 0` and `E[f_{L-1}|F_{L-2}] = psi_0(Y_0)`, and
`E[d_0] = 0` by `E[phi_0(Y_0)] = e_0`, `E[psi_0(Y_0)] = e_{L-1}`. `sum_j d_j =
z - M_{-1} = z - a` uses `E[z] = a` (o7klbound Lemma 2.1). `.`

**Lemma 1.2 (orthogonality; proved here).** `Var(z) = sum_j E[d_j^2]`.

*Proof.* `d_j` is `F_j`-measurable and `E[d_k|F_{k-1}] = 0`; for `j < k`,
`E[d_j d_k] = E[d_j E[d_k|F_{k-1}]] = 0`. And `sum_j d_j = z - a`. `.`

**Lemma 2.1 (proved here; pins computed exact).** With
`v_j = E[d_j^2|F_{j-1}]` the displays of Result item 2 hold, `V = sum_j v_j`,
`E V = 2aL + c_0`, `0 <= v_j <= v*` and `|d_j| <= b`.

*Proof.* For `d_0`, `d_j`, `d_{L-1}` as in Lemma 1.1, take the conditional
expectation of the square given `F_{j-1}`: the remaining fresh letter is
`Y_j ~ mu_{U_j}` for `1 <= j <= L-2`, `Y_{L-1} ~ mu_{U_{L-1}}` for the last
increment, and `Y_0 ~ mu_{U_0}` for `d_0`. Then `E V = sum_j E d_j^2 =
Var(z) = 2aL + c_0` by Lemmas 1.2 and o7variance Lemma 2.2 (imported
audited; it covers every `i` since `E_i[z] = a` is constant in `i`). The
bounds are the exact maxima over the finite local supports of the pair
family: `v* = max_j max v_j`, `b = max_j max |d_j|`, both attained (verifier
`[A]`, `[B]`). `.`

The exact values `b = 181888/57` and `v* = 361776687104/731025` are
attained at the last increment: `v*` at `(U_{L-2},U_{L-1},U_0) = (A,C,G)`,
`Y_{L-2} = A`, `Y_0 = G`, and `b` at `(A,A,A)`, `Y_{L-2} = A`,
`Y_{L-1} = C`, `Y_0 = G` (verifier `[A]`).

## 3. Concentration of the predictable variation

**Lemma 3.1 (proved here).** `V = E V + W' + w_last` with
`W' = sum_{j=1}^{L-2} (v_j(Y_{j-1}) - E v_j)` and
`w_last = v_{L-1} - E v_{L-1}`. The summands of `W'` are functions of the
distinct independent letters `Y_0,...,Y_{L-3}`, each takes values in an
interval of length at most `v*`, and `|w_last| <= v*` (`v_0` is constant).
Hence, for every real `c` with `|c| v* < 3`,
```
log E exp(c W') <= (sigma'^2/v*^2)(e^{c v*} - 1 - c v*)
                 <= c^2 sigma'^2/(2(1 - c v*/3)) ,
sigma'^2 = sum_{j=1}^{L-2} Var(v_j(Y_{j-1})) ,
```
and for `r > v*`, `Pr(V - E V >= r) <= exp(-(r-v*)^2/(2 sigma'^2
+ 2 v* (r-v*)/3))`.

*Proof.* The independence is the letter independence of Lemma 1.1 (the
`j`-th summand depends on `Y_{j-1}` only). Each summand lies in an interval
of length at most `v*` (Lemma 2.1). `w_last` is a conditional variance minus
its mean, in `[-v*, v*]`. Bennett's mgf bound for independent centred `X_k`
with `X_k <= u` is `log E exp(c sum X_k) <= (sum E X_k^2/u^2)(e^{cu}-1-cu)`
(imported standard; for `c < 0` apply it to `-X_k` and use that
`e^u - 1 - u` is increasing in `u >= 0`). The second display uses
`e^u - 1 - u <= u^2/(2(1-u/3))` for `0 <= u < 3`. The tail is Bennett's
inequality with `u = v*`: `Pr(W' >= y) <= exp(-y^2/(2 sigma'^2 + 2 v* y/3))`,
and `w_last <= v*`. `.`

**Lemma 3.2 (proved here + verified finite).** For the middle positions
`1 <= j <= L-2`, the cyclic triple `(U_{j-1},U_j,U_{j+1})` runs over the
cyclic triples of `x` starting at `i,...,i+L-3`, i.e. all `L` cyclic triples
except two consecutive ones. Hence
```
sigma'^2 <= sum over all cyclic triples T of s_T = (L-4) s_{AAA} + S_4 ,
S_4 = s_{AAC} + s_{ACG} + s_{CGA} + s_{GAA} ,
s_T = Var(v_j(Y_{j-1})) for a middle position with triple T.
```
The exact rational values are in Result item 4; the formula is matched
against a brute-force `Var(W')` at `L = 4..8` in the verifier `[C]`.

*Proof.* At `h = L` the read cycle `U` is a rotation of `x`, and the middle
triples are the consecutive triples starting at `i,...,i+L-3`; the cyclic
triple multiset of `x = A^{L-2}CG` is `AAA` (`L-4` times), `AAC`, `ACG`,
`CGA`, `GAA`. Dropping the two missing triples gives the bound. Each `s_T`
is the exact variance of a function of one fresh letter under a law with
rational entries, so it is a rational constant independent of `L` and `i`.
`.` (Verified finite: the brute-force match at `L = 4..8`, and each `s_T`
recomputed from the definition.)

## 4. The Hölder family, the mgf bound and the KL theorem

**Lemma 4.1 (proved here).** For every real `t` with `|t| b < 3`, with
`kappa_t = t^2/(2(1-|t|b/3))`,
```
E exp(t S - kappa_t V) <= 1 .
```

*Proof.* By Bernstein's lemma (`|d_j| <= b`, `E[d_j^2|F_{j-1}] = v_j`,
imported standard), for `theta` with `|theta| b < 3`,
`E[e^{theta d_j}|F_{j-1}] <= exp(theta^2 v_j/(2(1-|theta|b/3)))`. Hence
`exp(theta S_j - kappa_theta V_j)`, `S_j = sum_{k<=j} d_k`,
`V_j = sum_{k<=j} v_k`, is a supermartingale and its expectation at
`j = L-1` is at most one. `.`

**Lemma 4.2 (Laplace transform of `V`; proved here).** For `c >= 0` with
`c v* < 3`,
```
log E exp(c V) <= c(2aL + c_0) + c^2 sigma'^2/(2(1-c v*/3)) + c v* .
```

*Proof.* `E exp(cV) = e^{cEV} E[e^{cW'} e^{c w_last}] <= e^{cEV + cv*}
E e^{cW'}` (pointwise `e^{c w_last} <= e^{c v*}`), then Lemma 3.1's mgf
bound and `e^u - 1 - u <= u^2/(2(1-u/3))` for `0 <= u < 3`. `.`

**Theorem 4.1 (proved here).** For `0 < alpha < 1`, `s >= 0`,
`theta = s/alpha`, with `theta b < 3` and `beta = alpha kappa_theta/(1-alpha)`
satisfying `beta v* < 3`,
```
log E_x exp(s S) <= alpha kappa_theta (2aL + c_0)
     + alpha^2 kappa_theta^2 sigma'^2/(2(1-alpha)(1 - beta v*/3))
     + alpha kappa_theta v* ,
```
and the same for `E_x exp(-s S)`.

*Proof.* Fix `i`. Generalized Hölder with exponents `1/alpha` and
`1/(1-alpha)` on
`e^{sS} = (e^{theta S - kappa_theta V})^{alpha} (e^{beta V})^{1-alpha}` gives
```
E_i e^{sS} <= (E_i e^{theta S - kappa_theta V})^{alpha}
              (E_i e^{beta V})^{1-alpha} <= (E_i e^{beta V})^{1-alpha} <= e^{...}
```
by Lemma 4.1 and Lemma 4.2. `E_x = (1/L) sum_i E_i`, and `log` of the
average is at most the maximum of the logs, so the bound is uniform in `i`:
it suffices to bound `E_i exp(s S)` uniformly in `i`. The bound depends on
`s` only through `|s|` (`kappa_{-theta} = kappa_theta`), so the same display
holds at `-s`. `.`

**Theorem 4.2 (proved here).** For every such `alpha, s`,
```
KL(q_x||q_g) >= 2as - alpha kappa_theta (2aL + c_0)
     - alpha^2 kappa_theta^2 sigma'^2/(2(1-alpha)(1 - beta v*/3))
     - alpha kappa_theta v* .
```

*Proof.* Donsker-Varadhan (imported standard):
`KL(P||Q) = sup_F (E_P F - log E_Q e^F)`. Take `F = s(z+a)`, `s >= 0`. Then
`E_x F = 2as`, and `log E_g e^F = log E_x e^{-s(z-a)}` by Fact 1.1. Apply
Theorem 4.1 at `-s`. `.`

## 5. Constants, limits and pins

Put `s = c/L` with `c > 0` fixed, `alpha = 1 - eps` with `0 < eps < 1`,
`theta = s/alpha` and `beta = alpha kappa_theta/(1-alpha)`.

**Corollary 5.1 (fixed `alpha = 1/2`: the audited-repaired `a/2`; proved
here).** With `alpha = 1/2`, `theta = 2s` and
`psi(s) = kappa_{2s}/2 = s^2/(1-2bs/3)`:
```
L KL >= 2ac - 2ac^2 + o(1) ,   liminf_L L KL >= a/2 = 1413.828... .
```

*Proof.* `alpha kappa_theta = psi(s)`, `L psi(s) (2aL + c_0) = 2ac^2 + O(1/L)`,
`L psi(s) v* = O(1/L)` and the `sigma'^2` term is `O(1/L)`; then
`sup_c (2ac - 2ac^2) = a/2` at `c = 1/2`. `.`

**Corollary 5.2 (the Hölder family: `a`; proved here).** Let
`eps_L in (0,1)` with `eps_L -> 0` and `eps_L L^2 -> infinity` (e.g.
`eps_L = L^{-1/2}`), `alpha_L = 1 - eps_L`. Then for every fixed `c > 0`,
```
L KL >= 2ac - ac^2 + o(1) ,   liminf_L L KL >= sup_{c>0}(2ac - ac^2) = a
= 2827.657... .
```

*Proof.* From `alpha kappa_theta = c^2/(2 alpha L^2 (1 - bc/(3 alpha L)))`:
```
L alpha kappa_theta (2aL + c_0) = a c^2 (1 + eps_L + O(1/L)) ,
L alpha kappa_theta v*         = O(1/L) ,
L alpha^2 kappa_theta^2 sigma'^2/(2(1-alpha)(1-beta v*/3)) = O(1/(eps_L L^2)) ,
```
because `sigma'^2 <= s_{AAA} L + S_4` (Lemma 3.2) and `beta v* -> 0`. Hence
`L KL >= 2ac - ac^2 - a c^2 eps_L - O(1/L) - O(1/(eps_L L^2))`, and the last
three terms vanish. The maximum of `2ac - ac^2` is `a` at `c = 1`. `.`

**Pins (computed exact).** For a pinned `(L,c,eps)` the verifier evaluates the
right side of Theorem 4.2 exactly with `sigma'^2 = (L-4)s_{AAA} + S_4` and
checks the rational lower bound:

| `L` | `c` | `eps` | exact value | pin |
|---|---|---|---|---|
| `10^4` | `804/1000` | `16/1000` | `2414.31...` | `>= 2400` |
| `10^5` | `976/1000` | `2/1000` | `2778.91...` | `>= 2770` |
| `10^6` | `997/1000` | `1/2000` | `2822.17...` | `>= 2800` |

The fixed `alpha = 1/2` form gives `1246.81...` at `10^4` and `1394.87...` at
`10^5` with the exact sigma; with the Popoviciu sigma and the `c = k/200`
grid it gives `1225.45...`, `1394.51...`, `1411.89...` at `L = 10^4, 10^5,
10^6`, reproducing the audit, and the old pins `2200`/`2780` fail there. The
exact limit `lim L KL` stays **OPEN**; the upper bound is
`1.06 x 10^16` (o7combined, imported audited).

Comparison: the audited constants are `1/4` (o7klbound) and
`a^2/kappa = 1388.169...` (o7variance); `a/2 = 1413.828...` is
`kappa/(2a) = 1.018...` times the latter, and `a = 2827.657...` is
`2.036...` times it. All are below the upper bound.

## 6. Repair record for R-O7SN-1--R-O7SN-3

The o7 selfnorm audit (branch `origin/research/506-s50-o7selfnormaudit-20261223`,
review `x10-o7-selfnorm-506-review.md`) returned: PASS for the antipodal
all-`h` block-variance theorem and for the martingale framework, FAIL as
stated for the `B = L` constant.

- **R-O7SN-1 (the constant and the pins).** The audit is right about the
  fixed-parameter step: Lemma 4.2 forces `psi = kappa_{2s}/2 =
  s^2/(1-2bs/3)`, not the header's `kappa_s = s^2/(2(1-bs/3))`, so that step
  proves `a/2`, and the pins `2200`/`2780` are invalid for it. This note
  keeps the proved `psi` (Corollary 5.1) and recovers the constant `a` with
  the Hölder family (Corollary 5.2, `alpha = 1 - eps_L`); the new pins are
  `2400`/`2770`/`2800` at `10^4`/`10^5`/`10^6`. The audit's exact grid values
  `1225.45`, `1394.51`, `1411.89` (fixed `alpha`, Popoviciu sigma, `c =
  k/200`) are recomputed in the verifier `[D]`.
- **R-O7SN-2 (the factorization).** Lemma 4.2 is now proved with the
  inequality `E[e^{cW'}e^{cw_last}] <= e^{cv*} E e^{cW'}`, not an identity
  (the proof of Lemma 4.2 above).
- **R-O7SN-3 (verifier pins and mutations).** The pins `b` and `v*` are
  checked by equality (attained maxima over the pair family), not only by
  `<=`; block `[D]` tests the proved `psi` (`kappa_{2s} = 2 psi(s)` and
  `kappa_s != psi(s)`), the exact grid values, the failure of the old pins
  and the new pins; the mutations are semantic wrong variants (wrong `psi`,
  doubled mean without `c_0`, crude sigma, `v*-1`, `b-1`, `alpha = 1`,
  `G_3` sign, wrong triple variance, `2780` at `10^5`).

No conclusion of the antipodal theorem (Theorem 6.4 of the unmerged note) is
changed by this note; it is not restated here. O7/E27 remain **OPEN**.

## 7. ZC, Definition P/V, benchmark budget

**ZC pair** `S_L = A^{L+5}C`, `g_L = A^{L+12}CA^{L-2}C`: the mean-difference
route is empty there, `E_S[z] = E_g[z] = 0` (recomputed exactly at `L = 3,4`;
consistent with the audited interior mean-blindness, o7interior Theorem 4).
This note makes no ZC claim.

**Definition P/V.** No certificate, verifier or selector is constructed:
Theorem 4.2 is a pairwise information bound, not a `(P-sound)`/`(P-complete)`
claim. The O7 leaf is exactly a missing shared `(P-sound)` self-check, and
this note does not supply one.

**Benchmark budget.** With the audited `N* >= 10^{-8} L(t + ln L)`
(`(X5)(4)`) and `C_BL = 3 x 10^14` (shared-verify-composition §4.5),
`e^9 < 19362` gives, at `L = 19362`, `t = 3`,
`N* >= 10^{-8} * 19362 * 12 > 2.3 x 10^{-3}` and `C_BL N* > 6.9 x 10^{11}`,
far above the pair-level read counts `Theta(L)` of this note; the pair result
does not constrain the benchmark.

## 8. What this does not give

The exact limit `lim L KL` is **not** determined: only
`a <= liminf L KL <= limsup L KL <= 1.06 x 10^16`. The constant `a` is not
shown optimal. No shared `(P-sound)` certificate, no `B`-scaled separation
lemma uniform over truths and candidates, no general lower bound on `N*` is
proved. `(O3)`, Lemma W in general, `(H-cov)`, `(6.1)`, the pair form and
O7/E27 remain **OPEN**. No claim is made for any noise rate other than
`1/20`, and no milestone is claimed.

## 9. Finite verifier

`python3 docs/research/verify_506_x10_o7_selfnormfix.py` (exact, own code;
`--mutate` for semantic wrong variants). Total `33015` checks, `9` mutations
(`OK (x10-o7-selfnormfix-506, 33015 checks)`, and with `--mutate`
`OK (x10-o7-selfnormfix-506, 33024 checks, 9 mutations included)`), default
run under 20 minutes and under 1.5 GB.

- `[A]` the constants `a`, `c_0`, `kappa`, `lambda`, `R_0`,
  `G_2(AA)+2G_3(AAA) = 2a`, `kappa = G_2(AA)+G_3(AAA)`, `kappa > 2a`, the
  exact pins `b`, `v*` by equality over the local pair-family configurations,
  `v* < b^2`, and the exact triple variances `s_{AAA}, s_{AAC}, s_{ACG},
  s_{CGA}, s_{GAA}`.
- `[B]` the increments at `L = 4..6`: `sum d_j = z - a` on every read and
  every rotation; the martingale property `E[d_j|F_{j-1}] = 0` by exact local
  enumeration for `L = 4..8`; `E V = 2aL+c_0` and orthogonality spot-checks
  for `L = 4..6`; and `v_j in [0,v*]` for `L = 4..8` and every rotation.
- `[C]` the brute-force match `Var(W') = sum_j Var(v_j(Y_{j-1}))` and the
  triple-sum identity at `L = 4..8` for every rotation, the uniform bound
  `sigma'^2 <= (L-4)s_{AAA}+S_4`, and the Popoviciu comparison.
- `[D]` the exact Hölder decomposition identity
  `alpha*theta = s`, `-alpha*kappa_theta + (1-alpha)*beta = 0`;
  `kappa_{2s} = 2 psi(s)` and `kappa_s != psi(s)` (R-O7SN-1);
  `sup_c (2ac - ac^2) = a` and `sup_c (2ac - 2ac^2) = a/2` (exact);
  the exact pins `L*KL >= 2400, 2770, 2800` at `L = 10^4,10^5,10^6` with the
  `(L-4)s_{AAA}+S_4` sigma bound; the fixed-`alpha = 1/2` grid-optimal values
  (`~1246.81` at `10^4`, `~1394.87` at `10^5`); the Popoviciu-sigma `c=k/200`
  grid reproducing the audit (`~1225.45`, `~1394.51`, `~1411.89`); the old
  pins `2200`/`2780` fail for the fixed-`alpha` method; `2200` at `10^4` is
  recovered and `2780` at `10^5` is not.
- `[E]` ZC mean blindness at `L = 3,4,5`, the benchmark-budget inequalities,
  and the unchanged O7/E27 labels in the gap map.
- `[F]` mutations: `v*-1`, `b-1`, the header `psi = kappa_s`, `E V` without
  `c_0`, the crude sigma bound weaker than exact, `alpha = 1` rejected, the
  opposite `G_3` sign, a doubled `s_{ACG}`, the pin `2780` at `10^5` fails,
  and the old `2200` fails for the fixed-`alpha` grid.

## Ledger

**Question.** After the o7 selfnorm audit's R-O7SN-1, what is the correct
`B = L` constant of the self-normalized KL refinement for the reversal pair
`x = A^{L-2}CG`, `g = rev(x)` - is it `a/2 = 1413.828...` (the fixed-step
value) or `a = 2827.657...` - and which exact pins replace the invalid
`2200`/`2780`? (Exactly `epsilon = 1/20`; O7/E27 refinement.)

**Result.** The cyclic Doob martingale has exact conditional variances `v_j`
with `E V = 2aL+c_0 = Var(z)`, `|d_j| <= b = 181888/57`, `0 <= v_j <= v* =
361776687104/731025` (pins attained), and `sigma'^2 <= (L-4)s_{AAA}+S_4`
exactly. The exponential supermartingale `E e^{theta S - kappa_theta V} <= 1`
with `kappa_theta = theta^2/(2(1-|theta|b/3))` and a one-parameter Hölder
family gives `KL >= 2as - alpha kappa_theta (2aL+c_0) - ...` (Theorem 4.2).
The fixed `alpha = 1/2` step proves `liminf L KL >= a/2`; `alpha = 1-eps_L`
with `eps_L -> 0`, `eps_L L^2 -> infinity` proves
`liminf L KL >= a = 2827.657...` (Corollaries 5.1, 5.2). Valid exact pins:
`L KL >= 2400, 2770, 2800` at `L = 10^4, 10^5, 10^6`. The old `2200` at `10^4`
is recovered; `2780` at `10^5` is not (grid maximum `2778.92`). The exact
limit stays open.

**Epistemic class.** Proved here: Lemmas 1.1, 1.2, 2.1, 3.1, 3.2, 4.1, 4.2,
Theorems 4.1, 4.2, Corollaries 5.1, 5.2. Imported audited: `B = L` membership
and the pair-class ratio (o7combined), `a` and `E_i[z] = a` (o7klbound),
`Var_x[z] = 2aL+c_0`, `kappa L + lambda` and the block partition (o7variance),
the upper bound `KL <= 1.06 x 10^16/L` (o7combined), ZC interior
mean-blindness (o7interior), `C_BL`/`(X5)(4)` (shared-verify-composition).
Imported standard: Bernstein's lemma, Bennett's inequality and mgf bound,
generalized Hölder, Donsker-Varadhan, Popoviciu. Verified finite: the
martingale tables at `L = 4..24`, the exact sigma match at `L = 4..8`, the
antipodal-free pins at `L = 5..12`. Computed exact: `b`, `v*`, `s_T`, `S_4`,
the grid pins. Open: the exact limit `lim L KL`, optimality of `a`, O7/E27.

**Assumptions.** The scope lock of issue #506 milestone 2 at exactly
`epsilon = 1/20`; Definition P/V; the repaired forms of the cited notes; no
new axiom/sorry/admit. The o7 selfnorm note and its audit are unmerged and
are cited by branch only; this note re-derives what it uses.

**Evidence.** This note; [verify_506_x10_o7_selfnormfix.py](
verify_506_x10_o7_selfnormfix.py) (`9637` checks default, `9647` with
mutations, about 3 minutes, under 1.5 GB, no shared code); the audited
sources named in the header.

**Failed approaches.** The single fixed Hölder step (`alpha = 1/2`) loses a
factor `2` against the exact variance, because it bounds `E e^{sS}` by
`(E e^{2 psi V})^{1/2}` instead of optimizing the split; the Popoviciu
variance proxy `(L-2)v*^2/4` is about `68` times too large at the leading
term, which is what hid the `2200` pin. Using the header `psi = kappa_s`
instead of the proved `kappa_{2s}/2` overstates the constant (the audit's
R-O7SN-1). A direct product-mgf evaluation of `V` is not a closed form; only
the pins are certified.

**Recommended next packet.** An independent audit of this note (in
particular the Hölder family and the exact `sigma'^2`). Then an upper bound
closer to `a` (an exact local expansion of the pair-count law or a
sharpened second-moment bound) to decide whether `lim L KL` exists and
equals `a`; the antipodal theorem of the unmerged note is separately
audited as PASS and does not need this repair. Every candidate should still
be checked against ZC and against Definition P/V at the benchmark budget.

**Branch and commit.** `research/506-s50-o7selfnormfix-20261223`, branched
from `origin/optimal-noisy` at `6e29c8ce`; commits signed per `AGENTS.md`.

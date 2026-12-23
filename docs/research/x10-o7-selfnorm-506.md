# X10 O7 self-normalized: Freedman refinement with the exact predictable variation, and the all-`h` antipodal block-variance bound

Status: **research note, new partial result (a self-normalized/Freedman
refinement of the audited o7variance KL lower bound for the `B = L` reversal
pair, and the all-`h` antipodal block-variance bound); not yet independently
audited.** O7 stays **OPEN** and E27 keeps its label; no milestone completion
is claimed. Session 51, 2026-12-23, branch
`research/506-s50-o7selfnorm-20261223`, based on `origin/optimal-noisy`. It
answers the "Recommended next packet" of the merged
[x10-o7-variance-506.md](x10-o7-variance-506.md) audit (R-O7VA-1 records the
Freedman/conditional-variance route as not attempted): a self-normalized
(Freedman) refinement with a concentration bound for the predictable
variation, and the all-`h` antipodal variance bound as a finite case analysis
on the `O(1)` boundary configurations. Results: the cyclic Doob martingale of
`z` with explicit increments and conditional variances (§1), the exact mean
`E V = 2aL + c_0` of the predictable variation (§2), its concentration (§3),
the self-normalized mgf bound and the KL theorem `liminf L KL >= a/2`
(§4, §5), and `C_i = sum_k Var_i(B_k) <= kappa L + lambda` for every even `h`
and every rotation (§6), which discharges (H-bvar) and (H-mean) of the
o7variance Proposition 5.2. Exactly `epsilon = 1/20` symmetric substitution; no Lean; no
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
(R-O7VA-1--R-O7VA-7; the exact variance `Var_x[z] = 2aL + c_0`, the
Bennett-per-block mgf bound, `kappa L + lambda`, and the repair R-O7VA-1 that
the antipodal proposition needs the block-variance sum `sum_k Var_i(B_k)`,
not `Var_i[z]`, as its hypothesis); [x10-o7-klbound-506.md](
x10-o7-klbound-506.md) and [x10-o7-klbound-506-review.md](
x10-o7-klbound-506-review.md) (R-O7KL-1--R-O7KL-4; the mean constant `a` and
the audited `KL >= 1/(4L)`); [x10-o7-combined-506.md](x10-o7-combined-506.md)
and [x10-o7-combined-506-review.md](x10-o7-combined-506-review.md)
(R-O7CO-1--R-O7CO-4; the exact `B = L` read-law ratio, the audited upper bound
`KL <= 1.06 x 10^16/L`, and the finite `Var_g(T-T^rev) = 2aL + c_0` at
`L = 4..9`); [shared-verify-composition-506.md](shared-verify-composition-506.md)
(Definition V, `C_BL = 3 x 10^14`, `c_= = 10^-8`). No ruled-out class is
retried: this note is about one explicit `B = L` pair and one explicit
antipodal family, and about an information bound.

Companion finite verifier:
[verify_506_x10_o7_selfnorm.py](verify_506_x10_o7_selfnorm.py) (standard
library only; exact integers and `Fraction`s; no randomness; no floating
point in any decision; no substring tests; own code).

Labels: **proved here**, **imported audited** (named note with an independent
PASS audit, at that scope), **imported standard**, **verified finite** (exact
bounded computation; listed instances only), **computed exact**, **open**,
**conditional** (explicit hypothesis).

## 0. Result

Setting as in §1: `Sigma = {A,C,G,T}`, `epsilon = 1/20`,
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`, `p_x(w) = D_w(x)/|x|`,
`q_x = K^{tensor L} p_x`, `C_506(L)` the truth class of the scope lock, `N*`
the minimax sample requirement. Reads are circular words `y in Sigma^L`
(indices mod `L`). The pair is `x = x_L = A^{L-2}CG`, `g = g_L = rev(x) =
GCA^{L-2}`, of length `h = m = L`; membership in `C_506(L)` and
non-rotation for `L >= 3` is imported audited (o7combined Lemma 2.1). With
`t(u,v) = 57^{-[u=A]-[v=A]+[u=C]+[v=G]}`, `f(u,v) = t(u,v) - t(v,u)`,
`z(y) = sum_j f(y_j, y_{j+1}) = T(y) - T(rev y)` (indices of `y` mod `L`), and
`a = 36264704/12825`, `c_0 = 195452779741184/164480625`,
`kappa = 73870048/12825`, `lambda = 199967165076224/164480625`,
`R_0 = 57^2 - 57^{-2}`, put
```
b  = 181888/57                        = 3191.0175... ,
v* = 361776687104/731025              = 494889.6236... ,
psi(s) = s^2/(1 - 2 b s/3) .
```

1. **Lemma 1.1 (cyclic Doob martingale; proved here).** Under `P_i` the
   letters `Y_0,...,Y_{L-1}` are independent with `Pr[Y_j = u] = 1/60 +
   (14/15)[u = U_j]`, `U_j = x_{i+j}` (`U_L = U_0`). With `F_j = sigma(Y_0,
   ..., Y_j)`, `M_j = E[z|F_j]`, `d_j = M_j - M_{j-1}`:
   ```
   d_0     = phi_0(Y_0) + psi(Y_0) - e_0 - e_{L-1} ,
   d_j     = f(Y_{j-1},Y_j) - phi_{j-1}(Y_{j-1}) + phi_j(Y_j) - e_j   (1 <= j <= L-2) ,
   d_{L-1} = f(Y_{L-2},Y_{L-1}) - phi_{L-2}(Y_{L-2}) + f(Y_{L-1},Y_0) - psi(Y_0) ,
   ```
   with `phi_j(u) = E_{Y~mu_{U_{j+1}}}[f(u,Y)]`, `psi(u) = E_{Y~mu_{U_{L-1}}}
   [f(Y,u)]`, `e_j = E phi_j(Y_j)`; `sum_{j=0}^{L-1} d_j = z - a` and
   `E[d_j|F_{j-1}] = 0`.

2. **Lemma 2.1 (conditional variances; proved here).**
   ```
   v_0 = Var_{Y_0~mu_{U_0}}(phi_0(Y_0) + psi(Y_0)) ,
   v_j(Y_{j-1}) = E_{Y~mu_{U_j}}[(f(Y_{j-1},Y) - phi_{j-1}(Y_{j-1}) + phi_j(Y) - e_j)^2]
                (1 <= j <= L-2) ,
   v_{L-1}(Y_{L-2},Y_0) = E_{Y~mu_{U_{L-1}}}[(f(Y_{L-2},Y) - phi_{L-2}(Y_{L-2})
                          + f(Y,Y_0) - psi(Y_0))^2] .
   ```
   `V = sum_j v_j` is the predictable variation, `0 <= v_j <= v*`,
   `|d_j| <= b`, and `E V = Var(z) = 2aL + c_0` (the last identity is
   o7variance Lemma 2.2, imported audited; the verifier recomputes the mean
   directly for `L = 4..24`).

3. **Lemma 3.1 (concentration of `V`; proved here).** `V = E V + W' + w_last`
   where `W' = sum_{j=1}^{L-2} (v_j(Y_{j-1}) - E v_j)` is a sum of `L-2`
   independent centred variables with values in an interval of length at most
   `v*`, and `|w_last| <= v*`. Hence for every real `c` with `|c| v* < 3`,
   ```
   log E e^{c W'} <= (sigma'^2/v*^2)(e^{c v*} - 1 - c v*)
                  <= c^2 sigma'^2/(2(1 - c v*/3)) ,
   sigma'^2 = sum_{j=1}^{L-2} Var(v_j(Y_{j-1})) <= (L-2) v*^2/4 ,
   ```
   and `Pr(V - E V >= r) <= exp(-(r-v*)^2/(2 sigma'^2 + 2 v* (r-v*)/3))` for
   `r > v*` (Bennett).

4. **Theorem 4.1 (self-normalized mgf bound; proved here).** For every
   `0 <= s < 3/(2b)` with `2 psi(s) v* < 3`,
   ```
   log E_x exp(s(z-a)) <= psi(s)(2aL + c_0)
        + psi(s)^2 sigma'^2/(1 - 2 psi(s) v*/3)  + psi(s) v* ,
   ```
   and the same for `E_x exp(-s(z-a))` (the bound depends on `|s|` only).

5. **Theorem 4.2 (KL lower bound; proved here).** For every such `s`,
   ```
   KL(q_x||q_g) >= 2as - psi(s)(2aL + c_0)
        - psi(s)^2 sigma'^2/(1 - 2 psi(s) v*/3) - psi(s) v* .
   ```
   Consequently (`s = c/L`, `c = 1/2`) `liminf_L L KL(q_x||q_g) >= a/2 =
   1413.828...`; the exact bound is `>= 1225` at `L = 10^4`, `>= 1394` at
   `L = 10^5` and `>= 1411` at `L = 10^6` (Corollary 5.1). The previous
   audited/variance-aware values are `1/4` (o7klbound, audited) and
   `liminf a^2/kappa = 1388.169...` (o7variance, audited): the new limit is
   `kappa/(2a) = 1.018...` times the latter and `5655.3...` times `1/4`.

6. **Theorem 6.4 (all-`h` antipodal block variance; proved here + verified
   finite).** For every even `h >= 6`, `L = h/2+1`, every rotation `i`,
   ```
   sum_k Var_i(B_k) <= kappa L + lambda ,
   ```
   with the partition of o7variance Lemma 3.1 and the same `lambda` as the
   `B = L` pair; the maximum is exactly `lambda` at `h = 6 mod 8` and is
   `lambda`, `lambda - |G_3(AAA)|`, `lambda - 2|G_3(AAA)|`,
   `lambda - 3|G_3(AAA)|` for `h = 6,0,2,4 mod 8`. Moreover `E_i[z] = a` for
   exactly `h/2` rotations and `0` for the other `h/2` (Lemma 6.2, proved
   here). Hence Proposition 5.2 of o7variance holds unconditionally for the
   antipodal family: `KL(q_x||q_g) >= c_anti/L` with
   `c_anti -> a^2/(4 kappa) = 347.04...`.

7. **Not done.** No shared `(P-sound)` certificate, no `B`-scaled separation
   lemma uniform over truths and candidates, no general lower bound on `N*`,
   no exact limit `lim L KL` (only `a/2 <= liminf L KL <= limsup L KL <=
   1.06 x 10^16`), no claim that the constant `a/2` is optimal. `(O3)`, Lemma W
   in general, `(H-cov)`, `(6.1)`, the pair form and O7/E27 remain **OPEN**.
   No Definition P/V label changes.

## 1. Setting and the cyclic Doob martingale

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
`U_j = x_{i+j}` (read index `j` mod `L`). Write `U_L = U_0` and
`E_i` for the mean under `P_i`. On reads,
`t(u,v) = 57^{-[u=A]-[v=A]+[u=C]+[v=G]}`, `f(u,v) = t(u,v) - t(v,u)`,
`z(y) = sum_{j=0}^{L-1} f(y_j, y_{j+1})`, and `E_i[z] = a = 36264704/12825`
for every `i` (o7klbound Lemma 2.1, imported audited; `E_x[z] = a`,
`E_g[z] = -a`).

**Lemma 1.1 (cyclic Doob martingale; proved here).** Define
```
phi_j(u) = sum_v mu_{U_{j+1}}(v) f(u,v)      (0 <= j <= L-1) ,
psi(u)   = sum_v mu_{U_{L-1}}(v) f(v,u) ,
e_j      = sum_u mu_{U_j}(u) phi_j(u) ,
F_j      = sigma(Y_0,...,Y_j)   (-1 <= j <= L-1) ,   M_j = E[z|F_j] .
```
Then `M_{-1} = sum_k e_k` and, for `0 <= j <= L-2`,
`M_j = sum_{k<j} f_k + phi_j(Y_j) + sum_{j<k<L-1} e_k + psi(Y_0)` with
`f_k = f(Y_k,Y_{k+1})` (the `k = L-1` term is the one that is already a
function of `Y_0`), and `M_{L-1} = z`. Hence, with
`d_j = M_j - M_{j-1}`, the three displays of Result item 1 hold,
`sum_{j=0}^{L-1} d_j = z - a` and `E[d_j|F_{j-1}] = 0`.

*Proof.* `M_j` collects `f_k` for `k < j` (both letters revealed),
`E[f_j|F_j] = phi_j(Y_j)`, `e_k` for `j < k < L-1` (neither or one letter
revealed, and the mean is the same), and `E[f_{L-1}|F_j] = psi(Y_0)` because
`Y_0` is revealed and `Y_{L-1}` is not (`j <= L-2`). Subtracting consecutive
values, the `psi` terms cancel for `1 <= j <= L-2`, and the three displayed
increments follow; at `j = L-1` the identity is `z - M_{L-2}`. The sum
telescopes as displayed in the Result. The martingale property is
`E[phi_j(Y_j) - e_j|F_{j-1}] = 0` and `E[f_{L-1}|F_{L-2}] = psi(Y_0)`, and
`E[d_0] = 0` by `E[phi_0(Y_0)] = e_0`, `E[psi(Y_0)] = e_{L-1}`. `.`

**Lemma 1.2 (orthogonality; proved here).** `Var(z) = sum_j E[d_j^2]`.

*Proof.* `d_j` is `F_j`-measurable and `E[d_k|F_{k-1}] = 0`; for `j < k`,
`E[d_j d_k] = E[d_j E[d_k|F_{k-1}]] = 0`. And `sum_j d_j = z - a`. `.`

## 2. The conditional variances and their mean

**Lemma 2.1 (proved here).** With `v_j = E[d_j^2|F_{j-1}]` the displays of
Result item 2 hold, `V = sum_{j=0}^{L-1} v_j`, and `E V = 2aL + c_0`.

*Proof.* For `d_0`, `d_j` and `d_{L-1}` as in Lemma 1.1, take the conditional
expectation of the square given `F_{j-1}`: the remaining fresh letter is
`Y_j ~ mu_{U_j}` for `1 <= j <= L-2`, `Y_{L-1} ~ mu_{U_{L-1}}` for the last
increment, and `Y_0 ~ mu_{U_0}` for `d_0`. Then `E V = sum_j E d_j^2 =
Var(z)` by Lemma 1.2, and `Var(z) = 2aL + c_0` is o7variance Lemma 2.2
(imported audited; it also covers every `i` since `E_i[z] = a` is constant in
`i`). The verifier recomputes `E V` from the displays for `L = 4..24` and
every `i`, and checks `0 <= v_j <= v*`, `|d_j| <= b`. `.`

The two constants are the exact maxima over the finite local supports:
`b = max_j max |d_j| = 181888/57` and `v* = max_j max_y v_j(y) =
361776687104/731025` (computed exact; the maximum is attained, so the pins
are sharp).

## 3. Concentration of the predictable variation

**Lemma 3.1 (proved here).** `V = E V + W' + w_last` with
`W' = sum_{j=1}^{L-2} (v_j(Y_{j-1}) - E v_j)` and `w_last = v_{L-1} -
E v_{L-1}`. The summands of `W'` are functions of the distinct independent
letters `Y_0,...,Y_{L-3}`, each takes values in an interval of length at most
`v*`, and `|w_last| <= v*`. Hence, for every real `c` with `|c| v* < 3`,
```
log E exp(c W') <= (sigma'^2/v*^2)(e^{c v*} - 1 - c v*) ,
sigma'^2 = sum_{j=1}^{L-2} Var(v_j(Y_{j-1})) <= (L-2) v*^2/4 ,
```
and for `r > v*`, `Pr(V - E V >= r) <= exp(-(r-v*)^2/(2 sigma'^2
+ 2 v* (r-v*)/3))`.

*Proof.* The independence is Lemma 1.1's letter independence; the interval
length is `v*` by Lemma 2.1; `w_last` is a conditional variance minus its mean,
in `[-v*, v*]`. Bennett's mgf bound for independent centred `X_k` with
`X_k <= u` is `log E exp(c sum X_k) <= (sum E X_k^2/u^2)(e^{cu}-1-cu)`
(imported standard). The variance bound is `Var <= (range)^2/4`
(Popoviciu). The tail is Bennett's inequality with `u = v*`:
`Pr(W' >= y) <= exp(-y^2/(2 sigma'^2 + 2 v* y/3))`, and `w_last <= v*`. `.`

## 4. The self-normalized mgf bound and the KL theorem

**Lemma 4.1 (exponential supermartingale; proved here).** For every real `t`
with `|t| b < 3`, with `kappa_t = t^2/(2(1-|t|b/3))`,
```
E exp(t(z-a) - kappa_t V) <= 1 .
```

*Proof.* By Bernstein's lemma (`|d_j| <= b`, `E[d_j^2|F_{j-1}] = v_j`,
imported standard), for `theta` with `|theta| b < 3`,
`E[e^{theta d_j}|F_{j-1}] <= exp(theta^2 v_j/(2(1-|theta|b/3)))`. Hence
`exp(theta S_j - kappa_theta V_j)`, `S_j = sum_{k<=j} d_k`,
`V_j = sum_{k<=j} v_k`, is a supermartingale (the factor is at most one in
expectation) and its expectation at `j = L-1` is at most one. `.`

**Lemma 4.2 (Cauchy-Schwarz step; proved here).** For `0 <= s < 3/(2b)`, with
`psi = s^2/(1-2bs/3)`,
```
E exp(s(z-a)) <= (E exp(2 psi V))^{1/2} .
```

*Proof.* `2psi = (2s)^2/(2(1-2bs/3)) = kappa_{2s}`. Apply Lemma 4.1 with
`t = 2s`: `E exp(2s(z-a) - 2psi V) <= 1`. Then
`E e^{s(z-a)} = E[e^{s(z-a)-psi V} e^{psi V}] <= (E e^{2s(z-a)-2psi V})^{1/2}
(E e^{2psi V})^{1/2}`. `.`

**Lemma 4.3 (Laplace transform of `V`; proved here).** For `c >= 0` with
`c v* < 3`,
```
log E exp(c V) <= c(2aL + c_0) + c^2 sigma'^2/(2(1-c v*/3)) + c v* .
```

*Proof.* `E exp(cV) = exp(c EV) E exp(cW') E exp(c w_last)`, Lemma 3.1's
mgf bound, `e^u - 1 - u <= u^2/(2(1-u/3))` for `u >= 0` (`c v* < 3`), and
`e^{c w_last} <= e^{c v*}`. `.`

**Theorem 4.1 (self-normalized mgf bound; proved here).** For
`0 <= s < 3/(2b)` with `2psi(s) v* < 3`,
```
log E_x exp(s(z-a)) <= psi(s)(2aL + c_0)
     + psi(s)^2 sigma'^2/(1 - 2psi(s) v*/3) + psi(s) v* ,
```
and the same for `E_x exp(-s(z-a))`.

*Proof.* `E_x = (1/L) sum_i E_i`, and `log` of the average is at most the
maximum of the logs, so it suffices to bound `E_i exp(s(z-a))` uniformly in
`i`. Lemmas 4.2 and 4.3 with `c = 2psi` give the display; `2psi(s) v* < 3` is
the hypothesis of Lemma 4.3 and `s < 3/(2b)` of Lemma 4.2. The bound depends
on `s` only through `|s|`, so the same display holds at `-s`. `.`

**Theorem 4.2 (KL lower bound; proved here).** For every such `s`,
```
KL(q_x||q_g) >= 2as - psi(s)(2aL + c_0)
     - psi(s)^2 sigma'^2/(1 - 2psi(s) v*/3) - psi(s) v* .
```

*Proof.* Donsker-Varadhan (imported standard):
`KL(P||Q) = sup_f (E_P f - log E_Q e^f)`. Take `f = s(z+a)`, `s >= 0`. Then
`E_x f = s(a+a) = 2as`, and `log E_g e^f = log E_x e^{-s(z-a)}` by the
reflection `E_g F(z) = E_x F(-z)`. Apply Theorem 4.1 at `-s`. `.`

## 5. The constants

**Corollary 5.1 (proved here + verified finite).** Put `s = c/L` with `c > 0`
fixed, so that `psi(s) = c^2/(L^2(1 - 2bc/(3L)))`; for every `L` with
`s < 3/(2b)` and `2psi(s)v* < 3`:
```
L KL >= G(L,c) := 2ac - 2ac^2 + O(1/L)     (uniformly for c in a compact set)
liminf_L L KL >= sup_{c>0} (2ac - 2ac^2) = a/2 = 1413.828...   (at c = 1/2)
```
so `L KL >= 1225` at `L = 10^4`, `>= 1394` at `L = 10^5` and `>= 1411` at
`L = 10^6` (exact rational evaluations at the grid maximiser, `c = k/200`).

*Proof.* Substitute `s = c/L`, `psi = s^2/(1-2bs/3)` and
`sigma'^2 <= (L-2)v*^2/4` in Theorem 4.2: `L·2as = 2ac`,
`L psi (2aL+c_0) = 2ac^2 + O(1/L)`, `L psi^2 sigma'^2 = O(1/L)` and
`L psi v* = O(1/L)`, uniformly for `c` in a compact set. The maximum of
`2ac - 2ac^2` over `c` is `a/2`, at `c = 1/2`. The finite pins are exact
rational lower bounds at the grid maximiser, computed in the verifier. `.`

Comparison: the audited o7klbound constant is `1/4`; the audited o7variance
limit is `a^2/kappa = 1388.169...`; here `liminf >= a/2 = 1413.828...`, a
factor `kappa/(2a) = 1.018...` over o7variance (and it is below
`a^2/kappa` at `L = 10^4`, above at `L = 10^5`). The upper bound
`KL <= 1.06 x 10^16/L` (o7combined, imported audited) is far away, so the
exact limit stays open.

## 6. The antipodal family: all-`h` block variance

`x = A^{h-2}CG`, `g = rev(x)`, `h` even `>= 6`, `L = h/2+1`; both are in
`C_506(L)` in two distinct classes (imported audited, o7interior Theorem 1).
Here `h > L`, so the read's wrap terms connect `x_{i+L-1}` to `x_i`.

**Lemma 6.1 (local structure; proved here).** On the genome cycle
`x = A^{h-2}CG` the adjacent pairs are `AA` (`h-3` times), `AC`, `CG`, `GA`,
and the consecutive triples are `AAA` (`h-4` times), `AAC`, `ACG`, `CGA`,
`GAA`. For the read cycle `U_j = x_{i+j}` (`0 <= j <= L-1`, indices of `U` mod
`L`, of `x` mod `h`):
```
pairs:   (U_j,U_{j+1}) = (x_{i+j}, x_{i+j+1})   for 0 <= j <= L-2,
         (U_{L-1},U_0) = (x_{i+L-1}, x_i) ;
triples: (U_j,U_{j+1},U_{j+2}) = (x_{i+j}, x_{i+j+1}, x_{i+j+2}) for 0 <= j <= L-3,
         plus (x_{i+L-2}, x_{i+L-1}, x_i), (x_{i+L-1}, x_i, x_{i+1}) .
```
Since `L-1 = h/2 >= 3`, the consecutive segments have length `h/2` (pairs) and
`h/2 - 1` (triples), so each contains the boundary block `{h-3,h-2,h-1}`
either fully, or in a consecutive sub-segment, or not at all; the case is
determined by `i`'s offset from the boundary block and is one of `O(1)`
values.

**Lemma 6.2 (mean; proved here).** `E_i[z] = (14/15)^2 W_i` with
`W_i = sum_j f(U_j,U_{j+1})` the read-cycle sum. It equals `a` for exactly
`h/2` rotations and `0` for the other `h/2`.

*Proof.* `E_i[z] = (14/15)^2 sum_j f(U_j,U_{j+1})` by the telescoping display
of o7klbound Lemma 2.1 (the `A`-sums cancel around the cycle). Put
`omega(p) = f(x_p,x_{p+1})` on the genome cycle, `F(p) = sum_{q<p} omega(q)`
extended by `F(p+h) = F(p) + Sigma`, `Sigma = alpha+gamma+delta` with
`alpha = f(A,C)`, `gamma = f(C,G)`, `delta = f(G,A)`; then
`Sigma = 3246 + 2/57 = a/(14/15)^2`. With `r = i` and `u = (i+h/2) mod h`,
```
W_i = F(i+h/2) - F(i) + f(x_u, x_r)
```
(the first two terms are the arc sum, with the `Sigma` shift when
`i+h/2 >= h`; the last is the wrap pair). On one period `F` takes only the
values `0, alpha, alpha+gamma` (at `p <= h-3`, `p = h-2`, `p = h-1`) and
`f(x_u,x_r) != 0` only if `r` or `u` is `h-2` or `h-1`; since `r` and `u` are
`h/2 >= 3` apart, at most one of them is. The five cases (`neither`,
`r = h-2`, `r = h-1`, `u = h-2`, `u = h-1`) give, in order,
`W_i in {0, Sigma}`, `Sigma`, `0`, `0`, `Sigma`. In the `neither` case the
arc contains the whole boundary block or none of it, and the two members of
the complementary pair `{r, r+h/2}` contain it in exactly one of their two
arcs (the block has span `3 <= h/2`, so it cannot be split between the two
arcs); the four special rotations contribute two `Sigma` and two `0`. Hence
exactly `h/2` rotations give `Sigma` and `h/2` give `0`. The verifier
confirms the two-point distribution at `h = 6..120`. `.`

**Lemma 6.3 (periodicity; proved here).** For even `h >= 14`, `L = h/2+1`,
and every rotation `i`, there is a rotation `i'` at `h+8` with
```
C_{i'}(h+8, L+4) - kappa(L+4) = C_i(h,L) - kappa L ,
C_i = sum_k Var_i(B_k) ,
```
and conversely; hence `max_i (C_i - kappa L)` and `min_i (C_i - kappa L)` are
8-periodic in `h`.

*Proof.* `C_i = sum_k [sum_{j in B_k} G_2(U_j,U_{j+1}) + 2 sum_{j,j+1 in B_k}
G_3(U_j,U_{j+1},U_{j+2})]`. A block of size `m` fully inside the `AA` region
contributes `m G_2(AA) + 2(m-1)G_3(AAA) = m kappa + (m-2)G_3(AAA)`, and
`sum_k (m_k - 2) = L - 2s in {0,1,2,3}` (the partition of o7variance Lemma 3.1
is almost all pairs), so `C_i = kappa L + O(1)` and the `O(1)` part depends
only on the `O(1)` blocks meeting the boundary, the wrap, and the initial
block of the partition. Insert four consecutive `AA` read positions, i.e. two
consecutive pairs in a stretch away from the boundary and from the initial
block: the partition there is pairs, and the block sizes of the rest keep
their parity, so `C` increases by `2(2G_2(AA)+2G_3(AAA)) = 4 kappa` while `h`
increases by `8` and `L` by `4`. The insertion point exists because the arc
has length `L` and only `O(1)` positions are near the boundary or the wrap.
Both directions of the map are possible (insert or remove), so the max and
min are preserved. `.`

**Theorem 6.4 (all-`h` block-variance bound; proved here + verified finite).**
For every even `h >= 6`, `L = h/2+1`, every rotation `i`,
```
sum_k Var_i(B_k) <= kappa L + lambda .
```
The values of `max_i (C_i - kappa L)` are `lambda` for `h = 6 mod 8`,
`lambda + G_3(AAA)`, `lambda + 2G_3(AAA)`, `lambda + 3G_3(AAA)` for
`h = 0, 2, 4 mod 8` (`G_3(AAA) < 0`), and the equality `C_i = kappa L +
lambda` is attained at `h = 6 mod 8`.

*Proof.* Direct exact computation at `h = 6..13` and Lemma 6.3 to extend; the
base table at `h = 14..21` has the displayed maxima, and every value is at
most `lambda` (verifier, exact rationals). `.`

*Epistemic remark.* The reduction to the `O(1)` boundary configurations and
the periodicity are proved; the entries of the finite base table are verified
finite (exact computation, listed instances). The maximum `lambda` is the same
constant as for the `B = L` pair, where it is the exact maximum over one
period of the partition variance sum (o7variance §3).

**Corollary 6.5 (antipodal KL; proved here from o7variance Proposition 5.2
with Lemma 6.2 and Theorem 6.4).** For the antipodal pair,
```
KL(q_x||q_g) >= sup_{0<=t<1/beta} [a t - log cosh(a t/2) - (kappa L + lambda) t^2/(1-beta t)] ,
```
hence `KL >= c_anti/L` with `c_anti -> a^2/(4 kappa) = 347.04...`. This
discharges both hypotheses (H-bvar) and (H-mean) of o7variance Proposition
5.2 for every even `h`; it is below the `B = L` limit `a` of Corollary 5.1.

## 7. ZC, Definition P/V, benchmark budget

**ZC pair** `S_L = A^{L+5}C`, `g_L = A^{L+12}CA^{L-2}C`: the mean-difference
route is empty there, `E_S[z] = E_g[z] = 0` (recomputed exactly at `L = 3,4`;
consistent with the audited interior mean-blindness, o7interior Theorem 4).
This note makes no ZC claim.

**Definition P/V.** No certificate, verifier or selector is constructed:
Theorem 4.2 is a pairwise information bound and Theorem 6.4 a variance
bound, not a `(P-sound)`/`(P-complete)` claim. The O7 leaf is exactly a
missing shared `(P-sound)` self-check, and this note does not supply one.

**Benchmark budget.** With the audited `N* >= 10^{-8} L(t + ln L)` (`(X5)(4)`)
and `C_BL = 3 x 10^14` (shared-verify-composition §4.5), `e^9 < 19362` gives,
at `L = 19362`, `t = 3`, `N* >= 10^{-8} * 19362 * 12 > 2.3 x 10^{-3}` and
`C_BL N* > 6.9 x 10^{11}`, far above the pair-level read counts `Theta(L)` of
this note; the pair result does not constrain the benchmark.

## 8. What this does not give

The exact limit `lim L KL` is **not** determined: only
`1413.828... <= liminf L KL <= limsup L KL <= 1.06 x 10^16`. The constant
`a/2` is not shown optimal. No shared `(P-sound)` certificate, no `B`-scaled
separation lemma uniform over truths and candidates, no general lower bound
on `N*` is proved. `(O3)`, Lemma W in general, `(H-cov)`, `(6.1)`, the pair
form and O7/E27 remain **OPEN**. No claim is made for any noise rate other
than `1/20`, and no milestone is claimed.

## 9. Finite verifier

`python3 docs/research/verify_506_x10_o7_selfnorm.py` (exact, own code;
`--mutate` for semantic wrong variants). Blocks and pinned counts:
`[A] 48`, `[B] 8047`, `[C] 899`, `[D] 25`, `[E] 440`, `[F] 10`; total `9469`
checks, `8` mutations, about 2 minutes and well under 1.5 GB.

- `[A]` the substitution table, `R_0`, `G_2(AA)`, `G_3(AAA)`,
  `G_2(AA)+2G_3(AAA) = 2a`, `kappa = G_2(AA)+G_3(AAA)`, `kappa > 2a`,
  `lambda = max(C_L - kappa L)` over a period, the 4-periodicity, and the
  pins `v*`, `b`.
- `[B]` the increments at `L = 4..6`: `sum d_j = z - a` on every read,
  orthogonality `Cov(d_j,d_k) = 0` of every pair, the martingale property
  `E[d_j|F_{j-1}] = 0` by exact enumeration, `E V = 2aL+c_0`, `v_j in [0,v*]`
  and `|d_j| <= b` for `L = 4..24` and every rotation.
- `[C]` the Bennett remainder coefficients and a certified rational check of
  the remainder inequality, `sigma'^2 <= (L-2)v*^2/4` for `L = 8..30`, every
  rotation, the exact second moment `Var(W') = sigma'^2`, and the exact
  product mgf compared with the Bennett mgf bound at rational `c`.
- `[D]` the mgf range at the pins, the identity `kappa_(2s) = 2 psi(s)` that
  Lemma 4.2 forces and `kappa_s != psi(s)`, the exact grid pins
  `L KL >= 1225` at `L = 10^4`, `>= 1394` at `10^5`, `>= 1411` at `10^6`,
  the failure of the old `2200`/`2780` pins, the `a^2/kappa` comparison
  (`<` at `10^4`, `>` at `10^5`, `10^6`) and `a/2 > a^2/kappa`.
- `[E]` for `h = 6..120`, every rotation: `C_i <= kappa L + lambda`, the
  two-point mean with `h/2` of each value, `min Var_i[z] = 2aL`,
  `max Var_i[z] = 2aL+c_0`, the maxima by `h mod 8`, and the 8-periodicity of
  `max`/`min` of `C_i - kappa L`.
- `[F]` ZC mean blindness at `L = 3,4`, `e^9 < 19362`, `C_BL N* > 6.9e11`,
  and the unchanged O7/E27 labels in the gap map.
- mutations: `v*-1`, `b-1`, the header `psi = kappa_s` instead of the proved
  `s^2/(1-2bs/3)`, `E V` without `c_0`, the opposite `G_3` sign, `lambda+1`,
  `kappa = 2a` and a wrong antipodal maximum; each is rejected by the check
  it attacks.

## Ledger

**Question.** Can a self-normalized (Freedman) bound with a concentration
bound for the predictable variation of the `B = L` reversal-pair statistic
`z` improve the audited `KL >= c/L` constants beyond `a^2/kappa`, and can the
all-`h` antipodal block-variance hypothesis (H-bvar) of o7variance
Proposition 5.2 be proved by a finite case analysis on the `O(1)` boundary
configurations? (Exactly `epsilon = 1/20`; O7/E27 refinement.)

**Result.** Yes to both. For `B = L`: the cyclic Doob martingale has exact
conditional variances `v_j` with `E V = 2aL+c_0 = Var(z)`, `|d_j| <= b =
181888/57`, `0 <= v_j <= v* = 361776687104/731025` and
`sigma'^2 <= (L-2)v*^2/4`; the self-normalized mgf bound (Theorem 4.1) gives
`KL >= 2as - psi(s)(2aL+c_0) - psi(s)^2 sigma'^2/(1-2psi(s)v*/3) - psi(s)v*`
(Theorem 4.2), hence `liminf L KL >= a/2 = 1413.828...` (at `s = 1/(2L)`),
with `L KL >= 1225`, `1394`, `1411` at `L = 10^4, 10^5, 10^6`
(Corollary 5.1), against the audited `1/4` and `a^2/kappa = 1388.169...`
(above the latter in the limit, below it at `L = 10^4`). For the antipodal family:
`sum_k Var_i(B_k) <= kappa L + lambda` for every even `h` and every rotation
(Theorem 6.4), with the two-point mean (Lemma 6.2), so o7variance
Proposition 5.2 holds unconditionally and `c_anti -> a^2/(4 kappa) =
347.04...`.

**Epistemic class.** Proved here: Lemmas 1.1, 1.2, 2.1, 3.1, 4.1, 4.2, 4.3,
Theorems 4.1, 4.2, Corollary 5.1, Lemmas 6.1, 6.2, 6.3, Theorem 6.4
(periodicity part), Corollary 6.5. Imported audited:
`B = L` membership and the pair-class ratio (o7combined), `a` and
`E_i[z] = a` (o7klbound), `Var_x[z] = 2aL+c_0` and `kappa L + lambda` and
Proposition 5.2 (o7variance), the upper bound `KL <= 1.06 x 10^16/L`
(o7combined), antipodal membership (o7interior), `C_BL`/`(X5)(4)`
(shared-verify-composition). Imported standard: Bernstein's lemma, Bennett's
inequality and mgf bound, Cauchy-Schwarz, Donsker-Varadhan, Popoviciu.
Verified finite: the martingale tables at `L = 4..24`, the mgf comparison at
pinned `L`, the antipodal base table and the maxima at `h = 6..120`.
Computed exact: `b`, `v*`, `sigma'^2` bounds, the grid pins at
`L = 10^4, 10^5, 10^6`, the antipodal maxima. Open: the exact limit
`lim L KL`, optimality of `a/2`, O7/E27.

**Assumptions.** The scope lock of issue #506 milestone 2 at exactly
`epsilon = 1/20`; Definition P/V; the repaired forms of the cited notes; no
new axiom/sorry/admit. No hypothesis is assumed silently: the two hypotheses
of o7variance Proposition 5.2 are discharged in §6.

**Evidence.** This note; [verify_506_x10_o7_selfnorm.py](
verify_506_x10_o7_selfnorm.py) (`9469` checks default, `9477` with mutations,
about 2 minutes, under 1.5 GB, no shared code); the audited sources named in
the header.

**Failed approaches.** The padded-letter martingale (replace the wrap letter
by an independent copy) does not work: `z` and the padded variable have
different distributions (the wrap term shares `Y_0` with the first term), so
the mean of its predictable variation is not `Var(z)`. A direct global range
bound `b = 4R_0 = 12995.99...` is valid but weakens `psi` by a factor `4.07`
near the mgf range; the exact `b = 181888/57` is used instead. The
Hölder step `E e^{sS} <= (E e^{2sS-2psiV})^{1/2}(E e^{2psiV})^{1/2}` with
`psi` chosen only to make the first factor at most one forces `psi` twice
too small; the correct choice is `2psi(s) = kappa_(2s)` with the second
factor handled by the Laplace transform of `V`. The exact product mgf of `V` is not
turned into a closed-form constant; only the pins are certified.

**Recommended next packet.** An independent audit of this note. Then (a) an
upper bound closer to the new lower constant (`a/2`), e.g. an exact local
expansion of the pair-count law or a sharpened `chi^2`/second-moment upper
bound, to decide whether `lim L KL` exists and equals `a/2`; (b) the same
Freedman refinement for the antipodal pair, where the `E_i[z]` two-point
mixture now has an all-`h` variance bound. Every candidate should still be
checked against ZC and against Definition P/V at the benchmark budget.

**Branch and commit.** `research/506-s50-o7selfnorm-20261223`, based on
`origin/optimal-noisy`; commits signed per `AGENTS.md`.

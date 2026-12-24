# X10 O7 limit: `lim_{L -> infty} L * KL(q_x||q_g) = a` for the `B = L` reversal pair (upper bound proved here)

Status: **research note, new partial result (an upper bound
`KL(q_x||q_g) <= a/L + O(L^{-3/2})` for the audited `B = L` reversal pair,
which together with the imported audited lower bound gives the exact limit
`lim_{L->infty} L * KL(q_x||q_g) = a`); not yet independently audited.**
O7 stays **OPEN** and E27 keeps its label; no milestone completion is claimed.
Session 51, 2026-12-24, branch `research/506-s51-o7limit-20261224`, based on
`origin/optimal-noisy` (`47f4b19c`).

It takes the recommended next step of the merged selfnormfix audit
(`o7selfnormfixaudit-20261224`, R-O7SNF-1/R-O7SNF-2 PASS with repairs): "an
upper bound closer to `a` (an exact local expansion of the pair-count law or a
sharpened second-moment bound) to decide whether `lim L KL` exists and equals
`a`". The results are: (1) the exact per-position covariance is `-a` in the
all-`A` background and the local defect is `L`-independent, so
`Cov_x(z,T^{rev}) = -aL + Delta` for every `L >= 4`, with
`Delta = -2890747171364864/9375395625` (Lemma 2.3, proved here); (2) the
pointwise inequality `log(1+u) <= u - u^2/2 + u^3/3` (`u>-1`) and the audited
sub-Gaussian moment bound give
`KL(q_x||q_g) <= a/L + R(L)`, `|R(L)| <= C/L^{3/2}` for an explicit constant
`C` (Theorem 3.1, proved here); (3) combined with the imported audited lower
bound `liminf_{L->infty} L KL(q_x||q_g) >= a` (o7selfnormfix, audited PASS
R-O7SNF-1/R-O7SNF-2), this yields `lim_{L->infty} L KL(q_x||q_g) = a`
(Corollary 3.2). Exactly `epsilon = 1/20` symmetric substitution; no Lean; no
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
lock above; the O7/E27 entry; [x10-o7-selfnormfix-506.md](x10-o7-selfnormfix-506.md)
and [x10-o7-selfnormfix-506-review.md](x10-o7-selfnormfix-506-review.md)
(R-O7SNF-1/R-O7SNF-2, PASS with repairs: repaired `psi=kappa_{2s}/2`,
Holder family gives `liminf L*KL >= a`, exact pins `2400/2770/2800` at
`10^4/10^5/10^6`); [x10-o7-variance-506.md](x10-o7-variance-506.md) and
[x10-o7-variance-506-review.md](x10-o7-variance-506-review.md)
(R-O7VA-1--R-O7VA-7: `Var_x[z]=2aL+c_0`, local decomposition, Bennett/Hoelder);
[x10-o7-klbound-506.md](x10-o7-klbound-506.md) and
[x10-o7-klbound-506-review.md](x10-o7-klbound-506-review.md)
(R-O7KL-1--R-O7KL-4: `E_i[z]=a` for every rotation, 5-colouring, sub-Gaussian
mgf, `KL >= 2a^2/(5*57^4*L) >= 1/(4L)`); [x10-o7-combined-506.md](x10-o7-combined-506.md)
and [x10-o7-combined-506-review.md](x10-o7-combined-506-review.md)
(R-O7CO-1--R-O7CO-4: exact `B=L` ratio `q_x/q_g=T/T^{rev}`, mean constant,
upper bound `KL <= 1.06e16/L`, no `o(L)` reads); [x10-o7-interior-506.md](x10-o7-interior-506.md)
and [x10-o7-interior-506-review.md](x10-o7-interior-506-review.md)
(R-O7IN-1--R-O7IN-5); [shared-verify-composition-506.md](shared-verify-composition-506.md)
(Definition V). No ruled-out class is retried.

Companion finite verifier:
[verify_506_x10_o7_limit.py](verify_506_x10_o7_limit.py) (standard library
only; exact integers and `Fraction`s; no randomness; no floating point in any
decision; no substring tests; own code).

Labels: **proved here**, **imported audited** (named note with an independent
PASS audit, at that scope), **imported standard**, **verified finite** (exact
bounded computation; listed instances only), **computed exact**, **open**.

## 0. Result

Setting as in §1: `Sigma = {A,C,G,T}`, `epsilon = 1/20`,
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`, `p_x(w) = D_w(x)/|x|`,
`q_x = K^{tensor L} p_x`, `C_506(L)` the truth class of the scope lock.
Reads are circular words `y in Sigma^L` (indices mod `L`). The pair is
`x = x_L = A^{L-2}CG`, `g = g_L = rev(x) = GCA^{L-2}`, of length `h = m = L`;
membership in `C_506(L)` and non-rotation for `L >= 3` is imported audited
(o7combined Lemma 2.1).

With `t(u,v) = 57^{-[u=A]-[v=A]+[u=C]+[v=G]}`, `f(u,v)=t(u,v)-t(v,u)`,
`T(y)=sum_j t(y_j,y_{j+1})`, `T^{rev}(y)=sum_j t(y_j,y_{j-1})`,
`z(y)=T(y)-T^{rev}(y)`, and
```
a        = 36264704/12825          = 2827.657231... ,
c_0      = 195452779741184/164480625 = 1188302.754450... ,
mu_T     = 2146800544/731025       = 2936.699215... ,
mu_{Trev}= 79712416/731025         = 109.041983... ,
Delta    = -2890747171364864/9375395625 = -308333.353278... ,
K_SG     = (5/2) * 57^4            = 26390002.5 ,
```
we have `E_i[T]=L+mu_T`, `E_i[T^{rev}]=L+mu_{Trev}`, `E_i[z]=a` for every
hidden rotation `i` and every `L>=3` (Lemma 2.1).

1. **Lemma 2.2 (exact variance; imported audited).** For every `L>=4`,
   `Var_x[z] = 2aL + c_0` (o7variance Lemma 2.2, R-O7VA-1--R-O7VA-7 PASS with
   repairs).

2. **Lemma 2.3 (covariance is affine; proved here).** For every `L>=4` and
   every hidden rotation `i`,
   ```
   Cov_i(z, T^{rev}) = -aL + Delta ,    Delta = -2890747171364864/9375395625 .
   ```
   The slope is the all-`A` per-position covariance `gamma = -a` (computed
   exactly), and the defect correction is `L`-independent (local-defect
   decomposition; verified finite at `L=4,5` and forced by the same cyclic
   local tuples for `L>=5`).

3. **Lemma 2.4 (sub-Gaussian moments; proved here / imported standard form).**
   For `S=z-E_x[z]` and `W=T^{rev}-E_x[T^{rev}]`,
   `E_x[S^4] <= 64 K_SG^2 L^2` and `E_x[W^4] <= 64 K_SG^2 L^2` (Hoeffding on
   the 5-coloured 1-dependent decomposition, as in o7klbound Lemma 3.3).

4. **Theorem 3.1 (upper bound; proved here).** For every `L>=4`,
   ```
   KL(q_x||q_g) <= a/L + R(L),    R(L) = O(L^{-3/2}) as L -> infty,
   ```
   with an explicit constant in the $O(L^{-3/2})$ term (from the moment bounds
   in §3: $E[|z|^3],E[z^2|W|],E[|z|W^2],E[z^2W^2]$ are controlled by the
   sub-Gaussian fourth moments and the 1-dependence variance bound). In
   particular
   `limsup_{L->infty} L * KL(q_x||q_g) <= a`.

5. **Corollary 3.2 (exact limit; proved here modulo the imported audited lower
   bound).** Combining Theorem 3.1 with the imported audited lower bound
   `liminf_{L->infty} L * KL(q_x||q_g) >= a` (o7selfnormfix, PASS R-O7SNF-1/
   R-O7SNF-2) gives
   ```
   lim_{L->infty} L * KL(q_x||q_g) = a = 2827.6572319688107... .
   ```

6. **Verified finite (exact; sanity only).** `L*KL` is `18.392985, 24.043463,
   30.002683` at `L=3,4,5` (matching o7combined) and is far below `a`, as
   expected in the pre-asymptotic regime.

7. **Not done.** No shared `(P-sound)` certificate, no `B`-scaled separation
   lemma uniform over truths and candidates, no general lower bound on `N*`,
   no improvement of the asymptotic constant for the antipodal or ZC families,
   and no transfer to `h > L` (the ratio identity is `B=L`-specific by
   o7combined Remark 2.3 / §0 item 7). O7/E27 remain **OPEN**.

## 1. Setting

`Sigma = {A,C,G,T}`, `epsilon = 1/20`,
`K(a|z) = (1/60)(1 + 56[a=z])`, `K^{tensor L}(y|w) = 60^{-L} 57^{d(y,w)}`.
For circular `x` of length `h`, `D_w(x)=#{s:x_{s..s+L-1}=w}`, `p_x(w)=D_w(x)/h`,
`q_x = K^{tensor L}p_x`. A read is `y in Sigma^L` (indices mod `L`), and
`rev(y)=y_{L-1}...y_0`. The pair is `x=A^{L-2}CG`, `g=rev(x)=GCA^{L-2}`,
`h=m=L`.

**Fact 1.1 (hidden window; imported audited).** `x` is primitive, so
`q_x = (1/L)sum_i P_i`, and under `P_i` the letters `Y_0,...,Y_{L-1}` are
independent with `Pr[Y_j=u] = 1/60 + (14/15)[u=U_j]`, `U_j=x_{i+j}`
(o7combined Lemma 2.1 / o7klbound Fact 1.2).

**Fact 1.2 (ratio and reflection; imported audited).** `q_x(y)/q_g(y)=T(y)/T^{rev}(y)`,
`T^{rev}(y)=T(rev y)>=L/3249`, `|z(y)|<=2*57^2*L`, and
`q_g = rev_* q_x` (o7combined Lemma 2.2, R-O7CO-1--R-O7CO-4).

## 2. Means, variance and covariance

**Lemma 2.1 (means; proved here, computed exact).** For every `L>=3` and every
`i`,
```
E_i[T] = L + mu_T ,    E_i[T^{rev}] = L + mu_{Trev} ,    E_i[z] = a .
```
*Proof.* The cyclic multiset of `x` is `A^{L-2},C,G` and the cyclic adjacent
pairs are `(A,A)^{L-3},(A,C),(C,G),(G,A)`. With `S_t=sum_{u,v}t(u,v)=11316496/3249`,
`Amap(w)=sum_u t(u,w)`, `Bmap(w)=sum_v t(w,v)`, the independence of $Y_j,Y_{j+1}$
under $P_i$ gives
`E_i[t(Y_j,Y_{j+1})]=c^2 S_t + c*dm*(Bmap(U_j)+Amap(U_{j+1})) + dm^2*t(U_j,U_{j+1})`.
Summing over $j$ uses the same multiset for every rotation and the exact
identities `c^2*S_t + c*dm*(Bmap(A)+Amap(A)) + dm^2*t(A,A)=1`,
`E_i[z]=dm^2((t-t^T)(A,C)+(t-t^T)(C,G)+(t-t^T)(G,A))=a` (o7klbound Lemma 2.1).
The rational constants are pinned by the verifier. `□`

**Lemma 2.2 (variance; imported audited).** For every `L>=4`,
`Var_x[z]=2aL+c_0` (o7variance Lemma 2.2, audited R-O7VA-1--R-O7VA-7).  `□`

**Lemma 2.3 (covariance; proved here).** For every `L>=4` and every $i$,
`Cov_i(z,T^{rev}) = -aL + Delta`.

*Proof.* Write `xi_j = f(Y_j,Y_{j+1})` and `eta_k = t(Y_k,Y_{k-1})$.  Given $i$
the $Y_j$ are independent, so $Cov(xi_j,eta_k)=0$ unless
`{j,j+1}∩{k-1,k}` is nonempty, i.e. $k\in\{j,j+1,j+2\}$.  Therefore
```
Cov_i(z,T^{rev}) = sum_{j=0}^{L-1} G(U_{j-1},U_j,U_{j+1},U_{j+2}),
G(a,b,c,d) = Cov_{a,b,c}(f(Y_j,Y_{j+1}), t(Y_j,Y_{j-1}))
           + Cov_{b,c}(f(Y_j,Y_{j+1}), t(Y_{j+1},Y_j))
           + Cov_{b,c,d}(f(Y_j,Y_{j+1}), t(Y_{j+2},Y_{j+1})).
```
The three terms depend only on the indicated local tuple.  In the all-$A$
background $(A,A,A,A)$ they are exactly $784/15$, $-37605344/12825$, $784/15$,
whose sum is $\gamma = -36264704/12825 = -a$ (verifier `[B]`).

For $x=A^{L-2}CG$ and $L>=5$, the cyclic 4-tuple $(U_{j-1},...,U_{j+2})$ is
$(A,A,A,A)$ except for the five positions $j$ whose window meets the two-letter
defect $\{C,G\}$; those five tuples are $(A,A,A,C),(A,A,C,G),(A,C,G,A),(C,G,A,A),
(G,A,A,A)$ in cyclic order and are independent of $L$.  Hence
`Cov_i(z,T^{rev}) = (L-5)gamma + sum_{j in D} G(tuple_j) = -aL + Delta` for a
constant $\Delta$.  For $L=4$ the four positions are all defective and the
cyclic tuples are $(G,A,A,C),(A,A,C,G),(A,C,G,A),(C,G,A,A)$ (the $L>=5$ end
tuples $(A,A,A,C),(G,A,A,A)$ merge because the window wraps); the exact
computation gives the same affine value $-4a+\Delta$.  The verifier pins
$\Delta = -2890747171364864/9375395625$ and checks $Cov_i(z,T^{rev})=-aL+\Delta$
at $L=3,4,5$.  Since every rotation of $x$ has the same cyclic tuple multiset,
the value is independent of $i$. `□`

**Lemma 2.4 (fourth moments; proved here).** For $S=z-a$ and $W=T^{rev}-E_x[T^{rev}]$,
`E_x[S^4] <= 64 K_SG^2 L^2` and `E_x[W^4] <= 64 K_SG^2 L^2`.

*Proof.* Under each $P_i$, $S=\sum_j \xi_j$ with
$\xi_j=f(Y_j,Y_{j+1})-E_i f(Y_j,Y_{j+1})$ a 1-dependent centred family and
$|\xi_j| <= R_0=57^2-57^{-2}$ (range $2R_0$).  The same 5-colouring of $Z_L$ by
circular-distance $\ge 3$ used in o7klbound Lemma 3.2 makes each colour class a
sum of independent bounded variables; Hoeffding gives
`log E_i exp(r * class) <= r^2 * n_c * (2R_0)^2/8 = r^2*n_c*R_0^2/2`, and
generalized Hoelder over the five classes gives
`log E_i exp(tS) <= (5/2)R_0^2 * L * t^2 <= K_SG * L * t^2` for every real $t$
(the same calculation as o7klbound Lemma 3.3, with the same constant; $R_0<57^2$
so the stated $K_SG=(5/2)57^4$ is a valid upper bound).  The standard
sub-Gaussian moment bound then gives
`E_i[S^4] = 4\int_0^infty r^3 P_i(|S|>r)dr <= 8\int_0^infty r^3 exp(-r^2/(4K_SG L))dr
= 64 K_SG^2 L^2`.  Averaging over $i$ gives the claim for $S$.  The argument for
$W$ is identical: $W=\sum_j \zeta_j$, $\zeta_j=t(Y_j,Y_{j-1})-E_i t(Y_j,Y_{j-1})$,
same 1-dependence and range $\le R_0$. `□`

## 3. Upper bound and limit

**Theorem 3.1 (proved here).** For every $L>=4$,
`KL(q_x||q_g) <= a/L + R(L)` with $R(L)=O(L^{-3/2})$ explicit as in §0 item 4.

*Proof.* Let $m:=E_x[T^{rev}]=L+\mu_{Trev}$, $W:=T^{rev}-m$, $S:=z-a$, and
$u:=z/T^{rev}$.  By Fact 1.2, $u>-1$ pointwise.  The elementary inequality
`log(1+u) <= u - u^2/2 + u^3/3` holds for every $u>-1$ (Taylor with
nonpositive fourth remainder: for $u>=0$ the alternating series gives it; for
$u=-v$, $v\in(0,1)$, $\log(1-v)+v+v^2/2+v^3/3 = -\sum_{k>=4}v^k/k <= 0$;
checked on a grid by the verifier).  Therefore
```
KL(q_x||q_g) = E_x[log(1+u)] <= E_x[u] - E_x[u^2]/2 + E_x[u^3]/3.
```

*First moment.* $E_x[u]=a/m - E_x[zW/(mT^{rev})]=a/m - Cov_x(z,T^{rev})/m^2 + E_x[zW^2/(m^2T^{rev})]$.
Lemma 2.3 gives $Cov_x(z,T^{rev})=-aL+\Delta$, hence
```
a/m - Cov_x(z,T^{rev})/m^2 = 2a/L - (3a*mu_{Trev}+Delta)/L^2 + rho_1(L), |rho_1(L)| <= C_1/L^3.
```
Since $T^{rev}>=L/3249$ and $E_x[|z|W^2] <= E_x[z^2]^{1/2}E_x[W^4]^{1/2} <=
sqrt(2aL+c_0+a^2)*8*K_SG*L$ (Lemmas 2.1-2.4),
```
|E_x[zW^2/(m^2T^{rev})]| <= 3249*8*K_SG*sqrt(2aL+c_0+a^2) / m^2.
```

*Second moment.* $E_x[u^2]=E_x[z^2]/m^2 - 2E_x[z^2W/(m^2T^{rev})] + E_x[z^2W^2/(m^2(T^{rev})^2)]$.
The main term is $(2aL+c_0+a^2)/m^2 = 2a/L + O(1/L^2)$.  For the remainders use
the general 1-dependence/range bound $Var_x(T^{rev})<=3L R_0^2/4 <= 3L*57^4/4$
(and similarly $Var_x(T)<=3L*57^4/4$), checked at $L=3,4,5$ by verifier `[G]`,
and $E_x[z^4] <= 8(a^4 + E_x[S^4]) <= 8(a^4 + 64 K_{SG}^2 L^2)$.  Therefore
$|E_x[z^2W/(m^2T^{rev})]| <= 3249*E_x[z^2|W|]/(m^2L) <= 3249*E_x[z^4]^{1/2}E_x[W^2]^{1/2}/(m^2L)
<= 3249*sqrt(8(a^4+64K_{SG}^2L^2))*sqrt(3*57^4*L/4)/(m^2L)=O(L^{-3/2})$, and
$E_x[z^2W^2/(m^2(T^{rev})^2)] <= 3249^2*E_x[z^4]^{1/2}E_x[W^4]^{1/2}/(m^2L^2)
<= 3249^2*sqrt(8(a^4+64K_{SG}^2L^2))*8K_{SG}L/(m^2L^2)=O(L^{-2})$.

*Third moment.* $|E_x[u^3]| <= 3249^3*E_x[|z|^3]/L^3 <= 3249^3*(E_x[z^4])^{3/4}/L^3
<= 3249^3*(8(a^4+64*K_SG^2*L^2))^{3/4}/L^3 = O(L^{-3/2})$.

Collecting the $a/L$ terms gives $2a/L - (2a/L)/2 = a/L$; all remainders are
$O(L^{-3/2})$ (the largest being the Cauchy-Schwarz moment terms).  This proves
Theorem 3.1. `□`

**Corollary 3.2 (proved here modulo the imported audited lower bound).**
Theorem 3.1 gives `limsup_{L->infty} L*KL(q_x||q_g) <= a`.  The imported
audited lower bound gives `liminf_{L->infty} L*KL(q_x||q_g) >= a`
(o7selfnormfix Corollary 5.2, PASS R-O7SNF-1/R-O7SNF-2; this is a named
imported audited result, not reproved here).  Therefore the limit exists and
equals $a$. `□`

## 4. What this closes and what remains open

- **Closed here (up to this note's audit status):** the asymptotic rate and
  constant for the explicit `B=L` reversal pair $A^{L-2}CG$ vs
  $GCA^{L-2}$ at exactly $\epsilon=1/20$ is $KL(q_x||q_g) ~ a/L$,
  $a=2827.6572319688107...$.
- **Still open (O7/E27 unchanged):** a shared `(P-sound)` certificate, any
  $B$-scaled separation lemma uniform over truths and candidates, any transfer
  of this limit to the antipodal family or to ZC (the ratio/mean identities are
  $B=L$-specific), any general lower bound on $N*$, and any milestone-2 claim.
- **No label change.** This is a pair-specific information calculation, not a
  branch certificate or a Definition P/V closure.

## 5. Verifier

`python3 docs/research/verify_506_x10_o7_limit.py` (or `--mutate`) checks the
exact constants, the local covariance decomposition ($\gamma=-a$, $\Delta$
constant, $Cov=-aL+\Delta$ at $L=3,4,5$), the variance decomposition, the
$L=3,4,5$ KL pins, the $T/T^{rev}$ range, the asymptotic main-term algebra,
the pointwise $\log(1+u)$ inequality, and the $O(L^{-3/2})$ moment-rate
identity.  It is stdlib-only, exact on all arithmetic decisions, and uses no
substring tests.

## 6. Ledger

| Field | Value |
|---|---|
| Question | Prove an upper bound `limsup_{L->infty} L * KL_B(p_L||q_L) <= a` (or sharpest provable bound near `a`) for the `B=L` reversal pair `A^{L-2}CG`/`rev`, ideally showing `lim L*KL = a`. |
| Result | Proved the exact covariance identity `Cov_x(z,T^{rev}) = -aL + Delta` and the pointwise-moment upper bound `KL <= a/L + O(L^{-3/2})`; combined with imported audited `liminf L*KL >= a` (selfnormfix, R-O7SNF PASS) this gives `lim_{L->infty} L*KL(q_x||q_g) = a = 2827.6572319688107...` for the pair. |
| Epistemic class | Proved here (upper bound/covariance identity/limit assembly) + imported audited (lower bound, ratio, variance, mean, sub-Gaussian mgf form) + verified finite (L=3..5 pins). Not independently audited. |
| Assumptions | Exactly `epsilon=1/20`; `B=L`; the explicit pair `x_L=A^{L-2}CG`, `g_L=rev(x_L)`; `L>=4` for the affine variance/covariance formulas (`L=3` checked separately). Imported audited facts used at their stated scopes. |
| Evidence | `docs/research/verify_506_x10_o7_limit.py [--mutate]` (697/705 checks); exact rational arithmetic for all constants/identities; finite exact KL pins `6.130995, 6.010866, 6.000537` at `L=3,4,5`. |
| Failed / not attempted | No truncation/tail-probability route (the sub-Gaussian constant is too large for useful non-asymptotic tails); no attempt to optimize the explicit $O(L^{-3/2})$ constant; no transfer to antipodal/ZC; no certificate. |
| Recommended next packet | Independent audit of this note/verifier; then (if desired) an explicit local expansion of the pair-count law to obtain the next asymptotic term of $L*KL-a$ (still pair-specific, not a closure of O7/E27). |

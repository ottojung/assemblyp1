# The exact full-window joint weight and the product-weight arm: the slice decomposition, the attainment criterion, and certified product enclosures (#506, milestone 2, leaf O1, gap-map entry E10)

Status: **research note; new proofs here modulo the audited imports named
below; exact finite computations; no Lean; no manuscript change;
independently audited 2026-12-21 (PASS with repairs R-O1JW-1-R-O1JW-7;
[x10-o1-jointw-506-review.md](x10-o1-jointw-506-review.md); repairs applied
in this note).** Session 50, 2026-12-21, branch
`research/506-s50-o1jointw-20261221`, based on `origin/optimal-noisy` at
`86c20c2c`. Exactly `epsilon = 1/20` symmetric substitution; no other noise
rate. Milestone 2 is **not** claimed, no general lower bound is proved, and
leaf O1 stays **OPEN**.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Inputs consulted on `origin/optimal-noisy` (tip `86c20c2c`): the O1 and E10
entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all `AUDIT-STATUS`
paragraphs; [x10-o1-r04-506.md](x10-o1-r04-506.md) with
[x10-o1-r04-506-review.md](x10-o1-r04-506-review.md) (R-O1R4-1..4);
[x10-o1-span3-506.md](x10-o1-span3-506.md) with
[x10-o1-span3-506-review.md](x10-o1-span3-506-review.md) (R-O1SP-1..3);
[x10-o1-band-506.md](x10-o1-band-506.md) with
[x10-o1-band-506-review.md](x10-o1-band-506-review.md) (R-O1B-1..7);
[x10-o1-tb2-506.md](x10-o1-tb2-506.md) with
[x10-o1-tb2-506-review.md](x10-o1-tb2-506-review.md) (R-O1TB2-1..5);
[x10-o1-pair-506.md](x10-o1-pair-506.md) with
[x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) (R-O1P-1..3; the
`r0 <= L-1` proof was removed and is not reintroduced);
[x10-o1-rig2-506.md](x10-o1-rig2-506.md) with
[x10-o1-rig2-506-review.md](x10-o1-rig2-506-review.md) (R-O1R2-1..3);
[x10-o1-d0-506.md](x10-o1-d0-506.md) with
[x10-o1-d0-506-review.md](x10-o1-d0-506-review.md) (R-O1D-1..3);
[x10-o1-jp-506.md](x10-o1-jp-506.md) with
[x10-o1-jp-506-review.md](x10-o1-jp-506-review.md) (R-O1JP-1..7);
[x10-o1-rig-506.md](x10-o1-rig-506.md) with
[x10-o1-rig-506-review.md](x10-o1-rig-506-review.md) (R-O1R-1..6);
[x10-o1-lens-506.md](x10-o1-lens-506.md) with
[x10-o1-lens-506-review.md](x10-o1-lens-506-review.md) (R-O1L-1..7);
[x7-q3-506.md](x7-q3-506.md) with [x7-q3-audit-506.md](x7-q3-audit-506.md)
(R1-R5); and the balance note [x7-balance-506.md](x7-balance-506.md) with
[x7-balance-audit-506.md](x7-balance-audit-506.md). Only repaired forms are
used: R-O1R4-1..4, R-O1SP-1..3, R-O1B-1..7, R-O1TB2-1..5, R-O1P-1..3,
R-O1R2-1..3, R-O1D-1..3, R-O1JP-1..7, R-O1R-1..6, R-O1L-1..7, R1-R5,
R-TB1..7, R-r0-1..6 and every earlier repair stay in force. In particular
`r0 <= L-1` is **not** used and stays **OPEN** (R-O1P-1), `r0 in [4,L]` is
used only for triple-balanced truths (R-TB1), and the full-span conjecture at
`r0 = 3` is not reused (R-O1SP).

Companion finite check:
[`verify_506_x10_o1_jointw.py`](verify_506_x10_o1_jointw.py) (standard
library only; exact integers and `Fraction`s; no floating point in any
decision; `1005` checks with the total pinned in the script and asserted at
the end; every block failure is fatal; block `[G]` reruns semantic
mutations; about `18` s and `15` MB peak RSS). It checks the computed claims
of this note and no analytical proof; its exhaustive statements are complete
only for the stated bounds.

Labels: **proved here** (argument below from the Sec. 1 imports),
**imported audited**, **computed exact** (exact bounded computation,
evidence for the finite statement only), **certified** (exact rational
interval with a machine-checked enclosing argument), **open**,
**obstructed** (for the named method or route only).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The exact optimal full-window joint weight `w* = K^{tensor L} z*` with `z* = (mu_S - mu_C)/mu_S`, and the exact value `chi^2 = p^2 h^2 sum_y (mu_S-mu_C)^2/mu_S` | **PROVED here** (Theorems 2.1-2.2), re-derived independently; the same statement is **imported audited** from [x10-o1-r04-506.md](x10-o1-r04-506.md) Theorems 4.1-4.2 (R-O1R4-3) |
| 2 | The second-moment matrix is `M^{tensor L} diag(mu_H) (M^{tensor L})^T`, its inverse is `K^{tensor L} diag(mu_H)^{-1} K^{tensor L}`, and the covariance is the second-moment matrix minus `mu_H mu_H^T` | **PROVED here** (Theorem 2.1); the matrix identity is the repaired form R-O1B-4 of [x10-o1-band-506.md](x10-o1-band-506.md) |
| 3 | The product-weight family is exactly the family of pure tensors `z = tensor_t z_t`, `z = M^{tensor L} w` | **PROVED here** (Lemma 3.1) |
| 4 | Slice decomposition: for every pure tensor and every coordinate, `R(z) <= sum_a b_a^2/g_a = (sum f^2/mu) sum_a w_a cos_a^2` with `sum_a w_a = 1`, i.e. `kappa(z) <= sum_a w_a cos_a^2`, with equality at the optimal `z_t` | **PROVED here** (Theorem 3.2) |
| 5 | Attainment: the product arm attains the full-window second-moment optimum (`kappa = 1`) iff `z*` is a pure tensor; `z*` is pure iff a flattening has rank at most `1` (all `2 x 2` minors vanish; rank `1` when `f != 0`) | **PROVED here** (Theorems 3.4-3.5) |
| 6 | The exact bound the full-window optimum gives the product arm: `G_v^2/V_v <= N_v^2/Var_v <= chi^2` and `N_v^2/E[Z_v^2] = p^2 h^2 kappa(z) <= chi^2`; if `chi^2 < 560 L/C_eff` then no product weight lies in `J*` | **PROVED here** (Theorem 3.6) |
| 7 | Constant-factor product bounds: `kappa >= max_a w_a >= 1/4` at `L = 2`, and `kappa >= 4^{-(L-1)}` in general | **PROVED here** (Theorem 3.7) |
| 8 | Certified product enclosures at pinned instances: `A` has `kappa in [0.96590..., 0.99]`, `G` has `kappa in [0.52743..., 0.60]`, `C` and the `L = 3` instance `E` have pinned lower bounds `0.94897...` and `0.49834...` | **COMPUTED EXACT / CERTIFIED** (Proposition 3.8, verifier `[E]`); the lower ends are exact rational witnesses, the upper ends are exact interval branch-and-bound certificates |
| 9 | The exact best product weight in general | **OPEN / OBSTRUCTED for a closed form** (Sec. 4): it is a best rank-one tensor approximation in a weighted norm |
| 10 | `O1` / Milestone 2 / Lean / manuscript | **OPEN / NOT CLAIMED / NOT DONE / NOT CHANGED** |

The honest summary: the exact full-window joint weight and its exact value
are re-derived and pinned; the matrix whose inverse is explicit is the
second-moment matrix, and the covariance is that matrix minus
`P_H P_H^T` in the `w` coordinates (in the `z` coordinates,
`diag(mu_H) - mu_H mu_H^T`). In the coordinates `z = M^{tensor L} w` the product weights
are exactly the pure tensors, and for a pure tensor the ratio decomposes
into a weighted average of squared cosines between the product and the
coordinate slices of `z*`. That gives an exact attainment criterion for the
second-moment ratio: the product arm reaches the full-window optimum exactly
when `z*` is a pure tensor, which is decidable by the rank of a flattening
(for the variance ratio the maximizers are the whole line `z* + t 1`). In
general it does
not, and the exact product optimum is a best rank-one tensor approximation
in the `mu_S`-weighted norm; that is where the closed form is obstructed.
Exact rational branch and bound certifies explicit product enclosures on
pinned instances. Nothing here changes the branch, the selector or a
constant, and `O1` stays **OPEN** on `Res400`.

## 1. Setting and imports

### 1.1 Benchmark and notation

Exactly as in [x10-o1-r04-506.md](x10-o1-r04-506.md) Sec. 1.1 (which
follows [x10-o1-pair-506.md](x10-o1-pair-506.md) Sec. 1.1 and
[x7-o1-tb-506.md](x7-o1-tb-506.md) Sec. 1.1, source facts):
`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`lambda = 14/15`, `alpha = 59/56`; `C_506` the primitive circular DNA truths
of length `h >= L >= 2` with singleton own-length `L`-spectrum fibre; `n`
iid uniform-start oriented length-`L` reads; the estimator sees `n, L,
delta` and the reads, never `h` or `B`. Regimes `R0`-`R4`,
`K = ceil(L sqrt(V^L))`, `K4 = max(64K, ceil((D K L)^{1/4}))`,
`V = 3307/3136`, `D = 4^L`, `R3 = {K <= h < K4}`, `c_B = 1/52500`,
`X5(2)`: `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`.

For a circular word `X` write `T_A(X)(phi) = #{x mod |X| : X_{x+a} = phi(a)
for every a in A}` for an offset set `A subset [0,L-1]`, `c_X` for the
window multiset and `P_X = c_X/|X|` for the window law. The inverse channel
is `M(a,y) = 59/56` if `a = y` and `-1/56` otherwise; `K = M^{-1}`.

### 1.2 The full-window joint family

The full window is `A = [0,L-1]` (`r = L`, `q = 1`). A **weight** is a
rational vector `w` on the `4^L` full-window patterns `P`, and

```
Z_w(Y) = sum_P w_P Z_P(Y),      Z_P(Y) = prod_{t=0}^{L-1} M(P_t, Y_t),
F_w(X) = sum_P w_P T_P(X)     = sum_{x mod |X|} w_{(X_x,...,X_{x+L-1})}.
```

A **product weight** is `w_P = prod_{t=0}^{L-1} v_t(P_t)` with rational
vectors `v_t` on the four letters; the family `{Z_v}` behind it is the whole
`4^L`-point letter cube at the full window. Put `xi_t := M v_t` and

```
z := M^{tensor L} w in Q^{4^L}      (so z = tensor_t xi_t for a product weight).
```

Under the read law `mu_H = K^{tensor L} P_H` (a probability on `L`-windows),

```
E[Z_w] = <P_H, w> = <mu_H, z>,      N_w := p F_w(S) - h F_w(C).
```

The **second-moment matrix** in the `w` coordinates is
`Sigma_H := M^{tensor L} diag(mu_H) (M^{tensor L})^T`.

### 1.3 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| Full-window optimum | `max_w N_w^2/Var_w = p^2 h^2 sum_y (mu_S-mu_C)^2/mu_S`, attained at `w = K^{tensor L} z*`, `z* = (mu_S-mu_C)/mu_S`; exact, not an upper bound | [x10-o1-r04-506.md](x10-o1-r04-506.md) Theorems 4.1-4.2, Remark 4.3 (R-O1R4-3) |
| Raw kernels | `M` is the inverse of `K`; `G_2(x;a,b) = sum_y K(x,y) M(a,y) M(b,y)`; `sum_b G_2(x;a,b) = 1[x=a]`; `G_2(x;a,a) = V` at `x = a` and `59/3136` otherwise | [x10-o1-jp-506.md](x10-o1-jp-506.md) Lemma 2.1 (R-O1JP-1..7) |
| Joint moments | exact mean and covariance as support sums; chain rational form and its exact maximum | [x10-o1-jp-506.md](x10-o1-jp-506.md) Theorems 2.2, 3.2, 4.1-4.2 (R-O1JP-1..7) |
| Joint arm and `J*` | `J* = {some (v,c_v) : G_v^2 >= (560 L/C_eff) V_v}`; `(P-complete)` on `J*`; cost `P r q` per read | [x10-o1-jp-506.md](x10-o1-jp-506.md) Definition 5.2, Theorems 5.3, 6.1 (R-O1JP-1..7) |
| `r0` range | `r0 <= L`; `r0 in [4,L]` for triple-balanced truths | [x7-o1-tb-506.md](x7-o1-tb-506.md) Corollary 4.3 (R-TB1); [x10-o1-pair-506.md](x10-o1-pair-506.md) Corollary 4.2 (R-O1P-1) |

No import is used outside its audited scope.

## 2. The exact full-window joint weight

Throughout `S` is a truth with `h = |S|`, `C` a candidate circular word with
`p = |C|`, `mu = mu_S`, `mu_C = K^{tensor L} P_C`, `f = mu - mu_C`,
`P_S = c_S/h`, `P_C = c_C/p` and `D := diag(mu)`.

**Theorem 2.1 (exact second moment; proved here, re-derived).** For every
weight `w` and every reference window law `mu_H`:

```
E_{mu_H}[Z_w^2] = (M^{tensor L} w)^T diag(mu_H) (M^{tensor L} w)
               = w^T M^{tensor L} diag(mu_H) (M^{tensor L})^T w.            (2.1)
```

The matrix is symmetric positive semidefinite; since `M` is invertible and
`mu_H(y) > 0` for every `y` (`K > 0` entrywise), it is positive definite, and
its inverse is `K^{tensor L} diag(mu_H)^{-1} K^{tensor L}`. In the
coordinates `z = M^{tensor L} w` the mean is `<mu_H, z>` and the covariance
is `diag(mu_H) - mu_H mu_H^T`.

*Proof.* `Z_w = sum_P w_P Z_P` and `Z_P Z_P' = prod_t M(P_t,Y_t) M(P'_t,Y_t)`.
Condition on the clean start `x` (uniform in `Z_H`): the read coordinates are
independent given `x`, so

```
E[Z_P Z_P' | x] = prod_t sum_y K(x_t,y) M(P_t,y) M(P'_t,y)
                = prod_t G_2(x_t; P_t, P'_t).
```

Averaging `x` over `Z_H` and using `mu_H(y) = sum_x (c_H(x)/H) prod_t K(x_t,y_t)`
gives `E[Z_P Z_P'] = sum_y mu_H(y) prod_t M(P_t,y_t) M(P'_t,y_t)`, the
`(P,P')` entry of `M^{tensor L} diag(mu_H) (M^{tensor L})^T`. Linearity in
`w` gives (2.1). `M` is symmetric (it depends only on `1[a=y]`), and
`K = M^{-1}`. The mean is `E[Z_w] = <P_H, w> = <P_H, K^{tensor L} z> =
<mu_H, z>`, so the covariance in `z` is `diag(mu_H) - mu_H mu_H^T`. `[]`

**Theorem 2.2 (exact optimal full-window weight and value; proved here,
re-derived; imported audited).** With `N_w = p F_w(S) - h F_w(C)`:

```
max_{w : Var_w > 0} N_w^2 / Var_w = chi^2 := p^2 h^2 sum_y f(y)^2/mu(y)
                              = p^2 h^2 f^T diag(mu)^{-1} f,
attained at  z* = f/mu,   i.e.   w* = K^{tensor L} z*.                        (2.2)
```

For every `w`, `N_w = p h <f, z>` and `Var_w = z^T D z - <mu, z>^2`. The only
`z` with `Var_w = 0` is `z` proportional to `1` (Cauchy-Schwarz for `D`),
where `N_w = 0`; the display is over `w` with `Var_w > 0`. The
maximizer satisfies `<mu, z*> = sum_y f(y) = 0`.

*Proof.* `p F_w(S) - h F_w(C) = p h (<P_S, w> - <P_C, w>)` and
`<P_S - P_C, w> = <P_S - P_C, K^{tensor L} z> = <K^{tensor L}(P_S - P_C), z>
= <mu - mu_C, z> = <f, z>` (using that `K` is symmetric and `mu = K^{tensor L} P_S`).
By Cauchy-Schwarz with the positive definite form `D^{-1}`,

```
<f,z>^2 <= (f^T D^{-1} f)(z^T D z),
```

with equality iff `z` is proportional to `D^{-1} f = z*`. Since
`<mu, z*> = sum_y f(y) = 0`, at `z*` the variance equals `z*^T D z*`; hence
`N_{w*}^2/Var_{w*} = (p h)^2 (f^T D^{-1} f)`. For arbitrary `z`, the
shifted vector `z - <mu,z> 1` has mean zero and, because `<mu,1> = 1` and
`<f,1> = 0`, it has the same `N_w` and the same `Var_w`; Cauchy-Schwarz
applied to it gives `N_w^2/Var_w <= chi^2`. The maximizer has mean zero, so
the bound is attained. [Audit repair R-O1JW-1 (2026-12-21): the earlier
sentence said that `Var_w <= z^T D z` gives the `<=` direction. It gives
the opposite inequality; the shift to mean zero replaces it. The maximum in
(2.2) is taken over `w` with `Var_w > 0`: the only degenerate `z`, the one
proportional to `1`, has `N_w = 0`.] `[]`

**Remark 2.3 (what is exact).** By [x10-o1-r04-506.md](x10-o1-r04-506.md)
Remark 4.3 as repaired (R-O1R4-3), (2.2) is the exact best ratio
`N_w^2/Var_w` over the full family, not an upper bound for it. The matrix
`M^{tensor L} diag(mu) (M^{tensor L})^T` is the **second-moment** matrix,
not the covariance; its inverse is `K^{tensor L} diag(mu)^{-1} K^{tensor L}`
and the covariance is, in the `z` coordinates, `diag(mu_H) - mu_H mu_H^T`,
equivalently in the `w` coordinates the second-moment matrix minus
`P_H P_H^T` with `P_H = M^{tensor L} mu_H` (not minus `mu_H mu_H^T`);
this is the repaired form R-O1B-4 of
[x10-o1-band-506.md](x10-o1-band-506.md). [Audit repair R-O1JW-4
(2026-12-21): the coordinates of the covariance formula are now explicit;
the earlier sentence mixed the `w` matrix with the `z` vector.]

## 3. The product-weight arm

### 3.1 Product weights are pure tensors

**Lemma 3.1 (proved here).** Let `w_P = prod_t v_t(P_t)` be a product
weight and `z = M^{tensor L} w`. Then `z = tensor_t xi_t` with
`xi_t = M v_t`. Conversely, for every pure tensor `z = tensor_t z_t` the
product weight with `v_t = K z_t` satisfies `M^{tensor L} w = z`. Hence, in
the `z` coordinates, the product-weight arm is exactly the family of pure
tensors.

*Proof.* `M^{tensor L}(tensor_t v_t) = tensor_t (M v_t)` since the tensor
product is multilinear and `M` acts on one coordinate at a time; `K` is the
inverse of `M`. `[]`

### 3.2 The slice decomposition

Fix a coordinate `t`. Write `y = (a, y')` with `a` in the four letters and
`y'` in `[4]^{[L-1]}`, `z = z_t tensor z'`, and set

```
f_a(y') := f(a,y'),     mu_a(y') := mu(a,y')/mu_t(a),
F_a := sum_{y'} f(a,y')^2/mu(a,y') = mu_t(a) sum_{y'} f_a(y')^2/mu_a(y'),
b_a := sum_{y'} f_a(y') z'(y'),   g_a := sum_{y'} mu(a,y') z'(y')^2.
```

**Theorem 3.2 (slice decomposition; proved here).** For every pure tensor
`z = z_t tensor z'` and every coordinate `t`:

```
<f,z>^2/(z^T D z) <= sum_a b_a^2/g_a = sum_a F_a cos_a^2,                  (3.1)
cos_a := <f_a, z'>_{mu_a} / (||f_a||_{mu_a} ||z'||_{mu_a}),
```

with equality at `z_t = diag(g)^{-1} b`. Consequently, with
`kappa(z) := <f,z>^2/((z^T D z)(sum_y f^2/mu))` and `w_a := F_a/sum_b F_b`,

```
kappa(z) <= sum_a w_a cos_a^2,     w_a >= 0,   sum_a w_a = 1,
sum_a F_a = sum_y f(y)^2/mu(y) = chi^2/(p^2 h^2),     kappa(z) <= 1,         (3.2)
```

with equality in the first display at the optimal `z_t`.

*Proof.* `<f,z> = sum_a z_t(a) b_a` and `z^T D z = sum_a z_t(a)^2 g_a`.
Optimizing over `z_t` (Cauchy-Schwarz, or the identity
`max_x (x.b)^2/(x^T diag(g) x) = sum_a b_a^2/g_a`, attained at
`x_a = b_a/g_a`) gives the inequality of (3.1) and the equality at the
optimizer. For the second,
`b_a = mu_t(a) <z*_a, z'>_{mu_a}` and
`g_a = mu_t(a)||z'||_{mu_a}^2`, while `F_a = mu_t(a)||z*_a||_{mu_a}^2`
(the factor `mu_t(a)` is common and cancels);
hence `b_a^2/g_a = F_a cos_a^2`. Summing `F_a` over `a` gives
`sum_y f(y)^2/mu(y)`, and each `cos_a^2 <= 1` gives `kappa <= 1`. `[]`

**Remark 3.3 (the arbitrary-`z_t` inequality).** Without optimizing `z_t`
one has only `R(z) <= sum_a b_a^2/g_a`; the verifier checks both the
inequality for arbitrary `z_t` and equality at the optimal `z_t`.

[Audit repair R-O1JW-2 (2026-12-21): in the display defining `F_a` the
equality `sum f_a^2/mu_a = sum f^2/mu` omitted the factor `mu_t(a)` (the two
sides differ by exactly that factor for every `a` with `mu_t(a) != 1`);
`F_a` is the right-hand side, equivalently `mu_t(a)` times the left.
Theorem 3.2 and (3.2) were stated as equalities for every `z_t`; they are
inequalities, with equality at `z_t = diag(g)^{-1} b` (Remark 3.3), which
is how the proof and the verifier use them. The theorem also assumes
`f != 0` (if `f = 0` then `kappa = 0` and `w_a` is undefined).]

### 3.3 Attainment

**Theorem 3.4 (attainment criterion; proved here).** Assume `f != 0`. Then
the maximum of `kappa` over product weights is attained, it equals `1` iff
`z*` is a pure tensor, and if `z* = tensor_t z*_t` then `z = z*` attains it
(the corresponding product weight is `v_t = K z*_t`, up to per-coordinate
scale). If `z*` is not a pure tensor, every product weight has
`kappa < 1`.

*Proof.* By (3.1), `kappa(z) = 1` forces `cos_a^2 = 1` for every `a` with
`F_a > 0`, i.e. `z'` proportional to `z*_a` (as `mu_a > 0` everywhere). If two
such slices are nonzero this makes them proportional, and then
`z*(a,y') = lambda_a g(y')`: `z*` is pure. Conversely if `z*` is pure, `z = z*`
gives `z' = tensor_{s!=t} z*_s` proportional to every `z*_a`, so every
`cos_a = 1`. Attainment: the set of pure tensors with `z^T D z = 1` is
compact (`D` positive definite) and `kappa` is continuous there, so the
maximum is attained; if `z*` is not pure it is `< 1` by the criterion. `[]`

**Theorem 3.5 (purity criterion; proved here).** `z*` is a pure tensor iff
its flattening along any coordinate has rank at most `1` (rank exactly `1`
when `f != 0`; the zero tensor has all minors zero), i.e. iff all `2 x 2`
minors `z*(a,y') z*(a',y'') - z*(a,y'') z*(a',y')` vanish; equivalently,
iff all slices `z*_a` are proportional. [Audit repair R-O1JW-5
(2026-12-21): "rank 1" narrowed to "rank at most 1", since `f = 0` gives the
zero flattening of rank `0` with every minor zero.]

*Proof.* Rank at most `1` of the `4 x 4^{L-1}` flattening means
`z*(a,y') = alpha_a beta_{y'}`; conversely a pure tensor has
`z*(a,y') = z*_t(a) prod_{s!=t} z*_s(y')`. `[]`

### 3.4 The exact bound for the product arm

**Theorem 3.6 (exact bound; proved here).** For every product weight `v`
(with `c_v = 1`, `G_v = N_v`) and every `S in PB1`:

```
G_v^2/V_v <= N_v^2/Var_S(Z_v) <= chi^2,
N_v^2/E_{mu_S}[Z_v^2] = p^2 h^2 kappa(z) <= chi^2.                           (3.3)
```

where `V_v = max_k Sigma_v(k)` is the chain maximum (so `V_v >= Var_S(Z_v)`).
Hence, if `chi^2 < 560 L/C_eff`, then no product weight satisfies the `J*`
condition `G_v^2 >= (560 L/C_eff) V_v`. The second-moment bound
`p^2 h^2 kappa(z) <= chi^2` is attained by a product weight iff `z*` is a
pure tensor (Theorem 3.4); the variance bound `chi^2` is attained iff some
`z* + t 1` is a pure tensor (every maximizer of `N^2/Var` has that form),
which is weaker: at `L = 2` the instance `S = 0220`, `C = 2112` has `z*`
impure and `z* - 1` pure.

*Proof.* `V_v` is a maximum over the eligible chain, which contains the
truth `h`, so `V_v >= Var_S(Z_v)`. Then `N_v^2/Var_S <= chi^2` by
Theorem 2.2, and `N_v^2/E[Z_v^2] = p^2 h^2 kappa` by (3.2), with
`kappa <= 1`. The `J*` statement is Definition 5.2 of
[x10-o1-jp-506.md](x10-o1-jp-506.md) with `G_v^2/V_v <= chi^2`. `[]`

[Audit repair R-O1JW-3 (2026-12-21): the middle equality of (3.3) is false
in general. `Var <= E[Z^2]` gives `N^2/Var >= N^2/E[Z^2] = p^2 h^2 kappa`,
not `=`, and the difference is strict whenever `<mu, z> != 0` (e.g. on a
product `z` of the `A` instance). The final `J*` conclusion is unaffected
because Theorem 2.2 bounds `N^2/Var` directly. The attainment sentence is
split accordingly.]

**Theorem 3.7 (constant-factor bounds; proved here).** For `L = 2` and
every instance with `f != 0`, the best product satisfies
`kappa >= max_a w_a >= 1/4`. For general `L`, the best product satisfies
`kappa >= 4^{-(L-1)}`.

*Proof.* At `L = 2`, `z'` is a single vector, so `z' = z*_{a0}` with
`a0 = argmax_a w_a` gives `cos_{a0} = 1` and `kappa >= w_{a0} >= 1/4`
(four weights summing to `1`). For general `L`, choose `a0` maximizing `w_a`
and choose `z'` to be the best product for the slice `(f_{a0}, mu_{a0})`;
then `kappa >= w_{a0} kappa_{L-1}^{(a0)} >= (1/4) 4^{-(L-2)} = 4^{-(L-1)}`
by induction, the base `L = 1` being `kappa = 1` (one coordinate, no product
restriction). `[]`

### 3.5 Certified product enclosures

**Proposition 3.8 (computed exact / certified; verifier `[E]`, `[F]`).** The
following exact rational enclosures of `kappa_best = max_{product} kappa`
hold. The upper ends are certified by exact rational interval branch and
bound; the lower ends are exact rational witnesses.

| Instance | `S` | `C` | `L` | `h` | `p` | `kappa_best` |
|---|---|---|---|---|---|---|
| `P` | `0011` | `01` | 2 | 4 | 2 | `= 1` exactly (`z*` pure, Theorem 3.4) |
| `A` | `001` | `011` | 2 | 3 | 3 | `in [26076751037927535685115524487360/26997339533892380338066306080441, 99/100]` |
| `G` | `0012` | `0102` | 2 | 4 | 4 | `in [125892108938782814183935376479311/238689256300549193267736945634757, 3/5]` |
| `C` | `011222` | `012` | 2 | 6 | 3 | `>= 105015770843720745153094844772283503931970630324068583656484745/110661767888786693121283730859366694044362957308622291145639776` |
| `E` | `00112` | `012` | 3 | 5 | 3 | `>= 8049369522780194446044942972922873395072110842893978131230184768883930505896238755947110208992200505427100683408397/16152254076438628714638833902546784010665828338905416730606302919544096394992984292522048017951810112707605330469280` |

The associated exact full optima are `chi^2_A = 2300974144/3222875`,
`chi^2_G = 14147787931648/6615116775`,
`chi^2_C = 14392587187536010432/52928564888252625`,
`chi^2_E = 1116420476910828486522822546708179722214412256/183183836863596703586933181028963441729065`,
`chi^2_P = 9834496/189225`, and
`sum_y f^2/mu` is respectively
`2300974144/261052875`, `55264796608/6615116775`,
`3598146796884002608/4287213755948462625`,
`1116420476910828486522822546708179722214412256/41216363294309258307059965731516774389039625`,
`153664/189225`.

The `L = 2` instances are `A`, `G`, `C`, `P` (`C` is not a simple cycle for
`G`, so `G` checks the general identity only); `E` is the `L = 3` check. The
enclosures are truth-level second-moment ratios `N_v^2/E_{mu_S}[Z_v^2]`
(they equal `N_v^2/Var_S` only for mean-zero witnesses, which is not
claimed); they do not check the chain-max step of `V_v`, which needs `C` in
the spectrum graph of `S`
(`C` is a cycle there for the instances `C`, `E`, `P`). A
decimal rendering is evidence only, e.g. `kappa_A` witness `0.96590...` and
certified `<= 0.99`, `kappa_G` witness `0.52743...` and certified
`<= 0.60`, `kappa_C` witness `0.94897...`, `kappa_E` witness `0.49834...`.
For `P`, `z* = u tensor u` with `u = (28/29)(1,-1,0,0)`, and the product arm
attains `chi^2` exactly.

[Audit repair R-O1JW-7 (2026-12-21): "truth-level ratios `N_v^2/Var_S`"
corrected to the second-moment ratios `N_v^2/E_{mu_S}[Z_v^2]` that the
verifier computes; every pinned value of the table and of the following
paragraph is reproduced exactly by the audit verifier
[verify_506_x10_o1_jointw_audit.py](verify_506_x10_o1_jointw_audit.py).]

## 4. The obstruction

**What is exact.** For a fixed product weight everything is exact and cheap:
`N_v` and `z^T D z` are `O(L 4)` operations (Definition 3.1 of
[x10-o1-jp-506.md](x10-o1-jp-506.md)), and the chain maximum is `O(1)` exact
operations after the accumulation (Theorems 4.1-4.2 there).

**What is obstructed.** Maximizing over product weights is, by Lemma 3.1 and
(3.2), the problem

```
max over pure tensors z of <f,z>^2/(z^T D z),      D = diag(mu_S),          (4.1)
```

the best rank-one approximation of `f` in the `D`-weighted norm. It is
nonconvex and has no recorded closed form; the slice identity reduces it to
a weighted average of slice cosines, and at `L = 2` to a rational
maximization over the four coordinates of `z'`. The exact rational branch and bound of the verifier
certifies explicit upper ends, but its cost grows with the dimension
`4^{L-1}`, so no certified upper end is computed here at `L >= 3`. This is an
obstruction for the method, not a lower bound.

**What the full-window optimum does not give.** The maximizer `w*` is a
product weight only when `z*` is a pure tensor (Theorem 3.4). In general
`z*` is impure (e.g. `A`: `25` of the `36` minors nonzero), so `chi^2` is a
strict upper bound on the product arm and cannot be used to exhibit a
product weight at the threshold; it can only be used for the negative
direction of Theorem 3.6.

## 5. What is proved and what remains for O1

**Proved here** (modulo the audited imports of Sec. 1.2): the exact
full-window second-moment matrix, its inverse, the mean and covariance
(Theorem 2.1), the exact optimal weight and value (Theorem 2.2), the
product/pure-tensor correspondence (Lemma 3.1), the slice decomposition
(Theorem 3.2), the attainment criterion (Theorem 3.4), the purity criterion
(Theorem 3.5), the exact product-arm bound (Theorem 3.6) and the
constant-factor bounds (Theorem 3.7).

**Computed exact / certified**: the enclosures of Proposition 3.8.

**Open**: the exact best product weight in general (4.1); whether the
product arm separates every `TB` truth (`J* = TB`); `TB cap C_506` empty or
not; `r0 <= L-1` (R-O1P-1); the shared-one exclusion; length rigidity.
The branch statement of O1 (an `O(nL)` length-blind branch with
`(P-complete)` and `(P-sound)` on `H_7`) is **not** proved, so `O1` stays
**OPEN** on `Res400`, and milestone 2 is not claimed.

The `r0 = 4` analogue asked for as the fallback is already covered by the
merged [x10-o1-r04-506.md](x10-o1-r04-506.md) (audited, R-O1R4-1..4): it is
`FS(4)`, still **OPEN**, with the equal-length two-petal case excluded in the
proved range and the difference-level statement refuted at `L = 6`. No new
`r0 = 4` work is done here.

## 6. Verifier

`python3 docs/research/verify_506_x10_o1_jointw.py` (exact integers and
`Fraction`s; `1005` checks, total pinned and asserted at the end; every
block failure fatal):

* `[A]` the inverse-channel kernels: `M K = I`, the four raw `G_2` values
  against the double sum, and `V < alpha^2`;
* `[B]` at `L = 2` on instance `A`: the second-moment matrix from the support
  sum equals the one from a direct enumeration of the noisy read law entry by
  entry, its symmetry, the exact inverse
  `K^{tensor L} diag(mu)^{-1} K^{tensor L}`, the mean identity
  `<mu,z> = <q,w>`, the optimal value `chi^2`, the optimal numerator, the
  round trip `w* = K^{tensor L} z*`, the exact `LDL^T` positivity certificate
  `chi^2 D - (p h)^2 f f^T >= 0`, and `N_w^2 <= chi^2 Var_w` with equality at
  `z*`;
* `[C]` the slice inequality for arbitrary `z_t` and the equality at
  `z_t = diag(g)^{-1} b`, on `A`, `G` and `E`, plus `sum_a F_a = sum f^2/mu`;
* `[D]` the purity criterion: `P` has all `36` minors zero (with the explicit
  `z* = u tensor u`) and attains `chi^2`; `A` has `25` nonzero minors; the
  `L = 3` instance `E` has `718` of `720` nonzero;
* `[E]` the certified enclosures: exact branch and bound proves
  `kappa <= 99/100` for `A` (`16407` boxes) and `kappa <= 3/5` for `G`
  (`10743` boxes), both targets strictly below the trivial bound `1`, and
  the exact witness pins `kappa_A`, `kappa_G`, `kappa_C`, `kappa_E`;
* `[F]` the constant-factor data: the pinned `max_a w_a` for every instance,
  the comparison witness `>= max_a w_a`, and `max_a w_a >= 1/4`;
* `[G]` semantic mutations: a mutated kernel entry breaks `M K = I`; a
  mutated `mu` entry breaks the second-moment identity; a mutated `z*` entry
  breaks the optimal value; a target below the true best fails to certify
  within the box cap; a pure tensor passes the minor test while an impure one
  fails it.

The verifier checks no analytical proof; its exhaustive statements are
complete only for the stated bounds.

## Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock (leaf
O1, `X7'` on the dense-intermediate regime `R3`, gap-map entry E10; estimator
knows neither `h` nor `B`; `N_A <= C N*` uniformly in `B >= L`,
`0 < delta <= 1/8`; worst-case `O(nL)`): the exact optimal full-window joint
weight whose inverse second moment is explicit,
`M^{tensor L} diag(P_H) (M^{tensor L})^T` -- derive its exact value or formula
and the exact bound it gives for the product-weight arm; if obstructed,
record the obstruction and check whether the `r0 = 4` analogue is already
covered. [Audit repair R-O1JW-4 (2026-12-21): "inverse covariance" corrected
to "inverse second moment"; the covariance is the second moment minus the
mean outer product.]

**Result.** The exact optimal full-window weight is `w* = K^{tensor L} z*`
with `z* = (mu_S-mu_C)/mu_S`, and the exact value is
`chi^2 = p^2 h^2 sum_y (mu_S-mu_C)^2/mu_S` (Theorem 2.2). The
second-moment matrix is `M^{tensor L} diag(mu_H) (M^{tensor L})^T`, its
inverse `K^{tensor L} diag(mu_H)^{-1} K^{tensor L}`, and the covariance is
that matrix minus `mu_H mu_H^T` (Theorem 2.1). In `z` coordinates the
product weights are exactly the pure tensors (Lemma 3.1); the slice
decomposition (Theorem 3.2) gives the exact bound `kappa <= 1` for the
product arm, and Theorem 2.2 gives `G_v^2/V_v <= chi^2` (Theorem 3.6); the
second-moment bound is attained iff `z*` is a pure tensor (Theorem 3.4),
decidable by a flattening rank (Theorem 3.5), while the variance bound can
also be attained on the affine line `z* + t 1`. The exact product optimum in general is the best
rank-one approximation (4.1) and is **obstructed** for a closed form; exact
branch and bound certifies the enclosures of Proposition 3.8 (`A`:
`[0.96590..., 0.99]`, `G`: `[0.52743..., 0.60]`). The `r0 = 4` fallback is
already covered by the merged, audited [x10-o1-r04-506.md](x10-o1-r04-506.md)
(`FS(4)` stays **OPEN**).

**Epistemic class.** New analytical proofs (Theorems 2.1-2.2, Lemma 3.1,
Theorems 3.2, 3.4-3.7) modulo the audited imports of Sec. 1.2; exact finite
computations and certified rational enclosures
(`verify_506_x10_o1_jointw.py`, blocks `[A]`-`[G]`); explicitly labelled
open remainders (`J* = TB`, `TB cap C_506`, `r0 <= L-1`, shared-one
exclusion, length rigidity, the exact product optimum). Not an audit, not a
Lean result; nothing is upgraded.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; oriented uniform-start reads of common length `L`; `N*`
knows `B` but not `h`; the audited imports at their stated scopes; fixed
`Q <= 1021` with `C = 2^4149`.

**Evidence.** Proofs in Secs. 2-3; exact computations by
`verify_506_x10_o1_jointw.py` (the matrix identities at `L = 2` are checked
entry by entry against a direct read-law enumeration; the slice identity is
exact rational; the product enclosures are exact rational branch-and-bound
certificates with pinned box counts; the purity checks enumerate every
minor).

**Failed approaches.** (i) Hoping that the full-window optimum is itself a
product weight: false in general (the flattening of `z*` has nonzero minors,
e.g. `25/36` on `A`); not used. (ii) Proving the product optimum from the
sum of per-slice maxima: that sum equals `chi^2` exactly, so it gives no
improvement over the trivial bound; not used. (iii) A certified upper end at
`L >= 3` by the same branch and bound: the box count grows with `4^{L-1}`
and no target below `1` was certified within the cap; recorded, not
retried. (iv) `r0 <= L-1` from the vertex-degree circulation: removed by
R-O1P-1, not retried.

**Recommended next packet.** (a) A structure theorem or an exact family
that makes (4.1) solvable at `L >= 3` (e.g. a low-rank `f = mu - mu_C` in
the harmonic decomposition at `r0 = L`, where `f` is pure of degree `L`), or
a proof that some centered product weight always reaches the `J*`
threshold. (b) `TB cap C_506` and the two-petal fronts (shared-one
exclusion, length rigidity), which would empty the two-petal part of `TB`.
(c) Independent audit of this note.

**Branch and commit.** `research/506-s50-o1jointw-20261221`, based on
`origin/optimal-noisy` at `86c20c2c`; this note, its verifier and the O1
gap-map update are committed on it (signed).

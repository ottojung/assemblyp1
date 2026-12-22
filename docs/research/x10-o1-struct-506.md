# The joint-weight optimum is a slice fixed point: exact families, the `L = 2` reduction and the rank-one obstruction (#506, milestone 2, leaf O1, gap-map entry E10)

#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution; the #506
benchmark and the scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Only the
repaired forms of the earlier notes are used, each at its audited scope.
Nothing here changes the branch, the selector or a constant; `O1` stays
**OPEN**.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The cosine form: `kappa(z) = cos_D(z,z*)^2` in the `mu_S`-metric, so `0 <= kappa <= 1` with equality iff `z` is proportional to `z*` | **PROVED here** (Theorem 2.2), a reformulation of the Cauchy-Schwarz step of [x10-o1-jointw-506.md](x10-o1-jointw-506.md) Theorem 2.2 |
| 2 | The exact slice update `U_t(z') = diag(g)^{-1} b`, its exact value `sum_a b_a^2/g_a`, and its monotonicity `R(U_t(z') tensor z') >= R(z)` with equality iff the slice is optimal | **PROVED here** (Theorem 2.3, Corollary 2.4); the inequality is [x10-o1-jointw-506.md](x10-o1-jointw-506.md) Theorem 3.2, restated as an update map |
| 3 | Every maximizer over pure tensors is a common fixed point of all slice updates | **PROVED here** (Corollary 2.4) |
| 4 | The exact recursion `kappa_best(L) <= sum_a w_a kappa_best(a)` over the `4` slices, with `w_a = F_a/sum F`, and equality iff one `z'` is simultaneously optimal for every positive-weight slice | **PROVED here** (Theorem 2.5, Corollary 2.6) |
| 5 | Coordinate-subset families: `kappa_best(L) >= kappa_B^amb` for every `B subset [L]` (the marginal-normalized inequality `kappa_best(L) >= kappa_B^marg` is false); the exact one-factor value `f_t^T diag(mu_t)^{-1} f_t` and the exact single-pattern value `max_a f(a)^2/mu(a)` | **PROVED here** (Theorem 3.1, with the normalization repair R-O1ST-1) |
| 6 | At `L = 2` the problem is exactly `max_v Phi(v)` on `P^3`, `Phi(v) = sum_i (F_i.v)^2/(MU_i.v^2)`, and its critical points solve the symmetric quadratic system `u_i g_i = (Fv)_i`, `v_j h_j = (F^T u)_j` | **PROVED here** (Theorem 3.2) |
| 7 | Exact rational witnesses (pinned 25-digit prefixes, every accepted step certified): `A >= 0.9659008567435505409724076`, `G >= 0.5274309825183425167397552`, `C >= 0.9489796959450965094405548`, `E >= 0.4983434193330018614027864`, all strictly above the [x10-o1-jointw-506.md](x10-o1-jointw-506.md) pins; the `(0,2)`-marginal of `E` gives `kappa_{(0,2)}^marg >= 0.5074818563273244962096736` (ambient `0.34498...`, not a `kappa_best` witness) | **COMPUTED EXACT** (Theorem 3.3, verifier `[F]`, `[H]`; pair normalization R-O1ST-2) |
| 8 | `kappa_best = 1` exactly at `P` and at `B` (the ascent reaches `R(z) = Varf`), so `z*` is a pure tensor there | **PROVED from the computation** (Cauchy-Schwarz; verifier `[E]`) |
| 9 | The exact best product weight in general, and the exact value at `A`, `G`, `C`, `E` | **OPEN / OBSTRUCTED**: best rank-one approximation (Theorem 4.1); at `A` and `G` brackets `[witness, certified]` are known, at `C` and `E` witnesses only, and at `P` and `B` the value is exact |
| 10 | The slice recursion as a certificate at `L = 3`: the weights at `E` are pinned and the weighted slice lower bound is `>= 0.993`, so the recursion cannot certify `E` below `0.993` even if every slice optimum were known | **COMPUTED EXACT** (Theorem 4.2, verifier `[G]`) |
| 11 | The branch-and-bound cap at an `L = 3` slice: at target `999/1000` it exceeds `2000` boxes | **COMPUTED EXACT** (verifier `[G]`), an obstruction for the method only |
| 12 | `J* = TB`, `TB cap C_506`, `r0 <= L-1`, the shared-one exclusion, length rigidity, the branch statement of `O1` | **OPEN / NOT CHANGED**; no label is upgraded |

The honest summary: the joint-weight optimum `(4.1)` is exactly the problem
of maximizing the cosine to `z*` over the Segre variety in the `mu_S`-metric.
It is exactly solvable on the coordinate-subset families, its maximizers are
exactly the common fixed points of the slice updates, and it satisfies an
exact recursion over slices whose certificate value on the pinned `L = 3`
instance is at least `0.993`. At `L = 2` it reduces exactly to a rational
function on `P^3` with a quadratic critical system, and exact rational ascent
pins witnesses that strictly improve the recorded ones; at `P` and `B` the
ascent decides `kappa_best = 1` exactly. No closed form is obtained, no new
`J*` band is closed, and `O1` stays **OPEN**.

## 1. Setting and imports

### 1.1 Benchmark and notation

Exactly as in [x10-o1-jointw-506.md](x10-o1-jointw-506.md) Sec. 1.1 (which
follows [x10-o1-r04-506.md](x10-o1-r04-506.md) Sec. 1.1):
`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`lambda = 14/15`, `alpha = 59/56`; `C_506` the primitive circular DNA truths
of length `h >= L >= 2` with singleton own-length `L`-spectrum fibre; `n`
iid uniform-start oriented length-`L` reads; the estimator sees `n, L,
delta` and the reads, never `h` or `B`. Regimes `R0`-`R4`,
`K = ceil(L sqrt(V^L))`, `K4 = max(64K, ceil((D K L)^{1/4}))`,
`V = 3307/3136`, `D = 4^L`, `R3 = {K <= h < K4}`, `c_B = 1/52500`,
`X5(2)`: `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`.

Letters `[4] = {0,1,2,3}`, patterns `y in [4]^L`, `M = K^{-1}` the inverse
channel (`M(a,y) = 59/56` if `a = y`, `-1/56` otherwise). For a truth `S` and
a candidate circular word `C`, `P_S` and `P_C` are the window laws,
`mu = K^{tensor L} P_S`, `mu_C = K^{tensor L} P_C`, `f = mu - mu_C`,
`D = diag(mu)`, `z* = f/mu`, `Varf = sum_y f(y)^2/mu(y) = f^T D^{-1} f` and
`chi^2 = p^2 h^2 Varf`.

### 1.2 The joint-weight optimum

A weight `w` on full-window patterns has `z = M^{tensor L} w`; the product
weights are exactly the pure tensors `z = tensor_t z_t` of length-`L` vectors
([x10-o1-jointw-506.md](x10-o1-jointw-506.md) Lemma 3.1). With
`R(z) := <f,z>^2/(z^T D z)` and `kappa(z) := R(z)/Varf`, the optimum of the
product arm is

```
kappa_best := max { kappa(z) : z = tensor_t z_t, z^T D z > 0 },          (4.1)
```

and `kappa_best <= 1`, with `kappa_best = 1` iff `z*` is a pure tensor
([x10-o1-jointw-506.md](x10-o1-jointw-506.md) Theorems 3.4-3.5, proved
there; both assume `f != 0`, and if `f = 0` then `kappa = 0` and `z* = 0`).
`(4.1)` is the best rank-one approximation of `f` in the
`D`-weighted norm. For a coordinate set `B subset [L]` the marginal data are
`f_B(y_B) = sum_{y_{[L]\B}} f(y)`, `mu_B(y_B) = sum_{y_{[L]\B}} mu(y)`.
Two normalizations occur and are kept apart:
`kappa_B^marg := max R_B / Varf_B` is `(4.1)` for `(f_B, mu_B)` on
`[4]^B`, and `kappa_B^amb := max R_B / Varf = (Varf_B/Varf) kappa_B^marg`
is the ambient one used in Table 3.1; `Varf_B <= Varf` by the chi-square
data processing
`f_B(y_B)^2/mu_B(y_B) = (sum_y f(y))^2/(sum_y mu(y)) <= sum_y f(y)^2/mu(y)`
in every fibre. [Repair R-O1ST-1 (2026-12-22): the two normalizations were
conflated below; see the repairs at the end.]

### 1.3 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| Full-window optimum | `max_w N_w^2/Var_w = chi^2`, attained at `w* = K^{tensor L} z*`; exact, not an upper bound | [x10-o1-r04-506.md](x10-o1-r04-506.md) Theorems 4.1-4.2 (R-O1R4-3), re-derived in [x10-o1-jointw-506.md](x10-o1-jointw-506.md) Theorem 2.2 |
| Product weights are pure tensors | `z = M^{tensor L} w` pure iff `w` is a product weight | [x10-o1-jointw-506.md](x10-o1-jointw-506.md) Lemma 3.1 |
| Slice decomposition | `kappa(z) <= sum_a w_a cos_a^2`, `sum_a w_a = 1`, `sum_a F_a = Varf`, equality at `z_t = diag(g)^{-1} b` | [x10-o1-jointw-506.md](x10-o1-jointw-506.md) Theorem 3.2 (R-O1JW-2) |
| Attainment and purity | `kappa_best = 1` iff `z*` pure; flattening criterion | [x10-o1-jointw-506.md](x10-o1-jointw-506.md) Theorems 3.4-3.5 (R-O1JW-5) |
| `J*` and cost | `J* = {some (v,c_v) : G_v^2 >= (560 L/C_eff) V_v}`; `(P-complete)` on `J*`; cost `P r q` per read | [x10-o1-jp-506.md](x10-o1-jp-506.md) Definition 5.2, Theorems 5.3, 6.1 (R-O1JP-1..7) |
| Centered-weight bands | `r0 = L`, `r0 = L-1`, `r0 <= 16` in `J*`; the band `17 <= r0 <= L-2` with `r0 (L - span A) = omega(L)` has no certified `O(nL)` read budget | [x10-o1-tb2-506.md](x10-o1-tb2-506.md) Theorems 3.1, Corollaries 3.2-3.4, Sec. 4.2 (R-O1TB2-1..5) |
| Band padding | the `4`-weight full-window arm covers the band up to `L = 8208484465` at `C_eff = C'` | [x10-o1-band-506.md](x10-o1-band-506.md) Theorem 2.3 (R-O1B-1..7) |
| `r0` range | `r0 <= L`; `r0 in [4,L]` for triple-balanced truths | [x7-o1-tb-506.md](x7-o1-tb-506.md) Corollary 4.3 (R-TB1); [x10-o1-pair-506.md](x10-o1-pair-506.md) Corollary 4.2 (R-O1P-1) |

No import is used outside its audited scope.

## 2. The structure of the optimum

Throughout `S` is a truth, `C` a circular word, `mu = mu_S`, `f = mu - mu_C`,
`D = diag(mu)` and `Varf = f^T D^{-1} f`.

### 2.1 The cosine form

**Theorem 2.2 (cosine form; proved here).** Assume `f != 0`. For every `z`
with `z^T D z > 0`,

```
kappa(z) = cos_D(z, z*)^2,      cos_D(u,v) := <u,v>_D / (||u||_D ||v||_D),
<u,v>_D := u^T D v,      ||z*||_D^2 = Varf.                                (2.1)
```

In particular `0 <= kappa(z) <= 1`, and `kappa(z) = 1` iff `z` is
proportional to `z*`.

*Proof.* `<z,z*>_D = z^T D D^{-1} f = <f,z>` and `||z||_D^2 = z^T D z`,
`||z*||_D^2 = f^T D^{-1} f = Varf`; substitute. Equality in Cauchy-Schwarz is
proportionality. `[]`

So `(4.1)` is the maximization of the cosine to `z*` over the pure tensors:
a projection of `z*` onto the Segre variety in the `mu`-metric.

### 2.2 The exact slice update

Fix a coordinate `t`, write `y = (a, y')`, `z = z_t tensor z'`, and for a
length-`(L-1)` vector `z'`

```
b_a := sum_{y : y_t = a} f(y) z'(y'),      g_a := sum_{y : y_t = a} mu(y) z'(y')^2.
```

**Theorem 2.3 (exact slice update; proved here).** Assume `g_a > 0` for every
`a`. Then, for every `z_t`,

```
R(z_t tensor z') <= sum_a b_a^2/g_a,                                       (2.2)
```

with equality iff `z_t` is proportional to `U_t(z') := (b_a/g_a)_{a in [4]}`
(when `b = 0` both sides are `0` for every `z_t`, so the equivalence is read
with the convention that every vector is proportional to the zero vector;
equivalently, for `b != 0` it is the strict statement).
In particular `R(U_t(z') tensor z') = sum_a b_a^2/g_a >= R(z_t tensor z')`.

*Proof.* `R = (sum_a z_t(a) b_a)^2/(sum_a z_t(a)^2 g_a)`. Cauchy-Schwarz with
the weights `g_a > 0`: `(sum_a x_a b_a)^2 = (sum_a (x_a sqrt(g_a)) (b_a/sqrt(g_a)))^2 <= (sum_a x_a^2 g_a)(sum_a b_a^2/g_a)`,
with equality iff `x_a sqrt(g_a)` is proportional to `b_a/sqrt(g_a)`, i.e.
`x_a` proportional to `b_a/g_a`. `[]`

The same inequality is Theorem 3.2 of
[x10-o1-jointw-506.md](x10-o1-jointw-506.md); it is repeated here because the
statements below use it as a map on the Segre variety, not only as a bound.

**Corollary 2.4 (maximizers are fixed points; proved here).** Let `z` be a
maximizer of `(4.1)` with `g_a > 0` for every `a` and every `t`. Then

```
z_t is proportional to U_t(z')  for every t,                              (2.3)
```

and conversely `R(U_t(z')) >= R(z)` for every `z` and `t`, with equality iff
`z_t` is proportional to `U_t(z')`.

*Proof.* If some `z_t` were not proportional to `U_t(z')`, Theorem 2.3 would
give `R(U_t(z') tensor z') > R(z_t tensor z') = R(z)`, contradicting
maximality. The second sentence is the equality statement of Theorem 2.3. `[]`

The update `U_t` depends on `z'` only, not on `z_t`: replacing `z_t` by
`U_t(z')` and updating the same coordinate again returns the same vector. So
`(2.3)` is the exact critical-point system of `(4.1)`, and the rounded ascent
of Sec. 3.3 is an exact monotone walk toward it.

### 2.3 The exact recursion and its equality criterion

With `F_a := sum_{y : y_t = a} f(y)^2/mu(y)` and `w_a := F_a/Varf` (so
`w_a >= 0` and `sum_a w_a = 1` by [x10-o1-jointw-506.md](x10-o1-jointw-506.md)
Theorem 3.2), let `kappa_a` be the slice problem of Sec. 1.2 on `[4]^{L-1}`
with data `f_a(y') = f(a,y')`, `mu_a(y') = mu(a,y')/mu_t(a)`,
`mu_t(a) = sum_{y'} mu(a,y')`.

**Theorem 2.5 (exact recursion; proved here).** For every pure tensor `z`,

```
kappa(z) <= sum_a w_a kappa_a(z'),      hence
kappa_best(L) <= sum_a w_a kappa_best(a).                                  (2.4)
```

Equality holds in `(2.4)` iff there is a `z'` that is simultaneously optimal
for every slice `a` with `w_a > 0`, in which case
`z_t = U_t(z')`, and then `kappa_best(L) = sum_a w_a kappa_best(a)`.

*Proof.* By Theorem 2.3, `kappa(z) <= sum_a w_a cos_a^2` with
`cos_a^2 = <f_a,z'>_{mu_a}^2/(||f_a||_{mu_a}^2 ||z'||_{mu_a}^2) = kappa_a(z')`
(the normalizations agree: `sum_{y'} f_a^2/mu_a = mu_t(a) F_a` cancels). Each
`kappa_a(z') <= kappa_best(a)` gives the second inequality. Equality in the
first step needs `z_t = U_t(z')` (Theorem 2.3); equality in the second needs
`cos_a^2 = kappa_best(a)` for every `a` with `w_a > 0`. Conversely, if `z'`
is simultaneously optimal, `z = U_t(z') tensor z'` attains the bound. `[]`

**Corollary 2.6 (the recursion at the bottom).** At `L = 2` every slice has one coordinate and `kappa_best(a) = 1` (there is no product restriction on a single vector), so `(2.4)` reads `kappa_best <= 1` and is trivial. The recursion first gives information at `L = 3`, and it gives a bound below `1` only if some positive-weight slice has `kappa_best(a) < 1`.

## 3. Exactly solvable families and the `L = 2` reduction

### 3.1 Coordinate-subset families

For `B subset [L]` let `z` be supported on `B`, i.e. `z_t` arbitrary for
`t in B` and `z_t = 1` (all ones) otherwise; `1` is a vector, so `z` is a pure
tensor and `z(y) = z_B(y_B)`.

**Theorem 3.1 (coordinate-subset families; proved here).** For every
`B subset [L]`: `R(z) = R_B(z_B)`, hence
`kappa_best(L) >= kappa_B^amb := max R_B / Varf`. The literal inequality
`kappa_best(L) >= kappa_B^marg` with the marginal normalization is false in
general: at `|B| = 1` with `Varf_B > 0` one has `kappa_B^marg = 1`, while on instance `A`
`kappa_best <= 99/100` (Theorem 4.2). In particular:

1. `|B| = 1`, `B = {t}`: the exact maximum of `R` is
   `f_t^T diag(mu_t)^{-1} f_t = sum_a f_t(a)^2/mu_t(a)`, attained at
   `z_t = f_t/mu_t` when `f_t != 0` (and by any `z_t` with
   `f_t . z_t = 0` when `f_t = 0`), with
   `f_t(a) = sum_{y : y_t = a} f(y)`,
   `mu_t(a) = sum_{y : y_t = a} mu(y)`;
2. `B = [L]` and `z_t = e_{a_t}` (one-hot): `R(z) = f(a)^2/mu(a)`, exactly
   maximized by `a in argmax f(a)^2/mu(a)`.

*Proof.* `f` and `mu` restricted to `B` are their marginals, and the products
over `t in B` of `z_t(y_t)` and of `z_t(y_t)^2` factor out of the sums over
`y`, giving `R(z) = R_B(z_B)`. Hence
`kappa_best(L) = max R / Varf >= max R_B / Varf = kappa_B^amb`, while
`kappa_B^marg` divides by `Varf_B <= Varf`. Item 1:
`max_{z_t} (f_t.z_t)^2/(z_t^T diag(mu_t) z_t) = f_t^T diag(mu_t)^{-1} f_t`
by Cauchy-Schwarz (`mu_t > 0`). Item 2 is direct. `[]`

For `|B| >= 2` the `B`-problem with the marginal normalization is again an
instance of `(4.1)`; at `|B| = 2`
it is solved by the machinery of Sec. 3.2 and the branch and bound of Sec.
4.2. The exact values of Theorem 3.1 on the pinned instances are recorded in
Table 3.1 (they are strictly below the witnesses of Sec. 3.3, so the
families are exact but weak).

### 3.2 `L = 2`: the reduction to `P^3` and the critical system

At `L = 2` write `F` for the `4 x 4` matrix `F_{ij} = f(i,j)`, `MU` for
`MU_{ij} = mu(i,j)`, `F_i` and `MU_i` for its rows.

**Theorem 3.2 (`L = 2` reduction; proved here).** At `L = 2`, for `v != 0`
with `MU_i.v^2 > 0` for every `i`,

```
max_u R(u tensor v) = Phi(v) := sum_i (F_i.v)^2/(MU_i.v^2),   attained at
u_i = (F_i.v)/(MU_i.v^2).                                                  (3.1)
```

Hence `kappa_best = max_{v != 0} Phi(v)/Varf` on `P^3`, and every maximizer
`(u,v)` solves

```
u_i g_i = (F v)_i,      v_j h_j = (F^T u)_j,      g_i = sum_j MU_{ij} v_j^2,
h_j = sum_i MU_{ij} u_i^2,                                                 (3.2)
```

and at every solution `sum_i u_i^2 g_i = <f, u tensor v> = sum_j v_j^2 h_j`.

*Proof.* `(3.1)` is Theorem 2.3 at `L = 2` with `z' = v` and `t = 0` (`g_i` is
`MU_i.v^2`, `b_i` is `F_i.v`). For `(3.2)`: `d/dv_k sum_i r_i^2/g_i` with
`r_i = F_i.v`, `g_i = MU_i.v^2` is
`2 sum_i [u_i F_{ik} - u_i^2 MU_{ik} v_k]` after substituting `u_i = r_i/g_i`,
which vanishes exactly at `(F^T u)_k = v_k h_k`; the first equation of `(3.2)`
is the definition of `u`. The last identity contracts both equations with `u`
and `v`. `[]`

So at `L = 2` the `16`-pattern product problem is exactly a rational
maximization on `P^3` whose critical points are the solutions of the quadratic
system `(3.2)`. The branch and bound of Sec. 4.2 certifies upper ends for
`Phi` by exactly maximizing `u` inside each box of `v`, i.e. it is a box
certificate for `(3.1)`.

### 3.3 Exact witnesses

Throughout this section the following exact rational computation is used.
The **rounded ascent** starts from a pinned rational tensor `z^{(0)}`, and at
step `k` replaces `z_t` by `U_t(z')` normalized to `max_a |z_t(a)| = 1` and
rounded to denominator `10^18`; the step is kept only if `R` strictly
increases, which is checked exactly. The six starts are
`z_t(a) = ((7t + 3a + seed) mod 11) - 5`, replaced by `1` when this is `0`,
for `seed = 0,...,5`; the pair `(0,2)` ascent starts from the all-ones pair.
Every accepted step is therefore an exact certificate, and the terminal value
is an exact rational witness. The terminal point is in general **not** a
fixed point of `(2.3)` (the fixed point is algebraic and the walk is
rational), so no exact fixed-point identity is asserted for it.

**Theorem 3.3 (witnesses; computed exact, verifier `[F]`, `[H]`).** With six
pinned starts and `D = 10^18`:

| Instance | `L` | witness for `kappa_best` | previous pin |
|---|---|---|---|
| `A` | 2 | `>= 0.9659008567435505409724076` | `0.965900769784...` |
| `G` | 2 | `>= 0.5274309825183425167397552` | `0.527430982399...` |
| `C` | 2 | `>= 0.9489796959450965094405548` | `0.948979695943...` |
| `E` | 3 | `>= 0.4983434193330018614027864` | `0.498343419109...` |
| `E`, pair `(0,2)` | 2 | `kappa_{(0,2)}^marg >= 0.5074818563273244962096736` (ambient `0.34498...`, not a `kappa_best` witness) | -- |
| `P` | 2 | `= 1` exactly | `= 1` |
| `B` | 2 | `= 1` exactly | -- |

Each of the first four strictly improves the pinned witness of Proposition
3.8 of [x10-o1-jointw-506.md](x10-o1-jointw-506.md). For `P` and `B` the
ascent reaches `R(z) = Varf`, so `kappa(z) = 1` and, by Theorem 2.2, `z` is
proportional to `z*`: `z*` is a pure tensor and `kappa_best = 1` is decided
exactly (the verifier also checks that all `36` minors of `z*` vanish for
`B` and `P`). For `E`, the `(0,2)`-marginal problem has
`kappa_{(0,2)}^marg >= 0.50748...`, but the corresponding ambient value is
`(Varf_{(0,2)}/Varf) 0.50748... = 0.34498...`, below the full-space witness
`0.49834...`: the marginal value does not improve `kappa_best(E)`. The
verifier certifies `kappa_{(0,2)}^marg <= 19/20` by exact interval branch
and bound (`1535` boxes), i.e. `kappa_{(0,2)}^amb <= 0.64581...`, an upper
end for the subfamily only.

Table 3.1 (computed exact, verifier `[D]`): the exact coordinate-subset values
of Theorem 3.1.

| Instance | one-factor `kappa_B^amb = max_t f_t^T diag(mu_t)^{-1} f_t / Varf` | single-pattern `max_a f(a)^2/mu(a) / Varf` |
|---|---|---|
| `A` | `2565/50602` | `97527/101204` (at `(1,1)`) |
| `B` | `0` | `1/4` (at `(0,0)`) |
| `G` | `0` | `683733/1438588` (at `(0,2)`) |
| `C` | `2084172632974575/9178945910418374` | `6240032923686705/18357891820836748` (at `(2,2)`) |
| `E` | `2523900419165897321850697697610770879925/712002855172722249057922542543481965697967` | `1693830545124042846455138278962901338611286/3560014275863611245289612712717409828489835` (at `(0,1,2)`) |
| `P` | `0` | `1/4` (at `(0,0)`) |

## 4. The obstruction

### 4.1 No closed form: the rank-one problem

**Theorem 4.1 (the obstruction; open).** `(4.1)` is the best rank-one
approximation of the dense tensor `f` in the `D`-weighted norm, i.e. the
projection of `z*` on the Segre variety in the `mu`-metric (Theorem 2.2). The
objective is a ratio of two dense homogeneous polynomials of degree `2L` on
`[4]^L`, restricted to the Segre variety of dimension `3L`. At `L = 2` it is
the rational function `Phi` of Theorem 3.2 on `P^3`, whose critical points
solve `(3.2)`; no closed form for its maximum is recorded. At `L >= 3` the
maximizer is a fixed point of the `4^L`-entry system `(2.3)`, and the exact
maximizers are recorded only in the families of Sec. 3.1 and the pure case.

*Proof.* The identifications are Theorems 2.2, 3.2 and Corollary 2.4;
`dim Segre = 3L` and the degrees are `L` for `<f,z>` and `L` for each of the
two factors of `z^T D z`. No closed form is claimed: the problem is
nonconvex, and the recorded exact solutions are the families of Sec. 3.1 and
the pure case `z*`. `[]`

What is exactly known about the values: `kappa_best = 1` iff `z*` is pure
(imported); the brackets `[witness, certified]` of Sec. 4.2 at `L = 2`; the
exact decision at `P` and `B` (Sec. 3.3). At `A`, `G`, `C`, `E` only brackets
and witnesses are known.

### 4.2 The certified caps

**Theorem 4.2 (certified caps and the recursion diagnostic; computed exact).**

1. At `L = 2` the exact interval branch and bound certifies
   `kappa_best(A) <= 99/100` (`16407` boxes) and `kappa_best(G) <= 3/5`
   (`10743` boxes), against the witnesses of Sec. 3.3. These two caps are
   the audited computation of the verifier `[E]` of
   [x10-o1-jointw-506.md](x10-o1-jointw-506.md) Proposition 3.8; the verifier
   of this note does not rerun them (its block `[G]` checks items 2-3).
2. At `L = 3` the weights of the recursion `(2.4)` at `E` are
   `w = (0.4984350091948926140203662..., 0.0094693358992326437415159...,
   0.4917523591226561746701979..., 0.0003432957832185675679197...)`;
   exact rational slice witnesses give
   `sum_a w_a kappa_best(a) >= 0.993`. Hence the recursion certifies
   `kappa_best(E) <= U` only with `U >= 0.993`, far above the witness
   `0.49834...`: even with every slice optimum known exactly, the recursion
   would not pin `kappa_best(E)` usefully. Whether one `z'` is simultaneously
   optimal for all slices (the equality case of Theorem 2.5) is not decided.
3. At an `L = 3` slice of `E`, the exact branch and bound at target
   `999/1000` exceeds `2000` boxes; the box count grows with `4^{L-1}` and no
   certified upper end below `1` is recorded at `L >= 3`.

*Proof.* Items 1 and 3 are the pinned computations of the verifiers (exact
rationals, box counts asserted). Item 2: the weights are `F_a/Varf`, pinned by
`25`-digit prefixes; the slices' kappa values are exact rational witnesses, so
`sum_a w_a kappa_best(a) >= sum_a w_a kappa_a(z'_a) >= 0.993`. `[]`

### 4.3 The `J*` threshold: what a structure theorem must deliver

The product arm is cheap to read: a product weight at the full window has
`r = L`, `q = 1`, `P = 1`, so `P r q = L` per read
([x10-o1-jp-506.md](x10-o1-jp-506.md) Theorem 6.1), although the product
family has `4^L` members. Membership in `J*` needs
`G_v^2 >= (560 L/C_eff) V_v`, i.e. a numerator large compared with the chain
maximum, not merely a large second-moment ratio: `V_v >= Var_S(Z_v)` gives
`G_v^2/V_v <= G_v^2/Var_S(Z_v)`. Meanwhile `(4.1)` maximizes the
second-moment ratio `N_v^2/E[Z_v^2] = p^2 h^2 kappa`, and
`Var_S(Z_v) <= E[Z_v^2]` makes this a **lower** bound for
`N_v^2/Var_S(Z_v)`, not an upper bound for the `J*` ratio; it does not
control the chain maximum. The upper-bound chain is
`G_v^2/V_v <= N_v^2/Var_S(Z_v) <= chi^2`.

What is closed on the `J*` side (imported audited, Sec. 1.3): `r0 = L` and
`r0 = L-1` ([x10-o1-tb2-506.md](x10-o1-tb2-506.md) Corollaries 3.2-3.3),
`r0 <= 16` for every `L >= 400` (the fixed-degree arm of
[x10-o1-pair-506.md](x10-o1-pair-506.md) Proposition 5.7, which
Corollary 3.4 of [x10-o1-tb2-506.md](x10-o1-tb2-506.md) only reproduces up
to `L = 5067339331`, R-O1TB2-3), all at `C_eff >= C'`, and the band
`17 <= r0 <= L-2` by the padded `4`-weight full-window arm for
`L <= 8208484465` at `C_eff = C'` and `L <= 147753722246` at
`C_eff = C_Q(3)` ([x10-o1-band-506.md](x10-o1-band-506.md) Theorem 2.3,
Corollaries 3.1-3.2). What remains open is the band `17 <= r0 <= L-2`
beyond those crossovers: for `L <= 8212494130` at `C_eff = C'` the
`mu^{r0}` bound still meets the `J*` threshold (R-O1TB2-4), but no `O(nL)`
read budget is certified for every separating `A` there; beyond
`8212494130` neither the threshold nor the cost is certified. At `L = 400`,
`r0 = 200`, `span A <= 199` the exact read cost is `200*201 = 40200 = 100.5 L`
([x10-o1-tb2-506.md](x10-o1-tb2-506.md) Sec. 4.2).

A structure theorem that would close this leaf on the product arm would have
to produce, uniformly in `L` and for every `TB` truth in the band, a product
weight `v` with both `G_v` large and `V_v` small. The exact content of this
note is that the second-moment side of that task is the rank-one problem
`(4.1)`, which is obstructed for a closed form, and that the slice recursion
alone cannot resolve it. This note does not close any `J*` band and does not
exhibit a `TB` truth.

## 5. What is proved and what remains for O1

**Proved here** (modulo the audited imports of Sec. 1.3): the cosine form
(Theorem 2.2), the exact slice update and its monotonicity (Theorem 2.3), the
fixed-point characterization of the maximizers (Corollary 2.4), the exact
recursion with its equality criterion (Theorem 2.5, Corollary 2.6), the
coordinate-subset families with the exact one-factor and single-pattern
values (Theorem 3.1), and the `L = 2` reduction with its critical system
(Theorem 3.2).

**Computed exact / certified**: the improved witnesses and the exact
decisions at `P`, `B` (Theorem 3.3), the `(0,2)`-marginal bracket at `E`
(`kappa^marg`, not `kappa_best`), the recursion weights and weighted slice
bound at `E`, and the box-cap obstruction (Theorem 4.2).

**Open**: the exact best product weight in general (Theorem 4.1); the exact
values at `A`, `G`, `C`, `E`; a certified upper end at `L >= 3` below `1`;
`J* = TB`; `TB cap C_506`; `r0 <= L-1` (R-O1P-1); the shared-one exclusion;
length rigidity. The branch statement of `O1` is **not** proved, so `O1`
stays **OPEN** on `Res400`, and milestone 2 is not claimed.

## 6. Verifier

`python3 docs/research/verify_506_x10_o1_struct.py` (exact integers and
`Fraction`s; `473` checks, total pinned and asserted at the end; every block
failure fatal; about `4` s and `15` MB peak RSS):

* `[A]` the inverse-channel kernels: `M K = I`, the `64` raw `G_2` values,
  and `V < alpha^2`;
* `[B]` for all six instances: `mu` is a positive law, `f` sums to zero,
  `z* mu = f`, `Varf > 0`, `chi^2 = p^2 h^2 Varf`, and `sum_a F_a = Varf`;
* `[C]` the cosine form as `<z,z*>_D = <f,z>` on explicit tensors, the slice
  inequality, the exact slice maximum `sum_a b_a^2/g_a`, and equality iff the
  slice is optimal (on `A`, `G`, `E`);
* `[D]` the families of Theorem 3.1: the exact one-factor and single-pattern
  maxima of Table 3.1, their attainment and their argmax;
* `[E]` the `L = 2` reduction `(3.1)` on five instances, and the exact fixed
  point of `P` and `B` with `u = (28/29)(1,-1,0,0)` and the decision
  `kappa_best = 1` (including all `36` minors of `z*` vanishing);
* `[F]` the six rounded ascents: strict monotonicity at every accepted step,
  the pinned `25`-digit prefixes of Theorem 3.3 and the strict improvement over
  the [x10-o1-jointw-506.md](x10-o1-jointw-506.md) pins;
* `[G]` the recursion at `E`: the four weights, their sum, the inequality on
  explicit tensors with independent `cos_a`, the weighted slice lower bound
  `>= 993/1000`, and the box-cap obstruction;
* `[H]` the pair `(0,2)` marginal at `E`: marginal laws, the witness prefix,
  its domination of the full-space witness, and the certified `1535` boxes at
  target `19/20`;
* `[I]` semantic mutations: a wrong kernel entry breaks `M K = I`; a wrong
  `mu` entry changes the slice update; a wrong `z*` entry breaks the optimal
  value; a target below the certified pair value fails within the cap; a pure
  tensor passes the minor test while an impure one fails; a wrong update
  denominator gives a strictly worse slice.

The verifier checks no analytical proof; its exhaustive statements are
complete only for the stated bounds.

## Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock (leaf
`O1`, `X7'` on the dense-intermediate regime `R3`, gap-map entry `E10`;
estimator knows neither `h` nor `B`; `N_A <= C N*` uniformly in `B >= L`,
`0 < delta <= 1/8`; worst-case `O(nL)`): a structure theorem for the
joint-weight optimum `(4.1)` of the product arm, `max` over pure tensors of
`<f,z>^2/(z^T D z)`, or else the exact obstruction.

**Result.** `(4.1)` is exactly the cosine maximization `cos_D(z,z*)^2` over
the Segre variety (Theorem 2.2). Its maximizers are exactly the common fixed
points of the slice updates `U_t(z') = diag(g)^{-1} b`, each of which never
decreases `R` and is exact in its slice (Theorems 2.3, Corollary 2.4). It
satisfies the exact recursion `kappa_best(L) <= sum_a w_a kappa_best(a)`
with equality iff one `z'` is simultaneously optimal for all positive-weight
slices (Theorem 2.5). The coordinate-subset families are exactly solvable
(Theorem 3.1) and at `L = 2` the problem reduces exactly to
`max_v sum_i (F_i.v)^2/(MU_i.v^2)` on `P^3` with a quadratic critical system
(Theorem 3.2). Exact rational ascent pins witnesses `0.96590...`, `0.52743...`,
`0.94897...` and `0.49834...`, each strictly above the recorded pins, and
decides `kappa_best = 1` exactly at `P` and `B`. The general optimum remains
the best rank-one approximation: no closed form, the recursion at `E` gives
`U >= 0.993`, and the branch and bound at an `L = 3` slice exceeds `2000`
boxes at target `999/1000`. The `J*` band `17 <= r0 <= L-2` is not closed
beyond the pinned padded-arm crossovers (`L <= 8208484465` at `C'`,
`147753722246` at `C_Q(3)`): there no `O(nL)` read budget is certified for
every separating `A`.

**Epistemic class.** New analytical proofs (Theorems 2.2-2.5, 3.1-3.2)
modulo the audited imports of Sec. 1.3; exact finite computations and
certified rational enclosures (`verify_506_x10_o1_struct.py`, blocks
`[A]`-`[I]`); explicitly labelled open remainders (`(4.1)` in general,
`J* = TB`, `TB cap C_506`, `r0 <= L-1`, the shared-one exclusion, length
rigidity). Not an audit, not a Lean result; nothing is upgraded.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; oriented uniform-start reads of common length `L`; `N*`
knows `B` but not `h`; the audited imports at their stated scopes; fixed
`Q <= 1021` with `C = 2^4149`.

**Evidence.** Proofs in Secs. 2-3; exact rational computations by
`verify_506_x10_o1_struct.py` (the witnesses are exact `Fraction`s with
`25`-digit prefixes pinned, every ascent step exactly certified by a strict
increase, the `L = 2` reduction checked identity by identity, the
pair-marginal upper end certified by exact interval branch and bound with a
pinned box count).

**Failed approaches.** (i) Certifying the recursion value `U` at `E` by
branch and bound on the slices: the slices' optima are close to `1` (the
weighted slice witnesses already give `0.993`) and the box cap is hit at
target `999/1000`; recorded, not retried. (ii) Using the exact unrounded
ascent to reach a fixed point: the denominators double in bit length at every
step (`16`, `70`, `387`, `1939`, `9736`, ... bits on `A`), so exact ascent is
limited to a handful of steps; the rounded ascent with exact step
certification replaces it. (iii) Claiming a fixed-point identity for the
rounded terminal point: false (nonzero residual on `A`, `G`, `C`), so only
`P` and `B`, where the fixed point is rational, carry an exact identity.

**Recommended next packet.** (a) A certified upper end at `L = 3` for `E` by
a relaxation with an exact eigenproblem structure (e.g. the PSD relaxation of
the rank-one constraint `u^{tensor 2} = U`, `v^{tensor 2} = V`), or an
interval-Newton isolation of the critical points of `Phi`. (b) The
`TB cap C_506` and two-petal fronts (shared-one exclusion, length rigidity),
which would empty the two-petal part of `TB`. (c) Independent audit of this
note.

**Branch and commit.** `research/506-s50-o1struct-20261222`, based on
`origin/optimal-noisy` at `62e0d12a`; this note, its verifier and the `O1`
gap-map update are committed on it (signed).

## Repairs (2026-12-22, independent audit)

Applied by [x10-o1-struct-506-review.md](x10-o1-struct-506-review.md); every
earlier repair stays in force.

* **R-O1ST-1 (Sec. 1.2, Theorem 3.1, Table 3.1, verdict row 5).** The two
  normalizations of the coordinate-subset problem are separated:
  `kappa_B^marg = max R_B/Varf_B` (the `(4.1)` value of the marginal problem)
  and `kappa_B^amb = max R_B/Varf = (Varf_B/Varf) kappa_B^marg` (Table 3.1).
  Theorem 3.1 proves `kappa_best(L) >= kappa_B^amb`; the literal
  `kappa_best(L) >= kappa_B^marg` is false (`|B| = 1` gives
  `kappa_B^marg = 1`, while `kappa_best(A) <= 99/100`). `Varf_B <= Varf` is
  the chi-square data processing.
* **R-O1ST-2 (Sec. 3.3, Theorem 3.3 table, verdict row 7, Theorem 4.2
  item 2, Ledger Evidence, packet verifier `[H]`).** `0.50748...` is
  `kappa_{(0,2)}^marg`; the ambient value of the same witness is
  `(Varf_{(0,2)}/Varf) 0.50748... = 0.34498...`, below the full-space
  witness `0.49834...`. The certified pair upper end `19/20` is likewise
  marginal (ambient `0.64581...`), an upper end for the subfamily only. The
  packet verifier's cross-normalized comparison is replaced by the ambient
  one (same check count).
* **R-O1ST-3 (Sec. 4.3, first paragraph).** `(4.1)` maximizes
  `N_v^2/E[Z_v^2] = p^2 h^2 kappa`, which is a **lower** bound for
  `N_v^2/Var_S(Z_v)` (`Var <= E[Z^2]`), not an upper bound for the `J*`
  ratio. The upper-bound chain is `G_v^2/V_v <= N_v^2/Var_S <= chi^2`. This
  repeats the confusion removed by R-O1JW-3.
* **R-O1ST-4 (Sec. 4.3, second paragraph).** The every-`L` coverage
  `r0 <= 16` is the fixed-degree arm of [x10-o1-pair-506.md](x10-o1-pair-506.md)
  Proposition 5.7; `x10-o1-tb2-506.md` Corollary 3.4 reproduces it only up to
  `L = 5067339331` (R-O1TB2-3).
* **R-O1ST-5 (Sec. 4.3, second paragraph, Ledger Result).** The band
  `17 <= r0 <= L-2` is covered by the padded arm up to `L = 8208484465` at
  `C'` and `147753722246` at `C_Q(3)`; only beyond those crossovers is the
  `O(nL)` read budget uncertified for every separating `A` (and beyond
  `L = 8212494130` at `C'` the threshold too).
* **R-O1ST-6 (Theorem 2.2, Sec. 1.2, Theorem 3.4 import).** The cosine form
  and the attainment criterion assume `f != 0`
  ([x10-o1-jointw-506.md](x10-o1-jointw-506.md) Theorems 3.4-3.5); if `f = 0`
  then `kappa = 0`, `z* = 0` and the "`kappa_best = 1` iff `z*` pure"
  equivalence fails.
* **R-O1ST-7 (Theorem 2.3, Corollary 2.4, Theorem 3.1 item 1).** The
  "equality iff proportional" statements are read with the convention that
  every vector is proportional to the zero vector (when `b = 0` both sides
  vanish); the one-factor maximum is attained at `z_t = f_t/mu_t` only when
  `f_t != 0`.
* **R-O1ST-8 (Theorem 4.2 item 1, verdict row 9).** The two `L = 2` caps are
  the audited computation of the jointw verifier, not of this note's `[G]`;
  and `L = 2` is not "only brackets": `P` and `B` are exact and `C` has a
  witness only.

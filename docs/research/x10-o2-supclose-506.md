# Exact profile expansion and the exact separation criterion for Lemma 5.2: closure at the KL minimizer, the exact obstruction, and the thresholds at `L = 400` (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **research note, partial result; an exact expansion, an exact
criterion and an exact obstruction.** Session 50, 2026-12-22, branch
`research/506-s50-o2supclose-20261222`, based on `origin/optimal-noisy` at
`39e9d441`. Exactly `epsilon = 1/20` symmetric substitution throughout; no
other noise rate is considered. No Lean, no manuscript change, no milestone
completion.
**`O2`, `E13`, `X8'`, `(P-complete)` and `(P-sound)` on `R2_open`, `(SUP')`
and milestone 2 remain open; no leaf is upgraded.** This note is
**unaudited**; its labels are the note's own.

This note serves the packet recommended as (a) by
[x10-o2-uniform-506-review.md](x10-o2-uniform-506-review.md) §11: the sup
over weights in the separation step of Lemma 5.2, "a localized Bernstein
over `beta` near the KL minimizer with the exact curvature, and the exact
profile expansion". It works on [r2-sup3-506.md](r2-sup3-506.md) §5.2 in its
repaired form (audits [r2-sup3-audit-506.md](r2-sup3-audit-506.md),
[r2-sup3-reaudit-506.md](r2-sup3-reaudit-506.md); repairs `R1-R14` in
force) and on [x10-o2-uniform-506.md](x10-o2-uniform-506.md) with its
repairs `R-O2U-1..7`. It does not reopen any recorded failed approach.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented
reads of common length `L`; the estimator gets neither `h` nor `B`).

Companion finite check:
[`verify_506_x10_o2_supclose.py`](verify_506_x10_o2_supclose.py) (standard
library only; exact `int`/`Fraction` arithmetic; logarithms as certified
rational intervals from a positive `atanh` series with a geometric
remainder; no floating point in any decision; no randomness; every block
fatal on failure; `156` checks, pinned; ten semantic mutations that are
required to fail). It checks finite instances and exact arithmetic of
Sec. 2-Sec. 5; it checks no analytical proof.

## 0. Verdicts, in packet order

| # | Packet item | Verdict |
|---|---|---|
| 1 | Close the sup over weights for `h < H_0` | **NOT CLOSED; REDUCED TO A SCALAR CRITERION, WITH AN EXACT OBSTRUCTION.** Theorem 3.1 is the exact profile expansion: around the KL minimizer `beta_0`, `Z_{beta_0+d}` equals `Z_{beta_0}` plus the linear score term `d·Q`, minus the exact curvature term `(J/2) d^T H d`, plus an explicit remainder; `E[Q^TH^{-1}Q] = J(k - 1^TH^{-1}1)` exactly. Theorem 3.3 is the localized Bernstein bound with `h`-free constants. Theorem 4.1 states the exact criterion: the separation for a submodel `W` is proved once `J kappa(W) > M + (fluctuation)` and is **impossible** once `J kappa(W) <= M - G(x)`, where `kappa(W) = min_beta KL(q||p_beta)`; the second half is method-independent (Cantelli), not a limitation of Bernstein. The exact values at `L = 400` are in Sec. 5: the pair `V_3 = S` has `1.887 < kappa < 1.888` and is closed at every `J >= 30L`; for a one-word submodel at mass deficit `1/h` the closure holds for `h <= 123420` and the obstruction for `h >= 257039` (Theorem 5.2), so the recorded `H_0 = 3014267` of [x10-o2-uniform-506.md](x10-o2-uniform-506.md) is replaced on the obstruction side by `257039`. |
| 2 | If obstructed: the exact best bound and the exact gap | **DELIVERED.** The exact gaps at `s = 1/h` are `123420 < h < 257039` for the one-word submodel and `9149 < h < 257039` for all submodels at the proved floor (between `H_close` and `H_fail`; the intervals come from the fluctuation terms of Theorem 3.3). For `h < H_0` the sup is closed at every `J >= 30L` at the pair but **not** at a one-word submodel with mass deficit `1/h` unless `h <= 123420`; the missing input is exactly a lower bound on `kappa` over `R2_small` (equivalently on the mass deficit and the interior geometry). The Pinsker floor is `kappa >= (98/75) s_W^2` (proved), while the exact vertex coefficients at `d = 1, 2` are `23128/435` and `1053290672/20170305` (computed exact); the infimum over interior `q_in` is **OPEN**. |
| 3 | What is proved and what remains for `O2` | **`O2` stays OPEN.** Proved here: the exact profile expansion (Theorem 3.1), the exact curvature identity (Theorem 3.2), the localized profile bound (Theorem 3.3), the exact criterion (Theorem 4.1), the exact one-word closed form and lower bound (Theorem 2.2, Lemma 2.3), and the Pinsker floor (Lemma 5.1). Imported audited: the setting, `R2_small`, `|U| <= 3`, the selection rule, `M = L`, `Var(ell) <= chi2`, the floor constants, `(DET)` and the profile e-value bound. Computed exact (evidence only): the pair `kappa`, the vertex coefficients, `H_close`, `H_fail`. Open: the sup over interior `q_in`, the exact `kappa` on `R2_small`, `(SUP')` on `R2_open`, the branch `X8'`, `O2`, `E13`, milestone 2. |

Nothing open is called proved. No lower bound for general `O(nL)`
word-RAM algorithms is claimed.

Labels: **proved here** is a mathematical argument in this note;
**imported audited** a statement of a merged note with its recorded audit
status; **computed exact** a finite exact computation, evidence for the
listed instances only; **computed float** is not used for any decision;
**open** no proof.

## 1. Setting, notation and imports

### 1.1 The selection step (imported audited)

`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`;
`C_506 = C_506(L)` is the class of primitive circular DNA words `S` with
`h = |S| >= L >= 2` and singleton own-length `L`-spectrum fibre; reads are
`n` iid oriented uniform-start length-`L` windows with every coordinate
independently substituted with probability `1/20`; `R2 = {S in C_506 :
ceil(6L/5) <= h < K}`, `K = ceil(L sqrt(V^L))`, `V = 3307/3136`, and
`R2_open = R2 \ (W_band u H_gamma3)` at `L >= 400`
([r2-open-wspec-506.md](r2-open-wspec-506.md) §1.1, repaired form `R1-R4`,
**imported audited**). `Kguard(L) = L 2^{ceil(L/25)} + L` and `K <= Kguard`
(**imported audited**, [r2-sup2-506.md](r2-sup2-506.md)).

Fix the slice of this note: `S in C_506 cap R2`, `L >= 400`,
`tau = 8L/25 - 1`, `G_tau` the graph on the distinct `L`-windows with edges
`d(w,w') < tau`, `G` a component of `G_tau` with at most `3` distinct
windows and diameter at most `2` (the class `R2_small` of
[r2-sup5-506.md](r2-sup5-506.md), **imported audited with repairs**), and
`U` the set of coordinates at which the windows of `G` are not all equal;
`|U| <= 3` ([r2-sup3-506.md](r2-sup3-506.md) Lemma 5.1, **imported
audited**). Write `c_G = |{w in G}|`, `M_G = sum_{w in G} m_w`,
`beta*_w = m_w/M_G`; then `c_G <= M_G <= h`, `c_G <= 3`, and
`sum_w beta*_w = 1`.

A cluster is a set of `J` reads, iid from the mixture

```
q(y) = sum_{w in G} beta*_w q_w(y),      q_w(y) = prod_{i in U} K(w_i, y_i),
y in Z_4^U,                                                        (1.1)
```

on an exact cluster ([r2-sup3-506.md](r2-sup3-506.md) Lemma 4.1(2),
**imported audited**). Candidate models are `W`, at most three distinct
words of the form (plurality word outside `U`, letters `a(i)` at `i in U`),
with weights `beta` on the simplex,

```
p_{W,beta}(y) = sum_{w in W} beta_w prod_{i in U} K(w_i, y_i),      (1.2)
loglik(W) = max_beta sum_{r=1}^J log p_{W,beta}(Y_r).
```

Selection: the smallest model whose `loglik` is within the margin `M = L`
of the maximum over all models, ties broken lexicographically
([r2-sup3-506.md](r2-sup3-506.md) §5.2 with `R4` and the selection
condition of `R-O2FL-4`, **imported audited**). `(DET)` is the split-set
condition `J/h^2 >= 2 ln(8 L Bcap/eps)` of Lemma 5.1 (ibid.,
**imported audited**).

For a model `W` of `k = |W|` words and `beta` in its simplex put

```
p_beta = p_{W,beta},   ell_beta = log(p_beta/q),
Z_beta  = sum_{r=1}^J ell_beta(Y_r),   KL_beta = -E_q ell_beta,
chi2_beta = chi2(q||p_beta) = sum_y (q-p_beta)^2/p_beta,
kappa(W) = min_{beta in Delta_W} KL_beta.                          (1.3)
```

### 1.2 Imports at their repaired scope

* The benchmark, `C_506`, `R2`, `K`, `Kguard`: [r2-sup2-506.md](r2-sup2-506.md), [r2-open-wspec-506.md](r2-open-wspec-506.md) (**imported audited**).
* `R2_small`, `tau`, `G_tau`, `c_G <= 3`, diameter `<= 2`: [r2-sup5-506.md](r2-sup5-506.md), [r2-sup3-506.md](r2-sup3-506.md) §1.1 (**imported audited**).
* `|U| <= 3`, the cluster lemma, the selection rule, the margin `M = L`, `(DET)`: [r2-sup3-506.md](r2-sup3-506.md) §4-§5.2 with `R1-R14` and `R-O2FL-4` (**imported audited**).
* `Var(ell_beta) <= chi2_beta` and `E_q (log X)^2 <= chi2(q||p)` for `X = p/q`: [x10-o2-fluct-506.md](x10-o2-fluct-506.md) Theorem 4.1 with `R-O2FL-1..6` (**imported audited**).
* The `h`-uniform floor `K >= 1/60` and `b_beta <= 6 ln 60 + ln 3 < 25.67`: [x10-o2-uniform-506.md](x10-o2-uniform-506.md) Theorem 2.1 with `R-O2U-1..7` (**proved there, audited**).
* The profile e-value bound `P(max_{W,beta} sum_r log(p_beta/q) >= G(x)) <= e^{-x}`, `G(x) = 1 + x + 2 ln(1944000 J) + 18 ln 2`: [x10-o2-uniform-506.md](x10-o2-uniform-506.md) Theorem 3.2 (**proved there, audited**).
* The ladder parameters `V_2`, `V_3 = S`, `V_4`: [x10-o2-support-506.md](x10-o2-support-506.md) §2 with `R-O2SU-1..7` (**imported**).

## 2. Exact local structure

**Lemma 2.1 (floor ratio). [proved here]** For every `beta` on the simplex
of a model `W` with `k <= 3` words and every pattern `y`,

```
p_beta(y) >= (1/k) max_{w in W} q_w(y) >= (1/3) max_{w in W} q_w(y),
q(y) >= (1/c_G) max_{w in G} q_w(y) >= (1/3) max_{w in G} q_w(y).
```

Consequently `max_{w in W} q_w(y)/p_beta(y) <= 3` and
`|d·p_beta(y)|/p_beta(y) <= 3 ||d||_1` for every `d` with `sum d_i = 0`.

*Proof.* `p_beta = sum_w beta_w q_w >= (max_w beta_w) q_{w'}` for every
`w'`, and `max_w beta_w >= 1/k`. The same for `q` with `c_G` in place of `k`
and `c_G <= 3`. `[]`

**Theorem 2.2 (exact one-word local functions). [proved here; the exact
identities are also checked in verifier Block B]** Fix one coordinate with
`a != b`, `q_s = (1-s) K(a,.) + s K(b,.)` and `p = K(a,.)`. Then

```
KL(q_s||p) = (19/20 - (14/15)s) ln((19/20 - (14/15)s)/(19/20))
           + (1/60 + (14/15)s) ln((1/60 + (14/15)s)/(1/60)),
chi2(q_s||p) = s^2 K_1,      K_1 = 45472/855 = 53.1836...,           (2.1)
sum_y K(a,y)^2/K(b,y) = 46327/855 = 1 + K_1,
```

and over `d` differing coordinates
`chi2 = (1 + s^2 K_1)^d - 1`, `KL = d * KL(q_s||p)`.

*Proof.* The ratios are `q_s(a)/p(a) = 1 - (14/15)s/(19/20)`,
`q_s(b)/p(b) = 1 + 14 s`, `q_s(c) = p(c)` for the other two letters; the
displayed `KL` is their `q`-weighted log sum. The chi-square is the
polynomial `sum_y (q_s-p)^2/p`; the `s^2` coefficient is
`sum_y (dq/ds)^2/p = K_1` and the `s` and constant terms cancel, so it is
exactly `s^2 K_1` (verified symbolically in Block B at exact rationals).
The product formula `1 + chi2(prod q_i || prod p_i) = prod_i (1 + chi2_i)`
gives the last line. `[]`

**Lemma 2.3 (proved lower bound). [proved here]** For `0 <= s <= 1/400`,

```
KL(q_s||p) >= 20 s^2.
```

*Proof.* With `A = (14/15)s`, `q_a = 19/20 - A`, `q_b = 1/60 + A`, and
`ln(1-x) >= -x - x^2/(2(1-x))` (for `0 <= x < 1`),
`ln(1+y) >= y - y^2/2` (for `y >= 0`), the display of (2.1) gives
`KL >= s^2 K_1 - A^2/1.9 - 30 A^2 - 1800 A^3`
`>= (53.18 - 26.6) s^2 - 1480 s^3 >= 20 s^2` for `s <= 1/400`. `[]`

The exact values at `s = 1/400`: `KL in (0.00015907, 0.00015908)`,
`chi2 = 1421/4275000`, `Var in (0.00033190, 0.00033191)` (computed exact,
Block B). The recorded scale `Theta(h^{-2})` of `R-O2U-1` is unchanged.

## 3. The exact profile expansion and the localized bound

**Theorem 3.1 (exact profile expansion). [proved here]** In the setting of
Sec. 1, fix a model `W`, let `beta_0` be a minimizer of
`beta -> KL(q||p_beta)` on the simplex, `p_0 = p_{beta_0}`,
`w(y) = (p_{W,i}(y)/p_0(y))_i`, and for `d = beta - beta_0` put

```
Z_0 = sum_{r=1}^J log(p_0(Y_r)/q(Y_r)),      Q_i = sum_{r=1}^J (w_i(Y_r) - 1),
H_ij = sum_y q(y) p_{W,i}(y) p_{W,j}(y) / p_0(y)^2.                  (3.1)
```

Then `H` is symmetric and positive semidefinite, and for every `d` with
`||d||_1 <= 1/6`,

```
Z_{beta_0+d} = Z_0 + d·Q - (J/2) d^T H d + R,
|R| <= 8 ||d||_1 sum_{r=1}^J (d·w(Y_r))^2.                          (3.2)
```

If `beta_0` is interior, then `sum_y q(y) w_i(y) = 1` for every `i` and
`E_q Q = 0`; moreover `Cov(Q) = J (H - 11^T)`, and on the tangent space
`{sum_i d_i = 0}`, `d^T Cov(Q) d = J d^T H d`.

*Proof.* `Z(beta_0+d)` is `C^2`; Taylor's formula with the Lagrange
remainder gives the second-order display with
`R = (1/3) sum_r (d·p(Y_r))^3/p_xi(Y_r)^3` for some `xi` on the segment.
By Lemma 2.1, `p_xi >= p_0 - ||d||_1 max_w q_w >= p_0(1 - 3||d||_1) >= p_0/2`
for `||d||_1 <= 1/6`. Then
`|d·p|^3/p_xi^3 <= 8|d·p|^3/p_0^3 <= 8 (d·w)^2 |d·w| <= 24 ||d||_1 (d·w)^2`
by Lemma 2.1, and summing over reads gives (3.2). `H` is a sum of rank-one
terms. The interior first-order condition is
`sum_y q p_i/p_0 = mu` for every `i`, and summing against `beta_{0,i}`
gives `mu = 1`. Then `E Q_i = J(1 - 1) = 0`, and
`Cov(Q_i,Q_j) = J(sum_y q p_i p_j/p_0^2 - 1) = J(H_ij - 1)`. `[]`

**Theorem 3.2 (exact curvature gain). [proved here]** With the notation of
Theorem 3.1 and `beta_0` interior,

```
E[ Q^T H^{-1} Q ] = J (k - 1^T H^{-1} 1),
```

and on the tangent space `{sum_i d_i = 0}` the restriction of `Cov(Q)`
equals `J` times the restriction of `H`, so
`tr((H|)^{-1}(Cov|)) = k - 1` exactly. At the pair
(`k = 2`, `W = {AC,GT}`, `beta_0 = (1/2,1/2)`) the exact rational Hessian has
`1^T H^{-1} 1 = 1`, hence `E[Q^T H^{-1}Q] = J` and
`E[(1/(2J)) Q^T H^{-1}Q] = 1/2` (verifier Block C).

*Proof.* `Cov(Q) = J(H - 11^T)` (Theorem 3.1), so
`E[Q^TH^{-1}Q] = tr(H^{-1}Cov(Q)) = J(k - 1^TH^{-1}1)`. On the tangent
space `d^T 11^T d = (d·1)^2 = 0`, so the two restrictions agree and the
trace is `k-1`. `[]`

The profile gain `(1/(2J))Q^TH^{-1}Q` is therefore centred at
`(k - 1^TH^{-1}1)/2`; its deviation is Bernstein-controlled because each
coordinate of `v - 1` lies in `[-1,2]` (Lemma 2.1: `0 <= v_i <= 3`) and has
variance `H_ii - 1`. Theorem 3.3 controls the actual maximum and is what
Sec. 4 uses.

**Theorem 3.3 (localized profile Bernstein). [proved here from imported
audited constants]** For every model `W`, every `t >= 0`,

```
P( max_{beta in Delta_W} Z_beta >= -J kappa(W) + sqrt(2 J chi2_max(W) t)
        + (2/3) B t + 3 ) <= (3J)^{k-1} e^{-t},                        (3.4)
chi2_max(W) = max_beta chi2(q||p_beta),     B = 6 ln 60 + ln 3 < 25.67.
```

*Proof.* For a fixed `beta`, `ell_beta(Y_r)` are iid with mean `-KL_beta`,
variance at most `chi2_beta` (`Var(ell) <= chi2`, **imported audited**) and
centred sup norm at most `b_beta <= B` (Theorem 2.1 of
[x10-o2-uniform-506.md](x10-o2-uniform-506.md), **imported audited**).
Bernstein's inequality gives
`P(Z_beta >= -J KL_beta + sqrt(2 J chi2_beta t) + (2/3) b_beta t) <= e^{-t}`;
since `KL_beta >= kappa(W)`, `chi2_beta <= chi2_max(W)` and
`b_beta <= B`, the same bound holds with the displayed right-hand side.
Finally `|Z_beta - Z_beta'| <= J * 3 ||beta-beta'||_1` by Lemma 2.1, so an
`l_1` net of spacing `1/J` (at most `(3J)^{k-1}` points) and a union bound
add the `3` of (3.4). `[]`

## 4. The exact criterion

**Theorem 4.1 (exact criterion). [proved here]**

1. **Closure.** If for every model `W` with `|W| < c_G`
   `J kappa(W) - M > sqrt(2 J chi2_max(W) t) + (2/3) B t + 3 + (k-1) ln(3J)`,
   then with probability at least `1 - e^{-t}` the separation
   `S_beta = -Z_beta > M` holds for every strict submodel `W` and every
   `beta in Delta_W`.
2. **Obstruction (method-independent).** Let `W` be a strict submodel and
   `beta_0` a minimizer of `KL`, `V_0 = Var_q(log(p_0/q))`. If
   `J kappa(W) <= M - G(x) - a` with `a >= 0`, then

   ```
   P( G is selected ) <= e^{-x} + 1 - a^2/(J V_0 + a^2).              (4.1)
   ```

*Proof.* (1) is Theorem 3.3 with `t` replaced by `t + (k-1)ln(3J)` and the
sign `Z_beta < -M`.
(2) On the e-value event `max_{W',beta} sum_r log(p_beta/q)(Y_r) <= G(x)`
(Theorem 3.2 of [x10-o2-uniform-506.md](x10-o2-uniform-506.md), **imported
audited**) of probability `>= 1-e^{-x}`, if `G` is selected then `W` is not
within `M` of the maximum, so
`loglik(W) < max - M <= sum_r log q(Y_r) + G(x) - M`, i.e.
`Z_W < G(x) - M`. Now `Z_W` has mean `-J KL_0 >= -J kappa(W)` and variance
at most `J V_0` (`Var(ell) <= chi2`, **imported audited**). By Cantelli,
`P(Z_W >= mu - b) >= b^2/(J V_0 + b^2)` for `b >= 0`; with
`mu - b = G(x) - M`, `b = -J KL_0 + M - G(x) >= a`, and the function
`b -> b^2/(J V_0 + b^2)` is increasing. `[]`

Theorem 4.1 makes the sup over weights an exact statement about the scalar
`kappa = min_{|W|<c_G} kappa(W)`: closure above `M + fluctuation`,
impossibility below `M - G(x)`. The two constants are the exact curvature
`V_0` and the exact minimizer `kappa(W)`.

## 5. Exact constants at `L = 400`

All values of this section are **computed exact** (verifier Blocks C-F) or
**proved here** as marked; they are evidence for the listed instances only.
`L = 400`, `Kguard = 26214800`, `Jmax = 60 L Kguard = 629155200000`,
`M = 400`, `x = 50`, `G_max(50) in (146.7, 146.8)`.

### 5.1 The explicit pair

At the pair `V_3 = S` (`h = 3L = 1200`, `U` = the two connector
coordinates, `G = {AC, GT, CA}`, `beta* = (1/3,1/3,1/3)`):

| `W` | `beta` at the minimizer | certified `kappa(W)` |
|---|---|---|
| `{AC}` | `(1)` | `> 3.990` |
| `{AC,GT}` | `(1/2,1/2)` | `1.887 < kappa < 1.888` |

Hence `1.887 < kappa < 1.888` (Theorem 4.1's criterion at
`J = 30L = 12000`: `J kappa > 22644 > M = 400`, closed; the fail threshold
`M - G(50)` is far below).

### 5.2 The small-deficit coefficients

For a one-word submodel `W = {w1}` with mass deficit `s = 1 - beta*_{w1}`
(so `s >= 1/h`), `kappa(W) = KL_1(s)` per differing coordinate (Theorem
2.2). The proved facts at `s = 1/400` are `KL_1 >= 20 s^2 = 1/8000` (Lemma
2.3) and `chi2_1 = s^2 K_1 = 1421/4275000` exactly, with `Var <= chi2`; at
`s = 2/3`, `KL_1 = 1.98 +- 0.001`.

For a two-word submodel `W = {w1,w2}` with outside mass `s_W`, evaluated
at the vertex `q_in = q_{w1}` (the exact Schur complement `C - B^2/bb` of
the local quadratic form, pure rational arithmetic), the exact coefficient
`Aq = lim kappa/s_W^2` satisfies `kappa <= (Aq/2) s_W^2 + O(s_W^3)`
(an upper bound, because `q_{w1}` is one feasible interior point):

| `d` | min of `Aq` over all ordered triples | attained at |
|---|---|---|
| `1` | `23128/435 = 53.1724...` | `((0),(1),(2))` |
| `2` | `1053290672/20170305 = 52.2199...` | `((0,0),(1,1),(0,1))` |

The infimum over interior `q_in` of the segment is **OPEN**; it lies
between the Pinsker floor `98/75` and these vertex values.

**Lemma 5.1 (Pinsker floor). [proved here]** For every strict submodel `W`
with outside mass `s_W = 1 - sum_{w in W} beta*_w`,

```
kappa(W) >= (98/75) s_W^2.
```

*Proof.* For `p` in `conv{q_w : w in W}` and `q = (1-s_W) q_in + s_W q_out`,
`dist(q, conv W) >= s_W dist(q_out, conv W)` in the TV metric (the distance
function is `1`-Lipschitz, and `q_in` lies in the hull). Distinct `q_w` have
`TV(q_w,q_w') >= 14/15` (one differing coordinate, data processing), so for
`|W| <= 2` the distance from a third point to the hull is at least the
altitude `(14/15) sqrt(3)/2`; `KL >= 2 TV^2` gives `2 (49/75) = 98/75`.
`[]`

### 5.3 The thresholds at `s = 1/h`

With `J = Jmax`, `M = 400` and the evaluation point `t = 111` (a free
parameter), a closure threshold is the largest `H` with
`(J c/H^2 - M)^2 >= 2 J v t/H^2` when `kappa = c h^{-2}` and
`V <= v h^{-2}`, and `H_fail` is the smallest `H` with
`J c/H^2 <= M - G(50)`:

| quantity | `c` | `v` | exact value |
|---|---|---|---|
| closure, all-model floor, crude variance | `98/75` | `K_2` | `1282` |
| closure, all-model floor, exact one-word variance | `98/75` | `K_1` | `9149` |
| closure, one-word, crude variance | `K_1/2` | `K_2` | `25717` |
| closure, one-word, exact variance | `K_1/2` | `K_1` | `123420` |
| obstruction, one-word (and vertex two-word) coefficient | `K_1/2` | -- | `257039` |
| recorded threshold `H_0` ([x10-o2-uniform-506.md](x10-o2-uniform-506.md) Corollary 4.3) | -- | -- | `3014267` |

**Theorem 5.2 (exact gap at `s = 1/h`). [proved here from computed exact constants]**
At `L = 400`, `J = Jmax`, `h >= 480`, `s = 1/h`:
`h <= 123420` implies the separation is proved for a one-word submodel
with probability `>= 1 - 2^{-50}`; `h <= 9149` implies it for every
submodel at the proved Pinsker floor and the exact one-word variance;
`h >= 257039` implies that the selection of `G` fails against a one-word
submodel with `P(select G) <= a^2/(J V_0 + a^2) + 2^{-50}`,
`a = M - G(50) - J kappa` (in particular at `h = 2 H_fail` the failure
probability is at least `0.996 - 2^{-50}`). The interval
`9149 < h < 257039` is **OPEN** (the one-word part closes up to `123420`).

The obstruction half replaces `H_0 = 3014267` by `257039`, a factor
`11.7`: the recorded threshold used the worst-case chi-square bound
`K_2 s^2 = (1+K_1)^2 - 1` per window pair, while the exact two-point
chi-square is `K_1 s^2` per differing coordinate (Theorem 2.2) and the
exact KL is `(K_1/2) s^2` to second order. The exact gap between the two
thresholds is the fluctuation term `sqrt(2 J chi2 t) + (2/3) B t` of Theorem 3.3.

**Remark 5.3 (under the guard `(DET)`). [proved here from imported
audited `(DET)` + computed exact constants]** If `(DET)` holds then
`J/h^2 >= 2 ln(8 L Bcap/eps) >= 97.8` at `L = 400`, `Bcap >= h >= 480`,
`u = 50`. Then the mean separation at the exact one-word coefficient is
`J (K_1/2)/h^2 >= 97.8 * 26.59 = 2600 > M`; at the Pinsker floor `98/75`
it is `97.8 * 1.306 = 127.7 < M`, so `(DET)` alone does **not** prove the
multi-word separation at the proved floor. The exact interior infimum is
the remaining input.

## 6. What is proved and what remains for `O2`

**Proved here.** Lemma 2.1, Theorem 2.2, Lemma 2.3, Theorem 3.1, Theorem
3.2, Theorem 3.3, Theorem 4.1, Lemma 5.1, Theorem 5.2, Remark 5.3.

**Imported audited.** The setting, `R2_small`, `|U| <= 3`, the cluster
lemma, the selection rule and `M = L`, `(DET)`, `Var(ell) <= chi2`, the
`h`-uniform floor constants, the profile e-value bound, the ladder
parameters (Sec. 1.2).

**Computed exact (evidence only).** The pair values of Sec. 5.1, the
vertex coefficients of Sec. 5.2, the thresholds of Sec. 5.3, and the
brackets of Sec. 2.

**Open.** The infimum of `kappa(W)/s_W^2` over interior `q_in` (between the
Pinsker floor `98/75 = 1.306...` and the vertex values `> 26.1`); the exact
`kappa` on `R2_small` as a function of the mass vector; a lower bound on the
mass deficit beyond `s >= 1/h` and `s != 1/h` (`R-O2U-7`); `(SUP')` on
`R2_open`; the weight clause `(I)`; the branch `X8'` with `(P-complete)` and
`(P-sound)`; `O2`, `E13` and milestone 2. `O2` stays **OPEN**.

## 7. Failed approaches

* **Closing the separation by a sup-norm union bound over the simplex.**
  The sup norm is `h`-uniform (Theorem 2.1 of the uniform note), so the
  failure is the mean, not the `h`-dependence; Theorem 4.1(2) shows the
  event is likely once `J kappa <= M`.
* **Using `K_2 s^2` as the fluctuation scale.** It is the triangle-inequality
  bound for a general mixture; at a differing coordinate the exact
  chi-square is `K_1 s^2` (Theorem 2.2), which is why the exact threshold
  `H_fail = 257039` is much smaller than `H_0 = 3014267`.
* **Treating the profile maximum as a `sqrt(J t)` fluctuation.** The exact
  expansion exhibits the curvature `H` at the minimizer and the gain
  `(1/(2J))Q^TH^{-1}Q` with exact mean `(k - 1^TH^{-1}1)/2` (Theorem 3.2);
  the crude sup-norm route additionally fails on the mean (Theorem
  4.1(2)).
* **A universal `kappa >= c s_W^2` with a large `c` from the triangle
  inequality in TV.** The exact vertex coefficients are `> 26` but the
  Pinsker floor is only `98/75`; the gap between them is the open interior
  infimum, so no claim of a large universal constant is made.

## 8. Ledger

* **Question.** Can the sup over weights in the separation step of Lemma
  5.2 be closed for `h < H_0`, and if not, what is the exact best bound and
  the exact gap?
* **Result.** The sup over `beta` is exactly reduced to the scalar
  `kappa(W) = min_beta KL(q||p_beta)`: the exact profile expansion
  (Theorem 3.1) gives the localized Bernstein bound (Theorem 3.3), the
  separation is proved once `J kappa > M + fluctuation` and is impossible
  once `J kappa <= M - G(x)` (Theorem 4.1, the second half method-
  independent). At `L = 400` the pair has `1.887 < kappa < 1.888` and is closed
  at every `J >= 30L`; for a one-word submodel at `s = 1/h` the closure
  holds for `h <= 123420` and the obstruction for `h >= 257039` (Theorem
  5.2), replacing `H_0 = 3014267` on the obstruction side. The exact gap
  `123420 < h < 257039` and the sup over interior `q_in`
  (`98/75 <= kappa/s_W^2 <= 26.1`) stay open.
* **Epistemic class.** Proved here: Lemma 2.1, Theorems 2.2, 3.1, 3.2,
  3.3, 4.1, Lemma 5.1, Theorem 5.2 (from computed exact constants),
  Remark 5.3. Imported audited: the setting and the constants of Sec. 1.2.
  Computed exact: the finite values of Sec. 5. Open: the items of Sec. 6.
  No general lower bound for `O(nL)` algorithms is claimed.
* **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 400`;
  `S in C_506 cap R2`; `R2_small` (`c_G <= 3`, diameter `<= 2`); the exact
  cluster of Lemma 4.1; `Uhat = U` where the selection rule is used;
  `J <= m <= 60 L Kguard`; `M = L`.
* **Evidence.** The proofs above and
  [`verify_506_x10_o2_supclose.py`](verify_506_x10_o2_supclose.py) (`156`
  exact checks, ten semantic mutations, about `10` s and well under `1.5`
  GB peak).
* **Failed approaches.** Recorded in Sec. 7.
* **Recommended next packet.** (a) The exact infimum of `kappa(W)/s_W^2`
  over interior `q_in` for two-word `W` (a finite rational optimization per
  configuration at `|U| <= 2`, with a certified branch and bound; the vertex
  values are already `> 26`). (b) A lower bound on the mass deficit `s` on
  `R2_small` beyond `R-O2U-7` (`s != 1/h`), which would move the threshold
  `H_fail` down. (c) The profile-calibrated selection rule with margin
  `O(1)` instead of `L`, which would remove the `M = L` margin from the
  criterion.
* **Branch and commit.** `research/506-s50-o2supclose-20261222`, based on
  `origin/optimal-noisy` at `39e9d441`; see the tip commit for this note and
  the verifier. Unaudited.

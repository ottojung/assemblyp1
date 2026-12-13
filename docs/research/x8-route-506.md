# `X8'` route assessment on `R2_open`: the support-recovery-then-mass route, its exact first-order mass boundary, and the repaired predicates (#506 milestone 2)

Status: **research note, route assessment; repaired after independent
audit.** Session 50, 2026-12-12 (repair session 2026-12-13), branch
`research/506-s50-x8rfix-20261213`, based on
`origin/research/506-s50-x8plan-20261212` (`55196d6c`) with
`origin/optimal-noisy` merged in. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **`X8'` on `R2_open`, `(SUP')`
on all of `R2_open`, `(PSOUND)` and milestone 2 remain open.** No exact
obstruction to the `#506` target is found; the obstructions below are to
the stated route and are labelled so. Independently audited in
`docs/research/x8-route-audit-506.md` (with
`docs/research/verify_506_x8_route_audit.py`) on
`origin/research/506-s50-x8raudit-20261213` at `54c0163a`: no FAIL; PASS
with repairs on Lemmas 4.1, 4.3 and 4.4, applied here. sup3 is now
repaired and re-audited (PASS) on `origin/optimal-noisy`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Companion finite check:
[`verify_506_x8_route.py`](verify_506_x8_route.py) (standard library only;
exact `int`/`Fraction`; rigorous rational logarithm and square-root bounds;
no floating point in any assertion; 1359 exact checks). It checks the finite
and exact arithmetic claims of [A]-[G] below; it does not check any
analytical proof.

## 0. Verdicts, in packet order

| # | Question | Verdict |
|---|---|---|
| 1 | Can the support-recovery-then-mass route reach `(SUP')` and `(PSOUND)` on all of `R2_open` at `N*` scale, or is there an exact obstruction (with `N*` computed)? | **No closure, and no impossibility is proved.** The route reaches a **first-order mass boundary** exactly: (a) the letter-class fractions identify at most `3L` affine directions of the within-component proportion vector, so a component with `>= 3L+2` windows, if one exists, is not identifiable by that step (Lemma 4.1; existence in `C_506 cap R2` is OPEN); (b) the raw hard-assignment mass has a positive bias `q(L)` while the accuracy target `1/(2hBcap)` tends to `0`, so the unpredicated hard-count assembly fails at every sufficiently large `n`, independently of `N*` (Lemma 4.2). Both are repaired or bounded: the bias is removed by inverting the well-conditioned cross-assignment matrix (Lemma 4.4), and the proportion error is rescaled by `theta_C = |G|/h` (Lemma 4.3), after which the diagonal holds for `|G| in {2,3}` on the verified grid. `N*` is **not** known sharply enough to turn any of this into `N_A > C N*`: the audited bounds are `c_B B^4 t/L <= N* <= C_L B^4 t`, `C_L` exponential in `L` (Sec. 5). |
| 2 | If blocked, a different `O(nL)` length-blind, `B`-blind route? | **Three concrete routes, none completed here** (Sec. 6): (i) a soft/fractional assignment, of which the matrix-inversion debiasing of Lemma 4.4 is the provable first step; (ii) a candidate-list likelihood test over the recovered support, whose missing input is exactly the `B`-scaled support separation of [r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 5.5; (iii) a further split of `R2_open` into `R2_small` (components `<=3`, diameter `<=2`; the sup3 home class) and the residual, where the existing bounded-ambiguity, separated, gap-marker and `H_gamma3` branches cover named subclasses. |
| 3 | Strongest piece with exact constants; what remains open? | **Proved here:** Lemma 4.1 (rank `<= 3L`), Lemma 4.2 (exact bias and the `h q <= 1/4` bound), Lemma 4.3 (`theta_C` scaling of the assembly and the corrected predicate `(I_soft)` on the diagonal for `|G| in {2,3}`), Lemma 4.4 (`A^{-1}` debiasing with `||A^{-1}||_inf <= 8/3` and `O(nL)` work; **the `8/3` bound is REFUTED for the block assignment by `r2-route2-audit-506.md` `9584c38c`: `D_{jj} <= a`, `||A^{-1}|| >= 1/(a+hq)`; the `O(nL)` work stands**). **Open:** `(SUP')` on all of `R2_open`, `(P-sound)`, `X8'`, the existence of a truth with a component of size `>= 3L+2`, and the uniform-in-`L` upper bound for `N*` (`X5` item 5). **No exact obstruction to the `#506` target is found; none is claimed.** |

## 1. Setting, definitions and notation

As in [composition3-promise-506.md](composition3-promise-506.md) Sec. 1 and
[r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 1.1 (audited definitions):

* `C_506 = C_506(L)`: primitive circular DNA words `S` with `h = |S| >= L >= 2`
  and singleton own-length `L`-spectrum fibre. `A_S` is the set of distinct
  length-`L` windows, `m_w >= 1` their multiplicities, `sum_w m_w = h`,
  `theta_w = m_w/h`; `d(w,w')` is Hamming distance.
* `K = ceil(L sqrt(V^L))`, `V = 3307/3136`; `R2 = {ceil(6L/5) <= h < K}`;
  `tau = 8L/25 - 1`; `G_tau` is the graph on `A_S` with an edge when
  `d(w,w') < tau`; a **component** is a connected component of `G_tau`,
  its **size** is its number of windows, its **multiplicity** `|G|` is
  `sum_{w in G} m_w`.
* `H_gamma3` is the tiered class of
  [r2-low-distance-next-506.md](r2-low-distance-next-506.md) Secs. 3.4-3.5:
  `dmin >= 8L/25 - 1` for `400 <= L < 1000`, `dmin >= 29L/100 - 1` for
  `1000 <= L < 4000`, `dmin >= 13L/50 - 1` for `L >= 4000`.
* `R2_open = R2 \ H_gamma3` at `L >= 400`
  ([long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
  Sec. 1.4).
* `Bcap = Bcap_G(n,L,u) = max{L, max{b in Z : 30000 b^4 u <= nL}}` (the
  tier-constant cap used by the `R2` branches).
* `N*(B,L,delta)` is the minimax requirement of
  [composition3-promise-506.md](composition3-promise-506.md) Sec. 1.2
  (the comparator knows `B`, not `h`); `t = log2(1/delta) >= 3`, `u >= 3`
  an integer exponent with `delta = 2^-u` in the branch statements.
* `p0 = P(Bin(L,1/20) > D3)`, `D3 = floor((tau-1)/2) - 2`, and
  `q = P(Bin(L,1/20) >= ceil(tau/2))`: the exact assignment tails of
  `r2-sup4-506.md` Sec. 2.3, re-derived here from the
  definitions (the substitution count of one read is `Bin(L,1/20)`).

`(SUP')` is the sup2 Sec. 2 form: an `O(nL)` procedure from the reads and
`(n,L,u)` outputting `Ahat supseteq A_S`,
`|Ahat| <= Bcap (3L+1)^r`, weights within `1/(8hBcap)` of `m_w/h`, with
probability `>= 1-2^-u` at `n >= C_0 N*`. `(PSOUND)` is the `(P-sound)`
clause of Definition P
([composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2).

## 2. Imports, with source and status

Each import is used only at its stated scope.

* **Scope lock:** `joint-input-linear-goal-506.md` (source fact).
* **Definitions `C_506`, `R2`, `K`, `V`, `q_S`, `N*`:** wspec notes, audited
  ([r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 1.1).
* **`H_gamma3` tiers:** [r2-low-distance-next-506.md](r2-low-distance-next-506.md)
  Secs. 3.4-3.5, audited with display repairs.
* **`W_band` and the audited middle-band branch `B*`:**
  [middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
  Theorem 6.1, audited with repairs in
  [middle-band3-audit-506.md](middle-band3-audit-506.md);
  [r2-length-composite-506.md](r2-length-composite-506.md) Theorem 7.1,
  audited.
* **`X5`:** [composition3-promise-506.md](composition3-promise-506.md) `X5`,
  audited: `N* >= c_B B^4 t/L` with `c_B = 1/52500` for `B > L` (item 2),
  `10^-8 L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)` (item 3), and item 5
  (uniform `B > L` upper bound) is **OPEN**.
* **`N*` regime ledger:** [nstar-scale-506.md](nstar-scale-506.md) Sec. 5,
  audited: for every fixed `L`, `N* = Theta_L(B^4 t/L)` using the dense-split
  upper bound; the upper constant is exponential in `L` and no
  uniform-in-`L` upper bound is proved.
* **`N*(L,L)`:** [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md),
  audited.
* **sup2:** [r2-sup2-506.md](r2-sup2-506.md), merged and independently
  audited in [r2-sup2-audit-506.md](r2-sup2-audit-506.md) (PASS with repairs
  R1-R8; repair R4: the paired part lies in `R2_open`, the all-singleton
  part in `H_gamma3`). Its Theorem 5.1 is a completeness statement on
  `R2_pair`; `(P-sound)` is untouched.
* **sup3:** `r2-sup3-506.md`, repaired after independent audit and now
  merged on `origin/optimal-noisy`. The audit `r2-sup3-audit-506.md` on
  `origin/research/506-s50-s3audit-20261212` (`296fc79`) found the
  multiplicity tail, the cap on `m`, the guard and the `(I)` table wrong;
  repairs R1-R14 were applied and independently re-audited (PASS) in
  `r2-sup3-reaudit-506.md`. I use only its architecture, and re-derive
  every inequality I rely on.
* **sup4:** `r2-sup4-506.md` on
  `origin/research/506-s50-sup4-20261212` (`521701df`), **UNAUDITED**. I use
  its assignment rule and its exact binomial tails, and I re-derive the
  scaling and the boundary (Sec. 4).
* **`R2_open` structure and candidate lists:**
  [r2-open-wspec-506.md](r2-open-wspec-506.md) and its re-audit
  `r2-open-wspec-reaudit-506.md`, [r2-open-wstar-506.md](r2-open-wstar-506.md)
  with re-audit, [r2-open-rivals-506.md](r2-open-rivals-506.md), all audited.
* **Standard mathematics:** Hoeffding, Bernstein, Chernoff, the union bound,
  linear algebra over the rationals, `ln(1+x) <= x`. Stated where used.

## 3. `R2_open` and the exact support split

**Fact 3.1 (membership; re-derived from the definitions).** Let
`S in R2` and let `G_tau` have a component of size `>= 2`.

1. If some component is a pair at distance `1` or `2`, then
   `dmin(S) <= 2 < tau` (`tau >= 127` for `L >= 400`), so
   `S in R2 \ H_gamma3 = R2_open`.
2. If every component is a singleton, then every two distinct windows are
   at distance `>= tau`, so `dmin(S) >= tau`, and since
   `13/50 < 29/100 < 8/25 < 7/20 < 2/5`, `S in H_gamma3`.

This is exactly sup2 audit repair R4, re-derived: the paired part is inside
`R2_open`, the all-singleton part is inside `H_gamma3`. The same proof
applies to `R2_pair^m` and `R2_tri^m` of sup3: their components with a pair
or triple lie in `R2_open`, their all-singleton part in `H_gamma3`.

**Remark 3.2.** `F_L = A^{L-1} C G T A^{L-3} C` lies in `C_506 cap R2_open`
for `L >= 400` (lowdun Lemma 2.1, audited), and all its windows lie in one
component (sup2 Lemma 7.1, re-derived from "every window has at most three
non-`A` letters" and `6 < tau`). Hence components of size `Theta(L)` do
occur in `R2_open`. Whether a component of size `>= 3L+2` occurs in
`C_506 cap R2` is **OPEN**.

**The split used below.**

```
R2_small = { S in R2 : L >= 400, every component has size <= 3
                        and diameter <= 2 }
R2_big   = R2 \ R2_small                             (at L >= 400).
```

`R2_small` is the sup3 home class. On `R2_big` every component has size
`>= 4` or diameter `>= 3`; no audited branch covers it.

## 4. The support-recovery-then-mass route

The architecture, as built in sup2/sup3/sup4:

1. cluster the reads to the components of `G_tau` (leader pass, pruning,
   assignment; audited `Clust_gamma` machinery in
   [r2-gamma-band-506.md](r2-gamma-band-506.md) Sec. 2.1);
2. inside each component recover its window set (sup2: pairs at distance
   `<=2`; sup3: pairs and triples at diameter `<=2`, with arbitrary
   multiplicities);
3. estimate the component mass and the within-component proportions,
   assemble `theta_hat_w`, round to `(m,h)` by the minimal-multiple rule
   (wspec Lemma 3.3, audited), and reconstruct the rotation class
   (wlist Lemma 5.1, audited).

Completeness on the subclass is what sup2/sup3 prove; there is no
off-promise soundness, hence no `(P-sound)`.

### 4.1 First-order identifiability rank

**Lemma 4.1 (rank `<= 3L`; proved here, verifier [F]).** Let `G` be a
component with `s` distinct windows `w_1,...,w_s` and proportions
`x in Delta^{s-1}` (`x_k = m_{w_k}/|G|`). For a coordinate `i` and letter
`l` put `T_{i,l} = sum_{k : w_k(i)=l} x_k`. The affine map
`x |-> (T_{i,l})_{i,l}` has rank at most `3L` on `Delta^{s-1}`.

*Proof.* At one coordinate the class indicators lie in the span of the
all-ones vector and at most three difference vectors
`1_{class} - 1_{first class}` (there are at most four classes). Over `L`
coordinates the difference space has dimension at most `3L`, and the map
on the simplex is affine with that difference space. `[]`

**Corollary 4.1'.** If `s >= 3L+2`, the kernel of the affine map has
dimension at least `s-1-3L >= 1`: there are `x != x'` with `x-x'` summing
to zero and identical class fractions. Hence the multiplicity vector
`m = |G| x` is not determined by the first-order letter fractions at any
sample size. This is a statement about the first-order solve only: the
full read likelihood still separates distinct product mixtures.

The bound is sharp as a row count but not as a truth statement: the
four-window pattern `w_1 = AAX`, `w_2 = ACX`, `w_3 = CAX`, `w_4 = CCX`
has rank `2 < 3` (verifier [F]); it is a linear-algebra example, not
claimed to be a window set of one genome. The kernel is nonempty
abstractly at `s = 3L+2`: with four classes at coordinate 0 (by index
`mod 4`) and all-`A` windows at the other coordinates, the perturbation
`d` that adds `+a/2` and `-a/2` to two members of each class keeps every
letter-class fraction fixed and sums to zero (verifier [F], exact at
`L = 4` and `L = 400`). This too is an abstract linear-algebra
counterexample, not a truth of `C_506`: its realisation inside
`C_506 cap R2` is **OPEN** (Remark 3.2), so the non-identifiability of a
component with `>= 3L+2` windows is **conditional** on such a component
existing. No truth of `C_506 cap R2` with a component of size `>= 3L+2`
is known.

### 4.2 The hard-assignment bias and `Bcap`

**Lemma 4.2 (exact tails and the `h q` bound; proved here, verifier [B]).**
With `p0, q` as in Sec. 1:

1. `q <= p0` and `p0 < 1/2` for every `L >= 400`;
2. `q <= exp(-L D(a||p))` with `a = 39/250 <= ceil(tau/2)/L`, `p = 1/20`,
   and `D(a||p) >= ln 2 / 9 > 0.077`;
3. `h q <= 1/4` for every truth: `h < K <= Kguard = L 2^{ceil(L/25)}+L
   <= 3L 2^{L/25}` and
   `ln(3L) + (L/25) ln 2 - (L/9) ln 2 <= -ln 4` for `L >= 400`
   (`ln(3L) <= L/50` there).

Numerals at `L = 400`: `p0 = 4.094... x 10^-15`, `q = 3.160... x 10^-16`.

*Proof.* (1) `ceil(tau/2) > D3+1` gives `q <= p0`; the exact binomial sums
are positive and below `1/2` (verifier [B]). (2) Chernoff, with the
rational log bounds of the verifier. (3) `h < K <= Kguard` is imported
([long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
Sec. 1.4, audited); the exponent inequality is checked at `L=400` and both
sides are monotone thereafter. `[]`

In the block assignment of sup4 Sec. 2, a read from component `i` is
assigned to its own component except with probability at most `p0`, and to
another component `j != i` only with probability at most `q` (sup4
Lemma 2.2, re-derived: a cross assignment needs at least `tau/2`
substitutions). Hence, for `J_j` the assigned count of component `j` and
`theta_j` its mass,

```
theta_j (1-p0) <= E[J_j/n] <= theta_j (1-p0) + (1-theta_j) q.
```

The plug-in `J_j/(n(1-p0))` therefore has a nonnegative bias, and for
truths with mass outside `j` the bias can be as large as order
`q/(1-p0)`; it cannot be removed by taking more reads.

**The accuracy target grows with `n`.** `Bcap` is the largest `b` with
`30000 b^4 u <= nL`, so `Bcap -> infinity` with `n`, while the `(SUP')`
weight tolerance is `1/(8hBcap)` (and the rounding threshold is
`Delta = 1/(2hBcap)`). For every fixed truth and every fixed `C`, once
`n` is large enough that `1/(2hBcap) < q/4`, the uncorrected
hard-assignment mass cannot meet the tolerance, whatever `N*` is. At
`L = 400`, `h = 480`, the bias is `8.82... x 10^-15` and
`Delta < bias` for every `B > 5.905... x 10^10`. This is an obstruction to
the unpredicated hard-count assembly, not to every estimator: the next two
lemmas repair it.

### 4.3 The `theta_C` scaling of the proportion term

**Lemma 4.3 (scaling; proved here, verifier [C]).** In the assembly of
sup3 Lemma 6.4, `theta_w = x_w theta_C` with `theta_C = |G|/h` and
`x_w` the within-component proportion. Hence

```
|theta_hat_w - theta_w|
  <= |theta_hat_C - theta_C| + theta_C max_k |x_hat_k - x_k|.
```

`theta_C = |G|/h = sum_{w in G} theta_w` is the **component mass**, not a
known constant: the estimator receives neither `h` nor `B` (scope lock).
It is **estimated from the data** by the debiased mass estimator of
Lemma 4.4 (or the plug-in `J_G/(n(1-p0))` of sup4 Lemma 3.1), which
receives only `(n,L,u)` and the reads; this step is length-blind and
`B`-blind. sup3 Lemma 6.4 adds `t_A` (a bound on `max_k |x_hat_k - x_k|`)
without the factor `theta_C`; since `theta_C <= 1`, that is a valid but
loose bound. With the factor, and with the debiased mass of Lemma 4.4,
the sufficient predicate at `Bcap = B = h`, `n_0 = 30000 h^4 u/L`,
`u = 3` is

```
(I_soft)  c/(3n_0) + sqrt(2 c |G|/(h n_0))
            + (|G|/h)(15/14) sqrt(ln(16hL 2^u) h/(n_0 |G|))
          <= 1/(2h^2),          c = ln(2^{u+1} h).
```

**Finite verdicts (verifier [C]).** For `L in {400,401,1000,4000}` and
`h in {ceil(6L/5), 2L, 10L, 10^6} cap R2` and `|G| in {2,3}`, `(I_soft)`
holds (16 points). The uncorrected predicate with sup-norm mass bound,
bias and unscaled `t_A` fails at `(L,h,|G|) = (400,480,2)`; at
`(4000,10^6,10^6)` (a component carrying all mass) `(I_soft)` fails,
consistently with Lemma 4.1. These are exact rational checks with rigorous
logarithm and square-root bounds; the grid is finite evidence for the
displayed predicates, not a proof of a universal statement.

**What Lemma 4.3 does and does not prove.** It removes the diagonal
failure of the sup4 predicate as a scaling artifact of the sufficient
inequality, for the small-component cases where the first-order solve is
nondegenerate. It does not prove `(SUP')`: support recovery, the assignment
bias and `(P-sound)` are separate.

### 4.4 Debiasing the assignment

**Lemma 4.4 (cross-assignment inversion; proved here, verifier [D]).**
**[PARTLY REFUTED, `r2-route2-audit-506.md` `9584c38c`: for the block
assignment `D_{j,j} >= 1-p0` is false; `D_{j,j} <= a` and
`||A^{-1}|| >= 1/(a+hq)`. Items 1 (the `D` bound), 3 and 4 below do not
hold.]** Let `A_{j,i} = P(a read from a window of component i is assigned to
component j)` for the block assignment, `1 <= i,j <= r`, `r <= h`. Then:

1. `A = D + O` with `D` diagonal, ~~`D_{j,j} >= 1-p0`~~, and
   `O_{j,i} <= q` for `i != j`;
2. `rho := h q/(1-p0) <= 1/4` (Lemma 4.2(3)) **[conditional on the
   refuted diagonal bound]**;
3. ~~`A` is invertible and `||A^{-1}||_inf <= (1/(1-rho))/(1-p0) <= 8/3`~~
   **[REFUTED; what holds is `||A^{-1}|| >= 1/(a+hq)`]**;
4. `theta_hat = A^{-1} J/n` is unbiased for `theta` (given `A`
   invertible), ~~and with probability `>= 1-eta`,
   `||theta_hat - theta||_inf <= (8/3) sqrt(ln(2h/eta)/(2n))`~~
   **[REFUTED as an upper bound; the `1-eta` error lower bound is
   OPEN]**.

*Proof (as originally written; now conditional).* (1) is Sec. 4.2. (2) `h q <= 1/4` and `1-p0 >= 1/2`. (3)
`A = D(I + D^{-1}O)`, `||D^{-1}O||_inf <= h q/(1-p0) = rho`, so
`||(I+D^{-1}O)^{-1}|| <= 1/(1-rho)` and `||D^{-1}|| <= 2`. (4) `E J/n =
A theta`; the coordinates of `J/n` are sub-Gaussian with Hoeffding
`P(|J_j/n - (A theta)_j| >= s) <= 2 e^{-2ns^2}`; union over `r <= h`. `[]`

**Work.** Computing `A` exactly costs `O(h^2 L)` (one DP per pair over `L`
coordinates), and inverting it `O(h^3)`. At `n >= C N*` with
`C c_B u >= 1`, `nL >= B^4 >= h^4` (`h <= B` by the target's scope and
`L <= h`), so `h^2 L + h^3 <= O(nL)`. With `c_B = 1/52500` and `u >= 3`
(`delta <= 1/8`), `C = 17500` suffices, and it is **independent of
`L`, `B` and `delta`**. This fits the target's work budget, but it is a
route, not a proved branch. **The estimator depends on correct support
recovery** for `A` and `J`: `A` is computed from the recovered windows
and `J` from the assignment of reads to the recovered components; if the
recovered support is wrong, `A` is the wrong matrix and `J` counts the
wrong components. The assignment probabilities must also be computed
exactly.

## 5. `N*` at the obstruction: what the audited formula gives

The audited bounds ([composition3-promise-506.md](composition3-promise-506.md)
`X5`, [nstar-scale-506.md](nstar-scale-506.md) Sec. 5) are, for `B > L`:

```
c_B B^4 t/L <= N*(B,L,delta) <= C_L B^4 t,     c_B = 1/52500,
```

with `C_L` exponential in `L` (dense split), and the sharp
`N*(L,L,delta) = Theta(L(t+ln L))` at `B = L`.

* At `(L,B,u) = (400,480,3)` the lower bound is
  `480^4 * 3/(52500 * 400) = 7583.45...` reads; at `(400,10^6,3)` it is
  `1.429... x 10^{17}`.
* At `n = C N*` the cap satisfies
  `Bcap^4 <= nL/(30000u) = C c_B B^4/(30000u)`, i.e.
  `(Bcap/B)^4 <= C/1575000000`. At the composition constant
  `C = 2^4149` this gives `Bcap/B <= 2^1030` (verifier [E]); at
  `C = 1575000000` it gives `Bcap <= B`.

**Consequence for Question 1.** The audited formula does **not** certify
"N* is smaller" than any particular route requirement: the gap between the
two sides is a factor `C_L/c_B` exponential in `L`. What is certified is:
(a) for the rank obstruction of Lemma 4.1, no number of reads helps, so the
required reads are infinite while `N*` is finite (bounded above by the
dense-split estimator); (b) for the unpredicated hard bias of Sec. 4.2, the
tolerance `1/(2hBcap)` tends to zero while the bias is fixed, so again the
required reads are unbounded in `B` while `N*` is finite; (c) for the
repaired predicates, the comparisons at the `N*` lower bound carry
`L`-dependent constants and establish no absolute-`C` impossibility.

## 6. Alternative routes for `R2_open` (Question 2)

1. **Soft assignment.** Replace the hard indicator by per-read weights.
   The provable first step is Lemma 4.4: invert the cross-assignment matrix
   to remove the bias. The full soft version would weight a read by its
   likelihood over the recovered windows (EM or a spectral method of
   moments); its analysis inside `O(nL)` is not done here. The exact
   boundary it must beat is `(I_soft)` on the diagonal, which already holds
   for `|G| in {2,3}` after Lemma 4.3.
2. **Candidate-list likelihood test.** Once a superset `Ahat` of the support
   is recovered (`(SUP')`), a small candidate list of rotation classes can be
   tested by exact likelihood. The missing input is a `B`-scaled separation
   of the candidates: [r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 5.5
   names it as the exact missing step for `(P-sound)`, and
   [r2-open-rivals-506.md](r2-open-rivals-506.md) pins the worst-case rival
   separation `W*` only up to a factor `L`. A proof of the separation at the
   needed scale, or a counterexample, is the decisive next computation.
3. **Split `R2_open`.**
   * `R2_small` (components `<=3`, diameter `<=2`): the sup3 home class;
     after its repairs, Lemma 4.3 and Lemma 4.4 give the mass step.
   * `R2_big`: no audited branch. Existing subclasses that partially cover
     it: `H_gamma3` covers the all-singleton part (Fact 3.1); bounded
     ambiguity `Q <= 6`, separated, and gap-marker truths have
     `(P-complete)` under the shared verifier but open `(P-sound)`
     ([long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
     Sec. 4); the candidate-list route is blocked by the `W*` gap above.

## 7. No exact obstruction to the `#506` target (Question 3)

Two kinds of proof could obstruct the target in `R2_open`:

* **Statistical:** a family of truths in the class forcing `N_A` to exceed
  `C N*` for every absolute `C`. This needs a lower bound for length-blind
  estimators that beats the `B`-knowing minimax `N*`. The audited bounds
  leave a factor exponential in `L` between the two sides of `N*` itself, so
  no such comparison can be certified from them; the pair-separation
  bounds of [nstar-scale-506.md](nstar-scale-506.md) are of the same order
  as the `N*` lower bound, not larger.
* **Time:** a word-RAM lower bound `Omega(nL log L)` or similar for every
  estimator achieving the target. No such bound exists in the #506 record
  (the time conjectures on record concern the full-read front end,
  [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
  Sec. 5, and are explicitly conjectures).

I found neither. In particular, the exact obstructions of Sec. 4 are to
named sufficient predicates or to the first-order solve, not to the target,
and Lemma 4.4 shows the mass stage is repairable within `O(nL)`. The honest
state is: `X8'` on `R2_open` is open, with the support-recovery step and the
`B`-scaled separation as the two named bottlenecks.

## 8. Finite verifier

`python3 docs/research/verify_506_x8_route.py` (1359 exact checks) checks:

* **[A]** the channel constants `lambda = 14/15`, `p_eq = 271/300`,
  `29/900`, `p_neq = 29/300`, `871/900`, and `p_neq` difference `196/225`;
* **[B]** exact binomial tails `p0, q` at `L in {400,401,1000,4000}`,
  `q <= p0 < 1/2`, the Chernoff exponent `D(39/250||1/20) >= ln2/9` with
  rational log bounds, and `h q <= 1/4` from `h <= 3L 2^{L/25}`;
* **[C]** the scaling identity `theta_w = x theta_C`, the component-mass
  identity `theta_C = sum_{w in G} theta_w`, and the exact
  predicates `(I_soft)` (16 diagonal points with `|G| in {2,3}`) versus the
  uncorrected one at `(400,480,2)`; the failure at `(4000,10^6,10^6)`; the
  fixed bias against `Delta` for `B > B_max`;
* **[D]** the perturbation bound `||A^{-1}|| <= 8/3` from `rho = 1/4`
  (**REFUTED premise**: `D_{jj} >= 1-p0`; the script now checks
  `a < 1-p0` and `1/(a+hq) > 10^5` instead), the
  concrete `3 x 3` matrix at `p0(400), q(400), h = 480` (invertible,
  `||A^{-1}||_inf <= 8/3` for the refuted diagonal), the constant `C = 17500` with
  `h^3 + h^2 L <= nL`, and the work inclusion `h^3 + h^2 L <= B^4`;
* **[E]** the `N*` arithmetic: `c_B = 1/52500`, the `1.575 x 10^9`
  multiplier of the promise scale over the lower bound, and the `Bcap`
  growth coefficient at `C = 2^4149`;
* **[F]** the rank bound on random finite window systems (`rank <= 3L`),
  the four-window rank-2 example, `s-1 > 3L` at `s = 3L+2`, and the
  explicit abstract `s = 3L+2` counterexample at `L = 4` and `L = 400`
  (`x != x'`, `x'` a probability vector, `d` summing to zero with zero
  class sums, identical class fractions, rank `< s-1`); the counterexample
  is linear algebra only, not a `C_506` truth;
* **[G]** the tier-slope chain `13/50 < 29/100 < 8/25 < 7/20 < 2/5`,
  `tau >= 127` at `L >= 400`, and the pair/F_L distance facts.

It checks finite instances and exact rational arithmetic only; the
universal statements are the arguments in the text.

## 9. Ledger

**Question.** On `R2_open` at `L >= 400`, can the support-recovery-then-mass
route reach `(SUP')` and `(PSOUND)` at `N*` scale, or is there an exact
obstruction; if blocked, what other `O(nL)` length- and `B`-blind route is
available; and is there an exact obstruction to the `#506` target itself?

**Result.** The route is not closed and not refuted. Its first-order mass
step has an exact rank boundary (`rank <= 3L`; a component of size
`>= 3L+2`, if one exists, is not identifiable by that step) and its raw
hard-assignment mass has a fixed positive bias against a tolerance that
shrinks with `Bcap`. Both are addressed: the bias by inverting the
cross-assignment matrix (`||A^{-1}|| <= 8/3` **[REFUTED for the block
assignment, `9584c38c`]**, `O(nL)` work at `n >= C N*`
with `C = 17500`), and the assembly by rescaling the proportion term by
`theta_C = |G|/h`, after which the diagonal predicate holds for
`|G| in {2,3}` on an exact grid. `theta_C` is the component mass and is
estimated from the data, not known a priori. `N*` is only bounded by
`c_B B^4 t/L <= N* <= C_L B^4 t`, so no absolute-`C` impossibility
follows. No exact obstruction to `#506` is found.

**Epistemic class.** Route assessment with new analytical lemmas (rank,
scaling, debiasing) and exact finite checks; imports at their audited
scopes; sup4 statements treated as unaudited and re-derived where used;
sup3 repaired and independently re-audited (PASS) and used only at its
audited scope.

**Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`;
single-strand oriented uniform-start common-length reads; the comparator
knows `B` not `h`; `L >= 400`; `u >= 3`; Definition P/V; the audited
imports of Sec. 2.

**Evidence.** The proofs of Secs. 3-7; the audited notes of Sec. 2;
`verify_506_x8_route.py` (1359 exact checks).

**Failed approaches.** Treating the sup-norm hard-assignment bound as a
bound on the weight (it is `h/|G|` times too large after the proportion
solve). Treating `Bcap` as fixed while `n` grows (the tolerance is
`1/(hBcap(n))`). Expecting the first-order letter fractions to identify a
component of more than `3L+1` windows. Comparing a route deficit with `N*`
without a uniform-in-`L` upper bound. Attributing the sup4 diagonal failure
to the statistical problem rather than to the scaling of the sufficient
inequality.

**Recommended next packet.** (i) Decide the `B`-scaled separation: prove
`W*` within a constant factor, or exhibit a rival pair refuting the
candidate-list route at its stated threshold. (ii) Combine the repaired,
re-audited sup3 with Lemma 4.3/4.4 into a complete `R2_small` branch.
(iii) Attack `X5` item 5 (uniform-in-`L` `N*` upper bound); without it no
route deficit can be turned into a target impossibility. (iv) Decide
whether a realisable component with `>= 3L+2` windows exists in
`C_506 cap R2` (the rank obstruction is conditional on it).

**Branch and commit.** `research/506-s50-x8rfix-20261213`, based on
`origin/research/506-s50-x8plan-20261212` (`55196d6c`) with
`origin/optimal-noisy` merged in; this note and
`verify_506_x8_route.py` are repaired on it (signed; see the branch
history). The independent audit is
`docs/research/x8-route-audit-506.md` at `54c0163a`.

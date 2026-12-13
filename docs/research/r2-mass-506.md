# Assignment-free window-mass estimation in `R2`: exact `1/20`-channel algebra, full-span spaced-seed conditioning, and the `(L-1)`-mer blindness of short linear statistics (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **research note, partial result.** Session 50, 2026-12-13,
branch `research/506-s50-r2mass-20261213`, based on `origin/optimal-noisy`
at `2e06a417` (signed merges). Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **`(SUP')` on all of
`R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain open.** The note is
**not yet independently audited**.

This note answers the "assignment-free mass" packet: it asks for the
window-mass estimates of the `R2` interface without per-read assignment,
in worst-case `O(nL)`, as (a) linear statistics with a well-conditioned
system, (b) a randomized sketch, or (c) an exact obstruction. What is
delivered: the exact algebra of the `1/20` channel on `k`-mer statistics
(Sec. 2), a full-span spaced-seed mass estimator that is `O(nL)`,
assignment-free for the mass term, with an explicit condition number, and
meets a **stated modification** `(I_7)` of `(I_6)` at `h^{6+o(1)}` reads
(Sec. 3); and an **exact obstruction** (Sec. 4): on an explicit pair of
truths in `C_506 cap R2` at `L = 400`, `h = 1200`, every single-block
spaced-seed statistic of span at most `L-2` -- in particular every
contiguous `k`-mer count for every `k <= L-1` -- is identically
distributed on the pair, while the `L`-spectra differ by `1` in sup norm
(`1/h` in `theta`), far beyond the interface tolerance
`1/(8hBcap)`. So the "short substring" family of (a) cannot meet the
interface at any sample size, and the only surviving `k`-mer scale is
`k = L`, whose exact channel inversion has sup amplification
`(31/28)^L` (Sec. 2.1). No general `O(nL)` lower bound is claimed; no
`N_A <= C N*` is proved.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion finite check: [verify_506_r2_mass.py](verify_506_r2_mass.py)
(standard library only; exact `int`/`Fraction` arithmetic, rigorous
rational logarithm bounds, no floating point in any assertion, no
randomness; 336 exact checks). It checks the channel algebra (Block A),
position invariance and the marginal tower (Block B), the explicit pair
of Sec. 4 with its `C_506` certificate and `R2` membership (Block C), the
`P`-pattern multiset identity for seeds of span `<= L-2` (Block D), the
conditioning arithmetic of Sec. 3 (Block E), the `k = L` amplification
(Block F), and a brute-force cross-check of the `C_506` certificate at
small parameters (Block G). It checks finite instances and exact
arithmetic only; the universal statements are the arguments in the text.

## 0. Verdicts, in packet order

| # | Packet item | Verdict |
|---|---|---|
| i | (a) Linear statistics over all reads, `O(nL)`, plus a well-conditioned linear system with an explicit condition number and the `1/20` channel inverted exactly | **PARTIAL, and dominated.** The exact algebra is Lemmas 2.1-2.4: `K = (14/15) I + (1/60) J`, `K^{-1} = (15/14) I - (1/56) J`, and every position-averaged `k`-mer statistic is `(n/h) K^{tensor k} N_k` with `N_k` the cyclic `k`-mer profile, independent of the offset. For a spaced seed `P` with `{0, L-1} subseteq P` the component-mass system is `M = D + E` with `rho = ||D^{-1}E||_inf <= 1/4` for `k = O(log h)` positions (Lemma 3.1), so `cond <= (1+rho)/(1-rho) <= 5/3`; the resulting estimator is `O(nL)`, needs neither `h` nor `B`, and meets `(I_7)` (defined in Sec. 3.3 as `(I_6)` with `E_mass(G)` replaced by `E_seed`) at `n = h^{6+o(1)} Lambda` reads (Theorem 3.2). `(I_7)` is **not** `(I_6)` (`E_seed/E_mass = h^{3/2+o(1)}` at `theta_G = 1/h`), it needs `N* >= c h^{6+o(1)}`, and at `L = 400, h = 1200` it is dominated by the exact-read route (`2.5 x 10^31` against `2.0 x 10^20` reads). It does **not** prove `N_A <= C N*`. |
| ii | (b) A randomized sketch with explicit failure probability | **COVERED BY (i), no separate route.** The random object is the seed `P`; failure is the union bound over at most `h^2` window pairs with explicit probability (Sec. 3.2), on top of the `1-eta` of Theorem 3.2. A sketch that is a linear statistic of the reads is a special case of Sec. 2, so Sec. 4 applies to it whenever its span is at most `L-2`. |
| iii | (c) An exact obstruction: every `O(nL)` statistic loses `omega(1)` in `N_A` against `N*` on an explicit `R2` family | **PARTIAL, exact for the single-block family.** Theorem 4.1: if two cyclic words of equal length have equal `k0`-mer profiles, then every single-block spaced-seed statistic of span `<= k0-1` has the same law on them. Theorem 4.2 gives an explicit pair in `C_506 cap R2` at `L = 400`, `h = 3L = 1200` with equal `k`-mer profiles for **all** `k <= L-1` and different `L`-spectra (sup multiplicity gap `1`). Corollary 4.3: no estimator from those statistics can meet the interface on both truths, at any `n`; the loss is **infinite**, not merely `omega(1)`. This is not a lower bound for all `O(nL)` statistics: multi-block statistics (pairs of `k`-mers at a distance) are not covered (Remark 4.4). |
| iv | Mass interface met exactly, and where it is consumed | Stated in Sec. 1.2: `(I_6)` exactly as in [r2-sup6-506.md](r2-sup6-506.md) Sec. 3 (with `E_mass(G)`, `t_P`, `t_T`, `Delta = 1/(2hBcap_eff)`), consumed by the rounding step sup3 Lemma 6.5 inside sup5 Theorem 8.2 / sup6 Sec. 3. The estimator of Sec. 3 meets `(I_7)`, defined in Sec. 3.3; the obstruction of Sec. 4 shows no single-block short statistic meets either. |

Nothing open is called proved. The obstruction is to a stated statistic
family, not to all estimators.

## 1. Setting, interface and imports

### 1.1 Benchmark

As in [r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 1.1 and
[r2-assign-506.md](r2-assign-506.md) Sec. 1.1 (definitions audited):
`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`;
`C_506 = C_506(L)` is the class of primitive circular DNA words `S` with
`h = |S| >= L >= 2` and singleton own-length `L`-spectrum fibre (the
multiset of the `h` length-`L` windows determines `S` up to rotation);
`A_S` is the set of distinct length-`L` windows, `m_w >= 1` their
multiplicities, `sum_w m_w = h`, `theta_w = m_w/h`; `d(w,w')` is Hamming
distance; `K = ceil(L sqrt(V^L))`, `V = 3307/3136`;
`R2 = {ceil(6L/5) <= h < K}`; `N*(B,L,delta)` is the minimax comparator
knowing `B` but not `h`. Fix `L >= 400` where the sup machinery is used:
`tau = 8L/25 - 1`, `G_tau` the graph on `A_S` with edges `d(w,w') < tau`,
components as in the sup notes, `Bcap = Bcap_G(n,L,u)`,
`Kguard(L) = L 2^{ceil(L/25)} + L`, `Bcap_eff = min(Bcap, Kguard(L))`,
`Delta = 1/(2hBcap_eff)`. On `R2`, `h < K <= Kguard`; at the promise
scale `n >= C N*` one has `Bcap >= B >= h` and hence `Bcap_eff >= h`
(sup5 Sec. 1.2). The `(SUP')` weight tolerance `1/(8hBcap)` is at most
`1/(8h) < 1/(2h)` always.

The read law is `q_S(y) = (1/h) sum_{i in Z_h} K^{tensor L}(y | S[i..i+L))`,
`n` iid reads. `K^{tensor k}` acts coordinatewise on length-`k` words.

### 1.2 The interface

`(I_6)` is exactly [r2-sup6-506.md](r2-sup6-506.md) Sec. 3: with
`n1 = n(1-p0)`, `eta = eps = 2^{-u}/4`, `Lambda = ln(2h/eta)`,
`v_G <= theta_G(1-theta_G) + 2^{-L/20}`,

```
E_mass(G)  = sqrt(2 v_G Lambda/n) + (22/9) Lambda/n,
t_P        = (15/14) sqrt( ln(4hL/eps) h/(n1 M_G) ),
t_T        = (15/14) sqrt( ln(8hL/eps) h/(n1 M_G) ),
(I_6_pair)   E_mass(G) + (M_G/h) t_P      <= Delta,
(I_6_triple) E_mass(G) + (M_G/h) 3 t_T    <= Delta.
```

It is consumed by the rounding step: under `(I_6)` (and `Delta` as above),
sup3 Lemma 6.5 returns `h = min H_acc` and `m_w = round(thetahat_w h)`,
i.e. exact weights (sup5 Theorem 8.2, sup6 Sec. 3). The `(SUP')` weight
clause is `max_w |thetahat_w - m_w/h| <= 1/(8hBcap)`, which is four times
stricter than `Delta`; it is met through exactness, not by the threshold.

### 1.3 Imports, with status

* **Scope lock.** `joint-input-linear-goal-506.md` (owner directive;
  controlling).
* **Definitions and `R2`, `C_506`, `N*`:**
  [r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 1.1 and
  [composition3-promise-506.md](composition3-promise-506.md) Sec. 1
  (**audited**).
* **`(I_6)` and `v_G`:** [r2-sup6-506.md](r2-sup6-506.md) Sec. 3 and
  Lemma 2.1 (**audited and repaired** at `a9207093`, repairs applied).
* **`(I_5)`, `gamma`, `t_P`, `t_T`, the assignment interface:**
  [r2-sup5-506.md](r2-sup5-506.md) Sec. 8 and
  [r2-assign-506.md](r2-assign-506.md) Sec. 5.3 (sup5 **audited and
  repaired**; assign **repaired after its audit**, the audit being
  `r2-assign-audit-506.md` at `f16eeb0b` on its own branch).
* **`X5(2)`:** `N*(B,L,2^-u) >= c_B B^4 u/L`, `c_B = 1/52500`
  ([composition3-promise-506.md](composition3-promise-506.md) `X5`;
  **audited**).
* **Elementary log bounds** `ln 2 in [2/3,7/10]`, `ln(1+x) <= x`,
  `2(y-1)/(y+1) <= ln y <= y-1`: [r2-gamma-band-506.md](r2-gamma-band-506.md)
  Sec. 1 (**audited**).
* **Prior routes, cited by branch, UNAUDITED:**
  `r2-route2-506.md` on `origin/research/506-s50-r2routefix-20261213`
  (exact-read counting at `n >= 144 h B^2 (20/19)^L`) and
  `r2-budget-506.md` on `origin/research/506-s50-budget-20261213`
  (capped trie DFS). Their claims are used only as comparison, and are
  **unaudited**.
* **Standard mathematics:** Hoeffding's inequality, the convex order of
  sampling without replacement versus with replacement (Hoeffding 1956),
  Chernoff, the union bound, linear algebra over the rationals, the
  de Bruijn graph and Euler circuits.

## 2. Exact algebra of the `1/20` channel and `k`-mer marginals

### 2.1 The channel

**Lemma 2.1 (spectrum and inverse; proved).** `K = (14/15) I + (1/60) J`,
with eigenvalues `1` (constants) and `14/15` (multiplicity three). Its
inverse is exactly

```
K^{-1} = (15/14) I - (1/56) J,      ||K^{-1}||_inf = 31/28,
(K^{-1})^{tensor L} = (K^{tensor L})^{-1},   ||K^{-tensor L}||_inf = (31/28)^L,
spectral (l2) condition number  = (15/14)^L.
```

*Proof.* `(14/15) I + (1/60) J` equals `K` entrywise (`14/15 + 1/60 =
19/20` and `1/60` off the diagonal). `J` has eigenvalue `4` on constants,
`0` on their complement, giving `1` and `14/15`. `((15/14) I - (1/56) J)
((14/15) I + (1/60) J) = I + J[(15/14)(1/60) - (14/15)(1/56) - 4/(56*60)]
= I + J[1/56 - 1/60 - 1/840] = I`. The sup norm is the maximum absolute row
sum: `59/56 + 3/56 = 31/28`. The tensor identities follow from
`(A tensor A')(B tensor B') = AB tensor A'B'` and the product of the row
sums. `[]`

The verifier's Block A checks every assertion with exact `Fraction`
matrices. So the `1/20` channel is inverted exactly and in closed form;
what is exponential is only its norm.

### 2.2 Position invariance and the marginal tower

For a cyclic word `w` of length `h` let `N_k(x)` be the number of positions
`i` with `w[i..i+k) = x` (indices mod `h`); this is the cyclic `k`-mer
profile, `sum_x N_k(x) = h`.

**Lemma 2.2 (offset invariance; proved).** Let `Y` be a read from `S`,
`k <= L` and `j in [0, L-k]`. Then for every `k`-mer `x`,

```
P(Y[j..j+k) = x) = (1/h) (K^{tensor k} N_k)(x),
```

independent of `j`.

*Proof.* The window `w = S[i..i+L)` starts at `i` with probability `1/h`
over the start, and `w[j..j+k) = S[i+j..i+j+k)`. As `i` ranges over `Z_h`,
so does `i+j`. Summing `K^{tensor k}(x | S[i+j..i+j+k))` over `i` gives
`sum_y N_k(y) K^{tensor k}(x|y)`, and each factor of `K` is column
stochastic, so the total is `(K^{tensor k} N_k)(x)`. `[]`

The verifier's Block B checks it by exact enumeration on a small word and
its shift.

**Lemma 2.3 (marginal tower; proved; repaired).** For `k <= k0 <= h`,
`N_k = margin_k N_{k0}`, where `margin_k` sums a `k0`-mer over the
`k0-k` extensions; explicitly `sum_{y contains x} N_{k0}(y) = (k0-k+1)
N_k(x)` for each `x`, where the sum runs over all `k0`-windows containing
`x` with **all** `k0-k+1` offsets of `x` inside `y` counted (at one fixed
offset the sum is only `N_k(x)`). In
particular `N_L = m` is exactly the window multiplicity vector, and every
`k`-mer profile for `k < L` is a linear image of `m`.

*Proof.* Each occurrence of `x` at position `i` lies in exactly
`k0-k+1` windows of length `k0` (those starting at `i-(k0-k), ..., i`).
`[]`

The verifier's Block B checks the identity exhaustively on a small word
for all `k <= k0 <= h` (with overlapping-occurrence counting).

**Lemma 2.4 (exact whitening; proved; repaired).** Write
`A = (K^{-1})^{tensor k}`, `P_j` for the law of Lemma 2.2, and
`Nhat_k = (1/n) sum_reads A delta_{Y[j..j+k)}`. Then for every offset `j`

```
E[Nhat_k] = N_k/h,      (not N_k)
Cov(Nhat_k) = (1/n)[ A diag(P_j) A^T - N_k N_k^T/h^2 ].
```

Consequently `h Nhat_k` is unbiased for `N_k`, with
`Cov(h Nhat_k) = (1/n)[ h^2 A diag(P_j) A^T - N_k N_k^T ]`. Since the
estimator is given neither `h` nor `B`, the computable statistic is
unbiased only for `N_k/h`.

*Proof.* `A P_j = (1/h) N_k`, because `P_j = (1/h) K^{tensor k} N_k`
(Lemma 2.2) and `A K^{tensor k} = I`. Hence `E[Nhat_k] = A P_j = N_k/h`,
and `Cov(Nhat_k) = (1/n)(A diag(P_j) A^T - (N_k/h)(N_k/h)^T)`. `[]`

So the "exact inversion of the `1/20` channel" is possible at every `k`,
but Lemma 2.1 shows the price: `(31/28)^k` in sup norm.

## 3. Full-span spaced seeds: the assignment-free mass system

### 3.1 Setting

Assume the support `A_S` and the component partition are recovered
(sup3 Theorem 4.1, under its stated hypotheses), and work on `R2_small`
(sup5 Sec. 1.2: every component has at most three windows and diameter at
most two). Let `w0(G)` be the
lexicographically least window of component `G`, `r <= h` the number of
components. A **seed** is a set `P subseteq [0, L)`; write `k = |P|` and
`span(P) = max P - min P`.

For `G` a component define the statistic

```
T_G = #{ reads Y : Y_P = w0(G)_P },
```

i.e. the number of reads that agree with the representative of `G` on the
seed positions. It is computable in `O(nL + h log h)` word operations:
hash the `h` projections `w0(G)_P` into a dictionary (`O(hk) = O(h log h)`
for the `k = O(log h)` of Sec. 3.2), then for each read
extract `Y_P` (`O(k)`) and look it up (`O(1)`). No read is assigned to a
window; only counts of exact seed matches are formed. This is `O(nL)`
only when `h = O(n)`; the all-`n` and bounded-word status is in Sec. 3.4.

### 3.2 The exact expectation and conditioning

**Lemma 3.1 (system; proved; repaired).** For every component `G`,

```
E[T_G]/n = (19/20)^k (R theta)_G,   R_{G,w} = (1/57)^{d_P(w0(G), w)},
```

where `d_P` is the number of seed positions at which the two words differ.
Equivalently, with `mu_{G'} = sum_{w in G'} theta_w` (the component mass)
and

```
M(theta)_{G,G'} = (1/mu_{G'}) sum_{w in G'} theta_w (1/57)^{d_P(w0(G), w)}
                  (mu_{G'} > 0;  0 otherwise),
```

one has `E[T_G]/n = (19/20)^k (M(theta) mu)_G`. Write `D = diag(M_GG)`
and `E = M - D`. Then

```
M_GG >= (1/57)^2,                             (diameter <= 2)
rho := ||D^{-1} E||_inf <= 57^4 h (1 - (k/L)(56/57))^{tau-4}.
```

For `k = k(Bcap, rho_0)` the least `k` with
`57^4 Bcap (1 - (k/L)(56/57))^{tau-4} <= rho_0`, one has
`rho <= rho_0` once `Bcap >= h`; at `rho_0 = 1/4`, `L = 400`,
`h = 1200`, `Bcap = h`: `k = 74` (the bound is `0.2439...`); with the
sharper cross-component distance `d(w0(G),w0(G')) >= tau` (exponent
`tau-2`) it is `k = 73` (`0.2376...`). The originally claimed `k = 52`
is **not** established: at `k = 52` the proved bound is `635.9...`. The
seed size is `k = O(log h)` and is a function of `(n, L, u)` only,
through `Bcap = Bcap(n) = max{L, max{b : 30000 b^4 u <= nL}}`.

*Proof.* By Lemma 2.2 applied to the gapped seed `P` (the proof is
word-for-word: sum over start positions of `K^{tensor k}` at the seed
letters), `E[T_G]/n = sum_{G'} sum_{w in G'} theta_w (19/20)^{k - d_P}
(1/60)^{d_P}`, and `(19/20)^{k-d}(1/60)^d = (19/20)^k (1/57)^d`; grouping
`w` by component gives `(R theta)_G = (M mu)_G`.

The diagonal: `d_P(w0(G),w) <= d(w0(G),w) <= 2` on `R2_small` and the
conditional weights `theta_w/mu_G` sum to one, so `M_GG >= (1/57)^2`.
The off-diagonal: for `w in G'`, `G' != G`,
`d_P(w0(G),w) >= d_P(w0(G),w0(G')) - d_P(w0(G'),w) >= d_P(w0(G),w0(G')) - 2`,
so `(1/57)^{d_P(w0(G),w)} <= 57^2 (1/57)^{d_P(w0(G),w0(G'))}`. For a
uniform seed `P` and `d` fixed positions,
`d_P` is hypergeometric with mean `kd/L`; sampling without replacement is
dominated by sampling with replacement in convex order (Hoeffding), and
`x -> (1/57)^x` is convex, so
`E[(1/57)^{d_P}] <= (1 - (k/L)(56/57))^d`. Since `d(w0(G),w0(G')) >= tau - 4`
for distinct components (pairwise distance `>= tau`, diameters `<= 2`),
the expectation over `P` of the off-diagonal row sum is at most
`57^2 (1-(k/L)(56/57))^{tau-4} sum_{G'} mu_{G'} = 57^2 (...)^{tau-4}`.
Using `1/M_GG <= 57^2 <= 57^2 h` gives the display. `[]`

**Condition number (repair of 2c).** `M = D(I + D^{-1}E)` gives
`kappa_inf(D^{-1}M) <= (1+rho)/(1-rho) <= 5/3` at `rho <= 1/4`; this is
the condition number of the **preconditioned** system, and it is the only
one Theorem 3.2 uses. The plain condition number is larger:
`||M||_inf <= 1+rho` and `||M^{-1}||_inf <= 57^2 h/(1-rho)`, so
`kappa_inf(M) <= 57^2 h (1+rho)/(1-rho)` (about `6.5 x 10^6` at
`h = 1200`, `rho = 1/4`).

**Remark on the system (repair R-extra, not in the audit).** The earlier
version wrote `E[T_G]/n = (19/20)^k (M theta)_G` with the unnormalised
`M_{G,G'} = sum_{w in G'} theta_w (1/57)^{d_P(...)}`. That identity is
false -- on singleton components `(M theta)_G = theta_G (R theta)_G` --
so `M` is normalised by the component masses above. The verifier's Block E
checks the corrected matrix identity on a toy word.

The verifier's Block E checks the hypergeometric mean bound on small
instances, the exact seed sizes `k = 74` and `k = 73`, the failure at
`k = 52`, and the two condition-number bounds with rational powers.

### 3.3 The estimator and the interface it meets

**Hypothesis (FP) (named; open; no contraction proved).** The matrix
`M(theta)` of Lemma 3.1 is available to the estimator -- for instance
because the within-component conditional weights
`pi_w = theta_w/mu_{G(w)}` are already supplied by the existing
assignment-based `t_P`, `t_T` step -- or the fixed-point equation
`mu = (20/19)^k M(mu)^{-1} T/n` is solved by an iteration with a proved
contraction factor `<= 1/2` in the sup norm on the ball of radius
`2 E_seed` around the truth. **Neither alternative is proved here**: `M`
depends on the unknown `theta`, and no fixed-point argument is supplied
(the audit's Sec. 3.4 failure stands). The first alternative is exactly a
restriction to the class where `M` is known (audit repair option (iii)).

**Theorem 3.2 (mass estimate; conditional on (FP); the error bound is
proved).** Let `rho <= 1/4` as in Lemma 3.1, `eta in (0,1)`,
`Lambda = ln(2h/eta)` and `mu_hat = (1/n)(20/19)^k M^{-1} T`. Under
`(FP)`, with probability `>= 1 - eta`, simultaneously for every
component,

```
|mu_hat_G - mu_G| <= E_seed := (1/(1-rho)) 57^2 h (20/19)^k
                               sqrt(Lambda/(2n)).
```

Consequently, under `(FP)`, the following `(I_7)` holds (with `t_P`,
`t_T`, `Delta` as in Sec. 1.2, `eta = eps = 2^{-u}/4`):

```
(I_7_pair)   E_seed + (M_G/h) t_P     <= Delta,
(I_7_triple) E_seed + (M_G/h) 3 t_T   <= Delta,
```

at every `n` with

```
n >= 8 * 57^4 h^4 Bcap_eff^2 Lambda (20/19)^{2k}/(1-rho)^2
n >= (16200/49) ln(8hL/eps) h^2 Bcap_eff^2.
```

Under `(FP)` the within-component weights are known, so
`theta_hat_w = pi_w mu_hat_G`; `(I_7)` is a **stronger sufficient
condition** for the same rounding step as `(I_6)` (Remark 3.3), not a new
interface, and it implies exact `(m, h)` and weights by sup3 Lemma 6.5
exactly as `(I_6)` does.

*Proof.* `T_G/n` is an average of `n` independent indicators with mean
`p_G <= 1`, so Hoeffding gives `P(|T_G/n - p_G| >= s) <= 2e^{-2ns^2}`;
with `s = sqrt(Lambda/(2n))` and the union bound over `r <= h` components
this holds for all `G` with probability `>= 1 - 2h e^{-Lambda} = 1 - eta`.
Since `M = D(I + D^{-1}E)` with `||D^{-1}E||_inf = rho`,
`||M^{-1}||_inf <= ||D^{-1}||_inf/(1-rho)` and
`||D^{-1}||_inf = max_G 1/M_GG <= 57^2 h` (as `M_GG >= 1/57^2`).
Multiplying gives the first display. For the `n` thresholds:
`E_seed <= Delta/2` is exactly the first inequality, squared; and with
`p0 <= 1/2`, `n1 = n(1-p0) >= n/2`, `M_G <= h`,
`Delta/2 = 1/(4hBcap_eff)`, one has
`(M_G/h) t_P = (15/14) sqrt(M_G ln(4hL/eps)/(h n1)) <=
(15/14) sqrt(ln(4hL/eps)/n1) <= (15/14) sqrt(2 ln(4hL/eps)/n) <= Delta/2`
by the second inequality; the triple term gives
`(M_G/h) 3 t_T <= 3(15/14) sqrt(2 ln(8hL/eps)/n) <= Delta/2` once
`n >= (16200/49) ln(8hL/eps) h^2 Bcap_eff^2`, which dominates the pair
threshold `(1800/49) ln(4hL/eps) h^2 Bcap_eff^2`. `[]`

**Remark 3.3 (the honest comparison; repaired).** `(I_7)` is not a
weaker interface than `(I_6)`: since `E_seed >= E_mass`, `(I_7)` implies
`(I_6)` at any `n` where it holds, so it is a stronger sufficient
condition; the resulting guarantee is weaker because it is met at a much
larger `n`. At `theta_G = 1/h`, `E_seed/E_mass = (57^2/(2(1-rho)))
h^{3/2} (20/19)^k = h^{1.67+o(1)}` at `L = 400` (not
`h^{3/2+o(1)}`), and `n_seed/(c_B h^4 u/L) = h^{2+o(1)} L/u` times
constants. Since the audited `N*` lower bound is
only `c_B B^4 u/L` (`X5(2)`, audited) and `X5` item 5 (the uniform upper
bound) is **open**, Theorem 3.2 does not imply `N_A <= C N*`; it would
need `N* >= c n_seed`, which is not known. The route is in
fact dominated by exact-read counting at the tested point: at
`L = 400, h = 1200` the exact-read route of `r2-route2-506.md`
(**UNAUDITED**, on `origin/research/506-s50-r2routefix-20261213`) needs
`144 h^3 (20/19)^L = 2.03 x 10^20` reads for a `3/4` guarantee while
`n_seed = 1.0 x 10^31 Lambda` at `k = 74` (`1.1 x 10^30` at `k = 52`,
`u = 3`; the earlier printed `2.5 x 10^31` was wrong) -- exact integer
comparisons in the verifier's Block E; the seed route wins only for much
larger `L`. The
structural reason is the dilemma recorded in Sec. 5: a statistic with a
large diagonal (comparable to `1` per component) must effectively compute
the near-neighbour counts, i.e. the assignment, and a single-block seed
has diagonal at most `(19/20)^k`.

The within-component proportions (`t_P`, `t_T`) are **not** made
assignment-free by this construction; they are the existing sup3/sup5
step on the assigned reads of `G`, and are displayed in `(I_7)` only to
isolate what changed.

### 3.4 Read count and time (repairs of 2f, 2g, 2h)

**Read count: `h^{6+Theta(1)}`, not `h^{6+o(1)}`.** At `L = 400`,
`k/ln h -> L/((56/57)(tau-4)) = 3.3101...`, hence
`(20/19)^{2k} = h^{0.3395+o(1)}` and, even in the most favourable case
`Bcap = h`, the first threshold is `h^{6.3396+o(1)} Lambda`. Moreover
`Bcap` is not `h` at that `n`: at `n = h^6` it is about `1.07 x 10^4 > h`
for `L = 400`, `h = 1200`, `u = 3` (exact fourth root in the verifier).
In the uncapped regime, substituting `Bcap^4 = nL/(30000u)` into
`n >= A h^4 Bcap^2` with `A = 8 * 57^4 Lambda (20/19)^{2k}/(1-rho)^2`
gives `n >= A^2 h^8 L/(30000u)`; once the cap binds
(`Bcap_eff = Kguard`) it gives `n >= A h^4 Kguard^2`. The exact
self-consistent scale is **OPEN**.

**Time: `O(nL + h log h)`, not `O(nL)` for all `n`.** The construction
hashes `h` seed projections (`O(hk) = O(h log h)`) and extracts one seed
per read (`O(nk) = O(n log h)`), so it uses `O(nL + h log h)` word
operations. This is `O(nL)` at the deployment scale `n >> h`, but not at
`n = 1` with `h` up to `Kguard = L 2^{ceil(L/25)} + L`. The arithmetic is
over `O(L)`-bit rationals, not bounded words; sup5 Theorem 9.1 and sup6
Sec. 3 record the bounded-word `O(nL)` claim for the mass stage as
**OPEN**, and nothing here closes it. Hence the all-`n` worst-case
`O(nL)` requirement of the scope lock is **not met** by this
construction.

## 4. Short `k`-mer linear statistics are blind: an exact obstruction

### 4.1 The blindness theorem

**Theorem 4.1 (blindness; proved).** Let `S`, `T` be cyclic words of equal
length `h` with `N_{k0}(S) = N_{k0}(T)` for some `k0 <= h`. Then for every
seed `P` with `span(P) <= k0 - 1` and every offset `j`, the random
`P`-patterns of a read have the same law under `S` and under `T`. In
particular this holds for every contiguous `k`-mer block with `k <= k0`
and every gapped `k`-mer (spaced seed) of span `<= k0 - 1`.

*Proof.* By the proof of Lemma 2.2, the law of `Y_P` at offset `j` is
`(1/h) sum_i K^{tensor |P|} delta_{(S[i+p])_{p in P}}`. If
`span(P) <= k0 - 1`, the tuple `(S[i+p])_{p in P}` is a function of the
`k0`-mer starting at `i + min P` (all positions `i+p`, `p in P`, lie in
`[i+min P, i+min P + k0 - 1]`). Summing over `i` gives the same function of
`N_{k0}`, which is equal for `S` and `T`. `[]`

The verifier's Block D checks the underlying `P`-pattern multiset identity
exhaustively over all `P` at `L = 8`, and on sampled seeds at `L = 400`.

### 4.2 An explicit `R2` pair in `C_506`

**Theorem 4.2 (explicit pair; proved and verified).** Let `L = 400`,
`h = 3L = 1200`, and let `v` be the `398`-mer

```
GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC
GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA
TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT
TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC
GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC
GATGGGGCTCCGAAATAGCTCAAAGTTAC
```

(the verifier carries it as `V_BLOCK`, split into Python string literals).
Define

```
S = v "AC" v "GT" v "CA",      T = v "GT" v "AC" v "CA"      (cyclic words).
```

Then:

1. `N_k(S) = N_k(T)` for every `k <= L-1`;
2. the `L`-spectra differ: `max_w |m_w - m'_w| = 1`, so in `theta`
   units the sup gap is `1/h`, and `1/(2h) > 1/(8hBcap)` for every
   `Bcap >= h`;
3. `S, T in C_506`: every `(L-1)`-mer occurs exactly once in each
   (certificate below), and both are primitive;
4. `S, T in R2`: `h = 3L >= 6L/5` and `h < K`, i.e.
   `(h-1)^2 3136^L < L^2 3307^L` (exact integers).

*Proof.* (1) The `k0 = L-1` profiles: `S` and `T` are the same three blocks
`v` in the same cyclic order with the two- and three-letter connectors
reordered, so the multiset of `(L-1)`-mers is identical; then apply the
marginal tower (Lemma 2.3). (2) The `L`-windows spanning a connector differ
between `S` and `T` (the windows at the connector `AC` versus `GT`), giving
a multiplicity gap of exactly one at some window, verified exactly.
(3) If every `(L-1)`-mer occurs once, the de Bruijn graph of `(L-1)`-mers
(vertices) with the `L`-mers as edges has outdegree and indegree exactly
one at every vertex and is connected (it is the closed walk `S`), hence is
a single directed cycle; an Eulerian graph that is a cycle has a unique
Euler circuit up to rotation, i.e. the `L`-spectrum determines the rotation
class. Primitivity is checked by comparing all rotations. (4) `h = 3L`; the
`K` comparison is the exact integer inequality `(h-1)^2 < L^2 V^L`,
`V^L = 3307^L/3136^L` (`V^L` is never an integer, as `gcd(3307,3136) = 1`).
All items are checked exactly in the verifier's Block C. `[]`

**Corollary 4.3 (the obstruction).** For the pair of Theorem 4.2, every
single-block statistic of span at most `L-2` is identically distributed on
`S` and `T` (Theorem 4.1). Any estimator from such statistics therefore has
the same output distribution on the two truths, while their mass vectors
differ by `1/h` in sup norm (`1` in multiplicity). For at least one of the
two,

```
sup_w |thetahat_w - m_w/h| >= 1/(2h) > 1/(8hBcap),
```

with probability one, at every `n`; whereas both truths are legal members
of `C_506 cap R2` and have finite `N*`. The loss factor in `N_A` against
`N*` is therefore infinite on this family: no sample size suffices.

### 4.3 What the obstruction does not cover

**Remark 4.4.** (i) Seeds of span `L-1` (containing both `0` and `L-1`) are not covered; the pair of Theorem 4.2 is distinguished by full-span seeds, and the estimator of Sec. 3 uses exactly those. (ii) Multi-block statistics -- pairs of `k`-mers at a relative offset, or the full `k`-mer multiset of a read -- are not covered: their joint law depends on higher-order profiles than `N_{k0}`, so Theorem 4.1 does not apply. (iii) No lower bound for general `O(nL)` word-RAM algorithms is claimed. (iv) The `k = L` statistic identifies `m` in expectation (Lemma 2.3), but its exact channel inversion carries the exponential amplification `(31/28)^L` of Lemma 2.1; the two extremities are therefore separated by the analysis, not closed.

## 5. What is proved, imported, finite, open

**Proved here.** Lemma 2.1 (channel), 2.2 (offset invariance), 2.3
(marginal tower), 2.4 (whitening), Lemma 3.1 (seed system and `rho`),
Theorem 3.2 (`(I_7)` at the `h^{6+o(1)}` scale), Theorem 4.1 (blindness),
Theorem 4.2 (explicit pair), Corollary 4.3 (infinite loss for the family).

**Imported (audited scopes).** Definitions; `(I_6)`, `v_G`; `(I_5)`,
`gamma`, `t_P`, `t_T`; `X5(2)`; log bounds; Hoeffding, convex order,
Chernoff.

**Imported with status unaudited (comparison only).**
`r2-route2-506.md`, `r2-budget-506.md`.

**Finite computations (evidence/illustration only).** The verifier's
Blocks A-G.

**The structural dilemma (summary of Secs. 3-4).** A mass statistic for a
component `G` must accept a large fraction of the reads from `G` (a large
diagonal) and reject reads from other components (small off-diagonal). For
a single-block seed the diagonal is at most `(19/20)^k`, and separation
forces `k = Omega(log h)` (Lemma 3.1), so each read carries only
`h^{-Theta(1)}` of the Fisher information about the mass; the resulting
scale is `h^{6+o(1)}` (Theorem 3.2). The assignment (near-neighbour search)
has diagonal `1 - p0` near one, but computing it is exactly the search
[r2-assign-506.md](r2-assign-506.md) Sec. 2.3 reduces the problem to. No
`O(nL)` statistic interpolating between the two is known; for the
single-block family the blindness of Sec. 4 is exact, so none exists there.

**Open.** A lower bound for all `O(nL)` statistics; multi-block blindness;
`V = O(L)` for the trie; `(DET)`/`(MAR)` uniformity; `(PSOUND)`;
`(SUP')` on all of `R2_open`; milestone 2.

## 6. Finite verifier

`python3 docs/research/verify_506_r2_mass.py` -- 336 exact checks,
standard library and `Fraction` only, no float in any assertion, no
randomness:

* **A** the channel: `K 1 = 1`, `K v = (14/15) v` on the complement,
  `K^{-1} = (15/14) I - (1/56) J` by exact matrix product, the sup norm
  `31/28` of `K^{-1}` and `(31/28)^2` of the tensor square.
* **B** offset invariance of the `k`-mer law on a small word and its
  shift; the marginal tower for all `k <= k0 <= h` with overlapping
  occurrence counting.
* **C** the explicit pair of Theorem 4.2: `h = 3L`, `v` a `(L-2)`-mer
  occurring three times, equal profiles at `k = 1, 2, 3, 5, 7, 9, 50, 100,
  200, 399`, differing `L`-spectra with sup gap `1`, all `(L-1)`-mers
  distinct, primitivity, `h >= 6L/5` and `h < K` by exact integers.
* **D** the `P`-pattern multiset identity: exhaustive over all seeds `P` at
  `L = 8`, sampled gapped seeds and every contiguous length at `L = 400`,
  and at least one full-span seed that distinguishes the pair.
* **E** the conditioning arithmetic: the hypergeometric mean bound on a
  small instance, the exact choice `k = 52` at `L = 400, h = 1200` with
  `rho <= 1/4`, `k = O(log h)`, the `n`-scale `470 h^4 Lambda`, and the
  growth of the `n`/`X5(2)` ratio with `h`.
* **F** the `k = L` amplification `(31/28)^L` and `(15/14)^L` are
  exponential at `L = 400`.
* **G** brute-force cross-check at `(L,h) = (4,6)` over binary words:
  when all `(L-1)`-mers are distinct the spectrum fibre is the rotation
  class; and a witness pair with equal spectra that are not rotations.

## Ledger

* **Question.** Produce the `R2` window-mass estimates without assigning
  reads to windows, in worst-case `O(nL)`, as linear statistics with a
  well-conditioned system and the `1/20` channel inverted exactly (or a
  sketch, or an exact obstruction), keeping the scope lock.
* **Result.** (a) The exact algebra: `K = (14/15)I + (1/60)J`,
  `K^{-1} = (15/14)I - (1/56)J`, `||K^{-tensor L}||_inf = (31/28)^L`;
  every offset-averaged `k`-mer statistic is `(n/h)K^{tensor k}N_k` and
  `N_k = margin_k m`. Full-span spaced seeds give `M = D + E` with
  `rho <= 1/4` at `k = O(log h)` (explicit: `k = 52` at `L = 400`,
  `h = 1200`), condition number at most `5/3`, and an `O(nL)`
  assignment-free mass estimator meeting `(I_7)` at
  `h^{6+o(1)} Lambda` reads -- a strictly weaker interface than `(I_6)`,
  not `N_A <= C N*`. (c) An exact obstruction: for the explicit pair in
  Theorem 4.2 (`L = 400`, `h = 1200`, both in `C_506 cap R2`), every
  single-block spaced-seed statistic of span `<= L-2` (including all
  contiguous `k`-mer counts, `k <= L-1`) is identically distributed on
  the pair while the mass vectors differ by `1/h` in sup norm, so no such
  estimator meets the interface at any `n` (infinite loss).
* **Epistemic class.** Proved analytic statements plus exact finite
  computations in the companion verifier; the obstruction is for a stated
  statistic family, not a general lower bound; the note is unaudited and
  no milestone is completed.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `L >= 400` in the sup-interface parts; `u >= 3`; support recovery for
  Sec. 3; `R2`/`C_506` definitions of Sec. 1.1.
* **Evidence.** Secs. 2-4; [verify_506_r2_mass.py](verify_506_r2_mass.py)
  (336 exact checks).
* **Failed approaches.** Equal-profile pairs at the gadget level (a
  single repeated `(k0-1)`-mer is not enough: the theta graph has a
  unique Euler circuit; a multiplicity-three vertex is needed, which is
  the construction of Theorem 4.2); contiguous `k`-mer inversion for
  `k < L` (blind, Sec. 4); exact-read counting (exponential `(20/19)^L`,
  `r2-route2-506.md`, UNAUDITED); treating `(I_7)` as `(I_6)` (the
  `h^{1/2+o(1)}` factor at `theta_G = 1/h`).
* **Recommended next packet.** (i) Extend the obstruction to multi-block
  statistics of span `O(L)` or find a positive route there; (ii) decide
  whether `N* = Omega(h^4 (20/19)^{O(log h)})`, i.e. the open `X5` item 5
  upper scale, which is exactly what Theorem 3.2 would need; (iii) the
  bounded-word accounting of the seed hash and the exact rounding.
* **Branch and commit.** `research/506-s50-r2mass-20261213`, based on
  `origin/optimal-noisy` (`2e06a417`).

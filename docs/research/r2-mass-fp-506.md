# The fixed-point step of the `R2` assignment-free mass estimator: no contraction, the `Bcap(n)` read count, and two-block blindness (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **research note; the fixed-point hypothesis `(FP)` is refuted as a
contraction; the read count is re-derived and its comparison with `N*` is
open (it needs `X5(5)`); the
single-block obstruction is extended to every multi-block statistic of
extent at most `L-1` and is sharp at extent `L`.** Session 50, 2026-12-13.
The note was written on `research/506-s50-r2fp-20261213`, based on
`origin/optimal-noisy` at `bb5ac8ab`, and is repaired here on
`research/506-s50-r2fpfix-20261213`, based on the audit branch
`origin/research/506-s50-r2fpaudit-20261213` at `34849291`. Exactly
`epsilon = 1/20` symmetric substitution throughout;
no other noise rate is considered. No Lean, no manuscript change, no
milestone completion. **`(SUP')` on all of `R2_open`, `(PSOUND)`, `X8'`
and milestone 2 remain open.**

This note works on the repaired mass note [r2-mass-506.md](r2-mass-506.md)
and its independent audit [r2-mass-audit-506.md](r2-mass-audit-506.md)
(items 2b, 2d, 2f, 2g, 2h are the ones consumed here). It uses only merged,
audited statements at their audited scopes and cites each one.

## 0. Verdicts, in packet order

| # | Packet item | Verdict |
|---|---|---|
| 1 | Prove `(FP)` by a contraction or monotone iteration with Lipschitz constant `< 1` on a region the first estimate reaches, or refute it | **REFUTED as a contraction (proved).** `M(theta)` depends on `theta` only through the conditional weights `pi = theta/mu` (Lemma 2.1). With `pi` fixed the map `Phi` is idempotent, its fixed set is a union of simplices of dimension `|A|-r`, and its Lipschitz constant is at least `1` on any set containing two fixed points (exactly `1` on the fixed set; Proposition 2.2). No constant `< 1` can hold on any ball around a fixed point. An exact instance at `L = 9`, `h = 11` (the witness `CAAAAACAAAA`, primitive, singleton own-length spectrum fibre, in `R2`) has two fixed points within radius `1/(2h)` of the truth whose component masses differ by at least `1/100` (Block B of the verifier). The competing point is an admissible probability weight vector on the same support; it is not certified to be the `L`-spectrum of a word. |
| 2 | Re-derive the read count with `Bcap = Bcap(n)` and decide whether it is within `C N*` | **Re-derived; the `N*` comparison is OPEN (conditional on `X5(5)`).** The threshold is the least `n` with `n >= A h^4 Bcap_eff(n)^2` (plus the proportion threshold), `A = 8*57^4 Lambda (20/19)^{2k}/(1-rho)^2`. Uncapped this is `Theta(A^2 h^8 L/u)`, capped `Theta(A h^4 Kguard^2)`: `h^{8+Theta(1)} L/u` or `h^{4+Theta(1)} Kguard^2`. At `h = K//2` the recorded dense-split bound is `4^L`-dominated, so `n_seed/N* -> infinity` is not proved; it would follow from the open `X5(5)`. `n_seed` is sufficient, not necessary, so `N_A <= C N*` is not refuted (Sec. 3). |
| 3 | Extend the obstruction to two-block statistics or show they separate the merged pair | **BOTH, and the boundary is exact.** Theorem 4.1: for equal `N_{k0}` profiles, every statistic with extent `E <= k0` -- in particular every two-block (indeed every multi-block) statistic of extent at most `L-1` when `k0 = L-1` -- has the same law on the pair. For the explicit pair of [r2-mass-506.md](r2-mass-506.md) Theorem 4.2 (the pair theorem) the boundary is attained: the extent-`L` two-block statistic (first letter, last letter) already separates the pair (Proposition 4.2, exact counts). |

Nothing open is called proved. The extension of the obstruction is to a
stated statistic family, not a lower bound for all algorithms.

## 1. Setting and imports

The benchmark, the class `C_506`, the region `R2`, the comparator `N*`,
the constants `tau = 8L/25 - 1`, `K = ceil(L sqrt(V^L))`,
`V = 3307/3136`, `Bcap = Bcap(n)`, `Kguard(L) = L 2^{ceil(L/25)} + L`,
`Bcap_eff = min(Bcap, Kguard)` and `Delta = 1/(2hBcap_eff)` are exactly
those of [r2-mass-506.md](r2-mass-506.md) Sec. 1.1, imported from
[r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 1.1 and
[composition3-promise-506.md](composition3-promise-506.md) Sec. 1
(audited). The seed system, `R_{G,w} = (1/57)^{d_P(w0(G),w)}`,
`M(theta)_{G,G'} = (1/mu_{G'}) sum_{w in G'} theta_w R_{G,w}` and
`E[T_G]/n = (19/20)^k (M(theta) mu)_G` are [r2-mass-506.md](r2-mass-506.md)
Lemma 3.1 (repaired). The hypothesis `(FP)` and the conditional
Theorem 3.2 are ibid. Sec. 3.3.

Merged yardstick bounds, [composition3-promise-506.md](composition3-promise-506.md) Sec. `X5`
(audited), with `t = log2(1/delta)`:

```
X5(1)  N*(B,L,delta) nondecreasing in B;
X5(2)  N*(B,L,delta) >= c_B B^4 t/L            (B > L);
X5(3)  10^{-8} L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L);
X5(4)  N*(B,L,delta) >= c_= L(t+ln L).
```

The uniform upper bound `N*(B,L,delta) <= C B^4 t/L` (`X5` item 5) is
**OPEN**. The recorded upper bound for `B > L` is the dense-split one,
`N*(B,L,delta) <= C[4^L + t B^4 V^L]` with an absolute constant
([dense-split-certificate-506.md](dense-split-certificate-506.md) Eq. (1)),
tabulated in [nstar-scale-506.md](nstar-scale-506.md) Sec. 5. It is
`O(B^4 t V^L)` only where `B^4 V^L` dominates `4^L`; Sec. 3 below is
exactly at `B = K//2`, where it does not.

## 2. The fixed-point step: structure and refutation

### 2.1 The seed matrix depends only on the conditional weights

Write `A` for the support (the distinct length-`L` windows, `|A| <= h`),
`m_w >= 1` their multiplicities, `theta_w = m_w/h`, `mu_G = sum_{w in G} theta_w` on a
component `G`, and `pi_w = theta_w/mu_{G(w)}` (so `sum_{w in G} pi_w = 1`).

**Lemma 2.1 (proved).** For every seed `P`,
`M(theta)_{G,G'} = sum_{w in G'} pi_w R_{G,w}`. Hence `M(theta)` depends on
`theta` only through `pi`, not through `mu`: if `theta' = pi mu'` has the
same `pi` and another mass vector `mu'`, then `M(theta') = M(theta)`.
Moreover `M(theta) mu = R theta`.

*Proof.* Substitute `theta_w = pi_w mu_{G'}` in the definition and cancel
`mu_{G'} > 0`. `[]`

This is the point the audited statement `2d` leaves as an unknown: the
matrix to invert is a function of `pi`, and `pi` is exactly the
within-component assignment information.

### 2.2 The map is idempotent and its fixed set is a continuum

Let `T` be the observed seed counts and, for a probability vector `theta`
on `A`, let

```
mu(pi)      = Norm( M(pi)^{-1} T/n ),      Norm(v) = v / (1^T v),
Phi(theta)  = pi(theta) . mu(pi(theta)),
```

where `.` is the componentwise product, `pi(theta)_w = theta_w/mu_{G(w)}`
and `M(pi)` is the matrix of Lemma 2.1. (`Norm` is the normalisation that
makes `Phi` land in the simplex; the unnormalised map of
[r2-mass-506.md](r2-mass-506.md) Sec. 3.3 has the same degeneracy, with
non-normalised fixed points.) The true `theta*` is a fixed point in
expectation, `mu(pi*) = mu*`.

**Proposition 2.2 (proved).** For every `pi` with `M(pi)` invertible:

1. `pi(Phi(theta)) = pi(theta)` and `mu(Phi(theta)) = mu(theta)`;
2. `Phi(Phi(theta)) = Phi(theta)` (`Phi` is idempotent);
3. `theta(pi) := pi . mu(pi)` is a fixed point, and the fixed set is
   `{theta : mass(theta) = mu(pi(theta))} = {theta(pi) : pi in prod_G Simplex(G)}`
   with `mass(theta)_G = sum_{w in G} theta_w`, a union of simplices of
   total dimension `|A| - r = sum_G (|G| - 1)` (`r` the number of components);
4. on the fixed set `Phi` is the identity, so `||Phi(x)-Phi(y)|| = ||x-y||`
   for fixed `x != y`; hence the Lipschitz constant is at least `1` on any
   set containing two fixed points, and exactly `1` on the fixed set.

*Proof.* (1) `mu(pi)_G` is the mass of `pi . mu(pi)` on `G` because
`sum_{w in G} pi_w = 1`, and `pi(Phi(theta)) = pi(theta)` by construction.
(2) follows from (1) and the fact that `M` depends only on `pi`
(Lemma 2.1). (3) A point is fixed iff `theta = pi(theta) . mu(pi(theta))`,
which is exactly the displayed set; the parameter `pi` ranges over a
product of simplices of dimensions `|G|-1`, summing to `|A|-r`. (4) is
immediate from (2)-(3). `[]`

**Corollary 2.3 (no contraction).** Assume some component has at least
two windows (`r < |A|`). Let `B_epsilon(theta*)` be any ball around a fixed
point that meets the interior of the simplex product. Then
`Phi` has infinitely many fixed points in `B_epsilon(theta*)`, so no
contraction (a map with constant `< 1` on a complete invariant set) can
have `B_epsilon(theta*)` as its region. In particular the merged region of
[r2-mass-506.md](r2-mass-506.md) Sec. 3.3 -- the ball of radius `2 E_seed`
around the truth for the map in the mass variable
`mu -> (20/19)^k M(pi(mu))^{-1} T/n` -- contains a continuum of fixed
points of that mass map, and hence of `Phi`. Its radius is at most
`1/(2h)` at the `n` of (3.1) below, where `E_seed <= Delta/2`; `(I_7)`
alone gives only `E_seed <= Delta`, hence `2 E_seed <= 1/h`.

*Proof.* `theta(pi)` is continuous in `pi` and equals `theta*` at `pi*`;
for `pi` near `pi*` it stays in the ball. Distinct `pi` give distinct
`theta(pi)` (their `pi` differ), and by Proposition 2.2(4) the map is an
isometry on them. The same argument applies in the mass variable, where
`mu(pi)` is fixed by `pi(mu(pi)) = pi`. `[]`

So the proposed iteration does not contract: it is the identity after one
step, and the one-step limit is the fixed point selected by the initial
`pi`, not the truth. Starting from any `pi != pi*` it converges to a wrong
fixed point.

### 2.3 An exact instance inside the region

The verifier (Block B) checks the following exactly, with `Fraction`
arithmetic. Take `L = 9`, `h = 11`, the word `CAAAAACAAAA`. It is primitive,
has a singleton own-length `9`-spectrum fibre, and `11 in [ceil(6L/5), K) = [11,12)`,
so it lies in `C_506 cap R2`. Its support has `10` distinct windows in `8`
components at `tau = 47/25` (`tau < 2`, so components are Hamming-distance-1
clusters); the window `AAAACAAAA` occurs twice, so `theta*` is not uniform
(`theta* = 2/11` there and `1/11` elsewhere). The actual `pi*` is `1` at the
duplicated window, `1/2` on the four windows of the two two-window
components, and `1` on the six singleton windows. With the full-span seed
`P = {0,...,8}` (the phenomenon is independent of the seed), `M(pi*)` is
invertible and `mu(pi*) = mu* = (2/11,2/11,2/11,1/11,...)`. The mixture
`pi_t = (1-t) pi* + t delta_{w1}` on a two-window component, at `t = 1/4`,
is another admissible `pi`, and the fixed point satisfies
`max_w |theta(pi_t)_w - theta*_w| <= 1/(2h) = 1/22` and
`1/100 <= max_G |mu(pi_t)_G - mu*_G| <= 1/(2h)`.

This `L = 9` witness is an illustration below the `L >= 400` regime where
the sup interface is used: `R2` is defined by the formula for every `L`,
and the fixed-point phenomenon uses none of the `L >= 400` machinery.

The competing fixed point is a probability weight vector on the same
support; the verifier does not certify it as the `L`-spectrum of a word.
That is not needed for the contraction claim on the weight region:
Proposition 2.2(4) refutes any constant `< 1` for a map defined on the
probability vectors of `A`, whatever the word-realizability of the other
fixed points, because a contraction has at most one fixed point. If one
additionally insists that both fixed points be word-realizable, the
refutation is not established at the word level; but then the fixed-point
equation plays no role at all:

**Dichotomy (proof, not a claim about `C_506`).** Either `pi` is supplied
from outside -- the assignment-based `t_P`, `t_T` step -- in which case
`M` is known directly and `(FP)` holds by assumption, not by a fixed-point
argument; or `pi` is not supplied, in which case `M` is not a function of
the data `T`, and the fixed set is the continuum of Proposition 2.2. A
third possibility -- that the support `A` alone determines `pi` -- would
also make `M` computable without a fixed point, but it is not proved. The
finite searches in this packet (binary and ternary sub-alphabets, `L <= 15`)
found no support carrying two different singleton-fibre spectra; that is
finite evidence, not a proof.

## 3. The read count with `Bcap = Bcap(n)`

### 3.1 The threshold

From [r2-mass-506.md](r2-mass-506.md) Theorem 3.2 and its repair `2f`,
`(I_7)` holds under `(FP)` at every `n` satisfying both

```
n >= A h^4 Bcap_eff(n)^2,     A = 8*57^4 Lambda (20/19)^{2k}/(1-rho)^2,
n >= (16200/49) ln(8hL/eps) h^2 Bcap_eff(n)^2,                          (3.1)
```

with `Lambda = ln(2h/eta)`, `eta = eps = 2^{-u}/4`, and
`Bcap(n) = max{L, max{b : 30000 b^4 u <= nL}}`,
`Bcap_eff = min(Bcap(n), Kguard)`. The seed size is
`k = k(Bcap,rho_0)`, the least `k` with
`57^4 Bcap (1-(k/L)(56/57))^{tau-4} <= rho_0`, `rho_0 = 1/4`
(ibid. Lemma 3.1, repair `2b`). Let `n_seed` be the least `n` satisfying
(3.1).

### 3.2 Self-consistent scales

`Bcap(n)^4 <= nL/(30000u) < (Bcap(n)+1)^4` while
`Bcap(n) < Kguard` (and `Bcap >= L`). Substituting into (3.1):

* **uncapped** (`Bcap_eff = Bcap(n)`): `n >= A^2 h^8 L/(30000u)` from the
  first line, so `n_seed = Theta(A^2 h^8 L/u) = h^{8+Theta(1)} L/u`;
* **capped** (`Bcap_eff = Kguard`): `n_seed = Theta(A h^4 Kguard^2) = h^{4+Theta(1)} Kguard^2`.

Both regimes are `h^{6+Theta(1)}` or more. The exponent is not `o(1)`:
`k = Theta(L)`, so `(20/19)^{2k}` is a positive power of `h`. The
small-`x` approximation `ln(1-x) ~ -x` gives the linearised slope
`L/((56/57)(tau-4)) = 3.3101...`, but it is not the value at `h = K//2`,
where `x = (56/57)k/L` is about `0.24`. At `h = K//2` the exact seed size
is `k = 98` at `L = 400`, and exactly
`h^{1/2} < (20/19)^{2k} < h`: the exponent at that point lies in
`(1/2, 1)`, not at `0.3395` (repair `2g`). The exact self-consistent `n`
is what (3.1) defines; the earlier evaluation at `Bcap = h` was not the
parameter at the claimed `n` (repair `2g`).

Finite checks (Block C): at `L = 400`, `h = 1200`, `tau = 127`,
`k = 74` is the least `k` with `rho <= 1/4` (and `k = 73` fails with
exponent `tau-4`, succeeds with `tau-2`, `k = 52` fails);
`Bcap(h^6) = 10733 > h`; `Kguard = 26214800 >= h`; at `h = K//2`,
`k(h) = 98` and `h^{1/2} < (20/19)^{2k(h)} < h`; the uncapped scale
exceeds `h^8`.

### 3.3 Comparison with `N*`

Take `B = h` and `h = K//2` (which is in `R2`; at `L = 400`,
`K = 16356417` and `h = 8178208`). Because `A L^3 >= 480000u` (checked
exactly: `A >= 8*57^4*Lambda >= 8*57^4*11` and `8*57^4*11*L^3 >= 480000u`),
one has `n_seed >= A h^6`: otherwise `Bcap_eff(n_seed) < h <= Kguard`, so
`Bcap_eff = Bcap`; if `Bcap > L`, then `nL < 30000u h^4` and
`n >= A h^4 L^2`, hence `A L^3 < 30000u`; if `Bcap = L`, then
`nL < 30000u (L+1)^4 <= 480000u L^4` and `n >= A h^4 L^2 >= A L^6`,
hence `A L^3 < 480000u`; both contradict the displayed inequality.

The recorded dense-split upper bound at `B = h` is
`N* <= C[4^L + t h^4 V^L]` with an absolute `C`
([nstar-scale-506.md](nstar-scale-506.md) Sec. 5,
[dense-split-certificate-506.md](dense-split-certificate-506.md) Eq. (1)).
The `4^L` term dominates: at `L = 400`, exactly
`4^L > 10^200 h^4 V^L` (checked as `12544^L > 10^200 h^4 3307^L`), so this
bound gives only `n_seed/N* >= n_seed/O(4^L)`, which does not diverge;
even the explicit factor `A_floor h^6` of the repaired lower bound
satisfies `A_floor h^6 < 10^{-180} 4^L` at `L = 400`. Hence
`n_seed/N* -> infinity` is **not proved** on this route.

The comparison would follow from the **open** uniform bound `X5(5)`,
`N* <= C B^4 t/L`: then `n_seed/N* >= A h^2 L/(C t)`, and with
`h = K//2 >= L V^{L/2}/3`, `h^2 >= L^2 V^L/9`, `Lambda > 11`,
`k(Bcap(n_seed)) >= k(h)` (as `Bcap(n_seed) >= h`) and
`(20/19)^{2k(h)} >= h^{1/2}` (all checked exactly at `L = 400`;
`k(h) = 98` there), the ratio diverges. This is conditional on `X5(5)`,
which is open.

Finally, `n_seed` is the least `n` where the displayed *sufficient*
conditions for `(I_7)` are proved; it is not a lower bound on `N_A`.
Nothing here refutes `N_A <= C N*`: the honest statement is that the
analysed sufficient read count is far above `C N*` if `X5(5)` holds, and
the comparison is open with the recorded dense-split bound.

## 4. Two-block statistics

### 4.1 Blindness for every statistic of extent at most `L-1`

**Theorem 4.1 (proved).** Let `S`, `T` be cyclic words of equal length `h`
with `N_{k0}(S) = N_{k0}(T)`, `k0 <= h`. Let a statistic use finitely many
positions `p_1 < ... < p_s` of a read, with extent
`E = p_s - p_1 + 1`. If `E <= k0`, then the joint law of the letters at
those positions is the same for `S` and `T`. In particular, for two blocks
at offsets `j1 < j2` with lengths `k1, k2` (`j2 + k2 <= L`), the extent is
`j2 + k2 - j1`, and the statistic is blind whenever it is at most `L-1`
(taking `k0 = L-1`).

*Proof.* All used positions lie in `[p_1, p_1 + k0 - 1]` because
`E <= k0`, so the tuple is a function of the `k0`-mer starting at `p_1`.
Summing over the
uniform start gives a function of `N_{k0}`, which is equal for `S` and `T`;
the noisy channel `K^{tensor s}` is applied coordinatewise. `[]`

This is [r2-mass-506.md](r2-mass-506.md) Theorem 4.1 with the single block
replaced by an arbitrary finite family of positions; the proof is
word-for-word.

### 4.2 Sharpness at extent exactly `L`

**Proposition 4.2 (exact computation).** Let
`S = v AC v GT v CA` and `T = v GT v AC v CA` be the explicit pair of
[r2-mass-506.md](r2-mass-506.md) Theorem 4.2 (`L = 400`, `h = 1200`,
`v` a `398`-mer). The extent-`L` two-block statistic with blocks `[0,1)`
and `[L-1,L)` (first letter, last letter) has different laws on `S` and
`T`: the exact joint count vectors over the `1200` starts differ (Block D).
So two-block statistics do separate the merged pair, and the blindness
boundary `E = L-1` is exact. The obstruction therefore covers every
multi-block statistic of extent `<= L-1`, and nothing at extent `L`.

## 5. What is proved, imported, finite, open

**Proved here.** Lemma 2.1 (`M` depends only on `pi`), Proposition 2.2
(idempotence, continuum of fixed points, Lipschitz constant at least `1`
on any set containing two fixed points),
Corollary 2.3 (no contraction), the dichotomy of Sec. 2.3, the read-count
re-derivation (3.1)-(3.2) and the conditional comparison with `N*` under
`X5(5)` (Sec. 3.3), Theorem 4.1
(multi-block blindness of extent `<= L-1`) and Proposition 4.2 (extent `L`
separates the explicit pair).

**Imported (audited scopes).** Definitions and `R2`, `C_506`, `N*`;
`X5(1)`-`X5(4)`; the recorded dense-split upper bound
`C[4^L + t B^4 V^L]`;
[r2-mass-506.md](r2-mass-506.md) Lemma 3.1 and Theorem 3.2 (conditional on
`(FP)`), Theorem 4.2; the read model and the `1/20` channel.

**Finite computations (evidence/illustration only).** The verifier
[verify_506_r2_mass_fp.py](verify_506_r2_mass_fp.py), 82 exact checks.

**Open.** `(FP)` is not proved and, as a contraction, is refuted; a positive
resolution needs either the assignment step (outside the assignment-free
class) or a proof that the support determines `pi` (not proved). Also open:
whether the seed route is within `C N*` (needs `X5(5)` or a better upper
bound), the actual `N_A` of the estimator, the all-`n` bounded-word `O(nL)`
time; `(SUP')` on `R2_open`; `(PSOUND)`; `X8'`; milestone 2.

## 6. Finite verifier

`python3 docs/research/verify_506_r2_mass_fp.py` -- 82 exact checks,
standard library and `Fraction` only, no float in any decision, no
randomness:

* **A** exact noisy-read enumeration of `E[T_G]/n = (19/20)^k (M(pi)mu)_G`
  on the `L=9,h=11` witness; `M` unchanged when `mu` is scaled at fixed
  `pi`; `Phi` idempotent for `pi*` and a far `pi`; fixed-set dimension
  `|A|-r` (and `|A|-r != h-r` for the witness); two distinct fixed
  points at positive distance (Lipschitz `>= 1`).
* **B** the witness is primitive, singleton-fibre and in `R2`; `pi*` is
  `1` at the duplicated window, `1/2` in the two-window components and `1`
  on the singletons (while `theta* = 2/11` at the duplicated window); the
  normalised fixed point at `pi*` is the truth mass; the perturbed fixed
  point at `t = 1/4` is within `1/(2h)` in both `theta` and `mu` and has
  mass sup-difference between `1/100` and `1/(2h)`.
* **C** `tau = 127`; `k = 74` (and `73` with `tau-2`, `52` failing);
  `Bcap(h^6) = 10733` (and `10724` admissible); the uncapped and
  capped scales; `A L^3 >= 480000u`; `h = K//2` in `R2` with `k(h) = 98`,
  `h^{1/2} < (20/19)^{2k(h)} < h`, `h^2 >= L^2 V^L/9` and `Lambda > 11`;
  the recorded
  dense-split bound is `4^L`-dominated (`4^L > 10^200 h^4 V^L` and
  `A_floor h^6 < 10^{-180} 4^L`).
* **D** the small equal-`(L-1)` pair `('AACACC','AACCAC')` at `L=4,h=6`
  with every two-block statistic of extent `<= 3` blind, including
  extent exactly `3 = k0`; the explicit pair
  with extent `<= L-1` blind for a sample and extent `L` (first and last
  letter) separating.

## 7. Repair log from the independent audit

This note was independently audited in
[r2-mass-fp-audit-506.md](r2-mass-fp-audit-506.md) (branch
`origin/research/506-s50-r2fpaudit-20261213`, commit `34849291`). The core
results -- Lemma 2.1, idempotence and the fixed set, the `L = 9`, `h = 11`
two-fixed-point witness, Proposition 4.2 -- stand. Item 2b failed. The
following repairs were applied here as separate commits; history is not
rewritten. Item numbers are the audit's verdict items and its Sec. 7
repair labels.

* **R1 (item 1).** Fixed-set dimension `h-r` -> `|A|-r`; the support is the
  distinct windows (`|A| <= h`). Commit `b6dfa889`.
* **R2 (item 1).** `r < h` -> `r < |A|`. Commit `7bf9a766`.
* **R3 (item 1).** "Lipschitz constant exactly 1" -> "at least 1 on any set
  containing two fixed points; exactly 1 on the fixed set". Commit
  `489356b9`.
* **R4 (item 1).** The quoted `2/11`, `1/11` are `theta*`; the actual `pi*`
  is `1` at the duplicated window, `1/2` in the two-window components and
  `1` on the singletons. Commit `2ac3ecfd`.
* **R5 (item 1).** The merged region is stated in the mass variable `mu`;
  its radius `1/(2h)` comes from `E_seed <= Delta/2` at the `n` of (3.1),
  not from `(I_7)` alone. Commit `9e43bf88`.
* **R6 (item 2a).** `Bcap(n_seed) >= h` is proved from `A L^3 >= 480000u`,
  not `A h^2 L >= 30000u`. Commit `d9cd9789`.
* **R7 (item 2a).** `Bcap(h^6) = 10733`, not `10723`. Commit `b951d6b3`.
* **R8 (item 2b).** The `N*` refutation is withdrawn. At `B = h = K//2` the
  recorded dense-split bound is `4^L`-dominated; `n_seed/N* -> infinity`
  would need the open `X5(5)`. Commit `a835817d`.
* **R9 (item 2b).** Status, verdict table, Sec. 5 and the ledger record that
  `N_A <= C N*` is not refuted and that `n_seed` is a sufficient read
  count, not a lower bound. Commit `3bd8d77e`.
* **R10 (item 3).** Theorem 4.1 extent condition `E <= k0 - 1` ->
  `E <= k0`. Commit `b28332b2`.
* **R11 (item 1).** The `L = 9` witness is labelled as an illustration
  below the `L >= 400` sup-interface regime. Commit `f641c503`.
* **R12 (item 2a).** The linearised slope `3.3101` and exponent `0.3395`
  are replaced by the exact `k(h) = 98` and
  `h^{1/2} < (20/19)^{2k(h)} < h` at `h = K//2`. Commit `f1d228c4`.
* **Verifier (all items).** `verify_506_r2_mass_fp.py` now has 82 exact
  checks; no check asserts a withdrawn claim, and the corrected values are
  checked exactly. Commits `1db6114c` and `211b7521`.
* **Provenance.** This repaired note is on
  `research/506-s50-r2fpfix-20261213`, based on the audit branch
  `origin/research/506-s50-r2fpaudit-20261213` (`34849291`) over the note
  branch `origin/research/506-s50-r2fp-20261213` (`a8cabeb4`) and
  `origin/optimal-noisy` (`bb5ac8ab`). Commit `3cdf4339`.

No merged note on `origin/optimal-noisy` cites this note (checked with
`git grep`), so no merged note was marked.

## Ledger

* **Question.** Settle the fixed-point step `(FP)` of the `R2`
  assignment-free mass estimator, re-derive the read count with
  `Bcap = Bcap(n)` against `N*`, and extend the single-block obstruction to
  two-block statistics (#506 milestone 2, exactly `epsilon = 1/20`).
* **Result.** `(FP)` is refuted as a contraction: `M` depends on `theta`
  only through `pi`, the map is idempotent with a continuum of fixed points,
  and its Lipschitz constant is at least `1` on any set containing two fixed
  points (exactly `1` on the fixed set); an exact `C_506 cap R2`
  instance has two fixed points within `1/(2h)` with different masses. The
  read count with `Bcap(n)` is `h^{8+Theta(1)} L/u` (uncapped) or
  `h^{4+Theta(1)} Kguard^2` (capped); the `N*` comparison is open: at
  `B = h = K//2` the recorded dense-split bound is `4^L`-dominated, and
  divergence would need the open `X5(5)`. `n_seed` is sufficient, not
  necessary, so `N_A <= C N*` is not refuted. Every multi-block statistic of
  extent `<= L-1` is blind on the merged pair, and extent `L` separates it.
* **Epistemic class.** Proved analytic statements plus exact finite
  computations; the obstruction is for a stated statistic family; no
  milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `R2`/`C_506` definitions; `L >= 400` only where the sup interface is
  cited; `u >= 3`.
* **Evidence.** Secs. 2-4; [verify_506_r2_mass_fp.py](verify_506_r2_mass_fp.py)
  (82 exact checks); the merged citations of Sec. 1.
* **Failed approaches.** Treating `M` as known (it is `M(pi)`); seeking a
  contraction on the ball around the truth (the fixed set fills it); using
  `X5(2)` alone for the `N*` comparison (a lower bound cannot refute);
  reading the dense-split bound as `O(B^4 t V^L)` at `B = K//2` (the `4^L`
  term dominates); extending the obstruction past extent `L-1` for two
  blocks (extent `L` already separates the pair).
* **Recommended next packet.** (i) Decide whether the support determines
  `pi` (a proof would make `M` computable without assignment, a
  counterexample would restore the fixed-point obstruction at the word
  level); (ii) prove `X5(5)` or a better upper bound in the `B = K//2`
  regime, and prove or refute a lower bound on `N_A`; (iii) the bounded-word
  `O(nL)` accounting; (iv) close `(SUP')` on `R2_open`.
* **Branch and commit.** `research/506-s50-r2fpfix-20261213`, based on
  `origin/research/506-s50-r2fpaudit-20261213` (`34849291`), which is based
  on `origin/research/506-s50-r2fp-20261213` (`a8cabeb4`) over
  `origin/optimal-noisy` (`bb5ac8ab`); the repair commits are listed in
  Sec. 7.

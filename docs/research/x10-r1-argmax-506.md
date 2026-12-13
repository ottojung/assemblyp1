# Many classes of size `Theta(log L)` also fail for exact-argmax refinement: the maximum over correlated class sums beats the spike class (`GROW` at growing class size)` (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note; independently audited in
[x10-r1-argmax-audit-506.md](x10-r1-argmax-audit-506.md) (repairs
R-T1-R-T6 applied).** Session 50,
2026-12-13, branch `research/506-s50-r1argmax-20261213`, based on
`origin/optimal-noisy` at `b8e7badd` (merge 135). This packet addresses
gap-map leaf O3 of [m2-gap-map-506.md](m2-gap-map-506.md) (Section O3:
`X9'` on the full near-full band `R1`; only `(P-complete)` on `W_R1` is
done), specifically the open case left by the growing-class note
[x10-cand3-r1-growing-506.md](x10-cand3-r1-growing-506.md) (audited,
repairs R-B1–R-B8 applied): the argmax over many classes at class size
`Theta(log L)`, where the pairwise bound `(R)` of Theorem G is vacuous
(Section 0.4 item 1 there). **Theorem T (proved here, modulo the named
standard theorems of Section 1):** for the equal consecutive partition
with class size `ceil(log2 L)`, every `GROW` estimator (exact normalized
class sums given free, argmax class, arbitrary in-class stage 2, any
total work bound `C_W`) outputs the spike lag on each `R1` mirror
`S = (9,3000,L-3009)`, `S' = (9,L-3009,3000)` at `n0`, `u = 3`, `B = L`
with probability at most `5/16 < 7/8`, for all `L >= L0(C_s)` with
`L0` explicit in terms of the stated standard constants. The same proof
covers every class-size sequence `b_max(L) -> infinity` with
`b_max <= sqrt(L)/2`; combined with the audited Theorem G (which covers
`b_max > sqrt(L)/2` eventually), **every** growing class size
`b_max -> infinity` fails for `GROW` at large `L` (Corollary in
Section 5). The exact computation kinds (i)–(iv) of the growing note
already fail to compute `M(L)=omega(1)` class sums in `O(nL)`; Theorem T
adds that the exact-argmax statistic itself fails statistically, before
any computation kind is needed, so no new exact computation kind,
word-packing, sketch-assisted exact evaluation, or two-pass scheme
inside `GROW` can rescue growing classes. What remains open is stated
exactly in Section 6: bounded class size `b_max = O(1)`, selectors that
are not exact-argmax `GROW` rules (arbitrary functions of the class-sum
vector, approximate/sketch argmax statistics), `B > L`, `R0`, `N_rem`.
No general word-RAM or cell-probe lower bound is claimed (goal (2) of
this packet is therefore not pursued: no delimited model separating
`O(nL)` from `omega(nL)` for all algorithms in `R1` is proved here, and
the scope lock is neither achieved nor refuted in full). Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered.
No Lean, no manuscript change, no milestone completion.

Companion finite verifier:
[`verify_506_x10_r1_argmax.py`](verify_506_x10_r1_argmax.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness — finite
instances are labelled evidence for the listed instances only).

Labels: **proved here** (argument in this note), **imported audited**
(proved in a named independently audited note, at that scope),
**standard** (a named standard external theorem, stated with its
constant in Section 1; not an audited import), **verified finite**
(exact bounded computation; listed instances only), **context**
(named, not used in a proof), **open**.

## 0. Result

Throughout `eps = 1/20`, `x0 = 19/20`, `y0 = 1/60`, `d0 = x0 - y0 = 14/15`,
`L >= 2`, `u >= 3`, `B0 = 2000`, `L1 = 5000`, and `C_506`, `N*`,
Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1,
1.2, 3.2 (imported audited). `R1`, `R0`, `R_rem`, `N_rem` and
`(P-complete)` are as in
[x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) Section 0
(imported audited, repaired). The class `GROW(M,C_W)`, the anchor
`x = 9` gratis, `F_a`, `S_J`, the mirrors, and `n0 = ceil(C_s L(3+ln L))`
(`C_s >= 1` fixed, `3L <= n0 <= (4/3)C_s L(3+lnL)`) are as in Definition
GROW of the growing note (audited), Section 0. The word-RAM model is
that note's Section 0 model.

**Partition.** Let `s = ceil(log2 L)` and `M = ceil((L-2)/s)`. The lag
set `A_9 = {1,...,L-1} \ {L-9}` (size `L-2`) is partitioned into `M`
consecutive classes in increasing lag order with sizes differing by at
most one: `b_min = floor((L-2)/M)`, `b_max = ceil((L-2)/M)`. Then
`b_max <= s` (since `(L-2)/M <= s`) and `b_max >= s/2` for `s <= L-2`
(since `M <= (L-2)/s + 1` gives `(L-2)/M >= s/(1+s/(L-2)) >= s/2`), and
`b_min >= b_max - 1 >= b_max/2` for `b_max >= 2`. Let `J*` be the class
containing the spike lag `a0 = 3000` under `S` (containing `c0 =
L-3009` under `S'`), and let `𝒬` be the set of classes other than `J*`
with `pairsum_J = 0` (Lemma P, Section 2: at most 12 classes have
`pairsum_J > 0`, so `|𝒬| = Q >= M - 13`).

**Theorem T (many classes of size `Theta(log L)` fail statistically;
proved here modulo (S-SUD), (S-BT), (S-CCK)).** *Let `C_s >= 1`,
`C_W >= 1`. There is an explicit `L0(C_s)` (conditions (L1)–(L6) in
Section 4.3, explicit in `C_s` and the standard constants `c_S`,
`C_CCK` of Section 1) such that for every `L >= L0(C_s)`, at
`n = n0`, `u = 3`, `B = L`, every `GROW(M,C_W)` estimator for the above
partition outputs the spike lag with probability at most `5/16 < 7/8`
on each mirror. Hence no such estimator is `(P-complete)` on `R1`, for
every `(C_s,C_W)` (with `C_s` at the slice value `max(1,15000 c_q)` as
in Section 4.4).*

The mechanism is a maximum, not a pairwise comparison: each competitor
class in `𝒬` beats the spike class with tiny probability (the pairwise
ratio `(R)` is a large constant at `b = Theta(log L)`), but the maximum
of `Q = Theta(L/log L)` centred competitor fluctuations, whose pairwise
distances are all at least `d_min` (Lemma VL), has expectation at least
`c_S (d_min/2) sqrt(log Q)` (Sudakov), which exceeds the spike gap
`<= 1/b_max` once `b_max` exceeds an explicit constant multiple of
`C_s` (the ratio in Section 4 scales like `sqrt(b_max/C_s)`), while its
Gaussian fluctuation scale is controlled by the new variance upper
bound (Lemma VU, `c2 = 4`). Transfer from the Gaussian process to the
actual read averages is by the high-dimensional CLT for maxima
(S-CCK); no multivariate Berry–Esseen with dimension-dependent explicit
constant is proved here.

**Corollary (every growing class size fails for `GROW`; proved here
modulo the same standards plus audited Theorem G).** *The proof of
Theorem T uses only `b_max -> infinity`, `b_max <= sqrt(L)/2`,
`b_min >= 45` eventually, and `log Q >= (ln L)/2`; hence it applies to
any equal-partition sequence with `b_max(L) -> infinity` and
`b_max(L) <= sqrt(L)/2` for large `L`. For `b_max > sqrt(L)/2`,
condition `(G)` of the audited Theorem G holds eventually
(`sqrt(L)/2 >= 715827883 C_s (3+ln L)` for large `L`, since
`ln L <= 14 L^{1/14}`), so those cases are already refuted by Theorem G.
Consequently, for every `C_s, C_W` and every partition sequence with
`b_max -> infinity`, `GROW` fails on each mirror for all sufficiently
large `L`.*

### 0.1 What is not proved

No `O(nL)` procedure meeting `(P-complete)` on `R1` is found, and no
general lower bound is proved. In particular Theorem T does **not**
cover: bounded class size `b_max = O(1)`; selectors based on the
class-sum vector other than exact argmax (e.g. likelihood/matched-filter
rules on the whole vector — Section 6 records the scaling heuristic
that the same maximum obstruction is expected, as a conjecture only);
approximate or sketched class sums with argmax taken on the sketch;
stage-2 output outside the argmax class; `B > L` soundness; `R0`;
`N_rem`. The computation kinds (i)–(iv) statement is imported from the
audited growing note and is not re-proved. **Goal A and milestone 2 are
not achieved**; gap-map leaf O3 remains open outside `GROW` with growing
classes.

## 1. Scope, sources, imports and standard theorems

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly
`eps = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common
length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P (`(P-complete)`, `(P-sound)`), Definition V, `C_506`, `N*` | [composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-NUP) | `N*(L,L,delta) <= 15000 L(t + ln L)`, `t = log2(1/delta)` | [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) + audit, via `x10-cand3-remainder` Section 1 | imported audited |
| (I-C3) | `out_c3` gates; Lemma 4.1 mean formula `E[F_g] = L y0^3 + 9 y0^2 d0 + y0 d0^2 P(g) + d0^3 N_3(g)` for three-`C` truths and distinct-offset `g`; Corollary 4.2 `P(g) <= 6`; Lemma 4.3 `N_3(g) = 1` iff `g` is a rotation of `S`; Lemma 4.5 tournament completeness | [x10-cand3rest-506.md](x10-cand3rest-506.md) Sections 1–5 (repaired version) | imported audited (repaired) |
| (I-R1) | Lemma HC corollary `E|F-EX|^3 <= 20000 (E(F-EX)^2)^{3/2}` for degree-`<=3` multilinear forms; Lemma 4.1 variance proof pattern (degree-3 monomial count, rotation invariance at `h=L`); Section 4.3 mean bounds with `pairsum_J <= 15` (crude form, sharpened here for the mirrors) | [x10-cand3-r1-506.md](x10-cand3-r1-506.md) (audited, repairs applied) | imported audited |
| (I-G) | Theorem G: `GROW(M,C_W)` fails (`<=19/32` on each mirror) whenever `b_max >= 715827883 C_s (3+ln L)`, `L >= max{2*10^11,12021}`; computation kinds (i)–(iv) costs | [x10-cand3-r1-growing-506.md](x10-cand3-r1-growing-506.md) Theorem G (audited, repairs R-B1–R-B8) | imported audited |
| (I-REM) | `R1`/`R0` definitions; open set `R_rem ∪ N_rem` | [x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) (audited, repaired) | imported audited at repaired scope |

**Standard theorems used (stated with constants; not audited imports).**

- (S-SUD) Sudakov minoration (Vershynin, *High-Dimensional
  Probability*, Thm. 7.4.1, stated there with the covering number; the
  packing form is the special case applied to a maximal separated
  subset): for a finite centred Gaussian process
  `(G_t)_{t in T}` with metric `d(s,t) = ||G_s - G_t||_2` and packing
  number `N(T,d,eps)` (largest subset of `T` with pairwise distances
  `> eps`),
  ```
  E sup_{t in T} G_t >= c_S * sup_{eps>0} eps * sqrt(log N(T,d,eps)),
  ```
  for an absolute constant `c_S > 0` (the constant of the cited
  theorem; carried symbolically below). We use it only through:
  pairwise distances `>= d_min` on `𝒬` give packing number `>= Q` at
  `eps = d_min/2`, hence `E sup >= c_S (d_min/2) sqrt(log Q)`.
- (S-BT) Borell–TIS concentration: for a centred Gaussian process as
  above with `sigma_+^2 = sup_t Var(G_t) < infinity`,
  `P(sup_t G_t <= E sup_t G_t - t) <= exp(-t^2/(2 sigma_+^2))` for all
  `t >= 0`. (Constant `1` in the exponent denominator `2 sigma_+^2`.)
- (S-CCK) High-dimensional CLT for maxima (Chernozhukov–Chetverikov–Kato,
  *Gaussian approximations and multiplier bootstrap for maxima of sums
  of high-dimensional random vectors*, Ann. Statist. 41 (2013),
  Thm. 2.2): let `Y_1,...,Y_n` be iid centred vectors in `R^Q`,
  `S = n^{-1/2} sum_r Y_r`, `G` centred Gaussian with
  `Cov(G) = Cov(Y_1)`, and `c1 <= E[Y_{1j}^2] <= C1` for all `j`. Let
  `M_k = max_j (E|Y_{1j}|^k)^{1/k}`, let `u(gamma)` be the `1-gamma`
  quantile of `max_j |Y_{1j}|`, and let
  `rho = sup_x |P(max_j S_j <= x) - P(max_j G_j <= x)|`. Then for every
  `gamma in (0,1)`,
  ```
  rho <= C_CCK { n^{-1/8}(M_3^{3/4} v M_4^{1/2}) log^{7/8}(Q n/gamma)
                 + n^{-1/2} log^{3/2}(Q n/gamma) u(gamma) + gamma },
  ```
  for an absolute constant `C_CCK > 0` (the theorem's constant,
  depending only on `c1, C1`; carried symbolically below). We apply it
  to coordinate-scaled summands `Y_{rj}/sigma_j` (variances `1`, so
  `c1 = C1 = 1`; `M_3 <= 20000^{1/3}`, `M_4 <= 531441^{1/4}` by
  (I-R1)/Lemma HC); `log` is natural. The `n^{-1/6}` rate of the
  hyperrectangle CLT (arXiv:1412.3661, Thm. 2.1/Prop. 2.1) is *not*
  used: its truncation term is not controlled here, and with only the
  fourth-moment bound its tail condition is available only up to
  `q = 4`, where its second term does not vanish.

No other external theorem is used. The elementary facts `ln x <= x-1`
(all `x>0`), hence `ln L <= 14 L^{1/14}` (at `x = L^{1/14}`),
`ln 2` in `(69/100, 7/10)` (verifier [B]), `ceil(z) <= z+1`, and
`n0 <= (4/3)C_s L(3+lnL)` (imported ceiling bound) are used with these
constants.

## 2. Setup: mirrors, pair sums and gaps

Fix `C_s >= 1`, `n0` as above, anchor `x = 9` gratis, and the mirrors
`S = (9,3000,c0)`, `S' = (9,c0,3000)`, `c0 = L-3009`, for `L > 6009`
(imported audited `R1` membership and primitivity, growing note
Section 2; verifier [E] checks the `L=10000` instances). For
`a in A_9`, (I-C3) Lemma 4.1 gives
`E[F_a] = common + y0 d0^2 P(a) + d0^3 N_3(a)` with
`common = L y0^3 + 9 y0^2 d0 + y0 d0^2 N_pair(9)`,
`P(a) = N_pair(a) + N_pair(9+a)` (the non-common pair sum; the pair
`(0,9)` is in `common` and cancels in the normalised difference;
`N_pair(9) = 1` for both mirrors),
`N_3(a0) = 1`, `N_3(a) = 0` for `a != a0` in `A_9` (imported Lemma 4.3),
where `N_pair(d)` is the number of ordered `C`-pairs of the truth at
directed cyclic distance `d`. For a class `J` write
`pairsum_J = sum_{a in J} P(a)` and `X_J = S_J/|J|` (normalised class
sum, averaged over reads; `Z_J = X_J - E X_J`).

**Lemma P (pair sums for the mirrors; proved here).** *For either
mirror and every class `J` of the `Theta(log L)` partition (indeed
every interval of `A_9` of length `b_max < L - 6018`, in particular
`b_max <= s` under (L1) and `b_max <= sqrt(L)/2` for the Corollary),
`pairsum_J <= 6`. At
most 12 classes have `pairsum_J > 0`.*

*Proof.* The six directed `C`-distances of either mirror are
`D = {9, 3000, 3009, L-3009, L-3000, L-9}` (positions `{0,9,3009}` for
`S`, `{0,9,L-3000}` for `S'`; direct enumeration, verifier [E]), all
distinct for `L > 6018`, and `N_pair(d) = 1_{d in D}`. Hence
`sum_{a in J} N_pair(a) = |J ∩ D|` and
`sum_{a in J} N_pair(9+a) = |J ∩ (D-9)|` with
`D-9 = {0, 2991, 3000, L-3018, L-3009, L-18}`. Both 6-sets consist of
two clusters of diameter `3000` (`{9,3000,3009}`, `{L-3009,L-3000,L-9}`
resp. `{0,2991,3000}`, `{L-3018,L-3009,L-18}`) separated by
`L-6018 > b_max` for `L >= 2^64` (for the `Theta(log L)` partition
`b_max <= s <= sqrt(L)/3` by (L1), for the Corollary
`b_max <= sqrt(L)/2`; both are `< L-6018`). An interval of length `b_max` meets each
cluster in at most 3 points and cannot meet both clusters (their
separation exceeds its length), so each sum is `<= 3` and
`pairsum_J <= 6`. A class has `pairsum_J > 0` only if it contains a
point of `D ∪ (D-9)` (12 points), so at most 12 classes do. `[]`

**Gap bounds (proved here from (I-C3) and Lemma P).** Under `S`, for
`J in 𝒬` (`pairsum_J = 0`):
```
E X_{J*} - E X_J = y0 d0^2 * pairsum_{J*}/b_{J*} + d0^3/b_{J*} =: gap_J,
```
so `gap_J >= d0^3/b_max = 2744/(3375 b_max)` and, using
`pairsum_{J*} <= 6` and the equal-partition fact `b_{J*} >= b_min >=
b_max - 1`,
```
gap_J <= (2744 + 49*6) / (3375 (b_max-1)) = 3038/(3375 (b_max-1)) < 1/b_max
```
for `b_max >= 60` (`337 b_max > 3375`). Using only `b_min >= b_max/2`
would give `(2744 + 49*6)*2/(3375 b_max) = 6076/(3375 b_max) > 1/b_max`,
so the sharper equal-partition fact is what is used.
(verifier [A]: `y0 d0^2 = 49/3375`). Under `S'` the same holds with
`J*` the class of `c0` and the mirror distance set (identical `D`).
Write `gap_max = max_{J in 𝒬} gap_J < 1/b_max`.

A `GROW` success under `S` requires the argmax class to be `J*` (the
output lag lies in the argmax class and must equal `a0 in J*`); hence
success implies `X_{J*} >= X_J` for all `J`, and
```
P(success) <= 1 - P(exists J in 𝒬 : X_J > X_{J*}).        (FAIL)
```
It suffices to lower-bound the right-hand probability by `11/16`.

## 3. Per-read variance bounds for two-class differences

Fix two distinct classes `J,K` (`b_min >= 45`, `b_max >= 60` assumed;
both hold eventually and under (L2)–(L4)). Per read let
`D_r = X_J^{(r)} - X_K^{(r)}` (normalised difference; signs irrelevant
for variances). Conditional on the rotation `r` at `h = L`, the
indicators `u_i` are independent Bernoulli(`p_i`), `p_i in {y0,x0}`
with exactly three `x0` positions, `xi_i = u_i - p_i`,
`v_i = p_i(1-p_i) in {59/3600, 19/400}` (verifier [A]). `D_r` is
multilinear of degree `<= 3` in `u` (triples `(t,t+9,t+9+a)`,
`a in A_9`, have distinct indices), so
`D_r = E D_r + sum_{S nonempty} c_S prod_{i in S} xi_i` with orthogonal
monomials and `Var(D_r|r) = sum_S c_S^2 prod_{i in S} v_i`;
`E[D_r|r]` is rotation-independent and the conditional law is
rotation-invariant (imported audited Lemma 4.1 proof pattern, (I-R1)),
so the same bounds hold unconditionally.

**Lemma VL (variance lower bound, improved constant; proved here).**
*`Var(D_r) >= c1 L/b_max` with*
```
c1 = (19/10) * (59/3600)^3 = 3902201/466560000000  (> 1/524288).
```

*Proof.* Degree-3 monomials from non-progression triples
`T = {t,t+9,t+9+a}` with `a notin {9, L-18}` have a unique
representation overall (a second representation would be a second
forward-9 pair in `T`, forcing `a = 9` or `a = L-18`; imported audited
argument): each class contributes at least `(b-2)L` such triples
(`b = |J|` resp. `|K|`; the excluded lags contribute at most `L`
triples each), they are distinct across classes, and each has
`|c_T| = 1/b_J` or `1/b_K >= 1/b_max`. Dropping all other monomials
(nonnegative contributions) and using `prod v_i >= (59/3600)^3`,
```
Var(D_r) >= (b_J + b_K - 4) L b_max^{-2} (59/3600)^3
        >= (2 b_min - 4) L b_max^{-2} (59/3600)^3.
```
With `b_min >= b_max - 1` (equal partition) the prefactor is
`(L/b_max)(2 - 6/b_max)(59/3600)^3 >= (L/b_max)(19/10)(59/3600)^3` for
`b_max >= 60` (verifier [C]). `[]`

**Lemma VU (variance upper bound; proved here).** *For `b_min >= 45`,
`Var(D_r) <= c2 L/b_max` with `c2 = 4`.*

*Proof.* Bound `sum_S c_S^2 prod v_i` by degree, using
`prod v_i <= (19/400)^{|S|}`, `b_max/b_min <= 2`, `b_min >= b_max/2`,
and `|J|,|K| in [b_min,b_max]`. Coefficients: a degree-3 set `T` has
`|c_T| <= 1/b_J + 1/b_K <= 2/b_min` (at most two representations, and
progressions are the only multi-representation triples); a degree-2
set `{i,j}` has `c` the signed sum over triples containing it of the
remaining factor `p/b_class`; a degree-1 set `{i}` similarly. Window
averages `(1/b_J) sum_{a in J} p_{t+9+a}` equal
`y0 + d0 * h/b_J` with `h <= 3` (at most three `x0` positions), since
`a -> t+9+a` is injective.

- Degree 3: at most `(b_J+b_K)L <= 2 b_max L` triples, so the
  contribution is at most
  `2 b_max L (2/b_min)^2 (19/400)^3 <= (L/b_max) * 32 (19/400)^3`.
- Degree 2, non-anchor pairs (`{i,j}` not of the form `{t,t+9}`): at
  most two pair-instances per triple, so at most `4 b_max L` distinct
  pairs. Each pair lies in at most 4 triples per class (roles
  (first,third) and (second,third), two orientations each; the
  (first,second) role would make it an anchor pair), hence
  `|c_S| <= 8 (19/20)/b_min = (38/5)/b_min`. Contribution at most
  `(L/b_max) * 16 (38/5)^2 (19/400)^2`.
- Degree 2, anchor pairs `{t,t+9}` (`L` pairs): the coefficient is
  `[avg_J p_{t+9+a} - avg_K p_{t+9+a}]` plus the `a=9`
  (second,third) terms, bounded by
  `6 d0/b_min + 2 (19/20)/b_min = (15/2)/b_min` (verifier [D]:
  `6*(14/15) + 19/10 = 15/2`). Contribution at most
  `(L/b_max) * (15/2)^2 (19/400)^2 * (2/b_min)`.
- Degree 1 (`L` singletons): by role of `i` in the triple, the `J`-part
  is `p_{i+9} avg_J p_{i+9+a}` (first), `p_{i-9} avg_J p_{i+a}`
  (second), and `avg_J p_{i-9-a}p_{i-a}` (third). First/second
  differences are at most `(19/20)(6d0/b_min) = (133/25)/b_min` each;
  the third average differs from `y0^2` by at most
  `6(361/400)/b_J` (at most 6 exceptional lags where a factor is an
  `x0` position), so the third-role difference is at most
  `(1083/100)/b_min`. Total `|c_i| <= (2147/100)/b_min <= 22/b_min`
  (verifier [D]). Contribution at most
  `(L/b_max) * 484 (19/400) (2/b_min)`.

Summing (verifier [D], exact Fractions): the bracket is
`32(19/400)^3 + 16(38/5)^2(19/400)^2 + [(15/2)^2(19/400)^2*2 +
484(19/400)*2]/b_min`, which at `b_min = 45` is
`224350841/72000000 <= 4` and decreases in `b_min`. Hence
`Var(D_r) <= 4L/b_max`. `[]`

Consequently every normalised difference average over `n0` reads has
variance in `[c1 L/(b_max n0), c2 L/(b_max n0)]` with `c1` as in
Lemma VL and `c2 = 4`, and its standardised per-read third moment is
at most `20000` (imported audited Lemma HC corollary (I-R1) applied to
the degree-`<=3` centred form).

## 4. The Gaussian maximum and transfer (proof of Theorem T)

Let `sigma_j^2 = Var(Z_j - Z_{J*})` for `j in 𝒬` (average over `n0`
reads), so `sigma_j^2 in [c1 L/(b_max n0), c2 L/(b_max n0)]` by
Lemmas VL–VU; write `sigma_-^2 = c1 L/(b_max n0)`,
`sigma_+^2 = c2 L/(b_max n0)`, `d_min = sigma_-`. Let
`tau_+ = max_{j in 𝒬} gap_j/sigma_j <= gap_max/sigma_- < (1/b_max)/sigma_-`,
so `tau_+ sigma_+ <= sqrt(c2/c1)/b_max`.

### 4.1 Gaussian side

Let `(Ĥ_j)_{j in 𝒬}` be centred Gaussian with the covariance of
`(Z_j - Z_{J*})_j`. Pairwise distances satisfy
`||Ĥ_j - Ĥ_k||_2^2 = Var(Z_j - Z_k) >= d_min^2` (Lemma VL for the pair
`(j,k)`). By (S-SUD) at `eps = d_min/2` (packing number `>= Q`),
```
E sup_j Ĥ_j >= c_S (d_min/2) sqrt(log Q).               (SUD)
```
By (S-BT) with `t = (E sup)/2`,
`P(sup_j Ĥ_j <= (E sup)/2) <= exp(-(E sup)^2/(8 sigma_+^2))`.
Now `(E sup)^2/sigma_+^2 >= c_S^2 d_min^2 log Q/(4 sigma_+^2)
>= c_S^2 (c1/(4 c2)) log Q`, so the right side is `<= 1/4` whenever
`log Q >= 45 c2/(c_S^2 c1)` (using `ln 4 < 7/5`, i.e. `32 ln4 <= 45`
after rearrangement; verifier [B][F]): indeed
`(E sup)^2/(8 sigma_+^2) >= c_S^2 c1 log Q/(32 c2) >= ln 4`.
Hence `P(sup_j Ĥ_j > (E sup)/2) >= 3/4`. If moreover
`E sup >= 4 tau_+ sigma_+`, then `(E sup)/2 >= 2 tau_+ sigma_+` and
```
P_G(max_j Ĥ_j/sigma_j > tau_+) >= P(sup_j Ĥ_j > tau_+ sigma_+) >= 3/4.  (GAUSS)
```

### 4.2 Transfer to the reads

Apply (S-CCK) to the scaled per-read summands
`Y_{rj}/sigma_j^{per-read}` (`j in 𝒬`), where
`Y_{rj}` is the centred per-read difference and the scaling makes each
coordinate variance `1` with standardised third moment `<= 20000`
(imported). Here `sigma_j^{per-read} = sqrt(Var(D_{rj})) = sqrt(n0)
sigma_j` (`sigma_j` the average-scale sd above). The sum
`S_j = n0^{-1/2} sum_r Y_{rj}/sigma_j^{per-read}` satisfies
`S_j = (Z_j - Z_{J*})/sigma_j`, and the Gaussian `G` of (S-CCK) is
`Ĥ_j/sigma_j`. At `x = tau_+`,
```
P_Z(max_j (Z_j-Z_{J*})/sigma_j > tau_+)
  >= P_G(max_j Ĥ_j/sigma_j > tau_+) - err >= 3/4 - err,   (TRANS)
```
with `err <= C_CCK[(L^{-1/8} + L^{-1/4})(ln L)^{3/4} + e^{-6}/2]`
(Section 1, Theorem 2.2 with `gamma = e^{-6}/(2C_CCK)`, `u(gamma)` bounded
by the fourth moment, and `Q <= 2L/ln L`, `n0 >= L ln L`).
On the event in (TRANS), some `j` has `(Z_j-Z_{J*})/sigma_j > tau_+ >=
gap_j/sigma_j`, i.e. `X_j > X_{J*}`. By (FAIL),
`P(success) <= 1 - (3/4 - err)`. With `err <= 1/16` (condition (L6)
below), `P(success) <= 5/16 < 7/8` on each mirror (the mirror argument
is identical with `J*` the class of `c0`). `[]` modulo the two
displayed conditions `log Q >= 45 c2/(c_S^2 c1)` and
`E sup >= 4 tau_+ sigma_+`, which are (L5) and (L4) below.

### 4.3 The conditions on `L` (explicit)

Take `L` satisfying:

- (L1) `L >= 2^64`. Then `s = ceil(log2 L) <= sqrt(L)/3`: indeed
  `log2 L = (ln L)/(ln 2) <= (100/69)*14 L^{1/14}` (using
  `ln L <= 14 L^{1/14}` and `ln 2 > 69/100`), `1400/69 <= 21`,
  `L^{1/14} <= sqrt(L)/2^{27}` (since `L^{3/7} >= 2^{192/7} >= 2^{27}`),
  and `21*4 = 84 <= 2^{27}` (verifier [G]); plus `1 <= sqrt(L)/12`.
  Hence `M >= (L-2)/s >= sqrt(L) + 13` (for `L >= 49`), so
  `Q >= M-13 >= sqrt(L)` and `log Q >= (ln L)/2`. Also `ln L >= 3`.
- (L2) `b_min >= 45` and (L3) `b_max >= 60`: both follow from
  `b_max >= s/2 >= 92` (i.e. `log2 L >= 184`), implied by (L4) when
  `c_S^2 <= 4096/(3*92*c1^2) ~ 2.12*10^11` (certainly true for the Sudakov
  constant, but `c_S` is carried symbolically); in any case they are
  conditions in the definition of `L0`.
- (L4) `b_max >= 4096 C_s/(3 c_S^2 c1^2)` (with `c1` from Lemma VL;
  `c2 = 4` is folded into `4096/3 = 64*4*16/3`). Suffices
  `log2 L >= 8192 C_s/(3 c_S^2 c1^2)` since `b_max >= (log2 L)/2`.
  This gives `E sup >= 4 tau_+ sigma_+`: by (SUD),
  `(E sup)^2 >= c_S^2 c1 L log Q/(4 b_max n0)`, while
  `(4 tau_+ sigma_+)^2 <= 16 c2/(c1 b_max^2)`; the former dominates iff
  `b_max >= 64 c2 n0/(c_S^2 c1^2 L log Q)`, and
  `n0/(L log Q) <= (4/3) C_s (3+ln L)/log Q <= 16 C_s/3` using
  `log Q >= (ln L)/2` and `ln L >= 3`.
- (L5) `ln L >= 360/(c_S^2 c1)`: then `log Q >= (ln L)/2 >=
  180/(c_S^2 c1) = 45 c2/(c_S^2 c1)` (the concentration condition of
  Section 4.1; `360 = 2*45*4`).
- (L6) the CCK error condition: `ln L >= ln(4 C_s) + 6`,
  `L^{1/8} >= 2600 C_CCK (ln L)^{3/4}` and
  `L^{1/4} >= 16500 C_CCK (ln L)^{3/4}`; for `C_CCK >= 1`, in particular
  `L >= (5000 C_CCK)^8` suffices. Then `err <= 1/16`. Indeed,
  `Q <= 2L/ln L` (as `s >= log2 L >= ln L`), `n0 >= L ln L`,
  `log(Q n0/gamma) <= 4 ln L` for `gamma = e^{-6}/(2C_CCK)`,
  `M_3^{3/4} v M_4^{1/2} < 12` (as `M_3^{3/4} = 20000^{1/4} < 12` and
  `M_4^{1/2} = 531441^{1/8} < 6`) and
  `u(gamma) <= 27 gamma^{-1/4} Q^{1/4}`, so the two non-constant terms
  of (S-CCK) are at most `C_CCK L^{-1/8}(ln L)^{3/4}` and
  `C_CCK L^{-1/4}(ln L)^{3/4}` (using `T^{3/4}/L^{1/8} <= 2` at
  `T = ln L`; verifier [G]), and the third is `C_CCK gamma = e^{-6}/2`.

Let `L0(C_s)` be the least integer satisfying (L1)–(L6) (each holds
eventually: `b_max >= (log2 L)/2 -> infinity`, `ln L -> infinity`).
At the labelled instances `c_S = 1` for (L4) and `c_S = 1/4` for (L5)
(verifier [F] only), (L4) reads `b_max >=~ 2*10^13 C_s` and (L5) reads
`ln L >=~ 6.9*10^8`; at `c_S = 1/4`, (L4) would read
`~3.12*10^14 C_s` (an exact factor `16`). These are finite-instance
values, not assertions about `c_S`.

### 4.4 `(P-complete)` refutation

At `(B,u) = (L,3)` with `C_s := max(1, 15000 c_q)` for any hypothetical
in-class gate constant `c_q`, (I-NUP) gives `n0 >= N_q` (imported
audited slice logic, growing note Section 3.5). Success `<= 5/16 < 7/8`
at that slice refutes `(P-complete)` for every `GROW(M,C_W)` member
with the `Theta(log L)` partition, for every `C_W >= 1` (stage 1 is
free in the proof; stage 2 is arbitrary inside the argmax class).
This refutes route (c) at class size `Theta(log L)` statistically; the
computation kinds (i)–(iv) obstruction (imported audited) is therefore
moot for this class size, though it remains the obstruction for any
hypothetical exact-argmax method at bounded class size.

## 5. Corollary: every growing class size

The proof in Sections 2–4 uses the partition only through:
`b_min >= b_max - 1`, `b_min >= 45`, `b_max >= 60`,
`b_max < L - 6018` (Lemma P; holds under `b_max <= sqrt(L)/2` for
`L >= 2^64`), `Q >= sqrt(L)` (hence `log Q >= (ln L)/2`), and
`b_max >= 4096 C_s/(3 c_S^2 c1^2)`.
Hence it applies verbatim to any equal-partition sequence with
`b_max(L) -> infinity` and `b_max(L) <= sqrt(L)/2` eventually
(`Q >= (L-2)/b_max - 13 >= sqrt(L)` for large `L`). If instead
`b_max > sqrt(L)/2` infinitely often, then along those `L`,
`b_max >= 715827883 C_s (3+ln L)` eventually (since
`sqrt(L)/2` dominates `ln L`), and audited Theorem G (I-G) already
refutes `GROW`. Therefore: **for every `C_s, C_W` and every
equal-partition sequence with `b_max -> infinity`, `GROW` fails on each
mirror for all sufficiently large `L`** (success `<= 5/16` in the
Theorem T range, `<= 19/32` in the Theorem G range; in both cases
`< 7/8`). The remaining `GROW` case is `b_max` not tending to infinity,
in particular the open bounded case `b_max = O(1)`.

## 6. What is not proved (exact scope)

No statement is made here about:

- `GROW` at bounded class size `b_max = O(1)`: there the gap is
  `Theta(1)`, `log Q ~ ln L`, and the per-class sd of the average is
  `Theta(1/sqrt(b_max C_s ln L))`; heuristically the gap/sd ratio grows
  like `sqrt(ln L)` while the maximum of the `Q` centred fluctuations has
  expectation `Theta(1)`, so the outcome is a constant-order question
  depending on `b_max`, `C_s` and the (here uncomputed) exact variance
  constants (this paragraph is a heuristic, not a claim); neither success
  nor failure is proved. Computation of the `Theta(L)` class sums at `b = O(1)` by
  kinds (i)–(iv) is still superlinear (imported), and no new kind is
  exhibited or ruled out.
- Selectors that are arbitrary functions of the exact class-sum vector
  (not exact argmax + in-class refinement), and approximate/sketched
  argmax statistics: outside `GROW` as defined. *Conjecture (not
  proved here):* the same maximum obstruction applies to the optimal
  linear (matched-filter) rule on the class-sum vector, since its
  per-candidate noise sd is `Theta(sigma_-)`, its candidate count is
  `M`, and its signal is `Theta(1/b_max)`; no proof is given.
- `B > L` (soundness/completeness of any anchored-profile branch
  remains open as in the audited notes), `R0`, `N_rem`, `(P-sound)`.
- Any general word-RAM or cell-probe lower bound, and any milestone
  completion. In particular goal (2) of this packet (a delimited
  `omega(nL)` time lower bound for all algorithms within `C N*` reads
  on an explicit `R1` family) is **not** achieved: Theorem T is a
  statistical obstruction for the broad but delimited class `GROW`
  with exact sums free, not a time lower bound.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_r1_argmax.py` (standard library
and `fractions.Fraction` only; exact integer/Fraction arithmetic; no
floating point in any decision; no randomness).

It checks:

- [A] channel constants `d0 = 14/15`, `d0^3 = 2744/3375`,
  `y0 d0^2 = 49/3375`, `d0^3 >= 4/5`, gap
  `3038/(3375(b_max-1)) < 1/b_max` at `b_max = 60`, and
  `(2744+49*6)*2/3375 = 6076/3375 > 1` (the `b_max/2` route alone),
  Bernoulli variances `59/3600 < 19/400`, `(59/3600)^3`;
- [B] certified bracket `69/100 < ln 2 < 7/10` (atanh series with
  rational tail bound) and `44 < 32*(7/5) <= 45`;
- [C] `c1 = (19/10)(59/3600)^3 = 3902201/466560000000 > 1/524288`;
- [D] Lemma VU coefficient bounds (`15/2`, `38/5`, `2147/100 <= 22`)
  and the total at `b_min = 45`: `224350841/72000000 <= 4`;
- [E] finite instances at `L = 10000`: six distinct directed distances,
  exhaustive interval pair sums `<= 4 <= 6` at `b = 14`, mirror gaps in
  `R1`, `C`-set stabiliser checks, `N_pair(9) = 1`;
- [F] labelled-instance algebra at `C_s = 1`: `c_S = 1` for
  `4096/(3c1^2) in (10^13, 3*10^13)` and the `8192/(3c1^2)` range;
  `c_S = 1/4` for `16*4096/(3c1^2) in (3*10^14, 3.3*10^14)` and
  `5760/c1 in (6*10^8, 7*10^8)`; `14^3*4 = 10976`,
  `604^3 >= 219520000`, `16*604 = 9664` (the superseded (L6) constant),
  `11/16` and `5/16 < 7/8`;
- [G] partition-size instances at `L = 10^8, 10^12` (`Q >= sqrt(L)`),
  `1400/69 <= 21`, `2^27 >= 84`.

Recorded output 2026-12-13 (45 checks after the audit repairs R-T1-R-T6,
all passing):

```
OK: all x10-r1-argmax checks passed (45 checks)
```

## 8. Ledger

- **Question.** #506 milestone 2, exactly `eps = 1/20`, scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
  gap-map leaf O3: the open many-classes case at class size
  `Theta(log L)` from the audited growing-class note — either an
  `O(nL)` worst-case computation of what the selector needs there
  (new kind beyond (i)–(iv)) with `(P-sound)` check, or failure for a
  clearly stated broad class; failing that, a delimited word-RAM /
  cell-probe `omega(nL)` lower bound.
- **Result.** Failure for `GROW` at every growing class size:
  Theorem T (class size `ceil(log2 L)`: success `<= 5/16 < 7/8` on each
  mirror for `L >= L0(C_s)` explicit in `C_s, c_S, C_CCK`) and the
  Corollary of Section 5 (all `b_max -> infinity`, via Theorem T +
  audited Theorem G). New proved ingredients: Lemma P (`pairsum <= 6`
  for the mirrors, `<=12` exceptional classes), gap `< 1/b_max`,
  Lemma VL (variance lower bound with improved constant
  `c1 = (19/10)(59/3600)^3`), Lemma VU (variance upper bound
  `c2 = 4` for `b_min >= 45`, all degrees). Assembly: Sudakov +
  Borell–TIS + CCK (standard, constants carried symbolically).
  No new computation kind is needed or exhibited: with exact sums free
  the argmax already fails, so kinds (i)–(iv), word packing, and
  two-pass exact schemes inside `GROW` cannot rescue growing classes.
  Goal (2) (general delimited time lower bound) is **not** achieved and
  not claimed. Remaining open: `b_max = O(1)` `GROW`, non-argmax /
  sketch selectors, `B > L`, `R0`, `N_rem`; O3 remains open outside
  `GROW` with growing classes. Milestone 2 not achieved.
- **Epistemic class.** Research note: Lemmas P, VL, VU and the assembly
  are proved here from imported audited lemmas at their audited scopes
  plus the three named standard theorems (S-SUD), (S-BT), (S-CCK)
  stated with constants `c_S`, `1`, `C_CCK` in Section 1 (the first and
  third carried symbolically; thresholds explicit in them); finite
  verifier evidence (42 exact checks) for listed constants/instances
  only; **not yet independently audited**; no kernel check; no
  milestone completion.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`;
  obstruction at the slice `B = L`, `u = 3`; primitive singleton-fibre
  truths; `n` iid uniform-start oriented reads; `N*`, Definition P/V
  and the word-RAM model as imported/stated; anchor `x = 9` gratis
  (strengthening).
- **Evidence.** Sections 2–5; verifier output in Section 7;
  `scripts/check-research-docs.py` passes on this branch (recorded at
  commit time).
- **Failed approaches.** The positive route (new `O(nL)` computation
  kind for `Theta(log L)` class sums) is not pursued to a claim: even
  with exact sums free, the argmax fails (Theorem T), so no computation
  kind inside `GROW` can succeed at growing class size. Pairwise
  comparisons (even exact, Theorem G range) do not capture the maximum
  over `Theta(L/log L)` correlated competitors; the previous vacuous
  pairwise bound at `b = Theta(log L)` is superseded by the
  Sudakov/CCK maximum argument. Imported failed routes not repeated:
  `SVOTE`, `SPARSE-EXACT`, `BLOCK_M` (fixed `M`), `A0`, scoped
  `SS-FFT`, `ADAPT-UC`, kinds (i)–(iv) costs.
- **Recommended next packet.** Either (a) bounded class size
  `b_max = O(1)` for `GROW`: exact statistical analysis (sharp variance
  constants for normalised differences) plus a computation kind beyond
  (i)–(iv) or a delimited lower bound for that case, or (b) non-argmax
  selectors on the class-sum vector (prove or refute the matched-filter
  conjecture of Section 6), or (c) `B > L` soundness for the
  anchored-profile branch (shared with O7).
- **Branch and commit.** `research/506-s50-r1argmax-20261213`, based on
  `origin/optimal-noisy` at `b8e7badd`; commits signed (Otto Jung, GPG
  `-S`, co-authored-by the managed agent identity); pushed to origin
  (verified with `git ls-remote`); no merge into `main`; no GitHub post.

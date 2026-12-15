# A non-located bounded-lag pair estimator on a sparse class containing `S_U^(L)` in `U \ E_16` (proof on a named class; the `R > 1/4` part in general stays open) (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **research note; partial and unaudited. It proves option (1) of
the packet at the named-class scope: a fixed, length-blind, worst-case
`O(nL)` branch `PAIR300` that does not locate any read, is
`(P-complete)` on the explicitly defined sparse class `H_300`
(Definition 3.1; `A` except for singleton `C, G, T`, with the directed
gaps `T -> C` and `C -> G` at most `300`; `L >= 2000`) at gate
`N_q = 1000 L (u+2) <= 10^11 N*`, and is slice `(P-sound)` at
`B = L` with the same constant. The class contains `S_U^(L) in
U \ E_16` (imported audited). It proves no decoder for the
`R > 1/4` part of `U \ E_16` in general (gaps larger than `300`, more
markers, non-`A` background, `U \ SING`, `B > L`, and the selector
composition in full stay open), and no general lower bound; O4 stays
**OPEN**. Not Lean-checked.** Session 50, 2026-12-15, branch
`research/506-s50-o4nonloc-20261215`, based on `origin/optimal-noisy`
with `origin/research/506-s50-o4decoderaudit-20261215` merged in (the
located-vote obstruction and its audit with repairs R1-R3).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506; milestone 2: exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed;
`n` iid uniform-start oriented reads of common length `L`; the
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM
`O(nL)` for `n >= 1`, including preprocessing and output). This
packet works in the slice `B = L` (`h = L`), `L >= 2000`, exactly
`eps = 1/20`. No other noise rate is considered. No merged note is
edited except the gap-map progress entry of Section 8.

Companion exact verifier:
[verify_506_x10_o4_nonloc.py](verify_506_x10_o4_nonloc.py)
(standard library and `fractions.Fraction` only; exact
integer/`Fraction` arithmetic; no randomness; no floating point in
any decision). No log comparison occurs in this note except through
the imported rational bound `ln 2 <= 7/10` (I-LN2).

Labels: **proved here** (argument from the literal read law and the
labelled audited imports), **imported audited** (proved in a named
merged note with an independent audit PASS at that scope), **verified
finite** (exact bounded computation; evidence only for the displayed
instances), **open**, **conjecture** (labelled; none is used).

## 0. Result

The located-vote note proves that every located-vote decoder (any
function of oracle-located reads with respect to the length-16 anchor
windows) fails `(P-complete)` on `S_U^(L) (T, C, G at 0, 100, 300;
A elsewhere; L >= 2000)`, which by its repair R1 lies in
`U cap (H^(16))^c cap E_16^c`, at every gate `N_q <= K L (u+2)`
([x10-o4-decoder-506.md](x10-o4-decoder-506.md), audited PASS with
repairs R1-R3 in
[x10-o4-decoder-review-506.md](x10-o4-decoder-review-506.md)). This
note takes the packet's non-located route on a named class containing
that family, using only bounded-lag ordered-pair statistics (lags
`1..300`, computed by direct scans; no read is ever located, aligned,
or voted with).

* **Theorem C (completeness; Section 5).** The branch `PAIR300`
  (Definition 3.2) is worst-case `O(nL)`, length-blind (uses only
  `n, L` and the reads), and `(P-complete)` on `H_300` at
  `N_q = 1000 L (u+2) <= 10^11 N*(B,L,2^-u)` for every `B >= L`,
  `L >= 2000`, `u >= 3`: it returns a verified rotation of the truth
  with probability at least `1 - 2^-u`.
* **Theorem Snd (slice soundness; Section 6).** At the slice
  `B = L`, for every truth `S in C_506(L)` (any primitive length-`L`
  word) and every `n >= 10^11 N*(L,L,2^-u)`, `PAIR300` outputs a
  verified word that is not a rotation of `S` with probability at
  most `2^-u`. In fact, on the explicit good event (all `604` test
  statistics within tolerance of their true means), every output of
  `PAIR300` is correct for *every* length-`L` truth; the branch
  simply abstains off `H_300`.
* **Composition (Section 6).** `PAIR300` is therefore a
  promise-certified branch *at the slice* in the sense of Definition
  P restricted to `B = L`: `(P-complete)` on its home class
  `H_300` and slice `(P-sound)` with `C_0 = 10^11`. The full
  Definition P clause for `B > L` (`h > L` truths) is **not** proved
  for this branch (Section 6.2): composing it into the selector
  needs an `h > L` guard in front of it, which is not supplied here.
* **Where the route stops (Section 7).** The lag bound `300` is a
  fixed design constant: the estimator scans `300` lags, i.e.
  `600 nL` elementary inspections, and the union bound is over
  `604` tests. Both are uniform in `L` only because the lag bound
  is. A lag bound growing with `L` would cost `Theta(D nL)` direct
  scans (or a convolution front end, outside the `O(nL)` budget as
  costed in the gap map) and a growing union bound. Extending the
  class to arbitrary gaps, more markers, or a non-`A` background is
  open. O4 stays **OPEN**.

Relation to the audited record: `ANCHOR` abstains on `S_U` (chain
check; [x10-anchor-su-506.md](x10-anchor-su-506.md) Corollary 2.2,
audited), located voting fails on `S_U^(L)` for every `L >= 2000`
(Theorem OBS of the located-vote note, audited), and Theorem S of
the shift-mass packet covers only the `R <= 1/4` subclass `H_SM`
([x10-shiftmass-506.md](x10-shiftmass-506.md) with
[x10-shiftmass-repair-506.md](x10-shiftmass-repair-506.md) and
re-audit PASS with repairs). `H_300` is disjoint in method from all
three: it never locates a read. It contains `S_U^(L)`, whose shift
mass is `R = 241.503...` at `L = 2000` (imported (I-AO)), so this
packet covers a named family inside the `R > 1/4` part of
`U \ E_16` by a non-located estimator, without proving anything
about the rest of that part.

## 1. Setting and imports

Throughout `eps = 1/20`, `K(a,a) = 19/20` and `K(a,b) = 1/60` for
`a != b`, `L >= 2`, `u >= 3` an integer, and `C_506`, `H_10`,
`N*`, Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md)
Sections 1, 1.2, 3.2 (imported audited). At `B = L` every truth has
`h = L`, so `C_506(L) = H_10(L)` is the set of primitive length-`L`
words (I-SPEC), and a read has law
`q_S(y) = (1/L) sum_{x in Z_L} prod_i K(S_{x+i}, y_i)` (uniform
start `x`, independent substitutions given `x`).

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P, Definition V, `C_506`, `H_10`, `N*`, monotonicity of `N*` in `B` | composition3 Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-YARD) | `10^-8 L(t+ln L) <= N*(L,L,delta)`, `t = log2(1/delta)` | composition3 `X5(3)` | imported audited |
| (I-SPEC) | at `h = L`, `C_506(L) = H_10(L)` = primitive words | composition3 Section 1.1 | imported audited |
| (I-PU) | `S_U^(L) in U cap SING cap E_16^c` for every `L >= 2000` (primitive; distinct roots) | [x10-pu-remainder-506.md](x10-pu-remainder-506.md) + audit PASS with repairs R-A1--R-A7 | imported audited |
| (I-AO) | `R(S_U) = 241.503...` at `L = 2000`; `A^16` occurs `L-48` times in `S_U^(L)`, so `S_U^(L) notin H^(16)` | [x10-anchor-off-506.md](x10-anchor-off-506.md) Section 4 + audits; located-vote note Lemma 2.2 | imported audited |
| (I-BERN) | one-sided Bernstein: for iid `X_t` with mean `mu`, variance `sigma^2` and `X_t - mu <= b`, `P[sum_t (X_t-mu) >= n delta] <= exp(-n delta^2/(2(sigma^2 + b delta/3)))` for `delta > 0` | standard Bernstein inequality, in the form used in [x10-shiftmass-506.md](x10-shiftmass-506.md) Section 1 (I-BERN) + audit | imported audited (form) |
| (I-LN2) | `2/3 < ln 2 < 7/10` (rational bounds) | [x10-shiftmass-506.md](x10-shiftmass-506.md) verifier [A], re-audited PASS | imported audited |

No unaudited statement is used as a premise. The pair-mean law of
Section 2 is re-derived here from the read law (it agrees with the
orient packet's ordered-pair law, which is context, not a premise).

**Notation.** For a circular word `S` of length `L`, `m_a(S)` is the
multiplicity of letter `a`, and for `1 <= d < L` and letters `a, c`,
`N_d(a,c;S) = #{p in Z_L : S_p = a, S_{p+d} = c}` is the cyclic
ordered-pair count at lag `d`. For a read `Y` (length `L`, linear
positions `0..L-1`), define the per-read statistics

```
X_a(Y)    = (1/L) #{i : Y_i = a},
Z_d^{a,c}(Y) = (1/(L-d)) #{i in [0, L-d-1] : Y_i = a, Y_{i+d} = c}.
```

Write `alpha = 1/60` and `beta = 14/15`, so that
`K(s,a) = alpha + beta * 1[s = a]` (since `1/60 + 14/15 = 19/20`).

## 2. Exact mean and variance laws (proved here)

**Lemma 2.1 (means; proved here).** *Let `S` be any word of length
`L` (the slice `h = L`), `1 <= d < L`, and letters `a, c`. Then*

```
E[X_a]          = alpha + beta * m_a(S)/L,
E[Z_d^{a,c}]    = (1/L) [ alpha^2 L + alpha*beta*(m_a(S)+m_c(S))
                          + beta^2 * N_d(a,c;S) ].
```

*Proof.* Letter frequencies: each read position is marginally a
uniform truth position passed through `K`, so
`E[X_a] = (1/L) sum_p K(S_p,a) = alpha + beta m_a/L`.

Pairs: condition on the start `x`. Then
`E[Z_d^{a,c} | x] = (1/(L-d)) sum_{i=0}^{L-d-1} K(S_{x+i},a)
K(S_{x+i+d},c)`. Averaging over the uniform start `x in Z_L`: for
each `p in Z_L` there are exactly `L-d` pairs `(x,i)` with
`x+i = p (mod L)` and `i in [0, L-d-1]` (namely `i = 0..L-d-1`,
`x = p-i`), and the factors `1/L` (average over `x`) and `1/(L-d)`
cancel that count, giving
`E[Z_d^{a,c}] = (1/L) sum_p K(S_p,a) K(S_{p+d},c)`. Expanding
`K(s,a) = alpha + beta 1[s=a]` and `K(s,c) = alpha + beta 1[s=c]`
and summing over `p` gives the display: the constant term is
`alpha^2 L`; the coefficient of `1[S_p=a]` summed over `p` is
`alpha beta m_a`; that of `1[S_{p+d}=c]` is `alpha beta m_c`; and
the product term counts `N_d(a,c;S)`. `[]` (Verifier [D] checks
this identity by exact enumeration of starts and channel
probabilities at `L = 2000`.)

**Lemma 2.2 (letter variance; proved here).** *For every length-`L`
truth (slice `h = L`) and every letter `a`, `Var(X_a) <= 1/(4L)`,
and `X_a in [0,1]`.*

*Proof.* Condition on the start `x`. A length-`L` window of a
length-`L` circular truth covers every truth position exactly once,
so the count of `a` in the clean window is `m_a(S)` for every `x`;
hence `E[X_a | x] = (m_a(S)*(19/20) + (L-m_a(S))*(1/60))/L` is
constant in `x`. Given `x` the read letters are independent, each
summand `1[Y_i=a]` is Bernoulli, of variance at most `1/4`; so
`Var(X_a | x) <= (1/L^2) * L * (1/4) = 1/(4L)`, and the law of
total variance (the conditional-mean term vanishes) gives the
bound. `[]`

**Lemma 2.3 (pair variance; proved here).** *For every length-`L`
truth (slice `h = L`), every `1 <= d <= 300`, every `L >= 2000`,
and every ordered pair `(a,c)`, `Var(Z_d^{a,c}) <= 17/L`, and
`Z_d^{a,c} in [0,1]`.*

*Proof.* Write `Z = Z_d^{a,c} = (1/(L-d)) sum_{i=0}^{L-d-1} xi_i`
with `xi_i = 1[Y_i=a, Y_{i+d}=c]`. Condition on the start `x`; then
the read letters are independent.

*Conditional variance.* The indicator `xi_i` depends only on read
positions `{i, i+d}`. For `j not in {i-d, i, i+d}` the sets
`{j, j+d}` and `{i, i+d}` are disjoint, so `xi_i, xi_j` are
independent given `x` and `Cov(xi_i, xi_j | x) = 0`. Each `i` has
at most two partners `j != i` with nonzero covariance (`j = i-d`
and `j = i+d`, when in range). Bernoulli variances are at most
`1/4`, so each covariance is at most `1/4` in absolute value.
Hence

```
Var(Z | x) <= (1/(L-d)^2) * [ (L-d)/4 + 2(L-d)/4 ] = 3/(4(L-d)) <= 1/L,
```

the last step because `3/(4(L-d)) <= 1/L` iff `4d <= L`, and
`4d <= 1200 <= L`.

*Start variance of the conditional mean.* Put
`v_p = K(S_p,a) K(S_{p+d},c) in [0,1]` (indices mod `L`). Then
`E[Z | x] = (1/(L-d)) sum_{i=0}^{L-d-1} v_{x+i}` is the average of
`v` over the cyclic arc of length `L-d` starting at `x`. Writing
the arc sum as `(sum_p v_p) - (sum over the complementary arc of
length d)`, the conditional mean lies in an interval of length
`d/(L-d) <= 300/(L-300)` (the total is constant in `x`; the
complementary sum lies in `[0,d]`). A random variable taking
values in `[m,M]` has variance at most `((M-m)/2)^2` (its mean
minimises deviations, and `|W - (M+m)/2| <= (M-m)/2` pointwise).
So `Var_x(E[Z|x]) <= (1/4) (300/(L-300))^2 <= 16/L` for
`L >= 2000`: the desired inequality cross-multiplies to
`22500 L <= 16 (L-300)^2`; since `L - 300 >= 1700`,
`(L-300)^2 >= 1700 (L-300)`, and
`16 * 1700 * (L-300) >= 22500 L` iff `4700 L >= 8160000`, true for
`L >= 2000` (`4700 * 2000 = 9400000`). Total variance adds:
`Var(Z) <= 1/L + 16/L = 17/L`. `[]` (Verifier [B] checks the
cross-multiplied inequalities; verifier [E] computes `Var(Z)`
exactly on small analogues and verifies both component bounds.)

**Corollary 2.4 (concentration at the gate; proved here modulo
(I-BERN), (I-LN2)).** *Let `n >= 1000 L (u+2)`, `u >= 3`. For the
four letter statistics (tolerance `tau_L = 7/(15L)`) and the `600`
pair statistics `Z_d^{a,c}` with `1 <= d <= 300` and
`(a,c) in {(T,C), (C,G)}` (tolerance `tau_P = 98/(225L)`), each
two-sided deviation probability satisfies*

```
P[ |mean - E[statistic]| >= tau ] <= 2^{-(u+10)}.
```

*Proof.* Bernstein (I-BERN) applied to the `n` iid per-read values
and to their negatives (each centred value bounded by `1` in
absolute value) gives, for a statistic with per-read variance
`sigma^2 <= s/L` and tolerance `t = c/L`,

```
P[|dev| >= t] <= 2 exp( - (n/L) * c^2 / (2(s + c/3)) ).
```

Letters: `s = 1/4`, `c = 7/15`, coefficient
`(49/225)/(2(1/4 + 7/45)) = 98/365`. At `n >= 1000 L (u+2)` the
exponent is at least `(98000/365)(u+2)`, which exceeds
`(7/10)(u+11) >= (u+11) ln 2` (value at `u = 3`:
`98000*5/365 = 98000/73 > 49/5`; slope `98000/365 > 7/10`).

Pairs: `s = 17`, `c = 98/225`, coefficient
`(98/225)^2 / (2(17 + (98/225)/3)) = 4802/867975`. At
`n >= 1000 L (u+2)` the exponent is at least
`(4802000/867975)(u+2) = (192080/34719)(u+2)`, which exceeds
`(7/10)(u+11)` (value at `u = 3`: `960400/34719 > 49/5`
(`9604000 > 3402462` after cross-multiplication); slope
`192080/34719 > 7/10`). In both cases `2 exp(-E) <= 2^{-(u+10)}`
from `E >= (u+11) ln 2`. `[]` (Verifier [C] recomputes both
coefficients and the two affine comparisons exactly.)

## 3. The named class and the estimator

**Definition 3.1 (the class `H_300`).** For `L >= 2000`, let
`H_300(L)` be the set of primitive length-`L` words `S` (i.e.
`S in C_506(L)`, (I-SPEC)) with letter multiplicities

```
m_A = L-3,   m_C = m_G = m_T = 1,
```

and with directed cyclic gaps

```
g(T->C) := (pos(C) - pos(T) mod L)  in [1, 300],
g(C->G) := (pos(G) - pos(C) mod L)  in [1, 300]
```

(positions of the unique letters). Let `H_300` be the union over
`L >= 2000`. A word in `H_300(L)` is determined up to rotation by
the two gaps (the third gap is `L - g(T->C) - g(C->G) >= 1400`).

`S_U^(L)` (`T` at `0`, `C` at `100`, `G` at `300`, `A` elsewhere)
lies in `H_300(L)` (gaps `100, 200`; verifier [F] checks the
literal counts and gaps), and by (I-PU) lies in `U cap SING cap
E_16^c`; by (I-AO) it is outside `H^(16)` (second-stage region
`U cap (H^(16))^c cap E_16^c`, repair R1 of the located-vote
audit) with `R = 241.503...` at `L = 2000`. So `H_300` meets the
`R > 1/4` part of `U \ E_16` at `S_U^(L)`; no claim is made that
`H_300 subset U \ E_16` or that `H_300` covers that part.

Target means (Lemma 2.1 with the target multiplicities): for a
letter `a` with target multiplicity `m_a^*` (`L-3` for `A`, `1`
otherwise),

```
mu_a^* = 1/60 + (14/15) * m_a^*/L.
```

For the pairs `(T,C)` and `(C,G)` (target multiplicities `1,1`),

```
mu_0^* = 1/3600 + (7/225)/L        (N_d = 0),
mu_1^* = mu_0^* + (196/225)/L      (N_d = 1),
```

since `alpha^2 = 1/3600`, `alpha*beta*(1+1) = 7/225` (as a
coefficient of `1/L`), and `beta^2 = 196/225`. The separation
between successive multiplicities (letters) is `14/(15L)`; between
`N_d = 0` and `N_d = 1` (pairs) it is `196/(225L)`. The
tolerances are exactly half the separations:
`tau_L = 7/(15L)`, `tau_P = 98/(225L)`.

**Definition 3.2 (`PAIR300`, a branch; no read is located).** On
input `(n, L, Y_1..Y_n)`:

0. If `L < 2000` or `n = 0`, abstain (at `n = 0` in `O(1)`).
1. **Letter counts.** Compute the total count of each letter over
   all reads; `freq_a = total_a/(nL)`.
2. **Bounded-lag pair counts.** For each `d = 1..300` and each
   ordered pair `(a,c) in {(T,C), (C,G)}`, compute
   `P_d^{a,c} = sum_reads #{i in [0, L-d-1] : Y_i = a,
   Y_{i+d} = c}` by a direct scan, and
   `freq_d^{a,c} = P_d^{a,c} / (n(L-d))` (the mean of the
   per-read statistics `Z_d^{a,c}`).
3. **Letter test.** Pass iff `|freq_a - mu_a^*| <= tau_L` for all
   four letters (exact rational comparison).
4. **Gap classification.** For each `d` and pair, classify lag
   `d` as *present* iff `freq_d^{a,c} > mu_0^* + tau_P` (the
   midpoint of `mu_0^*` and `mu_1^*`), else *absent*.
5. **Output.** If exactly one lag `d1` is present for `(T,C)`,
   exactly one lag `d2` is present for `(C,G)`, and the letter
   test passes, output the word `g` with `T` at `0`, `C` at `d1`,
   `G` at `d1+d2`, `A` elsewhere (length `L`), with certificate
   `g`. Otherwise abstain.

The branch-local verifier for the certificate recomputes steps
1-4 and accepts iff the letter test passes, the present sets are
singletons `{d1}, {d2}`, and `g` is the word of step 5 for those
lags. All comparisons are exact rational (integer
cross-multiplication); the estimator uses only `n, L` and the
reads, so it is blind to `h` and `B`. Work: at most `4 nL` letter
comparisons in step 1 (four letters per position); at most
`1200 nL` comparisons in step 2 (`300` lags `x` `2` pairs, each scan
at most `nL` positions with two letter comparisons per position);
`604` rational comparisons in steps 3-4 (each on integers of
`O(log(nL))` bits, one word-RAM operation; for `L >= 2000` these are
at most `nL` in count since `nL >= 2000 > 604`); output `L <= nL`
letters. Total worst-case work at most `1210 nL` elementary
inspections/comparisons for `n >= 1`: worst-case
`O(nL)`. No read is located, aligned, or mutated; steps 2 and 4
are position-free lag statistics.

## 4. The gate versus `N*`

**Lemma 4.1 (gate comparison; proved here modulo (I-YARD),
(I-LN2)).** *For `L >= 2000`, `u >= 3`, and `delta = 2^-u`,*

```
N_q := 1000 L (u+2) <= 10^11 * N*(L,L,delta) <= 10^11 * N*(B,L,delta)
                        for every B >= L.
```

*Proof.* By (I-YARD), `N*(L,L,delta) >= 10^-8 L (u + ln L)`, and
`N*` is nondecreasing in `B` (I-PV). Also `ln L > 2` for
`L >= 2000`: `2000 > 1024 = 2^10`, so
`ln L > 10 ln 2 > 20/3 > 2` by (I-LN2). Hence
`10^11 N*(B,L,delta) >= 10^11 * 10^-8 L (u + ln L)
= 1000 L (u + ln L) >= 1000 L (u+2) = N_q`. `[]` (Verifier [C]
checks the integer facts `2^10 < 2000` and `10*(2/3) > 2`.)

## 5. Theorem C: `(P-complete)` on `H_300`

**Theorem C (proved here modulo the Section 1 imports).** *At the
slice `B = L`, for `L >= 2000`, `u >= 3`, every `S in H_300(L)`
and every `n >= N_q = 1000 L (u+2)`, `PAIR300` returns a verified
rotation of `S` with probability at least `1 - 2^-u`, in
worst-case `O(nL)` work, with `N_q <= 10^11 N*(B,L,2^-u)` for
every `B >= L`. In particular this holds for `S = S_U^(L)`.*

*Proof.* Fix `S in H_300(L)` with gaps `alpha = g(T->C)`,
`beta_gap = g(C->G)` (rename the second gap `gamma` to avoid
clash with the channel constant `beta = 14/15`). By Lemma 2.1
with the target multiplicities, the true letter means are
`mu_a^*` and the true pair means are `mu_1^*` at lags
`d = alpha` (pair `(T,C)`) and `d = gamma` (pair `(C,G)`), and
`mu_0^*` at every other `d in [1,300]` (the letters `T, C, G` are
unique, so `N_d in {0,1}` and equals `1` exactly at the directed
gap). Let `E` be the good event that all `604` statistics
deviate from their true means by `< tau` (letters: `< tau_L`;
pairs: `< tau_P`). By Corollary 2.4 and a union bound,

```
P[E^c] <= 604 * 2^{-(u+10)} = (604/1024) 2^-u < 2^-u.
```

On `E`: every letter frequency is within `tau_L` of `mu_a^*`
(letter test passes, with `<=`); for each pair, the present lags
are exactly those with true mean `mu_1^*` (a lag with mean
`mu_0^*` has frequency `< mu_0^* + tau_P`, the midpoint; a lag
with mean `mu_1^*` has frequency `> mu_1^* - tau_P =
mu_0^* + tau_P`), i.e. uniquely `alpha` and `gamma`. Step 5
outputs the word with gaps `(alpha, gamma)`, which is `S` up to
rotation, and the branch-local verifier accepts (it recomputes
the same steps). Work and the `N*` comparison are Definition 3.2
and Lemma 4.1. `[]`

## 6. Slice soundness and composition

### 6.1 Theorem Snd (slice `(P-sound)`)

**Theorem Snd (proved here modulo the Section 1 imports).** *At
the slice `B = L`: for every `L >= 2000`, every truth
`S in C_506(L)` (any primitive length-`L` word), every `u >= 3`
and every `n >= 10^11 N*(L,L,2^-u)`, the probability that
`PAIR300` outputs a verified word that is not a rotation of `S`
is at most `2^-u`. (For `L < 2000` the branch abstains by step 0.)*

*Proof.* By Lemma 4.1, `n >= 10^11 N*(L,L,2^-u)` implies
`n >= N_q`, so Corollary 2.4 applies at this `n` (larger `n` only
increases every Bernstein exponent). Let `E` be the good event
of Section 5 (all `604` deviations `< tau` from the *true* means
of `S`, whatever `S` is). We show that on `E`, every output of
`PAIR300` is a rotation of `S`; hence a false verified output is
contained in `E^c`, of probability `< 2^-u` by Corollary 2.4.

On `E`, suppose `PAIR300` outputs `g` with classified gaps
`(d1, d2)`. Letter step: the empirical frequencies are within
`tau_L` of both the true means `mu_a(S)` and the targets
`mu_a^*`, so `|mu_a(S) - mu_a^*| < 2 tau_L = 14/(15L)`. But
`mu_a(S) - mu_a^* = (14/15)(m_a(S) - m_a^*)/L` is an integer
multiple of `14/(15L)`; absolute value below the spacing forces
`m_a(S) = m_a^*` for all `a`. So `C, G, T` are singletons in `S`
and `A` fills the rest. Pair step: with these multiplicities,
Lemma 2.1 gives true pair means `mu_0^* + (196/225L) N_d` with
`N_d in {0,1}`; on `E` a lag is classified present iff
`N_d = 1`. The unique present lags `d1, d2` are therefore the
directed gaps `g(T->C) = d1` and `g(C->G) = d2` of `S`, and `g`
(step 5) is `S` up to rotation. (In particular, if `S` is outside
`H_300` — some multiplicity differs, or a gap exceeds `300` — then
on `E` the branch abstains: either the letter test fails, or no
lag resp. a wrong number of lags is present.) `[]`

### 6.2 What composition needs, and what is not proved

`PAIR300` with its branch-local verifier is, by Theorems C and
Snd together, a promise-certified branch of Definition P
*restricted to the slice* `B = L`, with home class `H_300`,
`c_q = 10^11` (completeness comparison, Lemma 4.1) and slice
soundness constant `C_0 = 10^11`. Composing it into the full
selector needs in addition:

* **Full `(P-sound)` for `B > L`.** Not proved here. For truths
  of length `h > L` the letter/pair means of Lemma 2.1 change
  (the denominators become `h`, and Lemma 2.2's constant
  conditional mean fails because a length-`L` window no longer
  covers the truth), so the deviation bound does not extend.
  A selector using this branch must place an `h > L` guard in
  front of it (the guard half is the separate E20/O5 obligation;
  no guard is proved here), or restrict the dispatch to the slice
  by other means. This note supplies no guard.
* **Selector discharge.** The branch's home class `H_300` must be
  accounted for in the selector's union bound (one branch call,
  charged `2^-u` at exponent `u >= t+s` as in composition3
  Section 3.2). That bookkeeping is standard and is not reproved
  here; what this packet proves is the branch's own two slice
  halves.

## 7. What remains open on `U \ E_16`, and where this route stops

Not reached here, honestly:

* **Gaps beyond `300`.** The lag bound is essential twice over:
  work `600 nL` (a bound `D` costs `Theta(D nL)` direct scans),
  and the uniform gate (the union bound is over `2D + 4` tests;
  `D = 300` is absorbed by the fixed exponent budget of
  Corollary 2.4). Any `D` growing with `L` breaks worst-case
  `O(nL)` for direct scans and would need a convolution front
  end (costed `O(nL log L)` in the gap map under a labelled
  convolution assumption — outside the `O(nL)` budget even with
  read subsampling, because the union bound over `Theta(L)` lags
  needs `Theta(L log L)` sampled reads at the pair-estimation
  scale) or a new idea. No such estimator is proved here.
* **More than three markers, other marker letters, non-`A`
  background, `U \ SING`, `U cap (H^(16))^c` beyond `H_300`:**
  untouched. `H_300` is one named sparse class (three singleton
  markers on an `A` background, two directed gaps bounded).
* **Longer located anchors:** not analysed here (located voting
  is obstructed at window `16` on `S_U^(L)` by the audited
  located-vote note; windows `k > 16` at the same gated form are
  a different family).
* **`B > L`** (full `(P-sound)`, and `(P-complete)` for
  `h > L` home truths): untouched, Section 6.2.

Hence O4 stays **OPEN** as a leaf: this packet closes the named
class `H_300` (hence the family `S_U^(L)`) by a non-located
estimator with both slice halves, and proves no decoder on
`U \ E_16` in general.

## 8. Gap-map update

*Gap-map update made by this packet:* one progress paragraph
under O4 in [m2-gap-map-506.md](m2-gap-map-506.md), before the
"Closes M2 if proved?" line. The O4 label is unchanged (OPEN).

## 9. Finite verifier

`python3 docs/research/verify_506_x10_o4_nonloc.py`
(standard library and `fractions.Fraction`; exact
integer/`Fraction` arithmetic; no randomness; no floating point
in any decision):

* [A] Channel/constant identities: `alpha + beta = 19/20`;
  `mu_0^*`, `mu_1^*` separation `= 2 tau_P`; letter spacing
  `= 2 tau_L`; test count `604 <= 1024`; the rational facts
  `2^10 < 2000` and `10*(2/3) > 2` behind `ln L > 2`.
* [B] Variance-bound algebra: the cross-multiplied inequalities
  `3L <= 4(L-d)` (from `4d <= L`) and
  `22500 L <= 16 (L-300)^2` (via the proved chain with
  `1700 (L-300)`), at boundary and sample lengths; the
  Popoviciu step is proved in the text.
* [C] Bernstein coefficients `98/365` (letters) and
  `4802/867975` (pairs) recomputed from the variance/tolerance
  constants; the affine comparisons against `(7/10)(u+11)` at
  `K = 1000` (value at `u = 3` and positive slope); the gate
  comparison constants of Lemma 4.1.
* [D] Mean laws (Lemma 2.1) by exact enumeration over starts at
  `S_U^(L)` (`L = 2000`, lags `100, 200, 300`) and at the rival
  gap word (`C -> G` gap `400`): direct
  `(1/L) sum_p K(S_p,a)K(S_{p+d},c)` equals the display for
  letter and pair statistics; the `mu_1^* - mu_0^*` separation
  is witnessed exactly.
* [E] Variance laws on exact small analogues (evidence for the
  displayed instances): `Var(Z_d)` computed exactly over all
  starts with exact overlapping-pair joint probabilities;
  `Var(Z_d) <= 17/L`, the conditional bound `<= 1/L` component,
  and the interval/Popoviciu bound on the start variance are
  all verified on two toy truths.
* [F] Literal `S_U^(L)` geometry at `L = 2000` (counts, gaps
  `100, 200, 1700`, membership in `H_300`), the deterministic
  classification logic on true means over all gap pairs
  `(alpha, gamma) in [1,6]^2` in a scaled analogue (present sets
  recovered exactly; gaps `> D` give no present lag), and
  note-text/gap-map status checks.

## 10. Honesty

**Proved here (from the literal read law and the labelled
audited imports):** Lemmas 2.1, 2.2, 2.3, Corollary 2.4,
Lemma 4.1, Theorems C and Snd. The finite evaluations of
verifier blocks [B] and [C] are exact instances of proved
algebra (boundary value plus monotonicity/slope), combined with
the imported rational bound `ln 2 < 7/10`; they are part of the
proof, not sampling evidence. Membership
`S_U^(L) in U \ E_16` and `R(S_U^(L))` large are imported
audited, not re-proved (beyond the literal counts/gaps).

**Verified finite (exact, bounded; evidence only for the
displayed instances):** blocks [D] (mean identities at
`L = 2000`), [E] (variance toys), [F] (literal geometry and
classification logic on true means in scaled analogues).

**Imported audited:** the statements of the Section 1 table at
their scopes.

**Open:** every item of Section 7, including full
`(P-sound)` for `B > L`. **This note has not been independently
audited and is not Lean-checked. No leaf is upgraded; O4 stays
OPEN; no general lower bound and no milestone completion is
claimed.**

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`,
  `L >= 2000`, gap-map leaf O4: an `O(nL)`, length-blind,
  non-located estimator that is `(P-complete)` at
  `N_q <= C N*` on `S_U^(L)` (and, if possible, on a natural
  class containing it — e.g. `A` except for boundedly many
  sparse markers), with an explicit constant uniform in `L`,
  composed with a `(P-sound)` check.
- **Result.** Option (1) at named-class scope, exact,
  unaudited. The branch `PAIR300` (letter counts plus
  bounded-lag ordered-pair statistics at lags `1..300` for
  `(T,C)` and `(C,G)`; no read located) is `(P-complete)` on
  `H_300 = {m_A = L-3, m_C = m_G = m_T = 1, g(T->C),
  g(C->G) in [1,300]}` at `N_q = 1000 L (u+2) <= 10^11 N*`
  (Theorem C), and slice `(P-sound)` at `B = L` with
  `C_0 = 10^11` (Theorem Snd); worst-case work `<= 1210 nL`.
  `H_300` contains `S_U^(L) in U \ E_16` (`R = 241.503...` at
  `L = 2000`, imported). Not proved: gaps `> 300`, more
  markers, non-`A` background, `U \ SING`, `B > L` in full,
  or the selector composition beyond the slice. O4 stays
  **OPEN**.
- **Epistemic class.** Analytical research note with exact
  finite verification: a positive named-class theorem modulo
  audited imports; not Lean-checked, not independently
  audited, no milestone completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock;
  slice `B = L`; `L >= 2000` for the named class; `u >= 3`;
  Definition P/V; the imports of Section 1 at their scopes.
- **Evidence.** Sections 2-6;
  `verify_506_x10_o4_nonloc.py` (exact checks in blocks
  [A]--[F], including exact mean enumeration at `L = 2000` and
  exact variance toys).
- **Failed approaches.** All-lag FFT pair correlations with
  read subsampling (the union bound over `Theta(L)` lags needs
  `Theta(L log L)` sampled reads for the FFT stage, whose
  `O(m L log L)` cost then exceeds the `O(nL)` budget at any
  uniform `C N*` gate — costed in Section 7, not pursued).
  Raw marker-gap histograms (signal/background
  `3249L/(L+59)^2`, `L`-limited; imported fact, not
  re-derived). Unbounded-lag direct scans (`Theta(L^2)` per
  read). Extending the located-anchor route past `k = 16`
  (not analysed here; the block bound of the located-vote
  note is a `k = 16` statement).
- **Recommended next packet.** An independent audit of this
  note (in particular Lemma 2.3's variance components, the
  `604`-test union budget, and the slice-only scope of
  Theorem Snd); then either a lag bound growing slowly with
  `L` inside `O(nL)` (batching or sketching pair lags), or
  the same bounded-lag estimator with more marker letters /
  a non-`A` background, or an exact obstruction for
  bounded-lag pair estimators past a fixed lag bound.
- **Branch and commit.** `research/506-s50-o4nonloc-20261215`,
  based on `origin/optimal-noisy` with
  `origin/research/506-s50-o4decoderaudit-20261215` merged in;
  signed commits per `AGENTS.md`, pushed to `origin` by the
  ssh URL.

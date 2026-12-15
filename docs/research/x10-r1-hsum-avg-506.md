# Averaging over the read law does not remove `BLOCK-SUM` for the named local, spectrum, Fourier and residue screens at `h = L = B` (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note; not yet independently audited.** Packet
`hsumavg` (issue #506, milestone 2), branch
`research/506-s50-hsumavg-20261215`, based on `origin/optimal-noisy`
at `54e7d6ee`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) —
exactly `eps = 1/20` symmetric substitution, primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads
of common length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output. This packet works only at the slice `h = L = B`, `R1 (3C)`.
No other noise rate is considered; no general lower bound and no
milestone completion is claimed. The parallel `hsumn0` aggregation
route is not duplicated here: the screens below are per-read features
(local windows, fixed-frequency power, residue-class sums) whose
statistics are then averaged over reads.

Question: Theorem EQUIV-BLOCK of
[x10-r1-blocksum-506.md](x10-r1-blocksum-506.md) (audited PASS) says
exact per-read interval `BLOCK-SUM(b)` is EQUIV-strength for every
fixed `b`. That is worst case over binary reads `u`. Here reads are
not adversarial: correctness is required only over the read law,
while time is worst-case `O(nL)`. Is there an `O(nL)` algorithm,
correct over the read law for every truth `S`, outputting what the
`R1 (3C)` certificate needs (or a replacement certificate with the
same guarantees, `C` uniform in `B >= L`, `0 < delta <= 1/8`, no
knowledge of `h` or `B`)? Ideas tested: (a) reconstruct the expected
correlation profile from `O(L)`-cost per-read features; (b) restrict
to the lags the certificate tests; (c) a separate cheap witness for
the truths where (a)/(b) fail.

## 0. Verdict

| Item | Verdict | Where |
|---|---|---|
| (a) Local features, radius `R` fixed (windows, lags `<= R`) | **Fails as a mean map**: explicit `R1` truths with different spike lags have identical expected features for every `R <= L/7` | Theorem LOCAL-FAIL (`§2`), **proved here** |
| (a) Fixed-frequency Fourier power `|Uhat(omega)|^2` | **Fails**: mean signal `O(1)`, per-read std `Theta(L)`, averaged std `-> infinity` at branch scale | Proposition FOURIER-FAIL (`§2.3`), **proved here modulo (S-BE), (I-R1)** |
| Residue-class screen (global periodic features) | **Fails in every regime under named computation**: exact sums cost `O(L+s log s)`/read; if `ell -> infinity` argmax fails statistically; if `ell = O(1)` FFT costs `Theta(L log L)`/read | Lemmas RES-ID/GAP/-var, Theorem RES-FAIL (`§4`), **proved here modulo (S-BE), (S-CCK), (S-BT), (S-SUD), (I-R1)** for the statistical half |
| (b) Restrict to certificate lags / spectrum | **Fails**: `D9` leaves `Theta(L)` splits; each large lag is essential for some truth | Theorem SPECTRUM-FAIL (`§3`), **proved here** |
| (c) Separate cheap witness | **None of the named witnesses works** on the failing truths (peak lags, `D9`, local windows, fixed-frequency power all agree in expectation); `CHI` verifies a given candidate but does not search | `§5`, **proved here** for the named witnesses; no impossibility claimed |
| `O(nL)` replacement for `BLOCK-SUM`/`H_SUM^eta` | **Not proved here.** No leaf status changes; `H_SUM^eta` remains open | `§6` |

No contradiction with EQUIV-BLOCK is claimed or needed (`§6`):
residue sums are different functionals from interval block sums,
computed exactly in `O(L+s log s)` per read by FFT, but identifying
the spike residue from them at branch scale fails for the reasons in
`§4`; local/Fourier features are `O(L)` per read but do not determine
the spike under the read law.

Companion finite verifier:
[verify_506_x10_r1_hsum_avg.py](verify_506_x10_r1_hsum_avg.py)
(standard library only; exact integers/`Fraction`s; no floating point
in decisions; no randomness; **639,983 exact checks**). Finite
instances are labelled evidence for the listed instances only.

Labels: **proved here**, **imported audited**, **standard**
(named theorem with constant, §1), **verified finite** (listed
instances only), **open**, **context**.

## 1. Setting, imports and notation

### 1.1 Binary channel and `R1 (3C)` at `h = L`

Throughout `eps = 1/20`, `B0 = 2000`, `L1 = 5000`, `L > L1`.
`S` is an `A`-else word of length `h = L` with exactly three `C`'s
(binary indicator `s_t = 1` iff base `C`), cyclic gaps
`(x, a0, c0)`, `1 <= x <= B0`, `a0, c0 > B0`, `x + a0 + c0 = L`
definition of `R1 (3C)` imported. A read is a uniform-start oriented
rotation of `S` passed through symmetric substitution. Writing
`u_t = 1` iff the observed base is `C`:

- if the true base is `C`, `P(u_t=1) = 19/20`;
- if the true base is `A`, `P(u_t=1) = 1/60` (substitution to `C`
  among the three wrong bases).

So with `p1 = 19/20`, `p0 = 1/60 =: y0`, `d0 = p1 - p0 = 14/15`,
conditional on the start `tau` the bits `u_t` are independent with
`E[u_t | tau] = p0 + d0 * s_{tau+t}`. Indices are in `Z_L` unless
stated as integers `0..L-1`.

For anchor `x` and lag `a in A_x := Z_L \ {0,-x}`,
`F_a(u) = sum_t u_t u_{t+x} u_{t+x+a}`, `v_t = u_t u_{t+x}`.
The spike lag is `a0`; the anchored triple at `(x,a0)` is a translate
of the `C`-set of `S`.

### 1.2 Imports

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-C3) | `E F_a = common + y0 d0^2 P(a) + d0^3 N_3(a)`, `common` independent of `a`, `P(a) = N_pair(a)+N_pair(x+a) <= 6`, `N_3(a)=1` iff `a=a0`; exact-lag signal `Delta = d0^3 - 6 y0 d0^2 = 98/135` | [x10-cand3rest-506.md](x10-cand3rest-506.md), [x10-r1-sound-506.md](x10-r1-sound-506.md) `§1` | imported audited |
| (I-PEAK) | Peak set `Pk` from `B0` pair scans in `O(nL)`; on `R1`, `Pk={x}`; computed peak equals `Pk(S)` except with probability `<= 4000 exp(-(6/235)(n/L))` | sound note (I-PEAK) | imported audited |
| (I-CHI) | `CHI_u` deterministic `O(nL)` verifier; `(P-sound)` unconditional at `C0=2^203`; completeness on `R1` at `h=L` with failure `(1/4+1/8+1/4)2^-u = (5/8)2^-u` at the fixed correct candidate. Steps: family gate, `Psi_long`, exact 9-mer spectrum `D9(g)`, one anchored triple scan at `(x_g,a_g)` | [x10-r1-fast-506.md](x10-r1-fast-506.md) Theorem CHI via sound note (I-CHI) | imported audited |
| (I-VAR) | `Var(F_a) <= 500L` per read; hence normalised class/residue averages have variance `<= 500L` by the triangle inequality in `L^2` | [x10-r1-bounded-506.md](x10-r1-bounded-506.md) `§3.1` | imported audited |
| (I-R1) | Degree-`<=3` multilinear forms in centred read bits (fixed rotation, `h=L` rotation-invariant statistics): fourth moment `E|D-ED|^4 <= 531441 Var(D)^2`, third moment `<= 20000 Var(D)^{3/2}` | bounded note (I-R1), Lemma HC corollary | imported audited |
| (S-BE) | Berry-Esseen, independent centred form, constant `1` | bounded note `§1` (S1) | standard, as imported there |
| (S-CCK) | High-dimensional CLT for maxima, exactly as stated in bounded note `§1` (constant `C_CCK >= 1` carried symbolically; scaled summands, third moment `<=20000`, fourth `<=531441`) | Chernozhukov-Chetverikov-Kato via bounded note | standard, as imported there |
| (S-BT) | Borell-TIS two-sided concentration for centred Gaussian suprema | bounded note `§1` (S-BT) | standard, as imported there |
| (S-SUD) | Sudakov minoration: centred Gaussian `(G_r)` with `Var(G_r-G_{r'}) >= a^2` for all `r != r'` has `E max_r G_r >= c_S a sqrt(ln N)` for an absolute `c_S > 0` | standard Gaussian-process bound, used only in `§4.3` case 2 | standard |
| (I-KINDS) | Per-read FFT of a length-`N` profile/convolution costs `Theta(N log N)` word operations (kind (ii)); naive `Theta(N^2)` | bounded note Theorem B-comp | imported audited |
| (I-EQUIV-BLOCK) | Exact `BLOCK-SUM(b,B0)` in `O(L)` iff linear `BIN-CORR`, every fixed `b` | [x10-r1-blocksum-506.md](x10-r1-blocksum-506.md) Theorem EQUIV-BLOCK, audit PASS | imported audited |

Efron-Stein's inequality (variance bounded by the sum of expected
one-coordinate conditional variances) is used in `§4` as a standard
elementary fact, stated there with its use.

Notation for confidence: the packet exponent is `u >= 3`
(`delta = 2^-u`); counterexamples are at `u = 3`. Residue step is
`s` (number of residue classes), class size `ell ≈ L/s`. Sample
count at branch scale is written `m = ceil(C0 L (3 + ln L))` when a
fixed constant `C0` is under discussion.

## 2. Idea (a): local and fixed-frequency features

### 2.1 Radius-`R` substring multisets

For a word `S` let `W_R(S)` be the multiset of its `L` cyclic binary
windows of length `R` (starts in `Z_L`).

**Lemma SUBSTR (proved here).** *Let `L >= 14`, `R >= 1`, `x = 1`,
`a = floor(L/3)`, `a' = floor(L/2)` (adjusted by at most `1` so that
`a, a', L-1-a, L-1-a' >= R`; this holds in particular when
`R <= L/7`), and `S, S'` the `3C` words with gaps `(1,a,L-1-a)`,
`(1,a',L-1-a')`. Then `W_R(S) = W_R(S')`.* (Audit repair R-HA1: the
proof needs only `a, L-1-a >= R`, not `> 2R`, so the explicit
instance `R = B0 = 2000` at `L = 12000` is covered although
`2000 > 12000/7`.)

*Proof.* The cyclic consecutive gaps of `S` are `1, a, L-1-a`, all
except the first `>= R` (for `R <= L/7`: `a ≈ L/3 > R`,
`L-1-a ≈ 2L/3 > R`; similarly `S'`). A length-`R` window contains
two `C`'s only if it covers two consecutive `C`'s at forward
distance `< R`; the only such forward distance is `1` (the pair
`{0,1}` in suitable rotation). Windows meeting the pair cluster
meet no other `C` (distance from the cluster to the third `C` in
either direction is `>= R`), and their patterns are determined
by the offsets of `{0,1}`: for offset `d = 0..R-2` one window with
ones at `{d,d+1}`, plus `R+1` windows total meeting the cluster
(starts from `-(R-1)` to `1` relative to the first `C`). Windows
meeting the isolated `C` are `R` windows with a single `1` at each
offset `0..R-1`, disjoint from the cluster windows since
`a, L-1-a >= R`. All remaining `L-2R-1` windows are all-zero.
Counts depend only on `(L,R)` and the cluster types (one adjacent
pair, one isolated `C`), which are the same for `S'`. For `R = 1`
read the same statement as: clusters are three isolated symbols,
all windows are single bits, counts depend only on the number of
`C`'s. `[]` Verifier [A] checks this equality, including
`L = 12000, R = 2000`, `x = 1`, `a = 4000` vs `6000`.

**Theorem LOCAL-FAIL (proved here).** *Fix `R` with `1 <= R <= L/7`
(or, more generally, with `a, a', L-1-a, L-1-a' >= R` as in Lemma
SUBSTR) and bounded window features `f(u_t,...,u_{t+R-1})`, `|f| <= 1`.
For `S, S'` as in Lemma SUBSTR (both in `R1 (3C)` for `L` large
enough that `a,a',c,c' > B0`; e.g. `L = 12000`, `x = 1`,
`a = 4000`, `a' = 6000`):*

- (i) *for every binary observed pattern `w` of length `R`, the
  expected counts per read are identical under `S` and `S'`;*
- (ii) *the per-read normalised feature average
  `L^{-1} sum_t f(window_t)` has variance `<= (2R+1)/L` under either
  truth, hence the empirical mean over `m` reads concentrates at the
  common expectation with variance `<= (2R+1)/(mL)`;*
- (iii) *`a0 != a0'`. Hence the expected-feature map
  `S |-> mu_R(S)` is not injective on `R1 (3C)`: method-of-moments
  reconstruction of the class sums (or of `a0`) from radius-`R`
  empirical means cannot separate `S` from `S'` with any margin.*

*Proof.* (i) `E[count_w] = sum_{windows s of S} Prob(channel(s)=w)`
where the channel acts bit independently with
`P(obs=1|true=1)=19/20`, `P(obs=1|true=0)=1/60`. The sum depends on
`S` only through `W_R(S)`, equal by Lemma SUBSTR. (Verifier [A]
checks the `R=9, L=12000` expected counts for all `512` patterns as
exact `Fraction`s.)
(ii) Covariance of window terms at cyclic distance `> R` is `0`
(disjoint bit sets, conditional on the rotation; the bound is
uniform in the rotation). Each term covaries with at most `2R+1`
terms (itself and `R` neighbours each side on the cycle), each
covariance `<= 1`. So `Var(sum_t f) <= L(2R+1)`,
`Var(L^{-1} sum) <= (2R+1)/L`; reads are iid, divide by `m`.
(iii) is `a != a'` by construction. `[]`

Scope, stated plainly: this refutes reconstruction from *empirical
means* of radius-`R` features (the method-of-moments form of idea
(a)). It does not prove that the full distributions of those
empirical means are identical, and it does not address features of
growing radius `R = omega(1)` with `R > L/3` (beyond the large gaps
of the explicit pair; re-audit repair of the earlier `R > L/7`,
which the weakened hypothesis no longer excludes); growing-radius
periodic features are treated in `§2.3` (fixed frequency) and `§4`
(residue classes).

### 2.2 Peak lags and pair counts at small lags

Pair counts at lags `d` are radius-`(d+1)` features in expectation
(they are sums over windows of pattern indicators). In particular
the peak statistic on lags `1..B0` needs radius at most
`B0+1 = 2001`, which the repaired Theorem LOCAL-FAIL covers at
`L = 12000` (`a = 4000 >= 2001`); it has the same
expectation under both truths in Theorem LOCAL-FAIL at
`L = 12000`: it identifies `x = 1` under both and nothing about
`a0`. This is consistent with (I-PEAK), which is only used to find
`x`.

### 2.3 Fixed-frequency Fourier power

Let `omega = exp(2 pi i / L)`, `Uhat = sum_t u_t omega^t`,
`Y = |Uhat|^2` for one read. Write `u_t = alpha_t + eps_t` with
`alpha_t = p0 + d0 s_t` (fixed rotation; `Y` is rotation-invariant
since rotating `u` multiplies `Uhat` by a phase), `eps_t`
independent centred, `sigma_t^2 = Var(eps_t) in {59/3600, 19/400}`.

**Proposition FOURIER-FAIL (proved here modulo (S-BE), (I-R1)).**
*For every fixed frequency `omega` as above and every `3C` truth
`S` at `h = L`: `E Y = beta^2 | Shat(omega) |^2 + S2` with
`beta = d0`, `Shat = sum_{C positions} omega^{pos}`, `|Shat| <= 3`,
`S2 = sum_t sigma_t^2 = Theta(L)`. Hence `|E_S Y - E_{S'} Y| <=
9 d0^2 < 8` for any two truths, while
`Var(Y) >= S2^2 - 13 S2 = Theta(L^2)` for `L >= 5000`. Averaged over
`m = Theta(L log L)` reads the standard deviation is
`Theta(sqrt(L/log L)) -> infinity`; by (S-BE) with the third-moment
bound from (I-R1) the empirical means under any two truths differ in
total variation by `o(1)`. No estimator based on the empirical mean
of `|Uhat(omega)|^2` at a fixed frequency separates two truths with
probability `>= 7/8` each, for large `L`.*

*Proof.* `EY = |mu|^2 + E|Z|^2` with `mu = d0 * omega^tau Shat`,
`Z = sum eps_t omega^t`, cross term `0`; `|mu| <= 3 d0`.
`E|Z|^4 = 2 S2^2 + |sum sigma_t^2 omega^{2t}|^2 - 3 sum sigma_t^4
+ sum E eps_t^4` by expanding `|Z|^4` over index tuples (only paired
tuples survive; all-equal tuples contribute `E|z_t|^4 = E eps_t^4`;
verifier [F] checks the formula at `L=4` by enumeration). Hence
`Var(|Z|^2) >= S2^2 - 3 (19/400) S2`. Also
`E[(|Z|^2 - S2) Z] = sum_t E[eps_t^3] omega^t` (only all-equal tuples
survive), and `|E eps_t^3| = sigma_t^2 |1-2p_t| <= sigma_t^2`, so
`|Cov(|Z|^2, 2 Re(mu-bar Z))| <= 4|mu| S2 <= 12 S2`. Therefore
`Var(Y) >= S2^2 - (3*19/400 + 12) S2 >= S2^2 - 13 S2`. For
`L >= 5000`, `S2 >= 59L/3600 >= 1475/18`, hence
`13/S2 <= 234/1475 <= 4/25`, so `Var(Y) >= (21/25) S2^2 = 0.84 S2^2`
(audit repair R-HA2: `S2 >= 81` alone gives only `68/81 < 0.84`).
`Y` is a degree-`<=2` polynomial in the `eps_t` (using
`eps_t^2 = (1-2p_t) eps_t + sigma_t^2` for Bernoulli bits), so
(I-R1) gives `E|Y-EY|^3 <= 20000 Var(Y)^{3/2}`. Berry-Esseen (S-BE)
approximates the normalised empirical mean by `N(0,1)` with error
`<= 20000/sqrt(m) -> 0`; the mean shift between truths is at most
`9 d0^2 / sqrt(Var(Y)/m) = O(sqrt(m)/L) = O(sqrt(log L / L)) -> 0`.
Normal total variation under a vanishing shift is `o(1)`. `[]`

## 3. Idea (b): restricting to lags the certificate tests

`CHI_u` (I-CHI) tests a *given* candidate `g`: step 2 compares the
exact 9-mer spectrum `D9(g)` with the empirical spectrum, step 3
scans one anchored triple at `(x_g, a_g)`. Generation is separate.

**Theorem SPECTRUM-FAIL (proved here).** *Fix `x = 1` and `L` large.
Every candidate `g_a` with gaps `(1,a,L-1-a)`, `a, L-1-a > B0`, has
the same binary 9-window multiset `W_9(g_a)`. There are
`L - 2 - 2*B0 = Theta(L)` such candidates (audit repair R-HA5: the
earlier display said `L - 2*B0 - 1`), each the spike
configuration of an `R1 (3C)` truth. Hence the spectrum step of
`CHI_u` cannot restrict the spike lag to `o(L)` values; the anchored
triple step distinguishes a correct candidate (gap `Delta`, (I-C3))
but evaluating it at all `Theta(L)` candidates is the full profile
`F_a`, `a in A_x`.*

*Proof.* Lemma SUBSTR with `R = 9` (applies verbatim with
`a` ranging over all splits with both parts `> 18`; `R1` gives
`> 2000`): windows meeting the pair cluster and windows meeting
the isolated `C` are disjoint in starts and their patterns depend
only on the cluster types. `D9` for `A`-else candidates is the
binary window multiset. The count of splits is
`#{a : B0 < a < L-1-B0} = L-2-2*B0`. `[]` Verifier [A] checks the
pair `a=4000`, `a'=6000` at `L=12000` for `R=9` and `R=2000`.

Consequence for (b): any generation rule whose candidate set is
determined by radius-`<=2000` features and the 9-mer spectrum has
the same expected features under every truth of the split family
(Theorem LOCAL-FAIL (i)). If `|Lambda| = O(1)` and the output
distribution were the same under every truth of the family, then
for a truth drawn uniformly from the family
`Pr[a0 in Lambda] = O(1/L)`, so some truth would have
`Pr[a0 notin Lambda] >= 1/2`; on it generation fails with constant
probability (`CHI_u` then rejects the wrong candidate except with the
soundness probability, so the branch abstains: `(P-complete)` fails).
(Re-audit R-HA6: identical distribution is **not proved**: equal true
window multisets give equal means, not equal laws, because the channel
acts on overlapping windows, and the claim fails at a scaled instance
- see
[x10-r1-hsum-avg-reaudit-506.md](x10-r1-hsum-avg-reaudit-506.md).
The last conclusion is therefore conditional, not established.)
Testing the anchored triple at every candidate in the family costs,
per read, one `O(L)` scan per candidate — `Theta(L^2)` naive,
`Theta(L log L)` by FFT for the whole profile (I-KINDS) — i.e. the
original `BLOCK-SUM`/profile computation, not an `O(nL)` shortcut.

## 4. Residue-class screen: exact computation exists, identification fails

This is the strongest form of idea (a): global periodic features
adapted to the lag line. Fix step `s >= 2` *dividing* `L` (the
favourable case; see the remark at the end of this section),
residues `r in Z_s`, classes
`R_r = {a in A_x : a ≡ r (mod s)}`, sizes `ell_r`, normalised
per-read sums `Z_r = ell_r^{-1} sum_{a in R_r} F_a`, averages
`Zbar_r` over `m` reads. Write `ell_min, ell_max` for the extreme
class sizes; on the family below `ell_r in {ell-1, ell}`.

### 4.1 Exact per-read computation and expectation gap

**Lemma RES-ID (proved here).** *Let `s | L`. For one read `u` put
`U_c = #{t ≡ c (mod s) : u_t = 1}`, `V_c = sum_{t ≡ c (mod s)} v_t`.
Then for every `r`,*
```
sum_{a in Z_L, a ≡ r (s)} F_a(u) = sum_{c in Z_s} V_c U_{(c+x+r) mod s},
```
*and the `A_x` residue sum `Y_r` is this minus `[r=0] F_0` minus
`[r ≡ -x (s)] F_{-x}`.*

*Proof.* For fixed `t`, as `a` runs over
`{a in [0,L) : a ≡ r (mod s)}`, the positions `(t+x+a) mod L` run
over `{p : p ≡ t+x+r (mod s)}` exactly once, because `s | L` makes
reduction mod `L` preserve residues mod `s`. The inner sum is
`U_{(t+x+r) mod s}`. Sum over `t` grouped by `c = t mod s`. The two
excluded lags of `A_x` contribute `F_0` (residue `0`) and `F_{-x}`
(residue `-x mod s`). `[]` Verifier [B] checks the identity against
the direct triple definition (exhaustive `L=12` all reads; patterned
`L` to `120`).

Cost per read: `U, V` in `O(L)`; the cyclic convolution of length
`s` by radix-2 FFT (kind (ii) convention) in `O(s log s)` word
operations. Total `O(L + s log s)` per read, worst case over inputs.

**Lemma RES-GAP (proved here modulo (I-C3)).** *For an `R1 (3C)`
truth, `sum_{a in A_x} P(a) = 10`. Hence for `r*` the residue of
`a0` and `r != r*`, with `Gamma = 1078/1125`,*
```
Gamma/ell_min >= E Z_{r*} - E Z_r >= (98/375)/ell_min
  (whenever ell_min/ell_max >= 1/2).
```

*Proof.* `sum_{a in A_x} N_pair(a) = 9 - N_pair(0) - N_pair(-x)
= 9 - 3 - 1 = 5` and `sum_{a in A_x} N_pair(x+a) = 9 - N_pair(x)
- N_pair(0) = 5` (as `a` runs over `A_x`, `x+a` runs over
`Z_L \ {x,0}`; `N_pair(±x) = 1` since `x` is the unique small gap;
verifier [C]). Average of `P` over any class is at most
`10/ell_min`. By (I-C3),
`E Z_{r*} - E Z_r = y0 d0^2 (avgP_{r*} - avgP_r) + d0^3/ell_{r*}`.
Upper bound: `<= y0 d0^2 * 10/ell_min + d0^3/ell_min = Gamma/ell_min`
with `Gamma = d0^3 + 10 y0 d0^2 = 1078/1125`. Lower bound:
`>= d0^3/ell_max - 10 y0 d0^2/ell_min
>= [d0^3 (ell_min/ell_max) - 10 y0 d0^2]/ell_min
>= [d0^3/2 - 10 y0 d0^2]/ell_min = (98/375)/ell_min`. `[]`

### 4.2 Variance bounds for residue differences

Fix the counterexample anchor `x = 1` and a rotation
(statistics below are rotation-invariant: `F_a` sums over the full
cycle). Write `eps_t = u_t - p_t` as in `§2.3`;
`sigma_t^2 >= 59/3600`.

**Lemma RES-VARLO (proved here).** *For distinct residues `r, r'`
and `ell_min >= 20`,*
```
Var(Z_r - Z_{r'}) >= c_* L / ell_min,
  c_* = (59/3600)^3 / 4.
```

*Proof.* Expand `Z_r - Z_{r'}` in the `eps_t`. Degree-3 monomials
`eps_t eps_{t+1} eps_{t+1+a}` for lag `a` in `R_r ∪ R_{r'}` have
coefficient `±1/ell_{res}`. For `a notin {0, L-1, 1, L-2}` the
unordered triple `{t, t+1, t+1+a}` has a unique anchored
representation: its forward gaps are `1, a, L-1-a`, and a second
oriented adjacent pair would force `a = 1` or `a = L-2` (the other
oriented pairs have differences `1+a, L-1, L-a`, equal to `1` only
for the excluded lags `0, L-1`); hence coefficients from distinct
lags/residues do not cancel (Lemma VB pattern of the bounded note;
verifier [D] checks uniqueness exhaustively at `L = 64, 96`).
At most two bad lags per residue are dropped. Distinct monomials
are orthogonal, so dropping all other monomials,
`Var >= (59/3600)^3 L [ (|R_r|-2)/ell_r^2 + (|R_{r'}|-2)/ell_{r'}^2 ]`.
With `ell_min <= ell_r, ell_{r'} <= 2 ell_min` (in the family
`ell_{r'} <= ell_min + 1`) the bracket is `>= 1/(4 ell_min)` for
`ell_min >= 4` (exact `Fraction` check, verifier [D]). `[]`

**Lemma RES-VARUP (proved here).** *For `x = 1`, `s >= 16`,
`ell_min >= 20`, and distinct residues `r, r'`,*
```
Var(Z_r - Z_{r'}) <= C_V L / ell_min   with C_V = 100 (generous).
```

*Proof (Efron-Stein).* `Var(D) <= sum_i E[Var(D | u_{-i})]
= sum_i p_i(1-p_i) E[B_i^2] <= (1/4) sum_i E[B_i^2]`, where
`B_i` is the change in `D = Z_r - Z_{r'}` when bit `i` flips.
Triples containing `i` split by the role of `i` (first, second,
third position):
- *First* (`t=i`): contribution is
  `u_{i+1}[(1/ell_r) sum_{a in R_r} u_{i+1+a} - (1/ell_{r'}) sum_{a in R_{r'}} u_{i+1+a}]`.
  The two index sets are subsets of distinct residue classes mod
  `s` (here `s | L` is used), hence disjoint; the sums are of
  independent Bernoullis. Centred parts contribute
  `<= 2 * (ell_max/4)/ell_min^2 <= 1/ell_min`; mean parts differ by
  at most `3/ell_min` (background means equal `1/60`; at most three
  elevated positions `p=19/20` in total across disjoint sets,
  each contributing `(d0)/ell`), square `<= 9/ell_min^2`.
- *Second* (`t+1=i`): identical with `u_{i-1}` and sets
  `{i+a}`.
- *Third* (`t+1+a=i`): contribution is a difference of two sums of
  `v_p = u_p u_{p+1}` over `p` in two residue-class subsets.
  Within one class (`s >= 16 > 1`) the pairs `{p,p+1}` are disjoint,
  so the `v_p` are independent; across classes a pair overlaps at
  most two others (`p±1`), so `Var` of the difference of sums is
  `O(ell)` with constant `<= 2` by counting covariances
  (`|Cov| <= 1/4`); means are `1/3600` plus at most six elevated
  `p` overall, difference `<= 6/ell_min`.

Summing the three roles with `(a+b+c)^2 <= 3(a^2+b^2+c^2)` gives
`E[B_i^2] <= 90/ell_min` for `ell_min >= 20` (each role
`<= 10/ell_min` with generous constants), hence
`Var(D) <= L * 90/(4 ell_min) <= 100 L/ell_min`. `[]`

### 4.3 Failure of residue argmax in every FFT-feasible regime

Consider the favourable family `L_m = m * 2^m`, `s = 2^m | L_m`,
`ell = m`, `x = 1`, `a0 = floor(L_m/3)` (so `a0, c0 > B0` for
`m >= 10`). Class sizes are `m-1, m` (residues `0, s-1` lose the
excluded lags), ratio `>= 1/2`. One FFT transform of padded length
`2s` costs `2s(m+1) = 2L(1+1/m) <= 3L` word operations (verifier
[E]): the computation fits `O(L)` per read. Sample
`m_reads = ceil(C0 L (3+ln L))`, `C0` any fixed constant, confidence
`u = 3`.

**Theorem RES-FAIL (proved here modulo (S-BE), (I-R1) in case 1;
modulo (S-CCK), (S-BT), (I-R1) in case 2).** *Let the step choice
on this family satisfy `ell -> infinity` and the FFT-feasibility
bound `s log2 s <= C_F L`. Then for all sufficiently large `m` in a
subsequence (depending on the step choice),*
```
Pr[ argmax_r Zbar_r != r* ] >= 1/4   (case 1), resp.  -> 1 (case 2),
```
*in particular it exceeds the stage allocation `2^{-(u+4)} = 1/128`
at `u=3`. The peak anchor is `x=1` with probability `-> 1` by
(I-PEAK), so conditioning on the peak does not rescue the screen.*

*Proof.* Let `D_r = Z_r - Z_{r*}` per read, `Dbar_r` its average.

*Case 1: `ell/ln L -> infinity` along a subsequence.* Fix one
competitor `r = r*+1`. By RES-GAP `E Dbar_r <= -(98/375)/ell_min`;
by RES-VARLO `sd(Dbar_r) >= sqrt(c_* L/(ell_min m_reads))`. The
standardised threshold
`t_m = |E Dbar_r| / sd(Dbar_r) <= const * sqrt(ln L / ell_min) -> 0`
(using `m_reads <= 2 C0 L ln L` for `ln L >= 3`). `D_r` is a
degree-`<=3` form, so by (I-R1) its standardised third moment is
`<= 20000`; by (S-BE) `Pr[Dbar_r > 0] -> 1 - Phi(0) = 1/2`. Hence
`>= 1/4` eventually, and `argmax != r*` on that event.

*Case 2: `ell -> infinity` with `ell <= K ln L` along a
subsequence.* Then `s = L/ell -> infinity` (`> 4000` eventually) and
`ln s = ln L - O(log log L)`. Standardise by
`sigma_r = sd(Dbar_r)`. By RES-VARLO/RES-VARUP all `sigma_r` lie
within a constant factor of `sqrt{L/(ell_min m_reads)}`. The
standardised gaps satisfy
`tau_r = (E Z_{r*} - E Z_r)/sigma_r
<= (Gamma/ell_min)/sigma_min <= Gamma' sqrt(ln L/ell_min)
<= Gamma' sqrt(K) = O(1)`.
Let `G_r` be centred Gaussian with the covariance of the
standardised `Dbar_r`. For distinct competitors,
`Var(G_r - G_{r'}) = Var(Zbar_r - Zbar_{r'})/(sigma_r sigma_{r'})
>= c_*/C_V =: alpha_0^2 > 0` (audit repair R-HA8: renamed from
`a0`, which is the spike lag) by RES-VARLO (numerator, since
`D_r - D_{r'} = Z_r - Z_{r'}`) and RES-VARUP (denominator).
Sudakov minoration (standard) gives
`E max_r G_r >= c_S alpha_0 sqrt(ln(s-1)) -> infinity` with absolute
`c_S > 0`. By (S-BT) (scaled variance `1`),
`Pr[max G_r <= (1/2) E max G_r] <= 2 exp(-(E max)^2/8) -> 0`, so
eventually `(1/2) E max G_r > sup_r tau_r`. Transfer by (S-CCK)
applied exactly as in bounded note `§3.3` (coordinates
`r != r*`, `Q = s-1 <= L`, `m_reads >= L ln L`, standardised
moments from (I-R1)): the transfer error is `<= 1/8` for all large
`L` (threshold depending on `C0, C_CCK`). Hence
`Pr[max_r Dbar_r > 0] -> 1`, i.e. some competitor residue beats
`r*` (audit repair R-HA3: with
`X_r = (Dbar_r - E Dbar_r)/sigma_r` and
`tau_r = (E Z_{r*} - E Z_r)/sigma_r`, `Dbar_r/sigma_r = X_r - tau_r`
and `max_r X_r >= sup_r tau_r` eventually, so the maximising `r`
has `X_r - tau_r >= sup_r tau_r - tau_r >= 0`; the earlier display
`max_r Dbar_r/sigma_r >= tau_r` was not the event proved). `[]`

*Bounded `ell`.* If `ell = O(1)` the gap is constant (RES-GAP) and
Bernstein with the crude (I-VAR) bound `Var <= 2000L` identifies the
residue statistically with a large fixed `C0` (the BST-GEN proof
shape). But `s = Theta(L)`, so the FFT computation of `§4.1` costs
`Theta(s log s) = Theta(L log L)` per read — over the `O(nL)`
budget by `Theta(log L)`, exactly the imported kind-(ii) overage;
naive convolution is `Theta(L^2)`. No `O(L)` exact cyclic
convolution algorithm is proved here (cf. linear `BIN-CORR`, open).
So the residue screen fits the time budget only when
`s log s = O(L)`, i.e. `ell >= Omega(log L) -> infinity`, which is
Cases 1-2 above. `[]` (tradeoff summary)

Remark (divisibility). Lemma RES-ID uses `s | L`. For step choices
` s ∤ L` the position sets after reduction mod `L` are orbit
segments (step-`s` orbits modulo `gcd(s,L)`), and the clean count
convolution does not apply; no `O(L)` identity is claimed there.
The counterexample family already has `s | L`, so divisibility is
not the obstruction — statistics vs. `s log s` cost is.

## 5. Idea (c): cheap witnesses on the failing truths

The failing truths above are all of `R1 (3C)` (large gaps are the
definition). On the explicit pair `L = 12000, x = 1`,
`S: a0 = 4000`, `S': a0' = 6000`:

- peak pair lags `<= 2000` identify `x = 1` under both (`§2.2`);
- every radius-`<=2000` window expectation agrees (`§2`, verifier
  [A] at `R = 2000`);
- the 9-mer spectrum `D9` agrees (`§3`);
- fixed-frequency power means differ by at most `9 d0^2` against
  averaged std `-> infinity` (`§2.3`).

The anchored triple at the *correct* candidate is a genuine
statistical witness (gap `Delta = 98/135`, (I-C3)), and `CHI_u`
turns a correct candidate into an accepted certificate — but
searching over the `Theta(L)` spectrum-compatible candidates is
the profile computation itself (`§3`). No separate `O(nL)` search
witness is proved here. This is a statement about the named
witnesses, not a proof that no witness exists.

## 6. Relation to EQUIV-BLOCK and `H_SUM^eta`

- EQUIV-BLOCK concerns exact interval block sums
  `S_J = sum_{a in J} R(x+a)` for *consecutive* classes `J` of fixed
  size `b`, worst case over all binary reads. Residue sums
  `Y_r = sum_{a ≡ r (s)} F_a` with `s` growing (`s ≈ L/log L`) are
  different functionals; computing them exactly in `O(L)` per read
  via one length-`s` convolution does not compute interval blocks,
  and `§4` shows the argmax screen from them fails at branch
  scale anyway (audit repair R-HA7: "cannot be identified" is more
  than the argmax theorem proves). For `ell = O(1)` (`s = Theta(L)`) residue
  computation is a length-`Theta(L)` convolution costing
  `Theta(L log L)` by FFT — consistent with, not contradicting,
  EQUIV-BLOCK.
- Local/Fourier features are worst-case `O(L)` per read and are
  simply wrong as spike estimators under the read law on the
  explicit truths above (identical expectations / vanishing SNR).
  An algorithm may run in `O(L)` on every input and be correct only
  on high-probability reads; EQUIV-BLOCK's all-inputs exactness is
  not invoked.
- Nothing here computes `H_SUM^eta` (interval class sums to error
  `3/(20b)` at `m = n0` on all inputs), proves it, or refutes it.
  The branch-scale hypothesis remains the single open hypothesis of
  BRANCH-CHI `(P-complete)` at the slice, exactly as before.

## 7. Finite evidence

`python3 docs/research/verify_506_x10_r1_hsum_avg.py` (standard
library, exact integers/`Fraction`s, no floating point in decisions,
no randomness; **639,983 exact checks**, all pass):

- **[A]** Radius-`R` substring equality for the explicit pairs
  (including `L=12000, R=2000` and `R=9`), and equality of all
  `512` expected observed-pattern counts at `R=9, L=12000` as exact
  `Fraction`s.
- **[B]** Residue identity RES-ID against the direct triple
  definition: exhaustive `L=12` (all `4096` reads, `x in {1,2,3}`,
  `s in {2,3,4,6}`) and patterned reads to `L=120`.
- **[C]** `sum_{a in A_x} P(a) = 10`, `P(a) <= 6`,
  `N_pair(±x)=1`, `N_pair(0)=3` on `R1` triples (`L=30..80`).
- **[D]** Anchored-triple uniqueness and monomial counts behind
  RES-VARLO at `L=64,96` (zero duplicates across the two residues),
  and the exact algebraic factor `1/(4 ell_min)` for
  `ell_min = 20..5000`.
- **[E]** Gap constants `Delta = 98/135`, `Gamma = 1078/1125`,
  `98/375` as exact `Fraction`s; FFT-cost inequalities on the
  family `L = m 2^m` (`s = 2^m`, one-transform cost `<= 3L`) and
  padded-length bounds at sampled `L`.
- **[F]** Fourth-moment formula of `§2.3` at `L=4` by enumeration
  over all binary words and all true-bit patterns (Gaussian
  rationals).

Finite checks are evidence for the listed instances only; the
universal statements are proved in `§§2-5`. No timing claim is made.

## 8. Ledger

- **Question.** #506 milestone 2, exactly `eps = 1/20`, slice
  `h = L = B`, `R1 (3C)`: is there a worst-case `O(nL)` algorithm,
  correct over the read law for every truth (uniformly in
  `B >= L`, `0 < delta <= 1/8`, no knowledge of `h` or `B`), that
  outputs what the certificate needs, using per-read features /
  lag restriction / a cheap witness — i.e. a route around
  `BLOCK-SUM` using read randomness rather than `hsumn0`-style
  aggregation?
- **Result.** No such algorithm is proved. (a) Radius-`R` local
  features (`R <= L/7`, or more generally with all large gaps
  `>= R`; this includes peak lags at `L = 12000` and `D9`) have identical
  expectations on explicit `R1` truths with different spike lags
  (Theorem LOCAL-FAIL, **proved here**); fixed-frequency Fourier
  power has vanishing SNR at branch scale (Proposition
  FOURIER-FAIL, **proved here modulo (S-BE), (I-R1)**). The global
  residue-class screen is exactly computable in `O(L+s log s)` per
  read when `s | L` (Lemma RES-ID) with gap `Theta(1/ell)` on the
  family, where `ell_min/ell_max >= 1/2` (Lemma RES-GAP; audit
  repair R-HA9), but for every FFT-feasible step choice with
  `ell -> infinity` its argmax fails at branch scale on a
  subsequence of the family `L = m2^m` (Theorem RES-FAIL, **proved
  here modulo (S-BE)/(S-CCK)/(S-BT)/(S-SUD)/(I-R1)** as split
  there; audit repair R-HA4: the failure is along a subsequence,
  which is all a uniform-success refutation needs), and for
  `ell = O(1)` the FFT cost is `Theta(L log L)` per read.
  (b) The 9-mer spectrum leaves `Theta(L)` candidates
  (Theorem SPECTRUM-FAIL, **proved here**). (c) The named cheap
  witnesses all agree in expectation on the failing pair
  `L=12000, x=1, a0=4000` vs `6000`; `CHI` verifies given
  candidates but does not search. `H_SUM^eta` computability and
  all milestone-2 leaves are unchanged. No milestone completion.
- **Epistemic class.** Research note. LOCAL-FAIL, SPECTRUM-FAIL,
  RES-ID, RES-GAP, RES-VARLO and RES-VARUP are **proved here**
  (RES-GAP modulo (I-C3); RES-VARLO following the audited Lemma VB
  pattern). FOURIER-FAIL and RES-FAIL are **proved here modulo**
  the named standard imports (S-BE), (S-CCK), (S-BT), (I-R1) at
  their bounded-note scopes. Finite checks are **verified finite**
  evidence for listed instances only. Not independently audited;
  no Lean/kernel check.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; `R1 (3C)`
  at `h = L = B`, `L > L1`; imports of `§1.2` at their audited
  scopes; word-RAM `Theta(log(nL))` words with FFT counted as in
  imported kind (ii).
- **Evidence.** `§§1-6`; verifier
  [verify_506_x10_r1_hsum_avg.py](verify_506_x10_r1_hsum_avg.py)
  (639,983 exact checks); `python3 scripts/check-research-docs.py`;
  `git merge-tree` into `origin/optimal-noisy` (recorded at commit
  time).
- **Failed approaches.** Local-feature inversion (non-injective
  expected map); fixed-frequency power (SNR `-> 0`); spectrum-only
  candidate generation (`Theta(L)` splits remain); residue argmax
  (`ell -> infinity` fails statistically, `ell = O(1)` fails the
  `s log s` budget); sampled-anchor voting (imported refutation,
  not repeated); per-read FFT profile (`Theta(log L)` over budget,
  imported).
- **Recommended next packet.** (a) Independent audit of this note,
  especially RES-VARUP (Efron-Stein constants), the
  (S-CCK)/(S-BT) transfer in RES-FAIL case 2, and the (I-R1)
  third-moment use in FOURIER-FAIL. (b) Either an `O(L)` exact
  algorithm for a bounded-size grouping (`ell = O(1)`) outside
  kinds (i)-(iv) — the only residue regime not closed here — or a
  proof that bounded-size residue/folded sums are EQUIV-strength.
  (c) A length-`h` accepting certificate for `B > L`; (d) `X9'`
  on `R1reg \ W_R1`.
- **Branch and commit.** `research/506-s50-hsumavg-20261215`, based
  on `origin/optimal-noisy` at `54e7d6ee`; signed commits (Otto
  Jung, GPG `-S`, co-authored by the managed agent identity);
  pushed to origin (verified with `git ls-remote`); no merge into
  `main`; no GitHub post.

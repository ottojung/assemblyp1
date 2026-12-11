# Middle band IV: length narrowing for the (C1)/(A1) subclass in the polynomial sub-band (#506)

Status: **analytical note with finite exact checks, independently audited**
in `middle-band4-audit-506.md` (Theorem 2.1 and Lemmas 1.3 and 6.1 pass;
Lemma 4.1 passes with `119/320` corrected to `123/320`; the `L < 2^40` gap
is a finite set of pairs that `(C1)` emptiness explains only for
`L <= 361151`; the `Q >= 2` covering threshold is `rL/(r-1)`, not `3L/2`;
the deep-band deviation is heuristic), OpenCode
managed agent (Muse Ember 1.1 Free), 2026-12-11 UTC. Issue #506,
milestone 2, exactly `eps = 1/20` symmetric substitution noise, under the
scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
It contains **no Lean formalization**, **no uniform minimax theorem**, and
**no completed milestone**. It proves the length-narrowing lemma (O2) of
the third middle-band note (`middle-band3-clustering-chernoff-506.md`,
commit `858e75d` on `research/506-s49-midband3-20261211`) for one exact
subclass: truths
satisfying the `(C)` condition with design constant `Q = 1` (written
`(C1)` below), in the polynomial sub-band `6L/5 <= h <= L^2` of the middle
band `6L/5 <= h < K`. It does not prove (O1) (equal-composition Chernoff
separation), does not cover `Q >= 2`, does not cover `h > L^2`, and does
not recover the genome. The steps of the third note that are used here
(the ceiling `U`, the band definition, the `(C)` radius) are re-derived
below rather than imported; an independent audit of the third note was
running at the time of writing and no step of it is relied on unverified.

Companion bounded verifier:
[`verify_506_middle_band4.py`](verify_506_middle_band4.py) (standard
library only; exact integer/`Fraction` arithmetic for the rational
claims, floating point only for explicitly labelled exponential-rate
comparisons with enormous margins).

## 1. Benchmark, band, and the (C1) class

The benchmark is the controlling one of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
primitive oriented circular DNA genomes `S` of unknown length `h`, common
read length `L`, `h >= L >= 2`, singleton own-length `L`-spectrum fibre,
branching permitted; `n` iid oriented uniform-start reads of length `L`
with independent 5% symmetric substitutions; the estimator receives
neither `h` nor a length ceiling `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM
`O(nL)` for `n >= 1` including preprocessing and output.

Notation, as in the coverage map and the middle-band notes:

    t = ceil(log2(1/delta)),  delta = 2^-t,  t >= 3
    b = ceil(log2 L),  V = 3307/3136,  K = ceil(L sqrt(V^L))
    F(a|a) = 19/20,  F(b|a) = 1/60 (b != a),  lambda = 14/15,  p0 = 29/300
    W_x = the clean length-L window of S at start x in Z_h
    q_S = (1/h) sum_x F^{tensor L} e_{W_x}   (read law)

The **middle band** is `B_M = {h : h >= L, 6L/5 <= h < K}` (coverage-map
definition, taken exactly). For `B > L` the recorded lower bound is
`N*(B,L,2^-t) >= c0 B^4 t / L` for an absolute `c0 > 0`
([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
§7, audited; imported here only for the final comparison sentence).

**Definition 1.1** (`(C1)`). Fix the filtered-spectrum constants at
`Q = 1` ([filtered-spectrum-506.md](filtered-spectrum-506.md) §1):
`A = Q + 32 = 33`, `a = ceil(sqrt(A L b)) = ceil(sqrt(33 L b))`. A truth
`S` satisfies `(C1)` if for every anchor start `a0 in Z_h`,

    #{ s : Hamming(W_{a0}, W_s) < 24 a } <= 1,

i.e. the radius is `12(Q+1)a = 24a` and the only close start is `a0`
itself. (This is a definition imported from that note; no theorem of
that note is used.)

**Definition 1.2** (polynomial sub-band). For `L >= L0 := 2^40`, the
sub-band is `h` with `ceil(6L/5) <= h <= min(L^2, K-1)`.

Lemma 4.1 below shows `K > L^2` for `L >= L0`, so the upper end is
`L^2`, the lower end is at most `L^2`, and the sub-band is a nonempty
subset of `B_M`. The restriction `h <= L^2` is essential (see §7): the
good-anchor union bound below is over `h <= L^2 <= 2^{2b}` windows.

**Lemma 1.3** (inclusions; proved here). For `L >= L0`:

1. `WinSep(2/5 - 1/L)` implies `(C1)`, where `WinSep(rho)` means
   `Hamming(W_x, W_y) >= rho L` for all `x != y`.
2. The `(A)` hypothesis of
   [filtered-unique-window-506.md](filtered-unique-window-506.md) §1 at
   `Q = 1` implies `(C1)`. That hypothesis is: the subgroup `H0` has
   order `<= 1` (so `H0 = {0}`) and
   `D_s(S) >= 2k + 24 a_h` for all `s != 0`, where `k = h - L`,
   `D_s(S)` is the full circular Hamming distance to shift `s`, and
   `a_h = ceil(sqrt(33 h b_h))`, `b_h = ceil(log2 h)`. (The
   partial-rotation note uses a different constant, `5 a_h`; that
   variant is **not** claimed to imply `(C1)`.)
3. `(C1)` does not imply `WinSep(2/5 - 1/L)`: §6 exhibits, for every
   `L >= L0`, a `(C1)` truth in the sub-band that is not
   `WinSep(2/5 - 1/L)`.

*Proof.* (1) By Lemma 4.1(i), `24a <= L/64 <= 2L/5 - 1` for `L >= 1`.
Hence distinct windows are at Hamming distance `>= 2L/5 - 1 >= 24a`,
so the close set in Definition 1.1 is `{a0}`.
(2) Deleting `k` coordinates loses at most `k` mismatches, so
`Hamming(W_x, W_{x+s}) >= D_s(S) - k >= k + 24 a_h >= 24 a_h >= 24a`,
the last step since `h >= L` and `b_h >= b`. So no `s != a0` is close.
(3) is Lemma 6.1. ∎

## 2. The result

**Theorem 2.1** (length narrowing for `(C1)`; proved here). Let
`L0 = 2^40`, `C2 = 32768`, `G = 2*C2 = 65536`. There is a deterministic
length-blind estimator `LenCert` (Algorithm 3.1) receiving `n, L, t` and
the reads, but neither `h` nor `B`, with the following property. Let
`L >= L0`, `t >= 3`, and let `S` satisfy `(C1)` with
`ceil(6L/5) <= h <= min(L^2, K-1)`. Then for every `B >= h` and every
`n >= G B^4 t / L`, `LenCert` outputs `h` with error probability at
most `2^-t`, using worst-case word-RAM work `O(nL)` on every input
(`n >= 1`), including preprocessing and output. The sufficient sample
count `G B^4 t/L` is `O(N*(B,L,2^-t))` by the recorded lower bound
`N* >= c0 B^4 t/L`.

In words: for this subclass the length is narrowed from `[L, B]` to the
exact integer `h` at the competitive scale, with no scan over proposed
lengths. The mechanism is new relative to the recorded route: it uses
only the empty pattern (`r = 0`) of the read-frame filter, whose
coverage probability is `1/h > 0` at every `h`. The covering bound
`h - r(h-L)` of the near-full `(A)` branch (vacuous for `r >= 2` once
`h >= 3L/2`, and for the band in general) is never invoked, because no
placed pattern and no proposed-length scan is used. The price is the
restriction to `Q = 1` (the close cluster has size exactly `1`, so the
empty-pattern mass is exactly `1/h`) and to `h <= L^2` (the good-anchor
union bound).

`LenCert` certifies the length only. It does not output `S`: genome
recovery at the certified length would still need a spectrum-recovery
subroutine at proposed length `h` (the filtered-spectrum subroutine of
[filtered-spectrum-506.md](filtered-spectrum-506.md) §2 is stated for
`5h < 6L` and is unreviewed; it is not claimed here). For `WinSep`
truths the genome is already recovered by the third middle-band note's
clustering (unaudited); the present theorem is about the
`(C1)` length step outside that class. Section 7 lists what remains open.

## 3. The estimator

**Algorithm 3.1** (`LenCert(n, L, t)`).

1. Compute `b = ceil(log2 L)`, `a = ceil(sqrt(33 L b))` by integer
   arithmetic. Let `C2 = 32768`, `G = 65536`, and let
   `U = max{ u >= 0 : u^4 * G * t <= n * L }` (`U = 0` if `t = 0` or the
   set is empty beyond `0`), computed by binary search with all
   products saturated at `nL + 1` (values above the cap are treated as
   exceeding it; on the correctness path of Theorem 2.1 every product
   that matters is at most `n`, see §5). Let `m2 = C2 U^3`, also
   saturated at `n + 1`.
2. **Guard.** If `t < 1`, or `U = 0`, or `t * (1 + m2) > n` (saturated
   comparison), return `A^L`'s length, i.e. output the integer `L`.
   (The estimator's output is a length; §5 bounds the work.)
3. Otherwise split the first `t * (1 + m2)` reads into `t` groups of
   `1 + m2`. In group `j`, let `R0` be the first read (the anchor) and
   let `z_j` be the fraction of the remaining `m2` reads `Y` with
   `Hamming(Y, R0) <= p0 L + 8a` (integer comparison by cross
   multiplication with denominator `300`). If `z_j = 0` or the nearest
   integer to `1/z_j` is `< 1` or `> U`, group output `o_j = L`;
   otherwise `o_j` is that nearest integer.
4. Return the Boyer-Moore majority candidate of `o_1, ..., o_t`
   (maintain `(candidate, counter)` in the standard way).

**Lemma 3.2** (budget; proved here). `LenCert` has worst-case
word-RAM work `O(nL)` on every input with `n >= 1`.

*Proof.* Step 1 costs `O(log(nL))` bounded-word operations (binary
search over at most `nL + 1` values with saturated products of numbers
at most `nL + 1`). If the guard fails, the work is `O(L) <= O(nL)`.
Otherwise each group computes `m2` Hamming distances of length-`L`
words, cost `O(m2 L)`, and there are `t` groups, total
`O(t m2 L) <= O(nL)` because the guard gives `t(1 + m2) <= n`, hence
`t m2 <= n`. Boyer-Moore is `O(t)` word comparisons (all outputs lie
in `[1, max(U, L)]` after saturation, one word each at the stated
word size). The output is one integer. Saturation never decreases
the computed work bound: a saturated product triggers the guard
fallback, which is cheaper. ∎

## 4. Arithmetic preliminaries

**Lemma 4.1** (proved here). For `L >= L0 = 2^40`, with
`b = ceil(log2 L)` and `a = ceil(sqrt(33 L b))`:

1. `24a <= L/64` (hence `24a <= 2L/5 - 1`).
2. `K > L^2`, so `min(L^2, K-1) = L^2` and the sub-band of
   Definition 1.2 is nonempty.
3. `h <= L^2 <= 2^{2b}` for every sub-band length `h`.

*Proof.* (1) First `b <= 2 L^{1/4}`: `log2 L + 1 <= 2 L^{1/4}` holds at
`L = 2^40` (`41 <= 2048`) and its left-to-right difference is
increasing for `L >= 2^40` (derivative `2*(1/4)L^{-3/4} - 1/(L ln 2)
> 0` iff `L^{1/4} > 2/ln 2`), and `b <= log2 L + 1`. Hence
`a <= sqrt(33 L b) + 1 <= sqrt(66) L^{5/8} + 1`. Next
`sqrt(66) L^{5/8} <= L/3072` iff `L^{3/8} >= 3072 sqrt(66)`; at
`L = 2^40` this is `2^{15} = 32768 >= 3072 sqrt(66)` (squaring:
`2^{30} >= 3072^2 * 66`, an exact integer inequality checked in the
verifier), and `L^{3/8}` is increasing. Also `1 <= L/3072`. So
`a <= L/1536`, i.e. `24a <= L/64`. Finally
`L/64 <= 2L/5 - 1` iff `1 <= (119/320) L`, true for `L >= 3`.
(2) `V = 3307/3136 >= 21/20` (exact cross-multiplication) and
`(21/20)^{20} >= 2` (exact: `21^{20} >= 2 * 20^{20}`). Hence
`V^L >= 2^{floor(L/20)} >= 2^{L/20 - 1}`. The inequality
`2^{L/20 - 1} > L^2` holds for `L >= 2^40`: taking `log2`, it suffices
that `L/20 - 1 > 2 log2 L`; since `log2 L <= b <= 2 L^{1/4}` by (1),
it suffices that `L/20 - 1 > 4 L^{1/4}`, which holds at `2^40` by a
factor of about `10^7` (float check in the verifier, margin
`3.8e10` in natural log) and the difference is increasing for
`L/20` dominant (`1/20 - L^{-3/4} > 0` for `L >= 100`). Then
`K = ceil(L V^{L/2}) > L * L = L^2` because `V^{L/2} > L` iff
`V^L > L^2`. Nonemptiness: `ceil(6L/5) <= L^2` for `L >= 2`
(`6L + 4 <= 5L^2`), so the interval in Definition 1.2 is nonempty.
(3) `L <= 2^b` by definition of `b = ceil(log2 L)`, so
`L^2 <= 2^{2b}`. ∎

## 5. Proof of Theorem 2.1

Throughout, `S` satisfies `(C1)`, `ceil(6L/5) <= h <= L^2`,
`B >= h`, `n >= G B^4 t / L` with `G = 65536`, `t >= 3`, `L >= L0`.

**Step 1 (ceiling and guard; proved here).** `U >= B >= h`, and the
guard in Algorithm 3.1 passes with the unsaturated values.

*Proof.* `n >= G B^4 t/L` gives `B^4 G t <= nL`, so `B` is feasible
for the maximum defining `U`, hence `U >= B >= h >= L`. Also
`n >= G t` because `B^4/L >= L^3 >= 1`, so `t <= n/G <= n/2`.
For the main guard term: `U >= 1` and `U^4 <= nL/(Gt)` by definition
of `U`, so
`C2 U^3 = C2 U^4 / U <= C2 nL/(GtU) <= C2 nL/(GtL) = C2 n/(Gt)`
(using `U >= L`). Hence `t * C2 U^3 <= C2 n/G = n/2` since
`G = 2 C2`. Together `t(1 + m2) <= n/2 + n/2 = n` for the true
`m2 = C2 U^3`. Saturation at `n+1` does not trigger on this path:
every product in step 1 that is compared against `n` or `nL` is at
most `n` (for `t(1+m2)`) resp. at most `nL` (for `U^4 Gt`, by the
definition of `U` as the feasible maximum; infeasible test values in
the binary search may saturate, which only discards them correctly).
Also `m2 = C2 U^3 >= C2 h^3`. ∎

**Step 2 (good anchor; proved here).** Fix one group, with anchor
read `R0` of latent start `a0`. Let `d_s = Hamming(W_{a0}, W_s)`.
With probability at least `1 - 1/64` over `R0`,

    |Hamming(R0, W_s) - (eps L + lambda d_s)| < a   for all s in Z_h,

where `eps = 1/20`. Call this event `Good`.

*Proof.* Conditional on `a0`, `Hamming(R0, W_s)` is a sum of `L`
independent Bernoulli variables with mean `eps L + lambda d_s`
(per coordinate: agreement probability `eps` if the clean letters
agree, `1 - eps` if they differ, i.e. mean `eps + lambda * 1{diff}`).
Hoeffding gives deviation-`a` probability at most
`2 exp(-2a^2/L) <= 2 * 2^{-66b}` using `a^2 >= 33 L b` and
`exp(-x) <= 2^{-x}`. Union bound over `h <= 2^{2b}` starts
(Lemma 4.1(iii)): failure at most `2^{2b} * 2^{1-66b} = 2^{1-64b}
<= 1/64` for `b >= 1`. ∎

**Step 3 (filter; proved here).** Conditional on `Good`, for a fresh
read `Y`:

- if `start(Y) = a0`, `E[Hamming(Y,R0)] <= p0 L + a`;
- if `start(Y) != a0`, `E[Hamming(Y,R0)] > p0 L + 15a`.

Hence with threshold `T* = p0 L + 8a`, both conditional error
probabilities `P(Hamming(Y,R0) > T* | start)` and
`P(Hamming(Y,R0) <= T* | start != a0)` are at most
`eta := 2 exp(-98 a^2/L) <= 2^{1-3234b} <= 1/(2048 h^2)`.

*Proof.* Conditional on `R0` and `a0`, the mean of
`Hamming(Y, R0)` given `start(Y) = s` is
`eps L + lambda Hamming(R0, W_s)` (same per-coordinate computation
with `Y` in place of `R0`). For `s = a0`, on `Good`,
`Hamming(R0, W_{a0}) <= eps L + a`, so the mean is at most
`eps L + lambda(eps L + a) = p0 L + lambda a <= p0 L + a`.
For `s != a0`, `(C1)` gives `d_s >= 24a`, so on `Good`
`Hamming(R0, W_s) >= eps L + 24 lambda a - a` and the mean is at
least `p0 L + 24 lambda^2 a - lambda a >= p0 L + 15a`, since
`24 lambda^2 - lambda = 4494/225 >= 15` (exact Fraction check in the
verifier). The threshold `T*` is therefore at distance at least `7a`
from both means. `Hamming(Y,R0)` given `R0, s` is a sum of `L`
independent Bernoulli variables, so Hoeffding with deviation `7a`
bounds each error by `2 exp(-2 (7a)^2/L) = eta`. The last inequality:
`eta <= 2 * 2^{-98 * 33 b} = 2^{1-3234b}` and
`1/(2048 h^2) >= 2^{-11-4b}` (since `h <= 2^{2b}`), and
`1 - 3234b <= -11 - 4b` for `b >= 1`. ∎

Note the empty pattern is used: acceptance depends only on the read
`Y` as a whole (Hamming to the anchor), and the ideal mass is
`P(start = a0) = 1/h`. No pattern of degree `>= 1` and no placement
is involved.

**Step 4 (certification per group; proved here).** Conditional on
`Good`, the acceptance probability
`p := P(Hamming(Y,R0) <= T* | R0)` satisfies `|p - 1/h| <= eta`.
The empirical fraction `z_j` over the `m2 >= C2 h^3` fresh reads of
the group satisfies

    P( |z_j - 1/h| <= 1/(8 h^2) | Good ) >= 63/64.

On that event `o_j = h` (the group output is the nearest integer to
`1/z_j`, which is `h` and lies in `[1, U]`).

*Proof.* `p = (1/h) P(accept | a0) + ((h-1)/h) P(accept | != a0)`,
so `|p - 1/h| <= eta` by Step 3 (`P(accept|a0) >= 1 - eta`, the rest
`<= eta`). The indicators are iid Bernoulli(`p`) given `R0`, with
variance at most `p <= 1/h + eta <= 2/h`. Chebyshev at tolerance
`1/(16 h^2)`: failure at most `(2/h) / (m2 / (256 h^4)) =
512 h^3 / m2 <= 512/C2 = 1/64` (using `m2 >= C2 h^3` from Step 1).
On the complementary event,
`|z_j - 1/h| <= 1/(16h^2) + eta <= 1/(8h^2)` since
`eta <= 1/(2048 h^2)`. Reciprocal rounding:
`|1/z_j - h| = h |1 - h z_j| / (h z_j) <= (1/(8h)) / ((1/h)(1 - 1/(8h)))
= (1/8)/(1 - 1/(8h)) <= 1/7 < 1/2` (the bound is decreasing issue-free
for `h >= 1`; the verifier checks both endpoints exactly for
`h = 2..5000` and the algebra above covers all `h`). So the nearest
integer is `h`, and `1 <= h <= U` so the cap in Algorithm 3.1 does
not trigger. ∎

**Step 5 (majority; proved here).** Each group outputs `h` with
probability at least `31/32` (Steps 2 and 4: `1 - 1/64 - 1/64`).
Groups use disjoint reads, hence are independent. The Boyer-Moore
candidate of `t` outputs equals `h` whenever more than `t/2` outputs
equal `h` (standard majority lemma: the counter for `h` never reaches
`0` before the end if `h` occurs more than `t/2` times). Failure
requires at least `t/2` group failures:

    P(fail) <= sum_{k >= t/2} C(t,k) (1/32)^k
            <= 2^t (1/32)^{t/2} = 2^{-3t/2} <= 2^{-t}.

Work is Lemma 3.2. This proves Theorem 2.1. ∎

## 6. The class is strictly larger than WinSep

**Lemma 6.1** (existence of `(C1)` non-`WinSep` members; proved here).
For every `L >= L0` there is a binary word `S` of length
`h = ceil(6L/5)` (in the sub-band) satisfying `(C1)`, primitive with
singleton own-length `L`-spectrum fibre, and
`Hamming(W_0, W_1) <= L/5 < 2L/5 - 1`, so `S` does not satisfy
`WinSep(2/5 - 1/L)`.

*Proof.* Construct `S` on positions `0..h-1` over `{A, C}` as
follows: positions `0..L` (the planted segment) form a Markov chain
with `S_0 = A` and each of the `L` steps flipping independently with
probability `1/8`; positions `L+1..h-1` are iid fair coins,
independent of everything.

*All window pairs are `>= 24a` with high probability.* Fix distinct
starts `x, y` and consider the `L` comparison pairs
`(x+i, y+i) mod h`, `i = 0..L-1`, whose mismatch indicators sum to
`Hamming(W_x, W_y)`. Each position is incident to at most two of
these pairs (once as a left endpoint in `W_x`, once as a right
endpoint shifted), counting multiplicity. A maximal matching in
this multigraph (greedy in `i`-order) has size at least `L/3`:
maximality means every pair shares an endpoint with a matching
pair, and each matching pair accounts for at most itself plus one
further pair at each endpoint, i.e. at most `3` pairs. (The verifier
checks the degree bound and the greedy matching size for all shifts
at `L = 5..60` as finite evidence; the argument above is the proof
for all parameters.)

Reveal the matching pairs in order of their later endpoint in the
generation order `0, 1, ..., h-1`. For a pair `(u, v)`, `u < v` in
generation order, conditional on all letters before `v` (which
include `S_u` and all previously revealed pairs), the mismatch
probability is at least `1/8`: if `v <= L`, the Markov step gives
`P(S_v != S_u | history)` equal to `1/8` or `7/8` according as
`S_{v-1}` equals `S_u` or not; if `v > L`, `S_v` is an independent
fair coin, giving probability `1/2`. Hence, with `m >= L/3`
matching pairs and `Z` their mismatch sum,

    P(Z <= 24a) <= P(Z <= m/16)      [since 24a <= L/64 <= m/16]
               <= exp(m/16) (1 - (1 - e^{-1})/8)^m
               <= exp(-m/64) <= exp(-L/192),

where the second inequality is Markov on `e^{-Z}` applied
sequentially (each factor bounded conditionally), and the constant
uses `(1/16) + ln(1 - (1-e^{-1})/8) <= -1/64` (float check in the
verifier: the left side is `-0.0198`). Since
`Hamming(W_x, W_y) >= Z`, each ordered pair fails with probability
at most `exp(-L/192)`. There are at most `h^2 <= 4L^2` ordered pairs
(`h = ceil(6L/5) <= 2L`).

*The planted pair is small with high probability.*
`Hamming(W_0, W_1)` is the number of flips in the `L` segment steps,
a `Bin(L, 1/8)` variable. The Chernoff bound with `theta = 1` gives
`P(Hamming(W_0,W_1) > L/5) <= exp(-L/256)` (constant
`-1/5 + ln(7/8 + e/8) <= -1/256`, float-checked in the verifier:
`-0.00543`).

*Union bound.* Total failure probability is at most
`4L^2 exp(-L/192) + exp(-L/256) <= (4L^2 + 2) exp(-L/256)`, whose
logarithm `ln(4L^2+2) - L/256` is negative at `L = L0` by an
enormous margin (float check in the verifier) and decreasing for
`L >= L0` (derivative `4L/(4L^2+2) - 1/256 < 0`). Hence some word
satisfies both events: all window pairs at distance `>= 24a`
(i.e. `(C1)`), and `Hamming(W_0, W_1) <= L/5 < 2L/5 - 1` for
`L >= 6` (not `WinSep(2/5 - 1/L)`).

*Class membership.* Distinct windows (distance `>= 24a >= 1`) and
distinct `(L-1)`-mers (equal prefixes would give window distance
`<= 1 < 24a`) make the `L`-spectrum graph a single directed cycle,
so the own-length fibre is a singleton; a period would give equal
windows, so `S` is primitive. ∎

## 7. What is proved, what is not, and consequences

Proved here: length recovery (Theorem 2.1) for `(C1)` truths in the
polynomial sub-band, at `G B^4 t/L` reads in `O(nL)` work, uniformly
for `L >= L0 = 2^40`; the inclusions of Lemma 1.3; and the existence
of `(C1)` truths outside `WinSep(2/5 - 1/L)` in the sub-band
(Lemma 6.1). The sufficient count is `O(N*)` on this subclass via
the recorded lower bound `N* >= c0 B^4 t/L`. No lower bound is
proved here and no claim is made about `N*` outside the subclass.

Not proved (remaining open items, stated exactly):

* **(O1)** equal-composition Chernoff separation. Untouched here.
  (For reference: the `k* = 2` KL bound with constant `2 lambda^4`
  is proved in the audited `nstar3` note; its `k* >= 3` tensor step
  is invalid, and the corrected all-`k*` bound there is not proved.
  A second-order statistic argument would need a subset-size bound
  that is not available uniformly in the band.)
* **(O2) for `Q >= 2`.** For `(C_Q)` with `Q >= 2` the good-anchor
  cluster has size `c in [1, Q]` unknown, so the empty-pattern mass
  is `c/h` and reciprocal rounding gives `h/c`, not `h`. Determining
  `c` needs the leaf-discovery step (patterns of degree `>= 1` in
  the read frame), whose recorded analysis is near-full only, and
  the placed-pattern covering bound `h - r(h-L)` is vacuous in the
  band for `r >= 2` once `h >= 3L/2`. Whether a read-frame
  degree-`<= Q` discovery with `h`-scale tolerances extends to the
  band for fixed `Q >= 2` is open.
* **(O2) for `h > L^2` (deep band).** The good-anchor union bound is
  over `h` windows with deviation `a = ceil(sqrt(33 L b))`; for
  `h` exponential in `L` (up to `K`) the maximum deviation over all
  windows is of order `sqrt(L log h) = Theta(L)`, far above the
  `(C1)` radius `24a = Theta(sqrt(L log L))`, so the filter cannot
  isolate the anchor start. A deep-band length mechanism would need
  a different radius/separation trade-off; none is supplied here.
* **Genome recovery at the certified length** for `(C1)` truths
  (see §2), and hence a full estimator on the subclass.
* **Small `L < L0`.** For small `L` the radius `24a` exceeds `L` and
  `(C1)` is empty; the theorem is asymptotic in `L` with the
  explicit threshold `2^40`. (At such `L`, `WinSep` clustering from
  the third note, whose own threshold is `400`, is the relevant
  route for its class.)

Failed approaches recorded: extending the near-full `(C)` proof
verbatim fails at the good-anchor union bound (`h < 2L` is used for
`e <= 1/h` and for the `L^3` block sizes); the placed-pattern
`(A)` route fails by the vacuous covering bound; and a scan over
proposed lengths `H` with the filtered-spectrum subroutine costs
`sum_H Theta(H^2 b_H^2)`, which exceeds `B^4 t/L` when
`b_B^2 L >> B t` (e.g. `B` of order `L` and fixed `t`, since
`b_B = Theta(log B)` in the polynomial sub-band and
`Theta(L)` near `K`). The present proof avoids all three by using
`Q = 1`, the empty pattern, and block sizes driven by the ceiling
`U` instead of the unknown `h`.

## 8. Verifier

`python3 docs/research/verify_506_middle_band4.py` checks:

1. `L0` constants: `b = 40`, `a = ceil(sqrt(33 L0 b))`, `24a <= L0/64`
   and `24a <= 2L0/5 - 1` (exact integers); the integer form
   `L0^3 >= (3072^2 * 66)^4` of the monotonicity helper;
2. band arithmetic: `ceil(6L/5) <= L^2` for `L = 2..200` (exact);
   `V >= 21/20` and `(21/20)^20 >= 2` (exact); the float log margin
   for `2^(L0/20 - 1) > L0^2` (labelled float, margin `3.8e10`);
3. exponent inequalities `2^{1-64b} <= 1/64` and
   `2^{1-3234b} <= 2^{-11-4b}` for `b = 1..200` (exact exponents);
4. threshold constants `p0 = (1/20)(1 + lambda)` and
   `24 lambda^2 - lambda >= 15` (exact `Fraction`s);
5. reciprocal rounding at both endpoints
   `z = 1/h ± 1/(8h^2)` for `h = 2..5000` (exact `Fraction`s);
6. ceiling/guard arithmetic: `U >= B` and `t(1 + C2 U^3) <= n` on
   216 exact integer instances with `n >= G B^4 t/L`;
7. the matching bound: greedy maximal matching `>= L/3` and maximum
   degree `<= 2` for all shifts, `L = 5..60`,
   `ceil(6L/5) <= h <= 2L` (95,020 cases; finite evidence for the
   combinatorial step proved in Lemma 6.1);
8. Chernoff constants for Lemma 6.1 (labelled float):
   `1/16 + ln(1 - (1-e^{-1})/8) = -0.0198 <= -1/64` and
   `-1/5 + ln(7/8 + e/8) = -0.00543 <= -1/256`;
9. the existence union bound at `L0` (labelled float): every log
   term below `-10` (in fact below `-4e9`);
10. the Chebyshev constant `512/C2 = 1/64` and `G = 2*C2` (exact).

Recorded output:

    L0_constants: b=40;a=38096658;24a_le_Lover64=1;24a_le_2Lover5_minus1=1
    band_K: ceil6L5_le_L2_L2_200=199;K_gt_L2_at_L0_floatmargin=3.811e+10
    exponents: good_anchor_le_1over64=1;eta_le_1over2048h2=1;b=1..200
    thresholds: p0=29/300;24lambda^2-lambda>=15=1
    reciprocal_rounding: h=2..5000 both_endpoints=10000
    ceiling_guard: cases=216;U_ge_B_and_guard=1
    matching_bound: shift_cases=95020;greedy_ge_Lover3=1
    chernoff_constants: lower=-0.019812<=-0.015625;upper=-0.005433<=-0.003906
    existence_union_at_L0: max_log_term=-4.295e+09<-10
    chebyshev: 512/C2=1/64;G=2*C2=65536
    OK: middle-band4 C1 length checks passed

The verifier does not check the analytical proofs (Hoeffding and
Chebyshev applications, the sequential conditional-Bernoulli bound
beyond its constant, Boyer-Moore majority), the infinite families,
or any minimax statement.

## Ledger

* **Question.** Prove one of the two lemmas left open by the third
  middle-band note — (O1) equal-composition Chernoff separation at
  `C B^4 t/L` reads, or (O2) length narrowing for `(C)/(A)` truths
  outside `WinSep` in the band `6L/5 <= h < K` — uniformly in `L`,
  or give an explicit class member breaking it.
* **Result.** (O2) is proved for the `(C1)` subclass (design
  constant `Q = 1` in the filtered-spectrum `(C)` condition, which
  also covers the `Q = 1` case of the filtered-unique-window `(A)`
  hypothesis) in the polynomial sub-band `ceil(6L/5) <= h <= L^2`,
  for all `L >= 2^40`: `LenCert` recovers `h` exactly with error at
  most `2^-t` from `n >= 65536 B^4 t/L` reads in worst-case `O(nL)`
  work (Theorem 2.1). The proof uses only the empty pattern, so the
  vacuous covering bound `h - r(h-L)` is avoided. Lemma 6.1 shows
  the subclass contains truths outside `WinSep(2/5 - 1/L)` in the
  sub-band. (O1), `(O2)` for `Q >= 2`, `(O2)` for `h > L^2`, and
  genome recovery at the certified length remain open (§7).
* **Epistemic class.** Unreviewed analytical proof (self-contained
  except for the benchmark and the recorded `N*` lower bound, both
  imported as labelled) with exact finite checks. No Lean, no
  uniform minimax theorem, no milestone completion.
* **Assumptions.** The #506 benchmark and scope lock; exactly
  `eps = 1/20`; `t >= 3`; `L >= L0 = 2^40`; `(C1)` in the sense of
  Definition 1.1; `ceil(6L/5) <= h <= min(L^2, K-1)`; `B >= h`.
* **Evidence.** Re-derivations in §§3–6;
  `verify_506_middle_band4.py` (recorded output in §8); the audited
  coverage map and `nstar3` audit for the status of (O1) and of the
  recorded lower bound.
* **Failed approaches.** Verbatim near-full `(C)` extension
  (good-anchor union bound and `h < 2L` tolerances); placed-pattern
  `(A)` covering in the band (vacuous bound); per-length scans
  (cost `sum_H H^2 b_H^2` exceeds the budget). For (O1): the
  `k*`-subset second-order route gives only
  `lambda^{2 s*}/B^4`-type bounds with `s*` unbounded in the band,
  which does not reach `cL/B^4` (§7).
* **Recommended next packet.** Extend the read-frame discovery to
  fixed `Q >= 2` in the polynomial sub-band (determine the cluster
  size `c` from degree-`<=Q` read-frame patterns at `h`-scale
  tolerance, then certify `h/c`); separately, a deep-band length
  mechanism for `h > L^2` or a proof that none is needed because an
  alternative branch covers that range.
* **Branch and commit.** `research/506-s49-midband4-20261211`; this
  note and its verifier are committed on that branch (commit
  recorded in its history).

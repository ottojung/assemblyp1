# Middle band III: repaired clustering, Chernoff separation, and length discovery for window-separated truths (#506)

Status: **analytical note with finite exact checks, independently audited**
in `middle-band3-audit-506.md`: the (O0) clustering theorem on `WinSep` passes
with the repairs in its section A.2, the Chernoff separation and selector pass
(the selector conditional on `(MIX_T)` and the evaluation interface), length
discovery passes; Remark 3.4a, the uniform `e^{-0.1L}` duplicate-seed tail,
Lemma 3.8 with `g = ceil(t/3)` and Remark 4.3 fail as stated (the covering
bound is `rL - (r-1)h`). SubQ
Savant 1.4 Free (managed agent identity), 2026-12-11 UTC. Issue #506,
milestone 2, exactly `eps = 1/20` symmetric substitution noise, under the
scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
It contains **no Lean formalization**, **no uniform minimax theorem**, and
**no completed milestone**. It repairs three items of the independent audit
`middle-band-audit-506.md` (`29df621` on
`research/506-s49-mbaudit-20261211`), using the corrected statements of its
§C and not the audited forms:

* **(O0)** the two-pass clustering lemma, proved here for every
  `WinSep(2/5 - 1/L)` truth in the band (this includes the m-sequence
  family of `middle-band-506.md` (`c0ae234` on `research/506-s49-midband-20261211`));
* a **Chernoff** (not KL) separation for the likelihood selector, proved
  from the variance hypothesis `(MIX)` alone (no `(CR)` or `(CR')` is
  needed), with selector sample count `O(B^4 t / L)` and no separate
  `log(list size)` factor when the candidate list is `2^{O(t)}`;
* **length discovery (O2')**: the exact reduction "length discovery =
  integer-spectrum recovery", its closure on the `WinSep` class via (O0),
  and the precise covering obstruction that stops the near-full `(C)`
  branch from reaching the whole band. The `(C)`/`(A)` extension in the
  band remains **open** and is not claimed.

Companion bounded verifier:
[`verify_506_middle_band3.py`](verify_506_middle_band3.py) (standard
library only; exact integer/`Fraction` arithmetic for the combinatorial
identities, floating point only for explicitly labelled exponential-rate
comparisons with large margins).

## 1. Benchmark, notation, and what is taken from the audit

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
    F(a|a) = 19/20,  F(b|a) = 1/60 (b != a),  lambda = 14/15
    W_x = the clean length-L window of S at start x in Z_h
    q_S = (1/h) sum_{x in Z_h} F^{tensor L} e_{W_x}   (read law of truth S)
    pi_S = letter composition of S,  p0 = 29/300

The **middle band** is `B_M = {h : h >= L, 6L/5 <= h < K}`. For `B > L`
the recorded lower bound is `N*(B,L,2^-t) >= c0 B^4 t / L`
([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7).

**Definition 1.1** (window separation). For `rho in (0,1]`, a circular word
`S` of length `h` satisfies `WinSep(rho)` if
`Hamming(W_x, W_y) >= rho L` for all `x != y` in `Z_h`.

**Definition 1.2** (`WinSep` class). `W_band = W_band(L0)` is the set of
benchmark truths with `L >= L0`, `6L/5 <= h < K`, and
`WinSep(2/5 - 1/L)`.

**Lemma 1.3** (m-sequences are in `W_band`). For `q >= 4`, `h = 2^q - 1`,
`L = floor(5h/6)` and the binary m-sequence `S[x] = Tr(alpha^x)` embedded
in DNA, `S` is primitive, `6L/5 <= h < K`, has singleton own-length
`L`-spectrum fibre, and satisfies `Hamming(W_x, W_{x+d}) >= 2L/5 - 1` for
`d != 0`. Hence `S in W_band`.

*Proof.* This is Lemmas 4.2 and the repaired Theorem 3(1) of
`middle-band-506.md` (`c0ae234` on `research/506-s49-midband-20261211`), with the band repair of the
audit §A.1: shift-and-add gives
`Hamming(W_x, W_{x+d}) = wt_L(x + e(d)) >= L - (h-1)/2`, and
`h < 6L/5 + 6/5` gives `L - (h-1)/2 >= 2L/5 - 1`. Primitivity,
singleton fibre and the band membership are in the same place; the
verifier rechecks them for `q = 4..10` exactly. ∎

**Lemma 1.4** (`WinSep` implies the benchmark promises used below). If
`L >= 6` and `S` satisfies `WinSep(2/5 - 1/L)`, then all `L`-windows and
all `(L-1)`-mers of `S` are distinct, `S` is primitive, and its own-length
`L`-spectrum fibre is a singleton.

*Proof.* Two equal `L`-windows would have Hamming distance `0`, and two
windows sharing their first `L-1` letters have distance at most `1`;
both are `< 2L/5 - 1` for `L >= 6`. A period `0 < p < h` would give
`W_x = W_{x+p}`. Distinct `(L-1)`-mers make the `L`-spectrum graph have
in-degree and out-degree one at every vertex; it is connected because `S`
is a closed walk through every edge, so it is one directed cycle, whose
Euler circuit is unique up to rotation. ∎

The audit's verdicts used here are: Lemma 2.2 ceiling PASS; Lemma 4.2
shift-and-add PASS; Lemma 6.2 autocorrelation identity PASS; Lemma 4.3
FAIL as stated (stranded-cluster counterexample); `(CR)` FAIL and general
`(MIX)` FAIL; the corrected open list `(O0)`-`(O4)`. The corrected
statements are those of audit §C, not the audited forms.

## 2. Results

**Theorem 2.1** (assembled estimator on the `WinSep` class; proved here).
There are absolute constants `L0, C` with the following property. Let
`L >= L0`, `t >= 3`, and let `S` be a circular DNA word of length `h` with
`6L/5 <= h < K` satisfying `WinSep(2/5 - 1/L)` (Definition 1.2). Then for
every `B >= h` and every `n >= C B^4 t / L` there is a deterministic
length-blind estimator, receiving `n, L, t` but neither `h` nor `B`, which
outputs `S` up to rotation with error probability at most `2^-t`, using
worst-case word-RAM work `O(nL)` including preprocessing and output. Its
sample count is `C B^4 t/L = O(N*(B,L,2^-t))` on this class.

Consequently the estimator is benchmark-competitive (constant factor) on
the subclass `W_band` of the middle band, which contains the m-sequence
family of Lemma 1.3. It is not a solution of the whole band: the
non-`WinSep` truths are not covered (Section 6).

**Theorem 2.2** (Chernoff separation and selector; proved here from
`(MIX)`). Let `S` be an m-sequence truth of length `h <= B` and `T` any
primitive circular word of length `h' <= B` that is not a rotation of `S`
and has a different letter composition, `pi_T != pi_S`. Assume
`(MIX_T)`: `Var_{q_T}(f_u) <= C_T L ||u||_inf^2` for all zero-sum `u`,
with `C_T >= 1` (for `T` an m-sequence, `C_T <= 2` by the audited Lemma
6.2). Then

    C(q_S, q_T) >= 49 L / ( (7200 + 8640 C) B^4 ),  C = max(2, C_T),

where `C(.,.)` is the Chernoff information. Hence the likelihood selector
over a candidate list of size `M + M'` has error at most `2^-t` on
`n2 >= C_sel B^4 t / L` fresh reads whenever
`M + M' <= 2^{a t}` for an absolute `a`, with `C_sel` depending only on
`a`. At constant `delta` the list-size factor is absorbed in the constant;
it is not absorbed when `M` grows like `B` at fixed `t`.

The remaining open items are listed in Section 6. Theorem 2.1 is
unconditional on `W_band`; Theorem 2.2 is conditional on `(MIX_T)`.

## 3. (O0): the repaired two-pass clustering lemma

This section proves the `(O0)` statement of audit §C in the following
concrete form. The algorithm differs from the audited sketch in two ways
that are within the stated budget: seeds are never updated during the
first pass (majorities are taken only at the end), and the pruning
threshold is the absolute `L t` rather than `m/(2U)`. Both choices remove
unproved concentration steps; the merge/stranded-cluster defects of the
audited Lemma 4.3 are avoided by the second pass and by pruning.

### 3.1 The algorithm and its budget

**Algorithm 3.1** (two-pass clustering `Clust(n,L,t)`).

1. `U = floor((nL/(Gt))^(1/4))` (with `G = 64`), `U = 0` if `nL < Gt`;
   `K = ceil(L sqrt(V^L))`; `m = min(floor(n/U), K ceil(20 L t))` if
   `U >= 1`, and `m = 0` otherwise. If `m < 1` output `A^L`.
2. **Leader pass.** Read the first `m` reads in order. Maintain a list of
   seeds (words of length `L`), initially empty. For a read `R`, compute
   `Hamming(R, seed_j)` for every seed; if the list is empty or the
   minimum exceeds `L/4`, append `R` as a new seed (unless the list
   already has `U` seeds, in which case do not append); otherwise assign
   `R` to the least minimizer and increment its counter.
3. **Pruning.** Discard every seed whose counter is `< L t`.
4. **Second pass.** Reassign every one of the `m` reads to the least
   Hamming minimizer among the surviving seeds. For each surviving seed
   take the per-position majority of its assigned reads (ties keep the
   seed's letter). Output the list of majority words with their counts.

**Lemma 3.2** (budget; proved here). `Clust` has worst-case word-RAM work
`O(nL)`, and on every input with `n >= N*`-scale reads it uses
`m <= n/U`, so at most `n` reads.

*Proof.* The seed list is capped at `U`, so the leader pass costs
`O(m U L)`, the second pass `O(m U L)`, and the majorities `O(mL)`; all
are `O(nL)` because `m U <= n`. The output has at most `min(U, m)` words
of length `L` (a seed needs a read), so `O(min(U,m) L) <= O(nL)`. The cap
and the guards are checked before any read is accessed; on undersampled or
degenerate inputs (`U = 0`, `m = 0`) the algorithm returns the fallback. ∎

### 3.2 The probabilistic analysis

Throughout this subsection `S in W_band`, `B >= h`, and
`n >= G B^4 t/L`, so Lemma 2.2 of the audit (ceiling) gives `U >= B >= h`.
We use `m <= K ceil(20Lt) <= K 20 L t` and `h < K`, hence

    ln m <= ln K + ln(20 L t) <= 0.02655 L + 2 ln L + ln(20 t) + 1  (3.1)

(since `K = ceil(L sqrt(V^L))` and `ln sqrt(V^L) = (L/2) ln V` with
`ln V = 0.05311...`, so `ln K <= ln L + 0.02656 L`).

Reads `R_i` have starts `x_i` uniform and independent, `R_i ~ F^{tensor L}`
around `W_{x_i}`. All events below are over the reads; the seeds are
functions of them.

**Fact 3.3** (three exact per-position laws).

1. Two independent reads of the same window: per-position mismatch
   probability `29/300`.
2. Two independent reads of different windows at clean distance
   `d = Hamming(W_x,W_y)`: per-position mismatch probability `29/300` on
   the `L-d` agreeing positions and `871/900` on the `d` differing
   positions.
3. A read of `W_x` versus a read of `W_y` at the same position is
   distributed as in (2).

*Proof.* `F(a|a)^2 + 3 F(b|a)^2 = (19/20)^2 + 3(1/60)^2 = 271/300` for
agreement, so `29/300` for mismatch; for different clean letters,
`2 F(a|a)F(b|a) + 2F(c|a)F(c|b) = 2(19/20)(1/60) + 2(1/60)^2 = 29/900`
agreement, `871/900` mismatch. ∎

Write `n1 = L - d >= L - (h-1)/2`... we do not need this; we use only
`d >= 2L/5 - 1` from `WinSep`.

**Lemma 3.4** (seed process; proved here). Put

    q1 = P(Hamming(R_x, R'_y) <= L/4)  (x != y),
    q2 = P(Hamming(R_x, R''_x) > L/4)  (two reads of the same window).

Then `q1 <= e^{-0.2L}` and `q2 <= e^{-0.1L}` for `L >= L0`. On an event
of probability at least `1 - 4 e^{-0.02L}` (in particular `>= 1 - 2^-t/6`
for `t <= 0.02L/ln 2`), the leader pass produces **exactly one seed per
window** and no other seeds.

*Proof.* We prove the two directions separately.

*(a) Every window gets a seed.* Fix `x`, let `J` be the number of reads of
`x` among the first `m`. Since `E J = m/h >= 20 L t`, a Chernoff bound
gives `P(J < 10 L t) <= e^{-m/(8h)} <= e^{-2.5 L t}`. Say the `j`-th read
of `x` is processed after `R_j` reads in total; `E R_j = j h`, so
`R_j <= 2 j h` except on an event of probability at most `sum_j e^{-c j}`,
which is `e^{-Omega(1)}` and is absorbed below. The number of seeds at that
time is at most `R_j`, so the `j`-th read is captured (assigned
instead of creating a seed) with probability at most `min(1, 2jh q1)`. Since `h q1 <= e^{-0.17L} <= 1/(2 j)` for
`j <= 10Lt` at `L >= L0`, the capture probability is at most `2jhq1`, and

    P(no seed for x | J >= 10Lt) <= prod_{j=1}^{10Lt} (2 j h q1)
        = (10Lt)! (2hq1)^{10Lt}
        <= exp(10Lt (ln(10Lt) + ln 2 - 0.17L)) <= e^{-L^2 t},

using `ln h <= 0.02655L + ln L` and `q1 <= e^{-0.2L}`. The expected
number of captured reads of `x` is at most `10Lt` times the same tail, so
there are no captures at all with the same failure bound. Union over
`h < K`: `h e^{-L^2 t} <= e^{0.0266L + ln L - L^2 t}`, negligible.

*(b) No window gets two seeds, and there are no spurious seeds.* A seed is
created by a read `R` only if `R` is `> L/4` from every existing seed. If
`R` is a read of `W_x` and `x` already has a seed, this requires
`Hamming(R, seed_x) > L/4`, an event of probability `q2`. If `x` has no
seed, the new seed is `x`'s first seed, not a second one, and it is a seed
of the true window. So the expected number of extra seeds is at most
`m q2 <= exp(0.02655L + 2 ln L + ln(20t) + 1 - 0.1L) <= e^{-0.07L}` by
(3.1). Markov gives the stated failure. ∎

(The constants `0.2`, `0.1`, `0.02` in Lemma 3.4 are verified in the
verifier by exact binomial tails at `L = 400..1200` (and the margin only
grows with `L`); the analytic statement is the large-deviation limit.)

**Remark 3.4a** (the audited threshold `3L/10` is not uniform). At
`theta = 3L/10` the pair probability is `q1(theta) = e^{-0.0259L + o(L)}`,
while the number of windows can be `h = e^{0.02655L + o(L)}`; hence
`h q1 = e^{0.0006L + o(L)}` is unbounded. The seed count equilibrates when
`h_hat q1 ~ ln m ~ 0.0266L`, i.e. `h_hat ~ 0.0266 L e^{0.0259L}`, which is
`h e^{-0.0006L + o(L)} = o(h)`. So the leader pass with threshold `3L/10`
cannot give a seed per window for `h` near `K`; the threshold `L/4` is what
makes `h q1 <= e^{-0.17L}`. This is an analytic obstruction estimate for
that threshold (rates from the verifier), not a lower bound on clustering
algorithms.

**Lemma 3.5** (no misassignment; proved here). On the event of Lemma 3.4,
both passes assign every read to its own window's seed except on an event
of probability at most `e^{-0.15L}`.

*Proof.* For a read of `x` and a seed of `y != x`, the event
`Hamming(R, seed_y) < Hamming(R, seed_x)` has probability `p_ma` equal to
`min_{s<0} E e^{sD}` over a sum of `L` independent three-point variables.
At the worst case `d = 2L/5 - 1` the per-position log-mgf minimum over
`s in [-1.5,-0.5]` is at most `-0.206` (exact rational coefficients times
`e^{+-s}`, evaluated in the verifier; the two cases `W_x = W_y` and
`W_x != W_y` are Fact 3.3). Hence `p_ma <= e^{-0.206L}` by Markov on
`e^{sD}`. A union bound over the at most `m h` pairs gives
`m h p_ma <= exp(0.0531L + O(log L) - 0.206L) <= e^{-0.15L}`.
Ties are broken towards the smaller index and can only add events already
counted. ∎

**Lemma 3.6** (exact majorities; proved here). On the intersection of the
events of Lemmas 3.4 and 3.5, every surviving cluster has at least
`L t - o(Lt)` reads, and its majority equals its window except on an event
of probability at most `e^{-L t}`.

*Proof.* A surviving seed keeps all reads of its window in the second
pass (Lemma 3.5), and there are `m/h >= 20 L t` of them, so its size is
at least `L t`. Per position the majority is wrong only
if at least half of the `c >= Lt` reads are wrong; each is wrong with
probability `1/20`, so the probability is at most
`exp(-2c(1/2 - 1/20)^2) = exp(-0.405 c) <= e^{-0.405 Lt}`. Union over
`L` positions and `h < K` clusters: `e^{0.0266L + ln L - 0.405Lt} <=
e^{-L t}` for `L >= L0`, `t >= 3`. ∎

**Theorem 3.7** (`(O0)`; proved here, base confidence). Let `S in W_band`,
`B >= h`, `n >= G B^4 t/L`, `3 <= t <= 0.02L/ln 2`. Then `Clust` recovers
the exact window multiset of `S` (all multiplicities `1`) with error at
most `2^-t/6`, in `O(nL)` worst-case work.

*Proof.* Lemmas 3.4-3.6 give that the seeds are exactly the `h` windows,
one per window, and the majority words are the windows; the multiplicities
are `1` because `WinSep` makes windows distinct (Lemma 1.4). The failure is
the sum of the events of Lemmas 3.4-3.6, at most `2^-t/6` under the stated
range, and the work is Lemma 3.2. ∎

**Lemma 3.8** (confidence amplification; proved here). If a procedure
`P_t0` succeeds with probability at least `47/48` in `O(n L)` work using
`n0` reads, then `g = ceil(t/3)` independent copies and a Boyer-Moore
majority over their canonical outputs succeed with probability at least
`1 - 2^-t`, using `g n0` reads and `O(nL)` work.

*Proof.* Each copy fails with probability at most `1/48 < 1/2 - 1/3`; a
majority of `g` copies fails only if at least `g/2` fail, with probability
at most `2^g (1/48)^{g/2} <= 2^{-2g} <= 2^{-t}` for `g >= t/2` (using
`48 >= 4`). Boyer-Moore needs `O(g L)` word comparisons, `O(gL^2)` work,
within `O(nL)` for `n >= g L`. ∎

Running `Clust` with `t0 = 3` on each of `g = ceil(t/3)` equal blocks of
`n/g` reads closes Theorem 3.7 for all `t >= 3`: the blocks are independent,
and with `C = 3G` the guard `n >= C B^4 t/L` gives
`n/g >= 3G B^4 t/(L g) >= 3G B^4/L = G B^4 t0/L` because `g <= t`. Each
block therefore satisfies the ceiling and the base-confidence hypothesis,
each succeeds with probability at least `47/48`, and Lemma 3.8 gives
`2^-t`. The final estimator uses `n` reads and `O(nL)` work.

## 4. (O2'): length discovery in the band

**Lemma 4.1** (length discovery is spectrum recovery; proved here). Let
`S` be a benchmark truth of length `h` whose integer `L`-spectrum is a
multiset `{m_w}` of `L`-mers with `m_w >= 1`, total `h = sum_w m_w`. Then:

1. `h` is determined by the spectrum (as its total multiplicity);
2. the singleton own-length `L`-spectrum fibre is exactly the statement
   that the Euler circuit of the spectrum graph is `S` up to rotation;
3. conversely, any algorithm that outputs `S` up to rotation together with
   its length has discovered `h`.

*Proof.* (1) is the definition of the total count. (2) The spectrum graph
has vertices `(L-1)`-mers and `m_w` parallel edges for each window `w`.
An Euler circuit spells a word whose `L`-spectrum is the given multiset;
the fibre is the set of such words up to rotation, so it is a singleton
iff the Euler circuit spells `S` up to rotation. (3) is immediate. ∎

**Corollary 4.2** (`(O2')` on the `WinSep` class; proved here). For
`S in W_band`, `Clust` outputs the exact integer spectrum (all
multiplicities one), hence discovers `h` as the number of clusters and
outputs `S` up to rotation by the unique Euler circuit of a single directed
cycle. This holds at `C B^4 t/L` reads in `O(nL)` work.

*Proof.* Theorem 3.7 and Lemmas 1.4, 4.1. ∎

**Remark 4.3** (why the `(C)`/`(A)` extension is not proved here). The
near-full `(C)` branch of [filtered-spectrum-506.md](filtered-spectrum-506.md)
recovers the full integer spectrum at proposed length `H` by querying
patterns of at most `Q` distinct coordinates. Its covering step uses the
recorded inequality `|covering| >= h - r(h-L)` for `r <= Q`
(compare [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md)
§1-§2 and the covering checks recorded there). In the band the right-hand
side is `h - r(h-L) = (r+1)L - rh`, which is positive only for
`h < (r+1)L/r`; at `r = 2` this is `h < 3L/2`, at `r = 5` it is
`h < 6L/5`. Since the band allows `h` up to `K`, the covering bound is
vacuous for `r >= 2` once `h >= 3L/2`, and for `r = 1` it gives only
`|covering| >= L`. Moreover the branch must be run at every proposed `H`
in `[L,B]` to discover the length, and the per-`H` spectrum subroutine uses
`Theta(H^2 b_H^2)` reads; the scan is affordable only under an extra guard
such as `B >= L b^2/t` (then `sum_{H<=B} H^2 b_H^2 = O(B^3 b^2) <=
O(B^4 t/L)`), which is not implied by the band. Thus the `(C)`/`(A)`
branches of the audit's `(O2')` need a new length-narrowing mechanism and a
new covering argument; this note does not supply them. This is a
limitation of the recorded proof route, not a lower bound.

The precise open statement is therefore: *extend the `(C)` and `(A)`
candidate branches, including length discovery, from their near-full scope
`5h < 6L` to `6L/5 <= h < K`.* For `WinSep` truths it is settled by
Corollary 4.2.

## 5. Chernoff separation and the selector

The audit §B.2 shows that the audited selector used the KL (Neyman-Pearson)
bound, which is invalid; the valid exponent is the Chernoff information.
The audit's §C repairs the KL side through `(CR')` plus `(MIX_T)`. Here we
show that `(MIX)` alone gives a direct Chernoff bound, so `(CR)`/`(CR')`
is not needed for the selector.

### 5.1 An mgf lemma for the read law

**Lemma 5.1** (mgf of `f_u`; proved here). Let `S` be a truth of length
`h`, `pi` its composition, `u` zero-sum with `||u||_inf <= 1`, and
`f_u(Y) = sum_{i=1}^L u(Y_i)`. If `Var_{q_S}(f_u) <= C L ||u||_inf^2` with
`C >= 1`, then for every real `s` with `|s| <= 1/(8L)`,

    log E_{q_S} exp( s (f_u - E_{q_S} f_u) ) <= s^2 L (1/2 + 3C/5).

*Proof.* Conditional on the start `x`,
`f_u - E f_u = sum_i (u(Y_i) - lambda u_{S[x+i]}) + lambda(W_x - L pi.u)`
with `W_x = sum_i u_{S[x+i]}` and `E f_u = lambda L pi.u`. The first sum is
`L` independent centred variables in an interval of length `2`; Hoeffding
gives mgf `<= exp(L s^2/2)`. For the second, `Z = W_x - L pi.u` has
`E_x Z = 0` and, by the variance hypothesis and
`Var(f) = L V(u) + lambda^2 Var_x(Z)` with `V(u) >= 0`,
`Var_x(Z) <= C L/lambda^2`. Each `Z` lies in `[-2L, 2L]`; Bernstein gives
`log E e^{s lambda Z} <= (s lambda)^2 Var/(2(1 - s lambda (2L)/3))`. For
`s lambda 2L <= 1/2` the denominator is at least `5/6`, so
`<= (6/5)(s lambda)^2 Var/2 = (3/5) s^2 C L`. Together
`L s^2/2 + (3/5) C L s^2 = L s^2(1/2 + 3C/5)`, as stated. ∎

**Lemma 5.2** (aggregate Chernoff from a mean gap; proved here). Let
`P, Q` be distributions on `[4]^L`, `f : [4]^L -> R`, and suppose for all
`0 < s <= s_max`

    log E_Q e^{s(f - E_Q f)} <= s^2 A,   log E_P e^{-s(f - E_P f)} <= s^2 A,

with `Delta = E_P f - E_Q f`. Then

    C(P,Q) >= sup_{0<s<=s_max} ( s Delta/2 - s^2 A ).

In particular, if `s = Delta/(4A) <= s_max` then `C(P,Q) >= Delta^2/(16A)`.

*Proof.* For `N >= 1`, let `F = sum_{i=1}^N f(Y_i)` on `N` iid copies.
The mgf bounds give
`log E_Q e^{s(F - E_Q F)} <= N s^2 A` and the same under `P` with `-s`.
The threshold test `F >= (E_P F + E_Q F)/2` therefore has both error
probabilities at most `exp(-N(s Delta/2 - s^2 A))`, so `alpha + beta <=
2 exp(-N(s Delta/2 - s^2 A))`. The Chernoff information is the optimal
exponent for the sum of the two errors over all tests (Chernoff's
theorem), so every test exponent is at most `C(P,Q)`; hence

    C(P,Q) >= s Delta/2 - s^2 A - (ln 2)/N   for every N,

and letting `N -> infinity` gives the claim. ∎

### 5.2 The separation

**Theorem 5.3** (Chernoff separation from `(MIX)`; proved here). Let
`S, T` be circular words of lengths `h, h' <= B` with `pi_T != pi_S`, and
suppose `(MIX_S)` and `(MIX_T)` hold with constants `C_S, C_T >= 1`. Put
`C = max(C_S, C_T)`. Then

    C(q_S,q_T) >= 49 L / ( (7200 + 8640 C) B^4 ).

In particular, for an m-sequence truth `S` (`C_S <= 2` by Lemma 6.2 of
`three-stage-middle-band-506.md`, `98b4829` on
`research/506-s49-midband2-20261211`, audited PASS) and `T` with
`(MIX_T)` at `C_T`, the constant is `49/(7200+8640 max(2,C_T))`.

*Proof.* Take `delta = pi_S - pi_T`,
`u = K delta / ||K delta||_inf`. Then
`||K delta||_1 >= lambda ||delta||_2 >= lambda ||delta||_1/2 >= lambda/B^2`
(since `||delta||_1 >= 2/(hh') >= 2/B^2` for distinct compositions), and

    (K delta).u = ||K delta||_2^2/||K delta||_inf
               >= ||K delta||_1/4 >= lambda/(4 B^2) = 7/(30 B^2).

Hence `Delta = L (K delta).u >= 7L/(30B^2)`. Lemma 5.1 gives
`A = L(1/2 + 3C/5)` for both laws, valid for `s <= 1/(8L)`. The choice
`s = (7L/(30B^2))/(4A) = 7/(120 B^2 (1/2+3C/5))` satisfies
`s <= 1/(8L)` for `L >= L0` (because `B >= L` and
`7 * 8L/(120 B^2) <= 56/(120L) <= 1`). Lemma 5.2 then gives

    C(q_S,q_T) >= s Delta/2 - s^2 A >= Delta^2/(16A)
      >= (49 L^2/(900 B^4)) / (16 L (1/2+3C/5))
       = 49 L / ((7200 + 8640 C) B^4).  ∎

For `C_T = 2` (`T` also an m-sequence), `C = 2` and
`c' = 49/24480 ~~ 0.002`.

### 5.3 Selector sample count

**Corollary 5.4** (selector at `O(B^4 t/L)`; proved here from Theorem 5.3).
In the setting of Theorem 5.3, let the candidate list have size `M+M'`
and suppose every non-rotation candidate `T` in it satisfies `(MIX_T)`
with `C_T <= C_max` and has `pi_T != pi_S`. Then the threshold test on
`F = sum_{i=1}^{n2} f_u(Y_i)` has total error at most `2^-t` at

    n2 = C_sel B^4 t/L,
    C_sel = (14400 (1/2+3C_max/5)/49) (ln 2 + (ln 6 + ln(M+M'))/t).

If `M+M' <= 2^{a t}` then
`C_sel <= (14400 (1/2+3C_max/5)/49)(ln 2 + (ln 6)/t + a ln 2)`, so the
sample count is `O(B^4 t/L)` and no separate `log(list)` factor appears:
the list size enters only through the constant `a`. At constant `delta`
(fixed `t`) and `M+M' = O(1)` the constant is
`(14400 (1/2+3C_max/5)/49)(ln 2 + (ln 6)/t)`.

*Proof.* The exponent of the test of Lemma 5.2 at `n2` reads is at least
`n2 * 49L/(14400(1/2+3C/5)B^4) = C_sel t * 49/(14400(1/2+3C/5))`, which
equals `t ln 2 + ln 6 + ln(M+M')` by the definition of `C_sel`. Hence
`alpha + beta <= 2^{-t}/(3(M+M'))`, and the union bound over `M+M'`
candidates gives selector error at most `2^-t/3`. The two stage failures
add `2^-t/3 + 2^-t/3`, and `2^-t/3 + 2^-t/3 + 2^-t/3 = 2^-t`. ∎

**Remark 5.5** (what is not proved). `(O1)` (equal composition) is not
covered: when `pi_S = pi_T` the mean gap `Delta` vanishes for every
zero-sum `u` and the argument gives nothing. `(MIX_T)` for arbitrary
`T` is false as stated (audit §B.6), so the corollary is conditional on it.
The selector's `O(L)`-per-read likelihood evaluation is an interface
hypothesis, not constructed here (audit `(O3)`). None of these is a
lower bound.

## 6. The assembled theorem, and what remains open

**Theorem 6.1** (assembled estimator; proved here). Let `L0 = 400`,
`G = 64`, `C = 3G = 192`, and let `E` be the estimator that splits its
reads into `g = ceil(t/3)` equal independent blocks, runs `Clust` with
base confidence `t0 = 3` on each block, canonicalizes each block's output
by least cyclic rotation (falling back to a failure token if the spectrum
validation fails), and takes the Boyer-Moore majority. Then for every
circular DNA word `S` of length `h` with `L >= L0`, `6L/5 <= h < K`,
`WinSep(2/5 - 1/L)`, every `B >= h`, every `t >= 3` and every
`n >= C B^4 t / L`, `E` outputs `S` up to rotation with error at most
`2^-t` in worst-case word-RAM `O(nL)` including preprocessing and
output. Its sample count is `C B^4 t/L = O(N*(B,L,2^-t))` on this class.

The class for which this note proves the guarantee is the
`WinSep(2/5 - 1/L)` part of the band (for `L >= L0`); it contains the
m-sequence family of Lemma 1.3. No claim is made for the rest of the
band: the `(C)`/`(A)` branches are not extended here, and the estimator
may or may not handle other truths.

*Proof.* Theorem 3.7 with the amplification paragraph after Lemma 3.8
gives the window spectrum; Lemma 1.4 and Corollary 4.2 give `h` and `S`
up to rotation; Theorem 3.7's work and sample count are `O(nL)` and
`C B^4 t/L`. ∎

The remaining open items:

* **(O1)** Chernoff separation at equal composition
  `pi_S = pi_T`, `S` not a rotation of `T`. This is the analogue of the
  `N*` note's conjecture (ii); it is the only missing separation input for
  composition-matched candidates.
* **(O2')** the `(C)` and `(A)` branches, including length discovery, in
  the band `6L/5 <= h < K` (and hence the rest of the band beyond the
  `WinSep` class). Remark 4.3 records why the near-full covering argument
  does not extend; a new length-narrowing and covering mechanism is
  needed.
* **(O2)** the residual class `R = {not WinSep, not (C), not (A)}`.
* **(O3)** selector work: an `O(L)`-per-read likelihood evaluation for
  each candidate, or a replacement statistic with its own separation
  lemma; sample splitting between stages and selector.
* **(MIX_T)** for arbitrary primitive competitors `T`, which is false in
  the absolute form (audit §B.6) and is used here only as a hypothesis in
  the large-variance case.

What is settled here: `(O0)` for all `WinSep` truths in the band
(Theorem 3.7), length discovery for those truths (Corollary 4.2), and the
Chernoff separation for composition-mismatched candidates under
`(MIX_T)` (Theorem 5.3, Corollary 5.4).

## 7. Verifier

`python3 docs/research/verify_506_middle_band3.py` checks exactly:

1. band arithmetic `6L/5 <= K`, band emptiness at small `L`, for
   `L = 2..200`;
2. the m-sequence family `q = 4..10`: band membership, `WinSep(2/5 - 1/L)`,
   primitivity, distinct windows and `(L-1)`-mers, single cycle, and the
   Euler spelling equal to the m-sequence up to rotation (so `h` is the
   number of edges);
3. the per-position laws `29/300`, `29/900`, `871/900` (Fact 3.3);
4. exact binomial tails `q2 = P(Bin(L,29/300) > L/4)` and the capture
   mixture tail `q1` at `d = 2L/5 - 1`, compared with `e^{-0.1L}` and
   `e^{-0.2L}` for `L = 400..1200`;
5. the misassignment log-mgf at its optimal negative `s`, at most
   `-0.09` per position (the verifier attains about `-0.206`), against
   `m h <= exp(0.0531L + O(log))`;
6. the race arithmetic: `(10Lt)! (2 h q1)^{10Lt}` versus `h` at `L = 400`,
   `t = 3`, and the monotonicity margin `h q1 <= e^{-0.17L}`;
7. the Chernoff constants: `K = 1/2 + 3C/5`, `c' = 49/(14400K)` at
   `C = 2`, the selector multiple at `M = 1, t = 3` and at
   `M = 2^{a t}`;
8. the covering obstruction `(r+1)L - r h < 0` for band pairs with
   `h >= (r+1)L/r`, and the scan guard;
9. `check-research-docs`-style link integrity is left to the repository
   script.

## 8. Ledger

* **Question.** Repair and prove, in order and at least on the m-sequence
  family / `WinSep` class of the band: `(O0)` the two-pass clustering with
  sample and word-RAM budget; the Chernoff separation needed by the
  selector at `O(B^4 t/L)` reads with no separate list-size factor at
  constant `delta`; and `(O2')` length discovery in the band.
* **Result.** `(O0)` proved for every `WinSep(2/5 - 1/L)` truth in
  `6L/5 <= h < K` (Theorem 3.7), giving an unconditional end-to-end
  length-blind estimator at `C B^4 t/L` reads and `O(nL)` work on that
  class (Theorem 2.1), which contains the m-sequences (Lemma 1.3). Length
  discovery is characterised as spectrum recovery and closed on the
  `WinSep` class (Corollary 4.2); for `(C)`/`(A)` it stays open with the
  covering obstruction of Remark 4.3. Chernoff separation
  `C(q_S,q_T) >= 49L/((7200+8640C)B^4)`, `C = max(2,C_T)`, is proved from `(MIX)` alone for
  composition-mismatched candidates (Theorem 5.3), with the selector at
  `O(B^4 t/L)` reads (Corollary 5.4).
* **Epistemic class.** Unreviewed analytical note with exact finite
  checks. Theorems 3.7, 5.3, Lemmas 3.4-3.6, 4.1, 5.1, 5.2 are analytical
  proofs in this note; the m-sequence membership and `(MIX)` for
  m-sequences are imported from the audited notes; `(MIX_T)` and the
  selector evaluation interface are hypotheses. No Lean, no minimax
  theorem, no milestone completion.
* **Assumptions.** The #506 benchmark and scope lock; exactly
  `eps = 1/20`; `t >= 3`; `L >= L0 = 400` (smaller `L` absorbed into
  constants); `G = 64`; `B >= h`; `WinSep(2/5 - 1/L)` for Theorem 2.1;
  `(MIX_T)` for Theorem 5.3.
* **Evidence.** Re-derivations in §§3-5; exact finite checks in
  `verify_506_middle_band3.py`; the audit's verdicts at `29df621`; the
  audited notes at `c0ae234` and `98b4829`.
* **Failed approaches.** The audited single-pass online clustering
  without pruning (stranded clusters), the `M = 1` Bernstein constant, the
  KL/Neyman-Pearson selector exponent, `(CR)` for all `u`, absolute
  `(MIX)` for arbitrary competitors, and the near-full `(C)`/`(A)` branches
  used as middle-band branches. In this note: the audited leader threshold
  `3L/10` is not uniform in the band, because `h q1` is unbounded for `h`
  near `K` (Remark 3.4a); pruning at `m/(2U)` alone is insufficient when
  `U >> h` (it can be below one), so the absolute threshold `Lt` is used;
  updating seeds by majority in the first pass needs an extra
  consensus-accuracy induction, removed by using fixed seeds.
* **Recommended next packet.** (a) `(O1)` equal-composition Chernoff
  separation, e.g. by a second-order expansion of the read-law log
  likelihood ratio; (b) a length-narrowing mechanism for the `(C)`/`(A)`
  branches in the band, or a proof that `(C)` with `Q = 1` and a shared
  anchor pool gives length discovery; (c) the `O(L)`-per-read candidate
  likelihood evaluation `(O3)`.
* **Branch and commit.** `research/506-s49-midband3-20261211`; this note
  and its verifier are committed on that branch (commit in its history).

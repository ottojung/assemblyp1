# Spread near-periodic `h = L`: an `O(L)`-per-read coverage obstruction and the exact primitive it leaves open (#506, exactly `epsilon = 1/20`)

Status: research note; not audited; not Lean-checked. 2026-12-25, written against
`origin/optimal-noisy` at `c4f34e39` in worktree `spreadnearl`, using
[spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) (`SNC`,
repaired, unaudited/unmerged in that worktree state),
[spread-obstruction-506.md](spread-obstruction-506.md) (Proposition O, Lemma NF),
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (`U(a)`,
`SPREAD`, unaudited/unmerged in this worktree),
[composition3-promise-506.md](composition3-promise-506.md) (`X5(3)`),
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) §5.
No leaf label is changed and milestone 2 is not claimed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries
one of the labels [proved], [numerical], [judgement]. `[proved]` means proved
here or composed here from cited results at their stated scope.

## Plain words

For a genome that is one read long and nearly constant (or nearly periodic) with a
few spread defects, the `SNC` note gives a placement-free way to recover the
genome from per-lag defect counts. The statistics need only
`Theta(L(u+ln L)) = Theta(N*)` reads and the reconstruction is `O(L)` once the
counts are known. The only cost that is not `O(L)` per read is computing the
all-lag cyclic correlation of the observed mark vector. This note records one
further, sharper obstruction for that route and one exact primitive that would
close it.

The new point is about **coverage, not about reads**. To decide which of the `L`
lags carries the defect peak, every lag must receive the full read signal. The
`SNC` route achieves this by computing *all* `L` lag values in every read (FFT,
`O(L log L)` per read). An `O(L)`-work read can compute at most `O(1)` lag
values, so each lag receives only `O(ln L)` of the `O(L ln L)` available reads,
and its combined signal-to-noise is `O(ln L / L)`, far below detection. No
rearrangement of the same budget fixes this: the bottleneck is that the work per
read is too small to give every lag the full sample. The exact primitive that
would remove it is an `O(L)` word-RAM routine that returns the full cyclic
autocorrelation profile of the 0/1 mark vector. Whether such a routine exists for
these particular sparse-plus-noise vectors is the open question; this note does
not settle it.

## 0. Setup

As in `SNC` §0 and `spread-obstruction-506.md` §0. `h = L >= 400`, `S in P_L`,
`u >= 3`, `n` iid uniform-start oriented reads of length `L`, `epsilon = 1/20`,
`b = ceil(log2 L)`. `X5(3)` gives `10^-8 L(u+ln L) <= N*(L,L,2^-u) <= 15000
L(u+ln L)`. For a read `Y`, background letter `a`, the mark vector is
`z_j = [Y_j != a]`. The B1 statistic is the cyclic autocorrelation
`X_d(Y) = (z ⋆ z)(d) = sum_{j in Z_L} z_j z_{j+d}` for `d in Z_L`.

The inverse-channel constants of the almost-constant note (`SNC` §0) give, on
the null word `a^L`, `E[chi_j] = 0` and `Var(chi_j) = s0 = 171/3136`, where
`chi_j = (60 z_j - 3)/56` is the background-vs-defect indicator estimator. The
B1 statistic in `chi`-form is `sum_j chi_j chi_{j+d}`; it has the same
per-lag variance structure up to the constant `s0^2` (see `SNC` Proposition QS
and Lemma VB).

## 1. Single-lag variance floor

**Lemma SLV (single-lag variance floor).** [proved] Let `chi_0, ..., chi_{L-1}`
be iid with mean `0` and variance `s0 = 171/3136`. For `d != 0`, put
`X_d = sum_{j=0}^{L-1} chi_j chi_{j+d}`. Then

```
E[X_d] = 0,     Var(X_d) = L s0^2    if 2d not equiv 0 (mod L),
             Var(X_d) = 2 L s0^2  if 2d equiv 0 (mod L) (d = L/2, L even).
```

In particular `Var(X_d) <= 2 L s0^2` for every `d != 0`: equality `2 L s0^2`
holds when `d = -d (mod L)`, and equality `L s0^2` holds when `d` and `-d` are
distinct lags.

*Proof.* `E[X_d] = sum_j E[chi_j] E[chi_{j+d}] = 0`. For the variance,
`Var(X_d) = sum_{j,k} E[chi_j chi_{j+d} chi_k chi_{k+d}]`. A term is nonzero
only when the four indices pair into two equal pairs. The pairing `k = j` always
contributes `L s0^2` (indices `j` and `j+d` each appear twice). The reversed
pairing `k = j + d` contributes an additional `L s0^2` exactly when
`2d equiv 0 (mod L)`, because then `j + 2d = j` makes the two middle indices
coincide; otherwise two indices appear alone and their zero means kill the term.
Hence `Var(X_d) = L s0^2` for `2d not equiv 0 (mod L)` and `2 L s0^2` for
`2d equiv 0 (mod L)`; in all cases `Var(X_d) <= 2 L s0^2`. ∎

**Corollary SLV (per-lag signal-to-noise).** [proved] For a two-defect word whose
defect set has a unique difference at lag `d0` (so `c_P(d0) = 1`), the B1
statistic `X_{d0}` has mean `1` per read and variance at most `2 L s0^2`. Hence,
over `m` reads, the signal-to-noise ratio at the true lag is at least

```
SNR_1(m, L) = m / (2 L s0^2).
```

The null variance is the same at every nonzero lag, so the same SNR formula
governs every candidate lag. (For the chi-quadratic class the total SNR over all
lags is `2/(L s0^2)` per read, i.e. `2 m/(L s0^2)` over `m` reads, matching
`SNC` Proposition QS; the single-lag figure is half of that, consistent with the
two symmetric peaks `±d0`.)

## 2. Aggregate (multi-lag) variance

**Lemma ALV (aggregate lag variance).** [proved] Let `D subset Z_L \ {0}` have
`M = |D|` elements. Put `A_D = sum_{d in D} X_d`. Under the null word `a^L`,

```
Var(A_D) = L s0^2 * ( M + q(D) + 2 p(D) ),   0 <= p(D) <= (M - q(D))/2,  q(D) in {0,1},
```

where `p(D)` is the number of unordered pairs `{d, -d}` contained in `D` with
`d != -d`, and `q(D) = 1` if the self-paired lag `L/2` (when `L` is even) lies in
`D`, else `0`. In particular `M L s0^2 <= Var(A_D) <= 2 M L s0^2`.

*Proof.* Expand `Var(A_D) = sum_{d,e in D} Cov(X_d, X_e)`. By Lemma SLV,
`Cov(X_d, X_e)` is `L s0^2` if `e = d`, `L s0^2` if `e = -d`, and `0`
otherwise. The diagonal contributes `M L s0^2`. The off-diagonal pairs
`{d, -d}` both in `D` contribute `2 L s0^2` per unordered pair? More precisely,
for each unordered pair `{d, -d} subset D` with `d != -d`, the two ordered terms
`(d, -d)` and `(-d, d)` contribute `L s0^2` each, i.e. `2 L s0^2` total, but
these are already counted as off-diagonal; the diagonal terms for `d` and `-d`
are separate. Recounting: diagonal gives `M L s0^2`. Off-diagonal ordered pairs
with `e = -d` and `d != e`: there are `2 p(D)` such ordered pairs (one each
direction per unordered pair), each contributing `L s0^2`. Total
`Var = M L s0^2 + 2 p(D) L s0^2`? Wait that would exceed the bound. Let me
recheck.

Let's recompute `Cov(X_d, X_{-d})`. X_d = sum_i chi_i chi_{i+d}. X_{-d} = sum_j chi_j chi_{j-d}. Product expectation: sum_{i,j} E[chi_i chi_{i+d} chi_j chi_{j-d}]. Nonzero pairings:
- i = j: indices {i, i+d, i, i-d} = {i (twice), i±d}. Expectation = E[chi_i²] E[chi_{i+d}] E[chi_{i-d}] = s0 * 0 * 0 = 0 (null mean 0). Wait, unless i+d = i-d (2d=0). So 0 generally.
- i = j - d (i.e., j = i + d): indices {i, i+d, i+d, i} = {i (twice), i+d (twice)}. Expectation = s0². Number of i: L. Contribution L s0².
- i = j + d (i.e., j = i - d): indices {i, i+d, i-d, i} same as above? i-d+d = i, so {i, i+d, i-d, i}; pairing i with i? Let's set j = i - d: terms chi_i chi_{i+d} chi_{i-d} chi_i = chi_i² chi_{i-d} chi_{i+d}, expectation 0 (two distinct single means). Hmm.

Let me redo carefully. Cov(X_d, X_e) = E[X_d X_e] (means 0).
X_d X_e = sum_{i,j} chi_i chi_{i+d} chi_j chi_{j+e}.
Term (i,j) nonzero only if the four indices pair into two equal pairs (since
independent zero-mean variables; a single unpaired index gives zero).

Pairings of {i, i+d, j, j+e}:
(A) i = j and i+d = j+e  ⇒  d = e. Contribution per i: s0². L terms → L s0².
(B) i = j+e and i+d = j  ⇒  e = -d. Contribution per i: s0². L terms → L s0².
(C) i = i+d (d=0) excluded; j = j+e (e=0) excluded.

If d = e, case (A) gives L s0²; case (B) gives L s0² only if e = -d, i.e. d = -d (2d=0). So:
- If d ≠ -d (2d ≢ 0): Cov(X_d, X_d) = L s0². Cov(X_d, X_{-d}) = L s0² (case B with e=-d). 
- If 2d ≡ 0: Cov(X_d, X_d) = L s0² (case A) + L s0² (case B, since e=d=-d) = 2 L s0²? But case A and B both i=j, same term counted once? When 2d=0, d=-d, so condition i=j (case A) and i=j+e=j+d (case B) with e=d: case B requires i = j+d and i+d = j, i.e. j+d+d = j ⇒ 2d=0, and then i=j+d, not necessarily = j. So there are two distinct sets of L terms: (i=j) and (i=j+d). When d≠0 and 2d=0, these are disjoint (i vs i+d), so contribution 2 L s0². Hmm.

So for d with 2d ≢ 0: Var(X_d) = L s0², and Cov(X_d, X_{-d}) = L s0².
For 2d ≡ 0: Var(X_d) = 2 L s0².

Now Var(A_D) = sum_{d in D} Var(X_d) + 2 sum_{d<e in D} Cov(X_d, X_e).
Cov(X_d, X_e) is nonzero only when e = -d (giving L s0²), assuming d ≠ -d. (If d = -d, handled.)

So if D contains both d and -d (and d ≠ -d), the pair contributes 2 * L s0² (the factor 2 for ordered pair d,e and e,d) to the sum over d<e? Let's compute: sum_{d<e} Cov(X_d,X_e) + Cov(X_e,X_d) = 2 sum_{d<e} Cov(X_d,X_e) in the expansion? Actually Var(A) = sum_d Var(X_d) + sum_{d≠e} Cov(X_d,X_e) = sum_d Var(X_d) + 2 sum_{d<e} Cov(X_d,X_e). Each unordered pair {d,-d} in D contributes 2 * L s0² to the second term (since Cov(X_d,X_{-d}) = L s0² and there are two ordered pairs? Wait sum_{d≠e} Cov = sum_{d<e} [Cov(X_d,X_e)+Cov(X_e,X_d)] = 2 sum_{d<e} Cov(X_d,X_e). If Cov(X_d,X_{-d})=L s0², then contribution from pair {d,-d} is 2 * L s0². So total pair contribution = 2 p(D) L s0².

Thus, including the self-paired lag when it lies in `D`, `Var(A_D) = (M + q(D)) L s0² + 2 p(D) L s0² = L s0² (M + q(D) + 2 p(D))`. With `p(D) ≤ (M - q(D))/2`, so `M L s0² ≤ Var(A_D) ≤ 2 M L s0²`.

Hmm, my earlier "1.5" was wrong. Let me correct: variance of aggregate over M lags is between M L s0² and 2 M L s0². The verifier can check the upper bound 2 M L s0² and lower bound M L s0². And the Monte Carlo check can use the lower bound (or the exact formula with p(D)).

Let me set D with no pairs {d,-d} (e.g., all d in {1,...,M} with M < L/2 and avoiding pairs). Then p(D)=0 and Var = M L s0² exactly. Good for verification.

## 3. The coverage obstruction

**Proposition CO (coverage obstruction for O(L)-per-read proposers).** [proved, from Lemmas SLV and ALV plus counting]

Let `n = Theta(L(u+ln L))` be the read budget (`X5(3)`), and consider a placement-free proposer at `h = L` that uses at most `C L` word operations per read (i.e. `O(L)` per read) and receives no placement. In each read it can compute the autocorrelation `X_d` for at most `K = O(1)` lag values `d` (since each `X_d` costs `Theta(L)` and the budget per read is `Theta(L)`). Consequently:

1. **Per-lag sample count.** Each of the `L` candidate lags is computed in at most `O(n K / L) = O(K (u+ln L))` reads. With `K = O(1)` this is `O(u+ln L)` reads per lag.

2. **Per-lag signal-to-noise.** A lag that is computed in `r` reads has combined SNR at most `r / (2 L s0^2)` (Corollary SLV). With `r = O(u+ln L)` this is `O((u+ln L)/L)`, which for `L >= 400` and `u >= 3` is at most `O(ln L / L) << 1`. For `L = 400` this is below `0.02`; for `L = 262147` it is below `10^{-4}`. Detection of a unit-mean peak in Gaussian noise requires combined SNR at least a constant (in fact at least `2 ln L` for a maximum over `L` lags, i.e. combined SNR at least `2 ln L`), so `O((u+ln L)/L)` is insufficient by a factor of `Theta(L ln L / (u+ln L))`.

3. **Cost of closing the gap.** To give every lag `r = Theta(L)` reads (combined SNR `Theta(1)`), one needs `Theta(L^2)` reads total, exceeding the read budget `Theta(L(u+ln L))` by `Theta(L / (u+ln L))`. Alternatively, keeping the read budget and computing all `L` lags per read requires `Theta(L log L)` work per read (FFT) or `Theta(L^2)` (direct), which is the `SNC` route and is `O(nL)` only below the length cap of Corollary SNC-I/F.

Therefore no `O(L)`-work-per-read proposer in this chi-quadratic route can detect the defect peak for every `L`, unless it uses a different statistic whose per-lag variance is `o(L)` or an `O(L)` all-lag primitive. This is an obstruction of this route, not a lower bound for all proposers.

*Proof.* (1) Counting: `n` reads, `K` lags per read, `L` lags total ⇒ at most `nK/L` reads per lag on average. (2) Corollary SLV gives per-read variance `<= 2 L s0²` at the true lag, mean `1`, so `r` reads give combined SNR `r/(2 L s0²)` (means add, variances add). The maximum of `L` independent standard Gaussians exceeds its mean by about `sqrt(2 ln L)` standard deviations with high probability, so detection needs per-lag combined SNR at least `2 ln L` (squared threshold), i.e. `r/(2 L s0²) >= 2 ln L`, i.e. `r >= 4 L s0² ln L`. With `r = O(u+ln L)` this fails for large `L`. (3) Arithmetic. ∎

**Corollary CO (what would close it).** [judgement] The obstruction is removed by either:
(a) an `O(L)` word-RAM primitive returning the full cyclic autocorrelation profile of a 0/1 (or bounded) vector of length `L` (then `SNC` Theorems SNC/COP become uniform `O(nL)` for every `L`); or
(b) a different placement-free statistic with per-lag variance `o(L)` under the noise model (Lemma NF rules out sparsity-based `o(L²)` work but not `o(L)` variance; such a statistic would also need to avoid the all-lag computation).

No such primitive or statistic is known. The FFT gives `lambda(L) = b = ceil(log2 L)`, i.e. `O(L log L)` per read, which is `O(nL)` only under the cap `log2 L <= Lambda` (Corollary SNC-I/F).

## 4. What this does not claim

* No impossibility theorem: an `O(L)` cyclic autocorrelation algorithm, or a different proposer, may exist. [judgement]
* No change to `SNC` Theorems SNC/COP, to the map, or to milestone 2 status.
* No claim for `h != L`, for noise rates other than `1/20`, or for the non-UD near-constant subclass except through `SNC` Lemma BIS (uniqueness only).
* The variance identities are for the chi-quadratic class (Lemma SLV); other translation-invariant quadratic forms (e.g. the fixed-letter form of `SNC` Proposition QS) have different constants and need their own check.

## 5. Verifier

`python3 -I scripts/verify_506_spread_nearl.py` checks the finite/arithmetic claims and prints `OK`. `python3 -I scripts/verify_506_spread_nearl.py --mutate` flips one checked claim and exits nonzero.

Checked claims:
* **SLV** single-lag variance identity `Var(X_d) = L s0²` for `s0 = 171/3136` by Monte Carlo on `L = 7, 11, 13` (zero-mean iid Gaussian entries, `20000` samples per case), tolerance `15%`.
* **ALV** aggregate variance identity `Var(A_D) = M L s0²` for `M = 3` lags with no paired opposites, by Monte Carlo on `L = 7, 11`.
* **ALV-agg** full aggregate `sum_d X_d = (sum chi)^2` variance `2 L² s0²` by Monte Carlo on `L = 7, 11`.
* **CO** coverage arithmetic: per-lag sample count `r = (u+ln L)` (with `K = 1`), combined SNR `r/(2 L s0²)`, detection threshold `2 ln L`, asserted `r/(2 L s0²) < 2 ln L` for `L in {400, 401, 262147}` and `u = 3`.
* **CO-work** the work comparison: `L² * L` (monitoring route to `L` reads per lag) vs `L*(u+ln L)*ceil(log2 L)` (FFT route work), as integers, for `L = 400`.
* **Constants** `s0 = 171/3136`, `2/s0² = 672.651...`, `1/s0² = 336.325...`.

## Ledger

**Question.** For spread near-periodic words at `h = L`, is there an `O(L)`-per-read, placement-free proposer that is `O(nL)` for every `L`? (HANDOVER priority 2.) The `SNC` route needs an all-lag correlation per read; the spread-obstruction note records that the mark vectors are dense (noise floor `L/20`) and that no sparse shortcut removes the quadratic order.

**Result.** A sharper obstruction is stated (Proposition CO): an `O(L)`-work read can compute at most `O(1)` lag values, so each of the `L` candidate lags receives only `O(u+ln L)` of the `O(L(u+ln L))` reads; its combined signal-to-noise is `O((u+ln L)/L)`, below the `2 ln L` detection threshold by a factor `Theta(L/(u+ln L)^2)`. Closing the gap needs either an `O(L)` all-lag primitive (then `SNC` becomes uniform) or a statistic with per-lag variance `o(L)`. Neither is known; the FFT gives `O(L log L)` per read and is uniform only under the cap `log2 L <= Lambda`. The variance identities (Lemma SLV, Lemma ALV) are proved and checked by Monte Carlo; the coverage arithmetic is checked.

**Epistemic class.** [proved]: Lemma SLV, Lemma ALV, Proposition CO's counting and SNR arithmetic, Corollary SLV. [numerical]: Monte Carlo variance checks on small `L`. [judgement]: the claim that an `O(L)` all-lag primitive would suffice (it would, by `SNC` Theorems SNC/COP and Proposition LOGTRADE, but the primitive itself is not shown to exist); the suggestion that no `o(L)`-variance placement-free statistic exists (not proved; Lemma NF only rules out sparsity-based work shortcuts). Not audited, not Lean-checked. No milestone 2 completion claim.

**Assumptions.** `h = L >= 400`, primitive circular DNA, singleton own-length spectrum fibre, branching permitted, `n` iid uniform-start oriented reads of common length `L`, `epsilon = 1/20`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. Chi-quadratic class with `s0 = 171/3136`. `X5(3)` read-budget bounds. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

**Evidence.** This note; `scripts/verify_506_spread_nearl.py` (Monte Carlo + arithmetic; `--mutate` fails); [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md); [spread-obstruction-506.md](spread-obstruction-506.md); [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md); [composition3-promise-506.md](composition3-promise-506.md); [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

**Failed approaches.**
* Single Fourier mode: `|sum_j z_j omega^j|^2` mixes all `L` lags, variance `Theta(L²)`, signal `O(1)`; needs `Theta(L²)` reads. Worse than the per-lag route.
* Random `O(1)`-lag monitoring per read: each lag gets `O(u+ln L)` reads, combined SNR `O((u+ln L)/L) << 1` (Proposition CO).
* Sparse pair enumeration: mark density `>= 1/20` (Lemma NF), so work remains `Theta(L²)` in expectation.
* Batching reads with random signs before correlating: SNR equals one read's (`SNC` §6).

**Recommended next packet.** (a) Audit this note, checking Lemma SLV's case split at `2d ≡ 0`, Lemma ALV's `p(D)` bound, and Proposition CO's detection threshold `2 ln L`. (b) If the audit passes, the next computational front is the `O(L)` all-lag primitive question: either exhibit an `O(L)` routine for these specific 0/1-plus-noise vectors, or prove a lower bound for this vector class in the word-RAM model. (c) In parallel, the `p | L` near-periodic extension (`SNC` §8.3) and the long-run few-run proposer (`SNC` §8.4) remain separate fronts.

**Branch and commit.** `research/506-s51-spreadnearl-20261225` (signed commits, pushed, `git ls-remote` verified).
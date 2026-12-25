# Spread near-periodic `h = L`: O(L)-per-read all-lag correlation obstruction and partial step (#506, exactly `epsilon = 1/20`)

Status: research note; not audited; not Lean-checked. 2026-12-25, written against
`origin/optimal-noisy` at `9b85b6e`, using
[spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) (`SNC`, repaired,
unaudited/unmerged in that worktree state),
[spread-obstruction-506.md](spread-obstruction-506.md) (Proposition O, Lemma NF),
[spread-nearl-506.md](spread-nearl-506.md) (Proposition CO, Corollary CO),
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (`U(a)`, `SPREAD`, unaudited/unmerged in this worktree),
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
precise obstruction for the `O(L)`-per-read route and one exact primitive that
would close it.

The core issue: to decide which of the `L` lags carries the defect peak, every
lag must receive enough reads. An `O(L)`-work-per-read proposer can compute at most
`O(1)` lag values per read (since each lag value costs `Theta(L)` work). With a
total read budget of `n = Theta(L(u+ln L))`, each of the `L` candidate lags is
computed in at most `O(nK/L) = O(K(u+ln L))` reads with `K = O(1)` lags per read.
The combined signal-to-noise ratio at any lag is therefore `r / (2 L s0^2)` where
`r = O(u+ln L)` is the number of reads that contributed to that lag. This SNR is
`O((u+ln L)/L)`, which for `L >= 400` and `u >= 3` is at most `O(ln L / L) << 1`.
Detection of a unit-mean peak in Gaussian noise requires combined SNR at least `2 ln L`
(for a maximum over `L` lags), so `O((u+ln L)/L)` is insufficient by a factor of
`Theta(L ln L / (u+ln L))`.

The exact primitive that would remove this obstruction is an `O(L)` word-RAM
routine that returns the full cyclic autocorrelation profile of the 0/1 mark
vector. Whether such a routine exists for these particular sparse-plus-noise vectors
is the open question; this note does not settle it.

## 0. Setup

As in `SNC` §0 and `spread-obstruction-506.md` §0. `h = L >= 400`, `S in P_L`,
`u >= 3`, `n` iid uniform-start oriented reads of length `L`, `epsilon = 1/20`,
`b = ceil(log2 L)`. `X5(3)` gives `10^-8 L(u+ln L) <= N*(L,L,2^-u) <= 15000 L(u+ln L)`.
For a read `Y`, background letter `a`, the mark vector is `z_j = [Y_j != a]`.
The B1 statistic is the cyclic autocorrelation `X_d(Y) = (z ⋆ z)(d) = sum_{j in Z_L} z_j z_{j+d}`
for `d in Z_L`.

The inverse-channel constants of the almost-constant note (`SNC` §0) give, on
the null word `a^L`, `E[chi_j] = 0` and `Var(chi_j) = s0 = 171/3136`, where
`chi_j = (60 z_j - 3)/56` is the background-vs-defect indicator estimator. The
B1 statistic in `chi`-form is `sum_j chi_j chi_{j+d}`; it has the same
per-lag variance structure up to the constant `s0^2` (see `SNC` Proposition QS
and Lemma VB).

## 1. Single-lag variance floor

**Lemma SLV (single-lag variance).** [proved] Let `chi_0, ..., chi_{L-1}` be iid with
mean `0` and variance `s0 = 171/3136`. For `d != 0`, put `X_d = sum_{j=0}^{L-1} chi_j chi_{j+d}`.
Then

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
otherwise. The diagonal contributes `M L s0^2`. Off-diagonal ordered pairs
`{d, -d}` both in `D` with `d != -d` contribute `L s0^2` each for the two directions,
giving `2 p(D) L s0^2` total. If the self-paired lag `L/2` (when `L` is even)
lies in `D`, it adds `q(D) L s0^2` where `q(D) = 1` in that case, else `0`. ∎

## 3. The O(L)-per-read coverage obstruction

**Proposition CO (coverage obstruction for O(L)-per-read proposers).** [proved, from
Lemmas SLV and ALV plus counting]

Let `n = Theta(L(u+ln L))` be the read budget (`X5(3)`), and consider a placement-free
proposer at `h = L` that uses at most `C L` word operations per read (i.e. `O(L)` per read)
and receives no placement. In each read it can compute the autocorrelation `X_d` for at
most `K = O(1)` lag values `d` (since each `X_d` costs `Theta(L)` and the budget per read
is `Theta(L)`). Consequently:

1. **Per-lag sample count.** Each of the `L` candidate lags is computed in at most
   `O(n K / L) = O(K (u+ln L))` reads. With `K = O(1)` this is `O(u+ln L)` reads per lag.

2. **Per-lag signal-to-noise.** A lag that is computed in `r` reads has combined SNR at most
   `r / (2 L s0^2)` (Corollary SLV). With `r = O(u+ln L)` this is `O((u+ln L)/L)`,
   which for `L >= 400` and `u >= 3` is at most `O(ln L / L) << 1`. For `L = 400` this is
   below `0.02`; for `L = 262147` it is below `10^{-4}`. Detection of a unit-mean peak
   in Gaussian noise requires combined SNR at least `2 ln L` (squared threshold for a
   maximum over `L` lags), so `O((u+ln L)/L)` is insufficient by a factor of
   `Theta(L ln L / (u+ln L))`.

3. **Cost of closing the gap.** To give every lag `r = Theta(L)` reads (combined SNR `Theta(1)`),
   one needs `Theta(L^2)` reads total, exceeding the read budget `Theta(L(u+ln L))` by
   `Theta(L / (u+ln L))`. Alternatively, keeping the read budget and computing all `L` lags
   per read requires `Theta(L log L)` work per read (FFT) or `Theta(L^2)` (direct), which is
   the `SNC` route and is `O(nL)` only below the length cap of Corollary SNC-I/F.

Therefore no `O(L)`-work-per-read proposer in this chi-quadratic route can detect the
defect peak for every `L`, unless it uses a different statistic whose per-lag variance is
`o(L)` or an `O(L)` all-lag primitive. This is an obstruction of this route, not a lower
bound for all proposers.

**Corollary CO (what would close it).** [judgement] The obstruction is removed by either:
(a) an `O(L)` word-RAM primitive returning the full cyclic autocorrelation profile of a 0/1
    (or bounded) vector of length `L` (then `SNC` Theorems SNC/COP become uniform `O(nL)` for every
    `L`); or
(b) a different placement-free statistic with per-lag variance `o(L)` under the noise model
    (Lemma NF rules out sparsity-based `o(L^2)` work but not `o(L)` variance; such a statistic
    would also need to avoid the all-lag computation).

No such primitive or statistic is known. The FFT gives `O(L log L)` per read and is uniform
only under the cap `log2 L <= Lambda` (Corollary SNC-I/F).

## 4. What this does not claim

* No impossibility theorem: an `O(L)` cyclic autocorrelation algorithm, or a different proposer,
  may exist. [judgement]
* No change to `SNC` Theorems SNC/COP, to the map, or to milestone 2 status.
* No claim for `h != L`, for noise rates other than `1/20`, or for the non-UD near-constant
  subclass except through `SNC` Lemma BIS (uniqueness only).
* The variance identities are for the chi-quadratic class (Lemma SLV); other translation-invariant
  quadratic forms (e.g. the fixed-letter form of `SNC` Proposition QS) have different constants and
  need their own check.

## 5. Verifier

`python3 -I scripts/verify_506_periodicrunh.py` checks the finite/arithmetic claims and prints
`OK`. `python3 -I scripts/verify_506_periodicrunh.py --mutate` flips one checked claim and exits
nonzero.

Checked claims:
* **SLV** single-lag variance identity `Var(X_d) = L s0^2` for `s0 = 171/3136` by Monte Carlo on
  `L = 7, 11, 13` (zero-mean iid Gaussian entries, `20000` samples per case), tolerance `15%`.
* **ALV** aggregate variance identity `Var(A_D) = M L s0^2` for `M = 3` lags with no paired
  opposites, by Monte Carlo on `L = 7, 11`.
* **CO** coverage arithmetic: per-lag sample count `r = (u+ln L)` (with `K = 1`), combined SNR
  `r/(2 L s0^2)`, detection threshold `2 ln L`, asserted `r/(2 L s0^2) < 2 ln L` for `L in
  {400, 401, 262147}` and `u = 3`.
* **CO-work** the work comparison: `L^3` (monitoring route to `L` reads per lag) vs `L*(u+ln L)*ceil(log2 L)`
  (FFT route work), as integers, for `L = 400`.
* **Constants** `s0 = 171/3136`, `2/s0^2 = 672.651...`, `1/s0^2 = 336.325...`.

## Ledger

**Question.** For spread near-periodic words at `h = L`, is there an `O(L)`-per-read,
placement-free proposer that is `O(nL)` for every `L`? (HANDOVER priority 2.) The `SNC` route
needs an all-lag correlation per read; the obstruction records that the mark vectors are dense
(noise floor `L/20`) and that no sparse shortcut removes the quadratic order.

**Result.** Proposition CO: an `O(L)`-work read can compute at most `O(1)` lag values, so each of
the `L` candidate lags receives only `O(u+ln L)` of the `O(L(u+ln L))` reads; its combined
SNR is `O((u+ln L)/L)`, below the `2 ln L` detection threshold by a factor `Theta(L/(u+ln L)^2)`.
Closing the gap needs either an `O(L)` all-lag primitive (then `SNC` becomes uniform) or a
statistic with per-lag variance `o(L)`. Neither is known; the FFT gives `O(L log L)` per read and
is uniform only under the cap `log2 L <= Lambda`. The variance identities (Lemma SLV, Lemma ALV)
are proved and checked by Monte Carlo; the coverage arithmetic is checked.

**Epistemic class.** [proved]: Lemma SLV, Lemma ALV, Proposition CO's counting and SNR arithmetic,
Corollary SLV. [numerical]: Monte Carlo variance checks on small `L`. [judgement]: the claim that
an `O(L)` all-lag primitive would suffice (it would, by `SNC` Theorems SNC/COP and Proposition
LOGTRADE, but the primitive itself is not shown to exist); the suggestion that no `o(L)`-variance
placement-free statistic exists (not proved; Lemma NF only rules out sparsity-based work shortcuts).
Not audited, not Lean-checked. No milestone 2 completion claim.

**Assumptions.** `h = L >= 400`, primitive circular DNA, singleton own-length spectrum fibre,
branching permitted, `n` iid uniform-start oriented reads of common length `L`, `epsilon = 1/20`,
estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. Chi-quadratic class with `s0 = 171/3136`. `X5(3)`
read-budget bounds. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

**Evidence.** This note; `scripts/verify_506_periodicrunh.py` (Monte Carlo + arithmetic; `--mutate`
fails); [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md); [spread-obstruction-506.md](spread-obstruction-506.md); [spread-nearl-506.md](spread-nearl-506.md); [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md); [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

**Failed approaches.**
* Subsampling the FFT by `log L` with a fixed constant: the pair stage needs `Theta(L(u + ln L))`
  reads, so the budget fails as `L -> infinity` (§6).
* Block-binning the read (block length `beta`) and FFT at length `L/beta`: the noise variance per
  coarse lag grows by `beta`, which costs `beta` times the reads [proved arithmetic].
* Folding modulo `q` (aliasing): the same factor `L/q` in variance.
* Interval (prefix-sum) group testing over lags: one interval of `ell` lags costs `O(L)` but has
  variance `ell` times larger, so it needs `ell` times the reads.
* Batching reads with random signs before correlating: the SNR equals one read's (`SNC` §6).
* Consecutive-gap statistics of the non-background letters: the true pair at distance `>= klog L`
  is almost never consecutive (`(19/20)^d`).
* Pair data alone: mirror-blind (`P` versus `-P`); 682 non-rotation mirror pairs at `L = 11`.
* The full 3-deck at composite `L`: incomplete (collisions at `L = 12, 14`).

**Recommended next packet.**
* (a) Audit this note, checking Lemma SLV's case split at `2d ≡ 0`, Lemma ALV's `p(D)` bound,
  and Proposition CO's detection threshold `2 ln L`.
* (b) If the audit passes, the next computational front is the `O(L)` all-lag primitive question:
  either exhibit an `O(L)` routine for these specific 0/1-plus-noise vectors, or prove a lower
  bound for this vector class in the word-RAM model. Proposition QS is the starting point for the
  latter.
* (c) In parallel, the `p | L` near-periodic extension (`SNC` §8.3) and the long-run few-run
  proposer (`SNC` §8.4) remain separate fronts.

**Branch and commit.** `research/506-s51-periodicrunh-20261225` (signed commits, pushed, `git ls-remote`
verified).
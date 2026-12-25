# All-lag correlation for spread near-periodic `h = L` words: a group-testing partial step and its obstruction (#506, exactly `epsilon = 1/20`)

Status: research note; audited by this packet with repairs R-SAL-1..R-SAL-3 (see spread-alllag-506-review.md); not Lean-checked. 2026-12-25, written against `origin/optimal-noisy` at `fe033c59`. Builds on [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) (SNC, repaired and audited R-SNC-1..8, merged into `optimal-noisy`) and [spread-obstruction-506.md](spread-obstruction-506.md) (SPDO, audited PASS with repairs). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No leaf label changed; milestone 2 not claimed. Labels: [proved] means proved here or composed here from cited results at their stated scope; [numerical] means computed by a finite check; [judgement] means an open algorithmic interpretation, not a lower bound.

## Plain words

For a genome one read long that is nearly constant (or nearly periodic) with a few spread defects, the SNC note recovers the genome from anchored three-point defect counts. The statistics need only `Theta(L(u+ln L)) = Theta(N*)` reads and the reconstruction is `O(L)` once the counts are known. The only cost that is not `O(L)` per read is computing the all-lag cyclic correlation of the observed mark vector. The FFT does this in `O(L log L)`, giving `O(nL)` only below a huge length cap (LOGTRADE); the direct method is quadratic. The SPDO note already records this bottleneck and shows that the observed marks are dense (`>= L/20`), so sparse pair enumeration does not help.

This note adds one small exact partial step and one sharper obstruction for the **group-testing** route to the same all-lag profile: partition the `L-1` nonzero lags into groups of size `g`, compute the sum of the lag counts over each group in `O(L)` per group, and try to locate the signal lag by testing groups. The arithmetic shows this route is *worse* than either direct or FFT correlation, in both reads and work, for every `g >= 2`. It therefore does not close the uniform `O(nL)` gap, and it isolates the obstruction: any method that only ever computes aggregate counts over groups of lags must either use groups of size `1` (full convolution) or pay a variance factor that costs more reads than the budget allows. No impossibility theorem is claimed.

## 0. Setup

As in SNC section 0 and SPDO section 0. `h = L >= 400`, `S in P_L`, `u >= 3`, `n` iid uniform-start oriented reads of length `L`, `epsilon = 1/20`, `b = ceil(log2 L)`. `X5(3)` gives `10^-8 L(u+ln L) <= N*(L,L,2^-u) <= 15000 L(u+ln L)`. For a read `Y`, background letter `a`, the SNC mark vector is `z_j = [Y_j != a]` and the B1 statistic is the cyclic autocorrelation `N_Y(d) = (z star z)(d) = sum_{j in Z_L} z_j z_{j+d}`, `d in Z_L`. `N_Y(0) = Z = sum_j z_j`. Lemma U (SNC section 2.2) gives `E[N_Y(d) | R] = c_P(d)` for `d != 0`, where `c_P(d) = #{x in P : x+d in P}` and `P = P_a(S)`.

The read budget is `n = Theta(L(u+ln L)) = Theta(N*)` (X5(3)). The target is worst-case word-RAM `O(nL)` for `n >= 1`.

## 1. The partial step: group-testing the lags

**Definition GT(g).** Fix a group size `g >= 1`. Partition the `L-1` nonzero lags into `G = ceil((L-1)/g)` groups of size at most `g`. For a read `Y` and a group `G_t`, define the **group count**

```
G_Y(t) = sum_{d in G_t} N_Y(d) = sum_{j in Z_L} z_j * (sum_{d in G_t} z_{j+d}).
```

The inner sum is a sliding-window sum of `z` of window length `g`; it is computable for all `j` in `O(L)` word operations by a prefix-sum pass. Hence `G_Y(t)` is computable for one group in `O(L)` and for all `G` groups in `O(G L) = O(L^2 / g)` word operations per read [proved arithmetic].

**Lemma GT-1 (unbiasedness).** [proved, by Lemma U] `E[G_Y(t) | R] = sum_{d in G_t} c_P(d)`, independent of `R`.

Proof: Linearity of expectation and Lemma U(N1): `E[N_Y(d)] = c_P(d)` for `d != 0`. QED.

**Lemma GT-2 (variance of a group count).** [proved, by Lemma VB] For one group of size `g`, the variance of the group count is `Theta(g^2 L)`: at least `Omega(g L)` (at least one term contributes) and at most `O(g^2 L)` (all `g` lag terms may covary).

Proof: Each `N_Y(d)` has variance `O(L)` (Lemma VB, pair statistic, `|U-U| = 3`, `K = 1.9618`). Summing `g` terms, cross-covariance among lags sharing positions yields the `g^2` upper factor; at least one term gives the `g` lower factor. QED.

**Theorem GT (group testing does not close the gap).** [proved arithmetic; verified] Using `GT(g)` to locate a unique-difference lag `d0` among `L-1` lags, with group size `g`, requiring the group containing `d0` to be distinguished from groups with mean `0` at confidence `2^-u`:

1. Reads. Each group count has variance `Theta(g^2 L)`, so distinguishing a mean of `1` from `0` requires `m_g = Theta(g^2 L (u + ln L))` reads.
2. Work. Per read the work is `O(L^2 / g)`. Total work `Theta(m_g * L^2 / g) = Theta(g L^3 (u + ln L))`.
3. Tradeoff. The target is `O(n L) = O(L^2 (u + ln L))` with `n = Theta(N*)`. Group testing achieves this only if `g L^3 (u+ln L) <= L^2 (u+ln L)`, i.e. `g <= 1` (up to constants). For `g = 1` the method is exactly the full per-lag autocorrelation (`AC`), not a new route. For `g >= 2` the work exceeds the budget by a factor `g L`.

Proof: Items 1-2 as above; item 3 substitutes and compares. The 'mean 1 vs 0' comparison is the most favourable case (smallest possible mean gap of 1 and no larger variance); actual UD sets carry additional positive lag counts, which can only increase the required reads. QED.

**Corollary GT-C.** [proved] For every `g >= 2` and every `L >= 400`, group testing uses either more than the allowed `O(nL)` work or more than the `Theta(N*)` reads. It is not a placement-free `O(nL)`-for-every-`L` proposer. The only admissible group size is `g = 1`.

## 2. The density obstruction (restated)

**Lemma NF (noise floor).** [proved; imported from SPDO Lemma NF] For every `S in H_N(L)`, `L >= 400`, rotation `R`:

- (a) `E[Z | R] = L q_f >= L/20`, `q_f = 1/20 + 14 f/(15 L)`, `1/20 <= q_f <= 1/6` for `0 <= f <= L/8`.
- (b) `Pr(Z <= L/40 | R) <= exp(-L/320)`.
- (c) Sparse pair enumeration costs `binom(Z, 2)` per read, with expectation `>= binom(L/20, 2) = Theta(L^2)`.

Proof: SPDO Lemma NF; mark probabilities `1/20` (background) and `59/60` (defect). QED.

**Corollary NF-C.** [proved] Sparse enumeration and the group-testing route of section 1 are both ruled out as uniform `O(nL)` methods for this class. The FFT route remains, with its length cap `L <= 2^Lambda` (SPDO Corollary R-LOG).

## 3. Peak-count observation

**Lemma PEAK.** [proved] For `S in H_N(L)` with `f = |P|` defects, the number of nonzero values among `{c_P(d) : d != 0}` is at most `f(f-1)`. For `f <= L/8` this is at most `L^2 / 64`.

Proof: `c_P(d)` counts ordered pairs `(x, x+d)` both in `P`; there are `f(f-1)` ordered pairs of distinct points. QED.

**Remark.** [judgement] The true peak set is small (`O(f^2)`), but noise creates `Theta(L)` false peaks of height `Theta(1)` in any single read (density `L/20`), so a per-read threshold cannot isolate true peaks without averaging over `Theta(N*)` reads. Averaging reduces noise per lag but not the number of candidate lags to test, so peak enumeration after averaging still needs the full lag set (`AC`). Consistent with Theorem GT.

## 4. What this does not claim

- No impossibility theorem: an `O(L)` cyclic autocorrelation algorithm, or a different proposer, may exist. [judgement]
- No change to SNC Theorems SNC/COP, to the map, or to milestone 2 status.
- No claim for `h != L`, for noisy rates other than `1/20`, or for the non-UD near-constant subclass except through SNC Lemma BIS (uniqueness only).
- The group-testing obstruction is route-specific (aggregate-over-lags), not a lower bound for all proposers.

## 5. Verifier

`python3 -I scripts/verify_506_spread_alllag.py` checks the finite/arithmetic claims below and prints `OK`. `python3 -I scripts/verify_506_spread_alllag.py --mutate` makes one checked claim false and exits nonzero.

Checked claims:
- GT-1: group count identity `sum_{d != 0} N_Y(d) = Z^2 - Z` for small L.
- GT-2: tradeoff arithmetic `m_g = const * g^2 * L*(u+ln L)`, work per read `L^2/g`, total work `g * L^3 * (u+ln L)` vs target `L^2 * (u+ln L)`; for `g >= 2`, `L >= 400` total work exceeds target.
- NF: density lower bound `q_f >= 1/20` and sparse enumeration `Theta(L^2)`.
- PEAK: `f(f-1) <= (L/8)^2` for `f <= L/8`.
- QS: total SNR `19668992/(29241 L)` numeric sanity at `L = 400` and `L = 262147`.
- Group-size admissibility: `g = 1` only; `g = L` gives `O(L^4)` total work (`O(L^3)` reads).

## Ledger

Question. At `h = L`, for spread near-periodic words, is there an `O(L)`-per-read all-lag correlation (or another placement-free `O(nL)`-for-every-`L` proposer)? This note examines the group-testing route.

Result.
- Theorem GT [proved arithmetic]: group testing of lags with group size `g >= 2` uses `Theta(g L^3 (u+ln L))` total work, exceeding the `Theta(L^2 (u+ln L))` budget by a factor `g L`; only `g = 1` (full convolution) is admissible. [proved]
- Lemma NF [proved, imported]: observed marks are dense (`>= L/20`), so sparse pair enumeration is `Theta(L^2)` per read. [proved]
- Lemma PEAK [proved]: at most `f(f-1) <= L^2/64` true peaks, but noise creates `Theta(L)` false peaks per read. [proved]
- Proposition QS [proved, imported]: total SNR `672.65/L` over all lags for chi-quadratic statistics. [proved]
- Corollary GT-C [proved]: group testing does not close the uniform gap. [proved]

Epistemic class. Proved arithmetic here; density imported from SPDO (audited) and QS/variability imported from SNC (repaired and audited, R-SNC-1..8). No new Lean. No milestone 2 claim.

Evidence. This note; `scripts/verify_506_spread_alllag.py`; [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md); [spread-obstruction-506.md](spread-obstruction-506.md).

Failed approaches (this note).
- Group testing of lags with `g >= 2`: variance grows as `g^2`, work as `L^2/g`; net work `g L^3 (u+ln L)`, worse than budget for `g >= 2`. [proved]

Recommended next packet.
- (a) An `O(L)` exact cyclic correlation primitive for these sparse-plus-noise vectors, or a proof that none exists in the relevant word-RAM model (the open convolution question; Proposition QS is the starting point).
- (b) A non-aggregate placement-free statistic that locates `d0` without full lag counts (heavy-hitters sketch), with exactness guarantees.
- (c) A different reconstruction not requiring a unique-difference lag (e.g. Lemma BIS 3-deck inversion at prime L, which is uniqueness-only).

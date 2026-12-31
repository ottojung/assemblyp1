# Minimum-gap cheap statistic obstruction for exact `h=L` spread near-periodic reads (#506, milestone 2)

Status: research note; unaudited; not Lean-checked. Session 51, 2026-12-31, written against `origin/optimal-noisy` at `8915e1e1`. It follows up [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md) (all-lag obstruction / ALL-1,2,3,C), [spreadnearperiodic3-tradeoff-506.md](spreadnearperiodic3-tradeoff-506.md) (kernel-budget/folding tradeoff) and [spreadnearperiodic4-sparsepair-506.md](spreadnearperiodic4-sparsepair-506.md) (sparse-pair noise cost). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths; `h = L >= 2`; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`). This note gives no lower bound, no `O(L)` all-lag algorithm, and no M2 closure. Every claim carries one of [proved], [numerical], [judgement] or [open].

## Question

Is there a cheap `O(L)`-per-read statistic, alternative to full all-lag correlation, that detects the true defect lag for the exact `h=L` spread near-periodic family? The candidate tested here is the minimum circular gap among marked read positions (a nearest-neighbour / "min-gap" statistic).

## 0. Conventions

As before: `z_j = [Y_j != a] in {0,1}`, `Z = sum_j z_j`, `N(d) = sum_{j in Z_L} z_j z_{j+d}` (cyclic), `p_bg = 1/20`, `p_def = 19/20`, `E[Z] = L/20 + 9f/10` for a defect set of size `f` (Lemma SP-2 of [spreadnearperiodic4-sparsepair-506.md](spreadnearperiodic4-sparsepair-506.md)). A "gap" below means a circular distance between consecutive 1-entries of `z`.

## 1. The min-gap statistic is cheap

**Definition (min-gap).** For `Z >= 2`, let `pos(1) < ... < pos(Z)` be the marked positions and define circular gaps `g_i = pos(i+1)-pos(i)` (`i<Z`), `g_Z = L-pos(Z)+pos(1)`. Set

```
g_min(z) = min_{1 <= i <= Z} g_i   (Z >= 2),    g_min(z) = +infinity (Z <= 1).
```

Also define the first nonzero lag `d_first(z) = min{d >= 1 : N(d) > 0}` (with `+infinity` when none).

**Lemma MG-1 (O(L) computation and first-nonzero identity).** [proved; verifier [A]]

For every binary `z` of length `L`: (i) `g_min(z)` is computable in one `O(L)` pass (scan positions once, track the previous/first marked position). (ii) When `Z >= 2`, `g_min(z) = d_first(z)`.

*Proof.* (i) is the standard one-pass scan. (ii) A consecutive gap of size `d` is a pair at cyclic distance `d`, so `N(d)>0` and `d_first <= g_min`. Conversely if `N(d)>0` then some pair has distance `d`; if it is not consecutive, the marks between them form a strictly smaller consecutive gap, hence `g_min <= d`. ∎

## 2. Pigeonhole/noise saturation: min-gap is blind above a constant

**Lemma MG-2 (pigeonhole cap).** [proved; verifier [B]]

If `Z >= 2`, then `1 <= g_min(z) <= floor(L/Z)` and `sum_i g_i = L`.

*Proof.* The `Z` positive integers `g_i` sum to `L`, so their minimum is at most their average `L/Z`. ∎

**Corollary MG-3 (noise-saturated blindness).** [proved for the deterministic implication; judgement for the probability clause; verifier [C]]

For every defect count `f >= 0`, `E[Z] = L/20 + 9f/10 >= L/20`. Therefore:

1. **Deterministic cap on high-count realizations.** On every realization with `Z >= L/20`, `g_min(z) <= 20`. In particular `g_min(z)` cannot equal a true defect distance `d0 > 20` on any such realization. [proved]
2. **Typicality.** Since `Z` is a sum of `L` independent Bernoulli variables with mean >= `L/20`, realizations with `Z < L/40` are exponentially unlikely in `L` (Chernoff lower tail); the note does not re-prove Chernoff. [judgement]
3. **Defect-lag non-identification.** For any two-defect family with `d0 > 20`, the event `g_min(z) == d0` is contained in `{Z < L/20}` union the zero-probability set where no pair at distance `d0` exists but this is irrelevant: in fact on `{Z >= L/20}` one has `g_min(z) <= 20 < d0`. Hence min-gap is information-theoretically useless for identifying `d0` on the typical (high-`Z`) event. [proved implication; judgement for "useless" phrasing]

This is the sharp obstruction for the min-gap alternative: it is `O(L)` but fails for a structural reason (noise creates `Theta(L)` marks, forcing a constant-scale minimum gap by pigeonhole), not by an SNR constant alone.

## 3. The obstruction is sharper than "wrong statistic"

**Lemma MG-4 (first-nonzero scan gives only the saturated minimum).** [proved; verifier [D]]

The first-nonzero-lag scan (increase `d` from `1` upward until `N(d)>0`) returns `g_min(z)` and therefore costs only `O(L + g_min(z)*L)` in the naive form, or `O(L)` by the gap scan. But its output is `<= floor(L/Z)`. Consequently:

* it cannot be used as a per-lag certificate for any fixed target `d0 > 20` on the high-`Z` event;
* it gives no information distinguishing different `d0, d0' > 20` on that event except through the full mark set;
* it does not compute `N(d0)` for a prescribed `d0`: deciding whether a *specific* lag is present is a different query, and the all-lag obstruction (ALL-2/ALL-3) concerns computing/testing the needed lag(s) without the full autocorrelation.

*Proof.* Immediate from MG-1--MG-3. The last bullet is a scope clarification: min-gap answers "what is the smallest present lag?" not "is lag `d0` present?". ∎

**Remark (gap histogram).** [judgement] The full gap multiset / run-length encoding of `z` is computable in `O(L)` and determines `z` up to rotation; since `N(d)` is rotation-invariant, the gap multiset determines all `N(d)`. This does not evade ALL-C: converting the gap multiset into all `N(d)` is exactly the all-lag autocorrelation computation, which is the obstructed object.

## 4. Finite verifier

[verify_506_spreadnearperiodic5_mingap.py](verify_506_spreadnearperiodic5_mingap.py) (standard library only; `python3 -I`; exact integer/rational arithmetic; no randomness; under a second) checks:

* **[A]** MG-1: `g_min(z)` equals the one-pass gap scan and equals `d_first(z)=min{d>=1:N(d)>0}` for all binary vectors of lengths `2..10` and structured larger cases.
* **[B]** MG-2: `g_min(z) <= floor(L/Z)` and `sum(gaps)=L` for all those cases with `Z>=2`.
* **[C]** MG-3 deterministic cap: for `L in {100,400,1000,4096}` and all `f<=L/8`, `E[Z]>=L/20` and the implication `Z>=L/20 => g_min<=20` is validated on explicit witnesses (including a noise-dominated witness with gap 1 while a planted defect pair sits at distance `d0>20`).
* **[D]** MG-4 witness: explicit two-defect read realizations where `d0>20` but `g_min==1` (noise collision) and where `Z>=L/20` forces `g_min<=20`; first-nonzero scan output equals `g_min`.
* **[E]** sanity: min-gap is rotation-invariant and agrees with `min{d:N(d)>0}` under cyclic shifts.

`python3 -I verify_506_spreadnearperiodic5_mingap.py --mutate` flips one assertion per block and exits `1`.

## Ledger

**Question.** Is the minimum circular gap among marked positions a useful cheap statistic for the exact `h=L` spread near-periodic defect-lag problem?

**Result.** The min-gap/first-nonzero-lag statistic is `O(L)` per read (Lemma MG-1) but is noise-saturated: whenever `Z >= L/20` (the typical regime, since `E[Z] >= L/20`), pigeonhole gives `g_min(z) <= 20`, so it cannot identify any true defect distance `d0 > 20` (Lemmas MG-2, MG-3, MG-4). It is therefore a cheap but blind alternative statistic: it sharpens the obstruction by showing an explicit `O(L)` statistic that fails for a structural pigeonhole reason, while the all-lag autocorrelation obstruction (ALL-2/ALL-3/ALL-C) remains open/unchanged.

**Epistemic class.** [proved] MG-1, MG-2, MG-4, deterministic part of MG-3. [judgement] Chernoff typicality of `Z>=L/20`; "useless" phrasing; gap-histogram remark. [open] ALL-C and any non-quadratic/structural `O(L)` method.

**Assumptions.** #506 scope lock; exactly `epsilon=1/20`; primitive circular singleton own-length `L`-spectrum fibre truths; `h=L`; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`.

**Evidence.** This note; [verify_506_spreadnearperiodic5_mingap.py](verify_506_spreadnearperiodic5_mingap.py); [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md); [spreadnearperiodic4-sparsepair-506.md](spreadnearperiodic4-sparsepair-506.md).

**Failed approaches / non-routes.** Min-gap / nearest-neighbour gap as a defect-lag detector (noise-saturated to <=20 on typical realizations). First-nonzero-lag scan (same output as min-gap). Gap histogram as an evasion of ALL-C (determines N(d) only via the obstructed all-lag computation).

**Recommended next packet.** (a) A structural method separating defect-defect from noise-noise pair contributions without materializing all pairs (ALL-C concrete form), or a lower bound. (b) A non-quadratic statistic whose signal is not pigeonhole-saturated by random marks, with explicit SNR/cost. (c) If (a),(b) fail, record this min-gap saturation as part of the precise obstruction for the rigorous-impossibility fallback.

**Branch and commit.** `research/506-s51-spread-nearperiodic-followup4-20261231`, based on `origin/optimal-noisy` at `8915e1e1`.

# Independent audit of the spread near-periodic (all-lag) packet (#506, milestone 2): PASS with repairs R-SNP-1..R-SNP-5

Status: **independent audit, research note, no Lean, no milestone
completion.** Session 51, 2026-12-27, branch
`research/506-s51-spreadnearperiodic2audit-20261226`, based on
`origin/optimal-noisy` at `78b63e2a`. Audited object:
[spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md) with
[verify_506_spread_nearperiodic2_alllag.py](verify_506_spread_nearperiodic2_alllag.py),
at exactly `epsilon = 1/20` under the scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Target commit
audited: `origin/research/506-s51-spreadnearperiodic2-20261226` at `6e6652fb`.

Companion verifier (written independently, no shared code with the audited
script):
[verify_506_spreadnearperiodic2_audit.py](verify_506_spreadnearperiodic2_audit.py)
(standard library only; `Fraction` and integer arithmetic; 5 blocks, all
exact; runs under a second). The auditor wrote none of the audited note.

**Overall verdict: PASS with repairs.** The investigation is precise and
correctly distinguishes proved / conjectured / open. No new theorem or
closure claim is made, milestone 2 is not claimed, and the scope lock is
intact. The all-lag object is correctly identified as the binary
autocorrelation of the marked vector `z`, and the cost accounting (direct
`Theta(L)` over budget, FFT `Theta(log L)` over budget) is correct. The
only substantive defect is a convention clash in the per-position variance
`s0`: the note writes `s0^2 = 171/3136` (variance) while the QS formula
and the cited total `672.65/L` require `s0 = 171/3136` (variance) with
`s0^2 = (171/3136)^2`. The audited verifier [B] was updated to the
correct convention; a plain-summary cost line and two verifier-description
lines are also repaired. Repairs R-SNP-1..R-SNP-5 are applied to the
audited note on this branch. No merged note is edited and no leaf label is
changed.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma ALL-1 affine reduction `X_d` to `N(d)` | **PASS** (re-verified exactly, all binary sequences to `L = 8`, all lags) |
| 2 | Lemma ALL-2 cost accounting (direct vs FFT vs budget) | **PASS** (arithmetic; direct `Theta(L)` over budget, FFT `Theta(log L)` over budget) |
| 3 | Proposition ALL-3 (chi-quadratic route needs `Omega(L)` kernels) | **PASS given QS** (quantifier and SNR scaling correct) |
| 4 | Lemma ALL-4 (batching does not help) | **PASS** (cited, consistent with spread note) |
| 5 | Structural observations (S1)-(S3) | **PASS as judgement** (labelled judgement; not claimed proved) |
| 6 | Conjecture ALL-C | **PASS as conjectured** (correctly labelled, not claimed proved) |
| 7 | Alternative proposers (§4) do not remove obstruction | **PASS** (consistent with spread note Theorems SNC, COP, Lemma BIS) |
| 8 | Scope lock intact (`epsilon = 1/20`, `h = L`, etc.) | **PASS** |
| 9 | No milestone completion / no general lower bound claimed | **PASS** |
| 10 | Per-position variance convention `s0` | **FAIL as stated; PASS after repair R-SNP-1** (§1.1) |
| 11 | Plain-summary direct-cost line | **PASS with repair R-SNP-2** (missing `ln L`) |
| 12 | Verifier [B] convention | **PASS with repair R-SNP-3** (updated to squared variance) |
| 13 | Verifier [C]/[D] descriptions | **PASS with repairs R-SNP-4, R-SNP-5** (spot-check scope; weak direct check) |
| 14 | Merge-clean against `origin/optimal-noisy` | **PASS** (only two files added; no existing file edited) |

## 1. The convention defect and its repair

### 1.1 R-SNP-1: `s0` convention

The audited note §0 writes

> `s0^2 = 171/3136` (per-position variance of `chi` on the background letter).

and then (Proposition QS, reproduced) writes

> `Var Q_K = (L s0^2/2) sum_{d != 0} (K(d)+K(-d))^2`, `sum_{d0} SNR = 2/(L s0^2) = 19668992/(29241 L) ≈ 672.65/L`.

These are mutually inconsistent under that definition: if `s0^2 = 171/3136`, then `2/(L s0^2) = 6272/(171 L) ≈ 36.68/L`, not `672.65/L`. The value `672.65/L` is the one the spread note (Theorems SNC, Proposition QS, audited [F]) uses and is the correct one for the QS identity, because in that identity `s0` denotes the per-position variance `171/3136` and `s0^2` denotes its square (the variance of the product `chi_j chi_{j+d}`). An independent derivation of `Var(Q_K)` for the constant kernel `K = 1` gives `2 L (L-1) (171/3136)^2`, which forces `s0^2 = (171/3136)^2`. Hence the note's definition line, not the number `672.65/L`, is wrong.

**Repair R-SNP-1.** Replace the §0 line by

> `s0 = 171/3136` (per-position variance, i.e. second moment, of `chi` on the background letter); the QS variance formula uses `s0^2 = (171/3136)^2`.

The verifier [B] is updated to use `s0_sq = (171/3136)^2`, so it now checks the `672.65/L` identity (see R-SNP-3). No change to Proposition ALL-3's conclusion: the asymptotic `q = Omega(L)` and the `O(1/L^2)` per-lag scaling are unchanged; only the constant is made consistent (672.65, not 36.68). The auditor's independent verifier
[verify_506_spreadnearperiodic2_audit.py](verify_506_spreadnearperiodic2_audit.py) block [B] checks `2/(L*s0^2) = 19668992/(29241 L)` with `s0^2 = (171/3136)^2` and passes.

### 1.2 R-SNP-2: plain-summary direct cost

The plain-words summary item 2 reads

> Direct enumeration costs `Theta(L * (L/5)^2) = Theta(L^3/25)` total over `n = Theta(L ln L)` reads.

which drops the `ln L` factor and conflates the per-lag route (`Theta(n L (L/5))`) with the pair route (`Theta(n (L/5)^2)`). Lemma ALL-2 itself is correct. **Repair R-SNP-2** rewrites the line to

> Direct enumeration costs `Theta(n L (L/5)) = Theta(L^3 ln L / 5)` (per-lag route) or `Theta(n (L/5)^2) = Theta(L^3 ln L / 25)` (pair route) total over `n = Theta(L ln L)` reads.

### 1.3 R-SNP-3: verifier [B]

The audited verifier [B] used `s0_sq = Fraction(171, 3136)` and `expected = 2/(L*s0_sq)`, i.e. it checked `36.68/L`, not the `672.65/L` printed in the note. **Repair R-SNP-3** sets `s0_sq = (171/3136)^2` in both `var` and `expected`, so [B] now checks `19668992/(29241 L)`. Mutate mode still flips the block to failure (verified).

### 1.4 R-SNP-4: verifier [C] scope

The note's §6 describes [C] as running at "`L = 400..65536`", but the script checks only `L in {400, 1000, 4096, 65536}`. **Repair R-SNP-4** changes the description to "(spot checks)". The arithmetic is unaffected and consistent with the spread note's full-range check.

### 1.5 R-SNP-5: verifier [D] weakness

Verifier [D] checks `direct_cost = L * (L//5 + 1)^2 > L`, which only establishes that the direct cost exceeds `L`, not the claimed `Theta(L)` over-budget ratio. The note's Lemma ALL-2 proof gives the ratio (`n` reads times `L^2/5` or `L^2/25` versus budget `n L`), so the claim is proved in prose; the script's check is merely weak. **Repair R-SNP-5** (cosmetic): the auditor's independent verifier block [D] checks the per-read direct cost exceeds `L` for the per-lag route (`L * (L//5 + 1) > L`), which is the meaningful per-read comparison. No change to the note's text beyond acknowledging the script is a spot check.

## 2. What is correct and needs no repair

* **Lemma ALL-1.** The affine identity `X_d = L B^2 + 2(A-B)B Z + (A-B)^2 N(d)` with `A = 57/56`, `B = -3/56`, `A-B = 15/14` is verified exactly for all binary sequences of length up to `8` and all lags (auditor block [A], independent reimplementation). The chi values (`57/56` if marked, `-3/56` if not) and `DIFF = 15/14` match the spread note's inverse-channel Lemma S. Correct.

* **Lemma ALL-2.** Cost accounting: direct per-lag route `Theta(L * D) = Theta(L^2/5)` per read, `Theta(n L^2)` total, ratio `Theta(L)` over the `Theta(n L)` budget; FFT `Theta(L log L)` per read, `Theta(n L log L)` total, ratio `Theta(log L)`. Both exceed the budget; the FFT is the better of the two. Arithmetic verified.

* **Proposition ALL-3.** Given Proposition QS (total SNR `672.65/L` over all lags for the chi-quadratic class), a single translation-invariant kernel gives per-lag SNR `O(1/L^2)` per read; over `m = Theta(L(u + ln L))` reads this is `O((u+ln L)/L)`, below the `Omega(1)` needed to decide a lag; raising true-distance SNRs to `Omega(ln L)` while keeping null-distance SNRs below `O(1)` needs `Omega(L)` independent kernels, i.e. one all-lag correlation per read. The quantifier scaling and the `q = Omega(L)` conclusion are correct. Correct given QS.

* **Lemma ALL-4 (batching).** Cited from the spread note §6; consistent with the variance count (cross terms between distinct reads have the same size as signal terms and cancel in expectation). Correct.

* **Structural observations (S1)-(S3).** Labelled `[judgement]` in the note, including the explicit caveat that a rigorous bound on the residual after dropping the noise autocorrelation is not written. Correctly not claimed proved. The auditor agrees with the reading that the defect-defect part remains `O(f^2) = O(L^2)` for `f = Theta(L)` and that `f` can be `Theta(L)` because `N*` does not grow with `f` (spread note §7).

* **Conjecture ALL-C.** Labelled `[conjectured]`, with an explicit statement that no lower bound is proved or cited in a form that applies, and that failed constructions are not impossibility proofs. Correctly not claimed proved. The auditor agrees the conjecture is the natural reading of the obstruction but is not a result.

* **§4 alternative proposers.** Each route (bounded `f` 3-deck, modulo `p` periodic, COP/few-run, long-run single-read placement) is checked against the all-lag requirement and found to still need an all-lag quantity (`D`, `d0`, `g*`, or restricted all-lag counts). Consistent with the spread note's Lemma BIS, Theorem COP, and §8.3/§8.4. The note does not overclaim: the periodic conditional-bias bound and the 3-deck inversion for non-UD words are listed as open. Correct.

* **Scope lock.** Exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Intact. No other noise rates considered.

* **No milestone completion / no general lower bound.** The note explicitly states "No milestone completion, no general lower bound, no Lean verification" and keeps Theorem SNC's length-capped proposer as the best available uniform progress. Correct.

* **Merge-clean.** The target commit adds only `docs/research/spread-nearperiodic2-alllag-506.md` and `docs/research/verify_506_spread_nearperiodic2_alllag.py`; no existing file is edited. On this audit branch both files are present (with the repairs above applied) and all local links resolve, so `scripts/check-research-docs.py` passes.

## 3. Verifier status

* Audited script [verify_506_spread_nearperiodic2_alllag.py](verify_506_spread_nearperiodic2_alllag.py): passes (`OK: all spread-nearperiodic2-alllag checks passed`) after repair R-SNP-3; mutate mode exits `1`.
* Auditor's independent script [verify_506_spreadnearperiodic2_audit.py](verify_506_spreadnearperiodic2_audit.py): passes (`OK: all spreadnearperiodic2 audit checks passed`); mutate mode exits `1`.
* `scripts/check-research-docs.py`: passes.

## 4. Epistemic class of the audited note (unchanged by audit)

Proved: Lemmas ALL-1, ALL-2, ALL-4, the combinatorial unique-difference fact, the total-SNR arithmetic. Proved given QS: Proposition ALL-3. Conjectured: ALL-C. Judgement: (S2), (S3), and the long-run/COP readings. Open: the lower bound, the uniform proposer, the periodic conditional-bias bound, non-UD inversion. No Lean, no milestone completion, no general lower bound claimed.

## 5. Ledger

**Question.** Is the all-lag investigation note precise, with proved/conjectured/open clearly distinguished, no new theorem/closure claim, scope lock intact, verifier passing, and merge-clean against `origin/optimal-noisy`?

**Result.** PASS with repairs R-SNP-1..R-SNP-5. The investigation and obstruction are sound; the only substantive defect was the `s0` convention, which made the printed `672.65/L` total inconsistent with the written definition `s0^2 = 171/3136`. Repaired by redefining `s0 = 171/3136` (variance) with `s0^2 = (171/3136)^2` in the QS formula, updating verifier [B], and fixing the plain-summary and verifier-description lines.

**Epistemic class.** Audit note; no new mathematical claim; no Lean. Repairs are statement-level (convention and documentation), not changes to any proved result.

**Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; the audited note's own assumptions.

**Evidence.** Independent exact re-verification (blocks [A]-[E] of the auditor's script); the audited script (post-repair); `scripts/check-research-docs.py`; the spread note's audited Proposition QS.

**Failed approaches.** None new; the audited note's own failed approaches (dropping noise/cross autocorrelations, batching with random signs, subsampling the FFT, interval/prefix-sum group testing, folding modulo `q`) are accepted as stated.

**Recommended next packet.** (a) Either produce an `O(L)` binary-autocorrelation algorithm for density `Theta(1)` inputs, or a lower bound in the word-RAM model. (b) Investigate whether the sparse-plus-noise structure admits a sub-convolution method not captured by (S1)-(S3). (c) If (a) fails, invoke the controlling plan's rigorous-impossibility fallback and keep Theorem SNC's length-capped rows.

**Branch and commit.** `research/506-s51-spreadnearperiodic2audit-20261226`, based on `origin/optimal-noisy` at `78b63e2a`.

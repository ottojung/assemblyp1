# Independent audit: spread-alllag-506.md

Audit target: `docs/research/spread-alllag-506.md`
Target verifier: `scripts/verify_506_spread_alllag.py`
Audit branch: `research/506-s51-spreadalllagaudit-20261225` (base `origin/research/506-s51-spreadalllag-20261225` at `00cc474f`, merged `origin/optimal-noisy` at `6d81f576`)
Scope lock: `docs/research/joint-input-linear-goal-506.md` (issue #506, milestone 2, exactly `epsilon = 1/20`).

This audit does **not** claim milestone 2 completion. Source facts, proofs, finite
computations and judgements are kept distinct.

## Per-item verdicts

1. **Statement / proof / obstruction correct and scoped — PASS with repairs
   (R-SAL-1, R-SAL-2, R-SAL-3).** The group-testing route is correctly
   scoped to the `h = L` unique-difference class `H_N(L)`. Lemma GT-1
   (unbiasedness) follows from Lemma U (SNC). Lemma GT-2's variance order
   `Theta(g^2 L)` (between `Omega(g L)` and `O(g^2 L)`) is supported by
   Lemma VB and the positive covariances of distinct lags. Theorem GT's
   tradeoff arithmetic is correct: `m_g = Theta(g^2 L (u+ln L))` reads,
   `O(L^2/g)` work per read, total `Theta(g L^3 (u+ln L))` against a budget
   `O(L^2 (u+ln L))`, so `g >= 2` exceeds the work budget by a factor
   `g L >= 800` at `L >= 400`. The 'mean 1 vs 0' comparison is the most
   favourable case and was not labelled as such (R-SAL-2). Lemma NF is
   imported verbatim from SPDO Lemma NF and matches it. Lemma PEAK's
   `f(f-1) <= (L/8)^2` bound is correct. The `g = L` case was misstated as
   `O(L^3)` work instead of `O(L^4)` total work (R-SAL-1). The note's
   epistemic status line and SNC citation were stale now that SNC is repaired,
   audited and merged (R-SAL-3). No impossibility theorem and no
   milestone-2 claim is made.

2. **Rerun verifier + `--mutate` — PASS.** Default run prints
   `OK: spread-alllag-506 checks passed` (exit 0). `--mutate` fails on the
   first checked claim with `AssertionError: (5, 7, 6, 7)` (exit 1), as
   designed.

3. **Arithmetic checked — PASS.** GT identity
   `sum_{d != 0} N_Y(d) = Z^2 - Z` verified exhaustively for `L <= 12` and
   group partitions for `L in {6..10}`, `g in {1,2,3}`. Tradeoff ratio
   `g L > 1` for `g in {2,3,5,10,50,L/2,L}` and `L in {400,401,1000,262147,10^6}`.
   Density `q_f = 1/20 + 14 f/(15 L)` in `[1/20,1/6]` and sparse enumeration
   `Theta(L^2)` verified. Peak bound `f(f-1) <= (L/8)^2` verified. QS constant
   `19668992/(29241 L)` sanity at `L = 400` and `L = 262147` verified
   (`≈ 1.6816` at `L = 400`). Group-size admissibility `g = L` gives ratio
   `L^2` verified.

4. **No closure / milestone-2 claim — PASS.** The note explicitly states it is
   not Lean-checked, makes no milestone 2 claim, and labels the obstruction as
   route-specific rather than a general lower bound.

## Repairs applied in place

- **R-SAL-1:** Corrected the `g = L` case from `O(L^3)` work to `O(L^4)`
  total work (`O(L^3)` reads) in the note's checked-claims list and in the
  verifier's comments. The verifier's asserted ratio `L^2` was already
  correct.
- **R-SAL-2:** Added an explicit sentence to Theorem GT stating that the
  'mean 1 vs 0' comparison is the most favourable case (smallest possible
  mean gap of 1); actual UD sets carry additional positive lag counts, which
  can only increase the required reads.
- **R-SAL-3:** Updated the note's status line and epistemic-class line to
  reflect that SNC is now repaired, audited (R-SNC-1..8) and merged into
  `optimal-noisy`, rather than "repaired, unaudited/unmerged".

## Evidence

- `python3 -I scripts/verify_506_spread_alllag.py` -> `OK: spread-alllag-506 checks passed` (exit 0).
- `python3 -I scripts/verify_506_spread_alllag.py --mutate` -> `FAIL` (exit 1).
- `python3 scripts/check-research-docs.py` -> PASS.
- Read: `spread-near-constant-proposer-506.md`, `spread-obstruction-506.md`,
  `spread-nearl-506.md`, `joint-input-linear-goal-506.md`.

## Ledger

**Question.** At `h = L`, for spread near-periodic words, does the group-testing
route to the all-lag profile close the uniform `O(nL)` gap? Does the
spread-alllag note's statement, proof and obstruction stand as written?

**Result.** No: group testing with group size `g >= 2` uses
`Theta(g L^3 (u+ln L))` total work, exceeding the `Theta(L^2 (u+ln L))`
budget by a factor `g L`; only `g = 1` (full convolution) is admissible, and
that is the original AC route, not a new one. The density (Lemma NF) and peak
(Lemma PEAK) observations stand. The arithmetic wording and the
most-favourable-case status of the 'mean 1 vs 0' comparison were repaired.
No `O(L)` all-lag primitive and no placement-free `O(nL)`-for-every-`L`
proposer is exhibited. No milestone 2 completion claim.

**Epistemic class.** [proved]: Lemma GT-1, Lemma GT-2 variance order, Theorem
GT tradeoff arithmetic, Corollary GT-C, Lemma PEAK, imported Lemma NF.
[numerical]: verifier's exhaustive small-`L` identity and partition checks.
[judgement]: the 'noise creates `Theta(L)` false peaks' remark; the open
question of an `O(L)` cyclic autocorrelation primitive. Audited now (with
repairs R-SAL-1..R-SAL-3); not Lean-checked.

**Assumptions.** `h = L >= 400`, primitive circular DNA, singleton own-length
spectrum fibre, branching permitted, `n` iid uniform-start oriented reads of
common length `L`, `epsilon = 1/20`, estimator receives neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. Unique-difference class
`H_N(L)`. `X5(3)` read-budget bounds. Scope lock:
`joint-input-linear-goal-506.md`.

**Evidence.** This review; repaired
`docs/research/spread-alllag-506.md`; `scripts/verify_506_spread_alllag.py`;
`spread-near-constant-proposer-506.md`; `spread-obstruction-506.md`;
`spread-nearl-506.md`; `joint-input-linear-goal-506.md`.

**Failed approaches (this note).** Group testing of lags with `g >= 2`:
variance grows as `g^2`, work as `L^2/g`; net work
`g L^3 (u+ln L)`, worse than budget for `g >= 2`. [proved]

**Recommended next packet.** (a) An `O(L)` exact cyclic correlation primitive
for the sparse-plus-noise mark vectors, or a proof that none exists in the
relevant word-RAM model. (b) A non-aggregate placement-free statistic that
locates `d0` without full lag counts (heavy-hitters sketch), with exactness
guarantees. (c) A different reconstruction not requiring a unique-difference
lag (e.g. Lemma BIS 3-deck inversion at prime `L`, uniqueness only).

**Branch and commit.** `research/506-s51-spreadalllagaudit-20261225`
(signed commits, pushed, `git ls-remote` to be verified).

Overall for merge into `optimal-noisy`: **PASS with repairs R-SAL-1..R-SAL-3 (applied)**

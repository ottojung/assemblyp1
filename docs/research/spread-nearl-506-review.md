# Independent audit: spread-nearl-506.md

Audit target: `docs/research/spread-nearl-506.md`
Target verifier: `scripts/verify_506_spread_nearl.py`
Audit branch: `research/506-s51-spreadnearlaudit-20261225` (base `origin/research/506-s51-spreadnearl-20261225` at `2ee2d093`, merged `origin/optimal-noisy` at `fe033c59`)
Scope lock: `docs/research/joint-input-linear-goal-506.md` (issue #506, milestone 2, exactly `epsilon = 1/20`).

This audit does **not** claim milestone 2 completion. Source facts, proofs, finite
computations and judgements are kept distinct.

## Per-item verdicts

1. **Statement / proof / obstruction correct and scoped — PASS with repairs
   (R-SNL-1, R-SNL-2, R-SNL-3).** Lemma SLV's variance identity is correct for
   `2d not equiv 0 (mod L)`; the note's denial of the `2d equiv 0` case was
   wrong (variance is `2 L s0^2` there, not `L s0^2`). Lemma ALV's formula
   `L s0^2 (M + p(D))` and bound `(3/2) M L s0^2` were stale relative to its
   own recompute; the correct form is `L s0^2 (M + q(D) + 2 p(D))` with bound
   `M L s0^2 <= Var <= 2 M L s0^2`. Proposition CO's counting and SNR
   arithmetic are correct, but the "insufficient by a factor
   `Theta(L/(u+ln L)^2)`" phrase was inconsistent with points 1 and 3; corrected
   to `Theta(L ln L/(u+ln L))`. The obstruction is scoped to the chi-quadratic
   route and is not stated as an impossibility theorem. No closure or
   milestone-2 claim is made.

2. **Rerun verifier + `--mutate` — PASS.** Default run prints
   `OK: spread-nearl-506 checks passed` (exit 0). `--mutate` fails with
   `FAIL: (7, ...)` (exit 1), as designed.

3. **Arithmetic checked — PASS.** Constants `s0 = 171/3136`,
   `2/s0^2 = 672.651...`, `1/s0^2 = 336.325...` verified. SLV Monte Carlo on
   `L = 7, 11, 13` (Gaussian, `20000` samples, 15% tolerance) passes. ALV on
   `L = 7, 11` with `M = 3` unpaired lags passes. Full aggregate variance
   `2 L^2 s0^2` passes. Coverage arithmetic (`snr < 2 ln L` for `L in
   {400, 401, 262147}`, `u = 3`) passes. Work comparison at `L = 400` passes.

4. **No closure / milestone-2 claim — PASS.** The note explicitly states it is
   not audited, not Lean-checked, and does not claim milestone 2. The
   obstruction is labelled as a route obstruction, not a lower bound for all
   proposers.

## Repairs applied in place

- **R-SNL-1:** Lemma SLV case split corrected: `Var(X_d) = 2 L s0^2` when
  `2d equiv 0 (mod L)`; `L s0^2` otherwise. Proof rewritten.
- **R-SNL-2:** Lemma ALV formula corrected to
  `Var(A_D) = L s0^2 (M + q(D) + 2 p(D))` with bound
  `M L s0^2 <= Var(A_D) <= 2 M L s0^2`; proof's final line updated.
- **R-SNL-3:** Proposition CO shortfall factor corrected to
  `Theta(L ln L/(u+ln L))`; verifier `factor` updated correspondingly.

## Evidence

- `python3 -I scripts/verify_506_spread_nearl.py` -> `OK: spread-nearl-506 checks passed` (exit 0).
- `python3 -I scripts/verify_506_spread_nearl.py --mutate` -> `FAIL` (exit 1).
- `python3 scripts/check-research-docs.py` -> PASS.
- Read: `spread-near-constant-proposer-506.md`, `spread-obstruction-506.md`,
  `list-completeness-map-v2-506.md`, `joint-input-linear-goal-506.md`.

## Ledger

**Question.** For spread near-periodic words at `h = L`, is there an
`O(L)`-per-read, placement-free proposer that is `O(nL)` for every `L`? Does
the spread-nearl note's obstruction (Proposition CO) and variance identities
(Lemma SLV, Lemma ALV) hold as stated?

**Result.** The obstruction statement stands after repairs: an `O(L)`-work read
computes at most `O(1)` lag values, so each of the `L` candidate lags receives
only `O(u+ln L)` of the `O(L(u+ln L))` reads; combined SNR
`O((u+ln L)/L)` is below the `2 ln L` detection threshold. The variance
identities hold (SLV: `L s0^2` or `2 L s0^2` depending on `2d`; ALV:
`L s0^2(M+q+2p)`). Neither an `O(L)` all-lag primitive nor an `o(L)`-variance
statistic is known. No milestone 2 completion claim.

**Epistemic class.** [proved]: Lemma SLV (after repair), Lemma ALV (after
repair), Proposition CO's counting and SNR arithmetic, Corollary SLV.
[numerical]: Monte Carlo variance checks on small `L`. [judgement]: existence of
an `O(L)` all-lag primitive or `o(L)`-variance statistic; the suggestion that
no such statistic exists. Audited now; not Lean-checked.

**Assumptions.** `h = L >= 400`, primitive circular DNA, singleton own-length
spectrum fibre, branching permitted, `n` iid uniform-start oriented reads of
common length `L`, `epsilon = 1/20`, estimator receives neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. Chi-quadratic class with
`s0 = 171/3136`. `X5(3)` read-budget bounds. Scope lock:
`joint-input-linear-goal-506.md`.

**Evidence.** This review; repaired
`docs/research/spread-nearl-506.md`; `scripts/verify_506_spread_nearl.py`;
`spread-near-constant-proposer-506.md`; `spread-obstruction-506.md`;
`list-completeness-map-v2-506.md`; `joint-input-linear-goal-506.md`.

**Failed approaches.** None new in this audit; the note's own failed
approaches (single Fourier mode, random `O(1)`-lag monitoring, sparse pair
enumeration, batching with random signs) stand as recorded.

**Recommended next packet.** (a) Independent post-repair check of the variance
identities and factor wording. (b) Computational front on the `O(L)` all-lag
primitive question for the sparse-plus-noise vectors that occur, or a lower
bound for that vector class in word-RAM. (c) In parallel, the `p | L`
near-periodic extension and the long-run few-run proposer remain separate
fronts.

**Branch and commit.** `research/506-s51-spreadnearlaudit-20261225`
(signed commits, pushed, `git ls-remote` to be verified).

Overall for merge into `optimal-noisy`: **PASS with repairs R-SNL-1..R-SNL-3 (applied)**
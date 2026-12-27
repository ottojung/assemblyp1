# Audit: spreadnearperiodic3 tradeoff repair packet (#506 M2)

Status: independent audit note (session 51, 2026-12-27). This audit does not
close milestone 2 and makes no new theorem/closure claim.

## Packet audited

- Target branch: `origin/research/506-s51-spreadnearperiodic3repair2-20261226`
- Target commit: `dd78042a` (`Repair spreadnearperiodic3 tradeoff audit R-SNP3-1..R-SNP3-5 (#506 M2)`)
- Parent / base: `f91c8183` = current `origin/optimal-noisy` tip at audit time
- Prior audit: `1928b0a1` (`docs/research/spreadnearperiodic3-506-audit.md`, not on optimal-noisy) listing R-SNP3-1..R-SNP3-5
- Original packet audited there: `003042e0` / `be0946ca`

Files reviewed (target branch):
- `docs/research/spreadnearperiodic3-tradeoff-506.md`
- `docs/research/verify_506_spreadnearperiodic3_tradeoff.py`

Context read on `origin/optimal-noisy`:
- `docs/research/joint-input-linear-goal-506.md` (scope lock)
- `docs/research/spread-nearperiodic2-alllag-506.md`
- `docs/research/spread-near-constant-proposer-506.md`

## Checks run

- `python3 -I /tmp/opencode/verify_506_spreadnearperiodic3_tradeoff.py`
  (copy of target-branch verifier): `OK: all spreadnearperiodic3 tradeoff checks passed` (EXIT 0).
- `python3 -I /tmp/opencode/verify_506_spreadnearperiodic3_tradeoff.py --mutate`:
  exits 1 with `[A]`, `[B]`, `[C]` failures (`EXIT:1`).
- `python3 scripts/check-research-docs.py`: passes on this audit branch after
  adding this audit note.
- Merge-cleanliness:
  `git merge-base origin/optimal-noisy origin/research/506-s51-spreadnearperiodic3repair2-20261226`
  is `f91c8183`; `git merge-base --is-ancestor origin/optimal-noisy ...` is true.
  Diff adds only the two packet files (`docs/research/spreadnearperiodic3-tradeoff-506.md`,
  `docs/research/verify_506_spreadnearperiodic3_tradeoff.py`); no deletions.

## Repair status (R-SNP3-1..R-SNP3-5)

PASS (all applied).

- **R-SNP3-1 (applied).** KB-3 proof now uses the Moore-Penrose inverse `C^+`
  (`mu_d^T C^+ mu_d`) consistently with Lemma KB-2, not `C^{-1}`. This is
  mathematically appropriate since `mu_d = A e_d in col(A) = col(C)` (N positive
  diagonal) and degenerate kernel collections are in principle possible.
- **R-SNP3-2 (applied).** Verifier [C] FOLD-3 check now tests the stated ratio
  `W_r / N(d0)` for every `d0` in the class (`ratio = W / N(d0)` inside the
  `for d0 in ds` loop), not `W/Fraction(L)`.
- **R-SNP3-3 (applied).** FOLD-3 statement/proof now says "For any class `r`"
  (not "nonzero class"), uses `W_r := sum_{d in class} N_d` consistently, and
  states `W_r s0^2 c^2` for the class-restricted null variance (avoiding the
  `s_r L s0^2 c^2` form that is only exact when no half-lag is present). The
  bound `W_r / N_{d_0} in [(K-1)/2, K]` is stated and the proof gives the
  per-case ratio formula (full lag: full-lag count plus 1/2 if half-lag present;
  half-lag d0: `2*(#full lags)+1`).
- **R-SNP3-4 (applied).** Verifier [C] comment and code are aligned: both
  indicate primes up to 1000 and 262147; code loops `for p in range(2, 1001)`
  with an `is_prime` test and also checks `p=262147`.
- **R-SNP3-5 (applied).** "chip-quadratic" typo is gone; §Scope and limits reads
  "fixed chi-quadratic kernel collection".

Non-blocking residual note (not a repair request): the FOLD-3 proof's final
summary sentence ("class contains between (K-1)/2 and K members of D_all...")
conflates member count with the ratio `W_r/N_{d_0}`; the stated ratio formula
and bound are correct, and verifier [C] checks the ratio directly (including
the half-lag-d0 case where ratio reaches `K` while member count is smaller).
No claim is strengthened or weakened.

## Scope / claim discipline

PASS.

- Scope lock restated and respected (exactly `epsilon=1/20`, `h=L>=400`,
  primitive circular singleton own-length `L`-spectrum fibre, iid uniform-start
  oriented reads, common length `L`, estimator gets neither `h` nor `B`,
  target `N_A <= C N*(B,L,delta)`, worst-case word-RAM `O(nL)`).
- No other noise rate, no general lower bound, and no milestone-2 completion
  claimed.
- KB-3/KB-4 lower-bound claim is explicitly scoped to fixed chi-quadratic
  kernels under a labelled Gaussian surrogate ("proved in the Gaussian
  surrogate"), not a discrete-channel or word-RAM lower bound.
- Folding claims are exact combinatorics / read-multiplier accounting; no
  closure claim.
- Proved/conjectured/open/judgement labels are present; ledger separates proved,
  Gaussian-surrogate, judgement, and open items.

## Mathematical audit

PASS (repair-audit focus; no new theorem claim).

The prior audit's KB-1/KB-2/FOLD-1/FOLD-2/FOLD-4/Corollary FOLD-5 PASS
assessments remain applicable to the unchanged mathematical content. The
repaired points were rechecked:

- KB-3: Fano/data-processing/KL chain remains correct under the stated Gaussian
  surrogate; `C^+` is the right inverse form given `mu_d in col(C)`.
- FOLD-3: ratio formula is correct. For a full lag `d_0`, `W_r/N_{d_0}` equals
  the number of full lags in the class plus 1/2 if the half-lag is present; for
  half-lag `d_0`, it equals `2*(#full lags in class)+1`. Both lie in
  `[(K-1)/2, K]` and are covered by verifier cases (including `L=12,q=4,K=3`,
  class containing the half-lag).
- FOLD-4: primality/divisor argument unchanged and correct.

## Verifier audit

PASS.

- Standalone, standard library, no randomness, exact `Fraction` arithmetic in
  algebraic blocks. `--mutate` flips one assertion per block and exits 1.
- [A] tests KB-1 moments/covariance/means by exhaustive 2^L enumeration.
- [B] tests KB-2 bound/equality exactly (rationals) and KB-4 Fano/constants.
- [C] tests FOLD-1 exhaustively, FOLD-2 witnesses, FOLD-3 ratio bound with the
  stated `N(d0)` denominator per class member, and FOLD-4 divisors/primality.

## Merge / integration

PASS.

Branch is based on current `origin/optimal-noisy` (`f91c8183`) and adds only the
two packet files. The prior blocking merge-cleanliness failure (branch based on
`0ce10c34`, would delete current optimal-noisy files) is resolved.

## Verdict

- Repairs R-SNP3-1..R-SNP3-5: **PASS** (all applied).
- Mathematical/proof content: **PASS** (no new theorem/closure claim).
- Verifier execution: **PASS** (passes; `--mutate` fails).
- Scope lock / claim discipline: **PASS**.
- Merge-cleanliness vs current `origin/optimal-noisy`: **PASS**.

No milestone-2 closure. Recommended next packet: independent audit/integration
consideration for this repaired packet only if desired; otherwise continue the
planned #506 M2 work (Conjecture ALL-C / uniform `O(nL)` proposer remains open).

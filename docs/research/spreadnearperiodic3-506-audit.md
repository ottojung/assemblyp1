# Audit: spreadnearperiodic3 tradeoff packet (#506 M2)

Status: independent audit note (session 51, 2026-12-27). This audit does not
close milestone 2 and makes no new theorem/closure claim.

## Packet audited

- Target branch: `origin/research/506-s51-spreadnearperiodic3-20261226`
- Target commit: `003042e0` (`ledger: spreadnearperiodic3 tradeoff packet (#506)`)
- Content commit: `be0946ca` (`research: quantitative kernel budget and folding tradeoff at h=L (#506 M2)`)
- Base claimed by note: `origin/optimal-noisy` at `0ce10c34`
- Current `origin/optimal-noisy` at audit time: `4aa09e1d` (merge 612)

Files reviewed:
- `docs/research/spreadnearperiodic3-tradeoff-506.md`
- `docs/research/verify_506_spreadnearperiodic3_tradeoff.py`
- `docs/research/joint-input-linear-goal-506.md` (scope lock)
- context notes on `origin/optimal-noisy`: `spread-nearperiodic2-alllag-506.md`,
  `spread-near-constant-proposer-506.md` (QS/SNC/COP/RC sections), `spread-gain-506.md`,
  `spread-obstruction-506.md`

## Checks run

- `python3 -I /tmp/opencode/verify_506_spreadnearperiodic3_tradeoff.py`
  (copy of target-branch verifier): `OK: all spreadnearperiodic3 tradeoff checks passed`.
- `python3 -I /tmp/opencode/verify_506_spreadnearperiodic3_tradeoff.py --mutate`:
  exits 1 with `[A]`, `[B]`, `[C]` failures (`EXIT:1`).
- `python3 scripts/check-research-docs.py`: passes on this audit branch after
  adding this audit note.
- Merge-cleanliness:
  `git merge-base origin/optimal-noisy origin/research/506-s51-spreadnearperiodic3-20261226`
  is `0ce10c34` (ancestor of the target), but
  `git merge-base --is-ancestor origin/optimal-noisy origin/research/506-s51-spreadnearperiodic3-20261226`
  is false because `origin/optimal-noisy` has advanced to `4aa09e1d`.

## Scope / claim discipline

PASS.

- Scope lock is restated and respected (exactly `epsilon=1/20`, `h=L>=400`,
  primitive circular singleton own-length `L`-spectrum fibre, iid uniform-start
  oriented reads, common length `L`, estimator gets neither `h` nor `B`,
  target `N_A <= C N*(B,L,delta)`, worst-case word-RAM `O(nL)`).
- No other noise rate, no general lower bound, and no milestone-2 completion is
  claimed.
- The new lower-bound claim is explicitly scoped to fixed chi-quadratic kernels
  under a labelled Gaussian surrogate (Lemma KB-3 / Corollary KB-4). This is
  stated as "proved in the Gaussian surrogate", not as a discrete-channel or
  word-RAM lower bound.
- Folding claims are exact combinatorics / read-multiplier accounting, not a
  closure.
- Proved/conjectured/open/judgement labels are present. The ledger separates
  proved, Gaussian-surrogate, judgement, and open items.

## Mathematical audit

PASS with repairs.

### KB-1 (exact mean/null covariance) — PASS
The expansion is correct: on the null word independence and `E chi = 0` kill
cross terms, giving `Cov(Q_w,Q_v)=s0^2 sum_{d in D_all} N_d w(d)v(d)`. For a
two-defect genome at `{0,d0}` (true letters `!=a`), only the ordered pairs
`(0,d0),(d0,0)` survive and `E chi = 1` at a defect, hence `E Q_w = w(d0)`.
The note correctly observes the mean depends on defect-ness, not on the defect
letter. Verifier [A] checks the moments and enumerates all `2^L` marked patterns
for `L=5,6,7`, including two-defect means.

### KB-2 (Mahalanobis trace bound) — PASS
The pseudoinverse/projection argument is correct: `mu_d = b_d/sqrt(N_d)`,
`C = s0^2 B B^T`, `mu_d^T C^+ mu_d = (1/(s0^2 N_d)) b_d^T (B B^T)^+ b_d`,
and `P=B^T (B B^T)^+ B` is the orthogonal projection onto `row(B)` with
`0 <= P_{dd} <= 1`, `trace P = rank(B) <= q`. With `N_d >= L/2` this gives
`sum_{d in D_hyp} mu_d^T C^+ mu_d <= 2q/(s0^2 L)`. For odd `L`, `D_hyp=D_all`,
`N_d=L`, and `trace P = rank(A)`, giving the stated equality (full row rank
gives `q`). Verifier [B] checks the bound/equality exactly in rationals for
`L=5..10` and Vandermonde kernels.

### KB-3 / Corollary KB-4 (Gaussian-surrogate Fano budget) — PASS with repair
The Fano/data-processing/KL chain is standard and correct under the stated
Gaussian surrogate: `I(D;X) <= (n/(2m)) sum_d KL(N(mu_d,C)||N(0,C)) =
(n/(2m)) sum_d mu_d^T C^+ mu_d <= n q/(m s0^2 L)`. The arithmetic in
Corollary KB-4 is correct (`s0^2/2 ~ 0.0014865`, giving the 15000 example
`~9.9e-8`). The surrogate assumption is explicit and the non-claims are clear.

Repair R-SNP3-1 (notation): the proof writes `C^{-1}` twice but KB-2 uses
`C^+` and singular `C` is possible in principle (degenerate kernel collection).
Since `mu_d in col(C)`, the KL formula should use `C^+` (or state invertibility).
This does not affect the checked full-rank cases.

### FOLD-1 (quotient identity) — PASS
The counting identity is exact: `k-j == r mod q` iff `k = j+r+a*q` for a unique
`a in {0,...,K-1}` when `q|L`. Verifier [C] exhaustively checks all binary
vectors for `L<=10` and all divisors `q|L` (plus `L=12`).

### FOLD-2 (alias collision) — PASS
For uniform rotation `R`, residue classes of defects are `(R mod q, (R+d) mod q)`
with `R mod q` uniform on `Z_q`; for `d'==d mod q` this is the same random
multiset. Conditional on the class-level defect counts, folded marked counts are
independent Binomial mixtures over disjoint residue classes, so the joint law of
`u^{(q)}` is identical under `H_d` and `H_{d'}`. The verifier gives concrete
collision witnesses (`L=8,q=2,{0,1}` vs `{0,3}`; `L=6,q=2`) and confirms the full
`N` vectors differ.

### FOLD-3 (variance inflation) — PASS with repairs
The variance-ratio content is correct: for a quotient-symmetric kernel, class
weight is `W_r = sum_{d in class} N_d`, a single-lag weight is `N_{d0}`, and
`W_r/N_{d0} in [(K-1)/2, K]` holds (generic classes give `K`; self-inverse/half-
lag classes give the endpoints). The verifier confirms `W/L` in this range over
the checked cases.

Repairs:
- R-SNP3-2 (statement/verifier mismatch): the note states `W_r/N_{d0}` but the
  verifier checks `W/Fraction(L)`. Both are true here; the verifier should test
  the stated denominator (`N(d0)` for `d0` in the class, or the min/max over
  `d0` in the class) to match the lemma.
- R-SNP3-3 (wording): "For any nonzero class r..." conflicts with "lower endpoint
  at the zero class"; also `s_r L s0^2 c^2` is only exact when no half-lag is in
  the class (otherwise `W_r s0^2 c^2`). Rephrase to "for any class r" and use
  `W_r` consistently.

### FOLD-4 / Corollary FOLD-5 — PASS
Prime `L` has only trivial divisors; cyclic quotient compatibility requires
`q|L`. Corollary FOLD-5 is labelled as judgement/route interpretation and does
not claim closure. Verifier [C] checks primality/divisors for the listed primes
including 262147.

## Verifier audit

PASS with minor repairs.

- Standalone, standard library, no randomness, exact `Fraction` arithmetic in
  algebraic blocks. `--mutate` flips one assertion per block and exits 1.
- [A] directly tests KB-1 moments/covariance/mean identities.
- [B] directly tests KB-2 bound/equality and the Fano-bracket/constants used by
  KB-4.
- [C] directly tests FOLD-1/2/3/4.
- R-SNP3-4 (comment mismatch): [C] comment says "primes up to 1000" but code
  checks an explicit small list. Align comment and code.
- R-SNP3-5 (minor typo): "chip-quadratic" in §Scope and limits should be
  "chi-quadratic".

## Merge / integration

FAIL (blocking).

The target branch is not merge-clean against current `origin/optimal-noisy`.
It is based on `0ce10c34`, while `origin/optimal-noisy` is now `4aa09e1d`
(merge 612). A diff of `origin/optimal-noisy..origin/research/506-s51-spreadnearperiodic3-20261226`
shows the target branch would delete current optimal-noisy files:
`docs/research/twoblockcertsband-506-audit.md`,
`docs/research/twoblockcertsband-506.md`,
`docs/research/verify_506_twoblockcertsband.py`.

The packet content itself is additive, but the branch must be rebased/recreated
on current `origin/optimal-noisy` (or equivalent merge-clean repair) before
integration.

## Verdict

- Mathematical/proof content: **PASS with repairs** (R-SNP3-1..R-SNP3-5, all
  minor; no claim-strengthening repair needed).
- Verifier execution: **PASS** (passes; `--mutate` fails).
- Scope lock / claim discipline: **PASS**.
- Merge-cleanliness vs current `origin/optimal-noisy`: **FAIL** (blocking).

Recommended next packet: repair R-SNP3-1..R-SNP3-5 on a branch based on current
`origin/optimal-noisy` (preserving the note's claim scope), then re-run the
verifier and `python3 scripts/check-research-docs.py`. No milestone-2 closure.

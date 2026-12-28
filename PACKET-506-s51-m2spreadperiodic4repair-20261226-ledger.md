Question: Repair `origin/research/506-s51-m2spreadperiodic4-20261226` at `3e2d096c` per audit `origin/research/506-s51-m2spreadperiodic4audit-20261226` (17a7e836, PASS with repairs R-SP4-1..R-SP4-2): fix SP-3 proof justification (monotonicity sentence invalid for small L) and state SL-1 sampling model as independent uniform draws with replacement. No new theorem/closure claim; scope lock #506 M2 intact.

Result: Applied R-SP4-1 (replaced invalid "derivative of x^2-x is positive for x >= 1/2" monotonicity justification with the factorization E[Z(Z-1)] - (L^2/400 - L/400) = (9f/10)(L/10 + 9f/10 - 1), valid for all L>=2, f>=0) and R-SP4-2 (explicit "with replacement" iid uniform sampling model in Lemma SL-1 statement and proof). Verifier `python3 -I docs/research/verify_506_spreadnearperiodic4_sparsepair.py` PASS; `--mutate` exits 1 with one flipped assertion per block [A]-[E]. `python3 scripts/check-research-docs.py` PASS. No verifier code changed (audit confirms verifier already correct).

Epistemic class: Research-note repair (statement-level proof justification and sampling-model clarity). No change to any proved result; bound still true. Not a Lean check, not a milestone completion, not a general lower bound.

Assumptions: #506 scope lock (epsilon=1/20, primitive circular singleton own-length L-spectrum fibre truths, h=L>=2, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B, target N_A <= C N*(B,L,delta) uniformly in B>=L, 0<delta<=1/8, worst-case word-RAM O(nL)). Branch based on origin/optimal-noisy at fadd9b7f (source commit 3e2d096c cherry-picked as two new files). No other noise rate considered.

Evidence: docs/research/spreadnearperiodic4-sparsepair-506.md diff (12 insertions, 3 deletions, 1 file). Verifier outputs OK. check-research-docs.py passed. Commit signed by Otto Jung key. Push verified via ls-remote.

Failed approaches: None new; the audited note's own failed approaches (sparse marked-pair enumeration; random lag sampling) accepted as stated.

Recommended next packet: (a) Re-audit the repaired note (expected quick PASS); (b) structural method separating defect-defect signal from noise-noise pairs without materializing all marked pairs, or a lower bound/obstruction showing why separation is impossible within O(nL) (S1-S3 / ALL-C); (c) non-quadratic placement-free proposer component with explicit SNR/cost; (d) rigorous-impossibility fallback if (b),(c) fail.

Branch/commit: `research/506-s51-m2spreadperiodic4repair-20261226` @ `e133284d3a9648fedb14e5bf34e5949417cceaec`. Signed (Otto Jung key), pushed to origin, verified via ls-remote.

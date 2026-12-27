Question: Independent audit of the spread near-periodic all-lag packet `origin/research/506-s51-spreadnearperiodic2-20261226` at `6e6652fb` (#506 M2, audit-first).

Result: PASS with repairs R-SNP-1..R-SNP-5. The investigation is precise and correctly distinguishes proved/conjectured/open; no new theorem or closure claim; scope lock intact; verifier passes post-repair; merge-clean against `origin/optimal-noisy`. Substantive defect: `s0` convention clash (printed `672.65/L` vs written `s0^2 = 171/3136`); repaired to `s0 = 171/3136` with `s0^2 = (171/3136)^2`. Audit note: `docs/research/spreadnearperiodic2-506-audit.md`. Audited files copied with repairs: `docs/research/spread-nearperiodic2-alllag-506.md`, `docs/research/verify_506_spread_nearperiodic2_alllag.py`. Independent verifier: `docs/research/verify_506_spreadnearperiodic2_audit.py`.

Epistemic class: Audit note; no new mathematical claim; no Lean. Repairs are statement-level (convention and documentation), not changes to any proved result.

Assumptions: #506 scope lock; exactly epsilon = 1/20; h = L; the audited note's own assumptions.

Evidence: Independent exact re-verification blocks [A]-[E] (auditor's script); audited script post-repair (OK); `scripts/check-research-docs.py` (passed). Spread note audited Proposition QS.

Failed approaches: None new; the audited note's own failed approaches accepted as stated.

Recommended next packet: (a) Produce an O(L) binary-autocorrelation algorithm for density Theta(1) inputs or a word-RAM lower bound; (b) investigate sub-convolution methods for the sparse-plus-noise structure; (c) if (a) fails, invoke the rigorous-impossibility fallback and keep Theorem SNC's length-capped rows.

Branch/commit: `research/506-s51-spreadnearperiodic2audit-20261226` @ `fdb1028fe15e8db9d721c4aec367cd8d0185cc45`. Signed (Otto Jung key), pushed to origin, verified via ls-remote.

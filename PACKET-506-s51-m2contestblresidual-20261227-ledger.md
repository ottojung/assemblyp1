Question: Small exact checked step on B=L log-close rivals (contest residuals beyond C/R(k)): package the near-period orbit of the two closest alignments into an exact reusable constraint (subadditivity + Lipschitz), building on merged contest-residual / near-twin notes. Scope lock intact; no new theorem/closure claims.

Result: Added docs/research/bl-logclose-orbit-506.md and docs/research/verify_506_bl_logclose_orbit.py. For any non-SEP* B=L rival pair (beta(g,S)>0.40, g,S in P_L primitive), the shift delta between the two closest alignments is a genuine log-near-period of both words (1 <= D_g(delta) <= e_(1)+e_(2) < tau_*(L)), and along its orbit in Z_L the profile is D_g(delta)-Lipschitz while self-distances are subadditive, so near-periodicity propagates to multiples k*delta while k*D_g(delta) < tau_*(L). Symmetric copy for S. No member of Family I exhibited or excluded. Verifier: OK (3748892 checks); --mutate fails.

Epistemic class: Proved in note by elementary triangle inequality plus imported Lemma S / bl-logclose-profile Proposition; not Lean-checked. Finite verifier is sanity check.

Assumptions: Scope lock docs/research/joint-input-linear-goal-506.md; epsilon=1/20; L>=2; non-SEP* B=L pair as in Family I; g,S primitive (subset of P_L).

Evidence: verify_506_bl_logclose_orbit.py (OK); scripts/check-research-docs.py (passed). Signed commit on branch.

Failed approaches: None (small obstruction extraction, not a closure attempt).

Recommended next packet: Use the orbit Lipschitz/subadditivity form to bound how many orbit points can be close given the polarization, or combine with composition (letter counts) to constrain which near-periods delta (and gcd(L,delta)) can occur in a non-SEP* pair.

Branch: research/506-s51-m2contestblresidual-20261227
Commit: 06c51a158441cece109191e2525e134d1b56a0c7 (work); ledger committed alongside.

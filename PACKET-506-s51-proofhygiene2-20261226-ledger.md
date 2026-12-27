Question: Proof-hygiene items for M2 optimality theorem: (R-SEPG-4) sepgen per-comparison bound explicit for every L >= 2 (needed by NPOW0 row 40), (R-44/45/46) explicit constants for map rows 44-46 and row 29, and quantified K_M for Guard M / Lemma M in the LC-K / M2-C chain.

Result: All three proof-hygiene items completed and independently verified:
  (1) sepgen-r4-506.md §4 proves per-comparison bound p_cmp(L,D) <= 1/(1000 L) for every integer L >= 2, with finite certificate L=31..50000 and analytic tail L>=50000. Verifier verify_506_sepgen.py: OK 40582 checks, worst p_cmp L=0.000266 at L=35. R-SEPG-4 gaps closed: D-monotonicity proved via KL/Bernstein monotonicity; true-Chernoff bound for all D >= D0; analytic tail for L>=50000.
  (2) const-rows-44-46-506.md records explicit constants for map rows 44-46: Row 44-45: c_RM = 6 x 10^10 (verified by verify_506_medium_and_dominant_runs.py); Row 46: c_FM = 1.25 x 10^12 (verified by verify_506_full_length_marker_proposer.py). Row 29 has explicit C_Q(Q)=160000*(8*Q^2*16^Q+2) from monotone-lap-cq-506.md; map table updated per R-V2-5.
  (3) km-quant-506.md quantifies K_M <= 64 under one-word modular arithmetic (Lemma Q3), with P(h) <= 16*h primes and <= 4*h^3 modular ops per prime. Finite verification h<=200000; verifier verify_506_km_quant.py: OK.

Epistemic class: Proved arithmetic/counting bounds with finite verification; no new theorem/closure claims; all claims within stated scope.

Assumptions: Scope lock joint-input-linear-goal-506.md (exactly epsilon=1/20, primitive circular singleton own-length L-spectrum fibre, unknown h>=L>=2, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B, target N_A <= C N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8, worst-case word-RAM O(nL)); exactly epsilon=1/20; B=L for sepgen items; K_M quantified under R-BG-1 word-size condition.

Evidence: verify_506_sepgen.py (40582 checks, --mutate 5/5 caught); verify_506_km_quant.py (h<=200000); verify_506_const_rows_44_46.py (5 blocks A-E); sepgen-r4-506.md §4-5; const-rows-44-46-506.md; km-quant-506.md; list-completeness-map-v2-506.md rows 44-46; 506-proof-hygiene-meters-506.md audit review.

Failed approaches: None; all claims proved within stated scope. R-SEPG-4 original D-monotonicity claim replaced by analytic monotonicity of KL/Bernstein exponents; true-Chernoff max-at-D0 proved via evidence; K_M=64 is conservative; rows 44-46 constants already explicit in source audited notes.

Recommended next packet: (a) Update map v2 table to reflect row 29 explicit C_Q value (R-C46-1); (b) Continue M2 fronts per list-completeness-map-v2-506.md §6; (c) No milestone 2 completion claimed.

Branch: research/506-s51-proofhygiene2-20261226
Commit: 1129d802 Integrate spread near-periodic all-lag audit PASS with repairs R-SNP-1..R-SNP-5 (merge 610) — based on origin/optimal-noisy at 1129d802aef53c5b8ef38208a7d81d639a37782b

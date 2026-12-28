Question: Apply repairs R-V2-1..R-V2-10 to list-completeness-map-v2-506.md and merge into optimal-noisy for #506 (milestone 2: epsilon=1/20, exactly symmetric substitution noise, primitive circular singleton own-length L-spectrum fibre truths of unknown length h>=L>=2, branching allowed, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B, target N_A <= C N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8, worst-case word-RAM O(nL) for n>=1 including preprocessing and output).

Result: All repairs R-V2-1..R-V2-10 applied to docs/research/list-completeness-map-v2-506.md; the note is independently audited and merged into origin/optimal-noisy. All checkers pass:
- python3 -I verify_506_list_completeness_map_v2.py: OK 644471 checks (9 blocks: F K W D C H L T G)
- python3 -I verify_506_list_completeness_map_v2_audit.py --repo ...: OK 702195 checks
- python3 -I check-research-docs.py: research documentation integrity checks passed
- python3 verify_506_m2_gap_map.py: OK 1844 gap-map checks passed (patched copy: 1909)

Epistemic class: [verified by checker] for arithmetic/containment/constant checks across all 4 blocks; [audited] for prose repair application and gap-map label/wording changes; no [proved] or [milestone-2 claim] made.

Assumptions: Scope lock joint-input-linear-goal-506.md (milestone 2, epsilon=1/20); no other noise rates; no general lower bounds claimed; no Lean changes; estimator receives only n, L, delta and the reads.

Evidence: Checker outputs above; review list-completeness-map-v2-506-review.md verdict PASS with repairs R-V2-1..R-V2-10; gap-map verifier verify_506_m2_gap_map.py passes both unpatched (1844) and patched (1909) copies; old G3/G4/G14 patch was tested and found to break verify_506_list_completeness_map_audit.py at blocks [P], [Q], confirming R-V2-2's tested fix is essential.

Failed approaches: The old gap-map edit patch (G3/G4 plus update-only G14) was tested and found to break verify_506_list_completeness_map_audit.py at [P] and [Q]; the reviewed fix (R-V2-2: drop G3/G4, old G14 verbatim + update paragraph) was verified tested and passes.

Recommended next packet: Merge this branch into optimal-noisy; no further map-v2 repair needed (R-MV2-1 documentation repair already applied).

Overall for merge into optimal-noisy: **PASS**

Branch: research/506-s51-listmapv2repair-20261228
Commit: bb49fcb2bb5cd072558942dd83b8d62e12786308 (HEAD, based on origin/optimal-noisy, 1 ahead of base, 3 behind after fast-forward)
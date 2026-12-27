Question: M4: paper Section 8 epsilon=1/20 result with Lean links and paper builds, once M2 is stated as one theorem (#506 M4, priority 8). Check scope lock intact; no new theorem/closure claims; run checks and verifiers; finish with signed commit and ledger on research/506-s51-m4paper-20261226.

Result: Base origin/optimal-noisy 0ce10c34 already contained the Section 8 epsilon=1/20 conditional theorem (thm:noisy-linear-optimal-conditional), Lean endpoint index, B=L formalized word-RAM guard, and M2 support-note references. Reproducing the paper build exposed a real M4 defect: paper/build.sh failed in generate-proof-links.py with "Proof links disagree with status: bal-two-meters-synthesis, partial", because six unformalized research-note ledger rows were labelled partial (Partially kernel-checked) without any LeanProof link. Added a non-Lean status kind note (Research note (not Lean-checked)) in paper/generate-proof-links.py, relabelled those six support rows to note in paper/sections/b-epistemic-ledger.tex (preserving all no-closure/no-Lean caveat text), explained the unformalized status in Appendix B, updated the three affected Section 8 verifiers and added a test-proof-links regression. No Lean source, theorem, closure claim, scope, or Section 8 statement changed. Details in docs/research/paper-build-repair-506.md.

Scope lock: intact. Exactly epsilon=1/20 symmetric substitution; unknown-length primitive circular singleton own-length L-spectrum fibre truths h>=L>=2; branching allowed; common read length L; length-blind estimator; uniform N_A <= C N*(B,L,delta) target; worst-case word-RAM O(nL). No other noise rates, fixed-L extension, known-length-only algorithm, heterogeneous read lengths, engineering/benchmark, exact leading constants, general lower bound, or milestone closure claim. U_a and U_b remain nonempty; thm:noisy-linear-optimal-conditional remains conditional; milestones 2, 3 and 4 are not claimed complete.

Evidence: Before repair, sh paper/build.sh failed with the ValueError above. After repair: sh paper/build.sh exit 0, Output written on main.pdf (128 pages), 0 fatal TeX errors and 0 undefined references/citations in paper/main.log; python3 paper/verify-proof-links.py paper/lean-proof-links.tex paper/main.pdf with Poppler reports all declaration links, visible commit URL and full date verified; python3 paper/test-proof-links.py 12 tests OK; python3 scripts/verify_tex_reference_tokens.py PASS; scripts/verify_506_paper_section8.py plus parts 2-8 and row_constants all OK; scripts/check-headlines.py OK (100 numbered results, 133 Headlines statements, 52 MainResults signatures); scripts/check-research-docs.py pass.

Epistemic class: [operational] build/verifier/log checks; [judgement] status-label repair. No new mathematical claim or evidence upgrade.

Assumptions: Base origin/optimal-noisy at 0ce10c34; repository Guix manifest; local Guix store Poppler for PDF link verification.

Failed approaches: Adding LeanProof links for the six research notes would invent nonexistent declarations; removing the rows would drop existing honest evidence references. Neither was done.

Recommended next packet: Continue M2 residual work (U_a/U_b) and M3 Lean assembly; when M2 is stated as one theorem, rewrite Section 8 unconditionally and re-run the build/link verifiers. Do not claim closure yet.

Branch: research/506-s51-m4paper-20261226
Commit: (this commit)

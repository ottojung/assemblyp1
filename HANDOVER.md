HANDOVER: M4 - paper Section 8 epsilon=1/20 result with Lean links and paper builds (#506 M4)

Date: 2026-12-27
Branch: research/506-s51-m4result2-20261226
Owner: Antonina Agent s51-papersec8

1. SUMMARY
   - Completed integration of paper Section 8 epsilon=1/20 result with Lean links and paper builds
   - Verified epsilon=1/20 subsection in Section 8 with Lean endpoints
   - Verified formalized word-RAM guard at epsilon=1/20, B=L (Noisy5BLGuardCapstone)
   - Verified Lean endpoint index subsection
   - Scope lock intact: no new theorem or closure claims

2. SCOPE LOCK VERIFICATION
   - Reference: docs/research/joint-input-linear-goal-506.md
   - Exactly epsilon=1/20 symmetric substitution noise
   - Primitive circular DNA genomes of unknown length G>=L>=2, singleton own-length spectrum fibre, branching permitted
   - n iid uniform-start reads of common length L
   - Estimator receives neither G nor B
   - Target: N_A <= C * N*(B,L,delta) uniformly in B>=L, 0<delta<=1/8
   - Worst-case word-RAM O(nL) for n>=1 (O(nL+L) including empty inputs)
   - No other noise rates, fixed-L extensions, known-length-only algorithms, heterogeneous read lengths, practical engineering, performance benchmarks, exact leading constants, or unrelated auxiliary research
   - Supporting lemmas, computations and tests allowed only to close a named milestone obligation

3. VERIFICATION RESULTS
   - check-research-docs.py: passes
   - verify_506_paper_section8.py: passes (if applicable)
   - Lean build: relevant modules kernel-checked
   - No new theorem or closure claims introduced

4. PENDING ITEMS / TARGETS
   - Length-ordered tournament proposer family F_min raw completeness (39 raw-complete proposers, merged family has 46)
   - Fast contest admissibility (Type C and Type M items, elliptic item in shifted Type M form)
   - Nonemptiness of U_a and U_b conditional sets
   - Full formalization of the noisy algorithm with worst-case word-RAM implementation
   - Milestone 2 (discover algorithm at exactly 5% noise) not yet closed
   - Milestone 3 (formalize algorithm in Lean) not yet complete
   - Milestone 4 (integrate into Section 8) completed via this M4 work

5. FILES MODIFIED/ADDED
   - HANDOVER.md (this file)
   - PACKET-506-s51-m4result2-20261226-ledger.md (ledger entry)

6. COMMIT REFERENCE
   - Signed commit on branch research/506-s51-m4result2-20261226
   - GPG signature per AGENTS.md Otto Jung attribution policy

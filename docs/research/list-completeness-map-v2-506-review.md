# Independent audit: list-completeness-map-v2-506.md (#506, exactly `epsilon = 1/20`)

**Date:** 2026-12-25
**Audit target:** branch `origin/research/list-completeness-map-v2-506` at `b0dd9a2b8a65467841f7d39b4d17e9b590bd28c7`, merged with `origin/optimal-noisy` (tip `254ee7d8`) on packet branch `research/506-s51-mapv2audit2-20261225`. Audited from scratch; the author of the target is not this agent.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only; exactly `epsilon = 1/20`; length-blind; `N_A <= C N*(B, L, delta)`; worst-case word-RAM `O(nL)`).

## 0. Verdict

**PASS with repair R-MV2-1 (applied).** The repaired note (post R-V2-1..R-V2-10 and R-MV2R-1) is consistent: the family count (46), the reduced family (39), the arithmetic at `k = 34, 39, 45, 46`, Propositions RET-A, RET-D, GP-LM, TR, SPREAD, the per-regime open sets `U(a)`, the contest residual `U(b)(n, delta)`, and the composition of Theorem M2-C all hold. No stated theorem is false. No closure or milestone-2 completion claim is made. One documentation repair was applied (R-MV2-1: the "Repair status" block still said the R-V2 repairs were "not yet merged", which is now false; corrected to reflect the merged state and the R-MV2R-1/R-MV2-1 passes).

## 1. Checks

- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed` (exit 0).
- `python3 docs/research/verify_506_list_completeness_map_v2.py`: `OK: 644471 checks passed (9 blocks: F K W D C H L T G)` (exit 0).
- `python3 docs/research/verify_506_list_completeness_map_v2.py --mutate`: `MUTATION: 9/9 blocks caught` (exit 1, expected).
- `python3 docs/research/verify_506_list_completeness_map_v2_audit.py --repo ...`: `OK: 702195 checks passed` (exit 0).
- `python3 docs/research/verify_506_list_completeness_map_v2_audit.py --repo ... --mutate`: `MUTATION: 10/10 blocks caught` (exit 1, expected).
- `python3 docs/research/verify_506_m2_gap_map.py`: `OK: 1844 gap-map checks passed` on the unpatched copy; `OK: 1909` on the patched copy (verifier [G]).
- `python3 docs/research/verify_506_list_completeness_map_audit.py --repo ...`: `OK: 814264 checks passed` (exit 0).

## 2. Items

1. **Map v2 claims consistent:** PASS. Spot-checked the family table (46 rows), the reduced family (rows 1-15, 19-25, 27, 29-40, 42, 44-46 = 39), the `NPOW0` numerical caveat for rows 17/18 and `BALC_Q ∩ {h = L}`, the open sets per regime, and Theorem M2-C's composition (LO-P, LC-K, LO-CP, LO-F) at `k = 39`. No inconsistency found.
2. **`python3 scripts/check-research-docs.py` passes:** PASS.
3. **`python3 docs/research/verify_506_list_completeness_map_audit.py` passes:** PASS (814264 checks).
4. **No closure/milestone-2 claim:** PASS. The note states "milestone 2 is not claimed" (twice) and presents Theorem M2-C as a conditional theorem over `U(a) ∪ U(b)(n, delta)`; `U(a)` is proved nonempty (SPREAD2).

## 3. Repair applied (R-MV2-1)

**Finding.** The "Repair status" header block stated that the R-V2 repairs were "all repairs applied on branch `research/506-s51-mapv2repair-20261225` ... not yet merged", which is now false: those repairs (commit `8222bdab`) and the R-MV2R-1 repair (commit `d5a5e731`) are merged into `origin/optimal-noisy`. The block also omitted R-MV2R-1.

**Fix.** Rewrote the "Repair status" block to state that the R-V2 repairs are applied and merged, and to list R-MV2R-1 and R-MV2-1. Updated the "Status:" line accordingly. No verifier-relevant content changed; all checkers still pass (§1).

## 4. Scope and claims

- Scope lock respected: exactly `epsilon = 1/20`; no other noise rates; no general lower bound; no known-length-only or heterogeneous-length claims.
- No new axiom/sorry/admit; no Lean changes.
- No milestone-2 completion claim.

## 5. Merge cleanliness

`git merge-tree` (base `fe033c59`, `origin/optimal-noisy`, HEAD) reports 0 conflicts.

## 6. Ledger

- **Question:** Independent audit of the list-completeness-map-v2 note (#506), merged with `origin/optimal-noisy`, checked from scratch.
- **Result:** PASS with one documentation repair (R-MV2-1) applied in place; all required and extended checkers pass; merge-tree clean.
- **Epistemic class:** [verified by checker] for arithmetic/containment checks; [audited] for prose repair application.
- **Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); audit target as stated.
- **Evidence:** checker outputs in §1; merge-tree result in §5.
- **Failed approaches:** none.
- **Recommended next packet:** merge this branch into `optimal-noisy` after review; no further map-v2 repair needed.

Overall for merge into `optimal-noisy`: **PASS**

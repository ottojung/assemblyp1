# Audit: saved two-block certificates note (XREP-2, #506)

**Date:** 2026-12-27 (Antonina session 51, packet `saved-twoblock-certificates-audit`).
**Audit target (saved branch):** `origin/research/two-block-certificates-506` at `78dcc0197b36ba3602d00d6a5b5cf7fc4dd81eed` ("Research handover (#506): two-block certificates and XREP-2, unaudited, unmerged"). Files: `docs/research/two-block-certificates-506.md` (sha256 of target version `b2bdeb62...f4baaa9` per the existing review) and `docs/research/verify_506_two_block_certificates.py` (`ee2f032a...d2027f1` per the existing review). The target note's own status block marks it unaudited/not merged; that handover claim was re-checked, not assumed.
**Base / merge target checked:** `origin/optimal-noisy` (audit branch `research/saved-twoblock-certificates-audit-20261226` is based on it). `HANDOVER.md` was requested by the packet but is not present on `origin/optimal-noisy` or the target branch; the target handover is the status block in the note and commit `78dcc019`.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506 milestone 2 only: exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre, unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing/output). No other noise rates, no general lower bound, no milestone completion claimed.

## Verdict

**PASS with repairs (repairs already applied on `origin/optimal-noisy`; no new code/math repair needed on this audit branch).**

The target saved branch at `78dcc019` is mathematically substantive but had the moderate/low defects already recorded as R-TBC-1..R-TBC-5 in the existing independent review [two-block-certificates-506-review.md](two-block-certificates-506-review.md) (merged on `origin/optimal-noisy` at `8233d8c7`, second-pass confirmation `1b6d08d3`). This audit independently re-checked the target-vs-repaired diff, re-ran the verifiers, and confirms those repairs are necessary and sufficient for the audited claim. The repaired note/verifier are the versions already on `origin/optimal-noisy`; this audit does not introduce a new theorem, closure claim, or scope change.

## What was checked

1. **Target identity / scope.** Confirmed target branch tip is `78dcc019` and contains only the note + verifier. Read the target note status/claims/ledger and the scope-lock note. The note is explicitly labeled research/unaudited/not Lean-checked at the target; it does not claim milestone 2 completion, does not change the approved abstract, and stays inside the 5%/`L`-common/`O(nL)` scope lock.
2. **Existing audit context (not repeated).** Read the accepted review `docs/research/two-block-certificates-506-review.md` on `origin/optimal-noisy` (PASS with repairs R-TBC-1..R-TBC-5). Treated it as prior accepted context; this pass focused on the saved-branch target, the repair diff, and fresh verifier execution.
3. **Repair diff (target 78dcc019 vs optimal-noisy).** The only differences in the two target files are the R-TBC repairs:
   - **R-TBC-1 (moderate, necessary):** natural placement fixed for two-block relay patterns; `(G_2)` family resized to `<= hL^2` placed patterns; `m_2 = B(k, e_2, 8192 H L^2)`; full-regime relay work corrected to `m_2 (2L^2 + 31 V L + 3L + 4V)` with class prefix sums `3 p_j L` and explicit per-pattern operation counts; constants recomputed to `c_X2 = 1.5 x 10^11`, exact max `1.16819 x 10^11` at `(512,2)`, added max `8.1715 x 10^10` at `(524,2)`, majorant `A = 8.1910 x 10^10`, `G` max `8.2909 x 10^10` at `k=42`, bound `1.4066 x 10^11 < c_X2`, tail `2.6 x 10^-16`. This fixes a real placement/family-size/work-count inconsistency in the target (asymptotic `O(nL)` shape unaffected, but the stated constant/family-size/work formula were wrong).
   - **R-TBC-2 (low):** Proposition MB conclusion requires `F` non-run (witness `O3` window 0 is non-run).
   - **R-TBC-3 (low):** ANCH states first least offset (ties at 0,2,6); uniqueness implication removed.
   - **R-TBC-4 (low):** Lemma HD absent-term caveats stated (as in Lemma INH).
   - **R-TBC-5 (low):** COST(2) exponent formula qualified to uncapped `k = klog(H)` regime; class cap checked before building class table.
   These repairs are small/local and preserve the theorem/witness structure; they do not widen scope.
4. **Claims / epistemic labels.** The note distinguishes `[proved]`, `[proved, imported, audited]`, `[numerical]`, `[judgement]` and marks unaudited-target/audited-repaired status. Theorem X2 / witness / obstruction claims are scoped to the stated class and carry the repaired constant. No general lower bound, no other noise rate, and no milestone-2 completion claim is made.
5. **Verifiers (fresh runs on this branch, repaired version).**
   - `python3 -I docs/research/verify_506_two_block_certificates.py --quick` -> `OK` (exit 0). Reported repaired constants: sampled max `1.1618748500885373e11` at `(521,2,34,True)`, RM max `5.775004718214062e10`, added max `8.167848052594925e10`, `A=8.19109964288e10`, tail `2.583026727200259e-16`.
   - `python3 -I docs/research/verify_506_two_block_certificates.py --mutate` -> `MUTATION: 10/10 blocks caught` (exit 1, expected).
   - `python3 -I docs/research/verify_506_two_block_certificates_audit.py --mutate` -> `MUTATION: 8/8 blocks caught` (exit 1, expected; fresh audit implementation, blocks T1-T8).
   - `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.
6. **Merge-clean.** `git merge-tree $(git merge-base origin/optimal-noisy HEAD) origin/optimal-noisy HEAD` produced no conflict. The repaired files are already on `origin/optimal-noisy`; the saved target differs only by lacking those repairs.

## Scope-lock / non-claims

- No change to the 5% symmetric substitution benchmark, primitive circular singleton own-length `L`-spectrum fibre class, unknown `h >= L >= 2`, common read length `L`, or `O(nL)` worst-case word-RAM target.
- No other noise rate, no fixed-`L` extension, no heterogeneous read lengths, no practical/benchmark claim.
- No general lower bound and no milestone-2 completion claim. The note's rows are proposals "once audited/merged" and do not edit the merged map on this audit branch.
- Existing results/evidence levels preserved; no `sorry`/`admit`/axiom introduced.

## Resulting status

- Target saved branch `origin/research/two-block-certificates-506@78dcc019`: **PASS with repairs R-TBC-1..R-TBC-5** (as identified by existing review; confirmed here).
- `origin/optimal-noisy` already contains the repaired note/verifier and the review note; this audit adds this audit record only.
- Recommended next packet (unchanged from reviewed note): independent integrator decision can treat R-TBC-1..5 as already applied on optimal-noisy; next research packet remains three-block/fixed-span certificates for O3-type truths or the band/`BAL`/`TWO` obstructions, within #506 scope discipline.

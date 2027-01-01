# PACKET-506-m2-two-multirun-highp10-ledger.md

## Question
At exactly epsilon = 1/20 under the #506 scope lock (primitive circular singleton own-length L-spectrum fibre truths of unknown length h >= L >= 2, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B), what does a concrete TWO high-period/multi-run boundary case establish about the target N_A <= C N*(B,L,delta) uniformly in B >= L and 0 < delta <= 1/8, with worst-case word-RAM O(nL) for n >= 1, for a length-blind estimator?

## Result
Created `docs/research/two-multirun-highp10-506.md` and stdlib verifier `docs/research/verify_506_two_multirun_highp10.py` for a TWO high-period/multi-run boundary case at L=10:
- Concrete witness: L=10, h=50, k_S=12, with two planted runs of periods P3 (period 3) and P4 (period 4)
- Low threshold: J=0 (neither run is a run class at low threshold, since periods 3,4 > p_R(10)=2)
- High threshold: J=2 (both runs are run classes at high threshold, since periods 3,4 <= p_high(10)=4)
- WM meter is fail-closed by O-TWO-LCM: lcm(3,4)=12 > L=10, no common multiple of 3 and 4 in {1,...,L}
- The case provides an explicit certified subclass status (not R_TWO, but certified for existing high-threshold XREP-R+ branch) with a fail-closed obstruction to Lemma WM(4)
- Standard library verifier passes all 18 checks

## Epistemic class
- [proved] for the concrete boundary case facts (deterministic construction, rr_analysis clauses, WM arithmetic, dmin > 0) — these are numerical/verified facts
- [judgement] for the open-set and certification statements (not R_TWO, certified subclass for XREP-R+, fail-closed obstruction) — these are evidence-level assessments based on the verified facts
- No closure claim for TWO, the high-period class, or M2 milestone

## Assumptions
- Scope lock #506 M2 unchanged: exactly epsilon = 1/20 symmetric substitution
- Primitive circular DNA genomes of unknown length h >= L >= 2, singleton own-length spectrum fibre
- Branching permitted, n iid uniform-start oriented reads of common variable length L
- The estimator receives neither h nor B
- HANDOVER priority 4 (M2, epsilon=1/20) asks for one concrete boundary case, not general results
- Imported definitions from two-meter-506.md, two-weighted-multirun-meter-candidate-506.md, xreprm-remaining-506.md, medium-and-dominant-runs-506.md, periodic-run-counts-506.md, highp-witness-506.md, bl-balanced-highp-meter-506.md, joint-input-linear-goal-506.md

## Evidence
- `docs/research/two-multirun-highp10-506.md` — the research note documenting the boundary case
- `docs/research/verify_506_two_multirun_highp10.py` — standard library verifier, 18 checks all pass
- `python3 -I scripts/check-research-docs.py` — research documentation integrity checks pass
- build on existing TWO/XREP-RM notes (two-meter-506.md, xreprm-remaining-506.md, medium-and-dominant-runs-506.md, etc.)
- Numerical checks: deterministic construction, primitivity, dmin, rr_analysis low/high threshold clauses, dominance numbers, WM winding-invariant identity, O-TWO-LCM fail-closed

## Failed approaches
- No failed approaches (this packet records one exact boundary case and its certification status; it does not attempt to prove general lower bounds or close the milestone)
- The WM meter route is blocked by O-TWO-LCM (lcm of periods exceeds L), which is an obstruction to applying Lemma WM(4) directly, not a proof that no other statistic works

## Recommended next packet
- Continue with remaining TWO high-period boundary cases at other L values
- Complete the arithmetic of the list-completeness-map-v2-506.md k=39 LC-K (budget, C_LO, R(k))
- Address the open-set questions (U(a) missing h=L members, U(b) bound)
- O(nL) fast-contest residual pieces (Theorem LO-F residual and B=L slice)

## Branch and commit
- Branch: `packet-506-m2-two-multirun-highp10` (based on `origin/optimal-noisy`)
- Commit: `11ddea815 research: TWO multirun/high-period followup10 (#506 M2)`
- Push: `git push origin packet-506-m2-two-multirun-highp10` confirmed via `git ls-remote origin refs/heads/packet-506-m2-two-multirun-highp10`
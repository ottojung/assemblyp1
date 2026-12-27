Question: Implement and verify the pair meter for BAL and the weighted multi-run meter for TWO within the XREP-RM framework, including high-period instances (HIGH-P) (#506, M2, priority 4 from HANDOVER). State precisely what each meter computes, how they integrate with XREP-RM, and add the high-period case, with no closure claim.

Result: Packet note added at docs/research/bal-highp-packet-20261226.md (finite verifier docs/research/verify_506_bal_highp_packet.py, OK, --mutate fails) synthesizing the audited results: BAL pair meter (Lemma PM) certifies BAL in principle via run-word-absent pairs AA/CC (cost ~2.03e12, above budget) and certifies the HIGH-P witness via route D on CC at 244896 reads (below budget c_B h^4/L = 12886097.14); balanced-pair cases remain obstructed (Proposition BAL-OB only p=2 two-letter). TWO weighted meter (Lemma WM) gives winding-invariant identities and witness-specific nonzero D_v for the TWO witness, with O-TWO-LCM/O-TWO-BAL open. HIGH-P is J=0/(R1)-failing at the low threshold and a member of H_RR+ at the high threshold, pair-certified by route D. Exact residual remains D_RM \ H_RM = R_struct ∪ R_meter (Lemma RES). No XREP-RM branch added, no milestone claimed.

Epistemic class: [proved]: Lemma RES Boolean decomposition, Lemma PM/BAL-OB, Lemma WM/O-TWO-LCM/O-TWO-BAL algebra, Proposition HI classification of HIGH-P. [numerical]: BAL/TWO/HIGH-P witness arithmetic and finite checks. [judgement]: budget interpretation, non-coverage remarks. No closure claim.

Assumptions: Scope lock docs/research/joint-input-linear-goal-506.md; imported audited results of medium-and-dominant-runs-506.md, bal-meter-506.md, two-meter-506.md, bal-highp-506.md, bal-two-meters-506.md, highp-witness-506.md, periodic-run-counts-506.md, xreprm-remaining-506.md.

Evidence: docs/research/verify_506_bal_highp_packet.py (OK, --mutate fails); underlying verifiers verify_506_bal_highp.py, verify_506_bal_two_meters.py, verify_506_bal_highp_synth.py (all OK); scripts/check-research-docs.py (passed).

Failed approaches: No new construction attempted; this packet records obstructions rather than claiming closure.

Recommended next packet: (a) budget-feasible BAL pair/combined-pair statistic with explicit certifiability; (b) certifiable-D_v/Nbad-from-G_S criterion for the TWO weighted meter; (c) prove or construct a balanced high-period truth (all delta_q=0) or prove it impossible.

Branch: research/506-s51-balhighp-20261226
Commit: (this commit)

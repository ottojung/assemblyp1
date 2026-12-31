# Independent audit: bal-pairmeter-boundary2-506 (#506 M2)

**Date:** 2026-12-31
**Audit target:** commit `038ce8894d6a9e5b6e091163bca19208829ab356` (`research/506-s51-bal-pairmeter-boundary2-20261231`, in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/repo`) adding `docs/research/bal-pairmeter-boundary2-506.md` and `docs/research/verify_506_bal_pairmeter_boundary2.py`.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output). No other noise rates, no fixed-L-only claim, no heterogeneous lengths, no general lower bound, no closure claim.

## 0. Verdict

**PASS (defensible, minor caveats).** The packet's finite/algebraic claims check out on the stated scope: the three witnesses are the same balanced primitive non-pure `C_506`/`H_RR+` small-`L` analogs recorded in [balanced-highp-period2-506.md](balanced-highp-period2-506.md); all 16 contiguous-pair deltas are zero for each witness (so contiguous-pair route A and route D are both fail-closed on these witnesses); the contiguous-triple (`r=3`) meter has explicit nonzero route-A and route-D triples with the stated `m_3*V_q` margin conditions; and the mean identity `E[Z_q^(r)] = f_q/h` holds by exhaustive enumeration over all starts and all `4^L` reads for the selected cases. The note keeps scope/epistemic labels explicit (research note, not audited, not Lean-checked; no M2 closure; no main-regime/budget-feasible closure; no general theorem).

Caveats (not blocking): (1) the note/table uses "route-A certificate" / "route-D certificate" / "triple-certified" in the algebraic/margin sense of Lemma PM (delta/nonzero and the `V_q` margin identity hold), but it does not restate Lemma PM's sample-concentration condition `|z^ - f_q/h| <= ...` or give a read-count/budget bound for these small witnesses; this is consistent with the note's explicit "no budget-feasible M2 certificate for the main regime" disclaimer but should be read as "algebraic route conditions satisfied", not a sample-budget certificate. (2) The packet verifier docstring/header says "Standard library only" but imports repo-local `verify_506_periodic_run_counts.py`; this is a docstring inaccuracy only (the verifier runs from `docs/research/` as documented). (3) The `H_RR+`/`C_506` membership claim for the witnesses is delegated to the existing audited `rr_analysis` machinery via the packet verifier (and matches balanced-highp-period2); the independent audit verifier recomputes the pair/triple algebra and exhaustive mean identity directly but does not reimplement `rr_analysis`.

## 1. Checks performed

- Confirmed audited commit `038ce8894d6a9e5b6e091163bca19208829ab356` (author/committer Otto Jung, signed; message `research: BAL pair-meter boundary2 (#506 M2)`; co-author `Iceman Free (OpenCode) <noreply@opencode.ai>`). Read the note and verifier.
- Ran packet verifier in isolation (with repo-local dependency present): `python3 -I docs/research/verify_506_bal_pairmeter_boundary2.py` -> `OK: 245 checks passed (5 blocks: A B C D E)`.
- Ran packet mutation check: `python3 -I docs/research/verify_506_bal_pairmeter_boundary2.py --mutate` -> `MUTATION: 5/5 blocks caught`, exit 1.
- Independently recomputed (stdlib-only audit verifier): primitivity/non-rotation of the three witnesses; all 16 contiguous-pair deltas `delta_q = p*f_q - n_q*h == 0` for each witness; main-witness triple values `AAA(1,0,3)`, `CAC(1,0,3)`, `AAC(3,1,-3)`, `CAA(3,1,-3)`, `ACA(4,1,0)`; `m_3=3`; spatial `V_q` values (`1/48` for the four nonzero main triples, `1/54` for `ACA`); route-A/route-D algebraic margin conditions; `p <= h/4` and `h>=2`.
- Independently exhaustively enumerated the exact `epsilon=1/20` symmetric-substitution channel mean identity `E[Z_q^(r)] = f_q/h` over all 12 starts and all `4^7` reads for main-witness `r=2` (`AA,AC,CA`) and `r=3` (`AAA,AAC,ACA,CAA,CAC`), and for `GCGCCGCCCGCC` `r=3` (`CCC,CCG`).
- Confirmed the note's cited Lemma PM general-`r` remark exists in [bal-meter-506.md](bal-meter-506.md) and matches the used variance form `(2r-1)*rho^r/m + V_q` (`r=3 => 5*rho^3/m`).
- Confirmed scope/claim hygiene: scope-lock reference present; `epsilon=1/20` / M2 stated; explicit "No closure..." / "No Lean proof" / "not a general theorem" / "no budget-feasible M2 certificate for the main regime" / "not ... main-regime closure claim" disclaimers present; no milestone-closure claim.
- Ran `python3 scripts/check-research-docs.py` (PASS).

## 2. Claim audit (summary)

| Claim | Result | Notes |
| --- | --- | --- |
| Scope lock / M2 only / epsilon=1/20 | PASS | Explicit scope-lock reference and M2 epsilon label; no scope change. |
| Explicit constants/witnesses | PASS | `S,P,h,p,L,m_3,f_q,n_q,delta_q,V_q` given explicitly for main witness; other witnesses named with explicit r=3 examples. |
| Witness membership (primitive, non-pure, C_506/H_RR+) | PASS (delegated) | Recomputed primitivity/non-pure/balance independently; `rr_analysis` membership/gap/dom/r1..r7/c506/gcd_nc delegated to packet verifier + existing audited VPR machinery, consistent with balanced-highp-period2. |
| All pair deltas zero (r=2 fail-closed) | PASS | Independently checked all 16 pairs for all 3 witnesses; `delta_q==0` implies no route-A and no route-D pair certificate. |
| r=3 triple values and margins | PASS | Main witness values and `V_q`/`m_3*V_q` match exactly; other witnesses have stated route-A/route-D examples and at least one balanced triple. |
| r=3 mean identity | PASS | Exhaustive channel/start/read enumeration confirms `E[Z_q^(3)]=f_q/h` for selected cases; algebraic justification via Lemma PM general-r remark is cited. |
| No closure/overclaim | PASS (minor wording caveat) | No M2/BAL/TWO/SHADOW/SAMECTX/XREP-RM closure claim and no Lean claim; "triple-certified"/"route-A/D certificate" should be read as algebraic route-condition satisfaction, not sample-budget closure. |
| Original verifier / mutate | PASS | 245 checks pass; `--mutate` exits 1 with 5/5 blocks caught. |

## 3. Evidence

- Packet verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary2.py` -> `OK: 245 checks passed (5 blocks: A B C D E)`.
- Packet mutation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary2.py --mutate` -> `MUTATION: 5/5 blocks caught`, exit 1.
- Audit verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary2_audit.py` -> `OK: 298 checks passed (5 blocks: A B C D E)`, verdict PASS.
- Audit mutation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary2_audit.py --mutate` -> `MUTATION: 5/5 blocks caught`, exit 1.
- Research-doc check: `python3 scripts/check-research-docs.py` -> `OK`.

## 4. Residual risk / next audit step

- Low risk: the algebraic/margin claims are small and directly recomputed; the main residual is semantic (certificate wording vs. sample-concentration/budget). No follow-up code change required.
- If this line continues, the next useful packet is a budget-feasible r>=3/combined meter for a balanced small-p mixed regime with explicit `c_B h^4/L` comparison, or an explicit balanced HIGH-P-parameter construction/obstruction; either must remain below M2 closure.

## Ledger

**Question.** Independently audit `research/506-s51-bal-pairmeter-boundary2-20261231` (commit `038ce8894`) for #506 M2 only.
**Result.** PASS. The packet's balanced-witness pair-blind / triple-route algebraic boundary claim is reproducible: pair deltas are all zero on the three cited witnesses, the stated r=3 route-A/route-D triples and margin values are correct, and exhaustive channel mean identity checks pass. No M2 closure claim is made.
**Epistemic class.** Independent finite recomputation + exhaustive small-channel check + source-verifier reproduction.
**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported Lemma PM / balanced-highp small-analog facts as cited; epsilon=1/20 exact channel.
**Evidence.** Commands and check counts listed above; audit artifacts in this commit.
**Failed approaches.** None (audit only; no repair needed).
**Recommended next packet.** Budget-feasible r>=3/combined meter for a balanced small-p mixed regime with explicit `c_B h^4/L` comparison, or an explicit balanced HIGH-P-parameter construction/obstruction (below M2 closure).

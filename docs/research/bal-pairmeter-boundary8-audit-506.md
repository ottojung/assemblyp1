# Independent audit: bal-pairmeter-boundary8-506 (#506 M2)

**Date:** 2027-01-01
**Audit target:** commit `04425625adbc9877cee4935b201fb44a50e913b1` (`research/506-s51-bal-pairmeter-boundary8-20270101`) adding `docs/research/bal-pairmeter-boundary8-506.md` and `docs/research/verify_506_bal_pairmeter_boundary8.py`.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output). No other noise rates, no fixed-L-only claim, no heterogeneous lengths, no general lower bound, no closure claim.

## 0. Verdict

**PASS (defensible, minor caveats).** The packet's finite/algebraic claims check out on the stated scope: the witness `S = ACAAAC`, `P = ACA` (`p = 3`, `h = 6`, `L = 5`) is primitive, non-pure, and non-simple; all 16 contiguous-pair deltas `delta_q^(2) = 3*f_q - 6*n_q` are zero, so the contiguous-pair meter is fail-closed at `r = 2` (no route-A pair, no route-D pair); at `r = p = 3` the contiguous-triple meter is not blind, with route-A triples `AAA`, `CAC` (`f = 1`, `n = 0`, `delta = +3`, `V = 1/36 <= 1/18`) and route-D triples `CAA`, `AAC` (`f = 1`, `n = 1`, `delta = -3`, `m_3*V = 1/12 <= 9`), while `ACA` remains balanced (`delta = 0`); and the mean identity `E[Z_q^(r)] = f_q/h` holds by exhaustive enumeration over all 6 starts and all `4^5` reads for the selected `r = 2,3` cases. The note keeps scope/epistemic labels explicit (research note, not audited, not Lean-checked; no M2 closure; no main-regime/budget-feasible closure; no general theorem; no Lean proof).

Caveats (not blocking): (1) "route-A certificate"/"route-D certificate"/"triple-certified" are algebraic/margin statements in the sense of Lemma PM (delta nonzero plus the `V_q` margin identity); the packet does not restate Lemma PM's sample-concentration condition or give a read-count/budget bound, and explicitly disclaims a budget-feasible main-regime certificate. (2) The packet verifier imports only the standard library (no repo-local dependency), so its `python3 -I` run is self-contained; this is cleaner than some siblings. (3) The `r >= p` purity consequence is recorded as a structural observation on this single witness, not a general theorem.

## 1. Checks performed

- Confirmed audited commit `04425625adbc9877cee4935b201fb44a50e913b1` (author/committer Otto Jung, signed; message `research: BAL pair-meter boundary8 (#506 M2)`; co-author `Iceman Free (OpenCode) <noreply@opencode.ai>`). Read the note and verifier.
- Ran packet verifier in isolation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary8.py` -> `OK: 44 checks passed (5 blocks: A B C D E)`.
- Ran packet mutation check: `python3 -I docs/research/verify_506_bal_pairmeter_boundary8.py --mutate` -> `MUTATION: 5 failures induced`, exit 1.
- Independently recomputed (stdlib-only audit verifier): primitivity of `S` and `P`; non-rotation of `S` from `P^2`; non-simplicity of `P`; all 16 contiguous-pair deltas `delta_q = p*f_q - n_q*h == 0`; exact triple values `AAA(1,0,+3)`, `CAC(1,0,+3)`, `CAA(1,1,-3)`, `AAC(1,1,-3)`, `ACA(2,1,0)`; `m_3 = 3`; spatial `V_q` values (`1/36` for the four nonzero triples, `1/27` for `ACA`); route-A/route-D algebraic margin conditions; `p <= h/4` and `h >= 2` and `h >= L`.
- Independently exhaustively enumerated the exact `epsilon = 1/20` symmetric-substitution channel mean identity `E[Z_q^(r)] = f_q/h` over all 6 starts and all `4^5` reads for `r = 2` (`AA`, `AC`) and `r = 3` (`AAA`, `CAC`, `CAA`, `AAC`, `ACA`).
- Confirmed the note's cited Lemma PM / structural purity boundary remark matches the used variance form and the `r >= p` consequence.
- Confirmed scope/claim hygiene: scope-lock reference present; `epsilon = 1/20` / M2 stated; explicit "No closure..." / "No Lean proof" / "not a general theorem" / "no budget-feasible main-regime" / "small-`L`" disclaimers present; no milestone-closure claim.
- Ran `python3 scripts/check-research-docs.py` (PASS).

## 2. Claim audit (summary)

| Claim | Result | Notes |
| --- | --- | --- |
| Scope lock / M2 only / epsilon=1/20 | PASS | Explicit scope-lock reference and M2 epsilon label; no scope change. |
| Explicit constants/witnesses | PASS | `S, P, h, p, L, m_3, f_q, n_q, delta_q, V_q` given explicitly; channel weights `K, M` and margins stated. |
| Witness membership (primitive, non-pure, non-simple) | PASS | Independently recomputed primitivity/non-rotation/non-simplicity. |
| All pair deltas zero (r=2 fail-closed) | PASS | Independently checked all 16 pairs; `delta_q == 0` implies no route-A and no route-D pair certificate. |
| r=3 triple values and margins | PASS | Values and `V_q`/`m_3*V_q` match exactly (`1/36`, `1/27`, `1/12`, `1/9`). |
| r=3 mean identity | PASS | Exhaustive channel/start/read enumeration confirms `E[Z_q^(r)] = f_q/h` for selected cases. |
| Boundary: r=2 (<p) all-zero possible; r=3 (>=p) nonzero | PASS | `r = 2 < p = 3` all zero on a non-pure witness; `r = 3 >= p` has nonzero deltas. |
| No closure/overclaim | PASS (minor wording caveat) | No M2/BAL/TWO/SHADOW/SAMECTX/XREP-RM closure claim and no Lean claim; "route-A/D certificate" should be read as algebraic route-condition satisfaction, not sample-budget closure. |

## 3. Evidence

- Packet verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary8.py` -> `OK: 44 checks passed (5 blocks: A B C D E)`.
- Packet mutation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary8.py --mutate` -> `MUTATION: 5 failures induced`, exit 1.
- Audit verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary8_audit.py` -> `OK: ... checks passed (5 blocks: A B C D E)`, verdict PASS.
- Audit mutation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary8_audit.py --mutate` -> `MUTATION: 5/5 blocks caught`, exit 1.
- Research-doc check: `python3 scripts/check-research-docs.py` -> `OK`.

## 4. Residual risk / next audit step

- Low risk: the algebraic/margin claims are small and directly recomputed; the main residual is semantic (certificate wording vs. sample-concentration/budget). No follow-up code change required.
- If this line continues, the next useful packet is a budget-feasible `r >= p`/combined meter for a non-simple balanced witness with explicit `c_B*h^4/L` comparison, or an explicit non-simple balanced family construction/obstruction; either must remain below M2 closure.

## Ledger

**Question.** Independently audit `research/506-s51-bal-pairmeter-boundary8-20270101` (commit `04425625`) for #506 M2 only.
**Result.** PASS. The packet's non-simple balanced-witness boundary claim is reproducible: pair deltas are all zero on `S = ACAAAC`/`P = ACA`, the stated `r = 3` route-A/route-D triples and margin values are correct, and exhaustive channel mean-identity checks pass. No M2 closure claim is made.
**Epistemic class.** Independent finite recomputation + exhaustive small-channel check + source-verifier reproduction.
**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported Lemma PM / structural purity-boundary observation as cited; epsilon=1/20 exact channel.
**Evidence.** Commands and check counts listed above; audit artifacts in this commit.
**Failed approaches.** None (audit only; no repair needed).
**Recommended next packet.** Budget-feasible `r >= p`/combined meter for a non-simple balanced witness with explicit `c_B*h^4/L` comparison, or an explicit non-simple balanced family construction/obstruction (below M2 closure).
**Branch and commit.** `audit/506-s51-bal-pairmeter-boundary8-20270101`, based on `origin/optimal-noisy`.
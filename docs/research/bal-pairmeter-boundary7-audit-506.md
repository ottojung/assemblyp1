# Independent audit: bal-pairmeter-boundary7-506 (#506 M2)

**Date:** 2026-12-31
**Audit target:** commit `f778221e0c7f716304d8996121a0c6d7005b4d92` (`research/506-bal-pairmeter-boundary7-506`) adding `docs/research/bal-pairmeter-boundary7-506.md` and `docs/research/verify_506_bal_pairmeter_boundary7.py`.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output). No other noise rates, no fixed-L-only claim, no heterogeneous lengths, no general lower bound, no closure claim.

## 0. Verdict

**PASS.** The packet's finite/algebraic claims check out on the stated scope: the non-simple witness `S = ABAAAB` with run word `P = ABA` (`p = 3`, `h = 6`) is primitive, non-pure, non-simple, and has all 16 contiguous-pair deltas `delta_q = 0` with no absent pair, so both contiguous-pair route A and route D are fail-closed on this witness; the simple-cycle certified subclass (`P = AB`, `p = 2`, `h = 6`) is certified balanced-implies-pure by exhaustive check of `2^6` binary words. The note keeps scope/epistemic labels explicit and makes no M2 closure, Lean, or general-lower-bound claim. Imported Lemma PM / Lemma SC-PB are cited, not re-proved; the audit recomputes the finite arithmetic and enumeration only.

Caveats (not blocking): (1) the general simple-cycle claim is delegated to imported Lemma SC-PB; the finite check covers only the `p = 2` instance, consistent with the note's statement. (2) The packet verifier has no `--mutate` mode; mutation robustness is provided by this audit verifier instead. (3) The witness uses abstract letters `A,B` as two distinct nucleotides; channel constants and the `epsilon = 1/20` read model are inherited from the cited Lemma PM and are not re-derived in this packet. (4) "fail-closed" is in the algebraic/margin sense of Lemma PM (all `delta_q = 0` and no absent pair); no sample-concentration or budget claim is made, consistent with the note's disclaimers.

## 1. Checks performed

- Confirmed audited commit `f778221e0c7f716304d8996121a0c6d7005b4d92` (author/committer Otto Jung, signed; message `research: BAL pair-meter boundary7 (#506 M2)`). Read the note and verifier.
- Ran packet verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary7.py` -> `BAL pair-meter boundary7 verifier: PASS` (all 16 deltas = 0; route-A pairs = 0; route-D pairs = 0; simple-cycle subclass checked over 64 words).
- Independently recomputed (stdlib-only audit verifier): primitivity of `S` and `P`; non-simple `P`; non-purity of `S`; cyclic pair counts `f_AA = f_AB = f_BA = 2`; phase counts `n_AA = n_AB = n_BA = 1`; all 16 contiguous-pair deltas zero; route-A pair count 0; route-D pair count 0; simple-cycle exhaustive enumeration over `2^6` words with no balanced non-pure word.
- Confirmed scope/claim hygiene: scope-lock reference present; `epsilon = 1/20` / M2 stated; explicit "No closure claim for milestone 2", "No closure of BAL or of the high-period balanced case", "No Lean proof", "not a general lower bound" disclaimers present; no forbidden closure phrase.
- Link resolution: all local links in the note (`bal-pair-balance-obstruction-506.md`, `bal-meter-506.md`, `bal-highp-506.md`, `joint-input-linear-goal-506.md`, `verify_506_bal_pairmeter_boundary7.py`) resolve.
- Ran `python3 scripts/check-research-docs.py` (PASS).
- Ran audit verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary7_audit.py` -> PASS; `--mutate` -> `MUTATION: 5/5 blocks caught`, exit 1.

## 2. Claim audit (summary)

| Claim | Result | Notes |
| --- | --- | --- |
| Scope lock / M2 only / epsilon=1/20 | PASS | Explicit scope-lock reference and M2 epsilon label; no scope change. |
| Explicit constants/witnesses | PASS | `S=ABAAAB`, `P=ABA`, `h=6`, `p=3`, `h/p=2`, pair/phase counts and deltas given explicitly in table. |
| Witness primitive / non-pure / non-simple | PASS | Independently verified: `S` primitive, not a rotation of `(ABA)^2 = ABAABA`; `P` non-simple (`A` repeats). |
| All 16 pair deltas zero (r=2 fail-closed) | PASS | Independently checked all 16 pairs; `delta_q == 0` implies no route-A and no route-D pair certificate. |
| No absent pair (route A inapplicable) | PASS | Every pair with `f_q >= 1` has `n_q = 1`; route-A pair count 0. |
| Simple-cycle certified subclass | PASS (finite instance) | Exhaustive enumeration of `2^6` binary words; general claim delegated to imported Lemma SC-PB. |
| No closure/overclaim | PASS | No M2/BAL/TWO/SHADOW/SAMECTX/XREP-RM closure claim and no Lean claim; "fail-closed" read as algebraic route-condition satisfaction. |
| Original verifier | PASS | Packet verifier exits 0 and prints PASS; no `--mutate` mode (noted). |

## 3. Evidence

- Packet verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary7.py` -> `BAL pair-meter boundary7 verifier: PASS`.
- Audit verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary7_audit.py` -> `OK: ... checks passed (5 blocks: A B C D E)`, verdict PASS.
- Audit mutation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary7_audit.py --mutate` -> `MUTATION: 5/5 blocks caught`, exit 1.
- Research-doc check: `python3 scripts/check-research-docs.py` -> `OK`.

## 4. Residual risk / next audit step

- Low risk: the algebraic claims are small and directly recomputed; the main residual is semantic (certificate wording vs. sample-concentration/budget) and is explicitly disclaimed by the note.
- If this line continues, the next useful packet is an extension of the certified subclass to a larger family of non-simple run words with an explicit balanced/non-balanced classification, or a non-pair-indicator statistic for BAL with an explicit budget comparison; either must remain below M2 closure.

## Ledger

**Question.** Independently audit `research/506-bal-pairmeter-boundary7-506` (commit `f778221e0`) for #506 M2 only.
**Result.** PASS. The packet's balanced-witness pair-blind / fail-closed boundary claim is reproducible: all 16 pair deltas are zero on `S = ABAAAB` with run word `P = ABA`, there is no absent pair, and the simple-cycle subclass (`P = AB`, `h = 6`) is certified balanced-implies-pure by exhaustive enumeration of `2^6` words. No M2 closure claim is made.
**Epistemic class.** Independent finite recomputation + exhaustive small enumeration + source-verifier reproduction.
**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported Lemma PM and Lemma SC-PB as cited; abstract two-letter witness standing for two distinct nucleotides.
**Evidence.** Commands and check counts listed above; audit artifacts in this commit.
**Failed approaches.** None (audit only; no repair needed).
**Recommended next packet.** Extend the certified subclass to a larger family of non-simple run words with explicit balanced/non-balanced classification, or a non-pair-indicator statistic for BAL with explicit budget comparison (below M2 closure).

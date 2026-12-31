# Audit: finite-sample decision-bound packet for epsilon=1/20 (#506 M2)

**Status.** Independent audit note (fail-closed). No milestone-2 closure claim. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Question

Audit branch `research/506-s51-decision-bound-20261231` (tip `149395ddb6f0`, inspected from local repo `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/repo`) for #506 milestone 2 only (epsilon=1/20). The packet adds `docs/research/decision-bound-506-20261231.md` and `docs/research/verify_506_decision_bound.py`.

## 1. Reproduction

Base used for this audit: `origin/optimal-noisy` at `6950bc2d8330e6d2e8afdcc24540fa6d97369f6a` (the prompt stated tip `750a6a8674`, but the actual remote tip at audit time was `6950bc2d8`; audit based on the actual `origin/optimal-noisy`).

Commands run on the target packet files (extracted from commit `149395ddb`):

- `python3 -I docs/research/verify_506_decision_bound.py` => `OK: 3961 checks passed` (exit 0).
- `python3 -I docs/research/verify_506_decision_bound.py --mutate` => also prints `OK: 3961 checks passed` and exits 0 (the script ignores arguments; there is no `--mutate` implementation).
- `python3 scripts/check-research-docs.py` => `research documentation integrity checks passed`.

The target verifier does pass. The note's mutation claim is false.

## 2. Scope-lock check

Present/good: epsilon=1/20 only; primitive circular singleton own-length L-spectrum fibre; unknown length h>=L>=2; branching permitted; n iid uniform-start oriented reads of common length L; estimator receives neither h nor B; target written as N_A <= C*N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8; O(nL) claimed; "No closure..." / "No other noise rates" / "No general alphabet results" / "No `sorry`/`admit`/`axiom`" stated.

Not compliant / unsupported:

- The note claims `N_A <= C * N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8` (Result 2.2, ledger) but gives no definition of `N*`, no minimax lower-bound argument, and no comparison proving the inequality. This is an unsupported milestone-shaped claim.
- The note claims worst-case word-RAM `O(nL) ... including preprocessing and output` (Result 2.3, ledger) but the described mixture computation `P(r|S) = (1/L) * sum_{j=0}^{L-1} P_{1/20}(r | S, j)` is O(L^2) per read naively (L starts * L positions), not O(L). The suggested preprocessing "compute rotation table and 4^L lookup tables for the mixture — O(L * 4^L) once" is exponential in L and contradicts an `O(nL)` including-preprocessing claim for variable L.
- The note says "Mutation: ... --mutate (fails as expected, no --mutate implementation)" but the command actually exits 0 and passes.

## 3. Mathematical / finite-check audit

### 3.1 Critical: fixed-alignment / mixture mismatch

The packet's central decision bound is not justified for the stated uniform-start mixture model.

- The scope/setting requires `n` iid uniform-start oriented reads. The note defines `Z_i = log(P(r_i|S)/P(r_i|T))` where `P(r|X)` is the uniform-start mixture (Section 2.1 imports R-SF-2).
- Section 2.2 then asserts `E[Z_i] = d * D_{1/20}` "by the fixed-alignment expectation identity" for "fixed-alignment Hamming distance d = d_H(S_j, T_j) (per start j)". The cited identity is `E_{r~P_{1/20}(.|S,j)}[log(P(r|S,j)/P(r|T,j))] = d_j * D_{1/20}` (fixed-alignment read law and fixed-alignment ratio). It is not the same as `E_{r~P(.|S)}[log(P(r|S)/P(r|T))] = D_KL(P_S||P_T)` for the mixture.
- The verifier confirms the same gap: it checks fixed-alignment ratio/expectation (`check_pair_fixed_frac`) and mixture KL positivity (`check_pair_mixture_frac`) separately, but never checks a mixture decision bound or any identity equating mixture KL to `d*D_{1/20}`. For the audit counterexample pair (L=2, S=AC, T=AG, d=1), fixed-alignment expectation is 3.7735145... while mixture KL is 3.6849630... (different).

Therefore the Hoeffding formula in Section 2.2 is, at best, a bound for a fixed-alignment observation model, not for the uniform-start mixture model required by #506 M2.

### 3.2 Hoeffding application is not verified against the model

`check_hoeffding_bound_explicit` is a pure arithmetic check of the formula `n >= 2*(L*log(57))^2*log(2/delta)/(d^2*D^2)`. It does not construct reads, does not compute mixture/fixed-alignment log-likelihood ratios, and does not estimate or exhaust error probability. The main loop exercises it for only one pair per L in {2,3,4} (the inner loop uses `range(i+1, min(i+1, len(reps)))` and then `break`s), so coverage is 36 arithmetic cases total. This does not verify the claimed decision guarantee.

### 3.3 Dead code / hygiene

`check_hoeffding_bound` is dead code (raises `NotImplementedError`) and is never called. Minor, but it signals the bound was not connected to an actual model check.

### 3.4 What the verifier does support

The verifier does reproduce/support the imported corrected model identities (R-SF-1..R-SF-5): constants, audit counterexample, rotation invariance of the mixture, fixed-alignment ratio identity `P(r|S,j)/P(r|T,j)=57^(a_j-b_j)`, fixed-alignment expectation `d_j*D_{1/20}`, and mixture KL positivity for L=2..4 (exact Fraction) with the same exhaustive structure as the base verifier. These are already established by `verify_1-20-singleton-fibre.py` on `origin/optimal-noisy`.

## 4. Verdict

**FAIL (fail-closed).**

The target verifier passes its own checks, but the note's central M2 decision-bound claim is not established for the required uniform-start mixture model, and the note contains unsupported complexity/minimax/mutation claims.

## 5. Concrete repairs required

1. Either prove the decision bound for the actual uniform-start mixture likelihood ratio `log(P(r|S)/P(r|T))` (with an expectation/range argument valid for the mixture) or relabel the result explicitly as a fixed-alignment conditional bound and do not present it as the #506 uniform-start decision bound.
2. Remove or prove the `N_A <= C * N*(B,L,delta)` minimax-competitiveness claim; as written it has no supporting argument.
3. Fix the complexity claim: give a correct word-RAM accounting for mixture-likelihood evaluation over L starts, or change the algorithm/claim. Do not claim O(nL) including preprocessing while also requiring 4^L tables.
4. Fix the mutation claim: either implement `--mutate` so it fails on a real mutation or remove the claim that `--mutate` fails.
5. Make the verifier check the actual model-level decision statement it claims (or narrow the note to exactly what is checked: formula arithmetic plus imported identities).
6. Keep the scope lock explicit: epsilon=1/20 only, no closure, no other noise rates, no general lower bound.

## 6. Ledger

- **Question.** Is `research/506-s51-decision-bound-20261231` (`149395ddb`) a valid M2 epsilon=1/20 decision-bound packet?
- **Result.** FAIL. Verifier passes (`3961 checks`) but does not support the note's mixture-model decision bound / minimax / O(nL) claims; mutation claim is false.
- **Epistemic class.** [audit/check]: target verifier reproduced; [proved/fixed-alignment]: imported R-SF identities as already checked by base verifier; [unsupported]: mixture decision bound as stated, N_A <= C*N* claim, O(nL) mixture preprocessing/runtime claim.
- **Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); base `origin/optimal-noisy` 6950bc2d8; target commit 149395ddb inspected locally.
- **Evidence.** `python3 -I docs/research/verify_506_decision_bound.py` => `OK: 3961 checks passed`; `--mutate` same exit 0; source inspection of note/verifier; counter-calculation showing mixture KL != d*D_{1/20} for AC/AG.
- **Failed approaches.** None (audit only; no repair applied to target).
- **Recommended next packet.** Repair the packet per Section 5: establish a mixture-model expectation/range bound (or narrow claim to fixed-alignment), prove or drop the N* comparison, and provide a correct O(nL) or honestly-costed mixture evaluation argument with a mutation-sensitive verifier.

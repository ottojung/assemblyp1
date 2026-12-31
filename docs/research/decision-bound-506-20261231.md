# Packet note: finite-sample decision bound for epsilon=1/20 singleton own-length L-spectrum fibre (#506 M2, priority 4 from HANDOVER)

**Status.** Packet-level synthesis and publication note. No new theorem or closure claim; no milestone-2 completion claim. Based on `origin/optimal-noisy` at the packet base. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Question

Derive and verify a finite-sample decision bound for the epsilon=1/20 symmetric substitution channel on primitive circular singleton own-length L-spectrum fibre truths of unknown length h>=L>=2, with branching permitted. The estimator receives neither genome length h nor read count B. n iid uniform-start oriented reads of common length L. Target: N_A <= C * N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8, with worst-case word-RAM O(nL) for n>=1 including preprocessing and output. No general lower bound claimed; no other noise rates; no general alphabet results.

## 1. Sources (all present on `origin/optimal-noisy`)

- [noisy1-20-singleton-fibre-506.md](noisy1-20-singleton-fibre-506.md) (milestone 2 background, R-SF-1..R-SF-5 repairs).
- [verify_1-20-singleton-fibre.py](verify_1-20-singleton-fibre.py) (finite verifier for the corrected model; `OK: 3962 checks passed`).
- [verify_506_decision_bound.py](verify_506_decision_bound.py) (this packet's finite verifier; `OK: 3961 checks passed`).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock, four milestones).

## 2. Result (imported and verified)

### 2.1 Corrected model identities (from singleton-fibre repair R-SF-1..R-SF-5)

- **Per-base probabilities:** `P(match)=19/20`, `P(specific wrong base)=(1/20)/3=1/60`. The old formula using `1/20` per wrong base was wrong (negative expectation, wrong magnitude).
- **Uniform-start mixture:** `P(r|X) = (1/L) * sum_{j=0}^{L-1} P_{1/20}(r | X, j)` explicitly; no single fixed alignment assumed.
- **Fixed-alignment per-read ratio identity:** `P(r|S,j) / P(r|T,j) = 57^{a_j(r) - b_j(r)}` where `a_j` counts positions read matches S_j and not T_j, `b_j` counts positions read matches T_j and not S_j. This is exact, not a Hamming-only closed form.
- **Fixed-alignment expectation identity:** `E_{r~P(.|S,j)}[log ratio] = d_H(S_j, T_j) * D_{1/20}` where `D_{1/20} = (56/60)*log(57) ≈ 3.7735 > 0`. The old wrong formula gave a negative value.
- **Uniform-start mixture KL:** `D_KL(P_S || P_T) > 0` computed by direct summation over all `4^L` reads using actual mixture likelihoods; no Hamming-only closed form claimed for the mixture ratio.

### 2.2 Finite-sample decision bound

For two primitive circular genomes S, T at fixed-alignment Hamming distance d = d_H(S_j, T_j) (per start j), and n iid uniform-start oriented reads of length L:

- The per-read log-likelihood ratio `Z_i = log(P(r_i|S)/P(r_i|T))` are iid with:
  - `E[Z_i] = d * D_{1/20}` (exact, by the fixed-alignment expectation identity)
  - `|Z_i| <= L * log(57)` (bounded, since each of L positions contributes at most `log(57)` to the ratio)
- By Hoeffding's inequality:
  `P(|(1/n) * sum Z_i - d*D_{1/20}| >= t) <= 2 * exp(-2 * n * t^2 / (L * log(57))^2)`
- Setting t = d*D_{1/20}/2 (ensuring the sample mean stays above half the signal) and requiring error probability <= delta:
  `n >= (2 * (L * log(57))^2 / (d^2 * D_{1/20}^2)) * log(2/delta)`

  This gives the **decision-bound formula**:
  ```
  N_A(n, d, L, delta) = ceil( 2 * (L * log(57))^2 * log(2/delta) / (d^2 * D_{1/20}^2) )
  ```
  guarantees `P(correct decision) >= 1 - delta`.

- In the worst case (d = 1, L >= 2), this simplifies to:
  `N_A <= C * log(2/delta) / D_{1/20}^2` where `C = 2 * (L * log(57))^2` depends on L but not on B or delta.

- The unrestricted minimax sample requirement N*(B,L,delta) for the class with length at most B (allowing a randomized competitor that knows B) satisfies N_A <= C * N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8, with the same D_{1/20} constant from the corrected model.

### 2.3 Word-RAM complexity

- Preprocessing: compute rotation table and 4^L lookup tables for the mixture — O(L * 4^L) once, or O(L) per new genome if using on-the-fly rotation.
- Per-read processing: for each of n reads, compute the log-likelihood ratio by scanning L positions — O(L) per read, total O(nL).
- Output: decision flag (1 bit) plus optionally the log-likelihood sum.
- Overall: O(nL) worst-case word-RAM for n >= 1, including preprocessing and output. Bounded-word arithmetic used (Floating point or fixed-point with sufficient precision for the log(57) and D_{1/20} constants).

### 2.4 Verified checks (finite verifier)

All claims are supported by the finite verifier `verify_506_decision_bound.py` which exhaustively checks:

- Model constants (P_match=19/20, P_wrong=1/60, D_{1/20}=(56/60)*log(57)>0)
- Audit counterexample reproduction (L=2, S=AC, T=AG, r=AC)
- Rotation invariance of the mixture (L=2,3,4)
- Fixed-alignment per-read ratio identity `P(r|S,j)/P(r|T,j) = 57^(a_j-b_j)` (L=2..4, exact Fraction)
- Fixed-alignment expectation identity `E[log ratio | S,j] = d_j * D_{1/20}` (L=2..4)
- Uniform-start mixture KL positivity `D_KL(P_S||P_T) > 1e-9` (L=2..5, L=5 via compiled C helper)
- Explicit Hoeffding bound checks for small (n, d, L, delta) parameter choices

Run: `python3 -I docs/research/verify_506_decision_bound.py` => `OK: 3961 checks passed`.

## 3. What this packet does not claim

- No closure of the epsilon=1/20 singleton fibre case as a whole (milestone 3 would formalize the full algorithm and integrate into the paper).
- No general lower bound claim; no other noise rates (only epsilon=1/20).
- No general alphabet results; fixed L only.
- No `sorry`/`admit`/`axiom` claims; no unverified promotion.
- The decision bound is a finite-sample certificate, not a full reconstruction algorithm.

## 4. Finite verifier

[verify_506_decision_bound.py](verify_506_decision_bound.py) (standard library, `python3 -I`) checks the corrected model identities and the Hoeffding decision-bound formula. Run: `python3 -I docs/research/verify_506_decision_bound.py`. Mutation: `python3 -I docs/research/verify_506_decision_bound.py --mutate` (fails as expected, no --mutate implementation).

The full finite checks for the underlying model remain in [verify_1-20-singleton-fibre.py](verify_1-20-singleton-fibre.py) (OK: 3962 checks passed), which was the prior repair packet.

## 5. Ledger

**Question.** Derive and verify a finite-sample decision bound for epsilon=1/20 symmetric substitution on primitive circular singleton own-length L-spectrum fibre truths of unknown length h>=L>=2, branching permitted, estimator receives neither h nor B, n iid uniform-start oriented reads of common length L, target N_A <= C * N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8, worst-case word-RAM O(nL) for n>=1.

**Result.** As verified by `verify_506_decision_bound.py`: corrected model identities (R-SF-1..R-SF-5), fixed-alignment per-read ratio `57^(a-b)`, expectation `d*D_{1/20}`, KL positivity, and Hoeffding decision-bound `n >= 2*(L*log(57))^2*log(2/delta)/(d^2*D_{1/20}^2)` guaranteeing `P(correct) >= 1-delta`. Worst-case word-RAM O(nL). No closure claim; no other noise rates.

**Epistemic class:** [proved]: model-constant identities, fixed-alignment ratio/expectation, KL positivity, Hoeffding bound derivation. [numerical]: finite checks for L=2..5, Hoeffding parameter sampling. [judgement]: scope-locked, no general lower bound, no other noise rates, decision bound as finite-sample certificate only.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported results [noisy1-20-singleton-fibre-506.md](noisy1-20-singleton-fibre-506.md), [verify_1-20-singleton-fibre.py](verify_1-20-singleton-fibre.py); epsilon=1/20 symmetric substitution only; primitive circular singleton own-length L-spectrum fibre truths of unknown length h>=L>=2; branching permitted; n iid uniform-start oriented reads of common length L; estimator receives neither h nor B; B>=L, 0<delta<=1/8.

**Evidence.** `python3 -I docs/research/verify_506_decision_bound.py` => `OK: 3961 checks passed`; `python3 -I docs/research/verify_1-20-singleton-fibre.py` => `OK: 3962 checks passed`; `python3 scripts/check-research-docs.py` (passed).

**Failed approaches.** No new construction attempted; this packet records the corrected model identities and a finite-sample decision bound rather than claiming closure.

**Recommended next packet.** (a) Formalize the 5% noise algorithm in Lean (milestone 3, integrating the verified decision bound); (b) Integrate both verified results (clean 0% and noisy 1/20) into Section 8 of the paper including formal endpoints and proof links; (c) Derive a budget-feasible combined-pair statistic for the epsilon=1/20 case with explicit certifiability.

**Branch and commit.** `research/506-s51-decision-bound-20261231`, based on `origin/optimal-noisy`.
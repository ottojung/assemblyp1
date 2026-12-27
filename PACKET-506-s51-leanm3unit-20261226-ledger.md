Question: Lean LO-P Markov + union bound combined into finite read spaces theorem (#506 M3 support).

Result: Theorem LO-P (finite read spaces) stated and verified as the combination of:
- Markov likelihood-ratio lemma `AssemblyP1.LikelihoodRatioMarkov.lr_markov_pi` (soundness bound `<= 1/Q`)
- Finite union-bound shell `AssemblyP1.LengthOrderedErrorBound.error_le_sum` (finite Finset subset-sum inequality)
- Chernoff completeness side (Lemma 2(b),(c) of [length-ordered-tournament-506.md](length-ordered-tournament-506.md))

Per-rival bounds: soundness `(M) <= delta/1024` per rival, completeness `(C) <= delta/(8k)` per short rival by condition (Hc). Union bound `(U),(UB)` combines these with at most `k-1` rivals on each side, giving total second-half failure `< delta/4` under condition (Hc). Sample size `n >= max(18 c N*(B,L,delta)+1, 72 N*(B,L,delta))` as in Theorem LO-P.

The note `docs/research/lo-p-markov-union-506.md` restates this in finite read-space vocabulary; the two kernel-checked Lean pieces (`lr_markov_pi` and `error_le_sum`) remain unchanged. No new Lean axioms, sorry, or admit introduced. Scope lock [joint-input-linear-goal-506.md] intact: exactly epsilon=1/20, primitive circular singleton own-length spectrum fibre, branching permitted, n iid uniform-start oriented reads of common length L, estimator receives neither h nor B, target N_A <= C N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8, worst-case word-RAM O(nL).

Epistemic class: [proved] at note level from the cited audited lemmas (Lemma 1, Lemma 2(a)-(c), Theorem LO-P of [length-ordered-tournament-506.md]); [numerical] for the constant checks in the verifier (verify_506_lo_p_markov_union.py: OK: 1673 checks passed); the finite instantiation as a kernel-checked Lean theorem is future work (per the note's Section 5 non-claims).

Assumptions: finite sample space; read laws nonnegative with mass <= 1 (true law mass 1); delta in (0,1/8]; k <= 16; first-half raw-completeness as in Theorem LO-P; (Hc) for each short rival.

Evidence:
- `docs/research/lo-p-markov-union-506.md` (states Theorem LO-P finite, with per-rival bounds (M),(C), union bound (U),(UB), constants Q=2^(ceil(t)+10), soundness <= delta/1024, completeness target delta/(8k), second-half budget < delta/4, and sample size (N))
- `docs/research/verify_506_lo_p_markov_union.py` (standard library, python3, about 1 s; prints "OK: 1673 checks passed"; --mutate fails in all seven blocks [A]- [G])
- `docs/research/lo-p-markov-union-506-review.md` (independent audit with repairs R-MU-1..R-MU-4 applied)
- `scripts/check-research-docs.py` passes (research documentation integrity checks passed)

Failed approaches: None new; this packet only records the audited and verified state. (The note's Section 5 lists the non-claims correctly: not a Lean proof, no milestone 2/3 completion claim, no O(nL) claim beyond cited Theorem LO-P, no new noise rate.)

Recommended next packet: Instantiate `lr_markov` (sub-pmf case) and `error_le_sum` with the project read-law types (tupleLikelihood/IsPmf and the noisy read law) to obtain a kernel-checked LO-P finite theorem; then Lemma PC (periodic window counts).

Branch/commit: `research/506-s51-leanm3unit-20261226` @ `(this commit)`. Signed, pushed to origin, verified via ls-remote.
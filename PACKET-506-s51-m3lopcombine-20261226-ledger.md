# Packet ledger: 506-s51-m3lopcombine-20261226

- Question: After merged `LeanM3LOPFinite506`, add one small exact Lean lemma
  that strengthens the finite LO-P combination by discharging the product-read
  soundness side, or add one small missing combinatorial/probabilistic Lean
  lemma needed for the LO-P theorem statement over finite read spaces.
- Result: Extended `AssemblyP1/LeanM3LOPFinite506.lean` with `prodBeats`,
  `soundness_mass_of_subpmf`, and `lop_second_half_finite_product_sound`.
  `soundness_mass_of_subpmf` discharges one per-rival soundness mass bound via
  `AssemblyP1.LikelihoodRatioMarkov.lr_markov_pi_subpmf`; the combined theorem
  instantiates `lop_second_half_finite` on the product-read space
  `Fin n → Ωread`, leaving only completeness and budget hypotheses.
- Epistemic class: kernel-checked Lean theorem (targeted module compilation).
- Assumptions: finite read space `Ωread`; candidate read laws nonnegative;
  truth law is a pmf (`∑ = 1`); rival laws are sub-pmfs (`∑ ≤ 1`);
  completeness and budget hypotheses supplied by caller; `Q > 0`, `k > 0`.
- Evidence: targeted `lean` compilation of
  `AssemblyP1/LeanM3LOPFinite506.lean` (with dependency oleans compiled from
  this worktree against cached Mathlib oleans) succeeded;
  `#print axioms` for all three theorems reports only
  `[propext, Classical.choice, Quot.sound]`. `python3 scripts/check-research-docs.py`
  passed.
- Failed approaches: `lake exe cache get` failed in this worktree (`leantar`
  not found in toolchain cache command path). Direct `lean` check also
  required compiling local dependency oleans (`LengthOrderedRule`,
  `LengthOrderedErrorBound`, `LikelihoodRatioMarkov`) into `/tmp/opencode`
  because no local `.lake` build existed.
- Recommended next packet: instantiate `qLaw` with the noisy DNA read model
  (`tupleLikelihood`/`IsPmf`) for the concrete LO-P product-read statement,
  then add the small Chernoff/completeness lemma (Lemma 2(b,c) shape) needed
  to discharge the remaining completeness hypotheses.
- Branch/commit: `research/506-s51-m3lopcombine-20261226` / (see git log).

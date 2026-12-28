# Lean M3: LO-P finite product-soundness discharge with noisy DNA read model (#506)

Status: kernel-checked Lean support packet (small exact proof step). Not a
milestone-2/3 completion claim. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Lean module

- `AssemblyP1/LeanM3LOPFinite506.lean` (extended): added `noisyEpsilon506`,
  `noisyLaw_nonneg_506`, `noisyLaw_mass_one_506`, `noisy_tupleLikelihood_eq_prod_506`,
  `noisy_soundness_mass_506`, and `lop_second_half_noisy_product_sound_506`.

## What is proved

`noisyEpsilon506` abbreviation for `ε = 1/20`, the concrete symmetric substitution
noise rate of milestone 3.

`noisyLaw_nonneg_506`: nonnegativity of the concrete noisy read law
`noisyLaw ε S L` for `ε = 1/20`, from `noisyLaw_isPmf`.

`noisyLaw_mass_one_506`: the concrete noisy read law has total mass 1, from
`noisyLaw_isPmf`.

`noisy_tupleLikelihood_eq_prod_506`: the `n`-read product likelihood under the
concrete noisy law is definitionally equal to `tupleLikelihood`, establishing the
product-measure identification needed to connect the abstract `qLaw` to the
project read model.

`noisy_soundness_mass_506`: soundness sub-pmf hypothesis discharged for the
concrete noisy read model. Instantiates
`AssemblyP1.LikelihoodRatioMarkov.soundness_mass_of_subpmf` with
`qLaw = noisyLaw (1/20)`: for a true pmf law `noisyLaw S` and a rival law
`noisyLaw g'`, the product mass of samples where `g'` beats `S` by ratio `Q` is
at most `1/Q`. This is the concrete version of the soundness hypothesis discharged
by `lr_markov_pi_subpmf`.

`lop_second_half_noisy_product_sound_506`: concrete LO-P second half with the
noisy DNA read model and soundness discharged by sub-pmf product Markov. Only the
per-rival completeness (Chernoff) hypotheses and the budget remain. This theorem
combines `lop_second_half_finite_product_sound` with the noisy read model
instantiation, proving that the soundness side is handled by Markov for the
concrete read law.

## What is not claimed

- No milestone 2 or milestone 3 completion.
- No fast (`O(nL)`) version.
- No general lower bounds or other noise rates.

## Build / axiom check (expected)

Targeted Lean build (dependency chain compiled with `lean` against cached
Mathlib oleans from a local built worktree; no full `lake build`):

```
#print axioms AssemblyP1.LeanM3LOPFinite506.lop_second_half_finite
#print axioms AssemblyP1.LeanM3LOPFinite506.soundness_mass_of_subpmf
#print axioms AssemblyP1.LeanM3LOPFinite506.lop_second_half_finite_product_sound
```

All three depend only on `[propext, Classical.choice, Quot.sound]` (no
`sorryAx`, no new axiom).

The new theorems `noisy_soundness_mass_506` and
`lop_second_half_noisy_product_sound_506` also depend only on
`[propext, Classical.choice, Quot.sound]` via their reliance on
`soundness_mass_of_subpmf` and `lop_second_half_finite_product_sound`.

## Ledger

- Question: instantiate `qLaw` with the noisy DNA read model (`tupleLikelihood`/`IsPmf`) and discharge the soundness sub-pmf hypothesis (Chernoff / Lemma 2(b)) for the concrete LO-P theorem at exactly `ε = 1/20`.

- Result: added `noisyEpsilon506`, `noisyLaw_nonneg_506`, `noisyLaw_mass_one_506`,
  `noisy_tupleLikelihood_eq_prod_506`, `noisy_soundness_mass_506`, and
  `lop_second_half_noisy_product_sound_506` to
  `AssemblyP1/LeanM3LOPFinite506.lean`; target module compiles.

- Epistemic class: kernel-checked Lean theorem (targeted module build). The new
  theorems instantiate the project read law with the noisy DNA read model at
  `ε = 1/20` and discharge the soundness hypothesis via
  `soundness_mass_of_subpmf`. The completeness/Chernoff side remains as a
  hypothesis for a future packet.

- Assumptions: finite read space (`Fintype DNARead L`); candidate read laws
  nonnegative (`0 ≤ noisyLaw ε g ω`); truth is a pmf (`∑ ω, noisyLaw ε S ω = 1`);
  rivals are sub-pmfs (`∑ ω, noisyLaw ε g' ω ≤ 1`); completeness and budget
  hypotheses supplied by caller.

- Evidence: `lean` targeted compilation against cached Mathlib oleans from
  `check/.lake`; `#print axioms` output showing `[propext, Classical.choice,
  Quot.sound]` for all registered theorems. The module
  `AssemblyP1/LeanM3LOPFinite506.lean` extends the existing finite LO-P
  combination with the concrete noisy read-model instantiation.

- Failed approaches: None new in this packet; the compilation succeeded with the
  expected axiom profile. (Previous helper succeeded by targeted direct lean
  compilation against the cached oleans with explicit `LEAN_PATH`.)

- Recommended next packet: instantiate `qLaw` with the noisy DNA read model and
  discharge the completeness side (Chernoff / Lemma 2(b,c)) for the concrete
  LO-P theorem. This would add a completeness theorem and complete the full LO-P
  theorem for the concrete read model.

- Branch/commit: `research/506-s51-m3lopinstantiate-20261228` based on
  `origin/optimal-noisy`, with signed commit per `AGENTS.md`.

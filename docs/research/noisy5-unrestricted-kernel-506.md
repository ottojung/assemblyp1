# #506 milestone 3: unrestricted 5%-noise comparators and the deterministic wrapper

Status: **kernel-checked Lean formalization** (this branch) plus a finite
exact verifier, for issue #506 milestone 3 at exactly `eps = 1/20`. This
packet closes the review's item 2 for the noisy model
([noisy5-lean-review-506.md](noisy5-lean-review-506.md) §2.5, §5): the
noisy analogue of milestone 1's unrestricted-kernel equivalence and a noisy
`deterministic_feasible` wrapper. It does **not** discover or formalize the
5% algorithm, does **not** prove that a feasible sample size exists, and
does **not** complete milestone 3.

Base: `origin/research/506-s49-leanaudit-20261211` at `05fa7bb` (which
contains `15dd634` and the review repairs `7c9c2e8`). Scope lock unchanged:
exactly `eps = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths, `h >= L >= 2`, branching allowed; `n`
iid uniform-start oriented reads of common length `L`; estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`,
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. Controlling plan:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. What is reused and what is noisy-specific

Module: [Noisy5UnrestrictedComparator](../../AssemblyP1/Noisy5UnrestrictedComparator.lean).

Milestone 1's unrestricted comparator file
[CleanUnrestrictedComparator](../../AssemblyP1/CleanUnrestrictedComparator.lean)
factors into a law-independent part and a law-specific part:

- Law-independent and reused verbatim: the finite bounded genome set
  `boundedGenomes`/`mem_bounded`, the full error `fullError`, and the
  identity `full_error_eq : fullError A r S = 1 - outputMass A C r S`
  (valid whenever all rotations of `S` lie in `C` and `A r` is a
  nonnegative summable probability vector).
- Law-specific: only nonnegativity of the tuple likelihood, which for the
  clean law comes from `circularReadPMF_isPmf` and for the 5% law from
  `noisy5Law_isPmf`.

So the transfer proof is law-generic in structure, exactly as the review
predicted, and this file instantiates it for the noisy law without touching
the milestone-1 definitions.

## 2. Noisy unrestricted-kernel equivalence

`Feasible5U` (line 30) is the noisy analogue of
`CleanUnrestrictedComparator.Feasible`: a countably supported kernel
`A : (Fin n → DNARead L) → DNAGenome → ℝ` (nonnegative, summable, total
mass one) with error mass `≤ δ` against every `InClass B L` truth under
`tupleLikelihood (noisy5Law S L) n`.

- `finite_of_unrestricted5` (line 39): every `Feasible5U B L n δ` is
  `Feasible5 B L n δ`. All mass outside the finite set
  `C = insert d (boundedGenomes B)` is moved to one default genome `d`;
  the truth class is bounded by `B`, so every rotation of every truth is
  already in `C`, and `full_error_eq` converts the unrestricted error into
  `1 - outputMass`. Moving out-of-class mass to `d` cannot increase
  `1 - outputMass` because it only adds nonnegative mass to a genome that
  is not a rotation of the truth.
- `unrestricted_of_finite5` (line 91): every `Feasible5 B L n δ` is
  `Feasible5U B L n δ`, by extending the finite kernel with zero mass.
- `feasible5U_iff` (line 125): the conjunction, the noisy analogue of
  `CleanUnrestrictedComparator.feasible_iff`.

## 3. Deterministic wrapper

`deterministic_feasible5` (line 132) mirrors
`CleanMinimaxDefinition.deterministic_feasible`: for a deterministic
estimator `A : (Fin n → DNARead L) → DNAGenome`, if its rotation-failure
probability `eventProb (noisy5Law S L) n (fun r => ¬ IsRotation (A r) S)`
is at most `δ` on every `InClass B L` truth, then `Feasible5 B L n δ`. The
kernel is the point mass at `A r`, and its error mass is the indicator of
`¬ IsRotation (A r) S`, so the event probability is exactly the weighted
error. This is the wrapper the review noted was missing for the noisy law.

## 4. Adjacent lower bound for the unrestricted notion

`feasible5U_lower` (line 167): for `2 ≤ L < B`, `0 < δ ≤ 1/8` and any
`Feasible5U B L n δ`,

    B⁴ log(1/δ) / (684 · v5 · L) ≤ n.

It is the kernel-checked adjacent bound `feasible5_lower` transported
through `feasible5U_iff`; no new estimate is proved. The constants are the
ones of [noisy5-channel-algebra-lower-506.md](noisy5-channel-algebra-lower-506.md)
§3 (`v5 = 45472/855`).

## 5. What this does not change

- Existence of a feasible sample size is still not proved: `Nstar5` still
  takes `h : ∃ n, Feasible5 B L n δ` as an argument. This packet does not
  discharge `h` (that needs milestone 2's algorithm).
- No `B = L` lower bound is proved.
- No 5% algorithm, upper bound or runtime bound is claimed.
- The equivalence is stated for the fixed 5% law only; no other noise rate
  is considered.

## 6. Evidence and claim status

Build: the packet's limited build

    lake build AssemblyP1.Noisy5ChannelAlgebra AssemblyP1.Noisy5AdjacentLower \
      AssemblyP1.Noisy5UnrestrictedComparator

completed successfully in this worktree (shared build directory, 9205 jobs
in the module's dependency closure). The five endpoint axiom reports in the
module list only `propext`, `Classical.choice`, `Quot.sound`. The module is
registered in `AssemblyP1.lean` next to the other milestone-3 imports and
axiom reports; the root file itself was not locally built (the shared build
does not contain oleans for all of its unrelated direct imports), so CI's
`lake build --wfail` remains the root check.

Finite verifier:
[verify_506_noisy5_unrestricted.py](verify_506_noisy5_unrestricted.py)
(source-text mirror checks plus exact rational arithmetic for the bounded
genome enumeration, `fullError = 1 - outputMass`, the mass-moving step, and
the deterministic error identity). Recorded output:

    OK: 4436 checks passed

The verifier is a finite supplement only; generality rests on the Lean
proofs.

| Claim | Status |
|---|---|
| `Feasible5U ↔ Feasible5` for the 5% law | **kernel-checked** (`feasible5U_iff`) |
| Deterministic noisy estimator with rotation-failure `≤ δ` is `Feasible5` | **kernel-checked** (`deterministic_feasible5`) |
| `B⁴log(1/δ)/(684·v5·L) ≤ n` for every unrestricted `Feasible5U`, `B > L` | **kernel-checked** (`feasible5U_lower`) |
| Existence of a feasible sample size / `Nstar5` unconditional | **open** — milestone 2 |
| `B = L` noisy lower bound | **open** |
| 5% upper bound / algorithm runtime | **open** — milestone 2 |

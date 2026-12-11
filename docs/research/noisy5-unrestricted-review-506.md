# #506 milestone 3: independent review of the 5% unrestricted-kernel packet (1601bd2)

Reviewer packet: independent review of `origin/research/506-s49-leanfeas-20261211`
at `1601bd2` (the branch also contains the earlier reviewed base `15dd634` and
the audit repairs `7c9c2e8`, `05fa7bb`). Files under review:

- `AssemblyP1/Noisy5UnrestrictedComparator.lean`
- `docs/research/noisy5-unrestricted-kernel-506.md`
- `docs/research/verify_506_noisy5_unrestricted.py`

The reviewer did not write these files. This review claims nothing new about
the 5% algorithm; milestone 2 remains open.

Scope lock (unchanged, [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)):
exactly `eps = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths, `h >= L >= 2`, branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`,
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`.

## Verdict summary

| Item | Verdict |
|---|---|
| 1. Builds (targeted, limited jobs) | **Pass.** `lake build AssemblyP1.Noisy5UnrestrictedComparator` replays 9205 jobs and completes successfully in this worktree against the shared `/home/lubko/leanbuild-s49` build directory. |
| 2. No `sorry`/`admit`/new axiom | **Pass.** No `sorry`, `admit`, or `axiom` declaration occurs in the module. All five endpoint `#print axioms` reports list only `propext`, `Classical.choice`, `Quot.sound`. |
| 3. `feasible5U_iff`, `deterministic_feasible5`, `feasible5U_lower` say what the note claims | **Pass.** Statement-by-statement check in §2; no mismatch found. |
| 4. Mirrors milestone 1's unrestricted-kernel files faithfully | **Pass.** The transfer proof is the clean proof with the noisy law substituted; the law-independent definitions and `full_error_eq` are imported and reused, not duplicated. §3. |
| 5. Finite verifier | **Pass as a finite supplement.** `python3 docs/research/verify_506_noisy5_unrestricted.py` prints `OK: 4436 checks passed`. It does not replace the general Lean proof. |

No blocking repair is required. The only caveat is inherited and correctly
stated by the note: the root `AssemblyP1.lean` was not locally build-verified
(§5).

## 1. Build and axioms

Setup: the reviewer worktree is at
`/workspace/assemblyp1-session49-20261211/leanbl`, a git worktree of the
project repository, checked out at `1601bd2` on
`research/506-s49-leanbl-20261211`. `.lake/build` is the shared
`/home/lubko/leanbuild-s49/build` and `.lake/packages` the shared package
checkout, exactly as in the other session-49 Lean worktrees.

Targeted build (no full project build):

```
lake build AssemblyP1.Noisy5UnrestrictedComparator
...
Build completed successfully (9205 jobs).
```

The job count agrees with the note's recorded `9205 jobs`. The five endpoint
reports are:

```
finite_of_unrestricted5      [propext, Classical.choice, Quot.sound]
unrestricted_of_finite5      [propext, Classical.choice, Quot.sound]
feasible5U_iff               [propext, Classical.choice, Quot.sound]
deterministic_feasible5      [propext, Classical.choice, Quot.sound]
feasible5U_lower             [propext, Classical.choice, Quot.sound]
```

`grep` for `\b(sorry|admit|axiom)\b` finds no occurrence in the Lean module
(the hits in the note and verifier are prose and source-shape checks).

## 2. What the three named endpoints say

- `feasible5U_iff (B L n : Nat) (delta : Real) :
  Feasible5U B L n delta <-> Feasible5 B L n delta` (line 125). Exactly the
  note's §2 claim: the countably supported noisy comparator and the
  finite-output one are equivalent. `Feasible5U` is a kernel
  `A : (Fin n -> DNARead L) -> DNAGenome -> Real` that is nonnegative,
  summable and has total mass one, with
  `sum_r tupleLikelihood (noisy5Law S L) n r * fullError A r S <= delta` on
  every `InClass B L` truth. This is the noisy analogue of
  `CleanUnrestrictedComparator.Feasible`.
- `deterministic_feasible5 (B L n : Nat) (delta : Real)
  (A : (Fin n -> DNARead L) -> DNAGenome)
  (hA : forall S, InClass B L S ->
    eventProb (noisy5Law S L) n (fun r => not IsRotation (A r) S) <= delta) :
  Feasible5 B L n delta` (line 132). Exactly the note's §3 claim, and the
  kernel is the same point mass `if D = A r then 1 else 0` as milestone 1's
  `deterministic_feasible`.
- `feasible5U_lower (B L n : Nat) (hL : 2 <= L) (hBL : L < B)
  (delta : Real) (hdelta0 : 0 < delta) (hdelta : delta <= 1/8)
  (h : Feasible5U B L n delta) :
  (B : Real)^4 * Real.log (1/delta) / (684 * v5 * (L : Real)) <= (n : Real)`
  (line 167). Exactly the note's §4 claim. Its proof is
  `feasible5_lower ... ((feasible5U_iff B L n delta).mp h)`, i.e. the
  kernel-checked adjacent bound `feasible5_lower` transported through the
  equivalence; no new estimate is proved. The constants are the ones of
  [noisy5-channel-algebra-lower-506.md](noisy5-channel-algebra-lower-506.md)
  with `v5 = 45472/855`.

The note also correctly records what is *not* claimed: existence of a feasible
sample size (`Nstar5` still takes `h : exists n, Feasible5 B L n delta`), no
`B = L` lower bound, no 5% algorithm, upper bound or runtime bound.

## 3. Faithfulness to the milestone-1 unrestricted-kernel files

`AssemblyP1/CleanUnrestrictedComparator.lean` factors into

- law-independent definitions `boundedGenomes`, `mem_bounded`, `fullError`
  and the identity `full_error_eq : fullError A r S = 1 - outputMass A C r S`;
- a transfer argument whose only law-specific input is nonnegativity of the
  tuple likelihood.

The noisy module imports `CleanUnrestrictedComparator` and reuses the first
group verbatim (no redefinition of `boundedGenomes`, `fullError` or
`full_error_eq`). Its proofs line up with the clean ones:

| Clean | Noisy | Difference |
|---|---|---|
| `finite_of_unrestricted` | `finite_of_unrestricted5` | same fallback word, same `C = insert d (boundedGenomes B)`, same mass-moving `A'`, same `full_error_eq` rewrite; final nonnegativity uses `noisy5Law_isPmf` instead of the clean channel's positivity proof. |
| `unrestricted_of_finite` | `unrestricted_of_finite5` | identical extension by zero mass; the noisy law enters only in `Feasible5`'s error statement. |
| `feasible_iff` | `feasible5U_iff` | conjunction of the two directions. |
| `deterministic_feasible` (in `CleanMinimaxDefinition`) | `deterministic_feasible5` | identical point-mass kernel and rotation-indicator error identity; `circularReadPMF` replaced by `noisy5Law`. |

The naming convention differs because the noisy finite-output notion lives in
`Noisy5AdjacentLower` (`Feasible5`) rather than a separate
`NoisyMinimaxDefinition` module: the noisy unrestricted notion is `Feasible5U`.
That is a structural, not a mathematical, difference. The note's claim that
"the transfer proof is law-generic in structure" is accurate.

## 4. Finite verifier

`python3 docs/research/verify_506_noisy5_unrestricted.py` prints
`OK: 4436 checks passed` (reproduced). It combines:

- source-shape checks: the five theorems and their `#print axioms` lines
  exist, the kernel shape and noisy event match the milestone-1 counterparts,
  `feasible5U_lower` transfers through `feasible5U_iff`, the constants are
  `684 * v5 * L`, and the module is registered in `AssemblyP1.lean`;
- exact rational finite checks: the bounded-genome enumeration,
  `fullError = 1 - outputMass` for finitely supported kernels whose rotations
  lie in the output set, the mass-moving step (`A'` nonnegative, sums to one on
  `C`, cannot increase the error), and the deterministic error identity
  `eventProb = likelihood-weighted errorMass`.

This is a finite supplement only. The general statements are proved in Lean,
and the verifier's source-text checks do not independently verify them.

## 5. Qualifications and limits

- The root `AssemblyP1.lean` was not locally built: the shared build does not
  contain oleans for all of its unrelated direct imports. Registration and the
  two root axiom-report lines were checked by inspection and by importing the
  module directly; CI's `lake build --wfail` remains the root check. This is
  the same qualification as in the earlier
  [noisy5-lean-review-506.md](noisy5-lean-review-506.md).
- The packet closes only the review's item 2 for the noisy model
  (unrestricted-kernel equivalence plus the deterministic wrapper). It does
  not prove that `Feasible5` is inhabited, and it does not touch `B = L`.
- The equivalence is for the fixed 5% law only; no other noise rate is
  considered.

## 6. Conclusion

**PASS** for build, axiom hygiene, statement fidelity, and faithfulness to the
milestone-1 unrestricted-kernel files, with the single non-blocking caveat
that the root file is left to CI. The module is a faithful noisy instantiation
of the clean transfer proof and adds no unsupported claim.

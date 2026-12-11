# #506 milestone 3: independent review of the uniform 5% lower-bound assembly

Status: **independent review, PASS** (two non-blocking prose observations).
Session 49, 2026-12-11, reviewer branch `research/506-s49-lbreview-20261211`,
based on `origin/optimal-noisy` at `ff0657f`. The reviewer did not write the
reviewed files. This review claims no new lower bound and no milestone
completion; milestone 2 remains open.

Subject: `origin/research/506-s49-leanlb-20261211` at `ebd7dc3`, two commits
`391750f` (Lean module) and `ebd7dc3` (note and finite verifier), adding 523
lines in four files:

- `AssemblyP1/Noisy5LowerBoundAssembly.lean` (186 lines);
- the registration in `AssemblyP1.lean` (one import and nine `#print axioms`
  lines);
- `docs/research/noisy5-lower-bound-assembly-lean-506.md`;
- `docs/research/verify_506_noisy5_lower_bound_assembly.py`.

The branch is based on `29da67d`, an ancestor of the current
`origin/optimal-noisy` tip `ff0657f`.

Scope lock (unchanged, [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)):
issue #506, exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths, `h >= L >= 2`,
branching allowed; `n` iid uniform-start oriented reads of common length
`L`; the algorithm gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)`.

## Verdict summary

| Item | Verdict |
|---|---|
| 1. Targeted build; no `sorry`/`admit`/new axiom; axioms of every endpoint | **PASS.** `lake build AssemblyP1.Noisy5LowerBoundAssembly` completes (9209 jobs); a fresh `lake env lean` elaboration of the module also exits 0; all nine endpoints depend only on `propext`, `Classical.choice`, `Quot.sound`. |
| 2. Fidelity: comparator class, read law, constants, log base, split, hypotheses | **PASS with two prose nits.** The statement is the benchmark `N*` class and the benchmark read law; the constants and the `B > L` / `B = L` split match the audited notes; no hypothesis is hidden or weakened. The nits are in §6. |
| 3. Lower-bound half of the #506 target; what remains for two-sided | **PASS as the lower-bound half.** This is `X5` items 1-4, exactly what the composition uses. The upper half (`X5(5)` for `B > L`, the Lean `B = L` upper bound) and feasibility existence remain. §3. |
| 4. Merge safety into the current `origin/optimal-noisy` tip | **PASS.** Merged `ebd7dc3` into `ff0657f` with no conflicts; the module builds on the merged tree (9209 jobs). The reviewed branch was not edited. |

## 1. Build and axioms

Setup: this reviewer worktree is a git worktree of the project at
`ff0657f`; `.lake/build` is the shared `/home/lubko/leanbuild-s49/build`
and `.lake/packages` the shared package checkout at the manifest revisions
(no build directory was copied). Free disk was checked first: about 2 GB.

```
lake build AssemblyP1.Noisy5LowerBoundAssembly
...
Build completed successfully (9209 jobs).
```

The job count agrees with the note. To rule out a pure cache replay, the
module was also elaborated from source:

```
lake env lean AssemblyP1/Noisy5LowerBoundAssembly.lean
```

Exit 0. The nine `#print axioms` reports are:

```
inClass_mono            [propext, Classical.choice, Quot.sound]
feasible5U_mono         [propext, Classical.choice, Quot.sound]
feasible5_mono          [propext, Classical.choice, Quot.sound]
sample_constant_le      [propext, Classical.choice, Quot.sound]
feasible5U_NstarLB_le   [propext, Classical.choice, Quot.sound]
feasible5_NstarLB_le    [propext, Classical.choice, Quot.sound]
Nstar5_NstarLB_le       [propext, Classical.choice, Quot.sound]
deterministic_NstarLB_le [propext, Classical.choice, Quot.sound]
lengthBlind_NstarLB_le  [propext, Classical.choice, Quot.sound]
```

`grep -nE "\b(sorry|admit|axiom|native_decide|opaque|unsafe)\b"` on the module
finds nothing. The root `AssemblyP1.lean` registration was checked by
reading it (import at line 9, the nine axiom reports at lines 1428-1436);
a full root build was not attempted, because the shared build is not a
complete root build (the same limitation recorded in
[noisy5-lean-review-506.md](noisy5-lean-review-506.md)). CI `lake build
--wfail` on a complete checkout remains the integrator's check.

Verdict: **PASS**.

## 2. Fidelity

### 2.1 Comparator class

`Feasible5U B L n delta` is a countably supported randomized kernel
`A : (Fin n -> DNARead L) -> DNAGenome -> Real` with nonnegative summable
rows of total mass 1, whose error mass on every `InClass B L` truth is at
most `delta`. It is the noisy analogue of the clean unrestricted notion,
and `feasible5U_iff` proves it equivalent to the finitely supported
`Feasible5`.

The controlling plan says: "`N*` is the unrestricted minimax sample
requirement over this class with length at most `B`, allowing a randomized
competitor that knows `B`." `Feasible5U` has exactly this class: `A`
depends only on the reads (so not on `h`), while the existential kernel may
vary with `B`, `L`, `n`, `delta`. The packet's `Feasible5U` description
("may know `B`, not `h`") is therefore the benchmark's `N*` class.
**MATCH.**

### 2.2 Read law and truth class

- `InClass B L S` is `S.IsPrimitive ∧ L <= S.len ∧ S.len <= B ∧
  spectrumFibreCard S L = 1`: primitive circular words of length `h` with
  `L <= h <= B` and singleton own-length `L`-spectrum fibre. Branching is
  not excluded (there is no unbranched hypothesis).
- `noisy5Law S L` is `noisyLaw (1/20) S L`, i.e. `transform (1/20)` of
  `circularReadPMF S L`: a uniformly random oriented start and the product
  substitution channel (`1 - epsilon` for a match, `epsilon / 3` for each of
  the three mismatches). `tupleLikelihood` is the `n`-fold product, i.e.
  iid reads.

**MATCH** with the scope-lock read law.

### 2.3 Statement

`#print NstarLB` gives exactly

```
max (if L < B then 1/52500 * B^4 * (log(1/delta)/log 2) / L else 0)
    (1/100000000 * L * (log(1/delta)/log 2 + log L)),
```

i.e. the note's `max{B^4 t/(52500 L) if B > L, 10^-8 L(t + ln L)}` with
`t = log_2(1/delta)`.

- `B = L` term: `feasible5U_full_length_combined` is exactly
  `10^-8 L (t + ln L) <= n` for `2 <= L`, `0 < delta <= 1/8`,
  `Feasible5U L L n delta`; this is `X5(3)` lower half of
  [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) §0.
- `B > L` term: `feasible5U_lower` is
  `B^4 ln(1/delta)/(684 v5 L) <= n` for `2 <= L < B`, and
  `sample_constant_le` proves `1/52500 <= ln 2/(684 v5)` from Mathlib's
  `Real.log_two_gt_d9`. This is `X5(2)` of
  [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
  §7 with the composition constant `c_B = 1/52500` of
  [composition3-promise-506.md](composition3-promise-506.md).
- Log base: the adjacent bound is stated in `ln`; dividing by `ln 2` gives
  the `log_2` form. The `B = L` bound is stated in `log_2` natively. Both
  match the audited notes, which use `t = log_2(1/delta)`.
- Split: the adjacent argument "makes no claim at `B = L`"
  ([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
  §7), hence the `if L < B`. The `B = L` term is present for every
  `B >= L` (via monotonicity `feasible5U_mono`), which is `X5(4)`.

The main theorem `feasible5U_NstarLB_le` has exactly the hypotheses
`2 <= L`, `L <= B`, `0 < delta`, `delta <= 1/8` and
`Feasible5U B L n delta`; nothing is hidden. The `Nstar5` corollary takes
the feasibility-existence hypothesis `exists n, Feasible5 B L n delta`,
exactly as stated (existence is the open upper-bound direction).

A reviewer observation (not formalized, not needed for the verdict): for
`B > L >= 2` and `t >= 3`, the `B^4` term dominates the `B = L` term.
Indeed `B^4 t/(52500 L) >= L^3 t/52500`, while
`10^-8 L(t + ln L) <= 10^-8 L^2 t` using `ln L <= L - 1` and `t >= 3`;
and `L^3 t/52500 >= 10^-8 L^2 t` for `L >= 2`. Hence `NstarLB` is the
expected piecewise form.

Verdict: **PASS**; the prose nits are in §6.

## 3. Is this the lower-bound half the #506 target needs?

The target is `N_A <= C N*`. A branch whose read count is bounded by
`c NstarLB` is competitive as soon as `NstarLB <= N*`, since then
`N_A <= c NstarLB <= c N*`. This module proves `NstarLB <= N*` (in the
`Nstar5` form, conditional on finiteness), together with `X5(1)`
(monotonicity) and `X5(4)` (the `B = L` bound at every `B >= L`). That is
exactly `X5` items 1-4, and
[composition3-audit-506.md](composition3-audit-506.md) §4.1 verifies that
the composition theorem uses only those items and never `X5(5)`.

What remains for a two-sided statement:

1. **Upper bound on `N*`.** For `B > L`, `N* <= C B^4 t/L` is `X5(5)`,
   **OPEN** in the notes ([composition3-promise-506.md](composition3-promise-506.md)
   §X5). For `B = L`, the audited note proves
   `N* <= 15000 L(t + ln L)`, but that upper half is **not formalized in
   Lean**. Together with this module these would give
   `N* = Theta(NstarLB)` (at `B = L` with the constant ratio `1.5e12`;
   at `B > L` only after `X5(5)`).
2. **Feasibility existence.** No `n` is proved feasible, so `N*` is not
   proved finite; `Nstar5` is conditional on it. This is the 5% algorithm
   side (milestone 2).
3. **The algorithm and runtime.** `N_A`, its `O(nL)` word-RAM bound, the
   dispatch and the composition branches `X6'`-`X10'` are outside this
   packet.

So the package is precisely the lower-bound half of the yardstick, not a
two-sided evaluation of `N*` and not a milestone completion.

## 4. Merge safety

`origin/optimal-noisy` advanced during this session from `5d05a00` to
`ff0657f`; the merge test used the newest fetched tip. Merging
`origin/research/506-s49-leanlb-20261211` (`ebd7dc3`) into `ff0657f` in a
scratch branch produced no conflicts (the four-file, 523-line diff applied
cleanly), and

```
lake build AssemblyP1.Noisy5LowerBoundAssembly
Build completed successfully (9209 jobs).
```

on the merged tree. The merged module source is byte-identical to
`ebd7dc3`, and no imported module changes in the merge, so the fresh
elaboration of §1 covers it. The reviewed branch was not edited; the
scratch merge branch was deleted.

## 5. Finite verifier

The author's verifier was run at `ebd7dc3`:

```
python3 docs/research/verify_506_noisy5_lower_bound_assembly.py
OK: 1043 checks passed
```

This review adds an independent finite checker,
[verify_506_noisy5_lower_bound_assembly_review.py](verify_506_noisy5_lower_bound_assembly_review.py):

```
python3 docs/research/verify_506_noisy5_lower_bound_assembly_review.py
OK: 1064 checks passed
```

It checks with exact `Fraction` arithmetic: `684 v5 = 181888/5`;
`1/52500 <= 0.6931471803/(684 v5)`; the exact reciprocal `684 v5/ln 2` is
bracketed in `(52480, 52482)` using an exact rational upper bound for
`ln 2` from `ln 2 = 2 atanh(1/3)`; the algebraic identity on a grid; that
`t >= 3` on the stated domain; the `B = L` / `B > L` shape of the maximum
(with the conservative surrogate `ln L <= L - 1`); monotonicity in `B`;
and the conversion step. Both verifiers are finite supplements, not
substitutes for the general Lean proofs.

## 6. Repairs and observations

No blocking repair. Documentation only:

1. The note and the module docstring call the exact adjacent constant
   "about `1/52480`". The exact value is `ln 2/(684 v5) = 1/52481.78...`;
   `about 1/52482` would be closer. The proved inequality
   `1/52500 <= ln 2/(684 v5)` is unaffected.
2. The note says "`composition3-promise-506.md` is not on this branch".
   That file is present at the branch base `29da67d` (inherited from
   `origin/optimal-noisy`), so the parenthetical is inaccurate. It does
   not affect the correspondence table, which cites the file correctly.

Minor prose nuance: "a feasible `n` is exactly an `n` with `N* <= n`"
uses monotonicity of feasibility in `n`, which is not formalized; only the
direction actually used (`N* <= n` for feasible `n`) is proved.

## 7. Ledger

- **Question.** Does the `ebd7dc3` assembly build, stay axiom-clean, state
  the benchmark's 5% lower bound faithfully with the audited constants,
  supply the lower-bound half the #506 target needs, and merge safely into
  the current `origin/optimal-noisy`?
- **Result.** Yes for all four. `NstarLB(B,L,delta) = max{B^4 t/(52500 L)
  if B > L, 10^-8 L(t + ln L)} <= n` for every `Feasible5U` comparator,
  with `t = log_2(1/delta)`, `2 <= L <= B`, `0 < delta <= 1/8`; nine
  endpoints, all with only `propext`, `Classical.choice`, `Quot.sound`;
  clean merge into `ff0657f` and a successful targeted build there.
- **Epistemic class.** Independent review of kernel-checked Lean; the
  constants are exact-arithmetic finite checks. No new mathematical claim.
- **Assumptions.** The #506 benchmark and scope lock; `Feasible5U` as the
  benchmark `N*` class (confirmed by the controlling plan); the previously
  reviewed lower-bound modules.
- **Evidence.** `lake build` and fresh `lake env lean` elaboration of
  `AssemblyP1/Noisy5LowerBoundAssembly.lean` (9209 jobs, exit 0); axiom
  reports; `grep` for placeholders; author's verifier (1043 checks) and the
  reviewer's verifier (1064 checks); the clean merge into `ff0657f`.
- **Failed approaches.** None needed; the first build attempt used an
  unsupported `-j` flag of a different Lake version and was rerun without
  it.
- **Recommended next packet.** Formalize the audited `B = L` upper bound
  `N* <= 15000 L(t + ln L)` to obtain a kernel-checked two-sided
  `Theta(L(t + ln L))` at `B = L`, and keep `X5(5)` (the `B > L` upper
  bound) as the open yardstick item. Neither is milestone 2.
- **Branch and commit.** Reviewer branch
  `research/506-s49-lbreview-20261211` (based on `origin/optimal-noisy` at
  `ff0657f`); reviewed subject
  `origin/research/506-s49-leanlb-20261211` at `ebd7dc3`.

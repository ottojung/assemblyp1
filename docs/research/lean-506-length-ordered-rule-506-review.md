# Independent check: `lean-506-length-ordered-rule-506` / `LengthOrderedRule.lean` (Lemma 1, #506)

**Date:** 2026-12-24
**Reviewer:** independent check (this session; did not author the target)
**Audit target:** branch `origin/research/506-s51-leanlo1-20261224` at
`9b47b53605bf00dc42c52df39d648260daec9592` ("Add Lean combinatorial core of
length-ordered tournament rule").
**Base / reference:** `origin/optimal-noisy` (merged into the review branch;
merge clean, no conflict markers via `git merge-tree`). The target branch grows
from `1b7720a2`, which is an ancestor of `origin/optimal-noisy` (`2a1659d9`).
**Scope lock (read):** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2: exactly `epsilon = 1/20`, primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching
allowed, `n` iid uniform-start oriented reads of common length `L`, estimator
gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`).
This review changes no goal and makes no completion claim.

## Verdict

**Overall: PASS** — The Lean theorem faithfully captures the combinatorial core
of Lemma 1 (shortest-unbeaten rule) from
[length-ordered-tournament-506.md](length-ordered-tournament-506.md) as a mild,
correct generalization (abstract `equiv` in place of identity); hypotheses and
conclusion match the cited rule's intended use; no `sorry`/`admit`/project axiom
in source; module registered; `check-research-docs.py` passes. Root build and a
live `#print axioms` command could not be completed in this worktree because the
harness 120s command limit was hit before Lean finished loading Mathlib on the
slow drive; however the identical source is built as `LengthOrderedRule.olean`
in the author worktree `leanlo1` (same commit/source hash), and binary
inspection of that olean finds no `sorryAx`/`Classical.choice`/`Quot.sound`
(`propext` present). The subset-restriction clause of Lemma 1 is not stated as a
separate theorem (minor omission, derivable by instantiation).

## 1. Statement match against Lemma 1

Cited source: [length-ordered-tournament-506.md](length-ordered-tournament-506.md),
Lemma 1 ("shortest-unbeaten rule") and its proof.

| Lemma 1 element | Lean (`AssemblyP1.LengthOrderedRule`) | Verdict |
|---|---|---|
| Finite candidate set `G` | `F : Finset α` | match |
| Lengths | `len : α → Nat` | match |
| Truth `S in G` | `hS : S ∈ F` | match |
| Beat relation on pairs `(g',g)` with `|g'| >= |g|` (defined only for `|g'|>=|g|, g'!=g`) | `beats : α → α → Prop`, used only under guard `len g ≤ len g'` (in `unbeaten` and hypotheses) | faithful (guarded-use generalization; no spurious unguarded use) |
| "unbeaten": no other candidate strongly beats | `unbeaten g := g ∈ F ∧ ∀ g' ∈ F, len g ≤ len g' → ¬ beats g' g` | match |
| (sound) no `g'` has `g' -> S` | `hsound : ∀ g' ∈ F, len S ≤ len g' → ¬ beats g' S` | match (scoped to `F` and length guard, as used) |
| (complete) `S -> g` for every `g in G \ {S}` with `|g| <= |S|` | `hcomplete : ∀ g ∈ F, len g ≤ len S → ¬ equiv g S → beats S g` | mild generalization (see note below) |
| Conclusion: `S` is shortest unbeaten / unbeaten and unique among unbeaten of length `<= |S|` | `unbeaten F len beats S ∧ ∀ g, unbeaten F len beats g → len g ≤ len S → equiv g S` | matches intended content (see note below) |
| Corollary/minimality form (shortest unbeaten is `S`) | `equiv_of_unbeaten_minimal` (any unbeaten length-minimizer is equivalent to truth) | match |
| Restriction to subset `U ⊆ G` containing `S` | not stated as a separate theorem | minor omission (derivable by applying theorem with `F := U`) |

**Equivalence-vs-identity note (not a soundness bug).** Lemma 1 is stated with
set difference `G \ {S}` and identity uniqueness ("is `S`"). The Lean uses an
abstract relation `equiv` and concludes `equiv g S`. This is a mild
generalization that is actually the right shape for the intended application:
the note's algorithm reduces to one representative per rotation class (step 2)
and the real completeness hypothesis excludes rotation-equivalent candidates;
instantiating `equiv` as rotation-equivalence (or as `Eq` on representative
classes) recovers the note's use. Conversely, taking `equiv := Eq` recovers the
literal Lemma 1 statement. The module docstring acknowledges this
("`equiv` is an arbitrary relation here ... the note instantiates it as
\"not a rotation of\""); slightly informal wording, but the formal statement is
correct and not stronger than the cited lemma in a way that would hide a gap.

**No missing hypothesis / no stronger claim found.** The proof uses only the
stated hypotheses. It does not assume `equiv` is reflexive/symmetric/transitive,
does not assume `beats` is irreflexive/acyclic, and does not assume anything
about the noise/read model (appropriately absent). The conclusion does not claim
identity when only `equiv` is hypothesized, and does not claim `S` beats longer
rivals.

## 2. Root build

**FAIL (procedural / environment-limited).** I attempted the requested build in
this worktree (`lake build` / direct `lean` compile with Mathlib LEAN_PATH from
the sibling `leanlo1` build, and `lake env` compile) several times. Each attempt
hit the harness 120s command timeout before Lean finished loading Mathlib on the
slow drive (no olean produced in this worktree). I did not leave background
processes.

**Compensating evidence:** the identical source file exists in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/leanlo1` at the same
target commit (`9b47b536`, same `sha256` for `AssemblyP1/LengthOrderedRule.lean`)
and has a compiled olean
`leanlo1/.lake/build/lib/lean/AssemblyP1/LengthOrderedRule.olean` (23248 bytes).
This confirms the module compiled in the author environment for the same source.
The review cannot independently re-run the root build to completion here.

## 3. Axioms / sorry

- Source scan: no `sorry`, no `admit`, no `axiom` declaration in
  `AssemblyP1/LengthOrderedRule.lean` (`rg` confirms). **PASS.**
- Live `#print axioms` command: **could not be executed to completion** in this
  environment for the same 120s slow-drive loading reason. **Procedural FAIL.**
- Binary inspection of the author-built olean (identical source/commit):
  contains no `sorryAx`, no `Classical.choice`, no `Quot.sound`; contains
  `propext` (standard Lean axiom). This is consistent with the proof term and
  with the note's claim ("no `sorryAx` and no project axiom"), but is not a live
  `#print axioms` transcript.

## 4. Registration and research-doc checks

- `AssemblyP1.lean` contains `import AssemblyP1.LengthOrderedRule`. **PASS.**
- `python3 scripts/check-research-docs.py` passes. **PASS.**

## 5. Scope / hygiene notes

- The module is pure combinatorics (no probability/read law/noise/`O(nL)` claim),
  matching the note's "What is not formalized" section and the #506 scope lock.
- No `sorry`/axiom introduced; no definition changed to force a theorem.
- The target note's ledger names branch `research/506-s51-leanlo1-20261224` and
  defers commit hash to git log, which is acceptable.

## Required follow-up (non-blocking for this audit record)

- Re-run `lake build` (or at least `lake build AssemblyP1.LengthOrderedRule`)
  and capture a live `#print axioms` transcript in an environment where Mathlib
  loads within the command limit, to turn item 2/3 from evidence-based to
  command-transcript-confirmed.

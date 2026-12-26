# Merge prep: Lemma PC Lean module (`leanm3lemma-pc-506`, #506 M3)

**Packet:** merge-prep for Lemma PC Lean module (build confirmed) (#506,
HANDOVER priority 7 / M3).  
**Date:** 2026-12-26  
**Merge-prep branch:** `research/506-s51-lemmapcmergeprep-20261226`  
**Base:** current `origin/optimal-noisy` at `96b0e97d881f066c099f10fbea7a85c7a92f295c`.

**Scope lock (unchanged, #506 milestone 2):** exactly `epsilon = 1/20`
symmetric substitution, primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid
uniform-start oriented reads of common length `L`, estimator gets neither `h`
nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`. No other noise
rates, no general lower bound, no milestone completion claimed.

## What this branch contains

This clean merge-prep branch is based on current `origin/optimal-noisy`
(`96b0e97d`) and carries the Lemma PC module commit cherry-picked as
`a381df5cc92fe6be96861aa209b40d4300736ca9` (original module commit
`7d8bd2f21cfcc277818cf796e49151dd0e79cdfa` on
`origin/research/506-s51-leanm3lemmapc-20261225`, author/committer Otto Jung,
signed):

- `AssemblyP1/leanm3lemma-pc-506.lean` — self-contained `Init`-only Lean
  formalization of the five Lemma PC combinatorial items (positions, count
  formula, necessity, end patterns, start patterns).
- `docs/research/leanm3lemma-pc-506-review.md` — module review note.
- `AssemblyP1.lean` — escaped import
  `import AssemblyP1.«leanm3lemma-pc-506»` registered.

Prior confirmations (read, not re-proved here):
- Static audit PASS: `cf08abea74eabe1e34a1185b09bbf7809a06102e`
  (`docs/research/leanm3lemma-pc-506-audit.md`) — statement mapping, Gap
  equivalence, no `sorry`/`admit`/`axiom` by scan; Lean execution was then
  environment-blocked.
- Build/axiom confirmation PASS: `5b82c02ebe5a1344d3bea8c161ac826eea522c7c`
  (`docs/research/leanm3lemma-pc-506-build-audit.md`) — clean compile and
  `#print axioms` on target commit `7d8bd2f2`.

## Merge-prep confirmation (this session)

Working tree: clean worktree at `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/lemmapcmergeprep`, branch created from `origin/optimal-noisy`. No other Lean build run.

### 1) Focused module compile

Command:

```sh
cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/lemmapcmergeprep
timeout 120 lean AssemblyP1/leanm3lemma-pc-506.lean 2>&1; echo "EXIT:$?"
```

Exact output:

```text
EXIT:0
```

### 2) Olean emit

Command:

```sh
mkdir -p /tmp/opencode/leanm3pcmerge/AssemblyP1
timeout 120 lean -R . -o /tmp/opencode/leanm3pcmerge/AssemblyP1/leanm3lemma-pc-506.olean AssemblyP1/leanm3lemma-pc-506.lean 2>&1; echo "EXIT:$?"
```

Exact output:

```text
EXIT:0
```

### 3) `#print axioms` for main declarations

Scratch file (`/tmp/opencode/leanm3pcmerge/check_axioms.lean`):

```lean
import AssemblyP1.«leanm3lemma-pc-506»

#print axioms AssemblyP1.leanm3lemmaPC506.positions_N
#print axioms AssemblyP1.leanm3lemmaPC506.positions_c
#print axioms AssemblyP1.leanm3lemmaPC506.aClosed_eq_aBrute
#print axioms AssemblyP1.leanm3lemmaPC506.count_formula
#print axioms AssemblyP1.leanm3lemmaPC506.T_le_Td
#print axioms AssemblyP1.leanm3lemmaPC506.necessity_no_gap
#print axioms AssemblyP1.leanm3lemmaPC506.end_patterns
#print axioms AssemblyP1.leanm3lemmaPC506.StartCount_eq_of_gap
#print axioms AssemblyP1.leanm3lemmaPC506.start_patterns
```

Command:

```sh
LEAN_PATH=/tmp/opencode/leanm3pcmerge timeout 120 lean /tmp/opencode/leanm3pcmerge/check_axioms.lean 2>&1; echo "EXIT:$?"
```

Exact output:

```text
'AssemblyP1.leanm3lemmaPC506.positions_N' does not depend on any axioms
'AssemblyP1.leanm3lemmaPC506.positions_c' does not depend on any axioms
'AssemblyP1.leanm3lemmaPC506.aClosed_eq_aBrute' depends on axioms: [propext, Quot.sound]
'AssemblyP1.leanm3lemmaPC506.count_formula' depends on axioms: [propext, Quot.sound]
'AssemblyP1.leanm3lemmaPC506.T_le_Td' depends on axioms: [propext, Quot.sound]
'AssemblyP1.leanm3lemmaPC506.necessity_no_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.leanm3lemmaPC506.end_patterns' depends on axioms: [propext, Quot.sound]
'AssemblyP1.leanm3lemmaPC506.StartCount_eq_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.leanm3lemmaPC506.start_patterns' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT:0
```

## Verdict

**PASS (merge-ready).** The module+review+import from `7d8bd2f2` cherry-picks
cleanly onto current `origin/optimal-noisy`, compiles cleanly (Lean 4.34.0,
exit 0), and its main declarations depend only on standard axioms
`[propext, Classical.choice, Quot.sound]` subsets with no `sorryAx`/no
nonstandard axiom. No new axioms/sorry introduced.

## What this does not claim

No algorithm, no noisy-read model, no sample-complexity bound, no `O(nL)`
runtime claim, no #506 milestone 2/3 completion, and no general lower bound.
This is merge-prep/confirmation only; mathematical correctness rests on the
kernel-checked module and the cited source/review/audit notes.

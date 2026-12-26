# Build/axiom confirmation: Lemma PC Lean module (`leanm3lemma-pc-506`)

**Packet:** Lean build/axiom confirmation for Lemma PC module (unblocks merge)
(#506, HANDOVER priority 7 / M3).  
**Date:** 2026-12-26  
**Target branch:** `origin/research/506-s51-leanm3lemmapc-20261225`  
**Target commit:** `7d8bd2f21cfcc277818cf796e49151dd0e79cdfa` ("Formalize Lemma PC periodic window counts in Lean (#506)")  
**Prior audit:** `cf08abea74eabe1e34a1185b09bbf7809a06102e` (`docs/research/leanm3lemma-pc-506-audit.md`) — static PASS, Lean execution blocked by host `lean` futex hang.

**Scope lock (unchanged, #506 milestone 2):** exactly `epsilon = 1/20`
symmetric substitution, primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid
uniform-start oriented reads of common length `L`, estimator gets neither `h`
nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`. No other noise
rates, no general lower bound, no milestone completion claimed.

## Environment / preflight

- Working worktree: `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/leanm3lemmapcbuild` (this packet worktree).
- No conflicting `lean`/`lake` process observed before build (`ps` scan for lean/lake/mathlib: no matches).
- Lean toolchain: `lean --version` -> `Lean (version 4.34.0, x86_64-unknown-linux-gnu, commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b, Release)`.
- Module is Init-only (`import Init`); no Mathlib build required.

## Commands and exact evidence

### 1) Focused module compile

Command (from worktree root, on branch based on the target commit):

```sh
cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/leanm3lemmapcbuild
timeout 120 lean AssemblyP1/leanm3lemma-pc-506.lean 2>&1; echo "EXIT:$?"
```

Exact output:

```text
EXIT:0
```

(no compiler output; clean exit)

### 2) Olean emit for axiom check

Command:

```sh
mkdir -p /tmp/opencode/leanm3pcbuild/AssemblyP1
timeout 120 lean -R . -o /tmp/opencode/leanm3pcbuild/AssemblyP1/leanm3lemma-pc-506.olean AssemblyP1/leanm3lemma-pc-506.lean 2>&1; echo "EXIT:$?"
```

Exact output:

```text
EXIT:0
```

### 3) `#print axioms` for main declarations

Scratch file (`/tmp/opencode/leanm3pcbuild/check_axioms.lean`):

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
LEAN_PATH=/tmp/opencode/leanm3pcbuild timeout 120 lean /tmp/opencode/leanm3pcbuild/check_axioms.lean 2>&1; echo "EXIT:$?"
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

**PASS.**

- The target module `AssemblyP1/leanm3lemma-pc-506.lean` compiles cleanly with
  the pinned Lean 4.34.0 toolchain (exit 0, no output).
- `#print axioms` for the nine main declarations listed above shows only
  subsets of `[propext, Classical.choice, Quot.sound]`; no `sorryAx` and no
  nonstandard axiom.

This confirms the mechanical Lean/axiom obligation that cf08abea could not
execute due to the host futex hang. It does not claim Lemma PC correctness
beyond the kernel-checked module, and it does not claim any #506 milestone
completion.

## What this does not claim

No algorithm, no noisy-read model, no sample-complexity bound, no `O(nL)`
runtime claim, no #506 milestone 2/3 completion, and no general lower bound.

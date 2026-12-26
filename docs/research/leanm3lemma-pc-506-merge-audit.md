# Merge audit: Lemma PC Lean module (`leanm3lemma-pc-506`, #506 M3)

**Packet:** independent audit of Lemma PC merge-prep branch (audit-first,
#506 milestone 2).  
**Date:** 2026-12-26  
**Audit branch:** `research/506-s51-lemmapcmergeprepaudit-20261226` (based on
`origin/optimal-noisy` `96b0e97d881f066c099f10fbea7a85c7a92f295c`).  
**Target branch audited:** `origin/research/506-s51-lemmapcmergeprep-20261226`
at `042272ddb64186e48731be11bc41d6e1d8b44202`.

**Sources read:** `AGENTS.md`; `docs/research/joint-input-linear-goal-506.md`;
target-branch files (`docs/research/leanm3lemma-pc-506-merge-prep.md`,
`docs/research/leanm3lemma-pc-506-review.md`,
`AssemblyP1/leanm3lemma-pc-506.lean`, `AssemblyP1.lean` diff); original module
commit `7d8bd2f21cfcc277818cf796e49151dd0e79cdfa`; static audit
`cf08abea74eabe1e34a1185b09bbf7809a06102e`
(`docs/research/leanm3lemma-pc-506-audit.md`); build confirmation
`5b82c02ebe5a1344d3bea8c161ac826eea522c7c`
(`docs/research/leanm3lemma-pc-506-build-audit.md`). `HANDOVER.md` was
requested but is absent from this worktree and absent from the target branch
(`git show origin/research/506-s51-lemmapcmergeprep-20261226:HANDOVER.md`
returns "path ... does not exist"); packet instructions and the cited commits
were used instead.

**Scope lock (unchanged, #506 milestone 2):** exactly `epsilon = 1/20`
symmetric substitution, primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid
uniform-start oriented reads of common length `L`, estimator gets neither `h`
nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`. No other noise
rates, no general lower bound, no milestone completion claimed. This audit
records no algorithmic claim and no milestone completion.

## Target-branch contents (evidence)

`git log --oneline -3 origin/research/506-s51-lemmapcmergeprep-20261226`:

```text
042272dd Add Lemma PC merge-prep confirmation note (#506)
a381df5c Formalize Lemma PC periodic window counts in Lean (#506)
96b0e97d Integrate listmapv2 repair2 fix audit PASS (756a0313) (merge 576)
```

`git diff --name-only origin/optimal-noisy..origin/research/506-s51-lemmapcmergeprep-20261226`:

```text
AssemblyP1.lean
AssemblyP1/leanm3lemma-pc-506.lean
docs/research/leanm3lemma-pc-506-merge-prep.md
docs/research/leanm3lemma-pc-506-review.md
```

Cherry-pick identity (module/review/import unchanged from original `7d8bd2f2`):

```sh
git diff --quiet 7d8bd2f2:AssemblyP1/leanm3lemma-pc-506.lean origin/research/506-s51-lemmapcmergeprep-20261226:AssemblyP1/leanm3lemma-pc-506.lean && echo MODULE_IDENTICAL
git diff --quiet 7d8bd2f2:AssemblyP1.lean origin/research/506-s51-lemmapcmergeprep-20261226:AssemblyP1.lean && echo IMPORT_IDENTICAL
git diff --quiet 7d8bd2f2:docs/research/leanm3lemma-pc-506-review.md origin/research/506-s51-lemmapcmergeprep-20261226:docs/research/leanm3lemma-pc-506-review.md && echo REVIEW_IDENTICAL
```

Exact output:

```text
MODULE_IDENTICAL
IMPORT_IDENTICAL
REVIEW_IDENTICAL
```

The only `AssemblyP1.lean` change is one escaped import line:
`import AssemblyP1.«leanm3lemma-pc-506»` (confirmed by
`git diff --unified=5 origin/optimal-noisy..origin/research/506-s51-lemmapcmergeprep-20261226 -- AssemblyP1.lean`).

## Merge-clean check (vs `origin/optimal-noisy`)

Command:

```sh
git merge-tree --write-tree origin/optimal-noisy origin/research/506-s51-lemmapcmergeprep-20261226; echo "EXIT:$?"
```

Exact output:

```text
f51e72d956429831333257cf84282fe993855d2e
EXIT:0
```

Result: **merge-clean** (no conflict; merge tree computed).

## Static hygiene scan

Command (Python, over the target-branch module extracted from git):

```sh
python3 - <<'PY'
path = '/tmp/opencode/leanm3pcmergeaudit/AssemblyP1/leanm3lemma-pc-506.lean'
text = open(path).read()
import re
for pat in [r'\bsorry\b', r'\badmit\b', r'\baxiom\b', r'\bunsafe\b', r'\bopaque\b']:
    matches = [(i+1,l.strip()) for i,l in enumerate(text.splitlines()) if re.search(pat,l)]
    print(pat, ':', matches if matches else 'NONE')
imports = [l for l in text.splitlines() if l.startswith('import ')]
print('IMPORTS:', imports)
PY
```

Exact output:

```text
\bsorry\b : NONE
\badmit\b : NONE
\baxiom\b : NONE
\bunsafe\b : NONE
\bopaque\b : NONE
IMPORTS: ['import Init']
```

## Lean build / axiom confirmation (this audit)

Environment: `leanprover/lean4:v4.34.0` (x86_64-unknown-linux-gnu, commit
`293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`, Release). No conflicting
lean/lake/mathlib process observed before build (`ps` scan empty). Module is
Init-only; no Mathlib build.

The module was extracted from the target branch into
`/tmp/opencode/leanm3pcmergeaudit/AssemblyP1/leanm3lemma-pc-506.lean`
(1842 lines) and compiled with the pinned toolchain.

### 1) Focused module compile

Command:

```sh
cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/lemmapcmergeprepaudit
timeout 120 lean /tmp/opencode/leanm3pcmergeaudit/AssemblyP1/leanm3lemma-pc-506.lean 2>&1; echo "EXIT:$?"
```

Exact output:

```text
EXIT:0
```

### 2) Olean emit

Command:

```sh
cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/lemmapcmergeprepaudit
timeout 120 lean -R /tmp/opencode/leanm3pcmergeaudit -o /tmp/opencode/leanm3pcmergeaudit/AssemblyP1/leanm3lemma-pc-506.olean /tmp/opencode/leanm3pcmergeaudit/AssemblyP1/leanm3lemma-pc-506.lean 2>&1; echo "EXIT:$?"
```

Exact output:

```text
EXIT:0
```

### 3) `#print axioms` for main declarations

Scratch file (`/tmp/opencode/leanm3pcmergeaudit/check_axioms.lean`):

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
cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/lemmapcmergeprepaudit
LEAN_PATH=/tmp/opencode/leanm3pcmergeaudit timeout 120 lean /tmp/opencode/leanm3pcmergeaudit/check_axioms.lean 2>&1; echo "EXIT:$?"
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

Result: only standard axioms `[propext, Classical.choice, Quot.sound]` subsets;
**no `sorryAx`, no nonstandard axiom**.

## False-completion / scope check

The target-branch notes state "No algorithm, no noisy-read model, no
sample-complexity bound, no `O(nL)` runtime claim, no #506 milestone 2/3
completion, and no general lower bound" (merge-prep) and the review states the
module "does not ... formalize ... any #506 milestone-2/3 algorithmic
conclusion". The module header is a combinatorial formalization statement with
no completion claim. The `AssemblyP1.lean` change is only an import
registration. No false completion claim found.

## Verdict

**PASS.**

- Merge-clean vs `origin/optimal-noisy` (`git merge-tree` exit 0, tree
  `f51e72d9...`).
- Module/review/import on target branch are identical to audited original
  commit `7d8bd2f2`.
- Static scan: no `sorry`/`admit`/`axiom`/`unsafe`/`opaque`; `import Init`
  only.
- Focused Lean compile: exit 0.
- `#print axioms` for the nine main declarations: only standard
  `[propext, Classical.choice, Quot.sound]` subsets; no `sorryAx`; no
  nonstandard axiom.
- No false #506 milestone completion claim.

No repairs needed.

## What this does not claim

No algorithm, no noisy-read model, no sample-complexity bound, no `O(nL)`
runtime claim, no #506 milestone 2/3 completion, and no general lower bound.
This is merge-audit/confirmation only; mathematical correctness beyond the
kernel-checked module rests on the cited source/review/audit notes.

## Ledger

- **Question:** Is `origin/research/506-s51-lemmapcmergeprep-20261226` at
  `042272dd` (Lemma PC module merge-prep, #506 M3) merge-clean and
  mechanically sound (compile + standard axioms only, no sorry/admit/new axiom,
  no false completion claim)?
- **Result:** PASS. Merge-clean against `origin/optimal-noisy`; module
  identical to `7d8bd2f2`; static hygiene clean; focused compile exit 0;
  `#print axioms` for nine main declarations show only standard axiom subsets
  with no `sorryAx`.
- **Epistemic class:** kernel-checked Lean build/axiom evidence for the
  audited module + static source scan + git merge-tree evidence.
- **Assumptions:** #506 milestone-2 scope lock as stated above; audit is
  mechanical/merge-prep only and relies on the cited source/review/audit notes
  for mathematical meaning.
- **Evidence:** commands and exact outputs recorded in this note; target branch
  `origin/research/506-s51-lemmapcmergeprep-20261226` (`042272dd`); original
  module `7d8bd2f2`; prior audit `cf08abea`; prior build confirmation
  `5b82c02e`.
- **Failed approaches:** none in this audit session (Lean executed normally).
- **Recommended next packet:** merge/integrate this merge-prep branch through
  the normal reviewed main-branch workflow after independent review; then
  continue the next named #506 M3 obligation (Lemma UNIT Euler-circuit half)
  per the controlling plan. Do not claim milestone completion.
- **Branch and commit:** `research/506-s51-lemmapcmergeprepaudit-20261226`,
  commit recorded in git history (this session).

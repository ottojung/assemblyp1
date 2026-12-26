# Audit: merge-prep Lemma UNIT Euler-circuit half branch (#506, M3)

## Question

Independently audit the merge-prep branch
`origin/research/506-s51-leanm3uniteulerfixmerge-20261226` at
`3121754876d2e60c030a84b84313e23d2fcec159` (HANDOVER M3, audit-first), which
carries the repaired Euler-circuit/divided-spelling half module onto current
`origin/optimal-noisy`. Do not fix target files in place.

## Result

**PASS.** The target merge-prep branch is merge-clean against
`origin/optimal-noisy` (direct descendant; no conflict markers), the Lean
module compiles on the target commit, the main declaration
`lemma_UNIT_euler_circuit_half` has only standard axioms
`[propext, Classical.choice, Quot.sound]`, the module contains no `sorry` /
`admit` / `axiom` keyword, and the review/merge-prep notes make no false
milestone-2/3 completion claim. No code or note repair is required.

## Scope lock

Exactly #506 / `docs/research/joint-input-linear-goal-506.md`:
`epsilon = 1/20` only; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching permitted; estimator
receives neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B>=L` and `0<delta<=1/8`; worst-case word-RAM `O(nL)` for `n>=1`. No other
noise rates. This audit records no milestone-2/3 completion claim.

## Target inspected

- Branch: `origin/research/506-s51-leanm3uniteulerfixmerge-20261226`
- Head commit: `3121754876d2e60c030a84b84313e23d2fcec159` ("docs: add merge-prep note for Lemma UNIT Euler half fix (#506)")
- Fix commit on branch: `96ba0eb3d246119f7e87f2cef956cb629d518a8b` (cherry-pick of `3d058c56693a62f8afda702a84c1192a934ba21f`)
- Prior audit: `f7e12039fdcfd5d11858d2e0e3d970fc2e7a0fb7` (`docs/research/leanm3unit-euler-506-fix-audit.md`, PASS with repairs: rebase needed)
- Base: `origin/optimal-noisy` at `96b0e97d94c705478e3e9a3ee46ac51c5863475b`
- Files vs optimal-noisy: `AssemblyP1/LeanM3UnitEuler506.lean`,
  `docs/research/leanm3unit-euler-506-review.md`,
  `docs/research/leanm3unit-euler-506-merge-prep.md`
- Read: `docs/research/joint-input-linear-goal-506.md`, target branch files
  above, fix `3d058c56`/`96ba0eb3`, audit `f7e12039`. No `HANDOVER.md` file
  exists in this worktree.

## Evidence (exact commands / results)

### 1. Merge-clean vs origin/optimal-noisy

```sh
git merge-base origin/optimal-noisy 31217548
# 96b0e97d94c705478e3e9a3ee46ac51c5863475b

git merge-base --is-ancestor origin/optimal-noisy 31217548 && echo ANCESTOR_OK
# ANCESTOR_OK

git log --oneline origin/optimal-noisy..31217548
# 31217548 docs: add merge-prep note for Lemma UNIT Euler half fix (#506)
# 96ba0eb3 fix: repair Lemma UNIT Euler-circuit half module (#506)

git diff --name-only origin/optimal-noisy...31217548
# AssemblyP1/LeanM3UnitEuler506.lean
# docs/research/leanm3unit-euler-506-merge-prep.md
# docs/research/leanm3unit-euler-506-review.md

git merge-tree $(git merge-base origin/optimal-noisy 31217548) origin/optimal-noisy 31217548 \
  | python3 -c "import sys; s=sys.stdin.read(); print('conflict_markers=', sum(1 for l in s.splitlines() if l.startswith(('<<<<<<<','=======','>>>>>>>'))))"
# conflict_markers= 0
```

Assessment: target is a direct descendant of current `origin/optimal-noisy`
(merge-base is optimal-noisy tip). No merge/rebase needed; no conflict
markers. Prior audit's only repair (rebase onto 96b0e97d) is satisfied.

### 2. No sorry/admit/new axiom keyword in module (target commit)

```sh
python3 - <<'PY'
import subprocess, re
text = subprocess.check_output(['git','show','31217548:AssemblyP1/LeanM3UnitEuler506.lean'], text=True)
for bad in ['sorry','admit']:
    hits = [(i+1,l.strip()) for i,l in enumerate(text.splitlines()) if re.search(r'\b'+bad+r'\b', l)]
    print(bad, hits)
hits = [(i+1,l.strip()) for i,l in enumerate(text.splitlines()) if re.search(r'\baxiom\b', l) and not l.strip().startswith('--') and not l.strip().startswith('/-') and not l.strip().startswith('*')]
print('axiom', hits)
PY
# sorry []
# admit []
# axiom []
```

### 3. Build (target commit 31217548)

Environment: `lake`/`lean` 4.34.0; Mathlib cache/packages reused from existing
workspace cache (`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/leanm3uniteulerfix/.lake`)
symlinked into a detached temp worktree. No Mathlib built from source. One
Lean project build.

Commands:

```sh
TMP=/tmp/opencode/leanm3uniteuler-merge-audit-31217548
git worktree add --detach "$TMP" 31217548
# Preparing worktree (detached HEAD 31217548)
# HEAD is now at 31217548 docs: add merge-prep note for Lemma UNIT Euler half fix (#506)

mkdir -p "$TMP/.lake"
ln -s /mnt/slow-drive/workspace/assemblyp1-session51-20261223/leanm3uniteulerfix/.lake/packages "$TMP/.lake/packages"
ln -s /mnt/slow-drive/workspace/assemblyp1-session51-20261223/leanm3uniteulerfix/.lake/build "$TMP/.lake/build"
ln -s /mnt/slow-drive/workspace/assemblyp1-session51-20261223/leanm3uniteulerfix/.lake/config "$TMP/.lake/config"

cd "$TMP"
lake exe cache get
# No files to download
# Already decompressed 8908 file(s)

lake build AssemblyP1.LeanM3UnitEuler506
# EXIT:0
# Build completed successfully (8926 jobs).
```

### 4. Axiom print (main declaration)

Command:

```sh
cd /tmp/opencode/leanm3uniteuler-merge-audit-31217548
cat > /tmp/opencode/check_axioms_leanm3mergeaudit.lean << 'LEAN'
import AssemblyP1.LeanM3UnitEuler506
#print axioms AssemblyP1.LeanM3UnitEuler506.lemma_UNIT_euler_circuit_half
LEAN
lake env lean /tmp/opencode/check_axioms_leanm3mergeaudit.lean
# 'AssemblyP1.LeanM3UnitEuler506.lemma_UNIT_euler_circuit_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 5. Target commit metadata

```sh
git show --no-patch --format="AUTHOR:%an <%ae>%nCOMMITTER:%cn <%ce>%nSIGNER:%GS%nKEY:%GK%nTRAILERS:%(trailers:key=Co-authored-by)" 31217548
# AUTHOR:Otto Jung <otto.jung@vauplace.com>
# COMMITTER:Otto Jung <otto.jung@vauplace.com>
# SIGNER:Otto Jung <otto.jung@vauplace.com>
# KEY:1BEDDF96D7B1BA2B
# TRAILERS:Co-authored-by: OpenCode Iceman Free <opencode-iceman-free@antonina.local>
```

## Mathematical / statement audit

- The module delegates `lemma_UNIT_euler_circuit_half` to existing
  `PopulationReduction.spell_exists_divided` with matching signature and the
  real `specCount`/divisibility hypotheses. No fictional `deBruijnMultigraph`
  symbol; no BESTCyclic claim.
- The statement is the narrow quotient-word existence/Eulerian-spelling
  direction only (`∃ m hW W, specCount W = specCount S / g ∧ m * g = h`).
  It does not claim primitivity obstruction, singleton-fibre closure, full
  Lemma UNIT, or milestone 2/3 completion.
- Review and merge-prep notes are scope-honest and mark the result as
  merge-prep/support only.

## Scope / claim audit

- No false milestone-2/milestone-3 completion claim in module, review note, or
  merge-prep note.
- Merge-prep note's build/axiom claims are reproduced on the target commit.
- The "rebase needed" repair from audit f7e12039 is satisfied: target is
  already based on `origin/optimal-noisy` 96b0e97d.
- No root `AssemblyP1.lean` wiring claim; no root `LEDGER.md` added.

## Verdict

**PASS.**

- Build: PASS (`lake build AssemblyP1.LeanM3UnitEuler506` exit 0, "Build completed successfully (8926 jobs)", target commit 31217548).
- Axioms: PASS (`#print axioms` for `lemma_UNIT_euler_circuit_half` => `[propext, Classical.choice, Quot.sound]` only).
- No sorry/admit/new axiom keyword: PASS.
- Merge-clean vs origin/optimal-noisy: PASS (direct descendant of 96b0e97d, no conflict markers).
- Scope/claims: PASS (merge-prep/support only; no milestone completion claim).

## Ledger

- Question: Audit merge-prep Lean UNIT Euler half branch `origin/research/506-s51-leanm3uniteulerfixmerge-20261226` @ 31217548 for #506 M3.
- Result: PASS. Target commit compiles; main theorem axioms are only `[propext, Classical.choice, Quot.sound]`; no `sorry`/`admit`/`axiom` keywords; branch is merge-clean (direct descendant of `origin/optimal-noisy` 96b0e97d); notes make no false completion claims.
- Epistemic class: Lean-checked audit (target-commit build + `#print axioms` + source inspection + git ancestry/merge-tree/commit-metadata evidence).
- Assumptions: Audit limited to target branch/commit and local repo state; Mathlib cache reused from existing workspace (`leanm3uniteulerfix/.lake`) symlinked into detached temp worktree at 31217548; no Mathlib built from source; one Lean project build.
- Evidence: exact commands/results recorded above (`merge-base`/ancestor/log/diff/merge-tree`, Python keyword scan, `lake exe cache get`, `lake build AssemblyP1.LeanM3UnitEuler506`, `#print axioms`, commit metadata).
- Failed approaches: none; build and axiom check succeeded on target commit.
- Recommended next packet: integrate this merge-prep branch (clean on top of optimal-noisy), then continue M3 by assembling full Lemma UNIT in Lean (combine quotient-word Eulerian-spelling half with `SpectrumPower`/primitivity and `C_506(L)` singleton-fibre bookkeeping).
- Branch/commit (target): `origin/research/506-s51-leanm3uniteulerfixmerge-20261226` @ `3121754876d2e60c030a84b84313e23d2fcec159`
- Branch/commit (this audit): `research/506-s51-leanm3uniteulerfixmergeaudit-20261226` @ (see git log for this commit)

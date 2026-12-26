# Audit: repaired Lemma UNIT Euler-circuit half module/review (#506, milestone 3 support)

## Question

Independently audit the repaired Lean Lemma UNIT Euler-circuit half module
(`AssemblyP1/LeanM3UnitEuler506.lean`) and its review
(`docs/research/leanm3unit-euler-506-review.md`) on
`origin/research/506-s51-leanm3uniteulerfix-20261226` at
`3d058c56693a62f8afda702a84c1192a934ba21f` (HANDOVER priority 7 / M3,
audit-first), after FAIL audit
`docs/research/leanm3unit-euler-506-audit.md` (89ba596f). Do not fix the
target files in place.

## Result

**PASS with repairs (merge-prep only).** The target module compiles on the
target commit with no `sorry`/`admit`/`axiom` and only the standard Lean
axioms `[propext, Classical.choice, Quot.sound]`. The missing-symbol blocker
from the FAIL audit is fixed: the module delegates to the existing
`PopulationReduction.spell_exists_divided` API (present in
`AssemblyP1/PopulationReduction.lean` on target and on
`origin/optimal-noisy`). The proof/statement is an honest quotient-word
existence wrapper in the Eulerian-spelling/divided-circulation context; it
does not use or claim BESTCyclic counting, and it does not claim full Lemma
UNIT / milestone 2/3 completion. The only repair needed before integration is
to rebase the target branch onto current `origin/optimal-noisy`
(`96b0e97d94c705478e3e9a3ee46ac51c5863475b`); the git merge is mechanically
clean.

## Scope lock

Exactly the #506 milestone-2 scope lock
(`docs/research/joint-input-linear-goal-506.md`): `epsilon = 1/20` only;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching permitted; estimator receives neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`;
worst-case word-RAM `O(nL)` for `n>=1`. This audit records no milestone-2/3
completion claim.

## Target inspected

- Branch: `origin/research/506-s51-leanm3uniteulerfix-20261226`
- Head commit: `3d058c56693a62f8afda702a84c1192a934ba21f` ("fix: repair Lemma UNIT Euler-circuit half module (#506)")
- Files added by commit: `AssemblyP1/LeanM3UnitEuler506.lean`,
  `docs/research/leanm3unit-euler-506-review.md`
- Base used for this audit branch: `origin/optimal-noisy` at
  `96b0e97d94c705478e3e9a3ee46ac51c5863475b`

## Evidence (exact commands / results)

### 1. Missing-symbol issue fixed

The FAIL audit (89ba596f) reported missing
`PopulationReduction.deBruijnMultigraph` / `spell_exists_divided`. On current
`origin/optimal-noisy`, Python inspection confirms `spell_exists_divided`
exists:

```sh
python3 - <<'PY'
path='AssemblyP1/PopulationReduction.lean'
text=open(path).read()
for i,line in enumerate(text.splitlines(),1):
    if 'spell_exists_divided' in line:
        print(i, line[:120])
PY
```

Result:

```text
33 * Eulerian spelling (`spell_exists_divided`): the divided quotient
1391 theorem spell_exists_divided {G : ℕ} (hG : 0 < G) (S : Fin G → α)
1790 `spell_exists_divided` supplies the Eulerian spelling `W` of the
1818       spell_exists_divided hG S hL g hlt hg'
```

The target module contains no `deBruijnMultigraph` and no `sorry`/`admit`/`axiom`
keywords:

```sh
python3 - <<'PY'
import subprocess, re
text = subprocess.check_output(['git','show','3d058c56:AssemblyP1/LeanM3UnitEuler506.lean'], text=True)
for bad in ['sorry','admit','axiom','deBruijnMultigraph']:
    hits = [(i+1,l.strip()) for i,l in enumerate(text.splitlines()) if re.search(r'\b'+bad+r'\b', l)]
    print(bad, hits)
PY
```

Result:

```text
sorry []
admit []
axiom []
deBruijnMultigraph []
```

### 2. Build (target commit)

Environment: `lake`/`lean` 4.34.0; Mathlib cache/packages reused from existing
workspace cache (`.lake/packages` and `.lake/build` symlinked from
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/leanm3uniteulerfix/.lake`).
No Mathlib built from source. One Lean project build.

Commands:

```sh
git worktree add --detach /tmp/opencode/leanm3uniteuler-target-3d058c56 3d058c56
# symlink .lake/packages, .lake/build, .lake/config from existing workspace cache
cd /tmp/opencode/leanm3uniteuler-target-3d058c56
lake exe cache get
# output: No files to download; Already decompressed 8908 file(s)

lake build AssemblyP1.LeanM3UnitEuler506 > /tmp/opencode/build-leanm3uniteulerfix.txt 2>&1
echo "EXIT:$?"
tail -5 /tmp/opencode/build-leanm3uniteulerfix.txt
```

Result:

```text
EXIT:0
Build completed successfully (8926 jobs).
```

### 3. Axiom check

Command:

```sh
cd /tmp/opencode/leanm3uniteuler-target-3d058c56
cat > /tmp/opencode/check_axioms_leanm3.lean << 'LEAN'
import AssemblyP1.LeanM3UnitEuler506
#print axioms AssemblyP1.LeanM3UnitEuler506.lemma_UNIT_euler_circuit_half
LEAN
lake env lean /tmp/opencode/check_axioms_leanm3.lean
```

Result:

```text
'AssemblyP1.LeanM3UnitEuler506.lemma_UNIT_euler_circuit_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This confirms the wrapper and its dependencies (including
`PopulationReduction.spell_exists_divided`) use only the standard three axioms.

### 4. Merge-cleanliness vs current origin/optimal-noisy

Commands:

```sh
git rev-parse origin/optimal-noisy
# 96b0e97d94c705478e3e9a3ee46ac51c5863475b

git merge-base origin/optimal-noisy 3d058c56
# 472819d824b443a33eefdb89850d4309bb72e60c

git log --oneline --max-count=5 3d058c56..origin/optimal-noisy
# 96b0e97d Integrate listmapv2 repair2 fix audit PASS (756a0313) (merge 576)
# e20ebf90 Integrate listmapv2 repair2 fix (c2e4c581) (merge 576)
# 149a4016 Integrate leanverify repair audit PASS (e7188428) (merge 575)
# 1af7e67d Integrate leanverify repair (011eb91c) (merge 575)
# 756a0313 audit: listmapv2 repair2 repaired-note review (#506)

git log --oneline --max-count=5 origin/optimal-noisy..3d058c56
# 3d058c56 fix: repair Lemma UNIT Euler-circuit half module (#506)

git diff --name-only origin/optimal-noisy...3d058c56
# AssemblyP1/LeanM3UnitEuler506.lean
# docs/research/leanm3unit-euler-506-review.md

git merge-tree $(git merge-base origin/optimal-noisy 3d058c56) origin/optimal-noisy 3d058c56 \
  | python3 -c "import sys; s=sys.stdin.read(); print('conflict_markers=', sum(1 for l in s.splitlines() if l.startswith(('<<<<<<<','=======','>>>>>>>'))))"
# conflict_markers= 0
```

Assessment: git merge is mechanically clean (no conflict markers, only two new
files). The target branch is behind current `origin/optimal-noisy` by 5 commits
(merge-base 472819d8); a rebase onto `96b0e97d` is needed before integration.
No root `LEDGER.md` and no old broken `leanm3unit-euler-506.lean` file are
present.

### 5. Commit/signature/trailer check

Command:

```sh
git show --no-patch --format="AUTHOR:%an <%ae>%nCOMMITTER:%cn <%ce>%nSIGNER:%GS%nKEY:%GK%nTRAILERS:%(trailers:key=Co-authored-by)" 3d058c56
```

Result:

```text
AUTHOR:Otto Jung <otto.jung@vauplace.com>
COMMITTER:Otto Jung <otto.jung@vauplace.com>
SIGNER:Otto Jung
KEY:1BEDDF96D7B1BA2B
TRAILERS:Co-authored-by: OpenCode Iceman Free <opencode-iceman-free@antonina.local>
```

## Mathematical / statement audit

1. **Missing-symbol blocker fixed.** The previous fictional
   `PopulationReduction.deBruijnMultigraph` / mismatched call is gone. The
   theorem delegates to `spell_exists_divided` with matching signature:
   `spell_exists_divided (G := h) hG S hL g hg hdiv` matches
   `theorem spell_exists_divided {G : ℕ} (hG : 0 < G) (S : Fin G → α)
   (hL : 1 < L) (g : ℕ) (hg1 : 1 < g) (hdiv : ∀ w : Fin L → α, g ∣ specCount hG S w)`.
2. **Euler-circuit / divided-spelling context.** The theorem is a wrapper
   around `spell_exists_divided`, whose doc and proof (PopulationReduction.lean
   lines 1384-1445+) implement divided-circulation spelling: division preserves
   balance, support/connectivity transfer, Eulerian closed trail, then
   `spell_window`/`count_bridge` produce the quotient word. This is the
   Eulerian-spelling/divided-circulation half (quotient-word existence). It is
   not a BESTCyclic cycle-counting theorem and does not import BESTCyclic;
   this is appropriate because the old FAIL audit's BESTCyclic mismatch was a
   false dependency in the broken module.
3. **Statement is honest but narrow.** The theorem states only quotient-word
   existence: `∃ (m : ℕ) (hW : 0 < m) (W : Fin m → α), specCount (L := L) hW W
   = (fun w => specCount (L := L) hG S w / g) ∧ m * g = h`. It does not claim a
   de Bruijn Euler-circuit object, primitivity obstruction, singleton-fibre
   closure, or full Lemma UNIT. The docstring explicitly states these limits.
4. **Naming.** "Euler-circuit half" is an informal label for this
   Eulerian-spelling direction; the actual Lean object proved is the
   quotient-word existence conclusion of `spell_exists_divided`. This is
   acceptable given the explicit docstring, but future assembly should use the
   precise theorem names when composing Lemma UNIT.
5. **No scope overclaim.** No milestone 2/3 completion claim. No root-build
   wiring claim. No false axiom claim.

## Scope / claim audit

- No false milestone-2/milestone-3 completion claim.
- Review note's build/axiom claims are reproduced exactly in this environment.
- Review note's "not wired into AssemblyP1.lean" is correct.
- Review note's audit-discrepancy note (`grep` FPE; Python confirms symbol)
  is plausible and consistent with this audit (`grep`/`rg` not used as proof;
  Python inspection used).
- The module is not wired into `AssemblyP1.lean` (consistent with review).

## Repairs needed before integration

1. Rebase `origin/research/506-s51-leanm3uniteulerfix-20261226` onto current
   `origin/optimal-noisy` (`96b0e97d`) before integration. The merge is
   mechanically clean (no conflict markers), but the branch is 5 commits behind.

No code or statement repair is required by this audit.

## Verdict

**PASS with repairs (merge-prep only).**

- Build/axioms: PASS (target commit builds; `#print axioms` gives only
  `[propext, Classical.choice, Quot.sound]`).
- Missing-symbol blocker: PASS (fixed; uses existing `spell_exists_divided`).
- Euler-circuit/divided-spelling context: PASS (delegates to Eulerian-spelling
  quotient-word theorem in PopulationReduction; no false BESTCyclic claim).
- Merge-cleanliness: PASS with repair (mechanically clean, no conflicts; rebase
  onto current `origin/optimal-noisy` 96b0e97d required before integration).
- Scope/claims: PASS (no milestone completion claim; no false build/axiom/wiring
  claims).

## Ledger

- Question: Audit the repaired Lean Lemma UNIT Euler-circuit half module/review
  on `origin/research/506-s51-leanm3uniteulerfix-20261226` (3d058c56) for #506 M3.
- Result: PASS with repairs (merge-prep only). Module compiles on target commit,
  axioms are only `[propext, Classical.choice, Quot.sound]`, missing-symbol issue
  is fixed by delegation to existing `PopulationReduction.spell_exists_divided`,
  and claims are scope-honest. Only rebase onto current `origin/optimal-noisy`
  (96b0e97d) is needed before integration.
- Epistemic class: Lean-checked audit (target-commit build + `#print axioms` +
  source inspection + git merge-tree/commit-metadata evidence).
- Assumptions: audit limited to target branch/commit and local repo state;
  Mathlib cache reused from existing workspace (`leanm3uniteulerfix/.lake`)
  symlinked into a detached temp worktree at 3d058c56; no Mathlib built from
  source; one Lean project build.
- Evidence: `lake exe cache get` (no files to download, 8908 decompressed);
  `lake build AssemblyP1.LeanM3UnitEuler506` (exit 0, "Build completed successfully (8926 jobs)");
  `#print axioms` output (`[propext, Classical.choice, Quot.sound]`);
  Python symbol/sorry/admit/axiom inspection; git merge-base/merge-tree/log/diff
  commands recorded above.
- Failed approaches: none; build and axiom check succeeded on target commit.
- Recommended next packet: rebase `research/506-s51-leanm3uniteulerfix-20261226`
  onto `origin/optimal-noisy` (96b0e97d), then integrate this quotient-word
  Eulerian-spelling half as a support lemma and continue Lemma UNIT assembly
  (combine with `SpectrumPower`/primitivity and `C_506(L)` singleton-fibre
  bookkeeping) before claiming Lemma UNIT.
- Branch/commit (target): `origin/research/506-s51-leanm3uniteulerfix-20261226` @
  `3d058c56693a62f8afda702a84c1192a934ba21f`
- Branch/commit (this audit): `research/506-s51-leanm3uniteulerfixaudit-20261226` @
  (see git log for this commit)

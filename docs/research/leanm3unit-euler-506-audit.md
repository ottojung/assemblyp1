# Audit: Lemma UNIT Euler-circuit half module/review (#506, milestone 3 support)

## Question

Independently audit the Lean Lemma UNIT Euler-circuit half module
(`AssemblyP1/leanm3unit-euler-506.lean`) and its review
(`docs/research/leanm3unit-euler-506-review.md`) on
`origin/research/506-s51-leanm3uniteuler-20261225` at
`35cce9cfc47053af7acdc4126c06f10ab42ff246` (HANDOVER priority 7 / M3 /
open part 1, audit-first). Do not fix the target files in place.

## Result

**FAIL.** The target module is not compilable as committed: it references
`PopulationReduction.deBruijnMultigraph` and
`PopulationReduction.spell_exists_divided`, but neither symbol exists in
`AssemblyP1/` on the target branch or on `origin/optimal-noisy`. No build or
`#print axioms` evidence could be produced. The accompanying root `LEDGER.md`
and review make false/unsupported claims (root-build wiring, axiom check,
PASS verdict despite no build). The git merge into `origin/optimal-noisy` is
mechanically clean but the branch is behind current `optimal-noisy` and the
content is not merge-ready.

## Scope lock

Exactly the #506 milestone-2 scope lock
(`docs/research/joint-input-linear-goal-506.md`): `epsilon = 1/20` only;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching permitted; estimator receives neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`;
worst-case word-RAM `O(nL)` for `n>=1`. This audit records no milestone-2/3
completion claim.

## Target inspected

- Branch: `origin/research/506-s51-leanm3uniteuler-20261225`
- Head commit: `35cce9cfc47053af7acdc4126c06f10ab42ff246` ("feat: add Lemma UNIT Euler-circuit half module and review (#506)")
- Parent commit on branch: `20f051577d0d...` ("Add leanm3unit-euler-506: Euler-circuit half of Lemma UNIT (#506)")
- Files added by branch vs merge-base: `AssemblyP1/leanm3unit-euler-506.lean`,
  `LEDGER.md`, `docs/research/leanm3unit-euler-506-review.md`
- Base used for this audit branch: `origin/optimal-noisy` at
  `ffc35f017a771de1c8558421daba2ed02162b1eb`

## Evidence (exact commands / results)

### 1. Missing symbols (static compile blocker)

Command:

```sh
cd /tmp/opencode/leanm3uniteuler-target   # detached worktree at 35cce9cf
grep -rn "spell_exists_divided\|deBruijnMultigraph" AssemblyP1
```

Result: no matches (exit 1 / no output). The module's only substantive uses are:

```lean
def deBruijnMultigraph (S : Fin h → α) :=
  PopulationReduction.deBruijnMultigraph S
...
  exact PopulationReduction.spell_exists_divided
    (hG := h) (S := S) hL g _ hdiv
```

Neither `PopulationReduction.deBruijnMultigraph` nor
`PopulationReduction.spell_exists_divided` exists on the target branch or on
`origin/optimal-noisy` (same `grep` on the optimal-noisy worktree also returned
no matches). This is a direct compile blocker.

### 2. Build / axiom attempt

Commands:

```sh
git worktree add /tmp/opencode/leanm3uniteuler-target 35cce9cf
# result: detached HEAD 35cce9cf worktree created

cd /tmp/opencode/leanm3uniteuler-target
lake exe cache get
# timed out after 120000 ms (exit 143 SIGTERM), no output

lake exe cache get
# retried; timed out after 300000 ms (exit 143 SIGTERM), no output

ps -ef | grep -E "lake|lean"
# no output (no stray lake/lean processes)
```

No `.lake/` directory was present in the audit worktree or the target worktree
before the attempt. Because Mathlib cache was unavailable and `lake exe cache
get` did not complete within 300s, a full `lake build
AssemblyP1.leanm3unit-euler-506` was not runnable to completion without risking
an uncontrolled source build; per instructions, Mathlib was not built from
source. The missing-symbol finding in item 1 is sufficient to show the module
does not compile as committed.

`#print axioms` for the target declarations could not be executed (no build).
The module's source comment claims `#print axioms` reports only
`[propext, Classical.choice, Quot.sound]`; this is unsupported by executable
evidence in this audit.

### 3. Module wiring

Command:

```sh
cd /tmp/opencode/leanm3uniteuler-target
grep -n "leanm3unit-euler-506" AssemblyP1.lean
```

Result: no matches. The module is not wired into the root build, contradicting
`LEDGER.md` ("added to root build").

### 4. Merge-cleanliness

Commands:

```sh
git rev-parse origin/optimal-noisy
# ffc35f017a771de1c8558421daba2ed02162b1eb

git log --oneline --max-count=5 origin/optimal-noisy..origin/research/506-s51-leanm3uniteuler-20261225
# 35cce9cf feat: add Lemma UNIT Euler-circuit half module and review (#506)
# 20f05157 Add leanm3unit-euler-506: Euler-circuit half of Lemma UNIT (#506)...

git log --oneline --max-count=5 origin/research/506-s51-leanm3uniteuler-20261225..origin/optimal-noisy
# ffc35f01 Integrate sepgen R-SEPG-4 fix + audit PASS (b3f5522c, a84eeb08) (merge 573)
# 5806cc26 Integrate BAL HIGH-P audit PASS (c61e76e) (merge 572)
# f4a5d7aa Integrate BAL HIGH-P note (85289f62) (merge 572)
# 8b24ec1b audit: record target branch/commit in review note ledger
# 7495391a audit: record audit branch/commit in review note ledger

git diff --name-only origin/optimal-noisy...origin/research/506-s51-leanm3uniteuler-20261225
# AssemblyP1/leanm3unit-euler-506.lean
# LEDGER.md
# docs/research/leanm3unit-euler-506-review.md

git merge-base origin/optimal-noisy origin/research/506-s51-leanm3uniteuler-20261225
# 1fe7df289af01c2c2b0d46d46eebb945dc9a5028

git merge-tree $(git merge-base origin/optimal-noisy origin/research/506-s51-leanm3uniteuler-20261225) \
  origin/optimal-noisy origin/research/506-s51-leanm3uniteuler-20261225 \
  | grep -B2 -A20 "^<<<<<<<"
# no output (no conflict markers)
```

Assessment: git-merge is mechanically clean (no textual conflicts). The branch
is behind current `origin/optimal-noisy` by 5 commits visible in the first page
including merges 572/573 (bal-highp / sepgen-r4fix integration). It therefore
lacks those later merged files in its history; a rebase/merge onto
`origin/optimal-noisy` would be needed before integration. The added root
`LEDGER.md` is not present on `origin/optimal-noisy` and is an unusual root
artifact; its presence/intent should be confirmed before merge.

### 5. Commit/signature/trailer check

Commands:

```sh
git show --no-patch --format="AUTHOR:%an <%ae>%nCOMMITTER:%cn <%ce>%nSIGNER:%GS%nKEY:%GK%nTRAILERS:%(trailers:key=Co-authored-by)" 35cce9cf
git show --no-patch --format="AUTHOR:%an <%ae>%nCOMMITTER:%cn <%ce>%nSIGNER:%GS%nKEY:%GK%nTRAILERS:%(trailers:key=Co-authored-by)" 20f05157
```

Result (both commits): author/committer/signer `Otto Jung <otto.jung@vauplace.com>`,
key `1BEDDF96D7B1BA2B`, Co-authored-by trailer present
(`FIdb8oMRBtXgGbLYCQZVPE-victim@antonina.local` for 35cce9cf,
`urPcHej03IcuLVzEMdddaY-smilingly@antonina.local` for 20f05157).
Commit 20f05157 also contains a body line `Signed-off-by: automated <noreply>`
(not a Co-authored-by trailer; identity/provenance hygiene smell, but not the
same as missing required co-author trailer).

## Mathematical / statement audit

1. **Docstring vs theorem mismatch.** The docstring claims (1) divided
   multigraph balanced/strongly connected support, (2) Euler circuit `C'` of
   length `M=h/g`, (3) spelled cyclic word `S'` with divided counts, (4)
   `(S')^g` same spectrum and non-primitive for `g>=2`, citing BESTCyclic and
   SpectrumPower. The actual theorem states only existence of `(m, hW, W)` with
   `specCount (L:=L) hW W = (fun w => specCount (deBruijnMultigraph S) w / g)`
   and `m*g=h`. No balance/strong-connectivity/Euler-circuit object, no
   primitivity conclusion, and no explicit spectrum-equality of `(S')^g` to `S`
   are stated. The module imports `BESTCyclic` and `SpectrumPower` but uses
   neither.
2. **Type/signature issues.** `g` is undeclared (free in `hdiv` and conclusion),
   so it would be implicitly generalized; this is ambiguous and not the stated
   "if g >= 2 divides..." form. The hypothesis is `hg : 2 ≤ h` (on word length),
   while the prose requires `g >= 2` as the divisor/non-primitivity condition;
   `2 ≤ h` is not the same condition and is unused in a way that matches the
   prose. The section variable `hL : L ≤ h` is passed through but the theorem
   does not carry the full Lemma UNIT context (primitive, `C_506(L)`, singleton
   fibre) that the docstring advertises.
3. **Undefined/ill-typed core objects.** `deBruijnMultigraph` is aliased to a
   non-existent `PopulationReduction.deBruijnMultigraph`. `specCount` is
   `SpectrumPower.specCount (w : ZMod m → β) L u` (cyclic `ZMod`-indexed word),
   but is applied as `specCount (deBruijnMultigraph S) w` and also as
   `specCount (L:=L) hW W` with a `Fin m → α` word and an explicit `hW`
   argument — incompatible with the visible `SpectrumPower.specCount` signature.
   This confirms the module is not merely unbuilt but internally inconsistent
   with the imported APIs on the target branch.
4. **Euler-circuit half not actually formalized.** The "Euler-circuit half"
   (balanced divided multigraph, strong connectivity of support, Euler circuit,
   spelling via Lemma W / Hierholzer) is entirely absent from the statement and
   proof term. A one-line delegation to a nonexistent `spell_exists_divided`
   does not constitute the claimed Lean formalization.
5. **BESTCyclic comparison.** `AssemblyP1/BESTCyclic.lean` provides
   rooted-cycle/cycle equivalences and root-factor counting over explicit
   `tail/head : E → V` graph data (`Cycle`, `RootedCycle`,
   `rootedCycleEquivList`, `normalized_cycle_count`). The target module does not
   connect to this interface at all. It neither constructs a `Cycle` nor proves
   a balanced/strongly-connected de Bruijn graph object.

## Scope / claim audit

- No false milestone-2 completion claim appears in the theorem statement itself;
  the docstring does say "This is the witness direction needed..." which is
  acceptable as context, but the module does not prove that direction.
- The root `LEDGER.md` is overclaiming: "Lean module ... added to root build",
  "`#print axioms ... only [propext, Classical.choice, Quot.sound]`", "clean
  merge" used as readiness signal, and overall PASS despite no build.
- The review `docs/research/leanm3unit-euler-506-review.md` is internally
  contradictory: it records "Lean check (not run)" but gives "Overall: PASS with
  repairs R-LUE-1..R-LUE-3" and states "Proof is a one-line delegation to
  `PopulationReduction.spell_exists_divided`" without noticing the symbol does
  not exist. Its R-LUE-1..R-LUE-3 repairs are docstring-only and do not address
  compilability or statement mismatch.
- No `sorry`/`admit`/`axiom` keyword appears in the target module source, but
  absence of `sorry` is not meaningful when the file does not compile.

## Suggested fix / rebase instructions (not applied)

1. Rebase `research/506-s51-leanm3uniteuler-20261225` onto current
   `origin/optimal-noisy` (mechanically clean per `git merge-tree`).
2. Remove or justify the root `LEDGER.md`; do not merge a stray root ledger.
3. Reconstruct the actual Euler-circuit-half statement against APIs that exist:
   either add/identify the missing `deBruijnMultigraph`/`spell_exists_divided`
   definitions in `PopulationReduction` (or the appropriate module) with the
   intended types, or rewrite the theorem to use the existing BESTCyclic /
   SpectrumPower interfaces.
4. Make the theorem statement honest: include the divisor condition `g >= 2`
   (or `2 <= g`) as a hypothesis; make `g` explicit; state balance/support/Euler
   circuit or at minimum the spelled quotient-word object and its spectrum/count
   consequences that are actually proved; use `SpectrumPower.spec_pow` /
   `pow_not_primitive` if the docstring claims those conclusions.
5. Wire the module into `AssemblyP1.lean` only after it compiles.
6. Run `lake build AssemblyP1.leanm3unit-euler-506` (or root build) and record
   exact output; run `#print axioms` for the main declarations and record the
   result. Do not claim axiom cleanliness without command output.
7. Update the review/ledger to match the real proof object and evidence.

## Verdict

**FAIL.**

- Build/axioms: FAIL (missing `PopulationReduction.deBruijnMultigraph` /
  `spell_exists_divided`; no build; no `#print axioms` evidence).
- Mathematical correctness / Euler-circuit-half statement: FAIL (statement does
  not formalize the claimed Euler-circuit half; type/API mismatch with imported
  modules).
- Merge-cleanliness: PASS (git-merge clean, no conflict markers) / REPAIR NEEDED
  (behind optimal-noisy by 5 commits; rebase needed; root `LEDGER.md` and
  unwired non-compiling module block integration).
- Scope/claims: FAIL (review/ledger overclaim build/axiom/PASS status).

## Ledger

- Question: Audit the Lean Lemma UNIT Euler-circuit half module/review on
  `origin/research/506-s51-leanm3uniteuler-20261225` (35cce9cf) for #506 M3.
- Result: FAIL. The module is not compilable (missing
  `PopulationReduction.deBruijnMultigraph` / `spell_exists_divided`), not wired
  into `AssemblyP1.lean`, and its statement does not match the claimed
  Euler-circuit half; ledger/review claims of root-build wiring, axiom check,
  and PASS are unsupported/false.
- Epistemic class: audit note (static code inspection + git/merge evidence +
  recorded failed build-preparation commands). No Lean build completed.
- Assumptions: audit limited to target branch/commit and local repo state;
  Mathlib cache unavailable in this environment; no source build of Mathlib.
- Evidence: `git show`/`grep`/`git merge-base`/`git merge-tree` commands above;
  missing-symbol grep on target and optimal-noisy; `lake exe cache get` timeouts
  (120s, 300s) in detached worktree at 35cce9cf; no stray lake/lean processes.
- Failed approaches: `lake exe cache get` could not complete within 300s in this
  environment (no `.lake` cache present); full `lake build` therefore not run.
- Recommended next packet: repair/reconstruct the module on a branch rebased onto
  `origin/optimal-noisy` with real de Bruijn/Euler-circuit APIs, prove/compile
  it, record `#print axioms`, then request re-audit.
- Branch/commit (target): `origin/research/506-s51-leanm3uniteuler-20261225` @
  `35cce9cfc47053af7acdc4126c06f10ab42ff246`
- Branch/commit (this audit): `research/506-s51-leanm3uniteuleraudit-20261226` @
  (see git log for this commit)

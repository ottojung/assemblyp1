# Merge-prep: repaired Lemma UNIT Euler-circuit half module (#506, M3)

## Question

Prepare a clean merge-prep branch for the repaired Lean Lemma UNIT Euler-circuit half module (`AssemblyP1/LeanM3UnitEuler506.lean`) by carrying the fix onto current `origin/optimal-noisy`, confirming build/axioms, and recording evidence.

## Result

Created clean branch `research/506-s51-leanm3uniteulerfixmerge-20261226` from `origin/optimal-noisy` (`96b0e97d94c705478e3e9a3ee46ac51c5863475b`) and cherry-picked the fix commit `3d058c56693a62f8afda702a84c1192a934ba21f` (`fix: repair Lemma UNIT Euler-circuit half module (#506)`) as `96ba0eb3` (cherry-pick commit on this branch before this note). Cherry-pick was clean (two new files only). No code changes were made to the module.

The module compiles on this branch and `#print axioms` for the main declaration reports only `[propext, Classical.choice, Quot.sound]`. No `sorry`/`admit`/`axiom` keywords appear in the module.

This is merge-prep only. It does **not** claim full Lemma UNIT, primitivity/singleton-fibre closure, or #506 milestone 2/3 completion.

## Scope lock

Exactly #506 / `docs/research/joint-input-linear-goal-506.md`: `epsilon = 1/20` only; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching permitted; estimator receives neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`; worst-case word-RAM `O(nL)` for `n>=1`. No other noise rates.

## Evidence (exact commands)

Environment: `lake`/`lean` 4.34.0 (`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/elan/bin/lake`, Lean 4.34.0). Mathlib cache/packages reused by symlinking `.lake/{packages,build,config}` from `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/leanm3uniteulerfix/.lake`. No Mathlib built from source.

Branch/commit prep:

```sh
git switch -c research/506-s51-leanm3uniteulerfixmerge-20261226 origin/optimal-noisy
git cherry-pick 3d058c56693a62f8afda702a84c1192a934ba21f
# [research/506-s51-leanm3uniteulerfixmerge-20261226 96ba0eb3] fix: repair Lemma UNIT Euler-circuit half module (#506)
# 2 files changed, 160 insertions(+)
```

No-sorry/admit/axiom check:

```sh
python3 - <<'PY'
text=open('AssemblyP1/LeanM3UnitEuler506.lean').read()
import re
for bad in ['sorry','admit']:
    hits=[(i+1,l.strip()) for i,l in enumerate(text.splitlines()) if re.search(r'\b'+bad+r'\b', l)]
    print(bad, hits)
hits=[(i+1,l.strip()) for i,l in enumerate(text.splitlines()) if re.search(r'\baxiom\b', l) and not l.strip().startswith('--')]
print('axiom', hits)
PY
# sorry []
# admit []
# axiom []
```

Cache/build:

```sh
lake exe cache get
# No files to download
# Already decompressed 8908 file(s)

lake build AssemblyP1.LeanM3UnitEuler506
# Build completed successfully (8926 jobs).
```

Axiom check:

```sh
cat > /tmp/opencode/check_axioms_leanm3merge.lean << 'LEAN'
import AssemblyP1.LeanM3UnitEuler506
#print axioms AssemblyP1.LeanM3UnitEuler506.lemma_UNIT_euler_circuit_half
LEAN
lake env lean /tmp/opencode/check_axioms_leanm3merge.lean
# 'AssemblyP1.LeanM3UnitEuler506.lemma_UNIT_euler_circuit_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Epistemic class

Lean-checked merge-prep evidence (compiled on the merge-prep branch; axiom print reproduced). Mathematical content is the existing repaired wrapper delegating to `PopulationReduction.spell_exists_divided` (audited PASS in `docs/research/leanm3unit-euler-506-fix-audit.md`, f7e12039).

## Failed approaches / notes

- `grep`/`rg` were not used for symbol/axiom evidence; Python inspection used where needed (consistent with prior audit note about grep FPE in this environment).

## Recommended next packet

Integrate this merge-prep branch after independent review; then continue M3 by assembling the full Lemma UNIT in Lean (combine quotient-word half with `SpectrumPower` and project primitivity / `C_506(L)` definitions).

# Compile/axiom check: leanm3lopinstantiate-506 (M3 LO-P noisy instantiation, #506)

Date: 2026-12-28
Checker: independent compile/axiom check (this session did not author the target packet)
Worktree: `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/m3lopcompilechk`
Branch checked: `research/506-s51-m3lopcompilechk-20261228` (created from `origin/research/506-s51-m3lopinstaudit-20261228`)
Target audited commit: `af01aa9e5d91b724e992dd90ab02d73e60d4b509` ("feat: instantiate qLaw with noisy DNA read model at ε=1/20 for LO-P #506 M3", content-identical to `faf2ffe5d551592b33da8995c2d189276cfffb44` per task/audit)
Audit repair commit present on checked branch: `220ae635b105f61266f6b4b53f91174fc907462e` ("Audit leanm3lopinstantiate-506: R-M3LIA-1 verifier pinning")
Scope: compile + `#print axioms` check only for the new declarations in `AssemblyP1/LeanM3LOPFinite506.lean`; no code changes, no merge.

## Environment / setup

- No concurrent Lean builds were running (checked `ps`).
- Mathlib/package oleans were reused from an existing local cache by symlinking
  `.lake/packages -> /mnt/slow-drive/workspace/assemblyp1-session51-20261223/check/.lake/packages`
  inside this worktree (read-only reuse; no Mathlib source build).
- `LEAN_NUM_THREADS=1` for the build command.
- No timeout was set on the build command (shell tool timeout set to 3600000 ms).

## Commands run

### 1) Targeted module build

```sh
cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/m3lopcompilechk
LEAN_NUM_THREADS=1 lake build AssemblyP1.LeanM3LOPFinite506
```

Exit code: nonzero (`error: build failed`).

Result: **FAIL**. The module did not compile. The existing three declarations
(`lop_second_half_finite`, `soundness_mass_of_subpmf`,
`lop_second_half_finite_product_sound`) elaborated and emitted `#print axioms`
lines, but the new packet declarations failed with unknown-identifier errors.
Exact compiler errors (tail of output):

```text
error: AssemblyP1/LeanM3LOPFinite506.lean:192:50: Unknown identifier `DNARead`

Note: It is not possible to treat `DNARead` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
error: AssemblyP1/LeanM3LOPFinite506.lean:193:36: Unknown identifier `AssemblyP1.NoisyReadModel.noisyLaw`
error: AssemblyP1/LeanM3LOPFinite506.lean:195:8: Unknown identifier `AssemblyP1.FiniteReadRecovery.tupleLikelihood`
error: AssemblyP1/LeanM3LOPFinite506.lean:202:25: Unknown identifier `DNARead`

Note: It is not possible to treat `DNARead` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
error: AssemblyP1/LeanM3LOPFinite506.lean:204:35: Unknown identifier `AssemblyP1.NoisyReadModel.noisyLaw`
error: AssemblyP1/LeanM3LOPFinite506.lean:207:35: Unknown identifier `AssemblyP1.NoisyReadModel.noisyLaw`
error: AssemblyP1/LeanM3LOPFinite506.lean:209:6: Unknown identifier `AssemblyP1.FiniteReadRecovery.tupleLikelihood`
error: AssemblyP1/LeanM3LOPFinite506.lean:212:25: Unknown identifier `AssemblyP1.NoisyReadModel.noisyLaw`
...
Some required targets logged failures:
- AssemblyP1.LeanM3LOPFinite506
error: build failed
```

Cause (factual): `AssemblyP1/LeanM3LOPFinite506.lean` imports only
`AssemblyP1.LengthOrderedErrorBound`, `AssemblyP1.LikelihoodRatioMarkov`, and
`Mathlib.Basic.Real.Basic`; it does not import/open the modules that provide
`DNAGenome`, `DNARead`, `AssemblyP1.NoisyReadModel.noisyLaw` /
`NoisyReadModel.noisyLaw_isPmf`, or `AssemblyP1.FiniteReadRecovery.tupleLikelihood`.
The referenced names do exist in the codebase (`NoisyReadModel.noisyLaw` and
`noisyLaw_isPmf` are in `AssemblyP1/NoisyReadModel.lean`; `tupleLikelihood` is in
`AssemblyP1/FiniteReadRecovery.lean`; `DNAGenome`/`DNARead` are used throughout
the project), but they are not in scope for this module.

### 2) `#print axioms` for new declarations

Requested declarations:
- `noisyEpsilon506`
- `noisyLaw_nonneg_506`
- `noisyLaw_mass_one_506`
- `noisy_tupleLikelihood_eq_prod_506`
- `noisy_soundness_mass_506`
- `lop_second_half_noisy_product_sound_506`

Result: **NOT PRODUCIBLE** (compilation failed before these declarations could be
elaborated/checked). No `#print axioms` output exists for the new declarations.

The only `#print axioms` lines emitted during the failed build were for the three
pre-existing declarations already present in the file:

```text
info: AssemblyP1/LeanM3LOPFinite506.lean:232:0: 'AssemblyP1.LeanM3LOPFinite506.lop_second_half_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
info: AssemblyP1/LeanM3LOPFinite506.lean:233:0: 'AssemblyP1.LeanM3LOPFinite506.soundness_mass_of_subpmf' depends on axioms: [propext, Classical.choice, Quot.sound]
info: AssemblyP1/LeanM3LOPFinite506.lean:234:0: 'AssemblyP1.LeanM3LOPFinite506.lop_second_half_finite_product_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

These three are pre-existing and not the new packet declarations.

### 3) Static sorry/admit/axiom check (changed Lean file)

```sh
rg -n "\bsorry\b|\badmit\b|\baxiom\b" AssemblyP1/LeanM3LOPFinite506.lean
```

Result: **PASS (static)**. No `sorry`, no `admit`, and no `axiom` declaration in
`AssemblyP1/LeanM3LOPFinite506.lean` (matches only appear in comments in other
checks; actual source has none).

### 4) Verifier

```sh
python3 -I docs/research/verify_506_leanm3lopinstantiate.py
```

Output:

```text
ALL VERIFICATIONS PASSED
  Epsilon = 0.05 = 1/20 (milestone 3 rate)
  - Noisy read law is a valid pmf (nonnegative, sums to 1)
  - Product measure identification holds (tupleLikelihood = product)
  - Soundness sub-pmf hypothesis parameters are valid
  - Lean source pins epsilon=1/20, theorem names, and no sorry/admit/axiom
```

Exit code: 0. **PASS** (Python-side structural/numeric verifier only; does not
substitute for Lean kernel compilation).

### 5) Research docs integrity

```sh
python3 scripts/check-research-docs.py
```

Output: `research documentation integrity checks passed` (exit 0). **PASS**.

## Overall for merge into optimal-noisy: FAIL

Reason: `lake build AssemblyP1.LeanM3LOPFinite506` fails (missing imports/scope for
`DNAGenome`/`DNARead`/`NoisyReadModel.noisyLaw`/`FiniteReadRecovery.tupleLikelihood`
used by the new declarations). Because compilation fails, the requested `#print axioms`
output for the six new declarations cannot be produced/confirmed. The verifier and
static sorry/axiom scans pass, but they do not satisfy the compile+axiom kernel check
requested for merge.

# Lemma UNIT Euler-circuit half module — repair review (#506)

## Question

Repair the Lean Lemma UNIT Euler-circuit half module on
`origin/research/506-s51-leanm3uniteuler-20261225` (35cce9cf) after audit
`docs/research/leanm3unit-euler-506-audit.md` (89ba596f, FAIL).

## Result

Replaced the non-compiling target module with a compiling, honest wrapper
`AssemblyP1/LeanM3UnitEuler506.lean` based on `origin/optimal-noisy`.

The theorem `lemma_UNIT_euler_circuit_half` delegates to the existing
`PopulationReduction.spell_exists_divided` (already in
`AssemblyP1/PopulationReduction.lean`), which packages the divided
circulation / Eulerian spelling argument. The repaired module uses the real
API (`specCount hG S`, explicit `g : Nat`, `hg : 1 < g`, `hL : 1 < L`) and
does not introduce a fictional `deBruijnMultigraph` symbol.

This is the quotient-word existence/spelling direction only. It does **not**
claim the full Lemma UNIT, primitivity obstruction, singleton-fibre closure,
or milestone 2/3 completion.

## Scope lock

Exactly #506 / `docs/research/joint-input-linear-goal-506.md`:
`epsilon = 1/20` only; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching permitted; estimator
receives neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B>=L`, `0<delta<=1/8`; worst-case word-RAM `O(nL)`. No other noise rates.

## Evidence (exact commands)

Environment: `lake`/`lean` 4.34.0 at
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/elan/bin/`.
Mathlib cache/packages reused from existing workspace cache (symlinked
`.lake/packages`; mathlib oleans present). No Mathlib built from source.

Build (one Lean build):

```sh
lake build AssemblyP1.LeanM3UnitEuler506 > /tmp/opencode/build2.txt 2>&1
tail -30 /tmp/opencode/build2.txt
```

Output:

```text
✔ [8924/8926] Built AssemblyP1.OrientedRigidity (562s)
✔ [8925/8926] Built AssemblyP1.PopulationReduction (22s)
✔ [8926/8926] Built AssemblyP1.LeanM3UnitEuler506 (5.2s)
Build completed successfully (8926 jobs).
```

Axiom check:

```sh
cat > /tmp/opencode/check_axioms.lean << 'LEAN'
import AssemblyP1.LeanM3UnitEuler506
#print axioms AssemblyP1.LeanM3UnitEuler506.lemma_UNIT_euler_circuit_half
LEAN
lake env lean /tmp/opencode/check_axioms.lean
```

Output:

```text
'AssemblyP1.LeanM3UnitEuler506.lemma_UNIT_euler_circuit_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Repairs applied (from audit)

- **Compile blocker fixed:** removed fictional
  `PopulationReduction.deBruijnMultigraph` / mismatched `spell_exists_divided`
  call; theorem now uses the real `PopulationReduction.spell_exists_divided`
  API.
- **Statement honest:** `g` is explicit (`g : Nat`, `hg : 1 < g`); hypothesis is
  divisibility of `L`-window counts (`specCount`), not a free `g` / wrong
  `2 <= h` condition. The theorem states quotient-word existence (what is
  proved), not an unformalized Euler-circuit object.
- **No false wiring/axiom claims:** module is **not** wired into
  `AssemblyP1.lean` root build; axiom result is recorded from an actual
  command above.
- **No stray root LEDGER.md:** not added.
- **No sorry/admit/new axiom** in the module.

## Audit discrepancy note

The audit reported `spell_exists_divided` missing on target/optimal-noisy via
`grep`; in this environment `grep` crashed with FPE, while Python inspection
confirms `spell_exists_divided` exists in
`AssemblyP1/PopulationReduction.lean` (line 1391) on both target and
`origin/optimal-noisy`. The real blocker was the fictional
`deBruijnMultigraph` name and mismatched signature/statement.

## Not proved / not claimed

- No full Lemma UNIT assembly.
- No primitivity / `C_506(L)` singleton-fibre closure.
- No milestone 2 or milestone 3 completion claim.
- No root-build wiring claim.

## Epistemic class

Lean-checked theorem wrapper (compiled; axioms printed). Mathematical content
is delegation to existing proved `spell_exists_divided`.

## Recommended next packet

Assemble the full Lemma UNIT in Lean by combining this quotient-word half with
`SpectrumPower` and the project primitivity / `C_506(L)` definitions, then
request independent audit.

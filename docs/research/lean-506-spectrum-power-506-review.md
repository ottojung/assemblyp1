# Independent audit: lean-506-spectrum-power-506.md / AssemblyP1.SpectrumPower.lean (#506)

**Date:** 2026-12-25  
**Audit target:** `origin/research/506-s51-leanunit-20261224` at `747fcda7d1c8be1c0b824d0b242de9222027b329` ("Lean spectrum-power lemmas for 506 Lemma UNIT easy half"). Audited from scratch in worktree `leanunitchk` on branch `research/506-s51-leanunitchk-20261225` (based on the target commit, with `origin/optimal-noisy` merged in for integration context; the audited files `AssemblyP1/SpectrumPower.lean`, `AssemblyP1.lean`, and `docs/research/lean-506-spectrum-power-506.md` are identical to the target commit, confirmed by `git diff --name-only 747fcda... -- <files>` = empty).

**Scope:** exactly the #506 milestone-2 scope lock (`docs/research/joint-input-linear-goal-506.md`, exactly `epsilon = 1/20`, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`). This module is generic over alphabet `β` and uses no `epsilon`-specific assumption; that is consistent with the note and with the Lemma UNIT algebraic half it targets.

**Sources read:** `HANDOVER.md` (workspace root), `docs/research/joint-input-linear-goal-506.md`, `docs/research/lean-506-spectrum-power-506.md` (target), `AssemblyP1/SpectrumPower.lean` (target), `AssemblyP1.lean` (target), `docs/research/long-exact-repeat-proposer-506.md` §4A (Lemma UNIT / XREP′ context), `docs/research/xrep-unit-free-506-review.md` (cited §4A audit context).

## Item 1 — Statement matches intended easy half of Lemma UNIT (L-mer spectrum scaling under cyclic-word powers), no missing hypothesis

**PASS.**

The intended Lemma UNIT easy half (from `long-exact-repeat-proposer-506.md` §4A, proof) is: for a cyclic word `S'` of length `m = h/g`, the `g`-th power `S'^g` has length `h`, its `L`-window at position `x` is the window of `S'` at `x mod m`, so its `L`-spectrum is `g` times that of `S'`; and for `g >= 2` this power is a nontrivial rotation of itself (hence not primitive), so a primitive `S` cannot be a rotation of such a proper power. The Euler-circuit/de Bruijn existence of the quotient word `S'` from divided counts is the remaining (non-formalized) half.

The Lean module matches this split:

- `window w L i j = w (i + j.val)` models the cyclic `L`-window at `i` in `ZMod m` — correct for the cyclic-window notion used by Lemma UNIT.
- `powWord (g:=g) w` maps `ZMod (g*m) -> β` by reduction mod `m` via `ZMod.castHom (dvd_mul_left m g) (ZMod m)` — correct `g`-fold cyclic power.
- `window_powWord` proves `window (powWord w) L i = window w L (φ i)` where `φ` is reduction mod `m` — exactly the "window of power is window of base at index mod h/g" step.
- `card_fiber_castHom_mul_left` proves every mod-`m` fiber in `ZMod (g*m)` has cardinality `g` — the counting input for spectrum scaling.
- `spec_pow` proves `specCount (powWord w) L u = g * specCount w L u` — the spectrum-scaling conclusion. Hypotheses: `[NeZero m] [NeZero g] [DecidableEq β]` (and implicit `Fintype (ZMod m)` in `specCount`) are appropriate; no `L <= m` restriction is needed for this counting identity and none is hidden.
- `IsPrimitive` is defined as no nonzero rotation (`0 < r.val`) fixes the word, which matches the note's use ("`S'^g` is not primitive..." because fixed by rotation by `m`; "every rotation of `S` is" primitive).
- `powWord_rotate_m` / `pow_not_primitive` prove a proper power (`g >= 2`) is fixed by the nontrivial rotation by `m` (`0 < m < g*m`), hence not primitive — matches the note exactly.
- `not_rotation_of_primitive` proves a primitive `S : ZMod (g*m) -> β` is not `fun i => powWord w (i+r)` for any `r` — the consequence used by Lemma UNIT to rule out `S'^g` as a same-length fibre member equal (up to rotation) to primitive `S`.

No missing hypothesis was found. The module does not claim the Euler-circuit/de Bruijn quotient-word existence step; the note and module docstring both state this limitation explicitly.

Minor non-blocking observations (not failures): the build emits three linter warnings in `SpectrumPower.lean` (two `try 'simp' instead of 'simpa'` at the `map_natCast`/`hj` and `hk0'` steps, one unused `change` tactic). Build succeeds; no proof is affected.

## Item 2 — Module build succeeds (`lake build AssemblyP1.SpectrumPower`, LEAN_NUM_THREADS=2, 1 process)

**PASS.**

Commands run (single lake process at a time, `LEAN_NUM_THREADS=2`):

```sh
export PATH="/home/lubko/.elan/toolchains/leanprover--lean4---v4.34.0/bin:$PATH"
LEAN_NUM_THREADS=2 lake exe cache get   # downloaded/decompressed Mathlib cache
LEAN_NUM_THREADS=2 lake build AssemblyP1.SpectrumPower
```

`cache get` completed successfully (decompressed 8716 already-cached files). The module build completed:

```
⚠ [1142/1142] Built AssemblyP1.SpectrumPower (1.0s)
warning: AssemblyP1/SpectrumPower.lean:73:8: try 'simp' instead of 'simpa'
...
warning: AssemblyP1/SpectrumPower.lean:76:8: try 'simp' instead of 'simpa'
...
warning: AssemblyP1/SpectrumPower.lean:66:6: Unused tactic linter: `change ...` does nothing
...
Build completed successfully (1142 jobs).
```

## Item 3 — `#print axioms` for the main theorems shows no `sorryAx` and no nonstandard axiom (exact output)

**PASS.**

Command:

```sh
cat > /tmp/opencode/check_axioms.lean << 'LEAN'
import AssemblyP1.SpectrumPower
#print axioms AssemblyP1.SpectrumPower.spec_pow
#print axioms AssemblyP1.SpectrumPower.pow_not_primitive
#print axioms AssemblyP1.SpectrumPower.not_rotation_of_primitive
LEAN
LEAN_NUM_THREADS=2 lake env lean /tmp/opencode/check_axioms.lean
```

Exact output:

```
'AssemblyP1.SpectrumPower.spec_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.SpectrumPower.pow_not_primitive' depends on axioms: [propext, Quot.sound]
'AssemblyP1.SpectrumPower.not_rotation_of_primitive' depends on axioms: [propext, Quot.sound]
```

No `sorryAx`, no nonstandard axioms.

## Item 4 — Module registered in AssemblyP1.lean; `python3 scripts/check-research-docs.py` passes

**PASS.**

- `AssemblyP1.lean` contains `import AssemblyP1.SpectrumPower` (line 529 in the audited tree), and the target commit `747fcda` adds this import.
- `python3 scripts/check-research-docs.py` output:

```
research documentation integrity checks passed
```

## Integration check

`git merge-tree --write-tree origin/optimal-noisy HEAD` (before committing this review note) exited 0 with tree `df252b93dce44c83afc659936128e61d1279ee3e`, i.e. the audit branch merges cleanly into `origin/optimal-noisy`.

Overall: PASS

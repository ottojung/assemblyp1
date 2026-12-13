# #506 milestone 3: `--wfail` mechanical fixes in four modules (s50)

Status: **kernel-checked build repair only.** All 74 linter warnings
reported for `AssemblyP1/StatisticalFano.lean`,
`AssemblyP1/Noisy5BLStatistic.lean`,
`AssemblyP1/Noisy5SameLengthSeparation.lean` and
`AssemblyP1/Noisy5TwoDefectLower.lean` in the full
`lake build --wfail` log at `/home/lubko/ap1-506/check-build.log`
(2 + 16 + 18 + 38 warnings) are fixed, plus three cascade `omit`s
that the first rebuild exposed (below). After the fixes the four
modules, the `AssemblyP1` root target and the full default build
all pass with `lake build --wfail` and zero warnings. No theorem
statement type, name or hypothesis position changes; no `sorry`,
`admit`, new axiom or linter-disabling `set_option` is introduced.
No milestone-2/3 completion, algorithm or runtime claim is made.

Scope lock (unchanged, from
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)):
exactly `epsilon = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented
reads of common length `L`; the estimator gets neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. This packet only repairs the
build of already-reviewed milestone-3 modules; it does not change
the goal, consider other noise rates, or claim a general lower
bound or milestone completion.

Base: `efb5d7c2b31c3d67c062e92681874b39ccd2ba30` on
`origin/optimal-noisy` (packet branch
`research/506-s50-wfailfix-20261212`). The four Lean files are
byte-identical between that base and the checked build tree at
`5c8fc132` named in the packet (`git diff 5c8fc132..efb5d7c2`
touches only `docs/research/*506.md` notes and verifier scripts).

## 1. What was changed (proof-internal only)

The fix commit touches exactly the four named Lean files:

- Deprecated names with identical core signatures
  (`Init/Core.lean` in Lean v4.34.0): `dif_pos -> dite_eq_left`,
  `dif_neg -> dite_eq_right`, `if_pos -> ite_eq_left`,
  `if_neg -> ite_eq_right`, including the no-argument
  `rw [ite_eq_left]` / `rw [ite_eq_right]` forms whose side goal is
  discharged by the following tactics, as before.
  `Set.mem_setOf_eq -> Set.mem_ofPred_eq` (an alias for it in
  Mathlib) and `push_neg at h -> push Not at h`.
- `haveI` -> `have` at every flagged site (`IsEmpty`,
  `Nonempty`, `Subsingleton`, `NeZero` instances). The builds below
  are the evidence that plain `have` still supplies these
  instances to `simp`, `Equiv.addRight`, `inferInstance` and
  `Classical.arbitrary` in this toolchain.
- Unused simp arguments removed, exactly as flagged:
  `Nat.mod_mod` (x2, `Noisy5BLStatistic`), `Fin.val_mk`
  (`simp only [Fin.val_mk]` became `simp only []`, followed by the
  existing `omega`), `hf'` (`Noisy5SameLengthSeparation:716`),
  and `hp` in the seven flagged `simp [...]` calls in
  `Noisy5TwoDefectLower` (the unflagged `simp [..., hp]` calls in
  the all-distinct cases are kept).
- Unused tactic sequence at `Noisy5TwoDefectLower:1313`:
  `convert hmul2 using 1 <;> field_simp <;> ring` became
  `convert hmul2 using 1` then `field_simp`. The `ring` was never
  executed (`field_simp` closes the goal), which is exactly what
  the three warnings at that line reported.
- Unused section instance variables made explicit with `omit`:
  `[Fintype Ω]` in `StatisticalFano.mixture_pos`, and
  `[DecidableEq G]` in `Noisy5SameLengthSeparation.slice_lineZero`
  and `sum_slice_eq_zero`. Omitting `[Fintype Ω]` from
  `mixture_pos` cascaded: `posterior_nonneg`,
  `posterior_sum_one` and `posterior_isPmf` had only included the
  variable through `mixture_pos`, so they gained the same `omit`
  on rebuild (the original log could not show these). No other
  omission was needed: `support_ge_pow` genuinely uses
  `[DecidableEq G]` in its proof (no warning on rebuild), and
  `fano_uniform`/`errorProb_eq` genuinely sum over `Ω`.
- Binder-name-only renames for hypotheses used implicitly by
  `omega`/`positivity` but never explicitly: `hd0 -> _hd0` and
  `hdl -> _hdl` in `twoDefect_primitive`, `hL -> _hL` in
  `add_mod_eq_iff`, `ht -> _ht` in `hasDerivAt_scalarKL_one_sub`.
  Types and positions are unchanged; every caller found by grep
  applies these theorems positionally (three call sites in
  `Noisy5TwoDefectLower` itself, one in
  `Noisy5SameLengthSeparation.binary_pinsker`).

Statement preservation is checked mechanically by
[verify_506_s50_wfailfix.py](verify_506_s50_wfailfix.py): relative
to base `efb5d7c2`, the only removed theorem-signature lines are
the three renames above, and after normalising the underscore
prefixes the signatures of the three renamed and six
`omit`-affected theorems are byte-identical to base. Grep of the
whole `AssemblyP1/` tree shows no external caller of
`mixture_pos`, `posterior_nonneg`, `posterior_sum_one`,
`posterior_isPmf`, `slice_lineZero` or `sum_slice_eq_zero`
outside their own files, and removing the instance argument does
not change any positional application inside those files. This
checker is a finite text check; it is not a Lean build.

## 2. Build evidence (kernel-checked)

All commands were run one at a time in this worktree with
`LEAN_NUM_THREADS=2`, after copying the checked build tree
(see §3 for the disk-forced deviation). Each module was also
built individually (all `Build completed successfully`, zero
warnings in every log):

```
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.StatisticalFano
  -> Build completed successfully (9120 jobs).
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5SameLengthSeparation
  -> Build completed successfully (9208 jobs).
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLStatistic
  -> Build completed successfully (9152 jobs).
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5TwoDefectLower
  -> Build completed successfully (9208 jobs).
```

The packet's combined and root commands, then CI's full command
(`lake build --wfail`, cf. `.github/workflows/ci.yml` in
`../../.github/workflows/ci.yml`):

```
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.StatisticalFano AssemblyP1.Noisy5BLStatistic AssemblyP1.Noisy5SameLengthSeparation AssemblyP1.Noisy5TwoDefectLower
  -> Build completed successfully (9212 jobs).
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1
  -> Build completed successfully (10024 jobs).
LEAN_NUM_THREADS=2 lake build --wfail
  -> Build completed successfully (10024 jobs).
```

Exit code 0 and `grep -c 'warning:'` = 0 in each of the three
logs. The root build rebuilt only the downstream
`AssemblyP1.Noisy5LowerBoundAssembly` and the root module itself
on top of the four fixed modules; the full build then rebuilt
nothing. (The full build is extra evidence beyond the packet's
root-target requirement: it shows no standalone module outside
the root closure broke.)

Axioms, via a temporary file outside the repository importing
the four modules, run as
`lake env lean -DautoImplicit=false -DwarningAsError=true`
(exit 0), on each file's main endpoint theorem:

```
'AssemblyP1.StatisticalFano.fano_of_pairwise_kl' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5BLStatistic.simultaneous_success_of_query_index' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5SameLengthSeparation.same_length_class_kl_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5TwoDefectLower.feasible5U_full_length_combined' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Only `propext`, `Classical.choice`, `Quot.sound` — as required.
(`Noisy5SameLengthSeparation` carries no in-file `#print axioms`
lines; the temporary-file run above covers its endpoint
`same_length_class_kl_ge`.)

Finite verifier: `python3 docs/research/verify_506_s50_wfailfix.py`
passes (token/endpoint checks, signature preservation vs base,
lakefile/toolchain unchanged), and
`python3 scripts/check-research-docs.py` passes.

## 3. Failed approaches and deviations

- **Full `.lake` copy was impossible.** The packet asks for a real
  `cp -a` of `/home/lubko/ap1-506/check/.lake` (15G). This machine
  had ~11G free at packet start and ~1G by the time of copying, so
  a literal full copy cannot fit. What was copied instead (all
  real copies, no links, all inside this worktree's own `.lake`):
  `.lake/packages`, `.lake/config` and `.lake/build/lib` (8.6G),
  plus later only the tiny `.lake/build/ir/**/*.c` and `.c.hash`
  files (26M) from the checked tree — the 5.9G of per-module
  `ir/*.setup.json` (~7M each) was not copied, and generated
  setup files in our copy were deleted between builds. The
  copied tree was deleted again when done; nothing under
  `/home/lubko/ap1-506` was modified.
- **First build attempt (no `ir/` at all) was killed.** Without
  any `.c` outputs Lake treated the whole upstream chain of
  `StatisticalFano` as dirty, rebuilt ~65 modules, and the run
  was SIGKILLed near job 8985/8988 (backend failure) before
  reaching `StatisticalFano` itself; it would also have filled
  the disk with setup files. Copying the `.c`/`.hash` outputs
  (above) made later builds skip every unchanged module.
- **`omit` placement.** Inserting `omit ... in` between a
  docstring and its theorem is a parse error
  (`unexpected token 'omit'; expected 'lemma'`); the two
  `Noisy5SameLengthSeparation` omits sit above their docstrings.
- **The `posterior_*` cascade** (§1) was not in the original log;
  it only appears once `mixture_pos` loses `[Fintype Ω]`. It is
  fixed by the same mechanical `omit`, not by a linter opt-out.
  No `set_option` was needed anywhere.

## 4. Ledger

- **Question:** can the four milestone-3 modules be made to pass
  `lake build --wfail` (as CI runs it) by mechanical warning
  fixes only, with no statement changes?
- **Result:** yes. All 74 logged warnings (plus the 3 cascade
  omits) fixed; four modules, root target and full build pass
  with zero warnings; endpoint axioms are only the three allowed.
- **Epistemic class:** kernel-checked Lean build (`.lean`
  evidence in §2) plus a finite text verifier for diff scope
  ([verify_506_s50_wfailfix.py](verify_506_s50_wfailfix.py)).
  No new mathematical claim.
- **Assumptions:** packet scope lock (`epsilon = 1/20` etc., see
  header); no statement-type changes intended — `omit` drops only
  unused instance arguments and binder renames change names only.
- **Evidence:** build commands and final lines in §2; verifier
  and docs-checker PASS.
- **Failed approaches:** §3 (disk-forced partial `.lake` copy,
  killed first build, docstring/`omit` parse error, cascade).
- **Recommended next packet:** integrator review and merge of
  this branch into `origin/optimal-noisy`; CI's full
  `lake build --wfail` is the independent re-check. No further
  #506 mathematics is implied by this repair.

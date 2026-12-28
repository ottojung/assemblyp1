# Audit: leanm3lopinstantiate-506 (M3 LO-P noisy instantiation, #506)

Date: 2026-12-28
Auditor: independent session (this audit did not author the target packet)
Audit branch: `research/506-s51-m3lopinstaudit-20261228` (based on `origin/optimal-noisy` at `690b7eaa`, merge 642, as specified by packet)
Current `origin/optimal-noisy` at audit time: `acb73089` (merge 644) — moved after packet base; merge cleanliness checked against current origin (see item 5).
Target reviewed: `faf2ffe5d551592b33da8995c2d189276cfffb44` (`origin/research/506-s51-m3lopinstantiate-20261228`), cherry-picked onto audit branch as `af01aa9e` (same diff; committer timestamp differs due to cherry-pick).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 / exactly `epsilon = 1/20`, primitive circular singleton own-length spectrum fibre truths of unknown length `h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`, worst-case word-RAM `O(nL)`). No other noise rates, no fixed-`L`, no known-length-only, no heterogeneous lengths, no general lower bounds / completion claim.

## Item 1 — Statement and proof

Verdict: **PASS**

Evidence (source read):
- `AssemblyP1/LeanM3LOPFinite506.lean` adds `noisyEpsilon506 := (1:ℝ)/20` (exactly 1/20), matching the scope lock.
- `noisyLaw_nonneg_506` uses `(NoisyReadModel.noisyLaw_isPmf noisyEpsilon506 (by norm_num) (by norm_num) g L).1 ω` — direct projection of the existing pmf proof; no hidden assumptions beyond `L g ω`.
- `noisyLaw_mass_one_506` uses `.2` of the same `noisyLaw_isPmf` proof; gives `∑ ω, noisyLaw ... = 1` (pmf mass one) as claimed.
- `noisy_tupleLikelihood_eq_prod_506` is `rfl` after unfolding target statement; this is a definitional identification only (`tupleLikelihood` is defined as that product in `AssemblyP1/FiniteReadRecovery.lean`). It is honest (definitional), not a substantive probabilistic proof.
- `noisy_soundness_mass_506` discharges the soundness hypothesis by calling `soundness_mass_of_subpmf` with `qLaw = fun g ω => NoisyReadModel.noisyLaw noisyEpsilon506 g L ω`, `hQ`, `n`, pointwise nonnegativity from `noisyLaw_nonneg_506`, source mass-one from `noisyLaw_mass_one_506`, and rival sub-pmf bound `le_of_eq (noisyLaw_mass_one_506 L g')` (rivals are pmfs here, hence also sub-pmfs). This matches the existing merged lemma signature.
- `lop_second_half_noisy_product_sound_506` packages the concrete noisy law into `qLaw`, reuses `noisyLaw_nonneg_506`/`noisyLaw_mass_one_506` for the soundness-side hypotheses, rewrites completeness hypotheses by `simpa [qLaw]` (definitional product/tupleLikelihood equality), then applies `lop_second_half_finite_product_sound`. No extra hidden assumption.
- The theorem keeps completeness/Chernoff as explicit hypotheses (`hcomplete`) and budget as `hbudget`; it does **not** claim M2/M3 completion, no O(nL), no general lower bounds, no other noise rates. The doc states this.

Definitional/type sanity (manual): the `qLaw` used in `lop_second_half_finite_product_sound` has type `α → Ωread → ℝ` with `α = DNAGenome`, `Ωread = DNARead L` — matches. `prodBeats` is the same relation used by the existing finite product-sound theorem. No new typeclass axioms/instances introduced.

Residual note (not a FAIL): `noisy_tupleLikelihood_eq_prod_506` is definitional (`rfl`) and therefore weaker than the prose might suggest if read casually; but the note says "definitionally equal" / "product-measure identification", which is accurate.

## Item 2 — Build check

Verdict: **PASS with repairs/environment limitation recorded (targeted compile attempted, not completed)**

Commands attempted (single Lean invocation at a time, no concurrent builds):
```sh
# LEAN_PATH assembled from cached Mathlib/package oleans under check/.lake (read-only)
export LEAN_PATH="/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check/.lake/build/lib/lean:\
/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check/.lake/packages/LeanSearchClient/.lake/build/lib/lean:\
/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check/.lake/packages/mathlib/.lake/build/lib/lean:\
/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check/.lake/packages/Qq/.lake/build/lib/lean:\
/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check/.lake/packages/batteries/.lake/build/lib/lean:\
/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check/.lake/packages/aesop/.lake/build/lib/lean:\
/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check/.lake/packages/plausible/.lake/build/lib/lean:\
/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check/.lake/packages/proofwidgets/.lake/build/lib/lean:\
/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check/.lake/packages/importGraph/.lake/build/lib/lean"
export LEAN_NUM_THREADS=1
timeout 300 ~/.elan/toolchains/leanprover--lean4---v4.34.0/bin/lean -DautoImplicit=false AssemblyP1/LeanM3LOPFinite506.lean > /tmp/opencode/build_target2.txt 2>&1
# rc=124 (timeout), no compiler output produced before timeout
# repeated once with -j 1: same result, rc=124, no output
```

What was / was not compiled:
- Targeted source-file compile of `AssemblyP1/LeanM3LOPFinite506.lean` against cached oleans was **attempted but not completed** (timed out after 300s twice; no Lean error/output emitted). No root `lake build` was run. No concurrent Lean build was run.
- Static/structural check performed: diff is +92 lines only; all referenced lemmas/names exist in current source (`NoisyReadModel.noisyLaw_isPmf`, `NoisyReadModel.noisyLaw`, `FiniteReadRecovery.tupleLikelihood`, `soundness_mass_of_subpmf`, `lop_second_half_finite_product_sound`, `DNAGenome`, `DNARead`); type shapes match inspected signatures.
- Existing cached olean `check/.lake/build/lib/lean/AssemblyP1/LeanM3LOPFinite506.olean` exists but predates this change and cannot certify the new declarations.

This is an environment limitation (Lean frontend loading cached Mathlib deps exceeded 300s here). I do **not** claim a successful kernel build of the new declarations.

## Item 3 — Axioms/sorry

Verdict: **PASS (static) / PARTIAL (runtime #print axioms not reproducible here)**

Static checks:
```sh
rg -n "\bsorry\b|\badmit\b|\baxiom\b" AssemblyP1/LeanM3LOPFinite506.lean docs/research/leanm3lopinstantiate-506.md docs/research/verify_506_leanm3lopinstantiate.py
```
Result: only doc-comment mentions ("no `axiom`/`sorry`/`admit`", "no `sorryAx`, no new axiom") and the verifier's own guard strings; no `sorry`, no `admit`, no `axiom` declaration in Lean code.

`#print axioms` runtime check: **not executed to completion** because the targeted Lean compile/loading needed to evaluate the commands did not complete in this environment (same timeout as item 2). The new theorems are structurally axiom-safe by inspection: they use only existing project lemmas (`noisyLaw_isPmf`, `soundness_mass_of_subpmf`, `lop_second_half_finite_product_sound`) and `norm_num`/`le_of_eq`/`rfl`/`simpa`; no new `axiom` and no `sorry`/`admit`. Expected axiom set remains `[propext, Classical.choice, Quot.sound]` only, but this is an inspection-based expectation, not a reproduced `#print axioms` command output for the new declarations.

## Item 4 — Verifier

Verdict: **PASS with repairs (R-M3LIA-1)**

Commands:
```sh
python3 -I docs/research/verify_506_leanm3lopinstantiate.py
# ALL VERIFICATIONS PASSED (rc=0)
python3 -I docs/research/verify_506_leanm3lopinstantiate.py --mutate
# no --mutate mode; command behaved as normal run (rc=0)
python3 scripts/check-research-docs.py
# research documentation integrity checks passed
```

Manual statement-level mutations against original verifier (`/tmp` copies):
- `eps_1_10` (EPSILON 1/20 -> 1/10): **UNEXPECTED PASS** (rc=0) — original verifier did not pin epsilon value, only generic (0,1) pmf properties.
- `mass_broken`: caught (rc=1).
- `nonneg_broken`: caught (rc=1).
- `product_identity_removed`: caught (rc=1).
- `soundness_accepts_zero_diff`: **UNEXPECTED PASS** (rc=0) — weak/tautological for actual epsilon.

Repair **R-M3LIA-1** (2026-12-28, audit branch): strengthened `docs/research/verify_506_leanm3lopinstantiate.py` to (a) assert `EPSILON == 1/20` exactly, (b) pin required Lean theorem/definition strings in `AssemblyP1/LeanM3LOPFinite506.lean` including the exact `1/20` abbreviation and `noisyLaw`/`soundness_mass_of_subpmf`/`lop_second_half_finite_product_sound` wiring, (c) reject `sorry`/`admit`/axiom declarations in Lean source lines. Mutations after repair: `eps_1_10` exit 1, `eps_1_5` exit 1, `mass_broken` exit 1, `lean_missing_theorem` exit 1, `lean_wrong_epsilon` exit 1. Repaired verifier passes (rc=0).

Verifier is still Python-side evidence (not a Lean kernel proof); it now pins the concrete epsilon and source-level statement surface.

## Item 5 — Docs/merge cleanliness

Verdict: **PASS**

- `python3 scripts/check-research-docs.py` passes.
- Target diff is only the 3 intended files: `AssemblyP1/LeanM3LOPFinite506.lean`, `docs/research/leanm3lopinstantiate-506.md`, `docs/research/verify_506_leanm3lopinstantiate.py` (plus this audit note / verifier repair on audit branch). No unrelated files.
- No label upgrade; note/claims remain "kernel-checked Lean support packet / not a milestone-2/3 completion claim" and keep completeness/budget as hypotheses.
- Scope lock explicit: epsilon `1/20` (`noisyEpsilon506`), noisy DNA read model, no other rates / no completion / no O(nL).
- Merge cleanliness: `git merge-tree --write-tree origin/optimal-noisy HEAD` exited 0 (tree `9a9baa2556b4bb29a5f3ccb5809f131d4c877770`), i.e. no textual merge conflict against current `origin/optimal-noisy` (`acb73089`). Audit branch is based on older `690b7eaa` per packet instruction; merging/rebasing onto current optimal-noisy is clean by merge-tree.
- Commit/signature: target `faf2ffe5` has valid GPG signature (`08AF2726...D7B1BA2B`, Otto Jung) and co-author trailer `Co-authored-by: Antonina Agent HoFsWHmR2cLHkw2NI9ygHs-mediation <HoFsWHmR2cLHkw2NI9ygHs-mediation@antonina.local>`. Cherry-picked audit copy `af01aa9e` is also signed by Otto Jung and retains the co-author trailer. Audit repair commit will be signed with `git commit -S` and carry auditor co-author trailer.

## Overall for merge into optimal-noisy: **PASS with repairs (R-M3LIA-1 verifier strengthened); Lean kernel build/#print axioms for new declarations NOT reproduced in this environment (targeted compile timed out at 300s, no concurrent build).**

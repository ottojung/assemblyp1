# Audit: packet-m2-opt-noisy-506 correction (s51, #506 M2)

Question: Independent audit of branch `packet-506-m2-opt-noisy-s51` (tip `50a9839181670307dedb096767ff589f9d54344d`) for #506 milestone 2 only (epsilon=1/20). Does the correction accurately fix the packet note/LEDGER, is it scope-locked to epsilon=1/20, does it avoid any M2 closure claim, and do referenced links/files/verifiers resolve?

Result: **PASS (correction accurate; M2 remains open).** The audited branch tip contains exactly the claimed 3-commit packet stack on top of merge-base `8915e1e12a2dd5078d3d6ade153885ae18f19a9e` (`origin/optimal-noisy` ancestor): `9192d76f1` adds `docs/research/packet-m2-opt-noisy-506.md`, `8050d8737` adds `LEDGER`, `50a983918` corrects both files. The tip diff against the merge-base touches only `LEDGER` and `docs/research/packet-m2-opt-noisy-506.md`. The correction is accurate: it moves the exact-rational recomputation attribution to `docs/research/verify_506_noisy5_review.py` (1495 checks, reproduced) and keeps `docs/research/verify_packet_m2_opt_noisy.py` as the 50 structural/source-check verifier (reproduced). It fixes the base/branch metadata to `origin/optimal-noisy at 8915e1e12` / `packet-506-m2-opt-noisy-s51`. No M2 closure claim is made.

Epistemic class: [audit-check] + [numerical reproduction]. This audit reproduces the two referenced verifiers and performs source/text checks; it does not prove M2, does not construct a 5% algorithm/upper bound, and does not run a Lean build.

## Scope lock / non-closure

- The note and LEDGER are explicitly scoped to epsilon=1/20 symmetric substitution noise only.
- Both files state "Milestone 2 remains open" / "No 5% noise upper bound or algorithm..." / "No closure claim for milestone 2".
- No other noise rates, fixed-L extension, known-length-only algorithm, heterogeneous read lengths, performance benchmark, exact leading constant, or general lower-bound completion is claimed.
- The lower-bound statement is described as the existing adjacent-length randomized lower bound infrastructure (Noisy5ChannelAlgebra/Noisy5AdjacentLower), not as M2 completion.

## Correction accuracy

The tip commit `50a983918` corrects two factual attribution issues in the note/LEDGER:
1. Exact rational recomputation is attributed to `docs/research/verify_506_noisy5_review.py` (passes 1495 checks), not to `verify_packet_m2_opt_noisy.py`. Confirmed by running the verifier: `OK: 1495 checks passed` and its header/body show exact rational recomputation from `eps=1/20` (K5/M5 inverse pair, debias moments 171/3136 and 59/3136, V=3307/3136, v5=45472/855, chi-square/KL bound checks).
2. `docs/research/verify_packet_m2_opt_noisy.py` is described as 50 structural/source checks (root imports, theorem inventories 16/25, no sorry/admit, key definitions/theorem names, verifier existence). Confirmed by running it: `OK: 50 checks passed`.
3. Base/branch metadata corrected to `packet-506-m2-opt-noisy-s51` / `origin/optimal-noisy at 8915e1e12`, matching the actual branch name and merge-base.

## Reference / link resolution

Resolved on `origin/packet-506-m2-opt-noisy-s51` and on `origin/optimal-noisy`:
- `docs/research/packet-m2-opt-noisy-506.md` (present; corrected on branch tip).
- `docs/research/verify_packet_m2_opt_noisy.py` (present, identical on branch and optimal-noisy).
- `docs/research/verify_506_noisy5_review.py` (present, identical on branch and optimal-noisy).
- `docs/research/joint-input-linear-goal-506.md` (present).
- `AssemblyP1/Noisy5ChannelAlgebra.lean` (present; 16 theorem declarations per verifier).
- `AssemblyP1/Noisy5AdjacentLower.lean` (present; 25 theorem declarations per verifier).
- Root imports / `#print axioms` lines for the named Noisy5 endpoints are present in `AssemblyP1.lean` per both verifiers.

## Reproduced commands

Run from the repo root (origin/optimal-noisy worktree; verifiers identical on audited branch):
- `python3 docs/research/verify_506_noisy5_review.py` -> `OK: 1495 checks passed`
- `python3 docs/research/verify_packet_m2_opt_noisy.py` -> `OK: 50 checks passed`
- `python3 docs/research/verify_packet_m2_opt_noisy_audit.py` -> PASS

Not run: `lake build` / Lean typecheck (no Mathlib cache in this worktree; note claims Lean typecheck only as recorded evidence and LEDGER qualifies "not re-run in this recovery session"). `scripts/check-research-docs.py` should be run for the audit note added by this audit.

## Caveats (non-blocking)

- The audited branch is stale relative to current `origin/optimal-noisy` (merge-base 8915e1e12, optimal-noisy advanced to 6950bc2d8). The packet's 3 commits are clean but would need rebase/refresh before integration; this audit does not merge.
- The note's Evidence line says "Lean build of Noisy5 files typechecks without sorry/admit" without the LEDGER's "recorded in accepted review notes; not re-run..." qualifier. This is a minor wording asymmetry; the source-level no-sorry/admit and axiom-print checks were reproduced, but a fresh Lean build was not.
- The note paraphrases the lower bound as `N* >= c * B^4 * log(1/delta) / (v5 * L)`; the actual Lean theorem is conditional (`Nstar5_lower` takes existence `h : ∃ n, Feasible5 B L n δ`) with explicit constant `1/684`. This is an informal summary, not a closure/feasibility claim.
- `verify_packet_m2_opt_noisy.py` reads the packet note but does not assert on its prose claims; its 50 checks are structural/source checks as stated.

## Verdict

**PASS** for the requested audit scope: the correction is accurate, scope-locked to epsilon=1/20, and makes no M2 closure claim. Milestone 2 remains open.

# Independent audit: UNIT/XREP' constants hygiene (#506 M2)

**Date:** 2026-12-31
**Packet audited:** `research/506-s51-proofhygiene-unit-xrep-constants-20261231` tip `f93fc926d093b91a2b4948d6770c177f65c284ed` ("hygiene: UNIT/XREP constants (#506 M2)"), authored in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/repo` (read-only audit source; no git commands run there).
**Audit base:** `origin/optimal-noisy` at `6950bc2d8330e6d2e8afdcc24540fa6d97369f6a` (>= requested `7349a88855`).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h >= L >= 2`, common read length `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`). No closure claim for milestone 2.

## Verdict

**PASS.** The packet is a narrow hygiene note: it makes explicit the Lemma FR / XREP' rounding-denominator constants (loose and tight, as already stated/audited in sources) and records fail-closed propagation status for UNIT/XREP-R/XREP-RM. No mathematical claim is changed, no source note is changed, and no milestone-2 closure is claimed.

## Checks performed

1. **Packet contents / scope.** Commit `f93fc926d` adds only `docs/research/proof-hygiene-unit-constants-506.md` and `docs/research/verify_506_proof_hygiene_unit_constants.py` (2 files). No Lean files, no source-note edits, no policy/goal edits.
2. **Verifier run (packet).** Extracted the packet verifier from commit `f93fc926d` and ran it:
   - `python3 -I /tmp/opencode/verify_orig.py` -> `OK` (all checks passed; ends with `H.XRPRM.eps`, `OK`).
   - `python3 -I /tmp/opencode/verify_orig.py --mutate` -> exit 1, `MUTATION FAIL: D_M=4M+1 is not sufficient (boundary strict)`.
3. **Scope lock / overclaim.** Packet states M2-only scope, cites [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), and includes explicit Non-claims: no closure claim for milestone 2, no change to `D_M`/`eps'`/(R4)/any source theorem, no Lean proof, no claim tight `D_M=4M+2` propagated to XREP-R/XREP-RM, no claim Lemma UNIT Lean-assembled. No other noise rates, no general lower bound, no completion claim.
4. **Constants match cited sources.** Cross-checked against `origin/optimal-noisy` source notes:
   - `long-exact-repeat-proposer-506.md` Lemma FR / §4A / Corollary XR'-M / Remark: states loose `D_M = 4M(M-1)+2`, `eps' = 1/(D_M H) = 1/(50H)` at `M=4`, `c_XR' = 4 x 10^10`, `max Need' = 3.3043 x 10^10` at `(404,1,30)`, Corollary formula `c_XR'(M)=4 x 10^10 ((4M(M-1)+2)/50)^2` with `M=5: 1.076 x 10^11`, `M=8: 8.172 x 10^11`; also records R-XU-1 tight `D_M=4M+2` / growth-like-`M^2` note. Matches packet.
   - `xrep-unit-free-506-review.md` (R-XU-1): gives tight sufficient `D_M=4M+2` (`delta < 1/(4M+1)`, worst case `b=1`), necessity crossing `delta > 1/(4M-1)`, `D=18` full reconstructions / oracle sanity, `Need'` at `(404,1)` with `D=18` is `1.178 x 10^10` vs `3.304 x 10^10` at `D=50`, and warns "XREP-R (the periodic-run note) calibrates its condition (R4) to `eps' h <= 1/50`, so a change of `D` must be carried there." Matches packet (including the quoted warning attribution).
   - `periodic-run-counts-506.md`: imports `XREP'` with `eps' = 1/(50H)` and cites Lemma FR needing `eps' h <= 1/50 = 1/D_4`; parameters use `eps' = 1/(50H)`. Matches packet's "XREP-R inherits loose D_50 / fail-closed" row.
   - `medium-and-dominant-runs-506.md`: imports Lemma FR with `eps' = 1/(50H)`, parameters include `eps' = 1/(50H)`, Theorem RM states `c_RM = 6 x 10^10`, block failure `10 * 2^-12`, vote `2^-u`. Packet's "XREP-RM constants already explicit / residual structural" statement is consistent; residual pointer to `xreprm-remaining-506.md` is appropriate.
   - `lemma-unit-euler-506.md`: structural quotient-existence step only, no numeric constant, "no claim is made here about milestone 2 or milestone 3 completion." Matches packet's fail-closed UNIT row.
   - `xreprm-remaining-506.md`: residual decomposition, "No closure claim for milestone 2." Matches packet's residual pointer.
5. **Audit verifier.** Added `docs/research/verify_506_proof_hygiene_unit_constants_audit.py` (stdlib only). It rechecks the finite arithmetic claims (D_M formulas, Farey gap/nearest-other bounds for `M<=8`, sufficiency equivalence + worst case, necessity crossing, scaling, XR'-M arithmetic, `M4` tight/loose numbers) and confirms the cited source strings/values are present in the local `origin/optimal-noisy` source notes.

## Issues

None requiring correction. Minor note (non-blocking): the packet's tight `Need' = 1.178 x 10^10` at `D=18, (404,1)` is explicitly labeled as imported numerical from R-XU-1 and not recomputed by the packet verifier; the audit records this as imported/numerical, consistent with the packet.

## Non-claims

- No closure claim for milestone 2.
- No assertion that tight `D_M=4M+2` is propagated to XREP-R/XREP-RM.
- No Lean proof or Lean build.
- No change to any source theorem/note.

## Evidence

- Packet commit inspected: `f93fc926d` (2 files only).
- Packet verifier: `python3 -I /tmp/opencode/verify_orig.py` -> `OK`; `--mutate` -> exit 1.
- Audit verifier: `python3 -I docs/research/verify_506_proof_hygiene_unit_constants_audit.py` -> `OK`; `--mutate` -> exit 1.
- Source cross-checks: `long-exact-repeat-proposer-506.md`, `xrep-unit-free-506-review.md`, `lemma-unit-euler-506.md`, `periodic-run-counts-506.md`, `medium-and-dominant-runs-506.md`, `xreprm-remaining-506.md` on `origin/optimal-noisy`.

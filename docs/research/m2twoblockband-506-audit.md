# Audit: band two-block end-only placement note (#506, milestone 2)

Status: independent audit note (packet `research/506-s51-m2twoblockbandaudit-20261226`). 2026-12-27.

Target: `origin/research/506-s51-m2twoblockband-20261226` commit `971add4ff9a4cc6552be8432e2679e37fdc83461` ("Add band end-only two-block placement constraint note (#506)"), authored/committed as Otto Jung <otto.jung@vauplace.com> with `Co-authored-by: Iceman Free (OpenCode) <noreply@opencode.ai>`. The commit is one commit ahead of `origin/optimal-noisy` (`bea80ec25144`) and is merge-clean (ancestor).

Scope lock (read): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only, exactly `epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`, worst-case word-RAM `O(nL)`). No goal/rate/closure change.

Requested context read: `HANDOVER.md` (absent on `origin/optimal-noisy` and on the target commit), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), target note `docs/research/band-two-block-end-only-506.md` (on target branch), target verifier `docs/research/verify_506_band_two_block_end_only.py` (on target branch), and merged cited notes [two-block-certificates-506.md](two-block-certificates-506.md), [band-two-block-506.md](band-two-block-506.md) (both present on `origin/optimal-noisy`).

## What was checked

- The target note states only the placement-level end-regime affordability constraint for two-block certificates in the band `L < h < 2L`; no completeness/lower-bound/closure/milestone-completion claim is made (Section 3 non-claims are explicit). Scope lock is intact.
- Lemma EO / Corollary EO-band are logical consequences of imported Lemma B1 / Proposition REG ([band-two-block-506.md](band-two-block-506.md), [two-block-certificates-506.md](two-block-certificates-506.md)) and the two-block family definitions: in the band `H_0(h)=2L`, `Full(H_0)` is false, hence `D(H_0)=D_end={lambda}`; a valid two-block placement has `k < d <= lambda` and `s+d <= lambda`, so `d in D_end` iff `d=lambda` and then `s=0`. The formula `s+sigma_d(k)=[s,s+b_1) ∪ [s+d-b_2,s+d)` matches the imported definition.
- Proved-vs-checked distinction is labelled ([proved] for the logical consequence, [proved by finite enumeration; verifier [B],[C]] for the finite sanity check). No new theorem/closure claim.
- Verifier [A]-[C],[L] logic matches the stated finite checks: [A] checks `Full(2L)` false for `L=400..2000` and sampled larger `L` plus `H_0` band cases; [B] enumerates all valid `(s,d)` placements and confirms only `(0,lambda)` is in `D_end` with both-end-touching blocks; [C] contrasts a full regime (`H=8000`, all placements in `D_full`) with band scales (`H=2000,4000`, only end span). [L] resolves relative note links. `--mutate` flips checked claims and fails.
- Reproduced in a clean temp copy with cited linked notes present: `python3 -I verify_506_band_two_block_end_only.py` => `OK: 4 checks passed (A, B, C, L)`. `python3 -I verify_506_band_two_block_end_only.py --mutate` => exit 1, blocks A/B/C/L fail.
- `python3 scripts/check-research-docs.py` passes on the audit branch.
- Commit signature observed locally as `git log --format='%G? %GS'`: `U Otto Jung <otto.jung@vauplace.com>` (signed; trust not locally established in this environment).

## Finding (repair)

**R1 (concrete instance typo, note only; verifier already correct).** Section 2 states the band example right block as `[983,999)`, but for `L=1000, lambda=999, k=34, b_2=17, s=0, d=999` the formula gives `[s+d-b_2, s+d) = [982,999)` (length 17). The verifier asserts the correct value `(982, 999)`. Repair: change `[983,999)` to `[982,999)` in Section 2 of `docs/research/band-two-block-end-only-506.md` (on target branch).

No mathematical/closure/scope issue found.

## Verdict

**PASS with repairs (R1).** The placement-level end-regime constraint is stated precisely and the proof/finite check are correct modulo the R1 concrete-instance typo; proved-vs-finite-checked distinction is clear; no new theorem/closure claim; scope lock intact; verifier passes and `--mutate` fails; research-doc integrity check passes; merge-clean against `origin/optimal-noisy`.

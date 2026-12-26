# Audit: repaired row-constants-506 note/verifier (row 29) (#506)

Status: **independent audit note** (read-only review of the repaired target branch; not a proof; not Lean-checked).
Date: 2026-12-26.
Auditor packet: `research/506-s51-row29constrepairaudit-20261226` (based on `origin/optimal-noisy` at `e57703ea`).
Target under audit: `origin/research/506-s51-row29constrepair-20261226` at `92dd7a62` (tip), containing `87d92331` ("docs: explicit constants for session-44/45/46 rows and K_M (#506)") + `92dd7a62` ("docs: repair row-constants-506 audit wording/coverage nits (#506)"). Files: `docs/research/row-constants-506.md`, `docs/research/verify_506_row_constants.py`.
Original audit: `docs/research/row-constants-506-audit.md` at `91b38c2c` on `origin/optimal-noisy` — verdict **PASS with minor repairs**.

Scope lock (read and respected): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506 milestone 2, exactly `epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre, unknown length `h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`, worst-case word-RAM `O(nL)` for `n>=1`). No other noise rates, no general lower-bound claim, no milestone completion claim.

## Inputs read

- `docs/research/joint-input-linear-goal-506.md` (scope lock).
- Original audit: `docs/research/row-constants-506-audit.md` (`91b38c2c`).
- Target note/verifier: `docs/research/row-constants-506.md`, `docs/research/verify_506_row_constants.py` (from `92dd7a62`).
- Diff `87d92331..92dd7a62` (repair commit).
- Cited source notes (present on base): `separated-length-certificate-506.md`, `bounded-ambiguity-length-certificate-506.md`, `gap-elimination-markers-506.md`, `tournament-bgl-506.md`, `list-completeness-map-506.md`, `composition3-promise-506.md`.
- `HANDOVER.md` was not present on this worktree/base (no handover file found).

## Checks performed

1. **Diff / scope:** `87d92331..92dd7a62` touches only the two target files (`row-constants-506.md`, `verify_506_row_constants.py`), 24 insertions / 8 deletions. No theorem/leaf labels changed, no scope-lock fields changed, no closure claim added.
2. **Verifier (target `92dd7a62`):** `python3 -I /tmp/opencode/row29audit/verify_506_row_constants.py` -> `OK: 768168 checks passed (A separated  B bounded-ambiguity  C markers  D K_M/Lemma-M  E sanity)`.
3. **Mutation:** `python3 -I /tmp/opencode/row29audit/verify_506_row_constants.py --mutate` -> `MUTATION OK: 5/5 mutations detected` (exit 1 as designed).
4. **Research-doc integrity:** `python3 scripts/check-research-docs.py` passed on base worktree (`origin/optimal-noisy`, `e57703ea`): `research documentation integrity checks passed`. Also passed in a detached temp worktree at `92dd7a62`.
5. **Merge-cleanliness:** target branch is based on `7e79ee4f` and is 2 commits ahead of that base; `origin/optimal-noisy` is 5 commits ahead of the same base (`e57703ea`, `550f8b71`, `3c5ee40b`, `b3985eb4`, `8bf443ae` on the optimal-noisy side). `92dd7a62` is **not** an ancestor of `origin/optimal-noisy` and the branches have diverged from `7e79ee4f`. Merge-prep/rebase onto current `origin/optimal-noisy` is needed before integration (content conflict risk is low because the target touches only the two row-constants files, but it is not merge-clean as-is).
6. **Repair audit (the three requested items):** see below.
7. **Algebraic sanity check (independent):** the analytic C-bound uses `log2(L) <= 2*sqrt(L)` (equivalently `ln t <= t ln 2` for `t=sqrt(L)`, which holds since `ln t <= t/e <= t*ln 2`); then `J <= 2*log2(L)+6 <= 4*sqrt(L)+6` and `J*(J+15)/2 <= (4*sqrt(L)+6)(4*sqrt(L)+21)/2 = 8*L + 54*sqrt(L) + 63 <= 128*L` for `L>=1` (since `120*L - 54*sqrt(L) - 63 >= 3` at `L=1` and increasing). `J <= 3L` follows by direct check for `L=2..5` and by `2*log2(L)+6 <= 3L` for `L>=6` (checked at `L=6` and monotone thereafter). This matches the repaired note and the verifier's analytic witnesses.

## Minor repairs from 91b38c2c — disposition

### 1. Verifier [C] universal wording/coverage — ADDRESSED

Original issue: note claimed `J <= 3L` and `J*(J+15)/2 <= 128*L` were "checked in verifier [C]" but verifier [C] checked only `L=2..500`.

Repair: the note now states "Verifier [C] checks both inequalities by direct computation for `L=2..20000`. For all `L>=2` they also follow analytically: `J <= 2*log2(L)+6`, `log2(L) <= 2*sqrt(L)`, hence `J*(J+15)/2 <= (4*sqrt(L)+6)(4*sqrt(L)+21)/2 = 8*L + 54*sqrt(L) + 63 <= 128*L`; and `J <= 3L` holds by direct check for `L=2..5` and by `2*log2(L)+6 <= 3L` for `L>=6`." Verifier [C] now loops `L=2..20000` and also checks the analytic witness inequalities (`log2(L) <= 2*sqrt(L)`, `J <= 4*sqrt(L)+6`, quadratic bound, and `2*log2(L)+6 <= 3L` for `L>=6`). The Section 6 verifier description is updated accordingly. This is correct and covers the universal claim (finite large-range check + explicit analytic argument).

### 2. Section 5 `<= 8*h^4` wording — ADDRESSED

Original issue: "the actual modular-operation coefficient is `<= 8`" was ambiguous.

Repair: note now reads "the checked ratio is `<= 8*h^4` for `h >= 5`, `<= 3*h^4` for `h >= 100`, and `~2.16*h^4` at `h = 20000`" and later "the actual modular-operation count is `<= 8*h^4` for `h>=5` (and `<= 3*h^4` for `h>=100`, checked to `h=20000`)". No ambiguous bare `<= 8` remains.

### 3. Lemma-M universality phrasing — ADDRESSED

Original issue: `h>20000` extension could be read as a standalone new asymptotic proof.

Repair: note now states "The extension to `h > 20000` is finite check to 20000 + cited asymptotic shape from tournament-bgl (Rosser-Schoenfeld), not a standalone new asymptotic proof in this note." The K_M line also says "(finite-checked to `h=20000`, asymptotic shape cited from tournament-bgl)". The Result/ledger line repeats the same labeling. This is explicit and appropriately scoped.

## Additional consistency fixes in repair commit (observed)

- Section 6 stale typo fixed: `225837058` -> `225869826` (matches Section 4 total and verifier) and `J*(8+J)` -> `J*(J+15)/2` (matches the actual sum formula `sum_{j=0}^{J-1}(t+j+8)=J*u + J*(J+15)/2`). Both correct.

## No-math-regression check

- The mathematical constants/bounds are unchanged: separated `873814*L^3*u`, bounded-ambiguity table, gap-marker `225869826*L^3*u`, Lemma-M `N_mod(h) <= 33*h^4` (checked to 20000), `<=8*h^4` for `h>=5`, `<=3*h^4` for `h>=100`. The repair only clarifies wording/coverage and fixes stale text typos.
- No new theorem claim, no milestone-2 claim, no other noise rate, no general lower-bound claim.
- Scope lock remains explicit and unchanged.

## Verdict

**PASS** (the three minor repairs from `91b38c2c` are addressed; no mathematical regression found; no closure claim). Merge-prep/rebase onto current `origin/optimal-noisy` is required before integration because the target branch is based on `7e79ee4f` and diverged from `e57703ea`.

## Ledger

- Question: Are the three minor repairs from the original row-constants audit (`91b38c2c`, PASS with minor repairs) correctly addressed on `origin/research/506-s51-row29constrepair-20261226` (`92dd7a62`), with no math regression and no scope/closure overclaim?
- Result: Yes. Verifier [C] now has direct `L=2..20000` coverage plus an explicit analytic universal bound (`log2(L)<=2*sqrt(L)` argument); Section 5 uses unambiguous `<=8*h^4` / `<=3*h^4` count wording; Lemma-M `h>20000` extension is explicitly labeled as finite-check-to-20000 + cited Rosser-Schoenfeld asymptotic shape from tournament-bgl (not a standalone new asymptotic proof). Extra stale Section 6 typos (`225837058`, `J*(8+J)`) are fixed consistently.
- Epistemic class: audit/review judgment grounded in diff inspection, original-audit comparison, independent algebraic sanity check of the analytic bound, and executed finite verifiers (not Lean-checked; not a new proof of the source notes).
- Assumptions: cited source notes remain the intended references; original audit `91b38c2c` correctly identified the minor issues; X5(2)/c_B and word-RAM model as in cited notes.
- Evidence: `git diff 87d92331..92dd7a62`; `python3 -I /tmp/opencode/row29audit/verify_506_row_constants.py` (`OK: 768168 checks passed`); `--mutate` (`MUTATION OK: 5/5 mutations detected`); `python3 scripts/check-research-docs.py` on base and on temp worktree at `92dd7a62` (pass); merge-base/divergence check (`7e79ee4f` base, target not ancestor of `e57703ea`).
- Failed approaches: none (audit-only packet; no code/math repair applied).
- Recommended next packet: rebase/merge-prep `origin/research/506-s51-row29constrepair-20261226` onto current `origin/optimal-noisy` (resolve only trivial base drift if any; no math changes), then integrate as proof-hygiene row-29 constants.
- Branch / commit: `research/506-s51-row29constrepairaudit-20261226` / (this commit).

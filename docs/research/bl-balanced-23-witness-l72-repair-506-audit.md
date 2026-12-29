# Audit: `B = L` balanced `(2,3)` transposition witness at `L>=72` repair (milestone 2, exactly `epsilon = 1/20`)

Status: **independent audit note (PASS; not Lean-checked; no milestone 2 closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-balanced-23-witness-l72-repair-audit-20261229`, based on target `research/506-s51-bl-balanced-23-witness-l72-repair-20261229` @ `9c72dd00a786399448cb2b28903fc03b28ca0edc`. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly `epsilon = 1/20`, `B=L`, primitive circular singleton own-length `L`-spectrum fibre, unknown length `h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8`, worst-case word-RAM `O(nL)` for `n>=1`).

## 0. Audited target

- Target branch/commit: `research/506-s51-bl-balanced-23-witness-l72-repair-20261229` @ `9c72dd00a786399448cb2b28903fc03b28ca0edc` ("Repair balanced (2,3) L>=72 witness verifier mutation (R-001) (#506)").
- Source-under-repair context (per repair note): `research/506-s51-bl-balanced-23-witness-l72-20261229` @ `477ab6d8d7eeccd7e91f0beb6bbe4c3a18e7b93d`; prior audit `bl-balanced-23-witness-l72-506-audit.md` (commit `89206b5c2008a0d28af2ca2a9b9f22965fa2a5eb`, PASS with repairs R-001/R-002).
- Files changed by repair: `docs/research/bl-balanced-23-witness-l72-506.md`, `docs/research/bl-balanced-23-witness-l72-506-repair.md`, `docs/research/verify_506_bl_balanced_23_witness_l72.py`.

## 1. Checklist

| Check | Result | Evidence |
|---|---|---|
| Target commit is `9c72dd0...` | PASS | `git rev-parse FETCH_HEAD` = `9c72dd00a786399448cb2b28903fc03b28ca0edc`; audit branch based on FETCH_HEAD. |
| Verifier runs | PASS | `python3 -I docs/research/verify_506_bl_balanced_23_witness_l72.py` -> `OK (1692 checks)`, exit 0. |
| Mutation supported and meaningful | PASS | `python3 -I docs/research/verify_506_bl_balanced_23_witness_l72.py --mutate` -> `MUTATION FAIL (1 bad cases): wrong D_S<=4 screen rejected a real D_S==5 (2,3) witness (W72-14 S)`, exit 1 (expected). |
| Research-doc integrity | PASS | `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`. |
| R-001 fixed (mutation wired to real screen path) | PASS | `screened_23_hits_for_S` now takes `ds_guard=5` (proved value) and uses it in both prefilter (`4 <= Dlist[delta] <= ds_guard`) and delta loop (`if DS > ds_guard: continue`). `--mutate` runs the real function on W72-14 `S = A + C^18 + A^17 + G^18 + T^18` (D_S(1)==5): real `ds_guard=5` finds `(2,3)` hits, mutated `ds_guard=4` rejects them; exits 1 with the documented message. This replaces the old tautological hardcoded comparison (`DS<=6` admitted) that never exercised the screen. |
| R-002 fixed (wording clarified) | PASS | Note now states: 5-run generator enumerates the family while the B search caps it as recorded by the verifier; `(2,2)` `D_S(2)=4` family is deterministic-seed RNG-sampled. Matches code: `gen_5run_balanced` enumerates/dedupes the full 5-run family (B takes `uniq5[:120]`), `gen_2plus2_balanced` is RNG-sampled with deterministic seed. |
| No old tautological mutation text remains | PASS | No `D_S<=6` / `wrong D_S<=6` string in the three changed files. |
| No new mathematical/closure claim introduced | PASS | Repair note states "No mathematical claim changed"; main note remains explicit finite witnesses + finite screened search evidence, "not Lean-checked; no milestone 2 closure claim"; no non-`SEP*` witness claimed. |
| Scope lock respected (epsilon=1/20 only) | PASS | Both notes cite scope lock and state exactly `epsilon=1/20`, `B=L`, primitive circular singleton own-length `L`-spectrum fibre, unknown length, branching allowed, O(nL) target context; no other noise rates / no general lower bound / no milestone completion claim. |
| Evidence/wording consistency | PASS | W72-05/W72-14 witnesses, counts (`(0,0,5):417`, `(1,1,4):15`, 432 structured hits, 272 per extended range row), max beta `0.105062732281...`, and mutation message match verifier output. |

## 2. Verdict

**PASS.** R-001 and R-002 are fixed. The mutation now exercises the real `screened_23_hits_for_S` path and catches the intended wrong guard (`ds_guard=4` dropping a real `D_S==5` witness). The 5-run cap / `(2,2)` sampled wording is clarified and matches the code. No new errors found. No closure claim and no scope-lock violation.

## 3. Repairs

None (no new R-IDs). Prior R-001/R-002 are resolved by commit `9c72dd0`.

## 4. Ledger

**Question:** Independent audit of repair commit `9c72dd00a786399448cb2b28903fc03b28ca0edc` for the balanced `(2,3)` `L>=72` witness packet (R-001/R-002 repair).

**Result:** PASS. Verifier `OK (1692 checks)`, mutation exits 1 with the documented real-screen failure message, research-doc checks pass. R-001 fixed (mutation wired to real `screened_23_hits_for_S` with `ds_guard` parameter; wrong `ds_guard=4` rejects real W72-14 `D_S==5` witness). R-002 fixed (5-run family enumerated then capped by B search as recorded; `(2,2)` family deterministic-seed RNG-sampled). No new errors, no closure claim, scope lock `epsilon=1/20` respected.

**Epistemic class:** audit of verifier/wording repair; underlying claim remains explicit finite witnesses + finite screened search evidence (not Lean-checked).

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly `epsilon=1/20`; `B=L>=4`, `4|L`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`; branching allowed.

**Evidence:** `python3 -I docs/research/verify_506_bl_balanced_23_witness_l72.py` (`OK (1692 checks)`, exit 0); `python3 -I docs/research/verify_506_bl_balanced_23_witness_l72.py --mutate` (`MUTATION FAIL (1 bad cases): wrong D_S<=4 screen rejected a real D_S==5 (2,3) witness (W72-14 S)`, exit 1); `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`); source inspection of commit `9c72dd0` diff.

**Failed approaches:** none.

**Recommended next packet:** as in source note (larger D4/D5 constructive search / multi-cycle decompositions / other `(e1,e2)` families), keeping O1 residual obligations explicit.

**Branch:** `research/506-s51-bl-balanced-23-witness-l72-repair-audit-20261229`
**Commit:** (this audit commit)

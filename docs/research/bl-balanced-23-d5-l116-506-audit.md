# Audit: `B = L` balanced `(2,3)` targeted D=5 `(0,0,5)` witness search at `L=116` (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS with repairs).** Session 51, 2026-12-30,
branch `research/506-s51-bl-balanced-23-d5-l116-audit-20261229`, based on target
commit `d3c1526eb3b3ffc6bfeec48418d94ac0a08733ce`
(`research/506-s51-bl-balanced-23-d5-l116-20261229`). Audited artifacts:
[bl-balanced-23-d5-l116-506.md](bl-balanced-23-d5-l116-506.md) and
[verify_506_bl_balanced_23_d5_l116.py](verify_506_bl_balanced_23_d5_l116.py).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Commands run

- `python3 -I docs/research/verify_506_bl_balanced_23_d5_l116.py` -> `OK (2640 checks)` (target commit).
- `python3 -I docs/research/verify_506_bl_balanced_23_d5_l116.py --mutate` -> `FAIL: mutated sentinel (forced failure)`, exit 1 (target commit).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed` (target commit).
- After repairs (this audit branch): `python3 -I docs/research/verify_506_bl_balanced_23_d5_l116.py` -> `OK (15833 checks)`.
- After repairs: `python3 -I docs/research/verify_506_bl_balanced_23_d5_l116.py --mutate` -> `FAIL: mutated sentinel (forced failure)`, exit 1.
- After repairs: `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## 1. Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit / branch setup | PASS | Audited `d3c1526...` on an audit branch based on `FETCH_HEAD` of `research/506-s51-bl-balanced-23-d5-l116-20261229`. |
| Scope lock `epsilon=1/20` | PASS | Explicitly stated in title/status/body/ledger; no other rates. |
| No false nonexistence/closure claim | PASS | Status/sections 3-4/ledger say "no non-`SEP*` witness in range" / "No nonexistence claim..." / "No exhaustive coverage..." / "no ... closure claim". |
| O1/`L_cp` / residual-menu caveat | PASS | Section 4 states a found witness would still require O1/`L_cp` and residual-menu obligations before any residual-membership claim; also excludes O1/residual-menu/milestone-2 closure. |
| Model / conventions match scope lock | PASS | `L=116` (`4|L`), `B=L`, balanced equal-composition primitive circular length-`L` words, singleton own-length `L`-spectrum fibre, unknown length to estimator not used as a claim, `n` iid uniform-start oriented reads framing not overclaimed. |
| `(0,0,5)` characterization used correctly | PASS | Verifier checks cross-match formula and structure `(0,0,5)` on L=60 known example and random 2-swaps (`e_delta` formula + structure sanity, 390 checks in target; preserved after repair). |
| `delta=58` (`m=2`) even-D obstruction | PASS | Algebraic 2-cycle 0/2-change check and 200 random balanced-primitive sanity checks; D=5 impossible. |
| `delta=4` (`d=4,m=29`) obstruction | PASS with repair | (5)-pattern constant-cycle count is a correct specific proof (64 assignments -> permutation of `(0,0,0,29)` or negative). (3,2)-pattern 2-letter remainder count is correct for `m=29`. The stated reason "needs 3 distinct cyclic boundary values" was misleading and the verifier only sanity-checked `m'=3..6`, not the actual `m'=29`. Repaired to the general 2-letter cyclic-change parity argument and added parity checks (exhaustive `m'=2..12`, random sample `m'=29`). |
| `delta=29` (`d=29,m=4`) search ranges/claims | PASS with repair | Target-commit verifier produced 400 realizations / 400 `(0,0,5)` candidates / 0 non-`SEP*` with reported beta min/max in a narrow range near `0.106785559889...`. Note overclaimed "exhaustive 3/2-change cycle lists" for the search; code enumerates the full `m=4` lists (96 3-change, 72 2-change) but samples 60/60 plus 40 pair choices and <=10 constant assignments. Repaired note/verifier wording; added explicit count/beta-range assertions in verifier. |
| Small-d sampled constructions (`delta=4,2,1`) | PASS | Reported as sampled outcomes (0 realizations) with `delta=4` impossibility separately proved; no impossibility claim for `delta=2,1`. |
| Random any-delta D=5 search | PASS | 1500 random balanced-primitive `g`'s, all deltas tested for `D_g(delta)==5`, direct `(0,0,5)` formula applied on hits; 0 hits / 0 candidates. Sampled, not exhaustive. |
| No false closure / no overclaim from sampled zeros | PASS | Zeros are reported as sampled/search outcomes except the proved `delta=58`/`delta=4` obstructions. |
| Verifier integrity / mutation | PASS | Deterministic stdlib-only verifier; `--mutate` exits 1 with sentinel. |
| Research-doc integrity check | PASS | `python3 scripts/check-research-docs.py` passed before and after repairs. |

## 2. Repairs

- **R-001 (search-range accuracy).** The note claimed "exhaustive 3/2-change cycle lists" for the `delta=29` (`d=29,m=4`) search. The verifier enumerates the full `m=4` 3/2-change cycle lists (96 and 72) but samples them down to 60/60 and also samples pair/constant assignments. Repaired the note and verifier comments/labels to say "enumerated 3/2-change cycle lists for `m=4`, sampled cycle choices / pair / constant assignments" and recorded the concrete sample sizes. Added verifier assertions for the observed 400/400 counts and beta range.
- **R-002 (obstruction argument/evidence precision).** The `delta=4` `(3,2)` case was described as "3 distinct cyclic boundary values..." with only a small-`m'` (`3..6`) sanity check, which does not by itself cover the actual `m'=29`. Repaired to the general 2-letter cyclic-change parity argument (changes alternate on a 2-letter alphabet, hence even count, hence not 3 for any cycle length). Added verifier checks: exhaustive parity check for 2-letter cycles `m'=2..12` and a deterministic random sample for `m'=29` (5000 samples), while retaining the small-`m` 3-change/>=3-letter sanity check.
- **R-003 (reported-value precision).** The note reported identical truncated min/max beta strings for the 400 `delta=29` candidates. Repaired to report the actual narrow min/max values (they agree to ~29 decimal digits but are not identical) and added verifier beta-range checks/output.

## 3. Verdict

**PASS with repairs.** The target commit's computational claims that were checked
reproduced (`OK (2640 checks)`, mutate fails, docs check passes). The result
remains negative and range-limited: no non-`SEP*` balanced `(2,3)` witness in
the searched range, no nonexistence/closure claim, and the O1/`L_cp` /
residual-menu caveat is present. Repairs R-001..R-003 correct over-strong
search-range wording, tighten the `delta=4` parity argument/evidence, and make
the reported beta range precise.

## 4. Ledger

**Question:** Independent audit of
`research/506-s51-bl-balanced-23-d5-l116-20261229` at `d3c1526...`
(`bl-balanced-23-d5-l116-506.md` + `verify_506_bl_balanced_23_d5_l116.py`).

**Result:** PASS with repairs (R-001..R-003). Reproduced target verifier
(`OK (2640 checks)`), mutate failure, and research-doc integrity check.
Confirmed scope lock (`epsilon=1/20`), no nonexistence/closure claim, and
O1/`L_cp`/residual-menu caveat. Repaired sampled-cycle-list wording for the
`delta=29` search, strengthened/stated the `delta=4` 2-letter parity argument,
and made the reported beta range precise. Repaired verifier passes with
`OK (15833 checks)`.

**Epistemic class:** audit of a finite explicit/sampled search note plus
proved small obstruction/count arguments. No new witness/nonexistence/closure
claim.

**Assumptions:** scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`;
`B=L=116`; balanced equal-composition primitive pairs; imported 23struct/D5-direct
characterizations as used by the note/verifier.

**Evidence:** commands in section 0; repaired verifier
[verify_506_bl_balanced_23_d5_l116.py](verify_506_bl_balanced_23_d5_l116.py)
(`OK (15833 checks)`); `--mutate` fails.

**Failed approaches / not attempted:** no exhaustive `L=116` D=5 coverage; no
new witness search beyond the target script; no Lean formalization; no O1/`L_cp`
or residual-menu argument.

**Recommended next packet:** [judgement] widen D=5 direct `(0,0,5)` search to
other `L=116` deltas/cycle structures (especially unsampled `d=1,2` cycle
choices) or attempt an algebraic obstruction for cross-match `(0,0,5)` under the
balanced/full-profile constraints.

**Branch:** `research/506-s51-bl-balanced-23-d5-l116-audit-20261229`
**Commit:** (this commit)

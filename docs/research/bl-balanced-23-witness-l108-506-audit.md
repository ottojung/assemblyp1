# Audit: `B = L` balanced `(2,3)` targeted D4/D5 witness search at `L=108`

**Audit target (packet):** `research/506-s51-bl-balanced-23-witness-l108-20261229`
at commit `87e2387c14b8f587c86d370384cc105b8a405d0b` ("Add L=108 balanced
(2,3) D4/D5 witness search (#506)").
**Audit branch:** `research/506-s51-bl-balanced-23-witness-l108-audit-20261229`
(based on the target commit; this audit adds the audit note and applies
R-001 to the note text).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2 only: exactly `epsilon = 1/20`, primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`,
branching allowed, `n` iid uniform-start oriented reads of common length `L`,
estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`). No other noise
rates, no general lower bound, no closure claim.

## Files audited

- `docs/research/bl-balanced-23-witness-l108-506.md`
- `docs/research/verify_506_bl_balanced_23_witness_l108.py`

## Verifier run (this audit)

- `python3 -I docs/research/verify_506_bl_balanced_23_witness_l108.py`
  -> `OK (115 checks)` (exit 0). Reported rows match the note:
  `delta=36,m=3` `(4)/(2,2)/(5)/(3,2)` realizations `0/815/0/0`, all `(2,3)=0`;
  `delta=27,m=4` `0/0/0/0`; `delta=18,m=6` `0/60/0/0`; `delta=12,m=9` `0/207/0/0`;
  `delta=9,m=12` `(4)` `47/188/0`, `(2,2)` `0/0/0`, `(5)` `10/10/0`, `(3,2)` `16/16/0`.
  Random `L=108`: `g=2000 D4hits=0 D5hits=0 (2,3)=0 nonSEP*=0`.
- `python3 -I docs/research/verify_506_bl_balanced_23_witness_l108.py --mutate`
  -> `FAIL: mutated sentinel (forced failure)` (exit 1).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## Checklist

| # | Check | Result | Notes |
|---|---|---|---|
| 1 | Target commit / branch setup | PASS | `87e2387c14b8f587c86d370384cc105b8a405d0b` fetched and verified; audit branch based on `FETCH_HEAD`. |
| 2 | Scope lock `epsilon=1/20` explicit | PASS | Stated in title/body/status/assumptions/ledger; references `joint-input-linear-goal-506.md`. |
| 3 | No false nonexistence/closure claim | PASS | Status/§3/Ledger explicitly say "no nonexistence/closure", "no ... milestone-2 closure claim", "not Lean-checked". |
| 4 | O1/`L_cp` caveat present | PASS | §3 states "A found witness would still require O1/`L_cp` and residual-menu obligations before any residual-membership claim." |
| 5 | Search ranges/claims match verifier | PASS | Deltas `36,27,18,12,9` (m=`3,4,6,9,12`) and patterns `(4),(2,2),(5),(3,2)` match code; printed counts match note table exactly. Random search is `2000` balanced primitive `g`'s, all deltas with `D_g(delta) in {4,5}` tested. |
| 6 | D4/D5 realization formula sanity | PASS | `check_B_formula` cross-checks the `e_delta = (D-2)+[cross1]+[cross2]` formula against actual `mm(rot(g,delta),S)` on random/constructed cases and checks structure `(0,0,5)`/`(1,1,4)` on `e_delta==3` hits; concrete D5 sanity in `check_E`. (Coverage is small but nonzero: 13 formula checks reported; not a correctness failure.) |
| 7 | Reported candidate structures/betas/prefixes spot-checked | PASS | Independent spot check (same deterministic construction seeds, imported verifier functions) reproduced `delta=9 (4)`: 47 realizations / 188 candidates / struct `(1,1,4)` / beta `~0.1050666` / prefix `[2,3,6,7,10,11,11,11,...]`; `(5)`: 10/10 / `(0,0,5)` / beta `0.1045775..0.1050666`; `(3,2)`: 16/16 / `(0,0,5)` / beta `~0.1045662` / prefix `[2,3,7,8,12,13,15,16,...]`. All `SEP*` (below `0.40`). |
| 8 | "Sampled / no exhaustive coverage" caveat | PASS | §1/§2/§3/Ledger clearly mark cycle constructions and random search as sampled / not exhaustive; no all-delta/all-realization claim. |
| 9 | Zero-realization rows not overclaimed as impossibility | PASS | Note states "zero-realization rows are sampled-construction outcomes..." except the `delta=27,m=4` balance/count obstruction which is explained as consistent with 0 realizations. See R-001. |
| 10 | No other-noise / no general-LB / no `L_cp` closure claims | PASS | §3 disclaims other noise rates, general lower bound, C-e2/BAL-BL-SEP/O1/residual-menu/milestone-2 closure, and any Lean-checked statement. |
| 11 | `--mutate` fails | PASS | Exit 1 with explicit sentinel. |
| 12 | `check-research-docs.py` passes | PASS | Exit 0. |

## Repairs

- **R-001 (applied, note text only):** corrected the `delta=27 (m=4), (4)`-pattern
  balance/count obstruction aside. The original text gave an illustrative tuple
  `(3,1,0,0)` that does not satisfy the stated `27 mod 4 = 3` residue condition
  (and would not be realizable for this reason either: required per-cycle
  letter counts are `c_i = 27-4*k_i ≡ 3 mod 4`, so only `3` is possible but four
  3's sum to 12, not 4). The obstruction conclusion and the observed 0
  realizations were already correct; only the parenthetical example was wrong.
  No numerical results, verifier behavior, or claim strength changed.

## Residual audit notes (non-blocking)

- The verifier enforces the core claims (no non-`SEP*` candidate in the searched
  range, D4/D5 formula sanity, concrete sanity, mutation guard) but does not pin
  the note's reported beta/profile-prefix examples; this audit reproduced them by
  spot check.
- `check_B_formula` reports 13 formula checks (above its `>=10` floor). Coverage
  is thin but real; C/E provide additional formula/structure coverage.
- "D4/D5 hits" in the random search count delta-hits with `D_g(delta) in {4,5}`,
  not `(2,3)` candidates; the note/table are consistent with this.

## Verdict

**PASS with repairs (R-001).**

The audited note is within the #506 milestone-2 scope lock (`epsilon=1/20`
only), reports a bounded sampled/exactly-specified search, contains no
nonexistence/closure/O1/`L_cp`/other-noise/general-LB claim, and its reported
counts match the deterministic verifier output. The only repair is a wrong
illustrative tuple in an explanatory aside (R-001), which does not affect the
result.

## Ledger

- **Question:** Is the L=108 balanced `(2,3)` D4/D5 witness-search note
  (`87e2387c...`) within scope and supported by its verifier, with no false
  closure/nonexistence/O1-L_cp claim?
- **Result:** PASS with repairs (R-001). Verifier `OK (115 checks)`, mutate
  exit 1, docs check pass; reported table/counts reproduced; one misleading
  obstruction-example tuple corrected in note text.
- **Epistemic class:** audit of a finite explicit/sampled search note; no new
  mathematical claim, no Lean, no closure.
- **Assumptions:** scope lock in `joint-input-linear-goal-506.md`; `epsilon=1/20`;
  `B=L=108`; balanced equal-composition primitive pairs; 23struct/D4/D5
  formulas as imported by the note.
- **Evidence:** verifier run (`OK (115 checks)`), `--mutate` fail (exit 1),
  `check-research-docs.py` pass, line-by-line claim check, independent
  spot-check of reported beta/prefix examples.
- **Failed approaches:** none (audit packet).
- **Recommended next packet:** per target note: widen direct D4/D5 construction
  coverage at `L=108` to other deltas (`d=1,2,3,4,6` cycle partitions) and/or
  attempt an algebraic obstruction for `(1,1,4)/(0,0,5)` under balanced full
  profile constraints; keep O1/`L_cp` / residual-menu caveat explicit.
- **Branch / commit:** `research/506-s51-bl-balanced-23-witness-l108-audit-20261229`
  / (this audit commit).

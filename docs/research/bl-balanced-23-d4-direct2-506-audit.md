# Audit: `bl-balanced-23-d4-direct2-506.md` / `verify_506_bl_balanced_23_d4_direct2.py`

Target commit: `e2689eb2c38db77669751b1eb1381f9a745182ff` (`research/506-s51-bl-balanced-23-d4-direct2-20261229`).
Audit branch: `research/506-s51-bl-balanced-23-d4-direct2-audit-20261229` (based on target commit).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon=1/20`).

## Checklist

- [x] Target commit fetched and verified as `e2689eb2c38db77669751b1eb1381f9a745182ff`.
- [x] Audit branch based on target branch (`FETCH_HEAD`).
- [x] `python3 -I docs/research/verify_506_bl_balanced_23_d4_direct2.py` run: `OK (146 checks)` (exit 0). Output matches note numbers (see Evidence).
- [x] `python3 -I docs/research/verify_506_bl_balanced_23_d4_direct2.py --mutate` exits 1 with `FAIL: mutated sentinel (forced failure)` (sentinel mutation; not a logic mutation).
- [x] `python3 scripts/check-research-docs.py` passes.
- [x] Scope lock respected: exactly `epsilon=1/20`, `B=L`, `L>=60` (searched `L in {60,72,84}` as stated), primitive circular balanced singleton own-length `L`-spectrum fibre, unknown length `h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`. No other noise rates. No runtime/closure claim made.
- [x] No closure claim: note repeatedly states "no nonexistence/closure claim", "not a proof of SEP* or of nonexistence", "No ... C-e2 / BAL-BL-SEP / O1 / residual-menu / milestone-2 closure claim".
- [x] O1/`L_cp` caveat present: "A found witness would still require O1/`L_cp` and residual-menu obligations before any residual-membership claim." Also exclusion list includes `O1 / residual-menu / milestone-2 closure`.
- [x] Construction/claims reviewed against code and spot-checked independently.

## Findings / repairs

- **R-001 (note, factual, applied in this audit commit):** Section 1 / summary stated for `L=60` that `(2,2)` is "feasible for `d in {2,4,6,10,12,30}` and impossible for `d in {1,3,5,15,20,60}`". Independent balance-count recomputation shows `d=20` is **feasible** (example: `d=20, m=3, c=(4,4,5,5), rem=(3,3,0,0)`, decomposable as two 2-run contributions `(1,2,0,0)+(2,1,0,0)` on pair `(A,C)`). Corrected to feasible `d={2,4,6,10,12,20,30}` / impossible `d={1,3,5,15,60}`. This does not affect the searched families (delta=2,6 were searched; delta=20 was not) and does not create a closure claim.
- **R-002 (verifier, minor coverage gap):** `check_balance_feasibility()` exhaustively checks the `(4)` pattern over all deltas for `L=60,72` but spot-checks only `d=2,4,1` for `(2,2)` at `L=60` and does not encode the full expected `(2,2)` feasible/infeasible `d` set. This allowed R-001 to slip through.
- **R-003 (verifier, code quality, not repaired):** duplicate dead-code definitions exist (`is_23_nonsep_candidate`, `balance_feasible_4pattern`, `balance_feasible_22pattern`, `check_balance_feasibility`, `enumerate_4cycle_balanced` each appear twice; the second `enumerate_4cycle_balanced` overrides the first and is the one executed). No observed correctness impact.
- **R-004 (verifier, limitation, not repaired):** `--mutate` is a sentinel-only mutation (hardcoded immediate failure), not a logic mutation of the search/feasibility code. The note describes it accurately.

## Independent checks

- Balance-feasibility for `(4)` pattern independently confirmed for all deltas at `L=60,72`: feasible only for `d=gcd(L,delta) in {1,5}` at `L=60` and `{1,9}` at `L=72` (matches note and verifier [A]).
- `(2,2)` feasibility independently computed: `L=60` feasible `d={2,4,6,10,12,20,30}`; `L=72` feasible `d={2,4,6,8,12,18,24,36}`. Confirms R-001.

## Evidence

- `python3 -I docs/research/verify_506_bl_balanced_23_d4_direct2.py`: `OK (146 checks)` (exit 0).
  - B `delta=1,L=60`: g_tested=24, pairs=288, e2=0 e3=192 e4=96, (1,1,4)=96, (2,3)=96, nonSEP*=0, best_beta~0.1050627.
  - C `delta=1,L=72`: g_tested=24, pairs=288, e2=0 e3=192 e4=96, (1,1,4)=96, (2,3)=96, nonSEP*=0, best_beta~0.1050627.
  - D `delta=5,L=60`: g_tested=2880, pairs=34560, e2=0 e3=23040 e4=11520, (1,1,4)=11520, (2,3)=11520, nonSEP*=0, best_beta~0.1050666.
  - E `delta=2,L=60 (2,2)`: g_tested=5400, pairs=64800, e2=21600 e3=0 e4=43200, (1,1,4)=0.
  - F `delta=6,L=60 (2,2)`: g_tested=216000, pairs=2592000, e2=864000 e3=0 e4=1728000, (1,1,4)=0.
  - G `delta=2,L=72 (2,2)`: g_tested=7776, pairs=93312, e2=31104 e3=0 e4=62208, (1,1,4)=0.
  - H `L=72,delta=3`: (4) infeasible, (2,2) infeasible.
  - I `L=72,delta=6 (2,2)`: capped 200000 generated / 25920 tested after dedup/balance/primitive, e2=103680 e3=0 e4=207360, (1,1,4)=0.
  - J random D=4 any-delta: L=60/72/84 tested_prim=4000 each, D4_hits=0.
  - K sanity: change_set=[28,29,58,59], e2=4 e3=0 e4=8, struct_114=0.
  - SUMMARY: g_tested=258024 pairs=3096288 (1,1,4)=11712 (2,3)=11712 nonSEP*=0 best_beta=0.10506658561863775700341116713298797854124341819790797421677608507868699130932786.
- `python3 -I docs/research/verify_506_bl_balanced_23_d4_direct2.py --mutate`: `FAIL: mutated sentinel (forced failure)`, exit 1.
- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.

## Verdict

**PASS with repairs (R-001 applied, R-002 recommended).** The verifier runs cleanly and its reported numbers match the note. Scope lock, no-closure, and O1/`L_cp` caveats are present. R-001 (wrong `(2,2)` `d=20` classification at `L=60`) was corrected in the note. R-002 (verifier lacks exhaustive `(2,2)` feasibility coverage) remains recommended. R-003/R-004 are non-blocking observations.

## Ledger

Question: Independent audit of `research/506-s51-bl-balanced-23-d4-direct2-20261229` (`e2689eb2c38db77669751b1eb1381f9a745182ff`).
Result: PASS with repairs. Verifier output matches note; scope/closure/O1-L_cp caveats are present. Found R-001 (note misclassifies `(2,2)` `d=20` at `L=60` as impossible; it is feasible) and R-002 (verifier missing exhaustive `(2,2)` feasibility checks). R-003/R-004 noted.
Epistemic class: finite computation audit + static/code review.
Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly `epsilon=1/20`; note claims as written.
Evidence: local verifier run (`OK (146 checks)`), mutate sentinel exit 1, `check-research-docs.py` pass, independent Python balance-feasibility recomputation.
Failed approaches: none (audit).
Recommended next packet: apply R-001/R-002 (correct `(2,2)` feasibility table/listing for `L=60` and add exhaustive `(2,2)` feasibility checks in verifier), rerun verifier; then optionally clean R-003 and strengthen R-004 to a real logic mutation.
Branch: `research/506-s51-bl-balanced-23-d4-direct2-audit-20261229`
Commit: (this commit)

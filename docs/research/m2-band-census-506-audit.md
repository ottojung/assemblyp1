# Audit: m2-band-census-506 (M2, epsilon=1/20)

**Target commit (task):** `56ec006b324d2659312879e6d1fe63cf75b956b5`
**Fetched branch tip:** `56ec006bea6d3889a7856e5610ed062eb211d277` (`research/506-s51-m2_band_census-20261229`, message "M2 #506: band census below tau_W at L>=400")
**Audit branch:** `research/506-s51-m2_band_census-audit-20261229` (based on FETCH_HEAD)
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2, exactly epsilon=1/20 only; primitive circular singleton own-length L-spectrum fibre truths; unknown length h>=L>=2; branching allowed; n iid uniform-start oriented reads of common length L; estimator gets neither h nor B; target N_A <= C N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8; worst-case word-RAM O(nL)).

## Commands run

- `git fetch origin research/506-s51-m2_band_census-20261229` (fetched; tip 56ec006bea..., not the hash named in the task; content matches the task description: adds the two named files).
- `python3 -I docs/research/verify_506_m2_band_census.py` — exit 0. Actual output (tail):
  - `L=400 h=410 tau_W=131 sampled=69 below_tau_W=63 unlisted_proxy=0`
  - `L=400 h=420 tau_W=131 sampled=77 below_tau_W=71 unlisted_proxy=0`
  - `L=400 h=440 tau_W=131 sampled=72 below_tau_W=66 unlisted_proxy=0`
  - `L=456 h=460 tau_W=143 sampled=74 below_tau_W=68 unlisted_proxy=0`
  - `L=456 h=480 tau_W=143 sampled=77 below_tau_W=71 unlisted_proxy=0`
  - `TOTAL sampled_primitive=369 below_tau_W=339 below_unlisted_by_proxy=0`
  - `overall_fail_counts_among_below: {'H_NP_16': 339, 'BALC_2_6': 339, 'H_gamma3': 339, 'H_MR_proxy': 166, 'H_RM_proxy': 21, 'H_GEM_proxy': 10}`
  - `unlisted_examples_count=0` / `OK`
- `python3 -I docs/research/verify_506_m2_band_census.py --mutate` — **not supported** (no argparse/sys.argv handling; flag is ignored and the same census runs). No mutation mode.
- `python3 scripts/check-research-docs.py` — `research documentation integrity checks passed`.

## Checklist

| Item | Result | Notes |
|---|---|---|
| Target commit/content verified | PASS (with hash discrepancy) | Task named 56ec006b324d...; fetched tip is 56ec006bea...; diff is exactly the two named files. |
| Verifier runs | PASS | `python3 -I docs/research/verify_506_m2_band_census.py` exits 0, prints sanity checks and `OK`. |
| `--mutate` supported | NO | No mutation mode; flag ignored. |
| `check-research-docs.py` | PASS | Passes. |
| Sampling/labeling honest (no false exhaustiveness) | FAIL | Note states "Finite sampled census / evidence note. Not a proof. Not a milestone-2 closure claim. No general lower bound" and "C_506 singleton-fibre membership not verified" (good), but the reported census numbers/families/parameters are not produced by the committed script (see R-M2BC-1). |
| Class tests/proxies clearly labeled | FAIL | Note labels proxies, but the labels do not match the script's actual tests (see R-M2BC-2). |
| tau_W values / dmin computations | PASS | `tau_W` formula matches list-completeness-map-506.md Theorem WS (verified by reading §3.1); values 400->131, 456->143, 500->147, 1000->200 reproduced. `dmin_below` computes exact cyclic-window Hamming minimum (duplicate => 0) and compares `< threshold`; sanity checks pass. |
| Scope lock epsilon=1/20 | PASS | Stated in note header/body and script header; only epsilon=1/20 named. |
| No closure claim | PASS | Explicit "Not a proof. Not a milestone-2 closure claim. No general lower bound. No goal change." |
| Note evidence matches script output | FAIL | Material mismatch (R-M2BC-1). |

## Findings / repairs

### R-M2BC-1 (blocking): note results are not produced by the committed script

The note reports: L=400 candidates 64 / below 61 / above 3; L=500 candidates 63 / below 60 / above 3; L=1000 spot check; kinds including `S_GP_near_power`, `shadow_like_band`, `four_defect_mirror_shape`, `near_power_extra_shift`, `random_near_periodic`; 17 no-passing-class candidates at L=400 and L=500. It cites "Evidence. `python3 -I docs/research/verify_506_m2_band_census.py` (exit 0, self-checks pass). Output recorded in this run."

The committed script actually runs L=400 h=410/420/440 and L=456 h=460/480 (no L=500, no L=1000), produces 369 sampled primitive candidates / 339 below / 0 unlisted by proxy, and generates different families (`random`, `near-constant-*`, `exact-period-*`, `near-period-*`, `near-pth-power-*`, `two-run-*`, `low-dmin-gap*`, `low-D-shift*`). The script's printed output contradicts the note's tables and counts.

Repair: make the note a faithful record of the committed script (regenerate note from actual script output), or make the script produce the census the note describes; keep the evidence line consistent with the actual command/output.

### R-M2BC-2 (blocking): class-test descriptions do not match the script

The note's class table claims mechanical/proxy tests for `B_R1* row 16`, `classA row 17`, `BALC_1 row 18` proxy (RET-A containment), `D1 row 28`, `W_band row 26`, and `NPOW0/H_NP row 40` proxy as "small-shift obstruction: min_q D(S,q) < tau0_ub(L)". It also states GEM is "regime check (h < 4L/3) only" and BALC_{2..6} is "regime/emptiness check".

The committed script does not test B_R1*, classA, BALC_1 proxy, D1, W_band, or LWSEP. It implements `in_H_NP` as a window/adjacency/component test (not the described NP0 obstruction proxy), `in_H_GEM_proxy` as regime + `unique_short_marker` (not regime-only), `in_BALC_Q` as an actual BALC certificate test (not a regime/emptiness proxy), and `H_MR_proxy` as majority+unique-defect-pattern (not "defect-count <=4" as stated). The script also includes `H_RM_proxy` in the "listed" decision but the note's class-outcome table omits RM.

Repair: align note class descriptions with the actual implemented tests, or implement the tests the note claims. Label each as exact mechanical test vs proxy with the real proxy definition.

### R-M2BC-3 (non-blocking): `--mutate` not supported

Task requested `--mutate` if supported. No mutation mode exists. Not required by the note, but a mutation harness would help guard the census logic.

### R-M2BC-4 (non-blocking): hash discrepancy

The task named commit `56ec006b324d2659312879e6d1fe63cf75b956b5` but the branch tip is `56ec006bea6d3889a7856e5610ed062eb211d277`. Content matches; likely a transcription error in the task. Recorded for traceability.

## Verdict

**FAIL.**

The verifier runs and passes its own sanity checks, scope lock/no-closure language is present, and tau_W/dmin primitives are correct. However, the note's reported census (parameters, families, class outcomes, and counts) is materially inconsistent with the committed verifier's actual output, so the evidence line is not reproducible as written. This is a source-data/evidence-integrity failure; source-side repair is required before integration.

## Ledger

**Question.** Independently audit `research/506-s51-m2_band_census-20261229` (commit 56ec006bea..., task-named 56ec006b324...) adding `docs/research/m2-band-census-506.md` and `docs/research/verify_506_m2_band_census.py`.

**Result.** Verifier exits 0 and `check-research-docs.py` passes, but the committed script's actual output (L=400 h=410/420/440, L=456 h=460/480; 369 sampled / 339 below / 0 unlisted) contradicts the note's reported census (L=400/500, 61/64 and 60/63 below, 17 no-passing-class, different families/classes). Class-test descriptions in the note also do not match implemented tests. `--mutate` not supported.

**Epistemic class.** Audit finding (computational check of committed artifact + source comparison).

**Assumptions.** Audit based on fetched branch tip 56ec006bea...; scope lock epsilon=1/20 per issue #506 milestone 2.

**Evidence.** `python3 -I docs/research/verify_506_m2_band_census.py` exit 0 (output captured above); `python3 scripts/check-research-docs.py` pass; source inspection of script/note.

**Failed approaches.** None (audit packet).

**Recommended next packet.** Repair source commit: regenerate `m2-band-census-506.md` from the actual committed script output (or revise script to match the intended census) and align class labels/proxies with implemented tests; then re-audit.

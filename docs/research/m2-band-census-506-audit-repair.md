# Audit: repair of M2 band census note/script (R-M2BC-1, R-M2BC-2)

Status: independent audit note. Not a proof. Not a milestone-2 closure claim.
No general lower bound. No goal change.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon=1/20`, primitive circular
singleton own-length `L`-spectrum fibres, unknown length `h >= L >= 2`,
branching allowed, `n` iid uniform-start oriented reads of common length `L`,
estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`).

## Target

- Branch audited: `origin/research/506-s51-m2_band_census-repair-20261229`
- Commit audited: `1f24d4d4d227129429b29163150bc5c62af65b2a` ("Repair M2 band census note to match verifier output (#506)")
- Audited files: [m2-band-census-506.md](m2-band-census-506.md), [verify_506_m2_band_census.py](verify_506_m2_band_census.py)
- Prior FAIL findings addressed: R-M2BC-1 (note did not faithfully match actual verifier output/parameters/families/counts), R-M2BC-2 (class/proxy labels did not match implementation).

## Commands run

```text
python3 -I docs/research/verify_506_m2_band_census.py
python3 -I docs/research/verify_506_m2_band_census.py --mutate   # not supported; script ignores args and runs normally
python3 scripts/check-research-docs.py
```

Observed verifier output (exit 0):

```text
L=400 h=420 tau_W=131 sampled=28 below_tau_W=26 unlisted_proxy=0
L=456 h=480 tau_W=143 sampled=29 below_tau_W=27 unlisted_proxy=1
===
TOTAL sampled_primitive=57 below_tau_W=53 below_unlisted_by_proxy=1
overall_below_kinds: {'two-run-perturbed': 4, 'near-constant-1def': 2, 'near-constant-2def': 2, 'near-constant-4def': 2, 'near-constant-8def': 2, 'near-constant-20def': 2, 'near-period-2-e1': 2, 'near-period-2-e4': 2, 'near-period-2-e16': 2, 'near-period-3-e4': 2, 'near-period-3-e16': 2, 'near-period-5-e4': 2, 'near-period-5-e16': 2, 'near-2th-power-e2': 2, 'near-2th-power-e8': 2}
overall_fail_counts_among_below: {'H_NP_16': 53, 'BALC_2_6': 53, 'H_gamma3': 53, 'H_MR_proxy': 35, 'H_RM_proxy': 2, 'H_GEM_proxy': 1}
unlisted_examples_count=1
  ex: {'L': 456, 'h': 480, 'dmin': 2, 'tau_W': 143, 'kind': 'near-period-3-e4'} max_occ 1 R1_fail 480 R2_fail 0 J0 True run_win 0 k_S 27
sanity: const_below True 0 random450_below False 268
OK
```

`python3 scripts/check-research-docs.py` reported `research documentation integrity checks passed`.

## Checklist

### R-M2BC-1 (note matches actual verifier output/parameters/families/counts)

- [x] Parameters match code: `params=[(400,[420]),(456,[480])]`, `n_random=2` (`verify_506_m2_band_census.py`).
- [x] Family list matches `generate_candidates`: `random`; `near-constant-{1,2,4,8,20}def`; `exact-period-{2,3,5}`; `near-period-{2,3,5}-e{1,4,16}`; `near-pth-power-e{0,2,8}` for `p in {2,3}` when `h%p==0`; two-run `A^x C^(h-x)`/perturbed for `x in {h/2, L-1}`; `low-dmin-gap{1,5,h/3}`; `low-D-shift{1,h/2,h-L}`.
- [x] Candidate handling matches code: canonical-rotation dedupe, then primitivity/band filter.
- [x] Recorded output block in note is byte-equivalent in content to the actual run above (same lines/counts/kinds/fail counts/unlisted example/sanity/OK).
- [x] `tau_W` values cited (`tau_W(400)=131`, `tau_W(456)=143`, sanity `tau_W(1000)=200`) match code/output/asserts.
- [x] Aggregate counts match: 57 sampled primitive, 53 below, 1 unlisted by proxy.
- [x] "What this shows" does not overclaim C_506 membership, nonemptiness, exhaustion, lower bound, or M2 closure.

### R-M2BC-2 (class/proxy labels match implementation)

- [x] `WSEP row 25` labelled as `dmin >= tau_W(L)` / `in_WSEP = not below_tau_W` — matches code.
- [x] `H_gamma3 row 27` labelled as `dmin >= tier_gamma3(L)`, `tier_gamma3(L)=8L/25-1` for `400<=L<1000` — matches code.
- [x] `BALC_{2..6}` row 43 labelled as actual `BALC_Q` certificate test for `Q=2..6` with the stated regime/divisor/off-grid threshold — matches `in_BALC_Q`.
- [x] `H_GEM_proxy` row 41 labelled as regime `L<h<4L/3` AND `unique_short_marker` — matches code (not just regime).
- [x] `H_NP_16` row 40 labelled as coded H_NP graph/component test (`L-1` windows unique, no pair in `[2*tau_N,3*tau_N)`, clique/consistent closed neighborhoods, size <=16) — matches code; old "NP0 small-shift obstruction / tau0_ub" label is removed.
- [x] `H_MR_proxy` row 39 labelled as majority > h/2 plus unique defect pattern arity 1/2/3 involving non-majority symbol — matches code; old "<=4 defects" proxy label is removed.
- [x] `H_RM_proxy` rows 44/45 labelled as structural non-run `(L-1)`-window check (k_S, max occ, R2/R1 fail counts), pass only when `R2_fail_count==0 and R1_fail_count==0`, informative only (XREP-RM regime is not band) — matches code.
- [x] "Not tested by this script" correctly lists `B_R1*`, `class (A)`, `BALC_1`, `D1`, `W_band`, `LWSEP` — none appear in `classify_one` / aggregate.
- [x] Aggregate "listed by proxy" definition in note matches code: `H_NP_16 or H_MR_proxy or H_GEM_proxy or BALC_2_6 or H_gamma3 or H_RM_proxy`.

### Scope lock / claims

- [x] `epsilon=1/20` only stated throughout.
- [x] No closure claim / no general lower bound / no C_506 witness claim / no goal change.
- [x] C_506 singleton-fibre membership explicitly not verified.
- [x] Unlisted candidate is described as sampled candidate/proxy gap only, not a C_506 witness.

## Non-blocking observations (not repairs)

- R-M2BC-obs1: the script accepts no CLI args; `--mutate` is not supported (harmlessly ignored). No note claim depends on it.
- R-M2BC-obs2: note says "O(h^2) pairwise Hamming..." (pair count); total cost is O(h^2 * L) per candidate including L-length Hamming. Minor shorthand, not misleading.
- R-M2BC-obs3: "six implemented class/proxy checks" (What this shows #1) is slightly ambiguous against the seven-row table (WSEP plus six aggregate checks). The aggregate/check names are explicit; no factual mismatch.
- R-M2BC-obs4: `verify_506_m2_band_census.py` may write a temporary C helper/object under system temp for ctypes acceleration (script behavior, not modified by this audit).

## Verdict

**PASS.** R-M2BC-1 and R-M2BC-2 are fixed. The repaired note faithfully matches the committed verifier's actual parameters, families, counts, recorded output, and implemented class/proxy semantics. Scope lock is preserved (exactly `epsilon=1/20`, no closure/lower-bound/witness claim).

## Ledger

Question: Does commit `1f24d4d4d227129429b29163150bc5c62af65b2a` repair R-M2BC-1/R-M2BC-2 so the M2 band census note is a faithful record of `docs/research/verify_506_m2_band_census.py`?

Result: PASS. The verifier runs (exit 0, `OK`) and its output matches the note; parameters/families/counts match code; class/proxy labels match implementation; scope lock and non-closure/C_506 caveats are explicit.

Epistemic class: audit of a finite sampled computational evidence note/script pair. No new mathematical proof. No C_506 membership proof.

Assumptions: scope lock #506 (epsilon=1/20 only; band/primitive/candidate definitions as stated); auditor ran the committed script and `scripts/check-research-docs.py` on the audited commit.

Evidence: `python3 -I docs/research/verify_506_m2_band_census.py` output recorded above (matches note); `python3 -I docs/research/verify_506_m2_band_census.py --mutate` behaved identically (flag unsupported/ignored); `python3 scripts/check-research-docs.py` passed; manual code-vs-note cross-check of parameters/families/classifiers/aggregate.

Failed approaches: none needed (no repair required).

Recommended next packet: if this front continues, implement faithful NPOW0/H_MR/GEM branch tests and a separate C_506 singleton-fibre membership check for the unlisted sampled candidate (`near-period-3-e4`, `L=456,h=480`, `dmin=2`) before any witness claim.

Branch/commit: `research/506-s51-m2_band_census-repair-audit-20261229` (this audit commit; see git log for final signed hash).

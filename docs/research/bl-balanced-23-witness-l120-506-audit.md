# Audit: `bl-balanced-23-witness-l120-506`

Status: **independent audit note (PASS)**. Session 51, 2026-12-30,
branch `research/506-s51-bl-balanced-23-witness-l120-audit-20261229`,
based on target commit `486b60e9536510cd9ea7ec8c6560bf63cc838fec`
(`research/506-s51-bl-balanced-23-witness-l120-20261229`).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Target

- Note: [bl-balanced-23-witness-l120-506.md](bl-balanced-23-witness-l120-506.md)
- Verifier: [verify_506_bl_balanced_23_witness_l120.py](verify_506_bl_balanced_23_witness_l120.py)
- Target commit audited: `486b60e9536510cd9ea7ec8c6560bf63cc838fec`
- Audit basis: `git fetch origin research/506-s51-bl-balanced-23-witness-l120-20261229`,
  `git rev-parse FETCH_HEAD` confirmed the target hash; audit branch created
  from `FETCH_HEAD`.

## Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit/hash verified | PASS | `FETCH_HEAD` = `486b60e9536510cd9ea7ec8c6560bf63cc838fec`. |
| Verifier runs | PASS | `python3 -I docs/research/verify_506_bl_balanced_23_witness_l120.py` -> `OK (345 checks)` (A=17, B=28, C=65, D=7, E=220, F=8). |
| Mutation guard | PASS | `--mutate` prints `FAIL: mutated sentinel (forced failure)` and exits 1. |
| `check-research-docs.py` | PASS | `research documentation integrity checks passed`. |
| Scope lock (`epsilon=1/20`) | PASS | Stated in header, assumptions, ledger; no other noise rates. |
| Scope constraints preserved | PASS | `B=L=120`, primitive circular singleton own-length `L`-spectrum fibre, balanced equal-composition, rotation-primitive, not rotations of each other, unknown `h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8` and `O(nL)` word-RAM target are referenced via the scope-lock note (not restated in full). |
| No false nonexistence claim | PASS | Status/§3/§4/ledger explicitly say no nonexistence/closure. The only impossibility claim is the scoped `m=2, delta=60` even-D obstruction (`D_g(60)` even, hence `D=5` impossible), which is a local proved count and is not a general nonexistence claim. |
| No false closure/milestone-completion claim | PASS | No C-e2 / BAL-BL-SEP / O1 / residual-menu / milestone-2 closure claim; §4 disclaims them. No general lower bound / other-noise-rate claim. |
| O1/`L_cp` caveat present | PASS | §4: "A found witness would still require O1/`L_cp` and residual-menu obligations before any residual-membership claim." |
| No leaf-label change claim | PASS | Explicitly stated: "No leaf label is changed." |
| Search ranges/claims match verifier | PASS | C covers exactly `delta=30 (m=4), delta=24 (m=5), delta=20 (m=6), delta=15 (m=8), delta=12 (m=10), delta=10 (m=12), delta=8 (m=15), delta=5 (m=24)` and patterns `(4),(2,2),(5),(3,2)`; D covers 2000 random balanced-primitive `g`'s at `L=120` with any-delta `D in {4,5}` direct test; E covers `delta=60, m=2` with 200 random-g even-D checks, D5-construction emptiness, and D4 construction search. |
| Reported construction counts match | PASS | Verifier output matches note table exactly: `(30,4): 0/0, 114/0, 0/0, 0/0`; `(24,5): 0/0, 271/0, 0/0, 0/0`; `(20,6): 0/0, 209/0, 0/0, 0/0`; `(15,8): 0/0, 0/0, 0/0, 0/0`; `(12,10): 0/0, 116/0, 0/0, 0/0`; `(10,12): 0/0, 0/0, 0/0, 0/0`; `(8,15): 0/0, 0/0, 0/0, 0/0`; `(5,24): 0/0, 0/0, 0/0, 0/0` (realizations / `(2,3)` candidates, all non-`SEP*` 0). |
| Reported random-search counts match | PASS | `L=120 random: g=2000 D4hits=0 D5hits=0 (2,3)=0 nonSEP*=0`. |
| Reported `m=2` sanity matches | PASS | D even (checked 200 random g), D5 constructions empty (0 realizations), D=4 construction = 200 unique balanced-primitive realizations, (2,3)=0, nonSEP*=0. |
| D4/D5 formula/structure characterization sanity | PASS | Verifier B checks the e-delta formula and structure on random/constructed D=4/D=5 cases (28 checks), including D=5 concrete sanity and D=4 constructed cases; F checks the concrete `(0,0,5)` example. |
| Zero-realization rows not overclaimed | PASS | Note states "Zero-realization rows are sampled-construction outcomes for those cycle-pattern/delta combinations (not balance-impossibility proofs)". This covers both balance-constrained misses and cycle-length-impossible patterns (e.g. a length-4 cycle cannot realize 5 changes) without claiming impossibility. |
| Feasible structures / constants | PASS | Independent check: `F=(sqrt(57)+1)/30` in (0.284,0.285); feasible `(k,s,D)` set = `{(0,0,5),(1,1,4)}`; `Phi(120,2,3)=0.7525... > 0.40` (uncertified), `Phi(112,2,3)=0.7062... > 0.40`, `Phi(56,2,3)=0.3821... <= 0.40` (certified). L=120 decompositions (delta,d,m) all verified. |
| Construction counts spot-checked | PASS | Independent reproduction (same deterministic seeds) gave `delta=30 (2,2): 114` and `delta=24 (2,2): 271` realizations, 0 candidates, matching the note table. |
| Random search spot-checked | PASS | Independent `search_random(120,2000,50612099)` gave `g=2000, D4hits=0, D5hits=0, (2,3)=0, nonSEP*=0`. |
| Epistemic class honest | PASS | "Finite explicit/sampled search plus a small proved `m=2` even-D obstruction. Not Lean-checked. No nonexistence/closure." |

## Repairs

No source-file repairs applied. The target note/verifier are consistent with the
observed runs and the scoped claims.

Recorded non-blocking observations (no R-ID required):

- **Obs-1 (S-primitivity not printed/enforced for candidates):** `try_23_candidates_direct` / `search_constructed` do not explicitly filter/report `S` primitivity. The setup states `S,g in P_L` primitive; no `(2,3)` candidates were found in this range, so no candidate record is affected. A future tightening could assert `primitive(S)` for any reported candidate.
- **Obs-2 ("realizations" means unique balanced-primitive g's):** the table "realizations" are unique balanced-primitive `g` values passing the sampled construction (deduped by `g` string in `search_constructed`), while `(2,3)` counts candidate swap-pairs over those `g`'s. The note is readable but a parenthetical would remove ambiguity. Not a correctness issue.
- **Obs-3 (random D4/D5 hit count is a sampled pair-count):** `D4hits=0 D5hits=0` means no `(g,delta)` instance with `D_g(delta) in {4,5}` was observed among 2000 random balanced-primitive `g`'s (all deltas tested per `g`). This is reported as a sampled observation, not a density claim; for random length-120 balanced words the expected Hamming distance is ~90, so zero D=4/5 hits is unsurprising.
- **Obs-4 (§3 realization-count list):** §3 gives the parenthesized realization counts for `delta=30/24/20/12` (`114 / 271 / 209 / 116`) but omits the `delta=60` (`m=2`) D=4 construction count (200 unique realizations, verified independently). The counts given are correct; the omitted count is stated in §2C without a number. A future revision could state it.
- **Obs-5 (m=2 D=4 construction count not printed):** the verifier's check_E constructs 200 unique balanced-primitive `g`'s at `delta=60` (try1) and finds 0 `(2,3)` candidates; the note §2C reports the search but not the realization count. Verified independently: 200 realizations, 0 candidates, 0 non-`SEP*`.

## Verdict

**PASS.**

The target commit's note and verifier are internally consistent, reproducible
(`OK (345 checks)`, mutate fails), and make only the scoped claims supported by
the sampled/explicit search plus the small proved `m=2` even-D obstruction.
No nonexistence/closure, no O1/L_cp/residual-menu closure, no milestone-2
completion, and no scope drift beyond `epsilon=1/20` / `B=L=120`.

## Ledger

**Question:** Independently audit `research/506-s51-bl-balanced-23-witness-l120-20261229`
(commit `486b60e9536510cd9ea7ec8c6560bf63cc838fec`) for verifier correctness,
claim/range matching, scope lock, and absence of false nonexistence/closure or
missing O1/L_cp caveat.

**Result:** PASS. Verifier and mutation guard reproduced; reported ranges and
counts match the verifier output exactly; claims are properly scoped (sampled
search + proved `m=2` even-D only). No repairs applied.

**Epistemic class:** audit / reproduction check (finite sampled/explicit search
reproduction plus local formula sanity). Not a new mathematical result.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L=120`; balanced equal-composition primitive pairs;
23struct D-window/intersection formulas; D4/D5 direct e-delta formulas as used
by the target verifier.

**Evidence:** `python3 -I docs/research/verify_506_bl_balanced_23_witness_l120.py`
-> `OK (345 checks)`; `--mutate` exits 1; `python3 scripts/check-research-docs.py`
passes; independent spot-checks reproduced construction counts (114, 271) and
random-search totals (0/0/0/0) and `m=2` construction (200 realizations, 0
candidates).

**Failed approaches:** none (audit only).

**Recommended next packet:** none required by this audit; target packet's own
recommendation (widen direct D4/D5 construction coverage to other `L=120`
deltas, especially `d=1,2,3,4,6`, and/or attempt an algebraic obstruction for
`(1,1,4)`/`(0,0,5)` under full profile + balanced-composition constraints)
remains appropriate.

**Branch:** `research/506-s51-bl-balanced-23-witness-l120-audit-20261229`
**Commit:** (this audit commit)

# Audit 2: `bl-balanced-23-witness-l128-506`

Status: **independent audit note (PASS with repairs — non-blocking, R-1).**
Session 51, 2026-12-30, branch
`research/506-s51-bl-balanced-23-witness-l128-audit2-20261229`,
based on target commit `c65537c7329da0d9ce4a233aaf0e57311368d3ae`
(`research/506-s51-bl-balanced-23-witness-l128-20261229`).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Target

- Note: [bl-balanced-23-witness-l128-506.md](bl-balanced-23-witness-l128-506.md)
- Verifier: [verify_506_bl_balanced_23_witness_l128.py](verify_506_bl_balanced_23_witness_l128.py)
- Target commit audited: `c65537c7329da0d9ce4a233aaf0e57311368d3ae`
- Audit basis: `git fetch origin research/506-s51-bl-balanced-23-witness-l128-20261229`,
  `git rev-parse FETCH_HEAD` confirmed the target hash, audit branch created
  from `FETCH_HEAD`.

## Commands run

- `git fetch origin research/506-s51-bl-balanced-23-witness-l128-20261229`
  (fetched `c65537c7329da0d9ce4a233aaf0e57311368d3ae`, matches requested commit).
- `python3 -I docs/research/verify_506_bl_balanced_23_witness_l128.py`
  -> `OK (321 checks)`, exit 0. Reported:
  construction rows with `(2,3)=0` / `nonSEP*=0` for all 24 rows, with
  sampled realizations `369` at `delta=32 (2,2)`, `148` at `delta=16 (2,2)`,
  `144` at `delta=48 (2,2)`, and `0` elsewhere;
  `L=128 random: g=2000 D4hits=0 D5hits=0 (2,3)=0 nonSEP*=0`.
- `python3 -I docs/research/verify_506_bl_balanced_23_witness_l128.py --mutate`
  -> `FAIL: mutated sentinel (forced failure)`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`.

## Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit/hash verified | PASS | `FETCH_HEAD` = `c65537c7329da0d9ce4a233aaf0e57311368d3ae`. |
| Verifier runs | PASS | `python3 -I docs/research/verify_506_bl_balanced_23_witness_l128.py` -> `OK (321 checks)`. |
| Mutation guard | PASS | `--mutate` prints `FAIL: mutated sentinel (forced failure)` and exits 1. |
| `check-research-docs.py` | PASS | `research documentation integrity checks passed`. |
| Scope lock (`epsilon=1/20`) | PASS | Stated in header, assumptions, ledger; no other noise rates. |
| Scope constraints preserved | PASS | `B=L=128`, primitive circular singleton own-length `L`-spectrum fibre, balanced equal-composition, rotation-primitive, not rotations of each other, unknown `h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8` and `O(nL)` word-RAM target are referenced via the scope-lock note (not restated in full). |
| No false nonexistence claim | PASS | Status/§3/§4/ledger explicitly say "no nonexistence..." / "no nonexistence/closure". The only impossibility claim is the scoped `m=2, delta=64` even-D obstruction (`D_g(64)` even, hence `D=5` impossible), which is a local proved count and is not a general nonexistence claim. |
| No false closure/milestone-completion claim | PASS | No C-e2 / BAL-BL-SEP / O1 / residual-menu / milestone-2 closure claim; §4 disclaims them. No general lower bound / other-noise-rate claim. |
| O1/`L_cp` caveat present | PASS | §4: "A found witness would still require O1/`L_cp` and residual-menu obligations before any residual-membership claim." |
| No leaf-label change claim | PASS | Explicitly stated: "No leaf label is changed." |
| Search ranges/claims match verifier | PASS | C covers exactly `delta=32 (m=4), delta=16 (m=8), delta=8 (m=16), delta=4 (m=32), delta=48 (m=8), delta=24 (m=16)` with patterns `(4),(2,2),(5),(3,2)`; D covers 2000 random balanced-primitive `g`'s at `L=128` with any-delta `D in {4,5}` direct test; E covers `delta=64, m=2` with 200 random-g even-D checks, D5-construction emptiness, and D4 construction search. |
| Reported construction counts match | PASS | Verifier output matches note table exactly: `delta=32 (2,2): 369` realizations, `0` candidates, `0` non-`SEP*`; `delta=16 (2,2): 148`; `delta=48 (2,2): 144`; all other 21 rows `0` realizations / `0` candidates / `0` non-`SEP*`. |
| Reported random-search counts match | PASS | `L=128 random: g=2000 D4hits=0 D5hits=0 (2,3)=0 nonSEP*=0`. |
| Reported `m=2` sanity matches | PASS | `D even (checked 200 random g), D5 constructions empty (0), D4 constructions=200/400 realizations, 0 candidates`. |
| D4/D5 formula/structure characterization sanity | PASS | Verifier B checks the e-delta formula and structure on random/constructed D=4/D=5 cases (22 checks), including D=5 concrete sanity and D=4 constructed cases; F checks the concrete `(0,0,5)` example. |
| Zero-realization rows not overclaimed | PASS | Note states "Zero-realization rows are sampled-construction outcomes for those cycle-pattern/delta combinations (not balance-impossibility proofs)". This covers both balance-constrained misses and cycle-length-impossible patterns (e.g. a length-4 cycle cannot realize 5 changes) without claiming impossibility. |
| Epistemic class honest | PASS | "Finite explicit/sampled search plus a small proved `m=2` even-D obstruction. Not Lean-checked. No nonexistence/closure." |
| Independent spot-checks | PASS | Re-ran `delta=32 (2,2)` construction: 369 realizations, 0 candidates, 0 non-`SEP*`; `delta=64 (2,2)` two batches: 200/400 realizations, 0 candidates; `delta=64` D=5 construction empty; verifier A constants/decomposition sanity 15 checks. |

## Repairs

One non-blocking repair identified (wording/error-message hygiene; not applied to
source in this audit, consistent with audit-note-only convention):

- **R-1 (verifier error-message typo).** In `check_E_m2_delta64`, the code uses
  `delta = 64` (so `d = 64, m = 2`), but two comments and one failure string
  say "delta=60": `# random sanity: no D=5 at delta=60`,
  `# sampled D=4 (2,2) constructions at delta=60 should be possible; search for (2,3)`,
  and `fail('non-SEP* in delta=60 D=4 construction')`. The computation and the
  note are correct (`delta=64`); only the diagnostic text is stale. Recommended
  fix: replace "delta=60" with "delta=64" in those three locations. No effect on
  the reported result or any claim.

Recorded non-blocking observations (no R-ID required):

- **Obs-1 (S-primitivity not printed/enforced for candidates):** `try_23_candidates_direct` /
  `search_constructed` do not explicitly filter/report `S` primitivity. The setup
  states `S,g in P_L` primitive; no `(2,3)` candidates were found in this
  range, so no candidate record is affected. A future tightening could assert
  `primitive(S)` for any reported candidate.
- **Obs-2 ("realizations" means unique balanced-primitive g's):** the table
  "realizations" are unique balanced-primitive `g` values passing the sampled

## Ledger

**Question:** Do a targeted `(2,3)` witness/non-`SEP*` search at `L=128`
using direct D=4/D=5 realizations. Report witness or no-witness-in-range;
no closure claim.

**Result:** No non-`SEP*` witness in range. Sampled direct D=4/D=5
cycle-construction searches at `L=128` (`delta=32,m=4`; `delta=16,m=8`;
`delta=8,m=16`; `delta=4,m=32`; `delta=48,m=8`; `delta=24,m=16`)
produced sampled D=4 `(2,2)` realizations at `delta=32/16/48` (369 / 148 /
144 realizations) but 0 `(2,3)` candidates. All other construction rows
gave 0 sampled realizations or 0 `(2,3)` candidates. The random any-delta
D=4/D=5 search at `L=128` (2000 g's) found 0 D=4/D=5 hits and 0 `(2,3)` candidates.
The `delta=64` (`m=2`) case is structurally even-D, so D=5 is impossible;
sampled D=4 `(2,2)` constructions there were searched and gave 0 non-`SEP*`.
[numerical/sampled search; small proved `m=2` even-D count]

**Epistemic class:** finite explicit/sampled search plus a small proved
`m=2` even-D obstruction. Not Lean-checked. No nonexistence/closure.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L=128`; balanced equal-composition primitive pairs;
23struct D-window/intersection formulas; D4/D5 direct e-delta formulas.

**Evidence:** [verify_506_bl_balanced_23_witness_l128.py](verify_506_bl_balanced_23_witness_l128.py)
(`OK (321 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** no realizable `(2,3)` candidate was
observed at `L=128` in the tested direct D=4/D=5 construction/random ranges.
Not attempted: exhaustive all-delta D=4/D=5 construction for `L=128`,
exhaustive larger-`m` cycle enumeration, larger random budget, other nearby
lengths, or any proof that no non-`SEP*` `(2,3)` candidate exists.

**Recommended next packet:** [judgement] (a) widen direct D=4/D=5
construction coverage at `L=128` to other deltas (especially `d=1,2,3,4,6`
or other factorizations where cycle partitions differ) and test whether any
`(2,3)` candidate appears; (b) if still no witness, attempt an algebraic
obstruction for the `(1,1,4)`/`(0,0,5)` cross-match under full profile /
balanced-composition constraints (the observed absence / SEP* behavior
remains far from `0.40`).

**Branch:** `research/506-s51-bl-balanced-23-witness-l128-audit2-20261229`
**Commit:** `c2592bee3d844ce8c813700691f8606ed163a5fd` Audit balanced (2,3) L=128 witness search PASS with R-1 (#506 M2)
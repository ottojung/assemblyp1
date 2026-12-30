# Audit: `bl-balanced-23-witness-l104-506`

Status: **independent audit note (PASS)**. Session 51, 2026-12-30,
branch `research/506-s51-bl-balanced-23-witness-l104-audit-20261229`,
based on target commit `c2ba080bf79c75d5b5c21ba706cbded7d220e72a`
(`research/506-s51-bl-balanced-23-witness-l104-20261229`).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Target

- Note: [bl-balanced-23-witness-l104-506.md](bl-balanced-23-witness-l104-506.md)
- Verifier: [verify_506_bl_balanced_23_witness_l104.py](verify_506_bl_balanced_23_witness_l104.py)
- Target commit audited: `c2ba080bf79c75d5b5c21ba706cbded7d220e72a`
- Audit basis: `git fetch origin research/506-s51-bl-balanced-23-witness-l104-20261229`,
  `git rev-parse FETCH_HEAD` confirmed the target hash, audit branch created
  from `FETCH_HEAD`.

## Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit/hash verified | PASS | `FETCH_HEAD` = `c2ba080bf79c75d5b5c21ba706cbded7d220e72a`. |
| Verifier runs | PASS | `python3 -I docs/research/verify_506_bl_balanced_23_witness_l104.py` -> `OK (343 checks)`. |
| Mutation guard | PASS | `--mutate` prints `FAIL: mutated sentinel (forced failure)` and exits 1. |
| `check-research-docs.py` | PASS | `research documentation integrity checks passed`. |
| Scope lock (`epsilon=1/20`) | PASS | Stated in header, assumptions, ledger; no other noise rates. |
| Scope constraints preserved | PASS | `B=L=104`, primitive circular singleton own-length `L`-spectrum fibre, balanced equal-composition, rotation-primitive, not rotations of each other, unknown `h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`, `O(nL)` word-RAM target stated via scope lock reference. |
| No false nonexistence claim | PASS | Status/§3/§4/ledger explicitly say "no nonexistence..." / "no nonexistence/closure". The only impossibility claim is the scoped `m=2, delta=52` even-D obstruction (`D_g(52)` even, hence `D=5` impossible), which is a local proved count and is not a general nonexistence claim. |
| No false closure/milestone-completion claim | PASS | No C-e2 / BAL-BL-SEP / O1 / residual-menu / milestone-2 closure claim; §4 disclaims them. |
| O1/`L_cp` caveat present | PASS | §4: "A found witness would still require O1/`L_cp` and residual-menu obligations before any residual-membership claim." |
| No leaf-label change claim | PASS | Explicitly stated: "No leaf label is changed." |
| Search ranges/claims match verifier | PASS | C covers exactly `delta=26 (m=4), delta=13 (m=8), delta=8 (m=13)` and patterns `(4),(2,2),(5),(3,2)`; D covers 2000 random balanced-primitive `g`'s at `L=104` with any-delta `D in {4,5}` direct test; E covers `delta=52, m=2` with 200 random-g even-D checks and D5-construction emptiness / D4 construction. |
| Reported construction counts match | PASS | Verifier output matches note table exactly: `(26,4): 0/0, 240/0, 0/0, 0/0`; `(13,8): 75/300, 0/0, 106/106, 41/41`; `(8,13): 0/0, 604/0, 0/0, 0/0` (realizations / `(2,3)` candidates, all non-`SEP*` 0). |
| Reported random-search counts match | PASS | `L=104 random: g=2000 D4hits=0 D5hits=0 (2,3)=0 nonSEP*=0`. |
| Reported `m=2` sanity matches | PASS | `D even (checked 200 random g), D5 constructions empty (0,0), D4 constructions=200`. |
| Candidate structures/profiles/betas spot-checked | PASS | Independent reproduction via script functions (same deterministic seeds): `delta=13 (4)` -> struct `(1,1,4)`, prefix `[2,3,6,7,7,7,8,8]`, beta `0.105450612` (note: `~0.105451`); `delta=13 (5)` -> `(0,0,5)`, `[2,3,6,7,7,7,8,8]`, `0.105450612`; `delta=13 (3,2)` -> `(0,0,5)`, `[2,3,7,8,10,11,11,12]`, `0.104571697` (note: `~0.104572`). All SEP* (`<=0.40`). |
| D4/D5 formula/structure characterization sanity | PASS | Verifier B checks e-delta formula and structure on random/constructed D=4/D=5 cases (21 checks) including the D=5 concrete sanity and D=4 constructed cases; F checks the concrete `(0,0,5)` example. |
| Zero-realization rows not overclaimed | PASS | Note states "Zero-realization rows are sampled-construction outcomes for those cycle-pattern/delta combinations (not balance-impossibility proofs)". |
| Epistemic class honest | PASS | "Finite explicit/sampled search plus a small proved `m=2` even-D obstruction. Not Lean-checked. No nonexistence/closure." |

## Repairs

No source-file repairs applied. The target note/verifier are consistent with the
observed runs and the scoped claims.

Recorded non-blocking observations (no R-ID required):

- **Obs-1 (S-primitivity not printed/enforced):** `try_23_candidates_direct` /
  `search_constructed` do not explicitly filter/report `S` primitivity. The
  setup states `S,g in P_L` primitive; spot-check confirms all 300 reported
  `(delta=13,(4))` candidate `S` words are primitive and balanced (balanced is
  guaranteed by a hetero-letter 2-swap). Not a false claim; a future verifier
  tightening could assert `primitive(S)` for reported candidates.
- **Obs-2 ("realizations" means unique balanced-primitive g's):** the table
  "realizations" are unique balanced-primitive `g` values passing the sampled
  construction (deduped by `g` string), while `(2,3)` counts candidate swap-pairs
  over those `g`'s. The note is readable but a parenthetical would remove
  ambiguity. Not a correctness issue.
- **Obs-3 (random D4/D5 hit count):** `D4hits=0 D5hits=0` means no `(g,delta)`
  instance with `D_g(delta) in {4,5}` was observed among 2000 random balanced
  primitive `g`'s (all deltas tested per `g`). This is reported as a sampled
  observation, not a density claim.

## Verdict

**PASS.**

The target commit's note and verifier are internally consistent, reproducible
(`OK (343 checks)`, mutate fails), and make only the scoped claims supported by
the sampled/explicit search plus the small proved `m=2` even-D obstruction.
No nonexistence/closure, no O1/L_cp/residual-menu closure, no milestone-2
completion, and no scope drift beyond `epsilon=1/20` / `B=L=104`.

## Ledger

**Question:** Independently audit `research/506-s51-bl-balanced-23-witness-l104-20261229`
(commit `c2ba080bf79c75d5b5c21ba706cbded7d220e72a`) for verifier correctness,
claim/range matching, scope lock, and absence of false nonexistence/closure or
missing O1/L_cp caveat.

**Result:** PASS. Verifier and mutation guard reproduced; reported counts,
profiles, structures, and beta values match independent spot-checks; claims are
properly scoped (sampled search + proved `m=2` even-D only). No repairs applied.

**Epistemic class:** audit / reproduction check (finite sampled/explicit search
reproduction plus local formula sanity). Not a new mathematical result.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L=104`; balanced equal-composition primitive pairs;
23struct D-window/intersection formulas; D4/D5 direct e-delta formulas as used
by the target verifier.

**Evidence:** `python3 -I docs/research/verify_506_bl_balanced_23_witness_l104.py`
-> `OK (343 checks)`; `--mutate` exits 1; `python3 scripts/check-research-docs.py`
passes; independent reproduction of the three reported `(2,3)` candidate classes
(same deterministic seeds) gave matching structures/prefixes/betas.

**Failed approaches:** none (audit only).

**Recommended next packet:** none required by this audit; target packet's own
recommendation (widen direct D4/D5 construction coverage to other `L=104`
deltas / attempt algebraic obstruction for `(1,1,4)`/`(0,0,5)` under full
profile + balanced-composition constraints) remains appropriate.

**Branch:** `research/506-s51-bl-balanced-23-witness-l104-audit-20261229`
**Commit:** (this audit commit)

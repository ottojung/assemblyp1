# Audit: `B = L` balanced `(3,3)` targeted `L=88` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS, no repairs).** Session 51,
2026-12-30, branch `research/506-s51-bl-balanced-33-l88-search-audit-20261229`,
based on target commit `6ad2ad5b6404d7eb183d039d6c62adff686dc02c`
(`research/506-s51-bl-balanced-33-l88-search-20261229`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Target and commands run

Target files (from `6ad2ad5`):
- `docs/research/bl-balanced-33-l88-search-506.md`
- `docs/research/verify_506_bl_balanced_33_l88_search.py`

Commands run in this worktree:
- `python3 -I docs/research/verify_506_bl_balanced_33_l88_search.py`
  -> `OK (7274 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_33_l88_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed output matched the note's reported search numbers: random
2000/0 small-D, local 300/0, structured bases
90/0/20/0/3/17/0/0 (total 130), 184 small-D `(a,delta)` pairs expanded,
348 raw `(3,3)` hits, 158 unique canonical balanced primitive
non-rotation `(3,3)` pairs, D counts `{4:66, 6:92}`, structure counts
`(0,0,6)=92,(2,2,4)=66`, max beta `0.0466009717846322` at profile prefix
`[3,3,7,7,34,34,34,34,50,50,...]`, `D=4`, `(k,s)=(2,2)`. No non-`SEP*`
`(3,3)` witness found in this targeted range.

## 1. Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit verified | PASS | `6ad2ad5b6404d7eb183d039d6c62adff686dc02c` fetched and audited. |
| Verifier runs (`-I`) | PASS | `OK (7274 checks)`. |
| `--mutate` supported/fails | PASS | Exit 1, `MUTATION FAIL (2 bad cases)`. |
| `check-research-docs.py` | PASS | Passed. |
| Scope lock `epsilon=1/20` | PASS | Stated in title/body/ledger/assumptions; no other noise rates. |
| `B=L`, balanced, primitive, singleton own-length fibre, unknown length context | PASS | Stated consistently; search is at `L=88`, `B=L`, balanced primitive circular words. |
| No false exhaustiveness/nonexistence/closure claim | PASS | Note states "targeted explicit search", "No non-`SEP*` witness found in the searched range", "no nonexistence/closure claim", "not exhaustive over all balanced length-88 words", "covers the named sampled families, not all possible D=4/5/6 bases or all balanced length-88 words", "negative evidence in a named range, not nonexistence". |
| O1/L_cp caveat | PASS | Imported residual-map fact states non-`SEP*` alone is not O1 residual membership and O1 still requires `L > L_cp(C,k)` plus residual-menu/singleton-fibre context; "What this does not claim" disclaims O1 closure / milestone 2 closure. |
| No general lower bound / no milestone completion claim | PASS | Explicitly disclaimed. |
| D/shift construction logic | PASS (audited) | For each tested `(a,delta)` with `D_a(delta) in {4,5,6}`, enumerates `S` with `ham(a,S)=3`, `ham(rot_delta(a),S)=3` by the exact mismatch-set decomposition (`target = D + e1 - e2 = tsize + k_eq_b`, `outside = e1 - tsize`), then checks balance, profile prefix `(3,3)`, primitivity, non-rotation, canonical dedup, and recomputes actual closest-two-shift structure `(k,s,D)`. The `D in {4,5,6}` restriction is justified by the imported 23struct feasible-table fact for `(3,3)`. |
| Profile/structure checks | PASS | Script recomputes full profile for canonical pair, checks `sd[0]==3,sd[1]==3`, profile sum `3L^2/4`, actual closest-shift `(k,s,D)` and feasibility; max-beta `D=4`, `(k,s)=(2,2)` confirmed by direct output. |
| Small-`L` sanity | PASS | `L=8`: 312 classes, 384 `(3,3)` pairs, D counts `{4:74,5:52,6:258}`, max beta `0.0533285222` (matches 23next). `L=12`: 30798 classes, 2736 pairs by full all-shift D/shift construction, D counts `{4:1573,5:138,6:1025}`, max beta `0.0469950389`; note explains the 23next 288-pair `h=L-1`-only count difference without contradiction. |
| Search ranges/claims | PASS | Ranges named and match output: 2000 random, 300 local (300-step transposition walk), structured cycle-pattern families D=4 (2,2)/(4), D=5 (3,2), D=6 (2,2,2)/(4,2)/(3,3), D=5 (5), D=6 (6) (per_d as in code). Note does not claim these cover all `D=4/5/6` bases. |
| `L=76` caveat | PASS | Note explicitly states `L=76` is Phi-uncertified but not searched in this 72/80/84/88 series (and section 5 disclaims excluding it). |
| Missing structures caveat | PASS | Note reports only `(0,0,6)` and `(2,2,4)` realized in-range and states absence of `(1,0,4)`/`(1,1,5)` is not a structural obstruction claim. |
| Determinism / stdlib-only | PASS | Fixed seed `5063388`, stdlib only, `python3 -I` compatible. |
| No `sorry/admit/axiom` introduced | PASS | Python/note only. |

## 2. Repairs

None.

## 3. Non-blocking observations

- The verifier's `process_base` does not explicitly assert `balanced(a0)`;
  this is harmless because every base source enforces balance/primitivity
  (and L=12 uses canonical balanced classes). Not a correctness gap.
- The script stores `max_beta_33_ks` but does not print it; the printed
  profile/D/structure summary and direct execution confirm `(k,s)=(2,2)`,
  `D=4`.
- The mutation path still runs the full L=8/L=12/L=88 search before
  reporting the mutation failure (both sentinels accumulate). This is
  inefficient but not incorrect; the guard exits nonzero.
- `ok("G", stats["unique_33_nonsep"] == 0 or True, ...)` is vacuously true;
  harmless, but carries no information.
- The Phi numeric values stated in the note
  (`Phi(68,3,3)=0.39351...`, `Phi(72,3,3)=0.41666...`,
  `Phi(80,3,3)=0.46296...`, `Phi(84,3,3)=0.48610...`,
  `Phi(88,3,3)=0.50925...`) were independently recomputed and match
  (`0.3935122643907526`, `0.4166600442313320`, `0.4629556045430466`,
  `0.4861033847606404`, `0.5092511649846219`).
- `total_33_hits` counts post-enumeration hits before primitivity/
  non-rotation/canonical-dedup/profile-recheck (the note calls them "raw
  (3,3) hits"); this is consistent with the code and not misleading in
  context.
- `process_base` expands all small-`D` deltas for each processed base
  (ignoring the generator's delta argument) and dedupes unique pairs
  globally; per-source base dedup is local. In this run there is no
  cross-source canonical-base overlap (130 per-source unique = 130 global),
  so the reported 184 `(a,delta)` expansions / 348 raw hits are not
  inflated by cross-source double-processing.

## 4. Verdict

**PASS (no repairs).**

The targeted L=88 `(3,3)` search is reproducible as stated, the reported
counts/profile/structure/max-beta values match the verifier output, the
note keeps the required scope/epistemic caveats (targeted range only, no
nonexistence, no O1/BAL-BL-SEP/milestone closure, O1 requires `L > L_cp`
and residual-menu/singleton-fibre context), and the scope lock
(`epsilon=1/20`) is respected.

## Ledger

**Question:** Is the `6ad2ad5` targeted `B=L=88` balanced `(3,3)` search
note/script for #506 (M2, exactly `epsilon=1/20`) reproducible and
correctly scoped?

**Result:** PASS (no repairs). Verifier and mutation guard run as
expected; reported search ranges/counts/structures/max-beta match observed
output. The note makes no false exhaustiveness/nonexistence/closure claim
and retains the O1/L_cp residual-menu caveat and `epsilon=1/20` scope lock.

**Epistemic class:** independent audit of a finite targeted computational
search note/script (numerical/exact-integer checks as implemented). Not a
proof of nonexistence, not O1 closure, not milestone 2 closure, not
Lean-checked.

**Assumptions:** scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon=1/20`; `B=L=88`, `4|L`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h>=L>=2`; balanced
equal-composition pairs; 23struct feasible `(k,s,D)` table imported as
stated.

**Evidence:** `python3 -I docs/research/verify_506_bl_balanced_33_l88_search.py`
-> `OK (7274 checks)`; `python3 -I docs/research/verify_506_bl_balanced_33_l88_search.py --mutate`
-> `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate` (exit 1);
`python3 scripts/check-research-docs.py` -> pass; independent Phi recomputation
gave `Phi(68,3,3)=0.3935122643907526`, `Phi(72,3,3)=0.4166600442313320`,
`Phi(80,3,3)=0.4629556045430466`, `Phi(84,3,3)=0.4861033847606404`,
`Phi(88,3,3)=0.5092511649846219`.

**Failed approaches / limitations:** No exhaustive L=88 balanced-pair
enumeration was attempted or claimed; random/local base generation found no
`D_a(delta)<=6` bases at `L=88`. The structured `D=4` `(4)`, `D=5`
`(3,2)`, `D=5` `(5)`, and `D=6` `(6)` families yielded no sampled balanced
primitive base in this seed/range, and only feasible structures
`(0,0,6)`/`(2,2,4)` were realized in-range (absence is not a structural
obstruction claim). The audit does not promote the negative search result
to nonexistence.

**Recommended next packet:** Either targeted explicit `L=76` search (the
Phi-uncertified length skipped between `L=72` and `L=80`) with the same
D/shift construction, or widen the structured `D=4` `(4)`, `D=5`
`(3,2)/(5)`, and `D=6` `(6)` base families at `L=88` (larger per-d
sampling) to test whether `(1,0,4)`/`(1,1,5)` appear and record max beta;
any follow-up must keep the same scope/epistemic caveats.

**Branch:** `research/506-s51-bl-balanced-33-l88-search-audit-20261229`
**Commit:** (this audit commit)

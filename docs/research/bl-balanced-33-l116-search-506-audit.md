# Audit: `B = L` balanced `(3,3)` targeted `L=116` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS, no repairs).** Session 51,
2026-12-30, branch `research/506-s51-bl-balanced-33-l116-search-audit-20261229`,
based on target commit `b2b715f4c04771ea4717708993623fb50e638b1e`
(`research/506-s51-bl-balanced-33-l116-search-20261229`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Target and commands run

Target files (from `b2b715f4`):
- `docs/research/bl-balanced-33-l116-search-506.md`
- `docs/research/verify_506_bl_balanced_33_l116_search.py`

Commands run in this worktree:
- `python3 -I docs/research/verify_506_bl_balanced_33_l116_search.py`
  -> `OK (60129 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_33_l116_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed output matched the note's reported search numbers: random
2000/0 small-D, local 300/0, structured bases 64/116/26/30/10/0/0/0
(`D=4 (2,2)/(4)`, `D=6 (2,2,2)`, `D=5 (3,2)`, `D=6 (4,2)/(3,3)`,
`D=5 (5)`, `D=6 (6)`; total 246 unique structured bases), 565 small-D
`(a,delta)` pairs expanded, 26740 raw `(3,3)` hits, 13370 unique
canonical balanced primitive non-rotation `(3,3)` pairs, D counts
`{4:7586, 5:5784}`, structure counts `(1,0,4)=7298, (1,1,5)=5784,
(2,2,4)=288` (three of the four feasible `(3,3)` structures realized in
this range; `(0,0,6)` not realized because no D=6 profile-prefix `(3,3)`
pair was realized in this sampled range), max beta
`0.05005577171893793` at profile prefix `[3,3,5,5,60,60,60,60,60,60,...]`,
`D=4`, `(k,s,D)=(1,0,4)`. No non-`SEP*` `(3,3)` witness found in this
targeted range.

## 1. Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit verified | PASS | `b2b715f4c04771ea4717708993623fb50e638b1e` fetched and audited. |
| Verifier runs (`-I`) | PASS | `OK (60129 checks)`. |
| `--mutate` supported/fails | PASS | Exit 1, `MUTATION FAIL (2 bad cases)`. |
| `check-research-docs.py` | PASS | Passed. |
| Scope lock `epsilon=1/20` | PASS | Stated in title/body/ledger/assumptions; no other noise rates. |
| `B=L`, balanced, primitive, singleton own-length fibre, unknown length context | PASS | Stated consistently; search is at `L=116`, `B=L`, balanced primitive circular words. |
| No false exhaustiveness/nonexistence/closure claim | PASS | Note states "targeted explicit search", "No non-`SEP*` witness found in the searched range", "no nonexistence/closure claim", "not exhaustive over all balanced length-116 words", "covers the named sampled families, not all `D=4/5/6` bases", "negative evidence in a named range, not nonexistence". |
| O1/L_cp caveat | PASS | Imported residual-map fact states non-`SEP*` alone is not O1 residual membership and O1 still requires `L > L_cp(C,k)` plus residual-menu/singleton-fibre context; "What this does not claim" disclaims O1 closure / milestone 2 closure. |
| No general lower bound / no milestone completion claim | PASS | Explicitly disclaimed. |
| D/shift construction logic | PASS (audited) | For each tested `(a,delta)` with `D_a(delta) in {4,5,6}`, enumerates `S` with `ham(a,S)=3`, `ham(rot_delta(a),S)=3` by the exact mismatch-set decomposition (`target = D + e1 - e2 = tsize + k_eq_b`, `outside = e1 - tsize`), then checks balance, profile prefix `(3,3)`, primitivity, non-rotation, canonical dedup, and recomputes actual closest-two-shift structure `(k,s,D)`. The `D in {4,5,6}` restriction is justified by the imported 23struct feasible-table fact for `(3,3)`. |
| Profile/structure checks | PASS | Script recomputes full profile for canonical pair, checks `sd[0]==3,sd[1]==3`, profile sum `3L^2/4`, actual closest-shift `(k,s,D)` and feasibility; max-beta `D=4`, `(k,s,D)=(1,0,4)` confirmed by direct output. |
| Small-`L` sanity | PASS | `L=8`: 312 classes, 384 `(3,3)` pairs, D counts `{4:74,5:52,6:258}`, max beta `0.0533285222` (matches 23next). `L=12`: 30798 classes, 2736 pairs by full all-shift D/shift construction, D counts `{4:1573,5:138,6:1025}`, max beta `0.0469950389`; note explains the 23next 288-pair `h=L-1`-only count difference without contradiction. |
| Search ranges/claims | PASS | Ranges named and match output: 2000 random, 300 local (300-step transposition walk), structured cycle-pattern families D=4 (2,2)/(4), D=5 (3,2)/(5), D=6 (2,2,2)/(4,2)/(3,3)/(6) (per_d as in code). Note does not claim these cover all `D=4/5/6` bases. |
| Realized structures caveat | PASS | Note reports three of four feasible `(3,3)` structures realized (`(1,0,4),(1,1,5),(2,2,4)`); `(0,0,6)` absent. This is reported as a range limitation (D=6 bases sampled but no profile-prefix `(3,3)` D=6 pair realized), not a structural obstruction claim. |
| D=6/(0,0,6) absence caveat | PASS | Note explicitly states sampled D=6 `(3,3)` and single-cycle `D=5 (5)` / `D=6 (6)` families yielded no base in this sampled range, and no `(0,0,6)` pair was realized here; reported as range limitation, not structural obstruction. |
| Determinism / stdlib-only | PASS | Fixed seed `5063416`, stdlib only, `python3 -I` compatible. |
| No `sorry/admit/axiom` introduced | PASS | Python/note only. |

## 2. Repairs

None.

## 3. Non-blocking observations

- The verifier's `process_base` does not explicitly assert `balanced(a0)`;
  this is harmless because every base source enforces balance/primitivity
  (and L=12 uses canonical balanced classes). Not a correctness gap.
- The script stores `max_beta_33_pair` but does not print it; the printed
  profile/D/structure summary and direct execution confirm
  `(k,s,D)=(1,0,4)`, `D=4`.
- The mutation path still runs the full L=8/L=12/L=116 search before
  reporting the mutation failure (both sentinels accumulate). This is
  inefficient but not incorrect; the guard exits nonzero.
- `ok("G", stats["unique_33_nonsep"] == 0 or True, ...)` is vacuously true;
  harmless, but carries no information.
- The Phi numeric values stated in the note
  (`Phi(68,3,3)=0.39351...`, `Phi(72,3,3)=0.41666...`,
  `Phi(104,3,3)=0.60184...`, `Phi(108,3,3)=0.62499...`,
  `Phi(112,3,3)=0.64813...`, `Phi(116,3,3)=0.67128...`) were
  independently recomputed and match
  (`0.3935122643907526`, `0.4166600442313320`, `0.6018422858897241`,
  `0.6249900661162469`, `0.6481378463427732`, `0.6712856265693004`);
  the `...` displays are acceptable approximations. The verifier also
  checks intermediate uncertified lengths 80/84/88/92/96/100.
- `total_33_hits` counts post-enumeration hits before primitivity/
  non-rotation/canonical-dedup/profile-recheck (the note calls them "raw
  (3,3) hits"); this is consistent with the code and not misleading in
  context.
- `process_base` expands all small-`D` deltas for each processed base and
  dedupes unique pairs globally; per-source base dedup is local. In this
  run random/local sources produced no small-D base, and the 246
  per-source unique structured bases give 565 total small-D `(a,delta)`
  expansions (including any extra small-D deltas found by
  `all_small_D_deltas` on a structured base), so the expansion count is a
  base/shift-pair count as named, not a base count.
- The note gives structure counts but not the aggregate `D` counts
  (`{4:7586, 5:5784}`); these are implied by the structure table
  (`(1,0,4)+(2,2,4)=7586`, `(1,1,5)=5784`) and match the verifier output.

## 4. Verdict

**PASS (no repairs).**

The targeted L=116 `(3,3)` search is reproducible as stated, the reported
counts/profile/structure/max-beta values match the verifier output, the
note keeps the required scope/epistemic caveats (targeted range only, no
nonexistence, no O1/BAL-BL-SEP/milestone closure, O1 requires `L > L_cp`
and residual-menu/singleton-fibre context), and the scope lock
(`epsilon=1/20`) is respected.

## Ledger

**Question:** Is the `b2b715f4` targeted `B=L=116` balanced `(3,3)` search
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
`epsilon=1/20`; `B=L=116`, `4|L`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h>=L>=2`; balanced
equal-composition pairs.

**Evidence:** target commit
`b2b715f4c04771ea4717708993623fb50e638b1e`; local runs
`python3 -I docs/research/verify_506_bl_balanced_33_l116_search.py`
(`OK (60129 checks)`, exit 0), `--mutate` (`MUTATION FAIL (2 bad cases)`,
exit 1), `python3 scripts/check-research-docs.py` (pass). Independent Phi
recomputation matched the note's displayed values.

**Failed approaches / limitations:** No repairs needed. Audit limitations
mirror the note: targeted named-family search only; random/local bases
found no `D_a(delta)<=6`; sampled D=6 `(3,3)` and single-cycle
`D=5 (5)` / `D=6 (6)` families yielded no sampled balanced primitive base
in this seed/budget and no `(0,0,6)` pair was realized in this range; no
exhaustive L=116 search.

**Recommended next packet:** (a) targeted explicit `L=120` search (next
`4|L` after 116) with the same D/shift construction, extending the 72+
series; or (b) widen the structured D=6 base families at `L=116`
(especially `(3,3)`, `(2,2,2)`, `(6)` cycle patterns and/or larger per-d
sampling / independent RNG streams) to test whether a profile-prefix
`(3,3)` pair with `D=6` / structure `(0,0,6)` appears.

**Branch:** `research/506-s51-bl-balanced-33-l116-search-audit-20261229`
**Commit:** (this commit)

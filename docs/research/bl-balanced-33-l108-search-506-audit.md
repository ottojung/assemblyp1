# Audit: `B = L` balanced `(3,3)` targeted `L=108` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS, no repairs).** Session 51,
2026-12-30, branch `research/506-s51-bl-balanced-33-l108-search-audit-20261229`,
based on target commit `07dd4d08f910edaf64836d908c249f21acc910ef`
(`research/506-s51-bl-balanced-33-l108-search-20261229`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Target and commands run

Target files (from `07dd4d08`):
- `docs/research/bl-balanced-33-l108-search-506.md`
- `docs/research/verify_506_bl_balanced_33_l108_search.py`

Commands run in this worktree:
- `python3 -I docs/research/verify_506_bl_balanced_33_l108_search.py`
  -> `OK (8335 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_33_l108_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed output matched the note's reported search numbers: random
2000/0 small-D, local 300/0, structured bases
115/1/27/0/2/8/0/3 (`D=4 (2,2)/(4)`, `D=6 (2,2,2)`, `D=5 (3,2)`,
`D=6 (4,2)/(3,3)`, `D=5 (5)`, `D=6 (6)`; total 156 unique structured
bases), 259 small-D `(a,delta)` pairs expanded, 852 raw `(3,3)` hits,
422 unique canonical balanced primitive non-rotation `(3,3)` pairs, D
counts `{4:339, 6:83}`, structure counts
`(0,0,6)=83,(1,0,4)=57,(1,1,5)=0,(2,2,4)=282` (three of the four
feasible `(3,3)` structures realized in this range; `(1,1,5)` not
realized because no `D=5` base/shift pair appeared in the sampled
sources), max beta `0.046995038944063185` at profile prefix
`[3,3,6,7,10,10,11,11,11,12,...]`, `D=6`, `(k,s,D)=(0,0,6)`. No
non-`SEP*` `(3,3)` witness found in this targeted range.

## 1. Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit verified | PASS | `07dd4d08f910edaf64836d908c249f21acc910ef` fetched and audited. |
| Verifier runs (`-I`) | PASS | `OK (8335 checks)`. |
| `--mutate` supported/fails | PASS | Exit 1, `MUTATION FAIL (2 bad cases)`. |
| `check-research-docs.py` | PASS | Passed. |
| Scope lock `epsilon=1/20` | PASS | Stated in title/body/ledger/assumptions; no other noise rates. |
| `B=L`, balanced, primitive, singleton own-length fibre, unknown length context | PASS | Stated consistently; search is at `L=108`, `B=L`, balanced primitive circular words. |
| No false exhaustiveness/nonexistence/closure claim | PASS | Note states "targeted explicit search", "No non-`SEP*` witness found in the searched range", "no nonexistence/closure claim", "not exhaustive over all balanced length-108 words", "covers the named sampled families, not all `D=4/5/6` bases", "negative evidence in a named range, not nonexistence". |
| O1/L_cp caveat | PASS | Imported residual-map fact states non-`SEP*` alone is not O1 residual membership and O1 still requires `L > L_cp(C,k)` plus residual-menu/singleton-fibre context; "What this does not claim" disclaims O1 closure / milestone 2 closure. |
| No general lower bound / no milestone completion claim | PASS | Explicitly disclaimed. |
| D/shift construction logic | PASS (audited) | For each tested `(a,delta)` with `D_a(delta) in {4,5,6}`, enumerates `S` with `ham(a,S)=3`, `ham(rot_delta(a),S)=3` by the exact mismatch-set decomposition (`target = D + e1 - e2 = tsize + k_eq_b`, `outside = e1 - tsize`), then checks balance, profile prefix `(3,3)`, primitivity, non-rotation, canonical dedup, and recomputes actual closest-two-shift structure `(k,s,D)`. The `D in {4,5,6}` restriction is justified by the imported 23struct feasible-table fact for `(3,3)`. |
| Profile/structure checks | PASS | Script recomputes full profile for canonical pair, checks `sd[0]==3,sd[1]==3`, profile sum `3L^2/4`, actual closest-shift `(k,s,D)` and feasibility; max-beta `D=6`, `(k,s,D)=(0,0,6)` confirmed by direct output. |
| Small-`L` sanity | PASS | `L=8`: 312 classes, 384 `(3,3)` pairs, D counts `{4:74,5:52,6:258}`, max beta `0.0533285222` (matches 23next). `L=12`: 30798 classes, 2736 pairs by full all-shift D/shift construction, D counts `{4:1573,5:138,6:1025}`, max beta `0.0469950389`; note explains the 23next 288-pair `h=L-1`-only count difference without contradiction. |
| Search ranges/claims | PASS | Ranges named and match output: 2000 random, 300 local (300-step transposition walk), structured cycle-pattern families D=4 (2,2)/(4), D=5 (3,2)/(5), D=6 (2,2,2)/(4,2)/(3,3)/(6) (per_d as in code). Note does not claim these cover all `D=4/5/6` bases. |
| Realized structures caveat | PASS | Note reports three of four feasible `(3,3)` structures realized (`(0,0,6),(1,0,4),(2,2,4)`); `(1,1,5)` absent because no `D=5` base/shift pair appeared in sampled sources. This is reported as a range limitation, not a structural obstruction claim. |
| `D=5` absence caveat | PASS | Note explicitly states sampled `D=5` families `(3,2)` and `(5)` yielded no `D=5` base in this sampled range and that absence of `(1,1,5)` is a range limitation. |
| Determinism / stdlib-only | PASS | Fixed seed `5063408`, stdlib only, `python3 -I` compatible. |
| No `sorry/admit/axiom` introduced | PASS | Python/note only. |

## 2. Repairs

None.

## 3. Non-blocking observations

- The verifier's `process_base` does not explicitly assert `balanced(a0)`;
  this is harmless because every base source enforces balance/primitivity
  (and L=12 uses canonical balanced classes). Not a correctness gap.
- The script stores `max_beta_33_ks` but does not print it; the printed
  profile/D/structure summary and direct execution confirm `(k,s,D)=(0,0,6)`,
  `D=6`.
- The mutation path still runs the full L=8/L=12/L=108 search before
  reporting the mutation failure (both sentinels accumulate). This is
  inefficient but not incorrect; the guard exits nonzero.
- `ok("G", stats["unique_33_nonsep"] == 0 or True, ...)` is vacuously true;
  harmless, but carries no information.
- The Phi numeric values stated in the note
  (`Phi(68,3,3)=0.39351...`, `Phi(72,3,3)=0.41666...`,
  `Phi(80,3,3)=0.46296...`, `Phi(84,3,3)=0.48610...`,
  `Phi(88,3,3)=0.50925...`, `Phi(92,3,3)=0.53240...`,
  `Phi(96,3,3)=0.55555...`, `Phi(100,3,3)=0.57869...`,
  `Phi(104,3,3)=0.60184...`, `Phi(108,3,3)=0.62499...`) were
  independently recomputed and match
  (`0.3935122643907526`, `0.4166600442313319`, `0.4629556045430466`,
  `0.4861033847606403`, `0.5092511649846218`, `0.5323989452104238`,
  `0.5555467254367446`, `0.5786945056632132`, `0.6018422858897240`,
  `0.6249900661162468`); the `...` displays are acceptable approximations.
- `total_33_hits` counts post-enumeration hits before primitivity/
  non-rotation/canonical-dedup/profile-recheck (the note calls them "raw
  (3,3) hits"); this is consistent with the code and not misleading in
  context.
- `process_base` expands all small-`D` deltas for each processed base and
  dedupes unique pairs globally; per-source base dedup is local. In this
  run there is no cross-source canonical-base overlap (156 per-source
  unique structured bases = 156 global structured, consistent with the
  note's total), so the reported 259 `(a,delta)` expansions / 852 raw
  hits are not inflated by cross-source double-processing.
- The note gives structure counts but not the aggregate `D` counts
  (`{4:339, 6:83}`); these are implied by the structure table
  (`(1,0,4)+(2,2,4)=339`, `(0,0,6)=83`) and match the verifier output.

## 4. Verdict

**PASS (no repairs).**

The targeted L=108 `(3,3)` search is reproducible as stated, the reported
counts/profile/structure/max-beta values match the verifier output, the
note keeps the required scope/epistemic caveats (targeted range only, no
nonexistence, no O1/BAL-BL-SEP/milestone closure, O1 requires `L > L_cp`
and residual-menu/singleton-fibre context), and the scope lock
(`epsilon=1/20`) is respected.

## Ledger

**Question:** Is the `07dd4d08` targeted `B=L=108` balanced `(3,3)` search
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
`epsilon=1/20`; `B=L=108`, `4|L`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h>=L>=2`; balanced
equal-composition pairs.

**Evidence:** target commit
`07dd4d08f910edaf64836d908c249f21acc910ef`; local runs
`python3 -I docs/research/verify_506_bl_balanced_33_l108_search.py`
(`OK (8335 checks)`, exit 0), `--mutate` (`MUTATION FAIL (2 bad cases)`,
exit 1), `python3 scripts/check-research-docs.py` (pass). Independent Phi
recomputation matched the note's displayed values.

**Failed approaches / limitations:** No repairs needed. Audit limitations
mirror the note: targeted named-family search only; random/local bases
found no `D_a(delta)<=6`; structured `D=5` sampled families `(3,2),(5)`
yielded no sampled balanced primitive `D=5` base in this seed/budget, so
`(1,1,5)` was not realized; no exhaustive L=108 search.

**Recommended next packet:** (a) targeted explicit `L=112` search (next
`4|L` after 108) with the same D/shift construction, extending the 72+
series; or (b) widen the structured `D=5 (3,2),(5)` base families at
`L=108` (larger per-d sampling / independent RNG streams) to test whether
a `D=5` base appears and realize/check `(1,1,5)`.

**Branch:** `research/506-s51-bl-balanced-33-l108-search-audit-20261229`
**Commit:** (this commit)

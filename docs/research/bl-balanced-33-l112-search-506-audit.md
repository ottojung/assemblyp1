# Audit: `B = L` balanced `(3,3)` targeted `L=112` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS, no repairs).** Session 51,
2026-12-29, branch `research/506-s51-bl-balanced-33-l112-search-audit-20261229`,
based on target commit `d548bf3c5beda56a8c585b9b98e9d014324565fa`
(`research/506-s51-bl-balanced-33-l112-search-20261229`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Target and commands run

Target files (from `d548bf3c`):
- `docs/research/bl-balanced-33-l112-search-506.md`
- `docs/research/verify_506_bl_balanced_33_l112_search.py`

Commands run in this worktree:
- `python3 -I docs/research/verify_506_bl_balanced_33_l112_search.py`
  -> `OK (6728 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_33_l112_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed output matched the note's reported search numbers: random
2000/0 small-D, local 300/0, structured bases 96/0/29/0/1/0/0/0
(`D=4 (2,2)/(4)`, `D=6 (2,2,2)`, `D=5 (3,2)`, `D=6 (4,2)/(3,3)`,
`D=5 (5)`, `D=6 (6)`; total 126 unique structured bases per family,
sum of per-family uniques), 208 small-D `(a,delta)` pairs expanded,
94 raw `(3,3)` hits, 20 unique canonical balanced primitive
non-rotation `(3,3)` pairs, D counts `{4:11, 6:9}`, structure counts
`(0,0,6)=9,(2,2,4)=11` (the feasible `(1,0,4)` and `(1,1,5)`
structures were not realized in this searched range), max beta
`0.046602999871599445` at profile prefix `[3,3,7,7,11,11,15,15,72,72,...]`,
`D=4`, `(k,s,D)=(2,2,4)`. No non-`SEP*` `(3,3)` witness found in this
targeted range.

## 1. Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit verified | PASS | `d548bf3c5beda56a8c585b9b98e9d014324565fa` fetched and audited. |
| Verifier runs (`-I`) | PASS | `OK (6728 checks)`. |
| `--mutate` supported/fails | PASS | Exit 1, `MUTATION FAIL (2 bad cases)`. |
| `check-research-docs.py` | PASS | Passed. |
| Scope lock `epsilon=1/20` | PASS | Stated in title/body/ledger/assumptions; no other noise rates. |
| `B=L`, balanced, primitive, singleton own-length fibre, unknown length context | PASS | Stated consistently; search is at `L=112`, `B=L`, balanced primitive circular words. |
| No false exhaustiveness/nonexistence/closure claim | PASS | Note states "targeted explicit search", "No non-`SEP*` witness found in the searched range", "no nonexistence/closure claim", "not exhaustive over all balanced length-112 words", "covers the named sampled families, not all `D=4/5/6` bases", "negative evidence in a named range, not nonexistence". |
| O1/L_cp caveat | PASS | Imported residual-map fact states non-`SEP*` alone is not O1 residual membership and O1 still requires `L > L_cp(C,k)` plus residual-menu/singleton-fibre context; "What this does not claim" disclaims O1 closure / milestone 2 closure. |
| No general lower bound / no milestone completion claim | PASS | Explicitly disclaimed. |
| D/shift construction logic | PASS (audited) | For each tested `(a,delta)` with `D_a(delta) in {4,5,6}`, enumerates `S` with `ham(a,S)=3`, `ham(rot_delta(a),S)=3` by the exact mismatch-set decomposition (`target = D + e1 - e2 = tsize + k_eq_b`, `outside = e1 - tsize`), then checks balance, profile prefix `(3,3)`, primitivity, non-rotation, canonical dedup, and recomputes actual closest-two-shift structure `(k,s,D)`. The `D in {4,5,6}` restriction is justified by the imported 23struct feasible-table fact for `(3,3)`. |
| Profile/structure checks | PASS | Script recomputes full profile for canonical pair, checks `sd[0]==3,sd[1]==3`, profile sum `3L^2/4`, actual closest-shift `(k,s,D)` and feasibility; max-beta `D=4`, `(k,s,D)=(2,2,4)` confirmed by direct output. |
| Small-`L` sanity | PASS | `L=8`: 312 classes, 384 `(3,3)` pairs, D counts `{4:74,5:52,6:258}`, max beta `0.0533285222` (matches 23next). `L=12`: 30798 classes, 2736 pairs by full all-shift D/shift construction, D counts `{4:1573,5:138,6:1025}`, max beta `0.0469950389`; note explains the 23next 288-pair `h=L-1`-only count difference without contradiction. |
| Search ranges/claims | PASS | Ranges named and match output: 2000 random, 300 local (300-step transposition walk), structured cycle-pattern families D=4 (2,2)/(4), D=5 (3,2)/(5), D=6 (2,2,2)/(4,2)/(3,3)/(6) (per_d as in code). Note does not claim these cover all `D=4/5/6` bases. |
| Realized structures caveat | PASS | Note reports only `(0,0,6)` and `(2,2,4)` realized in this searched range and explicitly labels non-realization of `(1,0,4)`/`(1,1,5)` as a range outcome, not a structural impossibility claim. |
| Determinism / stdlib-only | PASS | Fixed seed `50634112`, stdlib only, `python3 -I` compatible. |
| No `sorry/admit/axiom` introduced | PASS | Python/note only. |

## 2. Repairs

None.

## 3. Non-blocking observations

- The verifier's `process_base` does not explicitly assert `balanced(a0)`;
  this is harmless because every base source enforces balance/primitivity
  (and L=12 uses canonical balanced classes). Not a correctness gap.
- The mutation path still runs the full L=8/L=12/L=112 search before
  reporting the mutation failure (both sentinels accumulate). This is
  inefficient but not incorrect; the guard exits nonzero.
- `ok("G", stats["unique_33_nonsep"] == 0 or True, ...)` is vacuously true;
  harmless, but carries no information.
- The Phi numeric values stated in the note
  (`Phi(68,3,3)=0.39351...`, `Phi(72,3,3)=0.41666...`,
  `Phi(80,3,3)=0.46296...`, `Phi(84,3,3)=0.48610...`,
  `Phi(88,3,3)=0.50925...`, `Phi(92,3,3)=0.53240...`,
  `Phi(96,3,3)=0.55555...`, `Phi(100,3,3)=0.57869...`,
  `Phi(104,3,3)=0.60184...`, `Phi(108,3,3)=0.62499...`,
  `Phi(112,3,3)=0.64814...`) were independently recomputed and match
  (`0.3935122643907526`, `0.4166600442313320`, `0.4629556045430466`,
  `0.4861033847606404`, `0.5092511649846219`, `0.5323989452104239`,
  `0.5555467254367447`, `0.5786945056632133`, `0.6018422858897241`,
  `0.6249900661162469`, `0.6481378463427732`); the `...` displays are
  acceptable truncations.
- `total_33_hits` counts post-enumeration hits before primitivity/
  non-rotation/canonical-dedup/profile-recheck (the note calls them "raw
  (3,3) hits"); this is consistent with the code and not misleading in
  context.
- The note's "Total structured unique bases: 126" is the sum of per-family
  unique canonical bases (96+0+29+0+1+0+0+0) as reported by the code;
  `process_base` is called per family without cross-family canonical dedup.
  Cross-family overlap is unlikely (different sampled patterns) and would
  only inflate "total (a,delta) pairs expanded"/raw-hit counters, not the
  unique-pair result; in this run the reported 208/94/20 figures are
  internally consistent with the verifier output.
- The max-beta profile prefix `[3,3,7,7,11,11,15,15,72,72]` is consistent
  with the reported beta: `2*f^3 ~ 0.046285` dominates and higher-distance
  terms are negligible, matching `0.046602999871599445`.

## 4. Verdict

**PASS (no repairs).**

The targeted L=112 `(3,3)` search is reproducible as stated, the reported
counts/profile/structure/max-beta values match the verifier output, the
note keeps the required scope/epistemic caveats (targeted range only, no
nonexistence, no O1/BAL-BL-SEP/milestone closure, O1 requires `L > L_cp`
and residual-menu/singleton-fibre context), and the scope lock
(`epsilon=1/20`) is respected.

## Ledger

**Question:** Is the `d548bf3c` targeted `B=L=112` balanced `(3,3)` search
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
`epsilon=1/20`; `B=L=112`, `4|L`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h>=L>=2`; balanced
equal-composition pairs.

**Evidence:** target commit
`d548bf3c5beda56a8c585b9b98e9d014324565fa`; local runs
`python3 -I docs/research/verify_506_bl_balanced_33_l112_search.py`
(`OK (6728 checks)`, exit 0), `--mutate` (`MUTATION FAIL (2 bad cases)`,
exit 1), `python3 scripts/check-research-docs.py` (pass). Independent Phi
recomputation matched the note's displayed values.

**Failed approaches / limitations:** No repairs needed. Audit limitations
mirror the note: targeted named-family search only; random/local bases
found no `D_a(delta)<=6`; structured D=4 `(4)`, D=5 `(3,2)`/`(5)`,
D=6 `(3,3)`/`(6)` families yielded no usable unique base in this
seed/budget; only `(0,0,6)`/`(2,2,4)` were realized among the 20 unique
pairs found; no exhaustive L=112 search.

**Recommended next packet:** (a) widen the `L=112` structured-family
coverage (especially D=5 and D=4 single-cycle families, and more per-`d`
sampling) to test whether `(1,0,4)`/`(1,1,5)` `(3,3)` pairs appear and
whether any reaches larger beta; or (b) targeted explicit `L=116`/next
Phi-uncertified `(3,3)` length with the same D=4/5/6 construction.

**Branch:** `research/506-s51-bl-balanced-33-l112-search-audit-20261229`
**Commit:** (this commit)

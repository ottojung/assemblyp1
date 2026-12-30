# Audit: `B = L` balanced `(3,3)` targeted `L=92` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS, no repairs).** Session 51,
2026-12-30, branch `research/506-s51-bl-balanced-33-l92-search-audit-20261229`,
based on target commit `74f9d17393bfeb3b008d33dc9639efee341dc58c`
(`research/506-s51-bl-balanced-33-l92-search-20261229`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Target and commands run

Target files (from `74f9d173`):
- `docs/research/bl-balanced-33-l92-search-506.md`
- `docs/research/verify_506_bl_balanced_33_l92_search.py`

Commands run in this worktree:
- `python3 -I docs/research/verify_506_bl_balanced_33_l92_search.py`
  -> `OK (7811 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_33_l92_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed output matched the note's reported search numbers: random
2000/0 small-D, local 300/0, structured bases
75/0/19/0/1/0/0/1 (D=4 (2,2)/(4), D=6 (2,2,2), D=5 (3,2), D=6 (4,2),
D=6 (3,3), D=5 (5), D=6 (6); total 96), 101 small-D `(a,delta)` pairs
expanded, 584 raw `(3,3)` hits, 292 unique canonical balanced
primitive non-rotation `(3,3)` pairs, D counts `{4:292}`,
structure counts `(2,2,4)=292`, max beta `0.04629556045305518` at
profile prefix `[3,3,48,48,50,50,60,60,61,61,...]`, `D=4`, `(k,s)=(2,2)`.

## 1. Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit verified | PASS | `74f9d17393bfeb3b008d33dc9639efee341dc58c` fetched and audited. |
| Verifier runs (`-I`) | PASS | `OK (7811 checks)`. |
| `--mutate` supported/fails | PASS | Exit 1, `MUTATION FAIL (2 bad cases)`. |
| `check-research-docs.py` | PASS | Passed. |
| Scope lock `epsilon=1/20` | PASS | Stated in title/body/ledger/assumptions; no other noise rates. |
| `B=L`, balanced, primitive, singleton own-length fibre, unknown length context | PASS | Stated consistently; search is at `L=92`, `B=L`, balanced primitive circular words. |
| No false exhaustiveness/nonexistence/closure claim | PASS | Note states "targeted explicit search", "No non-`SEP*` witness found in the searched range", "no nonexistence/closure claim", "not exhaustive over all balanced length-92 words", "covers the named sampled families, not all possible D=4/5/6 bases or all balanced length-92 words", "negative evidence in a named range, not nonexistence". |
| O1/L_cp caveat | PASS | Imported residual-map fact states non-`SEP*` alone is not O1 residual membership and O1 still requires `L > L_cp(C,k)` plus residual-menu/singleton-fibre context; "What this does not claim" disclaims O1 closure / milestone 2 closure. |
| No general lower bound / no milestone completion claim | PASS | Explicitly disclaimed. |
| D/shift construction logic | PASS (audited) | For each tested `(a,delta)` with `D_a(delta) in {4,5,6}`, enumerates `S` with `ham(a,S)=3`, `ham(rot_delta(a),S)=3` by the exact mismatch-set decomposition (`target = D + e1 - e2 = tsize + k_eq_b`, `outside = e1 - tsize`), then checks balance, profile prefix `(3,3)`, primitivity, non-rotation, canonical dedup, and recomputes actual closest-two-shift structure `(k,s,D)`. The `D in {4,5,6}` restriction is justified by the imported 23struct feasible-table fact for `(3,3)`. |
| Profile/structure checks | PASS | Script recomputes full profile for canonical pair, checks `sd[0]==3,sd[1]==3`, profile sum `3L^2/4`, actual closest-shift `(k,s,D)` and feasibility; max-beta `(k,s)=(2,2)`, `D=4` confirmed by direct output. |
| Small-`L` sanity | PASS | `L=8`: 312 classes, 384 `(3,3)` pairs, D counts `{4:74,5:52,6:258}`, max beta `0.0533285222` (matches 23next). `L=12`: 30798 classes, 2736 pairs by full all-shift D/shift construction, D counts `{4:1573,5:138,6:1025}`, max beta `0.0469950389`; note explains the 23next 288-pair `h=L-1`-only count difference without contradiction. |
| Search ranges/claims | PASS | Ranges named and match output: 2000 random, 300 local (300-step transposition walk), structured cycle-pattern families D=4 (2,2)/(4), D=5 (3,2), D=6 (2,2,2)/(4,2)/(3,3), D=5 (5), D=6 (6) (per_d as in code: 400/2000/200/400/400/400/2000/2000). Note does not claim these cover all `D=4/5/6` bases. |
| Determinism / stdlib-only | PASS | Fixed seed `5063392`, stdlib only, `python3 -I` compatible. |
| No `sorry/admit/axiom` introduced | PASS | Python/note only. |

## 2. Repairs

None.

## 3. Non-blocking observations

- The verifier's `process_base` does not explicitly assert `balanced(a0)`;
  this is harmless because every base source enforces balance/primitivity
  (and L=12 uses canonical balanced classes). Not a correctness gap.
- The script does not print `max_beta_33_ks`, but it stores it; the
  printed profile/D/structure summary and direct execution confirm
  `(k,s)=(2,2)`, `D=4`.
- The mutation path still runs the full L=8/L=12/L=92 search before
  reporting the mutation failure (both sentinels accumulate). This is
  inefficient but not incorrect; the guard exits nonzero.
- `ok("G", stats["unique_33_nonsep"] == 0 or True, ...)` is vacuously true;
  harmless, but carries no information.
- The Phi numeric values stated in the note
  (`Phi(68,3,3)=0.39351...`, `Phi(72,3,3)=0.41666...`,
  `Phi(80,3,3)=0.46296...`, `Phi(84,3,3)=0.48610...`,
  `Phi(88,3,3)=0.50924...`, `Phi(92,3,3)=0.53239...`) were independently
  recomputed and match (`0.3935122643907526`, `0.416660044231332`,
  `0.46295560454304663`, `0.48610338476064036`, `0.5092511649846219`,
  `0.5323989452104239`).
- `total_33_hits` counts post-enumeration hits before primitivity/
  non-rotation/canonical-dedup/profile-recheck (the note calls them "raw
  (3,3) hits"); this is consistent with the code and not misleading in
  context.
- The note's per-d sampling budgets are only partially stated inline
  (S4/S6-S9 give per-d; S3/S5 omit it in text), but the code is explicit
  and the reported unique-base counts match the run.

## 4. Verdict

**PASS (no repairs).**

The targeted L=92 `(3,3)` search is reproducible as stated, the reported
counts/profile/structure/max-beta values match the verifier output, the
note keeps the required scope/epistemic caveats (targeted range only, no
nonexistence, no O1/BAL-BL-SEP/milestone closure, O1 requires `L > L_cp`
and residual-menu/singleton-fibre context), and the scope lock
(`epsilon=1/20`) is respected.

## Ledger

**Question:** Is the `74f9d173` targeted `B=L=92` balanced `(3,3)` search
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
`epsilon=1/20`; `B=L=92`, `4|L`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h>=L>=2`; balanced
equal-composition pairs; 23struct feasible `(k,s,D)` table imported as
stated.

**Evidence:** `python3 -I docs/research/verify_506_bl_balanced_33_l92_search.py`
-> `OK (7811 checks)`; `python3 -I docs/research/verify_506_bl_balanced_33_l92_search.py --mutate`
-> `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate` (exit 1);
`python3 scripts/check-research-docs.py` -> pass; independent Phi recomputation
gave `Phi(68,3,3)=0.3935122643907526`, `Phi(72,3,3)=0.416660044231332`,
`Phi(80,3,3)=0.46295560454304663`, `Phi(84,3,3)=0.48610338476064036`,
`Phi(88,3,3)=0.5092511649846219`, `Phi(92,3,3)=0.5323989452104239`.

**Failed approaches / limitations:** No exhaustive L=92 balanced-pair
enumeration was attempted or claimed; random/local base generation found no
`D_a(delta)<=6` bases at `L=92`. The structured `D=4` `(4)`, `D=5` `(3,2)`,
`D=5` `(5)`, and `D=6` `(3,3)` families yielded no sampled balanced primitive
base in this seed/budget, and `D=6` `(6)` yielded one sampled base but no
`(3,3)` pair in this range. The audit does not promote the negative search
result to nonexistence.

**Recommended next packet:** Either widen the structured `D=5`/`D=6` base
families at `L=92` (alternative divisor-cycle constructions / larger
per-d sampling) and record whether any additional structures or larger
beta appear, or do the skipped `L=76` / `L=88` Phi-uncertified targeted
search with the same D/shift construction to close those gaps in the 72+
series; any follow-up must keep the same scope/epistemic caveats.

**Branch:** `research/506-s51-bl-balanced-33-l92-search-audit-20261229`
**Commit:** (this audit commit)

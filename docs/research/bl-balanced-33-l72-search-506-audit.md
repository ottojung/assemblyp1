# Audit: `B = L` balanced `(3,3)` targeted `L=72` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS with repairs).** Session 51,
2026-12-29, branch `research/506-s51-bl-balanced-33-l72-search-audit-20261229`,
based on target commit `b5938ad389c201a7fca220b3bf1438656ecd1df9`
(`research/506-s51-bl-balanced-33-l72-search-20261229`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Target and commands run

Target files (from `b5938ad`):
- `docs/research/bl-balanced-33-l72-search-506.md`
- `docs/research/verify_506_bl_balanced_33_l72_search.py`

Commands run in this worktree:
- `python3 -I docs/research/verify_506_bl_balanced_33_l72_search.py`
  -> `OK (7510 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_33_l72_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed output matched the note's reported search numbers: random
2000/0 small-D, local 300/0, structured bases 135/1/25/1/2/18/5/5 (total
192), 324 small-D `(a,delta)` pairs expanded, 484 raw `(3,3)` hits, 218
unique canonical balanced primitive non-rotation `(3,3)` pairs, D counts
`{4:81,5:11,6:126}`, structure counts
`(0,0,6)=126,(1,0,4)=39,(1,1,5)=11,(2,2,4)=42`, max beta
`0.05332852221664231` at profile prefix `[3,3,4,7,7,8,8,8,52,52,...]`,
`D=6`, `(k,s)=(0,0)`.

## 1. Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit verified | PASS | `b5938ad389c201a7fca220b3bf1438656ecd1df9` fetched and audited. |
| Verifier runs (`-I`) | PASS | `OK (7510 checks)`. |
| `--mutate` supported/fails | PASS | Exit 1, `MUTATION FAIL (2 bad cases)`. |
| `check-research-docs.py` | PASS | Passed after repair R-001. |
| Scope lock `epsilon=1/20` | PASS | Stated in title/body/ledger/assumptions; no other noise rates. |
| `B=L`, balanced, primitive, singleton own-length fibre, unknown length context | PASS | Stated consistently; search is at `L=72`, `B=L`, balanced primitive circular words. |
| No false exhaustiveness/nonexistence/closure claim | PASS | Note states "targeted explicit search", "No non-`SEP*` witness found in the searched range", "no nonexistence/closure claim", "not exhaustive over all balanced length-72 words", "covers those named families, not all possible D=4/5/6 bases or all balanced length-72 words", "negative evidence in a named range, not nonexistence". |
| O1/L_cp caveat | PASS | Imported residual-map fact states non-`SEP*` alone is not O1 residual membership and O1 still requires `L > L_cp(C,k)` plus residual-menu/singleton-fibre context; result says "No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure". |
| No general lower bound / no milestone completion claim | PASS | Explicitly disclaimed. |
| D/shift construction logic | PASS (audited) | For each tested `(a,delta)` with `D_a(delta) in {4,5,6}`, enumerates `S` with `ham(a,S)=3`, `ham(rot_delta(a),S)=3` by the exact mismatch-set decomposition (`target=D`, `outside=e1-tsize`), then checks balance, profile prefix `(3,3)`, primitivity, non-rotation, canonical dedup, and recomputes actual closest-two-shift structure `(k,s,D)`. The `D in {4,5,6}` restriction is justified by the imported 23struct feasible-table fact for `(3,3)`. |
| Profile/structure checks | PASS | Script recomputes full profile for canonical pair, checks `sd[0]==3,sd[1]==3`, profile sum `3L^2/4`, actual closest-shift `(k,s,D)` and feasibility; max-beta `(k,s,D)=(0,0,6)` confirmed by direct module call. |
| Small-`L` sanity | PASS | `L=8`: 312 classes, 384 `(3,3)` pairs, D counts `{4:74,5:52,6:258}`, max beta `0.0533285222` (matches 23next). `L=12`: 30798 classes, 2736 pairs by full all-shift D/shift construction, D counts `{4:1573,5:138,6:1025}`, max beta `0.0469950389`; note explains the 23next 288-pair `h=L-1`-only count difference without contradiction. |
| Search ranges/claims | PASS | Ranges are named (2000 random, 300 local 300-step, structured cycle-pattern families for D=4 (2,2)/(4), D=5 (3,2)/(5), D=6 (2,2,2)/(4,2)/(3,3)/(6); per_d as in code). Note does not claim these cover all `D=4/5/6` bases. |
| Determinism / stdlib-only | PASS | Fixed seed `5063372`, stdlib only, `python3 -I` compatible. |
| No `sorry/admit/axiom` introduced | PASS | Python/note only. |

## 2. Repairs

- **R-001 (doc/evidence mismatch, repaired in this audit branch):** the
  note reported the mutation output as `MUTATION FAIL (1 bad cases): MUT:
  forced failure`, but the verifier emits two mutation failures under
  `--mutate` (`MUT: forced failure` at block B and `mutation sentinel:
  expected under --mutate` at block G). Updated the two note lines to match
  the actual observed output. No mathematical claim changed.

## 3. Non-blocking observations

- The verifier's `process_base` does not explicitly assert `balanced(a0)`;
  this is harmless because every base source enforces balance/primitivity
  (and L=12 uses canonical balanced classes). Not a correctness gap.
- The script prints no explicit `max_beta_33_ks` summary field, but stores
  it; direct module invocation confirmed `(0,0)`, matching the note.
- The mutation path still runs the full L=8/L=12/L=72 search before
  reporting the mutation failure (both sentinels accumulate). This is
  inefficient but not incorrect; the guard exits nonzero.

## 4. Verdict

**PASS with repairs (R-001).**

The targeted L=72 `(3,3)` search is reproducible as stated, the reported
counts/profile/structure/max-beta values match the verifier output, the
note keeps the required scope/epistemic caveats (targeted range only, no
nonexistence, no O1/BAL-BL-SEP/milestone closure, O1 requires `L > L_cp`
and residual-menu/singleton-fibre context), and the scope lock
(`epsilon=1/20`) is respected. R-001 repairs a minor mutation-output
documentation mismatch only.

## Ledger

**Question:** Is the `b5938ad` targeted `B=L=72` balanced `(3,3)` search
note/script for #506 (M2, exactly `epsilon=1/20`) reproducible and
correctly scoped?

**Result:** PASS with repairs (R-001). Verifier and mutation guard run as
expected; reported search ranges/counts/structures/max-beta match observed
output. The note makes no false exhaustiveness/nonexistence/closure claim
and retains the O1/L_cp residual-menu caveat and `epsilon=1/20` scope lock.

**Epistemic class:** independent audit of a finite targeted computational
search note/script (numerical/exact-integer checks as implemented). Not a
proof of nonexistence, not O1 closure, not milestone 2 closure, not
Lean-checked.

**Assumptions:** scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon=1/20`; `B=L=72`, `4|L`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h>=L>=2`; balanced
equal-composition pairs; 23struct feasible `(k,s,D)` table imported as
stated.

**Evidence:** `python3 -I docs/research/verify_506_bl_balanced_33_l72_search.py`
-> `OK (7510 checks)`; `python3 -I docs/research/verify_506_bl_balanced_33_l72_search.py --mutate`
-> `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate` (exit 1);
`python3 scripts/check-research-docs.py` -> pass; direct module check
confirmed `max_beta_33_ks=(0,0), D=6, max_beta=0.05332852221664231`.

**Failed approaches / limitations:** No exhaustive L=72 balanced-pair
enumeration was attempted or claimed; random/local base generation found no
`D_a(delta)<=6` bases at `L=72`. The audit does not promote the negative
search result to nonexistence.

**Recommended next packet:** Either widen the structured `D=4/5/6` base
family (as the source note suggests) while keeping the exact `(3,3)`
realizer/profile checks, or move to the next Phi-uncertified `(e1,e2)`/`L`
case; any follow-up must keep the same scope/epistemic caveats.

**Branch:** `research/506-s51-bl-balanced-33-l72-search-audit-20261229`
**Commit:** (this audit commit)

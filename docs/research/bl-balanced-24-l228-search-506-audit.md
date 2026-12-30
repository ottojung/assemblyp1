# Audit: balanced `(2,4)` `L=228` targeted search (`epsilon=1/20`)

Status: **independent audit note (finite verifier replay + source/claim
check); not Lean-checked; no new mathematical claim.**
Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-l228-search-audit-20261229`, based on target
branch `research/506-s51-bl-balanced-24-l228-search-20261229`
(commit `9cd8a87e741934e83a31cdc032e63df0a20f3a80`, verified by
`git rev-parse FETCH_HEAD` after fetch).

Audited artifacts:
- `docs/research/bl-balanced-24-l228-search-506.md`
- `docs/research/verify_506_bl_balanced_24_l228_search.py`

Scope lock (checked): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Exactly `epsilon=1/20` symmetric substitution, primitive circular singleton
own-length `L`-spectrum fibre, unknown length `h>=L>=2`, branching allowed,
`n` iid uniform-start oriented reads of common length `L`, estimator gets
neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and
`0<delta<=1/8`, worst-case word-RAM `O(nL)`. No other noise rates, no fixed-`L`
extension as the goal, no known-length-only algorithm, no heterogeneous read
lengths, no general lower bound, no closure claim.

## Commands run

- `python3 -I docs/research/verify_506_bl_balanced_24_l228_search.py`
  -> `OK (6853 checks)` (exit 0), matching the note.
- `python3 -I docs/research/verify_506_bl_balanced_24_l228_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): Phi(228,2,4) treated as certified; witness guard would miss beta=0.41`
  (exit 1), matching the note.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`.

## Checklist

| Item | Result | Notes |
|---|---|---|
| Target commit/branch verified | PASS | `FETCH_HEAD` = `9cd8a87e741934e83a31cdc032e63df0a20f3a80`; audit branch based on `FETCH_HEAD`. |
| Scope lock `epsilon=1/20` present | PASS | Stated in title/header/assumptions/ledger; no other rates. |
| No false nonexistence/closure claim | PASS | "No non-`SEP*` witness in the searched range" / "No witness in searched range" / "no nonexistence or closure claim" repeated; section 3 lists non-claims. |
| O1/`L_cp` caveat present | PASS | Section 0 imports O1/`L_cp` as separate from non-`SEP*`; section 3/ledger/recommended next packet repeat the caveat. |
| Arithmetic: `L=228,m=57,M=38982,n'=226,total_excess=12546,cap=224,k=56,rem=2` | PASS | Independently rechecked; matches verifier `[C]`. |
| Phi-extremal profile/beta | PASS | `(2, 4*57, 226, 228*169)`, beta `0.457250... > 0.40`; verifier prints identical value. |
| 4k lower bound | PASS | `f^2+56*f^4+171*f^228 = 0.450653... > 0.40`; tail negligible at displayed precision; verifier confirms. |
| 4k threshold claim `m=49/50` (`L=196/200`) | PASS | Verifier `[C]` checks `lb49 < 0.40 < lb50 < ...`. |
| Feasible `(2,4)` `(k,s,D)` table | PASS | `(0,0,6),(1,0,4),(1,1,5),(2,2,4)` from formula + balanced floor/triangle; verifier `[B]` checks formula and sampled/exhaustive-small consistency. |
| Search ranges stated and match code | PASS | `S_m` swaps `m in {56,57}` (`L=224/228`, `19494` swaps at `m=57` = `6*m^2`), `B_m` swaps `m=57`, 6 random balanced primitive `S` swap scans, 200 candidate second swaps disjoint from `{0,4}` in the `(2,2)+second-swap` construction, 80 random balanced primitive non-rotation pair samples. |
| Reported counts/betas/structures match replay | PASS | `S_56`: 2970 hits, beta min=max `0.122814...`, structures `{(0,0,6):2862,(1,0,4):108}`. `S_57`: 3080, `0.123350...`, `{(0,0,6):3024,(1,0,4):56}`. `B_57`: 448, max `0.094503...`, all `(0,0,6)`. Random-S: 6 checked, 0 `(2,4)`. `(2,2)+second-swap`: 0 found. Random pairs: 80 samples, 0 `(2,4)`. |
| No-witness claim scoped to searched range | PASS | Script fails on any non-`SEP*` `(2,4)` witness; no global nonexistence claim made. |
| Verifier is stdlib-only/deterministic | PASS | Uses `random`, `decimal`, `collections`, `sys`; fixed seeds / fixed bases. |
| Mutation check behaves as stated | PASS | Exits 1 with the reported two bad cases. |
| Referenced notes exist | PASS | All note references named in the audited note resolve under `docs/research/`. |
| Model/scope consistency | PASS | Balanced equal-composition, primitive, not rotations, `B=L`, `4|L`, `epsilon=1/20`; no other noise rates; no lower-bound/closure claim. |

## Minor observations (no repair required)

- R-none: The note says "200 disjoint second swaps were tested"; the code
  slices the first 200 shuffled candidates disjoint from `{0,4}` and then
  applies cheap filters (`g[p]==g[q]`, balance/primitive, `e0==4`). In this
  construction `e0==4` is structurally guaranteed and the swaps preserve
  balance, so this is only a wording ambiguity (disjoint from the first swap
  positions, not pairwise-disjoint from each other); it does not affect the
  negative result.
- R-none: In `[D]` the script hardcodes `r1=0` when classifying `(2,4)` swap
  hits and assumes `r2` is the first `r>=1` with distance 4. This is safe for
  the reported `S_m/B_m` hits (a replay sanity check for `S_57` found
  `r1=0` unique for all 3080 hits) but would be fragile as a general-purpose
  classifier. The note's claims do not depend on generality.
- R-none: Swap searches do not explicitly exclude rotation-equivalent `g`
  (outside the model); such a case would appear as `e1=0`, not a `(2,4)` hit,
  so it cannot create a false witness/non-witness confusion for the stated
  claim. Random-pair sampling does exclude rotations.

## Verdict

**PASS.**

The audited note's scoped claims are supported by the cited verifier replay:
constants/threshold arithmetic, feasible `(2,4)` structure table, `L=228`
Phi-extremal/4k-lower-bound calculation, and the reported targeted-search
ranges/counts/structures all match. The note keeps the required caveats:
no nonexistence/closure, O1/`L_cp` residual-menu obligations remain separate
from non-`SEP*`, and scope is locked to exactly `epsilon=1/20` milestone 2.

## Ledger

- Question: Is `docs/research/bl-balanced-24-l228-search-506.md` (commit
  `9cd8a87e741934e83a31cdc032e63df0a20f3a80`) supported by its verifier and
  free of false scope/closure/nonexistence claims?
- Result: PASS. Verifier replay `OK (6853 checks)`; mutation exits 1 with the
  reported two bad cases; `check-research-docs.py` passes. No repair needed.
- Epistemic class: audit / finite verifier replay (not Lean-checked; no new
  mathematical claim).
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
  `epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition primitive pairs.
- Evidence: commands above; direct source inspection of the note and verifier;
  arithmetic spot-checks; reference-file existence check; `S_57` `r1`-uniqueness
  sanity check.
- Failed approaches: none (audit only; no repair required).
- Recommended next packet: none from audit; follow the note's own next-packet
  suggestion only if it is promoted as a new scoped packet (explicit 4k
  deviation construction for `(2,4)`, with O1/`L_cp` residual-menu obligations
  checked separately if a witness is found).
- Branch: `research/506-s51-bl-balanced-24-l228-search-audit-20261229`
- Commit: (this commit)

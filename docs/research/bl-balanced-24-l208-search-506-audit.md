# Audit: balanced `(2,4)` `L=208` targeted search (exactly `epsilon = 1/20`)

Status: **independent audit note**. Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-l208-search-audit-20261229`, based on the
audited target branch/commit
`research/506-s51-bl-balanced-24-l208-search-20261229` at
`3bde1661073f42bd48f8a2d49ee6676316f3a6b4` (not on `origin/optimal-noisy`).

Audited object (code font, not a link to a different branch tip):
`docs/research/bl-balanced-24-l208-search-506.md` and
`docs/research/verify_506_bl_balanced_24_l208_search.py` at
`3bde1661073f42bd48f8a2d49ee6676316f3a6b4`.

Scope lock (audited; unchanged): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
issue #506 milestone 2 only. Exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No other noise rates, no closure claim, no
general lower bound.

## Checklist

| # | Check | Result | Notes |
|---|---|---|---|
| 1 | Scope lock present and correct | PASS | Note states exactly `epsilon=1/20`, `B=L>=4`, `4|L`, primitive circular singleton own-length `L`-spectrum fibre, unknown length `h>=L>=2` context via scope lock reference, balanced equal-composition; cites [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rates. |
| 2 | No false exhaustiveness / nonexistence / closure claim | PASS | Explicit: "no witness found in range; not Lean-checked; no nonexistence/closure claim", "No witness in searched range", "No proof that a 4k-deviation-set `(2,4)` realization is impossible at `L=208`", "No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure", "searches are finite/limited and not exhaustive over all balanced pairs". |
| 3 | O1/`L_cp` caveat present | PASS | §0 states "O1/`L_cp` residual-menu obligations remain separate from non-`SEP*`" (cites [bl-balanced-residual-506.md](bl-balanced-residual-506.md)). Recommended next packet also requires checking O1/`L_cp` and residual-menu obligations if a non-`SEP*` witness is found ("non-`SEP*` alone is not residual membership"). |
| 4 | Search ranges/claims match verifier | PASS | `L=208` (`m=52`). D-constraint targeted swap search on `g_m="TGTACGCA"+("TGCA")^(m-2)` and `S_m="CGTA"+("TGCA")^(m-1)`: verifier [D] finds feasible `D=4` deltas exactly `4,8,...,204` (51 per base), no `D=5/6` deltas, 10200 `(2,4)` realizations total, 0 non-`SEP*`, best beta `0.1206710003...` (matches run). `(2,2)`+second-swap (E1): 77 tries, 0 `(2,4)`, 0 non-`SEP*`. Random balanced D-targeted (E2): 4 bases, deltas `(D=4/5/6)=0/0/0`, 0 `(2,4)`, 0 non-`SEP*`. Random balanced pairs (E3): 120 checked, 0 `(2,4)`. All match verifier output. |
| 5 | Numeric/structural claims spot-checked | PASS | Independent Decimal spot checks: `Phi(192,2,4)=0.397877355869...` (certifies), `Phi(196..208,2,4)=0.404474345485..., 0.411071335102..., 0.417668324718..., 0.424265314334...` (uncertified/monotone). `L=208`: `M=32442`, `n=206`, `cap=204`, `total_excess=10406=51*204+2`, extremal profile `(2,4*52,206,208*154)` length 208 sum 32448, beta = `Phi(208,2,4)`. 4k lower bound `f^2+(m-1)*f^4`: `m=49 -> 0.397877355869... < 0.40`, `m=50 -> 0.404474345485... > 0.40`, `m=52 -> 0.417668324718...` (gap `0.017668...`). Feasible `(2,4)` `(k,s,D)` table `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` matches formula `D=6-2k+s` and triangle/balanced-floor constraints. Independent check confirms both bases have exactly D=4 at `4,8,...,204` and no D=5/6. |
| 6 | Verifier runs / mutation / research-docs check | PASS (after R-1/R-2 repair) | `python3 -I docs/research/verify_506_bl_balanced_24_l208_search.py` -> `OK (620 checks)`. `--mutate` -> `MUTATION FAIL (2 bad cases): Phi(208,2,4) treated as certified; witness guard would miss beta=0.41` (exit 1). `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`. |
| 7 | Evidence classification honest | PASS | Note labels claims as [proved arithmetic], [proved], [numerical/negative]; "Not Lean-checked"; ledger separates proved/imported/finite-checked; negative result stated as "No witness in searched range." |

## Repairs

- **R-1 (verifier, repaired here):** `verify_506_bl_balanced_24_l208_search.py`
  did not explicitly assert the note's §3a structural claim that, for both
  `g_m` and `S_m` at `L=208`, the feasible deltas with `D in {4,5,6}` are
  exactly `4,8,...,204` with `D=4` and none with `D=5/6`. The D=5/6 absence
  was only implicit (zero realizations). Repaired by adding explicit
  assertions for both bases. (The witness-detection guards themselves were
  already present and failing on `beta > 0.40`, unlike the l200 pre-repair
  R-1.)
- **R-2 (verifier mutation + note output line, repaired here):** `--mutate`
  covered only the `Phi(208,2,4)` certification boundary (1 bad case).
  Extended to also assert that a witness-detection guard would catch
  `beta=0.41 > 0.40` (2 bad cases), consistent with the l200 audit R-2.
  Updated the note's mutation-output line to match the repaired verifier.

No search-range/claim/nonexistence/O1-L_cp/scope-lock repair was required:
the audited note's scoped claims, nonexistence/closure caveats, O1/`L_cp`
caveat, and numeric/search values are consistent with the verifier and the
independent spot checks.

## Non-repair observations

- The note's 4k lower bound at `m=52` (`0.417668...`) is numerically the same
  displayed value as `Phi(204,2,4)` because the extremal-profile tail is
  negligible at this precision; the note correctly distinguishes the objects
  and marks this as a displayed-precision near-coincidence, not identity.
- The D-constraint search is a single-swap / capped-targeted search (as stated),
  not exhaustive over all balanced pairs; the note's caveats are adequate.
- The verifier's check count (`620`) is stable after R-1 only because the new
  assertions were not given extra count increments; the assertions are enforced
  by failure regardless of count.

## Verdict

**PASS with repairs (R-1, R-2).**

The audited note is within scope, makes no false exhaustiveness/nonexistence/
closure claim, includes the O1/`L_cp` residual-menu caveat, and its reported
search ranges/numeric values match the verifier and independent spot checks.
The verifier was strengthened to assert the note's D=4/5/6 delta-structure
claim explicitly and to include a witness-guard mutation case. The result
remains negative evidence only ("no witness in searched range"), not a
nonexistence/closure proof.

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-balanced-24-l208-search-20261229` at
  `3bde1661073f42bd48f8a2d49ee6676316f3a6b4` (balanced `(2,4)` `L=208`
  targeted search note + verifier).
- Result: PASS with repairs. Search ranges/claims, scope lock
  (`epsilon=1/20`), and O1/`L_cp` caveat verified; no false
  exhaustiveness/nonexistence/closure claim found. Repaired verifier to
  assert the D=4/5/6 delta structure for both bases and extended mutation to
  cover witness-guard detection; updated the note's mutation-output line.
- Epistemic class: audit of a small exact/finite-checked research note;
  audited result remains numerical/negative evidence only (no witness in
  searched range), not Lean-checked and not a closure/nonexistence proof.
- Assumptions: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  scope lock; `epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition
  primitive pairs; imported balanced-floor/triangle/Phi/profile facts as cited
  by the audited note.
- Evidence: `python3 -I docs/research/verify_506_bl_balanced_24_l208_search.py`
  (`OK (620 checks)`); `python3 -I docs/research/verify_506_bl_balanced_24_l208_search.py --mutate`
  (`MUTATION FAIL (2 bad cases): Phi(208,2,4) treated as certified; witness guard would miss beta=0.41`, exit 1);
  `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`);
  independent Decimal spot checks for Phi/4k-lower-bound/profile/extremal values and
  independent D-delta structure check for `g_m`/`S_m` at `L=208`.
- Failed approaches: none (audit packet).
- Recommended next packet: if this front continues, follow the audited note's
  own next step only: attempt an explicit 4k-deviation construction for
  `(2,4)` at `L>=200` where the 4k lower bound exceeds `0.40` (especially
  `L>=208` where it is already above threshold), or prove a structural
  obstruction for that 4k-realization; separately try to construct a balanced
  base admitting `D_g(delta) in {5,6}` and test its `(2,4)` swap candidates.
  If a non-`SEP*` witness is found, check O1/`L_cp` and residual-menu
  obligations explicitly (do not promote non-`SEP*` alone to residual
  membership). No closure claim.
- Branch/commit: `research/506-s51-bl-balanced-24-l208-search-audit-20261229` / (this commit)

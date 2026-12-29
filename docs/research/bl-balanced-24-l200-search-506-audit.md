# Audit: balanced `(2,4)` `L>=200` targeted search (exactly `epsilon = 1/20`)

Status: **independent audit note**. Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-l200-search-audit-20261229`, based on the
audited target branch/commit
`research/506-s51-bl-balanced-24-l200-search-20261229` at
`89246809067032585ea70df3ef4d0a986d31b138` (not on `origin/optimal-noisy`).

Audited object (code font, not a link to a different branch tip):
`docs/research/bl-balanced-24-l200-search-506.md` and
`docs/research/verify_506_bl_balanced_24_l200_search.py` at
`89246809067032585ea70df3ef4d0a986d31b138`.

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
| 2 | No false exhaustiveness / nonexistence / closure claim | PASS | Explicit: "no witness found in range", "makes no nonexistence or closure claim", "No witness in searched range", "No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure", "No claim that none exists at L>=196", "searches are finite/limited and not exhaustive over all balanced pairs". |
| 3 | O1/`L_cp` caveat present | PASS | §0 states "O1/`L_cp` residual-menu obligations remain separate from non-`SEP*`" (cites [bl-balanced-residual-506.md](bl-balanced-residual-506.md)). Recommended next packet also requires checking O1/`L_cp` and residual-menu obligations if a witness is found ("non-`SEP*` alone is not residual membership"). |
| 4 | Search ranges/claims match verifier | PASS | `S_m` single-swap family for `m in {5,10,20,49,50}` (`L in {20,40,80,196,200}`): verifier [D] runs exactly these. Reported counts match run: swaps 150/600/2400/14406/15000; `(2,4)` swaps 12/72/342/2256/2352; max beta 0.119064 (`L=196`) / 0.119599 (`L=200`). Random balanced `S` at `L=196`: 6 bases, 14406 swaps each, no `(2,4)` found [E]. `(2,2)`-family + one disjoint second swap: 200 tries, 1 realized `(2,4)`, beta `0.119064` (SEP*) [E]. Random balanced pair sampling: 80 samples each at `L=196,200`, no `(2,4)` pair observed [F]. |
| 5 | Numeric/structural claims spot-checked | PASS | `Phi(192,2,4)=0.397877355... <= 0.40 < 0.404474345... = Phi(196,2,4)` confirmed (exact Decimal arithmetic). Extremal profile at `L=196` is `(2,4*49,194,196*145)` with `k=48, rem=2, rest=145`, beta `f^2+49*f^4+f^194+145*f^196 = 0.404474345...` (tail `~2.2e-105`, negligible). 4k lower bound `f^2+(m-1)*f^4`: `m=49 -> 0.397877355...` (below 0.40), `m=50 -> 0.404474345...` (above 0.40), threshold `m=49/50`. Feasible `(2,4)` `(k,s,D)` table `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` matches formula `D=6-2k+s` and triangle/balanced-floor constraints. |
| 6 | Verifier runs / mutation / research-docs check | PASS (after R-1/R-2 repair) | `python3 -I docs/research/verify_506_bl_balanced_24_l200_search.py` -> `OK (5638 checks)`. `--mutate` -> `MUTATION FAIL (2 bad cases): Phi(196,2,4) treated as certified; witness guard would miss beta=0.41` (exit 1). `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`. |
| 7 | Evidence classification honest | PASS | Note labels claims as [proved arithmetic], [proved], [numerical/negative], not Lean-checked; ledger separates proved/imported/finite-checked. |

## Repairs

- **R-1 (verifier, repaired here):** `verify_506_bl_balanced_24_l200_search.py`
  did not fail when a `(2,4)` candidate with `beta > 0.40` was encountered in
  [D]/[E]/[F]; it would record/print the candidate but still exit 0. This
  weakened the machine check behind the note's "no non-`SEP*` witness in
  searched range" claim. Repaired by adding explicit `fail(...)` guards on
  `beta > BETA_THRESH` in the D swap path, the E random-S/second-swap paths,
  and the F random-pair path.
- **R-2 (verifier mutation, repaired here):** `--mutate` covered only the
  `Phi(196,2,4)` certification boundary. Extended to also assert that a
  witness-detection guard would catch `beta=0.41 > 0.40`.

No note-claim repair was required: the audited note's scoped claims,
nonexistence/closure caveats, O1/`L_cp` caveat, and numeric values are
consistent with the verifier and the independent spot checks.

## Non-repair observations

- The note's 4k lower bound at `m=50` (`0.404474...`) is numerically the same
  displayed value as `Phi(196,2,4)` because the extremal-profile tail
  `f^194+145*f^196` is negligible (`~2.2e-105`); the note distinguishes them
  by context (`m=50, L=200` vs `L=196` extremal profile). Not a factual error.
- The verifier's check count (`5638`) is hardcoded in the note and currently
  matches; it is brittle to harmless future edits but accurate now.

## Verdict

**PASS with repairs (R-1, R-2).**

The audited note is within scope, makes no false exhaustiveness/nonexistence/
closure claim, includes the O1/`L_cp` residual-menu caveat, and its reported
search ranges/numeric values match the verifier and independent spot checks.
The verifier had a witness-detection enforcement gap (would not fail on a
non-`SEP*` `(2,4)` candidate); repaired in this audit commit. The result
remains negative evidence only ("no witness in searched range"), not a
nonexistence/closure proof.

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-balanced-24-l200-search-20261229` at
  `89246809067032585ea70df3ef4d0a986d31b138` (balanced `(2,4)` `L>=200`
  targeted search note + verifier).
- Result: PASS with repairs. Search ranges/claims, scope lock
  (`epsilon=1/20`), and O1/`L_cp` caveat verified; no false
  exhaustiveness/nonexistence/closure claim found. Repaired verifier to fail
  on any non-`SEP*` `(2,4)` witness and extended mutation accordingly.
- Epistemic class: audit of a small exact/finite-checked research note;
  audited result remains numerical/negative evidence only (no witness in
  searched range), not Lean-checked and not a closure/nonexistence proof.
- Assumptions: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  scope lock; `epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition
  primitive pairs; imported balanced-floor/triangle/Phi/profile facts as cited
  by the audited note.
- Evidence: `python3 -I docs/research/verify_506_bl_balanced_24_l200_search.py`
  (`OK (5638 checks)`); `python3 -I docs/research/verify_506_bl_balanced_24_l200_search.py --mutate`
  (`MUTATION FAIL (2 bad cases): ...`, exit 1);
  `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`);
  independent Decimal spot checks for Phi/4k-lower-bound/profile values.
- Failed approaches: none (audit packet).
- Recommended next packet: if this front continues, follow the audited note's
  own next step only: attempt an explicit 4k-deviation construction for
  `(2,4)` at `L>=200` where the 4k lower bound exceeds `0.40`; if a candidate
  is found, check O1/`L_cp` and residual-menu obligations explicitly (do not
  promote non-`SEP*` alone to residual membership). No closure claim.
- Branch/commit: `research/506-s51-bl-balanced-24-l200-search-audit-20261229` / (this commit)

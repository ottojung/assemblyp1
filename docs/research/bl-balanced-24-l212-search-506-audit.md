# Audit: balanced `(2,4)` `L=212` targeted search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS, no repairs).** Session 51, 2026-12-29,
branch `research/506-s51-bl-balanced-24-l212-search-audit-20261229`, based on
the audited target branch/commit
`research/506-s51-bl-balanced-24-l212-search-20261229` at
`9681cacdc760486f7d95bee2af8c9e4935577f76`.

Audited object (code font, not a link to a different branch tip):
`docs/research/bl-balanced-24-l212-search-506.md` and
`docs/research/verify_506_bl_balanced_24_l212_search.py` at
`9681cacdc760486f7d95bee2af8c9e4935577f76`.

Scope lock (audited; unchanged): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
issue #506 milestone 2 only. Exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No other noise rates, no closure claim, no
general lower bound.

## 0. Commands run

- `python3 -I docs/research/verify_506_bl_balanced_24_l212_search.py`
  -> `OK (8411 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_24_l212_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): Phi(212,2,4) treated as certified; witness guard would miss beta=0.41`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed verifier output matched the note's reported numbers:
`S_m` `(2,4)` m=51/52/53 (`L=204/208/212`) gave counts 2450/2550/2652, all
SEP* with betas `0.120135180...`/`0.120671000...`/`0.121206820...`
(min=max at displayed precision within each family), structures
`(0,0,6),(1,0,4)` only (`m=51: 2400/50`, `m=52: 2450/100`, `m=53: 2600/52`);
`B_m` m=53 (`L=212`) gave 416 `(2,4)` hits, max beta `0.094503452...`, all
`(0,0,6)`; 6 random balanced-`S` swap scans at `L=212` gave no `(2,4)` hit;
`(2,2)+second-swap` (200 candidate second swaps disjoint from the first swap,
deterministic RNG) gave 2 realized `(2,4)`, both SEP*, both `(0,0,6)`, beta
`0.121206820...`; 80 random balanced-pair samples at `L=212` gave 0 `(2,4)`
pairs.

## 1. Checklist

| # | Check | Result | Notes |
|---|---|---|---|
| 1 | Target commit verified | PASS | Fetched `research/506-s51-bl-balanced-24-l212-search-20261229` is `9681cacdc760486f7d95bee2af8c9e4935577f76`; audit branch based on `FETCH_HEAD`. |
| 2 | Scope lock present and correct | PASS | Note states exactly `epsilon=1/20`, `B=L>=4`, `4|L`, primitive circular singleton own-length `L`-spectrum fibre, unknown-length context via scope-lock reference, balanced equal-composition; cites [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rates. |
| 3 | No false exhaustiveness / nonexistence / closure claim | PASS | Explicit: "no witness found in range", "makes no nonexistence or closure claim", "No witness in searched range", "No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure", "No claim that none exists at L=212 (or any L>=196)", "No exhaustive search over all balanced pairs". |
| 4 | O1/`L_cp` caveat present | PASS | §0 states "O1/`L_cp` residual-menu obligations remain separate from non-`SEP*`" (cites [bl-balanced-residual-506.md](bl-balanced-residual-506.md)). Recommended next packet requires checking O1/`L_cp` and residual-menu obligations if a candidate is found ("non-`SEP*` alone is not residual membership"). |
| 5 | Search ranges/claims match verifier | PASS | `S_m` single-swap family for `m in {51,52,53}` and `B_m` for `m=53` ([D]) match reported counts/betas/structures exactly (swap counts 15606/16224/16854 = `C(4m,2)-4*C(m,2)`). Random balanced-`S` swap search: 6 primitive balanced bases, 16854 swaps each, no `(2,4)` hit ([E]). `(2,2)+second-swap` from `swap(S_{53},0,4)`: 200 candidate second swaps disjoint from `{0,4}` tried (deterministic RNG), 2 realized `(2,4)`, both SEP* `(0,0,6)` ([E]). Random balanced-pair sampling: 80 samples at `L=212`, no `(2,4)` pair observed ([F]). |
| 6 | Numeric/structural claims spot-checked | PASS | Independent Decimal arithmetic confirms: `L=212,m=53,M=3L^2/4-e1-e2=33708-6=33702`, `n'=210`, `total_excess=10818`, `cap=208`, `k=52=m-1`, `rem=2`; Phi-extremal profile `(2,4*53,210,212*157)` has beta `0.430862303950... > 0.40`; 4k lower bound `f^2+52*f^4+159*f^212 = 0.424265314334... > 0.40` (omitted-tail same to displayed precision). 4k threshold `m=49 -> 0.397877355... < 0.40`, `m=50 -> 0.404474345... > 0.40` (consistent with imported threshold). Feasible `(2,4)` `(k,s,D)` table `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` matches formula `D=6-2k+s` and triangle/balanced-floor constraints. |
| 7 | Witness-detection guard present | PASS | `swap_profile_min` fails on any non-SEP* `(2,4)` candidate (`beta > BETA_THRESH`); [E]/[F] also fail on non-SEP* witnesses. This avoids the pre-repair gap noted in [bl-balanced-24-l200-search-506-audit.md](bl-balanced-24-l200-search-506-audit.md) (R-1 there). |
| 8 | Mutation / research-docs check | PASS | `--mutate` exits 1 with the note's reported message (`2 bad cases: Phi(212,2,4) treated as certified; witness guard would miss beta=0.41`). `python3 scripts/check-research-docs.py` passes. |
| 9 | Evidence classification honest | PASS | Note labels claims as [proved arithmetic], [proved/imported], [numerical/negative]; "Not Lean-checked"; ledger separates proved/imported/numerical. No general lower bound / no milestone completion claim. |
| 10 | Scope lock `epsilon=1/20` only | PASS | `epsilon=1/20` stated throughout (title, body, ledger, assumptions); verifier uses `f=(sqrt(57)+1)/30`, checks `ln(1/f)>=1.255`; no other noise rates. |

## 2. Repairs

None required.

## 3. Non-repair observations

- The §2/ledger text says "200 disjoint second swaps were tested" for the
  `(2,2)+second-swap` construction. The code takes 200 candidate pairs
  disjoint from the first swap `{0,4}` and then applies `e0==4` /
  balance/primitivity filters before evaluating the full profile; the
  verifier prints `tries=200 found(2,4)=2` (the `tries` value is the fixed
  candidate-slice size, not a post-filter count). This is minor wording
  ambiguity, not a numeric or claim error, and the same pattern was noted in
  [bl-balanced-24-l204-search-506-audit.md](bl-balanced-24-l204-search-506-audit.md).
- The verifier's `swap_profile_min` classifies by the first shift realizing
  `e2=4` (deterministic); this matches the note's wording and is sufficient
  for the reported structure counts. A different `e2`-realizing shift could
  in principle yield a different feasible `(k,s,D)` label for the same pair,
  but the reported result remains "no non-SEP* witness in searched range".
- The `--mutate` guard is a thin two-case sentinel (not a full mutation
  framework), but it matches the note's claim and catches the two named
  failure modes.

## 4. Verdict

**PASS (no repairs).**

The audited note is within scope, makes no false exhaustiveness/nonexistence/
closure claim, includes the O1/`L_cp` residual-menu caveat, and its reported
search ranges/numeric values match the verifier and independent spot checks.
No arithmetic typo was found (the `M`/profile/lower-bound values are
consistent). The result remains negative evidence only ("no witness in
searched range"), not a nonexistence/closure proof.

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-balanced-24-l212-search-20261229` at
  `9681cacdc760486f7d95bee2af8c9e4935577f76` (balanced `(2,4)` `L=212`
  targeted search note + verifier).
- Result: PASS (no repairs). Search ranges/claims, scope lock
  (`epsilon=1/20`), O1/`L_cp` caveat, witness-detection guard, mutation
  behavior, and research-doc checks verified. Independent Decimal spot checks
  confirmed the `M`/Phi/4k-lower-bound/profile values at `L=212`.
- Epistemic class: audit of a small exact/finite-checked research note;
  audited result remains numerical/negative evidence only (no witness in
  searched range), not Lean-checked and not a closure/nonexistence proof.
- Assumptions: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  scope lock; `epsilon=1/20`; `B=L=212`, `4|L`; balanced equal-composition
  primitive pairs; imported balanced-floor/triangle/Phi/profile/D-family facts
  as cited by the audited note.
- Evidence: `python3 -I docs/research/verify_506_bl_balanced_24_l212_search.py`
  (`OK (8411 checks)`); `python3 -I docs/research/verify_506_bl_balanced_24_l212_search.py --mutate`
  (`MUTATION FAIL (2 bad cases): Phi(212,2,4) treated as certified; witness guard would miss beta=0.41`, exit 1);
  `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`);
  independent Decimal spot checks for `M`/Phi/4k-lower-bound/profile values.
- Failed approaches: none (audit packet).
- Recommended next packet: if this front continues, follow the audited note's
  own next step only: attempt an explicit 4k-deviation construction for
  `(2,4)` at `L>=200` where the 4k lower bound exceeds `0.40`; if a candidate
  is found, check O1/`L_cp` and residual-menu obligations explicitly (do not
  promote non-`SEP*` alone to residual membership). No closure claim.
- Branch/commit: `research/506-s51-bl-balanced-24-l212-search-audit-20261229` / (this audit commit)

# Audit: balanced `(2,4)` `L=204` targeted search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS with repairs).** Session 51, 2026-12-29,
branch `research/506-s51-bl-balanced-24-l204-search-audit-20261229`, based on
the audited target branch/commit
`research/506-s51-bl-balanced-24-l204-search-20261229` at
`6c33c15e3083970bade5ccdc7fe091602aac7a24`.

Audited object (code font, not a link to a different branch tip):
`docs/research/bl-balanced-24-l204-search-506.md` and
`docs/research/verify_506_bl_balanced_24_l204_search.py` at
`6c33c15e3083970bade5ccdc7fe091602aac7a24`.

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

- `python3 -I docs/research/verify_506_bl_balanced_24_l204_search.py`
  -> `OK (7793 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_24_l204_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): Phi(204,2,4) treated as certified; witness guard would miss beta=0.41`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed verifier output matched the note's reported numbers:
`S_m` `(2,4)` m=49/50/51 gave counts 2256/2352/2450, all SEP* with betas
`0.119063541...`/`0.119599361...`/`0.120135181...`, structures
`(0,0,6),(1,0,4)` only (`m=49: 2208/48`, `m=50: 2256/96`, `m=51: 2400/50`);
`B_m` m=51 gave 400 `(2,4)` hits, max beta `0.094503452...`, all `(0,0,6)`;
6 random balanced-`S` swap scans at `L=204` gave no `(2,4)` hit;
`(2,2)+second-swap` (200 tries) gave 2 `(2,4)` hits, both `SEP*`, both
`(0,0,6)`, beta `0.120135181...`; 80 random balanced-pair samples at `L=204`
gave 0 `(2,4)` pairs.

## 1. Checklist

| # | Check | Result | Notes |
|---|---|---|---|
| 1 | Target commit verified | PASS | Fetched `research/506-s51-bl-balanced-24-l204-search-20261229` is `6c33c15e3083970bade5ccdc7fe091602aac7a24`; audit branch based on `FETCH_HEAD`. |
| 2 | Scope lock present and correct | PASS | Note states exactly `epsilon=1/20`, `B=L>=4`, `4|L`, primitive circular singleton own-length `L`-spectrum fibre, unknown length `h>=L>=2` context via scope lock reference, balanced equal-composition; cites [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rates. |
| 3 | No false exhaustiveness / nonexistence / closure claim | PASS | Explicit: "no witness found in range", "makes no nonexistence or closure claim", "No witness in searched range", "No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure", "No claim that none exists at L=204 (or any L>=196)", "No exhaustive search over all balanced pairs". |
| 4 | O1/`L_cp` caveat present | PASS | §0 states "O1/`L_cp` residual-menu obligations remain separate from non-`SEP*`" (cites [bl-balanced-residual-506.md](bl-balanced-residual-506.md)). Recommended next packet requires checking O1/`L_cp` and residual-menu obligations if a candidate is found ("non-`SEP*` alone is not residual membership"). |
| 5 | Search ranges/claims match verifier | PASS | `S_m` single-swap family for `m in {49,50,51}` and `B_m` for `m=51` ([D]) match reported counts/betas/structures exactly. Random balanced-`S` swap search: 6 primitive balanced bases, 15606 swaps each, no `(2,4)` hit ([E]). `(2,2)+second-swap` from `swap(S_{51},0,4)`: 200 candidate second swaps tried (disjoint from `{0,4}`), 2 realized `(2,4)`, both SEP* `(0,0,6)` ([E]). Random balanced-pair sampling: 80 samples at `L=204`, no `(2,4)` pair observed ([F]). |
| 6 | Numeric/structural claims spot-checked | PASS (after R-1) | Independent Decimal arithmetic confirms: `L=204,m=51,M=3L^2/4-e1-e2=31212-6=31206`, `n'=202`, `total_excess=10002`, `cap=200`, `k=50=m-1`, `rem=2`; Phi-extremal profile `(2,4*51,202,204*151)` has beta `0.417668324718... > 0.40`; 4k lower bound `f^2+50*f^4+153*f^204 = 0.411071335102... > 0.40` (omitted-tail same to displayed precision). 4k threshold `m=49 -> 0.397877355... < 0.40`, `m=50 -> 0.404474345... > 0.40`. Feasible `(2,4)` `(k,s,D)` table `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` matches formula `D=6-2k+s` and triangle/balanced-floor constraints. |
| 7 | Witness-detection guard present | PASS | `swap_profile_min` fails on any non-SEP* `(2,4)` candidate (`beta > BETA_THRESH`); [E]/[F] also fail on non-SEP* witnesses. This avoids the pre-repair gap noted in [bl-balanced-24-l200-search-506-audit.md](bl-balanced-24-l200-search-506-audit.md) (R-1 there). |
| 8 | Mutation / research-docs check | PASS | `--mutate` exits 1 with the note's reported message (`2 bad cases: Phi(204,2,4) treated as certified; witness guard would miss beta=0.41`). `python3 scripts/check-research-docs.py` passes. |
| 9 | Evidence classification honest | PASS | Note labels claims as [proved arithmetic], [proved]/[imported], [numerical/negative]; "Not Lean-checked"; ledger separates proved/imported/numerical. No general lower bound / no milestone completion claim. |
| 10 | Scope lock `epsilon=1/20` only | PASS | `epsilon=1/20` stated throughout (title, body, ledger, assumptions); verifier uses `f=(sqrt(57)+1)/30`, checks `ln(1/f)>=1.255`; no other noise rates. |

## 2. Repairs

- **R-1 (note arithmetic typo, repaired here):** §1 displayed
  `M = 3L^2/4 - e1-e2 = 10404 - 6 = 10398`, which drops the factor 3 in
  `3L^2/4` (should be `31212 - 6 = 31206`). The downstream values
  (`total_excess=10002`, `k=50`, `rem=2`, extremal profile, beta values) were
  already correct and matched the verifier/independent arithmetic; only the
  intermediate displayed `M` line was wrong. Repaired to
  `M = 3L^2/4 - e1-e2 = 31212 - 6 = 31206`.

No verifier-logic repair was required.

## 3. Non-repair observations

- The §2/ledger text says "200 disjoint second swaps were tested" for the
  `(2,2)+second-swap` construction. The code tries 200 candidate pairs
  disjoint from the first swap `{0,4}` (candidates may still be skipped by
  the `e0==4`/balance/primitivity filters); the verifier prints
  `tries=200 found(2,4)=2`. This is minor wording ambiguity, not a numeric or
  claim error.
- The verifier's `swap_profile_min` classifies by the first shift realizing
  `e2=4` (deterministic); this matches the note's wording and is sufficient
  for the reported structure counts, but a different `e2`-realizing shift
  could in principle yield a different feasible `(k,s,D)` label for the same
  pair. The reported result is still "no non-SEP* witness in searched range".
- The `--mutate` guard is a thin two-case sentinel (not a full mutation
  framework), but it matches the note's claim and catches the two named
  failure modes.

## 4. Verdict

**PASS with repairs (R-1).**

The audited note is within scope, makes no false exhaustiveness/nonexistence/
closure claim, includes the O1/`L_cp` residual-menu caveat, and its reported
search ranges/numeric values match the verifier and independent spot checks.
The only required repair was an intermediate arithmetic typo in the displayed
`M` value (R-1); the verifier, downstream numbers, and scoped claims were
already correct. The result remains negative evidence only ("no witness in
searched range"), not a nonexistence/closure proof.

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-balanced-24-l204-search-20261229` at
  `6c33c15e3083970bade5ccdc7fe091602aac7a24` (balanced `(2,4)` `L=204`
  targeted search note + verifier).
- Result: PASS with repairs (R-1). Search ranges/claims, scope lock
  (`epsilon=1/20`), O1/`L_cp` caveat, witness-detection guard, mutation
  behavior, and research-doc checks verified. Repaired a displayed-note
  arithmetic typo for `M` at `L=204` (`10404-6=10398` -> `31212-6=31206`);
  no verifier-logic repair needed.
- Epistemic class: audit of a small exact/finite-checked research note;
  audited result remains numerical/negative evidence only (no witness in
  searched range), not Lean-checked and not a closure/nonexistence proof.
- Assumptions: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  scope lock; `epsilon=1/20`; `B=L=204`, `4|L`; balanced equal-composition
  primitive pairs; imported balanced-floor/triangle/Phi/profile/D-family facts
  as cited by the audited note.
- Evidence: `python3 -I docs/research/verify_506_bl_balanced_24_l204_search.py`
  (`OK (7793 checks)`); `python3 -I docs/research/verify_506_bl_balanced_24_l204_search.py --mutate`
  (`MUTATION FAIL (2 bad cases): Phi(204,2,4) treated as certified; witness guard would miss beta=0.41`, exit 1);
  `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`);
  independent Decimal spot checks for `M`/Phi/4k-lower-bound/profile values.
- Failed approaches: none (audit packet).
- Recommended next packet: if this front continues, follow the audited note's
  own next step only: attempt an explicit 4k-deviation construction for
  `(2,4)` at `L>=200` where the 4k lower bound exceeds `0.40`; if a candidate
  is found, check O1/`L_cp` and residual-menu obligations explicitly (do not
  promote non-`SEP*` alone to residual membership). No closure claim.
- Branch/commit: `research/506-s51-bl-balanced-24-l204-search-audit-20261229` / (this audit commit)

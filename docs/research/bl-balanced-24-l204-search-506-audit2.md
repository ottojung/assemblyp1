# Audit 2: balanced `(2,4)` `L=204` targeted search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS; audit-1 repairs confirmed sound).**
Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-l204-search-audit2-20261229`, based on the
audited audit branch/commit
`research/506-s51-bl-balanced-24-l204-search-audit-20261229` at
`ea7151f7ca4be1f9bd86e96edb4e271659b652c4`.

Audited objects (code font, not links to a different branch tip):
- `docs/research/bl-balanced-24-l204-search-506-audit.md` (audit-1 note, at
  `ea7151f7ca4be1f9bd86e96edb4e271659b652c4`);
- `docs/research/bl-balanced-24-l204-search-506.md` (source note, repaired by
  audit-1 R-1);
- `docs/research/verify_506_bl_balanced_24_l204_search.py` (verifier);
- underlying source-note target commit
  `6c33c15e3083970bade5ccdc7fe091602aac7a24` (as recorded by audit-1).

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

Observed verifier output matched audit-1/source-note reported numbers:
`S_m` `(2,4)` m=49/50/51 gave counts 2256/2352/2450, all SEP* with betas
`0.119063541...`/`0.119599361...`/`0.120135181...`, structures
`(0,0,6),(1,0,4)` only (`m=49: 2208/48`, `m=50: 2256/96`, `m=51: 2400/50`);
`B_m` m=51 gave 400 `(2,4)` hits, max beta `0.094503452...`, all `(0,0,6)`;
6 random balanced-`S` swap scans at `L=204` gave no `(2,4)` hit;
`(2,2)+second-swap` (200 candidate tries) gave 2 `(2,4)` hits, both `SEP*`,
both `(0,0,6)`, beta `0.120135181...`; 80 random balanced-pair samples at
`L=204` gave 0 `(2,4)` pairs (`samples=80`).

## 1. Checklist

| # | Check | Result | Notes |
|---|---|---|---|
| 1 | Audited commit verified | PASS | Fetched `research/506-s51-bl-balanced-24-l204-search-audit-20261229` is `ea7151f7ca4be1f9bd86e96edb4e271659b652c4` (matches task). Audit branch based on `FETCH_HEAD`. |
| 2 | Audit-1 commit/signature/attribution | PASS (observed) | `git log --show-signature` shows good EdDSA signature by Otto Jung key `08AF2726387BD4A4C87DF1821BEDDF96D7B1BA2B` (primary `8B9BE8115DCDEEFA3E24D5EDB851B4F4C06C04D6`); author/committer Otto Jung; Co-authored-by trailers present for Iceman Contributor Free and Antonina Agent ILxZ4a1E916wGq79wdXgFb-plow. |
| 3 | Scope lock present and correct | PASS | Source note and audit-1 both state exactly `epsilon=1/20`, `B=L>=4`, `4|L`, primitive circular singleton own-length `L`-spectrum fibre, unknown-length context via scope-lock reference, balanced equal-composition; cite [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rates. |
| 4 | No false exhaustiveness / nonexistence / closure claim | PASS | Source note states "no witness found in range", "makes no nonexistence or closure claim", "No witness in searched range", "No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure", "No exhaustive search over all balanced pairs". Audit-1 verdict is explicit: "PASS with repairs..." and "result remains negative evidence only ... not a nonexistence/closure proof". |
| 5 | O1/`L_cp` caveat present | PASS | Source note §0: "O1/`L_cp` residual-menu obligations remain separate from non-`SEP*`" (cites [bl-balanced-residual-506.md](bl-balanced-residual-506.md)). Recommended next packet requires checking O1/`L_cp` and residual-menu obligations if a candidate is found ("non-`SEP*` alone is not residual membership"). Audit-1 checklist item 4 confirms this. |
| 6 | Audit-1 R-1 repair is sound | PASS | Audit-1 R-1 fixed displayed `M` arithmetic typo `10404-6=10398` -> `31212-6=31206`. Independent arithmetic confirms: `L=204`, `3*L*L//4 = 31212`, `M = 31212-6 = 31206`, `n'=202`, `total_excess = 10002`, `cap=200`, `k=50=m-1`, `rem=2`. Downstream Phi-extremal beta `0.417668324718...` and 4k lower bound `0.411071335102...` unchanged/correct. The repaired line is present in the source note. |
| 7 | Numeric/structural claims spot-checked | PASS | Independent Decimal check matches: Phi-extremal profile `(2,4*51,202,204*151)` beta `0.41766832471803809860830924356578946634282093606595792351269985429462785392075011 > 0.40`; 4k lower bound full/omit-tail `0.41107133510200993326292787211491107232120667782957196772000197597101688170678846 > 0.40`; threshold `m=49 -> 0.397877355... < 0.40`, `m=50 -> 0.404474345... > 0.40`. Feasible `(2,4)` `(k,s,D)` table `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` matches formula `D=6-2k+s` and constraints. |
| 8 | Search ranges/claims match verifier | PASS | `swap_profile_min` enumerates all single-letter swaps over the named base (15606 swaps for `L=204`), records only `(2,4)` hits and fails on any non-SEP* `(2,4)` (`beta > 0.40`). [D] covers `S_m` for `m in {49,50,51}` and `B_m` for `m=51` with reported counts/betas/structures matching output. [E] checks 6 random balanced primitive `S` (all passed primitivity/balance) with no `(2,4)` hit, and a `(2,2)+second-swap` construction from `swap(S_51,0,4)` trying 200 candidate pairs disjoint from `{0,4}` (filtered by same-letter/balance/primitivity/`e0==4`), yielding 2 `(2,4)` hits both SEP* `(0,0,6)`. [F] attempts 80 random balanced-pair samples at `L=204` and reports `samples=80` valid pairs, 0 `(2,4)`. |
| 9 | Witness-detection guard present | PASS | `swap_profile_min` raises `FAIL` on any non-SEP* `(2,4)` candidate (`beta > BETA_THRESH`); [E]/[F] also fail on non-SEP* witnesses. This prevents a silent missed witness in the searched ranges. |
| 10 | Mutation / research-docs check | PASS | `--mutate` exits 1 with the reported message (`2 bad cases: Phi(204,2,4) treated as certified; witness guard would miss beta=0.41`). `python3 scripts/check-research-docs.py` passes. |
| 11 | Evidence classification honest | PASS | Source note labels [proved arithmetic], [proved]/[imported], [numerical/negative]; "Not Lean-checked"; no general lower bound / no milestone completion claim. Audit-1 preserves this classification. |

## 2. Repairs

No new code or claim repair required. Audit-1 R-1 (displayed `M` arithmetic
typo in the source note) was independently re-checked and is sound.

## 3. Non-blocking observations

- The mutation guard is a thin two-case sentinel (not a full mutation
  framework): it checks the two named failure modes but does not execute a
  mutated verifier path. This matches the note's stated claim and is the same
  style used by nearby verifiers; not a correctness defect.
- `swap_profile_min` classifies a `(2,4)` hit by `r1=0` and the first shift
  realizing `e2=4`; a different `e2`-realizing shift could in principle yield a
  different feasible `(k,s,D)` label for the same pair. This does not affect
  the "no non-SEP* witness in searched range" result or the witness guard.
- The `(2,2)+second-swap` loop examines 200 candidate disjoint second-swap
  pairs (after constructing the candidate list) but filters some by
  same-letter/balance/primitivity/`e0==4`; the printed `tries=200` is a minor
  wording ambiguity (candidates examined), not a numeric or claim error.
- `swap_profile_min` does not explicitly test primitivity of the swapped word
  `g`; balance is preserved by swaps and, for the reported `S_51`/`S_50`/`S_49`
  and `B_51` runs, no non-primitive `(2,4)` hit occurs (spot-checked for
  `S_51`: 2450 hits, 0 non-primitive). Random-S / random-pair paths do check
  primitivity. Not a correctness defect for the stated claim.

## 4. Verdict

**PASS. Audit-1 verdict is explicit and correct; R-1 repair is sound.**

The audited note+verifier are within scope (`epsilon=1/20` only), make no
false exhaustiveness/nonexistence/closure claim, include the O1/`L_cp`
residual-menu caveat, and the reported search ranges/numeric values match the
verifier output and independent spot checks. The verifier's witness-detection
guard fails on any non-SEP* `(2,4)` candidate in the searched ranges. The
mutation sentinel and research-doc integrity check pass as reported. The
result remains negative evidence only ("no witness in searched range"), not a
nonexistence/closure proof and not milestone-2 closure.

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-balanced-24-l204-search-audit-20261229` at
  `ea7151f7ca4be1f9bd86e96edb4e271659b652c4` (audit note for the balanced
  `(2,4)` `L=204` targeted search; underlying source note at
  `6c33c15e3083970bade5ccdc7fe091602aac7a24`).
- Result: PASS. Audit-1 verdict is explicit and correct; R-1 repair
  (`M: 10404-6=10398 -> 31212-6=31206`) is mathematically sound and present in
  the source note. Verifier (`OK (7793 checks)`), mutation (`FAIL (2 bad cases)`,
  exit 1), and `check-research-docs.py` pass as reported. No new repairs.
- Epistemic class: audit of a small exact/finite-checked research note; audited
  result remains numerical/negative evidence only (no witness in searched
  range), not Lean-checked and not a closure/nonexistence proof.
- Assumptions: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  scope lock; `epsilon=1/20`; `B=L=204`, `4|L`; balanced equal-composition
  primitive pairs; imported balanced-floor/triangle/Phi/profile/D-family facts
  as cited by the audited note.
- Evidence: `python3 -I docs/research/verify_506_bl_balanced_24_l204_search.py`
  (`OK (7793 checks)`, exit 0);
  `python3 -I docs/research/verify_506_bl_balanced_24_l204_search.py --mutate`
  (`MUTATION FAIL (2 bad cases): Phi(204,2,4) treated as certified; witness guard would miss beta=0.41`, exit 1);
  `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`, exit 0);
  independent Decimal spot checks for `M`/Phi/4k-lower-bound/threshold values;
  `git log --show-signature` confirms audit-1 commit signature and Otto Jung
  author/committer attribution.
- Failed approaches: none (audit packet).
- Recommended next packet: if this front continues, follow the audited note's
  own next step only: attempt an explicit 4k-deviation construction for
  `(2,4)` at `L>=200` where the 4k lower bound exceeds `0.40`; if a candidate
  is found, check O1/`L_cp` and residual-menu obligations explicitly (do not
  promote non-`SEP*` alone to residual membership). No closure claim.
- Branch/commit: `research/506-s51-bl-balanced-24-l204-search-audit2-20261229` / (this audit commit)

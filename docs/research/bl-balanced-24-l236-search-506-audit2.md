# Audit2: balanced `(2,4)` `L=236` targeted search (independent re-audit of audit1) (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS, no repairs).** Session 51, 2026-12-30,
branch `research/506-s51-bl-balanced-24-l236-search-audit2-20261229`, based on
the audited branch/commit
`research/506-s51-bl-balanced-24-l236-search-audit-20261229` at
`b3435b17fedfe878d74bc82c83585b6acc1f688e`.

Audited objects:
- `docs/research/bl-balanced-24-l236-search-506-audit.md` (audit1 note) at
  `b3435b17fedfe878d74bc82c83585b6acc1f688e`.
- Underlying `docs/research/bl-balanced-24-l236-search-506.md` and
  `docs/research/verify_506_bl_balanced_24_l236_search.py` at
  `8cdcb09a41958784673ab48558e3102ad599ca83` (reached via the audit branch).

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

- `git fetch origin research/506-s51-bl-balanced-24-l236-search-audit-20261229`
  -> fetched commit `b3435b17fedfe878d74bc82c83585b6acc1f688e` (`FETCH_HEAD`).
- `git rev-parse FETCH_HEAD` -> `b3435b17fedfe878d74bc82c83585b6acc1f688e`,
  matches the required audit commit.
- `git switch -c research/506-s51-bl-balanced-24-l236-search-audit2-20261229 FETCH_HEAD`
  -> audit2 branch based on `FETCH_HEAD`.
- `python3 -I docs/research/verify_506_bl_balanced_24_l236_search.py`
  -> `OK (4159 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_24_l236_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): Phi(236,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=236`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.
- Independent Decimal spot checks (see §4) -> all values match the note and
  verifier output.

Observed verifier output matched audit1's reported numbers exactly:
`S_{59}` (`L=236`) single-swap family gave 20886 swaps, 3306 `(2,4)` hits,
all SEP* with beta `0.124421738...` (min=max at displayed precision in this
family), structures `(0,0,6): 3248`, `(1,0,4): 58`; `B_{59}` gave 20886
swaps, 464 `(2,4)` hits, all SEP* (min beta `0.088402031...`, max beta
`0.094503452...`), all `(0,0,6)`; 3 random balanced-`S` swap scans at
`L=236` (20886 swaps each) gave no `(2,4)` hit; `(2,2)+second-swap` from
`swap(S_{59},0,4)` (200 candidate second swaps, disjoint/non-touching
filter) gave 139 tried disjoint swaps and 0 `(2,4)` hits; 40 random
balanced-pair samples at `L=236` gave 0 `(2,4)` pairs.

## 1. Checklist

| # | Check | Result | Notes |
|---|---|---|---|
| 1 | Target commit verified | PASS | Fetched `research/506-s51-bl-balanced-24-l236-search-audit-20261229` is `b3435b17fedfe878d74bc82c83585b6acc1f688e`; audit2 branch based on `FETCH_HEAD`. |
| 2 | Scope lock present and correct | PASS | Note states exactly `epsilon=1/20`, `B=L>=4`, `4|L`, primitive circular singleton own-length `L`-spectrum fibre, balanced equal-composition; cites [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rates. |
| 3 | No false exhaustiveness / nonexistence / closure claim | PASS | Search note §3 explicitly disclaims: no non-`SEP*` witness claim, no proof of C-e2/BAL-BL-SEP/O1 closure/milestone 2 closure, no general lower bound, no exhaustive search over all balanced pairs, no Lean-checked statement. Audit1 §3 re-confirms. |
| 4 | O1/`L_cp` caveat present | PASS | Search note §0 (imported) and §3 state O1/`L_cp` residual-menu obligations remain separate from non-`SEP*`; audit1 checklist item 4 confirms. |
| 5 | Search ranges/claims match verifier | PASS | `S_{59}` and `B_{59}` single-swap families ([D]) match reported counts/betas/structures exactly (swap count 20886 = `C(236,2)-4*C(59,2)`). Random balanced-`S` swap search, `(2,2)+second-swap`, and random balanced-pair sampling match reported outputs. |
| 6 | Numeric/structural claims spot-checked | PASS | Independent Decimal arithmetic confirms: `L=236,m=59,M=3L^2/4-e1-e2=41772-6=41766`, `n'=234`, `total_excess=234*236-41766=13458`, `cap=232`, `k=58=m-1`, `rem=2`; Phi-extremal profile `(2, 4*59, 234, 236*175)` has beta `0.470444241646... > 0.40`; 4k lower bound `f^2+58*f^4+177*f^236 = 0.463847252030... > 0.40`; 4k threshold `m=49 -> 0.397877355... < 0.40`, `m=50 -> 0.404474345... > 0.40`. Feasible `(2,4)` `(k,s,D)` table `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` matches `D=6-2k+s`. |
| 7 | Witness-detection guard present | PASS | `swap_profile_min` returns a `WITNESS` sentinel and callers fail on any non-SEP* `(2,4)` candidate (`beta > BETA_THRESH`); [E]/[F] also fail on non-SEP* witnesses. Prevents silent non-SEP* miss. |
| 8 | Mutation / research-docs check | PASS | `--mutate` exits 1 with the reported message (`2 bad cases`). `python3 scripts/check-research-docs.py` passes. |
| 9 | Evidence classification honest | PASS | Claims labeled [proved arithmetic]/[proved/imported]/[numerical/negative]; "Not Lean-checked"; ledger separates proved/imported/numerical. No general lower bound / no milestone completion claim. |
| 10 | Scope lock `epsilon=1/20` only | PASS | `epsilon=1/20` stated throughout (title, body, ledger, assumptions); verifier uses `f=(sqrt(57)+1)/30`, checks `ln(1/f)>=1.255`; no other noise rates. |
| 11 | Audit1 verdict explicit | PASS | Audit1 §4 states "**PASS (no repairs).**" and an "Independent re-verification (this session)" section re-runs all three commands with identical results. Verdict is unambiguous. |
| 12 | Audit1 repairs sound (none claimed) | PASS | Audit1 claims no repairs; audit2 finds no repair that audit1 should have made. The "no repairs" verdict is sound (vacuously, and substantively). |
| 13 | Audit1 non-repair observations accurate | PASS | Re-checked: (i) the 139/200 wording ambiguity is minor and not a claim error; (ii) e2-realizing-shift determinism does not affect witness detection (by beta); (iii) the two-case mutation sentinel matches the note's claim. No additional discrepancy found. |

## 2. Repairs

None required. Audit1's verdict "PASS (no repairs)" stands; audit2 identifies no
additional repair and no flaw in audit1's reasoning. The underlying search note
remains negative evidence only ("no witness in searched range"), not a
nonexistence/closure proof.

## 3. Non-repair observations (audit2)

- Reaffirm audit1 observation #1: the `(2,2)+second-swap` loop runs 200
  iterations and accepts 139 disjoint/non-touching candidates with distinct
  letters; the reported `tries=139` is the accepted count, not the iteration
  count. Minor wording ambiguity, not a numeric or claim error.
- Reaffirm audit1 observation #2: `swap_profile_min` fixes `r1=0` (which
  realizes `e1=2` after a single swap) and takes the first shift realizing
  `e2=4`. A different `e2`-realizing shift could change the `(k,s,D)` label
  for the same pair, but `D=mm(rot_{r1}g, rot_{r2}g)` is determined by the
  rotation difference and witness detection is by beta, so the headline
  "no non-SEP* witness in searched range" is unaffected.
- Audit1's checklist (10 items) plus its independent re-verification section
  already cover scope lock, exhaustiveness honesty, O1/`L_cp` caveat, range/
  numeric match, witness guard, mutation, research-docs, evidence classification,
  epsilon-only scope, and target-commit verification. Audit2 adds items 11-13
  (audit1 verdict explicitness, repair soundness, observation accuracy) and
  finds no gap.
- No Lean-checked statement is claimed by either note; both remain finite/
  negative evidence only.

## 4. Independent re-verification (this session)

This audit was independently re-executed in this session: the audit branch
`b3435b17fedfe878d74bc82c83585b6acc1f688e` was re-fetched and verified,
the audit2 branch confirmed based on `FETCH_HEAD`, and all three commands
re-run with identical results:
`python3 -I docs/research/verify_506_bl_balanced_24_l236_search.py`
-> `OK (4159 checks)`, exit 0;
`... --mutate` -> `MUTATION FAIL (2 bad cases): Phi(236,2,4) treated as
certified; 4k lower bound witness guard would miss beta>0.40 at L=236`,
exit 1;
`python3 scripts/check-research-docs.py` -> `research documentation integrity
checks passed`, exit 0.

Independent Decimal spot checks (separate from the verifier) confirm:
- `F = (sqrt(57)+1)/30 = 0.28499448117569165657...`,
  `ln(1/F) = 1.25528546319679567160... >= 1.255`.
- `L=236, m=59`: `M = 3L^2/4 - e1 - e2 = 41766`, `n'=234`,
  `total_excess = 13458`, `cap = 232`, `k = 58 = m-1`, `rem = 2`.
- Phi-extremal profile `(2, 4*59, 234, 236*175)`:
  `beta = f^2 + 59*f^4 + f^234 + 175*f^236 = 0.470444241646... > 0.40`.
- 4k lower bound `f^2 + 58*f^4 + 177*f^236 = 0.463847252030... > 0.40`.
- 4k threshold: `m=49 -> 0.397877355... < 0.40`,
  `m=50 -> 0.404474345... > 0.40`, `m=59 -> 0.463847252... > 0.40`.
- Feasible `(2,4)` structures: `D = 6 - 2k + s` yields exactly
  `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` with `D in {4,5,6}`.

No repairs identified; verdict unchanged (PASS, no repairs).

## 5. Verdict

**PASS (no repairs).**

Audit1's explicit verdict "PASS (no repairs)" is correct and substantiated by
the underlying search note, verifier, and independent re-runs. Audit2 finds no
additional repair and no flaw in audit1's reasoning. The audited result remains
negative evidence only ("no witness in searched range"), not a
nonexistence/closure proof and not Lean-checked.

## Ledger

- Question: Independent audit2 of
  `research/506-s51-bl-balanced-24-l236-search-audit-20261229` at
  `b3435b17fedfe878d74bc82c83585b6acc1f688e` (audit1 note for the balanced
  `(2,4)` `L=236` targeted search), confirming the verdict is explicit and
  any repairs are sound.
- Result: PASS (no repairs). Audit1's verdict "PASS (no repairs)" is explicit
  and correct; no repairs are required and none are claimed. Underlying search
  remains negative evidence only.
- Epistemic class: audit of an audit note of a small exact/finite-checked
  research note; audited result remains numerical/negative evidence only (no
  witness in searched range), not Lean-checked and not a closure/nonexistence
  proof.
- Assumptions: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  scope lock; `epsilon=1/20`; `B=L=236`, `4|L`; balanced equal-composition
  primitive pairs; imported balanced-floor/triangle/Phi/profile/D-family facts
  as cited by the audited note.
- Evidence: `python3 -I docs/research/verify_506_bl_balanced_24_l236_search.py`
  (`OK (4159 checks)`); `python3 -I docs/research/verify_506_bl_balanced_24_l236_search.py --mutate`
  (`MUTATION FAIL (2 bad cases): Phi(236,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=236`, exit 1);
  `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`);
  independent Decimal spot checks for `M`/Phi/4k-lower-bound/profile/threshold
  values.
- Failed approaches: none (audit packet).
- Recommended next packet: follow the audited note's own next step only: attempt
  an explicit 4k-deviation construction for `(2,4)` at `L>=200` (where the 4k
  lower bound exceeds `0.40`); if a candidate is found, check O1/`L_cp` and
  residual-menu obligations explicitly (non-`SEP*` alone is not residual
  membership). No closure claim.
- Branch/commit: `research/506-s51-bl-balanced-24-l236-search-audit2-20261229` / (this audit commit)
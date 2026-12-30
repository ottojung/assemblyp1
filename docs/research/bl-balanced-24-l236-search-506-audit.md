# Audit: balanced `(2,4)` `L=236` targeted `D=4/5/6` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS, no repairs).** Session 51, 2026-12-30,
branch `research/506-s51-bl-balanced-24-l236-search-audit-20261229`, based on
the audited target branch/commit
`research/506-s51-bl-balanced-24-l236-search-20261229` at
`8cdcb09a41958784673ab48558e3102ad599ca83`.

Audited object:
`docs/research/bl-balanced-24-l236-search-506.md` and
`docs/research/verify_506_bl_balanced_24_l236_search.py` at
`8cdcb09a41958784673ab48558e3102ad599ca83`.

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

- `git fetch origin research/506-s51-bl-balanced-24-l236-search-20261229`
  -> fetched commit `8cdcb09a41958784673ab48558e3102ad599ca83` (`FETCH_HEAD`).
- `git switch -c research/506-s51-bl-balanced-24-l236-search-audit-20261229 FETCH_HEAD`
  -> audit branch based on `FETCH_HEAD`.
- `python3 -I docs/research/verify_506_bl_balanced_24_l236_search.py`
  -> `OK (4159 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_24_l236_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): Phi(236,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=236`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed verifier output matched the note's reported numbers:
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
| 1 | Target commit verified | PASS | Fetched `research/506-s51-bl-balanced-24-l236-search-20261229` is `8cdcb09a41958784673ab48558e3102ad599ca83`; audit branch based on `FETCH_HEAD`. |
| 2 | Scope lock present and correct | PASS | Note states exactly `epsilon=1/20`, `B=L>=4`, `4|L`, primitive circular singleton own-length `L`-spectrum fibre, unknown-length context via scope-lock reference, balanced equal-composition; cites [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rates. |
| 3 | No false exhaustiveness / nonexistence / closure claim | PASS | Explicit: status says "not Lean-checked; no nonexistence/closure claim"; §0 says "reports **no non-`SEP*` witness in the searched range** and makes no nonexistence or closure claim"; §2 says "witness not found in this searched range"; §3 says "No non-`SEP*` witness found; no claim that none exists at `L=236` (or any `L>=196`)", "No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure", "No exhaustive search over all balanced pairs"; ledger says "No witness in searched range". |
| 4 | O1/`L_cp` caveat present | PASS | §0 states "O1/`L_cp` residual-menu obligations remain separate from non-`SEP*`" (cites [bl-balanced-residual-506.md](bl-balanced-residual-506.md)). §3 states "No proof of C-e2, BAL-BL-SEP, O1 closure...". Recommended next packet requires: "if found, check O1/`L_cp` and residual-menu obligations explicitly (non-`SEP*` alone is not residual membership)". |
| 5 | Search ranges/claims match verifier | PASS | `S_{59}` single-swap family and `B_{59}` single-swap family ([D]) match reported counts/betas/structures exactly (swap count 20886 = `C(236,2)-4*C(59,2)`). Random balanced-`S` swap search: 3 primitive balanced bases, 20886 swaps each, no `(2,4)` hit ([E]). `(2,2)+second-swap` from `swap(S_{59},0,4)`: 200 candidate second swaps disjoint from `{0,4}` tried (deterministic RNG), 139 disjoint/non-touching tries, 0 `(2,4)` hits ([E]). Random balanced-pair sampling: 40 checked primitive balanced non-rotation pairs at `L=236`, no `(2,4)` pair observed ([F]). |
| 6 | Numeric/structural claims spot-checked | PASS | Independent Decimal arithmetic confirms: `L=236,m=59,M=3L^2/4-e1-e2=41772-6=41766`, `n'=234`, `total_excess=234*236-41766=13458`, `cap=232`, `k=58=m-1`, `rem=2`; Phi-extremal profile `(2,4*59,234,236*175)` (1 e1 term + 59 e2 terms + 1 rem term + 175 tail terms = 236 terms) has beta `f^2+59*f^4+f^234+175*f^236 = 0.470444241646... > 0.40`; 4k lower bound `f^2+58*f^4+177*f^236 = 0.463847252030... > 0.40` (omitted-tail same to displayed precision; tail `~10^-120`). 4k threshold context `m=49 -> 0.397877355... < 0.40`, `m=50 -> 0.404474345... > 0.40`, `m=59 -> 0.463847252... > 0.40` (consistent with imported threshold `L=196/200`). Feasible `(2,4)` `(k,s,D)` table `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` matches formula `D=e1+e2-2k+s = 6-2k+s` and triangle/balanced-floor constraints. |
| 7 | Witness-detection guard present | PASS | `swap_profile_min` returns a `WITNESS` sentinel and caller fails on any non-SEP* `(2,4)` candidate (`beta > BETA_THRESH`); [E]/[F] also fail on non-SEP* witnesses. This prevents a silent non-SEP* miss. |
| 8 | Mutation / research-docs check | PASS | `--mutate` exits 1 with the note's reported message (`2 bad cases: Phi(236,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=236`). `python3 scripts/check-research-docs.py` passes. |
| 9 | Evidence classification honest | PASS | Note labels claims as [proved arithmetic], [proved/imported], [numerical/negative]; "Not Lean-checked"; ledger separates proved/imported/numerical. No general lower bound / no milestone completion claim. |
| 10 | Scope lock `epsilon=1/20` only | PASS | `epsilon=1/20` stated throughout (title, body, ledger, assumptions); verifier uses `f=(sqrt(57)+1)/30`, checks `ln(1/f)>=1.255`; no other noise rates. |

## 2. Repairs

None required.

## 3. Non-repair observations

- The §2/ledger text says "139 disjoint second swaps were tested (200 attempts,
  disjointness/non-touching filter)". The code increments `tries` for each
  candidate pair that is disjoint from `{0,4}` and has different letters, then
  breaks at `tries >= 200`? Actually it loops `for _ in range(200)` and
  increments `tries` only for accepted candidates; the verifier prints
  `tries=139 (2,4)-hits=0`. This is a fixed 200-candidate budget with 139
  accepted tries, consistent with the reported output; minor wording ambiguity,
  not a numeric or claim error.
- The verifier's `swap_profile_min` classifies by the first shift realizing
  `e2=4` (deterministic, after `r1=0` for `e1=2`). This matches the note's
  wording and is sufficient for the reported structure counts. A different
  `e2`-realizing shift could in principle yield a different feasible
  `(k,s,D)` label for the same pair, but the reported result remains "no
  non-SEP* witness in searched range" (witness detection is by beta, not by
  structure label).
- The `--mutate` guard is a two-case sentinel (it does not mutate the search
  logic; it asserts the two named bad conditions are detected), but it
  matches the note's claim and exits 1 with the reported message.
- [D] checks only `m=59` (with the note's main claim at `L=236`); prior
  `m=49,50,51,54,56` context is cited from earlier notes, which is
  appropriate.
- The note's ledger field `Commit: (this commit)` is a placeholder in the
  audited note (not a hash); this does not affect the audited claim.
- Random balanced-pair sampling reports `pairs=40 tries=40` (no rejections),
  consistent with the negligible probability of equal canonical rotations for
  two independent primitive balanced words; not a claim error.
- No Lean-checked statement is claimed; the note remains finite/negative
  evidence only.

## 4. Verdict

**PASS (no repairs).**

The audited note is within scope, makes no false exhaustiveness/nonexistence/
closure claim, includes the O1/`L_cp` residual-menu caveat, and its reported
search ranges/numeric values match the verifier and independent spot checks.
The arithmetic/threshold/profile values at `L=236` are consistent. The result
remains negative evidence only ("no witness in searched range"), not a
nonexistence/closure proof.

## Independent re-verification (this session)

This audit was independently re-executed in this session: the target commit
`8cdcb09a41958784673ab48558e3102ad599ca83` was re-fetched and verified,
the audit branch confirmed based on `FETCH_HEAD`, and all three commands
re-run with identical results:
`python3 -I docs/research/verify_506_bl_balanced_24_l236_search.py`
-> `OK (4159 checks)`, exit 0;
`... --mutate` -> `MUTATION FAIL (2 bad cases): Phi(236,2,4) treated as
certified; 4k lower bound witness guard would miss beta>0.40 at L=236`,
exit 1;
`python3 scripts/check-research-docs.py` -> `research documentation integrity
checks passed`, exit 0. No repairs identified; verdict unchanged (PASS, no
repairs).

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-balanced-24-l236-search-20261229` at
  `8cdcb09a41958784673ab48558e3102ad599ca83` (balanced `(2,4)` `L=236`
  targeted `D=4/5/6` search note + verifier).
- Result: PASS (no repairs). Search ranges/claims, scope lock
  (`epsilon=1/20`), O1/`L_cp` caveat, witness-detection guard, mutation
  behavior, and research-doc checks verified. Independent Decimal spot checks
  confirmed the `M`/Phi/4k-lower-bound/profile values at `L=236`.
- Epistemic class: audit of a small exact/finite-checked research note;
  audited result remains numerical/negative evidence only (no witness in
  searched range), not Lean-checked and not a closure/nonexistence proof.
- Assumptions: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  scope lock; `epsilon=1/20`; `B=L=236`, `4|L`; balanced equal-composition
  primitive pairs; imported balanced-floor/triangle/Phi/profile/D-family facts
  as cited by the audited note.
- Evidence: `python3 -I docs/research/verify_506_bl_balanced_24_l236_search.py`
  (`OK (4159 checks)`); `python3 -I docs/research/verify_506_bl_balanced_24_l236_search.py --mutate`
  (`MUTATION FAIL (2 bad cases): Phi(236,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=236`, exit 1);
  `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`);
  independent Decimal spot checks for `M`/Phi/4k-lower-bound/profile values.
- Failed approaches: none (audit packet).
- Recommended next packet: if this front continues, follow the audited note's
  own next step only: attempt an explicit 4k-deviation construction for
  `(2,4)` at `L>=200` where the 4k lower bound exceeds `0.40`; if a candidate
  is found, check O1/`L_cp` and residual-menu obligations explicitly (do not
  promote non-`SEP*` alone to residual membership). No closure claim.
- Branch/commit: `research/506-s51-bl-balanced-24-l236-search-audit-20261229` / (this audit commit)
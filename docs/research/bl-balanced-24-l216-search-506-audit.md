# Audit: balanced `(2,4)` `L=216` targeted `D=4/5/6` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS, no repairs).** Session 51, 2026-12-29,
branch `research/506-s51-bl-balanced-24-l216-search-audit-20261229`, based on
the audited target branch/commit
`research/506-s51-bl-balanced-24-l216-search-20261229` at
`90b473c8b00b6ba44078248619430d914d2e23dc`.

Audited object (code font, not a link to a different branch tip):
`docs/research/bl-balanced-24-l216-search-506.md` and
`docs/research/verify_506_bl_balanced_24_l216_search.py` at
`90b473c8b00b6ba44078248619430d914d2e23dc`.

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

- `python3 -I docs/research/verify_506_bl_balanced_24_l216_search.py`
  -> `OK (3513 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_24_l216_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): Phi(216,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=216`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed verifier output matched the note's reported numbers:
`S_{54}` (`L=216`) single-swap family gave 17496 swaps, 2756 `(2,4)` hits,
all SEP* with beta `0.121742639...` (min=max at displayed precision in this
family), structures `(0,0,6): 2652, (1,0,4): 104`; `B_{54}` gave 17496 swaps,
424 `(2,4)` hits, all SEP* (min beta `0.088402031...`, max beta
`0.094503452...`), all `(0,0,6)`; 3 random balanced-`S` swap scans at
`L=216` (17496 swaps each) gave no `(2,4)` hit; `(2,2)+second-swap` from
`swap(S_{54},0,4)` (200 candidate second swaps disjoint from `{0,4}`, fixed
deterministic RNG) gave 1 realized `(2,4)`, SEP*, `(0,0,6)`, beta
`0.121742639...` (p=102,q=100); 40 random balanced-pair samples at `L=216`
gave 0 `(2,4)` pairs.

## 1. Checklist

| # | Check | Result | Notes |
|---|---|---|---|
| 1 | Target commit verified | PASS | Fetched `research/506-s51-bl-balanced-24-l216-search-20261229` is `90b473c8b00b6ba44078248619430d914d2e23dc`; audit branch based on `FETCH_HEAD`. |
| 2 | Scope lock present and correct | PASS | Note states exactly `epsilon=1/20`, `B=L>=4`, `4|L`, primitive circular singleton own-length `L`-spectrum fibre, unknown-length context via scope-lock reference, balanced equal-composition; cites [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rates. |
| 3 | No false exhaustiveness / nonexistence / closure claim | PASS | Explicit: "no witness found in range; not Lean-checked; no nonexistence/closure claim" (title/status), "reports **no non-`SEP*` witness in the searched range** and makes no nonexistence or closure claim" (§0), "witness not found in this searched range" (§2), "No non-`SEP*` witness found; no claim that none exists at `L=216` (or any `L>=196`)", "No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure", "No exhaustive search over all balanced pairs" (§3), "No witness in searched range" (ledger). |
| 4 | O1/`L_cp` caveat present | PASS | §0 states "O1/`L_cp` residual-menu obligations remain separate from non-`SEP*`" (cites [bl-balanced-residual-506.md](bl-balanced-residual-506.md)). §3 states "No proof of C-e2, BAL-BL-SEP, O1 closure..." Recommended next packet requires: "if found, check O1/`L_cp` and residual-menu obligations explicitly (non-`SEP*` alone is not residual membership)". |
| 5 | Search ranges/claims match verifier | PASS | `S_{54}` single-swap family and `B_{54}` single-swap family ([D]) match reported counts/betas/structures exactly (swap count 17496 = `C(216,2)-4*C(54,2)`). Random balanced-`S` swap search: 3 primitive balanced bases, 17496 swaps each, no `(2,4)` hit ([E]). `(2,2)+second-swap` from `swap(S_{54},0,4)`: 200 candidate second swaps disjoint from `{0,4}` tried (deterministic RNG), 1 realized `(2,4)`, SEP* `(0,0,6)`, beta `0.121742639...` ([E]). Random balanced-pair sampling: 40 checked primitive balanced non-rotation pairs at `L=216`, no `(2,4)` pair observed ([F]). |
| 6 | Numeric/structural claims spot-checked | PASS | Independent Decimal arithmetic confirms: `L=216,m=54,M=3L^2/4-e1-e2=34992-6=34986`, `n'=214`, `total_excess=214*216-34986=11238`, `cap=212`, `k=53=m-1`, `rem=2`; Phi-extremal profile `(2,4*54,214,216*160)` (1+54+1+160=216 terms) has beta `f^2+54*f^4+f^214+160*f^216 = 0.437459293566... > 0.40`; 4k lower bound `f^2+53*f^4+162*f^216 = 0.430862303950... > 0.40` (omitted-tail same to displayed precision). 4k threshold context `m=49 -> 0.397877355... < 0.40`, `m=50 -> 0.404474345... > 0.40`, `m=54 -> 0.430862303... > 0.40` (consistent with imported threshold `L=196/200`). Feasible `(2,4)` `(k,s,D)` table `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` matches formula `D=e1+e2-2k+s = 6-2k+s` and triangle/balanced-floor constraints. |
| 7 | Witness-detection guard present | PASS | `swap_profile_min` returns a `WITNESS` sentinel and caller fails on any non-SEP* `(2,4)` candidate (`beta > BETA_THRESH`); [E]/[F] also fail on non-SEP* witnesses. This prevents a silent non-SEP* miss. |
| 8 | Mutation / research-docs check | PASS | `--mutate` exits 1 with the note's reported message (`2 bad cases: Phi(216,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=216`). `python3 scripts/check-research-docs.py` passes. |
| 9 | Evidence classification honest | PASS | Note labels claims as [proved arithmetic], [proved/imported], [numerical/negative]; "Not Lean-checked"; ledger separates proved/imported/numerical. No general lower bound / no milestone completion claim. |
| 10 | Scope lock `epsilon=1/20` only | PASS | `epsilon=1/20` stated throughout (title, body, ledger, assumptions); verifier uses `f=(sqrt(57)+1)/30`, checks `ln(1/f)>=1.255`; no other noise rates. |

## 2. Repairs

None required.

## 3. Non-repair observations

- The §2/ledger text says "200 disjoint second swaps were tested" for the
  `(2,2)+second-swap` construction. The code increments `tries` for each
  candidate pair that is disjoint from `{0,4}` and has different letters, then
  breaks at `tries >= 200`; the verifier prints `tries=200 (2,4)-hits=1`.
  This is a fixed candidate-try budget (not a post-profile-filter count) and
  is consistent with the reported output; minor wording ambiguity, not a
  numeric or claim error.
- The verifier's `swap_profile_min` classifies by the first shift realizing
  `e2=4` (deterministic, after `r1=0` for `e1=2`). This matches the note's
  wording and is sufficient for the reported structure counts. A different
  `e2`-realizing shift could in principle yield a different feasible
  `(k,s,D)` label for the same pair, but the reported result remains "no
  non-SEP* witness in searched range".
- The `--mutate` guard is a two-case sentinel (it does not mutate the search
  logic; it asserts the two named bad conditions are detected), but it
  matches the note's claim and exits 1 with the reported message.
- [D] checks only `m=54` (with a code comment noting `m=53` context omitted
  to keep runtime bounded); the note's main claim is at `L=216` and cites
  `m=49,50,51` context from prior notes, which is appropriate.

## 4. Verdict

**PASS (no repairs).**

The audited note is within scope, makes no false exhaustiveness/nonexistence/
closure claim, includes the O1/`L_cp` residual-menu caveat, and its reported
search ranges/numeric values match the verifier and independent spot checks.
The arithmetic/threshold/profile values at `L=216` are consistent. The result
remains negative evidence only ("no witness in searched range"), not a
nonexistence/closure proof.

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-balanced-24-l216-search-20261229` at
  `90b473c8b00b6ba44078248619430d914d2e23dc` (balanced `(2,4)` `L=216`
  targeted `D=4/5/6` search note + verifier).
- Result: PASS (no repairs). Search ranges/claims, scope lock
  (`epsilon=1/20`), O1/`L_cp` caveat, witness-detection guard, mutation
  behavior, and research-doc checks verified. Independent Decimal spot checks
  confirmed the `M`/Phi/4k-lower-bound/profile values at `L=216`.
- Epistemic class: audit of a small exact/finite-checked research note;
  audited result remains numerical/negative evidence only (no witness in
  searched range), not Lean-checked and not a closure/nonexistence proof.
- Assumptions: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  scope lock; `epsilon=1/20`; `B=L=216`, `4|L`; balanced equal-composition
  primitive pairs; imported balanced-floor/triangle/Phi/profile/D-family facts
  as cited by the audited note.
- Evidence: `python3 -I docs/research/verify_506_bl_balanced_24_l216_search.py`
  (`OK (3513 checks)`); `python3 -I docs/research/verify_506_bl_balanced_24_l216_search.py --mutate`
  (`MUTATION FAIL (2 bad cases): Phi(216,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=216`, exit 1);
  `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`);
  independent Decimal spot checks for `M`/Phi/4k-lower-bound/profile values.
- Failed approaches: none (audit packet).
- Recommended next packet: if this front continues, follow the audited note's
  own next step only: attempt an explicit 4k-deviation construction for
  `(2,4)` at `L>=200` where the 4k lower bound exceeds `0.40`; if a candidate
  is found, check O1/`L_cp` and residual-menu obligations explicitly (do not
  promote non-`SEP*` alone to residual membership). No closure claim.
- Branch/commit: `research/506-s51-bl-balanced-24-l216-search-audit-20261229` / (this audit commit)

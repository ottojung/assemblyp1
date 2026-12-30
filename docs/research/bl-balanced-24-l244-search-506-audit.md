# Audit: balanced `(2,4)` `L=244` targeted `D=4/5/6` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS, no repairs).** Session 51, 2026-12-30,
branch `research/506-s51-bl-balanced-24-l244-search-audit-20261229`, based on
the audited target branch/commit
`research/506-s51-bl-balanced-24-l244-search-20261229` at
`3c5da9b5fc14a896c5def28249d63526d63eee14`.

Audited object:
`docs/research/bl-balanced-24-l244-search-506.md` and
`docs/research/verify_506_bl_balanced_24_l244_search.py` at
`3c5da9b5fc14a896c5def28249d63526d63eee14`.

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

- `git fetch origin research/506-s51-bl-balanced-24-l244-search-20261229`
  -> fetched commit `3c5da9b5fc14a896c5def28249d63526d63eee14` (`FETCH_HEAD`).
- `git switch -c research/506-s51-bl-balanced-24-l244-search-audit-20261229 FETCH_HEAD`
  -> audit branch based on `FETCH_HEAD`.
- `python3 -I docs/research/verify_506_bl_balanced_24_l244_search.py`
  -> `OK (4414 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_24_l244_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): Phi(244,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=244`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed verifier output matched the note's reported numbers:
`S_{61}` (`L=244`) single-swap family gave 22326 swaps, 3540 `(2,4)` hits,
all SEP* with beta `0.12549337783876405961679759818755108884852194465698126227840512266727103774866554`
(min=max at displayed precision in this family), structures
`(0,0,6): 3480`, `(1,0,4): 60`; `B_{61}` gave 22326 swaps, 480 `(2,4)`
hits, all SEP* (min beta `0.088402031198482015101569600884536711419766951965643179193574939653523031872307967`,
max beta `0.094503452095394507640626001547471057426591466340753086613621870038410159997190515`),
all `(0,0,6)`; 3 random balanced-`S` swap scans at `L=244` (22326 swaps each)
gave no `(2,4)` hit; `(2,2)+second-swap` from `swap(S_{61},0,4)` (200 candidate
second swaps, disjoint/non-touching filter) gave 144 tried disjoint swaps and
2 `(2,4)` hits, both SEP* (beta `0.125493...`), both `(0,0,6)`; 40 random
balanced-pair samples at `L=244` gave 0 `(2,4)` pairs.

## 1. Checklist

| # | Check | Result | Notes |
|---|---|---|---|
| 1 | Target commit verified | PASS | Fetched `research/506-s51-bl-balanced-24-l244-search-20261229` is `3c5da9b5fc14a896c5def28249d63526d63eee14`; audit branch based on `FETCH_HEAD`. |
| 2 | Scope lock present and correct | PASS | Note states exactly `epsilon=1/20`, `B=L>=4`, `4|L`, primitive circular singleton own-length `L`-spectrum fibre, unknown-length context via scope-lock reference, balanced equal-composition; cites [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rates. |
| 3 | No false exhaustiveness / nonexistence / closure claim | PASS | Explicit: status says "not Lean-checked; no nonexistence/closure claim"; §0 says "reports **no non-`SEP*` witness in the searched range** and makes no nonexistence or closure claim"; §2 says "witness not found in this searched range"; §3 says "No non-`SEP*` witness found; no claim that none exists at `L=244` (or any `L>=196`)", "No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure", "No exhaustive search over all balanced pairs"; ledger says "No witness in searched range". |
| 4 | O1/`L_cp` caveat present | PASS | §0 states "O1/`L_cp` residual-menu obligations remain separate from non-`SEP*`" (cites [bl-balanced-residual-506.md](bl-balanced-residual-506.md)). §3 states "No proof of C-e2, BAL-BL-SEP, O1 closure...". Recommended next packet requires: "if found, check O1/`L_cp` and residual-menu obligations explicitly (non-`SEP*` alone is not residual membership)". |
| 5 | Search ranges/claims match verifier | PASS | `S_{61}` single-swap family and `B_{61}` single-swap family ([D]) match reported counts/betas/structures exactly (swap count 22326 = `C(244,2)-4*C(61,2)`). Random balanced-`S` swap search: 3 primitive balanced bases, 22326 swaps each, no `(2,4)` hit ([E]). `(2,2)+second-swap` from `swap(S_{61},0,4)`: 200 candidate second swaps disjoint from `{0,4}` tried (deterministic RNG), 144 disjoint/non-touching tries, 2 `(2,4)` hits ([E]). Random balanced-pair sampling: 40 checked primitive balanced non-rotation pairs at `L=244`, no `(2,4)` pair observed ([F]). |
| 6 | Numeric/structural claims spot-checked | PASS | Independent Decimal arithmetic confirms: `L=244,m=61,M=3L^2/4-e1-e2=44652-6=44646`, `n'=242`, `total_excess=242*244-44646=14402`, `cap=240`, `k=60=m-1`, `rem=2`; Phi-extremal profile `(2, 4*61, 242, 244*181)` (1 e1 term + 61 e2 terms + 1 rem term + 181 tail terms = 244 terms) has beta `f^2+61*f^4+f^242+181*f^244 = 0.483638220878... > 0.40`; 4k lower bound `f^2+60*f^4+183*f^244 = 0.477041231262... > 0.40` (omitted-tail same to displayed precision; tail `~10^-120`). 4k threshold context `m=49 -> 0.397877355... < 0.40`, `m=50 -> 0.404474345... > 0.40`, `m=61 -> 0.477041231... > 0.40` (consistent with imported threshold `L=196/200`). Feasible `(2,4)` `(k,s,D)` table `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` matches formula `D=e1+e2-2k+s = 6-2k+s` and triangle/balanced-floor constraints (verified via check_B on exhaustive small / sampled balanced primitive pairs). |
| 7 | Witness-detection guard present | PASS | `swap_profile_min` returns a `WITNESS` sentinel and caller fails on any non-SEP* `(2,4)` candidate (`beta > BETA_THRESH`); [E]/[F] also fail on non-SEP* witnesses. This prevents a silent non-SEP* miss. |
| 8 | Mutation / research-docs check | PASS | `--mutate` exits 1 with the note's reported message (`2 bad cases: Phi(244,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=244`). `python3 scripts/check-research-docs.py` passes. |
| 9 | Evidence classification honest | PASS | Note labels claims as [proved arithmetic], [proved/imported], [numerical/negative]; "Not Lean-checked"; ledger separates proved/imported/numerical. No general lower bound / no milestone completion claim. |
| 10 | Scope lock `epsilon=1/20` only | PASS | `epsilon=1/20` stated throughout (title, body, ledger, assumptions); verifier uses `f=(sqrt(57)+1)/30`, checks `ln(1/f)>=1.255`; no other noise rates. |

## 2. Repairs

None required. No `R-` IDs.

## 3. Non-repair observations

- The §2/ledger text says "144 disjoint second swaps were tested (200 attempts,
  disjointness/non-touching filter)". The code increments `tries` for each
  candidate pair that is disjoint from `{0,4}` and has different letters, then
  loops over a fixed 200-candidate budget; the verifier prints
  `tries=144 (2,4)-hits=2`. This is a fixed 200-candidate budget with 144
  accepted tries, consistent with the reported output; minor wording ambiguity,
  not a numeric or claim error.
- The verifier's `swap_profile_min` classifies by the first shift realizing
  `e2=4` (deterministic, after `r1=0` for `e1=2`). This matches the note's
  wording and is sufficient for the reported result (witness detection is by
  beta, not by structure label). A different `e2`-realizing shift could in
  principle yield a different feasible `(k,s,D)` label for the same pair, but
  the reported result remains "no non-SEP* witness in searched range" (witness
  detection is by beta, not by structure label).
- The `--mutate` guard is a two-case sentinel (it does not mutate the search
  logic; it asserts the two named bad conditions are detected), but it matches
  the note's claim and exits 1 with the reported message.
- [D] checks only `m=61` (with the note's main claim at `L=244`); prior
  `m=49,50,51,54,56,59,60` context is cited from earlier notes, which is
  appropriate.
- The note's ledger field `Commit: (this commit)` is a placeholder in the
  audited note (not a hash); this does not affect the audited claim.
- Random balanced-pair sampling reports `pairs=40 tries=40` (no rejections),
  consistent with the negligible probability of equal canonical rotations for
  two independent primitive balanced words; not a claim error.
- No Lean-checked statement is claimed; the note remains finite/negative
  evidence only.
- Independent Decimal spot checks (M, Phi-extremal beta, 4k lower bound,
  threshold `m=49/50`) all match the note and verifier to full precision.

## 4. Verdict

**PASS (no repairs).**

The audited note is within scope, makes no false exhaustiveness/nonexistence/
closure claim, includes the O1/`L_cp` residual-menu caveat, and its reported
search ranges/numeric values match the verifier and independent spot checks.
The arithmetic/threshold/profile values at `L=244` are consistent. The result
remains negative evidence only ("no witness in searched range"), not a
nonexistence/closure proof.

## Independent re-verification (this session)

This audit was independently re-executed in this session: the target commit
`3c5da9b5fc14a896c5def28249d63526d63eee14` was re-fetched and verified,
the audit branch confirmed based on `FETCH_HEAD`, and all three commands
re-run with identical results:
`python3 -I docs/research/verify_506_bl_balanced_24_l244_search.py`
-> `OK (4414 checks)`, exit 0;
`... --mutate` -> `MUTATION FAIL (2 bad cases): Phi(244,2,4) treated as
certified; 4k lower bound witness guard would miss beta>0.40 at L=244`,
exit 1;
`python3 scripts/check-research-docs.py` -> `research documentation integrity
checks passed`, exit 0. Independent Decimal spot checks for `M`/Phi/4k-lower-
bound/profile/threshold values all match. No repairs identified; verdict
unchanged (PASS, no repairs).

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-balanced-24-l244-search-20261229` at
  `3c5da9b5fc14a896c5def28249d63526d63eee14` (balanced `(2,4)` `L=244`
  targeted `D=4/5/6` search note + verifier).
- Result: PASS (no repairs). Search ranges/claims, scope lock
  (`epsilon=1/20`), O1/`L_cp` caveat, witness-detection guard, mutation
  behavior, and research-doc checks verified. Independent Decimal spot checks
  confirmed the `M`/Phi/4k-lower-bound/profile/threshold values at `L=244`.
- Epistemic class: audit of a small exact/finite-checked research note;
  audited result remains numerical/negative evidence only (no witness in
  searched range), not Lean-checked and not a closure/nonexistence proof.
- Assumptions: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  scope lock; `epsilon=1/20`; `B=L=244`, `4|L`; balanced equal-composition
  primitive pairs; imported balanced-floor/triangle/Phi/profile/D-family facts
  as cited by the audited note.
- Evidence: `python3 -I docs/research/verify_506_bl_balanced_24_l244_search.py`
  (`OK (4414 checks)`); `python3 -I docs/research/verify_506_bl_balanced_24_l244_search.py --mutate`
  (`MUTATION FAIL (2 bad cases): Phi(244,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=244`, exit 1);
  `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`);
  independent Decimal spot checks for `M`/Phi/4k-lower-bound/profile/threshold values.
- Failed approaches: none (audit packet).
- Recommended next packet: if this front continues, follow the audited note's
  own next step only: attempt an explicit 4k-deviation construction for
  `(2,4)` at `L>=200` where the 4k lower bound exceeds `0.40`; if a candidate
  is found, check O1/`L_cp` and residual-menu obligations explicitly (do not
  promote non-`SEP*` alone to residual membership). No closure claim.
- Branch/commit: `research/506-s51-bl-balanced-24-l244-search-audit-20261229` / (this audit commit)
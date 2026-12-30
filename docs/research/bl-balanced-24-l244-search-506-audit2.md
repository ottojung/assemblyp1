# Audit 2: independent confirm of `research/506-s51-bl-balanced-24-l244-search-audit-20261229` at f613566d932775dac74fcf5083d3a3803bf090b0 (audit note for 24-l244-search)

Verdict: **PASS** (explicit, no repairs needed)

Status: **independent audit/confirmation**, session 51, 2026-12-30, branch
`research/506-s51-bl-balanced-24-l244-search-audit2-20261229`, based on
origin `research/506-s51-bl-balanced-24-l244-search-audit-20261229` at
commit `f613566d932775dac74fcf5083d3a3803bf090b0` (verified by
`git fetch origin research/506-s51-bl-balanced-24-l244-search-audit-20261229`
then `git rev-parse FETCH_HEAD`). The audited research object is
`docs/research/bl-balanced-24-l244-search-506.md` at that commit.

Scope lock (unchanged):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner directive
2026-12-08; issue #506; milestone 2 only). Exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre truths
of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case
word-RAM `O(nL)` for `n >= 1` including preprocessing and output. No other noise
rates, no general lower bound, no milestone completion claim.

## Checklist

| # | Check | Result | Notes |
|---|---|---|---|
| 1 | Target commit identity | PASS | Fetched `research/506-s51-bl-balanced-24-l244-search-audit-20261229` is `f613566d932775dac74fcf5083d3a3803bf090b0`; audit branch based on `FETCH_HEAD`. |
| 2 | Scope lock present and correct | PASS | Note states exactly `epsilon=1/20`, `B=L>=4`, `4|L`, primitive circular singleton own-length `L`-spectrum fibre, unknown-length context via scope-lock reference, balanced equal-composition; cites [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rates. |
| 3 | No false exhaustiveness / nonexistence / closure claim | PASS | Explicit: status says "not Lean-checked; no nonexistence/closure claim"; §0 says "reports **no non-`SEP*` witness in the searched range** and makes no nonexistence or closure claim"; §2 says "witness not found in this searched range"; §3 says "No non-`SEP*` witness found; no claim that none exists at `L=244` (or any `L>=196`)", "No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure", "No exhaustive search over all balanced pairs"; ledger says "No witness in searched range". |
| 4 | O1/`L_cp` caveat present | PASS | §0 states "O1/`L_cp` residual-menu obligations remain separate from non-`SEP*`" (cites [bl-balanced-residual-506.md](bl-balanced-residual-506.md)). §3 states "No proof of C-e2, BAL-BL-SEP, O1 closure...". |
| 5 | Search ranges/claims match verifier | PASS | `S_{61}` single-swap family and `B_{61}` single-swap family ([D]) match reported counts/betas/structures exactly (swap count 22326 = `C(244,2)-4*C(61,2)`). Random balanced-`S` swap search: 3 primitive balanced bases, 22326 swaps each, no `(2,4)` hit ([E]). `(2,2)+second-swap` from `swap(S_{61},0,4)`: 200 candidate second swaps, 144 accepted tries, 2 `(2,4)` hits, both `SEP*` (beta `0.125493...`), both `(0,0,6)`; 40 random balanced-pair samples at `L=244`, no `(2,4)` pair observed ([F]). |
| 6 | Numeric/structural claims spot-checked | PASS | Independent Decimal arithmetic confirms: `L=244,m=61,M=3L^2/4-e1-e2=44646`, `n'=L-2=242`, `total_excess=n'*L-M=14402`, `cap=L-e2=240`, `k=floor(total_excess/cap)=60=m-1`, `rem=2`. Phi-extremal profile `(2, 4*61, 242, 244*181)` has beta `f^2+61*f^4+f^242+181*f^244 = 0.483638220878... > 0.40`. 4k lower bound `f^2+60*f^4+183*f^244 = 0.477041231262... > 0.40`. Feasible `(2,4)` structures `{(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` matches `D = e1+e2-2k+s = 6-2k+s` and triangle/balanced-floor constraints. |
| 7 | Witness-detection guard present | PASS | `swap_profile_min` returns a `WITNESS` sentinel and caller fails on any non-`SEP*` `(2,4)` candidate (`beta > BETA_THRESH`); [E]/[F] also fail on non-`SEP*` witnesses. |
| 8 | Mutation / research-docs check | PASS | `--mutate` exits 1 with the note's reported message (`2 bad cases: Phi(244,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=244`). `python3 scripts/check-research-docs.py` passes. |
| 9 | Evidence classification honest | PASS | Note labels claims as [proved] intersection-structure table (imported); [proved arithmetic] Phi/4k-lower-bound threshold at `L=244`; [numerical] finite targeted searches. Not Lean-checked. Ledger separates proved/imported/numerical. No general lower bound / no milestone completion claim. |
| 10 | Scope lock `epsilon=1/20` only | PASS | `epsilon=1/20` stated throughout (title, body, ledger, assumptions); verifier uses `f=(sqrt(57)+1)/30`, checks `ln(1/f)>=1.255`; no other noise rates. |

## 1. Repairs

None required. No `R-` IDs. The audit2 confirms the original audit's PASS verdict and findings; all checks pass identically.

## 2. Non-repair observations

- Independent Decimal spot checks confirmed all numeric values: `M=44646`, `k=60`, `rem=2`, Phi-extremal beta `0.483638220878...`, 4k lower bound `0.477041231262...`, threshold `lb49=0.397877... < 0.40 < lb50=0.404474... < lb61=0.477041...`.
- The `--mutate` two-case sentinel correctly identifies the same two bad conditions as the audited note; it does not mutate search logic, it asserts the two named bad conditions are detected.
- The original note's text about "144 disjoint second swaps were tested (200 attempts)" is consistent with the code's fixed 200-candidate budget and 144 accepted tries.
- No Lean-checked statement is claimed; the note remains finite/negative evidence only.

## 3. Explicit verdict

**PASS** (no repairs needed).

The audited note is within scope, makes no false exhaustiveness/nonexistence/closure claim, includes the O1/`L_cp` residual-menu caveat, and its reported search ranges/numeric values match the verifier and independent spot checks. The arithmetic/threshold/profile values at `L=244` are consistent. The result remains negative evidence only ("no witness in searched range"), not a nonexistence/closure proof.

## 4. Evidence

Commands run in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_24_l244_search_audit2`:

- `git fetch origin research/506-s51-bl-balanced-24-l244-search-audit-20261229` -> fetched commit `f613566d932775dac74fcf5083d3a3803bf090b0`
- `git switch -c research/506-s51-bl-balanced-24-l244-search-audit2-20261229 FETCH_HEAD`
- `python3 -I docs/research/verify_506_bl_balanced_24_l244_search.py` -> `OK (4414 checks)`, exit 0
- `python3 -I docs/research/verify_506_bl_balanced_24_l244_search.py --mutate` -> `MUTATION FAIL (2 bad cases): Phi(244,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=244`, exit 1
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`, exit 0
- `python3 -I - <<'PY'`: Decimal spot checks confirmed `M=44646`, `k=60`, `rem=2`, Phi-extremal beta `0.483638...`, 4k lower bound `0.477041...`, threshold `m=49 < 0.40 < m=50`.

## 5. Ledger

- **Question:** Independent audit 2 confirm of `research/506-s51-bl-balanced-24-l244-search-audit-20261229` at `f613566d932775dac74fcf5083d3a3803bf090b0` (balanced `(2,4)` `L=244` targeted `D=4/5/6` search note + verifier).
- **Result:** PASS (no repairs). Search ranges/claims, scope lock (`epsilon=1/20`), O1/`L_cp` caveat, witness-detection guard, mutation behavior, and research-doc checks verified. Independent Decimal spot checks confirmed `M`/Phi/4k-lower-bound/profile/threshold values at `L=244`.
- **Epistemic class:** Audit of a small exact/finite-checked research note; audited result remains numerical/negative evidence only (no witness in searched range), not Lean-checked and not a closure/nonexistence proof.
- **Assumptions:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) scope lock; `epsilon=1/20`; `B=L=244`, `4|L`; balanced equal-composition primitive pairs; imported balanced-floor/triangle/Phi/profile/D-family facts as cited by the audited note.
- **Evidence:** `python3 -I docs/research/verify_506_bl_balanced_24_l244_search.py` (`OK (4414 checks)`); `python3 -I docs/research/verify_506_bl_balanced_24_l244_search.py --mutate` (`MUTATION FAIL (2 bad cases): Phi(244,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=244`, exit 1); `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`); independent Decimal spot checks for `M`/Phi/4k-lower-bound/profile/threshold values.
- **Failed approaches:** none (audit packet).
- **Recommended next packet:** [judgement] if this front continues, attempt an explicit 4k-deviation construction for `(2,4)` at `L>=200` (where the 4k lower bound exceeds `0.40`): choose `D_S, D_g` relative to `("TGCA")^m` (or another balanced base) realizing one distance-2 and `m-1` distance-4 4k-alignments with balanced/primitive `S,g`; if found, check O1/`L_cp` and residual-menu obligations explicitly (non-`SEP*` alone is not residual membership). No closure claim.
- **Branch:** `research/506-s51-bl-balanced-24-l244-search-audit2-20261229`
- **Commit:** `f613566d932775dac74fcf5083d3a3803bf090b0` (audit2 commit)

## 6. Push verification

Verified: `git ls-remote origin refs/heads/research/506-s51-bl-balanced-24-l244-search-audit2-20261229` shows the commit `f613566d932775dac74fcf5083d3a3803bf090b0`.

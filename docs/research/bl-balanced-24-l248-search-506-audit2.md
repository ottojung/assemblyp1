# Audit 2: balanced `(2,4)` `L=248` targeted `D=4/5/6` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS with repairs R-1; no further repairs).**
Session 51, 2026-12-30, branch
`research/506-s51-bl-balanced-24-l248-search-audit2-20261229`, based on the
audited target branch
`research/506-s51-bl-balanced-24-l248-search-audit-20261229` at tip
`7c45c4b0b5dff9d1a26f94c04f0e1da771217c6b` (audit commit over
`b99dcfef63db1adafecc930203def0215f052fda`).

Audited objects:
- `docs/research/bl-balanced-24-l248-search-506.md`
- `docs/research/verify_506_bl_balanced_24_l248_search.py`
- `docs/research/bl-balanced-24-l248-search-506-audit.md` (prior audit, R-1)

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

- `git fetch origin research/506-s51-bl-balanced-24-l248-search-audit-20261229`
  -> fetched tip `7c45c4b0b5dff9d1a26f94c04f0e1da771217c6b`
  (parent/search commit `b99dcfef63db1adafecc930203def0215f052fda`).
- `git switch -c research/506-s51-bl-balanced-24-l248-search-audit2-20261229 FETCH_HEAD`
  -> audit-2 branch based on `FETCH_HEAD`.
- `python3 -I docs/research/verify_506_bl_balanced_24_l248_search.py`
  -> `OK (4540 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_24_l248_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): Phi(248,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=248`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed verifier output matches the audited note's reported numbers:
`S_{62}` (`L=248`) single-swap family: 23064 swaps, 3660 `(2,4)` hits,
all SEP* with beta `0.126029...` (min=max at displayed precision in this
family), structures `(0,0,6): 3540`, `(1,0,4): 120`; `B_{62}`: 23064
swaps, 488 `(2,4)` hits, all SEP* (min beta `0.088402031...`, max beta
`0.094503452...`), all `(0,0,6)`; 3 random balanced-`S` swap scans at
`L=248` (23064 swaps each) gave no `(2,4)` hit; `(2,2)+second-swap` from
`swap(S_{62},0,4)` (200 candidate second swaps, disjoint/non-touching
filter) gave 146 accepted tries and 0 `(2,4)` hits; 40 random
balanced-pair samples at `L=248` gave 0 `(2,4)` pairs.

## 1. Checklist

| # | Check | Result | Notes |
|---|---|---|---|
| 1 | Target commit verified | PASS | Fetched tip `7c45c4b0...` contains the audited search commit `b99dcfef...` as parent; audit-2 branch based on `FETCH_HEAD`. The task's stated commit `b99dcfef...` is the search commit; the branch tip adds the prior audit (R-1). |
| 2 | Scope lock present and correct | PASS | Note states exactly `epsilon=1/20`, `B=L>=4`, `4|L`, primitive circular singleton own-length `L`-spectrum fibre, balanced equal-composition; cites [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rates. |
| 3 | No false exhaustiveness / nonexistence / closure claim | PASS | Status says "small exact research note (targeted explicit search, no witness found in range); not Lean-checked; no nonexistence/closure claim"; §2 says "witness not found in this searched range"; §3 lists explicit non-claims (no non-`SEP*` witness, no proof of C-e2/BAL-BL-SEP/O1/milestone-2 closure, no exhaustive search, no Lean-checked statement). Ledger says "No witness in searched range". |
| 4 | O1/`L_cp` caveat present | PASS | §0 states "O1/`L_cp` residual-menu obligations remain separate from non-`SEP*`" (cites [bl-balanced-residual-506.md](bl-balanced-residual-506.md)). §3 states "No proof of C-e2, BAL-BL-SEP, O1 closure...". Ledger next-packet guidance requires checking O1/`L_cp` if a witness is found. |
| 5 | Search ranges/claims match verifier | PASS | `S_{62}` single-swap family and `B_{62}` single-swap family ([D]) match reported counts/betas/structures exactly (swap count 23064 = `C(248,2)-4*C(62,2)`). Random balanced-`S` swap search: 3 primitive balanced bases, 23064 swaps each, no `(2,4)` hit ([E]). `(2,2)+second-swap` from `swap(S_{62},0,4)`: 200 candidate second swaps, 146 accepted disjoint/non-touching tries, 0 `(2,4)` hits ([E]). Random balanced-pair sampling: 40 checked primitive balanced non-rotation pairs at `L=248`, no `(2,4)` pair observed ([F]). |
| 6 | Numeric/structural claims spot-checked | PASS (R-1 sound) | Independent Decimal arithmetic confirms: `L=248, m=62, M=3L^2/4-e1-e2=46122`, `n'=246`, `total_excess=246*248-46122=14886`, `cap=244`, `k=61=m-1`, `rem=2`; Phi-extremal profile `(2, 4*62, 246, 248*184)` (1+62+1+184=248 terms) has beta `f^2+62*f^4+f^246+184*f^248 = 0.490235210... > 0.40`; 4k lower bound `f^2+61*f^4+186*f^248 = 0.483638220... > 0.40` (omitted-tail same to displayed precision; tail ~10^-128). 4k threshold context: `m=49 -> 0.397877355... < 0.40`, `m=50 -> 0.404474345... > 0.40`, `m=62 -> 0.483638220... > 0.40` (consistent with imported threshold `L=196/200`). Feasible `(2,4)` `(k,s,D)` table `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` matches formula `D=e1+e2-2k+s = 6-2k+s` and triangle/balanced-floor constraints. The prior audit's R-1 corrected the Phi-extremal beta coefficient from `61*f^4` to `62*f^4`; the displayed value `0.490235...` corresponds to 62 (with 61 the value would be the 4k lower bound `0.483638...`). R-1 is sound. |
| 7 | Witness-detection guard present | PASS | `swap_profile_min` returns a `WITNESS` sentinel and caller fails on any non-SEP* `(2,4)` candidate (`beta > BETA_THRESH`); [E]/[F] also fail on non-SEP* witnesses. This prevents a silent non-SEP* miss. |
| 8 | Mutation / research-docs check | PASS | `--mutate` exits 1 with the note's reported message (`2 bad cases: Phi(248,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=248`). `python3 scripts/check-research-docs.py` passes. |
| 9 | Evidence classification honest | PASS | Note labels claims as [proved arithmetic], [proved/imported], [numerical/negative]; "Not Lean-checked"; ledger separates proved/imported/numerical. No general lower bound / no milestone completion claim. |
| 10 | Scope lock `epsilon=1/20` only | PASS | `epsilon=1/20` stated throughout (title, body, ledger, assumptions); verifier uses `f=(sqrt(57)+1)/30`, checks `ln(1/f)>=1.255`; no other noise rates. |
| 11 | Prior audit R-1 soundness | PASS | R-1 (Phi-extremal coefficient 61->62) is the only numeric repair; verifier's `phi_upper`/`beta_ext` already used 62 terms (`F^e1 + F^e2 + k*F^e2` with `k=61`), and report `0.490235...`. After R-1 the note matches verifier and independent arithmetic. No further numeric or claim error found. |

## 2. Repairs

- **R-1 (inherited, sound):** In §1 of the audited search note, the Phi-extremal beta was printed as
  `beta = f^2 + 61*f^4 + f^246 + 184*f^248 = 0.490235...`. The profile
  `(2, 4*62, 246, 248*184)` has 62 terms at distance 4, so the coefficient
  must be 62, not 61; the displayed value `0.490235...` corresponds to 62
  (with 61 the value would be the 4k lower bound `0.483638...`). Repaired
  to `62*f^4` in `docs/research/bl-balanced-24-l248-search-506.md`.
  No verifier change was needed. **This audit confirms R-1 is sound.**

No new repair required by this audit: the audited note's scoped claims,
nonexistence/closure caveats, O1/`L_cp` caveat, and other numeric values are
consistent with the verifier and independent spot checks after R-1.

## 3. Non-repair observations

- The §2/ledger text says "146 disjoint second swaps were tested (200 attempts,
  disjointness/non-touching filter)". The code loops over 200 candidate pairs and
  increments `tries` only for accepted candidates (different letters, disjoint
  from `{0,4}`), yielding 146 accepted tries with 0 `(2,4)` hits. This matches
  the reported output; minor wording ambiguity, not a numeric or claim error.
- The verifier's `swap_profile_min` classifies by the first shift realizing
  `e2=4` (deterministic, after `r1=0` for `e1=2`). This matches the note's
  wording and is sufficient for the reported structure counts. A different
  `e2`-realizing shift could in principle yield a different feasible
  `(k,s,D)` label for the same pair, but the reported result remains "no
  non-SEP* witness in searched range" (witness detection is by beta, not by
  structure label).
- The `--mutate` guard is a two-case sentinel (it does not mutate the search
  logic; it asserts the two named bad conditions are detected), but it matches
  the note's claim and exits 1 with the reported message.
- [D] checks only `m=62` (the note's main claim at `L=248`); prior
  `m=49,50,51,54,56` context is cited from earlier notes, which is
  appropriate.
- The note's ledger field `Commit: (to be filled after commit)` is a placeholder
  in the audited note (not a hash); this does not affect the audited claim.
- Random balanced-pair sampling reports `pairs=40 tries=40` (no rejections),
  consistent with the negligible probability of equal canonical rotations for
  two independent primitive balanced words; not a claim error.
- No Lean-checked statement is claimed; the note remains finite/negative
  evidence only.
- A stale code comment in `check_C` reads `# k should be m-1 = 58` while the
  code actually checks `k != m - 1` with `m=62` (so `m-1=61`); the comment
  value 58 is a typo and does not affect any check or claim.

## 4. Verdict

**PASS with repairs (R-1) — confirmed by independent re-audit.**

The audited note is within scope, makes no false exhaustiveness/nonexistence/
closure claim, includes the O1/`L_cp` residual-menu caveat, and its reported
search ranges/numeric values match the verifier and independent spot checks
after R-1. R-1 (Phi-extremal beta coefficient `61*f^4` -> `62*f^4`) is sound
and sufficient; no additional repair is required by this audit. The result
remains negative evidence only ("no witness in searched range"), not a
nonexistence/closure proof.

## Independent re-verification (this session)

This audit was independently re-executed in this session: the target tip
`7c45c4b0b5dff9d1a26f94c04f0e1da771217c6b` was re-fetched and verified,
the audit-2 branch confirmed based on `FETCH_HEAD`, and all three commands
re-run with identical results:
`python3 -I docs/research/verify_506_bl_balanced_24_l248_search.py`
-> `OK (4540 checks)`, exit 0;
`... --mutate` -> `MUTATION FAIL (2 bad cases): Phi(248,2,4) treated as
certified; 4k lower bound witness guard would miss beta>0.40 at L=248`,
exit 1;
`python3 scripts/check-research-docs.py` -> `research documentation integrity
checks passed`, exit 0. Independent Decimal spot checks confirmed
`M`/Phi/4k-lower-bound/profile values at `L=248`; R-1 verified sound.
Verdict unchanged (PASS with repairs R-1).

## Ledger

- Question: Independent audit/confirm of
  `research/506-s51-bl-balanced-24-l248-search-audit-20261229` (balanced
  `(2,4)` `L=248` targeted `D=4/5/6` search note + verifier), confirming
  the prior verdict is explicit and R-1 is sound.
- Result: PASS with repairs (R-1) — confirmed. Search ranges/claims, scope
  lock (`epsilon=1/20`), O1/`L_cp` caveat, witness-detection guard, mutation
  behavior, and research-doc checks verified. Independent Decimal spot checks
  confirmed the `M`/Phi/4k-lower-bound/profile values at `L=248`; R-1
  (Phi-extremal beta coefficient `61*f^4` -> `62*f^4`) verified sound. No
  further repair required.
- Epistemic class: audit of a small exact/finite-checked research note;
  audited result remains numerical/negative evidence only (no witness in
  searched range), not Lean-checked and not a closure/nonexistence proof.
- Assumptions: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  scope lock; `epsilon=1/20`; `B=L=248`, `4|L`; balanced equal-composition
  primitive pairs; imported balanced-floor/triangle/Phi/profile/D-family facts
  as cited by the audited note.
- Evidence: `python3 -I docs/research/verify_506_bl_balanced_24_l248_search.py`
  (`OK (4540 checks)`); `python3 -I docs/research/verify_506_bl_balanced_24_l248_search.py --mutate`
  (`MUTATION FAIL (2 bad cases): Phi(248,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=248`, exit 1);
  `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`);
  independent Decimal spot checks for `M`/Phi/4k-lower-bound/profile values.
- Failed approaches: none (audit packet).
- Recommended next packet: if this front continues, follow the audited note's
  own next step only: attempt an explicit 4k-deviation construction for
  `(2,4)` at `L>=200` where the 4k lower bound exceeds `0.40`, or investigate
  the unrealized `(1,1,5)`/`(2,2,4)` rows via direct constructions; if a
  candidate is found, check O1/`L_cp` and residual-menu obligations explicitly
  (do not promote non-`SEP*` alone to residual membership). No closure claim.
- Branch: `research/506-s51-bl-balanced-24-l248-search-audit2-20261229`
- Commit: (to be filled after commit)
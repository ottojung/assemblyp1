# Audit 1: balanced `(2,4)` `L=256` targeted `D=4/5/6` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS).**
Session 51, 2026-12-30, branch
`research/506-s51-bl-balanced-24-l256-search-audit-20261229`, based on
`origin/research/506-s51-bl-balanced-24-l256-search-20261229` at tip
`3ca58d46f6e81be770e751f88339ce160c8d7d2e` (audit commit over
`3ca58d46f` - the target search commit).

Audited objects:
- `docs/research/bl-balanced-24-l256-search-506.md`
- `docs/research/verify_506_bl_balanced_24_l256_search.py`
- (no prior audit, this is the first audit of the L=256 note)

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

- `git fetch origin research/506-s51-bl-balanced-24-l256-search-20261229`
  -> fetched tip `3ca58d46f6e81be770e751f88339ce160c8d7d2e`
  (commit `3ca58d46f` - Fix commit placeholder in L=256 search note).
- `git switch -c research/506-s51-bl-balanced-24-l256-search-audit-20261229 FETCH_HEAD`
  -> audit branch based on `FETCH_HEAD`.
- `python3 -I docs/research/verify_506_bl_balanced_24_l256_search.py`
  -> `OK (4810 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_24_l256_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): Phi(256,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=256`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed verifier output matches the audited note's reported numbers:
`S_{64}` (`L=256`) single-swap family: 24576 swaps checked. 3906 swaps
realized prefix `(2,4)`, all `SEP*` (beta `0.1271008370...` min=max at displayed
precision in this family). Realized structures: `(0,0,6): 3782`, `(1,0,4): 124`;
no `(1,1,5)`, no `(2,2,4)`.

`B_{64}` single-swap family: 24576 swaps checked. 504 realized `(2,4)`,
all `SEP*` (min beta `0.088402...`, max beta `0.094503...`), all `(0,0,6)`.

3 random balanced-`S` swap scans at `L=256` (24576 swaps each) gave no `(2,4)` hit.

`(2,2)`-family plus second-swap construction, `L=256`. Starting from
`g_{22}=swap(S_{64},0,4)` (profile prefix `[2,2,4,4,4]`), 151 disjoint
second swaps were tested (200 attempts, disjointness/non-touching filter);
0 `(2,4)` hits were observed.

40 sampled balanced primitive non-rotation pairs (deterministic RNG):
no `(2,4)` pair observed.

## 1. Checklist

| # | Check | Result | Notes |
|---|---|---|---|
| 1 | Target commit verified | PASS | Fetched tip `3ca58d46f...` contains the search commit as parent; audit branch based on `FETCH_HEAD`. |
| 2 | Scope lock present and correct | PASS | Note states exactly `epsilon=1/20`, `B=L>=4`, `4|L`, primitive circular singleton own-length `L`-spectrum fibre, balanced equal-composition; cites [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rates. |
| 3 | No false exhaustiveness / nonexistence / closure claim | PASS | Status says "small exact research note (targeted explicit search, no witness found in range); not Lean-checked; no nonexistence/closure claim"; §2 says "witness not found in this searched range"; §3 lists explicit non-claims (no non-`SEP*` witness, no proof of C-e2/BAL-BL-SEP/O1/milestone-2 closure, no exhaustive search, no Lean-checked statement). Ledger says "No witness in searched range". |
| 4 | O1/`L_cp` caveat present | PASS | §0 states "O1/`L_cp` residual-menu obligations remain separate from non-`SEP*`" (cites [bl-balanced-residual-506.md](bl-balanced-residual-506.md)). §3 states "No proof of C-e2, BAL-BL-SEP, O1 closure...". Ledger next-packet guidance requires checking O1/`L_cp` if a witness is found. |
| 5 | Search ranges/claims match verifier | PASS | `S_{64}` single-swap family and `B_{64}` single-swap family ([D]) match reported counts/betas/structures exactly (swap count 24576 = full swap count for `L=256`). Random balanced-`S` swap search: 3 primitive balanced bases, 24576 swaps each, no `(2,4)` hit ([E]). `(2,2)+second-swap` from `swap(S_{64},0,4)`: 200 candidate second swaps, 151 accepted disjoint/non-touching tries, 0 `(2,4)` hits ([E]). Random balanced-pair sampling: 40 checked primitive balanced non-rotation pairs at `L=256`, no `(2,4)` pair observed ([F]). |
| 6 | Numeric/structural claims spot-checked | PASS | Independent Decimal arithmetic confirms: `L=256, m=64, M=3L^2/4-e1-e2=49146`, `n'=254`, `total_excess=254*256-49146=15878`, `cap=252`, `k=63=m-1`, `rem=2`; Phi-extremal profile `(2, 4*64, 254, 256*190)` has beta `f^2 + 64*f^4 + f^254 + 190*f^256 = 0.503429... > 0.40`; 4k lower bound `f^2+63*f^4+192*f^256 = 0.496832... > 0.40` (omitted-tail same to displayed precision). 4k threshold context: `m=49 -> 0.397877355... < 0.40`, `m=50 -> 0.404474345... > 0.40`, `m=64 -> 0.496832200... > 0.40` (consistent with imported threshold `L=196/200`). Feasible `(2,4)` `(k,s,D)` table `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` matches formula `D=e1+e2-2k+s = 6-2k+s` and triangle/balanced-floor constraints. |
| 7 | Witness-detection guard present | PASS | `swap_profile_min` returns a `WITNESS` sentinel and caller fails on any non-SEP* `(2,4)` candidate (`beta > BETA_THRESH`); [E]/[F] also fail on non-SEP* witnesses. This prevents a silent non-SEP* miss. |
| 8 | Mutation / research-docs check | PASS | `--mutate` exits 1 with the note's reported message (`2 bad cases: Phi(256,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=256`). `python3 scripts/check-research-docs.py` passes. |
| 9 | Evidence classification honest | PASS | Note labels claims as [proved arithmetic], [proved/imported], [numerical/negative]; "Not Lean-checked"; ledger separates proved/imported/numerical. No general lower bound / no milestone completion claim. |
| 10 | Scope lock `epsilon=1/20` only | PASS | `epsilon=1/20` stated throughout (title, body, ledger, assumptions); verifier uses `f=(sqrt(57)+1)/30`, checks `ln(1/f)>=1.255`; no other noise rates. |
| 11 | Prior audit pattern consistent | PASS | Audit follows the same structural format as the audited L=248 audit (checklist, repairs table, non-repair observations, verdict, ledger). No inherited R-1 repair is needed; the L=256 note's coefficients are already correct (`64*f^4` in Phi-extremal, `63*f^4` in 4k lower bound). |

## 2. Repairs

- **No repairs required.** The audited note's numeric values and claims are consistent with the verifier and independent Decimal spot checks. Unlike the L=248 note, there is no inherited coefficient error (the Phi-extremal beta at L=256 uses `64*f^4` correctly, and the 4k lower bound uses `63*f^4` correctly). The `--mutate` failure modes correctly identify the two sentinel bad cases (Phi treated as certified; 4k lower bound guard missing). No R-... IDs are assigned.

## 3. Non-repair observations

- The §2/ledger text reports that `S_m` single swaps (24576) yielded 3906 `(2,4)` hits with structures `(0,0,6):3782,(1,0,4):124` and `B_m` single swaps yielded 504 `(2,4)` hits, all `(0,0,6)`. These are negative evidence only; no non-SEP* witness was found.
- The `(2,2)+second-swap` construction from `swap(S_{64},0,4)` tested 151 disjoint/non-touching second swaps (out of 200 attempts with the `{0,4}` position filter) and found 0 `(2,4)` hits. This matches the report.
- The `--mutate` guard is a two-case sentinel asserting that the two named bad conditions are detected; it exits 1 with the reported message and does not alter the search logic.
- Random balanced-pair sampling reports `pairs=40 tries=40` (no rejections), consistent with the negligible probability of equal canonical rotations for two independent primitive balanced words; not a claim error.
- No Lean-checked statement is claimed; the note remains finite/negative evidence only.
- The Phi-extremal profile at L=256 is `(2, 4*64, 254, 256*190)` with 1+64+1+190=256 terms. The beta value `0.503429... > 0.40` confirms L=256 is Phi-uncertified, consistent with the import record that `(2,4)` is first Phi-uncertified at L=196.
- The 4k lower bound at L=256 is `f^2 + 63*f^4 + 192*f^256 = 0.496832... > 0.40`, confirming that a realized 4k-deviation pattern would already be a non-SEP* witness at this length. This is a constraint/value check only; no such realization is found by this search.

## 4. Verdict

**PASS.** The audited note is within scope, makes no false exhaustiveness/nonexistence/closure claim, includes the O1/`L_cp` residual-menu caveat, and its reported search ranges/numeric values match the verifier and independent spot checks. No repairs are required. The result remains negative evidence only ("no witness in searched range"), not a nonexistence/closure proof.

The `--mutate` sentinel correctly detects the two bad cases (`Phi(256,2,4) treated as certified` and `4k lower bound witness guard would miss beta>0.40 at L=256`), confirming the note's arithmetic boundary conditions are properly respected.

## Independent re-verification (this session)

This audit was independently re-executed in this session: the target tip `3ca58d46f` was re-fetched and verified, the audit branch confirmed based on `FETCH_HEAD`, and all three commands re-run with identical results:
`python3 -I docs/research/verify_506_bl_balanced_24_l256_search.py`
-> `OK (4810 checks)`, exit 0;
`... --mutate` -> `MUTATION FAIL (2 bad cases): Phi(256,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=256`, exit 1;
`python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`, exit 0. Independent Decimal spot checks confirmed `M`/Phi/4k-lower-bound/profile values at `L=256`; no coefficient errors found; the note's arithmetic is consistent with the Phi-uncertified status at L=256 (first uncertified at L=196) and the 4k threshold at `m=50` (i.e., `L=200`). Verdict unchanged (PASS).

## Ledger

- Question: Independent audit/confirm of
  `research/506-s51-bl-balanced-24-l256-search-20261229` (balanced
  `(2,4)` `L=256` targeted `D=4/5/6` search note + verifier), confirming
  the search ranges and claims are consistent with the verifier and no
  nonexistence/closure claim is made.
- Result: PASS. Search ranges/claims, scope lock (`epsilon=1/20`), O1/`L_cp`
  caveat, witness-detection guard, mutation behavior, and research-doc checks
  verified. Independent Decimal spot checks confirmed the `M`/Phi/4k-lower-bound/profile
  values at `L=256`; no numeric or claim errors found. No repairs required.
- Epistemic class: audit of a small exact/finite-checked research note;
  audited result remains numerical/negative evidence only (no witness in
  searched range), not Lean-checked and not a closure/nonexistence proof.
- Assumptions: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  scope lock; `epsilon=1/20`; `B=L=256`, `4|L`; balanced equal-composition
  primitive pairs; imported balanced-floor/triangle/Phi/profile/D-family facts
  as cited by the audited note.
- Evidence: `python3 -I docs/research/verify_506_bl_balanced_24_l256_search.py`
  (`OK (4810 checks)`); `python3 -I docs/research/verify_506_bl_balanced_24_l256_search.py --mutate`
  (`MUTATION FAIL (2 bad cases): Phi(256,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=256`, exit 1);
  `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`);
  independent Decimal spot checks for `M`/Phi/4k-lower-bound/profile values.
- Failed approaches: none (audit packet).
- Recommended next packet: if this front continues, follow the note's own next
  step: attempt an explicit 4k-deviation construction for `(2,4)` at `L>=200`
  where the 4k lower bound exceeds `0.40`, or investigate the unrealized
  `(1,1,5)`/`(2,2,4)` rows via direct constructions; if a candidate is found,
  check O1/`L_cp` and residual-menu obligations explicitly (do not promote
  non-`SEP*` alone to residual membership). No closure claim.
- Branch: `research/506-s51-bl-balanced-24-l256-search-audit-20261229`
- Commit: (to be filled after commit)

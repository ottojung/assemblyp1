# Audit: `bl-balanced-24-d5-direct-506.md` / `verify_506_bl_balanced_24_d5_direct.py`

Audit target commit: `882476b6b2a2ff81b021be9779332b2a483eed8e`
(`research/506-s51-bl-balanced-24-d5-direct-20261229`).
Audit branch: `research/506-s51-bl-balanced-24-d5-direct-audit-20261229`
(based on the target commit). Auditor: Iceman Contributor Free (OpenCode), 2026-12-30.

Scope lock (read before audit): `docs/research/joint-input-linear-goal-506.md`
(issue #506, milestone 2 only, exactly `epsilon=1/20`, primitive circular
singleton own-length `L`-spectrum fibre, unknown length `h>=L>=2`, branching
allowed, `n` iid uniform-start oriented reads of common length `L`, estimator
gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L`,
`0<delta<=1/8`, worst-case word-RAM `O(nL)`). No other noise rates, no closure
claim, no general lower bound.

## Files audited

- `docs/research/bl-balanced-24-d5-direct-506.md`
- `docs/research/verify_506_bl_balanced_24_d5_direct.py`

## Commands run

- `git fetch origin research/506-s51-bl-balanced-24-d5-direct-20261229` (fetched
  `882476b6b2a2ff81b021be9779332b2a483eed8e`, matches requested commit).
- `git switch -c research/506-s51-bl-balanced-24-d5-direct-audit-20261229 FETCH_HEAD`
  (audit branch based on target).
- `python3 -I docs/research/verify_506_bl_balanced_24_d5_direct.py`
  -> `OK (28881 checks)`, exit 0. Reported:
  `[G] sanity example: L=12 delta=1 p=2 q=5 beta=0.088027 profile=[2, 4, 7, 8, 10, 10, 11, 11]`;
  `[F] L=196 delta=28 (d=28,m=7) built=0 cand24_d5=0`; `delta=49 (d=49,m=4) built=0`;
  `delta=56/84/112/140/168 (m=7) built=0`; `delta=98 (d=98,m=2) built=0`;
  `delta=147 (d=49,m=4) built=0`; `small-m total_built=0 total_cand=0`;
  `[D] L=196 random: samples=2000 D5-hits=0 candidates=0 nonSEP24=0`;
  `[E] L=200 random: samples=1000 D5-hits=0 candidates=0 nonSEP24=0`.
- `python3 -I docs/research/verify_506_bl_balanced_24_d5_direct.py --mutate`
  -> `FAIL: mutated sentinel (forced failure)`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`.

## Checklist

| Item | Result | Notes |
|---|---|---|
| Target commit verified | PASS | Fetched tip is `882476b6b2a2ff81b021be9779332b2a483eed8e`. |
| Audit branch based on target | PASS | `git switch -c ... FETCH_HEAD` from the fetched target. |
| Scope lock epsilon=1/20 | PASS | Title/status/ledger reference `joint-input-linear-goal-506.md`; verifier uses `F=(sqrt(57)+1)/30` (epsilon=1/20). No other noise rates. |
| No closure claim | PASS | Status/§6/ledger explicitly state "no nonexistence/closure claim", "No ... milestone-2 closure claim", "Not ... no exhaustive ... no closure". |
| O1/L_cp caveat | PASS | §6 states "A found witness would still require O1/`L_cp` and residual-menu obligations before any residual-membership claim" and "No ... C-e2 / BAL-BL-SEP / O1 / residual-menu / milestone-2 closure claim". Ledger reiterates. |
| (1,1,5) characterization (§1) | PASS | Correct: for 2-swap `{p,q}` with `e_0=2`, `e_delta = |C_delta \ {p,q}| + ind_p + ind_q` where `ind_p=[g[(p+delta)%L]!=g[q]]`, `ind_q=[g[(q+delta)%L]!=g[p]]`. With `D=|C_delta|=5` this is 4 iff `ind_p+ind_q=1`. Converse/forced-`{p,q} subset C_delta` argument is sound (non-M2 swapped position is cross-matched so in `C_delta`; common M1∩M2 position has `s=1` so in `C_delta`). Verifier §B confirms formula and `(k,s,D)=(1,1,5)` on random D=5 hits. |
| L=196,delta=4 (d=4,m=49) D=5 obstruction (§2) | PASS | Correct count obstruction. `r_a=49-49*c_a in {0,49}`. `(5)`: `sum c_a=3` => `(0,0,0,49)` constant, contradicts 5 changes. `(3,2)`: `sum c_a=2` => `(0,0,49,49)`, two letters fully consumed by constant cycles, remaining two letters cannot support a 3-change cycle (needs 3 distinct cyclic run letters). Verifier §C checks all 64 count assignments and sanity-checks the 3-distinct-run-letter property exhaustively for `m'=3..7` (929 checks). |
| Small-m D=5 check at L=196 (§3) | PASS with repair R2 | The count-obstruction conclusion is correct for the reported `m in {2,4,7}`: `m=2` cannot realize 3/5 changes; `m=4` makes `(5)` count-impossible and `(3,2)` letter-impossible; `m=7` gives `(5)` pattern `(0,0,0,7)` constant and `(3,2)` pattern `(0,0,7,7)` leaving only 2 letters for a 3-change cycle. However the note/method claims "exhaustive cycle-list construction/enumeration..." while verifier §F caps `(3,2)` cycle-pair tries at 5000 (`tried > cap`), which triggers for `m=7` (840 3-change x 252 2-change pairs), and uses one fixed residue-class assignment. The count argument supports the conclusion; the "exhaustive cycle-list" method label is overstated for `m=7,(3,2)`. |
| Random D=5 search L=196/200 (§4) | PASS | Numbers reproduced: L=196 2000 samples, 0 D5 hits, 0 candidates; L=200 1000 samples, 0 D5 hits, 0 candidates. Verifier asserts no non-SEP* (2,4) witness and sanity-rechecks any sample candidates (none present). |
| L=12 sanity witness (§5) | PASS with repair R1 | Concrete witness reproduced: `g=AAACCCGGTTTG`, `S=swap(g,2,5)=AACCCAGGTTTG`, `delta=1`, `D_g(1)=5`, `p=2,q=5`, `ind_p=0,ind_q=1`, profile `[2,4,7,8,10,10,11,11,11,11,11,12]`, `beta=0.0880274635...<=0.40` (SEP*). Independent manual check confirms. Note's `C_delta` is misprinted as `{0,2,5,8,11}`; actual `C_delta` is `{2,5,7,10,11}` (positions where `g[i]!=g[(i+1)%12]`). |
| No overclaim | PASS | No Lean claim, no general lower bound, no nonexistence claim, no exhaustive all-delta/large-m D=5 coverage claim, no C-e2/BAL-BL-SEP/O1/residual-menu/milestone-2 closure claim, no other noise rates. |
| Mutate guard | PASS (weak) | `--mutate` exits 1 via sentinel; guard exists but is not a logic-mutation test. |
| Research-doc integrity | PASS | `python3 scripts/check-research-docs.py` passes. |

## Independent spot checks

- Manual L=12 witness check (Python, same formulas): confirms `balanced g/S`,
  `mm(g,S)=2`, `D_g(1)=5`, `C_delta=[2,5,7,10,11]`, `ind_p=False`, `ind_q=True`,
  full profile `[2,4,7,8,10,10,11,11,11,11,11,12]`, `beta=0.08802746354003439`,
  `e1=2,e2=4`.
- (2,4) feasible-set arithmetic: `e1+e2=6`, `D=e1+e2-2k+s` over `0<=s<=k<=2`,
  `4<=D<=6` gives exactly `{(0,0,6),(1,1,5),(1,0,4),(2,2,4)}` (matches verifier §A).
- Phi thresholds: verifier asserts `U_{2,4}(192)<=0.40 < U_{2,4}(196) < U_{2,4}(200)`
  (matches note).

## Repairs

No code/note repairs applied in this audit (audit note only). Recommended
non-blocking repairs:

- **R1 (note factual error, minor).** §5 / sanity witness gives
  `C_delta={0,2,5,8,11}` but the actual `C_delta` for `g=AAACCCGGTTTG`,
  `delta=1` is `{2,5,7,10,11}`. The witness itself is correct (positions 2,5
  are in the real `C_delta`, cross-matches/profile/beta all correct); only the
  printed `C_delta` set is wrong.
- **R2 (note/verifier method overclaim).** §3 and ledger claim "exhaustive
  cycle-list construction/enumeration" for `m in {2,4,7}` at `L=196`, but
  verifier §F caps the `(3,2)` cycle-pair loop at 5000 tries and uses one fixed
  residue-class-to-cycle assignment. For `m=7` this cap triggers
  (`840*252` pairs). The conclusion is still supported by the count obstruction
  already stated in §3 (for `m=7`: `(5)` forces `(0,0,0,7)` constant; `(3,2)`
  forces `(0,0,7,7)` leaving only 2 letters for a 3-change cycle). Fix by
  either (a) rewording to "count-obstructed for these `m`; cycle-list
  construction confirmed with capped/single-assignment search" or (b) removing
  the cap / enumerating assignments and pinning deterministic counts.
- **R3 (verifier strength, optional).** `--mutate` is sentinel-only. §F does not
  assert deterministic built/candidate counts. Since generation is deterministic,
  asserting counts would pin the reported evidence.
- **R4 (note clarity, optional).** §2 states "balanced `D=5` partitions are
  `(5)` and `(3,2)`" without the one-line reason `(4,1)/(2,2,1)/...` are
  excluded because a 1-change cycle is impossible. The reason is standard and
  the conclusion is correct.

## Verdict

**PASS with repairs (non-blocking).**

The reported computations reproduce (`OK (28881 checks)`, mutate exit 1,
research-docs check pass). The `(1,1,5)` characterization and the
`L=196,delta=4` D=5 balance-count obstruction are mathematically sound. The
L=12 sanity witness is real (independently checked) but its `C_delta` is
misprinted in the note (R1). The small-`m` conclusion for `m=2,4,7` is
supported by the stated count obstruction, but the "exhaustive cycle-list
construction" method claim is overstated relative to the capped/single-assignment
verifier search for `m=7,(3,2)` (R2). No semantic error found that invalidates
the note's "no non-SEP* witness in range" result.

## Ledger

- Question: Independent audit of commit `882476b6b2a2ff81b021be9779332b2a483eed8e` (balanced (2,4) direct D=5 (1,1,5) search note/verifier).
- Result: PASS with non-blocking repairs R1-R4. No semantic error invalidates the reported "no non-SEP* witness in range" result; note has a C_delta transcription error (R1) and an overstated exhaustiveness label for the m=7 cycle-list search (R2).
- Epistemic class: audit (reproduced finite computation + source/logic inspection + independent spot check). Not a proof of nonexistence; not Lean-checked.
- Assumptions: scope lock in `docs/research/joint-input-linear-goal-506.md` (issue #506, milestone 2, epsilon=1/20 only); imported 23struct/l200-search/family2 facts as cited; balanced equal-composition primitive pairs.
- Evidence: `python3 -I docs/research/verify_506_bl_balanced_24_d5_direct.py` -> `OK (28881 checks)`; `--mutate` exit 1; `python3 scripts/check-research-docs.py` pass; independent manual check of L=12 witness (C_delta/profile/beta/cross-match); direct confirmation that m=7 (3,2) count obstruction holds (r_a pattern (0,0,7,7), 2 letters only).
- Failed approaches: none (audit only; no new search/proof attempted).
- Recommended next packet: fix R1 (C_delta in L=12 example) and R2 (qualify m=7 search as count-obstructed / capped confirmation, or make verifier exhaustive); then proceed per note recommendation (sample/construct D=5 realizations at count-feasible L=196 deltas such as d=1,m=196 and d=2,m=98, or attempt algebraic/profile obstruction for (1,1,5)).
- Branch: `research/506-s51-bl-balanced-24-d5-direct-audit-20261229`
- Commit: (this audit commit)

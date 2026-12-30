# Independent audit 3b: audit3 of balanced (2,3) D=4 direct3 different shift/cycle patterns (#506 M2)

Status: **independent audit note 3b** (session 51, 2026-12-30, audit branch
`research/506-s51-bl-balanced-23-d4-direct3-audit3b-20261229`, based on target
commit `802fc43a5537aed14938d508cf8df29952fa723d` ("Audit3 balanced (2,3)
D=4 direct3 search PASS (independent confirm) (#506 M2)"). Audited object:
[bl-balanced-23-d4-direct3-506-audit3b.md](bl-balanced-23-d4-direct3-506-audit3b.md)
(independent audit 3 of
[bl-balanced-23-d4-direct3-506.md](bl-balanced-23-d4-direct3-506.md) and
[verify_506_bl_balanced_23_d4_direct3.py](verify_506_bl_balanced_23_d4_direct3.py)),
plus the underlying source note and verifier. Exactly `epsilon = 1/20`
symmetric substitution; no other noise rate. No Lean; no manuscript change; no
milestone completion claimed. This audit independently re-runs the verifier and
re-checks the audit3 claims, confirming audit3's PASS verdict.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2: exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

Context read on `origin/optimal-noisy`: the accepted notes
[bl-balanced-23-d4-direct-506.md](bl-balanced-23-d4-direct-506.md),
[bl-balanced-23struct-506.md](bl-balanced-23struct-506.md),
[bl-balanced-23-l60-search-506.md](bl-balanced-23-l60-search-506.md),
[bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md),
[bl-balanced-residual-506.md](bl-balanced-residual-506.md).

## 0. Verdict

**PASS.** The audited audit3 note is within scope, makes no closure /
nonexistence / general-lower-bound / milestone-completion claim, and carries
the required O1/`L_cp` and residual-menu caveat. The verifier reproduces
(`OK (32 checks)`) and `--mutate` exits 1 as documented.
`python3 scripts/check-research-docs.py` passes. The reported search outcomes
match the run. The core structural test (`try_114_candidates` /
`structure_from_pair`) matches the imported 23struct formula and the direct1
characterization. The balance-feasibility labels for the (2,2) rows are
correct at the equation level (independently rechecked with all start
offsets: E/F/J/K yield 0 balanced words; G/H are balance-feasible). The
(4)-pattern feasible-d counts and distinct-count relabelling (R1) are
confirmed. R1-R3 repairs (from audit1, applied in audit2) are confirmed
present and correct. R4 (sentinel-only `--mutate`) remains optional and is
left as documented. One non-blocking wording observation (R5) is recorded:
audit3 checklist item #15's "forced" justification conflates shift-specific
mismatch distances with profile (rotation-min) distances; the equality of
`(1,1,4)` and `(2,3)` counts is empirical in the covered families. No
repair is required for correctness and none is applied to code; the source
note's conservative "observed in range" wording should be preferred.

## 1. Setup / reproduction

- `git fetch origin research/506-s51-bl-balanced-23-d4-direct3-audit3-20261229`:
  fetched the target branch.
- Target commit verified: `802fc43a5537aed14938d508cf8df29952fa723d`
  ("Audit3 balanced (2,3) D=4 direct3 search PASS (independent confirm)
  (#506 M2)").
- Audit3b branch:
  `git switch -c research/506-s51-bl-balanced-23-d4-direct3-audit3b-20261229
  FETCH_HEAD`.
- `python3 -I docs/research/verify_506_bl_balanced_23_d4_direct3.py`:
  `OK (32 checks)` (exit 0). Summary:
  `total_g=119588 total_(1,1,4)=150912 (2,3)=150912 nonSEP*=0`.
- `python3 -I docs/research/verify_506_bl_balanced_23_d4_direct3.py --mutate`:
  `FAIL: mutated sentinel (forced failure)` (exit 1).
- `python3 scripts/check-research-docs.py`: passes.
- Independent checks performed in this pass:
  - exhaustive (2,2)-pattern generation with all start offsets for E/F/J/K
    (L,delta,d) = (60,5,5),(60,3,3),(72,9,9),(72,3,3) yields 0 balanced
    words in every case;
  - exhaustive (4)-pattern generation distinct counts: C/D/I =
    360/8640/432 distinct of 1440/34560/1728 yielded (factor 4);
  - L=72 (4)-pattern feasible-d balance-count gives {1,9} (matches N);
  - for all (1,1,4) candidates in C/D/I, the profile prefix is (2,3)
    (138240 + 5760 + 6912 = 150912 candidates, all (2,3)).

## 2. Checklist

| # | Check | Verdict | Notes |
|---|---|---|---|
| 1 | Scope lock (epsilon=1/20 only, B=L, primitive circular singleton own-length L-spectrum fibre, unknown h>=L>=2, branching allowed, n iid uniform-start oriented common-length-L reads, estimator gets neither h nor B, target N_A <= C N*(B,L,delta) uniform in B>=L, 0<delta<=1/8, O(nL) worst-case word-RAM, n>=1 including preprocessing/output) | PASS | Stated in header and section 0/ledger of audit3; no other noise rate, no fixed-L-only/known-length/homogeneous-length weakening, no practical-engineering claim. |
| 2 | No closure / no nonexistence / no general lower bound / no milestone completion claim | PASS | Repeated "no nonexistence/closure claim", "not Lean-checked", "no ... closure claim"; ledger states "No witness in range" and "No nonexistence/closure". |
| 3 | O1/`L_cp` / residual-menu caveat present | PASS | Section 4 and ledger of audit3 explicitly require O1/`L_cp` and residual-menu obligations before any residual-membership claim; also states non-`SEP*` alone is not residual membership. |
| 4 | Verifier runs and is deterministic/stdlib-only | PASS | `OK (32 checks)` reproduced; stdlib only (`itertools`, `math`, `random`, `sys`, `decimal`); deterministic (fixed seeds/explicit ranges); no network/filesystem input. |
| 5 | `--mutate` fails | PASS (sentinel) | Exits 1 with `FAIL: mutated sentinel (forced failure)` as documented. R4 notes this is sentinel-only. |
| 6 | (2,3)/(3,3) structure table (A) | PASS | Local exhaustive check over k<=e1,s<=k matches 23struct/direct1 formulas: (2,3) -> {(0,0,5),(1,1,4)}; (3,3) -> {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}. |
| 7 | Direct (1,1,4) test correctness | PASS | `try_114_candidates` enforces D=4 change set, 2-swap on change positions, common position p in M1∩M2 with different rotated-g letters (s=1), q in M1\M2 (S[q]==g[q+delta]), r,t in M2\M1; independent `structure_from_pair` recomputes (k,s,D) and is asserted == (1,1,4). Matches imported 23struct/direct1 characterization. |
| 8 | Profile/beta computation | PASS | `profile` computes sorted mm(rot(g,rho),S) over all rho; `beta` uses exact Decimal `F=(sqrt(57)+1)/30` at precision 80; threshold 0.40. Consistent with project convention. |
| 9 | (4)-pattern generator correctness | PASS | Enumerates nonconst cycle, constant-letter assignment, 4-run v with cyclic adjacency, run-length solutions satisfying s_a sums, and starts; checks 4 changes, balance, D_w==4, primitivity. Construction implies D=4 and intended balance; final checks are safe guards. C/D/I counts (1440/34560/1728 yielded instances) match the combinatorial product; distinct counts 360/8640/432 (R1). |
| 10 | (2,2)-pattern generator correctness | PASS | Enumerates nonconst pair, constant letters, X0/Y0/rlen0, start0, X1/Y1 with rlen1 fixed by balance, start1; checks balance equation, D_w==4, balance, primitivity; dedupes by string. Balance and D=4 are start-independent; primitivity is not. |
| 11 | Balance-feasibility claims for (2,2) rows E/F/J/K | PASS | Independently confirmed (with all start offsets) 0 yielded balanced words for (L,delta,d) in (60,5,5),(60,3,3),(72,9,9),(72,3,3); G/H balance-feasible. Audit3's "balance-infeasible" label is correct (equation-level). |
| 12 | (4)-pattern feasible-d count (N) for L=60 | PASS | Verifier checks all divisors d\|60 and gets [1,5] as claimed. C/D provide constructive realizations for 1,5. |
| 13 | L=72 (4)-pattern feasible-d claim in text | PASS (machine-checked) | Independent local check over all divisors d\|72 gives [1,9]; verifier N checks both L=60 and L=72 (R2). Claim is correct and machine-checked. |
| 14 | Reported search outcomes match run | PASS | C: g=1440 (1,1,4)=5760 (2,3)=5760 best~0.1050627. D: 34560/138240/138240/~0.1050666. E/F/J/K: 0 g. G: 360 g, 0 (1,1,4). H: 80000 g, 0 (1,1,4). I: 1728/6912/6912/~0.1050627. L: 1500 prim, 0 D=4 hits. M: change set [10,25,40,55], e2=0,e3=4,e4=2, struct_114=4. |
| 15 | "All (1,1,4) hit was a (2,3) candidate" observation | PASS (empirical, in range) | Counts show n_114==n_23 in C/D/I (150912 total). The profile prefix is (2,3) for every one of those candidates. However, audit3's "forced by balanced-composition distance constraint" wording overstates: (k,s,D)=(1,1,4) gives shift-specific distances 2 and 3, while the profile entries are rotation-minima; equality of the second minimum to 3 is observed, not proved by the D-equation. Source note's conservative "observed property of this family in range, not a general claim" is the accurate wording (R5, non-blocking). |
| 16 | Non-vacuous sanity M | PASS | Explicit D=4 g found for L=60,delta=5; ordered-pair e_delta distribution e2=0,e3=4,e4=2 and struct_114=4 confirm the test is live. |
| 17 | No change to goal / no other noise rates | PASS | Scoped to exactly epsilon=1/20 M2 only. |
| 18 | Distinct-count duplicate factor (R1) | PASS | Independently rechecked: C/D/I yielded 1440/34560/1728 = 4 x distinct 360/8640/432. Relabelling in note present. |
| 19 | Research-docs integrity script | PASS | `python3 scripts/check-research-docs.py` passes. |
| 20 | R1-R3 repairs present and correct | PASS | Relabelled column + distinct counts (R1); L=72 in N (R2); necessary-vs-sufficient wording in section 2 (R3). All confirmed in current files. |
| 21 | R4 status | N/A (optional) | `--mutate` remains sentinel-only, accurately documented. Strengthening to a true logic mutation is optional; not required for correctness; not applied. |
| 22 | Audit3 verdict explicitness | PASS | Audit3 section 0 states "**PASS.**" with a full verdict paragraph; not implicit. |

## 3. Repairs

None applied in this pass. Audit2 (commit `d8dc76ac23cdbb22054243a087c1047a8ef8eed4`)
already applied R1-R3, confirmed present and correct by audit3 and re-confirmed
here. R4 remains optional and is not applied. R5 (below) is a non-blocking
wording observation; no code or note edit is applied, to keep the audited
object untouched.

## 4. Non-blocking observations

- The note correctly reports restricted (2,2) coverage (start0=0 /
  start1-limited / caps) and does not claim exhaustiveness there.
- The L=84 random row is a 0-hit sanity check (D=4 is rare at random), as
  stated.
- The sanity M line reports unordered-pair e2/e3/e4 counts alongside the
  ordered-pair struct_114 count from `try_114_candidates`; the values are
  correct but use different pair conventions (documented here only).
- The 23struct imported facts (feasible (k,s,D) table, D=4 cycle
  decomposition) are consistent with the imported source notes.
- Distinct-count duplicate factor of 4 in (4)-pattern generator does not
  affect the 0 non-`SEP*` conclusion (R1).
- `--mutate` is a sentinel-only failure path (R4); strengthening optional.
- R5: audit3 checklist item #15 says the "(2,3)" equality is "forced by
  balanced-composition distance constraint". As noted above, the D-equation
  gives shift-specific distances 2 and 3, not profile minima; the observed
  equality of all 150912 candidates' profile prefixes to (2,3) is empirical in
  the covered families. Recommend retaining the source note's conservative
  wording; no correctness impact (the search counts and 0 non-`SEP*` conclusion
  stand either way).

## Ledger

**Question:** Independent audit 3b (confirm) of
`research/506-s51-bl-balanced-23-d4-direct3-audit3-20261229` at
`802fc43a5537aed14938d508cf8df29952fa723d` (balanced (2,3) D=4 direct3
different shift/cycle-pattern search, #506 M2).

**Result:** PASS. The verifier reproduces (`OK (32 checks)`) and `--mutate`
exits 1. The direct (1,1,4) test matches the imported 23struct
characterization; reported negative search outcomes match the run; (2,2)
balance-infeasible row labels are correct at equation level (independently
rechecked with all start offsets). No closure / nonexistence / general lower
bound / other-noise-rate claim and O1/`L_cp` caveat are present. R1-R3
repairs (from audit1, applied in audit2) confirmed present and correct; no
new repair required. R4 left as documented sentinel (optional). R5 recorded
as non-blocking wording observation.

**Epistemic class:** independent audit (reproduction + source/code/math
consistency checks). Not a proof, not Lean-checked, no nonexistence/closure.

**Assumptions:** scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon=1/20`; `B=L>=60`; balanced equal-composition primitive pairs;
23struct D-window/intersection formulas; direct1 (1,1,4) characterization.

**Evidence:** target commit `802fc43a5537aed14938d508cf8df29952fa723d`;
`python3 -I docs/research/verify_506_bl_balanced_23_d4_direct3.py` -> `OK (32 checks)`;
`python3 -I docs/research/verify_506_bl_balanced_23_d4_direct3.py --mutate` -> exit 1;
`python3 scripts/check-research-docs.py` -> pass; independent balance-equation
check for E/F/G/H/J/K rows (all start offsets) confirms 0 yielded for
E/F/J/K and 5400/216000 for G/H exhaustive; independent (4)-pattern
duplicate count (C/D/I = 360/8640/432 distinct of 1440/34560/1728 yielded);
independent L=72 feasible-d check gives [1,9]; all 150912 (1,1,4)
candidates have profile prefix (2,3); audited note + verifier unchanged in
this pass.

**Failed approaches:** none (audit only; no new construction attempted).

**Recommended next packet:** [judgement] continue with the note's own
recommended next packet (direct `(0,0,5)` D=5 search and/or algebraic
realizability obstruction for (1,1,4)/(0,0,5)); R4 (mutate strengthening)
and R5 (wording) optional.

**Branch:** `research/506-s51-bl-balanced-23-d4-direct3-audit3b-20261229`
**Commit:** (this commit)

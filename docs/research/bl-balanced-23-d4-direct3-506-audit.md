# Independent audit: balanced (2,3) D=4 direct3 different shift/cycle patterns (#506 M2)

Status: **independent audit note** (session 51, 2026-12-30, audit branch
`research/506-s51-bl-balanced-23-d4-direct3-audit-20261229`, based on target
commit `9021e87aac2075ce2ac7d9c4a23e861dc20f5b90`). The audited object is the
one-commit target branch
`origin/research/506-s51-bl-balanced-23-d4-direct3-20261229` at
`9021e87aac2075ce2ac7d9c4a23e861dc20f5b90` ("Add balanced (2,3) D=4 direct3
search for #506 M2"), which adds
[bl-balanced-23-d4-direct3-506.md](bl-balanced-23-d4-direct3-506.md) and
[verify_506_bl_balanced_23_d4_direct3.py](verify_506_bl_balanced_23_d4_direct3.py).
I did not edit the audited note or verifier; this audit records checks and
recommended repairs only. Exactly `epsilon = 1/20` symmetric substitution;
no other noise rate. No Lean; no manuscript change; no milestone completion
is claimed here (nor by the audited note).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2: exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented
reads of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

Context read on `origin/optimal-noisy`:
[bl-balanced-23-d4-direct-506.md](bl-balanced-23-d4-direct-506.md) (direct1,
imported by the audited note),
[bl-balanced-23struct-506.md](bl-balanced-23struct-506.md) (imported
`(2,3)/(3,3)` feasible-structure table and D=4 cycle decomposition),
[bl-balanced-23-l60-search-506.md](bl-balanced-23-l60-search-506.md),
[bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md),
[bl-balanced-residual-506.md](bl-balanced-residual-506.md).

## 0. Verdict

**PASS with repairs (minor).** The audited note is within scope, makes no
closure/nonexistence/general-lower-bound claim, and includes the required
O1/`L_cp` caveat. The verifier runs as documented (`OK (32 checks)`) and
`--mutate` exits 1 as documented. The reported (1,1,4)/(2,3)/non-`SEP*`
search outcomes are reproduced by the run. The core structural test
(`try_114_candidates` / `structure_from_pair`) matches the imported 23struct
formula and the direct1 characterization. The balance-feasibility labels for
the (2,2) rows are correct (E/F/J/K are balance-equation infeasible at the
start-independent level; G/H are balance-feasible). I found no false
witness/non-witness claim and no scope violation. Minor repairs are
recommended (R1-R4); none changes the negative search result.

## 1. Setup / reproduction

- `git fetch origin research/506-s51-bl-balanced-23-d4-direct3-20261229`:
  fetched the target branch.
- `git show --name-only --oneline 9021e87aac2075ce2ac7d9c4a23e861dc20f5b90`:
  confirms commit `9021e87a` adds only the two audited files.
- Audit branch created on target commit:
  `git switch -c research/506-s51-bl-balanced-23-d4-direct3-audit-20261229 9021e87aac2075ce2ac7d9c4a23e861dc20f5b90`.
- `python3 -I docs/research/verify_506_bl_balanced_23_d4_direct3.py`:
  `OK (32 checks)` (exit 0). Reported summary:
  `total_g=119588 total_(1,1,4)=150912 (2,3)=150912 nonSEP*=0`.
- `python3 -I docs/research/verify_506_bl_balanced_23_d4_direct3.py --mutate`:
  `FAIL: mutated sentinel (forced failure)` (exit 1).
- `python3 scripts/check-research-docs.py`: passes.

## 2. Checklist

| # | Check | Verdict | Notes |
|---|---|---|---|
| 1 | Scope lock (epsilon=1/20 only, B=L, primitive circular singleton own-length L-spectrum fibre, unknown h>=L>=2, branching allowed, n iid uniform-start oriented common-length-L reads, estimator gets neither h nor B, target N_A <= C N*(B,L,delta) uniform in B>=L, 0<delta<=1/8, O(nL) worst-case word-RAM, n>=1 including preprocessing/output) | PASS | Stated in header and section 0/ledger; no other noise rate, no fixed-L-only/known-length/homogeneous-length weakening, no practical-engineering claim. |
| 2 | No closure / no nonexistence / no general lower bound / no milestone completion claim | PASS | Repeated "no nonexistence/closure claim", "not Lean-checked", "no ... closure claim"; ledger states "No witness in range" and "No nonexistence/closure". |
| 3 | O1/`L_cp` / residual-menu caveat present | PASS | Section 4 and ledger explicitly require O1/`L_cp` and residual-menu obligations before any residual-membership claim; also states non-`SEP*` alone is not residual membership context via imported residual note. |
| 4 | Verifier runs and is deterministic/stdlib-only | PASS | `OK (32 checks)` reproduced; stdlib only (`itertools`, `math`, `random`, `sys`, `decimal`); deterministic (fixed seeds/explicit ranges); no network/filesystem input. |
| 5 | `--mutate` fails | PASS (sentinel) | Exits 1 with `FAIL: mutated sentinel (forced failure)` as documented. R4 notes this is sentinel-only. |
| 6 | (2,3)/(3,3) structure table (A) | PASS | Local exhaustive check over k<=e1,s<=k matches 23struct/direct1 formulas: (2,3) -> {(0,0,5),(1,1,4)}; (3,3) -> {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}. |
| 7 | Direct (1,1,4) test correctness | PASS | `try_114_candidates` enforces D=4 change set, 2-swap on change positions, common position p in M1∩M2 with different rotated-g letters (s=1), q in M1\M2 (S[q]==g[q+delta]), r,t in M2\M1; independent `structure_from_pair` recomputes (k,s,D) and is asserted == (1,1,4). This matches the imported 23struct/direct1 characterization. |
| 8 | Profile/beta computation | PASS | `profile` computes sorted mm(rot(g,rho),S) over all rho; `beta` uses exact Decimal `F=(sqrt(57)+1)/30` at precision 80; threshold 0.40. Consistent with project convention. |
| 9 | (4)-pattern generator correctness | PASS | Enumerates nonconst cycle, constant-letter assignment, 4-run v with cyclic adjacency, run-length solutions satisfying s_a sums, and starts; checks 4 changes, balance, D_w==4, primitivity. Construction implies D=4 and intended balance; final checks are safe guards. C/D/I counts (1440/34560/1728 yielded instances) match the combinatorial product (see R1). |
| 10 | (2,2)-pattern generator correctness | PASS | Enumerates nonconst pair, constant letters, X0/Y0/rlen0, start0, X1/Y1 with rlen1 fixed by balance, start1; checks balance equation, D_w==4, balance, primitivity; dedupes by string. Balance and D=4 are start-independent; primitivity is not. |
| 11 | Balance-feasibility claims for (2,2) rows E/F/J/K | PASS | Independently confirmed start-independent balance infeasibility for (L,delta,d) in (60,5,5),(60,3,3),(72,9,9),(72,3,3); G/H balance-feasible. Note's "balance-infeasible" label is correct (equation-level). |
| 12 | (4)-pattern feasible-d count (N) for L=60 | PASS | Verifier checks all divisors d|60 and gets [1,5] as claimed. C/D provide constructive realizations for 1,5. |
| 13 | L=72 (4)-pattern feasible-d claim in text | PASS with repair R2 | Note states {1,9} (uniform) but N checks only L=60. Independent local check over all divisors d|72 gives [1,9]; claim is correct but not machine-checked. |
| 14 | Reported search outcomes match run | PASS | C: g=1440,(1,1,4)=5760,(2,3)=5760,best~0.1050627. D: 34560/138240/138240/~0.1050666. E/F/J/K: 0 g. G: 360 g, 0 (1,1,4). H: 80000 g, 0 (1,1,4). I: 1728/6912/6912/~0.1050627. L: 1500 prim, 0 D=4 hits. M: change set [10,25,40,55], e2=0,e3=4,e4=2, struct_114=4. |
| 15 | "All (1,1,4) hit was a (2,3) candidate" observation | PASS (safe) | Counts show n_114==n_23 in C/D/I. For balanced pairs this is also forced (D=4,k=1,s=1 => e1+e2=5 and e1!=1 by balanced-composition distance constraint), but the note conservatively labels it "observed property of this family in range, not a general claim". |
| 16 | Non-vacuous sanity M | PASS | Explicit D=4 g found for L=60,delta=5; ordered-pair e_delta distribution e2=0,e3=4,e4=2 and struct_114=4 confirm the test is live. |
| 17 | No change to goal / no other noise rates | PASS | Scoped to exactly epsilon=1/20 M2 only. |
| 18 | Research-docs integrity script | PASS | `python3 scripts/check-research-docs.py` passes. |

## 3. Recommended repairs

- **R1 (minor, reporting):** The (4)-pattern generator (`gen_d4_4pattern_balanced`)
  does not dedupe yielded strings. For C/D/I this yields 1440/34560/1728
  instances but only 360/8640/432 distinct strings (factor 4; independently
  checked). The (2,2) generator does dedupe. Consequently "g's tested" and
  (1,1,4)/(2,3) counts for C/D/I count yielded instances including duplicates.
  This does not create a false negative/positive, but the table should say
  "yielded instances (including duplicates)" or the generator should dedupe.
- **R2 (minor, doc/code gap):** Section 2 states "For L=72 the same check gives
  feasible d values {1,9} (uniform)" but verifier N checks only L=60 divisors.
  The claim is correct (independent check over d|72 gives [1,9]), but it is
  not machine-checked. Add an L=72 case to N (or mark the L=72 text as
  unverified by this verifier).
- **R3 (minor, exposition):** Section 2 gives the coarse necessary condition
  "impossible when some s_a==m and others 0 (constant cycle)" and then states
  feasible d values as {1,5}. The coarse condition rules out all other d|60;
  sufficiency for d=1,5 is established by the actual C/D constructions (and by
  the generator's explicit 4-run realizations), not by the coarse condition
  alone. Tighten wording to distinguish the necessary filter from the
  constructive witness.
- **R4 (minor, test strength):** `--mutate` is a sentinel-only failure path
  (prints a fixed failure and exits 1) rather than a logic mutation. It is
  documented accurately, but it does not test sensitivity of the checks.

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

## Ledger

**Question:** Independent audit of
`research/506-s51-bl-balanced-23-d4-direct3-20261229` at
`9021e87aac2075ce2ac7d9c4a23e861dc20f5b90` (balanced (2,3) D=4 direct3
different shift/cycle-pattern search, #506 M2).

**Result:** PASS with repairs (minor). The verifier reproduces (`OK (32 checks)`)
and `--mutate` exits 1. The direct (1,1,4) test matches the imported 23struct
characterization; reported negative search outcomes match the run; (2,2)
balance-infeasible row labels are correct at equation level. No closure /
nonexistence / general lower bound / other-noise-rate claim and O1/`L_cp`
caveat are present. R1-R4 are minor (duplicate-count reporting, L=72
feasible-d not in verifier N, exposition tightening for necessary-vs-sufficient
balance condition, sentinel-only mutate) and do not affect the negative result.

**Epistemic class:** independent audit (reproduction + source/code/math
consistency checks). Not a proof, not Lean-checked, no nonexistence/closure.

**Assumptions:** scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon=1/20`; `B=L>=60`; balanced equal-composition primitive pairs;
23struct D-window/intersection formulas; direct1 (1,1,4) characterization.

**Evidence:** target commit `9021e87aac2075ce2ac7d9c4a23e861dc20f5b90`;
`python3 -I docs/research/verify_506_bl_balanced_23_d4_direct3.py` -> `OK (32 checks)`;
`python3 -I docs/research/verify_506_bl_balanced_23_d4_direct3.py --mutate` -> exit 1;
`python3 scripts/check-research-docs.py` -> pass; independent balance-equation
check for E/F/G/H/J/K rows; independent (4)-pattern duplicate count
(C/D/I = 360/8640/432 distinct of 1440/34560/1728 yielded); independent
L=72 feasible-d check gives [1,9].

**Failed approaches:** none (audit only; no new construction attempted).

**Recommended next packet:** [judgement] apply R1/R2 in a follow-up repair
commit if desired (dedupe or relabel (4)-pattern counts; add L=72 to N); then
continue with the note's own recommended next packet (direct `(0,0,5)` D=5
search and/or algebraic realizability obstruction for (1,1,4)/(0,0,5)).

**Branch:** `research/506-s51-bl-balanced-23-d4-direct3-audit-20261229`
**Commit:** (this commit)

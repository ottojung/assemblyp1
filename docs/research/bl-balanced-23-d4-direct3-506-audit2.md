# Independent audit 2: balanced (2,3) D=4 direct3 different shift/cycle patterns (#506 M2)

Status: **independent audit note 2** (session 51, 2026-12-30, audit branch
`research/506-s51-bl-balanced-23-d4-direct3-audit2-20261229`, based on target
commit `3dd9544a2e81ad68dd0db4e3e39922c72673659d` and its audited object
`origin/research/506-s51-bl-balanced-23-d4-direct3-20261229` at
`9021e87aac2075ce2ac7d9c4a23e861dc20f5b90`). Audited object:
[bl-balanced-23-d4-direct3-506.md](bl-balanced-23-d4-direct3-506.md) and
[verify_506_bl_balanced_23_d4_direct3.py](verify_506_bl_balanced_23_d4_direct3.py),
plus the prior audit note
[bl-balanced-23-d4-direct3-506-audit.md](bl-balanced-23-d4-direct3-506-audit.md).
Exactly `epsilon = 1/20` symmetric substitution; no other noise rate. No Lean;
no manuscript change; no milestone completion claimed. This audit applies the
minor repairs R1-R3 recommended by the prior audit (R4 left as documented,
sentinel-only); see section 3.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2: exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented
reads of common length `L`; estimator gets neither `h` nor `B`; target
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

**PASS.** The audited note is within scope, makes no closure/nonexistence/
general-lower-bound/milestone-completion claim, and includes the required
O1/`L_cp` and residual-menu caveat. The verifier runs as documented
(`OK (32 checks)`) and `--mutate` exits 1 as documented.
`python3 scripts/check-research-docs.py` passes. The reported search outcomes
are reproduced by the run. The core structural test (`try_114_candidates` /
`structure_from_pair`) matches the imported 23struct formula and the direct1
characterization. The balance-feasibility labels for the (2,2) rows are
correct at the equation level. I found no false witness/non-witness claim and
no scope violation.

Repairs applied in this pass (R1-R3; R4 left as documented):
- R1 (reporting): relabelled the (4)-pattern "g's tested" column to
  "yielded instances (incl. duplicates)" and added distinct counts
  (360/8640/432 of 1440/34560/1728) in the audited note. No verifier
  number changed; duplicate counting does not affect the 0 non-`SEP*`
  conclusion.
- R2 (doc/code gap): added an `L=72` feasible-d check to verifier section N
  (now checks both `L=60` -> `{1,5}` and `L=72` -> `{1,9}`); updated the
  audited note section 2 and section 5 accordingly. Check count remains 32.
- R3 (exposition): tightened audited note section 2 to distinguish the
  necessary balance-equation filter from the constructive witness
  (C/D/I realizations).
- R4 (test strength): left as documented. `--mutate` is a sentinel-only
  failure path; it is accurately described in the note. Strengthening it to a
  true logic mutation is optional and not required for correctness; not
  applied here.

## 1. Setup / reproduction

- `git fetch origin research/506-s51-bl-balanced-23-d4-direct3-audit-20261229`:
  fetched the target branch.
- Target commit verified: `3dd9544a2e81ad68dd0db4e3e39922c72673659d`
  ("Audit balanced (2,3) D=4 direct3 search PASS with minor repairs for
  #506 M2").
- Audit2 branch:
  `git switch -c research/506-s51-bl-balanced-23-d4-direct3-audit2-20261229
  FETCH_HEAD`.
- `python3 -I docs/research/verify_506_bl_balanced_23_d4_direct3.py`:
  `OK (32 checks)` (exit 0). Summary:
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
| 7 | Direct (1,1,4) test correctness | PASS | `try_114_candidates` enforces D=4 change set, 2-swap on change positions, common position p in M1∩M2 with different rotated-g letters (s=1), q in M1\M2 (S[q]==g[q+delta]), r,t in M2\M1; independent `structure_from_pair` recomputes (k,s,D) and is asserted == (1,1,4). Matches imported 23struct/direct1 characterization. |
| 8 | Profile/beta computation | PASS | `profile` computes sorted mm(rot(g,rho),S) over all rho; `beta` uses exact Decimal `F=(sqrt(57)+1)/30` at precision 80; threshold 0.40. Consistent with project convention. |
| 9 | (4)-pattern generator correctness | PASS | Enumerates nonconst cycle, constant-letter assignment, 4-run v with cyclic adjacency, run-length solutions satisfying s_a sums, and starts; checks 4 changes, balance, D_w==4, primitivity. Construction implies D=4 and intended balance; final checks are safe guards. C/D/I counts (1440/34560/1728 yielded instances) match the combinatorial product; distinct counts 360/8640/432 (R1). |
| 10 | (2,2)-pattern generator correctness | PASS | Enumerates nonconst pair, constant letters, X0/Y0/rlen0, start0, X1/Y1 with rlen1 fixed by balance, start1; checks balance equation, D_w==4, balance, primitivity; dedupes by string. Balance and D=4 are start-independent; primitivity is not. |
| 11 | Balance-feasibility claims for (2,2) rows E/F/J/K | PASS | Independently confirmed start-independent balance infeasibility for (L,delta,d) in (60,5,5),(60,3,3),(72,9,9),(72,3,3); G/H balance-feasible. Note's "balance-infeasible" label is correct (equation-level). |
| 12 | (4)-pattern feasible-d count (N) for L=60 | PASS | Verifier checks all divisors d\|60 and gets [1,5] as claimed. C/D provide constructive realizations for 1,5. |
| 13 | L=72 (4)-pattern feasible-d claim in text | PASS (now machine-checked) | Independent local check over all divisors d\|72 gives [1,9]; verifier N now checks both L=60 and L=72 (R2). Claim is correct and now machine-checked. |
| 14 | Reported search outcomes match run | PASS | C: g=1440 (yielded), (1,1,4)=5760, (2,3)=5760, best~0.1050627. D: 34560/138240/138240/~0.1050666. E/F/J/K: 0 g. G: 360 g, 0 (1,1,4). H: 80000 g, 0 (1,1,4). I: 1728/6912/6912/~0.1050627. L: 1500 prim, 0 D=4 hits. M: change set [10,25,40,55], e2=0,e3=4,e4=2, struct_114=4. |
| 15 | "All (1,1,4) hit was a (2,3) candidate" observation | PASS (safe) | Counts show n_114==n_23 in C/D/I. For balanced pairs this is also forced (D=4,k=1,s=1 => e1+e2=5 and e1!=1 by balanced-composition distance constraint), but the note conservatively labels it "observed property of this family in range, not a general claim". |
| 16 | Non-vacuous sanity M | PASS | Explicit D=4 g found for L=60,delta=5; ordered-pair e_delta distribution e2=0,e3=4,e4=2 and struct_114=4 confirm the test is live. |
| 17 | No change to goal / no other noise rates | PASS | Scoped to exactly epsilon=1/20 M2 only. |
| 18 | Research-docs integrity script | PASS | `python3 scripts/check-research-docs.py` passes. |
| 19 | Repairs applied (R1-R3) verified | PASS | Verifier still `OK (32 checks)` after R2; check-research-docs passes; distinct-count and L=72 feasible-d independently rechecked. |

## 3. Repairs applied in this pass

- **R1 (reporting) applied.** Relabelled the (4)-pattern "g's tested" column to
  "yielded instances (incl. duplicates)" and added a note giving distinct counts
  (360/8640/432 of 1440/34560/1728). No change to coverage conclusion.
- **R2 (doc/code gap) applied.** Verifier section N now checks both `L=60`
  (expected `{1,5}`) and `L=72` (expected `{1,9}`); audited note section 2
  and section 5 updated to state the L=72 check is machine-checked. Check
  count remains 32.
- **R3 (exposition) applied.** Audited note section 2 now distinguishes the
  necessary balance-equation filter from the constructive witness.
- **R4 (test strength) not applied.** `--mutate` remains a sentinel-only
  failure path, accurately documented in the note. Strengthening it to a true
  logic mutation is optional; not required for correctness. Left as is.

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

## Ledger

**Question:** Independent audit 2 (with minor repairs) of
`research/506-s51-bl-balanced-23-d4-direct3-audit-20261229` at
`3dd9544a2e81ad68dd0db4e3e39922c72673659d` (balanced (2,3) D=4 direct3
different shift/cycle-pattern search, #506 M2).

**Result:** PASS. The verifier reproduces (`OK (32 checks)`) and `--mutate`
exits 1. The direct (1,1,4) test matches the imported 23struct
characterization; reported negative search outcomes match the run; (2,2)
balance-infeasible row labels are correct at equation level. No closure /
nonexistence / general lower bound / other-noise-rate claim and O1/`L_cp`
caveat are present. Repairs R1-R3 applied (relabel, L=72 verifier check,
exposition); R4 left as documented sentinel. The negative search result is
unchanged.

**Epistemic class:** independent audit (reproduction + source/code/math
consistency checks) plus minor in-place repairs (reporting, verifier check
coverage, exposition). Not a proof, not Lean-checked, no nonexistence/closure.

**Assumptions:** scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon=1/20`; `B=L>=60`; balanced equal-composition primitive pairs;
23struct D-window/intersection formulas; direct1 (1,1,4) characterization.

**Evidence:** target commit `3dd9544a2e81ad68dd0db4e3e39922c72673659d`;
`python3 -I docs/research/verify_506_bl_balanced_23_d4_direct3.py` -> `OK (32 checks)`;
`python3 -I docs/research/verify_506_bl_balanced_23_d4_direct3.py --mutate` -> exit 1;
`python3 scripts/check-research-docs.py` -> pass; independent balance-equation
check for E/F/G/H/J/K rows; independent (4)-pattern duplicate count
(C/D/I = 360/8640/432 distinct of 1440/34560/1728 yielded); independent
L=72 feasible-d check gives [1,9]; audited note + verifier edited (R1-R3).

**Failed approaches:** none (audit only; no new construction attempted).

**Recommended next packet:** [judgement] apply the note's own recommended next
packet (direct `(0,0,5)` D=5 search and/or algebraic realizability
obstruction for (1,1,4)/(0,0,5)); continue with further direct (2,3)
searches at larger L / more (2,2) start offsets. R4 (mutate strengthening)
optional.

**Branch:** `research/506-s51-bl-balanced-23-d4-direct3-audit2-20261229`
**Commit:** (this commit)
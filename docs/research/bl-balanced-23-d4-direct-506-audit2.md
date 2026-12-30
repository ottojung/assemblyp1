# Audit 2: `bl-balanced-23-d4-direct-506.md` / `verify_506_bl_balanced_23_d4_direct.py`

Audit target commit: `28e036d1fe09301b3e967e58814e586771e381d3`
(`research/506-s51-bl-balanced-23-d4-direct-20261229`).
Audit branch: `research/506-s51-bl-balanced-23-d4-direct-audit2-20261229`
(based on the target commit). Auditor: Iceman (OpenCode), 2026-12-30.

Scope lock (read before audit): `docs/research/joint-input-linear-goal-506.md`
(issue #506, milestone 2 only, exactly `epsilon=1/20`, primitive circular
singleton own-length `L`-spectrum fibre, unknown length `h>=L>=2`, branching
allowed, `n` iid uniform-start oriented reads of common length `L`, estimator
gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L`,
`0<delta<=1/8`, worst-case word-RAM `O(nL)`). No other noise rates, no closure
claim, no general lower bound.

## Files audited

- `docs/research/bl-balanced-23-d4-direct-506.md`
- `docs/research/verify_506_bl_balanced_23_d4_direct.py`

## Commands run

- `git fetch origin research/506-s51-bl-balanced-23-d4-direct-20261229` (fetched
  `28e036d1...`, matches requested commit).
- `python3 -I docs/research/verify_506_bl_balanced_23_d4_direct.py`
  -> `OK (25 checks)`, exit 0. Reported:
  `C: total_g=60526 bal_prim_dedup=30277 (1,1,4)-cands=0 (2,3)=0 nonSEP*=0`;
  `D: sampled_g=0 (2,3)=0 nonSEP*=0`; `E: rand_prim=3000 D=4_hits=0`;
  `F: rand_prim=2000 D=4_hits=0`; sanity `e2=4 e3=0 e4=0 struct_114=0`.
- `python3 -I docs/research/verify_506_bl_balanced_23_d4_direct.py --mutate`
  -> `FAIL: mutated sentinel (forced failure)`, exit 1.
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## Checklist

| Item | Result | Notes |
|---|---|---|
| Target commit verified | PASS | Fetched branch tip is `28e036d1fe09301b3e967e58814e586771e381d3`. |
| Scope lock epsilon=1/20 | PASS | Stated in status, conventions, section 4, ledger, and verifier docstring/header context. |
| No closure claim | PASS | Status/sections 4/ledger explicitly say "no nonexistence/closure claim", "no BAL-BL-SEP / O1 / residual-menu / milestone-2 closure claim". |
| O1/L_cp caveat | PASS | Section 0 imports O1 as contest-residual obstruction requiring `L > L_cp(C,k)`; section 4 says a found witness would still require O1/`L_cp` and residual-menu obligations before residual membership. |
| Construction/characterization soundness | PASS | The (1,1,4) structural characterization is used correctly for the searched case: D=4 and (2,3) force (1,1,4) by the imported 23struct table; S is a balanced 2-swap (e0=2) so M1={p,q} with g[p]!=g[q]; the code tests both orientations and confirms `kst==(1,1,4)` via `structure_from_pair`. Independent check confirms the e_delta formula and that swap positions are forced into the D=4 change set C (a common position has s-contribution only if in C; the non-common M1 position must be in C else g[p]==g[q] contradiction). |
| Verifier matches note claims | PASS | A checks (2,3)/(3,3) feasible tables matching 23struct; C does canonical start0 / all start1 over (2,2) delta=4 D=4 realizations plus 2000 deterministic non-canonical samples, dedup by exact string identity; D exhausts the (4)-cycle 4-cut/run-value construction (max_samples cap 5000 not reached, yielded 0); E/F random balanced D=4 any-delta at L=60/L=72 with 3000/2000 primitive draws; G sanity confirms non-vacuous e_delta distribution. Reported numbers match. |
| No false-negative from missing S-primitivity filter | PASS (note) | Candidates are not filtered for S being primitive/non-rotation beyond e1=2 (which already excludes rotation). This can only add candidates, so the reported 0-candidate result is safe; a positive witness would need an explicit primitivity check. |
| D=4 (4)-pattern obstruction | PASS | The balance-count argument (three constant cycles of length 15 force fourth constant) is stated; exhaustive (4)-cycle cut enumeration yielded 0 balanced realizations. Consistent with 23l60. |
| No overclaim | PASS | No Lean claim, no general lower bound, no other noise rates, no nonexistence claim, no D=5 direct search claim, no exhaustive all-start coverage claim. |
| Mutate guard | PASS (weak) | `--mutate` exits 1 via sentinel; this is a guard, not a logic-mutation test. Acceptable as "supported" but not strong. |
| Research-doc integrity | PASS | `python3 scripts/check-research-docs.py` passes. |

## Repairs

No code/note repairs applied in this audit (audit note only). Recommended
non-blocking repairs:

- **R1 (wording).** Section 2 / D text says "exhaustive enumerator returns 0";
  the generator is exhaustive over the 4-cut contiguous-run (4)-cycle
  parameterization but the code has a `max_samples=5000` cap. Since 0 were
  yielded, it was effectively exhaustive here; wording could say "exhaustive
  over the 4-cut (4)-cycle parameterization (cap 5000, none yielded)".
- **R2 (wording).** "30277 balanced-primitive dedup g's" is dedup by exact
  string identity in `seen_g`, not by rotation orbit; clarify "string-dedup".
- **R3 (exposition).** Section 1 could add one sentence justifying that both
  swap positions lie in `C` (forced for a (1,1,4) 2-swap: the common s=1
  position is in C by definition of s; the non-common M1 position is in C
  because otherwise g[p]==g[q] contradicts e0=2). The verifier already assumes
  this by searching only pairs inside C; the assumption is sound.
- **R4 (strength, optional).** If a future run finds a candidate, add explicit
  checks that S is primitive and not a rotation of g before calling it a
  witness. Not needed for the current 0-result.

## Verdict

**PASS with repairs (non-blocking, wording/exposition only).**

The reported computations reproduce, the mutation guard fails as expected, the
scope lock / no-closure / O1-L_cp caveats are present, and the (1,1,4) D=4
search logic matches the stated claim. No semantic error found that would
invalidate the "no witness in range" result.

## Ledger

- Question: Independent audit of commit `28e036d1fe09301b3e967e58814e586771e381d3` (balanced (2,3) direct D=4 (1,1,4) search note/verifier).
- Result: PASS with non-blocking wording/exposition repairs R1-R4. No semantic error found; no witness-in-range claim invalidated.
- Epistemic class: audit (reproduced finite computation + source/logic inspection). Not a proof of nonexistence; not Lean-checked.
- Assumptions: scope lock in `docs/research/joint-input-linear-goal-506.md`; imported 23struct/(4)-cycle facts as cited; epsilon=1/20.
- Evidence: `python3 -I docs/research/verify_506_bl_balanced_23_d4_direct.py` -> `OK (25 checks)`; `--mutate` exit 1; `python3 scripts/check-research-docs.py` pass; manual algebraic/quick-script sanity checks for C-forcing and e_delta formula.
- Failed approaches: none (audit only; no new search/proof attempted).
- Recommended next packet: apply R1-R3 as wording-only follow-up if the note is revised; otherwise proceed per 23struct/23l60 recommendation (direct D=5 (0,0,5) search where balance-admissible, other-delta D=4 constructions, or algebraic realizability obstruction).
- Branch: `research/506-s51-bl-balanced-23-d4-direct-audit2-20261229`
- Commit: (this audit commit)

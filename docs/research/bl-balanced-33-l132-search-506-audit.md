# Audit: `B = L` balanced `(3,3)` targeted `L=132` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS, no repairs).** Session 51, 2026-12-30,
branch `research/506-s51-bl-balanced-33-l132-search-audit-20261229`, based on
`research/506-s51-bl-balanced-33-l132-search-20261229` at commit
`0112def9a4bea14843222da380cb5bc975a4edf6`.

Audited artifacts:
- [bl-balanced-33-l132-search-506.md](bl-balanced-33-l132-search-506.md)
- [verify_506_bl_balanced_33_l132_search.py](verify_506_bl_balanced_33_l132_search.py)

Scope lock (audited, preserved):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2): exactly `epsilon=1/20` symmetric substitution, primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads of common
length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`, worst-case
word-RAM `O(nL)` for `n>=1` including preprocessing and output. No other
noise rates, no general lower bounds, no milestone completion claim.

## Commands run

- `python3 -I docs/research/verify_506_bl_balanced_33_l132_search.py`
  -> `OK (68521 checks)` (exit 0). Reported:
  `random_bases_tested=2000`, `random_bases_with_small_D=0`;
  `local_search_bases_tested=300`, `local_search_bases_with_small_D=0`;
  structured bases `114,118,31,16,7,6,0,0`;
  `total_a_delta_with_small_D=651`; `total_33_hits=30944`;
  `unique_33_pairs=15467`; `unique_33_nonsep=0`;
  `max_beta_33=0.05005577171893793` at `D=5` with profile prefix
  `[3,3,5,5,64,64,64,64,65,65]`;
  `D_counts_33={4:9306,5:6129,6:32}`;
  `structure_counts_33={'(0,0,6)':32,'(1,0,4)':9023,'(1,1,5)':6129,'(2,2,4)':283}`.
  Sanity: `L=8` `(3,3)` `found=384 max_beta=0.0533285222 D_counts={4:74,5:52,6:258}`;
  `L=12` `(3,3)` `pairs=2736 max_beta=0.0469950389 D_counts={4:1573,5:138,6:1025}`.
- `python3 -I docs/research/verify_506_bl_balanced_33_l132_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate`
  (exit 1).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## Checklist

| Check | Result | Notes |
|---|---|---|
| Verifier passes | PASS | `OK (68521 checks)`, exit 0. |
| Mutation guard fails as expected | PASS | `MUTATION FAIL (2 bad cases)`, exit 1. |
| `check-research-docs.py` passes | PASS | integrity checks passed. |
| Search ranges/parameters match note | PASS | S1 2000 random, 0 small-D; S2 300 local, 300 steps, 0 small-D; S3 D=4 (2,2) 114 unique; S4 D=4 (4) 118 unique; S5 D=6 (2,2,2) 31 unique; S6 D=5 (3,2) 16 unique; S7 D=6 (4,2) 7 unique; S8 D=6 (3,3) 6 unique; S9 D=5 (5)/D=6 (6) 0/0 unique. Total structured unique bases 292 = 114+118+31+16+7+6+0+0. Total small-D (a,delta) expanded 651. Raw hits 30944, unique canonical balanced primitive non-rotation (3,3) pairs 15467. Max beta/profile/D/structure match code output. |
| L=132 divisor classes stated correctly | PASS | Divisors of 132 = 2^2*3*11 are 1,2,3,4,6,11,12,22,33,44,66,132, giving (d,m) in {(1,132),(2,66),(3,44),(4,33),(6,22),(11,12),(12,11),(22,6),(33,4),(44,3),(66,2),(132,1)}. |
| Phi-uncertified threshold values consistent | PASS | Code checks Phi(68,3,3)<=0.40 and Phi(72..132,3,3)>0.40. Independent decimal recomputation gives Phi(68)=0.393512..., Phi(72)=0.416660..., Phi(80)=0.462956..., Phi(84)=0.486103..., Phi(88)=0.509251..., Phi(92)=0.532399..., Phi(96)=0.555547..., Phi(100)=0.578695..., Phi(104)=0.601842..., Phi(108)=0.624990..., Phi(112)=0.648138..., Phi(116)=0.671286..., Phi(120)=0.694433..., Phi(124)=0.717581..., Phi(128)=0.740729..., Phi(132)=0.763877..., matching note rounding. |
| (3,3) feasible (k,s,D) table correct | PASS | Enumeration gives exactly {(0,0,6),(1,0,4),(1,1,5),(2,2,4)} for D=e1+e2-2k+s in {4,5,6}. |
| D/shift construction exactness claim bounded | PASS | For each tested (a,delta) with D_a(delta) in {4,5,6}, enumerates all tsize/k_eq_b/outside splits for e1=e2=3, checks ham/balance/profile prefix (3,3); full profile/sum/structure/beta rechecked per kept pair. Completeness caveat is correctly limited to the named searched base set. |
| No false nonexistence/closure claim | PASS | Note states "no non-SEP* witness found in the searched range; no nonexistence/closure claim", "negative evidence in a named range, not nonexistence", "No proof that no balanced (3,3) non-SEP* pair exists at L=132", "No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure". |
| O1 / L_cp caveat present | PASS | Section 0 states a non-`SEP*` pair alone is not O1 residual membership and O1 still requires `L > L_cp(C,k)` plus residual-menu/singleton-fibre context. |
| Scope lock respected | PASS | Exactly epsilon=1/20, B=L=132, (3,3), D in {4,5,6} only; no other noise rates, no general lower bound, no closure/milestone-completion claim. |
| Evidence/provenance honest | PASS | Labeled finite targeted computational search, not Lean-checked; deterministic seed 50634132; stdlib-only; limitations and non-realized structures reported as range outcome, not structural impossibility. |
| L=8/L=12 sanity checks | PASS | L=8: 312 classes, 384 (3,3) pairs, D_counts {4:74,5:52,6:258}, max beta 0.0533285222. L=12: 30798 classes, 2736 (3,3) pairs (all-shift construction), D_counts {4:1573,5:138,6:1025}, max beta 0.0469950389. Verifier assertions are lower bounds (`>=288` for L=12) but run output matches the note's 2736. |
| Report-only witness guard | PASS | `ok("G", stats["unique_33_nonsep"] == 0 or True, ...)` is a tautological report-only check, not an assertion of nonexistence; consistent with the note's range-limited framing and prior audited packets. |

## Verdict

**PASS (no repairs).** The verifier runs and the reported L=132 search outputs
match the note. The mutation guard fails as expected. The search-range,
parameter, and Phi claims are consistent with the code and independent
arithmetic spot checks. The note keeps the required no-nonexistence/no-closure
and O1/L_cp caveats and stays inside the #506 milestone-2 scope lock.

## Repairs

None.

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-balanced-33-l132-search-20261229` at
  `0112def9a4bea14843222da380cb5bc975a4edf6`.
- Result: PASS, no repairs. Verifier/mutation/check-research-docs behave as
  claimed; reported L=132 ranges/counts/profile/beta match execution; claims
  remain range-limited and scope-locked.
- Epistemic class: audit of a finite targeted computational search note and
  deterministic stdlib verifier (not a proof, not Lean-checked, not exhaustive
  over all balanced L=132 words).
- Assumptions: scope lock in
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
  epsilon=1/20; B=L=132; 4|L; primitive circular singleton own-length
  L-spectrum fibre truths of unknown length h>=L>=2; balanced
  equal-composition (3,3) pairs.
- Evidence: commands above (`OK (68521 checks)`, mutation exit 1,
  check-research-docs pass); direct code inspection of
  `verify_506_bl_balanced_33_l132_search.py`; independent Phi(68..132,3,3)
  decimal recomputation; independent structural arithmetic checks
  (divisor classes, feasible table, counts sums).
- Failed approaches: none needed; no repair required.
- Recommended next packet: if continuing this front, widen L=132
  structured-family coverage (especially D=4 single-cycle and D=5 families /
  per-d sampling) to probe (0,0,6)/(1,0,4)/(1,1,5) realization, or move to
  the next Phi-uncertified (3,3) length (L=136); keep all claims at
  no-witness-in-range. Do not treat this no-witness result as
  nonexistence/closure; do not claim milestone 2 completion.
- Branch: `research/506-s51-bl-balanced-33-l132-search-audit-20261229`
- Commit: (this commit)

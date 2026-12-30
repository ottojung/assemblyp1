# Audit: `B = L` balanced `(3,3)` targeted `L=124` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS, no repairs).** Session 51, 2026-12-30,
branch `research/506-s51-bl-balanced-33-l124-search-audit-20261229`, based on
`research/506-s51-bl-balanced-33-l124-search-20261229` at commit
`c42d693c0eae6339053a4533a0b3894f6f3b3159`.

Audited artifacts:
- [bl-balanced-33-l124-search-506.md](bl-balanced-33-l124-search-506.md)
- [verify_506_bl_balanced_33_l124_search.py](verify_506_bl_balanced_33_l124_search.py)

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

- `python3 -I docs/research/verify_506_bl_balanced_33_l124_search.py`
  -> `OK (7371 checks)` (exit 0). Reported: L=8 exhaustive (3,3)
  `found=384 max_beta=0.0533285222 D_counts={4:74,5:52,6:258}`; L=12
  full all-shift D/shift construction `pairs=2736 max_beta=0.0469950389
  D_counts={4:1573,5:138,6:1025}`; L=124 random 2000/0-small-D, local
  300/0-small-D, structured D=4 (2,2)=50, D=4 (4)=0, D=6 (2,2,2)=22,
  D=5 (3,2)=0, D=6 (4,2)=0, D=6 (3,3)=0, D=5 (5)=0, D=6 (6)=0; total
  small-D (a,delta) expanded 111, raw (3,3) hits 360, unique canonical
  balanced primitive non-rotation (3,3) pairs 180, unique non-SEP* 0,
  max beta `0.04629556045305518` at D=4 profile prefix
  `[3,3,71,71,71,71,76,76,78,78]`, D_counts `{4:180}`,
  structure_counts `{(2,2,4):180}`.
- `python3 -I docs/research/verify_506_bl_balanced_33_l124_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate`
  (exit 1).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## Checklist

| Check | Result | Notes |
|---|---|---|
| Verifier passes | PASS | `OK (7371 checks)`, exit 0. |
| Mutation guard fails as expected | PASS | `MUTATION FAIL (2 bad cases)`, exit 1. |
| `check-research-docs.py` passes | PASS | integrity checks passed. |
| Search ranges/parameters match note | PASS | S1 2000 random, 0 small-D; S2 300 local, 300 steps, 0 small-D; S3 D=4 (2,2) per_d=400 -> 50 unique; S4 D=4 (4) per_d=400 -> 0; S5 D=6 (2,2,2) per_d=200 -> 22; S6 D=5 (3,2) per_d=200 -> 0; S7 D=6 (4,2) per_d=200 -> 0; S8 D=6 (3,3) per_d=200 -> 0; S9 D=5 (5)/D=6 (6) per_d=200 -> 0/0. Total structured unique bases 72 = 50+0+22+0+0+0+0+0. Total small-D (a,delta) expanded 111. Raw hits 360, unique pairs 180, structures (2,2,4)=180, max beta/profile/D/structure match code output. |
| L=124 divisor classes stated correctly | PASS | Divisors of 124 = 4*31 are 1,2,4,31,62,124, giving (d,m) in {(1,124),(2,62),(4,31),(31,4),(62,2),(124,1)}. |
| Phi-uncertified threshold values consistent | PASS | Code checks Phi(68,3,3)<=0.40 and Phi(72..124,3,3)>0.40. Independent decimal recomputation gives Phi(68)=0.393512..., Phi(72)=0.416660..., Phi(80)=0.462956..., Phi(84)=0.486103..., Phi(88)=0.509251..., Phi(92)=0.532399..., Phi(96)=0.555547..., Phi(100)=0.578695..., Phi(104)=0.601842..., Phi(108)=0.624990..., Phi(112)=0.648138..., Phi(116)=0.671286..., Phi(120)=0.694433..., Phi(124)=0.717581..., matching note rounding. |
| (3,3) feasible (k,s,D) table correct | PASS | Enumeration gives exactly {(0,0,6),(1,0,4),(1,1,5),(2,2,4)} for D=e1+e2-2k+s in {4,5,6}. |
| D/shift construction exactness claim bounded | PASS | For each tested (a,delta) with D_a(delta) in {4,5,6}, enumerates all tsize/k_eq_b/outside splits for e1=e2=3, checks ham/balance/profile prefix (3,3); full profile/sum/structure/beta rechecked per kept pair. Completeness caveat is correctly limited to the named searched base set. |
| No false nonexistence/closure claim | PASS | Note states "no non-SEP* witness found in the searched range; no nonexistence/closure claim", "negative evidence in a named range, not nonexistence", "No proof that no balanced (3,3) non-SEP* pair exists at L=124", "No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure". |
| O1 / L_cp caveat present | PASS | Section 0 states a non-`SEP*` pair alone is not O1 residual membership and O1 still requires `L > L_cp(C,k)` plus residual-menu/singleton-fibre context. |
| Scope lock respected | PASS | Exactly epsilon=1/20, B=L=124, (3,3), D in {4,5,6} only; no other noise rates, no general lower bound, no closure/milestone-completion claim. |
| Evidence/provenance honest | PASS | Labeled finite targeted computational search, not Lean-checked; deterministic seed 50634124; stdlib-only; limitations and non-realized (0,0,6)/(1,0,4)/(1,1,5) reported as range outcome, not structural impossibility. |
| L=8/L=12 sanity checks | PASS | L=8: 312 classes, 384 (3,3) pairs, D_counts {4:74,5:52,6:258}, max beta 0.0533285222. L=12: 30798 classes, 2736 (3,3) pairs (all-shift construction), D_counts {4:1573,5:138,6:1025}, max beta 0.0469950389. Verifier assertions are lower bounds (>=288 for L=12) but run output matches the note's 2736. |
| Report-only witness guard | PASS | `ok("G", stats["unique_33_nonsep"] == 0 or True, ...)` is a tautological report-only check, not an assertion of nonexistence; consistent with the note's range-limited framing and prior audited packets. |

## Verdict

**PASS (no repairs).** The verifier runs and the reported L=124 search outputs
match the note. The mutation guard fails as expected. The search-range,
parameter, and Phi claims are consistent with the code and independent
arithmetic spot checks. The note keeps the required no-nonexistence/no-closure
and O1/L_cp caveats and stays inside the #506 milestone-2 scope lock.

## Repairs

None.

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-balanced-33-l124-search-20261229` at
  `c42d693c0eae6339053a4533a0b3894f6f3b3159`.
- Result: PASS, no repairs. Verifier/mutation/check-research-docs behave as
  claimed; reported L=124 ranges/counts/profile/beta match execution; claims
  remain range-limited and scope-locked.
- Epistemic class: audit of a finite targeted computational search note and
  deterministic stdlib verifier (not a proof, not Lean-checked, not exhaustive
  over all balanced L=124 words).
- Assumptions: scope lock in
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
  epsilon=1/20; B=L=124; 4|L; primitive circular singleton own-length
  L-spectrum fibre truths of unknown length h>=L>=2; balanced
  equal-composition (3,3) pairs.
- Evidence: commands above (`OK (7371 checks)`, mutation exit 1,
  check-research-docs pass); direct code inspection of
  `verify_506_bl_balanced_33_l124_search.py`; independent Phi(68..124,3,3)
  decimal recomputation; independent partial-beta recomputation.
- Failed approaches: none needed; no repair required.
- Recommended next packet: [judgement] if continuing this front, widen L=124
  structured-family coverage (especially D=4 single-cycle and D=5 families /
  per-d sampling) to probe (0,0,6)/(1,0,4)/(1,1,5) realization, or move to
  the next Phi-uncertified (3,3) length (L=128); keep all claims at
  no-witness-in-range.
- Branch: `research/506-s51-bl-balanced-33-l124-search-audit-20261229`
- Commit: (this commit)

# Audit: `B = L` balanced `(3,3)` targeted `L=120` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS, no repairs).** Session 51, 2026-12-30,
branch `research/506-s51-bl-balanced-33-l120-search-audit-20261229`, based on
`research/506-s51-bl-balanced-33-l120-search-20261229` at commit
`cf158c2d8724ccd03a81db77487944fac5b73abb`.

Audited artifacts:
- [bl-balanced-33-l120-search-506.md](bl-balanced-33-l120-search-506.md)
- [verify_506_bl_balanced_33_l120_search.py](verify_506_bl_balanced_33_l120_search.py)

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

- `python3 -I docs/research/verify_506_bl_balanced_33_l120_search.py`
  -> `OK (7070 checks)` (exit 0). Reported: L=8 exhaustive (3,3)
  `found=384 max_beta=0.0533285222 D_counts={4:74,5:52,6:258}`; L=12
  full all-shift D/shift construction `pairs=2736 max_beta=0.0469950389
  D_counts={4:1573,5:138,6:1025}`; L=120 random 2000/0-small-D, local
  300/0-small-D, structured D=4 (2,2)=167, D=4 (4)=0, D=6 (2,2,2)=33,
  D=5 (3,2)=0, D=6 (4,2)=3, D=6 (3,3)=16, D=5 (5)=0, D=6 (6)=0; total
  small-D (a,delta) expanded 408, raw (3,3) hits 264, unique canonical
  balanced primitive non-rotation (3,3) pairs 105, unique non-SEP* 0,
  max beta `0.04660299995986234` at D=6 profile prefix
  `[3,3,7,7,11,11,15,15,19,19]`, D_counts `{4:35,6:70}`,
  structure_counts `{(0,0,6):70,(2,2,4):35}`.
- `python3 -I docs/research/verify_506_bl_balanced_33_l120_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate`
  (exit 1).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## Checklist

| Check | Result | Notes |
|---|---|---|
| Verifier passes | PASS | `OK (7070 checks)`, exit 0. |
| Mutation guard fails as expected | PASS | `MUTATION FAIL (2 bad cases)`, exit 1. |
| `check-research-docs.py` passes | PASS | integrity checks passed. |
| Search ranges/parameters match note | PASS | S1 2000 random; S2 300 local, 300 steps; S3 D=4 (2,2) per_d=400 -> 167 unique; S4 D=4 (4) per_d=400 -> 0; S5 D=6 (2,2,2) per_d=200 -> 33; S6 D=5 (3,2) per_d=200 -> 0; S7 D=6 (4,2) per_d=200 -> 3; S8 D=6 (3,3) per_d=200 -> 16; S9 D=5 (5)/D=6 (6) per_d=200 -> 0/0. Total structured unique bases 219 = 167+0+33+0+3+16+0+0. Total small-D (a,delta) expanded 408. Raw hits 264, unique pairs 105, structures (0,0,6)=70/(2,2,4)=35, max beta/profile/D/structure match code output. |
| L=120 divisor classes stated correctly | PASS | Divisors 1,2,3,4,5,6,8,10,12,15,20,24,30,40,60,120 give the listed (d,m) pairs. |
| Phi-uncertified threshold values consistent | PASS | Code checks Phi(68,3,3)<=0.40 and Phi(72..120,3,3)>0.40. Independent decimal recomputation gives Phi(68)=0.393512..., Phi(72)=0.416660..., Phi(80)=0.462956..., Phi(84)=0.486103..., Phi(88)=0.509251..., Phi(92)=0.532399..., Phi(96)=0.555547..., Phi(100)=0.578695..., Phi(104)=0.601842..., Phi(108)=0.624990..., Phi(112)=0.648138..., Phi(116)=0.671286..., Phi(120)=0.694433..., matching note rounding. |
| (3,3) feasible (k,s,D) table correct | PASS | Enumeration gives exactly {(0,0,6),(1,0,4),(1,1,5),(2,2,4)} for D=e1+e2-2k+s in {4,5,6}. |
| D/shift construction exactness claim bounded | PASS | For each tested (a,delta) with D_a(delta) in {4,5,6}, enumerates all tsize/k_eq_b/outside splits for e1=e2=3, checks ham/balance/profile prefix (3,3); full profile/sum/structure/beta rechecked per kept pair. Completeness caveat is correctly limited to the named searched base set. |
| No false nonexistence/closure claim | PASS | Note states "no non-SEP* witness found in the searched range; no nonexistence/closure claim", "negative evidence in a named range, not nonexistence", "No proof that no balanced (3,3) non-SEP* pair exists at L=120", "No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure". |
| O1 / L_cp caveat present | PASS | Section 0 states a non-`SEP*` pair alone is not O1 residual membership and O1 still requires `L > L_cp(C,k)` plus residual-menu/singleton-fibre context. |
| Scope lock respected | PASS | Exactly epsilon=1/20, B=L=120, (3,3), D in {4,5,6} only; no other noise rates, no general lower bound, no closure/milestone-completion claim. |
| Evidence/provenance honest | PASS | Labeled finite targeted computational search, not Lean-checked; deterministic seed 50634120; stdlib-only; limitations and non-realized (1,0,4)/(1,1,5) reported as range outcome, not structural impossibility. |

## Verdict

**PASS (no repairs).** The verifier runs and the reported L=120 search outputs
match the note. The mutation guard fails as expected. The search-range,
parameter, and Phi claims are consistent with the code and independent
arithmetic spot checks. The note keeps the required no-nonexistence/no-closure
and O1/L_cp caveats and stays inside the #506 milestone-2 scope lock.

## Repairs

None.

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-balanced-33-l120-search-20261229` at
  `cf158c2d8724ccd03a81db77487944fac5b73abb`.
- Result: PASS, no repairs. Verifier/mutation/check-research-docs behave as
  claimed; reported L=120 ranges/counts/profile/beta match execution; claims
  remain range-limited and scope-locked.
- Epistemic class: audit of a finite targeted computational search note and
  deterministic stdlib verifier (not a proof, not Lean-checked, not exhaustive
  over all balanced L=120 words).
- Assumptions: scope lock in
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
  epsilon=1/20; B=L=120; 4|L; primitive circular singleton own-length
  L-spectrum fibre truths of unknown length h>=L>=2; balanced
  equal-composition (3,3) pairs.
- Evidence: commands above (`OK (7070 checks)`, mutation exit 1,
  check-research-docs pass); direct code inspection of
  `verify_506_bl_balanced_33_l120_search.py`; independent Phi(68..120,3,3)
  decimal recomputation.
- Failed approaches: none needed; no repair required.
- Recommended next packet: [judgement] if continuing this front, widen L=120
  structured-family coverage (especially D=4 single-cycle and D=5 families /
  per-d sampling) to probe (1,0,4)/(1,1,5) realization, or move to the next
  Phi-uncertified (3,3) length; keep all claims at no-witness-in-range.
- Branch: `research/506-s51-bl-balanced-33-l120-search-audit-20261229`
- Commit: (this commit)

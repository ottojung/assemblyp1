# Audit: `B = L` balanced `(3,3)` targeted `L=128` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS, no repairs).** Session 51, 2026-12-30,
branch `research/506-s51-bl-balanced-33-l128-search-audit-20261229`, based on
`research/506-s51-bl-balanced-33-l128-search-20261229` at commit
`a561e3e35d3e65617241b37d4f12cdffc249baee`.

Audited artifacts:
- [bl-balanced-33-l128-search-506.md](bl-balanced-33-l128-search-506.md)
- [verify_506_bl_balanced_33_l128_search.py](verify_506_bl_balanced_33_l128_search.py)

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

- `python3 -I docs/research/verify_506_bl_balanced_33_l128_search.py`
  -> `OK (6656 checks)` (exit 0). Reported: L=8 exhaustive `(3,3)`
  `found=384 max_beta=0.0533285222 D_counts={4:74,5:52,6:258}`; L=12
  full all-shift D/shift construction `pairs=2736 max_beta=0.0469950389
  D_counts={4:1573,5:138,6:1025}`; L=128 random 2000/0-small-D, local
  300/0-small-D, structured D=4 `(2,2)`=103, D=4 `(4)`=0, D=6 `(2,2,2)`=30,
  D=5 `(3,2)`=0, D=6 `(4,2)`=1, D=6 `(3,3)`=0, D=5 `(5)`=0, D=6 `(6)`=0;
  total small-D `(a,delta)` expanded 212, raw `(3,3)` hits 60, unique
  canonical balanced primitive non-rotation `(3,3)` pairs 1, unique non-`SEP*`
  0, max beta `0.046320366527730285` at D=6 profile prefix
  `[3,3,9,9,72,72,72,72,73,73]`, D_counts `{6:1}`,
  structure_counts `{(0,0,6):1}`.
- `python3 -I docs/research/verify_506_bl_balanced_33_l128_search.py --mutate`
  -> `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate`
  (exit 1).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## Checklist

| Check | Result | Notes |
|---|---|---|
| Verifier passes | PASS | `OK (6656 checks)`, exit 0. |
| Mutation guard fails as expected | PASS | `MUTATION FAIL (2 bad cases)`, exit 1. |
| `check-research-docs.py` passes | PASS | integrity checks passed. |
| Search ranges/parameters match note | PASS | S1 2000 random; S2 300 local, 300 steps; S3 D=4 `(2,2)` per_d=400 -> 103 unique; S4 D=4 `(4)` per_d=400 -> 0; S5 D=6 `(2,2,2)` per_d=200 -> 30; S6 D=5 `(3,2)` per_d=200 -> 0; S7 D=6 `(4,2)` per_d=200 -> 1; S8 D=6 `(3,3)` per_d=200 -> 0; S9 D=5 `(5)`/D=6 `(6)` per_d=200 -> 0/0. Total structured unique bases 134 = 103+0+30+0+1+0+0+0. Total small-D `(a,delta)` expanded 212. Raw hits 60, unique pairs 1, structures `(0,0,6)`=1, max beta/profile/D/structure match code output. |
| L=128 divisor classes stated correctly | PASS | Divisors of 128 are 1,2,4,8,16,32,64,128, giving exactly the listed `(d,m)` pairs. |
| Phi-uncertified threshold values consistent | PASS | Independent decimal recomputation gives `Phi(68,3,3)=0.393512... <= 0.40`, `Phi(72,3,3)=0.416660...`, `Phi(80,3,3)=0.462956...`, `Phi(84,3,3)=0.486103...`, `Phi(88,3,3)=0.509251...`, `Phi(92,3,3)=0.532399...`, `Phi(96,3,3)=0.555547...`, `Phi(100,3,3)=0.578695...`, `Phi(104,3,3)=0.601842...`, `Phi(108,3,3)=0.624990...`, `Phi(112,3,3)=0.648138...`, `Phi(116,3,3)=0.671286...`, `Phi(120,3,3)=0.694433...`, `Phi(124,3,3)=0.717581...`, `Phi(128,3,3)=0.740729...`, matching the note's rounded values. |
| `(3,3)` feasible `(k,s,D)` table correct | PASS | Enumeration gives exactly `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` for `D=e1+e2-2k+s` in `{4,5,6}`. |
| D/shift construction exactness claim bounded | PASS | For each tested `(a,delta)` with `D_a(delta) in {4,5,6}`, the verifier enumerates all `tsize`/`k_eq_b`/`outside` splits for `e1=e2=3`, checks `ham`/balance/profile prefix `(3,3)`; full profile, sum `3L^2/4`, feasible structure, and beta are rechecked per kept pair. Completeness is correctly limited to the named searched base set. |
| No false nonexistence/closure claim | PASS | Note states "No non-`SEP*` `(3,3)` witness was found in this targeted range", "No proof that no balanced `(3,3)` non-`SEP*` pair exists at `L=128`", "No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure", and labels the result negative evidence in a named range, not nonexistence. Verifier block `[G]` reports rather than asserting absence. |
| O1 / `L_cp` caveat present | PASS | Section 0 states a non-`SEP*` pair alone is not O1 residual membership and O1 still requires `L > L_cp(C,k)` plus residual-menu/singleton-fibre context. |
| Scope lock respected | PASS | Exactly `epsilon=1/20`, `B=L=128`, `(3,3)`, `D in {4,5,6}` only; no other noise rates, no general lower bound, no closure/milestone-completion claim. |
| Small-`L` sanity checks | PASS | L=8 exhaustive `(3,3)` count/structures/max beta and L=12 full all-shift D/shift construction count/D-counts/max beta match code output. |
| Source attribution of the unique pair | PASS | Independent re-run tracking the search source of each kept canonical pair found the single `(3,3)` pair originates from the S5 D=6 `(2,2,2)` sampled family with structure `(0,0,6)`, consistent with the note. |
| Evidence/provenance honest | PASS | Labeled finite targeted computational search, not Lean-checked; deterministic seed `50634128`; stdlib-only; limitations and non-realized `(1,0,4)`/`(1,1,5)`/`(2,2,4)` reported as range outcome, not structural impossibility. |

## Verdict

**PASS (no repairs).** The verifier runs and the reported L=128 search outputs
match the note. The mutation guard fails as expected. The search-range,
parameter, divisor, and Phi claims are consistent with the code and independent
arithmetic spot checks. The note keeps the required no-nonexistence/no-closure
and O1/L_cp caveats and stays inside the #506 milestone-2 scope lock.

## Repairs

None.

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-balanced-33-l128-search-20261229` at
  `a561e3e35d3e65617241b37d4f12cdffc249baee`.
- Result: PASS, no repairs. Verifier/mutation/check-research-docs behave as
  claimed; reported L=128 ranges/counts/profile/beta match execution; claims
  remain range-limited and scope-locked.
- Epistemic class: audit of a finite targeted computational search note and
  deterministic stdlib verifier (not a proof, not Lean-checked, not exhaustive
  over all balanced L=128 words).
- Assumptions: scope lock in
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
  epsilon=1/20; B=L=128; 4|L; primitive circular singleton own-length
  L-spectrum fibre truths of unknown length h>=L>=2; balanced
  equal-composition (3,3) pairs.
- Evidence: commands above (`OK (6656 checks)`, mutation exit 1,
  check-research-docs pass); direct code inspection of
  `verify_506_bl_balanced_33_l128_search.py`; independent Phi(68..128,3,3)
  decimal recomputation; independent source-tracking of the unique kept pair.
- Failed approaches: none needed; no repair required.
- Recommended next packet: [judgement] if continuing this front, test the next
  Phi-uncertified `(3,3)` length (e.g. `L=132`) or broaden L=128 base
  sources (especially D=6 `(2,2,2)` per-`d` sampling and D=4 `(2,2)`) to
  probe `(1,0,4)`/`(1,1,5)`/`(2,2,4)` realization; keep all claims at
  no-witness-in-range.
- Branch: `research/506-s51-bl-balanced-33-l128-search-audit-20261229`
- Commit: (this commit)
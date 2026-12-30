# `B = L` balanced `(3,3)`: targeted `D=6` `(0,0,6)` realization search at `L=100` (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit D=6-only search at
`L=100`; no non-`SEP*` witness found in the searched range; no
nonexistence/closure claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-33-d6-l100-20261229`, based on
`origin/optimal-noisy`. It follows the direct `D=6` `(0,0,6)`
characterization/search note
([bl-balanced-33-d6-direct-506.md](bl-balanced-33-d6-direct-506.md))
and the balanced `(3,3)` targeted searches
([bl-balanced-33-l92-search-506.md](bl-balanced-33-l92-search-506.md),
[bl-balanced-33-l84-search-506.md](bl-balanced-33-l84-search-506.md)).
The direct-D6 note covered `L in {72,76,80,84,88,92,96}`; this packet
extends the same D=6-only `(0,0,6)` realization search to `L=100`.
No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` words (singleton own-length `L`-spectrum fibre,
rotation-primitive), not rotations of each other. Balanced
equal-composition: `n_a(S)=n_a(g)=L/4`.

`mm` is Hamming distance, `rot_rho` cyclic rotation,
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)` sorted profile.
`f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`.
`beta(g,S)=sum_rho f^{e_rho}`. A pair is non-`SEP*` when `beta(g,S)>0.40`.

Imported (23struct, [proved]):
- for `(3,3)`, `D_g(delta)=e1+e2-2k+s` and the only feasible
  intersection structures are
  `(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`.

Imported (direct D=6 note, [proved]):
- a `(3,3)` realization has structure `(0,0,6)` at a `D=6` shift iff
  `S` equals `rot_delta(a)` on exactly 3 positions of the 6-position
  mismatch set `T` and equals `a` elsewhere (`C(6,3)` candidates per
  `D=6` base/shift). No `T`-internal "different-letter" choice exists.

Imported (full-profile-polar / 23next, [proved arithmetic / finite-checked table]):
- Phi upper bound certifies `(3,3)` through `L=68` (`Phi(68,3,3)<=0.40`)
  and is uncertified for `L>=72` in the checked range. In particular
  `Phi(96,3,3)=0.55555... > 0.40` and
  `Phi(100,3,3)=0.57869... > 0.40`.

Imported (residual map, [proved composition]):
- a non-`SEP*` pair alone is not O1 residual membership; O1 still requires
  `L > L_cp(C,k)` and the residual-menu / singleton-fibre context
  ([bl-balanced-residual-506.md](bl-balanced-residual-506.md)).

## 1. Target and construction

Target: `L=100` (`4|L`), balanced `(3,3)`, structure `(0,0,6)` only.

For a balanced primitive base word `a` and a nonzero shift `delta` with
`D := D_a(delta) = mm(a, rot_delta a) = 6`, let `b := rot_delta a` and
`T := {i : a[i] != b[i]}` (`|T|=6`). The direct `(0,0,6)` realizer
enumerates all 3-subsets `R subset T` and sets `S[i]=b[i]` on `R`,
`S[i]=a[i]` otherwise. This gives `ham(a,S)=ham(b,S)=3`, disjoint mismatch
sets, and structure exactly `(0,0,6)`. For every hit, balance, primitivity,
non-rotation, profile prefix `(3,3)`, profile sum `3L^2/4`, structure, and
beta are checked.

`L=100=4*25` has divisor classes
`(d,m) in {(1,100),(2,50),(4,25),(5,20),(10,10),(20,5),(25,4),(50,2),(100,1)}`;
structured D=6 cycle-pattern families use the even-change partitions
`(2,2,2)`, `(4,2)`, `(6)` (`(3,3)` is impossible because each cycle
contributes an even number of cyclic changes).

## 2. Search range at `L=100`

Deterministic seed `5063500` (`5063400+L`). The targeted D=6-only search
(verifier blocks `[C]-[F]`) used:

- `S1` random balanced primitive bases: 1000 tested, 0 yielding a D=6
  base/shift with a `(0,0,6)` hit.
- `S2` local D-reducing search (random transpositions, 800 steps): 0 D=6
  base/shift sources yielding a hit.
- `S3` structured `D=6` `(2,2,2)` cycle-pattern bases: 25 base/shift
  sources (`per_d = 200` over divisor classes with `d>=3`).
- `S4` structured `D=6` `(4,2)` cycle-pattern bases: 10 base/shift
  sources (`per_d = 200`, `d>=2`, `m>=4`).
- `S5` structured `D=6` `(6)` cycle-pattern bases: 1 base/shift source
  (`per_d = 200`, `m>=6`).

Total structured D=6 base/shift sources expanded: 36 (25/10/1).
Random/local D=6 discovery produced no hit-yielding source in this budget
(expected: random balanced words at `L=100` have mean self-distance far
above 6).

## 3. Result (finite search)

The direct D=6 `(0,0,6)` construction over this range produced 2 unique
canonical balanced primitive non-rotation `(3,3)` pairs (all structure
`(0,0,6)`, `D=6`, by construction/check).

Maximum observed beta over these pairs:

`max beta = 0.046988658597310051595989346335331752640450212534249261042065700315472646158307660 < 0.40`
(profile prefix `[3, 3, 6, 7, 10, 11, 14, 15, 18, 18, 19, 19, ...]`,
`D=6`, `(k,s,D)=(0,0,6)`).

No non-`SEP*` `(3,3)` `(0,0,6)` witness was found in this searched range.

**Context (not a bound).** The L72 D=6-only search found 24 unique
`(0,0,6)` pairs with max beta `0.0477596518`; the L96 D=6-only search found
7 with max beta `0.0463203798`. The L=100 count/max beta here is within the
same low-beta regime and is coverage-limited, not a maximum over all
`(0,0,6)` pairs at `L=100`.

## 4. Sanity check (small `L`)

At `L=8` (exhaustive over all balanced primitive bases and D=6 shifts), the
direct constructor finds 384 unique canonical pairs admitting a `(0,0,6)`
`(3,3)` realization (4800 D=6 base/shift pairs checked). This matches the
L=8 direct-D6 sanity (`384 <= 384` total `(3,3)` pairs; all `(3,3)` pairs at
`L=8` admit at least one `(0,0,6)` realization, a small-`L` phenomenon not
claimed for larger `L`).

## 5. What this does not claim

- No balanced non-`SEP*` witness for `(3,3)` at `L=100` (or any `L`).
- No proof that no balanced `(3,3)` `(0,0,6)` non-`SEP*` pair exists at
  `L=100`.
- No exhaustive search over all balanced length-100 words, and no exhaustive
  search over all D=6 bases (the structured families and random/local
  budgets are named and finite).
- No claim that the max beta seen here is the true maximum over all
  `(0,0,6)` pairs at `L=100`.
- No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No claim about other `(e1,e2)` pairs, other structures, or other lengths.
- No general lower bound, no other noise rates, no Lean-checked statement.

## 6. Evidence / verifier

Verifier:
[verify_506_bl_balanced_33_d6_l100.py](verify_506_bl_balanced_33_d6_l100.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and Phi-uncertified thresholds (`Phi(68,3,3)<=0.40`,
  `Phi(72/96/100,3,3)>0.40`) and `4|100`.
- [B] the proved `(3,3)` feasible `(k,s,D)` table including `(0,0,6)`.
- [C] `L=8` exhaustive direct D=6 scan: every hit is checked for balance,
  primitivity, non-rotation, `ham(a,S)=ham(rot_delta(a),S)=3`, profile
  prefix `(3,3)`, profile sum `3L^2/4`, and exact structure `(0,0,6)`;
  canonical-pair dedupe; count sanity `258 <= count <= 384`.
- [D] direct `(0,0,6)` search for `L=100` over structured D=6
  `(2,2,2)/(4,2)/(6)` bases plus random/local D=6 discovery; same per-hit
  checks and canonical-pair dedupe; no-witness-in-range.
- [E] direct-construction structural sanity on the explicit `V_2` D=6 base
  (`ham(a,S)=3, ham(b,S)=3, (k,s,D)=(0,0,6)` by construction).
- [F] mutation guard.

Run:
`python3 -I docs/research/verify_506_bl_balanced_33_d6_l100.py`
prints `OK (107571 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_33_d6_l100.py --mutate`
prints `MUTATION FAIL (2 bad cases): B: MUT: forced failure; F: MUT: forced failure` and exits 1.

## References

- [bl-balanced-33-d6-direct-506.md](bl-balanced-33-d6-direct-506.md)
- [bl-balanced-33-l92-search-506.md](bl-balanced-33-l92-search-506.md)
- [bl-balanced-33-l84-search-506.md](bl-balanced-33-l84-search-506.md)
- [bl-balanced-33-l80-search-506.md](bl-balanced-33-l80-search-506.md)
- [bl-balanced-33-l72-search-506.md](bl-balanced-33-l72-search-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Is there a balanced `(3,3)` non-`SEP*` witness at `L=100`
(exactly `epsilon=1/20`) by a targeted D=6 `(0,0,6)` realization search?

**Result:** No non-`SEP*` `(3,3)` `(0,0,6)` witness was found in the
targeted `L=100` range. The direct `(0,0,6)` construction (exact for each
tested `(a,delta)` with `D_a(delta)=6`) over 1000 random + 800-step
local-search bases and 36 structured D=6 `(2,2,2)/(4,2)/(6)` cycle-pattern
base/shift sources produced 2 unique canonical balanced primitive
non-rotation `(3,3)` pairs, all structure `(0,0,6)`. Maximum observed beta
was `0.04698865859731005 < 0.40` (profile prefix
`[3,3,6,7,10,11,14,15,18,18,19,19,...]`, `D=6`). This is negative evidence
in a named range, not nonexistence.

**Epistemic class:** finite targeted computational search (exact integer
profile/balance checks; Decimal beta). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L=100`, `4|L`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`;
balanced equal-composition pairs.

**Evidence:** [verify_506_bl_balanced_33_d6_l100.py](verify_506_bl_balanced_33_d6_l100.py)
(`OK (107571 checks)`); `--mutate` fails (`MUTATION FAIL (2 bad cases): B: MUT: forced failure; F: MUT: forced failure`).

**Failed approaches / limitations:** random and local D=6 discovery yielded
no hit-yielding D=6 base/shift source at `L=100` in this budget (expected
given mean self-distance far above 6); structured D=6 families sampled here
are incomplete relative to all possible D=6 bases. No exhaustive D=6 base
enumeration and no exhaustive length-100 word search. The observed max beta
is coverage-limited, not a global maximum.

**Recommended next packet:** (a) widen D=6 base coverage for `L=100` by
exhaustive enumeration of balanced D=6 `(2,2,2)` bases over divisor classes
keeping the direct (0,0,6) realizer exact; or (b) targeted D=6 `(0,0,6)`
search at `L=104` (next `4|L` after 100) to extend the 72..100 D=6 series.

**Branch:** `research/506-s51-bl-balanced-33-d6-l100-20261229`
**Commit:** (this commit)

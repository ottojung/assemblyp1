# `B = L` balanced `(3,3)` targeted `L=116` search (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit search at `L=116`;
no non-`SEP*` witness found in the searched range; no nonexistence/closure
claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-33-l116-search-20261229`, based on
`origin/optimal-noisy`. It follows the `L=108` targeted-search packet
([bl-balanced-33-l108-search-506.md](bl-balanced-33-l108-search-506.md)),
the `L=104` targeted-search packet
([bl-balanced-33-l104-search-506.md](bl-balanced-33-l104-search-506.md)),
the balanced `(3,3)` explicit families
([bl-balanced-33-family-506.md](bl-balanced-33-family-506.md),
[bl-balanced-33-family2-506.md](bl-balanced-33-family2-506.md)), and the
full-profile polarization note
([bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)).
The recommendation was to test the next Phi-uncertified `(3,3)` length by
directly realizing feasible `D=4/5/6` deviation-set constraints; this packet
does that at `L=116`. No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` words (singleton own-length `L`-spectrum fibre,
rotation-primitive), not rotations of each other. Balanced
equal-composition: `n_a(S)=n_a(g)=L/4`.

`mm` is Hamming distance, `rot_rho` cyclic rotation,
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)` sorted profile,
`e1:=e_(1)`, `e2:=e_(2)`. `f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`.
`beta(g,S)=sum_rho f^{e_rho}`. A pair is non-`SEP*` when `beta(g,S)>0.40`.

Imported (23struct, [proved]):
- for `(3,3)`, `D_g(delta)=e1+e2-2k+s` and the only feasible
  intersection structures are
  `(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`.

Imported (23next/full-profile-polar, [proved arithmetic / finite-checked table]):
- Phi upper bound certifies `(3,3)` through `L=68` (`Phi(68,3,3)=0.39351...`)
  and is first uncertified at `L=72` (`Phi(72,3,3)=0.41666... > 0.40`).
  `L=104,108,112,116` are also Phi-uncertified
  (`Phi(104,3,3)=0.60184...`, `Phi(108,3,3)=0.62499...`,
  `Phi(112,3,3)=0.64813...`, `Phi(116,3,3)=0.67128...`).

Imported (residual map, [proved composition]):
- a non-`SEP*` pair alone is not O1 residual membership; O1 still requires
  `L > L_cp(C,k)` and the residual-menu / singleton-fibre context
  ([bl-balanced-residual-506.md](bl-balanced-residual-506.md)).

## 1. Targeted D/shift construction (exact for a fixed base/shift)

For a balanced primitive base word `a` and a nonzero shift `delta` with
`D := D_a(delta) = mm(a, rot_delta a) in {4,5,6}`, let
`b := rot_delta a` and `T := {i : a[i] != b[i]}` (`|T|=D`). The search
enumerates all balanced `S` with
`mm(a,S)=3` and `mm(b,S)=3` by the exact mismatch-set decomposition

`target = D + e1 - e2 = tsize + k_eq_b`, `outside = e1 - tsize`,

where `tsize = |T ∩ A|`, `A` is the mismatch set of `S` from `a`, and
`k_eq_b` counts positions in `T ∩ A` with `S[i]=b[i]`. For
`(e1,e2)=(3,3)` this gives `target=D` and a small finite enumeration per
`(a,delta)` (at most a few thousand candidates before balance/profile
filters). For every hit, the full profile, primitivity, balance, and the
23struct `(k,s,D)` structure are checked.

This directly realizes the feasible `D=4/5/6` deviation-set constraints:
only base/shift pairs with `D_a(delta) in {4,5,6}` are expanded.

## 2. Search range at `L=116`

The targeted search (verifier `[S1]-[S9]`, deterministic seed `5063416`)
used the following base sources:

- `S1` random balanced primitive bases: 2000 tested, 0 with any
  `D_a(delta) in {4,5,6}`.
- `S2` local D-reducing search (random transpositions, 300 steps): 300
  tested, 0 with any `D_a(delta) in {4,5,6}`.
- `S3` structured `D=4` `(2,2)` cycle-pattern bases: 64 unique.
- `S4` structured `D=4` `(4)` cycle-pattern bases: 116 unique.
- `S5` structured `D=6` `(2,2,2)`: 26 unique.
- `S6` structured `D=5` `(3,2)`: 30 unique (enriched `per_d` relative to
  L=108, per the L=108 recommendation).
- `S7` structured `D=6` `(4,2)`: 10 unique.
- `S8` structured `D=6` `(3,3)`: 0 unique.
- `S9` structured `D=5` `(5)` / `D=6` `(6)`: 0 / 0 unique.

Total structured unique bases: 246. Total `(a,delta)` pairs with
`D_a(delta) in {4,5,6}` expanded: 565. The random/local sources produced
no `D<=6` base (expected: for a random balanced word at `L=116` the mean
self-distance is `~3L/4=87`).

`L=116=4*29` has divisor classes
`(d,m) in {(1,116),(2,58),(4,29),(29,4),(58,2),(116,1)}`;
the sampled structured families cover the named D=4/5/6 cycle patterns but
not all D=4/5/6 bases. The sampled D=6 `(3,3)` and single-cycle
`D=5 (5)` / `D=6 (6)` families yielded no base in this sampled range;
absence of a realized `(0,0,6)` pair here is a range limitation, not a
structural obstruction claim.

## 3. Result (finite search)

The D/shift construction over this range produced 26740 raw `(3,3)` hits and
13370 unique canonical balanced primitive non-rotation pairs with profile
prefix `(3,3)`. The realized feasible 23struct structures in this range
were:

| `(k,s,D)` | unique pairs |
|---:|---:|
| `(0,0,6)` | 0 |
| `(1,0,4)` | 7298 |
| `(1,1,5)` | 5784 |
| `(2,2,4)` | 288 |

Three of the four feasible `(3,3)` structures were realized in this searched
range (`(1,0,4)`, `(1,1,5)`, `(2,2,4)`). The `(0,0,6)` structure was not
realized in this range (D=6 structured bases were sampled, but no
profile-prefix `(3,3)` pair with `D=6` was realized).

Maximum observed beta over these pairs:

`max beta = 0.05005577171893793 < 0.40`  (profile prefix `[3,3,5,5,60,60,60,60,60,60,...]`, `D=4`, `(k,s,D)=(1,0,4)`).

No non-`SEP*` `(3,3)` witness was found in this targeted range.

## 4. Sanity checks (small `L`)

The same construction reproduces the exhaustive small-`L` `(3,3)` data:
- `L=8`: 384 canonical pairs, `D` counts `{4:74,5:52,6:258}`,
  max beta `0.0533285222` (matches 23next).
- `L=12`: 2736 canonical pairs by the full all-shift D/shift construction,
  `D` counts `{4:1573,5:138,6:1025}`, max beta `0.0469950389`.
  (23next reported 288 pairs via an `h=L-1`-only loop in its verifier;
  the full all-shift construction is strictly more complete; the 2736
  count is reported as this verifier's exhaustive all-shift result and
  should not be read as a contradiction of 23next's structural
  conclusions.)

## 5. What this does not claim

- No balanced non-`SEP*` witness for `(3,3)` at `L=116` (or any `L`).
- No proof that no balanced `(3,3)` non-`SEP*` pair exists at `L=116`.
- No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No exhaustive search over all balanced length-116 words (the space is
  astronomically large; this is a targeted D=4/5/6 deviation-set search).
- No claim about other `(e1,e2)` pairs or other lengths.
- No general lower bound, no other noise rates, no Lean-checked statement.
- The random/local searches are negative evidence only; the structured
  search covers the named sampled families, not all `D=4/5/6` bases.
- The sampled D=6 `(3,3)` and single-cycle `D=5 (5)` / `D=6 (6)` families
  yielded no base in this range, and no `(0,0,6)` pair was realized here;
  this is a range limitation, not a structural obstruction claim.
- The observed max beta is a value in this searched range, not a global
  maximum over all balanced `(3,3)` pairs at `L=116`.

## 6. Evidence / verifier

Verifier:
[verify_506_bl_balanced_33_l116_search.py](verify_506_bl_balanced_33_l116_search.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and Phi-uncertified threshold (`Phi(68,3,3)<=0.40`,
  `Phi(72,3,3)>0.40`, ..., `Phi(112,3,3)>0.40`, `Phi(116,3,3)>0.40`).
- [B] the proved `(3,3)` feasible `(k,s,D)` table.
- [C] small-`L` sanity: exhaustive `L=8` `(3,3)` count/structures/max beta;
  full all-shift D/shift construction at `L=12` with structural checks.
- [D/S1-S9] targeted `L=116` D/shift search over random/local and structured
  `D=4/5/6` bases; every found pair is checked for balance, primitivity,
  non-rotation, profile prefix `(3,3)`, profile sum `3L^2/4`, feasible
  `(k,s,D)` structure, and beta.
- [G] mutation guard and no-witness-in-range report.

Run:
`python3 -I docs/research/verify_506_bl_balanced_33_l116_search.py`
prints `OK (60129 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_33_l116_search.py --mutate`
prints `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate` and exits 1.

## References

- [bl-balanced-33-l108-search-506.md](bl-balanced-33-l108-search-506.md)
- [bl-balanced-33-l104-search-506.md](bl-balanced-33-l104-search-506.md)
- [bl-balanced-33-l100-search-506.md](bl-balanced-33-l100-search-506.md)
- [bl-balanced-33-l96-search-506.md](bl-balanced-33-l96-search-506.md)
- [bl-balanced-33-l92-search-506.md](bl-balanced-33-l92-search-506.md)
- [bl-balanced-33-d6-l100-506.md](bl-balanced-33-d6-l100-506.md)
- [bl-balanced-33-family-506.md](bl-balanced-33-family-506.md)
- [bl-balanced-33-family2-506.md](bl-balanced-33-family2-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-23next-506.md](bl-balanced-23next-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Is there a balanced `(3,3)` non-`SEP*` witness at `L=116`
(a Phi-uncertified `(3,3)` length), by a targeted explicit search directly
realizing feasible `D=4/5/6` deviation-set constraints?

**Result:** No non-`SEP*` `(3,3)` witness was found in the targeted
`L=116` range. The D/shift construction (exact for each tested
`(a,delta)` with `D_a(delta) in {4,5,6}`) over 2000 random + 300
local-search bases and 246 structured `D=4/5/6` cycle-pattern bases
(565 small-`D` base/shift pairs expanded) produced 13370 unique canonical
balanced primitive non-rotation `(3,3)` pairs, realizing feasible 23struct
structures `(1,0,4)`, `(1,1,5)`, and `(2,2,4)` in this range; `(0,0,6)` was
not realized in this range (D=6 structured bases were sampled, but no
profile-prefix `(3,3)` pair with `D=6` was realized). Maximum observed beta was
`0.05005577171893793 < 0.40` (profile prefix `[3,3,5,5,60,60,60,60,60,60,...]`,
`D=4`, `(k,s,D)=(1,0,4)`). This is negative evidence in a named range, not
nonexistence.

**Epistemic class:** finite targeted computational search (numerical
arithmetic / exact integer profile checks). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L=116`, `4|L`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`;
balanced equal-composition pairs.

**Evidence:** [verify_506_bl_balanced_33_l116_search.py](verify_506_bl_balanced_33_l116_search.py)
(`OK (60129 checks)`); `--mutate` fails (`MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate`).

**Failed approaches / limitations:** random and local-search bases produced
no `D_a(delta)<=6` at `L=116` (expected given mean self-distance `~87`);
sampled D=6 `(3,3)` and single-cycle `D=5 (5)` / `D=6 (6)` families yielded
no base in this sampled range, and no `(0,0,6)` pair was realized (a range
limitation, not a structural obstruction claim).

**Recommended next packet:** if the `(3,3)` search continues, target `L=120`
with the same D/shift construction, and/or enrich D=6 structured base
sampling (especially `(3,3)` / `(2,2,2)` / `(6)` cycle patterns at lengths
where they occur) so that all four feasible `(3,3)` structures are exercised.

**Branch / commit:** `research/506-s51-bl-balanced-33-l116-search-20261229`,
based on `origin/optimal-noisy` (parent `2ef46eae` at branch creation time).

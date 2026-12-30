# `B = L` balanced `(3,3)` targeted `L=132` search (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit search at `L=132`;
no non-`SEP*` witness found in the searched range; no nonexistence/closure
claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-33-l132-search-20261229`, based on
`origin/optimal-noisy`. It follows the `L=124` targeted-search packet
([bl-balanced-33-l124-search-506.md](bl-balanced-33-l124-search-506.md)),
the `L=120` targeted-search packet
([bl-balanced-33-l120-search-506.md](bl-balanced-33-l120-search-506.md)),
the balanced `(3,3)` explicit families
([bl-balanced-33-family-506.md](bl-balanced-33-family-506.md),
[bl-balanced-33-family2-506.md](bl-balanced-33-family2-506.md)), and the
full-profile polarization note
([bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)).
The recommendation was to test the next Phi-uncertified `(3,3)` length by
directly realizing feasible `D=4/5/6` deviation-set constraints; this packet
does that at `L=132`. No leaf label is changed. Scope lock:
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
  `L=80,84,88,92,96,100,104,108,112,116,120,124,128,132` are also
  Phi-uncertified (`Phi(80,3,3)=0.46296...`, `Phi(84,3,3)=0.48610...`,
  `Phi(88,3,3)=0.50925...`, `Phi(92,3,3)=0.53240...`,
  `Phi(96,3,3)=0.55555...`, `Phi(100,3,3)=0.57869...`,
  `Phi(104,3,3)=0.60184...`, `Phi(108,3,3)=0.62499...`,
  `Phi(112,3,3)=0.64814...`, `Phi(116,3,3)=0.67129...`,
  `Phi(120,3,3)=0.69443...`, `Phi(124,3,3)=0.71758...`,
  `Phi(128,3,3)=0.74073...`, `Phi(132,3,3)=0.76388...`).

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

## 2. Search range at `L=132`

The targeted search (verifier `[S1]-[S9]`, deterministic seed `50634132`)
used the following base sources:

- `S1` random balanced primitive bases: 2000 tested, 0 with any
  `D_a(delta) in {4,5,6}`.
- `S2` local D-reducing search (random transpositions, 300 steps): 300
  tested, 0 with any `D_a(delta) in {4,5,6}`.
- `S3` structured `D=4` `(2,2)` cycle-pattern bases: 114 unique.
- `S4` structured `D=4` `(4)` cycle-pattern bases: 118 unique.
- `S5` structured `D=6` `(2,2,2)`: 31 unique.
- `S6` structured `D=5` `(3,2)`: 16 unique.
- `S7` structured `D=6` `(4,2)`: 7 unique.
- `S8` structured `D=6` `(3,3)`: 6 unique.
- `S9` structured `D=5` `(5)` / `D=6` `(6)`: 0 / 0 unique.

Total structured unique bases: 292. Total `(a,delta)` pairs with
`D_a(delta) in {4,5,6}` expanded: 651. The random/local sources produced
no `D<=6` base (expected: for a random balanced word at `L=132` the mean
self-distance is `~3L/4=99`).

`L=132` has divisor classes
`(d,m) in {(1,132),(2,66),(3,44),(4,33),(6,22),(11,12),(12,11),(22,6),(33,4),(44,3),(66,2),(132,1)}`.
The sampled structured families cover the named D=4/5/6 cycle patterns but
not all D=4/5/6 bases.

## 3. Result (finite search)

The D/shift construction over this range produced 30944 raw `(3,3)` hits and
15467 unique canonical balanced primitive non-rotation pairs with profile
prefix `(3,3)`. The realized feasible 23struct structure in this range
was:

| `(k,s,D)` | unique pairs |
|---:|---:|
| `(0,0,6)` | 32 |
| `(1,0,4)` | 9023 |
| `(1,1,5)` | 6129 |
| `(2,2,4)` | 283 |

All four feasible `(3,3)` structures were realized in this searched range.

Maximum observed beta over these pairs:

`max beta = 0.05005577171893793 < 0.40`  (profile prefix
`[3,3,5,5,64,64,64,64,65,65]`, `D=5`, `(k,s,D)=(1,1,5)`).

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

- No balanced non-`SEP*` witness for `(3,3)` at `L=132` (or any `L`).
- No proof that no balanced `(3,3)` non-`SEP*` pair exists at `L=132`.
- No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No exhaustive search over all balanced length-132 words (the space is
  astronomically large; this is a targeted D=4/5/6 deviation-set search).
- No claim about other `(e1,e2)` pairs or other lengths.
- No general lower bound, no other noise rates, no Lean-checked statement.
- The random/local searches are negative evidence only; the structured
  search covers the named sampled families, not all `D=4/5/6` bases.
- The observed max beta is a value in this searched range, not a global
  maximum over all balanced `(3,3)` pairs at `L=132`.
- The realization of all four feasible structures in this range is a
  search-range outcome, not a structural completeness claim.

## 6. Evidence / verifier

Verifier:
[verify_506_bl_balanced_33_l132_search.py](verify_506_bl_balanced_33_l132_search.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and Phi-uncertified threshold (`Phi(68,3,3)<=0.40`,
  `Phi(72,3,3)>0.40`, ..., `Phi(132,3,3)>0.40`).
- [B] the proved `(3,3)` feasible `(k,s,D)` table.
- [C] small-`L` sanity: exhaustive `L=8` `(3,3)` count/structures/max beta;
  full all-shift D/shift construction at `L=12` with structural checks.
- [D/S1-S9] targeted `L=132` D/shift search over random/local and structured
  `D=4/5/6` bases; every found pair is checked for balance, primitivity,
  non-rotation, profile prefix `(3,3)`, profile sum `3L^2/4`, feasible
  `(k,s,D)` structure, and beta.
- [G] mutation guard and no-witness-in-range report.

Run:
`python3 -I docs/research/verify_506_bl_balanced_33_l132_search.py`
prints `OK (68521 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_33_l132_search.py --mutate`
prints `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate` and exits 1.

## References

- [bl-balanced-33-l124-search-506.md](bl-balanced-33-l124-search-506.md)
- [bl-balanced-33-l120-search-506.md](bl-balanced-33-l120-search-506.md)
- [bl-balanced-33-l116-search-506.md](bl-balanced-33-l116-search-506.md)
- [bl-balanced-33-l112-search-506.md](bl-balanced-33-l112-search-506.md)
- [bl-balanced-33-l104-search-506.md](bl-balanced-33-l104-search-506.md)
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

**Question:** Is there a balanced `(3,3)` non-`SEP*` witness at `L=132`
(a Phi-uncertified `(3,3)` length), by a targeted explicit search directly
realizing feasible `D=4/5/6` deviation-set constraints?

**Result:** No non-`SEP*` `(3,3)` witness found in the searched range at
`L=132`: 30944 raw hits, 15467 unique canonical balanced primitive
non-rotation pairs with profile prefix `(3,3)`, max beta
`0.05005577171893793` (profile prefix `[3,3,5,5,64,64,64,64,65,65]`,
`D=5`, `(k,s,D)=(1,1,5)`); all four feasible `(3,3)` structures realized
(`(0,0,6):32`, `(1,0,4):9023`, `(1,1,5):6129`, `(2,2,4):283`). No
nonexistence or closure claim.

**Epistemic class:** finite targeted computational search (D=4/5/6
deviation-set construction over named base sources), not a proof, not
Lean-checked, not an exhaustive search over all balanced words.

**Assumptions:** scope lock in `joint-input-linear-goal-506.md` (issue #506,
milestone 2): exactly `epsilon=1/20` symmetric substitution, primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads of common
length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`,
worst-case word-RAM `O(nL)` for `n>=1`. `B=L=132`, `(e1,e2)=(3,3)`,
`D in {4,5,6}` only. Imported proved facts: 23struct feasible table;
23next/full-profile-polar Phi context; residual-map O1 caveat.

**Evidence:** verifier
`docs/research/verify_506_bl_balanced_33_l132_search.py` (stdlib only,
deterministic seed `50634132`); run `python3 -I ...` prints
`OK (68521 checks)` exit 0; mutation guard exits 1 with expected message;
`python3 scripts/check-research-docs.py` passes. Base sources: S1 2000
random (0 small-D), S2 300 local (0 small-D), S3 114, S4 118, S5 31,
S6 16, S7 7, S8 6, S9 0/0 unique structured bases; 651 `(a,delta)` pairs
expanded.

**Failed approaches:** none new; the search is a direct realization of the
feasible `D=4/5/6` constraints. Random/local sources again produced no
small-`D` base at this length, consistent with the expected mean
self-distance `~3L/4`.

**Recommended next packet:** continue the same targeted D/shift search at the
next Phi-uncertified `(3,3)` length (or audit this packet). Do not treat
this no-witness result as nonexistence/closure; do not claim milestone 2
completion.

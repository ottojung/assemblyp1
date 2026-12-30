# `B = L` balanced `(3,3)` targeted `L=128` search (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit search at `L=128`;
no non-`SEP*` witness found in the searched range; no nonexistence/closure
claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-33-l128-search-20261229`, based on
`origin/optimal-noisy`. It follows the `L=120` targeted-search packet
([bl-balanced-33-l120-search-506.md](bl-balanced-33-l120-search-506.md)),
the balanced `(3,3)` explicit families
([bl-balanced-33-family-506.md](bl-balanced-33-family-506.md),
[bl-balanced-33-family2-506.md](bl-balanced-33-family2-506.md)), and the
full-profile polarization note
([bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)).
The recommendation was to test the next Phi-uncertified `(3,3)` length by
directly realizing feasible `D=4/5/6` deviation-set constraints; this packet
does that at `L=128`. No leaf label is changed. Scope lock:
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
  `L=80,84,88,92,96,100,104,108,112,116,120,124,128` are also Phi-uncertified
  (`Phi(80,3,3)=0.46296...`, `Phi(84,3,3)=0.48610...`,
  `Phi(88,3,3)=0.50925...`, `Phi(92,3,3)=0.53240...`,
  `Phi(96,3,3)=0.55555...`, `Phi(100,3,3)=0.57869...`,
  `Phi(104,3,3)=0.60184...`, `Phi(108,3,3)=0.62499...`,
  `Phi(112,3,3)=0.64814...`, `Phi(116,3,3)=0.67129...`,
  `Phi(120,3,3)=0.69443...`, `Phi(124,3,3)=0.71758...`,
  `Phi(128,3,3)=0.74073...`).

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

## 2. Search range at `L=128`

The targeted search (verifier `[S1]-[S9]`, deterministic seed `50634128`)
used the following base sources:

- `S1` random balanced primitive bases: 2000 tested, 0 with any
  `D_a(delta) in {4,5,6}`.
- `S2` local D-reducing search (random transpositions, 300 steps): 300
  tested, 0 with any `D_a(delta) in {4,5,6}`.
- `S3` structured `D=4` `(2,2)` cycle-pattern bases: 103 unique.
- `S4` structured `D=4` `(4)` cycle-pattern bases: 0 unique.
- `S5` structured `D=6` `(2,2,2)`: 30 unique.
- `S6` structured `D=5` `(3,2)`: 0 unique.
- `S7` structured `D=6` `(4,2)`: 1 unique.
- `S8` structured `D=6` `(3,3)`: 0 unique.
- `S9` structured `D=5` `(5)` / `D=6` `(6)`: 0 / 0 unique.

Total structured unique bases: 134. Total `(a,delta)` pairs with
`D_a(delta) in {4,5,6}` expanded: 212. The random/local sources produced
no `D<=6` base (expected: for a random balanced word at `L=128` the mean
self-distance is `~3L/4=96`).

`L=128` has divisor classes
`(d,m) in {(1,128),(2,64),(4,32),(8,16),(16,8),(32,4),(64,2),(128,1)}`;
the sampled structured families cover the named D=4/5/6 cycle patterns but
not all D=4/5/6 bases. Compared with the highly composite `L=120`, this
sparser divisor structure (all powers of 2) yields fewer sampled small-`D`
structured families that produce `(3,3)` hits.

## 3. Result (finite search)

The D/shift construction over this range produced 60 raw `(3,3)` hits and
1 unique canonical balanced primitive non-rotation pair with profile
prefix `(3,3)`. The realized feasible 23struct structure in this range
was:

| `(k,s,D)` | unique pairs |
|---:|---:|
| `(0,0,6)` | 1 |

The feasible `(1,0,4)`, `(1,1,5)` and `(2,2,4)` structures were not realized
in this searched range (the search attempted D=4/5/6 bases, including D=4
`(2,2)`/`(4)`, D=5 `(3,2)`/`(5)`, and D=6 `(2,2,2)`/`(4,2)`/`(3,3)`/`(6)`
families, but only the D=6 `(2,2,2)` sampled family produced a usable base
whose `(3,3)` hits survived canonical deduplication).

Maximum observed beta over these pairs:

`max beta = 0.046320366527730285 < 0.40`  (profile prefix `[3,3,9,9,72,72,72,72,73,73]`, `D=6`, `(k,s,D)=(0,0,6)`).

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

- No balanced non-`SEP*` witness for `(3,3)` at `L=128` (or any `L`).
- No proof that no balanced `(3,3)` non-`SEP*` pair exists at `L=128`.
- No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No exhaustive search over all balanced length-128 words (the space is
  astronomically large; this is a targeted D=4/5/6 deviation-set search).
- No claim about other `(e1,e2)` pairs or other lengths.
- No general lower bound, no other noise rates, no Lean-checked statement.
- The random/local searches are negative evidence only; the structured
  search covers the named sampled families, not all `D=4/5/6` bases.
- The observed max beta is a value in this searched range, not a global
  maximum over all balanced `(3,3)` pairs at `L=128`.
- The non-realization of `(1,0,4)`, `(1,1,5)` and `(2,2,4)` in this range is
  a search-range outcome, not a structural impossibility claim.

## 6. Evidence / verifier

Verifier:
[verify_506_bl_balanced_33_l128_search.py](verify_506_bl_balanced_33_l128_search.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and Phi-uncertified threshold (`Phi(68,3,3)<=0.40`,
  `Phi(72,3,3)>0.40`, ..., `Phi(128,3,3)>0.40`).
- [B] the proved `(3,3)` feasible `(k,s,D)` table.
- [C] small-`L` sanity: exhaustive `L=8` `(3,3)` count/structures/max beta;
  full all-shift D/shift construction at `L=12` with structural checks.
- [D/S1-S9] targeted `L=128` D/shift search over random/local and structured
  `D=4/5/6` bases; every found pair is checked for balance, primitivity,
  non-rotation, profile prefix `(3,3)`, profile sum `3L^2/4`, feasible
  `(k,s,D)` structure, and beta.
- [G] mutation guard and no-witness-in-range report.

Run:
`python3 -I docs/research/verify_506_bl_balanced_33_l128_search.py`
prints `OK (6656 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_33_l128_search.py --mutate`
prints `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate` and exits 1.

## References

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

**Question:** Is there a balanced `(3,3)` non-`SEP*` witness at `L=128`
(a Phi-uncertified `(3,3)` length), by a targeted explicit search directly
realizing feasible `D=4/5/6` deviation-set constraints?

**Result:** No non-`SEP*` `(3,3)` witness was found in the targeted
`L=128` range. The D/shift construction (exact for each tested
`(a,delta)` with `D_a(delta) in {4,5,6}`) over 2000 random + 300
local-search bases and 134 structured `D=4/5/6` cycle-pattern bases
(212 small-`D` base/shift pairs expanded) produced 60 raw `(3,3)` hits
but only 1 unique canonical balanced primitive non-rotation `(3,3)` pair,
realizing only the feasible 23struct structure `(0,0,6)` in this range.
The feasible `(1,0,4)`, `(1,1,5)` and `(2,2,4)` structures were not
realized in this searched range (range outcome, not a structural
impossibility claim). Maximum observed beta was
`0.046320366527730285 < 0.40` (profile prefix
`[3,3,9,9,72,72,72,72,73,73]`, `D=6`, `(k,s,D)=(0,0,6)`). This is
negative evidence in a named range, not nonexistence.

**Epistemic class:** finite targeted computational search (numerical
arithmetic / exact integer profile checks). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L=128`, `4|L`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`;
balanced equal-composition pairs.

**Evidence:** [verify_506_bl_balanced_33_l128_search.py](verify_506_bl_balanced_33_l128_search.py)
(`python3 -I ...` prints `OK (6656 checks)`, exit 0; `--mutate` prints
`MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate`,
exit 1).

**Failed approaches / negative evidence:** random and local D-reducing
searches found no `D_a(delta) <= 6` base at `L=128` (2000 random + 300
local bases). The structured D=4/5/6 families produced 134 unique bases
and 212 small-`D` base/shift pairs, but only the D=6 `(2,2,2)` family
yielded `(3,3)` hits (60 raw, 1 unique canonical pair), all with
structure `(0,0,6)` and max beta far below 0.40. The D=4 `(2,2)`,
D=6 `(4,2)` and other families produced no `(3,3)` hits in this range.

**Recommended next packet:** if the `(3,3)` direct-search line continues,
test the next Phi-uncertified length (`L=132` or next multiple of 4) or
broaden the `L=128` base sources (especially D=6 `(2,2,2)` family with
more per-`d` sampling and D=4 `(2,2)` family) to see whether
`(1,0,4)`/`(1,1,5)`/`(2,2,4)` realizations appear at `L=128`;
alternatively pivot to the selected M2 closure lemma.

**Branch / commit:** `research/506-s51-bl-balanced-33-l128-search-20261229`,
commit recorded in the git log below.
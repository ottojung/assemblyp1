# `B = L` balanced `(3,3)` explicit block-base family at `L >= 72` (exactly `epsilon = 1/20`)

Status: **small exact research note (one explicit parametric balanced
`(3,3)` family / obstruction; no witness found in this family; no
nonexistence/closure claim).** Session 51, 2026-12-30, branch
`research/506-s51-bl-balanced-33-family-20261229`, based on
`origin/optimal-noisy`. It builds on the targeted `L=72` search
([bl-balanced-33-l72-search-506.md](bl-balanced-33-l72-search-506.md)) and
the full-profile polarization note
([bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)).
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

Imported (23struct/full-profile-polar, [proved arithmetic / finite-checked table]):
- for `(3,3)`, feasible `D/`intersection structures are
  `(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` with
  `D=e1+e2-2k+s = mm(g,rot_delta g)`.
- Phi upper bound certifies `(3,3)` through `L=68` (`Phi(68,3,3)<=0.40`)
  and is first uncertified at `L=72` (`Phi(72,3,3)>0.40`); also
  `Phi(80,3,3)>0.40`.
Imported (L72 search, [finite targeted search]):
- no non-`SEP*` `(3,3)` witness was found in the named `L=72` targeted range
  (max observed beta `0.0533285222`).
Imported (residual map, [proved composition]):
- a non-`SEP*` pair alone is not O1 residual membership; O1 still requires
  `L > L_cp(C,k)` and the residual-menu / singleton-fibre context
  ([bl-balanced-residual-506.md](bl-balanced-residual-506.md)).

## 1. Explicit family

For `m >= 2`, `L := 4m`, define the block base

`B_m := A^m C^m G^m T^m  in {A,C,G,T}^L`.

Properties (elementary, checked in verifier for `m=2..6,18..60`): `B_m` is
balanced (`n_a=L/4=m`) and primitive. For shift `delta=1`,
`b_m := rot_1(B_m)` differs from `B_m` at exactly the four block boundaries
`T = {m-1, 2m-1, 3m-1, 4m-1}`, so `D(B_m,1)=mm(B_m,b_m)=4`.

The D/shift `(3,3)` realization problem for fixed `(a,delta)=(B_m,1)` is:
enumerate balanced `S` with `mm(B_m,S)=3`, `mm(rot_1(B_m),S)=3`, and sorted
profile prefix `(3,3)`. This is a finite exhaustive enumeration (the
23struct D/shift decomposition; only `D=4` cases `target=D=4`,
`tsize in {2,3}` are feasible).

## 2. Family result (exhaustive within the fixed base/shift)

For every checked `m in {2,..,6} ∪ {18,..,60}` (`L=8..24,72..240`, covering
the Phi-uncertified `(3,3)` range from `L=72` upward through `L=240`):

- the exhaustive D/shift `(3,3)` realization count for `(B_m,1)` is exactly
  `L-4` (6596 members total over the checked range; finite observation,
  not a closed-form proof here);
- every member is balanced, primitive, not a rotation of `B_m`, and has
  profile prefix `(3,3)` with profile sum `3L^2/4`;
- every member has 23struct intersection structure `(k,s,D)=(1,0,4)` (the
  `D=4` case `tsize=2`, `k_eq_b=2`, `outside=1`); the other `D=4` structure
  `(2,2,4)` (`tsize=3`) produces 48 candidates at `L=72` but none balanced
  (finite observation for this family);
- the maximum beta over all checked members is
  `0.04775965178745140...` (attained at `L=8`; for `L>=72` the observed
  maximum is `0.04698865820694461...`), which is far below the non-`SEP*`
  threshold `0.40`.

In particular, this explicit family contains no non-`SEP*` `(3,3)` witness
for any checked `L>=72`.

## 3. Obstruction (within this family) and meaning

The obstruction is explicit and twofold:

1. **Structural (for this fixed base/shift):** `D(B_m,1)=4`, so the D/shift
   realization is confined to `D=4` structures `(1,0,4),(2,2,4)`; the
   `(2,2,4)` branch is balance-blocked in the checked range, leaving only
   `(1,0,4)`.
2. **Profile/beta (observed):** the realized `(1,0,4)` members have highly
   polarized profiles with max beta `<= 0.04776 < 0.40` over `L=8..24,72..240`
   (checked exhaustively within this family).

This is an obstruction to finding a non-`SEP*` witness inside this explicit
family, not a proof that no balanced `(3,3)` non-`SEP*` pair exists at any
`L>=72`. The Phi upper bound is uncertified for `L>=72` (so a non-`SEP*`
pair is not excluded by the full-profile polarization bound), but the actual
realized members of this family remain deep in the SEP* regime.

## 4. What this does not claim

- No balanced non-`SEP*` witness for `(3,3)` at `L>=72` (or any `L`).
- No proof that no balanced `(3,3)` non-`SEP*` pair exists at `L>=72`.
- No proof of the `L-4` count formula in general (it is a finite
  observation for the checked range).
- No proof that the `(2,2,4)` balance obstruction holds for all `m>=2` in
  this family (finite observation).
- No coverage of other bases/shifts, other `D` values, or other
  `(e1,e2)` pairs.
- No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No general lower bound, no other noise rates, no Lean-checked statement.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_33_family.py](verify_506_bl_balanced_33_family.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and Phi-uncertified thresholds (`Phi(68,3,3)<=0.40`,
  `Phi(72,3,3)>0.40`, `Phi(80,3,3)>0.40`).
- [B] block-base properties (`B_m` balanced/primitive, `D(B_m,1)=4`) for
  `m=2..6,18,20,25,30,40,50,60`.
- [C] exhaustive D/shift `(3,3)` realization for `(B_m,1)` for
  `m=2..6,18..60`: count `L-4`, balance, primitivity, non-rotation,
  profile prefix `(3,3)`, profile sum `3L^2/4`, feasible `(k,s,D)` with
  `D=4`, beta `< 0.40`.
- [D] explicit `L=72` shape report (68 members, 9 profile shapes, all SEP*).
- [E] mutation guard.

Run:
`python3 -I docs/research/verify_506_bl_balanced_33_family.py`
prints `TOTAL=59519 / FAMILY_MEMBERS=6596 / MAX_BETA=0.04775965178745140... / OK` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_33_family.py --mutate`
prints `MUTATION FAIL (1 bad cases): E: MUT: forced failure` and exits 1.

## References

- [bl-balanced-33-l72-search-506.md](bl-balanced-33-l72-search-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Is there an explicit balanced `(3,3)` family / witness /
obstruction at `L>=72` (first Phi-uncertified `(3,3)` length)?

**Result:** Gave an explicit parametric family: block base
`B_m = A^m C^m G^m T^m` (`L=4m`, balanced, primitive), shift `delta=1`,
`D(B_m,1)=4`. The exhaustive D/shift `(3,3)` realization for fixed
`(B_m,1)` was enumerated for `m=2..6,18..60` (`L=8..24,72..240`), yielding
`L-4` members per checked `L` (6596 total). Every checked member is a
balanced primitive non-rotation `(3,3)` pair with feasible structure
`(k,s,D)=(1,0,4)`, and max beta `0.0477596518 < 0.40` (max over
`L>=72` is `0.0469886582`). No non-`SEP*` `(3,3)` witness was found in this
family. This is an explicit family-with-obstruction (finite/checked), not
nonexistence and not closure.

**Epistemic class:** explicit finite/computational family enumeration with
exact integer profile checks and exact-arithmetic beta (Decimal).

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L>=4`, `4|L`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`;
balanced equal-composition pairs.

**Evidence:** [verify_506_bl_balanced_33_family.py](verify_506_bl_balanced_33_family.py)
(`TOTAL=59519 / FAMILY_MEMBERS=6596 / MAX_BETA=0.04775965178745140... / OK`);
`--mutate` fails (`MUTATION FAIL (1 bad cases): E: MUT: forced failure`).

**Failed approaches / limitations:** This family covers only the block base
`B_m` with shift `delta=1` (`D=4`, structure `(1,0,4)`); it does not cover
other bases/shifts, `D=5/6`, or the `(2,2,4)` structure. The `L-4` count and
`(2,2,4)` balance obstruction are finite observations, not proofs. Random/local
`D<=6` base discovery remained sparse in the prior `L=72` search.

**Recommended next packet:** (a) give a second explicit `(3,3)` family at
`L>=72` using a different `D=4` or `D=6` structured base (e.g. a `(2,2)`-cycle
`D=4` base or a `D=6` block-variant) and check whether any realization crosses
`beta>0.40`; or (b) prove/disprove the observed `L-4` count and `(2,2,4)`
balance-block for the `B_m,delta=1` family symbolically.

**Branch:** `research/506-s51-bl-balanced-33-family-20261229`
**Commit:** (this commit)

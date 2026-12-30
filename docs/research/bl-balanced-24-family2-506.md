# `B = L` balanced `(2,4)`: block-base boundary-swap family at `L >= 196` (exactly `epsilon = 1/20`)

Status: **small exact research note (explicit second balanced `(2,4)` family
in the first `Phi`-uncertified range, with finite-checked profile formula and a
family-specific obstruction; no witness; no milestone 2 closure claim).**
Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-family2-20261229`, based on
`origin/optimal-noisy`. It gives a second explicit balanced equal-composition
primitive `(2,4)` family, different from the `g_m` D=4 swap family of
[bl-balanced-24-l200-construct-506.md](bl-balanced-24-l200-construct-506.md).
No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, `m := L/4`. `S,g in P_L` are primitive circular length-`L`
words with singleton own-length `L`-spectrum fibre, not rotations of each
other. Balanced equal-composition: `n_a(S)=n_a(g)=L/4` for every
`a in {A,C,G,T}`, hence `Q=L^2/4` and `sum_rho e_rho = 3L^2/4`
([bl-logclose-profile-506.md](bl-logclose-profile-506.md)).
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)`,
`beta(g,S)=sum_rho f^{e_rho}`, `f=(sqrt(57)+1)/30`, `ln(1/f)>=1.255`.
Non-`SEP*` means `beta(g,S) > 0.40`.

Imported:
- full-profile polarization and first `Phi`-uncertified `(2,4)` length
  `L=196` ([bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md),
  [bl-balanced-24-family-506.md](bl-balanced-24-family-506.md)).
- balanced floor `D_w(h) >= 4` for primitive balanced `w` and `h!=0 (mod L)`
  ([bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)).
- `e1=2` for balanced equal-composition words means the closest alignment is a
  single transposition ([bl-balanced-24-family-506.md](bl-balanced-24-family-506.md) §0).

## 1. Block-base boundary-swap family [explicit construction]

For `m >= 2`, `L=4m`, define the block base
`B_m := A^m C^m G^m T^m  in {A,C,G,T}^L`
(0-based: positions `0<=i<m` are `A`, `m<=i<2m` `C`, `2m<=i<3m` `G`,
`3m<=i<4m` `T`). `B_m` is balanced and primitive.

The boundary mismatch for `delta=1` is
`T_1(B_m) := {m-1,2m-1,3m-1,4m-1}`, `D(B_m,1)=mm(B_m,rot_1(B_m))=4`
(checked by the verifier for the listed `m`; the four block boundaries are
exactly the mismatches of the shift-by-1 map of a four-block constant word).

Define `S^B_m` as `B_m` with the `A|C` boundary swapped:
`S^B_m[m-1] := C`, `S^B_m[m] := A`, and `S^B_m[i]:=B_m[i]` otherwise.
This is a transposition, so `mm(B_m,S^B_m)=2` and `S^B_m` is balanced.

For `m>=3` the construction is primitive and not a rotation of `B_m`
(verified for representative `m` including `3,5,10,20,30,49,50,60`).

The shift `delta=1` gives `mm(rot_1(B_m),S^B_m)=4`: the original
`delta=1` boundary mismatch at `m-1` (`B_m[m-1]=A != C = B_m[m]=rot_1(B_m)[m-1]`)
is repaired by the swap (`S^B_m[m-1]=C`), while the previously matching
position `m` becomes a mismatch (`S^B_m[m]=A != C = B_m[m+1]=rot_1(B_m)[m]`),
and the other three boundary mismatches at `2m-1,3m-1,4m-1` are unchanged.
By the same boundary count, `mm(rot_{L-1}(B_m),S^B_m)=4` (the symmetric
`T|A` boundary). Thus `(e1,e2)=(2,4)` is realized with `D=4`, `a=6`,
`D<=a`.

This is a different explicit family from the `g_m`/`S_m` swap family of
[bl-balanced-24-l200-construct-506.md](bl-balanced-24-l200-construct-506.md):
the base is the four-block word `A^m C^m G^m T^m` (not a near-periodic
`TGCA`-block perturbation), the realizing shifts are `delta=1,L-1` (not
`delta=4`), and the profile shape is different.

## 2. Profile formula and beta bound [finite-checked formula / proved arithmetic bound]

For the checked range `m in {5,...,30} ∪ {40,49,50,60,80,100,120}` (in particular `m=49,50`, `L=196,200`), the
profile of `(B_m,S^B_m)` is exactly
`(2, 4,4, 8,8, ..., 4(m-1),4(m-1), 4m-1,4m-1, 4m, ..., 4m)`,
with multiplicities `1,2,2,...,2,2,2m-1` respectively (the block
`4k,4k` runs over `k=1,...,m-1`; total `L=4m` entries). The profile sum is
`2 + 8 + sum_{k=2}^{m-1} 8k + 2(4m-1) + (2m-1)4m = 12m^2 = 3L^2/4`.
[finite-checked; formula not proved here for all `m`].

Consequently the beta value is
`beta(B_m,S^B_m) = f^2 + 2*sum_{k=1}^{m-1} f^{4k} + 2*f^{4m-1} + (2m-1)*f^{4m}`.
For `m>=5` this is within `2e-10` of the limit
`f^2 + 2*f^4/(1-f^4) = 0.0945034520953945... < 0.40`
(equal to the limit to double precision for `m>=10`; `0.09450345227037653...`
at `m=5`). At `L=196` (`m=49`) the verifier computes
`beta = 0.0945034520953945...` (indistinguishable at double precision from
the limit). Therefore every checked member is SEP* and far below the
non-`SEP*` threshold. [finite-checked evaluation + proved limit arithmetic]

## 3. Family obstruction / D-realization observation [finite-checked]

Exhaustive transposition scan over all swaps of `B_m` (all `i<j`,
`B_m[i]!=B_m[j]`) for `m=5,10,20,30,49` (`L=20,40,80,120,196`) finds:
- every balanced primitive transposition `S=swap(B_m,i,j)` with
  `(e1,e2)=(2,4)` is realized only through `D=4` (no `D=5` or `D=6`
  realization occurs among these `(2,4)` swaps);
- the maximum beta over all these `(2,4)` swaps is exactly the
  boundary-adjacent value (attained at the four boundary swaps
  `(m-1,m),(2m-1,2m),(3m-1,3m),(4m-1,0 mod L)`, each with two realizing
  shifts `delta=1,L-1`; value `0.094503452270...` at `m=5`, converging to
  `0.0945034520953945...`).

The same D=4-only observation holds for the `g_m` swap family of the
l200-construct in the checked range `m=10,20,49` (all `(2,4)` swaps have
`D=4` only). This is a finite observation, not a proof that `D in {5,6}` is
impossible for balanced `(2,4)` transpositions in general.

## 4. What this does not claim

- No non-`SEP*` balanced `(2,4)` witness is exhibited.
- No proof that no balanced `(2,4)` non-`SEP*` pair exists at `L>=196`.
- No proof of the profile formula for all `m>=5` (it is verified for
  representative `m` including `5..30,40,49,50,60,80,100,120`).
- No proof that `D=5` or `D=6` cannot realize a balanced `(2,4)`
  transposition for another base or for larger `L`.
- No closure of BAL-BL-SEP, O1/O2/O3, or milestone 2.
- No general lower bound, no other noise rates, no Lean-checked statement.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_24_family2.py](verify_506_bl_balanced_24_family2.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and first `Phi`-uncertified `(2,4)` boundary
  (`L=192` certified, `L=196/200` uncertified).
- [B] block-base properties (`B_m` balanced/primitive, `D(B_m,1)=4`) for
  selected `m` including `49,50`.
- [C] explicit boundary-swap family for `m=5..120`: primitive, balanced,
  non-rotation, `(e1,e2)=(2,4)`, `D=4` at `delta=1,L-1`, exact profile shape,
  sum `3L^2/4`, and beta equal to the closed form / below `0.40`.
- [D] exhaustive swap scan over `B_m` for `m=5,10,20,30,49`: `(2,4)` swaps
  occur only with `D=4`, and max beta is the boundary-adjacent value.
- [E] exhaustive swap scan over `g_m` for `m=10,20,49`: `(2,4)` swaps occur
  only with `D=4` (finite cross-check with l200-construct family).

Run:
`python3 -I docs/research/verify_506_bl_balanced_24_family2.py`
prints `TOTAL=... / OK` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_24_family2.py --mutate`
prints `MUTATION FAIL ...` and exits 1.

## References

- [bl-balanced-24-family-506.md](bl-balanced-24-family-506.md)
- [bl-balanced-24-l200-construct-506.md](bl-balanced-24-l200-construct-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a second explicit balanced `(2,4)` family/witness or
structural obstruction at `L>=196` (first `Phi`-uncertified range).

**Result:** [explicit family + finite-checked formula] Gave a second balanced
`(2,4)` family, different from the `g_m` D=4 swap construction: block base
`B_m=A^m C^m G^m T^m`, boundary transposition `S^B_m=swap(B_m,m-1,m)`,
`D(B_m,1)=4`, realizing shifts `delta=1,L-1`, profile prefix
`(2,4,4,8,8,...)`. The exact profile formula and sum `3L^2/4` were verified
for `m=5..120` (including `L=196,200`); beta is
`f^2 + 2*sum_{k=1}^{m-1} f^{4k} + 2*f^{4m-1} + (2m-1)*f^{4m} -> 0.0945034520953945 < 0.40`,
so all checked members are SEP*. [finite-checked obstruction] Exhaustive swap
scans over `B_m` (`m=5,10,20,30,49`) found no non-`SEP*` `(2,4)` witness:
all `(2,4)` swaps were `D=4`-only and max beta equaled the boundary-adjacent
value. The same `D=4`-only observation holds for `g_m` swaps (`m=10,20,49`).
No non-`SEP*` witness was found.

**Epistemic class:** explicit finite-checked construction/family + proved
arithmetic limit/bound + finite search observation. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; balanced equal-composition `B=L` primitive pairs (`4|L`,
`n_a=L/4`); imported `Phi`/floor facts as cited.

**Evidence:** [verify_506_bl_balanced_24_family2.py](verify_506_bl_balanced_24_family2.py)
(`python3 -I ...` prints `TOTAL=... / OK`); `--mutate` fails.

**Failed approaches / limitations:** This is a different explicit family, not a
new witness: beta stays near `0.0945` and only 3 alignments are at distance
`<=4`. The profile formula and D=4-only observation are finite-checked, not
proved for all `m` / all bases. No D=5/6 or non-swap non-`SEP*` witness was
constructed.

**Recommended next packet:** [judgement] either (a) prove the block-base
profile formula and/or the D=4-only property for boundary-swap realizations on
structured bases, or (b) search for a balanced `(2,4)` non-`SEP*` witness via
`D=5`/`D=6` realizations on non-block bases under the orbit/deficit
constraints; keep O1/`L_cp` and non-closure explicit.

**Branch:** `research/506-s51-bl-balanced-24-family2-20261229`
**Commit:** (this commit)

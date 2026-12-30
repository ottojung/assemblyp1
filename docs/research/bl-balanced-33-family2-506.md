# `B = L` balanced `(3,3)`: two explicit D=4/D=6 structured families at `L >= 72` (exactly `epsilon = 1/20`)

Status: **small exact research note (two explicit parametric balanced
`(3,3)` families / obstructions, different from `B_m,delta=1`; no witness
found in either family; no nonexistence/closure claim).** Session 51,
2026-12-30, branch
`research/506-s51-bl-balanced-33-family2-20261229`, based on
`origin/optimal-noisy`. It builds on the first block-base family
([bl-balanced-33-family-506.md](bl-balanced-33-family-506.md)), the
targeted `L=72/L=80` searches
([bl-balanced-33-l72-search-506.md](bl-balanced-33-l72-search-506.md),
[bl-balanced-33-l80-search-506.md](bl-balanced-33-l80-search-506.md)), and
the 23struct/full-profile notes
([bl-balanced-23struct-506.md](bl-balanced-23struct-506.md),
[bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)).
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
- `Phi(68,3,3) <= 0.40`, `Phi(72,3,3) > 0.40`, `Phi(80,3,3) > 0.40`.
Imported (family 1, [finite-checked]):
- `B_m = A^m C^m G^m T^m`, `delta=1`, `D(B_m,1)=4`, gives `L-4` balanced
  `(3,3)` realizations per checked `L` (all `(1,0,4)`, max beta
  `0.0477596518 < 0.40`).
Imported (residual map, [proved composition]):
- a non-`SEP*` pair alone is not O1 residual membership; O1 still requires
  `L > L_cp(C,k)` and the residual-menu / singleton-fibre context
  ([bl-balanced-residual-506.md](bl-balanced-residual-506.md)).

## 1. Family W: D=4 (2,2)-cycle base

For `m >= 2`, `L := 4m`, define

`W_m := (A G)^m (C T)^m  in {A,C,G,T}^L`.

Properties (elementary; checked in verifier for `m=2..6,18..60`, and the
D/cycle claims hold by the displayed block structure for all `m>=2`):
`W_m` is balanced (`n_a=L/4=m`) and primitive. For shift `delta=2`,
`D(W_m,2)=mm(W_m, rot_2(W_m))=4`, with the four mismatch positions
`T = {2m-2, 2m-1, 4m-2, 4m-1}` and local `(a[i],b[i])` pattern
`(A,C),(G,T),(C,A),(T,G)` (independent of `m`). The shift-`2` residue-cycle
decomposition is `(2,2)` (one 2-change in the even cycle, one in the odd
cycle), in contrast to `B_m,delta=1` which is a single `(4)` cycle and has
`D(B_m,1)=4`. Also `D(W_m,1)=L`, so `W_m` is far from `B_m`.

The D/shift `(3,3)` realization problem for fixed `(a,delta)=(W_m,2)` is the
finite D/shift decomposition (23struct): `target=D+e1-e2=4`,
`tsize+k_eq_b=4`, `outside=e1-tsize`, feasible `(k,s,D)` in
`{(1,0,4),(2,2,4)}`.

## 2. Family W result (proved for this family, all `m>=2`)

For every `m>=2` (`L=4m>=8`):

- the `(2,2,4)` branch (`tsize=3, k_eq_b=1, outside=0`) is purely local to
  the 4-position `T` pattern: an exhaustive finite check over the
  `C(4,3)*3*2*2 = 48` local assignments gives exactly `8` balanced
  primitive non-rotation `(3,3)` realizations (m-independent; verifier
  confirms the same count for `m=2..6,18..60`, 384 members total).
- the `(1,0,4)` branch (`tsize=2, k_eq_b=2, outside=1`) is
  balance-blocked: for every of the 6 choices of two `T` positions, the
  required composition compensation is either zero (impossible since the
  outside letter differs) or a two-plus/two-minus vector, never a
  single-letter difference `e_x-e_{a[i0]}`. Since every letter occurs
  outside `T` for `m>=2`, this blocks all `m>=2` (finite 6-pair proof;
  verifier confirms zero realizations in the checked range).

Therefore the exhaustive D/shift `(3,3)` realization count for
`(W_m,2)` is exactly `8` for every `m>=2`.

Every checked/constructed member is balanced, primitive, not a rotation of
`W_m`, has profile prefix `(3,3)`, profile sum `3L^2/4`, and feasible
structure `(k,s,D)=(2,2,4)`. The maximum beta over the checked range is
`0.04748572311761881...` (attained at `L=8`); for `L>=72` the maximum in the
checked range is `0.04660299995986618...`, far below `0.40`.

In particular, this explicit `(2,2)`-cycle D=4 family contains no
non-`SEP*` `(3,3)` witness for any `m>=2`.

## 3. Family V: D=6 block-variant base (balance obstruction)

For `m >= 2`, `L := 4m`, define

`V_m := A^m C^{m-1} T G^m T^{m-1} C  in {A,C,G,T}^L`.

Properties (elementary; checked for `m=2..6,18..60`, and the D/pattern
claims hold by the displayed block structure for all `m>=2`): `V_m` is
balanced and primitive. For shift `delta=1`, `D(V_m,1)=6`, with
`T = {m-1,2m-2,2m-1,3m-1,4m-2,4m-1}` and local `(a[i],b[i])` pattern
`(A,C),(C,T),(T,G),(G,T),(T,C),(C,A)` (independent of `m`). This is a
different D=6 block-variant base (not `B_m`).

For `(3,3)` and `D=6`, the 23struct realizer is forced to
`(k,s,D)=(0,0,6)` (`tsize=3, k_eq_b=3, outside=0`): all three mismatches of
`S` from `a` lie in `T` and satisfy `S[i]=b[i]`. This gives exactly 20
candidates, completely determined by the 6-position T pattern.

**Balance obstruction (proved for this family, all `m>=2`):** the
composition shift of every such candidate is
`sum_{i in Teq}(e_{b[i]}-e_{a[i]})`, which depends only on the
m-independent T pattern. An exhaustive finite check over all 20 choices
shows that none is balanced. The verifier confirms this and also confirms
0 balanced realizations in the checked range `m=2..6,18..60`. (The 20
unbalanced candidates do have profile prefix `(3,3)`, profile sum
`3L^2/4`, and structure `(0,0,6)`; only balance fails.)

Thus the D/shift `(3,3)` realizer for `(V_m,1)` is balance-empty for all
`m>=2`.

## 4. Meaning and what this does not claim

Together with family 1 (`B_m,delta=1`, D=4, `(4)` cycle, structure
`(1,0,4)`, `L-4` realizations), this gives three explicit structured
`(3,3)` families at `L>=72` covering different D/cycle/base types:
- `B_m,delta=1`: D=4 `(4)`-cycle, feasible structure `(1,0,4)`, `L-4`
  balanced realizations, all SEP* (finite-checked in family 1).
- `W_m,delta=2`: D=4 `(2,2)`-cycle, feasible structure `(2,2,4)`, exactly 8
  balanced realizations for all `m>=2` (proved for this family), all SEP*.
- `V_m,delta=1`: D=6 block-variant, forced structure `(0,0,6)`,
  balance-obstructed for all `m>=2` (proved for this family).

No non-`SEP*` `(3,3)` witness appears in any of these families.

This is an obstruction/witness-search result inside these explicit families,
not a proof that no balanced `(3,3)` non-`SEP*` pair exists at any `L>=72`.
The Phi upper bound remains uncertified for `L>=72`.

## 5. What this does not claim

- No balanced non-`SEP*` witness for `(3,3)` at `L>=72` (or any `L`).
- No proof that no balanced `(3,3)` non-`SEP*` pair exists at `L>=72`.
- No coverage of other bases/shifts, other D=4/D=5/D=6 bases, or other
  `(e1,e2)` pairs.
- No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No general lower bound, no other noise rates, no Lean-checked statement.

## 6. Evidence / verifier

Verifier:
[verify_506_bl_balanced_33_family2.py](verify_506_bl_balanced_33_family2.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and Phi-uncertified thresholds (`Phi(68,3,3)<=0.40`,
  `Phi(72,3,3)>0.40`, `Phi(80,3,3)>0.40`) and the feasible `(3,3)`
  structure set.
- [B] `W_m` base properties (balanced/primitive, `D(W_m,2)=4`,
  `D(W_m,1)=L`, `(2,2)` cycle decomposition, different from `B_m`) for
  `m=2..6,18,20,25,30,40,50,60`.
- [C] `V_m` base properties (balanced/primitive, `D(V_m,1)=6`, different
  from `B_m`) for the same `m` range.
- [D] exhaustive D/shift `(3,3)` realization for `(W_m,2)` for
  `m=2..6,18..60`: balance, primitivity, non-rotation, profile prefix
  `(3,3)`, profile sum `3L^2/4`, feasible `(k,s,D)` with `D=4`,
  beta `< 0.40`; reports count/shapes/max beta.
- [D2] finite m-independent proofs for `W_m`: `(1,0,4)` branch
  balance-blocked by the 6-pair compensation argument, and `(2,2,4)` local
  balanced count `= 8`.
- [E] `V_m` D=6 balance obstruction: finite m-independent 20-candidate
  composition check (all unbalanced); exhaustive checked-range confirmation
  (0 realizations); representative profile/structure sanity for unbalanced
  candidates.
- [F] explicit `L=72` report.
- [G] mutation guard.

Run:
`python3 -I docs/research/verify_506_bl_balanced_33_family2.py`
prints
`TOTAL=3780 / W_FAMILY_MEMBERS=384 W_MAX_BETA=0.04748572311761881... / V_FAMILY_MEMBERS=0 V_MAX_BETA=0 / W_STRUCTURES={(2, 2, 4): 384} / V_STRUCTURES={} / OK`
and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_33_family2.py --mutate`
prints `MUTATION FAIL (1 bad cases): G: MUT: forced failure` and exits 1.

## References

- [bl-balanced-33-family-506.md](bl-balanced-33-family-506.md)
- [bl-balanced-33-l72-search-506.md](bl-balanced-33-l72-search-506.md)
- [bl-balanced-33-l80-search-506.md](bl-balanced-33-l80-search-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Is there a second explicit balanced `(3,3)` family / witness /
obstruction at `L>=72` using a different `D=4` or `D=6` structured base than
`B_m,delta=1`?

**Result:** Yes, two explicit families (both different from `B_m,delta=1`).
(1) `W_m = (AG)^m (CT)^m`, `delta=2`, `D=4` with `(2,2)` residue-cycle
decomposition: the exhaustive D/shift `(3,3)` realizer is exactly 8 balanced
realizations per `m>=2` (proved for this family by the m-independent local
`T`-pattern: `(2,2,4)` gives 8, `(1,0,4)` is balance-blocked by the 6-pair
single-letter-compensation argument), all structure `(2,2,4)`, max beta
`0.0474857231` (`0.0466030` for `L>=72` in the checked range), no non-`SEP*`
witness. (2) `V_m = A^m C^{m-1} T G^m T^{m-1} C`, `delta=1`, `D=6`
block-variant: the forced `(0,0,6)` D/shift realizer is balance-empty for all
`m>=2` (proved by the m-independent 20-candidate composition check). No
non-`SEP*` `(3,3)` witness in either family. No closure claim.

**Epistemic class:** explicit finite/computational family enumeration with
m-independent finite obstruction proofs (local T-pattern / compensation
checks) and exact-arithmetic beta (Decimal).

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L>=4`, `4|L`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`;
balanced equal-composition pairs.

**Evidence:** [verify_506_bl_balanced_33_family2.py](verify_506_bl_balanced_33_family2.py)
(`TOTAL=3780 / W_FAMILY_MEMBERS=384 W_MAX_BETA=0.04748572311761881... / V_FAMILY_MEMBERS=0 V_MAX_BETA=0 / W_STRUCTURES={(2, 2, 4): 384} / V_STRUCTURES={} / OK`);
`--mutate` fails (`MUTATION FAIL (1 bad cases): G: MUT: forced failure`).

**Failed approaches / limitations:** This covers only the two named
structured bases/shifts (`W_m,delta=2`, `V_m,delta=1`). It does not cover
other D=4/D=5/D=6 bases, other shifts, the missing `(1,1,5)`/other
realizations, or other `(e1,e2)` pairs. The obstruction is family-specific,
not a general balanced-`(3,3)` nonexistence proof.

**Recommended next packet:** (a) give a D=5 or D=6 structured base whose
`(1,1,5)` or `(0,0,6)` D/shift realizer admits balanced realizations (the
`V_m` D=6 block-variant is balance-blocked), and check beta; or (b) attempt a
symbolic characterization of which D=4/D=6 local T-patterns admit balanced
`(3,3)` realizations at all (a small finite-pattern classification).

**Branch:** `research/506-s51-bl-balanced-33-family2-20261229`
**Commit:** (this commit)

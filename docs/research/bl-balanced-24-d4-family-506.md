# `B = L` balanced `(2,4)`: explicit `D=4` `(2,2,4)` family at `L >= 196` (exactly `epsilon = 1/20`)

Status: **small exact research note (explicit balanced `(2,4)` `D=4`
realization family for the `(k,s,D)=(2,2,4)` row, plus finite-checked
profile formula and cross-base obstruction; no non-`SEP*` witness; no
closure claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-d4-family-20261229`, based on
`origin/optimal-noisy`. It complements
[bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md) (explicit
`(1,0,4)` block-boundary family) and
[bl-balanced-24-l196-struct-506.md](bl-balanced-24-l196-struct-506.md)
(`(2,4)` D-window / cycle-partition structure) by giving an explicit
`D=4` family for the other feasible `D=4` row `(2,2,4)`. No leaf label is
changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, `m := L/4`. `S,g in P_L` are primitive circular
length-`L` words with singleton own-length `L`-spectrum fibre, not
rotations of each other. Balanced equal-composition:
`n_a(S)=n_a(g)=L/4` for every `a in {A,C,G,T}`, hence `Q=L^2/4` and
`sum_rho e_rho = 3L^2/4`
([bl-logclose-profile-506.md](bl-logclose-profile-506.md)).
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)`,
`beta(g,S)=sum_rho f^{e_rho}`, `f=(sqrt(57)+1)/30`, `ln(1/f)>=1.255`.
Non-`SEP*` means `beta(g,S) > 0.40`.

For two alignments `rho1!=rho2` with values `e1,e2`, `delta:=rho2-rho1!=0`,
`D_g(delta):=mm(g,rot_delta g)`, `M_i:={j:g[j+rho_i]!=S[j]}`,
`k:=|M_1∩M_2|`, `s:=|{j in M_1∩M_2 : g[j+rho_1]!=g[j+rho_2]}|`,
one has `D_g(delta)=e1+e2-2k+s` (l196-struct §1). [proved]

Imported:
- `(2,4)` D-window: `D_g(delta) in {4,5,6}` and feasible rows
  `(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`
  ([bl-balanced-24-l196-struct-506.md](bl-balanced-24-l196-struct-506.md),
  §1). [proved]
- balanced floor `D_w(h) >= 4` for primitive balanced `w`, `h!=0 (mod L)`
  ([bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)). [proved]
- `L=196` is the first `Phi`-uncertified `(2,4)` length
  (`U_{2,4}(192)=0.397877... <= 0.40 < U_{2,4}(196)=0.404474...`)
  ([bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md),
  [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)).
  [proved arithmetic]
- explicit `(1,0,4)` families exist (block-boundary swap, beta -> 0.094503;
  `g_m` swap, beta -> 0.119064)
  ([bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md),
  [bl-balanced-24-l200-construct-506.md](bl-balanced-24-l200-construct-506.md)).
  [explicit / finite-checked]

## 1. Explicit `D=4` `(2,2,4)` family on the block base [explicit construction]

Let `B_m := A^m C^m G^m T^m` (`m>=2`, `L=4m`), balanced and primitive.
`D(B_m,1)=D(B_m,L-1)=4`, with boundary mismatch positions
`{0,m,2m,3m}` for shift `L-1` (equivalently `-1`): `B_m[p] != B_m[p-1 mod L]`
exactly at block starts.

Define the opposite-block boundary swap
`S^{(2,2,4)}_m := swap(B_m, 0, 2m)` (swap `A_0` at position `0` with
`G_0` at position `2m`). This is a transposition, so `mm(B_m,S^{(2,2,4)}_m)=2`
and `S^{(2,2,4)}_m` is balanced. For `m>=3` it is primitive and not a
rotation of `B_m` (verified for representative `m`, including `49,50`).

**Realizing alignment (delta = L-1).** With `rho1=0`, `rho2=L-1`,
`M_1={0,2m}` and
- `B_m[0]=A != B_m[L-1]=T`, `S^{(2,2,4)}_m[0]=G != B_m[L-1]=T`;
- `B_m[2m]=G != B_m[2m-1]=C`, `S^{(2,2,4)}_m[2m]=A != B_m[2m-1]=C`;
- at the other two `D(B_m,L-1)` boundaries `m,3m`, `S^{(2,2,4)}_m` agrees
  with `B_m`, so they remain mismatches: `C!=A` at `m`, `T!=G` at `3m`;
- at all non-boundary positions `B_m[p]==B_m[p-1]` and
  `S^{(2,2,4)}_m[p]==B_m[p]`.

Therefore `M_2={0,m,2m,3m}`, `e_{L-1}=4`, `k=|M_1∩M_2|=2`,
`s=2` (both common positions have `B_m[j] != B_m[j+L-1]`), and
`D_{B_m}(L-1)=4 = e1+e2-2k+s`. This is exactly the `(k,s,D)=(2,2,4)` row.
[proved by the displayed boundary calculation; finite-checked by the
verifier for the listed `m`]

**Symmetric members.** The same structure is realized by the four
opposite-block boundary swaps
`(i,j,r) in {(0,2m,L-1),(m-1,3m-1,1),(m,3m,L-1),(2m-1,4m-1,1)}`
(`A<->G` and `C<->T` at the two corresponding block boundaries,
with `delta=1` or `L-1`). The verifier checks all four.

## 2. Profile formula and beta bound [finite-checked formula / proved arithmetic bound]

For the checked range `m in {5,...,30} ∪ {40,49,50,60,80,100,120}`
(including `L=196,200`), the profile of `(B_m,S^{(2,2,4)}_m)` is exactly
`(2,4,6,...,4m-4, 4m-2,...,4m-2, 4m,...,4m)`,
with multiplicities `1,1,...,1,m+1,m+1` respectively: `2k` appears once for
`k=1,...,2m-2` and `L-2=4m-2`, `L=4m` each appear `m+1` times (total
`2m-2 + (m+1) + (m+1)=4m=L`). [finite-checked; formula not proved here for
all `m`]

The profile sum is
`sum_{k=1}^{2m-2} 2k + (m+1)(L-2) + (m+1)L = (2m-2)(2m-1) + (m+1)(8m-2) = 12m^2 = 3L^2/4`.

The beta value is
`beta(B_m,S^{(2,2,4)}_m) = sum_{k=1}^{2m-2} f^{2k} + (m+1)f^{4m-2} + (m+1)f^{4m}`.
For `m>=10` this is indistinguishable from the limit at double precision;
for `m=5` the difference is `<10^{-9}` (`0.088402032029...` at `m=5` vs
limit `f^2/(1-f^2) = 0.08840203119848201... < 0.40`).
At `L=196` (`m=49`) the verifier computes
`beta = 0.08840203119848203...` (indistinguishable at double precision
from the limit). Therefore every checked member is SEP* and far below the
non-`SEP*` threshold. [finite-checked evaluation + proved limit arithmetic]

## 3. D=4 row coverage and finite obstruction [finite-checked]

The two feasible `D=4` rows for `(2,4)` are now explicitly realized by
balanced families at `L>=196`:

| row `(k,s,D)` | explicit family (this project) | realizing delta | beta limit |
|---|---|---:|---:|
| `(1,0,4)` | `swap(B_m,m-1,m)` on `B_m` (family2) | `1, L-1` | `0.094503452095...` |
| `(1,0,4)` | `swap(g_m,0,6)` on d2next `g_m` (l200-construct) | `4` | `0.119063541086...` |
| `(2,2,4)` | `swap(B_m,0,2m)` on `B_m` (this note) | `L-1` (symmetrically `1`) | `0.088402031198...` |

All checked members are SEP*.

Exhaustive swap scan over `B_m` for `m=5,10,20,30` (`L=20,40,80,120`):
among balanced-primitive transposition swaps with prefix `(2,4)`, every
hit is `D=4`-only and its row is either `(1,0,4)` or `(2,2,4)`; no
`(1,1,5)` and no `(0,0,6)` hit occurs. The `(2,2,4)` count is `4` in each
checked case (the four symmetric opposite-block boundary swaps), and their
beta equals the formula above. The maximum beta over all `(2,4)` swap hits
on `B_m` is the `(1,0,4)` boundary-swap value (family2), not the
`(2,2,4)` value.

Cross-check on `g_m` for `m=10,20,30,49`: no `(2,2,4)` transposition-swap
`(2,4)` hit was found (all `(2,4)` hits are `(1,0,4)`, `D=4`-only), matching
the l196-struct finite observation.

These are finite observations, not a proof that `(2,2,4)` is impossible on
`g_m` nor that `(1,1,5)/(0,0,6)` is impossible for balanced `(2,4)` pairs
on all bases.

## 4. What this does not claim

- No non-`SEP*` balanced `(2,4)` witness is exhibited.
- No proof that no balanced `(2,4)` non-`SEP*` pair exists at `L>=196`.
- No proof of the profile formula for all `m>=5` (verified for
  representative `m` including `5..30,40,49,50,60,80,100,120`).
- No proof that `(1,1,5)` or `(0,0,6)` cannot realize a balanced `(2,4)`
  transposition for another base or larger `L`.
- No proof that `(2,2,4)` is absent on `g_m` in general.
- No closure of BAL-BL-SEP, O1/O2/O3, C-e2, or milestone 2.
- No general lower bound, no other noise rates, no Lean-checked statement.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_24_d4_family.py](verify_506_bl_balanced_24_d4_family.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and first `Phi`-uncertified `(2,4)` boundary
  (`L=192` certified, `L=196/200` uncertified).
- [B] block-base properties (`B_m` balanced/primitive, `D(B_m,1)=D(B_m,L-1)=4`,
  boundary positions) for selected `m` including `49,50`.
- [C] explicit `(2,2,4)` family for representative `m` including `49,50`:
  primitive, balanced, non-rotation, prefix `(2,4)`, realizing delta has
  `D=4`, `e_delta=4`, `(k,s)=(2,2)`, all four symmetric members.
- [D] exact profile shape/sum/beta formula for `m=5..30,40,49,50,60,80,100,120`.
- [E] exhaustive swap scan over `B_m` for `m=5,10,20,30`: `(2,4)` hits are
  D=4-only with rows `(1,0,4)`/`(2,2,4)` only; four `(2,2,4)` hits with the
  expected formula.
- [F] cross-check: no `(2,2,4)` swap hit on `g_m` for `m=10,20,30,49`.
- [G] D=4 row sanity for the two explicit families (`(1,0,4)` and `(2,2,4)`).

Run:
`python3 -I docs/research/verify_506_bl_balanced_24_d4_family.py`
prints `TOTAL=... / FAILS=0 / OK` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_24_d4_family.py --mutate`
prints `MUTATION FAIL ...` and exits 1.

## References

- [bl-balanced-24-l196-struct-506.md](bl-balanced-24-l196-struct-506.md)
- [bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md)
- [bl-balanced-24-l200-construct-506.md](bl-balanced-24-l200-construct-506.md)
- [bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt an explicit balanced `(2,4)` `D=4` family/witness or
obstruction at `L>=196` (first `Phi`-uncertified range), focusing on the
`D=4` feasible rows.

**Result:** [explicit family + finite-checked formula] Gave an explicit
balanced `(2,4)` `D=4` family for the `(k,s,D)=(2,2,4)` row, complementing
the existing `(1,0,4)` families. Base `B_m=A^m C^m G^m T^m`,
`S^{(2,2,4)}_m = swap(B_m,0,2m)` (opposite-block `A_0<->G_0` boundary
swap), `delta=L-1`, `D_{B_m}(L-1)=4`, `M_1={0,2m} subset M_2={0,m,2m,3m}`,
`(e1,e2)=(2,4)`, `(k,s,D)=(2,2,4)`. The exact profile formula
`(2,4,...,4m-4, (4m-2)^{m+1}, (4m)^{m+1})` and sum `3L^2/4` were verified
for `m=5..30,40,49,50,60,80,100,120` (including `L=196,200`); beta is
`sum_{k=1}^{2m-2} f^{2k} + (m+1)f^{4m-2} + (m+1)f^{4m} -> f^2/(1-f^2)=0.088402031198... < 0.40`,
so all checked members are SEP*. [finite obstruction/observation]
Exhaustive `B_m` swap scans (`m=5,10,20,30`) found only D=4 rows
`(1,0,4)` and `(2,2,4)` among `(2,4)` hits (four symmetric `(2,2,4)` hits
per checked `m`), no `(1,1,5)`/`(0,0,6)`, and no non-`SEP*` witness; the
max beta is the `(1,0,4)` boundary-swap value `0.094503...`. On `g_m`
(`m=10,20,30,49`) no `(2,2,4)` swap hit appears. No non-`SEP*` witness found.

**Epistemic class:** explicit finite-checked construction/family + proved
arithmetic limit/bound + finite search observation. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; balanced equal-composition `B=L` primitive pairs (`4|L`,
`n_a=L/4`); imported `Phi`/floor/D-window facts as cited.

**Evidence:** [verify_506_bl_balanced_24_d4_family.py](verify_506_bl_balanced_24_d4_family.py)
(`python3 -I ...` prints `TOTAL=... / FAILS=0 / OK`); `--mutate` fails.

**Failed approaches / limitations:** This gives a `(2,2,4)` realization
witness, not a non-`SEP*` witness: beta stays near `0.0884` and only 2
alignments are at distance `<=4`. The profile formula and row-coverage
observation are finite-checked, not proved for all `m` / all bases. No
`(1,1,5)` or `(0,0,6)` balanced non-`SEP*` witness was constructed.

**Recommended next packet:** [judgement] either (a) prove the `(2,2,4)`
profile formula and characterize when a balanced transposition realizes
`(2,2,4)` on a 4-block base, or (b) target `(1,1,5)` / `(0,0,6)`
realizations (D=5/6 rows) on non-block / non-swap candidates under the
full-profile and orbit/deficit constraints; keep O1/`L_cp` and non-closure
explicit.

**Branch:** `research/506-s51-bl-balanced-24-d4-family-20261229`
**Commit:** (this commit)

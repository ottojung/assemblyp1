# `B = L` balanced `(2,4)` at `L=208`: targeted `D=4/5/6` search (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit search, no witness
found in range); not Lean-checked; no nonexistence/closure claim.**
Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-l208-search-20261229`, based on
`origin/optimal-noisy`. It does a targeted explicit search at `L=208`
(`m=52`, inside the first `Phi`-uncertified `(2,4)` range `L>=196`) for a
balanced `(2,4)` non-`SEP*` candidate by realizing feasible `D=4/5/6`
constraints. It reports **no non-`SEP*` witness in the searched range** and
makes no nonexistence or closure claim. No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` words (singleton own-length `L`-spectrum fibre,
rotation-primitive), not rotations of each other. Balanced
equal-composition: `n_a(S)=n_a(g)=L/4` for every `a in {A,C,G,T}`.

`mm` is Hamming distance, `rot_rho` cyclic rotation,
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)` sorted profile,
`e1:=e_(1)`, `e2:=e_(2)`. `f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`.
`beta(g,S)=sum_rho f^{e_rho}`. A pair is non-`SEP*` when `beta(g,S)>0.40`.

Imported:
- balanced floor `D_w(h) >= 4` for primitive balanced `w`, `h!=0`
  ([bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)); triangle
  `D_g(delta) <= e1+e2`; intersection formula
  `D_g(delta)=e1+e2-2k+s` ([bl-balanced-23struct-506.md](bl-balanced-23struct-506.md),
  [bl-balanced-24-l196-struct-506.md](bl-balanced-24-l196-struct-506.md)).
  [proved / imported]
- `(2,4)` `Phi`-uncertified range starts at `L=196` and `Phi(L,2,4)`
  increases through the checked range
  ([bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md),
  [bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)).
  [proved arithmetic]
- 4k-shift lower bound `f^2+(m-1)*f^4` crosses `0.40` at `m=49/50`
  (`L=196/200`) ([bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)).
  [proved arithmetic]
- O1/`L_cp` residual-menu obligations remain separate from non-`SEP*`
  ([bl-balanced-residual-506.md](bl-balanced-residual-506.md)). [imported]

## 1. `Phi` / 4k context at `L=208` [proved arithmetic]

For `L=208` (`m=52`), `M=3L^2/4 - e1-e2 = 32442`, `n=206`, `cap=204`,
`total_excess = n*L-M = 10406 = 51*204 + 2`. The `Phi`-extremal
(maximum-beta) integer profile for `(2,4)` is

`(2, 4*52, 206, 208*154)`,
`beta = f^2 + 52*f^4 + f^206 + 154*f^208 = Phi(208,2,4) = 0.4242653143... > 0.40`.

The 4k-only lower bound is

`f^2 + (m-1)*f^4 = f^2 + 51*f^4 = 0.4176683247... > 0.40`.

Thus `L=208` is well inside the `Phi`-uncertified range and the 4k-only
lower bound is already `0.017668...` above the `0.40` threshold (unlike
`L=196`, where it was below). This means a realized 4k-only `(2,4)` prefix
with one distance-2 and 51 distance-4 alignments would already be a
non-`SEP*` witness at `L=208` (realizability still open; this is a
constraint/value fact, not a witness).

Context table:

| `L` | `m` | `f^2+(m-1)*f^4` | `Phi(L,2,4)` |
|---:|---:|---:|---:|
| 196 | 49 | `0.3978773559...` | `0.4044743455...` |
| 200 | 50 | `0.4044743455...` | `0.4110713351...` |
| 204 | 51 | `0.4110713351...` | `0.4176683247...` |
| 208 | 52 | `0.4176683247...` | `0.4242653143...` |

(The numerical near-coincidence `f^2+(m-1)*f^4 ~= Phi(L-4,2,4)` holds to
displayed precision because the extremal tail `f^(L-6)+(L-m-3)*f^(L-4)` is
tiny; they are not identical.)

## 2. Feasible `D=4/5/6` constraints for `(2,4)` [proved]

For `(e1,e2)=(2,4)`, `e1+e2=6`, `k=|M1∩M2|`, `s` common-position
different-letter count, the formula is `D_g(delta)=6-2k+s` and the balanced
floor/triangle force `D in {4,5,6}`. The feasible structures are exactly

- `(k,s,D) = (0,0,6)`: disjoint mismatch sets;
- `(k,s,D) = (1,0,4)`: one common mismatch position, same rotated-`g` letter;
- `(k,s,D) = (1,1,5)`: one common mismatch position, different rotated-`g` letters;
- `(k,s,D) = (2,2,4)`: two common mismatch positions, both different
  rotated-`g` letters.

(Imported/proved in
[bl-balanced-24-l196-struct-506.md](bl-balanced-24-l196-struct-506.md),
[bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md);
rechecked by the verifier.)

## 3. Targeted explicit search at `L=208` [numerical / negative evidence]

All searches are deterministic and use stdlib only (verifier `[D]-[E]`).

### 3a. D-constraint targeted swap search on near-periodic bases

Bases (balanced, primitive, `L=208`):
`g_m = "TGTACGCA" + ("TGCA")^(m-2)` (`m=52`, d2next-family base) and
`S_m = "CGTA" + ("TGCA")^(m-1)`. For both bases, the feasible deltas with
`D_g(delta) in {4,5,6}` are exactly the 51 shifts `delta = 4,8,...,204`,
all with `D=4`; no `D=5` and no `D=6` delta occurs.

For each feasible `D` value and each feasible delta, every single-letter
swap `(p,q)` of the base producing `mm(rot(base,delta), S)=4` (hence a
`(2,4)` prefix candidate with `mm(base,S)=2`) was enumerated and its full
profile/beta checked.

Result:

| `D` | feasible deltas (both bases) | `(2,4)` realizations | non-`SEP*` | best beta |
|---:|---:|---:|---:|---:|
| 4 | 51 per base (4k shifts) | 10200 | 0 | `0.1206710003...` |
| 5 | 0 | 0 | 0 | - |
| 6 | 0 | 0 | 0 | - |

The 10200 `D=4` realizations are all `SEP*` (lonely-close-alignments
regime, max beta `0.120671...`, far below `0.40`). No `D=5` or `D=6` delta
exists on these near-periodic bases.

### 3b. (2,2)-family plus second-swap attempt

Starting from the `(2,2)` base `swap(S_52,0,4)` (profile prefix `(2,2)`
relative to `S_52`), 77 disjoint random second swaps were tested (deterministic
seed): no `(2,4)` realization, no non-`SEP*` witness.

### 3c. Random balanced D-constraint targeted search

Four random balanced primitive bases at `L=208` (deterministic RNG) were
scanned for deltas with `D_B(delta) in {4,5,6}`; for each such delta
(capped) admissible swaps producing distance 4 at that delta were tested.
Result: `deltas(D=4/5/6)=0/0/0`, no `(2,4)` realization, no witness. (For a
random balanced word `D_B(delta)` is typically near `3L/4`, so `D<=6` is
rare; this is a small negative-evidence sample, not exhaustive.)

### 3d. Random balanced pair sampling

120 random balanced primitive non-rotation pairs at `L=208` (deterministic
RNG): no `(2,4)` pair observed, no witness.

**Aggregate:** no non-`SEP*` `(2,4)` witness found in the searched range.

## 4. What this does not claim

- No non-`SEP*` witness found; no claim that none exists at `L=208`.
- No proof that `D=5` or `D=6` is unrealizable for balanced `(2,4)` pairs
  at `L=208` (they are absent on the tested near-periodic/random bases, but
  not ruled out).
- No proof that a 4k-deviation-set `(2,4)` realization is impossible at
  `L=208` (the 4k lower bound is above `0.40`, but no realizing balanced
  primitive pair was found).
- No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No general lower bound on sample complexity.
- No Lean-checked statement.
- The searches are finite/limited and not exhaustive over all balanced pairs.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_24_l208_search.py](verify_506_bl_balanced_24_l208_search.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and `Phi`-uncertified context for `(2,4)` around `L=208`
  (`L=192` certifies, `L>=196` uncertified, monotonicity sanity).
- [B] the proved `(2,4)` feasible `(k,s,D)` table and the
  `D = e1+e2-2k+s` formula on sampled/exhaustive-small balanced primitive
  pairs.
- [C] 4k-family lower bound `f^2+(m-1)*f^4` threshold and the `L=208`
  extremal `Phi` profile / beta identity.
- [D] D-constraint targeted swap search at `L=208` over `g_m` and `S_m` for
  every feasible delta with `D_g(delta) in {4,5,6}` (realizes D=4/5/6
  constraint targets; enumerates all admissible distance-4 swaps per delta).
- [E] `(2,2)`+second-swap attempt, random balanced D-constraint targeted
  search, and random balanced-pair sampling at `L=208`.
- [F] 4k lower-bound / extremal-profile gap sanity at `L=208`.

Run:
`python3 -I docs/research/verify_506_bl_balanced_24_l208_search.py`
prints `OK (620 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_24_l208_search.py --mutate`
prints `MUTATION FAIL (2 bad cases): Phi(208,2,4) treated as certified; witness guard would miss beta=0.41`
and exits 1.

## References

- [bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)
- [bl-balanced-24-l200-construct-506.md](bl-balanced-24-l200-construct-506.md)
- [bl-balanced-24-l196-struct-506.md](bl-balanced-24-l196-struct-506.md)
- [bl-balanced-24-family-506.md](bl-balanced-24-family-506.md)
- [bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Do a targeted explicit search at `L=208` for a balanced
`(2,4)` non-`SEP*` candidate by realizing feasible `D=4/5/6` constraints.
Report witness or no-witness-in-range; do not claim nonexistence/closure.

**Result:** [proved arithmetic] At `L=208` (`m=52`) the `(2,4)` `Phi` upper
bound is `0.4242653143...` and the 4k-only lower bound is
`f^2+51*f^4 = 0.4176683247... > 0.40` (above threshold, unlike `L=196`).
[proved] feasible `(2,4)` structures remain
`(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`. [numerical/negative]
D-constraint targeted swap search on near-periodic `g_m/S_m` at `L=208`:
`D=4` feasible at all 51 4k shifts per base and yields 10200 `(2,4)`
realizations, all `SEP*` (best beta `0.120671...`); `D=5` and `D=6` have no
feasible delta on these bases. Random balanced D-targeted search (4 bases)
found no `D in {4,5,6}` delta and no `(2,4)` realization; `(2,2)`+second-swap
(77 tries) and random balanced-pair sampling (120 pairs) found no `(2,4)`
witness. **No witness in searched range.**

**Epistemic class:** [proved] intersection-structure formula/table;
[proved arithmetic] Phi / 4k-lower-bound values; [numerical] finite
targeted searches. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition primitive
pairs; imported balanced-floor/triangle/Phi/profile facts as cited.

**Evidence:** [verify_506_bl_balanced_24_l208_search.py](verify_506_bl_balanced_24_l208_search.py)
(`OK (620 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** near-periodic D=4 swaps realize
`(2,4)` but only lonely-close-alignments `SEP*` profiles (max beta
`0.120671`); no D=5/6 delta on near-periodic bases; random balanced bases
yielded no D<=6 delta in the small sample. No exhaustive search over all
balanced pairs at `L=208`, no constructive 4k-deviation-set realization for
`(2,4)`, no proof of nonexistence.

**Recommended next packet:** [judgement] attempt an explicit 4k-deviation
construction for `(2,4)` at `L>=200` (where the 4k lower bound is above
`0.40`) by engineering a balanced primitive `g,S` with one distance-2 and
`m-1` distance-4 4k-alignments (D=4 row), or prove a structural obstruction
for that 4k-realization; separately try to construct a balanced base
admitting `D_g(delta) in {5,6}` and test its `(2,4)` swap candidates. If a
non-`SEP*` witness is found, check O1/`L_cp` and residual-menu obligations
explicitly (non-`SEP*` alone is not residual membership).

**Branch:** `research/506-s51-bl-balanced-24-l208-search-20261229`
**Commit:** (this commit)

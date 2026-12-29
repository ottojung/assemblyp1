# `B = L` balanced `(2,3)` transposition follow-up: adjustment constraint and targeted search (exactly `epsilon = 1/20`)

Status: **small exact research note (one proved transposition-adjustment
constraint for the feasible `(2,3)` structures, plus exhaustive/sampled
targeted search; both feasible `(k,s,D)` patterns realized at `L=8,12`;
no non-`SEP*` witness found; not Lean-checked; no milestone 2 closure
claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-23struct-followup-20261229`, based on
`origin/optimal-noisy`. It follows
[bl-balanced-23struct-506.md](bl-balanced-23struct-506.md) (23struct)
and addresses its recommended next packet: attempt a constructive
`(2,3)` family realizing `(k,s,D)=(1,1,4)` or `(0,0,5)`, and test
beta / O1 / residual-menu obligations explicitly. No leaf label is
changed. Scope lock:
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

Imported (23struct, [proved]):
- for `(2,3)`, `D_g(delta)=e1+e2-2k+s` and the only feasible
  intersection structures are `(k,s,D) in {(0,0,5),(1,1,4)}`;
- balanced floor `D_w(h) >= 4` for primitive balanced `w` and `h!=0`;
- triangle `D_g(delta) <= e1+e2`.
Imported (full-profile-polar, [proved arithmetic / finite-checked table]):
- Phi upper bound certifies `beta <= 0.40` for `(2,3)` through `L=56`;
  first Phi-uncertified `(2,3)` length is `L=60`.
Imported (residual map, [proved composition]):
- O1 is the `B=L` contest-residual obstruction of
  [bl-balanced-residual-506.md](bl-balanced-residual-506.md); a non-`SEP*`
  pair alone is not residual membership. O1 still requires
  `L > L_cp(C,k)` and the residual-menu / singleton-fibre context.

## 1. Transposition adjustment constraint for `(2,3)` [proved]

Consider the transposition subclass: `g` is `S` with exactly one
transposition at positions `i!=j`, `S[i]!=S[j]`, so `e_0 = mm(g,S)=2`.
(Every balanced pair with some alignment at distance 2 is of this form up
to rotation of `g`.)

For a shift `delta != 0`, let `D_S(delta)=mm(S,rot_delta S) >= 4` (balanced
floor, `S` primitive). Writing `p_i := (i-delta) mod L`,
`p_j := (j-delta) mod L`, and
`d(p) := [g[(p+delta)%L] != S[p]] - [S[(p+delta)%L] != S[p]] in {-1,0,1}`,
we have
`e_delta = D_S(delta) + d(p_i) + d(p_j)`,
because `rot_delta g` differs from `rot_delta S` only at `p_i,p_j`.

Since `d(p_i)+d(p_j) >= -2` and `D_S(delta) >= 4`, we get `e_delta >= 2`.
The cases relevant to a `(2,3)` profile are:

- `e_delta == 2` iff `D_S(delta)=4` and `(d(p_i),d(p_j)) = (-1,-1)`.
- `e_delta == 3` iff `(D_S(delta), d(p_i),d(p_j))` is `(4,-1,0)`,
  `(4,0,-1)`, or `(5,-1,-1)`.

Therefore a transposition pair has profile prefix `(2,3)` (i.e. `e_0=2`,
no other alignment at distance `<=2`, and some alignment at distance `3`)
exactly when no `delta!=0` realizes the `(4,-1,-1)` case and some
`delta!=0` realizes one of the three `e_delta==3` cases. In particular the
witnessing shift must have `D_S(delta) in {4,5}`. (This is consistent with
the 23struct `D_g(delta) in {4,5}` conclusion; here it is a stronger
source-side constraint on the base word `S` for the transposition subclass.)

## 2. Exhaustive/sampled targeted transposition search [numerical / finite]

Verifier:
[verify_506_bl_balanced_23followup.py](verify_506_bl_balanced_23followup.py)
(stdlib only, deterministic; `--mutate` exits 1).

### 2a. Exhaustive `L=8`

Over all canonical balanced primitive `S` (30 classes) and all
transpositions, the search finds 192 balanced primitive non-rotation
transposition pairs with profile prefix `(2,3)`. Their
23struct structures are

- `(k,s,D) = (0,0,5)`: 96 pairs;
- `(k,s,D) = (1,1,4)`: 96 pairs.

Thus both feasible `(2,3)` structures from 23struct are realized already at
`L=8` in the transposition subclass. All 192 have beta
`= 0.1054506118 < 0.40` (and `L=8` is far below the first
Phi-uncertified `(2,3)` length `L=60`).

### 2b. Sampled larger `L`

Deterministic sampled transposition search (random balanced primitive `S`,
all transpositions of `S` screened by the Section 1 adjustment condition):

| `L` | sampled primitive `S` | `(2,3)` hits | structures |
|---:|---:|---:|---|
| 12 | 120 | 2 | `(1,1,4)`, `(0,0,5)` |
| 16 | 60 | 0 | — |
| 20 | 60 | 0 | — |
| 60 | 20 | 0 | — |
| 72 | 15 | 0 | — |

The `L=12` hits in this sampled range include both feasible structures
(`(1,1,4)` and `(0,0,5)`) and have beta `< 0.40` (consistent with Phi
certification through `L=56`). No hit at any sampled `L` is non-`SEP*`.

This is **negative evidence only** for a non-`SEP*` witness. It does not
prove absence of a `(2,3)` transposition non-`SEP*` pair at `L>=60`, and it
does not cover non-transposition distance-2 realizations (where `g` differs
from some rotation of `S` by 2 positions in a non-transposition pattern is
impossible for equal composition? no: distance 2 with equal composition is
exactly a transposition). It also does not cover `(2,3)` pairs whose
distance-2 alignment is not obtained by a single transposition from the
same `S` representative in a different way — but up to rotating `g`,
distance 2 with preserved composition is a transposition.

## 3. O1 / residual-menu obligations (explicit) [proved composition]

For any `(2,3)` pair found above:

- `beta < 0.40`, so it is **not** a non-`SEP*` witness.
- Therefore it cannot satisfy the O1 residual necessary condition
  `beta(g,S) > 0.40`.
- Even a hypothetical future non-`SEP*` `(2,3)` pair would still need to be
  checked against the full O1/residual-menu obligations from
  [bl-balanced-residual-506.md](bl-balanced-residual-506.md): `B=L`,
  balanced equal composition, primitive singleton own-length `L`-spectrum
  fibre, non-rotation, `L > L_cp(C,k)`, and the residual-menu context.
  Non-`SEP*` alone is not residual membership.

## 4. What this does not claim

- No non-`SEP*` balanced `(2,3)` witness.
- No proof that no balanced `(2,3)` non-`SEP*` pair exists at `L>=60`.
- No C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No general lower bound, no other noise rates, no Lean-checked statement.
- The sampled searches are finite negative evidence only.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_23followup.py](verify_506_bl_balanced_23followup.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and the 23struct `(2,3)/(3,3)` feasible tables and Phi
  thresholds.
- [B] exhaustive `L=8` canonical transposition search: every `(2,3)` hit
  has structure in `{(0,0,5),(1,1,4)}`, satisfies the formula, is balanced
  primitive non-rotation, and has `beta <= 0.40`.
- [C] sampled larger-`L` transposition search (screened by the Section 1
  adjustment condition, then fully profiled).
- [D] the Section 1 adjustment-case enumeration (`e_delta==3` iff
  `(4,-1,0)/(4,0,-1)/(5,-1,-1)`; `e_delta==2` iff `(4,-1,-1)`).
- [E] pinned `m=39` `(2,2)` witness consistency (regression).

Run:
`python3 -I docs/research/verify_506_bl_balanced_23followup.py`
prints `OK (450 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23followup.py --mutate`
prints `MUTATION FAIL (1 bad cases): wrong D_S adjustment accepted` and
exits 1.

## References

- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-23struct-506-audit.md](bl-balanced-23struct-506-audit.md)
- [bl-balanced-23next-506.md](bl-balanced-23next-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Can the 23struct follow-up construct a balanced `(2,3)`
non-`SEP*` transposition family realizing `(k,s,D)=(1,1,4)` or `(0,0,5)`,
and what O1/residual-menu obligations remain?

**Result:** [proved] For a transposition `g` of a primitive balanced `S`,
`e_delta = D_S(delta) + d(p_i)+d(p_j)` with `D_S(delta)>=4`; hence
`e_delta==3` occurs only for `(D_S,d1,d2) in {(4,-1,0),(4,0,-1),(5,-1,-1)}`
and `e_delta==2` only for `(4,-1,-1)`, so a `(2,3)` transposition witness
requires a witnessing shift with `D_S(delta) in {4,5}` and no
`(4,-1,-1)` collision. [numerical/finite] Exhaustive `L=8` transposition
search finds 192 `(2,3)` balanced primitive non-rotation pairs, realizing
both feasible structures (`(0,0,5)`:96, `(1,1,4)`:96), all
`beta=0.1054506118 < 0.40`. Sampled searches at `L=12,16,20,60,72` find 2
hits at `L=12` (both structures, max beta `0.1050665856`) and none at
`L>=16` in the sampled range. No non-`SEP*` `(2,3)` witness found.
[proved composition] Any such non-`SEP*` witness would still need the full
O1/residual-menu obligations (`L > L_cp(C,k)`, singleton-fibre/residual
context); non-`SEP*` alone is not residual membership.

**Epistemic class:** proved combinatorial adjustment constraint + finite
exhaustive/sampled search evidence. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L>=4`, `4|L`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`;
branching allowed; balanced equal-composition pairs.

**Evidence:** [verify_506_bl_balanced_23followup.py](verify_506_bl_balanced_23followup.py)
(`OK (450 checks)`); `--mutate` fails (`MUTATION FAIL (1 bad cases): wrong D_S adjustment accepted`).

**Failed approaches:** the 23struct narrow single-swap window/random search
reported no `(2,3)` pair; exhaustive `L=8` transposition search shows
`(2,3)` pairs do exist at small `L` (both feasible structures), but all are
far below the non-`SEP*` threshold and the Phi bound already certifies
`L<=56`.

**Recommended next packet:** Either (a) push the transposition search to
`L>=60` with a faster D_S-screened implementation over more sampled `S` and
record any `(2,3)` hit's full O1 obligations (especially whether
`beta>0.40` is even possible given Phi is uncertified only as an upper
bound), or (b) attempt a non-transposition constructive family for
`(3,3)` / larger-`e2` where Phi is weaker, while keeping the O1 residual
obligations explicit.

**Branch:** `research/506-s51-bl-balanced-23struct-followup-20261229`
**Commit:** (this commit)

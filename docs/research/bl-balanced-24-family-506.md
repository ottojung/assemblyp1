# `B = L` balanced `(2,4)` attempt near the first Phi-uncertified range (exactly `epsilon = 1/20`)

Status: **small exact research note (proved Phi boundary + proved ideal
4k-pattern threshold + proved S_m-transposition obstruction for the natural
family + finite search sanity); not Lean-checked; no witness; no milestone 2
closure claim.** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-family-20261229`, based on
`origin/optimal-noisy`. It targets the full-profile-polar remaining candidate
`(e1,e2)=(2,4)`, whose full-profile upper bound first becomes Phi-uncertified
at `L=196`. No leaf label is changed. Scope lock:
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
- full-profile polarization sandwich and candidate table
  ([bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)):
  `Phi` certifies `SEP*` for a feasible `(e1,e2)` when
  `f^{e1}+f^{e2}+Phi(L,e1,e2) <= 0.40`; the first `Phi`-uncertified
  `(2,4)` length is `L=196`.
- balanced floor `D_w(h) >= 4` for primitive balanced `w` and `h!=0 (mod L)`,
  and the `(2,2)` `D=4` / explicit-family facts
  ([bl-balanced-d2next-506.md](bl-balanced-d2next-506.md),
  [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)).
- `e1=2` for balanced equal-composition words means the closest alignment is a
  single transposition: Hamming distance 2 between equal-composition words is
  exactly a two-position swap (R-BBFP-1 / composition argument).

## 1. Phi boundary and ideal 4k-pattern threshold [proved arithmetic]

For `(e1,e2)=(2,4)` the full-profile upper bound is
`U_24(L) := f^2 + f^4 + Phi(L,2,4)` (formula in
[bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)).
Exact/decimal check:
- `L=192` (`m=48`): `U_24(192)=0.39787735586995354 <= 0.40` (Phi-certified).
- `L=196` (`m=49`): `U_24(196)=0.4044743454859817  > 0.40` (first
  Phi-uncertified).
- `L=200` (`m=50`): `U_24(200)=0.4110713351020099  > 0.40`.

The idealized 4k-pattern lower bound for a putative `(2,4)` family
(one alignment at 2 and the remaining `m-1` period-4k alignments at 4,
all other terms nonnegative) is
`B_24^ideal(m) := f^2 + (m-1) f^4`.
This is strictly increasing in `m` and
- `B_24^ideal(49)=f^2+48 f^4 = 0.39787735586995354 < 0.40` (`L=196`),
- `B_24^ideal(50)=f^2+49 f^4 = 0.4044743454859817  > 0.40` (`L=200`).

Thus `L=196` is Phi-uncertified by the upper bound but is a near-miss for the
ideal 4k-pattern: even a perfect `(2,4)` 4k-pattern would need an additional
`> 0.00212264413004646` from non-4k alignments to exceed `0.40` at `L=196`.
At `L=200` the ideal 4k-pattern alone would already cross `0.40`.
[proved arithmetic; no witness]

## 2. S_m-transposition obstruction [proved]

Let `P_m := ("TGCA")^m`, `S_m := "CGTA" + ("TGCA")^(m-1)`, `m>=2`, `L=4m`.
As in [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md),
`Delta(S_m)={0,2}` relative to `P_m`, and `S_m` is balanced.

Consider a transposition `g := swap(S_m,0,t)` with `S_m[t] != S_m[0]`.
The values `S_m[t]` in `{A,C,G,T}\{C}` occur at `t=2,4k` (`T`),
`t=4k+1` (`G`), and `t=4k+3` (`A`) for `k>=0` (and `t>=1`). The proof below
handles the `S_m[t]=='T'` case (the one producing a two-point deviation set
relative to `P_m`); the `A/G` swaps are not covered.

For `S_m[t]=='T'`, the possible `t` are exactly
`t=2` and `t=4k` for `k=1,...,m-1` (because `S_m[2]='T'` and, for `t>=4`,
`S_m[t]=P_m[t]='T'` iff `t mod 4 == 0`).

- `t=2`: `g = ("TGCA")^m = P_m`, which has period 4 and is not primitive for
  `m>=2`. Excluded.
- `t=4k`, `k>=1`: `P_m[t]='T'` and `S_m[t]='T'`, so
  `g[0]=S_m[t]='T'=P_m[0]` (the deviation at 0 is removed) and
  `g[t]=S_m[0]='C' != P_m[t]='T'` (a deviation is created at `t`), while
  `g[2]=S_m[2]='T'` remains deviated. Hence `Delta(g)={2,t}={2,4k}`.

For this `g`, the 4k-shift deviation sets are
`A_j := { (2-4j) mod L, (4k-4j) mod L }` and `B := {0,2}`.
At `j=k` (`j mod m`), `A_k` contains `(4k-4k) mod L = 0`, so `A_k ∩ B` contains
`0`. Moreover `rot_{4k}(g)[0]=g[4k]=C` and `S_m[0]=C`, so the intersection at 0
contributes 0 Hamming distance. The symmetric-difference count gives
`e_{4k}=|A_k △ B|=2` (the same calculation as Proposition 2 of
[bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md), with the
role of the `k=1` shift played by `k=t/4`).

Therefore every primitive transposition of `S_m` at `(0,t)` with
`S_m[t]=='T'` lies in the `(2,2)` 4k-pattern family (it has some 4k-shift at
distance 2), not in a `(2,4)` family. In particular this natural
S_m-transposition branch (the `T`-partner / two-point-deviation case) does
not produce a `(2,4)` witness. The `A/G` partner cases are not proved here.
[proved for the T-partner case; family-specific obstruction]

## 3. Explicit (2,4) witnesses and finite search [numerical]

**Explicit realizability (witnesses exist).** Balanced primitive transposition
pairs with `(e1,e2)=(2,4)` do exist. Explicit witnesses found by deterministic
search (seed recorded in verifier) include:

- `L=20`: `S=TGCATGCATGCATACGTACG`, `g=TGCATGCATGCATGCGTACA` (swap positions
  giving a transposition of `S`), profile
  `[2,4,4,6,6,14,14,14,18,18,20,20,20,20,20,20,20,20,20,20]`,
  `beta = 0.09548754338116898 < 0.40`.
- `L=196` (first Phi-uncertified `(2,4)` length):
  `S=TGGATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATCCATGCATGCA`,
  `g=TGGATGCATGCATGCATGCATGCATGCATGCATGCATCCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGGATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATGCATCCATGCATGCA`,
  profile prefix `[2,4,4,6,6,6,6,6,...]` (distance-2 at shift 0, distance-4 at
  shifts 48 and 120), `beta = 0.11906354108577644 < 0.40`.
- `L=200`: profile prefix `[2,4,4,6,6,6,6,6,...]` (distance-2 at shift 0,
  distance-4 at shifts 76 and 120), `beta = 0.11959936081519205 < 0.40`.

These are SEP* witnesses (far below 0.40); they are not non-`SEP*`.

**Finite search (no non-SEP* witness found).** A deterministic structured search
(stdlib only, fixed seed; reproduced by the verifier) was run:
- random balanced primitive `S`, random transpositions `g=swap(S,i,j)`,
  full profile check for `(e1,e2)=(2,4)` and `beta>0.40`, over
  `L in {20,40,60,80,100}` (2000 trials each).
- 4k-filtered near-4-periodic search at `L=200` (`m=50`): perturbations of
  `P_50`, random transpositions, first filtered by the 4k condition
  (`e_0==2` and `e_{4k}>=4` for `k>=1`), then full profile.

Result: no balanced primitive non-rotation pair with `(e1,e2)=(2,4)` and
`beta>0.40` was found. The 4k-filtered `L=200` hits included realizable
`(2,4)` profiles (e.g. `[2,4,4,6,...]`) but all were SEP* (`beta <= 0.12` in
the checked sample), while many other 4k-filtered hits had `e2>=10` and
`beta` near `f^2`. This is finite evidence only; it does not rule out a
non-`SEP*` `(2,4)` witness.

## 4. What this does not claim

- No explicit balanced `(2,4)` non-`SEP*` witness is constructed (the explicit
  witnesses found are SEP*, with beta far below 0.40).
- No proof that no balanced `(2,4)` non-`SEP*` pair exists (the obstruction is
  family-specific, and the search is finite).
- No proof of the ideal 4k-pattern's realizability as a `(2,4)` profile
  (it is used only as a lower-bound threshold calculation).
- No O1 / `L_cp` / residual-membership claim; non-`SEP*` alone is not
  residual membership.
- No general lower bound, no closure claim for milestone 2.
- No Lean-checked statement.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_24_family.py](verify_506_bl_balanced_24_family.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and Phi boundary values for `(2,4)` at `L=192,196,200`.
- [B] ideal 4k-pattern lower bound `f^2+(m-1)*f^4` and threshold
  (`m=49` below, `m=50` above 0.40).
- [C] S_m-transposition obstruction: for `m=2..80`, the only `t` with
  `S_m[t]==S_m[0]` are `2,4,...,4(m-1)`, `t=2` gives non-primitive `P_m`,
  and every `t=4k` gives `Delta(g)={2,4k}` and `e_{4k}=2`.
- [D] finite targeted search (small `L`, deterministic seed) finds no
  `(2,4)` non-`SEP*` witness in the checked range.

Run:
`python3 -I docs/research/verify_506_bl_balanced_24_family.py`
prints `OK (...)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_24_family.py --mutate`
prints `MUTATION FAIL ...` and exits 1.

## References

- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)
- [bl-balanced-d2-obstruction-506.md](bl-balanced-d2-obstruction-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt an explicit balanced `(2,4)` family/witness construction
(or a structural obstruction) near the first Phi-uncertified range `L>=196`.

**Result:** [proved arithmetic] `(2,4)` is first Phi-uncertified at `L=196`
(`U_24(196)=0.404474345...>0.40`, while `U_24(192)<=0.40`); the ideal
4k-pattern lower bound `f^2+(m-1)f^4` is `0.397877...<0.40` at `L=196`
and `0.404474...>0.40` at `L=200`, so `L=196` is a near-miss for the ideal
pattern. [proved, family-specific] For the natural `S_m` transposition family,
every primitive swap `swap(S_m,0,4k)` yields a second 4k-alignment at distance
2 (hence `(2,2)`, not `(2,4)`); `t=2` is non-primitive. [numerical] Explicit
balanced primitive `(2,4)` SEP* witnesses exist (including at `L=196`:
profile prefix `[2,4,4,6,6,6,6,6,...]`, `beta=0.11906354108577644`; and
`L=200`: `beta=0.11959936081519205`). Targeted structured search found no
balanced primitive `(2,4)` non-`SEP*` witness in checked ranges. No non-`SEP*`
`(2,4)` witness constructed.

**Epistemic class:** proved arithmetic + proved family-specific obstruction +
finite search evidence. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; balanced equal-composition `B=L` primitive pairs (`4|L`,
`n_a=L/4`, `sum e_rho=3L^2/4`); `e1=2` transposition structure.

**Evidence:** [verify_506_bl_balanced_24_family.py](verify_506_bl_balanced_24_family.py)
(`OK ...`); `--mutate` fails.

**Failed approaches / judgement:** random transpositions of random balanced
words do not produce (2,4) (other alignments ~3L/4); the S_m near-periodic base
forces a second 4k distance-2 alignment for every primitive transposition.
No general obstruction proved.

**Recommended next packet:** [judgement] either (a) prove a general
transposition obstruction showing that a balanced primitive transposition with
`e_2>=4` cannot have enough 4k-alignments at distance 4 to make
`beta>0.40` near `L>=196`, or (b) construct a non-S_m near-periodic balanced
`(2,4)` witness (if one exists) by solving the 4k-deviation constraints
directly rather than random search.

**Branch:** `research/506-s51-bl-balanced-24-family-20261229`
**Commit:** (this commit)

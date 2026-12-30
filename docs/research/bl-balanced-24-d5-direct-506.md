# `B = L` balanced `(2,4)`: direct `D=5` / `(1,1,5)` structural search at `L >= 196` (exactly `epsilon = 1/20`)

Status: **small exact research note (direct `D=5` `(k,s,D)=(1,1,5)` structural
characterization and search at `L=196,200`, plus small-`m` count-obstruction
checks and an `L=12` sanity witness; no non-`SEP*` `(2,4)` witness in range; not
Lean-checked; no nonexistence/closure claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-d5-direct-20261229`, based on
`origin/optimal-noisy`. It follows the balanced `(2,4)` family2/l200 notes by
attempting the analogous direct search for the `D=5` feasible structure
`(k,s,D)=(1,1,5)` (one shared mismatch position with different rotated-`g`
letters) in the first `Phi`-uncertified range `L>=196`. No leaf label is
changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` balanced equal-composition words (singleton own-length
`L`-spectrum fibre, rotation-primitive), not rotations of each other.
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)`, `e1:=e_(1), e2:=e_(2)`.
`D_g(delta) := mm(g,rot_delta g)`. `f=(sqrt(57)+1)/30`,
`beta(g,S)=sum_rho f^{e_rho}`. Non-`SEP*` means `beta(g,S) > 0.40`.

Imported (23struct, [proved]):
`D_g(delta)=e1+e2-2k+s` with `k=|M1∩M2|`, `s` the number of common mismatch
positions where the two rotated-`g` letters differ.

Imported (l200-search / family2 context, [proved arithmetic]):
for `(2,4)`, `e1+e2=6`, balanced floor `D>=4`, triangle `D<=6`, so feasible
`(k,s,D) in {(0,0,6),(1,1,5),(1,0,4),(2,2,4)}`. The `(2,4)` full-profile upper
bound is first `Phi`-uncertified at `L=196`
(`U_{2,4}(192)=0.397877... <= 0.40 < 0.404474... = U_{2,4}(196)`).

## 1. Direct `(1,1,5)` characterization [proved algebra, used by search]

Fix alignments `rho1=0`, `rho2=delta`, `delta != 0`. Let
`C_delta := {p : g[p] != g[(p+delta) mod L]}` be the change set,
`|C_delta| = D_g(delta)`.

A balanced `(2,4)` candidate with structure `(k,s,D)=(1,1,5)` is exactly:
- `D_g(delta)=5` (so `C_delta` has size 5);
- a 2-swap `S = swap(g,p,q)` with `{p,q} subset C_delta` and `g[p]!=g[q]`
  (so `e_0=2`, balanced);
- exactly one cross-match among the two swapped positions:
  `ind_p + ind_q = 1`, where `ind_p := [g[(p+delta) mod L] != g[q]]`,
  `ind_q := [g[(q+delta) mod L] != g[p]]`.

*Derivation.* For the 2-swap, positions outside `{p,q}` contribute
`[r in C_delta]` to `e_delta`, so
`e_delta = |C_delta \\ {p,q}| + ind_p + ind_q = (D-2) + ind_p + ind_q`
(assuming `{p,q} subset C_delta`). With `D=5` this is 4 iff `ind_p+ind_q=1`.
Conversely `ind_p+ind_q=1` and `{p,q} subset C_delta` force one swapped
position to lie in `M1∩M2∩C_delta` (giving `k=1,s=1`) and the other to be a
cross-match outside `M2`, hence `D=6-2*1+1=5` and `e_delta=4`. The condition
`{p,q} subset C_delta` is forced for this structure: the non-`M2` swapped
position is cross-matched and therefore in `C_delta` (since `g[p]!=g[q]`), and
the common `M1∩M2` position has `s=1` hence is in `C_delta`. QED. ∎

(The `(0,0,6)` structure is the disjoint-block analogue with `D=6` and two
cross-matches; it is not the target of this D=5 packet.)

## 2. `L=196, delta=4` (`d=4,m=49`) D=5 count obstruction [proved count]

At `L=196, delta=4, d=gcd(196,4)=4, m=49`, the balanced `D=5` partitions are
`(5)` and `(3,2)`. Write `c_a` for the number of constant cycles with letter
`a`; `sum c_a = d-t` for `t` nonconstant cycles and
`r_a = L/4 - c_a*m = 49 - 49*c_a in {0,49}`.

- `(5)`: `sum c_a=3`, so `(r_a)` is a permutation of `(0,0,0,49)`; the
  nonconstant cycle would be constant. Impossible.
- `(3,2)`: `sum c_a=2`, so `(r_a)` is a permutation of `(0,0,49,49)`. The two
  constant cycles consume two letters completely; the 2-change and 3-change
  nonconstant cycles must use only the remaining two letters. A 3-change cycle
  requires 3 distinct run letters in cyclic order, impossible on a 2-letter
  set. [proved count / boundary-letter argument; the 3-change
  boundary-letter fact is sanity-checked exhaustively for `m'=3..7` by the
  verifier.]

Thus `D_g(4)=5` is balance-impossible for `L=196,delta=4`.

## 3. Small-`m` D=5 cycle-construction check at `L=196` [exhaustive over cycle lists, m<=7]

For deltas with `m=L/gcd(L,delta) in {2,4,7}` (i.e. `d in {98,49,28}`), an
exhaustive cycle-list construction/enumeration (all length-`m` cycles with the
required change count, all constant-cycle assignments compatible with the
balance count) found `0` balanced realizations and therefore `0` `(1,1,5)`
`(2,4)` candidates. This matches the count obstructions: `m=2` cannot realize a
3- or 5-change cycle; `m=4` cannot realize a 5-change cycle and the `(3,2)`
count/letter constraint is infeasible; `m=7` forces a 3-change cycle to need a
third letter unavailable under the `(3,2)` count constraint (and makes `(5)`
count-infeasible). [exhaustive over cycle lists for these `m`]

## 4. Random D=5 search at `L=196,200` [numerical]

Deterministic random balanced-primitive searches (all deltas, all 2-swaps in
`C_delta` for every `D_g(delta)=5` hit):

- `L=196` (first `Phi`-uncertified `(2,4)` length): 2000 random balanced
  primitive `g`'s, seed 5061961. `0` `D=5` hits, `0` candidates, `0` non-`SEP*`.
- `L=200`: 1000 random balanced primitive `g`'s, seed 5062001. `0` `D=5` hits,
  `0` candidates, `0` non-`SEP*`.

[numerical, sampled]

## 5. Sanity witness at `L=12` [finite exhaustive]

Exhaustive balanced-word search at `L=12` found a realizable `(1,1,5)` `(2,4)`
candidate (sanity that the characterization is realizable):
`g = AAACCCGGTTTG`, `S = swap(g,2,5) = AACCCAGGTTTG`, `delta=1`,
`D_g(1)=5`, `C_delta={0,2,5,8,11}`, `ind_p=0, ind_q=1`, profile
`[2,4,7,8,10,10,11,11,11,11,11,12]`, `beta = 0.0880274635... <= 0.40` (`SEP*`).
[finite exhaustive sanity]

## 6. What this does not claim

- No nonexistence claim for balanced `(2,4)` non-`SEP*` pairs at `L>=196`.
- No exhaustive coverage of all D=5 realizations at `L>=196` (small-`m` deltas
  at `L=196` are exhaustive over cycle lists; larger-`m` deltas and the random
  searches are sampled). In particular `d=1` (`m=196`) and `d=2` (`m=98`)
  cycle constructions are not exhaustively enumerated.
- No claim for other feasible `(2,4)` structures `(0,0,6),(1,0,4),(2,2,4)`, no
  C-e2 / BAL-BL-SEP / O1 / residual-menu / milestone-2 closure claim.
- No general lower bound, no other noise rates, no Lean-checked statement.
- A found witness would still require O1/`L_cp` and residual-menu obligations
  before any residual-membership claim.

## 7. Evidence / verifier

Verifier:
[verify_506_bl_balanced_24_d5_direct.py](verify_506_bl_balanced_24_d5_direct.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and `(2,4)` feasible `(k,s,D)` table / Phi threshold
  (`L=192` certified, `L=196/200` uncertified).
- [B] `(1,1,5)` e-delta formula and structure implication on random balanced
  D=5 hits (small `L`).
- [C] `L=196, delta=4, d=4, m=49` D=5 balance obstruction (`(5)` and `(3,2)`
  count/boundary-letter argument, plus small-`m` 3-change sanity).
- [G] exhaustive `L=12` sanity witness.
- [F] exhaustive-cycle D=5 construction for small-`m` deltas at `L=196`
  (`m=2,4,7`).
- [D] random balanced-primitive D=5 any-delta search at `L=196` (2000 g's).
- [E] random balanced-primitive D=5 any-delta search at `L=200` (1000 g's).

Run:
`python3 -I docs/research/verify_506_bl_balanced_24_d5_direct.py`
prints `OK (28881 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_24_d5_direct.py --mutate`
prints `FAIL: mutated sentinel (forced failure)` and exits 1.

## References

- [bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)
- [bl-balanced-24-l200-construct-506.md](bl-balanced-24-l200-construct-506.md)
- [bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md)
- [bl-balanced-24-family-506.md](bl-balanced-24-family-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-23-d5-direct-506.md](bl-balanced-23-d5-direct-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a direct D=5 construction/search for balanced `(2,4)` at
`L>=196` (first `Phi`-uncertified range), using the feasible-structure
characterization. No closure claim.

**Result:** No non-`SEP*` `(2,4)` witness in range. The D=5 feasible structure
for `(2,4)` is `(k,s,D)=(1,1,5)` (one shared mismatch position, different
rotated-`g` letters), with the concrete cross-match characterization
`D_g(delta)=5`, `{p,q} subset C_delta`, `ind_p+ind_q=1`, which forces
`(e_0,e_delta)=(2,4)`. At `L=196` (`d=4,m=49,delta=4`) D=5 is
balance-impossible by the same constant-cycle count / 3-change boundary-letter
argument as the `(2,3)` note. Exhaustive small-`m` cycle-list construction for
`L=196`, `m in {2,4,7}` gave 0 balanced D=5 realizations. Random any-delta D=5
searches gave 0 D=5 hits / 0 candidates at `L=196` (2000 g's) and `L=200`
(1000 g's). An exhaustive `L=12` sanity search found a realizable `(1,1,5)`
`(2,4)` candidate (`beta ~ 0.088027`, SEP*). [proved count/argument for
delta=4 obstruction and (1,1,5) formula; exhaustive/sampled search otherwise]

**Epistemic class:** proved balance-count/boundary-letter obstruction for the
`L=196,delta=4` D=5 case; proved algebraic `(1,1,5)` characterization; finite
explicit/sampled search for D=5 realizations and cross-match candidates. Not
Lean-checked. No nonexistence/closure.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L>=196` for the target range (L=12 used only as sanity);
balanced equal-composition primitive pairs; 23struct D-window/intersection
formulas.

**Evidence:** [verify_506_bl_balanced_24_d5_direct.py](verify_506_bl_balanced_24_d5_direct.py)
(`python3 -I ...` prints `OK (28881 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** random D=5 hits were absent in the
sampled `L=196/200` ranges (2000/1000 g's). Not attempted: exhaustive D=5
cycle construction for larger `m` (especially `d=1,m=196` and `d=2,m=98`),
larger random budget, or any proof that no non-`SEP*` `(1,1,5)` candidate
exists at `L>=196`.

**Recommended next packet:** [judgement] (a) sample/construct D=5 realizations
for `L=196` at count-feasible deltas (especially `d=1,m=196` partition `(5)`
and `d=2,m=98` partition `(3,2)`) and test whether any `(1,1,5)` cross-match
gives a non-`SEP*` `(2,4)` profile; (b) if still no witness, attempt an
algebraic/profile obstruction for the `(1,1,5)` cross-match under balanced
full-profile constraints (the only observed realizable `(1,1,5)` example here
was far SEP*).

**Branch:** `research/506-s51-bl-balanced-24-d5-direct-20261229`
**Commit:** (this commit)

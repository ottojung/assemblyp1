# `B = L` balanced `(2,3)`: direct `D=5` `(k,s,D)=(0,0,5)` construction/search at `L>=60` (exactly `epsilon = 1/20`)

Status: **small exact research note (direct `D=5` / `(0,0,5)` structural
search at `L=60` and sampled `L=72`; realizable `(0,0,5)` `(2,3)` candidates
found at `L=60, delta=5` but all observed `SEP*` with `beta ~ 0.105`; no
non-`SEP*` witness in range; not Lean-checked; no nonexistence/closure
claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-23-d5-direct-20261229`, based on
`origin/optimal-noisy`. It follows the 23l60/D4-direct recommendation by
attempting the analogous direct search for the `D=5` feasible structure
`(k,s,D)=(0,0,5)` (disjoint 2- and 3-mismatch blocks at the same shift).
No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 60`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` balanced equal-composition words (singleton own-length
`L`-spectrum fibre, rotation-primitive), not rotations of each other.
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)`, `e1:=e_(1), e2:=e_(2)`.
`D_g(delta) := mm(g,rot_delta g)`. `f=(sqrt(57)+1)/30`,
`beta(g,S)=sum_rho f^{e_rho}`. Non-`SEP*` means `beta(g,S) > 0.40`.

Imported (23struct, [proved]):
- for `(2,3)`, feasible closest-pair structures are
  `(k,s,D) in {(0,0,5),(1,1,4)}` where `D=D_g(delta)`, `k=|M1∩M2|`, `s` is
  the number of common mismatch positions with different rotated-`g` letters;
- `D_w(h)=4` balanced decomposition is `(4)` or `(2,2)` by cycle changes.

Imported (23l60/D4-direct, [proved/check]): at `L=60, delta=4, d=4`,
`D=5` is balance-impossible (`(5)` pattern forces a constant fourth cycle by
the 3-constant-cycle count; `(3,2)` pattern is blocked because a 3-change
cycle needs 3 distinct boundary letters but balance leaves a 2-letter set).
D4-direct found no `(2,3)` candidate in its D=4 range.

## 1. Direct `(0,0,5)` characterization [proved algebra, used by search]

Fix alignments `rho1=0`, `rho2=delta`, `delta != 0`. Let
`C_delta := {p : g[p] != g[(p+delta) mod L]}` be the change set,
`|C_delta| = D_g(delta)`.

A balanced `(2,3)` candidate with structure `(k,s,D)=(0,0,5)` is exactly:
- `D_g(delta)=5` (so `C_delta` has size 5);
- a 2-swap `S = swap(g,p,q)` with `{p,q} subset C_delta` and `g[p]!=g[q]`
  (so `e_0=2`, balanced);
- disjoint mismatch blocks: `M1={p,q}` is disjoint from
  `M2={r : g[(r+delta) mod L] != S[r]}`.

For `p in M1`, disjointness means `S[p] == g[(p+delta) mod L]`; since
`S[p]=g[q]` this is the cross-match condition
`g[(p+delta) mod L] == g[q]` and `g[(q+delta) mod L] == g[p]`.
Conversely this cross-match implies `M1 ∩ M2 = emptyset` and
`M2 = C_delta \\ {p,q}`, hence `e_delta=3` and `(k,s,D)=(0,0,5)`.

The e-delta formula used by the search is
`e_delta = 3 + [g[(p+delta) mod L] != g[q]] + [g[(q+delta) mod L] != g[p]]`
for a 2-swap on `{p,q} subset C_delta`, `|C_delta|=5`.

*Proof of formula.* Positions outside `{p,q}` contribute
`[g[(r+delta) mod L] != g[r]]`, i.e. 1 exactly on `C_delta \\ {p,q}` (size 3)
and 0 otherwise. Positions `p,q` contribute
`[g[(p+delta) mod L] != g[q]] + [g[(q+delta) mod L] != g[p]]`. QED. ∎

## 2. `delta=4, d=4` cycle obstruction for `D=5` at `L=60` [proved count / exhaustive small check]

At `L=60, delta=4, d=gcd(60,4)=4, m=15`, the balanced `D=5` partitions are
`(5)` and `(3,2)`.

- `(5)`: three constant cycles and one 5-change cycle. Three constant cycles
  of length 15 fix 15 positions of three letters; the fourth cycle must
  contribute 15 of the remaining letter and is therefore constant
  (0 changes), contradiction. The 64 constant-letter assignments give
  remainders `[0,0,0,15]` or an impossible negative remainder, never a
  realizable 5-change residual. [proved count]
- `(3,2)`: two constant cycles fix 15 each of two letters, so the two
  nonconstant cycles must use only the remaining two letters. A 3-change
  cycle requires 3 distinct boundary letters (`v1!=v2!=v3!=v1`), impossible
  on a 2-letter set. [proved boundary-letter argument; exhaustively sanity-
  checked for 3-change cycles on lengths `m'=3,4,5,6`.]

Thus `D_g(4)=5` is balance-impossible for `L=60,delta=4`. (This confirms the
23l60 obstruction; the direct D=5 search does not use delta=4.)

## 3. Targeted direct search (L=60, L=72)

**L=60, small-`m` D=5 cycle constructions (exhaustive cycle lists for
`m<=6`).** For deltas with small cycle length
`(delta,m,d) in {(20,3,20),(15,4,15),(12,5,12),(10,6,10)}` the D=5
`(5)`/`(3,2)` cycle-construction enumerator (exhaustive over all
`m`-cycles with the required change count, then balanced constant-cycle
completion) produced `0` balanced realizations / `0` candidates. [exhaustive
over cycles for these `m`]

**L=60, larger-`m` sampled cycle constructions.**
- `delta=6` (`d=6,m=10`, sampled 5-change/3-change/2-change cycles):
  `0` balanced realizations / `0` candidates.
- `delta=5` (`d=5,m=12`, sampled 5-change/3-change/2-change cycles):
  `120` constructed balanced-primitive `g`'s (all from the `(5)` pattern in
  this sample; the 2-change sample was empty, 3-change sample sparse), and
  `120` `(0,0,5)` cross-match hits, all with profile prefix `(2,3)` and
  identical beta `~0.105067 <= 0.40` (`SEP*`). `0` non-`SEP*`. [sampled
  construction; not exhaustive]

The concrete verified example (from this family) is
`g = TTCGACTCGACTCGACTCGATTCGATTCGAGTCGAGTCGAGTCGAATCGAATCGAATCGA`
(`L=60`, `delta=5`, `C_delta={0,15,25,40,55}`, cross-match pair `(p,q)=(0,15)`,
profile prefix `[2,3,6,7,10,11,...]`, `beta ~ 0.105067`).

**L=60 random any-delta D=5 search.** 4000 random balanced primitive `g`'s,
all deltas tested: `0` `D=5` hits, `0` candidates, `0` non-`SEP*`.
[numerical]

**L=72 random any-delta D=5 search.** 2000 random balanced primitive `g`'s,
all deltas tested: `0` `D=5` hits, `0` candidates, `0` non-`SEP*`.
[numerical]

## 4. What this does not claim

- No nonexistence claim for balanced `(2,3)` non-`SEP*` pairs at `L>=60`.
- No exhaustive coverage of all D=5 realizations at `L=60` (small-`m` deltas
  are exhaustive over cycle lists; larger-`m` deltas and the random searches
  are sampled). The 120-hit family at `delta=5` is a sampled construction,
  not a complete classification.
- No claim for `(3,3)`, no C-e2 / BAL-BL-SEP / O1 / residual-menu /
  milestone-2 closure claim.
- No general lower bound, no other noise rates, no Lean-checked statement.
- A found witness would still require O1/`L_cp` and residual-menu obligations
  before any residual-membership claim.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_23_d5_direct.py](verify_506_bl_balanced_23_d5_direct.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and `(2,3)` feasible `(k,s,D)` table / Phi sanity.
- [B] `delta=4,d=4`, `L=60` D=5 balance obstruction (3-constant-cycle
  remainder count + 3-change boundary-letter argument, with small-`m`
  exhaustive sanity check).
- [C] exhaustive-cycle D=5 construction for small-`m` deltas at `L=60`
  (`m=3,4,5,6`).
- [D] random balanced-primitive D=5 any-delta search at `L=60` (4000 g's).
- [E] random balanced-primitive D=5 any-delta search at `L=72` (2000 g's).
- [F] sanity: concrete `(0,0,5)` cross-match example and formula check.
- [G] sampled D=5 construction for larger-`m` deltas at `L=60`
  (`delta=6,m=10`; `delta=5,m=12`).
- Mutation: `--mutate` prints a failing sentinel and exits 1.

Run:
`python3 -I docs/research/verify_506_bl_balanced_23_d5_direct.py`
prints `OK (960 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23_d5_direct.py --mutate`
prints `FAIL: mutated sentinel (forced failure)` and exits 1.

## References

- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-23-d4-direct-506.md](bl-balanced-23-d4-direct-506.md)
- [bl-balanced-23-l60-search-506.md](bl-balanced-23-l60-search-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a direct D=5 feasible-structure construction/search for
balanced `(2,3)` at the first Phi-uncertified range (`L>=60`), using the
`(k,s,D)=(0,0,5)` characterization (disjoint 2- and 3-mismatch blocks at same
shift). No closure claim.

**Result:** No non-`SEP*` witness in range. The direct `(0,0,5)` search found
realizable cross-match `(2,3)` candidates at `L=60, delta=5` (`d=5,m=12`):
120 sampled constructed balanced-primitive `g`'s gave 120 `(0,0,5)` hits, all
profile prefix `(2,3)` but all `SEP*` (`beta ~ 0.105067`, far below `0.40`).
Small-`m` deltas (`m=3,4,5,6`) gave 0 balanced D=5 realizations in exhaustive
cycle-list construction; sampled `delta=6 (m=10)` gave 0; random any-delta D=5
searches at `L=60` (4000 g's) and `L=72` (2000 g's) found 0 D=5 hits. The
`delta=4,d=4` D=5 balance obstruction is confirmed by the 3-constant-cycle
count / 3-change boundary-letter argument. [proved count/argument for
delta=4 obstruction and (0,0,5) formula; exhaustive/sampled/finite search
otherwise]

**Epistemic class:** proved balance-count/boundary-letter obstruction for the
`delta=4,d=4` D=5 case; proved algebraic `(0,0,5)` characterization; finite
explicit/sampled search for D=5 realizations and cross-match candidates. Not
Lean-checked. No nonexistence/closure.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L>=60`; balanced equal-composition primitive pairs;
23struct D-window/intersection formulas.

**Evidence:** [verify_506_bl_balanced_23_d5_direct.py](verify_506_bl_balanced_23_d5_direct.py)
(`OK (960 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** realizable `(0,0,5)` `(2,3)` candidates
exist (at least in the sampled `delta=5,m=12` family) but were all SEP* in
this range. Not attempted: exhaustive all-delta D=5 construction for
`L>=60`, exhaustive larger-`m` cycle enumeration, larger random budget, or any
proof that no non-`SEP*` `(0,0,5)` candidate exists.

**Recommended next packet:** [judgement] (a) widen the D=5 direct search to
exhaustive/sampled coverage of all `L=60` deltas (especially `d=1,2,3` where
cycle partitions differ) and test whether any non-`SEP*` `(0,0,5)` candidate
appears; (b) if still no witness, attempt an algebraic obstruction for the
`(0,0,5)` cross-match under the full profile / balanced-composition
constraints (the observed `beta ~ 0.105` family suggests the full profile is
very far from non-`SEP*`).

**Branch:** `research/506-s51-bl-balanced-23-d5-direct-20261229`
**Commit:** (this commit)

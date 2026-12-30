# `B = L` balanced `(2,3)`: direct `D=4` `(k,s,D)=(1,1,4)` search across other deltas/base families (exactly `epsilon = 1/20`)

Status: **small exact research note (direct `D=4` / `(1,1,4)` structural
search over balance-feasible `(4)`/`(2,2)` delta families at `L=60,72` and
sampled random `L=60,72,84`; finds `(2,3)` `(1,1,4)` candidates in the
single-cycle `(4)` family but all with `beta ~ 0.105 << 0.40`; no
non-`SEP*` witness in range; not Lean-checked; no nonexistence/closure
claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-23-d4-direct2-20261229`, based on
`origin/optimal-noisy`. It follows the d4-direct/l60 recommendation by
trying **different** direct `D=4` `(1,1,4)` constructions than the failed
`L=60, delta=4` attempt: other deltas/base families, including the `d=1`
single 4-change-cycle family (`delta=1`) and other balance-feasible `(2,2)`
deltas (`delta=2,5,6,...`). No leaf label is changed. Scope lock:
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

Imported (d4-direct/l60, [proved check/numerical]): at `L=60, delta=4`
(`d=gcd(60,4)=4, m=15`), the `(4)` pattern is impossible for a balanced word
(three constant cycles force the fourth constant); the direct `(1,1,4)` search
over the `(2,2)` `delta=4` family (canonical `start0`, all `start1`, plus
2000 deterministic non-canonical samples) found 0 `(1,1,4)` candidates.

## 1. Balance-feasibility for D=4 cycle patterns [proved count]

For `delta`, `d=gcd(L,delta)`, `m=L/d`, target per letter `T=L/4`:

**(4) pattern** (one 4-change cycle, `d-1` constant cycles): constant cycles
give `m*c_a` to letter `a`, `sum c_a=d-1`; the 4-change cycle must supply
`x_a = T - m*c_a >= 0`, `sum x_a = m`. This is non-constant-feasible only when
some assignment has `max(x_a) < m`.

**(2,2) pattern** (two 2-change cycles, `d-2` constant cycles): constant cycles
give `m*c_a`, `sum c_a=d-2`, remainder `rem_a=T-m*c_a` must decompose into two
2-run contributions `(r,m-r)`.

Exhaustive check of these equations (verifier [A], 133 checks) gives:
- `L=60`: `(4)` feasible only for `d in {1,5}` (deltas coprime to 60, or
  `delta in {5,25,35,55}`); impossible for `d in {2,3,4,6,10,12,15,20,30,60}`
  (for `d=4` this is the l60 3-constant-cycle obstruction). `(2,2)` feasible
  for `d in {2,4,6,10,12,30}` and impossible for `d in {1,3,5,15,20,60}`.
- `L=72`: `(4)` feasible only for `d in {1,9}`; impossible for
  `d in {2,3,4,6,8,12,18,24,36,72}`.

This is the structural reason the `delta=4` `(4)` pattern failed at `L=60`,
and it identifies `d=1` (single whole-word 4-change cycle) and `d=5`/`d=9` as
the only balance-feasible `(4)` families at these lengths.

## 2. Direct (1,1,4) test [proved algebra, used by search]

For a 4-change set `C={p,q,r,t}` of `g` at shift `delta` (`D_g(delta)=4`), a
2-swap `S=swap(g,p,q)` is a `(1,1,4)` structure exactly when `p` is common
with different rotated-`g` letters (`S[p]!=g[p+delta]`, `g[p]!=g[p+delta]`),
`q in M1\\M2` (`S[q]==g[q+delta]`), and `r,t in M2\\M1`. The verifier tests
this directly and also records the full profile/beta for every `(1,1,4)` hit.

## 3. Searches (deterministic / bounded)

All runs: `python3 -I docs/research/verify_506_bl_balanced_23_d4_direct2.py`,
`OK (146 checks)`. Mutation: `--mutate` prints `FAIL: mutated sentinel ...`
and exits 1.

### (4)-pattern, different deltas (exhaustive where run lengths are fixed)

- `L=60, delta=1` (`d=1`, equal runs 15,15,15,15, all cut starts): 24
  balanced-primitive dedup `g`'s tested, 96 `(1,1,4)` hits, **96 `(2,3)`
  candidates, 0 non-`SEP*`**, best beta `~0.105063` (profile prefix
  `[2,3,6,7,10,11,14,15]`).
- `L=72, delta=1` (`d=1`, equal runs 18,18,18,18): 24 `g`'s, 96 `(1,1,4)`,
  **96 `(2,3)`, 0 non-`SEP*`**, best beta `~0.105063`.
- `L=60, delta=5` (`d=5`, equal runs 3,3,3,3, all starts, 5 nonconstant cycle
  choices, all constant-letter assignments): 2880 `g`'s, 11520 `(1,1,4)`,
  **11520 `(2,3)`, 0 non-`SEP*`**, best beta `~0.105067`.

### (2,2)-pattern, different deltas

- `L=60, delta=2` (`d=2`, all starts): 5400 `g`'s, 64800 swap pairs tested,
  `e_delta` distribution over swaps `e2=21600,e3=0,e4=43200`, **0 `(1,1,4)`,
  0 `(2,3)`, 0 non-`SEP*`**.
- `L=60, delta=6` (`d=6`, all starts): 216000 `g`'s, 2592000 pairs,
  `e2=864000,e3=0,e4=1728000`, **0 `(1,1,4)`**.
- `L=72, delta=2` (`d=2`, all starts): 7776 `g`'s, 93312 pairs,
  `e2=31104,e3=0,e4=62208`, **0 `(1,1,4)`**.
- `L=72, delta=3`: `(4)` and `(2,2)` both balance-infeasible (checked).
- `L=72, delta=6` (`d=6`, capped 200000 generated / 25920 tested after
  balance/primitive/dedup, `start0` canonicalized): `e2=103680,e3=0,e4=207360`,
  **0 `(1,1,4)`**.

### Random D=4 any-delta (different seed/base than d4-direct)

4000 random balanced primitive `g`'s each for `L in {60,72,84}` (seed
`5062498`), all deltas with `D_g(delta)==4` tested: **0 D=4 hits / 0
candidates / 0 non-`SEP*`** in all three lengths (D=4 is rare at random).

### Sanity

An explicit `L=60, delta=2` D=4 `(2,2)` `g` has change set `[28,29,58,59]` and
2-swap `e_delta` distribution `e2=4,e3=0,e4=8, struct_114=0`, confirming the
test is live on this delta family.

## 4. Interpretation (scoped)

The single-cycle `(4)` family (`d=1,5` at `L=60`; `d=1` at `L=72`) does produce
balanced `(2,3)` `(1,1,4)` candidates (11712 total across the exhaustive
`d=1,5 / L=60,72` runs), but every observed beta is `~0.105`, far below the
`0.40` non-`SEP*` threshold. This is negative evidence for the O1 route on
this family, not a proof of SEP* or of nonexistence. The tested `(2,2)`
families for `delta=2,6` give no `(1,1,4)` structure at all (`e_delta` in
`{2,4}` on the 2-swaps of the D=4 change set in the covered range).

## 5. What this does not claim

- No nonexistence claim for balanced `(2,3)` non-`SEP*` pairs at `L>=60`.
- No exhaustive coverage of all D=4 realizations for every delta/L: `(2,2)`
  searches are balance-pruned cycle constructions (and `L=72,delta=6` is
  capped/canonicalized as stated); random searches observed 0 D=4 hits.
- No D=5 `(0,0,5)` search here.
- No claim for `(3,3)`, no C-e2 / BAL-BL-SEP / O1 / residual-menu /
  milestone-2 closure claim.
- No general lower bound, no other noise rates, no Lean-checked statement.
- A found witness would still require O1/`L_cp` and residual-menu obligations
  before any residual-membership claim.

## 6. Evidence / verifier

Verifier:
[verify_506_bl_balanced_23_d4_direct2.py](verify_506_bl_balanced_23_d4_direct2.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] balance-feasibility equations for `(4)`/`(2,2)` patterns at `L=60,72`
  (133 checks).
- [B-D] exhaustive `(4)`-pattern direct `(1,1,4)` search for
  `(L,delta) in {(60,1),(72,1),(60,5)}`.
- [E-G] exhaustive `(2,2)`-pattern direct search for
  `(L,delta) in {(60,2),(60,6),(72,2)}`.
- [H-I] `L=72,delta=3` infeasibility and capped `L=72,delta=6` `(2,2)` search.
- [J] random balanced D=4 any-delta searches at `L=60,72,84` (4000 primitive
  samples each, seed 5062498).
- [K] sanity `e_delta` distribution on an explicit `L=60,delta=2` D=4 `g`.
- Mutation: `--mutate` prints a failing sentinel and exits 1.

Run:
`python3 -I docs/research/verify_506_bl_balanced_23_d4_direct2.py`
prints `OK (146 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23_d4_direct2.py --mutate`
prints `FAIL: mutated sentinel (forced failure)` and exits 1.

## References

- [bl-balanced-23-d4-direct-506.md](bl-balanced-23-d4-direct-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-23-l60-search-506.md](bl-balanced-23-l60-search-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Try a different direct D=4 `(1,1,4)` construction/search for
balanced `(2,3)` than the failed `L=60,delta=4` attempt (different delta/base
family). No closure claim.

**Result:** No non-`SEP*` witness in range. Different delta/base families were
searched. The balance-count equations show the `(4)` D=4 pattern is
balance-feasible only for `d=gcd(L,delta) in {1,5}` at `L=60` and `{1,9}` at
`L=72` (and the `(2,2)` pattern only for the corresponding feasible d sets).
Exhaustive direct `(1,1,4)` searches over the `(4)` families
`(L,delta) in {(60,1),(72,1),(60,5)}` found 11712 `(1,1,4)` hits, all
`(2,3)`, but all with beta `~0.105` (max `~0.105067`) << 0.40. Exhaustive
`(2,2)` searches for `(L,delta) in {(60,2),(60,6),(72,2)}` and a capped
`(72,6)` search found 0 `(1,1,4)` hits (`e_delta` in `{2,4}` on tested 2-swaps).
Random balanced D=4 any-delta searches (`L=60,72,84`, 4000 primitive samples
each, seed 5062498) found 0 D=4 hits. [proved balance-count; numerical search]

**Epistemic class:** proved balance-feasibility equations for the D=4
cycle-pattern families; finite exhaustive/capped/sampled direct search. Not
Lean-checked. No nonexistence/closure.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L in {60,72,84}` (random) and the listed explicit
`(L,delta)` families; balanced equal-composition primitive pairs; 23struct
D-window/intersection formulas.

**Evidence:** [verify_506_bl_balanced_23_d4_direct2.py](verify_506_bl_balanced_23_d4_direct2.py)
(`OK (146 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** `(2,2)` deltas 2/6 gave no `(1,1,4)`
structure at all in the covered range (2-swap `e_delta` only 2 or 4). The
`(4)` delta-1/5 families give `(2,3)` but with beta far below 0.40 (negative
for O1). Not attempted: D=5 `(0,0,5)` search, larger `d=9`/`d=10+` `(2,2)/(4)`
exhaustive enumeration, non-canonical start coverage beyond stated caps,
other L, or any proof of nonexistence.

**Recommended next packet:** [judgement] (a) do the analogous direct `(0,0,5)`
search for balance-admissible D=5 deltas (different feasible structure), and/or
enumerate the `L=72, d=9` `(4)` family with a streamed/capped run (it is
balance-feasible but large: 2*24*9*2520 raw cases); (b) if still no witness,
attempt an algebraic obstruction for `(1,1,4)` in `(2,2)` families explaining
why `e_delta` avoids 3 in these constructions.

**Branch:** `research/506-s51-bl-balanced-23-d4-direct2-20261229`
**Commit:** (this commit)

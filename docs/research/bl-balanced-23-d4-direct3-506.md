# `B = L` balanced `(2,3)`: direct `D=4` `(k,s,D)=(1,1,4)` search, different shift/cycle patterns (exactly `epsilon = 1/20`)

Status: **small exact research note (direct `D=4` / `(1,1,4)` structural
search over different delta/d=gcd cycle geometries than direct1; no
non-`SEP*` `(2,3)` witness in range; not Lean-checked; no nonexistence /
closure claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-23-d4-direct3-20261229`, based on
`origin/optimal-noisy`. It follows direct1/direct2 by using the
`(k,s,D)=(1,1,4)` characterization (23struct) but with a different base
family / shift pattern: single-cycle 4-change realizations (`d=1`,
`delta=1`) and other residue-cycle geometries `d=gcd(L,delta)` at `L=60,72`
(including `d=2,3,5,6,9`), rather than the direct1 `delta=4,d=4` focus.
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

Imported (direct1, [proved count / checked]): for `delta=4,d=4,L=60`, the
`(4)` pattern is impossible; direct1 found 0 `(1,1,4)` / `(2,3)` /
non-`SEP*` witnesses in its covered `delta=4` (2,2)-cycle range.

## 1. Direct `(1,1,4)` test (same as direct1) [proved algebra, used by search]

For a 4-element change set `C` of `g` at shift `delta` (`D_g(delta)=4`) and
a 2-swap `S=swap(g,p,q)`, `p,q in C`, `g[p]!=g[q]`, the `(1,1,4)` structure
is exactly the common-position/different-letter condition on `p` together
with `S[q]==g[q+delta]` and the two remaining change positions lying in
`M2 \\ M1`. The verifier checks this exact structure, then computes the full
profile prefix and `beta`.

## 2. `(4)`-pattern balance feasibility for L=60 [proved count / exhaustive small check]

For `d=gcd(L,delta)` and the `(4)` pattern (one 4-change cycle, `d-1`
constant cycles), balanced composition forces the 4-change cycle letter-sums
to be `s_a = L/4 - m*k_a` (`m=L/d`, `k_a` constant cycles of letter `a`,
`sum k_a=d-1`). The condition "some `s_a==m` and the others 0" is a *necessary* filter
(constant cycle, 0 changes): it rules out every other `d | 60` at the
balance-equation level. Sufficiency for `d=1,5` (and `d=1,9` at `L=72`) is
established by the actual uniform-run constructions (C, D at `L=60`; I at
`L=72`), not by the coarse filter alone. Exhaustive check over `d | 60`
gives feasible `d` values `{1,5}` for `L=60`; both are uniform-run cases
(`s_a = m/4` for all `a`, i.e. four runs of equal length, one per letter).
The same balance-count check over `d | 72` gives feasible `d` values
`{1,9}` (uniform). [proved by the balance count; enumerated in verifier N
for both `L=60` and `L=72`]

This makes the single-cycle / uniform 4-change family a clean different base
family (distinct from direct1's `d=4` (2,2) family).

## 3. Targeted direct search (different shift/cycle patterns)

All searches use the direct `(1,1,4)` test and report the full
`(1,1,4)`/`(2,3)`/non-`SEP*` counts.

| case | L | delta | d | pattern | yielded instances (incl. duplicates) | (1,1,4) | (2,3) | non-`SEP*` | best beta (2,3) |
|---|---:|---:|---:|---|---:|---:|---:|---:|---:|
| C | 60 | 1 | 1 | (4) uniform | 1440 | 5760 | 5760 | 0 | 0.10506 |
| D | 60 | 5 | 5 | (4) uniform | 34560 | 138240 | 138240 | 0 | 0.10507 |
| E | 60 | 5 | 5 | (2,2) | 0 (balance-infeasible) | 0 | 0 | 0 | n/a |
| F | 60 | 3 | 3 | (2,2) | 0 (balance-infeasible) | 0 | 0 | 0 | n/a |
| G | 60 | 2 | 2 | (2,2), start0=0,start1 all | 360 | 0 | 0 | 0 | n/a |
| H | 60 | 6 | 6 | (2,2), all starts, cap 80000 | 80000 | 0 | 0 | 0 | n/a |
| I | 72 | 1 | 1 | (4) uniform | 1728 | 6912 | 6912 | 0 | 0.10506 |
| J | 72 | 9 | 9 | (2,2) | 0 (balance-infeasible) | 0 | 0 | 0 | n/a |
| K | 72 | 3 | 3 | (2,2) | 0 (balance-infeasible) | 0 | 0 | 0 | n/a |
| L | 84 | any | any | random D=4 hits | 1500 random g | 0 | 0 | 0 | n/a |

Notes:
- The (4)-pattern generator yields each distinct balanced word 4 times (one
  per choice of the run-start offset along the delta-cycle); the (2,2)
  generator dedupes. Distinct counts for C/D/I are 360/8640/432 (yielded
  1440/34560/1728). The duplicate counting does not affect the 0
  non-`SEP*` conclusion. [audit2 R1]
- For the uniform (4)-pattern families (d=1,5 at L=60; d=1 at L=72) every
  (1,1,4) hit was a `(2,3)` candidate (e1=2,e2=3) with best beta ~0.105,
  far below 0.40. This is an observed property of this family in range, not a
  general claim.
- The (2,2) balance-infeasible rows mean the deterministic balance equations
  had no solution for that (L,d) even before D=4/primitivity/profile tests;
  the verifier reports 0 g's.
- Row G/H produced balanced primitive D=4 g's but no (1,1,4) structure.
- L gave 0 D=4 hits among 1500 random primitive balanced g's at L=84.

**Sanity (non-vacuous).** For an explicit L=60, delta=5, d=5 uniform (4)-pattern
`g` (change set `[10,25,40,55]`), the 2-swap `e_delta` distribution is
`e2=0, e3=4, e4=2` and `struct_114=4`, confirming the test is live.

## 4. What this does not claim

- No nonexistence claim for balanced `(2,3)` non-`SEP*` pairs at `L>=60`.
- No exhaustive coverage of all deltas or all (2,2) start offsets (several
  (2,2) cases use start0=0 / start1-limited enumeration and/or g-caps).
- No D=5 `(0,0,5)` search here, no claim for `(3,3)`, no C-e2 / BAL-BL-SEP /
  O1 / residual-menu / milestone-2 closure claim.
- No general lower bound, no other noise rates, no Lean-checked statement.
- A found witness would still require O1/`L_cp` and residual-menu obligations
  before any residual-membership claim.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_23_d4_direct3.py](verify_506_bl_balanced_23_d4_direct3.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] `(2,3)/(3,3)` feasible `(k,s,D)` table.
- [B] Phi sanity values.
- [C-D] L=60 delta=1,d=1 and delta=5,d=5 uniform (4)-pattern direct (1,1,4) search.
- [E-H] L=60 (2,2)-pattern direct search for d=5,3,2,6 (different shift patterns).
- [I-K] L=72 direct search for d=1 (4)-pattern and d=9,3 (2,2)-pattern.
- [L] random D=4 any-delta sanity at L=84.
- [M] sanity `e_delta` distribution on an explicit d=5 uniform D=4 g.
- [N] (4)-pattern feasible-d balance-count check for L=60 and L=72 (gives {1,5} and {1,9}).
- Mutation: `--mutate` prints a failing sentinel and exits 1.

Run:
`python3 -I docs/research/verify_506_bl_balanced_23_d4_direct3.py`
prints `OK (32 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23_d4_direct3.py --mutate`
prints `FAIL: mutated sentinel (forced failure)` and exits 1.

## References

- [bl-balanced-23-d4-direct-506.md](bl-balanced-23-d4-direct-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-23-l60-search-506.md](bl-balanced-23-l60-search-506.md)
- [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt another direct D=4 (1,1,4) construction/search for
balanced `(2,3)` at the first Phi-uncertified range (`L>=60`), using a
different base family/shift pattern than direct1/direct2. No closure claim.

**Result:** No witness in range. The direct `(1,1,4)` search over D=4
realizations with different cycle geometries (`d=gcd(L,delta)=1,2,3,5,6` at
`L=60`; `d=1,3,9` at `L=72`; random D=4 any-delta at `L=84`) found 0
non-`SEP*` `(2,3)` witnesses. The uniform (4)-pattern families (the only
balance-feasible (4)-patterns for `L=60`, at `d=1,5`; and `d=1` at `L=72`)
produced 150912 `(1,1,4)` structures total, all `(2,3)` with best beta
~0.105. (2,2)-pattern cases were either balance-infeasible (`d=3,5` at
`L=60`; `d=3,9` at `L=72`) or produced D=4 g's but no `(1,1,4)` structure
(`d=2,6` at `L=60`). [proved balance-count for (4)-pattern feasibility;
numerical search otherwise]

**Epistemic class:** proved balance-count characterization for (4)-pattern
feasible d at L=60 (small exhaustive count) + finite explicit/sampled direct
(1,1,4) search. Not Lean-checked. No nonexistence/closure.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L>=60`; balanced equal-composition primitive pairs;
23struct D-window/intersection formulas.

**Evidence:** [verify_506_bl_balanced_23_d4_direct3.py](verify_506_bl_balanced_23_d4_direct3.py)
(`OK (32 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** no non-`SEP*` (2,3) candidate
appeared in the covered different-delta D=4 families. (2,2)-pattern balance
was infeasible for several tested d values (reported, not proved generally).
Not attempted: exhaustive all-start (2,2) enumeration for large m, D=5
`(0,0,5)` direct search, larger random budget, or any proof of nonexistence.

**Recommended next packet:** [judgement] (a) do the analogous direct
`(0,0,5)` search for the D=5 feasible structure at deltas/d where D=5 is
balance-admissible; (b) if still no witness, attempt an algebraic
realizability/obstruction argument for `(1,1,4)` and `(0,0,5)` under the
balanced-composition and full-profile constraints.

**Branch:** `research/506-s51-bl-balanced-23-d4-direct3-20261229`
**Commit:** (this commit)

# `B = L` balanced `(2,3)`: direct `D=4` `(k,s,D)=(1,1,4)` construction/search at `L>=60` (exactly `epsilon = 1/20`)

Status: **small exact research note (direct `D=4` / `(1,1,4)` structural
search at `L=60` and sampled `L=72`; no `(2,3)` candidate / no non-`SEP*`
witness in range; not Lean-checked; no nonexistence/closure claim).**
Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-23-d4-direct-20261229`, based on
`origin/optimal-noisy`. It follows the 23struct/23l60 recommendation by
using the `(k,s,D)=(1,1,4)` characterization directly (the D=4 feasible
structure for `(2,3)`) rather than only generic 2-swap/profile filtering.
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

Imported (23l60, [checked/numerical]): at `L=60`, `D=5` is impossible for
balanced `delta=4,d=4` (three constant cycles force the fourth constant for
the `(5)` partition; a 3-change cycle needs 3 run values but balance leaves
a 2-letter set for the `(3,2)` partition). Also 23l60 found no `(2,3)`
candidate in its D=4/D=5-realizing range.

## 1. Direct `(1,1,4)` characterization [proved algebra, used by search]

Fix alignments `rho1=0`, `rho2=delta`, `delta != 0`. A balanced `(2,3)`
candidate with structure `(k,s,D)=(1,1,4)` is exactly:
- a 4-element change set `C={p,q,r,t}` with `g[x]!=g[x+delta] iff x in C`
  (`D_g(delta)=4`);
- a transposition `S = swap(g,p,q)` with `g[p]!=g[q]` (so `e_0=2`, balanced);
- common position `p` with `S[p]!=g[p+delta]` and `g[p]!=g[p+delta]` (`s=1`);
- `q in M1 \\ M2`, i.e. `S[q]==g[q+delta]` (equivalently `g[p]==g[q+delta]`);
- `r,t in M2 \\ M1`, automatic once `r,t in C`.

For a 2-swap at `{p,q} subset C` this gives
`e_delta = 2 + [g[q]!=g[p+delta]] + [g[p]!=g[q+delta]] in {2,3,4}`.
The `(1,1,4)` case is exactly `e_delta==3` with the swap/common orientation
above; the verifier checks the full profile prefix and `beta`.

## 2. `delta=4, d=4` cycle obstruction for pattern `(4)` [proved check]

At `L=60, delta=4, d=gcd(60,4)=4, m=15`, the `(4)` pattern
(one 4-change cycle, three constant cycles) is impossible for a balanced
word by the same count as 23l60's `(5)` argument: three constant cycles
fix 15 positions of three letters, so the fourth cycle must contribute 15
of the remaining letter and is constant. The exhaustive `(4)`-cycle
enumerator finds 0 balanced realizations (verifier [D]). [proved count /
exhaustive check]

Thus for `delta=4` at `L=60`, D=4 balanced realizations are only the
`(2,2)` two-nonconstant-cycle pattern.

## 3. Targeted direct search (L=60, L=72)

**L=60, delta=4, D=4, (2,2) pattern (direct (1,1,4) test).** Enumerated all
balanced-primitive `g` realizations with canonical run start `start0=0` and
all `start1` (60526 constructed, 30277 after balance/primitivity/dedup),
plus 2000 deterministic non-canonical start samples. For each, every
2-swap on the 4-change set was tested by the direct `(1,1,4)` criterion.
Result: `0` `(1,1,4)` structure candidates, `0` `(2,3)` candidates,
`0` non-`SEP*`. [numerical]

**Sanity (non-vacuous).** For one explicit D=4 `delta=4` `g` with change set
`[0,53,56,57]`, the 2-swap `e_delta` distribution is
`e2=4, e3=0, e4=0` (and `struct_114=0`), confirming the test is live.

**L=60, delta=4, D=4, (4) pattern.** Exhaustive cycle-pattern enumeration:
0 balanced realizations (consistent with the obstruction above). [exhaustive]

**L=60, other deltas (sampled).** 3000 random balanced primitive `g`'s,
all deltas with `D_g(delta)==4` tested (0 D=4 hits observed; D=4 is rare at
random). `0` `(2,3)` / `0` non-`SEP*`. [numerical]

**L=72 (sampled).** 2000 random balanced primitive `g`'s, all D=4 deltas
tested (0 D=4 hits observed). `0` `(2,3)` / `0` non-`SEP*`. [numerical]

## 4. What this does not claim

- No nonexistence claim for balanced `(2,3)` non-`SEP*` pairs at `L>=60`.
- No exhaustive coverage of non-canonical run starts for the `(2,2)` pattern
  (canonical start0 plus 2000 deterministic samples only), no exhaustive
  other-delta D=4 construction, no D=5 direct search here.
- No claim for `(3,3)`, no C-e2 / BAL-BL-SEP / O1 / residual-menu /
  milestone-2 closure claim.
- No general lower bound, no other noise rates, no Lean-checked statement.
- A found witness would still require O1/`L_cp` and residual-menu obligations
  before any residual-membership claim.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_23_d4_direct.py](verify_506_bl_balanced_23_d4_direct.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] `(2,3)/(3,3)` feasible `(k,s,D)` table.
- [B] Phi sanity values.
- [C] direct `(1,1,4)` search over D=4 delta=4 `(2,2)`-cycle balanced
  realizations at `L=60` (canonical start0, all start1; plus 2000
  deterministic non-canonical samples).
- [D] exhaustive `(4)`-cycle D=4 delta=4 realization attempt (0).
- [E] random balanced D=4 any-delta search at `L=60`.
- [F] random balanced D=4 any-delta search at `L=72`.
- [G] sanity `e_delta` distribution on an explicit D=4 `g`.
- Mutation: `--mutate` prints a failing sentinel and exits 1.

Run:
`python3 -I docs/research/verify_506_bl_balanced_23_d4_direct.py`
prints `OK (25 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23_d4_direct.py --mutate`
prints `FAIL: mutated sentinel (forced failure)` and exits 1.

## References

- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-23-l60-search-506.md](bl-balanced-23-l60-search-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a direct D=4 feasible-structure construction/search for
balanced `(2,3)` at the first Phi-uncertified range (`L>=60`), using the
`(k,s,D)=(1,1,4)` characterization. No closure claim.

**Result:** No witness in range. The direct `(1,1,4)` search over D=4
`delta=4` `(2,2)`-cycle balanced realizations at `L=60` (canonical start0,
all start1, plus 2000 deterministic non-canonical samples; 30277
balanced-primitive dedup `g`'s) found 0 `(1,1,4)` candidates and therefore 0
`(2,3)` / 0 non-`SEP*` witnesses. The `(4)`-cycle D=4 pattern is impossible
for `delta=4,d=4` by the 3-constant-cycle balance count (exhaustive
enumerator returns 0). Sampled random D=4 any-delta searches at `L=60,L=72`
found 0 D=4 hits / 0 candidates. [proved count for (4) impossibility at
delta=4; numerical search otherwise]

**Epistemic class:** proved balance-count obstruction for the `(4)` pattern
at `delta=4,d=4`; finite explicit/sampled search for the direct `(1,1,4)`
construction. Not Lean-checked. No nonexistence/closure.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L>=60`; balanced equal-composition primitive pairs;
23struct D-window/intersection formulas.

**Evidence:** [verify_506_bl_balanced_23_d4_direct.py](verify_506_bl_balanced_23_d4_direct.py)
(`OK (25 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** no `(1,1,4)`/`(2,3)` candidate
appeared in the covered D=4 `delta=4` (2,2)-cycle range. Not attempted:
exhaustive all-start0/start1 enumeration without dedup cap, exhaustive
other-delta D=4 constructions, D=5 `(0,0,5)` direct search, larger random
budget, or any proof of nonexistence.

**Recommended next packet:** [judgement] (a) do the analogous direct
`(0,0,5)` search for the D=5 feasible structure at deltas where D=5 is
balance-admissible (not delta=4,d=4), and/or enumerate D=4 for other deltas
via cycle constructions; (b) if still no witness, attempt an algebraic
realizability/obstruction argument for `(1,1,4)` and `(0,0,5)` under the
balanced-composition and full-profile constraints.

**Branch:** `research/506-s51-bl-balanced-23-d4-direct-20261229`
**Commit:** (this commit)

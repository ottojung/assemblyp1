# `B = L` balanced `(2,3)`/`(3,3)` structural constraints and targeted search (exactly `epsilon = 1/20`)

Status: **small exact research note (proved intersection-structure
constraints for `(e1,e2) in {(2,3),(3,3)}` and proved `D=4` cycle
decomposition for balanced words; limited targeted constructive/random
search, no non-`SEP*` witness found); not Lean-checked; no milestone 2
closure claim.** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-23struct-20261229`, based on
`origin/optimal-noisy`. It follows the 23next recommendation: sharpen the
structural constraint on which `D` values / mismatch structures are
compatible with balanced composition/profile for `(2,3)` or `(3,3)` beyond
floor+triangle, and give a limited targeted constructive search for a
`(2,3)` non-`SEP*` witness at `L >= 60` (first Phi-uncertified). No leaf
label is changed. Scope lock:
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

For a word `w` and nonzero shift `h (mod L)`, `D_w(h):=mm(w,rot_h w)`.
`D_w(h)` counts cyclic letter changes around the `d=gcd(L,h)` residue
cycles of length `m=L/d`.

Imported:
- balanced floor: for balanced `w` and `h!=0`, `D_w(h) notin {1,2,3}`; for
  primitive balanced `w`, `D_w(h) >= 4`
  ([bl-balanced-d2next-506.md](bl-balanced-d2next-506.md), Lemma 1). [proved]
- triangle: for two alignments `rho1!=rho2` with values `e_{rho1}=e1`,
  `e_{rho2}=e2`, `delta:=rho2-rho1!=0`,
  `D_g(delta)=mm(rot_{rho1}g,rot_{rho2}g) <= e1+e2`. [proved]
- full-profile polarization upper bound `Phi(L,e1,e2)` and its
  first-uncertified thresholds: `(2,2)` at `L>=20`, `(2,3)` at `L>=60`,
  `(3,3)` at `L>=72` (and larger-`L` small pairs later)
  ([bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)).
  [proved arithmetic / finite-checked table]
- O1 is the `B=L` contest-residual obstruction of
  [bl-balanced-residual-506.md](bl-balanced-residual-506.md) and requires,
  among other things, `L > L_cp(C,k)`. Non-`SEP*` alone is not residual
  membership.

## 1. Intersection-structure formula [proved]

Let `M_i := {j : g[j+rho_i] != S[j]}` be the mismatch set of alignment
`rho_i`, `|M_i|=e_{rho_i}`. Put `k:=|M_1 ∩ M_2|` and
`s := |{j in M_1 ∩ M_2 : g[j+rho_1] != g[j+rho_2]}|` (the number of common
mismatch positions where the two rotated-`g` letters differ from each other;
both differ from `S[j]` on such a position). Then `0 <= s <= k <= min(e_{rho_1},e_{rho_2})` and

`D_g(delta) = |M_1 △ M_2| + s = e_{rho_1} + e_{rho_2} - 2k + s`.

*Proof.* Positions outside `M_1 ∪ M_2` contribute 0 to `D_g(delta)`.
Positions in `M_1 △ M_2` contribute 1 (exactly one rotated-`g` value differs
from `S`). Positions in `M_1 ∩ M_2` contribute 1 iff the two rotated-`g`
values differ, else 0. Therefore
`D_g(delta)=|M_1 △ M_2| + s = (|M_1|+|M_2|-2|M_1∩M_2|) + s = e_{rho_1}+e_{rho_2}-2k+s`. QED. ∎

## 2. Sharper structural constraints for `(2,3)` and `(3,3)` [proved]

Combine the formula with the balanced floor `D_g(delta) >= 4` and the
triangle upper bound `D_g(delta) <= e1+e2`.

### (2,3)

For `e1=2,e2=3`, `D_g(delta) in {4,5}` and the only feasible
intersection structures are

- `(k,s,D) = (0,0,5)`: disjoint mismatch sets;
- `(k,s,D) = (1,1,4)`: exactly one common mismatch position, and on it the
  two rotated-`g` letters differ.

Excluded by floor/triangle/formula: `k=1,s=0` gives `D=3`; `k=2` gives
`D <= 3`.

### (3,3)

For `e1=3,e2=3`, `D_g(delta) in {4,5,6}` and the only feasible
intersection structures are

- `(k,s,D) = (0,0,6)`: disjoint;
- `(k,s,D) = (1,0,4)`: one common position, same rotated-`g` letter there;
- `(k,s,D) = (1,1,5)`: one common position, different rotated-`g` letters;
- `(k,s,D) = (2,2,4)`: two common positions, different rotated-`g` letters on
  both.

Excluded: `k=2,s<=1` gives `D<=3`; `k=3` gives `D<=3`.

This is sharper than floor+triangle alone because it rules out the
`k`/`s` combinations that would produce `D<4` and fixes the possible
common-position behaviour.

## 3. `D=4` cycle decomposition for balanced words [proved]

Let `w` be a balanced equal-composition length-`L` word and `h!=0 (mod L)`,
`d=gcd(L,h)`, `m=L/d`. The residue cycles of `i -> i+h (mod L)` have length
`m`.

**Lemma.** If `D_w(h)=4`, then exactly these nonconstant-cycle patterns are
possible:
- `(4)`: one nonconstant cycle with 4 cyclic letter changes and `d-1`
  constant cycles; or
- `(2,2)`: two nonconstant cycles with 2 cyclic letter changes each and
  `d-2` constant cycles.

No other pattern is possible.

*Proof.* Every nonconstant cycle contributes at least 2 cyclic changes, and
constant cycles contribute 0. The total is 4, so the multiset of
positive contributions is a partition of 4 into parts >=2, i.e. `(4)` or
`(2,2)`. QED. ∎

**Balanced-composition consequence (structural, not a contradiction).** In
the `(2,2)` case, each 2-change cycle is a two-run cycle with letters
`X!=Y` and run lengths `r,m-r` (`0<r<m`). Constant cycles contribute
multiples of `m` to every letter count. Writing `c_a` for the number of
constant cycles equal to `a`, and `delta_{a,p}` for the contribution of
nonconstant cycle `p` to letter `a` (`delta_{a,p} in {0,r_p,m-r_p,m}`),
balanced composition requires
`m*c_a + delta_{a,1} + delta_{a,2} = L/4 = d*m/4` for every letter `a`.
Equivalently `delta_{a,1}+delta_{a,2}` is a multiple of `m` and
`c_a = d/4 - (delta_{a,1}+delta_{a,2})/m` is a nonnegative integer. Unlike
the `D=2` case (one 2-change cycle), this does **not** force a
contradiction: the two run contributions can cancel modulo `m`. This is
consistent with the explicit `D=4` witness family in
[bl-balanced-d2next-506.md](bl-balanced-d2next-506.md) (and its `rho=4k`
proof in [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)).

## 4. Targeted search for a `(2,3)` non-`SEP*` witness [numerical / negative evidence]

I ran a limited deterministic search (verifier `[D]`):

- constructive single-swap family: `S_m = "CGTA"+("TGCA")^(m-1)`,
  `g = S_m` with one transposition in a 36-position window, for
  `m in {2,..,25} ∪ {26,28,...,60}` (`L` up to 240). This produced **0**
  candidates with profile prefix `(e1,e2) in {(2,3),(3,3)}`.
- random balanced search: 2000 random balanced `g` samples for each of
  `L in {60,72,80,120,160}` against two fixed balanced `S` choices
  (20000 samples total). This produced **0** observed balanced primitive
  non-rotation pairs with `(e1,e2)=(2,3)`.

This is **negative evidence only**. It does not prove that no balanced
`(2,3)` non-`SEP*` pair exists at `L>=60` (the first Phi-uncertified
length for `(2,3)`), and it does not prove absence for `(3,3)` (first
Phi-uncertified at `L>=72`). The search is narrow (one base family / one
swap pattern and small random sample).

## 5. What this does not claim

- No balanced non-`SEP*` witness for `(2,3)` or `(3,3)`.
- No proof that `(2,3)` or `(3,3)` non-`SEP*` balanced pairs do not exist.
- No proof of C-e2, BAL-BL-SEP, or milestone 2 closure.
- No O1 resolution and no residual-membership claim. A non-`SEP*` pair, if
  found, would still need the `B=L` residual obligations and the
  `L > L_cp(C,k)` O1 condition to be relevant as an O1 witness.
- No general lower bound, no other noise rates, no Lean-checked statement.
- The random/constructive searches are finite evidence only.

## 6. Evidence / verifier

Verifier:
[verify_506_bl_balanced_23struct.py](verify_506_bl_balanced_23struct.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and Phi-uncertified thresholds (`(2,2)` first at 20,
  `(2,3)` at 60, `(3,3)` at 72).
- [B] the proved `(2,3)/(3,3)/(2,2)` feasible `(k,s,D)` tables and the
  `D = |M1 △ M2| + s = e1+e2-2k+s` formula on sampled/exhaustive-small
  balanced primitive pairs (`L=8` exhaustive canonical pairs, `L=12`
  sampled).
- [C] balanced `D_w(h)` floor / cycle-sum identity / `D=4` decomposition
  (`(4)` or `(2,2)`) exhaustively for `L=4,8` and on 3000 deterministic
  balanced samples for `L=12`; primitive `D>=4` sanity on the same ranges.
- [D] limited targeted constructive single-swap search and limited random
  `(2,3)` search (negative evidence recorded).
- [E] pinned `m=39` `(2,2)` witness consistency (`D_g(4)=4`, decomposition
  and intersection structure `(k,s)=(0,0)`).

Run:
`python3 -I docs/research/verify_506_bl_balanced_23struct.py`
prints `OK (101264 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23struct.py --mutate`
prints `MUTATION FAIL (2 bad cases): D<4 allowed for balanced (2,3)` and
exits 1.

## References

- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)
- [bl-balanced-d2next-family-506-audit.md](bl-balanced-d2next-family-506-audit.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Prove a sharper structural constraint on which `D` values are
compatible with balanced composition/profile for `(e1,e2)=(2,3)` or `(3,3)`
(beyond floor+triangle), or give a targeted constructive search for a
`(2,3)` non-`SEP*` witness at `L>=60` (first Phi-uncertified).

**Result:** [proved] For a balanced primitive non-rotation pair with two
closest alignments at distances `e1,e2`,
`D_g(delta)=e1+e2-2k+s` with `k=|M1∩M2|`, `s` the number of common mismatch
positions where the two rotated-`g` letters differ. Combined with the
balanced floor `D>=4` and triangle `D<=e1+e2`, this leaves only
`(k,s,D) in {(0,0,5),(1,1,4)}` for `(2,3)`, and
`(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` for `(3,3)`. [proved] For
balanced words, `D_w(h)=4` decomposes only as one 4-change cycle or two
2-change cycles; the two-2-change case imposes a mod-`m` run-contribution
balance condition but is not excluded (consistent with the known `(2,2)`
family). [numerical/negative] A limited deterministic constructive
single-swap search (`S_m` base, `L` up to 240) found no `(2,3)/(3,3)`
candidate; a 20000-sample random balanced search at
`L in {60,72,80,120,160}` found no `(2,3)` pair. No non-`SEP*` witness was
found.

**Epistemic class:** [proved] elementary Hamming/intersection identity and
cycle-partition argument; [proved arithmetic] Phi thresholds; [numerical]
finite exhaustive/sampled checks and limited targeted search. Not
Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition primitive
pairs; imported balanced-floor/triangle/Phi facts as cited.

**Evidence:** [verify_506_bl_balanced_23struct.py](verify_506_bl_balanced_23struct.py)
(`OK (101264 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** limited single-swap and random
searches found no `(2,3)` non-`SEP*` witness (negative evidence only). No
attempt to prove non-existence of `(2,3)/(3,3)` non-`SEP*` pairs, no O1 /
`L_cp` / residual-menu resolution, no larger structured-family search
beyond the single-swap window.

**Recommended next packet:** [judgement] (a) attempt a constructive
`(2,3)` family analogous to the `(2,2)` `rho=4k` family: choose explicit
deviation sets realizing `(k,s,D)=(1,1,4)` or `(0,0,5)` and test the
resulting `rho=4k` term pattern / beta lower bound for `L>=60`; (b) if a
witness appears, check O1/`L_cp` and residual-menu obligations explicitly
and do not treat non-`SEP*` alone as residual membership.

**Branch:** `research/506-s51-bl-balanced-23struct-20261229`
**Commit:** (this commit)

# `B = L` balanced `D=4` upgrade and the first explicit non-`SEP*` `(2,2)` witness (exactly `epsilon = 1/20`)

Status: **small exact research note (one proved balanced floor, one explicit
non-`SEP*` balanced witness); not Lean-checked; no milestone 2 closure
claim.** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-d2next-20261229`, based on
`origin/optimal-noisy`. It upgrades the checked `(e1,e2)=(2,2)` conclusion of
[bl-balanced-d2-obstruction-506.md](bl-balanced-d2-obstruction-506.md) from
finite-checked to proved, and finds an explicit balanced equal-composition
primitive pair with `beta > 0.40`. No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4` is a word length, `4 | L`, and a balanced equal-composition word
has `n_a(w) = L/4` for every `a in {A,C,G,T}`. `S,g in P_L` are primitive
circular length-`L` words (singleton own-length `L`-spectrum fibre, i.e.
rotation-primitive), not rotations of each other. `mm` is Hamming distance,
`rot_rho` is cyclic rotation, `e_rho := mm(rot_rho g,S)`,
`e_(1) <= ... <= e_(L)` is the sorted alignment profile,
`beta(g,S) = sum_rho f^{e_rho}`, and `f=(sqrt(57)+1)/30`
(`ln(1/f) >= 1.255`). A non-`SEP*` pair is one with `beta > 0.40`.

For a word `w` and a nonzero shift `h (mod L)`, `D_w(h) := mm(w,rot_h w)`.

Imported:
- Primitive `w` and nonzero `h` have `D_w(h) != 0`; the refined floor below
  strengthens the earlier `D >= 2` statement.
- Balanced composition, the profile-sum identity
  `sum_rho e_rho = 3L^2/4`, and the C-e2 sufficient certificate
  (C-e2 from [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md) Prop. 1).

## 1. A proved balanced floor: `D_w(h) not in {1,2,3}` [proved]

**Lemma (proved).** Let `w` be a length-`L` circular word with
`n_a(w)=L/4` for every `a in {A,C,G,T}`, and let `h not= 0 (mod L)`.
Then `D_w(h) not= 1,2,3`. If `w` is also primitive, then `D_w(h) >= 4`.

*Proof sketch.* Let `d := gcd(L,h)`, so the cycles have length
`m := L/d` and there are `d` cycles. `D_w(h)` counts, per cycle, the number
of cyclic letter changes. A nonconstant cycle contributes at least 2
changes, so `D=1` is impossible. If `D=2` or `D=3`, exactly one cycle is
nonconstant: a cycle with 2 changes has exactly two run-letters
`X != Y` (run lengths `r` and `m-r` with `0<r<m`), while a cycle with 3
changes has exactly three distinct run-letters.

For `D=2`, the other cycles are constant. The letter `W` outside
`{X,Y}` can only come from constant cycles, so `m*c_W = L/4 = d*m/4`,
hence `c_W = d/4` must be an integer. For the letter `X`, its total count
is `m*c_X + r = d*m/4`, so `r = m*(d/4 - c_X)` is a multiple of `m`,
contradicting `0 < r < m`.

For `D=3`, apply the same count argument to any run letter of the nonconstant cycle (one of `X,Y,Z`): `r_i + m*c = d*m/4`, so `r_i` is a multiple of `m`, contradicting `0 < r_i < m`. Hence no `D=2,3` occurs.
Primitive `w` additionally excludes `D=0`, which would mean
`rot_h w = w`, a nontrivial period. QED. ∎

## 2. `D_g(delta) = 4` is proved for `(e1,e2)=(2,2)` [proved]

Let `S,g` be a balanced equal-composition primitive non-rotation pair with
`e_(1)=e_(2)=2`. Choose two distinct rotations `rho1,rho2` of `g` with
`e_{rho1}=e_{rho2}=2`; then `delta := rho2-rho1 not= 0 (mod L)`.

By rotation isometry,
`D_g(delta) = mm(g,rot_delta g) = mm(rot_{rho1}g,rot_{rho2}g)`
so the Hamming triangle inequality gives
`D_g(delta) <= mm(rot_{rho1}g,S) + mm(S,rot_{rho2}g) = 2+2 = 4`.
The lemma gives `D_g(delta) >= 4`. Hence `D_g(delta) = 4`.

This upgrades the checked `D=4` invariant of
[bl-balanced-d2-obstruction-506.md](bl-balanced-d2-obstruction-506.md) to
a proved statement under the balanced equal-composition primitive hypotheses.

## 3. The first explicit non-`SEP*` `(2,2)` witness [proved witness + numerical family]

Define, for `m >= 2` and `L := 4m`,
`S_m = "CGTA" + ("TGCA")^(m-1)`,
and `g_m` as `S_m` with the letters at positions 0 and 4 swapped
(0-indexed).

* `S_m` and `g_m` are balanced: every letter occurs exactly `m = L/4` times.
* [numerical, checked for `m=2..45` by the verifier; not a general proof]
  `S_m` and `g_m` are primitive and not rotations in the checked range.
  (The construction makes the deviation from the 4-periodic baseline
  `("TGCA")` repeated local: `S_m` deviates only at positions 0 and 2,
  while `g_m` deviates only at positions 2 and 4; the verifier also checks
  rotation-distinctness.)
* [numerical, checked for `m=2..45`] For `k=0,...,m-1`, the alignments
  `rho=4k` satisfy `e_{rho} = 2` for `k=0,1` and `e_{rho} = 4` for
  `k=2,...,m-1`.

Therefore, in the checked range `m=2..45`,
`beta(S_m,g_m) >= 2 f^2 + (m-2) f^4`
[proved algebraically from the displayed `rho=4k` term values and
nonnegativity of the remaining terms]. For `m >= 39`, this lower bound
exceeds `0.40` ([A] check: `2 f^2 + 37 f^4 > 0.40`). Hence every checked
`m >= 39` (and every larger `m` for which the same `rho=4k` term pattern
holds) yields a balanced equal-composition primitive non-`SEP*` pair at
length `L=4m`. The note does not prove the term pattern for all `m >= 2`;
it records the explicit `m=39` witness and the checked `m=2..45` family.

The explicit `m=39`, `L=156` witness has exact profile
`[2,2,4,...,4,152,...,152,156,...,156]` with counts
`{2: 2, 4: 37, 152: 38, 156: 79}`,
so
`beta = 2 f^2 + 37 f^4 + 38 f^152 + 79 f^156
      = 0.40653232439424564 > 0.40`.
For `m=38` the same construction stays below `0.40`
(`beta = 0.3999353348...`).

This gives an explicit balanced equal-composition primitive non-`SEP*`
`(e1,e2)=(2,2)` witness (and a checked family of such witnesses for
`m=39..45`). It does **not** refute O1 of
[bl-balanced-residual-506.md](bl-balanced-residual-506.md): O1 asks for such
a pair with `L > L_cp(C,k)` (a vastly larger threshold). The witness only
shows that the non-`SEP*` condition is satisfiable by balanced
equal-composition primitive `(2,2)` pairs at moderate length.

## 4. Finite checks [numerical/evidence]

Verifier: [verify_506_bl_balanced_d2next.py](verify_506_bl_balanced_d2next.py)
(stdlib only, deterministic; `--mutate` exits 1). It checks:

- [B] all balanced words of lengths 4 and 8 exhaustively have no
  `D_w(h) in {1,2,3}`; primitive ones have `D_w(h) >= 4`.
- [C] exhaustive `L=8` balanced primitive canonical pairs: 30 pairs with
  `(e1,e2)=(2,2)`; all have `D=4`, exactly two alignments at distance 2,
  and `beta < 0.40`. Maximum beta `0.1692583...`.
- [D] exhaustive `L=12` balanced primitive canonical pairs (via the
  `D=4`/shift construction): 540 pairs with `(e1,e2)=(2,2)`; all have
  `D=4`, exactly two alignments at distance 2, and `beta < 0.40`.
  Maximum beta `0.1691297...`.
- [E] the explicit family for `m=2..45`: balanced, primitive,
  non-rotation, low terms as stated; the lower-bound crossing is at
  `m=39`; the `m=39` profile is pinned; the `L=156` witness has
  `beta=0.40653232439424564`, `sum e_rho = 3L^2/4`, and `D_g(4)=4`.

These finite ranges do not prove non-existence for `L=12` or smaller: the
`L=8` and `L=12` exhaustive checks are evidence within their ranges, and
the `L=156` witness is an explicit existence result.

## 5. What this does not claim

- No Lean-checked statement.
- No claim of the minimal length of any balanced non-`SEP*` pair; in
  particular `L=156` is not claimed globally minimal.
- No claim that the explicit family is a resolved `B=L` contest-residual
  member; that would require the remaining `U_BL(n,delta)` guards and
  menu items, and O1 additionally requires `L > L_cp(C,k)`.
- No proof that the `rho=4k` term pattern holds for all `m>=2` (it is
  checked for `m=2..45` and pinned at `m=39`).
- No general lower bound on sample complexity.
- No decision of the next candidates `(2,3)` or `(3,3)`.
- No milestone 2 closure claim, and no claim that the earlier finite
  "no non-`SEP*` witness found" statements are globally valid.

## 6. Evidence / verifier

Run:
`python3 -I docs/research/verify_506_bl_balanced_d2next.py`
prints `OK (38525 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_d2next.py --mutate`
prints `MUTATION FAIL (571 failures)` and exits 1.

## References

- [bl-balanced-d2-obstruction-506.md](bl-balanced-d2-obstruction-506.md)
- [bl-balanced-d2-obstruction-506-audit.md](bl-balanced-d2-obstruction-506-audit.md)
- [bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md)
- [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Upgrade the `B=L` balanced `(e1,e2)=(2,2)` follow-up: prove
or refute `D_g(delta)=4` for all balanced equal-composition primitive
`(e1,e2)=(2,2)` pairs, and decide whether `(2,2)` can be non-`SEP*`
under that constraint.

**Result:** [proved] `D_g(delta)=4` for all balanced equal-composition
primitive `(e1,e2)=(2,2)` pairs (via a new proved balanced floor
`D_w(h) not= 1,2,3` and `D_w(h)>=4` for primitive `w`). [proved witness +
numerical family] The `(2,2)` case can be non-`SEP*`: the explicit
`m=39` (`L=156`) witness has `beta=0.40653232439424564 > 0.40`, and the
checked family `S_m = "CGTA" + ("TGCA")^(m-1)`, `g_m = swap(S_m,0,4)` has
the required `rho=4k` term pattern for `m=2..45` (with `beta > 0.40` for
`m=39..45`, `beta < 0.40` for `m<=38`). The exhaustive `L=8` and `L=12`
finite checks still find no non-`SEP*` `(2,2)` pair.

**Epistemic class:** [proved] balanced floor and `D=4` for `(2,2)`;
[proved algebraic lower bound from checked term pattern / explicit witness]
`m=39` non-`SEP*` witness; [numerical] family term pattern checked for
`m=2..45` and finite exhaustive/sampled checks. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; balanced equal-composition `B=L` primitive pairs
(`4|L`, `n_a=L/4`, `sum e_rho=3L^2/4`); `(e1,e2)=(2,2)` focus.

**Evidence:** [verify_506_bl_balanced_d2next.py](verify_506_bl_balanced_d2next.py)
(`OK (38525 checks)`); `--mutate` fails (571 failures).

**Failed approaches / judgement:** [judgement] the earlier finite-only
reading "all checked `(2,2)` pairs are SEP*" is false as a general claim;
the family gives explicit non-`SEP*` pairs at `L=156` (and checked
`m=39..45`). This does not address O1's `L > L_cp(C,k)` condition. No
attempt was made to decide `(2,3)/(3,3)` or to prove the family term
pattern for all `m`.

**Recommended next packet:** [judgement] (a) prove the family
`rho=4k` term pattern for all `m>=2` (or give a direct proof that it holds
for all large `m`) so the non-`SEP*` existence becomes a fully proved
infinite family, while keeping O1's `L > L_cp(C,k)` condition explicit; (b)
test whether these family pairs satisfy the remaining `B=L` residual
conditions (tau_*-separation / `U_BL` guards / near-period-resolution
menus) rather than treating non-`SEP*` alone as residual membership; (c)
decide the next candidate `(2,3)`/`(3,3)` as a separate packet.

**Branch:** `research/506-s51-bl-balanced-d2next-20261229`
**Commit:** (this commit)

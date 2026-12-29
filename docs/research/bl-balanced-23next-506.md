# `B = L` balanced next candidates `(2,3)` and `(3,3)`: `D`-window obstruction and finite checks (exactly `epsilon = 1/20`)

Status: **small exact research note (one proved `D`-window constraint for the
next remaining balanced candidates, plus finite exhaustive/sampled checks; no
non-`SEP*` witness found; not Lean-checked; no milestone 2 closure claim).**
Session 51, 2026-12-29, branch `research/506-s51-bl-balanced-23next-20261229`,
based on `origin/optimal-noisy`. It follows the merged `(2,2)` note
[bl-balanced-d2next-506.md](bl-balanced-d2next-506.md) by treating the next
small full-profile candidates `(e1,e2)=(2,3)` and `(3,3)`. No leaf label is
changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` words with singleton own-length `L`-spectrum fibre, not
rotations of each other, with balanced equal composition
`n_a(S)=n_a(g)=L/4` (so `Q=L^2/4` and `sum_rho e_rho = 3L^2/4`).

`e_rho := mm(rot_rho g,S)`, sorted `e_(1) <= ... <= e_(L)`,
`e1 := e_(1)`, `e2 := e_(2)`. `D_g(h) := mm(g,rot_h g)` for a nonzero shift
`h (mod L)`. `f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`,
`beta(g,S)=sum_rho f^{e_rho}`. A non-`SEP*` pair is one with `beta(g,S) > 0.40`.

Imported:
- Balanced floor: for balanced primitive `w` and nonzero `h`,
  `D_w(h) notin {1,2,3}` and `D_w(h) >= 4`
  ([bl-balanced-d2next-506.md](bl-balanced-d2next-506.md), Lemma 1). [proved]
- Triangle inequality for two closest alignments `rho1,rho2`,
  `delta := rho2-rho1 != 0 (mod L)`:
  `D_g(delta) = mm(rot_{rho1}g,rot_{rho2}g) <= e_{rho1}+e_{rho2} = e1+e2`.
  [proved]
- Full-profile polarization upper bound `beta <= f^{e1}+f^{e2}+Phi(L,e1,e2)`
  and the profile-sum identity
  ([bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)).
  [proved]
- For `(2,2)` this pins `D_g(delta)=4` and yields an explicit non-`SEP*`
  witness family (checked for `m=2..45`, witness at `L=156`), while O1
  (`L > L_cp(C,k)`) remains open
  ([bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)).

## 1. Proved `D`-window for `(2,3)` and `(3,3)`

**Proposition (proved).** Let `S,g` be a balanced equal-composition primitive
non-rotation pair and let `delta` be the shift between the two closest
alignments.

1. If `(e1,e2)=(2,3)`, then `D_g(delta) in {4,5}`.
2. If `(e1,e2)=(3,3)`, then `D_g(delta) in {4,5,6}`.

*Proof.* The balanced floor gives `D_g(delta) >= 4` since `g` is primitive and
balanced and `delta != 0 (mod L)`. The triangle inequality gives
`D_g(delta) <= e1+e2`. For `(2,3)` this is `4 <= D_g(delta) <= 5`; for
`(3,3)` this is `4 <= D_g(delta) <= 6`. QED. ∎

**Obstruction to the `(2,2)` pinning trick.** [proved, structural]
For `(2,2)` the floor and triangle meet (`4 <= D <= 4`), pinning `D=4`.
For `(2,3)` and `(3,3)` the triangle upper bound is loose by 1 and 2
respectively, so the same argument yields only a window. The finite checks
below show both/all values in these windows occur, so no single-value `D`
pinning is possible from these two bounds alone.

## 2. Full-profile upper-bound status [proved algebra + finite arithmetic]

The full-profile polarization upper bound (imported, [proved]) certifies
`beta <= 0.40` for a feasible balanced `(e1,e2)` whenever
`f^{e1}+f^{e2}+Phi(L,e1,e2) <= 0.40`. For the two candidates treated here:

- `(2,3)`: certified for every checked `L <= 56` (`4|L`); first uncertified at
  `L=60` (`Phi` upper bound `= 0.40529077936600205 > 0.40`, previous
  `L=56`: `0.3821430038912525 <= 0.40`). [numerical arithmetic check]
- `(3,3)`: certified for every checked `L <= 68`; first uncertified at
  `L=72` (`0.416660044231332 > 0.40`, previous
  `L=68`: `0.3935122643907526 <= 0.40`). [numerical arithmetic check]

(Reference: `(2,2)` first uncertified at `L=20`, as in the full-profile note.)

This does **not** produce a non-`SEP*` witness: the bound is an upper
bound; being uncertified means only that the polarization bound alone does
not force `beta <= 0.40`.

## 3. Finite exhaustive checks [numerical/evidence]

Verifier:
[verify_506_bl_balanced_23next.py](verify_506_bl_balanced_23next.py)
(stdlib only, deterministic; `--mutate` exits 1).

### 3a. Exhaustive `L=8` balanced primitive canonical pairs

Among the 312 primitive balanced canonical classes (C(8;2,2,2,2)=2520
balanced words total):

- `(2,3)`: 96 canonical pairs. `D` values `{4: 46, 5: 50}`. Maximum beta
  `0.1054506118`. All `beta < 0.40`.
- `(3,3)`: 384 canonical pairs. `D` values `{4: 74, 5: 52, 6: 258}`.
  Maximum beta `0.0533285222`. All `beta < 0.40`.

Every found pair has `D >= 4`, `D <= e1+e2`, and satisfies the profile-sum
identity `sum e_rho = 3L^2/4`.

### 3b. Exhaustive `L=12` balanced primitive pairs (via the `D`/shift construction)

Among the 30798 primitive balanced canonical classes (C(12;3,3,3,3)=369600
balanced words total), the complete `D/shift` construction (enumerating all
canonical bases, all rotations, all shifts with `D in {4,...,e1+e2}`, and all
e1-position modifications realising `e2`) finds:

- `(2,3)`: 72 canonical pairs. `D` values `{4: 18, 5: 54}`. Exactly one
  alignment at distance 2 and one at distance 3 in every found pair
  (`n1=1, n2=1`). Maximum beta `0.1050665856`. All `beta < 0.40`.
- `(3,3)`: 288 canonical pairs. `D` values `{4: 12, 5: 57, 6: 219}`.
  Exactly two alignments at distance 3 in every found pair (`n1=n2=2`).
  Maximum beta `0.0469950389`. All `beta < 0.40`.

Every found pair is balanced, primitive, non-rotation, has `D >= 4`,
`D <= e1+e2`, and satisfies `sum e_rho = 3L^2/4`.

### 3c. Sampled balance-preserving search (no witness) [numerical]

A deterministic balance-preserving sampled search (2-swaps and 3-cycles from
random balanced primitive `g`, lengths
`L in {20,40,60,72,80,100,120,160,200}`, 200 base words per length, 60
candidates per mutation type) found no non-`SEP*` `(2,3)` or `(3,3)` pair.
In this narrow perturbation search (identity-alignment 2/3-mismatch
mutations only) no candidate with sorted profile starting `(2,3)` or `(3,3)`
was encountered at all (so no above-`0.40` candidate was recorded either).
This search is small and not exhaustive; it is **not** evidence of
nonexistence.

## 4. What this does not claim

- No non-`SEP*` witness is exhibited for `(2,3)` or `(3,3)`.
- No proof that `(2,3)` or `(3,3)` balanced non-`SEP*` pairs do not exist.
- No proof of a `D` value pinning for `(2,3)` or `(3,3)` (the window is real).
- No proof that the `n1/n2` patterns seen at `L=8,12` hold in general.
- No claim about larger `L` beyond the reported finite checks and the
  Phi-arithmetic crossing.
- No Lean-checked statement.
- No general lower bound on sample complexity.
- No BAL-BL-SEP / O1 closure and no milestone 2 closure claim.

## 5. Evidence / verifier

Run:
`python3 -I docs/research/verify_506_bl_balanced_23next.py`
prints `OK (39748 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23next.py --mutate`
prints `MUTATION FAIL (691 failures)` and exits 1.

## References

- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [bl-balanced-d2-obstruction-506.md](bl-balanced-d2-obstruction-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** For the next remaining balanced `B=L` candidates `(e1,e2)=(2,3)`
and `(3,3)`, determine `D` constraints / obstruction or an explicit non-`SEP*`
witness, with finite checks.

**Result:** [proved] The balanced-floor + triangle argument gives
`D_g(delta) in {4,5}` for `(2,3)` and `D_g(delta) in {4,5,6}` for `(3,3)`;
unlike `(2,2)`, the triangle is loose, so no single-value `D` pin follows and
both/all window values occur in finite checks (structural obstruction to the
`(2,2)` pinning trick). [numerical] Full-profile Phi first leaves `(2,3)`
uncertified at `L=60` and `(3,3)` at `L=72`. [numerical/evidence] Exhaustive
`L=8` and exhaustive `L=12` `D/shift`-construction checks find no non-`SEP*`
`(2,3)` or `(3,3)` pair (max beta `0.10545` / `0.10507` for `(2,3)`,
`0.05333` / `0.04700` for `(3,3)`), with the full `D` windows realized. A small
balance-preserving sampled search up to `L=200` finds no witness.

**Epistemic class:** [proved] `D`-window constraints and the obstruction to
the `(2,2)` pin; [numerical] Phi crossing arithmetic and finite
exhaustive/sampled checks. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; balanced equal-composition `B=L` primitive pairs
(`4|L`, `n_a=L/4`, `sum e_rho=3L^2/4`).

**Evidence:** [verify_506_bl_balanced_23next.py](verify_506_bl_balanced_23next.py)
(`OK (39748 checks)`); `--mutate` fails (691 failures).

**Failed approaches / judgement:** [judgement] the `(2,2)` D-pinning argument
does not extend to `(2,3)/(3,3)` because `e1+e2` is strictly above the
balanced floor 4; direct non-`SEP*` witness search (family perturbation and
balance-preserving swaps/cycles up to `L=200`) found no witness, but the
search is small and the Phi bound leaves room from `L>=60`/`L>=72`, so this
is not evidence of nonexistence.

**Recommended next packet:** [judgement] (a) prove a structural constraint on
which `D in {4,5}` / `{4,5,6}` values are compatible with balanced
equal-composition and the `e_(1),e_(2)` profile (e.g. a sharper lower/upper
bound using the actual mismatch-set combinatorics rather than only
floor+triangle), or (b) do a larger targeted search for a `(2,3)` non-`SEP*`
witness at `L>=60` (the first Phi-uncertified length), keeping O1's
`L > L_cp(C,k)` caveat explicit.

**Branch:** `research/506-s51-bl-balanced-23next-20261229`
**Commit:** (this commit)

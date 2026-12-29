# `B = L` balanced `(2,4)` direct `D`-constraint realization at `L >= 196` (exactly `epsilon = 1/20`)

Status: **small exact research note (explicit realizable balanced `(2,4)` family
in the first `Phi`-uncertified range, plus bounded non-`SEP*` search); not
Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-l200-construct-20261229`, based on
`origin/optimal-noisy`. It attempts a direct `D`-constraint realization of a
balanced equal-composition primitive pair with closest alignments
`(e1,e2)=(2,4)` at `L>=196` (the first `Phi`-uncertified `(2,4)` range in the
full-profile sandwich). The construction is explicit and realizable; the bounded
search finds no non-`SEP*` `(2,4)` witness. No leaf label is changed. Scope
lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` words with singleton own-length `L`-spectrum fibre, not
rotations of each other. Balanced equal-composition:
`n_a(S)=n_a(g)=L/4` for every `a in {A,C,G,T}`, hence
`Q=L^2/4` and `sum_rho e_rho = 3L^2/4`.

`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)` sorted profile,
`e1=e_(1)`, `e2=e_(2)`, `a=e1+e2`. `f=(sqrt(57)+1)/30`,
`ln(1/f)>=1.255`. `beta(g,S)=sum_rho f^{e_rho}`. Non-`SEP*` means
`beta>0.40`.

Imported:
- full-profile polarization sandwich and `(2,4)` `Phi`-uncertified range
  `L>=196` ([bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md));
- balanced floor `D_w(h) notin {1,2,3}`, hence `D_w(h)>=4` for primitive
  balanced `w` ([bl-balanced-d2next-506.md](bl-balanced-d2next-506.md));
- orbit/Lipschitz deficit and `D=D_g(delta)<=a`
  ([bl-logclose-orbit-506.md](bl-logclose-orbit-506.md),
  [bl-balanced-orbit-polar-506.md](bl-balanced-orbit-polar-506.md));
- explicit d2next `g_m` family
  ([bl-balanced-d2next-506.md](bl-balanced-d2next-506.md),
  [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)).

## 1. `Phi` threshold for `(2,4)` [proved arithmetic]

For `(e1,e2)=(2,4)`, the full-profile upper bound (polarized maximum, imported)
is
`U_{2,4}(L) := f^2 + f^4 + Phi(L,2,4)`.
For `4|L`:

| `L` | `U_{2,4}(L)` | `Phi` certificate |
|---:|---:|---|
| 192 | `0.3978773555...` | certified `SEP*` (`<=0.40`) |
| 196 | `0.4044743455...` | **uncertified** (`>0.40`) |
| 200 | `0.4110713351...` | uncertified |

Thus `L=196` is the first `Phi`-uncertified `(2,4)` length (`U_{2,4}(L)<=0.40`
for all checked `4|L <= 192`, and `U_{2,4}(196)>0.40`). [proved arithmetic,
verifier A]

The `(2,4)` case is Lemma-S feasible at these lengths (`d2_log(196)=5.924...>4`).
The Phi-maximal profile at `L=196` is
`e_1=2, e_2=...=e_50=4, e_51=194, e_52=...=e_196=196`,
with `beta = f^2 + 49*f^4 + f^194 + 145*f^196 = 0.4044743455...`.

## 2. Direct `D`-constraint realization [explicit construction]

For a balanced primitive pair with `(e1,e2)=(2,4)`, two closest alignments
`rho1=0, rho2=delta` satisfy `D := D_g(delta) = mm(g,rot_delta g) <= a = 6` and
`D>=4` by the balanced floor. Therefore the direct `D`-constraint realization
has `D in {4,5,6}`.

Take `m>=5`, `L=4m`, and use the d2next balanced near-periodic `g_m`:
`g_m := "TGTACGCA" + ("TGCA")^(m-2)` (length `L`, balanced, primitive in the
checked range; same string as
[bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)).
Define `S_m` as `g_m` with positions `0,6` swapped:
`S_m := "CGTACGTA" + ("TGCA")^(m-2)`.

Then `mm(g_m,S_m)=2` (the swap), `S_m` is balanced, and `D_{g_m}(4)=4`
(checked by the verifier for the listed `m`; the string is a two-position
perturbation of the 4-periodic `("TGCA")^m` base). For the first
`Phi`-uncertified length `L=196` (`m=49`) this gives the explicit profile

`{2:1, 4:2, 6:46, 190:47, 194:2, 196:98}`,

hence `(e1,e2)=(2,4)`, `sum e_rho = 3L^2/4 = 28812`, and
`beta = 0.1190635411... < 0.40` (SEP*).

The same explicit family is verified for `m=5,10,20,30,40,49,60` with profile
shape
`{2:1, 4:2, 6:m-3, L-6:m-2, L-2:2, L:2m}` (checked by the verifier for these
`m`; the shape is recorded as a finite-family observation, not proved here for
all `m>=5`). [explicit witness + finite-checked family]

This is a **direct `D`-constraint realization** of a balanced `(2,4)` pair at
`L>=196`: `D=4`, `delta=4`, `a=6`, `D<=a`, and the balanced floor is satisfied.

## 3. Bounded non-`SEP*` search (no witness found) [finite-checked]

Bounded searches (deterministic, stdlib-only verifier):

- Exhaustive over all `D`-admissible swaps of `g_m` (`D in {4,5,6}`) for
  `L=40,80`: many `(2,4)` pairs occur, but the best beta is `0.11906...`
  (profile `{2:1,4:2,6:..., ...}`), far below `0.40`.
- `L=196` (`m=49`, direct `D=4,delta=4` realization): 188 swaps satisfy the
  `D=4,delta=4` distance constraint, of which 94 give `(2,4)`, all with
  `beta=0.11906...` and the same `{2:1,4:2,6:46,190:47,194:2,196:98}` shape.
  No non-`SEP*` `(2,4)` found. The verifier samples these candidates
  deterministically.
- A small random near-periodic balanced search at `L=40` (20 perturbations + 66
  structured swaps, `delta<=20`, `D in {4,5,6}`) found no non-`SEP*` `(2,4)`.

These are finite checks only. They do **not** prove that no balanced non-`SEP*`
`(2,4)` pair exists at `L>=196`.

## 4. Obstruction / gap to a non-`SEP*` `(2,4)` witness [proved arithmetic + finite observation]

At `L=196` a non-`SEP*` `(2,4)` profile would need beta above `0.40`, but the
Phi maximum is only `0.4044743455...` and is achieved only by the extreme
profile with 49 alignments at distance 4, one at 2, one at 194, and 145 at 196.
Equivalently it needs 50 alignments at distance `<=4`.

The explicit `g_m` swap construction realizes `(2,4)` but yields only 3
alignments at distance `<=4` (distances 2,4,4) and places most mass at 6 and
`L-6` rather than 4 and `L`. The D-constraint is satisfied (`D=4<=6`) but the
resulting profile is far from the Phi-maximal polarization. This is an
obstruction for this construction route, not a proof that no non-`SEP*` `(2,4)`
witness exists.

## 5. What this does not claim

- No non-`SEP*` balanced `(2,4)` witness is exhibited.
- No proof that no balanced non-`SEP*` `(2,4)` pair exists.
- No proof of the profile shape for all `m>=5` (only checked for listed `m`).
- No closure of BAL-BL-SEP, O1/O2/O3, or milestone 2.
- No general lower bound, no Lean-checked statement.

## 6. Evidence / verifier

Verifier:
[verify_506_bl_balanced_24_l200_construct.py](verify_506_bl_balanced_24_l200_construct.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] `Phi` threshold for `(2,4)`: certified through `L=192`, uncertified at
  `L=196/200`; first uncertified is `L=196`.
- [B] explicit family `g_m,S_m` for `m=5,10,20,30,40,49,60`: balanced,
  primitive, swap at `(0,6)`, `D_g(4)=4`, profile has `(e1,e2)=(2,4)`, exact
  profile shape for `m=5,10,49`, sum identity `3L^2/4`, and beta `<0.40`.
- [C] bounded D-constraint swap search: exhaustive for `L=40,80`; deterministic
  sampled `D=4,delta=4` swaps for `L=196`; no non-`SEP*` `(2,4)` found.
- [D] small random near-periodic search at `L=40` finds no non-`SEP*` `(2,4)`.
- [E] D-constraint sanity (`D_g(4)=4`, floor `D>=4` on sample deltas, triangle
  `D<=a`).

Run: `python3 -I docs/research/verify_506_bl_balanced_24_l200_construct.py`
prints `OK`.
Mutation: `python3 -I docs/research/verify_506_bl_balanced_24_l200_construct.py --mutate`
prints `MUTATION FAIL ...` and exits 1.

## References

- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)
- [bl-balanced-orbit-polar-506.md](bl-balanced-orbit-polar-506.md)
- [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md)
- [bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt an explicit balanced `(2,4)` construction/witness at
`L>=196` (first `Phi`-uncertified range) using direct `D`-constraint
realization.

**Result:** [explicit witness + finite-checked family] Realized a balanced
`(2,4)` pair at `L=196` by direct `D`-constraint realization: take the d2next
`g_m` (`m=49`, `D_{g_m}(4)=4`) and swap positions `0,6` to obtain `S_m`,
giving profile `{2:1,4:2,6:46,190:47,194:2,196:98}`, `(e1,e2)=(2,4)`,
`beta=0.11906...<0.40`. The same family is verified for
`m=5,10,20,30,40,49,60`. [proved arithmetic] `L=196` is the first
`Phi`-uncertified `(2,4)` length (`U_{2,4}(192)<=0.40 < U_{2,4}(196)=0.40447`).
[finite-checked] Bounded D-admissible swap searches (exhaustive for
`L=40,80`; deterministic `D=4,delta=4` sample for `L=196`; small random
near-periodic search at `L=40`) found no non-`SEP*` `(2,4)` witness.

**Epistemic class:** explicit finite-checked construction/realization +
bounded search evidence + proved arithmetic threshold. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; balanced equal-composition `B=L` primitive pairs (`4|L`,
`n_a=L/4`); imported `Phi`/orbit/floor facts cited above.

**Evidence:** [verify_506_bl_balanced_24_l200_construct.py](verify_506_bl_balanced_24_l200_construct.py)
(`OK (146 checks)`); `--mutate` fails.

**Failed approaches / obstruction:** The direct `D=4` swap realization gives
`(2,4)` but only 3 alignments at `<=4` (beta `0.119`), far from the
Phi-maximal non-`SEP*` requirement of 50 alignments at `<=4` at `L=196`. No
non-`SEP*` `(2,4)` witness was found in the bounded searches.

**Recommended next packet:** [judgement] either (a) prove the family profile
shape for all `m>=5` and/or prove a structural upper bound showing D=4
near-periodic `(2,4)` swaps cannot produce >=50 alignments at distance <=4, or
(b) search for a non-`SEP*` `(2,4)` witness using a different D-realization
(D=5/6 or non-swap S) under the orbit/deficit constraints; keep O1/`L_cp` and
non-closure explicit.

**Branch:** `research/506-s51-bl-balanced-24-l200-construct-20261229`
**Commit:** (this commit)

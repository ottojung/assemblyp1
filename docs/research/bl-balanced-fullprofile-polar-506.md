# `B = L` balanced full-profile polarization (exactly `epsilon = 1/20`)

Status: **small exact research note (one full-profile polarization inequality:
upper and lower sandwich on `beta` for balanced equal-composition pairs);
not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-29,
branch `packet-506-bl-balanced-fullprofile-polar-s51`, based on
`origin/optimal-noisy`. It uses the complete sorted alignment profile and the
balanced sum identity `sum_rho e_rho = 3L^2/4` (not just the two closest
alignments or an orbit truncation). No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` words with singleton own-length `L`-spectrum fibre, not
rotations of each other. Balanced equal-composition:
`n_a(S)=n_a(g)=L/4` for every `a in {A,C,G,T}`, hence
`Q(S,g)=sum_a n_a(S)n_a(g)=L^2/4` and `sum_rho e_rho = L^2-Q = 3L^2/4`
(profile-sum identity, [bl-logclose-profile-506.md](bl-logclose-profile-506.md)).

`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)` sorted profile,
`e1 := e_(1)`, `e2 := e_(2)`, `a := e1+e2`. `f=(sqrt(57)+1)/30`,
`ln(1/f) >= 1.255`. `beta(g,S)=sum_rho f^{e_rho}`. A pair is non-SEP* when
`beta(g,S) > 0.40`. Thresholds `d_log(L)=ln(L/0.40)/1.255`,
`d2_log(L)=ln((L-1)/0.115)/1.255`.

Balanced composition implies `e1 >= 2`: a single Hamming mismatch between two
equal-composition words would force the mismatched letters to be equal, a
contradiction (R-BBFP-1). Hence no balanced pair has `e1=1` (and in
particular no `(1,1)` profile occurs).

Imported:
- profile-sum identity and log-close bounds `e1 < d_log(L)`,
  `e2 < d2_log(L)` for non-SEP* pairs
  ([bl-logclose-profile-506.md](bl-logclose-profile-506.md)).
- C-e2 sufficiency: `e2 >= d2_log(L)` implies `beta <= 0.40`
  ([bl-balanced-ce2-506.md](bl-balanced-ce2-506.md)).
- Orbit/polarization deficit for balanced pairs
  ([bl-balanced-orbit-polar-506.md](bl-balanced-orbit-polar-506.md),
  [bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md)).

## 1. Lemma (full-profile polarization sandwich)

Let `S,g` be a balanced equal-composition non-rotation pair, and let
`e_(1) <= ... <= e_(L)` be its sorted alignment profile. Set
`n := L-2` and `M := 3L^2/4 - e1 - e2` (the total mass carried by the
`L-2` farthest alignments, forced by the profile-sum identity).

**Upper bound (polarization maximum).** Since `f^x` is convex and decreasing
in `x`, for a fixed sum `M` with each far term `x_i` in `[e2, L]`, the sum
`sum_{i=3}^L f^{e_(i)}` is maximized by the most polarized feasible vector:
as many terms as possible at the lower bound `e2`, as many as possible at
the upper bound `L`, and at most one intermediate term. Writing
`total_excess := n L - M = L^2/4 - 2L + e1 + e2` and `cap := L - e2`, let

```
k   := floor(total_excess / cap)          (number of terms at e2)
rem := total_excess mod cap                (reduction of the intermediate)
```

(with the convention that if `cap <= 0` all far terms equal `L`). Then

```
Phi(L,e1,e2) := k * f^{e2}
              + (rem > 0 ? f^{L-rem} : 0)
              + (n - k - (rem>0?1:0)) * f^{L}.
```

and the **full-profile polarization inequality** is

$$
\beta(g,S) \;=\; f^{e_1}+f^{e_2}+\sum_{i=3}^{L} f^{e_{(i)}}
\;\le\; f^{e_1}+f^{e_2}+\Phi(L,e_1,e_2).
\tag{1}
$$

*Proof.* The far terms `e_(3),...,e_(L)` are nondecreasing, lie in
`[e2, L]`, and sum to `M` by the profile-sum identity. For convex `f^x`,
among all integer vectors in `[e2,L]^n` with sum `M`, the sum of `f^{x_i}`
is maximized at an extreme point of the feasible polytope, i.e. with entries
only at the bounds `e2` and `L` except possibly one intermediate; solving
`k*cap + rem = total_excess` gives the displayed `k, rem`. The two closest
terms contribute exactly `f^{e1}+f^{e2}`. QED.

**Lower bound (polarization minimum).** By Jensen (convexity of `f^x`),

$$
\beta(g,S) \;\ge\; f^{e_1}+f^{e_2}+(L-2)\,f^{\,M/(L-2)}.
\tag{2}
$$

*Proof.* The `L-2` far terms have mean `M/(L-2)`; Jensen gives
`sum f^{x_i} >= (L-2) f^{M/(L-2)}`. QED.

Both bounds are exact in `L,e1,e2` (integer arithmetic for (1); real
exponent for (2)).

## 2. Consequence for C-e2 / BAL-BL-SEP

Inequality (1) is an upper bound on `beta` depending only on the two closest
alignments. Hence, for a candidate non-SEP* balanced pair we must have
`e1 < d_log(L)` and `e2 < d2_log(L)` (Lemma S) **and** the right-hand side
of (1) must be able to exceed `0.40`.

**Certified-SEP* cases.** Whenever
`f^{e1}+f^{e2}+\Phi(L,e1,e2) <= 0.40`, inequality (1) gives
`beta(g,S) <= 0.40`, so the pair is SEP* and not a non-SEP* witness. For
the relevant balanced lengths this certifies SEP* for all feasible
`(e1,e2)` (with `e1 >= 2` by the composition argument above) in the
Lemma-S candidate range except:
- `L <= 16`: no feasible uncertified pairs (all balanced pairs in the
  Lemma-S regime are certified SEP* by the full-profile upper bound);
- `L >= 20`: `(2,2)` remains uncertified;
- `L >= 60`: `(2,3)` also remains;
- `L >= 80`: `(3,3)` also remains;
- very large `L`: further small pairs, e.g. `(2,4)` at `L >= 200`.
All of these have `e1 >= 2`; the `(1,*)` rows of the earlier table are
vacuous for balanced equal-composition pairs and are removed (R-BBFP-1).

**Forced non-SEP* case.** By (2), if `(L-2) f^{M/(L-2)} + f^{e1}+f^{e2} > 0.40`
then every balanced profile with those two closest alignments is non-SEP*.
The only profile that satisfied this in the old table was `(1,1)`, which is
infeasible for balanced pairs (R-BBFP-1), so the lower bound forces **no**
feasible balanced profile to be non-SEP*: the first feasible case `(2,2)`
has lower bound `≈ 0.162 < 0.40` (R-BBFP-2). The inequality (2) itself
remains valid.

**Net effect.** The full-profile polarization inequality is a strict
improvement over the two-term C-e2 bound `beta <= f^{e1}+(L-1)f^{e2}` (which
ignores the sum identity) and over the orbit-truncation deficit (which
bounds only the orbit points): it uses all `L` alignments and the balanced
sum `3L^2/4`. It reduces the possible non-SEP* balanced regime to the
feasible small pairs listed above, beginning with `(2,2)` at `L >= 20`
(and `(2,3)`, `(3,3)` for larger `L`). It does **not** close BAL-BL-SEP /
O1 by itself: those cases still require the orbit/near-period constraints or
an explicit witness search.

## 3. What this does not claim

- No claim that balanced non-SEP* pairs do not exist.
- No proof of C-e2, BAL-BL-SEP, or milestone 2 closure.
- No general lower bound on sample complexity.
- No Lean-checked statement.
- The finite checks are exact arithmetic / finite evidence, not a proof of
  non-existence.
- The `(1,*)` profiles are infeasible for balanced equal-composition pairs
  and are not part of the balanced regime (R-BBFP-1); the corrected
  remaining cases are `(2,2)` (from `L>=20`), `(2,3)` (`L>=60`),
  `(3,3)` (`L>=80`), and a few larger-`L` small pairs.
- The `(2,2)` / `(2,3)` / `(3,3)` (and large-`L` small-pair) cases are not
  excluded by this inequality; they remain open.

## 4. Evidence / verifier

Verifier: [verify_506_bl_balanced_fullprofile_polar.py](verify_506_bl_balanced_fullprofile_polar.py)
(stdlib only, deterministic). It checks:

- [A] constants and imported identities (`ln(1/f)`, `d_log/d2_log/tau_*`,
  `Q=L^2/4`, profile sum `3L^2/4`).
- [B] the closed form `Phi(L,e1,e2)` equals the brute-force maximum over
  integer far-profiles `x_i in [e2,L]` with sum `M=3L^2/4-e1-e2`, for
  `L=4,8` (all feasible `(e1,e2)`).
- [C] on sampled balanced equal-composition pairs, the actual `beta` lies
  between the Jensen lower bound and the full-profile upper bound; and
  whenever the upper bound is `<= 0.40`, the pair is SEP*.
- [D] consequence table listing the feasible (`e1 >= 2`) `(e1,e2)` pairs
  not certified SEP* by the upper bound. The infeasible `(1,*)` rows and the
  forced non-SEP* `(1,1)` claim are removed (R-BBFP-1, R-BBFP-2); no
  feasible profile is forced non-SEP* by the lower bound.
- [C]/[D] also include an exhaustive `L=8` check that no balanced pair has
  `e1=1` or `e1=e2=1` (composition argument, R-BBFP-4).
- [E] mutation: `--mutate` forces a failure and exits 1.

Run: `python3 -I docs/research/verify_506_bl_balanced_fullprofile_polar.py`
prints `OK`. `--mutate` prints `MUTATION FAIL` and exits 1.

## References

- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md)
- [bl-balanced-orbit-polar-506.md](bl-balanced-orbit-polar-506.md)
- [bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md)
- [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give one explicit full-profile polarization inequality for
balanced equal-composition `B=L` pairs (`Q=L^2/4`) with exact constants, or a
precise obstruction.

**Result:** Proved the full-profile polarization sandwich (1)-(2): for a
balanced non-rotation pair, the `L-2` far alignments sum to
`M=3L^2/4-e1-e2`, giving
`beta(g,S) <= f^{e1}+f^{e2}+Phi(L,e1,e2)` (polarized maximum) and
`beta(g,S) >= f^{e1}+f^{e2}+(L-2) f^{M/(L-2)}` (Jensen minimum), with
`Phi` given in closed form by `k=floor((L^2/4-2L+e1+e2)/(L-e2))`,
`rem=...`. Balanced composition forces `e1 >= 2`, so the `(1,*)` rows are
vacuous; the sandwich certifies SEP* for all feasible Lemma-S candidate
`(e1,e2)` except `(2,2)` (from `L>=20`), `(2,3)` (`L>=60`), `(3,3)`
(`L>=80`), and a few larger-`L` small pairs. No feasible profile is forced
non-SEP* by the lower bound. It does not close BAL-BL-SEP because those
small feasible pairs remain profile-compatible.

**Epistemic class:** proved elementary convexity/counting (Jensen + extreme
point of a bounded-sum polytope) + finite exact checks. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition definition;
imported profile/orbit facts cited above.

**Evidence:** [verify_506_bl_balanced_fullprofile_polar.py](verify_506_bl_balanced_fullprofile_polar.py)
(`OK`, 22912 checks); `--mutate` fails.

**Failed approaches:** the two-term C-e2 bound and the orbit-truncation
deficit are strictly weaker (they do not use the full sum `3L^2/4`); the
full-profile upper bound still leaves `(2,2)` (and `(2,3)`, `(3,3)` for
larger `L`) uncertified, and the lower bound does not force any feasible
balanced profile to be non-SEP*.

**Recommended next packet:** combine the full-profile bound with the orbit
near-period constraints (primitivity `D>=2`, `D_g(delta) <= e1+e2`) to
decide whether `(1,2)` or `(2,2)` (and the large-`L` small pairs) can
actually occur for primitive balanced words, or search for an explicit
balanced non-SEP* witness with `e1,e2` in that remaining set.

**Branch:** `packet-506-bl-balanced-fullprofile-polar-s51`
**Commit:** (this commit)

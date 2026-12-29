# `B = L` log-close full-profile polarization (exactly `epsilon = 1/20`)

Status: **small exact research note (one full-profile polarization inequality:
upper and lower sandwich on `beta` for general log-close `B=L` rival pairs,
parameterized by the composition overlap `Q`); not Lean-checked; no milestone 2
closure claim.** Session 51, 2026-12-29, branch
`research/506-s51-bl-logclose-polarize3-20261229`, based on `origin/optimal-noisy`.
It is the full-profile analogue of
[bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md),
lifted from the balanced fixed-`Q=L^2/4` setting to the log-close setting where
`Q = sum_a n_a(S)n_a(g)` is variable but constrained by the orbitnext /
orbitnext2 results. It uses the complete sorted alignment profile and the
profile-sum identity `sum_rho e_rho = L^2 - Q`. No leaf label is changed.
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 2` (full-profile formulas require `L >= 3` for the Jensen lower
bound; the verifier exercises `L >= 3`). `B = L`. `S, g in P_L` are primitive
circular length-`L` words with singleton own-length `L`-spectrum fibre, not
rotations of each other. `mm` Hamming distance, `rot_rho` cyclic rotation,
`e_rho := mm(rot_rho g, S)`, sorted profile `e_(1) <= ... <= e_(L)`,
`e1 := e_(1)`, `e2 := e_(2)`, `a := e1 + e2`. `D_w(s) := mm(w, rot_s w)`.
`f = (sqrt(57)+1)/30`, `ln(1/f) >= 1.255`. `beta(g,S) = sum_rho f^{e_rho}`.
Non-SEP* when `beta(g,S) > 0.40`. Thresholds
`d_log(L) = ln(L/0.40)/1.255`, `d2_log(L) = ln((L-1)/0.115)/1.255`,
`tau_*(L) = ceil((ln(2.5L)+ln(8.7L))/1.255)`.

Composition overlap `Q := sum_{a in {A,C,G,T}} n_a(S) n_a(g)`, so the
profile-sum identity gives `sum_{rho=0}^{L-1} e_rho = L^2 - Q`
([bl-logclose-profile-506.md](bl-logclose-profile-506.md), Proposition (1)).

Imported constraints on `Q` for non-SEP* pairs (from
[bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md) and
[bl-logclose-orbitnext2-506.md](bl-logclose-orbitnext2-506.md)):

- `Q >= 2L - a` (orbitnext Lemma 1), hence `Q >= 2L - tau_*(L) + 1`.
- `Q <= L^2 - m e1` with `m = L/gcd(L,delta)` (orbitnext2 Lemma N3).
- `Q <= L^2 - e1 - (L-1) e2` (far alignments are at least `e2`).

The polarization sandwich below holds for **every** pair of words `S, g`
(including non-primitive and SEP* pairs), because it uses only the
profile-sum identity and the bounds `e2 <= e_(i) <= L` on the far terms.

## 1. Lemma (full-profile polarization sandwich, log-close)

Let `S, g` be any length-`L` words (not necessarily primitive or non-SEP*),
with sorted profile `e_(1) <= ... <= e_(L)` and composition overlap `Q`.
Set `n := L - 2` and `M := L^2 - Q - e1 - e2` (the total mass carried by
the `L-2` farthest alignments, forced by the profile-sum identity).

**Upper bound (polarization maximum).** The far terms `e_(3), ..., e_(L)` lie
in `[e2, L]` and sum to `M`. Writing
`total_excess := n L - M = Q + e1 + e2 - 2L`
and `cap := L - e2`, let

```
k   := floor(total_excess / cap)   (number of far terms at e2)
rem := total_excess mod cap        (reduction of the one intermediate term)
```

(with the convention that if `total_excess >= n*cap` all far terms equal `e2`,
and if `cap <= 0` all far terms equal `L`). Then

```
Phi(L, e1, e2, Q) := k * f^{e2}
                   + (rem > 0 ? f^{L - rem} : 0)
                   + (n - k - (rem>0 ? 1 : 0)) * f^{L}.
```

and the **full-profile polarization inequality** is

$$
\beta(g,S) \;=\; f^{e_1}+f^{e_2}+\sum_{i=3}^{L} f^{e_{(i)}}
\;\le\; f^{e_1}+f^{e_2}+\Phi(L,e_1,e_2,Q).
\tag{1}
$$

*Proof.* Set `y_i := L - e_(i+2)` for `i = 1, ..., n`, so `y_i in [0, cap]`
and `sum y_i = n L - M = total_excess`. We maximize
`sum f^{e_(i+2)} = sum f^{L - y_i}` subject to `0 <= y_i <= cap` and
`sum y_i = total_excess`. Since `g(y) = f^{L-y}` is convex in `y` on this
range, the maximum occurs at an extreme point of the feasible polytope: as
many `y_i` as possible at `cap` (i.e. `e_(i+2) = e2`), as many as possible
at `0` (i.e. `e_(i+2) = L`), and at most one intermediate. Solving
`k*cap + rem = total_excess` gives the displayed `k, rem`. Adding the two
closest terms `f^{e1}+f^{e2}` gives (1). QED.

**Lower bound (polarization minimum).** By Jensen (convexity of `f^x`),

$$
\beta(g,S) \;\ge\; f^{e_1}+f^{e_2}+(L-2)\,f^{\,M/(L-2)}
\;=\; f^{e_1}+f^{e_2}+(L-2)\,f^{\,(L^2-Q-e_1-e_2)/(L-2)}.
\tag{2}
$$

*Proof.* The `L-2` far terms have mean `M/(L-2)`; Jensen gives
`sum f^{x_i} >= (L-2) f^{M/(L-2)}`. QED.

Both bounds are exact in `L, e1, e2, Q` (integer arithmetic for (1) except
the real exponent in `f^{L-rem}`; real exponent for (2)).

## 2. Consequence for the log-close residual (Family I)

Inequality (1) is an upper bound on `beta` that uses **all** `L` alignments
and the exact composition overlap `Q`. It is a strict improvement over the
two-term C-e2 bound `beta <= f^{e1} + (L-1) f^{e2}` whenever `Q` is not at
its far-term maximum: it replaces the generic `(L-2)` far terms at `e2` by
the polarized mixture forced by the actual sum `M`.

**Certification of SEP*.** Whenever
`f^{e1} + f^{e2} + Phi(L, e1, e2, Q) <= 0.40`, inequality (1) gives
`beta(g,S) <= 0.40`, so the pair is SEP* and not a non-SEP* witness. For a
given pair this is checkable once `Q` is known.

**Why this does not by itself close Family I (obstruction to closure-by-this-route).**
For a universal statement ("every pair with given `e1, e2` is SEP*") one needs
an upper bound on `Q`. The natural far-term bound
`Q <= L^2 - e1 - (L-1) e2` makes `total_excess` attain its maximum
`n*cap`, which collapses `Phi` to `(L-2) f^{e2}` and recovers exactly the
two-term bound `f^{e1} + (L-1) f^{e2}`. Thus, without a tighter bound on
`Q`, the full-profile upper bound does not improve on C-e2 for universal
certification. The orbitnext / orbitnext2 constraints on `Q` (in particular
`Q <= L^2 - m e1` and the flat-minimum structure) are the available
tighteners, but they still allow `Q` large enough in the real `D >= 2`
regime that the small pairs `(e1, e2) = (1,1), (1,2), (2,2), ...` remain
profile-compatible. Inequality (1) therefore narrows nothing by itself
beyond what C-e2 plus the `Q`-constraints already give; it is an exact
per-pair tool, not a closure of Family I.

**Forced non-SEP* case.** By (2), if
`f^{e1} + f^{e2} + (L-2) f^{(L^2-Q-e1-e2)/(L-2)} > 0.40`
then every pair with those `e1, e2, Q` is non-SEP*. This is possible only
when `Q` is large enough that the far terms are close to `e2`; such cases
correspond to nearly identical letter compositions, which is exactly the
regime the orbit / near-period constraints must be checked against.

**Net effect.** The sandwich (1)-(2) is an exact, checkable polarization
statement for log-close rivals. It does not prove or refute the existence of
non-SEP* `B=L` log-close pairs; the small `(e1, e2)` cases with
composition overlap in the orbitnext-allowed range remain open and require
the orbit near-period constraints (primitivity `D >= 2`, flat-minimum count)
or an explicit witness search.

## 3. What this does not claim

- No claim that Family I is empty.
- No closure of the `B=L` residual or of milestone 2.
- No general lower bound on sample complexity.
- No Lean-checked statement.
- The finite checks are exact arithmetic / finite evidence, not a proof of
  non-existence or of existence.
- The universal candidate reduction to a finite list (as in the balanced
  case) is not achieved here, because `Q` is variable; see Section 2.

## 4. Evidence / verifier

Verifier: [verify_506_bl_logclose_polarize3.py](verify_506_bl_logclose_polarize3.py)
(stdlib only, deterministic). Checks:

- [A] constants `f = (sqrt(57)+1)/30`, `ln(1/f) >= 1.255`.
- [B] profile-sum identity `sum_rho e_rho = L^2 - Q` on exhaustive `L=3,4`
  and sampled `L=6,8,12`.
- [C] closed form `Phi` equals the brute-force polarized maximum over
  `y_i in [0, cap]` summing to `total_excess`, for `L=4,5`.
- [D] sandwich `lower <= beta <= upper` on exhaustive `L=3,4` and sampled
  `L=6,8,10,12`.
- [E] certification consequences: `upper <= 0.40 => beta <= 0.40` and
  `lower > 0.40 => beta > 0.40` on sampled pairs.
- [F] mutation: `--mutate` flips the upper bound in the sandwich check and
  fails (`MUTATION FAIL`, exit 1).

Run: `python3 -I docs/research/verify_506_bl_logclose_polarize3.py` prints
`OK`. `--mutate` prints `MUTATION FAIL` and exits 1.

## References

- [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
- [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md)
- [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md)
- [bl-logclose-orbitnext2-506.md](bl-logclose-orbitnext2-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give one explicit full-profile polarization inequality (or
obstruction) for `B=L` log-close rivals after orbitnext2, with no closure
claim.

**Result:** Proved the full-profile polarization sandwich (1)-(2) for general
log-close pairs: for any words `S, g` of length `L` with composition overlap
`Q`,
`beta(g,S) <= f^{e1}+f^{e2}+Phi(L,e1,e2,Q)` (polarized maximum over the
`L-2` far alignments summing to `M=L^2-Q-e1-e2`) and
`beta(g,S) >= f^{e1}+f^{e2}+(L-2) f^{M/(L-2)}` (Jensen minimum), with
`Phi` given in closed form by `k = floor((Q+e1+e2-2L)/(L-e2))`,
`rem = (Q+e1+e2-2L) mod (L-e2)`. The inequality is exact per pair but does
not close Family I: universal certification collapses to the two-term C-e2
bound unless `Q` is more tightly bounded, and the small `(e1,e2)` cases
remain profile-compatible in the orbitnext-allowed `Q` range.

**Epistemic class:** proved elementary convexity/counting (Jensen + extreme
point of a bounded-sum polytope) + finite exact checks. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon = 1/20`; `L >= 3` for the Jensen lower bound; imported
profile-sum identity and `Q`-constraints cited above.

**Evidence:** [verify_506_bl_logclose_polarize3.py](verify_506_bl_logclose_polarize3.py)
(`OK`); `--mutate` fails.

**Failed approaches:** the full-profile upper bound does not improve on the
two-term C-e2 bound for universal certification, because at the far-term
maximum of `Q` it collapses to `f^{e1}+(L-1)f^{e2}`; improvement requires
tighter `Q`-bounds from the orbit constraints, which are not yet sufficient
in the real `D >= 2` regime.

**Recommended next packet:** combine the sandwich with the orbitnext2
flat-minimum / combined `Q`-bounds to test whether the small `(e1,e2)` cases
(e.g. `(1,1)`, `(1,2)`, `(2,2)`) can coexist with primitivity `D >= 2`
and the forced flat orbit; or search for an explicit log-close non-SEP*
witness satisfying all constraints.

**Branch:** `research/506-s51-bl-logclose-polarize3-20261229`
**Commit:** (this commit)

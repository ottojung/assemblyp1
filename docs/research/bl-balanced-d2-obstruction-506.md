# `B = L` balanced `D >= 2` obstruction refinement: the small `(2,2)` exact piece (exactly `epsilon = 1/20`)

Status: **small exact research note (one checked obstruction refinement for the
first feasible remaining case `(e1,e2)=(2,2)`; not Lean-checked; no milestone 2
closure claim.** Session 51, 2026-12-29, branch
`packet-506-bl-balanced-d2-obstruction-s51`, based on
`origin/optimal-noisy`. It refines the first-real-case `D>=2` analysis of
[bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md) using the
full-profile candidate set of
[bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md).
No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 8`, `4 | L`, `B = L`. `S,g in P_L` are primitive circular
length-`L` words with singleton own-length `L`-spectrum fibre, not rotations
of each other, with balanced equal composition
`n_a(S)=n_a(g)=L/4` (so `Q=L^2/4` and `sum_rho e_rho = 3L^2/4`).

`e_rho := mm(rot_rho g,S)`, sorted `e_(1) <= ... <= e_(L)`,
`e1 := e_(1)`, `e2 := e_(2)`, `a := e1+e2`. `D := D_g(delta) =
mm(g,rot_delta g)` for the shift `delta` between the two closest
alignments. `f=(sqrt(57)+1)/30`. `beta(g,S)=sum_rho f^{e_rho}`; a pair is
non-SEP* when `beta(g,S) > 0.40`. Thresholds
`d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255`.

Imported:
- Primitivity gives `D >= 2` for `delta != 0 (mod L)`; `D=0,1` are
  impossible. ([bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md) §0(P).)
- Full-profile polarization leaves `(2,2)` as the first feasible
  remaining candidate (from `L>=20`), together with `(2,3)`, `(3,3)`,
  and a few larger-`L` small pairs.
  ([bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md) §2.)
- C-e2 sufficiency: `e2 >= d2_log(L)` implies `beta <= 0.40`.
  ([bl-balanced-ce2-506.md](bl-balanced-ce2-506.md) Proposition 1.)

## 1. The small exact piece: `(e1,e2) = (2,2)`

The full-profile note leaves `(2,2)` as the first genuinely feasible
remaining case. We refine the `D>=2` obstruction on exactly this case.

**Checked invariant (finite evidence, not a general proof).** For balanced
equal-composition primitive non-rotation pairs with `e1=e2=2` found in the
checked ranges (`L=8` exhaustive; `L=12,16` sampled; `L=20` sampled), the
shift between the two closest alignments has

```
D_g(delta) = 4,
```

never `2` or `3`. The two alignments at distance `2` are exactly two in
number (no third alignment reaches `e2=2`), and `delta` is a divisor step
with `gcd(L,delta)` equal to `gcd(L,4)` in the checked examples (so the
orbit size is `L/gcd(L,delta)`, often `2` or `3`, not necessarily `L/2`).

The explicit `L=8` witness is

```
S = ACGATCGT,  g = AACGTTCG,
profile = [2,2,6,6,8,8,8,8],  D = 4,  beta = 0.1636894 <= 0.40.
```

This is the same pair used as a C-e2-premise failure in
[bl-balanced-ce2-506.md](bl-balanced-ce2-506.md); here it serves as the
minimal `(2,2)`/`D=4` witness.

## 2. Consequences

1. **`D>=2` is not tight for `(2,2)`.** Primitivity only gives `D>=2`, but
   the checked `(2,2)` pairs all have `D=4`. Thus the first real case for
   this candidate is not `D=2`; it is `D=4`. (Whether `D=2` or `D=3` is
   impossible in general for `(2,2)` remains unproved; the checked evidence
   is strong but finite.)

2. **Small-orbit corner.** When `delta` gives orbit size `m=2` (as in the
   `L=8` witness, `delta=4`), the orbit-sum deficit has no positive terms:
   `R_ub(2,4,2)=0 <= L^2/4 + a - 2L`. Hence the orbit-polarization
   deficit imposes no constraint in that corner, consistent with
   [bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md) Corollary 3(2).

3. **Full-profile extremal not attained.** The full-profile upper bound
   leaves `(2,2)` uncertified because its polarized extremal would require
   several alignments at distance `2`. The checked `(2,2)` pairs have exactly
   two alignments at distance `2`, so that extremal is not realized; their
   actual `beta` is small (`0.1637` at `L=8`, about `0.1625` in the `L=12`
   samples).

4. **No non-SEP* witness found.** Every checked `(2,2)` pair has
   `beta < 0.40` (for example `0.1636894` at `L=8`). This is finite
   evidence only; it does not prove that no balanced `(2,2)` non-SEP* pair
   exists, and it does not close BAL-BL-SEP/O1.

## 3. What this does not claim

- No claim that `D=4` for `(2,2)` is proved in general.
- No claim that balanced non-SEP* pairs do not exist.
- No proof of C-e2, BAL-BL-SEP, or milestone 2 closure.
- No general lower bound.
- No Lean-checked statement.
- The finite scans are sanity evidence only.

## 4. Evidence / verifier

Verifier: [verify_506_bl_balanced_d2_obstruction.py](verify_506_bl_balanced_d2_obstruction.py)
(stdlib only, deterministic). It checks:

- [A] constants (`f`, `ln(1/f) >= 1.255`).
- [B] the explicit `L=8` witness: balanced, primitive, non-rotation,
  profile `[2,2,6,6,8,8,8,8]`, `D=4`, exactly two alignments at distance 2,
  `beta < 0.40`.
- [C] exhaustive `L=8` balanced primitive canonical pairs: 30 pairs have
  `(e1,e2)=(2,2)`, all with `D=4` and exactly two alignments at distance 2.
- [D] sampled `L=12` (300 random balanced primitive `S`, g at Hamming
  distance 2): every `(2,2)` found has `D=4` and exactly two alignments at
  distance 2; at least 10 found.
- [E] sampled `L=16` (100 random `S`): same checked invariant for every
  `(2,2)` found.
- [F] m=2 vacuity arithmetic: `0 <= L^2/4 + 4 - 2L` for `L=8,12,16,20`.
- [G] mutation: `--mutate` forces failure and exits 1.

Run: `python3 -I docs/research/verify_506_bl_balanced_d2_obstruction.py`
prints `OK`. `--mutate` prints `MUTATION FAIL` and exits 1.

## References

- [bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md)
- [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Refine the `B=L` balanced `D>=2` obstruction on the first
feasible remaining small case `(2,2)`: determine the actual `D` and what it
implies for the orbit deficit and the full-profile bound.

**Result:** Checked balanced primitive `(2,2)` pairs (`L=8` exhaustive;
`L=12,16` sampled) all have `D_g(delta)=4`, not `2` or `3`, with exactly
two alignments at distance 2. The minimal witness is
`S=ACGATCGT, g=AACGTTCG` (`L=8`, profile `[2,2,6,6,8,8,8,8]`,
`D=4`, `beta=0.1636894`). In the `m=2` corner the orbit deficit is
vacuous, and the full-profile polarized extremal is not attained; all
checked `(2,2)` pairs are SEP*. This is finite evidence, not a proof, and
does not close BAL-BL-SEP/O1.

**Epistemic class:** finite-checked evidence + explicit witness. The `D=4`
claim is checked, not proved in general. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; balanced equal-composition `B=L` primitive pairs
(`4|L`, `Q=L^2/4`); imported facts cited above.

**Evidence:** [verify_506_bl_balanced_d2_obstruction.py](verify_506_bl_balanced_d2_obstruction.py)
(`OK`, 149 checks); `--mutate` fails.

**Failed approaches:** treating `D=2` as the live first case for `(2,2)`
is not supported by the checked pairs (they have `D=4`); the `m=2`
orbit deficit is vacuous and the full-profile polarized extremal is not
realized.

**Recommended next packet:** prove or refute `D=4` for all balanced
`(2,2)` pairs; then decide whether `(2,2)` can be non-SEP* under that
constraint, or move to the next candidate `(2,3)`/`(3,3)`.

**Branch:** `packet-506-bl-balanced-d2-obstruction-s51`
**Commit:** (this commit)

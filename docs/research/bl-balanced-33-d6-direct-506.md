# `B = L` balanced `(3,3)`: direct `D=6` `(0,0,6)` construction/search at `L >= 72` (exactly `epsilon = 1/20`)

Status: **small exact research note (direct `(0,0,6)` characterization +
targeted D=6-only search at `L in {72,76,80,84,88,92,96}`; no non-`SEP*`
witness found in the searched range; no nonexistence/closure claim).**
Session 51, 2026-12-30, branch
`research/506-s51-bl-balanced-33-d6-direct-20261229`, based on
`origin/optimal-noisy`. It builds on the `(3,3)` structure note and the
targeted `L=72/L=80/L=84` searches
([bl-balanced-23struct-506.md](bl-balanced-23struct-506.md),
[bl-balanced-33-l72-search-506.md](bl-balanced-33-l72-search-506.md),
[bl-balanced-33-l80-search-506.md](bl-balanced-33-l80-search-506.md),
[bl-balanced-33-l84-search-506.md](bl-balanced-33-l84-search-506.md)).
The 23struct note identified `(0,0,6)` as the disjoint D=6 `(3,3)`
structure; this packet gives its direct realization form and a D=6-only
search (including the previously unsearched `L=76,88,92,96` in this
series). No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` words (singleton own-length `L`-spectrum fibre,
rotation-primitive), not rotations of each other. Balanced
equal-composition: `n_a(S)=n_a(g)=L/4`.

`mm` is Hamming distance, `rot_rho` cyclic rotation,
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)` sorted profile.
`f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`.
`beta(g,S)=sum_rho f^{e_rho}`. A pair is non-`SEP*` when `beta(g,S)>0.40`.

Imported (23struct, [proved]):
- for `(3,3)`, `D_g(delta)=e1+e2-2k+s` and the only feasible
  intersection structures are
  `(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`.

Imported (full-profile-polar / 23next, [proved arithmetic / finite-checked table]):
- Phi upper bound certifies `(3,3)` through `L=68` (`Phi(68,3,3)<=0.40`)
  and is uncertified for `L>=72` in the checked range
  (`Phi(72,3,3),Phi(76,3,3),Phi(80,3,3),Phi(84,3,3)>0.40`).

Imported (residual map, [proved composition]):
- a non-`SEP*` pair alone is not O1 residual membership; O1 still requires
  `L > L_cp(C,k)` and the residual-menu / singleton-fibre context
  ([bl-balanced-residual-506.md](bl-balanced-residual-506.md)).

## 1. Direct `(0,0,6)` characterization [proved]

Fix a balanced primitive base `a`, a nonzero shift `delta`, and
`b := rot_delta(a)`, `T := {i : a[i] != b[i]}`, `D := |T| = mm(a,b)`.

For `(e1,e2)=(3,3)`, the 23struct decomposition gives
`target = D + e1 - e2 = D = tsize + k_eq_b`, `outside = e1 - tsize`, with
`tsize = |T ∩ M1|`, `k_eq_b = |{i in T ∩ M1 : S[i]=b[i]}| = tsize - k + s`.

Specialize to `(k,s,D)=(0,0,6)`. Then `k_eq_b = tsize` and `D=6=tsize`,
so `tsize=3`, `k_eq_b=3`, `outside=0`.

**Direct construction (equivalence).** A pair `(S,a)` is a `(3,3)`
realization with structure `(0,0,6)` at shift `delta` iff `D_a(delta)=6`
and there exists a 3-subset `R subset T` such that

`S[i] = b[i]` for `i in R`,  `S[i] = a[i]` otherwise.

*Proof.* (`=>`) `outside=0` forces `M1 subset T`; `tsize=3` and `k_eq_b=3`
force `|M1|=3` and `S[i]=b[i]` on all of `M1`. (`<=`) Conversely this choice
gives `M1=R`, `M2=T\\R` (disjoint, size 3), hence `ham(a,S)=ham(b,S)=3`,
`k=0`, `s=0`, `D=6`. QED.

Consequences (immediate): for each D=6 base/shift pair there are exactly
`C(6,3)=20` structural candidates; balance/primitivity/non-rotation/profile
prefix `(3,3)` are additional filters. No `T`-internal "different-letter"
choice exists (unlike the `k>=1` structures): the only free choice is which
3 of the 6 mismatch positions follow `b`.

## 2. D=6-only targeted search [finite search / negative evidence]

The verifier applies the direct `(0,0,6)` construction over structured
D=6 cycle-pattern bases (partitions of 6 into even parts: `(2,2,2)`,
`(4,2)`, `(6)`; `(3,3)` is impossible because every cycle contributes an
even number of cyclic changes) plus a small random/local budget, for
`L in {72,76,80,84,88,92,96}` (all `4|L`, `L>=72`). Per-`L` deterministic
seeds are `5063300+L`.

| `L` | unique `(0,0,6)` pairs | random bases tested | D=6 base/shift sources (2,2,2)/(4,2)/(6) | max beta in range |
|---:|---:|---:|---:|---:|
| 72 | 24 | 800 | 28 / 2 / 8 | 0.04775965178745140 |
| 76 | 0  | 800 | 29 / 1 / 0 | -- |
| 80 | 2  | 800 | 24 / 4 / 0 | 0.04632036652773046 |
| 84 | 10 | 800 | 32 / 9 / 0 | 0.04630796349039273 |
| 88 | 0  | 800 | 14 / 3 / 0 | -- |
| 92 | 0  | 800 | 15 / 0 / 0 | -- |
| 96 | 7  | 800 | 24 / 5 / 0 | 0.04632037982644403 |

Global maximum beta over the searched `L>=72` range:
`0.047759651787451403503562744882308370747369675566787401997423123027235413324420812 < 0.40`
(at `L=72`, profile prefix `[3,3,6,6,7,7,8,8,44,44,44,44,...]`, structure
`(0,0,6)`, `D=6`).

No non-`SEP*` `(3,3)` `(0,0,6)` witness was found in this searched range.

**Comparison with full D=4/5/6 searches (context only).** The full
L72/L84 targeted searches (all four feasible structures) found 126 / 28
`(0,0,6)` pairs and larger max betas `0.0533285222` / `0.046358...`
respectively, with wider base families; this D=6-only direct search is
narrower and finds a subset (24 / 10). The global max beta here is below
the L72 full-search max; this is a coverage limitation, not a stronger
bound.

**L=76/88/92/96.** `L=76` is Phi-uncertified and was not searched in the
72/80/84 series; `L=88,92,96` were also not previously searched. The D=6-only
search found no `(0,0,6)` witness at these lengths in this range (and found
none at `L=76,88,92` at all).

## 3. Small-L sanity [finite check]

At `L=8` (exhaustive over all balanced primitive bases and D=6 shifts), the
direct constructor finds 384 unique canonical pairs admitting a `(0,0,6)`
`(3,3)` realization. The total number of `(3,3)` canonical pairs at `L=8`
is 384 (L72/L84 sanity), and the L72 canonical-closest-shift D split is
`{4:74,5:52,6:258}`; the equality `384=384` means every `(3,3)` pair at
`L=8` admits at least one `(0,0,6)` realization (a small-L phenomenon,
not claimed for larger `L`).

## 4. What this does not claim

- No balanced non-`SEP*` witness for `(3,3)` at any `L>=72`.
- No proof that no balanced `(3,3)` `(0,0,6)` non-`SEP*` pair exists at
  `L>=72` (or at `L=76,88,92,96`).
- No exhaustive search over all balanced length-`L` words, and no exhaustive
  search over all D=6 bases (the structured families and random/local
  budgets are named and finite).
- No claim that the max beta seen here is the true maximum over all
  `(0,0,6)` pairs at these lengths.
- No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No general lower bound, no other noise rates, no Lean-checked statement.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_33_d6_direct.py](verify_506_bl_balanced_33_d6_direct.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and Phi-uncertified thresholds (`Phi(68,3,3)<=0.40`,
  `Phi(72/76/80/84,3,3)>0.40`) and `4|L` for target lengths.
- [B] the proved `(3,3)` feasible `(k,s,D)` table including `(0,0,6)`.
- [C] `L=8` exhaustive direct D=6 scan: every hit is checked for balance,
  primitivity, non-rotation, `ham(a,S)=ham(b,S)=3`, profile prefix `(3,3)`,
  profile sum `3L^2/4`, and exact structure `(0,0,6)`; canonical-pair
  dedupe; count sanity `258 <= count <= 384`.
- [D] direct `(0,0,6)` search for `L in {72,76,80,84,88,92,96}` over
  structured D=6 `(2,2,2)/(4,2)/(6)` bases plus random/local D=6
  discovery; same per-hit checks and canonical-pair dedupe; no-witness-in-range.
- [F] direct-construction structural sanity on the explicit `V_2` D=6 base
  (`ham(a,S)=3, ham(b,S)=3, (k,s,D)=(0,0,6)` by construction).
- [G] mutation guard.

Run:
`python3 -I docs/research/verify_506_bl_balanced_33_d6_direct.py`
prints `OK (108162 checks)` and exits 0 (see console for per-`L` counts).
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_33_d6_direct.py --mutate`
prints `MUTATION FAIL (2 bad cases): B: MUT: forced failure; G: MUT: forced failure` and exits 1.

## References

- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-33-l72-search-506.md](bl-balanced-33-l72-search-506.md)
- [bl-balanced-33-l80-search-506.md](bl-balanced-33-l80-search-506.md)
- [bl-balanced-33-l84-search-506.md](bl-balanced-33-l84-search-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Is there a direct D=6 `(0,0,6)` construction/search for
balanced `(3,3)` at `L>=72` (exactly `epsilon=1/20`) yielding a non-`SEP*`
witness or a sharper obstruction?

**Result:** Direct characterization (proved): a `(3,3)` realization has
structure `(0,0,6)` at a D=6 shift iff `S` equals `rot_delta(a)` on exactly
3 positions of the 6-position mismatch set `T` and equals `a` elsewhere
(`C(6,3)` candidates per D=6 base/shift). A D=6-only targeted search over
structured `(2,2,2)/(4,2)/(6)` cycle-pattern bases plus small random/local
discovery at `L in {72,76,80,84,88,92,96}` found 24/0/2/10/0/0/7 unique
canonical `(0,0,6)`-realizable pairs respectively (L=76/88/92/96 had no hit
in this range; L=76 was previously unsearched in the 72/80/84 series).
Global max beta in this range was `0.0477596518 < 0.40` (at `L=72`). No
non-`SEP*` witness found. This is narrower than the full L72/L84 searches
(which found 126/28 `(0,0,6)` pairs with max beta `0.0533285222` at L=72).

**Epistemic class:** proved direct-construction equivalence + finite
targeted computational search (exact integer profile/balance checks; Decimal
beta). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L>=72`, `4|L`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`;
balanced equal-composition pairs.

**Evidence:** [verify_506_bl_balanced_33_d6_direct.py](verify_506_bl_balanced_33_d6_direct.py)
(`OK (108162 checks)`); `--mutate` fails (`MUTATION FAIL (1 bad cases): B: MUT: forced failure`).

**Failed approaches / limitations:** random and local D=6 discovery yielded
few/no D=6 bases (expected); structured D=6 families sampled here are
incomplete relative to the L72/L84 full searches (lower (0,0,6) coverage at
L=72/L=84). No exhaustive D=6 base enumeration. The L=8 exhaustive check
shows all 384 (3,3) pairs admit a (0,0,6) realization at L=8, but this is a
small-L fact not claimed for larger L.

**Recommended next packet:** (a) widen D=6 base coverage for `L=76` (the
Phi-uncertified gap) by exhaustive enumeration of balanced D=6 `(2,2,2)`
bases for all divisor classes, keeping the direct (0,0,6) realizer exact;
or (b) attempt an explicit parametric D=6 balanced family at large `L`
(analogous to W_m/V_m) whose (0,0,6) balance/profile constraints can be
analyzed m-independently.

**Branch:** `research/506-s51-bl-balanced-33-d6-direct-20261229`
**Commit:** (this commit)

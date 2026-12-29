# `B = L` balanced `(2,4)` first Phi-uncertified range: targeted search (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit search, no witness
found in range); not Lean-checked; no nonexistence/closure claim.**
Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-l200-search-20261229`, based on
`origin/optimal-noisy`. It does a targeted explicit search at `L >= 196`
(the first Phi-uncertified range for the balanced `(e1,e2)=(2,4)` case,
per [bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md) /
[bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md))
for a balanced `(2,4)` non-`SEP*` candidate by realizing feasible
deviation-set / intersection constraints. It reports **no non-`SEP*`
witness in the searched range** and makes no nonexistence or closure claim.
No leaf label is changed. Scope lock:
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

Imported:
- balanced equal-composition profile sum `sum_rho e_rho = 3L^2/4` and
  `Q=L^2/4` ([bl-logclose-profile-506.md](bl-logclose-profile-506.md)).
  [imported]
- full-profile polarization upper bound `Phi(L,e1,e2)` and lower bound
  ([bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)).
  [proved arithmetic / finite-checked table]
- `(2,4)` is Phi-certified `SEP*` for checked `L <= 192` and first
  Phi-uncertified at `L = 196` (upper bound `0.404474... > 0.40`; previous
  `L=192` is `0.397877... <= 0.40`). [proved arithmetic, this note's
  verifier]
- balanced floor `D_w(h) >= 4` for primitive balanced `w`, `h!=0`
  ([bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)); triangle
  `D_g(delta) <= e1+e2`; intersection formula
  `D_g(delta)=e1+e2-2k+s` ([bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)).
  [proved / imported]
- O1/`L_cp` residual-menu obligations remain separate from non-`SEP*`
  ([bl-balanced-residual-506.md](bl-balanced-residual-506.md)). [imported]

## 1. Feasible deviation-set / intersection structure for `(2,4)` [proved]

For two alignments with distances `e1=2,e2=4`, mismatch-set sizes
`|M1|=2, |M2|=4`, intersection `k=|M1∩M2|`, and `s` common mismatch
positions where the two rotated-`g` letters differ:

`D_g(delta) = e1+e2-2k+s = 6-2k+s`, `0 <= s <= k <= 2`.

Combined with the balanced floor `D_g(delta) >= 4` and triangle
`D_g(delta) <= 6`, the feasible structures are

- `(k,s,D) = (0,0,6)`: disjoint mismatch sets;
- `(k,s,D) = (1,0,4)`: one common mismatch position, same rotated-`g` letter;
- `(k,s,D) = (1,1,5)`: one common mismatch position, different rotated-`g` letters;
- `(k,s,D) = (2,2,4)`: two common mismatch positions, both with different
  rotated-`g` letters.

Excluded: `k=2,s<=1` gives `D <= 3 < 4`.

This is the `(2,4)` analogue of the `(2,3)/(3,3)` table in
[bl-balanced-23struct-506.md](bl-balanced-23struct-506.md); the feasible
`(k,s,D)` set is the same as `(3,3)` because `e1+e2=6` and `min(e1,e2)=2`.

## 2. Extremal profile and 4k-deviation constraint at `L=196` [proved arithmetic]

For `L=196` (`m=49`), `M = 3L^2/4 - e1-e2 = 28806`. The Phi-extremal
(maximum-beta) integer profile for `(2,4)` is

`(2, 4*49, 194, 196*145)`,  `beta = f^2 + 49*f^4 + f^194 + 145*f^196 = 0.404474...`

It has exactly 49 alignments at distance 4 (plus one at 2), one
intermediate alignment at 194, and 145 alignments at distance 196.

A 4k-shift deviation-set realization analogous to the proved `(2,2)` family
([bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)) would
place distance 2 at one 4k shift and distance 4 at the remaining `m-1`
4k shifts, giving the lower bound

`beta >= f^2 + (m-1)*f^4`.

This lower bound is `0.397877... < 0.40` at `m=49` (`L=196`) and
`0.404474... > 0.40` at `m=50` (`L=200`); the threshold is `m=49/50`.
Therefore the 4k-shift-only pattern is **insufficient** at `L=196` by one
distance-4 alignment (it gives 48 alignments at distance 4, while the
extremal profile needs 49) but is **sufficient in lower-bound value** at
`L>=200` if realizable as an actual balanced primitive pair with the right
`(e1,e2)` prefix.

This is a constraint, not a witness: at `L=196` any non-`SEP*` `(2,4)`
witness would need either a non-4k close alignment or a different deviation
pattern supplying one more distance-4 alignment beyond the 4k family.

## 3. Targeted explicit search (L>=196) [numerical / negative evidence]

Targeted searches were run (deterministic seeds / fixed base word; verifier
`[D]-[F]`):

- **Single-swap family over `S_m = "CGTA"+("TGCA")^(m-1)`.** For
  `m in {5,10,20,49,50}` (`L in {20,40,80,196,200}`), all balanced
  single-letter swaps of `S_m` were checked (14406 swaps at `L=196`,
  15000 at `L=200`). `(2,4)` swaps exist (2256 at `L=196`, 2352 at `L=200`)
  but all are `SEP*`: maximum beta among `(2,4)` swaps is `0.119064` at
  `L=196` and `0.119599` at `L=200` (far below `0.40`). No `(2,4)`
  non-`SEP*` witness.
- **Random balanced base `S`, all single swaps.** For 6 random balanced
  primitive `S` at `L=196` (14406 swaps each), no `(2,4)` swap was found
  at all.
- **`(2,2)`-family plus second-swap construction.** Starting from the known
  `(2,2)` family point `g_{22}=swap(S_{49},0,4)` (`L=196`), 200 disjoint
  second swaps were tested; 1 realized `(2,4)` but with beta `0.119064`
  (`SEP*`).
- **Random balanced pair sampling.** 80 sampled balanced primitive
  non-rotation pairs at each of `L=196,200` (deterministic RNG): no
  `(2,4)` pair observed.

**Result:** witness not found in this searched range. The search found
realizable `(2,4)` profile prefixes (low-beta, lonely-close-alignments) but
no `(2,4)` non-`SEP*` candidate.

## 4. What this does not claim

- No non-`SEP*` witness found; no claim that none exists at `L>=196`.
- No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No general lower bound on sample complexity.
- No claim that the 4k-deviation-set construction is unrealizable for
  `(2,4)` (it is only shown insufficient at `L=196` by the lower bound and
  un-realized in this search).
- No Lean-checked statement.
- The searches are finite/limited and not exhaustive over all balanced pairs.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_24_l200_search.py](verify_506_bl_balanced_24_l200_search.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and Phi-uncertified threshold for `(2,4)` (`L=192`
  certified, `L=196` first uncertified; neighbors checked).
- [B] the proved `(2,4)` feasible `(k,s,D)` table and the
  `D = e1+e2-2k+s` formula on sampled/exhaustive-small balanced primitive
  pairs.
- [C] 4k-family lower bound `f^2+(m-1)*f^4` monotonicity and the
  `m=49/50` (`L=196/200`) threshold against the Phi upper bound.
- [D] single-swap targeted search over `S_m` for `m in {5,10,20,49,50}`
  (reports `(2,4)` realizations and their beta range).
- [E] random balanced-`S` swap search at `L=196` and a `(2,2)`-family
  plus-second-swap construction attempt.
- [F] random balanced-pair sampling at `L=196,200` filtered for `(2,4)`.

Run:
`python3 -I docs/research/verify_506_bl_balanced_24_l200_search.py`
prints `OK (5638 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_24_l200_search.py --mutate`
prints `MUTATION FAIL (1 bad case): Phi(196,2,4) was treated as certified`
and exits 1.

## References

- [bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)
- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Do a targeted explicit search at `L>=196` (first
Phi-uncertified range for `(2,4)`, per map) for a balanced `(2,4)`
non-`SEP*` candidate by realizing feasible deviation-set constraints.
Report witness or no-witness-in-range; do not claim nonexistence/closure.

**Result:** [proved arithmetic] `(2,4)` is first Phi-uncertified at
`L=196` (`Phi(192,2,4)=0.397877... <= 0.40 < 0.404474... = Phi(196,2,4)`).
[proved] The feasible `(2,4)` intersection structures are
`(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`. [proved arithmetic] The
`L=196` extremal profile is `(2,4*49,194,196*145)` (beta `0.404474...`);
the 4k-shift-only lower bound `f^2+(m-1)*f^4` is `0.397877...` at `m=49`
(insufficient by one distance-4 alignment) and crosses `0.40` at `m=50`
(`L=200`). [numerical/negative] Targeted explicit searches at `L=196,200`
found realizable `(2,4)` profile prefixes (single swaps of `S_m`: 2256 at
`L=196`, 2352 at `L=200`) but all were `SEP*` (max beta `0.119064` at
`L=196`, `0.119599` at `L=200`); random balanced-`S` swap search, a
`(2,2)`+second-swap construction, and random balanced-pair sampling found
no `(2,4)` non-`SEP*` witness. **No witness in searched range.**

**Epistemic class:** [proved] intersection-structure formula/table;
[proved arithmetic] Phi threshold and 4k lower-bound threshold;
[numerical] finite targeted searches. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition primitive
pairs; imported balanced-floor/triangle/Phi/profile facts as cited.

**Evidence:** [verify_506_bl_balanced_24_l200_search.py](verify_506_bl_balanced_24_l200_search.py)
(`OK (5638 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** single-swap and
`(2,2)`+second-swap constructions produced `(2,4)` realizations but only
low-beta `SEP*` profiles (no polarized distance-4 family). No exhaustive
search over all balanced pairs at `L>=196` (infeasible), no constructive
4k-deviation-set realization for `(2,4)` found, no proof of nonexistence.

**Recommended next packet:** [judgement] attempt an explicit 4k-deviation
construction for `(2,4)` at `L>=200` (where the 4k lower bound is above
`0.40`): choose `D_S, D_g` relative to `("TGCA")^m` realizing one distance-2
and `m-1` distance-4 4k-alignments with balanced/primitive `S,g`; if found,
check O1/`L_cp` and residual-menu obligations explicitly (non-`SEP*` alone
is not residual membership).

**Branch:** `research/506-s51-bl-balanced-24-l200-search-20261229`
**Commit:** (this commit)

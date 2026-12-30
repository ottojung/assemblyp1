# `B = L` balanced `(2,4)` at `L=244`: targeted search by feasible `D=4/5/6` constraints (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit search, no witness
found in range); not Lean-checked; no nonexistence/closure claim.**
Session 51, 2026-12-30, branch
`research/506-s51-bl-balanced-24-l244-search-20261229`, based on
`origin/optimal-noisy`. It does a targeted explicit search at `L=244`
(`m=61`, inside the Phi-uncertified range for balanced
`(e1,e2)=(2,4)`, per [bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md) /
[bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md))
for a balanced `(2,4)` non-`SEP*` candidate by realizing feasible
deviation-set / intersection constraints (`D=4/5/6`). It reports **no
non-`SEP*` witness in the searched range** and makes no nonexistence or
closure claim. No leaf label is changed. Scope lock:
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
  Phi-uncertified at `L = 196`
  ([bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)).
  [proved arithmetic]
- feasible `(2,4)` intersection structures
  `(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`
  (`D = e1+e2-2k+s = 6-2k+s`, balanced floor `D>=4`, triangle `D<=6`)
  ([bl-balanced-24-l196-struct-506.md](bl-balanced-24-l196-struct-506.md),
  [bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)).
  [proved]
- `D=4` explicit families exist for rows `(1,0,4)` and `(2,2,4)` but are
  `SEP*` in checked ranges
  ([bl-balanced-24-d4-family-506.md](bl-balanced-24-d4-family-506.md),
  [bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md)). [imported]
- O1/`L_cp` residual-menu obligations remain separate from non-`SEP*`
  ([bl-balanced-residual-506.md](bl-balanced-residual-506.md)). [imported]

## 1. `L=244` threshold and 4k lower bound [proved arithmetic]

For `L=244` (`m=61`), `M = 3L^2/4 - e1 - e2 = 44646`,
`n'=L-2=242`, `total_excess = n'*L - M = 14402`, `cap=L-e2=240`,
`k=floor(total_excess/cap)=60=m-1`, `rem=2`. The Phi-extremal
(maximum-beta) integer profile for `(2,4)` is

`(2, 4*61, 242, 244*181)`,
`beta = f^2 + 61*f^4 + f^242 + 181*f^244 = 0.483638... > 0.40`.

The 4k-shift-only lower bound (1 alignment at distance 2, `m-1` at distance
4, rest at distance `L`) is

`f^2 + (m-1)*f^4 + (L-m)*f^L = f^2 + 60*f^4 + 183*f^244 = 0.477041... > 0.40`

(omitting the tiny tail gives the same value at displayed precision:
`f^2+60*f^4 = 0.477041...`). Thus `L=244` is above the 4k lower-bound
threshold (the threshold is `m=49/50`, i.e. `L=196/200`): a realized
4k-deviation pattern with the right `(2,4)` prefix would already be a
non-`SEP*` witness at `L=244`. This is a constraint/value check only; no
such realization is found by this search.

## 2. Targeted explicit search at `L=244` by `D=4/5/6` constraints [numerical / negative evidence]

Targeted searches were run (deterministic seeds / fixed bases; verifier
`[D]-[F]`), classifying each found `(2,4)` candidate by its feasible
`(k,s,D)` structure (with `r1` the shift realizing `e1=2`, `r2` the first
shift realizing `e2=4`). The feasible rows are exactly
`(0,0,6),(1,0,4),(1,1,5),(2,2,4)` (`D in {4,5,6}`); the search reports which
rows are realized among found `(2,4)` candidates.

- **Single-swap family over `S_m = "CGTA"+("TGCA")^(m-1)`, `m=61`
  (`L=244`).** 22326 balanced single-letter swaps checked. 3540 swaps
  realized prefix `(2,4)`, all `SEP*` (beta `0.125493...` min=max at
  displayed precision in this family). Realized structures:
  `(0,0,6): 3480`, `(1,0,4): 60`; no `(1,1,5)`, no `(2,2,4)`.
  (Context: `m=49,50,51,54,56,59,60` give the same structure pattern:
  `(0,0,6)` dominant, `(1,0,4)` present, no `(1,1,5)/(2,2,4)`;
  [bl-balanced-24-l204-search-506.md](bl-balanced-24-l204-search-506.md),
  [bl-balanced-24-l216-search-506.md](bl-balanced-24-l216-search-506.md),
  [bl-balanced-24-l224-search-506.md](bl-balanced-24-l224-search-506.md),
  [bl-balanced-24-l236-search-506.md](bl-balanced-24-l236-search-506.md).)
- **Single-swap family over block base `B_m = A^m C^m G^m T^m`, `m=61`.**
  22326 swaps checked. 480 realized `(2,4)`, all `SEP*` (max beta
  `0.094503...`), all `(0,0,6)`.
- **Random balanced base `S`, all single swaps, `L=244`.** 3 random
  balanced primitive `S` (22326 swaps each): no `(2,4)` swap found.
- **`(2,2)`-family plus second-swap construction, `L=244`.** Starting from
  `g_{22}=swap(S_{61},0,4)` (profile prefix `[2,2,4,4,4]`), 144 disjoint
  second swaps were tested (200 attempts, disjointness/non-touching filter);
  2 `(2,4)` hits were observed, both `SEP*` (beta `0.125493...`),
  both `(0,0,6)`.
- **Random balanced pair sampling, `L=244`.** 40 sampled balanced primitive
  non-rotation pairs (deterministic RNG): no `(2,4)` pair observed.

**Result:** witness not found in this searched range. Realized `(2,4)`
profile prefixes were found (all `SEP*`, low-beta, lonely-close-alignments),
and the observed `D` constraints among them were `D=6` (`(0,0,6)`) and
`D=4` (`(1,0,4)`) only; `D=5` (`(1,1,5)`) and the other `D=4` row
`(2,2,4)` were not realized in this search.

## 3. What this does not claim

- No non-`SEP*` witness found; no claim that none exists at `L=244` (or any
  `L>=196`).
- No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No general lower bound on sample complexity.
- No claim that the 4k-deviation-set construction is unrealizable for
  `(2,4)` (it is only un-realized in this targeted search; its lower-bound
  value is above `0.40` at `L>=200`).
- No claim that `D=5` / `(1,1,5)` or `D=4` / `(2,2,4)` are unrealizable for
  balanced `(2,4)` pairs at `L=244` (negative evidence only).
- No exhaustive search over all balanced pairs.
- No Lean-checked statement.

## 4. Evidence / verifier

Verifier:
[verify_506_bl_balanced_24_l244_search.py](verify_506_bl_balanced_24_l244_search.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and Phi-uncertified threshold for `(2,4)` around `L=244`
  (`L=192` certified, `L=196/200/204/208/212/216/220/224/228/232/236/240/244`
  uncertified; monotonicity sanity).
- [B] the proved `(2,4)` feasible `(k,s,D)` table and the
  `D = e1+e2-2k+s` formula on exhaustive small / sampled balanced primitive
  pairs.
- [C] 4k-family lower bound and Phi-extremal profile at `L=244`
  (`m=61`, `k=60=m-1`, beta `0.483638...`, 4k lower bound `0.477041...`).
- [D] single-swap targeted search over `S_m` for `m=61` and `B_m` for `m=61`
  (reports `(2,4)` realizations, beta range, and `(k,s,D)` structures).
- [E] random balanced-`S` swap search at `L=244` and a
  `(2,2)`-family-plus-second-swap construction attempt.
- [F] random balanced-pair sampling at `L=244` filtered for `(2,4)`.

Run:
`python3 -I docs/research/verify_506_bl_balanced_24_l244_search.py`
prints `OK (4414 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_24_l244_search.py --mutate`
prints `MUTATION FAIL (2 bad cases): Phi(244,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=244`
and exits 1.

## References

- [bl-balanced-24-l236-search-506.md](bl-balanced-24-l236-search-506.md)
- [bl-balanced-24-l224-search-506.md](bl-balanced-24-l224-search-506.md)
- [bl-balanced-24-l216-search-506.md](bl-balanced-24-l216-search-506.md)
- [bl-balanced-24-l204-search-506.md](bl-balanced-24-l204-search-506.md)
- [bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)
- [bl-balanced-24-l196-struct-506.md](bl-balanced-24-l196-struct-506.md)
- [bl-balanced-24-d4-family-506.md](bl-balanced-24-d4-family-506.md)
- [bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md)
- [bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Do a targeted explicit search at `L=244` for a balanced `(2,4)`
non-`SEP*` candidate by realizing feasible `D=4/5/6` constraints. Report
witness or no-witness-in-range; do not claim nonexistence/closure.

**Result:** [proved arithmetic] At `L=244` (`m=61`) the `(2,4)` Phi-extremal
profile is `(2, 4*61, 242, 244*181)` with beta `0.483638... > 0.40`; the
4k-shift-only lower bound is `f^2+60*f^4+183*f^244 = 0.477041... > 0.40`, so
a realized 4k pattern would be a non-`SEP*` witness at this length.
[proved/imported] Feasible `(2,4)` structures are
`(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` (`D in {4,5,6}`). [numerical/negative]
Targeted explicit searches at `L=244` found realizable `(2,4)` profile
prefixes but no non-`SEP*` witness: `S_m` single swaps (22326) gave 3540
`(2,4)` hits, all `SEP*` (beta `0.125493...`), structures
`(0,0,6):3480,(1,0,4):60`; `B_m` single swaps gave 480 `(2,4)` hits, all
`SEP*` (max beta `0.094503...`), all `(0,0,6)`; 3 random balanced-`S` swap
scans gave no `(2,4)` hit; a `(2,2)`+second-swap construction (200 attempts,
144 disjoint/non-touching tries) gave 2 `(2,4)` hits, both `SEP*`
(beta `0.125493...`), both `(0,0,6)`; 40 random balanced-pair
samples gave no `(2,4)` pair. No witness in searched range.

**Epistemic class:** [proved] intersection-structure table (imported);
[proved arithmetic] Phi/4k-lower-bound threshold at `L=244`;
[numerical] finite targeted searches. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition primitive pairs;
imported balanced-floor/triangle/Phi/profile/D-family facts as cited.

**Evidence:** [verify_506_bl_balanced_24_l244_search.py](verify_506_bl_balanced_24_l244_search.py)
(`OK (4414 checks)`); `--mutate` fails (2 bad cases).

**Failed approaches / not attempted:** single-swap and
`(2,2)`+second-swap constructions produced no non-`SEP*` `(2,4)` realization
(the second-swap construction produced 2 `(2,4)` hits, both `SEP*`). No
exhaustive search over all balanced pairs at `L=244`; no constructive
4k-deviation-set realization for `(2,4)` found; no proof of nonexistence.
The `D=5` `(1,1,5)` and `D=4` `(2,2,4)` rows were not realized in this
targeted search (negative evidence only).

**Recommended next packet:** [judgement] attempt an explicit 4k-deviation
construction for `(2,4)` at `L>=200` (where the 4k lower bound is above
`0.40`): choose `D_S, D_g` relative to `("TGCA")^m` (or another balanced
base) realizing one distance-2 and `m-1` distance-4 4k-alignments with
balanced/primitive `S,g`; if found, check O1/`L_cp` and residual-menu
obligations explicitly (non-`SEP*` alone is not residual membership).

**Branch:** `research/506-s51-bl-balanced-24-l244-search-20261229`
**Commit:** (this commit)

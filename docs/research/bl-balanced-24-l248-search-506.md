# `B = L` balanced `(2,4)` at `L=248`: targeted search by feasible `D=4/5/6` constraints (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit search, no witness
found in range); not Lean-checked; no nonexistence/closure claim.**
Session 51, 2026-12-30, branch
`research/506-s51-bl-balanced-24-l248-search-20261229`, based on
`origin/optimal-noisy`. It does a targeted explicit search at `L=248`
(`m=62`, inside the Phi-uncertified range for balanced `(e1,e2)=(2,4)`,
per [bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md) /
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

## 1. `L=248` threshold and 4k lower bound [proved arithmetic]

For `L=248` (`m=62`), `M = 3L^2/4 - e1-e2 = 46122`,
`n'=L-2=246`, `total_excess = n'*L - M = 14886`, `cap=L-e2=244`,
`k=floor(total_excess/cap)=61=m-1`, `rem=2`. The Phi-extremal
(maximum-beta) integer profile for `(2,4)` is

`(2, 4*62, 246, 248*184)`,
`beta = f^2 + 61*f^4 + f^246 + 184*f^248 = 0.490235... > 0.40`.

The 4k-shift-only lower bound (1 alignment at distance 2, `m-1` at distance
4, rest at distance `L`) is

`f^2 + (m-1)*f^4 + (L-m)*f^L = f^2 + 61*f^4 + 186*f^248 = 0.483638... > 0.40`

(omitting the tiny tail gives the same value at displayed precision:
`f^2+61*f^4 = 0.483638...`). Thus `L=248` is above the 4k lower-bound
threshold (the threshold is `m=49/50`, i.e. `L=196/200`): a realized
4k-deviation pattern with the right `(2,4)` prefix would already be a
non-`SEP*` witness at `L=248`. This is a constraint/value check only; no
such realization is found by this search.

## 2. Targeted explicit search at `L=248` by `D=4/5/6` constraints [numerical / negative evidence]

Targeted searches were run (deterministic seeds / fixed bases; verifier
`[D]-[F]`), classifying each found `(2,4)` candidate by its feasible
`(k,s,D)` structure (with `r1` the shift realizing `e1=2`, `r2` the first
shift realizing `e2=4`). The feasible rows are exactly
`(0,0,6),(1,0,4),(1,1,5),(2,2,4)` (`D in {4,5,6}`); the search reports which
rows are realized among found `(2,4)` candidates.

- **Single-swap family over `S_m = "CGTA"+("TGCA")^(m-1)`, `m=62`
  (`L=248`).** 23064 balanced single-letter swaps checked. 3660 swaps
  realized prefix `(2,4)`, all `SEP*` (beta `0.126029...` min=max at
  displayed precision in this family). Realized structures:
  `(0,0,6): 3540`, `(1,0,4): 120`; no `(1,1,5)`, no `(2,2,4)`.
- **Single-swap family over block base `B_m = A^m C^m G^m T^m`, `m=62`.**
  23064 swaps checked. 488 realized `(2,4)`, all `SEP*` (max beta
  `0.094503...`), all `(0,0,6)`.
- **Random balanced base `S`, all single swaps, `L=248`.** 3 random
  balanced primitive `S` (23064 swaps each): no `(2,4)` swap found.
- **`(2,2)`-family plus second-swap construction, `L=248`.** Starting from
  `g_{22}=swap(S_{62},0,4)` (profile prefix `[2,2,4,4,4]`), 146 disjoint
  second swaps were tested (200 attempts, disjointness/non-touching filter);
  no `(2,4)` hit was observed.
- **Random balanced pair sampling, `L=248`.** 40 sampled balanced primitive
  non-rotation pairs (deterministic RNG): no `(2,4)` pair observed.

**Result:** witness not found in this searched range. Realized `(2,4)`
profile prefixes were found (all `SEP*`, low-beta, lonely-close-alignments),
and the observed `D` constraints among them were `D=6` (`(0,0,6)`) and
`D=4` (`(1,0,4)`) only; `D=5` (`(1,1,5)`) and the other `D=4` row
`(2,2,4)` were not realized in this search.

## 3. What this does not claim

- No non-`SEP*` witness found; no claim that none exists at `L=248` (or any
  `L>=196`).
- No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No general lower bound on sample complexity.
- No claim that the 4k-deviation-set construction is unrealizable for
  `(2,4)` (it is only un-realized in this targeted search; its lower-bound
  value is above `0.40` at `L>=200`).
- No claim that `D=5` / `(1,1,5)` or `D=4` / `(2,2,4)` are unrealizable for
  balanced `(2,4)` pairs at `L=248` (negative evidence only).
- No exhaustive search over all balanced pairs.
- No Lean-checked statement.

## 4. Evidence / verifier

Verifier:
[verify_506_bl_balanced_24_l248_search.py](verify_506_bl_balanced_24_l248_search.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and Phi-uncertified threshold for `(2,4)` around `L=248`
  (`L=192` certified, `L=196/200/.../248` uncertified; monotonicity sanity).
- [B] the proved `(2,4)` feasible `(k,s,D)` table and the
  `D = e1+e2-2k+s` formula on exhaustive small / sampled balanced primitive
  pairs.
- [C] 4k-family lower bound and Phi-extremal profile at `L=248`
  (`m=62`, `k=61=m-1`, beta `0.490235...`, 4k lower bound `0.483638...`).
- [D] single-swap targeted search over `S_m` for `m=62` and `B_m` for `m=62`
  (reports `(2,4)` realizations, beta range, and `(k,s,D)` structures).
- [E] random balanced-`S` swap search at `L=248` and a
  `(2,2)`-family-plus-second-swap construction attempt.
- [F] random balanced-pair sampling at `L=248` filtered for `(2,4)`.

Run:
`python3 -I docs/research/verify_506_bl_balanced_24_l248_search.py`
prints `OK (4540 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_24_l248_search.py --mutate`
prints `MUTATION FAIL (2 bad cases): Phi(248,2,4) treated as certified; 4k lower bound witness guard would miss beta>0.40 at L=248`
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

**Question:** Do a targeted explicit search at `L=248` for a balanced `(2,4)`
non-`SEP*` candidate by realizing feasible `D=4/5/6` constraints. Report
witness or no-witness-in-range; do not claim nonexistence/closure.

**Result:** [proved arithmetic] At `L=248` (`m=62`) the `(2,4)` Phi-extremal
profile is `(2, 4*62, 246, 248*184)` with beta `0.490235... > 0.40`; the
4k-shift-only lower bound is `f^2+61*f^4+186*f^248 = 0.483638... > 0.40`, so
a realized 4k pattern would be a non-`SEP*` witness at this length.
[proved/imported] Feasible `(2,4)` structures are
`(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` (`D in {4,5,6}`). [numerical/negative]
Targeted explicit searches at `L=248` found realizable `(2,4)` profile
prefixes but no non-`SEP*` witness: `S_m` single swaps (23064) gave 3660
`(2,4)` hits, all `SEP*` (beta `0.126029...`), structures
`(0,0,6):3540,(1,0,4):120`; `B_m` single swaps gave 488 `(2,4)` hits, all
`SEP*` (max beta `0.094503...`), all `(0,0,6)`; 3 random balanced-`S` swap
scans gave no `(2,4)` hit; a `(2,2)`+second-swap construction (200 attempts,
146 disjoint/non-touching tries) gave no `(2,4)` hit; 40 random balanced-pair
samples gave no `(2,4)` pair. No witness in searched range.

**Epistemic class:** [proved] intersection-structure table (imported);
[proved arithmetic] Phi/4k-lower-bound threshold at `L=248`;
[numerical] finite targeted searches. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition primitive pairs;
imported balanced-floor/triangle/Phi/profile/D-family facts as cited.

**Evidence:** verifier
[verify_506_bl_balanced_24_l248_search.py](verify_506_bl_balanced_24_l248_search.py)
(stdlib only, deterministic; `python3 -I` prints `OK (4540 checks)`;
`--mutate` prints `MUTATION FAIL (2 bad cases)` and exits 1).

**Failed approaches:** none recorded as proof; the single-swap and
random-pair scans are negative evidence only and do not establish
nonexistence.

**Recommended next packet:** continue the targeted explicit search at the
next unclosed length (e.g. `L=252` or `L=260`) or investigate the
unrealized `(1,1,5)`/`(2,2,4)` rows via direct constructions; keep the
`D=4/5/6` constraints and scope lock unchanged. Do not claim closure.

**Branch:** `research/506-s51-bl-balanced-24-l248-search-20261229`
**Commit:** (to be filled after commit)

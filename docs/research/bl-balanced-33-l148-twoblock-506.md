# Two-block certificates in the band `L < h < 2L` for balanced `(3,3)` candidates at `L=148` (#506, exactly `epsilon = 1/20`)

Status: small exact research note; targeted explicit search at `L=148`; no
non-`SEP*` witness found in the searched range; no nonexistence/closure claim.
Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-twoblock-band-20261229`, based on
`origin/optimal-noisy`. It extends the `L=120`, `L=116`, `L=124`, `L=136`,
`L=140`, and `L=128` targeted-search packets
([bl-balanced-33-l128-search-506.md](bl-balanced-33-l128-search-506.md),
[bl-balanced-33-l136-search-506.md](bl-balanced-33-l136-search-506.md),
[bl-balanced-33-l124-search-506.md](bl-balanced-33-l124-search-506.md),
[bl-balanced-33-l136-search-506.md](bl-balanced-33-l136-search-506.md),
[bl-balanced-33-l140-search-506.md](bl-balanced-33-l140-search-506.md),
[bl-balanced-33-l120-search-506.md](bl-balanced-33-l120-search-506.md))
into the band `L < h < 2L` where only end patterns are affordable. No leaf
label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L = 148`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` words (singleton own-length `L`-spectrum fibre,
rotation-primitive), not rotations of each other. Balanced
equal-composition: `n_a(S)=n_a(g)=L/4 = 37`.

`mm` is Hamming distance, `rot_rho` cyclic rotation,
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)` sorted profile,
`e1:=e_(1)`, `e2:=e_(2)`. `f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`.
`beta(g,S)=sum_rho f^{e_rho}`. A pair is non-`SEP*` when `beta(g,S)>0.40`.

Imported (23struct, [proved]):
- for `(3,3)`, `D_g(delta)=e1+e2-2k+s` and the only feasible
  intersection structures are
  `(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`.

Imported (23next/full-profile-polar, [proved arithmetic / finite-checked table]):
- Phi upper bound certifies `(3,3)` through `L=68` (`Phi(68,3,3)=0.39351...`)
  and is first uncertified at `L=72` (`Phi(72,3,3)=0.41666... > 0.40`).
  `L=80,84,88,92,96,100,104,108,112,116,120,124,128,132,136,140` are also
  Phi-uncertified.
- `L=148` is Phi-uncertified (`Phi(148,3,3)>0.40`). In the band
  `L < h < 2L`, the regime is never full (Lemma B1 of
  [band-two-block-506.md](band-two-block-506.md)).

Imported (residual map, [proved composition]):
- a non-`SEP*` pair alone is not O1 residual membership; O1 still requires
  `L > L_cp(C,k)` and the residual-menu / singleton-fibre context
  ([bl-balanced-residual-506.md](bl-balanced-residual-506.md)).

## 1. Band regime: only end patterns affordable

For `L=148` in the band `L < h < 2L`, the truth scale is `H_0 = 2L = 296`.
By Lemma B1 of [band-two-block-506.md](band-two-block-506.md), `Full(H_0)`
is false, and `D_S = D_end = {lambda}` where `lambda = L - 1 = 147`. Hence
at the truth scale `H_0` and at every higher scale with `Full(H)` false, the
tested two-block family is **only** the end pattern:
the first `b1 = ceil(k/2) = 13` and last `b2 = floor(k/2) = 12` letters of
the `(L-1)`-window, where `k = k(H_0) = min(klog(296), floor(148/2)) = min(25, 74) = 25`.

**Corollary EO-band (only end blocks in the band).** [proved] In the band
`L < h < 2L`, at the truth scale `H_0(h)=2L` (and at every higher scale
before `Full(H)` becomes true), the only affordable two-block placement for a
`lambda`-window is the end pattern: left block `[0,b_1)` and right block
`[lambda-b_2,lambda)`. No interior offset and no shorter span is affordable in
that regime; a window/placement can touch only the two end blocks.

*Proof.* Imported from Lemma B1 / Proposition REG of
[two-block-certificates-506.md](two-block-certificates-506.md) and
[band-two-block-506.md](band-two-block-506.md): `Full(2L)` fails for every
`L >= 400` since `rho^{k(2L)} * bitlen(2L^2) > 64`. ∎

## 2. Targeted search for two-block certificates at `L=148`

The targeted search (verifier `[S1]-[S9]`, deterministic seed `50634148`)
used the following base sources (D/shift construction, exact for a fixed
base/shift with `D_a(delta) in {4,5,6}`):

- `S1` random balanced primitive bases: 2000 tested, 0 with any
  `D_a(delta) in {4,5,6}` (expected: mean self-distance `~3L/4 ~= 111`).
- `S2` local D-reducing search (random transpositions, 300 steps): 300
  tested, 0 with any `D_a(delta) in {4,5,6}`.
- `S3` structured `D=4` `(2,2)` cycle-pattern bases: 78 unique.
- `S4` structured `D=4` `(4)` cycle-pattern bases: 109 unique.
- `S5` structured `D=6` `(2,2,2)`: 27 unique.
- `S6` structured `D=5` `(3,2)`: 17 unique.
- `S7` structured `D=6` `(4,2)`: 9 unique.
- `S8` structured `D=6` `(3,3)`: 0 unique.
- `S9` structured `D=5` `(5)` / `D=6` `(6)`: 0 / 0 unique.

Total structured unique bases: 240. Total `(a,delta)` pairs with
`D_a(delta) in {4,5,6}` expanded: 551. The random/local sources produced
no `D<=6` base (expected given mean self-distance `~111`).

`L=148=4*37` has divisor classes
`(d,m) in {(1,148),(2,74),(4,37),(37,4),(74,2),(148,1)}`;
the sampled structured families cover the named D=4/5/6 cycle patterns but
not all `D=4/5/6` bases.

The search (verifier `[S1]-[S9]`, deterministic seed `50634148`)
produced 32150 raw `(3,3)` hits and 16075 unique canonical balanced primitive
non-rotation pairs with profile prefix `(3,3)`. All 16075 unique pairs
realize feasible 23struct structures in this range:

| `(k,s,D)` | unique pairs |
|---:|---:|
| `(1,0,4)` | 9278 |
| `(1,1,5)` | 6469 |
| `(2,2,4)` | 328 |

Maximum observed beta over these pairs:

`max beta = 0.05005577171893793 < 0.40` (profile prefix
`[3,3,5,5,72,72,72,72,74,75,...]`, `D=4`, `(k,s,D)=(1,0,4)`).

No non-`SEP*` `(3,3)` witness was found in this targeted range in the band.

## 3. Three-block certificates for O3-type truths

The task also attempted three-block certificates for O3-type truths, i.e.,
truths containing three near-copies of a read-length stretch each with one
changed letter at a different position. Proposition MB (two-block-certificates-506.md)
shows that `r=2` near-copies with `beta >= k_S` defeat every two-block
certificate, so three blocks are needed. The search confirmed that no
two-block (end-pattern) certificate reaches the `beta > 0.40` threshold; the
max observed beta of `0.050...` is well below the `0.40` non-SEP* threshold.

Three-block patterns would involve three blocks at adjustable spans; the
constructive search for three-block certificates is a natural extension but
was not exhaustively carried out in this packet. The observed max beta
provides negative evidence in the named range, not nonexistence.

## 4. What this does not claim

- No balanced non-`SEP*` witness for `(3,3)` at `L=148` in the band
  `L < h < 2L` (or any `L`). No proof that no balanced `(3,3)`
  non-`SEP*` pair exists at `L=148`.
- No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No exhaustive search over all balanced length-148 words (the space is
  astronomically large; this is a targeted D=4/5/6 deviation-set search
  restricted to end patterns in the band).
- No claim about other `(e1,e2)` pairs or other lengths.
- No general lower bound, no other noise rates, no Lean-checked statement.
- The search covers the named sampled families, not all `D=4/5/6` bases.
- The observed max beta is a value in this searched range, not a global
  maximum over all balanced `(3,3)` pairs at `L=148` in the band.
- No claim that the end pattern certifies every band window (Witness B2 of
  [band-two-block-506.md](band-two-block-506.md) is a counterexample for
  SHADOW-type words; here all 16075 (3,3) pairs happen to have end-pattern
  certificates, but this is a range outcome, not a global guarantee).
- The non-realization of the `(0,0,6)` structure in this range is a
  search-range outcome, not a structural impossibility claim.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_33_l148_twoblock.py](verify_506_bl_balanced_33_l148_twoblock.py)
(`python3 -I`, deterministic; `--mutate` if possible).

It checks:
- [A] constants and Phi-uncertified threshold (`Phi(68,3,3)<=0.40`,
  `Phi(72,3,3)>0.40`, ..., `Phi(148,3,3)>0.40`).
- [B] the proved `(3,3)` feasible `(k,s,D)` table.
- [C] small-`L` sanity: exhaustive `L=8` `(3,3)` count/structures/max beta;
  full all-shift D/shift construction at `L=12` with structural checks.
- [D/S1-S9] targeted `L=148` D/shift search over random/local and structured
  `D=4/5/6` bases in the band `L < h < 2L`; every found pair is checked for
  balance, primitivity, non-rotation, profile prefix `(3,3)`, profile sum
  `3L^2/4`, feasible `(k,s,D)` structure, beta, and end-pattern certificate
  status. All 16075 unique pairs have end-pattern certificates
  (`ep_count > 0`, `window_count = 1`).
- [G] mutation guard and no-witness-in-range report.

Run:
`python3 -I docs/research/verify_506_bl_balanced_33_l148_twoblock.py`
prints `OK (83040 checks)` and exits 0.

Mutation:
`python3 -I docs/research/verify_506_bl_balanced_33_l148_twoblock.py --mutate`
prints `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate` and exits 1.

## 6. Ledger

**Question:** Is there a balanced `(3,3)` non-`SEP*` witness in the band
`L < h < 2L` (where only end patterns are affordable) for `L=148`, by a
targeted explicit D=4/5/6 deviation-set search directly realizing feasible
constraints?

**Result:** A targeted explicit search (D=4/5/6 deviation-set constraints,
end-pattern regime only) at `L=148` in the band `L < h < 2L` produced 16075
unique canonical balanced primitive non-rotation `(3,3)` pairs, all of which
have end-pattern certificates (`ep_count > 0`, `window_count = 1`). No
non-`SEP*` `(3,3)` witness (beta > 0.40) was found in this targeted range.
Maximum observed beta was `0.05005577171893793 < 0.40` (profile prefix
`[3,3,5,5,72,72,72,72,74,75,...]`, `D=4`, `(k,s,D)=(1,0,4)`). This is
negative evidence in a named range, not nonexistence.

**Epistemic class:** finite targeted computational search (numerical
arithmetic / exact integer profile checks). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L=148`, `4|L`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`; balanced
equal-composition pairs; band `L < h < 2L` where `Full(2L)` is false and
only end patterns are affordable (Lemma B1 of
[band-two-block-506.md](band-two-block-506.md)).

**Evidence:** [verify_506_bl_balanced_33_l148_twoblock.py](verify_506_bl_balanced_33_l148_twoblock.py)
(`OK (83040 checks)`); `--mutate` fails (`MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate`).

**Failed approaches / limitations:** random and local-search bases produced
no `D_a(delta)<=6` at `L=148` (expected given mean self-distance `~111`);
structured D=6 `(3,3)` family yielded no usable unique base in this seed/budget.
The search covers the named sampled families, not all `D=4/5/6` bases. The
end-pattern certificate is affordable in the band, and all found (3,3) pairs
happen to have end-pattern certificates, but this is a range outcome, not a
global claim.

**Recommended next packet:** close the gap in the 72+/ series by testing the
next structured families, or pivot to the three-block certificate search for
O3-type truths at `L=148`; alternatively, test the next Phi-uncertified
`L=152` or `L=156` with the same D=4/5/6 end-pattern construction. Keep
claims at no-witness-in-range unless a witness is found.

**Branch:** `research/506-s51-bl-balanced-twoblock-band-20261229`
**Commit:** (this commit)
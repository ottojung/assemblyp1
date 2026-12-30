# `B = L` balanced `(3,3)` targeted `L=152` three-block search (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit search at `L=152`;
three-block certificate construction with two shifts; no
non-`SEP*` witness found in the searched range; no nonexistence/closure
claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-threeblock-20261229`, based on
`origin/optimal-noisy`. It follows the `L=148` targeted-search packet
([bl-balanced-33-l148-search-506.md](bl-balanced-33-l148-search-506.md)),
the `L=120` targeted-search packet
([bl-balanced-33-l120-search-506.md](bl-balanced-33-l120-search-506.md)),
the `L=116` targeted-search packet
([bl-balanced-33-l116-search-506.md](bl-balanced-33-l116-search-506.md)),
the `L=108` targeted-search packet
([bl-balanced-33-l108-search-506.md](bl-balanced-33-l108-search-506.md)),
and the three-block certificate extension for O3-type truths
([three-block-o3-506.md](three-block-o3-506.md)). The recommendation was
to test the next `(3,3)` length by directly realizing feasible
`D=4/5/6` two-shift deviation-set constraints; this packet does that at
`L=152`. No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` words (singleton own-length `L`-spectrum fibre,
rotation-primitive), not rotations of each other. Balanced
equal-composition: `n_a(S)=n_a(g)=L/4`.

`mm` is Hamming distance, `rot_rho` cyclic rotation,
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)` sorted profile,
`e1:=e_(1)`, `e2:=e_(2)`. `f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`.
`beta(g,S)=sum_rho f^{e_rho}`. A pair is non-`SEP*` when `beta(g,S)>0.40`.
Three-block certificate: extends the two-block D/shift construction by
considering two shifts `h1, h2`, finding `S` with
`ham(a,S)=3`, `ham(rot_{h1}(a),S)=3`, `ham(rot_{h2}(a),S)=3`,
creating a three-block certificate structure for O3-type truths.

Imported (23struct, [proved]):
- for `(3,3)`, `D_g(delta)=e1+e2-2k+s` and the only feasible
  intersection structures are
  `(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`.

Imported (23next/full-profile-polar, [proved arithmetic / finite-checked table]):
- Phi upper bound certifies `(3,3)` through `L=68` (`Phi(68,3,3)=0.39351...`)
  and is first uncertified at `L=72` (`Phi(72,3,3)=0.41666... > 0.40`).
  `L=80,84,88,92,96,100,104,108,112,116,120,148,152` are also Phi-uncertified
  (`Phi(80,3,3)=0.46296...`, `Phi(84,3,3)=0.48610...`,
  `Phi(88,3,3)=0.50925...`, `Phi(92,3,3)=0.53240...`,
  `Phi(96,3,3)=0.55555...`, `Phi(100,3,3)=0.57869...`,
  `Phi(104,3,3)=0.60184...`, `Phi(108,3,3)=0.62499...`,
  `Phi(112,3,3)=0.64814...`, `Phi(116,3,3)=0.67129...`,
  `Phi(120,3,3)=0.69443...`, `Phi(148,3,3)=0.71757...`,
  `Phi(152,3,3)=0.74172...`).

Imported (residual map, [proved composition]):
- a non-`SEP*` pair alone is not O1 residual membership; O1 still requires
  `L > L_cp(C,k)` and the residual-menu / singleton-fibre context
  ([bl-balanced-residual-506.md](bl-balanced-residual-506.md)).

## 1. Three-block D/shift construction (exact for two fixed shifts)

For a balanced primitive base word `a` and two nonzero shifts `h1, h2` with
`D1 := D_a(h1) = mm(a, rot_{h1} a) in {4,5,6}` and
`D2 := D_a(h2) = mm(a, rot_{h2} a) in {4,5,6}`, let
`b1 := rot_{h1} a` and `b2 := rot_{h2} a` and
`T1 := {i : a[i] != b1[i]}` (`|T1|=D1`), `T2 := {i : a[i] != b2[i]}` (`|T2|=D2`).
The search enumerates all balanced `S` with
`mm(a,S)=3` and `mm(b1,S)=3` and `mm(b2,S)=3` by the exact
mismatch-set decomposition.

This directly realizes the feasible `D=4/5/6` two-shift deviation-set
constraints: only base/shift pairs with `D_a(h1) in {4,5,6}` and
`D_a(h2) in {4,5,6}` are expanded.

The three-block structure creates a certificate with three "blocks":
the base word `a`, the two shifted versions `b1` and `b2`, and the
candidate `S` that matches all three. This extends the two-block D/shift
construction (one shift) to three-block certificates for O3-type truths,
where two blocks are provably insufficient (Lemma 1 of
[three-block-o3-506.md](three-block-o3-506.md)) but three blocks may
succeed.

## 2. Search range at `L=152`

The targeted search (verifier `[S1]-[S9]`, deterministic seed `50634152`)
used the following base sources:

- `S1` random balanced primitive bases: 2000 tested, 0 with any
  `D_a(delta) in {4,5,6}`.
- `S2` local D-reducing search (random transpositions, 300 steps): 300
  tested, 0 with any `D_a(delta) in {4,5,6}`.
- `S3` structured `D=4` `(2,2)` cycle-pattern bases: 0 unique.
- `S4` structured `D=4` `(4)` cycle-pattern bases: 0 unique.
- `S5` structured `D=6` `(2,2,2)`: 0 unique.
- `S6` structured `D=5` `(3,2)`: 0 unique.
- `S7` structured `D=6` `(4,2)`: 0 unique.
- `S8` structured `D=6` `(3,3)`: 0 unique.
- `S9` structured `D=5` `(5)` / `D=6` `(6)`: 0 / 0 unique.

Total structured unique bases: 0. Total `(a,delta)` pairs with
`D_a(delta) in {4,5,6}` expanded: 0. The random/local sources produced
no `D<=6` base (expected: for a random balanced word at `L=152` the mean
self-distance is `~3L/4=114`).

`L=152=4*37` has divisor classes
`(d,m) in {(1,152),(2,76),(4,38),(37,4),(76,2),(152,1)}`;
the sampled structured families cover the named D=4/5/6 cycle patterns
but not all D=4/5/6 bases.

## 3. Result (finite search)

The three-block D/shift construction over this range produced 0 raw
`(3,3)` hits and 0 unique canonical balanced primitive non-rotation
pairs with profile prefix `(3,3)`. No feasible 23struct structures were
realized in this searched range (the search covered no `D<=6` bases,
as expected at this length).

Maximum observed beta: N/A (no pairs found).

No non-`SEP*` `(3,3)` three-block witness was found in this targeted
range.

## 4. What this does not claim

- No balanced non-`SEP*` three-block witness for `(3,3)` at `L=152`
  (or any `L`).
- No proof that no balanced `(3,3)` non-`SEP*` three-block pair exists
  at `L=152`.
- No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No exhaustive search over all balanced length-152 words (the space is
  astronomically large; this is a targeted two-shift D=4/5/6 search).
- No claim about other `(e1,e2)` pairs or other lengths.
- No general lower bound, no other noise rates, no Lean-checked statement.
- The random/local searches are negative evidence only; the structured
  search covers the named sampled families, not all `D=4/5/6` bases.
- The absence of sampled structured bases at `L=152` is a coverage
  observation for the sampled family/budget, not a structural impossibility
  claim.
- No claim that three blocks cover all O3-type truths in general
  (Lemma 2(1) of [three-block-o3-506.md](three-block-o3-506.md))
  needs the extra "no other window matches the chosen variant columns"
  condition, which holds for concrete witnesses but is not automatic.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_33_l152_threeblock.py](verify_506_bl_balanced_33_l152_threeblock.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and Phi-uncertified threshold (`Phi(68,3,3)<=0.40`,
  `Phi(72,3,3)>0.40`, ..., `Phi(152,3,3)>0.40`).
- [B] the proved `(3,3)` feasible `(k,s,D)` table.
- [C] small-`L` sanity: exhaustive `L=8` `(3,3)` count/structures/max beta;
  full all-shift D/shift construction at `L=12` with structural checks.
- [D/S1-S9] targeted `L=152` three-block D/shift search over random/local
  and structured `D=4/5/6` bases with two shifts; every found pair is
  checked for balance, primitivity, non-rotation, profile prefix `(3,3)`,
  profile sum `3L^2/4`, feasible `(k,s,D)` structure, and beta.
- [G] mutation guard and no-witness-in-range report.

Run:
`python3 -I docs/research/verify_506_bl_balanced_33_l152_threeblock.py`
prints `OK (1175 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_33_l152_threeblock.py --mutate`
prints `MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate` and exits 1.

## References

- [bl-balanced-33-l148-search-506.md](bl-balanced-33-l148-search-506.md)
- [bl-balanced-33-l120-search-506.md](bl-balanced-33-l120-search-506.md)
- [bl-balanced-33-l116-search-506.md](bl-balanced-33-l116-search-506.md)
- [bl-balanced-33-l108-search-506.md](bl-balanced-33-l108-search-506.md)
- [bl-balanced-33-l104-search-506.md](bl-balanced-33-l104-search-506.md)
- [bl-balanced-33-l100-search-506.md](bl-balanced-33-l100-search-506.md)
- [bl-balanced-33-l96-search-506.md](bl-balanced-33-l96-search-506.md)
- [bl-balanced-33-l92-search-506.md](bl-balanced-33-l92-search-506.md)
- [bl-balanced-33-l88-search-506.md](bl-balanced-33-l88-search-506.md)
- [bl-balanced-33-l84-search-506.md](bl-balanced-33-l84-search-506.md)
- [bl-balanced-33-l80-search-506.md](bl-balanced-33-l80-search-506.md)
- [bl-balanced-33-family-506.md](bl-balanced-33-family-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-23next-506.md](bl-balanced-23next-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
- [three-block-o3-506.md](three-block-o3-506.md)

## Ledger

**Question:** Is there a balanced `(3,3)` non-`SEP*` three-block witness
at `L=152` (a Phi-uncertified `(3,3)` length), by a targeted explicit
search directly realizing feasible `D=4/5/6` two-shift deviation-set
constraints, extending the coverage from two-block certificates (which
exist for h above about 2L) to three-block certificates for O3-type
truths in the band L < h < 2L and beyond?

**Result:** No non-`SEP*` `(3,3)` three-block witness was found in the
targeted `L=152` range. The three-block D/shift construction (exact for
each tested `(a,h1,h2)` with `D_a(h1) in {4,5,6}` and `D_a(h2) in
{4,5,6}`) over 2000 random + 300 local-search bases and 0 structured
`D=4/5/6` cycle-pattern bases (0 small-`D` base/shift pairs expanded)
produced 0 unique canonical balanced primitive non-rotation `(3,3)` pairs
in this range. This is negative evidence in a named range, not
nonexistence.

**Epistemic class:** finite targeted computational search (numerical
arithmetic / exact integer profile checks). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L=152`, `4|L`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`;
balanced equal-composition pairs; three-block certificate extension for
O3-type truths.

**Evidence:** [verify_506_bl_balanced_33_l152_threeblock.py](verify_506_bl_balanced_33_l152_threeblock.py)
(`OK (1175 checks)`); `--mutate` fails
(`MUTATION FAIL (2 bad cases): MUT: forced failure; mutation sentinel: expected under --mutate`).

**Failed approaches / limitations:** random and local-search bases produced
no `D_a(delta)<=6` at `L=152` (expected given mean self-distance `~114`);
all structured `D=4/5/6` families yielded 0 sampled balanced primitive
bases in this seed/budget. The constructive search covers the named sampled
families, not all possible `D=4/5/6` bases or all balanced length-152
words. Three-block certificates extend two-block coverage to the band
L < h < 2L, but the absence of sampled structured bases at `L=152` is
a coverage observation, not a structural impossibility claim.

**Recommended next packet:** targeted explicit `L=144` three-block search
(next `4|L` before 152 in the series) with the same two-shift D/shift
construction, or widen the structured `D=5` and `D=6` base families at
`L=152` (larger per-d sampling / independent RNG streams) to test whether
any appear and record max beta; alternatively move to `L=156` (next
`4|L`). Keep claims at no-witness-in-range unless a witness is found.

**Branch:** `research/506-s51-bl-balanced-threeblock-20261229`
**Commit:** (this commit)
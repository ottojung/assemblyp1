# `B = L` balanced `(2,4)`: direct `D=6 (0,0,6)` search at `L >= 196` (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted direct search / finite
classification; no witness found in searched range; no closure claim).**
Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-d6-direct-20261229`, based on
`origin/optimal-noisy`. It targets the one balanced-`(2,4)` feasible
intersection structure not seen in the structured-family searches, namely
`(k,s,D) = (0,0,6)` (disjoint mismatch sets, base-shift distance `D=6`), at
the first `Phi`-uncertified lengths `L>=196`. No leaf label is changed.
Scope lock:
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
- balanced `(2,4)` first `Phi`-uncertified length is `L=196`
  (`U_24(192)=0.39787735586995354 <= 0.40 < 0.4044743454859817 = U_24(196)`);
  the 4k-family lower bound is insufficient at `L=196` and crosses at
  `L=200` ([bl-balanced-24-family-506.md](bl-balanced-24-family-506.md),
  [bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)).
  [proved arithmetic / imported]
- feasible `(2,4)` intersection structures for two alignments of sizes
  `(2,4)` with balanced floor `D >= 4` and triangle `D <= 6` are
  `(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` where
  `D = e1+e2-2k+s = 6-2k+s`, `k=|M1∩M2|`, `s` counts common mismatch
  positions whose rotated-`g` letters differ
  ([bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)).
  [proved / imported]
- explicit structured `(2,4)` families `B_m` (block base) and the
  `g_m`/`S_m` near-periodic families realize only `D=4` in the checked
  range; the `B_m` boundary-swap `(2,4)` hits use
  `(k,s,D) in {(1,0,4),(2,2,4)}` and the `g_m`/`S_m` hits use `(1,0,4)`
  in the checked range
  ([bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md),
  [bl-balanced-24-l200-construct-506.md](bl-balanced-24-l200-construct-506.md),
  [bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)).
  [finite-checked / imported]

The `D=6 (0,0,6)` case is the disjoint-mismatch case: the e1=2 mismatch
set and the e2=4 mismatch set are disjoint, so the realizing shift has
`D_g(delta)=mm(rot_delta g,g)=6`.

## 1. Direct D=6 (0,0,6) search [finite computation / negative in range]

For each base `g` below, the verifier enumerates every balanced-composition
transposition `S=swap(g,i,j)` (`S[i]!=S[j]`, `e1=2` at shift 0), computes
the full profile by the localized-delta formula
`mm(rot_r(g),S)=D_g(r)-[g_{i+r}!=g_i]-[g_{j+r}!=g_j]+[g_{i+r}!=g_j]+[g_{j+r}!=g_i]`
(`r!=0`), filters primitive non-rotation `(2,4)` hits, and classifies every
distance-4 shift by `(k,s,D_g(r))`.

### 1a. Structured bases at `L=196,200`

| base | `L` | `(2,4)` hits | `d=4` shift instances | structures seen | max beta |
|---|---:|---:|---:|---|---:|
| `B_m=A^m C^m G^m T^m` | 196 | 384 | 388 | `(1,0,4),(2,2,4)` | 0.094503452095 |
| `B_m` | 200 | 392 | 396 | `(1,0,4),(2,2,4)` | 0.094503452095 |
| `g_m=TGTACGCA (TGCA)^(m-2)` | 196 | 2256 | 4512 | `(1,0,4)` only | 0.119063541086 |
| `g_m` | 200 | 2352 | 4704 | `(1,0,4)` only | 0.119599360815 |
| `S_m=CGTA (TGCA)^(m-1)` | 196 | 2256 | 4512 | `(1,0,4)` only | 0.119063541086 |
| `S_m` | 200 | 2352 | 4704 | `(1,0,4)` only | 0.119599360815 |

No `D=6 (0,0,6)` instance appears among any `(2,4)` transposition of these
bases at `L=196` or `L=200`. All `(2,4)` hits are SEP* (max beta
`0.119599... << 0.40`).

The `g_m`/`S_m` row gives the same counts (the two bases are the same
near-periodic family up to the naming used in prior notes; they are checked
separately as named). The `B_m` row shows both `D=4` subtypes
`(1,0,4),(2,2,4)` but no `D=5` and no `D=6`.

### 1b. Random balanced primitive bases at `L=196,200`

Deterministic seeded scan (8 random balanced primitive bases at `L=196`,
6 at `L=200`; all transpositions per base): **no `(2,4)` hit was found at
all** (0 hits / 0 distance-4 shift instances). Consequently no `D=6
(0,0,6)` hit was found. This is consistent with the earlier
random-balanced-S swap search in
[bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md).

### 1c. Targeted D=6 constructive attempt

An additional deterministic seeded scan over 12 random balanced primitive
bases at `L=196` and 10 at `L=200` (all transpositions, classified by
`(k,s,D)` for distance-4 shifts) found **no** `(2,4)` hit realizing
`(0,0,6)` (and no `(2,4)` hit at all in these random-base scans, consistent
with 1b). Combined with the structured-base exhaustive transposition scans
above, no direct `D=6 (0,0,6)` balanced `(2,4)` witness was found in this
searched range.

## 2. Structural reading (judgement, not a proof)

The negative result is narrow but concrete. Among transpositions
(`e1=2` normalized to shift 0), a `(0,0,6)` realization requires a shift
`delta` with `D_g(delta)=6` whose four `S`-mismatches are disjoint from the
swap pair and leave the swap pair itself aligned. The searched structured
families instead realize `(2,4)` through `D=4` shifts: the block base
uses the block boundary (`D(B_m,1)=4`) and the near-periodic bases use the
4k-period shift structure. Random balanced bases produced no `(2,4)`
transpositions at all in the sampled range.

This does **not** prove that `(0,0,6)` is unrealizable for balanced
`(2,4)` pairs at `L>=196`: the scan is over transpositions of the named
bases plus a small random sample, not over all balanced primitive pairs.

## 3. What this does not claim

- No non-`SEP*` balanced `(2,4)` witness is exhibited.
- No proof that `D=6 (0,0,6)` cannot realize a balanced `(2,4)` pair.
- No proof that no balanced `(2,4)` non-`SEP*` pair exists at `L>=196`.
- No exhaustive search over all balanced primitive pairs at `L>=196`.
- No closure of BAL-BL-SEP, O1/O2/O3, C-e2, or milestone 2.
- No general lower bound, no other noise rates, no Lean-checked statement.

## 4. Evidence / verifier

Verifier:
[verify_506_bl_balanced_24_d6_direct.py](verify_506_bl_balanced_24_d6_direct.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and `Phi` boundary for `(2,4)` (`L=192/196/200`) and the
  feasible `(k,s,D)` table.
- [B] exhaustive transposition scans of `B_m,g_m,S_m` at `L=196,200`,
  classifying every distance-4 shift by `(k,s,D_g(r))` and checking the
  `D=6-2k+s` formula / feasibility.
- [C] random balanced-primitive-base transposition scans at `L=196,200`
  (deterministic seeds), with the same structural classification.
- [D] targeted D=6 constructive attempt (additional random bases).
- [E] sanity check for any found D=6 example (none found in current run).
- `--mutate`: injects a false sentinel claim and fails.

Run:
`python3 -I docs/research/verify_506_bl_balanced_24_d6_direct.py`
prints `TOTAL=...` and `OK (...)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_24_d6_direct.py --mutate`
prints `MUTATION FAIL ...` / `FAILS=...` and exits 1.

## References

- [bl-balanced-24-family-506.md](bl-balanced-24-family-506.md)
- [bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md)
- [bl-balanced-24-l200-construct-506.md](bl-balanced-24-l200-construct-506.md)
- [bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a direct `D=6 (0,0,6)` construction/search for balanced
`(2,4)` at `L>=196` (first `Phi`-uncertified range).

**Result:** [finite computation / negative in searched range] Exhaustive
transposition scans (all swaps, profile + `(k,s,D)` classification for every
distance-4 shift) were run for `B_m, g_m, S_m` at `L=196,200` and for 20
random balanced primitive bases at `L=196` (8+12, two deterministic seeds)
plus 16 at `L=200` (6+10). Structured bases produced only `D=4` `(2,4)`
realizations: `B_m` gave `(1,0,4),(2,2,4)`; `g_m/S_m` gave `(1,0,4)` only.
Random balanced bases produced no `(2,4)` transposition hits at all. No
`D=6 (0,0,6)` balanced `(2,4)` witness was found. No non-`SEP*` witness was
found.

**Epistemic class:** finite computation / targeted search evidence. Not
Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L>=196`, `4|L`; balanced equal-composition primitive
pairs; e1=2 normalized as a transposition at shift 0.

**Evidence:** [verify_506_bl_balanced_24_d6_direct.py](verify_506_bl_balanced_24_d6_direct.py)
(`python3 -I ...` prints `TOTAL=...` and `OK (...)`); `--mutate` fails.

**Failed approaches / limitations:** Direct random balanced-base transposition
search yielded no `(2,4)` hits (consistent with prior search note). Structured
families yield only D=4 (2,4) hits. No constructive D=6 realization found.
This does not rule out D=6 for non-scanned bases or non-transposition-normalized
representations beyond the normalized transposition model.

**Recommended next packet:** [judgement] attempt an explicit D=6 (0,0,6)
constraint construction: fix a shift r with D_g(r)=6 on a structured balanced
base, then solve for a swap (i,j) disjoint from the 6-mismatch set that makes
exactly 4 mismatches at shift r while preserving primitivity/balance and keeping
e1=2; alternatively prove a structural obstruction for disjoint-mismatch (2,4)
realizations on balanced bases.

**Branch:** `research/506-s51-bl-balanced-24-d6-direct-20261229`
**Commit:** (this commit)

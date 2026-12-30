# `B = L` balanced `(2,4)`: direct `D=4` construction/search at `L >= 196` (exactly `epsilon = 1/20`)

Status: **small exact research note (direct `D=4` feasible-structure
characterization and search at `L=196,200`; count obstruction for the
`(4)` cycle partition at `delta=4,d=4`; explicit `(2,2)`-partition realization;
structured-base and random searches; no non-`SEP*` witness; not Lean-checked;
no nonexistence/closure claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-d4-direct4-20261229`, based on
`origin/optimal-noisy`. It complements
[bl-balanced-24-d4-family-506.md](bl-balanced-24-d4-family-506.md)
(explicit `(2,2,4)` family) and
[bl-balanced-24-d6-direct-506.md](bl-balanced-24-d6-direct-506.md) by giving
the analogous direct `D=4` treatment for the balanced `(2,4)` case. No leaf
label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` balanced equal-composition words (singleton own-length
`L`-spectrum fibre, rotation-primitive), not rotations of each other.
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)`, `e1:=e_(1), e2:=e_(2)`.
`D_g(delta) := mm(g,rot_delta g)`. `f=(sqrt(57)+1)/30`,
`beta(g,S)=sum_rho f^{e_rho}`. Non-`SEP*` means `beta(g,S) > 0.40`.

Imported:
- `(2,4)` D-window: `D_g(delta) in {4,5,6}` and feasible rows
  `(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`
  ([bl-balanced-24-l196-struct-506.md](bl-balanced-24-l196-struct-506.md)).
  [proved]
- balanced floor `D_w(h) >= 4` for primitive balanced `w`, `h!=0 (mod L)`.
  [proved]
- `L=196` is the first `Phi`-uncertified `(2,4)` length.
  [proved arithmetic]
- explicit `(1,0,4)` and `(2,2,4)` families exist, all SEP* in checked range.
  ([bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md),
  [bl-balanced-24-d4-family-506.md](bl-balanced-24-d4-family-506.md)).
  [explicit / finite-checked]

## 1. Direct `D=4` row characterization [proved algebra]

Fix alignments `rho1=0`, `rho2=delta`, `delta != 0`. Let
`C_delta := {p : g[p] != g[(p+delta) mod L]}`, `|C_delta| = D_g(delta) = D`.
For the transposition `S = swap(g,p,q)` (`g[p]!=g[q]`, so `e_0=2`), write
`a_p := [p in C_delta]`, `a_q := [q in C_delta]`,
`I_p := [g[(p+delta) mod L] != g[q]]`,
`I_q := [g[(q+delta) mod L] != g[p]]`.
Then
`e_delta = D - a_p - a_q + I_p + I_q`,
`k = I_p + I_q` (common mismatch count),
`s = a_p I_p + a_q I_q` (common positions whose rotated-`g` letters differ).

The `D=4` feasible rows impose:

- **`(1,0,4)`:** `I_p + I_q = 1` (exactly one common mismatch), the common
  position has `a=0` (not in `C_delta`), and the non-common position has
  `a=1` (in `C_delta`). Equivalently `a_p + a_q = 1` with the `a=1` on the
  non-common side.
- **`(2,2,4)`:** `I_p = I_q = 1` (both common mismatches) and
  `a_p = a_q = 1` (both swap positions in `C_delta`).

In both cases `e_delta = 4` and `D_g(delta) = 4`. The verifier checks the
`e_delta` formula against direct computation on 200 random small balanced
words and confirms the `D=4` solution set is exactly `{(1,0),(2,2)}`.

## 2. `L=196`, `delta=4`, `d=4`, `m=49`: cycle-partition obstruction [proved count + construction]

At `L=196, delta=4`, `d=gcd(196,4)=4`, `m_c=49=L/4`. The `D=4`
partitions are `(4)` and `(2,2)`.

- **`(4)` (one 4-change cycle, three constant cycles):** the three constant
  cycles have length `49 = L/4`, so each consumes a full letter quota; they
  must use three distinct letters. The remaining nonconstant cycle (also
  length 49) would then have to supply all 49 of the fourth letter and none
  of the others, making it constant, contradiction. Hence `D_g(4)=4` with
  partition `(4)` is impossible at `L=196,delta=4`. [proved count]
- **`(2,2)` (two 2-change cycles, two constant cycles):** count-feasible.
  Explicit construction: take `g` whose residue classes mod 4 are
  `A^{49}`, `C^{49}`, `G^1 T^{48}`, `G^{48} T^1`. It is balanced and
  primitive, `D_g(4)=4`, with change counts `[0,0,2,2]`.
  [explicit, finite-checked]

Note that the `(4)` partition *is* realizable when `d=1` (e.g. block base
`B_m` has `D(B_m,1)=4` as a single 4-change cycle); the obstruction above
is specific to `d=4`.

## 3. Structured-base direct search at `L=196, 200` [finite computation]

For each base below, the verifier enumerates every balanced-composition
transposition `S=swap(g,i,j)`, computes the full profile via the localized
formula, keeps primitive non-rotation `(2,4)` hits (`min_{r!=0} e_r = 4`),
and classifies the distance-4 shifts by `(k,s)` with `D_g(r)=4`.

| base | `L` | `(2,4)` hits | all D=4? | max beta | D=4 rows seen |
|---|---:|---:|---|---:|---|
| `B_m=A^m C^m G^m T^m` | 196 | 384 | yes | 0.094503452095 | (1,0),(2,2) |
| `g_m=TGTACGCA (TGCA)^{m-2}` | 196 | 2256 | yes | 0.119063541086 | (1,0) |
| `S_m=CGTA (TGCA)^{m-1}` | 196 | 2256 | yes | 0.119063541086 | (1,0) |
| `B_m` | 200 | 392 | yes | 0.094503452095 | (1,0),(2,2) |
| `g_m` | 200 | 2352 | yes | 0.119599360815 | (1,0) |
| `S_m` | 200 | 2352 | yes | 0.119599360815 | (1,0) |

Every `(2,4)` hit of these structured bases is a `D=4` hit (`D_g(delta)=4`
shift with row `(1,0)` or `(2,2)`). The `g_m`/`S_m` near-periodic bases
realize only the `(1,0,4)` row; the block base realizes both. No
`(0,0,6)`/`(1,1,5)` row occurs, consistent with the d6/d5 direct notes.
All max beta values are `<< 0.40`, so all hits are SEP*.

## 4. Random balanced search at `L=196, 200` [numerical]

Deterministic seeded scan (6 random balanced primitive bases at `L=196`,
4 at `L=200`; all transpositions per base, full profile, primitive and
non-rotation filters): **0 `(2,4)` hits** (hence 0 `D=4` candidates) in
both ranges. This matches the prior random-base observations.

## 5. Sanity witnesses at small `L` [finite computation]

Random balanced search found `D=4` `(2,4)` candidates at `L=8, 12, 16`
(beta ~ 0.095, 0.089, 0.088; all SEP*) and none in 500 random bases at
`L=20, 24`. This confirms the characterization is realizable at small
lengths but that such candidates are rare and remain far below the
non-`SEP*` threshold in the sampled range.

## 6. What this does not claim

- No non-`SEP*` balanced `(2,4)` witness is exhibited.
- No proof that `D=4` cannot realize a non-`SEP*` `(2,4)` pair, nor that
  `(1,0,4)`/`(2,2,4)` are the only realizable rows in general (only in the
  searched structured/random ranges).
- No proof that no balanced `(2,4)` non-`SEP*` pair exists at `L>=196`.
- No closure of BAL-BL-SEP, O1/O2/O3, C-e2, or milestone 2.
- No general lower bound, no other noise rates, no Lean-checked statement.
- A found witness would still require O1/`L_cp` and residual-menu
  obligations before any residual-membership claim.

## 7. Evidence / verifier

Verifier:
[verify_506_bl_balanced_24_d4_direct4.py](verify_506_bl_balanced_24_d4_direct4.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and first `Phi`-uncertified `(2,4)` boundary
  (`L=192` certified, `L=196/200` uncertified); 4k lower-bound crossing.
- [B] `(2,4)` feasible `(k,s,D)` table; `D=4` solution set
  `{(1,0),(2,2)}`; `e_delta` formula vs direct on 200 random small words.
- [C] `L=196,delta=4` count obstruction for `(4)`; explicit `(2,2)`
  construction with change counts `[0,0,2,2]`; block base properties.
- [D] structured-base scans at `L=196,200` (hits, D=4 rows, max beta).
- [E] random balanced scans at `L=196` (6 bases) and `L=200` (4 bases).
- [F] small-`L` sanity scan.
- [G] mutation sentinel.

Run:
`python3 -I docs/research/verify_506_bl_balanced_24_d4_direct4.py`
prints `TOTAL=77 / FAILS=0 / OK` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_24_d4_direct4.py --mutate`
prints `FAIL: __MUTATE_SENTINEL__` and exits 1.

## References

- [bl-balanced-24-l196-struct-506.md](bl-balanced-24-l196-struct-506.md)
- [bl-balanced-24-d4-family-506.md](bl-balanced-24-d4-family-506.md)
- [bl-balanced-24-d5-direct-506.md](bl-balanced-24-d5-direct-506.md)
- [bl-balanced-24-d6-direct-506.md](bl-balanced-24-d6-direct-506.md)
- [bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md)
- [bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)
- [bl-balanced-23-d4-direct-506.md](bl-balanced-23-d4-direct-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a direct D=4 construction/search for balanced `(2,4)` at
`L>=196` (first `Phi`-uncertified range), using the feasible-structure
characterization. No closure claim.

**Result:** [proved algebra] The `D=4` feasible rows for `(2,4)` are exactly
`(k,s,D)=(1,0,4)` and `(2,2,4)`, with concrete swap-position conditions:
`(1,0,4)` has one common mismatch (non-common position in `C_delta`,
common position not), `(2,2,4)` has both swap positions common mismatches in
`C_delta`. [proved count] At `L=196,delta=4,d=4,m=49`, the `(4)` cycle
partition is impossible (three constant cycles consume three full letter
quotas, forcing the fourth cycle constant); the `(2,2)` partition is feasible
and explicitly realized. [finite computation] Structured-base scans
(`B_m,g_m,S_m` at `L=196,200`) found 384/2256/2256 and 392/2352/2352
`(2,4)` hits, all `D=4` (rows `(1,0)`/`(2,2)` for `B_m`, `(1,0)` for
`g_m`/`S_m`), max beta 0.1196 < 0.40 (all SEP*). Random scans (6 bases at
`L=196`, 4 at `L=200`) found 0 hits. Small-`L` sanity found `D=4`
`(2,4)` candidates at `L=8,12,16` (beta ~0.09, SEP*). No non-`SEP*`
witness found.

**Epistemic class:** proved algebraic characterization and count obstruction;
explicit finite construction; finite explicit/sampled search. Not
Lean-checked. No nonexistence/closure.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L>=196` (small `L` used only as sanity); balanced
equal-composition primitive pairs; imported `(2,4)` D-window/`Phi` facts.

**Evidence:** [verify_506_bl_balanced_24_d4_direct4.py](verify_506_bl_balanced_24_d4_direct4.py)
(`python3 -I ...` prints `TOTAL=77 / FAILS=0 / OK`); `--mutate` fails.

**Failed approaches / limitations:** No non-`SEP*` witness; random `D=4`
hits absent in sampled range (6/4 bases). Not attempted: exhaustive
all-bases enumeration, larger random budgets, proof of nonexistence, or
Lean formalization.

**Recommended next packet:** [judgement] target the remaining feasible
structures/rows not yet directly constructed as non-`SEP*` (in particular
`(1,1,5)` and `(0,0,6)` realizations under full-profile constraints), or
prove an algebraic/profile obstruction showing that `D=4` `(1,0,4)`/
`(2,2,4)` (and other rows) cannot push beta above 0.40 for balanced
`(2,4)` pairs at `L>=196`.

**Branch:** `research/506-s51-bl-balanced-24-d4-direct4-20261229`
**Commit:** (this commit)

# `B = L` balanced `(2,3)` L=60 targeted D=4/D=5 deviation-set search (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit search at `L=60`,
first Phi-uncertified length for `(2,3)`; no `(2,3)` candidate / no
non-`SEP*` witness in range; not Lean-checked; no nonexistence/closure
claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-23-l60-search-20261229`, based on
`origin/optimal-noisy`. It follows the 23struct/23construct recommendation
to do a targeted explicit search at `L=60` for a balanced `(2,3)`
non-`SEP*` candidate by directly realizing feasible `D=4/D=5` deviation-set
constraints (not just 2-swaps of `g_m`). No leaf label is changed. Scope
lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L = 60`, `m = L/4 = 15`. `S,g in P_L` are primitive circular length-`L`
words with singleton own-length `L`-spectrum fibre, not rotations of each
other, balanced equal composition `n_a(S)=n_a(g)=15`.
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)`, `e1:=e_(1), e2:=e_(2)`.
`D_g(delta) := mm(g,rot_delta g)`. `f=(sqrt(57)+1)/30`,
`beta(g,S)=sum_rho f^{e_rho}`. Non-`SEP*` means `beta(g,S) > 0.40`.

Imported (23struct, [proved]):
- for `(2,3)`, feasible closest-pair structures are
  `(k,s,D) in {(0,0,5),(1,1,4)}` where `D=D_g(delta)`, `k=|M1∩M2|`, `s` is
  the number of common mismatch positions with different rotated-`g` letters;
- `D_w(h)=4` balanced decomposition is `(4)` or `(2,2)` by cycle changes;
- `L=60` is the first Phi-uncertified length for `(2,3)`.

Imported (23construct, [numerical/negative]): limited single-swap/periodic
and sampled 2-swap searches found no `(2,3)` witness.

## 1. D=5 is impossible for balanced delta=4 at L=60 (checked structural fact)

For `delta=4`, `d=gcd(60,4)=4`, `m'=15` cycles of length 15. The cycle
change count is even/odd-free only in the sum? No: cycle change counts may be
odd (a 3-change cycle exists over a 3-letter alphabet). The total
`D_g(delta)` is the sum of cycle change counts.

Balanced `D=5` partitions into parts `>=2` are `(5)` and `(3,2)`.

- `(5)`: three constant cycles and one 5-change cycle. Three constant cycles
  of length 15 fix 15 of three letters; the fourth cycle must supply 15 of
  the remaining letter, hence is constant (0 changes), contradiction.
  [proved by the balance count; exhaustively enumerated as 96 balanced
  3-constant assignments, all with `D_g(4)=0`.]
- `(3,2)`: two constant cycles and one 2-change + one 3-change cycle. Two
  constant cycles fix 15 of two letters `la,lb`; the remaining 30 positions
  must supply 15,15 of the other two letters. A 2-change cycle uses two run
  values and can lie in the remaining 2-letter set. A 3-change cycle requires
  3 distinct run values (cyclic boundary condition `v1!=v2!=v3!=v1`), but
  balance forbids using `la` or `lb`, leaving only a 2-letter set:
  contradiction. [proved by the general run-value/balance argument;
  canonical-run-start parameter enumeration found 0 realizations, consistent
  with the proof.]

Therefore for balanced `g` at `L=60, delta=4`, `D_g(4) in {4,5}` reduces to
`D_g(4)=4` only. [proved/check]

This is a delta-specific structural point, not a general `D=5` exclusion:
other deltas (different `d`) may admit balanced `D=5`.

## 2. Targeted explicit D=4/D=5 constraint-realizing search

The search directly realizes the 23struct constraints as follows.

**Candidate construction (D constraint first).** For a candidate `g` and
delta with `D_g(delta)=D in {4,5}`:
- enumerate balanced 2-swaps `S` of `g` (the only balanced `e_0=2`
  partners: `M1={i,j}`, `g[i]!=g[j]`, `S=swap(g,i,j)`);
- compute `e_delta = mm(rot_delta(g),S)` by the exact delta-adjustment
  formula (O(1) per swap after knowing `D`);
- keep candidates with `e_delta==3` and full sorted profile starting
  `(2,3)`;
- record `beta`, the realized `(k,s,D_struct)` structure, and whether
  `beta > 0.40`.

**Ranges searched at `L=60`:**

1. **Explicit D=4, delta=4, (2,2)-cycle construction (canonical run starts).**
   All balanced primitive `g` with `D_g(4)=4` realized by the `(2,2)` cycle
   pattern (two constant cycles, two 2-change cycles) with canonical
   run-start offset 0 in each nonconstant cycle. Construction count:
   `4032` `g`'s (after balance/primitivity/dedup). For each, all deltas with
   `D_g(delta) in {4,5}` were checked against all balanced 2-swaps.
2. **Random/structured D-filter search.** `1200` random balanced primitive
   `g`'s + `12` structured bases (`TGCA/ACGT/AGCT/CGTA` periods, the
   `(2,2)`-family `g_m`, and small balanced perturbations). For every
   `(g,delta)` with `D_g(delta) in {4,5}` (132 hits total), all balanced
   2-swaps were checked.
3. **Other-delta D=4 constructions (attempted).** Attempted/sampled
   `D_g(delta)=4` balanced primitive `g` construction for
   `delta in {1,2,3,5,6,10,15}` (the script's built-in constructor yielded
   `403` `g`'s total: `delta=2` gave 3, `delta=6` gave 400, and
   `delta=1,3,5,10,15` yielded 0 under this constructor), then the same
   all-`D in {4,5}`-delta / all-2-swap `(2,3)` check.

## 3. Result

- D=4 delta=4 canonical construction: `4032` g's, `(2,3)` candidates = `0`,
  non-`SEP*` = `0`.
- Random/structured D-filter: `1212` g's checked, `132` `(g,delta)` with
  `D in {4,5}`, `(2,3)` candidates = `0`, non-`SEP*` = `0`.
- Other-delta D=4 constructions: `403` g's, `(2,3)` candidates = `0`,
  non-`SEP*` = `0`.

**No `(2,3)` balanced candidate (hence no non-`SEP*` `(2,3)` witness) was
found in this range.** The best beta over empty candidate sets is undefined;
no candidate exists to compare.

The search did find abundant `(2,2)` candidates in the same mechanism
(manual sanity check during development; not asserted by the committed
verifier), confirming the search is not vacuously broken.

## 4. What this does not claim

- No nonexistence claim for balanced `(2,3)` non-`SEP*` pairs at `L=60`.
- No claim that the searched range covers all D=4/D=5 realizations at
  `L=60` (canonical run-start D=4 delta=4 construction is not exhaustive
  over cycle-run rotations; random/other-delta searches are sampled).
- No claim for `L>60`, no claim for `(3,3)`, no C-e2 / BAL-BL-SEP / O1 /
  residual-menu / milestone-2 closure claim.
- No general lower bound, no other noise rates, no Lean-checked statement.
- A found witness would still require the O1/`L_cp` and residual-menu
  obligations before any residual-membership claim.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_23_l60_search.py](verify_506_bl_balanced_23_l60_search.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants, Phi(56/60,2,3) threshold, and (2,3) feasible `(k,s,D)` table.
- [B] D=5 impossibility for balanced delta=4,d=4 at L=60: 96 forced-constant
  `(5)` assignments all give `D_g(4)=0`; canonical-run-start `(3,2)` parameter
  enumeration finds 0 balanced realizations (the note gives the general
  run-value/balance proof).
- [C] explicit canonical D=4 delta=4 (2,2)-cycle construction (4032 g's) and
  full all-`D in {4,5}`-delta / all-balanced-2-swap (2,3) search.
- [D] random/structured balanced-g D-filter search (1212 g's).
- [E] other-delta D=4 construction search (delta 1,2,3,5,6,10,15).
- Mutation: `--mutate` adds a failing sentinel and exits 1.

Run:
`python3 -I docs/research/verify_506_bl_balanced_23_l60_search.py`
prints `OK (715 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23_l60_search.py --mutate`
prints `FAIL (1 failures)` and exits 1.

## References

- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-23construct-506.md](bl-balanced-23construct-506.md)
- [bl-balanced-23next-506.md](bl-balanced-23next-506.md)
- [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Do a targeted explicit search at `L=60` (first Phi-uncertified
for `(2,3)`) for a balanced `(2,3)` non-`SEP*` candidate by directly
realizing feasible `D=4/D=5` deviation-set constraints (not just 2-swaps of
`g_m`). Report witness or no-witness-in-range.

**Result:** No witness in range. The D=4/D=5-realizing search at `L=60`
found 0 balanced `(2,3)` candidates and 0 non-`SEP*` `(2,3)` witnesses in
the covered range (explicit canonical D=4 delta=4 (2,2)-cycle construction:
4032 g's; random/structured D-filter: 1212 g's, 132 D-in-{4,5} delta hits;
other-delta D=4 constructions: 403 g's). A small structural check shows
`D=5` is impossible for balanced `delta=4,d=4` at `L=60` (hence only `D=4`
remains for that delta). [checked structural fact + numerical search]

**Epistemic class:** finite explicit/sampled search + small exhaustive
balance-count check. Not Lean-checked. No nonexistence/closure.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L=60`; balanced equal-composition primitive pairs;
23struct D-window/intersection formulas.

**Evidence:** [verify_506_bl_balanced_23_l60_search.py](verify_506_bl_balanced_23_l60_search.py)
(`OK (715 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** no (2,3) candidate appeared in the
covered D=4/D=5-realizing range. Not attempted: exhaustive all-g D=4/D=5
enumeration with non-canonical cycle-run starts, exhaustive d=1 4/5-change
cycle construction, larger random budget, or any proof of nonexistence.

**Recommended next packet:** [judgement] (a) extend the D=4 delta=4
construction to include all cycle-run start offsets by sampling/streaming
(without storing all g's) and also cover D=5 for deltas with `d!=4`; (b) if
still no witness, attempt a direct algebraic realizability test for the
`(k,s,D)=(1,1,4)` and `(0,0,5)` mismatch structures at `L=60` (solve for S
on M1 and the required delta-hit simultaneously under balance), which would
either produce a witness or give a sharper structural obstruction.

**Branch:** `research/506-s51-bl-balanced-23-l60-search-20261229`
**Commit:** (this commit)

# `B = L` balanced `(2,4)` at `L >= 196`: `D=4/5/6` structure and search-space implications (exactly `epsilon = 1/20`)

Status: **small exact research note (proved (2,4) intersection table +
cycle-partition extension for D=4/5/6 + finite structural checks; no
witness; no nonexistence/closure claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-l196-struct-20261229`, based on
`origin/optimal-noisy`. It extends the 23struct-style reasoning
([bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)) to the
`(e1,e2)=(2,4)` case at the first `Phi`-uncertified range `L>=196`: for
each algebraically feasible `D_g(delta) in {4,5,6}` it records the
cycle-partition / balance+composition constraints and what they do and do
not force. No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` words (singleton own-length `L`-spectrum fibre,
rotation-primitive), not rotations of each other. Balanced
equal-composition: `n_a(S)=n_a(g)=L/4` for every `a in {A,C,G,T}`.

`mm` is Hamming distance, `rot_rho` cyclic rotation,
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)` sorted profile,
`e1:=e_(1)`, `e2:=e_(2)`. `f=(sqrt(57)+1)/30`, `beta(g,S)=sum_rho f^{e_rho}`.
A pair is non-`SEP*` when `beta(g,S)>0.40`.

For a word `w` and nonzero shift `h (mod L)`, `D_w(h):=mm(w,rot_h w)`.
`D_w(h)` counts cyclic letter changes around the `d=gcd(L,h)` residue
cycles of length `m_c=L/d`.

Imported:
- balanced floor: for primitive balanced `w`, `h!=0`, `D_w(h) >= 4`
  ([bl-balanced-d2next-506.md](bl-balanced-d2next-506.md), Lemma 1). [proved]
- triangle: for two alignments `rho1!=rho2` with values `e1,e2`,
  `delta:=rho2-rho1!=0`, `D_g(delta) <= e1+e2`. [proved]
- `(2,4)` intersection table
  `(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`
  ([bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md),
  §1; same formula as 23struct §1). [proved]
- `(2,4)` is first `Phi`-uncertified at `L=196` (`Phi(192,2,4)=0.397877...`,
  `Phi(196,2,4)=0.404474...`); the 4k-only lower bound
  `f^2+(L/4-1)*f^4` is below `0.40` at `L=196` and above at `L=200`
  ([bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md),
  §2; [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)).
  [proved arithmetic]
- `e1=2` for balanced equal-composition words means the closest alignment
  is a single transposition (composition argument;
  [bl-balanced-24-family-506.md](bl-balanced-24-family-506.md), §0). [proved]

## 1. (2,4) intersection structures (restated) [proved]

Let `M_i := {j : g[j+rho_i] != S[j]}`, `|M_i|=e_i`, `k:=|M_1∩M_2|`,
`s := |{j in M_1∩M_2 : g[j+rho_1] != g[j+rho_2]}|` (`0 <= s <= k <= min(e1,e2)`).
Then
`D_g(delta) = |M_1 △ M_2| + s = e1+e2-2k+s` (23struct §1).

For `(e1,e2)=(2,4)`, `e1+e2=6`, so `D_g(delta)=6-2k+s` and the balanced
floor/triangle leave exactly

- `(k,s,D)=(0,0,6)`: disjoint mismatch sets;
- `(k,s,D)=(1,0,4)`: one common mismatch position, same rotated-`g` letter;
- `(k,s,D)=(1,1,5)`: one common mismatch position, different rotated-`g` letters;
- `(k,s,D)=(2,2,4)`: two common mismatch positions, both different
  rotated-`g` letters.

Excluded by the formula/floor: `k=1,s=0` would give `D=4` (allowed) but
is listed; `k=2,s<=1` gives `D<=3 < 4`. No other `(k,s)` is possible
since `k<=e1=2`.

## 2. Cycle-partition extension for `D=4,5,6` [proved]

Fix a word `w` and shift `h!=0 (mod L)`, `d=gcd(L,h)`, `m_c=L/d`. The
residue cycles of `i -> i+h (mod L)` partition `[L]` into `d` cycles of
length `m_c`, and
`D_w(h)=sum_C c(C)`, where `c(C):=|{i in C : w[i] != w[(i+h) mod L]}|`.
For a nonconstant cycle, `c(C) >= 2`; for a constant cycle, `c(C)=0`.
Thus the multiset of positive `c(C)` values is a partition of `D_w(h)`
into integers in `{2,...,m_c}`.

**Lemma (cycle-partition extension of 23struct Lemma 3).** The possible
partitions of positive cycle-change counts are:
- `D=4`: `(4)`, `(2,2)`;
- `D=5`: `(5)`, `(3,2)`;
- `D=6`: `(6)`, `(4,2)`, `(3,3)`, `(2,2,2)`.

*Proof.* These are exactly the partitions of `D` into integers `>=2`. ∎

**Alphabet note (DNA, `|A|=4`).** A cycle-change count `c(C)` may be odd
when the alphabet has size `>=3` (a cycle may pass through three or more
letters before returning). Example: `w=TTAGTTGT`, `L=8`, `h=1` gives
`D_w(1)=5` with partition `(5)`. Consequently `D=5` is **not** forbidden
by cycle parity over the DNA alphabet. Over a binary alphabet, every
cycle-change count is even (a closed binary run alternation returns to
its start only after an even number of transitions), so odd `D` would be
forbidden there; this binary obstruction does not apply here. [proved by
the partition enumeration and witnessed by the example; binary-parity
sanity checked on sampled binary cycles in the verifier]

## 3. Balance+composition consequences [proved structural conditions]

The global balanced-composition condition is `n_a(w)=L/4` for every
`a in {A,C,G,T}`. For a fixed shift `h` with cycle length `m_c`, each
constant cycle contributes `m_c` to exactly one letter count and `0` to
others. Therefore:

- A 2-change cycle is a two-run cycle `X^r Y^(m_c-r)`, `X!=Y`,
  `0<r<m_c`, contributing `r,m_c-r` to `X,Y` (23struct §3).
- A 3-change cycle is a three-run cycle with run letters `X,Y,Z` in
  cyclic order (adjacent runs different); it contributes the three run
  lengths (summing to `m_c`) to those letters. It is realizable over a
  3+-letter alphabet.
- A 4-change cycle is a four-run cycle (letters alternating among 2-4
  values with adjacent runs different), etc.

For any decomposition with positive parts `c(C_1),...,c(C_p)`,
`sum_C c(C)=D`, balance requires
`m_c * q_a + sum_{j=1}^{p} delta_{a,j} = L/4` for every letter `a`,
where `q_a` is the number of constant cycles of letter `a` and
`delta_{a,j}` is the contribution of nonconstant cycle `C_j` to letter
`a` (`0 <= delta_{a,j} <= m_c`, `sum_a delta_{a,j}=m_c`).

This is a necessary modular/integer constraint. It does **not** by itself
exclude any of the partitions `(4),(2,2),(5),(3,2),(6),(4,2),(3,3),(2,2,2)`
for balanced primitive DNA words: 23struct already exhibited that the
`(2,2)` case is satisfiable (it is consistent with the explicit `D=4`
balanced witness family), and the verifier finds balanced words realizing
`D=4` and `D=5` cycle partitions over DNA. (D=6 partitions are
algebraically compatible by the same composition count; the present check
does not claim a separate exhaustive existence witness for every partition
at every `L`.)

## 4. Implications for the remaining `(2,4)` search space at `L>=196`

This is a structural summary, not a closure argument.

**Forced / forbidden by balance+composition (at this level).**
- Forced: `D_g(delta) in {4,5,6}` and `(k,s,D)` in the four-row table of §1
  (from `e1+e2=6`, `k<=2`, floor `D>=4`). [proved]
- Forced: for every realized `D in {4,5,6}`, the positive cycle-change
  counts of `g` under shift `delta` form one of the partitions in §2 and
  satisfy the balance equations of §3. [proved]
- Not forbidden: `D=5` is not ruled out by cycle parity over DNA (odd
  cycle changes are realizable). None of `D=4,5,6` is ruled out by the
  cycle-partition / balance equations alone at this level. [proved /
  evidenced]
- Not claimed forced/forbidden: no D value is shown impossible/necessary
  for a balanced primitive non-`SEP*` `(2,4)` pair at `L>=196`.

**What this means for search.** A non-`SEP*` `(2,4)` witness at `L>=196`
(if any) must realize at least one of the four `(k,s,D)` rows, with the
corresponding cycle-partition/balance constraint on the shift-`delta`
self-distance of `g`. The e1=2 alignment is a transposition
(`M1` is two positions with swapped letters), so the local intersection
patterns are concrete:
- `D=6, (0,0,6)`: the 4-position mismatch set `M2` is disjoint from the
  transposition `M1`.
- `D=5, (1,1,5)`: `M2` shares exactly one transposition position and the
  two rotated-`g` letters differ there.
- `D=4, (1,0,4)`: shares one transposition position, same rotated-`g`
  letter there.
- `D=4, (2,2,4)`: `M2` contains both transposition positions and the
  rotated-`g` letters differ on both.

The full-profile threshold still constrains the search
([bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)):
`L=196` is a near-miss for the pure 4k lower bound (`f^2+48*f^4 = 0.397877
< 0.40`), while `L=200` crosses (`f^2+49*f^4 = 0.404474 > 0.40`).
Therefore a `L=196` non-`SEP*` witness would need more than the 4k-only
distance-4 mass; `L>=200` is the first length where a realized 4k-only
`(2,4)` prefix would already clear the beta threshold (realizability
still open).

**Finite observation (not a proof).** In deterministic sampled `S_m` swap
realizations with profile prefix `(2,4)` (m=10,20,49,50; 200 sampled
swaps per m after shuffle, see verifier), only `(k,s,D)=(0,0,6)` and
`(1,0,4)` appeared (e.g. m=49: 38 of `(0,0,6)`, 1 of `(1,0,4)`;
m=50: 48 of `(0,0,6)`, 2 of `(1,0,4)`). The block-base boundary-swap
family ([bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md))
realizes `(1,0,4)`. No `(1,1,5)` or `(2,2,4)` realization was observed in
this sample. This is negative evidence only.

## 5. What this does not claim

- No non-`SEP*` `(2,4)` witness found.
- No proof that `D=5` or `D=4`-via-`(2,2)` is unrealizable for balanced
  `(2,4)` pairs.
- No proof that no balanced `(2,4)` non-`SEP*` pair exists at `L>=196`.
- No proof of the 4k-shift-only pattern's realizability for `(2,4)`.
- No closure of BAL-BL-SEP, O1/O2/O3, C-e2, or milestone 2.
- No general lower bound, no other noise rates, no Lean-checked statement.

## 6. Evidence / verifier

Verifier:
[verify_506_bl_balanced_24_l196_struct.py](verify_506_bl_balanced_24_l196_struct.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and `Phi` threshold for `(2,4)` (`L=192/196/200`).
- [B] the proved `(2,4)` `(k,s,D)` formula/table on exhaustive small
  balanced primitive pairs (`L=8`) and sampled `L=12,16`.
- [C] cycle-partition extension (`D=4/5/6`), cycle-sum identity, odd-DNA
  witness (`D=5`), and binary-cycle evenness sanity.
- [D] balanced 2-change-cycle run structure and `D=4` `(2,2)`
  balance/composition condition on exhaustive `L=8` and sampled `L=12,16,20`.
- [E] sampled `S_m` swap realizations with prefix `(2,4)` (small
  exhaustive `m=5,10,20`; deterministic 200-swap samples for `m=49,50`)
  and the block-base family `(1,0,4)` check at `m=5,10,20,49,50`.
- [F] 4k lower-bound / `Phi`-extremal profile sanity at `L=196,200`.

Run:
`python3 -I docs/research/verify_506_bl_balanced_24_l196_struct.py`
prints `OK (43585028 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_24_l196_struct.py --mutate`
prints `MUTATION FAIL (1 bad case): D=5 was treated as parity-forbidden over DNA alphabet`
and exits 1.

## References

- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)
- [bl-balanced-24-family-506.md](bl-balanced-24-family-506.md)
- [bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** For `(2,4)` at `L>=196`, which `D=4/5/6` realizations are
forced/forbidden by balance+composition (extend 23struct-style reasoning),
and what does this imply for the remaining search space?

**Result:** [proved] The `(2,4)` intersection formula gives exactly
`(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`. [proved] Cycle-partition
extension (23struct Lemma 3 style): positive cycle-change counts of
`D_w(h)=D` form a partition of `D` into integers `>=2`, so `D=4 ->
(4),(2,2)`, `D=5 -> (5),(3,2)`, `D=6 -> (6),(4,2),(3,3),(2,2,2)`. [proved
/ witnessed] Over DNA (`|A|>=3`) odd cycle-change counts are realizable
(example gives `D=5`), so `D=5` is not parity-forbidden (binary parity is
inapplicable). Balance+composition imposes the per-cycle run-contribution
equations but does not exclude any of these partitions at this level.
[finite evidence] Sampled `S_m` swap `(2,4)` realizations at `m=49,50`
show only `(0,0,6)` and `(1,0,4)`; block-base boundary family gives
`(1,0,4)`; no `(1,1,5)`/`(2,2,4)` observed (negative evidence only).

**Implication for remaining search space:** No `D in {4,5,6}` is
forced/forbidden by balance+composition alone; the remaining `L>=196`
search may target any of the four `(k,s,D)` rows, but must satisfy the
corresponding cycle-partition/balance constraint and (for a non-`SEP*`
candidate) the full-profile mass constraint (`L=196` is a 4k-only
near-miss; `L>=200` is the first 4k-only threshold crossing, realizability
open). O1/`L_cp` residual obligations remain separate.

**Epistemic class:** [proved] formula/table and cycle-partition/balance
conditions; [proved arithmetic] `Phi`/4k thresholds (imported, rechecked);
[numerical] sampled realization structure. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition primitive
pairs; imported balanced-floor/triangle/Phi/family facts as cited.

**Evidence:** [verify_506_bl_balanced_24_l196_struct.py](verify_506_bl_balanced_24_l196_struct.py)
(`OK (43585028 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** No proof of nonexistence for any
`(k,s,D)` row; no realization found for `(1,1,5)` or `(2,2,4)` in sampled
families (negative evidence only); no O1/`L_cp` resolution; no
exhaustive `L>=196` search.

**Recommended next packet:** [judgement] attempt an explicit balanced
`(2,4)` construction realizing `(1,1,5)` or `(2,2,4)` (the unobserved
rows) under the cycle-partition/balance constraints, or prove a
row-specific obstruction; keep `L>=200` 4k-threshold realizability and
O1 residual obligations separate.

**Branch:** `research/506-s51-bl-balanced-24-l196-struct-20261229`
**Commit:** (this commit)

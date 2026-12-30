# `B = L` balanced `(2,3)`: targeted D=5 `(0,0,5)` witness search at `L=116` (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit/sampled D=5 `(0,0,5)`
search at `L=116`; realizable `(0,0,5)` `(2,3)` candidates found in a sampled
`delta=29` `(3,2)` construction but all observed `SEP*` with
`beta ~ 0.106785559889...` (narrow range, far below `0.40`); no non-`SEP*`
witness in range; not Lean-checked; no nonexistence/closure claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-23-d5-l116-20261229`, based on
`origin/optimal-noisy`. It follows the D5-direct / witness-L112
recommendation by doing a targeted D=5 `(k,s,D)=(0,0,5)` witness search for
balanced `(2,3)` at `L=116`. No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L = 116` (`4 | L`), read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` balanced equal-composition words (singleton own-length
`L`-spectrum fibre, rotation-primitive), not rotations of each other.
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)`, `e1:=e_(1), e2:=e_(2)`.
`D_g(delta) := mm(g,rot_delta g)`. `f=(sqrt(57)+1)/30`,
`beta(g,S)=sum_rho f^{e_rho}`. Non-`SEP*` means `beta(g,S) > 0.40`.

Imported (23struct, [proved]):
- for `(2,3)`, feasible closest-pair structures are
  `(k,s,D) in {(0,0,5),(1,1,4)}` where `D=D_g(delta)`, `k=|M1∩M2|`, `s` is
  the number of common mismatch positions with different rotated-`g` letters.

Imported (D5-direct, [proved algebra, used by search]):
- `(0,0,5)` characterization: a 2-swap `S=swap(g,p,q)` on a 5-change set
  `C_delta` with `g[p]!=g[q]` and cross-match
  `g[(p+delta) mod L]==g[q]`, `g[(q+delta) mod L]==g[p]` gives
  `e_0=2, e_delta=3`, disjoint blocks, and conversely.
- For a 2-swap on `{p,q} subset C_delta`, `|C_delta|=5`,
  `e_delta = 3 + [g[(p+delta) mod L] != g[q]] + [g[(q+delta) mod L] != g[p]]`.

## 1. `m=2` / small-d structural obstructions at `L=116` [proved count / argument]

`L=116`.

- `delta=58` (`d=58,m=2`): each 2-cycle contributes change 0 or 2, so
  `D_g(58)` is even and `D=5` is impossible. [proved count; sanity-checked on
  200 random balanced primitive `g`'s]
- `delta=4` (`d=4,m=29`): D=5 is balance-impossible. `(5)` pattern: three
  constant cycles of length 29 fix 29 positions of three letters and force the
  fourth cycle to be the remaining constant letter (0 changes), contradiction
  (the 64 constant-letter assignments give remainders a permutation of
  `(0,0,0,29)` or an impossible negative remainder). `(3,2)` pattern: two
  constant cycles fix 29 each of two letters, leaving a 2-letter remainder for
  the two nonconstant cycles; a cyclic 2-letter word has an even number of
  changes (changes alternate between the two letters), so a 3-change cycle is
  impossible on a 2-letter set for any cycle length. [proved count /
  2-letter parity argument; parity checked exhaustively for `m'=2..12` and by
  random sample for `m'=29` in the verifier; small-`m'` sanity check also
  confirms 3-change cycles use >=3 letters for `m'=3,4,5,6`.]
- `delta=2` (`d=2,m=58`): the `(5)` pattern is balance-impossible because one
  constant cycle of length 58 would contribute 58 of one letter but `L/4=29`.
  The `(3,2)` pattern is not ruled out by this count. [proved count for (5);
  (3,2) not ruled out]

## 2. Targeted D=5 `(0,0,5)` search (L=116)

The search tests D=5 realizations directly: for each balanced primitive `g`
and each delta with `D_g(delta)==5`, every hetero-letter 2-swap on the
5-change set is tested by the cross-match / e-delta formula; hits with full
profile prefix `(2,3)` are recorded with `beta` and structure.

**A. `L=116, delta=29` (`d=29,m=4`), D=5 `(3,2)` sampled cycle construction.**
`m=4 < 5`, so the `(5)` pattern is impossible and only `(3,2)` is possible.
The 3-change and 2-change cycle lists for `m=4` are enumerated exhaustively
(`4^4` total cycles; 96 3-change and 72 2-change). The search samples 60/96
3-change cycles, 60/72 2-change cycles, 40 nonconstant cycle-pair choices, and
up to 10 constant-cycle multiset assignments per combination (deterministic RNG).

| `L` | `delta` | `d,m` | pattern | realizations | `(0,0,5)` | non-`SEP*` |
|---:|---:|---:|:---:|---:|---:|---:|
| 116 | 29 | 29,4 | `(3,2)` (D=5) | 400 | 400 | 0 |

The 400 sampled balanced-primitive realizations gave 400 `(0,0,5)` cross-match
hits (one per realization in this sample), all with profile prefix `(2,3)` and
all `SEP*` with `beta` in a narrow range near `0.10678555988948625...`
(sample min `0.10678555988948625198637149030174711340691477125821053839251539831851852537513683`,
sample max `0.10678555988948625198637149032045951632862927208015530725978020301576977650321591`,
far below `0.40`).
[sampled construction; not exhaustive]

**B. Small-d sampled D=5 cycle constructions.**

| `L` | `delta` | `d,m` | realizations | `(0,0,5)` | non-`SEP*` | note |
|---:|---:|---:|---:|---:|---:|:---|
| 116 | 4 | 4,29 | 0 | 0 | 0 | D=5 balance-impossible (proved above) |
| 116 | 2 | 2,58 | 0 | 0 | 0 | (5) impossible by count; (3,2) sampled, none found |
| 116 | 1 | 1,116 | 0 | 0 | 0 | sampled (5), none found |

The zero rows for `delta=4` are explained by the proved obstruction; the
`delta=2,1` zero rows are sampled-construction outcomes, not impossibility
proofs.

**C. Random any-delta D=5 search (balanced primitive `g`).**

| `L` | random `g`'s | D=5 hits | `(0,0,5)` | non-`SEP*` |
|---:|---:|---:|---:|---:|
| 116 | 1500 | 0 | 0 | 0 |

(Random any-delta search: for each `g`, every delta with `D_g(delta)==5` is
tested by the direct `(0,0,5)` formula; no D=5 hits were observed in this
random sample.)

## 3. Result

No non-`SEP*` balanced `(2,3)` witness was found in this range.
The targeted direct D=5 `(0,0,5)` search at `L=116` found realizable
cross-match `(2,3)` candidates in the sampled `delta=29` (`d=29,m=4`, `(3,2)`)
construction (400 realizations / 400 `(0,0,5)` hits), but all were `SEP*`
(`beta ~ 0.106785559889...`, narrow range, far below `0.40`). The `delta=4`
(`d=4,m=29`) D=5 case is balance-impossible by the constant-cycle-count /
2-letter parity argument (a 2-letter cycle has evenly many changes). The `delta=58` (`m=2`) case is even-D, so
D=5 is impossible. Small-d sampled constructions for `delta=2,1` and the random
any-delta D=5 search (1500 g's) found no D=5 hits and no `(0,0,5)` candidates.

## 4. What this does not claim

- No nonexistence claim for balanced `(2,3)` non-`SEP*` pairs at `L=116`.
- No exhaustive coverage of all D=5 realizations at `L=116` (the `delta=29`
  construction samples 3/2-change cycle choices, nonconstant-pair choices and
  constant assignments; larger-`m` / other-delta constructions are sampled;
  random search is sampled). The 400-hit family at `delta=29` is a sampled
  construction, not a complete classification.
- No claim for `(3,3)`, no C-e2 / BAL-BL-SEP / O1 / residual-menu /
  milestone-2 closure claim.
- No general lower bound, no other noise rates, no Lean-checked statement.
- A found witness would still require O1/`L_cp` and residual-menu obligations
  before any residual-membership claim.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_23_d5_l116.py](verify_506_bl_balanced_23_d5_l116.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and `(2,3)` feasible `(k,s,D)` table / Phi sanity (`L=116`
  uncertified).
- [B] `delta=58` (`m=2`) even-D obstruction (D=5 impossible), with random
  balanced-primitive sanity checks.
- [B2] `delta=4` (`d=4,m=29`) D=5 balance obstruction: 3-constant-cycle
  remainder count and 2-letter parity argument (even cyclic change count on a
  2-letter alphabet), checked exhaustively for `m'=2..12` and by random sample
  for `m'=29`, plus small-`m` 3-change/>=3-letter sanity check.
- [C] sampled D=5 `(3,2)` cycle construction for `L=116, delta=29` (`d=29,m=4`;
  enumerated 3/2-change cycle lists for `m=4`, sampled cycle choices / pair /
  constant assignments).
- [D] sampled D=5 cycle constructions for small-d deltas
  `delta=4 (d=4,m=29)`, `delta=2 (d=2,m=58)`, `delta=1 (d=1,m=116)`.
- [E] random balanced-primitive any-delta D=5 `(0,0,5)` search at `L=116`
  (1500 g's).
- [F] concrete `(0,0,5)` formula sanity on the L=60 example and random
  e-delta/structure checks at `L=60,116`.
- Mutation: `--mutate` prints a failing sentinel and exits 1.

Run:
`python3 -I docs/research/verify_506_bl_balanced_23_d5_l116.py`
prints `OK (15833 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23_d5_l116.py --mutate`
prints `FAIL: mutated sentinel (forced failure)` and exits 1.

## References

- [bl-balanced-23-d5-direct-506.md](bl-balanced-23-d5-direct-506.md)
- [bl-balanced-23-witness-l112-506.md](bl-balanced-23-witness-l112-506.md)
- [bl-balanced-23-l60-search-506.md](bl-balanced-23-l60-search-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Do a targeted D=5 `(0,0,5)` witness search for balanced `(2,3)`
at `L=116`. Report witness or no-witness-in-range; no closure claim.

**Result:** No non-`SEP*` witness in range. A sampled D=5 `(3,2)`
cycle-construction search at `L=116, delta=29` (`d=29,m=4`; 3/2-change cycle
lists enumerated for `m=4`, with sampled cycle choices / nonconstant-pair /
constant assignments) produced 400 balanced-primitive realizations and 400
`(0,0,5)` cross-match `(2,3)` candidates, all `SEP*` (`beta ~ 0.106785559889...`,
narrow range, far below `0.40`). The `delta=4` (`d=4,m=29`) D=5 case is
balance-impossible by the proved 3-constant-cycle count and the 2-letter
cyclic-change parity argument (even change count on 2 letters, so no 3-change
cycle); `delta=58` (`m=2`) is even-D impossible. Sampled small-d constructions
for `delta=2,1` gave 0 realizations. The random any-delta D=5 search (1500
balanced-primitive g's) found 0 D=5 hits and 0 `(0,0,5)` candidates. [proved
count/2-letter parity argument for delta=58/delta=4 obstructions and (0,0,5)
formula; finite explicit/sampled search otherwise]

**Epistemic class:** proved balance-count / boundary-letter / even-D
obstructions for the named `L=116` delta cases; proved algebraic `(0,0,5)`
characterization (imported); finite explicit/sampled search for D=5
realizations and `(0,0,5)` candidates. Not Lean-checked. No
nonexistence/closure.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L=116`; balanced equal-composition primitive pairs;
23struct D-window/intersection formulas; D5-direct (0,0,5) characterization.

**Evidence:** [verify_506_bl_balanced_23_d5_l116.py](verify_506_bl_balanced_23_d5_l116.py)
(`OK (15833 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** realizable `(0,0,5)` `(2,3)` candidates
exist (at least in the sampled `delta=29,m=4` family) but were all SEP* in
this range. Not attempted: exhaustive all-delta D=5 construction for
`L=116`, exhaustive larger-`m` cycle enumeration, larger random budget, or any
proof that no non-`SEP*` `(0,0,5)` candidate exists at `L=116`.

**Recommended next packet:** [judgement] (a) widen the D=5 direct search to
sampled coverage of other `L=116` deltas with different cycle structures
(especially `d=1,2` beyond the current limited construction sample) and test
whether any non-`SEP*` `(0,0,5)` candidate appears; (b) if still no witness,
attempt an algebraic obstruction for the `(0,0,5)` cross-match under the full
profile / balanced-composition constraints (the observed beta values remain
very far from `0.40`).

**Branch:** `research/506-s51-bl-balanced-23-d5-l116-20261229`
**Commit:** (this commit)

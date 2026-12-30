# `B = L` balanced `(2,3)`: targeted D=4/D=5 witness/non-`SEP*` search at `L=104` (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit/sampled search at
`L=104`; realizable `(2,3)` candidates found in sampled direct D=4/D=5
constructions but all observed `SEP*`; no non-`SEP*` witness in range; not
Lean-checked; no nonexistence/closure claim).** Session 51, 2026-12-29,
branch `research/506-s51-bl-balanced-23-witness-l104-20261229`, based on
`origin/optimal-noisy`. It follows the D4-direct / D5-direct / L100-witness
recommendation by doing a targeted direct D=4/D=5 realization search at
`L=104`. No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 60`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` balanced equal-composition words (singleton own-length
`L`-spectrum fibre, rotation-primitive), not rotations of each other.
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)`, `e1:=e_(1), e2:=e_(2)`.
`D_g(delta) := mm(g,rot_delta g)`. `f=(sqrt(57)+1)/30`,
`beta(g,S)=sum_rho f^{e_rho}`. Non-`SEP*` means `beta(g,S) > 0.40`.

Imported (23struct, [proved]):
- for `(2,3)`, feasible closest-pair structures are
  `(k,s,D) in {(0,0,5),(1,1,4)}` where `D=D_g(delta)`, `k=|M1∩M2|`, `s` is
  the number of common mismatch positions with different rotated-`g` letters.

Imported direct characterizations (D4-direct / D5-direct, [proved algebra,
used by search]):
- D=5 `(0,0,5)`: a 2-swap `S=swap(g,p,q)` on a 5-change set `C_delta`
  with `g[p]!=g[q]` and cross-match
  `g[(p+delta) mod L]==g[q]`, `g[(q+delta) mod L]==g[p]`, giving
  `e_0=2, e_delta=3`, disjoint blocks.
- D=4 `(1,1,4)`: a 2-swap on a 4-change set `C_delta` with `e_delta==3`
  (the `(1,1,4)` orientation).
- For a 2-swap on `{p,q} subset C_delta`, `|C_delta|=D in {4,5}`,
  `e_delta = (D-2) + [g[(p+delta) mod L]!=g[q]] + [g[(q+delta) mod L]!=g[p]]`.
  [proved by the same positionwise count as D5-direct Lemma 1 / D4-direct §1]

## 1. `m=2` structural sanity at `L=104, delta=52` [proved count]

At `L=104, delta=52`, `d=gcd(104,52)=52`, `m=2`. Each 2-cycle has values
`(v0,v1)` and contributes change `0` if equal else `2`; therefore
`D_g(52)` is even and `D=5` is impossible. `D=4` is possible (exactly two
2-change cycles). [proved count; sanity-checked on 200 random balanced
primitive `g`'s and by empty D=5 cycle-construction attempts]

## 2. Targeted direct search (L=104)

The search tests both D=4 and D=5 direct realizations: for each balanced
primitive `g` and each delta with `D_g(delta) in {4,5}`, every hetero-letter
2-swap on the change set is tested by the e-delta formula; hits with full
profile prefix `(2,3)` are recorded with `beta` and structure.

**A. L=104 sampled direct D=4/D=5 cycle constructions (selected deltas).**
Deterministic sampled cycle-pattern constructions (balanced primitive `g`
realizations with prescribed `D_g(delta)`), then direct `(2,3)` test.
For `m<=8` the cycle lists are enumerated exhaustively; constant-cycle
assignments / nonconstant-cycle choices are sampled (deterministic RNG), so
realization counts are sampled-construction outcomes, not exhaustive.

| `L` | `delta` | `d,m` | pattern | realizations | `(2,3)` | non-`SEP*` |
|---:|---:|---:|:---:|---:|---:|---:|
| 104 | 26 | 26,4 | `(4)` (D=4) | 0 | 0 | 0 |
| 104 | 26 | 26,4 | `(2,2)` (D=4) | 240 | 0 | 0 |
| 104 | 26 | 26,4 | `(5)` (D=5) | 0 | 0 | 0 |
| 104 | 26 | 26,4 | `(3,2)` (D=5) | 0 | 0 | 0 |
| 104 | 13 | 13,8 | `(4)` (D=4) | 75 | 300 | 0 |
| 104 | 13 | 13,8 | `(2,2)` (D=4) | 0 | 0 | 0 |
| 104 | 13 | 13,8 | `(5)` (D=5) | 106 | 106 | 0 |
| 104 | 13 | 13,8 | `(3,2)` (D=5) | 41 | 41 | 0 |
| 104 | 8 | 8,13 | `(4)` (D=4) | 0 | 0 | 0 |
| 104 | 8 | 8,13 | `(2,2)` (D=4) | 604 | 0 | 0 |
| 104 | 8 | 8,13 | `(5)` (D=5) | 0 | 0 | 0 |
| 104 | 8 | 8,13 | `(3,2)` (D=5) | 0 | 0 | 0 |

The `(2,3)` candidates found here were all `SEP*`:
- `delta=13, (4)` (D=4): sampled realizations gave structure `(1,1,4)`,
  profile prefix example `[2,3,6,7,7,7,8,8,...]`, `beta ~ 0.105451`.
- `delta=13, (5)` (D=5): sampled realizations gave structure `(0,0,5)`,
  profile prefix example `[2,3,6,7,7,7,8,8,...]`, `beta ~ 0.105451`.
- `delta=13, (3,2)` (D=5): sampled realizations gave structure `(0,0,5)`,
  profile prefix example `[2,3,7,8,10,11,11,12,...]`, `beta ~ 0.104572`.

All observed beta values are far below `0.40`. The zero-realization rows are
sampled-construction outcomes for those cycle-pattern/delta combinations (not
balance-impossibility proofs).

**B. Random any-delta D=4/D=5 search (balanced primitive `g`).**

| `L` | random `g`'s | D=4 hits | D=5 hits | `(2,3)` | non-`SEP*` |
|---:|---:|---:|---:|---:|---:|
| 104 | 2000 | 0 | 0 | 0 | 0 |

(Random any-delta search: for each `g`, every delta with `D_g(delta) in {4,5}`
is tested by the direct D=4/D=5 formula; no D=4/D=5 hits were observed in this
random sample.)

## 3. Result

No non-`SEP*` balanced `(2,3)` witness was found in this range.
Realizable `(2,3)` candidates do occur in sampled direct D=4/D=5
constructions at `L=104, delta=13` (D=4 `(1,1,4)` and D=5 `(0,0,5)` /
`(0,0,5)` structures for the `(4)`, `(5)`, `(3,2)` patterns respectively),
but all observed candidates were `SEP*` (`beta ~ 0.105451, 0.105451,
0.104572`, far below `0.40`). The random any-delta D=4/D=5 search at
`L=104` (2000 g's) found no D=4/D=5 hits and no `(2,3)` candidates.
The `m=2` (`delta=52`) case is structurally even-D, so D=5 is impossible
there.

## 4. What this does not claim

- No nonexistence claim for balanced `(2,3)` non-`SEP*` pairs at `L=104`.
- No exhaustive coverage of all D=4/D=5 realizations at `L=104` (cycle
  constructions are sampled; random search is sampled; not all deltas /
  cycle partitions were exhaustively enumerated). Zero-realization rows are
  sampled outcomes, not impossibility proofs.
- No claim for `(3,3)`, no C-e2 / BAL-BL-SEP / O1 / residual-menu /
  milestone-2 closure claim.
- No general lower bound, no other noise rates, no Lean-checked statement.
- A found witness would still require O1/`L_cp` and residual-menu obligations
  before any residual-membership claim.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_23_witness_l104.py](verify_506_bl_balanced_23_witness_l104.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and `(2,3)` feasible `(k,s,D)` table / Phi sanity / `L=104`
  decomposition sanity.
- [B] e-delta / structure formula sanity on random and constructed D=4/D=5
  cases.
- [C] sampled direct D=4/D=5 cycle constructions at `L=104` for
  `delta=26 (m=4), delta=13 (m=8), delta=8 (m=13)`.
- [D] random balanced-primitive any-delta D=4/D=5 search at `L=104`
  (2000 g's).
- [E] `m=2` (`delta=52`) even-D structural sanity: D=5 impossible, D=4
  construction sanity.
- [F] concrete D=5 `(0,0,5)` sanity example.
- Mutation: `--mutate` prints a failing sentinel and exits 1.

Run:
`python3 -I docs/research/verify_506_bl_balanced_23_witness_l104.py`
prints `OK (343 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23_witness_l104.py --mutate`
prints `FAIL: mutated sentinel (forced failure)` and exits 1.

## References

- [bl-balanced-23-d4-direct-506.md](bl-balanced-23-d4-direct-506.md)
- [bl-balanced-23-d5-direct-506.md](bl-balanced-23-d5-direct-506.md)
- [bl-balanced-23-witness-l100-506.md](bl-balanced-23-witness-l100-506.md)
- [bl-balanced-23-l60-search-506.md](bl-balanced-23-l60-search-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Do a targeted `(2,3)` witness/non-`SEP*` search at `L=104`
using direct D=4/D=5 realizations. Report witness or no-witness-in-range;
no closure claim.

**Result:** No non-`SEP*` witness in range. Sampled direct D=4/D=5
cycle-construction searches at `L=104` (`delta=26,m=4`; `delta=13,m=8`;
`delta=8,m=13`) produced realizable `(2,3)` candidates at `delta=13`:
D=4 `(1,1,4)` hits for `(4)` (75 realizations / 300 `(2,3)` candidates,
all `SEP*`, `beta ~ 0.105451`), D=5 `(0,0,5)` hits for `(5)` (106 / 106,
all `SEP*`, `beta ~ 0.105451`), and D=5 `(0,0,5)` hits for `(3,2)` (41 / 41,
all `SEP*`, `beta ~ 0.104572`). All other tested construction rows gave 0
`(2,3)` candidates or 0 sampled realizations. The random any-delta D=4/D=5
search found 0 D=4/D=5 hits and 0 `(2,3)` candidates at `L=104` (2000 g's).
The `delta=52` (`m=2`) case is even-D, so D=5 is impossible. [numerical/
sampled search; small proved `m=2` even-D count]

**Epistemic class:** finite explicit/sampled search plus a small proved
`m=2` even-D obstruction. Not Lean-checked. No nonexistence/closure.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L=104`; balanced equal-composition primitive pairs;
23struct D-window/intersection formulas; D4/D5 direct e-delta formulas.

**Evidence:** [verify_506_bl_balanced_23_witness_l104.py](verify_506_bl_balanced_23_witness_l104.py)
(`OK (343 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** realizable `(2,3)` candidates exist
(in sampled D=4/D=5 constructions at `L=104, delta=13`) but were all `SEP*`
in this range. Not attempted: exhaustive all-delta D=4/D=5 construction for
`L=104`, exhaustive larger-`m` cycle enumeration, larger random budget,
other nearby lengths, or any proof that no non-`SEP*` `(2,3)` candidate exists.

**Recommended next packet:** [judgement] (a) widen direct D=4/D=5
construction coverage at `L=104` to other deltas (especially `d=1,2,4` where
cycle partitions differ) and test whether any non-`SEP*` `(2,3)` candidate
appears; (b) if still no witness, attempt an algebraic obstruction for the
`(1,1,4)`/`(0,0,5)` cross-match under full profile / balanced-composition
constraints (the observed beta values remain very far from `0.40`).

**Branch:** `research/506-s51-bl-balanced-23-witness-l104-20261229`
**Commit:** (this commit)

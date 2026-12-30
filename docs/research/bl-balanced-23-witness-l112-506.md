# `B = L` balanced `(2,3)`: targeted D=4/D=5 witness/non-`SEP*` search at `L=112` (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit/sampled search at
`L=112`; realizable D=4 `(2,2)` constructions found in sampled direct D=4
search but no `(2,3)` candidate and no non-`SEP*` witness in range; not
Lean-checked; no nonexistence/closure claim).** Session 51, 2026-12-29,
branch `research/506-s51-bl-balanced-23-witness-l112-20261229`, based on
`origin/optimal-noisy`. It follows the D4-direct / D5-direct /
L100/L104-witness recommendation by doing a targeted direct D=4/D=5
realization search at `L=112`. No leaf label is changed. Scope lock:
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

## 1. `m=2` structural sanity at `L=112, delta=56` [proved count]

At `L=112, delta=56`, `d=gcd(112,56)=56`, `m=2`. Each 2-cycle has values
`(v0,v1)` and contributes change `0` if equal else `2`; therefore
`D_g(56)` is even and `D=5` is impossible. `D=4` is possible (exactly two
2-change cycles). [proved count; sanity-checked on 200 random balanced
primitive `g`'s and by empty D=5 cycle-construction attempts; sampled D=4
`(2,2)` constructions were also searched for `(2,3)` candidates]

## 2. Targeted direct search (L=112)

The search tests both D=4 and D=5 direct realizations: for each balanced
primitive `g` and each delta with `D_g(delta) in {4,5}`, every hetero-letter
2-swap on the change set is tested by the e-delta formula; hits with full
profile prefix `(2,3)` are recorded with `beta` and structure.

**A. L=112 sampled direct D=4/D=5 cycle constructions (selected deltas).**
Deterministic sampled cycle-pattern constructions (balanced primitive `g`
realizations with prescribed `D_g(delta)`), then direct `(2,3)` test.
For `m<=8` the cycle lists are enumerated exhaustively; constant-cycle
assignments / nonconstant-cycle choices are sampled (deterministic RNG), so
realization counts are sampled-construction outcomes, not exhaustive.

| `L` | `delta` | `d,m` | pattern | realizations | `(2,3)` | non-`SEP*` |
|---:|---:|---:|:---:|---:|---:|---:|
| 112 | 28 | 28,4 | `(4)` (D=4) | 0 | 0 | 0 |
| 112 | 28 | 28,4 | `(2,2)` (D=4) | 653 | 0 | 0 |
| 112 | 28 | 28,4 | `(5)` (D=5) | 0 | 0 | 0 |
| 112 | 28 | 28,4 | `(3,2)` (D=5) | 0 | 0 | 0 |
| 112 | 16 | 16,7 | `(4)` (D=4) | 0 | 0 | 0 |
| 112 | 16 | 16,7 | `(2,2)` (D=4) | 314 | 0 | 0 |
| 112 | 16 | 16,7 | `(5)` (D=5) | 0 | 0 | 0 |
| 112 | 16 | 16,7 | `(3,2)` (D=5) | 0 | 0 | 0 |
| 112 | 14 | 14,8 | `(4)` (D=4) | 0 | 0 | 0 |
| 112 | 14 | 14,8 | `(2,2)` (D=4) | 39 | 0 | 0 |
| 112 | 14 | 14,8 | `(5)` (D=5) | 0 | 0 | 0 |
| 112 | 14 | 14,8 | `(3,2)` (D=5) | 0 | 0 | 0 |
| 112 | 7 | 7,16 | `(4)` (D=4) | 0 | 0 | 0 |
| 112 | 7 | 7,16 | `(2,2)` (D=4) | 0 | 0 | 0 |
| 112 | 7 | 7,16 | `(5)` (D=5) | 0 | 0 | 0 |
| 112 | 7 | 7,16 | `(3,2)` (D=5) | 0 | 0 | 0 |

The D=4 `(2,2)` pattern produced sampled balanced-primitive realizations at
`delta=28,16,14` (653 / 314 / 39 respectively), but none yielded a `(2,3)`
candidate under the direct e-delta test. All other tested construction rows
gave 0 sampled realizations or 0 `(2,3)` candidates. The zero-realization rows
are sampled-construction outcomes for those cycle-pattern/delta combinations
(not balance-impossibility proofs).

**B. Random any-delta D=4/D=5 search (balanced primitive `g`).**

| `L` | random `g`'s | D=4 hits | D=5 hits | `(2,3)` | non-`SEP*` |
|---:|---:|---:|---:|---:|---:|
| 112 | 2000 | 0 | 0 | 0 | 0 |

(Random any-delta search: for each `g`, every delta with `D_g(delta) in {4,5}`
is tested by the direct D=4/D=5 formula; no D=4/D=5 hits were observed in this
random sample.)

**C. `m=2` (`delta=56`) D=4 construction sanity.**
Sampled D=4 `(2,2)` constructions at `L=112, delta=56` (`m=2`) produced 200
balanced-primitive realizations, with 0 `(2,3)` candidates and 0 non-`SEP*`.
D=5 constructions were empty, consistent with the even-D obstruction.

## 3. Result

No non-`SEP*` balanced `(2,3)` witness was found in this range.
The targeted direct D=4/D=5 search at `L=112` found sampled D=4 `(2,2)`
realizations at `delta=28,16,14,56` but no `(2,3)` candidate in any tested
constructed or random case. The random any-delta D=4/D=5 search at `L=112`
(2000 g's) found no D=4/D=5 hits and no `(2,3)` candidates. The `delta=56`
(`m=2`) case is structurally even-D, so D=5 is impossible.

## 4. What this does not claim

- No nonexistence claim for balanced `(2,3)` non-`SEP*` pairs at `L=112`.
- No exhaustive coverage of all D=4/D=5 realizations at `L=112` (cycle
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
[verify_506_bl_balanced_23_witness_l112.py](verify_506_bl_balanced_23_witness_l112.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and `(2,3)` feasible `(k,s,D)` table / Phi sanity / `L=112`
  decomposition sanity.
- [B] e-delta / structure formula sanity on random and constructed D=4/D=5
  cases.
- [C] sampled direct D=4/D=5 cycle constructions at `L=112` for
  `delta=28 (m=4), delta=16 (m=7), delta=14 (m=8), delta=7 (m=16)`.
- [D] random balanced-primitive any-delta D=4/D=5 search at `L=112`
  (2000 g's).
- [E] `m=2` (`delta=56`) even-D structural sanity: D=5 impossible, D=4
  construction sanity and `(2,3)` search.
- [F] concrete D=5 `(0,0,5)` sanity example.
- Mutation: `--mutate` prints a failing sentinel and exits 1.

Run:
`python3 -I docs/research/verify_506_bl_balanced_23_witness_l112.py`
prints `OK (330 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23_witness_l112.py --mutate`
prints `FAIL: mutated sentinel (forced failure)` and exits 1.

## References

- [bl-balanced-23-d4-direct-506.md](bl-balanced-23-d4-direct-506.md)
- [bl-balanced-23-d5-direct-506.md](bl-balanced-23-d5-direct-506.md)
- [bl-balanced-23-witness-l100-506.md](bl-balanced-23-witness-l100-506.md)
- [bl-balanced-23-witness-l104-506.md](bl-balanced-23-witness-l104-506.md)
- [bl-balanced-23-l60-search-506.md](bl-balanced-23-l60-search-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Do a targeted `(2,3)` witness/non-`SEP*` search at `L=112`
using direct D=4/D=5 realizations. Report witness or no-witness-in-range;
no closure claim.

**Result:** No non-`SEP*` witness in range. Sampled direct D=4/D=5
cycle-construction searches at `L=112` (`delta=28,m=4`; `delta=16,m=7`;
`delta=14,m=8`; `delta=7,m=16`) produced sampled D=4 `(2,2)` realizations at
`delta=28/16/14` (653 / 314 / 39 realizations) but 0 `(2,3)` candidates.
All other construction rows gave 0 sampled realizations or 0 `(2,3)`
candidates. The random any-delta D=4/D=5 search found 0 D=4/D=5 hits and 0
`(2,3)` candidates at `L=112` (2000 g's). The `delta=56` (`m=2`) case is
even-D, so D=5 is impossible; sampled D=4 `(2,2)` constructions there gave
200 realizations and 0 `(2,3)` candidates. [numerical/sampled search; small
proved `m=2` even-D count]

**Epistemic class:** finite explicit/sampled search plus a small proved
`m=2` even-D obstruction. Not Lean-checked. No nonexistence/closure.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L=112`; balanced equal-composition primitive pairs;
23struct D-window/intersection formulas; D4/D5 direct e-delta formulas.

**Evidence:** [verify_506_bl_balanced_23_witness_l112.py](verify_506_bl_balanced_23_witness_l112.py)
(`OK (330 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** no realizable `(2,3)` candidate was
observed at `L=112` in the tested direct D=4/D=5 construction/random ranges
(unlike L100/L104 where sampled constructions produced SEP* `(2,3)`
candidates). Not attempted: exhaustive all-delta D=4/D=5 construction for
`L=112`, exhaustive larger-`m` cycle enumeration, larger random budget,
other nearby lengths, or any proof that no non-`SEP*` `(2,3)` candidate exists.

**Recommended next packet:** [judgement] (a) widen direct D=4/D=5
construction coverage at `L=112` to other deltas (especially `d=1,2,4,8`
where cycle partitions differ) and test whether any `(2,3)` candidate
appears; (b) if still no witness, attempt an algebraic obstruction for the
`(1,1,4)`/`(0,0,5)` cross-match under full profile / balanced-composition
constraints (the observed absence / SEP* behavior remains far from `0.40`).

**Branch:** `research/506-s51-bl-balanced-23-witness-l112-20261229`
**Commit:** (this commit)

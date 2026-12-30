# `B = L` balanced `(2,3)`: targeted D=4/D=5 witness/non-`SEP*` search at `L=132` (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit/sampled search at
`L=132`; sampled direct D=4 constructions found `(2,3)` candidates at
`L=132, delta=33, m=4` (D=4 `(4)` and `(3,2)` patterns) but all were
`SEP*`; no non-`SEP*` witness in range; not Lean-checked; no
nonexistence/closure claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-23-witness-l132-20261229`, based on
`origin/optimal-noisy`. It follows the D4-direct / D5-direct /
L100/L104/L112-witness recommendation by doing a targeted direct D=4/D=5
realization search at `L=132`. No leaf label is changed. Scope lock:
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

## 1. `m=2` structural sanity at `L=132, delta=66` [proved count]

At `L=132, delta=66`, `d=gcd(132,66)=66`, `m=2`. Each 2-cycle has values
`(v0,v1)` and contributes change `0` if equal else `2`; therefore
`D_g(66)` is even and `D=5` is impossible. `D=4` is possible (exactly two
2-change cycles). [proved count; sanity-checked on 200 random balanced
primitive `g`'s and by empty D=5 cycle-construction attempts; sampled D=4
`(2,2)` constructions were also searched for `(2,3)` candidates]

## 2. Targeted direct search (L=132)

The search tests both D=4 and D=5 direct realizations: for each balanced
primitive `g` and each delta with `D_g(delta) in {4,5}`, every hetero-letter
2-swap on the change set is tested by the e-delta formula; hits with full
profile prefix `(2,3)` are recorded with `beta` and structure.

**A. L=132 sampled direct D=4/D=5 cycle constructions (selected deltas).**
Deterministic sampled cycle-pattern constructions (balanced primitive `g`
realizations with prescribed `D_g(delta)`), then direct `(2,3)` test.
For `m<=8` the cycle lists are enumerated exhaustively; constant-cycle
assignments / nonconstant-cycle choices are sampled (deterministic RNG), so
realization counts are sampled-construction outcomes, not exhaustive.

| `L` | `delta` | `d,m` | pattern | realizations | `(2,3)` | non-`SEP*` |
|---:|---:|---:|:---:|---:|---:|---:|
| 132 | 33 | 33,4 | `(4)` (D=4) | 1500 | 6000 | 0 |
| 132 | 33 | 33,4 | `(2,2)` (D=4) | 0 | 0 | 0 |
| 132 | 33 | 33,4 | `(5)` (D=5) | 0 | 0 | 0 |
| 132 | 33 | 33,4 | `(3,2)` (D=5) | 653 | 653 | 0 |
| 132 | 22 | 22,6 | `(4)` (D=4) | 0 | 0 | 0 |
| 132 | 22 | 22,6 | `(2,2)` (D=4) | 69 | 0 | 0 |
| 132 | 22 | 22,6 | `(5)` (D=5) | 0 | 0 | 0 |
| 132 | 22 | 22,6 | `(3,2)` (D=5) | 0 | 0 | 0 |
| 132 | 44 | 44,3 | `(4)` (D=4) | 0 | 0 | 0 |
| 132 | 44 | 44,3 | `(2,2)` (D=4) | 1024 | 0 | 0 |
| 132 | 44 | 44,3 | `(5)` (D=5) | 0 | 0 | 0 |
| 132 | 44 | 44,3 | `(3,2)` (D=5) | 0 | 0 | 0 |
| 132 | 12 | 12,11 | `(4)` (D=4) | 0 | 0 | 0 |
| 132 | 12 | 12,11 | `(2,2)` (D=4) | 214 | 0 | 0 |
| 132 | 12 | 12,11 | `(5)` (D=5) | 0 | 0 | 0 |
| 132 | 12 | 12,11 | `(3,2)` (D=5) | 0 | 0 | 0 |
| 132 | 11 | 11,12 | `(4)` (D=4) | 0 | 0 | 0 |
| 132 | 11 | 11,12 | `(2,2)` (D=4) | 0 | 0 | 0 |
| 132 | 11 | 11,12 | `(5)` (D=5) | 0 | 0 | 0 |
| 132 | 11 | 11,12 | `(3,2)` (D=5) | 0 | 0 | 0 |

The D=4 `(4)` pattern at `delta=33` produced 1500 sampled balanced-primitive
realizations and 6000 `(2,3)` candidates; the D=5 `(3,2)` pattern produced
653 realizations and 653 `(2,3)` candidates. None of these candidates had
`beta > 0.40` (all `SEP*`). All other tested construction rows gave 0
sampled realizations or 0 `(2,3)` candidates. The zero-realization rows are
sampled-construction outcomes for those cycle-pattern/delta combinations
(not balance-impossibility proofs).

**B. Random any-delta D=4/D=5 search (balanced primitive `g`).**

| `L` | random `g`'s | D=4 hits | D=5 hits | `(2,3)` | non-`SEP*` |
|---:|---:|---:|---:|---:|---:|
| 132 | 2000 | 0 | 0 | 0 | 0 |

(Random any-delta search: for each `g`, every delta with `D_g(delta) in {4,5}`
is tested by the direct D=4/D=5 formula; no D=4/D=5 hits were observed in this
random sample.)

**C. `m=2` (`delta=66`) D=4 construction sanity.**
Sampled D=4 `(2,2)` constructions at `L=132, delta=66` (`m=2`) produced 200
balanced-primitive realizations, with 0 `(2,3)` candidates and 0 non-`SEP*`.
D=5 constructions were empty, consistent with the even-D obstruction.

## 3. Result

No non-`SEP*` balanced `(2,3)` witness was found in this range.
The targeted direct D=4/D=5 search at `L=132` found sampled D=4 `(4)` and
D=5 `(3,2)` realizations at `delta=33` (`m=4`) yielding 6000 + 653 `(2,3)`
candidates, but all were `SEP*` (`beta <= 0.40`). Sampled D=4 `(2,2)`
realizations at `delta=22,44,12` produced 0 `(2,3)` candidates. The random
any-delta D=4/D=5 search at `L=132` (2000 g's) found no D=4/D=5 hits and no
`(2,3)` candidates. The `delta=66` (`m=2`) case is structurally even-D, so
D=5 is impossible; sampled D=4 `(2,2)` constructions there gave 200
realizations and 0 `(2,3)` candidates.

## 4. What this does not claim

- No nonexistence claim for balanced `(2,3)` non-`SEP*` pairs at `L=132`.
- No exhaustive coverage of all D=4/D=5 realizations at `L=132` (cycle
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
[verify_506_bl_balanced_23_witness_l132.py](verify_506_bl_balanced_23_witness_l132.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and `(2,3)` feasible `(k,s,D)` table / Phi sanity / `L=132`
  decomposition sanity.
- [B] e-delta / structure formula sanity on random and constructed D=4/D=5
  cases.
- [C] sampled direct D=4/D=5 cycle constructions at `L=132` for
  `delta=33 (m=4), delta=22 (m=6), delta=44 (m=3), delta=12 (m=11),
  delta=11 (m=12)`.
- [D] random balanced-primitive any-delta D=4/D=5 search at `L=132`
  (2000 g's).
- [E] `m=2` (`delta=66`) even-D structural sanity: D=5 impossible, D=4
  construction sanity and `(2,3)` search.
- [F] concrete D=5 `(0,0,5)` sanity example (L=60).
- Mutation: `--mutate` prints a failing sentinel and exits 1.

Run:
`python3 -I docs/research/verify_506_bl_balanced_23_witness_l132.py`
prints `OK (356 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23_witness_l132.py --mutate`
prints `FAIL: mutated sentinel (forced failure)` and exits 1.

## References

- [bl-balanced-23-d4-direct-506.md](bl-balanced-23-d4-direct-506.md)
- [bl-balanced-23-d5-direct-506.md](bl-balanced-23-d5-direct-506.md)
- [bl-balanced-23-witness-l100-506.md](bl-balanced-23-witness-l100-506.md)
- [bl-balanced-23-witness-l104-506.md](bl-balanced-23-witness-l104-506.md)
- [bl-balanced-23-witness-l112-506.md](bl-balanced-23-witness-l112-506.md)
- [bl-balanced-23-l60-search-506.md](bl-balanced-23-l60-search-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Do a targeted `(2,3)` witness/non-`SEP*` search at `L=132`
using direct D=4/D=5 realizations. Report witness or no-witness-in-range;
no closure claim.

**Result:** No non-`SEP*` witness in range. Sampled direct D=4/D=5
cycle-construction searches at `L=132` (`delta=33,m=4`; `delta=22,m=6`;
`delta=44,m=3`; `delta=12,m=11`; `delta=11,m=12`) produced sampled D=4
`(4)` realizations at `delta=33` (1500 realizations, 6000 `(2,3)` candidates,
all `SEP*`) and D=5 `(3,2)` realizations at `delta=33` (653 realizations,
653 `(2,3)` candidates, all `SEP*`), plus sampled D=4 `(2,2)` realizations
at `delta=22/44/12` (69 / 1024 / 214 realizations) with 0 `(2,3)`
candidates. All other construction rows gave 0 sampled realizations or 0
`(2,3)` candidates. The random any-delta D=4/D=5 search found 0 D=4/D=5
hits and 0 `(2,3)` candidates at `L=132` (2000 g's). The `delta=66`
(`m=2`) case is even-D, so D=5 is impossible; sampled D=4 `(2,2)`
constructions there gave 200 realizations and 0 `(2,3)` candidates.
[numerical/sampled search; small proved `m=2` even-D count]

**Epistemic class:** finite explicit/sampled search plus a small proved
`m=2` even-D obstruction. Not Lean-checked. No nonexistence/closure.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L=132`; balanced equal-composition primitive pairs;
23struct D-window/intersection formulas; D4/D5 direct e-delta formulas.

**Evidence:** [verify_506_bl_balanced_23_witness_l132.py](verify_506_bl_balanced_23_witness_l132.py)
(`OK (356 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** no non-`SEP*` `(2,3)` candidate was
observed at `L=132` in the tested direct D=4/D=5 construction/random ranges
(the `delta=33` family produced many `SEP*` `(2,3)` candidates but none
exceeded `0.40`). Not attempted: exhaustive all-delta D=4/D=5 construction
for `L=132`, exhaustive larger-`m` cycle enumeration, larger random budget,
other nearby lengths, or any proof that no non-`SEP*` `(2,3)` candidate
exists.

**Recommended next packet:** [judgement] (a) widen direct D=4/D=5
construction coverage at `L=132` to other deltas (especially `d=1,2,4,6,8`
where cycle partitions differ) and test whether any non-`SEP*` `(2,3)`
candidate appears; (b) if still no witness, attempt an algebraic obstruction
for the `(1,1,4)`/`(0,0,5)` cross-match under full profile /
balanced-composition constraints (the observed `SEP*` behavior at
`delta=33` remains far from `0.40`).

**Branch:** `research/506-s51-bl-balanced-23-witness-l132-20261229`
**Commit:** (this commit)

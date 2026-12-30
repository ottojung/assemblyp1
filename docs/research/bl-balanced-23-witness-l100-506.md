# `B = L` balanced `(2,3)`: targeted D=4/D=5 witness/non-`SEP*` search at `L=100` (and nearby) (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit/sampled search at
`L=100` and nearby `L=96,104`; realizable `(2,3)` candidates found in sampled
direct D=4/D=5 constructions at `L=100` but all observed `SEP*`; no
non-`SEP*` witness in range; not Lean-checked; no nonexistence/closure
claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-23-witness-l100-20261229`, based on
`origin/optimal-noisy`. It follows the D4-direct / D5-direct / L60-search
recommendation by extending the direct D=4/D=5 realization search to `L=100`
(and nearby cheap lengths). No leaf label is changed. Scope lock:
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
  (the `(1,1,4)` orientation), equivalently the direct e-delta formula
  `e_delta = (D-2) + [g[(p+delta) mod L]!=g[q]] + [g[(q+delta) mod L]!=g[p]]`
  yields 3 and the full sorted profile starts `(2,3)`.
- For a 2-swap on `{p,q} subset C_delta`, `|C_delta|=D in {4,5}`,
  `e_delta = (D-2) + [g[(p+delta) mod L]!=g[q]] + [g[(q+delta) mod L]!=g[p]]`.
  [proved by the same positionwise count as D5-direct Lemma 1 / D4-direct §1]

## 1. Targeted direct search (L=100 and nearby)

The search tests both D=4 and D=5 direct realizations: for each balanced
primitive `g` and each delta with `D_g(delta) in {4,5}`, every hetero-letter
2-swap on the change set is tested by the e-delta formula; hits with full
profile prefix `(2,3)` are recorded with `beta` and structure.

**A. L=100 sampled direct D=4/D=5 cycle constructions (selected deltas).**
Deterministic sampled cycle-pattern constructions (balanced primitive `g`
realizations with prescribed `D_g(delta)`), then direct `(2,3)` test:

| `L` | `delta` | `d,m` | pattern | realizations | `(2,3)` | non-`SEP*` |
|---:|---:|---:|:---:|---:|---:|---:|
| 100 | 25 | 25,4 | `(4)` (D=4) | 1500 | 6000 | 0 |
| 100 | 25 | 25,4 | `(2,2)` (D=4) | 0 | 0 | 0 |
| 100 | 25 | 25,4 | `(5)` (D=5) | 0 | 0 | 0 |
| 100 | 25 | 25,4 | `(3,2)` (D=5) | 716 | 716 | 0 |
| 100 | 20 | 20,5 | `(4)` (D=4) | 0 | 0 | 0 |
| 100 | 20 | 20,5 | `(2,2)` (D=4) | 512 | 0 | 0 |
| 100 | 20 | 20,5 | `(5)` (D=5) | 0 | 0 | 0 |
| 100 | 20 | 20,5 | `(3,2)` (D=5) | 0 | 0 | 0 |
| 100 | 10 | 10,10 | `(4)` (D=4) | 0 | 0 | 0 |
| 100 | 10 | 10,10 | `(2,2)` (D=4) | 35 | 0 | 0 |
| 100 | 10 | 10,10 | `(5)` (D=5) | 0 | 0 | 0 |
| 100 | 10 | 10,10 | `(3,2)` (D=5) | 0 | 0 | 0 |

The `(2,3)` candidates found here were all `SEP*`:
- `delta=25, (4)` (D=4): sampled realizations gave structure `(1,1,4)`,
  profile prefix example `[2,3,3,4,66,66,66,66]`, `beta ~ 0.134114` (far
  below `0.40`).
- `delta=25, (3,2)` (D=5): sampled realizations gave structure `(0,0,5)`,
  profile prefix example `[2,3,5,6,60,60,60,60,60,60]`,
  `beta ~ 0.106786`.

The zero-realization rows are sampled-construction outcomes for those
cycle-pattern/delta combinations (not balance-impossibility proofs).

**B. Random any-delta D=4/D=5 search (balanced primitive `g`).**

| `L` | random `g`'s | D=4 hits | D=5 hits | `(2,3)` | non-`SEP*` |
|---:|---:|---:|---:|---:|---:|
| 100 | 2000 | 0 | 0 | 0 | 0 |
| 96  | 1000 | 0 | 0 | 0 | 0 |
| 104 | 1000 | 0 | 0 | 0 | 0 |

(Random any-delta search: for each `g`, every delta with `D_g(delta) in {4,5}`
is tested by the direct D=4/D=5 formula; no D=4/D=5 hits were observed in
these random samples.)

## 2. Result

No non-`SEP*` balanced `(2,3)` witness was found in this range.
Realizable `(2,3)` candidates do occur in sampled direct D=4/D=5
constructions at `L=100, delta=25` (both D=4 `(1,1,4)` and D=5 `(0,0,5)`
structures), but all observed candidates were `SEP*` (`beta ~ 0.134` and
`~0.107`, far below `0.40`). Random any-delta D=4/D=5 searches at
`L=96,100,104` found no D=4/D=5 hits and no `(2,3)` candidates.

## 3. What this does not claim

- No nonexistence claim for balanced `(2,3)` non-`SEP*` pairs at `L=100`
  or nearby lengths.
- No exhaustive coverage of all D=4/D=5 realizations at `L=100` (cycle
  constructions are sampled; random searches are sampled; not all deltas /
  cycle partitions were exhaustively enumerated).
- No claim for `(3,3)`, no C-e2 / BAL-BL-SEP / O1 / residual-menu /
  milestone-2 closure claim.
- No general lower bound, no other noise rates, no Lean-checked statement.
- A found witness would still require O1/`L_cp` and residual-menu obligations
  before any residual-membership claim.

## 4. Evidence / verifier

Verifier:
[verify_506_bl_balanced_23_witness_l100.py](verify_506_bl_balanced_23_witness_l100.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and `(2,3)` feasible `(k,s,D)` table / Phi sanity.
- [B] e-delta / structure formula sanity on random and constructed D=4/D=5
  cases.
- [C] sampled direct D=4/D=5 cycle constructions at `L=100` for
  `delta=25 (m=4), delta=20 (m=5), delta=10 (m=10)`.
- [D] random balanced-primitive any-delta D=4/D=5 search at `L=100`
  (2000 g's).
- [E] random balanced-primitive any-delta D=4/D=5 search at `L=96`
  (1000 g's).
- [F] random balanced-primitive any-delta D=4/D=5 search at `L=104`
  (1000 g's).
- [G] concrete D=5 `(0,0,5)` sanity example.
- Mutation: `--mutate` prints a failing sentinel and exits 1.

Run:
`python3 -I docs/research/verify_506_bl_balanced_23_witness_l100.py`
prints `OK (88 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23_witness_l100.py --mutate`
prints `FAIL: mutated sentinel (forced failure)` and exits 1.

## References

- [bl-balanced-23-d4-direct-506.md](bl-balanced-23-d4-direct-506.md)
- [bl-balanced-23-d5-direct-506.md](bl-balanced-23-d5-direct-506.md)
- [bl-balanced-23-l60-search-506.md](bl-balanced-23-l60-search-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Do a targeted `(2,3)` witness/non-`SEP*` search at `L=100`
(and nearby if cheap) using direct D=4/D=5 realizations. Report witness or
no-witness-in-range; no closure claim.

**Result:** No non-`SEP*` witness in range. Sampled direct D=4/D=5
cycle-construction searches at `L=100` (`delta=25,m=4`; `delta=20,m=5`;
`delta=10,m=10`) produced realizable `(2,3)` candidates: D=4 `(1,1,4)` hits
for `delta=25,(4)` (1500 realizations / 6000 `(2,3)` candidates, all `SEP*`,
`beta ~ 0.134`) and D=5 `(0,0,5)` hits for `delta=25,(3,2)` (716 realizations
/ 716 `(2,3)` candidates, all `SEP*`, `beta ~ 0.107`). All other tested
construction rows gave 0 `(2,3)` candidates or 0 sampled realizations.
Random any-delta D=4/D=5 searches found 0 D=4/D=5 hits and 0 `(2,3)`
candidates at `L=100` (2000 g's), `L=96` (1000), and `L=104` (1000).
[numerical/sampled search]

**Epistemic class:** finite explicit/sampled search. Not Lean-checked. No
nonexistence/closure.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L in {96,100,104}`; balanced equal-composition primitive
pairs; 23struct D-window/intersection formulas; D4/D5 direct e-delta formulas.

**Evidence:** [verify_506_bl_balanced_23_witness_l100.py](verify_506_bl_balanced_23_witness_l100.py)
(`OK (88 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** realizable `(2,3)` candidates exist
(in sampled D=4/D=5 constructions at `L=100, delta=25`) but were all `SEP*`
in this range. Not attempted: exhaustive all-delta D=4/D=5 construction for
`L=100`, exhaustive larger-`m` cycle enumeration, larger random budget,
other nearby lengths beyond `L=96,104`, or any proof that no non-`SEP*`
`(2,3)` candidate exists.

**Recommended next packet:** [judgement] (a) widen direct D=4/D=5
construction coverage at `L=100` to other deltas (especially `d=1,2,4,5`
where cycle partitions differ) and test whether any non-`SEP*` `(2,3)`
candidate appears; (b) if still no witness, attempt an algebraic
obstruction for the `(1,1,4)`/`(0,0,5)` cross-match under full profile /
balanced-composition constraints (the observed beta values remain very far
from `0.40`).

**Branch:** `research/506-s51-bl-balanced-23-witness-l100-20261229`
**Commit:** (this commit)

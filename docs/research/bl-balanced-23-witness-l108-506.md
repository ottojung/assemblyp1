# `B = L` balanced `(2,3)`: targeted D=4/D=5 witness/non-`SEP*` search at `L=108` (exactly `epsilon = 1/20`)

Status: **small exact research note (targeted explicit/sampled search at
`L=108`; realizable `(2,3)` candidates found in sampled direct D=4/D=5
constructions at `L=108, delta=9` but all observed `SEP*`; no non-`SEP*`
witness in range; not Lean-checked; no nonexistence/closure claim).**
Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-23-witness-l108-20261229`, based on
`origin/optimal-noisy`. It follows the D4-direct / D5-direct / L100-witness
recommendation by extending the direct D=4/D=5 realization search to
`L=108`. No leaf label is changed. Scope lock:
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

## 1. Targeted direct search (L=108)

The search tests both D=4 and D=5 direct realizations: for each balanced
primitive `g` and each delta with `D_g(delta) in {4,5}`, every hetero-letter
2-swap on the change set is tested by the e-delta formula; hits with full
profile prefix `(2,3)` are recorded with `beta` and structure.

`L=108 = 4*27`, so `d=gcd(108,delta)` gives cycle lengths `m=L/d` among
`{3,4,6,9,12,...}`.

**A. L=108 sampled direct D=4/D=5 cycle constructions (selected deltas).**
Deterministic sampled cycle-pattern constructions (balanced primitive `g`
realizations with prescribed `D_g(delta)`), then direct `(2,3)` test:

| `L` | `delta` | `d,m` | pattern | realizations | `(2,3)` | non-`SEP*` |
|---:|---:|---:|:---:|---:|---:|---:|
| 108 | 36 | 36,3 | `(4)` (D=4) | 0 | 0 | 0 |
| 108 | 36 | 36,3 | `(2,2)` (D=4) | 815 | 0 | 0 |
| 108 | 36 | 36,3 | `(5)` (D=5) | 0 | 0 | 0 |
| 108 | 36 | 36,3 | `(3,2)` (D=5) | 0 | 0 | 0 |
| 108 | 27 | 27,4 | `(4)` (D=4) | 0 | 0 | 0 |
| 108 | 27 | 27,4 | `(2,2)` (D=4) | 0 | 0 | 0 |
| 108 | 27 | 27,4 | `(5)` (D=5) | 0 | 0 | 0 |
| 108 | 27 | 27,4 | `(3,2)` (D=5) | 0 | 0 | 0 |
| 108 | 18 | 18,6 | `(4)` (D=4) | 0 | 0 | 0 |
| 108 | 18 | 18,6 | `(2,2)` (D=4) | 60 | 0 | 0 |
| 108 | 18 | 18,6 | `(5)` (D=5) | 0 | 0 | 0 |
| 108 | 18 | 18,6 | `(3,2)` (D=5) | 0 | 0 | 0 |
| 108 | 12 | 12,9 | `(4)` (D=4) | 0 | 0 | 0 |
| 108 | 12 | 12,9 | `(2,2)` (D=4) | 207 | 0 | 0 |
| 108 | 12 | 12,9 | `(5)` (D=5) | 0 | 0 | 0 |
| 108 | 12 | 12,9 | `(3,2)` (D=5) | 0 | 0 | 0 |
| 108 | 9  | 9,12 | `(4)` (D=4) | 47 | 188 | 0 |
| 108 | 9  | 9,12 | `(2,2)` (D=4) | 0 | 0 | 0 |
| 108 | 9  | 9,12 | `(5)` (D=5) | 10 | 10 | 0 |
| 108 | 9  | 9,12 | `(3,2)` (D=5) | 16 | 16 | 0 |

The `(2,3)` candidates found here were all `SEP*`:
- `delta=9, (4)` (D=4): sampled realizations gave structure `(1,1,4)`,
  profile prefix example `[2,3,6,7,10,11,11,11,...]`, `beta ~ 0.105067`
  (far below `0.40`).
- `delta=9, (5)` (D=5): sampled realizations gave structure `(0,0,5)`,
  profile prefix example `[2,3,6,7,10,11,11,11,...]`,
  `beta ~ 0.104578-0.105067`.
- `delta=9, (3,2)` (D=5): sampled realizations gave structure `(0,0,5)`,
  profile prefix example `[2,3,7,8,12,13,15,16,...]`,
  `beta ~ 0.104566`.

The zero-realization rows are sampled-construction outcomes for those
cycle-pattern/delta combinations (not balance-impossibility proofs). In
particular `delta=27 (m=4)` has a balance/count obstruction for the
one-nonconstant `(4)` pattern (`27 mod 4 = 3`, so each 4-cycle letter count
would need to be 3 mod 4, but the four counts sum to `m=4`, impossible),
consistent with the observed 0 realizations; the other zero rows in this
table are not claimed as impossibility proofs.

**B. Random any-delta D=4/D=5 search (balanced primitive `g`).**

| `L` | random `g`'s | D=4 hits | D=5 hits | `(2,3)` | non-`SEP*` |
|---:|---:|---:|---:|---:|---:|
| 108 | 2000 | 0 | 0 | 0 | 0 |

(Random any-delta search: for each `g`, every delta with `D_g(delta) in {4,5}`
is tested by the direct D=4/D=5 formula; no D=4/D=5 hits were observed in
this random sample.)

## 2. Result

No non-`SEP*` balanced `(2,3)` witness was found in this range.
Realizable `(2,3)` candidates do occur in sampled direct D=4/D=5
constructions at `L=108, delta=9` (D=4 `(1,1,4)` and D=5 `(0,0,5)` /
`(0,0,5)` structures for the `(4)`, `(5)`, `(3,2)` cycle patterns), but
all observed candidates were `SEP*` (`beta ~ 0.104566-0.105067`, far
below `0.40`). Sampled constructions at `delta=36,27,18,12` produced no
`(2,3)` candidates in this run (mostly 0 realizations or realizations
with no cross-match/profile hit). The random any-delta D=4/D=5 search at
`L=108` found no D=4/D=5 hits and no `(2,3)` candidates.

## 3. What this does not claim

- No nonexistence claim for balanced `(2,3)` non-`SEP*` pairs at `L=108`.
- No exhaustive coverage of all D=4/D=5 realizations at `L=108` (cycle
  constructions are sampled; random search is sampled; not all deltas /
  cycle partitions were exhaustively enumerated).
- No claim for `(3,3)`, no C-e2 / BAL-BL-SEP / O1 / residual-menu /
  milestone-2 closure claim.
- No general lower bound, no other noise rates, no Lean-checked statement.
- A found witness would still require O1/`L_cp` and residual-menu obligations
  before any residual-membership claim.

## 4. Evidence / verifier

Verifier:
[verify_506_bl_balanced_23_witness_l108.py](verify_506_bl_balanced_23_witness_l108.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and `(2,3)` feasible `(k,s,D)` table / Phi sanity.
- [B] e-delta / structure formula sanity on random and constructed D=4/D=5
  cases.
- [C] sampled direct D=4/D=5 cycle constructions at `L=108` for
  `delta=36 (m=3), delta=27 (m=4), delta=18 (m=6), delta=12 (m=9),
  delta=9 (m=12)`.
- [D] random balanced-primitive any-delta D=4/D=5 search at `L=108`
  (2000 g's).
- [E] concrete D=5 `(0,0,5)` sanity example.
- Mutation: `--mutate` prints a failing sentinel and exits 1.

Run:
`python3 -I docs/research/verify_506_bl_balanced_23_witness_l108.py`
prints `OK (115 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23_witness_l108.py --mutate`
prints `FAIL: mutated sentinel (forced failure)` and exits 1.

## References

- [bl-balanced-23-d4-direct-506.md](bl-balanced-23-d4-direct-506.md)
- [bl-balanced-23-d5-direct-506.md](bl-balanced-23-d5-direct-506.md)
- [bl-balanced-23-l60-search-506.md](bl-balanced-23-l60-search-506.md)
- [bl-balanced-23-witness-l72-506.md](bl-balanced-23-witness-l72-506.md)
- [bl-balanced-23-witness-l100-506.md](bl-balanced-23-witness-l100-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Do a targeted `(2,3)` witness/non-`SEP*` search at `L=108`
using direct D=4/D=5 realizations. Report witness or no-witness-in-range;
no closure claim.

**Result:** No non-`SEP*` witness in range. Sampled direct D=4/D=5
cycle-construction searches at `L=108` (`delta=36,m=3`; `delta=27,m=4`;
`delta=18,m=6`; `delta=12,m=9`; `delta=9,m=12`) produced realizable
`(2,3)` candidates at `delta=9`: D=4 `(1,1,4)` hits for `(4)` (47
realizations / 188 `(2,3)` candidates, all `SEP*`, `beta ~ 0.105067`) and
D=5 `(0,0,5)` hits for `(5)` (10/10, `beta ~ 0.104578-0.105067`) and
`(3,2)` (16/16, `beta ~ 0.104566`). All other tested construction rows
gave 0 `(2,3)` candidates or 0 sampled realizations. The random any-delta
D=4/D=5 search found 0 D=4/D=5 hits and 0 `(2,3)` candidates at `L=108`
(2000 g's). [numerical/sampled search]

**Epistemic class:** finite explicit/sampled search. Not Lean-checked. No
nonexistence/closure.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L=108`; balanced equal-composition primitive pairs;
23struct D-window/intersection formulas; D4/D5 direct e-delta formulas.

**Evidence:** [verify_506_bl_balanced_23_witness_l108.py](verify_506_bl_balanced_23_witness_l108.py)
(`OK (115 checks)`); `--mutate` fails (1 bad case).

**Failed approaches / not attempted:** realizable `(2,3)` candidates exist
(in sampled D=4/D=5 constructions at `L=108, delta=9`) but were all `SEP*`
in this range. Not attempted: exhaustive all-delta D=4/D=5 construction for
`L=108`, exhaustive larger-`m` cycle enumeration, larger random budget,
or any proof that no non-`SEP*` `(2,3)` candidate exists.

**Recommended next packet:** [judgement] (a) widen direct D=4/D=5
construction coverage at `L=108` to other deltas (especially `d=1,2,3,4,6`
where cycle partitions differ) and test whether any non-`SEP*` `(2,3)`
candidate appears; (b) if still no witness, attempt an algebraic
obstruction for the `(1,1,4)`/`(0,0,5)` cross-match under full profile /
balanced-composition constraints (the observed beta values remain very far
from `0.40`).

**Branch:** `research/506-s51-bl-balanced-23-witness-l108-20261229`
**Commit:** (this commit)

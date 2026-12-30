# `B = L` balanced `(3,3)`: direct `D=5` `(1,1,5)` construction/search at `L >= 72` (exactly `epsilon = 1/20`)

Status: **small exact research note (direct `(1,1,5)` characterization +
targeted D=5-only search at `L in {72,76,80,84,88,92,96}`; no non-`SEP*`
witness found in the searched range; no nonexistence/closure claim).**
Session 51, 2026-12-30, branch
`research/506-s51-bl-balanced-33-d5-direct-20261229`, based on
`origin/optimal-noisy`. It builds on the `(3,3)` structure note and the
targeted `L=72/L=80/L=84` searches and the D=6 direct note
([bl-balanced-23struct-506.md](bl-balanced-23struct-506.md),
[bl-balanced-33-l72-search-506.md](bl-balanced-33-l72-search-506.md),
[bl-balanced-33-l80-search-506.md](bl-balanced-33-l80-search-506.md),
[bl-balanced-33-l84-search-506.md](bl-balanced-33-l84-search-506.md),
[bl-balanced-33-d6-direct-506.md](bl-balanced-33-d6-direct-506.md)).
The 23struct note identified `(1,1,5)` as the D=5 `(3,3)` structure
(one common mismatch position, different rotated-`g` letters there); this
packet gives its direct realization form and a D=5-only search (including
`L=76,88,92,96`, which were not in the 72/80/84 series). No leaf label is
changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` words (singleton own-length `L`-spectrum fibre,
rotation-primitive), not rotations of each other. Balanced
equal-composition: `n_a(S)=n_a(g)=L/4`.

`mm` is Hamming distance, `rot_rho` cyclic rotation,
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)` sorted profile.
`f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`.
`beta(g,S)=sum_rho f^{e_rho}`. A pair is non-`SEP*` when `beta(g,S)>0.40`.

Imported (23struct, [proved]):
- for `(3,3)`, `D_g(delta)=e1+e2-2k+s` and the only feasible
  intersection structures are
  `(k,s,D) in {(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`.

Imported (full-profile-polar / 23next, [proved arithmetic / finite-checked table]):
- Phi upper bound certifies `(3,3)` through `L=68` (`Phi(68,3,3)<=0.40`)
  and is uncertified for `L>=72` in the checked range
  (`Phi(72,3,3),Phi(76,3,3),Phi(80,3,3),Phi(84,3,3)>0.40`).

Imported (residual map, [proved composition]):
- a non-`SEP*` pair alone is not O1 residual membership; O1 still requires
  `L > L_cp(C,k)` and the residual-menu / singleton-fibre context
  ([bl-balanced-residual-506.md](bl-balanced-residual-506.md)).

Parity/cycle note (elementary): `D_w(h)` is the sum of cyclic letter-change
counts over the `gcd(L,h)` residue cycles. A nonconstant cycle contributes
`>=2` changes, but the change count of a cycle may be odd or even over a
4-letter alphabet (e.g. the cycle `A,B,C` has 3 changes). Therefore `D=5`
is possible; its cycle partitions into parts `>=2` are `(5)` and `(3,2)`.

## 1. Direct `(1,1,5)` characterization [proved]

Fix a balanced primitive base `a`, a nonzero shift `delta`, and
`b := rot_delta(a)`, `T := {i : a[i] != b[i]}`, `D := |T| = mm(a,b)`.

For `(e1,e2)=(3,3)`, the 23struct decomposition gives
`tsize = e1-k+s`, `outside = k-s`, `k_eq_b = tsize-s = e1-k`,
`target = D + e1-e2 = tsize + k_eq_b`, where `tsize=|T ∩ M1|`,
`M1={i:S[i]!=a[i]}`, `M2={i:S[i]!=b[i]}`.

Specialize to `(k,s,D)=(1,1,5)`. Then `tsize=3`, `outside=0`,
`k_eq_b=2`.

**Direct construction (equivalence).** A pair `(S,a)` is a `(3,3)`
realization with structure `(1,1,5)` at shift `delta` iff `D_a(delta)=5`
and there exist a 3-subset `R subset T`, a distinguished position `p in R`,
and a letter `x in {A,C,G,T} \\ {a[p],b[p]}` (two choices) such that

`S[p]=x`, `S[i]=b[i]` for `i in R \\ {p}`, `S[i]=a[i]` otherwise.

*Proof.* (`=>`) `outside=0` forces `M1 subset T`; `tsize=3` and `|M1|=3`
force `M1=R` for some 3-subset `R subset T`. `k_eq_b=2` gives exactly two
positions of `R` with `S[i]=b[i]`; the remaining position `p in R` has
`S[p]!=a[p]` (since `p in M1`) and `S[p]!=b[p]` (not in the k_eq_b set)
while `a[p]!=b[p]` (since `p in T`), so `S[p]` is one of the two remaining
alphabet letters. (`<=`) Conversely this choice gives `M1=R`, `|M1|=3`, and
`M2 = {p} union (T \\ R)` (size `1 + (5-3)=3`), with `M1 ∩ M2={p}` and
`a[p]!=b[p]`; hence `ham(a,S)=ham(b,S)=3`, `k=1`, `s=1`, `D=5`. QED.

Consequences (immediate): for each D=5 base/shift pair there are exactly
`C(5,3)*3*2 = 60` structural candidates before balance/primitivity/
non-rotation/profile filters. The free choices are the 3-subset `R`, the
distinguished common-different position `p in R`, and one of two fourth
letters at `p`.

## 2. D=5-only targeted search [finite search / negative evidence]

The verifier applies the direct `(1,1,5)` construction over structured D=5
cycle-pattern bases (partitions of 5 into parts `>=2`: `(5)` and `(3,2)`)
plus a small random/local budget, for
`L in {72,76,80,84,88,92,96}` (all `4|L`, `L>=72`). Per-`L` deterministic
seeds are `5063300+L`.

| `L` | unique `(1,1,5)` pairs | random D=5 bases found | local D=5 bases found | unique D=5 base/shift sources expanded | max beta in range |
|---:|---:|---:|---:|---:|---:|
| 72 | 6 | 0 | 0 | 2 | 0.04775965178745140 |
| 76 | 0 | 0 | 0 | 0 | -- |
| 80 | 0 | 0 | 0 | 0 | -- |
| 84 | 27 | 0 | 0 | 9 | 0.05005577171893793 |
| 88 | 0 | 0 | 0 | 0 | -- |
| 92 | 0 | 0 | 0 | 0 | -- |
| 96 | 0 | 0 | 0 | 0 | -- |

Global maximum beta over the searched `L>=72` range:
`0.050055771718937928435639025845903601237777566851557061863929633735416021088724228 < 0.40`
(at `L=84`, profile prefix `[3,3,5,5,49,49,49,49,51,51,...]`, structure
`(1,1,5)`, `D=5`).

No non-`SEP*` `(3,3)` `(1,1,5)` witness was found in this searched range.

**Comparison with full D=4/5/6 searches (context only).** The full
L84 targeted search (all four feasible structures) found 4306 unique
`(1,1,5)` pairs with the same maximum beta `0.05005577171893793` over a much
larger base family; this D=5-only direct search is narrower and finds a
small subset (27 at `L=84`). The agreement of the max beta at `L=84` is
consistency evidence only, not a claim that this subset is complete.

**L=76/80/88/92/96.** No D=5 balanced-primitive base/shift was found in the
sampled structured/random/local budget at these lengths, hence no `(1,1,5)`
realization was produced there. This is a coverage limitation of the sampled
D=5 base families, not evidence that no D=5 base or no `(1,1,5)` pair exists.

## 3. Small-`L` sanity [finite check]

At `L=8` (exhaustive over all 2496 balanced primitive words and all D=5
shifts), the direct constructor finds 144 unique canonical pairs admitting a
`(1,1,5)` `(3,3)` realization. Every hit is checked for balance, primitivity,
non-rotation, `ham(a,S)=ham(b,S)=3`, profile prefix `(3,3)`, profile sum
`3L^2/4`, and exact structure `(1,1,5)`. The maximum beta among these 144 is
`0.047759651787451403503546266867602879127325955811391958272767593318375588107142028 < 0.40`.
Known context (L72/L84 sanity): the total number of `(3,3)` canonical pairs
at `L=8` is 384, so admitting a `(1,1,5)` realization is a nontrivial
subproperty at `L=8` (unlike the D=6 `(0,0,6)` small-`L` phenomenon noted in
the D=6 direct note).

## 4. What this does not claim

- No balanced non-`SEP*` witness for `(3,3)` at any `L>=72`.
- No proof that no balanced `(3,3)` `(1,1,5)` non-`SEP*` pair exists at
  `L>=72` (or at `L=76,80,88,92,96`).
- No exhaustive search over all balanced length-`L` words, and no exhaustive
  search over all D=5 bases (the structured families and random/local
  budgets are named and finite).
- No claim that the max beta seen here is the true maximum over all
  `(1,1,5)` pairs at these lengths.
- No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No general lower bound, no other noise rates, no Lean-checked statement.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_33_d5_direct.py](verify_506_bl_balanced_33_d5_direct.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and Phi-uncertified thresholds (`Phi(68,3,3)<=0.40`,
  `Phi(72/76/80/84,3,3)>0.40`) and `4|L` for target lengths.
- [B] the proved `(3,3)` feasible `(k,s,D)` table including `(1,1,5)`.
- [C] `L=8` exhaustive direct D=5 scan over all 2496 balanced primitive
  words: every hit is checked for balance, primitivity, non-rotation,
  `ham(a,S)=ham(b,S)=3`, profile prefix `(3,3)`, profile sum `3L^2/4`, and
  exact structure `(1,1,5)`; canonical-pair dedupe; count sanity
  (`144` pairs).
- [D] direct `(1,1,5)` search for `L in {72,76,80,84,88,92,96}` over
  structured D=5 `(5)/(3,2)` cycle-pattern bases plus random/local D=5
  discovery; same per-hit checks and canonical-pair dedupe; no-witness-in-range.
- [F] direct-construction structural sanity on an explicit `L=8` D=5 base.
- [G] mutation guard.

Run:
`python3 -I docs/research/verify_506_bl_balanced_33_d5_direct.py`
prints `OK (32790 checks)` and exits 0 (see console for per-`L` counts).
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_33_d5_direct.py --mutate`
prints `MUTATION FAIL (1 bad cases): B: MUT: forced failure` and exits 1.

## References

- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-33-l72-search-506.md](bl-balanced-33-l72-search-506.md)
- [bl-balanced-33-l80-search-506.md](bl-balanced-33-l80-search-506.md)
- [bl-balanced-33-l84-search-506.md](bl-balanced-33-l84-search-506.md)
- [bl-balanced-33-d6-direct-506.md](bl-balanced-33-d6-direct-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Is there a direct D=5 `(1,1,5)` construction/search for
balanced `(3,3)` at `L>=72` (exactly `epsilon=1/20`) yielding a non-`SEP*`
witness or a sharper obstruction?

**Result:** Direct characterization (proved): a `(3,3)` realization has
structure `(1,1,5)` at a D=5 shift iff `S` equals `rot_delta(a)` on exactly
2 positions of a 3-subset `R` of the 5-position mismatch set `T`, takes one
of the two letters different from both `a[p],b[p]` at the remaining
`p in R`, and equals `a` elsewhere (`C(5,3)*3*2` candidates per D=5
base/shift). A D=5-only targeted search over structured `(5)/(3,2)`
cycle-pattern bases plus small random/local discovery at
`L in {72,76,80,84,88,92,96}` found 6/0/0/27/0/0/0 unique canonical
`(1,1,5)`-realizable pairs respectively (no D=5 base found in the sampled
budget at `L=76,80,88,92,96`). Global max beta in this range was
`0.05005577171893793 < 0.40` (at `L=84`), consistent with the full L84
search maximum. No non-`SEP*` witness found.

**Epistemic class:** proved direct-construction equivalence + finite
targeted computational search (exact integer profile/balance checks; Decimal
beta). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L>=72`, `4|L`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`;
balanced equal-composition pairs.

**Evidence:** [verify_506_bl_balanced_33_d5_direct.py](verify_506_bl_balanced_33_d5_direct.py)
(`OK (32790 checks)`); `--mutate` fails (`MUTATION FAIL (1 bad cases): B: MUT: forced failure`).

**Failed approaches / limitations:** random and local D=5 discovery yielded
no D=5 bases in the sampled budgets (expected; D=5 self-distance is rare in
random balanced words at large `L`). Structured `(5)/(3,2)` families sampled
here found D=5 bases only at `L=72,84` in this budget; no D=5 base was found
at `L=76,80,88,92,96`. The search is not exhaustive over all D=5 bases or all
balanced length-`L` words. The L=8 exhaustive check shows 144 of 384 `(3,3)`
canonical pairs admit a `(1,1,5)` realization (a nontrivial subproperty).

**Recommended next packet:** (a) widen D=5 base coverage for `L=76` (the
Phi-uncertified gap) by increasing structured `(5)/(3,2)` sampling and/or
adding an explicit parametric D=5 balanced family, keeping the direct
`(1,1,5)` realizer exact; or (b) attempt an explicit D=5 balanced family at
large `L` whose `(1,1,5)` balance/profile constraints can be analyzed
m-independently.

**Branch:** `research/506-s51-bl-balanced-33-d5-direct-20261229`
**Commit:** (this commit)

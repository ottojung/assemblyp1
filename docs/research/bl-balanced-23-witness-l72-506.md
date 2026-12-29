# `B = L` balanced `(2,3)` transposition witness at `L>=72` via `D=4/D=5` structure (exactly `epsilon = 1/20`)

Status: **small exact research note (explicit balanced `(2,3)`
transposition witnesses constructed at `L=72,80,96` in the feasible
`D=4/D=5` structured families; both feasible `(k,s,D)` patterns realized;
no non-`SEP*` witness found in the searched range; not Lean-checked; no
milestone 2 closure claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-23-witness-l72-20261229`, based on
`origin/optimal-noisy`. It follows
[bl-balanced-23followup-506.md](bl-balanced-23followup-506.md) and
[bl-balanced-23struct-506.md](bl-balanced-23struct-506.md) (recommended
next packet: push the transposition search to `L>=60` with a faster
`D_S`-screened implementation / constructive family using the feasible
`D=4/D=5` structure). No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` words (singleton own-length `L`-spectrum fibre,
rotation-primitive), not rotations of each other. Balanced
equal-composition: `n_a(S)=n_a(g)=L/4` for every `a in {A,C,G,T}`.

`mm` is Hamming distance, `rot_rho` cyclic rotation,
`e_rho := mm(rot_rho g,S)`, `e_(1) <= ... <= e_(L)` sorted profile,
`e1:=e_(1)`, `e2:=e_(2)`. `f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`.
`beta(g,S)=sum_rho f^{e_rho}`. A pair is non-`SEP*` when `beta(g,S)>0.40`.

Imported (23struct, [proved]):
- for `(2,3)`, `D_g(delta)=e1+e2-2k+s` and the only feasible
  intersection structures are `(k,s,D) in {(0,0,5),(1,1,4)}` (floor
  `D>=4`, triangle `D<=5`).
Imported (23followup, [proved]):
- for a transposition `g` of balanced primitive `S`,
  `e_delta = D_S(delta) + d(p_i)+d(p_j)`, `D_S(delta)>=4`;
  `e_delta==3` iff `(D_S,d1,d2) in {(4,-1,0),(4,0,-1),(5,-1,-1)}`;
  `e_delta==2` iff `(D_S,d1,d2)=(4,-1,-1)`.
  Hence a `(2,3)` transposition witness requires a witnessing shift with
  `D_S(delta) in {4,5}` and no `(4,-1,-1)` collision.
Imported (full-profile-polar, [proved arithmetic / finite-checked table]):
- Phi upper bound certifies `beta <= 0.40` for `(2,3)` through `L=56`;
  first Phi-uncertified `(2,3)` length is `L=60`.
Imported (residual map, [proved composition]):
- O1 is the `B=L` contest-residual obstruction of
  [bl-balanced-residual-506.md](bl-balanced-residual-506.md); a non-`SEP*`
  pair alone is not residual membership.

## 1. Constructive `D=4/D=5` structured search [proved search criterion + finite computation]

The 23followup adjustment constraint means a `(2,3)` transposition witness
can exist only when `S` has some shift with `D_S(delta) in {4,5}`. This
note uses that structure constructively: it enumerates deterministic
balanced primitive single-cycle `S` families with `D_S(1)=4` (4-run,
balanced => one letter per run, run length `m=L/4`) and `D_S(1)=5` (5-run,
balanced => one repeated letter with run split `r,m-r`, others length `m`;
the generator enumerates this family, while the B search caps it as recorded
by the verifier), plus RNG-sampled (deterministic seed) two-cycle
`(2,2)`-decomposition `S` with `D_S(2)=4`, and then runs the `D_S`-screened
transposition search.

The screen is the 23followup necessary condition: reject transpositions that
create any `e_delta<=2` or create no `e_delta==3` among shifts with
`D_S(delta)<=5`; surviving candidates are checked by full profile.

## 2. Explicit witnesses at `L=72` [finite computation / explicit]

The search finds explicit balanced primitive non-rotation transposition
`(2,3)` witnesses at `L=72` (and also at `L=60,80,96` in the extended
range). Both feasible 23struct structures occur.

### Witness W72-05 (structure `(k,s,D)=(0,0,5)`, `D_S(1)=4`)

`L=72`, `m=18`, `S = A^18 C^18 G^18 T^18` (4-run, `D_S(1)=4`),
`g` is `S` with positions `0` and `18` swapped (`A <-> C`):

- `S = AAAAAAAAAAAAAAAAAACCCCCCCCCCCCCCCCCCGGGGGGGGGGGGGGGGGGTTTTTTTTTTTTTTTTTT`
- `g = CAAAAAAAAAAAAAAAAAACCCCCCCCCCCCCCCCCGGGGGGGGGGGGGGGGGGTTTTTTTTTTTTTTTTTT`

Profile prefix `(e1,e2)=(2,3)` at `(rho1,rho2)=(0,1)`, `delta=1`,
`D_g(delta)=5`, intersection structure `(k,s,D)=(0,0,5)`.
`beta(g,S) = 0.10506273228101868530262934815001743766290803267196647725247569291172525236049398 < 0.40`.

### Witness W72-14 (structure `(k,s,D)=(1,1,4)`, `D_S(1)=5`)

`L=72`, `m=18`, `S = A C^18 A^17 G^18 T^18` (5-run, `D_S(1)=5`),
`g` is `S` with positions `0` and `18` swapped (`A <-> C`):

- `S = ACCCCCCCCCCCCCCCCCCAAAAAAAAAAAAAAAAAGGGGGGGGGGGGGGGGGGTTTTTTTTTTTTTTTTTT`
- `g = CCCCCCCCCCCCCCCCCCAAAAAAAAAAAAAAAAAAGGGGGGGGGGGGGGGGGGTTTTTTTTTTTTTTTTTT`

Profile prefix `(e1,e2)=(2,3)` at `(rho1,rho2)=(0,71)`, `delta=71`,
`D_g(delta)=4`, intersection structure `(k,s,D)=(1,1,4)`.
`beta(g,S) = 0.10506273228101868530262934815001743766290803267196647725247569291172525236049398 < 0.40`.

Both witnesses are balanced, primitive, and not rotations of each other
(checked by the verifier).

## 3. Finite search result (no non-`SEP*` witness found) [numerical / finite]

Deterministic structured + sampled screened search
(verifier [B],[C], `python3 -I`):

| `L` | searched `S` (structured + random primitive) | `(2,3)` hits | structures | max beta | non-`SEP*` |
|---:|---:|---:|---|---:|---|
| 60 | 128 | 272 | `(0,0,5),(1,1,4)` | `< 0.40` | none |
| 72 | 129 (B: 24 D4-4run + 120 D5-5run + 5 D4-(2,2); C: 129) | 272 (C) / 432 (B structured) | `(0,0,5),(1,1,4)` | `0.1050627322810186853...` | none |
| 80 | 107 | 272 | `(0,0,5),(1,1,4)` | `< 0.40` | none |
| 96 | 96 | 272 | `(0,0,5),(1,1,4)` | `< 0.40` | none |

The `L=72` structured B search (deterministic D4/D5 single-cycle families,
with the 5-run family capped as recorded by the verifier, plus
deterministic-seed sampled `(2,2)` `D_S(2)=4` family) gives 432 hits with
structure counts `(0,0,5):417`, `(1,1,4):15`, max beta
`0.1050627322810186853...`. No hit in any searched
`L in {60,72,80,96}` has `beta > 0.40`.

This is **negative evidence only** for a non-`SEP*` `(2,3)` witness. It
does not prove absence of a balanced `(2,3)` non-`SEP*` transposition pair
at `L>=60` (Phi is merely uncertified there), and it does not exhaust all
balanced `S` (random balanced primitive `S` with any `D_S(delta) in {4,5}`
is extremely rare at these lengths; the search uses the constructive D4/D5
families and random samples).

## 4. O1 / residual-menu obligations (explicit) [proved composition]

The constructed witnesses are `(2,3)` transposition witnesses but are
**not** non-`SEP*` (`beta ~ 0.10506`, far below `0.40`). Therefore they do
not satisfy the O1 residual necessary condition `beta(g,S) > 0.40`.

Any hypothetical future non-`SEP*` `(2,3)` pair would still need the full
O1/residual-menu obligations from
[bl-balanced-residual-506.md](bl-balanced-residual-506.md): `B=L`,
balanced equal composition, primitive singleton own-length `L`-spectrum
fibre, non-rotation, `L > L_cp(C,k)`, and the residual-menu context.
Non-`SEP*` alone is not residual membership.

## 5. What this does not claim

- No non-`SEP*` balanced `(2,3)` witness.
- No proof that no balanced `(2,3)` non-`SEP*` pair exists at `L>=60`.
- No exhaustive search over all balanced `S` at `L>=60`.
- No C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure.
- No general lower bound, no other noise rates, no Lean-checked statement.

## 6. Evidence / verifier

Verifier:
[verify_506_bl_balanced_23_witness_l72.py](verify_506_bl_balanced_23_witness_l72.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and the 23struct `(2,3)` feasible table / Phi thresholds.
- [B] deterministic D4/D5 structured `L=72` transposition search (4-run
  `D_S(1)=4`, 5-run `D_S(1)=5`, sampled `(2,2)` `D_S(2)=4` families),
  full profile/structure/balance/primitivity/non-rotation/beta checks.
- [C] extended sampled+structured screened search at `L=60,72,80,96`.
- [D] explicit O1/residual-menu obligation checklist.
- [E] pinned `m=39` `(2,2)` witness regression.

Run:
`python3 -I docs/research/verify_506_bl_balanced_23_witness_l72.py`
prints `OK (1692 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23_witness_l72.py --mutate`
prints `MUTATION FAIL (1 bad cases): wrong D_S<=4 screen rejected a real D_S==5 (2,3) witness (W72-14 S)` and
exits 1.

## References

- [bl-balanced-23followup-506.md](bl-balanced-23followup-506.md)
- [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md)
- [bl-balanced-23next-506.md](bl-balanced-23next-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Construct an explicit balanced `(2,3)` witness at or above
`L=72` (or certify a small finite no-witness range) using the feasible
`D=4/D=5` structure; report honestly.

**Result:** Constructed explicit balanced primitive non-rotation `(2,3)`
transposition witnesses at `L=72` using the feasible D4/D5 structure.
W72-05 (`S=A^18 C^18 G^18 T^18`, `g` swaps positions `0,18`; `D_S(1)=4`,
`D_g(1)=5`) realizes `(k,s,D)=(0,0,5)`. W72-14 (`S=A C^18 A^17 G^18 T^18`,
`g` swaps positions `0,18`; `D_S(1)=5`, `D_g(71)=4`) realizes
`(k,s,D)=(1,1,4)`. Both have `beta = 0.105062732281... < 0.40` (not
non-`SEP*`). Deterministic D4/D5 structured + sampled screened search at
`L in {60,72,80,96}` found 272-432 `(2,3)` hits per searched range, both
feasible structures, max beta `0.105062732281...`, no non-`SEP*` witness.

**Epistemic class:** explicit finite witnesses + finite screened search
evidence. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L>=4`, `4|L`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`;
branching allowed; balanced equal-composition pairs.

**Evidence:** [verify_506_bl_balanced_23_witness_l72.py](verify_506_bl_balanced_23_witness_l72.py)
(`OK (1692 checks)`); `--mutate` fails (`MUTATION FAIL (1 bad cases): wrong D_S<=4 screen rejected a real D_S==5 (2,3) witness (W72-14 S)`).

**Failed approaches:** Random balanced primitive `S` sampling is ineffective
for this shape because `D_S(delta) in {4,5}` is extremely rare at `L>=60`;
the constructive D4/D5-family search is the right filter. No non-`SEP*`
`(2,3)` witness emerged.

**Recommended next packet:** Either (a) push the D4/D5 constructive search to
a larger `L` range and also enumerate multi-cycle D4/D5 decompositions
(`(4)`, `(2,2)`, `(3,2)`) over all `delta` values (not just `delta=1,2`),
recording max beta; or (b) attempt a non-transposition or larger-`e2`
constructive family (`(3,3)`, `(2,4)`) where Phi is weaker, while keeping
O1 residual obligations explicit.

**Branch:** `research/506-s51-bl-balanced-23-witness-l72-20261229`
**Commit:** (this commit)

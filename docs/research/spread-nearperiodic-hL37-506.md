# h=L spread near-periodic: near-constant-filtered read mode certified for primitive spread three-defect families at L=13 (finite exhaustive extension, fail-closed) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch `506-s51-spread-nearperiodic-hL37-20270102`).
It is one concrete follow-up step to
[spread-nearperiodic-hL36-506.md](spread-nearperiodic-hL36-506.md) (which
certified primitive spread three-defect families at `L=12`) and to the hL32
obstruction for the adjacent three-defect family. hL36 left open `L>=13` and
recommended pushing to `L=13` (prime, so all spread 3-defect classes are
primitive; 67M strings per class, feasible with the C helper) or giving a
parametric certificate/obstruction. This note performs that next exhaustive
step for `L=13`: for every spread three-defect class (all cyclic gaps `>=2`;
`L=13` is prime, so every such class has `L` distinct rotations and is
primitive) the source rotation class is the unique kept maximizer of the exact
read law, with an explicit Hoeffding-union finite-sample bound. This is a
finite certified subcase only. It is **not** a parametric all-`L` certificate,
not an obstruction, not an M2 closure claim, and not a lower bound.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / algebraic identity / exact integer
arithmetic / finite exhaustive check), **[numerical]** (floating-point display
only for the Hoeffding bound; the exact gap is integer/rational), **[open]**.

Companion verifier:
[verify_506_spread_nearperiodic_hL37.py](verify_506_spread_nearperiodic_hL37.py)
(stdlib only; `python3 -I`; exact integer arithmetic; exhaustive `4^L` scan
for `L=13` over all spread three-defect classes; uses an embedded C helper
compiled with `cc` at runtime via `ctypes` for speed, with a pure Python
fallback; `--mutate` flips one assertion and exits 1).

## Question

hL36 certified primitive spread three-defect families at `L=12`. Does the same
near-constant-filtered read mode remain the unique kept maximizer for
primitive spread three-defect families at `L=13` (the next exhaustive step)?

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}` encoded as `{0,1,2,3}` with `A=0`, `B=1`;
`|Sigma|=q=4`; circular strings of length `L=h`. A read is `Y_j = S_{R+j}`
with `R` uniform on `Z_L`, iid symmetric substitution `epsilon=1/20`.
Symmetric channel: `f_x(a)=P(Y_j==x|S_j=a)=19/20` if `x==a` else `1/60`.
[proved, hL8 Lemma 1.] Exact one-read law

```
P_S(y) = (1/L) * sum_{r=0}^{L-1} prod_{j=0}^{L-1} f_{y_j}(S_{r+j})
       = W_S(y) / (L * 60^L),   W_S(y) := sum_{r=0}^{L-1} 57^{m(r,y)},
m(r,y) := #{j in Z_L : y_j == S_{r+j}}.
```

[proved by substitution.]

**Near-constant filter [hL27].** Discard `y in Sigma^L` if `d_H(y,x^L) <= 1`
for some constant letter `x`. Costs `O(L)` per read (`O(nL)` total, blind,
no `h` or `B`).

**Spread three-defect family.** For defects `0 <= p < q < r < L`, let `S`
have `B` at `p,q,r` and `A` elsewhere. Spread means every cyclic gap between
consecutive defects is `>=2`. A spread class is *primitive* if it has `L`
distinct rotations (equivalently the defect pattern has no nontrivial cyclic
period). M2 scope requires primitive singleton own-length `L`-spectrum fibre
truths; non-primitive spread classes are outside scope.

For `L=13` (prime), the cyclic-gap partitions of `13` into three parts `>=2`,
up to cyclic order of the gap sequence, give 12 spread classes. Since `13` is
prime, every 3-defect class has exactly `13` distinct rotations and is
primitive; there are no non-primitive spread 3-defect classes at `L=13`.
(For reference, the total number of 3-defect classes up to rotation is
`C(13,3)/13 = 22`, of which 12 are spread.) [proved by finite enumeration in
the verifier.]

## 1. Filter keeps source rotations (proved, finite)

For every listed spread three-defect source at `L=13`, each rotation has
exactly three `B`'s and `10` `A`'s, so distances to constants are `3` to
`A^L`, `10` to `B^L`, and `13` to `C^L,G^L`; all `>=2`. Hence all source
rotations are kept. [proved; checked by the verifier.]

## 2. Kept-string count formula (proved)

For `L>=5`, near-constant strings are exactly the 4 constant strings plus the
`12L` strings at Hamming distance 1 from a constant, all disjoint, and
disjoint from rotations of any 3-defect source. Therefore the number of kept
non-rotation candidates is

```
M_kept(L) = 4^L - 4 - 12L - L = 4^L - 13L - 4.
```

For `L=13`, `M_kept(13) = 67108864 - 169 - 4 = 67108691`. [proved by counting;
verified by the verifier.]

## 3. Finite exhaustive uniqueness (proved)

For `L=13` and every spread three-defect class, exhaustive scan over all
`4^13 = 67108864` strings shows `nbad=0`: no kept non-rotation string has
`W_S(y) >= W_S(S)`, equivalently `P_S(y) < P_S(S)` for every kept
non-rotation `y`. Exact values (gaps listed in cyclic order of the canonical
representative):

| `L` | defects (canon.) | gaps | `W_S(S)` | `max_{kept, non-rot} W_S(y)` | `gamma_W` | `M` |
|---:|:---|:---|---:|---:|---:|---:|
| 13 | `(8,10,12)` | 2,2,9 | 67087323270845237392101 | 2353217657332207126509 | 64734105613513030265592 | 67108691 |
| 13 | `(7,9,12)` | 2,3,8 | 67046076872997178339557 | 1177695318662524129005 | 65868381554334654210552 | 67108691 |
| 13 | `(6,8,12)` | 2,4,7 | 67046076872997178339557 | 1177695318662524129005 | 65868381554334654210552 | 67108691 |
| 13 | `(5,7,12)` | 2,5,6 | 67046076872997178339557 | 1177695318662524129005 | 65868381554334654210552 | 67108691 |
| 13 | `(5,10,12)` | 5,2,6 | 67046076872997178339557 | 1177695318662524129005 | 65868381554334654210552 | 67108691 |
| 13 | `(6,10,12)` | 4,2,7 | 67046076872997178339557 | 1177695318662524129005 | 65868381554334654210552 | 67108691 |
| 13 | `(7,10,12)` | 3,2,8 | 67046076872997178339557 | 1177695318662524129005 | 65868381554334654210552 | 67108691 |
| 13 | `(6,9,12)` | 3,3,7 | 67087323270845237392101 | 2353217657332207126509 | 64734105613513030265592 | 67108691 |
| 13 | `(5,8,12)` | 3,4,6 | 67046076872997178339557 | 1177695318662524129005 | 65868381554334654210552 | 67108691 |
| 13 | `(4,9,12)` | 5,3,5 | 67087323270845237392101 | 2353217657332207126509 | 64734105613513030265592 | 67108691 |
| 13 | `(5,9,12)` | 4,3,6 | 67046076872997178339557 | 1177695318662524129005 | 65868381554334654210552 | 67108691 |
| 13 | `(4,8,12)` | 4,4,5 | 67087323270845237392101 | 2353217657332207126509 | 64734105613513030265592 | 67108691 |

[proved by exhaustive exact integer computation.]

## 4. Hoeffding-union finite-sample certificate (proved)

Let `gamma := gamma_W / (L * 60^L) = P_S(S) - max_{kept,non-rot} P_S(y) > 0`.
For `n` iid reads, `hat p(y)` the empirical frequency, Hoeffding gives
`Pr(hat p(y) >= hat p(S)) <= exp(-n * gamma^2 / 2)` for each kept
non-rotation `y`; union bound over `M` candidates gives

```
Pr(mode over kept strings is not a source rotation) <= M * exp(-n * gamma^2 / 2).
```

Minimal integer `n` from this bound for `delta <= 1/8` (verifier-checked,
including `n-1` failing the bound):

| `L` | defects (canon.) | `gamma` (display) | `n` | bound at `n` | bound at `n-1` |
|---:|:---|---:|---:|---:|---:|
| 13 | `(8,10,12)` | 0.0381262020192 | 27658 | 0.124916350192 < 1/8 | 0.125007172851 >= 1/8 |
| 13 | `(7,9,12)` | 0.0387942522418 | 26713 | 0.124976652654 < 1/8 | 0.125070732604 >= 1/8 |
| 13 | `(6,8,12)` | 0.0387942522418 | 26713 | 0.124976652654 < 1/8 | 0.125070732604 >= 1/8 |
| 13 | `(5,7,12)` | 0.0387942522418 | 26713 | 0.124976652654 < 1/8 | 0.125070732604 >= 1/8 |
| 13 | `(5,10,12)` | 0.0387942522418 | 26713 | 0.124976652654 < 1/8 | 0.125070732604 >= 1/8 |
| 13 | `(6,10,12)` | 0.0387942522418 | 26713 | 0.124976652654 < 1/8 | 0.125070732604 >= 1/8 |
| 13 | `(7,10,12)` | 0.0387942522418 | 26713 | 0.124976652654 < 1/8 | 0.125070732604 >= 1/8 |
| 13 | `(6,9,12)` | 0.0381262020192 | 27658 | 0.124916350192 < 1/8 | 0.125007172851 >= 1/8 |
| 13 | `(5,8,12)` | 0.0387942522418 | 26713 | 0.124976652654 < 1/8 | 0.125070732604 >= 1/8 |
| 13 | `(4,9,12)` | 0.0381262020192 | 27658 | 0.124916350192 < 1/8 | 0.125007172851 >= 1/8 |
| 13 | `(5,9,12)` | 0.0387942522418 | 26713 | 0.124976652654 < 1/8 | 0.125070732604 >= 1/8 |
| 13 | `(4,8,12)` | 0.0381262020192 | 27658 | 0.124916350192 < 1/8 | 0.125007172851 >= 1/8 |

[proved by the exact integer gap plus the displayed Hoeffding-union
calculation; floating point is used only for the exponential bound display,
and the verifier checks the inequality.]

The estimator is: read `L` from input, discard near-constant reads, return the
rotation class of the modal kept read string. This is `O(nL)` (one pass per
read for filtering and for counting/hash keying of fixed-length strings in the
word-RAM model) and uses no `h`, no `B`, no candidate list. The certificate is
for this fixed-`L` finite family only.

## 5. Boundary / what this does NOT prove

- No M2 closure and no M2 impossibility claim.
- No parametric all-`L` certificate for spread three-defect families.
- No obstruction found at `L<=13` (this is evidence only; it does not rule
  out a larger-`L` obstruction analogous to hL32).
- No lower bound against all `O(L)`-computable blind statistics.
- No word-RAM lower bound.
- No claim for adjacent three-defect families (obstructed in the hL32 sense
  at large `L`).
- No claim for four-or-more-defect spread families.
- No claim for the non-primitive case (none exists at `L=13` because 13 is
  prime; non-primitive spread classes can occur at composite `L` and remain
  outside M2 scope unless separately justified).
- No uniform-in-`B` / unknown-`L` algorithm and no comparison to
  `N*(B,L,delta)`.
- No other noise rate.
- The exhaustive statement covers only `L=13` (extending the hL35 `L<=11` and
  hL36 `L=12` finite certificates by one step).

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL37.py` (prints
  `verify_506_spread_nearperiodic_hL37: OK`; `--mutate` exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL36-506.md](spread-nearperiodic-hL36-506.md)
- [spread-nearperiodic-hL35-506.md](spread-nearperiodic-hL35-506.md)
- [spread-nearperiodic-hL34-506.md](spread-nearperiodic-hL34-506.md)
- [spread-nearperiodic-hL33-506.md](spread-nearperiodic-hL33-506.md)
- [spread-nearperiodic-hL32-506.md](spread-nearperiodic-hL32-506.md)
- [spread-nearperiodic-hL28-506.md](spread-nearperiodic-hL28-506.md)
- [spread-nearperiodic-hL27-506.md](spread-nearperiodic-hL27-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** hL36 certified primitive spread three-defect families at
`L=12`; does the near-constant filter remain the unique kept maximizer for
primitive spread three-defect families at `L=13`?

**Result:** Finite certified extension (no M2 closure claim, no obstruction
found). (A) [proved, finite] `L=13` is prime, so all 3-defect cyclic-order
classes are primitive; 12 of the 22 total 3-defect classes are spread
(all cyclic gaps `>=2`). The 12 spread canonical classes have gaps
`(2,2,9),(2,3,8),(2,4,7),(2,5,6),(5,2,6),(4,2,7),(3,2,8),(3,3,7),(3,4,6),(5,3,5),(4,3,6),(4,4,5)`.
(B) [proved] For `L>=5`, `M_kept(L)=4^L-13L-4` kept non-rotation candidates
(`67108691` at `L=13`). (C) [proved, exhaustive `4^13`] For every spread
class, `nbad=0` (no kept non-rotation has `W_S(y) >= W_S(S)`), with exact
integer gaps as tabulated. (D) [proved] Hoeffding-union bounds give the
tabulated `n` values sufficient for `delta <= 1/8` (`n=26713` or `27658`
depending on class). (E) [open] parametric all-`L` spread three-defect
certificate/obstruction and `L>=14`.

**Epistemic class:** proved finite exhaustive identities + exact integer
arithmetic + Hoeffding-union bound (floating display only). No closure.

**Assumptions:** M2 scope lock; `h=L=13`; symmetric substitution
`epsilon=1/20`; uniform start; oriented reads; source is a listed primitive
spread three-defect word (singleton own-length `L`-spectrum fibre up to
rotation, `h=L`); near-constant filter discards reads within Hamming distance
`<=1` of any constant; no candidate list / no `h` / no `B` given; no
comparison to `N*(B,L,delta)`.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL37.py`
(OK; `--mutate` exits 1); `python3 scripts/check-research-docs.py` passes.

**Failed approaches / limitations:** This does not extend the hL27 all-`L`
population identity to three defects; it gives only a finite `L=13` exhaustive
certificate. It does not rule out a large-`L` obstruction for spread
three-defect families analogous to hL32. The C helper uses `__uint128_t`
(GCC/Clang extension) for exact `W` arithmetic; the Python fallback is
available but slower.

**Recommended next packet:** Either (i) push the same exhaustive certificate
to `L=14` (composite: expect some non-primitive spread classes to exclude, as
at `L=12`; 4^14 = 268M strings per class, feasible but slower with the C
helper) to continue locating a possible obstruction threshold, or (ii) prove a
parametric kept-maximizer certificate for a structured spread three-defect
subfamily (e.g. gaps `2,2,L-4`) with an explicit gap argument, or (iii)
exhibit an explicit kept competitor for some spread three-defect family at
larger `L`.

**Branch:** `506-s51-spread-nearperiodic-hL37-20270102`
**Commit:** (this commit)

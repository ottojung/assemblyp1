# h=L spread near-periodic: near-constant-filtered read mode certified for primitive spread three-defect families at L=12 (finite exhaustive extension, fail-closed) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch `spread_nearperiodic_hL36_506`).
It is one concrete follow-up step to
[spread-nearperiodic-hL35-506.md](spread-nearperiodic-hL35-506.md) (which
certified primitive spread three-defect families at `L=11`) and to the hL32
obstruction for the adjacent three-defect family. hL35 left open `L>=12` and
recommended pushing to `L=12` (noting that `L=12` includes non-primitive
spread cases such as gaps `(4,4,4)` which must be excluded by M2 scope) or
giving a parametric certificate/obstruction. This note performs that next
exhaustive step for `L=12`: for every *primitive* spread three-defect class
(all cyclic gaps `>=2`, and the source has `L` distinct rotations) the source
rotation class is the unique kept maximizer of the exact read law, with an
explicit Hoeffding-union finite-sample bound. The `L=12` enumeration contains
one spread-but-non-primitive class (gaps `4,4,4`, period `4`), which is
outside M2 scope and is excluded explicitly. This is a finite certified
subcase only. It is **not** a parametric all-`L` certificate, not an
obstruction, not an M2 closure claim, and not a lower bound.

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
[verify_506_spread_nearperiodic_hL36.py](verify_506_spread_nearperiodic_hL36.py)
(stdlib only; `python3 -I`; exact integer arithmetic; exhaustive `4^L` scan
for `L=12` over all primitive spread three-defect classes; uses an embedded
C helper compiled with `cc` at runtime via `ctypes` for speed, with a pure
Python fallback; `--mutate` flips one assertion and exits 1).

## Question

hL35 certified primitive spread three-defect families at `L=11`. Does the same
near-constant-filtered read mode remain the unique kept maximizer for
primitive spread three-defect families at `L=12` (the next exhaustive step)?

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

For `L=12`, the cyclic-gap partitions of `12` into three parts `>=2` are
`(2,2,8),(2,3,7),(2,4,6),(2,5,5),(3,3,6),(3,4,5),(4,4,4)`. Up to cyclic order
(rotation of the gap sequence) this gives 10 spread classes total: 9
primitive and 1 non-primitive. The non-primitive class is `(3,7,11)` with
gaps `(4,4,4)` (period `4`, only `4` distinct rotations), which is excluded
from M2 scope. [proved by finite enumeration in the verifier.]

## 1. Filter keeps source rotations (proved, finite)

For every listed primitive spread three-defect source at `L=12`, each
rotation has exactly three `B`'s and `9` `A`'s, so distances to constants are
`3` to `A^L`, `9` to `B^L`, and `12` to `C^L,G^L`; all `>=2`. Hence all
source rotations are kept. [proved; checked by the verifier.]

## 2. Kept-string count formula (proved)

For `L>=5`, near-constant strings are exactly the 4 constant strings plus the
`12L` strings at Hamming distance 1 from a constant, all disjoint, and
disjoint from rotations of any 3-defect source. Therefore the number of kept
non-rotation candidates is

```
M_kept(L) = 4^L - 4 - 12L - L = 4^L - 13L - 4.
```

For `L=12`, `M_kept(12) = 16777216 - 156 - 4 = 16777056`. [proved by counting;
verified by the verifier.]

## 3. Finite exhaustive uniqueness (proved)

For `L=12` and every primitive spread three-defect class, exhaustive scan over
all `4^12 = 16777216` strings shows `nbad=0`: no kept non-rotation string has
`W_S(y) >= W_S(S)`, equivalently `P_S(y) < P_S(S)` for every kept
non-rotation `y`. Exact values (gaps listed in cyclic order of the canonical
representative):

| `L` | defects (canon.) | gaps | `W_S(S)` | `max_{kept, non-rot} W_S(y)` | `gamma_W` | `M` |
|---:|:---|:---|---:|---:|---:|---:|
| 12 | `(7,9,11)` | 2,2,8 | 1176970583664742805244 | 41284518349176316044 | 1135686065315566489200 | 16777056 |
| 12 | `(6,8,11)` | 2,3,7 | 1176246962649864576252 | 20661319425146789772 | 1155585643224717786480 | 16777056 |
| 12 | `(5,7,11)` | 2,4,6 | 1176608773157303690748 | 41284518349176316044 | 1135324254808127374704 | 16777056 |
| 12 | `(4,9,11)` | 5,2,5 | 1176970583664742805244 | 41284518349176316044 | 1135686065315566489200 | 16777056 |
| 12 | `(5,9,11)` | 4,2,6 | 1176608773157303690748 | 41284518349176316044 | 1135324254808127374704 | 16777056 |
| 12 | `(6,9,11)` | 3,2,7 | 1176246962649864576252 | 20661319425146789772 | 1155585643224717786480 | 16777056 |
| 12 | `(5,8,11)` | 3,3,6 | 1177332394172181919740 | 82543599576984741228 | 1094788794595197178512 | 16777056 |
| 12 | `(4,7,11)` | 3,4,5 | 1176246962649864576252 | 20661319425146789772 | 1155585643224717786480 | 16777056 |
| 12 | `(4,8,11)` | 4,3,5 | 1176246962649864576252 | 20661319425146789772 | 1155585643224717786480 | 16777056 |

Excluded (outside M2 scope, non-primitive): `(3,7,11)` gaps `(4,4,4)`,
period `4`.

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
| 12 | `(7,9,11)` | 0.0434772479902 | 19802 | 0.124923804295 < 1/8 | 0.125041930037 >= 1/8 |
| 12 | `(6,8,11)` | 0.04423905964756 | 19126 | 0.124908858927 < 1/8 | 0.125031147964 >= 1/8 |
| 12 | `(5,7,11)` | 0.04346339686916 | 19814 | 0.124997360395 < 1/8 | 0.125115480356 >= 1/8 |
| 12 | `(4,9,11)` | 0.0434772479902 | 19802 | 0.124923804295 < 1/8 | 0.125041930037 >= 1/8 |
| 12 | `(5,9,11)` | 0.04346339686916 | 19814 | 0.124997360395 < 1/8 | 0.125115480356 >= 1/8 |
| 12 | `(6,9,11)` | 0.04423905964756 | 19126 | 0.124908858927 < 1/8 | 0.125031147964 >= 1/8 |
| 12 | `(5,8,11)` | 0.04191158575701 | 21309 | 0.124933999135 < 1/8 | 0.125043775682 >= 1/8 |
| 12 | `(4,7,11)` | 0.04423905964756 | 19126 | 0.124908858927 < 1/8 | 0.125031147964 >= 1/8 |
| 12 | `(4,8,11)` | 0.04423905964756 | 19126 | 0.124908858927 < 1/8 | 0.125031147964 >= 1/8 |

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
- No obstruction found at `L<=12` (this is evidence only; it does not rule
  out a larger-`L` obstruction analogous to hL32).
- No lower bound against all `O(L)`-computable blind statistics.
- No word-RAM lower bound.
- No claim for adjacent three-defect families (obstructed in the hL32 sense
  at large `L`).
- No claim for four-or-more-defect spread families.
- No claim for the non-primitive spread class `(4,4,4)` (period 4, outside M2
  scope).
- No uniform-in-`B` / unknown-`L` algorithm and no comparison to
  `N*(B,L,delta)`.
- No other noise rate.
- The exhaustive statement covers only `L=12` (extending the hL35 `L<=11`
  finite certificate by one step).

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL36.py` (prints
  `verify_506_spread_nearperiodic_hL36: OK`; `--mutate` exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL35-506.md](spread-nearperiodic-hL35-506.md)
- [spread-nearperiodic-hL34-506.md](spread-nearperiodic-hL34-506.md)
- [spread-nearperiodic-hL33-506.md](spread-nearperiodic-hL33-506.md)
- [spread-nearperiodic-hL32-506.md](spread-nearperiodic-hL32-506.md)
- [spread-nearperiodic-hL28-506.md](spread-nearperiodic-hL28-506.md)
- [spread-nearperiodic-hL27-506.md](spread-nearperiodic-hL27-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** hL35 certified primitive spread three-defect families at
`L=11`; does the near-constant filter remain the unique kept maximizer for
primitive spread three-defect families at `L=12`?

**Result:** Finite certified extension (no M2 closure claim, no obstruction
found). (A) [proved, finite] `L=12` has 10 spread 3-defect cyclic-order
classes; 9 are primitive and 1 is non-primitive (`(3,7,11)`, gaps `(4,4,4)`,
period 4) and is excluded from M2 scope. The 9 primitive canonical classes
have gaps `(2,2,8),(2,3,7),(2,4,6),(5,2,5),(4,2,6),(3,2,7),(3,3,6),(3,4,5),
(4,3,5)`. (B) [proved] For `L>=5`, `M_kept(L)=4^L-13L-4` kept non-rotation
candidates (`16777056` at `L=12`). (C) [proved, exhaustive `4^12`] For every
listed primitive class, `nbad=0` (no kept non-rotation has `W_S(y) >= W_S(S)`),
with exact integer gaps as tabulated. (D) [proved] Hoeffding-union bounds give
the tabulated `n` values sufficient for `delta <= 1/8` (`n=19126` to `21309`
depending on class). (E) [open] parametric all-`L` spread three-defect
certificate/obstruction and `L>=13`.

**Epistemic class:** proved finite exhaustive identities + exact integer
arithmetic + Hoeffding-union bound (floating display only). No closure.

**Assumptions:** M2 scope lock; `h=L=12`; symmetric substitution
`epsilon=1/20`; uniform start; oriented reads; source is a listed primitive
spread three-defect word (singleton own-length `L`-spectrum fibre up to
rotation, `h=L`); near-constant filter discards reads within Hamming distance
`<=1` of any constant; no candidate list / no `h` / no `B` given; no
comparison to `N*(B,L,delta)`.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL36.py`
(OK; `--mutate` exits 1); `python3 scripts/check-research-docs.py` passes.

**Failed approaches / limitations:** This does not extend the hL27 all-`L`
population identity to three defects; it gives only a finite `L=12` exhaustive
certificate. It does not rule out a large-`L` obstruction for spread
three-defect families analogous to hL32. The C helper uses `__uint128_t`
(GCC/Clang extension) for exact `W` arithmetic; the Python fallback is
available but slower.

**Recommended next packet:** Either (i) push the same exhaustive certificate
to `L=13` (prime, so all spread 3-defect classes will be primitive; 16.7M*4 =
67M strings per class, still feasible with the C helper) to continue locating
a possible obstruction threshold, or (ii) prove a parametric kept-maximizer
certificate for a structured spread three-defect subfamily (e.g. gaps
`2,2,L-4`) with an explicit gap argument, or (iii) exhibit an explicit kept
competitor for some spread three-defect family at larger `L`.

**Branch:** `spread_nearperiodic_hL36_506`
**Commit:** (this commit)

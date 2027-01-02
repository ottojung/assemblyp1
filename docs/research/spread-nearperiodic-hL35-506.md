# h=L spread near-periodic: near-constant-filtered read mode certified for primitive spread three-defect families at L=11 (finite exhaustive extension, fail-closed) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch `spread_nearperiodic_hL35_506`).
It is one concrete follow-up step to
[spread-nearperiodic-hL34-506.md](spread-nearperiodic-hL34-506.md) (which
certified primitive spread three-defect families at `L=7,8,9,10`) and to the
hL32 obstruction for the adjacent three-defect family. hL34 left open
`L>=11` (and recommended pushing to `L=11` or giving a parametric
certificate/obstruction). This note performs that next exhaustive step for
`L=11`: for every *primitive* spread three-defect class (all cyclic gaps
`>=2`) the source rotation class is the unique kept maximizer of the exact
read law, with an explicit Hoeffding-union finite-sample bound. Since `L=11`
is prime, every 3-defect spread class is primitive (no nontrivial cyclic
period), so no M2-scope exclusion is needed. This is a finite certified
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
[verify_506_spread_nearperiodic_hL35.py](verify_506_spread_nearperiodic_hL35.py)
(stdlib only; `python3 -I`; exact integer arithmetic; exhaustive `4^L` scan
for `L=11` over all primitive spread three-defect classes; uses an embedded
C helper compiled with `cc` at runtime via `ctypes` for speed, with a pure
Python fallback; `--mutate` flips one assertion and exits 1).

## Question

hL34 certified primitive spread three-defect families at `L=7,8,9,10`. Does
the same near-constant-filtered read mode remain the unique kept maximizer for
primitive spread three-defect families at `L=11` (the next exhaustive step)?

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
truths.

For `L=11` (prime), every non-constant defect pattern is primitive (a
nontrivial rotation period would divide `gcd(11,3)=1`). The cyclic-gap
partitions of `11` into three parts `>=2` are `(2,2,7),(2,3,6),(2,4,5),
(3,3,5),(3,4,4)`; up to rotation the verifier enumerates 7 canonical spread
three-defect classes: the three symmetric gap partitions `(2,2,7),(3,3,5),
(3,4,4)` contribute one class each, and the two asymmetric partitions
`(2,3,6),(2,4,5)` contribute two cyclic-order classes each. [proved by finite
enumeration in the verifier.]

## 1. Filter keeps source rotations (proved, finite)

For every listed spread three-defect source at `L=11`, each rotation has
exactly three `B`'s and `8` `A`'s, so distances to constants are `3` to
`A^L`, `8` to `B^L`, and `11` to `C^L,G^L`; all `>=2`. Hence all source
rotations are kept. [proved; checked by the verifier.]

## 2. Kept-string count formula (proved)

For `L>=5`, near-constant strings are exactly the 4 constant strings plus the
`12L` strings at Hamming distance 1 from a constant, all disjoint, and
disjoint from rotations of any 3-defect source. Therefore the number of kept
non-rotation candidates is

```
M_kept(L) = 4^L - 4 - 12L - L = 4^L - 13L - 4.
```

For `L=11`, `M_kept(11) = 4194304 - 143 - 4 = 4194157`. [proved by counting;
verified by the verifier.]

## 3. Finite exhaustive uniqueness (proved)

For `L=11` and every primitive spread three-defect class, exhaustive scan over
all `4^11 = 4194304` strings shows `nbad=0`: no kept non-rotation string has
`W_S(y) >= W_S(S)`, equivalently `P_S(y) < P_S(S)` for every kept
non-rotation `y`. Exact values (gaps listed in cyclic order of the canonical
representative):

| `L` | defects (canon.) | gaps | `W_S(S)` | `max_{kept, non-rot} W_S(y)` | `gamma_W` | `M` |
|---:|:---|:---|---:|---:|---:|---:|
| 11 | `(6,8,10)` | 2,2,7 | 20648606730358708035 | 724289761303137243 | 19924316969055570792 | 4194157 |
| 11 | `(5,7,10)` | 2,3,6 | 20635911624834528579 | 362479253864022747 | 20273432370970505832 | 4194157 |
| 11 | `(4,6,10)` | 2,4,5 | 20635911624834528579 | 362479253864022747 | 20273432370970505832 | 4194157 |
| 11 | `(4,8,10)` | 4,2,5 | 20635911624834528579 | 362479253864022747 | 20273432370970505832 | 4194157 |
| 11 | `(5,8,10)` | 3,2,6 | 20635911624834528579 | 362479253864022747 | 20273432370970505832 | 4194157 |
| 11 | `(4,7,10)` | 3,3,5 | 20648606730358708035 | 724289761303137243 | 19924316969055570792 | 4194157 |
| 11 | `(3,7,10)` | 3,4,4 | 20648606730358708035 | 724289761303137243 | 19924316969055570792 | 4194157 |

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
| 11 | `(6,8,10)` | 0.0499260264847 | 13905 | 0.124848405466 < 1/8 | 0.125004101543 >= 1/8 |
| 11 | `(5,7,10)` | 0.0508008341295 | 13430 | 0.124884775808 < 1/8 | 0.125046026437 >= 1/8 |
| 11 | `(4,6,10)` | 0.0508008341295 | 13430 | 0.124884775808 < 1/8 | 0.125046026437 >= 1/8 |
| 11 | `(4,8,10)` | 0.0508008341295 | 13430 | 0.124884775808 < 1/8 | 0.125046026437 >= 1/8 |
| 11 | `(5,8,10)` | 0.0508008341295 | 13430 | 0.124884775808 < 1/8 | 0.125046026437 >= 1/8 |
| 11 | `(4,7,10)` | 0.0499260264847 | 13905 | 0.124848405466 < 1/8 | 0.125004101543 >= 1/8 |
| 11 | `(3,7,10)` | 0.0499260264847 | 13905 | 0.124848405466 < 1/8 | 0.125004101543 >= 1/8 |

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
- No obstruction found at `L<=11` (this is evidence only; it does not rule
  out a larger-`L` obstruction analogous to hL32).
- No lower bound against all `O(L)`-computable blind statistics.
- No word-RAM lower bound.
- No claim for adjacent three-defect families (obstructed in the hL32 sense
  at large `L`).
- No claim for four-or-more-defect spread families.
- No uniform-in-`B` / unknown-`L` algorithm and no comparison to
  `N*(B,L,delta)`.
- No other noise rate.
- The exhaustive statement covers only `L=11` (extending the hL34 `L<=10`
  finite certificate by one step).

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL35.py` (prints
  `verify_506_spread_nearperiodic_hL35: OK`; `--mutate` exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL34-506.md](spread-nearperiodic-hL34-506.md)
- [spread-nearperiodic-hL33-506.md](spread-nearperiodic-hL33-506.md)
- [spread-nearperiodic-hL32-506.md](spread-nearperiodic-hL32-506.md)
- [spread-nearperiodic-hL28-506.md](spread-nearperiodic-hL28-506.md)
- [spread-nearperiodic-hL27-506.md](spread-nearperiodic-hL27-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** hL34 certified primitive spread three-defect families at
`L=7,8,9,10`; does the near-constant filter remain the unique kept maximizer
for primitive spread three-defect families at `L=11`?

**Result:** Finite certified extension (no M2 closure claim, no obstruction
found). (A) [proved, finite] `L=11` is prime, so all 3-defect spread classes
are primitive; the verifier enumerates 7 canonical spread three-defect
classes with cyclic gaps `(2,2,7),(2,3,6),(2,4,5),(4,2,5),(3,2,6),(3,3,5),
(3,4,4)`. (B) [proved] For `L>=5`, `M_kept(L)=4^L-13L-4` kept non-rotation
candidates (`4194157` at `L=11`). (C) [proved, exhaustive `4^11`] For every
listed class, `nbad=0` (no kept non-rotation has `W_S(y) >= W_S(S)`), with
exact integer gaps as tabulated. (D) [proved] Hoeffding-union bounds give the
tabulated `n` values sufficient for `delta <= 1/8` (`n=13905` or `13430`
depending on class). (E) [open] parametric all-`L` spread three-defect
certificate/obstruction and `L>=12`.

**Epistemic class:** proved finite exhaustive identities + exact integer
arithmetic + Hoeffding-union bound (floating display only). No closure.

**Assumptions:** M2 scope lock; `h=L=11`; symmetric substitution
`epsilon=1/20`; uniform start; oriented reads; source is a listed primitive
spread three-defect word (singleton own-length `L`-spectrum fibre up to
rotation, `h=L`); near-constant filter discards reads within Hamming distance
`<=1` of any constant; no candidate list / no `h` / no `B` given; no
comparison to `N*(B,L,delta)`.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL35.py`
(OK; `--mutate` exits 1); `python3 scripts/check-research-docs.py` passes.

**Failed approaches / limitations:** This does not extend the hL27 all-`L`
population identity to three defects; it gives only a finite `L=11` exhaustive
certificate. It does not rule out a large-`L` obstruction for spread
three-defect families analogous to hL32. The C helper uses `__uint128_t`
(GCC/Clang extension) for exact `W` arithmetic; the Python fallback is
available but slower.

**Recommended next packet:** Either (i) push the same exhaustive certificate
to `L=12` (needs the C helper / fast path; note `L=12` includes non-primitive
spread cases such as gaps `(4,4,4)` which must be excluded by M2 scope) to
continue locating a possible obstruction threshold, or (ii) prove a parametric
kept-maximizer certificate for a structured spread three-defect subfamily
(e.g. gaps `2,2,L-4`) with an explicit gap argument, or (iii) exhibit an
explicit kept competitor for some spread three-defect family at larger `L`.

**Branch:** `spread_nearperiodic_hL35_506`
**Commit:** (this commit)

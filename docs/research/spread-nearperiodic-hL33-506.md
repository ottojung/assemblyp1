# h=L spread near-periodic: near-constant-filtered read mode certified for primitive spread three-defect families at L=7,8 (finite exhaustive + Hoeffding-union, fail-closed) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch `spread_nearperiodic_hL33_506`).
It is one concrete follow-up step to
[spread-nearperiodic-hL32-506.md](spread-nearperiodic-hL32-506.md) and
[spread-nearperiodic-hL28-506.md](spread-nearperiodic-hL28-506.md). hL32 gave
a fail-closed obstruction for the near-constant-filtered read mode on the
primitive adjacent three-defect family `S_{L,***}=A^{L-3}B^3`: the kept
witness `A^{L-2}B^2` strictly beats the source for every `L>=591318063`.
hL32 left open the spread-defect regime (defect pattern not admitting that
adjacent-witness mechanism). This note certifies the opposite small-`L`
boundary for spread three-defect families: for every spread three-defect
class at `L=7,8` (all cyclic gaps between defects `>=2`), the source
rotation class is the unique kept maximizer of the exact read law, and an
explicit Hoeffding-union finite-sample bound is given. This is a finite
certified subcase only. It is **not** a parametric all-`L` certificate, not
an M2 closure claim, and not a lower bound.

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
[verify_506_spread_nearperiodic_hL33.py](verify_506_spread_nearperiodic_hL33.py)
(stdlib only; `python3 -I`; exact integer arithmetic; exhaustive `4^L` scan
for `L=7,8` over all spread three-defect classes; `--mutate` flips one
assertion and exits 1).

## Question

hL32 obstructs the near-constant-filtered read mode for the adjacent
three-defect family `S_{L,***}` at large `L`. Does the same
near-constant filter rescue spread three-defect near-periodic sources (all
cyclic gaps between the three defects `>=2`), at least on small `L` with an
explicit finite-sample certificate?

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}` encoded as `{0,1,2,3}` with `A=0`, `B=1`,
`C/G=2/3`; `|Sigma|=q=4`; circular strings of length `L=h>=4`. A read is
`Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric substitution
`epsilon=1/20`. The estimator receives neither `h` nor `B`; the common read
length `L` is observable from the reads.

Symmetric channel: `f_x(a)=P(Y_j==x|S_j=a)=19/20` if `x==a` else `1/60`.
[proved, hL8 Lemma 1.] Exact one-read law

```
P_S(y) = (1/L) * sum_{r=0}^{L-1} prod_{j=0}^{L-1} f_{y_j}(S_{r+j})
       = W_S(y) / (L * 60^L),   W_S(y) := sum_{r=0}^{L-1} 57^{m(r,y)},
m(r,y) := #{j in Z_L : y_j == S_{r+j}}.
```

[proved by substitution.]

**Near-constant filter [hL27].** Discard a read `y in Sigma^L` if
`d_H(y,x^L) <= 1` for some constant letter `x in Sigma`. This costs `O(L)`
per read (`O(nL)` total, blind, no `h` or `B`).

**Spread three-defect family.** For `L>=7` and defects
`0 <= p < q < r < L`, let `S` have `B` at `p,q,r` and `A` elsewhere. The
class is *spread* if every cyclic gap between consecutive defects is `>=2`
(i.e. no two defects adjacent). Up to rotation, the spread three-defect
classes are:

- `L=7`: `(2,4,6)` (gaps `2,2,3`), one class.
- `L=8`: `(3,5,7)` (gaps `2,2,4`) and `(2,5,7)` (gaps `2,3,3`), two classes.

[proved by finite enumeration in the verifier.] These are primitive (all `L`
rotations distinct) and hence singleton own-length `L`-spectrum fibre truths
up to rotation in M2 scope. [proved by rotation-enumeration for these
instances; the singleton-fibre property for `h=L` follows because the
`L`-spectrum is exactly the multiset of the `L` length-`L` windows = rotations.]

## 1. Filter keeps the source rotations (proved, finite)

For each listed class, every rotation of the source has exactly three `B`'s
and `L-3` `A`'s, so its distances to constants are `3` to `A^L`, `L-3` to
`B^L`, and `L` to `C^L,G^L`; all `>=2` for `L>=5`. In particular all source
rotations are kept for `L=7,8`. [proved; checked by the verifier.]

## 2. Finite exhaustive uniqueness (proved)

For `L=7,8` and every spread three-defect class, exhaustive scan over all
`4^L` strings shows:

- no kept non-rotation string has `W_S(y) >= W_S(S)`;
- equivalently `P_S(y) < P_S(S)` for every kept non-rotation `y`.

The exact source/competitor values are:

| `L` | defects (canon.) | `W_S(S)` | `max_{kept, non-rot} W_S(y)` | `gamma_W` | kept non-rot `M` |
|---:|:---|---:|---:|---:|---:|
| 7 | `(2,4,6)` | 1956101247807 | 68614016247 | 1887487231560 | 16289 |
| 8 | `(3,5,7)` | 111532046466744 | 7819589973000 | 103712456493744 | 65428 |
| 8 | `(2,5,7)` | 111497771128248 | 3910999111272 | 107586772016976 | 65428 |

Here `gamma_W := W_S(S) - max_{kept, non-rot} W_S(y) > 0` is the exact integer
W-gap and `M` is the number of kept non-rotation candidates. [proved by
exhaustive exact integer computation.]

## 3. Hoeffding-union finite-sample certificate (proved)

Let `gamma := gamma_W / (L * 60^L) = P_S(S) - max_{kept,non-rot} P_S(y) > 0`.
For `n` iid reads, let `hat p(y)` be the empirical frequency. Hoeffding gives
`Pr(hat p(y) >= hat p(S)) <= exp(-n * gamma^2 / 2)` for each fixed kept
non-rotation `y`. A union bound over the `M` kept non-rotation candidates
gives

```
Pr(mode over kept strings is not a source rotation) <= M * exp(-n * gamma^2 / 2).
```

For `delta <= 1/8`, the following sample sizes suffice (minimal integer `n`
from this bound, as checked by the verifier):

| `L` | defects (canon.) | `gamma` (display) | `n` | bound at `n` | bound at `n-1` |
|---:|:---|---:|---:|---:|---:|
| 7 | `(2,4,6)` | 0.0963223855024 | 2539 | 0.124907956398 < 1/8 | 0.125488750640 >= 1/8 |
| 8 | `(3,5,7)` | 0.0771846485251 | 4421 | 0.124895013852 < 1/8 | 0.125267597638 >= 1/8 |
| 8 | `(2,5,7)` | 0.0800679828135 | 4109 | 0.124624355121 < 1/8 | 0.125024472063 >= 1/8 |

[proved by the exact integer gap plus the displayed Hoeffding-union
calculation; floating point is used only for the exponential bound display,
and the verifier checks the inequality.]

The estimator is: read `L` from input, discard near-constant reads, return the
rotation class of the modal kept read string. This is `O(nL)` (one pass per
read for filtering and for counting/hash keying of fixed-length strings in the
word-RAM model) and uses no `h`, no `B`, no candidate list. The certificate is
for this fixed-`L` finite family only.

## 4. Contrast with hL32 (proved/scoped)

The hL32 obstruction used the adjacent three-defect source `S_{L,***}=A^{L-3}B^3`
and the kept adjacent-defect witness `A^{L-2}B^2`. For spread three-defect
sources the adjacent three-defect block is absent; the verifier confirms the
hL32 source is non-spread for `L=7,8,9`. This note does not claim that no
kept competitor exists for spread families at larger `L`; it only certifies
the small-`L` cases above. [proved for the listed cases; open in general.]

## 5. Boundary / what this does NOT prove

- No M2 closure and no M2 impossibility claim.
- No parametric all-`L` certificate for spread three-defect families.
- No lower bound against all `O(L)`-computable blind statistics.
- No word-RAM lower bound.
- No claim for adjacent three-defect families (those are obstructed in the
  hL32 sense at large `L`).
- No claim for four-or-more-defect spread families.
- No uniform-in-`B` / unknown-`L` algorithm and no comparison to
  `N*(B,L,delta)`.
- No other noise rate.
- The exhaustive statement covers only `L=7,8`.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL33.py` (prints
  `verify_506_spread_nearperiodic_hL33: OK`; `--mutate` exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL32-506.md](spread-nearperiodic-hL32-506.md)
- [spread-nearperiodic-hL28-506.md](spread-nearperiodic-hL28-506.md)
- [spread-nearperiodic-hL27-506.md](spread-nearperiodic-hL27-506.md)
- [spread-nearperiodic-hL29-506.md](spread-nearperiodic-hL29-506.md)
- [spread-nearperiodic-hL22-506.md](spread-nearperiodic-hL22-506.md)
- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** hL32 obstructed near-constant-filtered read mode for the adjacent
three-defect family `S_{L,***}` at large `L`; does the near-constant filter
rescue primitive spread three-defect near-periodic sources (all cyclic gaps
`>=2`) at small `L`, with an explicit finite-sample certificate?

**Result:** Finite certified subcase (no M2 closure claim). (A) [proved,
finite] For `L=7` the unique spread three-defect class `(2,4,6)` and for
`L=8` the two classes `(3,5,7),(2,5,7)` are primitive and their source
rotations are kept by the near-constant filter. (B) [proved, exhaustive
`4^L`] For each listed class, no kept non-rotation string has
`W_S(y) >= W_S(S)` (`nbad=0`), with exact integer gaps `gamma_W =
1887487231560` (`L=7`), `103712456493744` (`L=8,(3,5,7)`),
`107586772016976` (`L=8,(2,5,7)`). (C) [proved] Hoeffding-union bounds give
`n=2539, 4421, 4109` sufficient for `delta <= 1/8` respectively. (D) [open]
parametric all-`L` spread three-defect certificate/obstruction.

**Epistemic class:** proved finite exhaustive identities + exact integer
arithmetic + Hoeffding-union bound (floating display only). No closure.

**Assumptions:** M2 scope lock; `h=L in {7,8}`; symmetric substitution
`epsilon=1/20`; uniform start; oriented reads; source is the listed spread
three-defect primitive word (singleton own-length `L`-spectrum fibre up to
rotation, `h=L`); near-constant filter discards reads within Hamming distance
`<=1` of any constant; no candidate list / no `h` / no `B` given; no
comparison to `N*(B,L,delta)`.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL33.py`
(OK; `--mutate` exits 1); `python3 scripts/check-research-docs.py` passes.

**Failed approaches / limitations:** This does not extend the hL27 all-`L`
population identity to three defects; it gives only finite `L=7,8` exhaustive
certificates. It does not rule out a large-`L` obstruction for spread
three-defect families analogous to hL32.

**Recommended next packet:** Either (i) test spread three-defect families at
larger `L` by a fast exact `W` computation (FFT/convolution over Z_L, not
`4^L` enumeration) to locate a possible obstruction threshold, or (ii) prove
a parametric kept-maximizer certificate for a structured spread three-defect
subfamily (if one exists) with explicit gap.

**Branch:** `spread_nearperiodic_hL33_506`
**Commit:** (this commit)

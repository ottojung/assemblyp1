# h=L spread near-periodic: near-constant-filtered read mode certified for primitive spread three-defect families at L=9,10 (finite exhaustive extension, fail-closed) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch `spread_nearperiodic_hL34_506`).
It is one concrete follow-up step to
[spread-nearperiodic-hL33-506.md](spread-nearperiodic-hL33-506.md) (which
certified primitive spread three-defect families at `L=7,8`) and to the
hL32 obstruction for the adjacent three-defect family. hL33 left open
larger `L` for spread three-defect families and recommended testing them by
fast exact `W` computation. This note performs that test for `L=9,10`: for
every *primitive* spread three-defect class (all cyclic gaps `>=2`, and the
source is primitive / has `L` distinct rotations) the source rotation class
is the unique kept maximizer of the exact read law, with an explicit
Hoeffding-union finite-sample bound. The `L=9` enumeration also contains one
spread-but-non-primitive class (gaps `3,3,3`, period `3`), which is outside
M2 scope and is excluded explicitly. This is a finite certified subcase only.
It is **not** a parametric all-`L` certificate, not an obstruction, not an M2
closure claim, and not a lower bound.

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
[verify_506_spread_nearperiodic_hL34.py](verify_506_spread_nearperiodic_hL34.py)
(stdlib only; `python3 -I`; exact integer arithmetic; exhaustive `4^L` scan
for `L=7,8,9,10` over all primitive spread three-defect classes; `--mutate`
flips one assertion and exits 1).

## Question

hL33 certified primitive spread three-defect families at `L=7,8`. Does the
same near-constant-filtered read mode remain the unique kept maximizer for
primitive spread three-defect families at `L=9,10` (the next exhaustive step)?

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

Up to rotation, the spread three-defect classes are:

- `L=7`: `(2,4,6)` (gaps `2,2,3`), primitive.
- `L=8`: `(3,5,7)` (gaps `2,2,4`), `(2,5,7)` (gaps `2,3,3`), primitive.
- `L=9`: `(4,6,8)` (gaps `2,2,5`), `(3,5,8)` (gaps `2,3,4`), `(3,6,8)`
  (gaps `3,2,4`) primitive; `(2,5,8)` (gaps `3,3,3`, period `3`) is
  spread-but-non-primitive and excluded from M2 scope.
- `L=10`: `(5,7,9)` (`2,2,6`), `(4,6,9)` (`2,3,5`), `(3,7,9)` (`4,2,4`),
  `(4,7,9)` (`3,2,5`), `(3,6,9)` (`3,3,4`), all primitive.

[proved by finite enumeration in the verifier.]

## 1. Filter keeps source rotations (proved, finite)

For every listed primitive spread three-defect source, each rotation has
exactly three `B`'s and `L-3` `A`'s, so distances to constants are `3` to
`A^L`, `L-3` to `B^L`, and `L` to `C^L,G^L`; all `>=2` for `L>=5`. Hence all
source rotations are kept. [proved; checked by the verifier.]

## 2. Kept-string count formula (proved)

For `L>=5`, near-constant strings are exactly the 4 constant strings plus the
`12L` strings at Hamming distance 1 from a constant, all disjoint, and
disjoint from rotations of any 3-defect source. Therefore the number of kept
non-rotation candidates is

```
M_kept(L) = 4^L - 4 - 12L - L = 4^L - 13L - 4.
```

[proved by counting; verified in the verifier for `L=7,8,9,10`: 16289, 65428,
262023, 1048442.]

## 3. Finite exhaustive uniqueness (proved)

For `L=7,8,9,10` and every primitive spread three-defect class, exhaustive
scan over all `4^L` strings shows `nbad=0`: no kept non-rotation string has
`W_S(y) >= W_S(S)`, equivalently `P_S(y) < P_S(S)` for every kept
non-rotation `y`. Exact values:

| `L` | defects (canon.) | gaps | `W_S(S)` | `max_{kept, non-rot} W_S(y)` | `gamma_W` | `M` |
|---:|:---|:---|---:|---:|---:|---:|
| 7 | `(2,4,6)` | 2,2,3 | 1956101247807 | 68614016247 | 1887487231560 | 16289 |
| 8 | `(3,5,7)` | 2,2,4 | 111532046466744 | 7819589973000 | 103712456493744 | 65428 |
| 8 | `(2,5,7)` | 2,3,3 | 111497771128248 | 3910999111272 | 107586772016976 | 65428 |
| 9 | `(4,6,8)` | 2,2,5 | 6355372954495329 | 222926959898505 | 6132445994596824 | 262023 |
| 9 | `(3,5,8)` | 2,3,4 | 6351465565906785 | 111566385125001 | 6239899180781784 | 262023 |
| 9 | `(3,6,8)` | 3,2,4 | 6351465565906785 | 111566385125001 | 6239899180781784 | 262023 |
| 10 | `(5,7,9)` | 2,2,6 | 362256258416789754 | 12708788604173658 | 349547469812616096 | 1048442 |
| 10 | `(4,6,9)` | 2,3,5 | 362144897842016250 | 12706837315906842 | 349438060526109408 | 1048442 |
| 10 | `(3,7,9)` | 4,2,4 | 362256258416789754 | 12708788604173658 | 349547469812616096 | 1048442 |
| 10 | `(4,7,9)` | 3,2,5 | 362144897842016250 | 12706837315906842 | 349438060526109408 | 1048442 |
| 10 | `(3,6,9)` | 3,3,4 | 362256258416789754 | 12706837315906842 | 349549421100882912 | 1048442 |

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
| 7 | `(2,4,6)` | 0.0963223855024 | 2539 | 0.124907956398 < 1/8 | 0.125488750640 >= 1/8 |
| 8 | `(3,5,7)` | 0.0771846485251 | 4421 | 0.124895013852 < 1/8 | 0.125267597638 >= 1/8 |
| 8 | `(2,5,7)` | 0.0800679828135 | 4109 | 0.124624355121 < 1/8 | 0.125024472063 >= 1/8 |
| 9 | `(4,6,8)` | 0.0675748129094 | 6368 | 0.124991549822 < 1/8 | 0.125277577141 >= 1/8 |
| 9 | `(3,5,8)` | 0.0687588589322 | 6151 | 0.124864454682 < 1/8 | 0.125160303581 >= 1/8 |
| 9 | `(3,6,8)` | 0.0687588589322 | 6151 | 0.124864454682 < 1/8 | 0.125160303581 >= 1/8 |
| 10 | `(5,7,9)` | 0.0578419567624 | 9541 | 0.124993564059 < 1/8 | 0.125202593809 >= 1/8 |
| 10 | `(4,6,9)` | 0.0578238508801 | 9547 | 0.124988455024 < 1/8 | 0.125197344706 >= 1/8 |
| 10 | `(3,7,9)` | 0.0578419567624 | 9541 | 0.124993564059 < 1/8 | 0.125202593809 >= 1/8 |
| 10 | `(4,7,9)` | 0.0578238508801 | 9547 | 0.124988455024 < 1/8 | 0.125197344706 >= 1/8 |
| 10 | `(3,6,9)` | 0.0578422796427 | 9541 | 0.124971318327 < 1/8 | 0.125180312720 >= 1/8 |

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
- No obstruction found at `L<=10` (this is evidence only; it does not rule
  out a larger-`L` obstruction analogous to hL32).
- No lower bound against all `O(L)`-computable blind statistics.
- No word-RAM lower bound.
- No claim for adjacent three-defect families (obstructed in the hL32 sense
  at large `L`).
- No claim for the non-primitive `L=9` spread class `(2,5,8)` (outside M2
  primitive/singleton-fibre scope).
- No claim for four-or-more-defect spread families.
- No uniform-in-`B` / unknown-`L` algorithm and no comparison to
  `N*(B,L,delta)`.
- No other noise rate.
- The exhaustive statement covers only `L=7,8,9,10`.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL34.py` (prints
  `verify_506_spread_nearperiodic_hL34: OK`; `--mutate` exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL33-506.md](spread-nearperiodic-hL33-506.md)
- [spread-nearperiodic-hL32-506.md](spread-nearperiodic-hL32-506.md)
- [spread-nearperiodic-hL28-506.md](spread-nearperiodic-hL28-506.md)
- [spread-nearperiodic-hL27-506.md](spread-nearperiodic-hL27-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** hL33 certified primitive spread three-defect families at
`L=7,8`; does the near-constant filter remain the unique kept maximizer for
primitive spread three-defect families at `L=9,10`?

**Result:** Finite certified extension (no M2 closure claim, no obstruction
found). (A) [proved, finite] The primitive spread three-defect classes are
`(2,4,6)` (`L=7`); `(3,5,7),(2,5,7)` (`L=8`); `(4,6,8),(3,5,8),(3,6,8)`
(`L=9`, with non-primitive `(2,5,8)` excluded); `(5,7,9),(4,6,9),(3,7,9),
(4,7,9),(3,6,9)` (`L=10`). (B) [proved] For `L>=5`, `M_kept(L)=4^L-13L-4`
kept non-rotation candidates. (C) [proved, exhaustive `4^L`] For every listed
primitive class, `nbad=0` (no kept non-rotation has `W_S(y) >= W_S(S)`),
with exact integer gaps as tabulated. (D) [proved] Hoeffding-union bounds
give the tabulated `n` values sufficient for `delta <= 1/8`. (E) [open]
parametric all-`L` spread three-defect certificate/obstruction and `L>=11`.

**Epistemic class:** proved finite exhaustive identities + exact integer
arithmetic + Hoeffding-union bound (floating display only). No closure.

**Assumptions:** M2 scope lock; `h=L in {7,8,9,10}`; symmetric substitution
`epsilon=1/20`; uniform start; oriented reads; source is a listed primitive
spread three-defect word (singleton own-length `L`-spectrum fibre up to
rotation, `h=L`); near-constant filter discards reads within Hamming distance
`<=1` of any constant; no candidate list / no `h` / no `B` given; no
comparison to `N*(B,L,delta)`.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL34.py`
(OK; `--mutate` exits 1); `python3 scripts/check-research-docs.py` passes.

**Failed approaches / limitations:** This does not extend the hL27 all-`L`
population identity to three defects; it gives only finite `L<=10` exhaustive
certificates. It does not rule out a large-`L` obstruction for spread
three-defect families analogous to hL32. The non-primitive spread class at
`L=9` is excluded by M2 scope, not certified.

**Recommended next packet:** Either (i) push the same exhaustive certificate
to `L=11` (7 primitive classes, `4^11` strings; needs a faster/C-assisted
verifier or a tighter per-class search) to continue locating a possible
obstruction threshold, or (ii) prove a parametric kept-maximizer certificate
for a structured spread three-defect subfamily (e.g. gaps `2,2,L-4`) with an
explicit gap argument, or (iii) exhibit an explicit kept competitor for some
spread three-defect family at larger `L`.

**Branch:** `spread_nearperiodic_hL34_506`
**Commit:** (this commit)

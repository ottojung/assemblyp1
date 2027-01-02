# h=L spread near-periodic: near-constant-filtered read mode is obstructed on the primitive three-defect family `S_{L,***}` at `L>=591318063` (fail-closed, no closure) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch `spread_nearperiodic_hL32_506`).
It is one concrete follow-up step to
[spread-nearperiodic-hL28-506.md](spread-nearperiodic-hL28-506.md) and
[spread-nearperiodic-hL27-506.md](spread-nearperiodic-hL27-506.md). hL28
proved that for the primitive three-defect family
`S_{L,***}=A^{L-3}B^3` the constant `A^L` beats the source rotation class for
every `L>=185309`, and explicitly left open whether constant filtering or
near-constant filtering rescues the family. hL27 had rescued the primitive
two-defect family `S_{L,d0}` for every `L>=4` by discarding reads within
Hamming distance `<=1` of any constant string. This note answers the hL28
open question negatively for the same stronger filter: we exhibit an explicit
non-constant witness `y_L=A^{L-2}B^2` (two adjacent `B`'s) that is kept by the
near-constant filter and strictly beats the source rotation class for every
`L>=591318063`. This is a fail-closed obstruction to the read-mode /
read-law-maximizer selector on this family only. It is **not** an M2 closure
or impossibility claim, not a word-RAM lower bound, and not a lower bound
against all blind `O(L)` statistics. No merged note is edited, no leaf label
is changed, and milestone 2 is not claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / algebraic identity / exact integer
arithmetic / finite exhaustive check), **[numerical]** (none), **[open]**.

Companion verifier:
[verify_506_spread_nearperiodic_hL32.py](verify_506_spread_nearperiodic_hL32.py)
(stdlib only; `python3 -I`; exact integer arithmetic; finite exhaustive
sanity scan for `L=4..6`; `--mutate` flips one assertion and exits 1).

## Question

hL27 certifies near-constant-filtered read mode for the primitive two-defect
family `S_{L,d0}` for all `L>=4`, while hL28 obstructs the *unfiltered*
read mode on the primitive three-defect family `S_{L,***}=A^{L-3}B^3` from
`L>=185309`. hL28 leaves open whether discarding constant reads (or
near-constant reads, as in hL27) rescues `S_{L,***}`. Does a kept non-rotation
competitor beat the source, or does the near-constant filter rescue this
family?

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

Family [hL28 §1]: for `L>=4`,

```
S_{L,***} := A^{L-3} B^3   (three adjacent B's at the end, A elsewhere).
```

`S_{L,***}` is primitive for every `L>=4`: it is a circular word with a
single `A -> B` transition, and any nonzero cyclic shift moves that unique
transition position, so the `L` rotations are distinct. Hence it is a
singleton own-length `L`-spectrum fibre truth up to rotation in M2 scope.
[proved; the verifier checks distinct rotations and no divisor period for
`L=4..30`.]

**Near-constant filter [hL27 §1].** Discard a read `y in Sigma^L` if
`d_H(y,x^L) <= 1` for some constant letter `x in Sigma`. This costs `O(L)`
per read (`O(nL)` total, blind, no `h` or `B`). A string kept by the filter
we call *kept*.

## 1. The witness and its filter status (proved)

Define, for `L>=4`,

```
y_L := A^{L-2} B^2   (two adjacent B's, rest A).
```

- **Not a rotation of the source.** `S_{L,***}` has exactly three `B`'s;
  `y_L` has exactly two `B`'s. Hence `y_L` is never a rotation of
  `S_{L,***}`. [proved by symbol counts.]
- **Kept by the near-constant filter for every `L>=4`.** The Hamming
  distances from `y_L` to the four constants are:
  `d_H(y_L, A^L) = 2`,
  `d_H(y_L, B^L) = L-2 >= 2` (since `L>=4`),
  `d_H(y_L, C^L) = d_H(y_L, G^L) = L >= 4`.
  All are `> 1`, so `y_L` is not near-constant and is kept. [proved.]
- **Filter status of the source.** Each rotation of `S_{L,***}` has the same
  constant distances: `3` to `A^L`, `L-3` to `B^L`, and `L` to `C^L, G^L`.
  Thus source rotations are kept for every `L>=5` (all distances `>=2`). At
  `L=4`, `S_{4,***}=ABBB` has `d_H(S,B^4)=1`, so the near-constant filter
  discards the source rotation class itself; the `L=4` case is a separate
  vacuous failure of this filter, not the main threshold below. [proved;
  direct check for `L=4..30`.]
- **Kept by constant filtering.** Since `y_L` is not constant, it is also
  kept by the weaker constant-only filter (discarding only `x^L`). [proved.]

## 2. Exact read-law values (proved)

### 2a. Source against itself

hL28 §2 gives, for `L>=6`,

```
W_S(S) = 57^L + 2*57^(L-2) + 2*57^(L-4) + (L-5)*57^(L-6).
```

The rotation match profile is: one rotation with match count `L`, two with
`L-2`, two with `L-4`, and `L-5` with `L-6`. [proved, hL28 §2; the verifier
rechecks the profile at `L=10` and the formula by direct `W` for `L=6..14`.]

### 2b. Source against the witness

Write `P = {0,1,2}` (up to rotation the `B`-positions of `S_{L,***}`) and
`Q = {0,1}` (the `B`-positions of `y_L`). For `y_L`, the total non-`A` count
is `k=2` and there are no `C/G` symbols, so for rotation shift `t` the match
count is

```
m(t) = L - 3 - k + 2|Q ∩ (P+t)| = L - 5 + 2 c(t),
c(t) := |Q ∩ (P+t)| in {0,1,2}.
```

For `L>=5`, the `L` cyclic shifts split as:
- `c(t)=2` for exactly two shifts (`P+t` containing both `0` and `1`):
  `m = L-1`;
- `c(t)=1` for exactly two shifts (`P+t` containing exactly one of `0,1`):
  `m = L-3`;
- `c(t)=0` for the remaining `L-4` shifts: `m = L-5`.

Therefore, for `L>=5`,

```
W_S(y_L) = 2*57^(L-1) + 2*57^(L-3) + (L-4)*57^(L-5).
```

[proved by the shift count above; the verifier rechecks the profile and
formula by direct `W` for `L=5..14`.]

## 3. Closed-form gap and exact obstruction threshold (proved)

For `L>=6`, factor out `57^(L-6)`:

```
W_S(y_L) - W_S(S)
  = 57^(L-6) * [ (2*57^5 + 2*57^3 + 57*(L-4))
                 - (57^6 + 2*57^4 + 2*57^2 + (L-5)) ]
  = 57^(L-6) * (56*L - 33113811472).
```

[proved by exact integer algebra; the verifier checks the constant
`33113811472` from the displayed powers of `57` and checks the identity
against direct `W` for `L=6..19`.]

The linear bracket vanishes at

```
L_tie = 33113811472 / 56 = 591318062,
```

an exact integer tie (`56 * 591318062 - 33113811472 = 0`). Consequently:

- for `6 <= L <= 591318061`, `W_S(y_L) < W_S(S)`;
- at `L = 591318062`, `W_S(y_L) = W_S(S)` (exact tie, not strict);
- for every `L >= 591318063`, `W_S(y_L) > W_S(S)` strictly, because
  `56*591318063 - 33113811472 = 56 > 0` and the bracket increases by `56`
  per unit of `L`.

[proved by exact integer arithmetic.]

## 4. Fail-closed obstruction (scoped)

**Obstruction (proved, scoped).** Fix any `L >= 591318063`. Then:

1. `S_{L,***}` is a primitive `h=L` truth in M2 scope.
2. `y_L = A^{L-2}B^2` is a valid read string, is kept by the near-constant
   filter (and by the constant-only filter), and is not a rotation of
   `S_{L,***}`.
3. `P_{S_{L,***}}(y_L) = W_S(y_L)/(L*60^L) > W_S(S)/(L*60^L)
   = P_{S_{L,***}}(S_{L,***})`.

Hence on this family, for every `L >= 591318063`, the population
read-law/read-mode selector over the kept strings (discard near-constant
reads, return the rotation class of an argmax of `P_S` among kept strings)
is not contained in the source rotation class: `y_L` strictly beats every
source rotation. Likewise the empirical kept-mode estimator has probability
tending to `1` of returning a non-source class as `n -> infinity` (the
count of `y_L` eventually exceeds the count of each source rotation, since
`P_S(y_L) > P_S(S)`).

The same witness `y_L` is non-constant, so the obstruction applies *a
fortiori* to the constant-filtered read mode (discard only constant reads).
This resolves the open rescue question recorded in hL28 for `S_{L,***}`:
constant filtering and even near-constant filtering do **not** rescue this
primitive three-defect family. The threshold `591318063` is exact for the
displayed witness `y_L`; it is not claimed to be minimal among all kept
competitors. The obstacle is a specific selector/filter failure, not a lower
bound against arbitrary `O(L)` statistics.

## 5. Small-L finite sanity (evidence only)

Direct exhaustive enumeration for `L=4..6` confirms that every kept
non-rotation string is strictly below the source and that `y_L` itself is
below the source there; at `L=4` the source is itself near-constant. This is
finite evidence for small `L`, not used for the parametric threshold above.
[verifier `check_small_exhaustive`.]

## 6. Boundary / what this does NOT prove

- No M2 closure and no M2 impossibility claim.
- No lower bound against all `O(L)`-computable blind statistics.
- No word-RAM lower bound.
- No claim that the threshold `L>=591318063` is minimal for all kept
  competitors; only that `y_L` gives a proved obstruction there.
- No claim about other near-constant families, other filters, or other
  defect patterns.
- No uniform-in-`B` / unknown-`L` algorithm and no comparison to
  `N*(B,L,delta)`.
- No other noise rate.
- The small-`L` exhaustive statement covers only `L=4..6`.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL32.py` (prints
  `verify_506_spread_nearperiodic_hL32: OK`; `--mutate` exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic-hL28-506.md](spread-nearperiodic-hL28-506.md)
- [spread-nearperiodic-hL27-506.md](spread-nearperiodic-hL27-506.md)
- [spread-nearperiodic-hL24-506.md](spread-nearperiodic-hL24-506.md)
- [spread-nearperiodic-hL22-506.md](spread-nearperiodic-hL22-506.md)
- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** hL28 left open whether discarding constant reads or
near-constant reads (distance `<=1` from any constant) rescues the primitive
three-defect family `S_{L,***}=A^{L-3}B^3`; is there a kept non-rotation
competitor that beats the source rotation class, and with what explicit
constants?

**Result:** Fail-closed obstruction with explicit witness and exact
threshold (no M2 closure claim). (A) [proved] `y_L=A^{L-2}B^2` is not a
rotation of `S_{L,***}` (`B`-count `2` vs `3`) and is kept by the
near-constant filter for all `L>=4` (all distances to constants are `>=2`).
(B) [proved] `W_S(S)=57^L+2*57^{L-2}+2*57^{L-4}+(L-5)*57^{L-6}` and
`W_S(y_L)=2*57^{L-1}+2*57^{L-3}+(L-4)*57^{L-5}` for `L>=6`, so
`W_S(y_L)-W_S(S)=57^{L-6}*(56*L-33113811472)`. (C) [proved] Exact tie at
`L=591318062`; `y_L` strictly beats the source for every `L>=591318063`.
(D) [proved] The near-constant-filtered (and constant-filtered) population
read-mode selector therefore fails on `S_{L,***}` for all `L>=591318063`;
source rotations are kept for `L>=5`, and at `L=4` the source itself is
near-constant and discarded. (E) [proved, finite] exhaustive `L=4..6` sanity
confirms no kept non-rotation beats the source there.

**Epistemic class:** proved algebraic identities and exact integer
arithmetic; finite exhaustive check only for the small-`L` sanity statement.
No floating point.

**Assumptions:** M2 scope lock; `h=L>=4`; primitive source
`S_{L,***}=A^{L-3}B^3`; symmetric substitution `epsilon=1/20`; uniform
start; oriented reads; read length `L` observed from reads; near-constant
filter discards reads within Hamming distance `<=1` of any constant; no
candidate list / no `h` / no `B` given; no comparison to `N*(B,L,delta)`.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL32.py`
(OK; `--mutate` exits 1); `python3 scripts/check-research-docs.py` passes.

**Failed approaches / limitations:** The hL27 near-constant rescue does not
extend to the hL28 three-defect family; this note does not give a lower
bound against all blind `O(L)` statistics, does not identify the full kept
maximizer or minimal obstruction threshold, and does not close M2.

**Recommended next packet:** Either (i) extend/characterize the full kept
maximizer for `S_{L,***}` and the near-constant filter just below the
threshold, or (ii) take a different primitive near-periodic family with
defect pattern not admitting a linear-in-`L` kept competitor (e.g. spread
defects with pairwise constraints) and test whether the near-constant filter
can rescue it with an explicit finite-sample Hoeffding certificate.

**Branch:** `spread_nearperiodic_hL32_506`
**Commit:** (this commit)

Verification stamp: verifier and check-research-docs pass on this packet.

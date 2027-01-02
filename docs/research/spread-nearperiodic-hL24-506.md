# h=L spread near-periodic: parametric completion of the non-constant maximiser proof for the primitive two-defect family (no closure) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`spread-nearperiodic-hL24-506`). It is one concrete follow-up step to
spread-nearperiodic-hL23-506.md (packet branch, not yet merged into
origin/optimal-noisy). hL23 certified constant-filtered read mode for
`L < 182005` and global read mode
for `L < 3253` on the primitive two-defect family `S_{L,d0}`, with an
obstruction map (`A^L` for `L>=3253`, `1B` for `L>=182005`) and a maximiser
map, but the "all other non-constant profiles are smaller" sub-claim in C1
was supported only by small-`L` exhaustive search and a dominance argument.
This note closes that gap: it gives an explicit parametric proof, with
closed-form upper bounds and constants, that no non-constant read string
other than the `1B` witness (and `1C`, which is always dominated by `1B`)
can beat the source `S_{L,d0}`. The certified subclass C1 is thereby fully
proved, and the non-constant maximiser map becomes unconditional on this
family. It is **not** a general M2 algorithm, not uniform in `B` or unknown
`L`, not a comparison to `N*(B,L,delta)`, not a lower bound, and milestone 2
is not claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / algebraic identity / direct finite-exact
exhaustive check), **[numerical]** (floating-point display only; exact values
are rational), **[open]**.

Companion verifier:
[verify_506_spread_nearperiodic_hL24.py](verify_506_spread_nearperiodic_hL24.py)
(stdlib only; `python3 -I`; exact integer arithmetic; exhaustive `4^L`
global scan for `L=4..9`; parametric upper-bound checks for `L` up to
`182005`; `--mutate` flips one assertion and exits 1).

## Question

hL23 left open (recommended packet (i)): prove parametrically that no
non-constant profile other than `1B` or periodic `(3,3)` can beat the source
`S_{L,d0}` for `L < 182005`, completing the C1 certificate. What is the
explicit parametric proof, with closed-form upper bounds and constants, for
every non-constant profile class, and does it also settle the `(3,3)`-periodic
and all other `k>=3` cases?

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular strings of length
`L=h>=4`. A read is `Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric
substitution `epsilon=1/20`. The estimator receives neither `h` nor `B`; the
common read length `L` is observable from the reads.

Symmetric channel: `f_x(a)=P(Y_j==x|S_j=a)=19/20` if `x==a` else `1/60`.
[proved, hL8 Lemma 1.] Exact one-read law

```
P_S(y) = (1/L) * sum_{r=0}^{L-1} prod_{j=0}^{L-1} f_{y_j}(S_{r+j})
        = W_S(y) / (L * 60^L),   W_S(y) := sum_{r=0}^{L-1} 57^{m(r,y)},
m(r,y) := #{j in Z_L : y_j == S_{r+j}}.
```

[proved by substitution.]

Family: for `L>=4` and primitive `d0` (`2*d0 != L` mod `L`),
`S_{L,d0}` has `B` at positions `0` and `d0`, `A` elsewhere. [hL22 §1.]
Exact source value [hL22 §2a]:

```
W_S(S) = 57^L + 2*57^(L-2) + (L-3)*57^(L-4).          (source)
```

## 1. A pair-count decomposition (proved)

For the two-defect source `S=S_{L,d0}`, write a read string `y` in terms of
its non-`A` count `k(y)` and its `B`-count `b(y)` (`0 <= b <= k <= L`). For
each rotation index `i` (equivalently each pair of source `B`-positions
`{i, i+d0}`), define

```
t_i := 2 * (#B among {y_i, y_{i+d0}}) + (#other non-A among {y_i, y_{i+d0}}),
```

where "other" means `C` or `G`. Then `m(i,y) = L - k - 2 + t_i` is not
needed; what matters is

```
W_S(y) = 57^(L-k-2) * F(y),   F(y) := sum_{i=0}^{L-1} 57^{t_i},
```

with the understanding that for `k >= L-1` the exponent is negative and those
cases are handled separately (§5). The total `T := sum_i t_i = 2k + 2b` is
forced by counting incidences (each non-`A` position of `y` appears in
exactly two of the `L` pairs). [proved by the same incidence count as
hL22 §2; the verifier checks the resulting bounds against direct `W`
computation for `L=4..9`.]

Since `b <= k`, `T <= 4k`. Each `t_i` is an integer in `[0,4]`.

## 2. Case `k >= 3`: universal upper bound (proved)

Concentrating a fixed total `T` into as many `4`s as possible maximises
`F = sum 57^{t_i}` because `57^4` dominates any split. With `T <= 4k`, at
most `k` of the `t_i` can be `4`, so

```
F(y) <= k * 57^4 + (L - k),          (for k >= 1, k <= L-2)
```

and therefore

```
W_S(y) <= 57^(L-k-2) * (k*57^4 + (L-k)).
```

For fixed `L`, the right-hand side is decreasing in `k` for `k >= 1` (the
factor `57^(L-k-2)` shrinks by `1/57` while the bracket grows by
`57^4 - 1`, and `57^4 - 1 < 57*(57^4)`). Hence the worst case over
`k >= 3` is `k = 3`:

```
W_S(y) <= 57^(L-5) * (3*57^4 + (L-3))   for k >= 3, L >= 5.
```

This is strictly below the source for every `L >= 5`:

```
W_S(S) - 57^(L-5)*(3*57^4 + L - 3)
 = 57^(L-5) * [ 57^5 - 3*57^4 + 2*57^3 + 56*(L-3) ]
 = 57^(L-5) * [ 54*57^4 + 2*57^3 + 56*(L-3) ] > 0.
```

[proved by the algebra above; the verifier checks the inequality for
`L in {5,6,...,20,100,1000,3252,3253,182004,182005}` and the monotonicity
of the bound in `k` for a sample `L`.]

For `L = 4`, the `k >= 3` cases are covered by the exhaustive scan (§6).

## 3. Case `k = 2` (proved)

Here `T = 4 + 2b` where `b = b(y) in {0,1,2}` is the number of `B`s in `y`.

### 3a. `b = 2` (two `B`s, rest `A`)

If the two `B`s are separated by `+/- d0` (mod `L`), then `y` is a
rotation of `S` (the source class), not a competitor. Otherwise no pair
`{i, i+d0}` contains two `B`s, so every `t_i` is `0` or `2`, with exactly
four `2`s (one for each incidence of a `B` in a pair). Thus

```
F(y) <= 4*57^2 + (L-4),    W_S(y) <= 4*57^(L-2) + (L-4)*57^(L-4).
```

This is strictly below the source for all `L >= 4`:

```
W_S(S) - [4*57^(L-2)+(L-4)*57^(L-4)]
 = 57^(L-4) * [ 57^4 - 4*57^2 + 1 ] = 57^(L-4)*(57^2 - 1)^2 > 0.
```

[proved.]

### 3b. `b = 1` (one `B`, one other non-`A`)

The total is `T = 6`. The maximal concentration depends on whether the `B`
and the other non-`A` are separated by `+/- d0`:

- **Separated** (`q = p +/- d0`): one pair has `t = 3` (`B`+other), plus one
  `t = 2` and one `t = 1`. Max `F = 57^3 + 57^2 + 57 + (L-3)`, giving

  ```
  W <= 57^(L-1) + 57^(L-2) + 57^(L-3) + (L-3)*57^(L-4).
  ```

- **Not separated**: two `t = 2` pairs and two `t = 1` pairs. Max
  `F = 2*57^2 + 2*57 + (L-4)`, giving

  ```
  W <= 2*57^(L-2) + 2*57^(L-3) + (L-4)*57^(L-4).
  ```

Both are strictly below the source for all `L >= 4`:

```
W_S(S) - [57^(L-1)+57^(L-2)+57^(L-3)+(L-3)*57^(L-4)]
 = 57^(L-3) * [ 57^3 - 57^2 + 57 - 1 ]?  (recompute: 57^L - 57^(L-1) + 57^(L-2) - 57^(L-3))
 = 57^(L-3) * (57^3 - 57^2 + 57 - 1)? wait check:
 57^L = 57^3 * 57^(L-3); 57^(L-1)=57^2*57^(L-3); 57^(L-2)=57*57^(L-3); 57^(L-3)=1*57^(L-3).
 Difference coeff = 57^3 - 57^2 + 57 - 1 = 56*(57^2+1) > 0.   [proved]

W_S(S) - [2*57^(L-2)+2*57^(L-3)+(L-4)*57^(L-4)]
 = 57^(L-4) * [ 57^4 - 2*57 + 1 ] > 0.                      [proved]
```

[proved; the verifier checks both inequalities for
`L in {4,5,6,9,20,100,1000,3252,182004}`.]

### 3c. `b = 0` (two others, no `B`)

Total `T = 4`. Max concentration:

- **Separated** (`q = p +/- d0`): one `t = 2` pair plus two `t = 1` pairs:

  ```
  W <= 57^(L-2) + 2*57^(L-3) + (L-3)*57^(L-4).
  ```

- **Not separated**: four `t = 1` pairs:

  ```
  W <= 4*57^(L-3) + (L-4)*57^(L-4).
  ```

Both are strictly below the source for all `L >= 4`:

```
W_S(S) - [57^(L-2)+2*57^(L-3)+(L-3)*57^(L-4)]
 = 57^(L-3) * (57^3 + 57 - 2) > 0.                          [proved]

W_S(S) - [4*57^(L-3)+(L-4)*57^(L-4)]
 = 57^(L-4) * (57^4 - 4*57 + 1) > 0.                        [proved]
```

[proved; the verifier checks both inequalities.]

## 4. Case `k = 1` (proved, hL22)

A read string with exactly one non-`A` position is either `1B` (`B A^{L-1}`
up to rotation, `b=1`) or `1C`/`1G` (`C/G A^{L-1}`, `b=0`):

- `1B`: `W_S(1B) = 57^(L-3)*(L+6496)`. Beats the source iff `L >= 182005`
  (tie at `182004`). [hL22 §3, hL23 §3b.]
- `1C`: `W_S(1C) = 57^(L-3)*(L+112)`. Beats the source iff `L >= 188503`
  (tie at `188502`). [hL22 §3.] Since `6496 > 112`, `1B` dominates `1C`
  whenever `1B` beats the source, so `1C` is never the maximiser.

## 5. Cases `k = L-1` and `k = L` (proved)

If `y` has at most one `A` (`k >= L-1`), then each rotation matches in at
most `3` positions (the single `A` can align with one of the `L-2` source
`A`s, plus at most two `B`-alignments), so

```
W_S(y) <= L * 57^3  (k = L-1),   W_S(y) <= L * 57^2  (k = L).
```

Both are strictly below `W_S(S) >= 57^L` for all `L >= 4` (since
`L * 57^3 < 57^L` for `L >= 4`). [proved; verifier checks for
`L in {4,5,10,100}`.]

## 6. Exhaustive small-`L` confirmation (proved, finite)

For `L = 4..9` and every primitive `d0` (`2*d0 != L`), exhaustive
enumeration over all `4^L` read strings confirms that the source is the
unique maximiser among non-constant strings (rotations of the source tie,
as expected). This is the same check as hL23 §2, retained. [proved by
exhaustive computation; verifier `check_exhaustive_small`.]

## 7. Consequence: maximiser map now fully proved

Combining §2-§6 with the constant case (hL22 §3a: `A^L` beats source iff
`L >= 3253`) and the `1B`/`1C` boundaries (§4):

**Non-constant maximiser (proved, unconditional on this family):**

```
L < 182005  :  source S_{L,d0} (unique non-constant maximiser, up to rotation).
L >= 182005 :  1B = B A^{L-1} (unique non-constant maximiser, up to rotation).
```

**Global maximiser (proved):**

```
L < 3253    :  source S_{L,d0}.
L >= 3253   :  A^L.
```

This matches the hL23 maximiser map, but the "all other profiles are smaller"
sub-claim is now a proved parametric statement rather than a dominance
argument supported only by small-`L` exhaustive search. In particular:

- The periodic `(3,3)` string (three `B`s, `d0 = L/3`) has `k = 3`, so by
  §2 it cannot beat the source for any `L`. (Consistent with hL23 §3c, which
  showed it never beats the source.)
- No `k >= 3` profile, no `k = 2` non-rotation profile, and no `1C` profile
  can beat `1B` in the regime `L >= 182005` either, because each is either
  below the source (§2-§3, §5) or below `1B` (§4), and `1B` is above the
  source there. Hence `1B` is unconditionally the non-constant maximiser for
  `L >= 182005`.

## 8. Certified subclasses (proved, scoped) — now unconditional

**C1 (constant-filtered read mode), fully proved.** For every primitive
two-defect source `S_{L,d0}` (`2*d0 != L`) with `L < 182005`, constant
filtering (discard constant reads, return the rotation class of the mode among
non-constant reads) correctly identifies the source. Reason: by §2-§6, the
source is the unique maximiser among non-constant strings for all `L < 182005`
(the only non-constant strings that can beat the source are `1B` for
`L >= 182005` and `1C` for `L >= 188503`, both excluded in this range).
[proved parametrically, not only by small-`L` exhaustive search.]

**C2 (global read mode).** For every primitive two-defect source with
`L < 3253`, the global read-mode selector correctly identifies the source.
Reason: `A^L` (the only constant that can beat the source) has `W < W_S(S)`
for `L <= 3252` (hL22 §3a), and all non-constants are below the source for
`L < 182005`, hence certainly for `L < 3253`. [proved.]

## 9. Fail-closed obstructions (proved, scoped)

**Obstruction A (global read-mode).** For every primitive `S_{L,d0}` with
`L >= 3253`, the constant non-rotation `A^L` has strictly larger read law
than the source (hL22 §3a). [proved by explicit witness.]

**Obstruction B (constant-filtered read-mode).** For every primitive
`S_{L,d0}` with `L >= 182005`, the non-constant non-rotation `1B` has
strictly larger read law than the source (hL22 §3b), and by §2-§5 no other
non-constant profile beats `1B` in that regime. [proved by explicit witness.]

## 10. Boundary / what this does NOT prove

- No M2 closure and no M2 impossibility claim.
- No lower bound against all `O(L)`-computable blind statistics.
- No uniform-in-`B` / unknown-`L` algorithm, and no comparison to
  `N*(B,L,delta)`.
- The proof is scoped to the primitive two-defect family `S_{L,d0}`
  (`2*d0 != L`); it does not cover the whole `h = L` domain, other
  near-constant families, or the non-primitive case.
- The `L = 4` case relies on the exhaustive scan (§6) for `k >= 3`
  (the universal bound requires `L >= 5`); all other cases are parametric
  for `L >= 4`.
- No other noise rate.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL24.py` (prints
  `verify_506_spread_nearperiodic_hL24: OK`; `--mutate` flips one assertion
  and exits 1).
- `python3 scripts/check-research-docs.py` (to be run).

## References

- spread-nearperiodic-hL23-506.md (packet branch, not yet merged)
- [spread-nearperiodic-hL22-506.md](spread-nearperiodic-hL22-506.md)
- [spread-nearperiodic-hL21-506.md](spread-nearperiodic-hL21-506.md)
- [spread-nearperiodic-hL20-506.md](spread-nearperiodic-hL20-506.md)
- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-nearperiodic-hL8-506.md](spread-nearperiodic-hL8-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Can the "all other non-constant profiles are smaller" sub-claim in
hL23 C1 be proved parametrically (with explicit constants) for the primitive
two-defect family `S_{L,d0}`, and does it also settle the `(3,3)`-periodic
and all other `k>=3` cases?

**Result:** Certified positive (no M2 closure claim). (A) [proved] For
`S_{L,d0}` primitive, any non-constant `y` with `k>=3` non-`A` positions
satisfies `W_S(y) <= 57^(L-5)*(3*57^4 + L - 3) < W_S(S)` for `L>=5`
(universal upper bound; `L=4` by exhaustive scan). (B) [proved] For `k=2`,
non-rotation profiles satisfy: `b=2`:
`W <= 4*57^(L-2)+(L-4)*57^(L-4) < W_S(S)`; `b=1` max case
`57^(L-1)+57^(L-2)+57^(L-3)+(L-3)*57^(L-4) < W_S(S)` (and the
non-separated case is smaller); `b=0` max case
`57^(L-2)+2*57^(L-3)+(L-3)*57^(L-4) < W_S(S)` (and the non-separated
case is smaller). (C) [proved, hL22] `k=1`: `1B` beats source iff
`L>=182005`; `1C` beats source iff `L>=188503` but is dominated by `1B`.
(D) [proved] `k=L-1,L` cases are below source. (E) [proved, finite
exhaustive] `L=4..9`, all primitive `d0`: source is the unique
non-constant maximiser. Consequently the non-constant maximiser is source for
`L<182005` and `1B` for `L>=182005`, and the global maximiser is source for
`L<3253` and `A^L` for `L>=3253`, unconditionally on this family.

**Epistemic class:** proved algebraic identities + exact integer arithmetic +
finite exhaustive scan for `L=4..9` over all primitive `d0`. No floating
point; no surrogate thresholds.

**Assumptions:** M2 scope lock; `h=L>=4`; symmetric substitution
`epsilon=1/20`; uniform start; oriented reads; source `S_{L,d0}` primitive
(`2*d0 != L`); witnesses `A^L`, `1B`, `1C` are valid read outcomes; no
candidate list / no `h` / no `B` given (read length `L` observed from reads);
no comparison to `N*(B,L,delta)`.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL24.py`
(OK, `--mutate` exits 1); `python3 scripts/check-research-docs.py` (to be
run).

**Failed approaches / limitations:** This does not generalize beyond the
primitive two-defect family; it does not cover the whole `h=L` domain or other
noise rates; it does not give a uniform-in-`B`/unknown-`L` algorithm or a
comparison to `N*(B,L,delta)`; it is not a lower bound against all `O(L)`
statistics; no M2 closure.

**Recommended next packet:** Either (i) extend the same parametric
profile-upper-bound method to a new near-constant family (e.g. three-defect
or mixed-defect) to see whether a constant-filtered certified subclass
survives, or (ii) find an explicit blind `O(L)` statistic that separates the
two-defect family from both `A^L` and `1B` for `L >= 182005` (the remaining
obstruction side), as a next certified subclass or obstruction slice.

**Branch / commit:** `spread-nearperiodic-hL24-506` / (this commit).
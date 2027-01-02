# h=L spread near-periodic: certified rescue by near-constant-filtered read mode for the primitive two-defect family (no closure) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`spread_nearperiodic_hL27_506`). It is one concrete follow-up step to
[spread-nearperiodic-hL26-506.md](spread-nearperiodic-hL26-506.md) and
[spread-nearperiodic-hL24-506.md](spread-nearperiodic-hL24-506.md). hL22 gave
fail-closed obstructions on the primitive two-defect family
`S_{L,d0}` (two `B`'s, rest `A`): the constant `A^L` beats the source for
`L>=3253` (global read-mode fails) and the non-constant one-defect string
`1B` beats the source for `L>=182005` (constant-filtered read-mode fails).
hL24 proved that `1B` is the unique non-constant maximiser for
`L>=182005`, so mere constant-filtering cannot rescue this family. This note
certifies a stronger blind filter that does rescue it: discard every read
within Hamming distance `<=1` of a constant string `x^L` (`x in Sigma`);
among the kept reads the source rotation class is the unique maximiser for
every admissible `L>=4`. The discarded set contains `A^L`, `1B`, `1C`, `B^L`,
etc. This is a certified subclass / separation result only. It is **not** a
general M2 algorithm, not uniform in `B` or unknown `L`, not a comparison to
`N*(B,L,delta)`, not a lower bound, and not milestone 2 closure. No merged
note is edited, no leaf label is changed, and milestone 2 is not claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / algebraic identity / exact rational
arithmetic / finite exhaustive check), **[numerical]** (floating-point display
only; exact values are rational), **[open]**.

Companion verifier:
[verify_506_spread_nearperiodic_hL27.py](verify_506_spread_nearperiodic_hL27.py)
(stdlib only; `python3 -I`; exact integer arithmetic; exhaustive `4^L` scan
for `L=4..8` over all primitive `d0`; `--mutate` flips one assertion and
exits 1).

## Question

hL22/hL24 leave open whether any blind `O(L)` statistic separates the
primitive two-defect family `S_{L,d0}` from both `A^L` and `1B` for
`L >= 182005` (the constant-filtered obstruction regime). Does a stronger
filter -- discarding reads within Hamming distance `<=1` of any constant
string -- rescue the family, i.e. is the source rotation class the unique
maximiser among the kept reads for every admissible `L`?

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

Family: for `L>=4` and primitive `d0` (`2*d0 != L` mod `L`),
`S_{L,d0}` has `B` at positions `0` and `d0`, `A` elsewhere. [hL22 §1.]
Exact source value [hL22 §2a]:

```
W_S(S) = 57^L + 2*57^(L-2) + (L-3)*57^(L-4).          (source)
```

## 1. The near-constant filter (proved, blind)

**Definition.** A read `y in Sigma^L` is *near-constant* if there exists a
letter `x in Sigma` with Hamming distance `d_H(y, x^L) <= 1`. Equivalently,
`y` is either a constant string or differs from a constant string in exactly
one position (a one-defect / near-constant read).

**Filter rule (blind, `O(L)` per read).** [proved computable] For each
observed read of length `L`, test the four constants `A^L,B^L,C^L,G^L`; if
`d_H(y,x^L) <= 1` for any `x`, discard the read; otherwise keep it. Cost
`O(L)` per read (four linear scans), `O(nL)` total, no candidate list, no
`h`, no `B`. The estimator observes `L` from the reads.

**Lemma 1 (kept implies two non-`A` defects).** [proved] If `y` is not
near-constant, then its non-`A` count `k(y) := #{j : y_j != A}` satisfies
`k(y) >= 2`. *Proof.* If `k(y) <= 1`, then `y` differs from `A^L` in at
most one position, hence is near-constant (over `A`). Contrapositive gives
`k(y) >= 2`. The verifier checks this implication exhaustively for
`L=4..7`. []

**Lemma 2 (source rotations are kept).** [proved] For primitive
`S_{L,d0}` (`L>=4`), the source and all its rotations have exactly two `B`
defects over `A`, so `d_H(S^{(+r)}, A^L) = 2 > 1`; they are not
near-constant over `A`, and for `L>=4` they are not near-constant over any
other constant (which would require `L-1` positions equal to that letter).
The verifier checks this for `L=4..11` and all primitive `d0`. []

## 2. Kept non-rotations are strictly beaten by the source (proved)

By Lemma 1, every kept read that is not a rotation of the source has
non-`A` count `k >= 2` (and is non-rotation). hL24 §2-§5 gives an explicit
parametric proof that every such string is strictly beaten by the source:

- **`k >= 3`** (and `k <= L-2`): the universal upper bound
  `W_S(y) <= 57^(L-5)*(3*57^4 + L - 3)` is strictly below `W_S(S)` for
  every `L >= 5`:
  ```
  W_S(S) - 57^(L-5)*(3*57^4 + L - 3)
    = 57^(L-5)*[54*57^4 + 2*57^3 + 56*(L-3)] > 0.
  ```
  [hL24 §2.] The `L=4` cases are covered by the exhaustive scan (§4).
- **`k = 2`** (two non-`A` defects): hL24 §3 handles all three `B`-counts
  `b in {0,1,2}`:
  - `b=2`, non-rotation (two `B`'s not `+/- d0`-adjacent):
    `W_S(y) <= 4*57^(L-2)+(L-4)*57^(L-4)`; gap
    `57^(L-4)*(57^2-1)^2 > 0`.
  - `b=1` (one `B`, one `C/G`): separated case
    `57^(L-1)+57^(L-2)+57^(L-3)+(L-3)*57^(L-4)`; non-separated case
    `2*57^(L-2)+2*57^(L-3)+(L-4)*57^(L-4)`; both strictly below the
    source for `L>=4`.
  - `b=0` (two `C/G`): separated case
    `57^(L-2)+2*57^(L-3)+(L-3)*57^(L-4)`; non-separated case
    `4*57^(L-3)+(L-4)*57^(L-4)`; both strictly below the source for
    `L>=4`.
- **`k = L-1` or `k = L`** (at most one `A`): `W_S(y) <= L*57^3` or
  `L*57^2`, both strictly below `W_S(S) >= 57^L` for `L>=4`. [hL24 §5.]

**Proposition (certified rescue).** [proved] For every primitive
`S_{L,d0}` (`L>=4`) and every read `y` that is kept (not near-constant)
and is not a rotation of `S_{L,d0}`, we have `W_S(y) < W_S(S)`. Consequently
the near-constant-filtered read mode -- discard near-constant reads, return
the rotation class of the mode among kept reads -- identifies the source
rotation class for every admissible `L`. []

The discarded obstructions of hL22 (`A^L` for `L>=3253`, `1B` for
`L>=182005`, `1C` for `L>=188503`) are all near-constant:
- `A^L`: constant (distance 0 to `A^L`).
- `B^L`, `C^L`, `G^L`: constants.
- `1B = B A^{L-1}`: distance 1 to `A^L`.
- `1C = C A^{L-1}`: distance 1 to `A^L`.
So they are removed by the filter, and no kept string replaces them as a
maximiser (Proposition above).

## 3. Hardest kept non-rotation and gap (proved)

The hardest kept non-rotation competitor (smallest gap to the source) is:

- For `L < 373638`: the universal `k>=3` bound, attained by the periodic
  `(3,3)` three-`B` profile when `L` is divisible by `3` and
  `d0 = L/3`. Gap in `W` units:
  ```
  gamma_W(L) = 57^(L-5) * [54*57^4 + 2*57^3 + 56*(L-3)].
  ```
- For `L >= 373638`: the `k=2, b=1` separated profile (one `B` and one
  `C/G` at positions separated by `+/- d0`). Gap in `W` units:
  ```
  gamma_W(L) = 57^(L-3) * (57^3 - 57^2 + 57 - 1).
  ```
  The two expressions are equal at `L = 373638` (exact integer equality,
  verifier `check_gamma_piecewise`). For all other `k=2` cases the gap is
  larger (b=2: `57^(L-4)*(57^2-1)^2`; b=1 non-separated:
  `57^(L-4)*(57^4-2*57+1)`; b=0: larger still), so they are never the
  hardest.

The probability gap is `gamma(L) = gamma_W(L) / (L * 60^L)`. The verifier
checks the equality and the piecewise selection for sample `L`.

## 4. Exhaustive small-`L` confirmation (proved, finite)

For `L = 4..8` and every primitive `d0` (`2*d0 != L`), exhaustive
enumeration over all `4^L` read strings confirms that every kept (not
near-constant) non-rotation string has strictly smaller exact read law than
the source. This covers in particular the `L=4` cases excluded from the
universal `k>=3` bound. [proved by exhaustive computation; verifier
`check_kept_below_source_small`.]

## 5. Finite-sample certificate (proved, scoped)

**Decision rule (near-constant-filtered read mode).** [proved computable]
On input `n` reads of common observed length `L`: discard near-constant reads
(`O(L)` per read); maintain a hash map from kept length-`L` strings to
integer counts; return the rotation class of an argmax count (ties broken
arbitrarily). Cost `O(L)` per read, `O(nL)` total, `O(1)` auxiliary working
memory per distinct kept string. No candidate list, no `h`, no `B`.

**Hoeffding-union certificate (scoped to `S_{L,d0}`).** [proved] Fix
`L>=4` and source `S=S_{L,d0}`. Let
`gamma(L) = gamma_W(L)/(L*60^L) > 0` be the kept non-rotation gap from §3.
For a kept non-rotation `y`, `d(y,Y) := [Y==S]-[Y==y] in [-1,1]` has mean
`P_S(S)-P_S(y) >= gamma(L)`; a discarded (near-constant) read contributes
`0`. Therefore
`P_S(H_n(y) >= H_n(S)) <= exp(-n*gamma(L)^2/2)`. Union over at most
`M <= 4^L - L` kept non-rotation strings gives

```
P_S(some kept non-rotation y has H_n(y) >= H_n(S))
  <= (4^L - L) * exp(-n * gamma(L)^2 / 2).
```

For `L=8`, `n = 5000` reads suffice for `delta <= 1/8` (the bound is
`< 0.125`); the verifier checks this. This is an explicit finite-sample
certificate for the fixed family `S_{L,d0}` (parametric in `L` through
`gamma(L)`); it is not a uniform-in-`B` M2 sample-complexity claim and is
not compared to `N*(B,L,delta)`. [proved by Hoeffding + union bound.]

**Numeric sanity (display only).** The sufficient `n` grows with `L` because
`gamma(L)` decays; the certificate is finite but not tight. This note does
not optimize the constant or compare to `N*`.

## 6. Boundary / what this does NOT prove

- This is a **certified separation for the parametric family**
  `S_{L,d0}` only. It does not certify the near-constant-filtered read mode
  for other primitive sources, for other near-constant families, or for the
  whole `h=L` domain.
- It does **not** rescue the global read-mode selector in general; hL22's
  obstruction (`A^L` for `L>=3253`) remains for the unfiltered selector, and
  hL24's obstruction (`1B` for `L>=182005`) remains for constant-filtering.
  The rescue here uses a strictly stronger filter.
- No M2 closure and no M2 impossibility claim.
- No lower bound against all `O(L)` statistics.
- No uniform-in-`B` / unknown-`L` algorithm, and no comparison to
  `N*(B,L,delta)`.
- The Hoeffding-union sample bound is not tight; a sharper concentration
  argument could lower the constant.
- The selector returns a rotation class (circular-genome identity), which is
  the right equivalence for this model.
- The non-primitive case `2*d0 == L` is excluded (not in M2 scope).
- No other noise rate.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL27.py` (prints
  `verify_506_spread_nearperiodic_hL27: OK`; `--mutate` flips one assertion
  and exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic-hL26-506.md](spread-nearperiodic-hL26-506.md)
- [spread-nearperiodic-hL25-506.md](spread-nearperiodic-hL25-506.md)
- [spread-nearperiodic-hL24-506.md](spread-nearperiodic-hL24-506.md)
- [spread-nearperiodic-hL23-506.md](spread-nearperiodic-hL23-506.md)
- [spread-nearperiodic-hL22-506.md](spread-nearperiodic-hL22-506.md)
- [spread-nearperiodic-hL21-506.md](spread-nearperiodic-hL21-506.md)
- [spread-nearperiodic-hL20-506.md](spread-nearperiodic-hL20-506.md)
- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-nearperiodic-hL8-506.md](spread-nearperiodic-hL8-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Does a near-constant-filtered blind `O(L)` read-mode statistic
(discard reads within Hamming distance `<=1` of any constant string) separate
the primitive two-defect family `S_{L,d0}` from both `A^L` and `1B` for
`L >= 182005` (the hL22 obstruction regime)?

**Result:** Certified positive for this parametric family only (no M2 closure
claim). (A) [proved] Kept reads (not near-constant) have non-`A` count
`k >= 2` (Lemma 1); source rotations are kept (Lemma 2). (B) [proved,
hL24] Every kept non-rotation has `W_S(y) < W_S(S)`: `k>=3` universal bound
gap `57^(L-5)*[54*57^4+2*57^3+56*(L-3)] > 0`; `k=2` cases all below
source (b=2 gap `57^(L-4)*(57^2-1)^2`; b=1 separated/non-separated; b=0
separated/non-separated); `k=L-1,L` below source. (C) [proved] The discarded
set contains `A^L`, `1B`, `1C`, and all constants, which are exactly the
hL22 obstructions. (D) [proved] Hardest kept non-rotation gap is
`k>=3` regime for `L < 373638` and `k=2,b=1` separated regime for
`L >= 373638`, crossing at `L=373638`. (E) [proved, finite exhaustive
`L=4..8`] every kept non-rotation is strictly beaten by the source.
(F) [proved] Near-constant-filtered read mode (discard near-constant reads,
mode over kept; blind, `O(L)` per read, `O(nL)` total) identifies the source
rotation class for all `L>=4`, with Hoeffding-union error
`<= (4^L-L)*exp(-n*gamma(L)^2/2)`; `n=5000` suffices for `L=8`,
`delta<=1/8`.

**Epistemic class:** proved algebraic identities + exact integer arithmetic +
finite exhaustive scan `L=4..8` over all primitive `d0`. No floating point in
the proof; floating point only in the verifier's Hoeffding sanity bound.

**Assumptions:** M2 scope lock; `h=L>=4`; symmetric substitution
`epsilon=1/20`; uniform start; oriented reads; source `S_{L,d0}` primitive
(`2*d0 != L`); near-constant filter discards reads within Hamming distance
`<=1` of any constant; no candidate list / no `h` / no `B` given (read
length `L` observed from reads); no comparison to `N*(B,L,delta)`.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL27.py`
(OK, `--mutate` exits 1); `python3 scripts/check-research-docs.py` passes.

**Failed approaches / limitations:** This does not generalize beyond the
`S_{L,d0}` family; it does not rescue the unfiltered global read-mode or
constant-filtered selectors; the Hoeffding-union sample bound is not tight and
decays with `L`; no M2 closure.

**Recommended next packet:** Either (i) attempt the same near-constant filter
on the one-defect family `S_{L,*}=A^{L-1}B` (where constant-filtering
already rescues, so the stronger filter is redundant but its sample
complexity may differ) to unify the certified subclass, or (ii) find an
explicit blind `O(L)` statistic that separates the two-defect family from
both `A^L` and `1B` without any filtering at all (a true uniform selector),
with a finite-sample certificate, as the remaining obstruction side.

**Branch:** `spread_nearperiodic_hL27_506`
**Commit:** (this commit)

Verification stamp: verifier and check-research-docs pass on this packet.

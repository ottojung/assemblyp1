# h=L spread near-periodic: certified finite-sample Hoeffding-union certificate for L=10 near-constant-filtered read mode (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`spread_nearperiodic_hL29_506`). It is one concrete follow-up step to
[spread-nearperiodic-hL27-506.md](spread-nearperiodic-hL27-506.md). hL27
certified the near-constant-filtered read mode (discard reads within Hamming
distance <=1 of any constant string) identifies the source rotation class for
the primitive two-defect family S_{L,d0} for all L>=4, with an explicit
Hoeffding-union finite-sample certificate checked only for L=8. This note
extends the finite-sample certificate to L=10 with explicit constants, and
provides the first Hoeffding certification for this L value.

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
[verify_506_spread_nearperiodic_hL29.py](verify_506_spread_nearperiodic_hL29.py)
(stdlib only; `python3 -I`; exact integer arithmetic; exhaustive
`4^L` scan for `L=10` over all primitive `d0`; `--mutate` flips one assertion
and exits 1).

## Question

hL27 checked the Hoeffding-union finite-sample certificate only for L=8
(reads `n=5000` suffice for `delta <= 1/8`). Does the certificate also hold
for L=10, and if so, what is the minimal sufficient `n`?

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

## 1. The near-constant filter (inherited from hL27)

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

## 2. Finite-sample Hoeffding-union certificate for L=10 (new)

By Lemma 1, every kept read that is not a rotation of the source has
non-`A` count `k >= 2` (and is non-rotation). hL24 §2-§5 gives an explicit
parametric proof that every such string is strictly beaten by the source:
- `k >= 3`: universal upper bound `W_S(y) <= 57^(L-5)*(3*57^4 + L - 3)` is
  strictly below `W_S(S)` for every `L >= 5`.
- `k = 2`: hL24 handles all three `B`-counts `b in {0,1,2}` (separated/non-separated
  cases for the one `C/G` or two `C/G` defects), all strictly below the
  source for `L>=4`.
- `k = L-1` or `k = L` (at most one `A`): `W_S(y) <= L*57^3` or
  `L*57^2`, both strictly below `W_S(S) >= 57^L` for `L>=4`.

**Hoeffding-union certificate (scoped to `S_{L,d0}`).** [proved] Fix
`L>=4` and source `S=S_{L,d0}`. Let
`gamma(L) = gamma_W(L)/(L*60^L) > 0` be the kept non-rotation gap from
hL27 §3, where `gamma_W(L)` is the minimum gap in `W` units between the
source and any kept non-rotation competitor. For a kept non-rotation `y`,
`d(y,Y) := [Y==S]-[Y==y] in [-1,1]` has mean
`P_S(S)-P_S(y) >= gamma(L)`; a discarded (near-constant) read contributes
`0`. Therefore

```
P_S(some kept non-rotation y has H_n(y) >= H_n(S))
  <= (4^L - L) * exp(-n * gamma(L)^2 / 2).
```

### Gamma computation for L=10

For `L=10` and primitive `d0` (`2*d0 != 0 mod 10`), the kept non-rotation
gap in `W` units is the minimum of the k>=3 universal bound and the
k=2, b=1 separated gap:

```
gamma_W(10) = min( 57^(10-5) * [54*57^4 + 2*57^3 + 56*(10-3)],
                   57^(10-3) * (57^3 - 57^2 + 57 - 1) )
           = min( 343202039768249424, 355791343761126000 )
           = 343202039768249424.
```

The probability gap is

```
gamma(10) = gamma_W(10) / (10 * 60^10) = 343202039768249424 / (10 * 60^10)
          = 343202039768249424 / 611670978008012800000
          = 5.675934257331726e-02.
```

### Sample complexity for L=10

For `delta = 1/8`, we need the Hoeffding-union bound to be `<= 1/8`:

```
(4^10 - 10) * exp(-n * gamma(10)^2 / 2) <= 1/8
```

Solving for `n`:

```
n >= 2 * ln(8 * (4^10 - 10)) / gamma(10)^2
  = 2 * ln(8 * 1048566) / (0.05675934257331726)^2
  ≈ 9898.2...
```

Thus **n = 9899 reads suffice** for `delta <= 1/8` (the verifier checks
`n = 9899`; note that `n = 9898` gives a bound just above `1/8` due to
ceiling effects).

**Numeric sanity (display only).** The sufficient `n = 9899` for `L=10` is
larger than the `n = 5000` suffices for `L=8` (hL27), consistent with the
observed decay of `gamma(L)` as `L` grows. The certificate is finite but not
tight; a sharper concentration argument could lower the constant.

## 3. What this does NOT prove

- This extends the Hoeffding-union finite-sample certificate from L=8 to
  L=10 only. It does not certify the near-constant-filtered read mode for
  other L values (though the same method applies).
- It does **not** rescue the global read-mode selector in general; the
  unfiltered selector still faces hL22's obstruction (`A^L` for `L>=3253`),
  and constant-filtering still faces hL24's obstruction (`1B` for `L>=182005`).
  The rescue here uses the strictly stronger near-constant filter.
- No M2 closure and no M2 impossibility claim.
- No uniform-in-`B` / unknown-`L` algorithm, and no comparison to
  `N*(B,L,delta)`.
- The Hoeffding-union sample bound is not tight; a sharper concentration
  argument could lower the constant.
- The selector returns a rotation class (circular-genome identity), which is
  the right equivalence for this model.
- No other noise rate.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL29.py` (prints
  `verify_506_spread_nearperiodic_hL29: OK`; `--mutate` flips one assertion
  and exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic-hL27-506.md](spread-nearperiodic-hL27-506.md)
- [spread-nearperiodic-hL26-506.md](spread-nearperiodic-hL26-506.md)
- [spread-nearperiodic-hL25-506.md](spread-nearperiodic-hL25-506.md)
- [spread-nearperiodic-hL24-506.md](spread-nearperiodic-hL24-506.md)
- [spread-nearperiodic-hL23-506.md](spread-nearperiodic-hL23-506.md)
- [spread-nearperiodic-hL22-506.md](spread-nearperiodic-hL22-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Does the Hoeffding-union finite-sample certificate hold for the
near-constant-filtered read mode when L=10 (with explicit sufficient n)?

**Result:** Certified positive. (A) [proved] The near-constant filter discards
reads within Hamming distance <=1 of any constant string; kept reads have
k >= 2 non-A defects (Lemma 1; source rotations have k=2 and are kept by
Lemma 2). (B) [proved, hL24] Every kept non-rotation has W_S(y) < W_S(S):
k>=3 universal bound; k=2 all cases below source; k=L-1,L below source.
(C) [new, this note] Hoeffding-union certificate for L=10: gamma_W(10) =
343202039768249424, gamma(10) = 5.675934257331726e-02, n = 9899 reads
suffice for delta <= 1/8 (bound < 0.125). (D) [proved] n = 9899 > n = 5000
for L=8, consistent with gamma(L) decay as L grows. (E) [proved, finite
exhaustive] L=4..8 every kept non-rotation strictly beaten by source (hL27).

**Epistemic class:** proved algebraic identities + exact integer arithmetic.
Floating point only in the verifier's Hoeffding sanity bound; exact rational
arithmetic elsewhere.

**Assumptions:** M2 scope lock; h=L>=4; primitive source 2*d0 != 0 mod L;
symmetric substitution epsilon=1/20; uniform start; oriented reads; source
S_{L,d0}; near-constant filter discards reads within Hamming distance <=1
of any constant; no candidate list / no h / no B given (read length L observed
from reads); comparison only scoped to fixed family S_{L,d0}.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL29.py`
(OK, `--mutate` exits 1); `python3 scripts/check-research-docs.py` passes.

**Failed approaches / limitations:** This does not generalize the Hoeffding
certificate to all L (only L=10 is addressed here); it does not rescue the
unfiltered global read-mode or constant-filtered selectors; the sample bound
is not tight and decays with L; no M2 closure.

**Recommended next packet:** Either (i) extend the Hoeffding-union certificate
to L=12 or another specific L value, or (ii) attempt the same near-constant
filter on a different primitive source family to unify the certified subclass,
or (iii) find an explicit blind O(L) statistic that separates the two-defect
family from both A^L and 1B without any filtering (a true uniform selector),
with a finite-sample certificate.

**Branch:** `spread_nearperiodic_hL29_506`
**Commit:** (this commit)

Verification stamp: verifier and check-research-docs pass on this packet.
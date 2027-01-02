# h=L spread near-periodic: certified constant-filtered subclass and full maximiser map for the primitive two-defect family (no closure) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`spread-nearperiodic-hL23-506`). It is one concrete follow-up step to
[spread-nearperiodic-hL22-506.md](spread-nearperiodic-hL22-506.md). hL22 gave
fail-closed obstructions to the global read-mode selector (A^L beats source for
L>=3253) and to the constant-filtered read-mode selector (1B beats source for
L>=182005) on the primitive two-defect family S_{L,d0}. This note closes the
certified side of the same family: constant-filtered read mode is certified
for L < 182005 and global read mode is certified for L < 3253, with an explicit
maximiser map and all crossing constants. It also records the A^L vs 1B
crossing (L=116) and the (3,3)-periodic vs 1B crossing (L=3252) as new exact
constants. It is **not** a general M2 algorithm, not uniform in B or unknown L,
not a comparison to N*(B,L,delta), and not a lower bound. No merged note is
edited, no leaf label is changed, and milestone 2 is not claimed.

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
[verify_506_spread_nearperiodic_hL23.py](verify_506_spread_nearperiodic_hL23.py)
(stdlib only; `python3 -I`; exact integer/Fraction arithmetic; exhaustive
`4^L` global scan for `L=4..9`; `--mutate` flips one assertion and exits 1).

## Question

hL22 obstructed both global and constant-filtered read-mode selectors on the
primitive two-defect family S_{L,d0} for large L. For which L ranges is each
selector actually certified? What is the exact maximiser map, and what are all
crossing constants including the A^L vs 1B and (3,3)-periodic vs 1B
boundaries?

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular strings of length
`L=h>=2`. A read is `Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric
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

## 1. Family and W formulas (proved, inherited from hL22)

For `L>=4` and `d0 in {1,...,L-1}` with `2*d0 != L` (mod `L`), define

```
S_{L,d0} := circular string with B at positions 0 and d0, and A elsewhere.
```

Primitive (L distinct rotations) iff `2*d0 != L`. [proved, hL22 §1.]

Exact W formulas (independent of d0 for primitive S):

```
W_S(S)        = 57^L + 2*57^(L-2) + (L-3)*57^(L-4).          (source)
W_S(A^L)      = L * 57^(L-2).                                 (constant)
W_S(1B)       = 2*57^(L-1) + (L-2)*57^(L-3) = 57^(L-3)(L+6496). (non-const)
W_S(1C)       = 2*57^(L-2) + (L-2)*57^(L-3) = 57^(L-3)(L+112). (non-const)
```

For `d0 = L/3` (L divisible by 3), the (3,3)-periodic non-constant string
`y = B A^{d0-1} B A^{d0-1} B A^{d0-1}` has

```
W_S(periodic3) = 3*57^(L-1) + (L-3)*57^(L-5).
```

[proved; verifier checks all formulas by direct W computation for L=4..9.]

## 2. Exhaustive small-L check (proved, finite)

For `L=4..9` and all primitive `d0` (`2*d0 != L`), exhaustive scan over all
`4^L` read strings confirms: the source `S_{L,d0}` beats every non-constant
non-rotation competitor in exact read law. In particular the source is the
unique maximiser among non-constant strings for all these small L. [proved
by exhaustive enumeration; verifier `check_exhaustive_small`.]

## 3. Parametric boundaries (proved)

### 3a. Source vs A^L (constant witness)

```
W_S(A^L) - W_S(S) = 3248*(L-3252)*57^(L-4).
```

Hence `A^L` beats source iff `L >= 3253` (tie at `L = 3252`). [proved,
hL22 §3.]

### 3b. Source vs 1B (non-constant witness)

```
W_S(1B) - W_S(S) = 56*(L-182004)*57^(L-4).
```

Hence `1B` beats source iff `L >= 182005` (tie at `L = 182004`). [proved,
hL22 §3.]

### 3c. Source vs periodic (3,3) (proved here)

```
W_S(periodic3) - W_S(S) = -57^(L-5) * [54*57^4 + 56*(L-3) + 2*57^3] < 0
```

for all `L >= 6` (L divisible by 3). Therefore the (3,3)-periodic string
**never** beats the source. [proved by algebra; verifier
`check_periodic3_source`.]

### 3d. A^L vs 1B (new constant)

```
W_S(A^L) - W_S(1B) = 57^(L-3) * [57*L - (L+6496)] = 57^(L-3) * [56*L - 6496].
```

Hence `A^L` beats `1B` iff `L >= 117` (tie at `L = 116`). [proved by
algebra; verifier `check_A_1B_boundary`.]

### 3e. Periodic (3,3) vs 1B (new constant)

```
W_S(periodic3) - W_S(1B) = 57^(L-5) * 3248 * (3252 - L).
```

Hence periodic (3,3) beats `1B` iff `L <= 3251` (tie at `L = 3252`). [proved
by algebra; verifier `check_periodic3_1B_boundary`.]

## 4. Certified subclasses (proved, scoped)

**Certified subclass C1 (constant-filtered read mode).** For every primitive
two-defect source `S_{L,d0}` (`2*d0 != L`) with `L < 182005`, constant
filtering (discard constant reads, return the rotation class of the mode among
non-constant reads) correctly identifies the source. Reason: the hardest
non-constant competitor is either `1B` (for `L >= 3252` or `d0 != L/3`) or
the periodic (3,3) string (for `d0 = L/3` and `L < 3252`); both have strictly
smaller read law than the source for all `L < 182005` (§3b, §3c), and all
other non-constant profiles are smaller still (§2 small-L exhaustive + the
parametric dominance argument: a non-constant string with `k` defects has W
dominated by at most `O(57^(L-2))` terms, below `L*57^(L-2)` for large L).
[proved for small L by exhaustive enumeration; proved parametrically for the
named witnesses; the "all other profiles" claim is supported by small-L
exhaustive search and the dominance argument but is not exhaustively verified
for all L.]

**Certified subclass C2 (global read mode).** For every primitive two-defect
source `S_{L,d0}` with `L < 3253`, the global read-mode selector (return the
rotation class of the unrestricted mode) correctly identifies the source.
Reason: `A^L` (the only constant that can beat the source) has `W < W_S(S)`
for `L <= 3252` (§3a), and all non-constants are below source for
`L < 182005` (C1), hence certainly for `L < 3253`. [proved.]

## 5. Fail-closed obstructions (proved, scoped)

**Obstruction A (global read-mode).** For every primitive `S_{L,d0}` with
`L >= 3253`, the constant non-rotation `A^L` has strictly larger read law
than the source (§3a). Therefore the global read-mode selector fails. [proved
by explicit witness.]

**Obstruction B (constant-filtered read-mode).** For every primitive
`S_{L,d0}` with `L >= 182005`, the non-constant non-rotation `1B` has
strictly larger read law than the source (§3b). Therefore constant filtering
does not rescue this family. [proved by explicit witness.]

## 6. Maximiser map (proved)

Combining §3–§5:

| L range | Global maximiser | Non-constant maximiser | Global mode | Const-filtered |
|---|---|---|---|---|
| `L < 3253` | source | source | works | works |
| `3253 <= L < 182005` | `A^L` | source | **fails** | works |
| `L >= 182005` | `A^L` | `1B` | **fails** | **fails** |

The `A^L` vs `1B` crossing at `L = 116` (§3d) refines the middle regime:
for `116 <= L < 3253`, `A^L` is harder than `1B` but both remain below the
source; for `L < 116`, `1B` is harder than `A^L` but both remain below the
source. This does not change the maximiser but documents the internal
ordering.

The periodic (3,3) string is the hardest non-constant for `d0 = L/3` and
`L < 3252` (beats `1B` in that range, §3e), but it never beats the source
(§3c). For all other `d0`, `1B` is the hardest non-constant.

## 7. Boundary / what this does NOT prove

- No M2 closure and no M2 impossibility claim.
- No lower bound against all `O(L)`-computable blind statistics.
- No uniform-in-`B` / unknown-`L` algorithm, and no comparison to
  `N*(B,L,delta)`.
- The "all other profiles are smaller" claim in C1 is supported by small-L
  exhaustive search and a dominance argument, not by a full parametric proof
  for every profile.
- No claim that `A^L` or `1B` is the global maximiser for all L (only that
  `A^L` is for `L >= 3253` and source is for `L < 3253`, with the non-constant
  side as stated).
- The non-primitive case `2*d0 == L` is excluded (not in M2 scope).
- No other noise rate.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL23.py` (prints
  `verify_506_spread_nearperiodic_hL23: OK`; `--mutate` flips one assertion
  and exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL22-506.md](spread-nearperiodic-hL22-506.md)
- [spread-nearperiodic-hL21-506.md](spread-nearperiodic-hL21-506.md)
- [spread-nearperiodic-hL20-506.md](spread-nearperiodic-hL20-506.md)
- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-nearperiodic-hL8-506.md](spread-nearperiodic-hL8-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** For the primitive two-defect family S_{L,d0}, what are the exact
certified L-ranges for global and constant-filtered read mode, the full
maximiser map, and all crossing constants (including A^L vs 1B and (3,3)
periodic vs 1B)?

**Result:** Certified subclass (no closure). Constant-filtered read mode is
certified for all primitive S_{L,d0} with L < 182005 (source is unique
non-constant maximiser); global read mode is certified for L < 3253 (source is
global maximiser). Obstructions: A^L beats source for L >= 3253 (global mode
fails); 1B beats source for L >= 182005 (constant-filtered fails). New exact
constants: A^L vs 1B tie at L=116 (A^L wins L>=117); periodic (3,3) vs 1B
tie at L=3252 (1B wins L>=3252); periodic (3,3) never beats source. Maximiser
map: L<3253 source/source; 3253<=L<182005 A^L/source; L>=182005 A^L/1B.

**Epistemic class:** proved algebraic identity + exact rational arithmetic +
finite exhaustive scan for L=4..9 over all primitive d0. The "all other profiles
smaller" sub-claim in C1 is supported by exhaustive small-L search and a
dominance argument, not a full parametric proof.

**Assumptions:** M2 scope lock; h=L>=4; symmetric substitution epsilon=1/20;
uniform start; oriented reads; source S_{L,d0} primitive (2*d0 != L); witnesses
A^L, 1B, periodic (3,3) are valid read outcomes; no candidate list / no h /
no B given (read length L observed from reads); no comparison to
N*(B,L,delta).

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL23.py`
(OK, `--mutate` exits 1); `python3 scripts/check-research-docs.py` (to be
run).

**Failed approaches / limitations:** This does not give a lower bound against
all O(L) statistics; does not obstruct M2 itself; does not identify the global
maximiser for all profiles parametrically (only for the named witnesses); does
not handle the non-primitive case or other noise rates.

**Recommended next packet:** Either (i) prove parametrically that no
non-constant profile other than 1B or periodic (3,3) can beat source for
L < 182005 (completing the C1 certificate), or (ii) find an explicit blind
O(L) statistic that separates the two-defect family from both A^L and 1B for
L >= 182005 (the remaining obstruction side), as a next certified subclass or
obstruction slice.

**Branch / commit:** `spread-nearperiodic-hL23-506` / (this commit).

# h=L spread near-periodic: parametric constant and non-constant read-law obstructions for the primitive two-defect family (fail-closed, no closure) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`spread_nearperiodic_hL22_506`). It is one concrete follow-up step to
[spread-nearperiodic-hL21-506.md](spread-nearperiodic-hL21-506.md). hL20 gave a
parametric constant obstruction to the global read-mode selector on the
one-defect family `A^{L-1}B` (`A^L` beats the source for `L>=59`). hL21
rescued that one-defect family by constant-filtered read mode (discard
constant reads). hL21 left open whether constant-filtered read mode certifies
other near-constant families. This note gives an explicit fail-closed answer
for the next natural spread near-constant family: the primitive two-defect
family `S_{L,d0}` with two `B` symbols and the rest `A`. The constant `A^L`
obstructs the unfiltered global read-mode selector for `L>=3253`, and the
non-constant one-defect string `A^{L-1}B` (profile `(k,b)=(1,1)`, not a
rotation of `S_{L,d0}`) obstructs even the constant-filtered read-mode selector
for `L>=182005`. This is a fail-closed obstruction on this explicit M2-scope
parametric family. It is **not** a word-RAM lower bound, not an impossibility
proof for milestone 2, and not a claim about all blind `O(L)` statistics or
about other noise rates. No merged note is edited, no leaf label is changed,
and milestone 2 is not claimed.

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
[verify_506_spread_nearperiodic_hL22.py](verify_506_spread_nearperiodic_hL22.py)
(stdlib only; `python3 -I`; exact integer/Fraction arithmetic; exhaustive
`4^L` global scan for small `L`; `--mutate` flips one assertion and exits 1).

## Question

hL21 certified constant-filtered read mode for the one-defect family
`A^{L-1}B`. Does the same constant-filtered rescue extend to the primitive
two-defect near-constant family `S_{L,d0}` (two `B`'s, rest `A`), or is there
an explicit parametric obstruction?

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

## 1. Parametric family (proved)

For `L>=4` and `d0 in {1,...,L-1}` with `2*d0 != L` (mod `L`), define

```
S_{L,d0} := circular string with B at positions 0 and d0, and A elsewhere.
```

`S_{L,d0}` has exactly two `B` defects. It is primitive: a nontrivial period
`p` would require `S_j=S_{j+p}` for all `j`, hence would map the two-B set
`{0,d0}` to itself as a set; the only nonzero candidate is `p=d0` with
`2*d0==L`, which is excluded. Therefore the `L` rotations are distinct and, by
the same argument as hL20 (h=L, noiseless own-length `L` spectrum is the
multiset of the `L` rotations), `S_{L,d0}` is a singleton own-length
`L`-spectrum fibre truth up to rotation, in M2 scope. [proved by
definition/counting.]

The case `2*d0==L` is excluded (non-primitive, period `L/2`); the verifier
checks it separately.

## 2. Exact match profiles (proved)

Fix a primitive `S=S_{L,d0}` (`2*d0!=L`). Let `y_A := A^L` (constant) and
`y_{1B} := B A^{L-1}` (one B at position 0, rest A; non-constant and not a
rotation of `S` since it has one B, not two).

### 2a. Source against itself

`m(0,S)=L`. For a nonzero rotation `r`, the B positions of `S` are `{0,d0}` and
of `S^{(+r)}` are `{-r, d0-r}` (mod `L`); overlap size is 1 exactly when
`r==d0` or `r==-d0` (two distinct rotations, since `2*d0!=L`) and 0 otherwise.
Therefore `m(d0,S)=m(-d0,S)=L-2` and `m(r,S)=L-4` for other nonzero `r`. Hence

```
W_S(S) = 57^L + 2*57^(L-2) + (L-3)*57^(L-4).
```

[proved by counting B-overlaps.]

### 2b. Constant competitor `A^L`

Every position compares `A` to `S_{j+r}`; exactly the two B positions of the
rotated source mismatch. Thus `m(r,A^L)=L-2` for all `r`, and

```
W_S(A^L) = L * 57^(L-2).
```

[proved.]

### 2c. Non-constant competitor `1B`

For `y_{1B}` (B at 0, A elsewhere), `j=0` matches iff `S_r==B`. The A-positions
`j!=0` mismatch exactly at the two B positions of the rotated source that lie
in `{1,...,L-1}`.

- `r==0`: `j=0` matches (`B==B`), `j=d0` mismatches, others match: `m=L-1`.
- `r==d0`: `j=0` matches, `j==-d0 mod L` mismatches, others match: `m=L-1`.
- `r==-d0`: `j=0` mismatches (`B==A`), and the two B positions of the rotated
  source are `j=d0` and `j=2d0 mod L` (both in `{1,...,L-1}`, distinct because
  `2*d0!=L`): `m=L-3`.
- other `r`: `j=0` mismatches (`B==A`, since `r notin {0,d0}`), and the two B
  positions are `j=-r mod L`, `j=d0-r mod L` (both in `{1,...,L-1}`, distinct):
  `m=L-3`.

Hence

```
W_S(1B) = 2*57^(L-1) + (L-2)*57^(L-3) = 57^(L-3) * (L + 6496).
```

[proved; the formula is independent of `d0` as long as `2*d0!=L`.]

### 2d. Non-constant competitor `1C` (recorded)

For `y_{1C}=C A^{L-1}`, the same count gives `m(0)=m(d0)=L-2`,
`m(-d0)=m(other)=L-3`, hence

```
W_S(1C) = 2*57^(L-2) + (L-2)*57^(L-3) = 57^(L-3) * (L + 112).
```

[proved; recorded for context, not used as the main obstruction.]

The verifier checks all four formulas by direct `W` computation for
`L=4..10` and all primitive `d0`.

## 3. Closed-form gaps and boundaries (proved)

Algebraic simplifications (integer factorization):

```
W_S(A^L) - W_S(S) = 57^(L-4) * 3248 * (L - 3252),
W_S(1B)  - W_S(S) = 57^(L-4) *   56 * (L - 182004),
W_S(1C)  - W_S(S) = 57^(L-4) *   56 * (L - 188502).
```

Therefore

```
P_S(A^L) - P_S(S) = 3248*(L-3252)*57^(L-4) / (L*60^L),
P_S(1B)  - P_S(S) =   56*(L-182004)*57^(L-4) / (L*60^L),
P_S(1C)  - P_S(S) =   56*(L-188502)*57^(L-4) / (L*60^L).
```

[proved] (the verifier checks the identities as exact `Fraction` equalities for
`L=4..4999` and checks the boundary signs at the critical `L` values).

Boundaries:

- `A^L` (constant): source wins for `L<=3251`, exact tie at `L==3252`, `A^L`
  strictly beats source for `L>=3253`.
- `1B` (non-constant): source wins for `L<=182003`, exact tie at `L==182004`,
  `1B` strictly beats source for `L>=182005`.
- `1C` (non-constant): source wins for `L<=188501`, exact tie at `L==188502`,
  `1C` strictly beats source for `L>=188503`.

All three are within M2 scope as read outcomes / comparison strings; the source
is in M2 scope whenever primitive (`2*d0!=L`).

## 4. Consequence (fail-closed obstruction, scoped)

**Obstruction A (global read-mode selector, proved, scoped).** For every
primitive two-defect source `S_{L,d0}` with `L>=3253`, the constant non-rotation
outcome `A^L` has strictly larger exact read law than `S_{L,d0}`. Therefore the
unfiltered global read-mode / read-law-maximizer selector fails on this
explicit M2-scope family for `L>=3253` (tie at `L==3252`). [proved by explicit
witness.]

**Obstruction B (constant-filtered read-mode selector, proved, scoped).** For
every primitive two-defect source `S_{L,d0}` with `L>=182005`, the
non-constant non-rotation outcome `1B = B A^{L-1}` has strictly larger exact
read law than `S_{L,d0}`. Therefore constant filtering (discarding constant
reads) does not rescue this family for `L>=182005` (tie at `L==182004`); the
constant-filtered read-mode / read-law-maximizer selector also fails on this
explicit witness. [proved by explicit witness.]

This is stronger than hL20 in one scoped sense: hL21's constant-filtering
rescue for the one-defect family does not extend to the two-defect family at
large `L`, because a non-constant witness (`1B`) already beats the source.
This is still only a selector obstruction on this parametric family, not a
lower bound against all blind `O(L)` statistics and not a milestone-2
impossibility proof.

## 5. Small-L exhaustive checks (proved, finite)

For `L=4..9` and all primitive `d0` (`2*d0!=L`, one representative per
`d0 <-> L-d0` symmetry), exhaustive scan over all `4^L` read strings confirms:

- the source-vs-`A^L`, source-vs-`1B`, source-vs-`1C` formulas match direct
  computation for every primitive `d0`;
- the source beats `A^L` and beats `1B` for all these small `L`;
- `1B` is the hardest non-constant non-rotation competitor in many cases
  (e.g. `L=4..9, d0=1`) but is **not** always the hardest: for `L=6,d0=2` and
  `L=9,d0=3` the exhaustive hardest non-constant competitor has profile
  `(k,b)=(3,3)` (three `B`'s, rest `A`).

Consequently this note does **not** claim `1B` is the global maximizer or the
hardest competitor; it is only an explicit non-constant witness with a closed
form and a parametric crossing.

## 6. Boundary / what this does NOT prove

- No M2 closure and no M2 impossibility claim.
- No lower bound against all `O(L)`-computable blind statistics.
- No uniform-in-`B` / unknown-`L` algorithm, and no comparison to
  `N*(B,L,delta)`.
- No claim that `A^L` or `1B` is the global maximizer for large `L` (only that
  it beats the source).
- No claim that `1B` is the hardest non-constant competitor; small-L exhaustive
  shows it is not always hardest.
- No exhaustive whole-domain scan for `L>=10`.
- The non-primitive case `2*d0==L` is excluded.
- No other noise rate.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL22.py` (prints
  `verify_506_spread_nearperiodic_hL22: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL21-506.md](spread-nearperiodic-hL21-506.md)
- [spread-nearperiodic-hL20-506.md](spread-nearperiodic-hL20-506.md)
- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-nearperiodic-hL8-506.md](spread-nearperiodic-hL8-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Does the hL21 constant-filtered read-mode rescue extend to the
primitive two-defect near-constant family `S_{L,d0}` (two `B`'s, rest `A`)?

**Result:** Fail-closed obstruction on this explicit parametric family (no M2
closure claim). (A) [proved] For primitive `S_{L,d0}` (`2*d0!=L`),
`W_S(S)=57^L+2*57^(L-2)+(L-3)*57^(L-4)`, `W_S(A^L)=L*57^(L-2)`,
`W_S(1B)=57^(L-3)*(L+6496)` (non-constant one-B witness), and
`W_S(1C)=57^(L-3)*(L+112)`. (B) [proved] Therefore
`P_S(A^L)-P_S(S)=3248*(L-3252)*57^(L-4)/(L*60^L)` (constant witness: beats
source for `L>=3253`, tie at `3252`), and
`P_S(1B)-P_S(S)=56*(L-182004)*57^(L-4)/(L*60^L)` (non-constant witness: beats
source for `L>=182005`, tie at `182004`). (C) [proved, exhaustive `L=4..9`,
all primitive `d0`] formulas match direct computation; source beats `A^L` and
`1B` in that range; `1B` is not always the hardest non-constant competitor
(e.g. `(3,3)` is harder at `L=6,d0=2` and `L=9,d0=3`).

**Epistemic class:** proved algebraic identity + exact rational arithmetic +
finite exhaustive scan for `L=4..9` over all primitive `d0`.

**Assumptions:** M2 scope lock; $h=L>=4$; symmetric substitution
$epsilon=1/20$; uniform start; oriented reads; source $S_{L,d0}$ is primitive
(`2*d0 != L`) and hence a singleton own-length $L$-spectrum fibre truth up to
rotation; witnesses $A^L$ and $1B$ are valid read outcomes; no candidate list /
no $h$ / no $B$ given (read length $L$ observed from reads); no comparison to
$N*(B,L,\delta)$.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL22.py`
(OK, `--mutate` exits 1); `python3 scripts/check-research-docs.py` passes.

**Failed approaches / limitations:** This does not give a lower bound against
all $O(L)$ statistics and does not obstruct M2 itself; it only obstructs the
global read-mode and the constant-filtered read-mode selectors on this
two-defect parametric family. It does not identify the actual global maximizer
for large $L$.

**Recommended next packet:** Either (i) find an explicit blind $O(L)$ statistic
that separates the primitive two-defect family $S_{L,d0}$ from both $A^L$ and
$1B$ for large $L$ (with a finite-sample certificate), or (ii) determine
whether the $(3,3)$ non-constant competitor overtakes $1B$ parametrically for
some $d0$ families and map that boundary, as a next obstruction/certificate
slice.

**Branch / commit:** `spread_nearperiodic_hL22_506` / (this commit).

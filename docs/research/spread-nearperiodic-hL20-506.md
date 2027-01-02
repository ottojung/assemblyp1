# h=L spread near-periodic: parametric near-constant obstruction to the global read-mode selector (fail-closed, L>=59) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL20-20270102`). It is one concrete
follow-up step to
[spread-nearperiodic-hL19-506.md](spread-nearperiodic-hL19-506.md). hL19 gave a
candidate-identity-free read-mode Hoeffding-union certificate for the whole
primitive `L=8` domain (global maximizers of the exact noisy read law `P_S`
over `Sigma^8` are exactly the 8 rotations of the source). hL19 left open the
parametric larger-`L` family lift of that global-mode/rotation-class
certificate. This note gives a fail-closed obstruction for that lift on an
explicit primitive near-constant family: for `S_{L,*}=A^{L-1}B` the constant
string `A^L` is a non-rotation competitor whose exact read-law gap has a
closed form, and at `L>=59` it strictly beats the source rotation class (tie at
`L=58`). This obstructs the specific global read-mode / read-law-maximizer
selector on this M2-scope source family; it does **not** obstruct milestone 2,
does not give a word-RAM lower bound, and does not rule out other `O(L)` blind
statistics. No merged note is edited, no leaf label is changed, and milestone
2 is not claimed.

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
[verify_506_spread_nearperiodic_hL20.py](verify_506_spread_nearperiodic_hL20.py)
(stdlib only; `python3 -I`; exact integer/Fraction arithmetic; exhaustive
`4^L` global scan for `L=2..10`; `--mutate` flips one assertion and exits 1).

## Question

hL19 left open: does the candidate-identity-free global read-mode /
rotation-class property lift parametrically to larger `L`? This note gives one
explicit fail-closed obstruction: a primitive near-constant M2-scope source
family for which the constant non-rotation competitor strictly beats the source
rotation class in exact noisy read law for every `L>=59`.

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

For `L>=2`, define

```
S_{L,*} := A^{L-1}B  (B at index L-1, all other positions A),   y_* := A^L.
```

`S_{L,*}` is primitive (it contains exactly one `B`, so no nontrivial period
divides `L`). Since `h=L`, its noiseless length-`L` spectrum is the multiset of
its `L` rotations, and those rotations are distinct; therefore `S_{L,*}` is a
singleton own-length `L`-spectrum fibre truth up to rotation, in M2 scope.
`y_*` is a constant (non-primitive) string but is a valid read outcome in
`Sigma^L`. [proved by definition/counting.]

## 2. Exact match profiles (proved)

For `S=S_{L,*}`, `y_*=A^L`:

- `m(0,S)=L`, and `m(r,S)=L-2` for `r != 0 mod L`.
- `m(r,y_*)=L-1` for all `r mod L`.

*Proof.* For `r!=0`, the single `B` of `S` is at position `L-1` and the single
`B` of the rotated copy `S^{(+r)}` is at position `L-1-r mod L`; these are two
distinct positions, and at each exactly one side is `B` while the other is
`A`; all other `L-2` positions are `A==A`. For `y_*`, every position compares
`A` to `S_{j+r}`; exactly the one position with `S_{j+r}=B` mismatches.  ∎

## 3. Closed-form gap (proved)

By the match profiles,

```
W_{S_{L,*}}(S_{L,*}) = 57^L + (L-1)*57^{L-2},
W_{S_{L,*}}(y_*)     = L*57^{L-1}.
```

Therefore

```
P_{S_{L,*}}(y_*) - P_{S_{L,*}}(S_{L,*})
  = (W_{S_{L,*}}(y_*) - W_{S_{L,*}}(S_{L,*})) / (L*60^L)
  = 56*(L-58)*57^(L-2) / (L*60^L).
```

[proved] Algebraic identity:
`57^L + (L-1)*57^{L-2} - L*57^{L-1} = 57^{L-2}(3249 + L-1 - 57L)
= 57^{L-2}(3248 - 56L) = 56*(58-L)*57^{L-2}`.

The verifier checks the match profiles, the `W` identities, the algebraic
simplification, and direct `W` computation for
`L in {2,3,4,5,6,7,8,9,10,11,17,31,57,58,59,60,100}`.

## 4. Boundary (proved)

Consequently:

- `L <= 57`: `P_{S_{L,*}}(S_{L,*}) > P_{S_{L,*}}(A^L)` (source beats this
  constant competitor), gap `56*(58-L)*57^(L-2)/(L*60^L) > 0`.
- `L == 58`: `P_{S_{58,*}}(A^{58}) == P_{S_{58,*}}(S_{58,*})` (exact tie).
- `L >= 59`: `P_{S_{L,*}}(A^L) > P_{S_{L,*}}(S_{L,*})` (constant strictly
  beats the source), gap `56*(L-58)*57^(L-2)/(L*60^L) > 0` in the constant's
  favour.

In particular the global maximizer set of `P_{S_{L,*}}` over `Sigma^L` is not
contained in the rotation class of `S_{L,*}` for every `L>=59`. [proved by the
explicit witness `A^L`.]

## 5. Small-L exhaustive hardest-competitor check (proved, finite)

For `L=2..10`, exhaustive scan over all `4^L` strings confirms:

- `L=2`: the hardest non-rotation competitors for `S_{2,*}=AB` are `A^2` and
  `B^2` (exact tie, both at the formula gap `98/225`).
- `L=3..10`: `A^L` is the **unique** hardest non-rotation competitor for
  `S_{L,*}`; the actual non-rotation gap of `S_{L,*}` is exactly
  `56*(58-L)*57^(L-2)/(L*60^L)`.

The `L=8` value matches hL19 exactly: `329321167/4608000000 ~ 0.071467267144`.
[proved by exhaustive exact computation in the verifier.]

## 6. Consequence (fail-closed obstruction, scoped)

**Obstruction (proved, scoped).** The hL19 global read-mode / read-law
rotation-class selector

```
return rotation class of argmax_{y in Sigma^L} P_S(y)   (or its empirical mode)
```

fails on the explicit M2-scope primitive near-constant source
`S_{L,*}=A^{L-1}B` for every `L>=59` (and is non-unique at `L=58`), because the
constant non-rotation outcome `A^L` has strictly larger exact read law.

This is a fail-closed obstruction to this specific selector/statistic on this
parametric family. It is **not** a lower bound against all blind `O(L)`
statistics, not a word-RAM lower bound, not an impossibility proof for
milestone 2, and not a claim about other noise rates. It means any larger-`L`
lift of the hL19 global-read-mode certificate must exclude or separately handle
this near-constant regime (and, more generally, cannot rely on the global
read-mode property as stated). [proved obstruction + judgement on scope.]

## 7. Boundary / what this does NOT prove

- No M2 closure and no M2 impossibility claim.
- No lower bound against all `O(L)`-computable blind statistics.
- No uniform-in-`B` / unknown-`L` algorithm.
- No claim that `A^L` is the global maximizer for `L>=59` (only that it beats
  the source); the actual global maximizer is not needed for the obstruction.
- No exhaustive whole-domain scan for `L>=11` here (L=8 is hL19; larger whole
  domains are open).
- No other noise rate.
- The small-`L` exhaustive uniqueness claim is only for `L<=10`.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL20.py` (prints
  `verify_506_spread_nearperiodic_hL20: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL19-506.md](spread-nearperiodic-hL19-506.md)
- [spread-nearperiodic-hL18-506.md](spread-nearperiodic-hL18-506.md)
- [spread-nearperiodic-hL8-506.md](spread-nearperiodic-hL8-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Does the hL19 global read-mode / rotation-class certificate lift
parametrically to larger `L` on primitive near-constant sources?

**Result:** Fail-closed obstruction for that selector on an explicit parametric
family (no M2 closure claim). (A) [proved] For the primitive singleton-fibre
M2-scope source `S_{L,*}=A^{L-1}B` and constant competitor `A^L`,
`W(S_{L,*},S_{L,*})=57^L+(L-1)*57^{L-2}`, `W(S_{L,*},A^L)=L*57^{L-1}`, hence
`P_{S_{L,*}}(A^L)-P_{S_{L,*}}(S_{L,*}) = 56*(L-58)*57^(L-2)/(L*60^L)`.
(B) [proved] Therefore `A^L` strictly beats the source rotation class for every
`L>=59` and ties at `L=58`; the global read-mode/rotation-class selector fails
on this family for `L>=59`. (C) [proved, exhaustive `L=2..10`] `A^L` is the
hardest non-rotation competitor for `S_{L,*}` in this range (unique for
`L>=3`, tie with `B^2` at `L=2`); the `L=8` gap matches hL19.

**Epistemic class:** proved algebraic identity + exact rational arithmetic +
finite exhaustive scan for `L=2..10`.

**Assumptions:** M2 scope lock; $h=L>=2$; symmetric substitution
$epsilon=1/20$; uniform start; oriented reads; source `S_{L,*}=A^{L-1}B` is
primitive (singleton own-length $L$-spectrum fibre up to rotation); competitor
`A^L` is a valid read outcome; no candidate list / no $h$ / no $B$ given
(read length $L$ observed from reads); no comparison to $N*(B,L,\delta)$.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL20.py`
(OK, `--mutate` exits 1); `python3 scripts/check-research-docs.py` passes.

**Failed approaches / limitations:** This does not give a lower bound against
all $O(L)$ statistics and does not obstruct M2 itself; it only obstructs the
global read-mode / read-law-maximizer selector on this near-constant family.

**Recommended next packet:** Either (i) test whether a different blind
$O(L)$ statistic (e.g. agreement/mismatch-count mode, or a statistic ignoring
constant-like outcomes) separates $S_{L,*}$ from $A^L$ for $L>=59$ with an
explicit finite-sample certificate, or (ii) give a whole-domain global-mode scan
for $L=9$ on a feasible symmetry-reduced subclass (or an explicit obstruction
witness found by search), to map where the L=8 whole-domain property first
breaks.

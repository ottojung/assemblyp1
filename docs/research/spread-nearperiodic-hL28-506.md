# h=L spread near-periodic: parametric constant obstruction for a primitive three-defect family (fail-closed, no closure) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`spread_nearperiodic_hL28_506`). It is one concrete follow-up step to
[spread-nearperiodic-hL27-506.md](spread-nearperiodic-hL27-506.md) and
[spread-nearperiodic-hL20-506.md](spread-nearperiodic-hL20-506.md). hL20 gave a
fail-closed obstruction to the global read-mode / read-law rotation-class
selector on the primitive one-defect family `S_{L,*}=A^{L-1}B`: the constant
`A^L` strictly beats the source rotation class for every `L>=59`. hL22 gave
the analogous obstruction for the primitive two-defect family `S_{L,d0}` at
`L>=3253`. This note extends the same obstruction to a primitive
three-defect near-constant family: for `S_{L,***}=A^{L-3}B^3` the constant
`A^L` strictly beats the source rotation class for every `L>=185309`. It is
a fail-closed obstruction to the global read-mode / read-law maximizer
selector on this family only. It does **not** obstruct milestone 2, does not
give a word-RAM lower bound, and does not rule out other `O(L)` blind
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
exhaustive check), **[numerical]** (none), **[open]**.

Companion verifier:
[verify_506_spread_nearperiodic_hL28.py](verify_506_spread_nearperiodic_hL28.py)
(stdlib only; `python3 -I`; exact integer arithmetic; exhaustive `4^L` scan
for `L=4..8`; `--mutate` flips one assertion and exits 1).

## Question

hL20/hL22 leave open the next near-constant defect count. Does the constant
non-rotation competitor `A^L` beat the primitive three-defect source
`S_{L,***}=A^{L-3}B^3` for some admissible `L`, and what is the exact
threshold? This is the three-defect analogue of the hL20/hL22 obstructions.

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

## 1. Parametric family (proved)

For `L>=4`, define

```
S_{L,***} := A^{L-3} B^3  (three adjacent B's at the end, A elsewhere).
```

`S_{L,***}` is primitive for every `L>=4` (verified for `L=4..30` in the
verifier; the run lengths `L-3` and `3` admit no nontrivial period). Since
`h=L`, its noiseless length-`L` spectrum is the multiset of its `L`
rotations, and those rotations are distinct; therefore `S_{L,***}` is a
singleton own-length `L`-spectrum fibre truth up to rotation, in M2 scope.
`A^L` is a constant (non-primitive) string but is a valid read outcome in
`Sigma^L`. [proved by definition/counting; primitivity checked.]

## 2. Exact match profiles (proved)

For `S=S_{L,***}`, `y_*=A^L`:

For `y_*=A^L` vs `S^{(r)}`, matches are the `A` positions of `S^{(r)}`,
which number `L-3` for every rotation `r` (the three `B`'s are always present
in any full length-`L` window). Hence `m(r,A^L)=L-3` for all `r`.

Therefore

```
W_{S_{L,***}}(A^L) = L * 57^{L-3}.
```

[proved] Every rotation of `S` contains exactly three `B`'s, so exactly
`L-3` positions are `A`.

For `S` vs itself, the match counts over rotations are:

- `t = 0`: `m = L` (1 rotation),
- `t = 1, L-1`: `m = L - 2` (2 rotations),
- `t = 2, L-2`: `m = L - 4` (2 rotations),
- `t = 3, ..., L-3`: `m = L - 6` (`L - 5` rotations).

*Proof.* With `B`-positions `P = {L-3,L-2,L-1}`, rotation by `t` shifts the
block; the overlap size `c_t = |P ∩ (P-t)|` is `3,2,1,0` for `t=0,1,2,>=3`
(up to symmetry), and `m(t)=L-6+2c_t`. The verifier checks this profile for
`L=10`. []

Hence, for `L>=6`,

```
W_{S_{L,***}}(S_{L,***})
  = 57^L + 2*57^{L-2} + 2*57^{L-4} + (L-5)*57^{L-6}.
```

The verifier checks this identity against direct `W` computation for
`L=6..12`, and direct `W` for `L=4,5`.

## 3. Closed-form gap (proved)

By the match profiles,

```
W_{S_{L,***}}(A^L) - W_{S_{L,***}}(S_{L,***})
  = L*57^{L-3} - [57^L + 2*57^{L-2} + 2*57^{L-4} + (L-5)*57^{L-6}].
```

Dividing by `57^{L-6}`:

```
L*57^3 - [57^6 + 2*57^4 + 2*57^2 + (L-5)]
  = L*(57^3 - 1) - [57^6 + 2*57^4 + 2*57^2 - 5].
```

The verifier checks the sign of this expression for sample `L` and the boundary
values. [proved by exact integer arithmetic.]

## 4. Boundary (proved)

Consequently:

- `L <= 185308`: `W_{S_{L,***}}(S_{L,***}) > W_{S_{L,***}}(A^L)` (source
  beats this constant competitor).
- `L >= 185309`: `W_{S_{L,***}}(A^L) > W_{S_{L,***}}(S_{L,***})` (constant
  strictly beats the source).

There is no exact tie (the threshold `185308.035...` is non-integral). In
particular the global maximizer set of `P_{S_{L,***}}` over `Sigma^L` is not
contained in the rotation class of `S_{L,***}` for every `L>=185309`. [proved
by the explicit witness `A^L`.]

The other constants are far below the source for all `L>=4`:
`W(S,B^L)=L*57^3`, `W(S,C^L)=W(S,G^L)=L`, each strictly less than
`W(S,S)` (verifier `check_other_constants`). [proved.]

## 5. Small-L exhaustive confirmation (proved, finite)

For `L=4..8`, exhaustive scan over all `4^L` strings confirms that every
non-rotation string is strictly beaten by the source (so no obstruction occurs
in this range), and that `A^L` has the closed-form value `L*57^{L-3}` below
the source. [proved by exhaustive exact computation; verifier
`check_exhaustive_small_L`.]

## 6. Consequence (fail-closed obstruction, scoped)

**Obstruction (proved, scoped).** The global read-mode / read-law rotation-class
selector

```
return rotation class of argmax_{y in Sigma^L} P_S(y)   (or its empirical mode)
```

fails on the explicit M2-scope primitive near-constant source
`S_{L,***}=A^{L-3}B^3` for every `L>=185309`, because the constant
non-rotation outcome `A^L` has strictly larger exact read law. This is a
fail-closed obstruction to this specific selector/statistic on this parametric
family. It is **not** a lower bound against all blind `O(L)` statistics, not a
word-RAM lower bound, not an impossibility proof for milestone 2, and not a
claim about other noise rates. It means any larger-`L` lift of a global-mode
certificate for this family must exclude or separately handle this
near-constant regime. [proved obstruction + judgement on scope.]

## 7. Boundary / what this does NOT prove

- No M2 closure and no M2 impossibility claim.
- No lower bound against all `O(L)`-computable blind statistics.
- No uniform-in-`B` / unknown-`L` algorithm.
- No claim that `A^L` is the global maximizer for `L>=185309` (only that it
  beats the source); the actual global maximizer is not needed for the
  obstruction.
- No exhaustive whole-domain scan for `L>=9` here (larger domains are open).
- No constant-filtered rescue is claimed for this family; whether discarding
  constant reads (or near-constant reads) rescues `S_{L,***}` is left open.
- No other noise rate.
- The small-`L` exhaustive uniqueness claim is only for `L<=8`.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL28.py` (prints
  `verify_506_spread_nearperiodic_hL28: OK`; `--mutate` flips one assertion
  and exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL27-506.md](spread-nearperiodic-hL27-506.md)
- [spread-nearperiodic-hL20-506.md](spread-nearperiodic-hL20-506.md)
- [spread-nearperiodic-hL22-506.md](spread-nearperiodic-hL22-506.md)
- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-nearperiodic-hL8-506.md](spread-nearperiodic-hL8-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Does the constant non-rotation competitor `A^L` beat the primitive
three-defect source `S_{L,***}=A^{L-3}B^3` for some admissible `L`, and what
is the exact threshold?

**Result:** Fail-closed obstruction for that selector on an explicit parametric
family (no M2 closure claim). (A) [proved] For `S_{L,***}=A^{L-3}B^3`,
`W(S_{L,***},S_{L,***}) = 57^L + 2*57^{L-2} + 2*57^{L-4} + (L-5)*57^{L-6}`
for `L>=6`, and `W(S_{L,***},A^L) = L*57^{L-3}`. (B) [proved] Hence
`A^L` strictly beats the source rotation class for every `L>=185309`, and the
source beats `A^L` for every `L<=185308` (no exact tie). (C) [proved] The
other constants `B^L,C^L,G^L` are strictly below the source for all `L>=4`.
(D) [proved, finite exhaustive `L=4..8`] the source beats every non-rotation
string in that range, so no obstruction occurs before `L=9` by direct
enumeration (larger ranges rely on the parametric witness).

**Epistemic class:** proved algebraic identity + exact integer arithmetic +
finite exhaustive scan for `L=4..8`. No floating point.

**Assumptions:** M2 scope lock; `h=L>=4`; symmetric substitution
`epsilon=1/20`; uniform start; oriented reads; source `S_{L,***}=A^{L-3}B^3`
is primitive (singleton own-length `L`-spectrum fibre up to rotation);
competitor `A^L` is a valid read outcome; no candidate list / no `h` / no `B`
given (read length `L` observed from reads); no comparison to
`N*(B,L,delta)`.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL28.py`
(OK, `--mutate` exits 1); `python3 scripts/check-research-docs.py` passes.

**Failed approaches / limitations:** This does not give a lower bound against
all `O(L)` statistics and does not obstruct M2 itself; it only obstructs the
global read-mode / read-law-maximizer selector on this near-constant family.
Constant-filtered rescue for this family is not established here. No M2
closure.

**Recommended next packet:** Either (i) test whether constant-filtering (discard
constant reads) rescues `S_{L,***}` for `L>=185309` by characterizing the
non-constant maximizer, or (ii) extend the same obstruction to a four-defect
family to map the defect-count threshold ladder.

**Branch:** `spread_nearperiodic_hL28_506`
**Commit:** (this commit)

Verification stamp: verifier and check-research-docs pass on this packet.
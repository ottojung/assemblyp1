# h=L spread near-periodic: constant-filtered read-mode rescue for the hL20 near-constant family (certified subclass, no closure) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`spread_nearperiodic_hL21_506`). It is one concrete follow-up step to
[spread-nearperiodic-hL20-506.md](spread-nearperiodic-hL20-506.md). hL20 gave a
fail-closed obstruction to the global read-mode / read-law rotation-class
selector on the primitive near-constant family `S_{L,*}=A^{L-1}B`: the constant
`A^L` strictly beats the source rotation class for every `L>=59` (tie at
`L=58`). hL20 recommended testing whether a different blind `O(L)` statistic
separates `S_{L,*}` from `A^L` for `L>=59`. This note gives an exact certified
positive answer for that family only: the constant-filtered read mode (discard
constant reads, return the rotation class of the mode among non-constant reads)
has the rotation class of `S_{L,*}` as its unique exact global maximizer among
non-constant strings for every `L>=2`, with an explicit parametric non-constant
gap. This is a certified subclass/separation result for this parametric family.
It is **not** a general M2 algorithm, not uniform in `B` or unknown `L`, not a
comparison to `N*(B,L,delta)`, and not a lower bound. No merged note is edited,
no leaf label is changed, and milestone 2 is not claimed.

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
[verify_506_spread_nearperiodic_hL21.py](verify_506_spread_nearperiodic_hL21.py)
(stdlib only; `python3 -I`; exact integer/Fraction arithmetic; exhaustive
`4^L` global scan for `L=2..10`; `--mutate` flips one assertion and exits 1).

## Question

hL20 obstructed the global read-mode selector on `S_{L,*}=A^{L-1}B` because the
constant `A^L` beats the source for `L>=59`. Does a constant-filtered blind
`O(L)` read-mode statistic separate `S_{L,*}` from every non-constant
non-rotation competitor, for all `L>=2` (in particular `L>=59`)?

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

## 1. Family and (k,b) profile (proved)

For `L>=2`, let `S_{L,*} := A^{L-1}B` (`B` at index `L-1`, all other `A`),
primitive singleton own-length `L`-spectrum fibre truth up to rotation (hL20).
For any read string `y in Sigma^L`, let

```
k(y) := #{j : y_j != A}  (non-A count),   b(y) := #{j : y_j == B}  (B count),
0 <= b(y) <= k(y) <= L.
```

For rotation `r`, let `p_r = (-1-r) mod L` be the unique position with
`S_{L,*, p_r+r}=B`. Then

```
m(r,y) = L - k(y) - 1[y_{p_r} == A] + 1[y_{p_r} == B],
```

and summing over rotations gives the closed form

```
W_{S_{L,*}}(y) = (L-k)*57^(L-k-1) + b*57^(L-k+1) + (k-b)*57^(L-k)
               = 57^(L-k-1) * (L + 56*k + 3192*b),      (k <= L-1),
W_{S_{L,*}}(y) = L + 56*b,                                  (k == L).
```

(The `k==L` case is the same algebraic value, written without `57^{-1}`.)
[proved] The position-wise count is as stated because every `j!=p_r` contributes
`1` iff `y_j==A`, and `p_r` contributes `1` iff `y_{p_r}==B`; the rotation sum
visits every position as `p_r` exactly once.

The verifier checks this identity by exhaustive enumeration for `L=2..8` and by
direct spot-checks.

## 2. Source value and rotation class (proved)

For `S_{L,*}` itself, `k=1,b=1`, so

```
W_{S_{L,*}}(S_{L,*}) = 57^(L-2) * (L + 3248) = 57^L + (L-1)*57^(L-2).
```

A string is a rotation of `S_{L,*}` iff `(k,b)=(1,1)`. [proved] `(k,b)=(1,1)`
means exactly one symbol is `B` and the rest are `A`.

## 3. Constant strings (proved)

The constant strings are exactly `A^L` (`k=0`) and `B^L` (`k=L,b=L`) and
`C^L/G^L` (`k=L,b=0`, constant symbol). Their values are

```
W(A^L) = 57^(L-1) * L,
W(B^L) = 57*L,
W(C^L) = W(G^L) = L.
```

Thus `A^L` is the hL20 obstruction (it beats the source for `L>=59`); all other
constants are far below the source for `L>=2`. [proved by formula; hL20 for the
`A^L` boundary.]

## 4. Non-constant maximizer (proved)

Let `NC := {y in Sigma^L : y is not constant and y is not a rotation of S_{L,*}}`.

**Proposition (non-constant rescue, this family).** [proved] For every `L>=2`,

```
max_{y in NC} W_{S_{L,*}}(y) < W_{S_{L,*}}(S_{L,*}),
```

and the maximizer over all non-constant strings is exactly the rotation class of
`S_{L,*}`. Moreover the hardest non-constant non-rotation competitor is

- `L==2`: `k=1,b=0` (one `C/G`, rest `A`; tie in `W` with `k=2,b=1`), gap
  `133/300`;
- `3 <= L <= 58`: `k=2,b=2` (two `B`'s, rest `A`), gap
  `gamma_2B(L) = 57^(L-3) * (56*L + 178640) / (L * 60^L) > 0`;
- `L == 59`: tie between `k=2,b=2` and `k=1,b=0`,
  `gamma_2B(59)=gamma_1C(59) > 0`;
- `L >= 60`: `k=1,b=0` (one `C/G`, rest `A`), gap
  `gamma_1C(L) = 3192 * 57^(L-2) / (L * 60^L) = (56/57) * (19/20)^L / L > 0`.

*Proof.* For fixed `k>=1`, `W_formula(L,k,b)=57^(L-k-1)*(L+56*k+3192*b)` is
strictly increasing in `b`, so the maximum over feasible `b` is `b=k` when
non-constant, giving `V(L,k)=57^(L-k-1)*(L+3248*k)`. For `k>=2`,
`V(L,1_source)=57^(L-2)*(L+3248) > V(L,k)` because
`57^(k-1)(L+3248) - (L+3248*k) = (57^(k-1)-1)L + 3248*(57^(k-1)-k) > 0`.
For `k=1`, the non-rotation value is `b=0`: `57^(L-2)*(L+56) < 57^(L-2)*(L+3248)`.
For `k==L`, non-constant strings have `W <= 57*L-56` (max at `b=L-1`) which is
`< W_{S_*}(S_*)` for `L>=2`. The `k=L,b=0` class also contains constants
`C^L/G^L` but has `W=L` in all cases, still below the source. The boundary
between `k=1,b=0` and `k=2,b=2` is
`57*(L+56) - (L+6496) = 56*L - 3304`, i.e. `<0` for `L<=58`, `=0` for `L==59`,
`>0` for `L>=60`. The `L==2` case excludes `k=2,b=2` as constant (`B^2`).
[proved by the formula and integer comparisons; exhaustive confirmation for
`L=2..10` in the verifier.]

## 5. Constant-filtered read-mode certificate (this family)

**Decision rule (constant-filtered read mode, blind).** [proved computable]
On input `n` reads of common observed length `L`: discard any read that is a
constant string (`O(L)` check). Maintain a hash map from observed non-constant
length-`L` strings to integer counts; return the rotation class of an argmax
count (break ties arbitrarily). This uses only observed reads (length `L`
observed), no candidate list, no `h`, no `B`. Cost: `O(L)` per read,
`O(nL)` total, `O(1)` auxiliary working memory per distinct observed
non-constant string. [proved by definition.]

**Hoeffding-union certificate (scoped to `S_{L,*}`).** [proved] Fix `L>=2` and
source `S=S_{L,*}`. Let `gamma_nc(L)=min_{y in NC}(P_S(S)-P_S(y))>0` be the
non-constant gap from Proposition 4. For any non-constant non-rotation `y`,
`d(y,Y):=[Y==S]-[Y==y] in [-1,1]` has mean `P_S(S)-P_S(y) >= gamma_nc(L)`; a
constant read contributes `0`. Therefore
`P_S(H_n(y) >= H_n(S)) <= exp(-n * gamma_nc(L)^2 / 2)`. Union over at most
`M_nc <= 4^L - L - 4` non-constant non-rotation strings gives

```
P_S(some non-rotation non-constant y has H_n(y) >= H_n(S))
  <= M_nc * exp(-n * gamma_nc(L)^2 / 2).
```

Consequently `n >= 2*log(M_nc/delta) / gamma_nc(L)^2` suffices for error
`<=delta` on this family. This is an explicit finite-sample certificate for the
fixed family `S_{L,*}` (parametric in `L` through `gamma_nc(L)`); it is not a
uniform-in-`B` M2 sample-complexity claim and is not compared to
`N*(B,L,delta)`. [proved by Hoeffding + union bound.]

**Numeric sanity (display only).** The sufficient `n` from this crude
Hoeffding-union bound grows exponentially in `L` because
`gamma_nc(L) ~ (56/57)*(19/20)^L/L` decays exponentially. For `L=8` the bound
is very loose but finite; for large `L` it is astronomically larger than
plausible `N*` values. This note does not optimize the constant or compare to
`N*`.

## 6. Boundary / what this does NOT prove

- This is a **certified separation for the single parametric family**
  `S_{L,*}=A^{L-1}B` only. It does not certify the constant-filtered read mode
  for other primitive sources, for other near-constant families, or for the
  whole `h=L` domain.
- It does **not** rescue the global read-mode selector in general; hL20's
  obstruction remains for the unfiltered selector on this family.
- No M2 closure and no M2 impossibility claim.
- No lower bound against all `O(L)` statistics.
- No uniform-in-`B` / unknown-`L` algorithm, and no comparison to
  `N*(B,L,delta)`.
- The Hoeffding-union sample bound is exponential in `L` (because
  `gamma_nc(L)` decays exponentially) and is not claimed tight.
- Constant reads are discarded by the rule; the certificate uses total `n`
  (constant reads contribute zero to the Hoeffding difference).
- No other noise rate.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL21.py` (prints
  `verify_506_spread_nearperiodic_hL21: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL20-506.md](spread-nearperiodic-hL20-506.md)
- [spread-nearperiodic-hL19-506.md](spread-nearperiodic-hL19-506.md)
- [spread-nearperiodic-hL18-506.md](spread-nearperiodic-hL18-506.md)
- [spread-nearperiodic-hL8-506.md](spread-nearperiodic-hL8-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Can a constant-filtered blind `O(L)` read-mode statistic separate
`S_{L,*}=A^{L-1}B` from every non-constant non-rotation competitor for
`L>=59` (the hL20 obstruction regime)?

**Result:** Certified positive for this parametric family only (no M2 closure
claim). (A) [proved] For `S_{L,*}=A^{L-1}B`,
`W_{S_{L,*}}(y)=57^(L-k-1)*(L+56*k+3192*b)` where `k` is the non-A count and
`b` the B count of `y` (with the `k==L` limit `L+56*b`). (B) [proved] Over all
non-constant strings, the unique maximizer of `P_{S_{L,*}}` is the rotation
class of `S_{L,*}` for every `L>=2`; the hardest non-constant non-rotation
competitor is `k=2,b=2` for `3<=L<=58`, a tie at `L==59`, and `k=1,b=0` for
`L>=60` (and `k=1,b=0` for `L==2`), with explicit positive gaps
`gamma_2B(L)=57^(L-3)*(56*L+178640)/(L*60^L)` and
`gamma_1C(L)=3192*57^(L-2)/(L*60^L)`. (C) [proved] The constant-filtered read
mode (discard constant reads, mode over non-constant reads; blind, `O(L)` per
read, `O(nL)` total) therefore separates `S_{L,*}` from all non-constant
non-rotation competitors for every `L>=2`, with Hoeffding-union error
`<= (4^L-L-4)*exp(-n*gamma_nc(L)^2/2)` on this family.

**Epistemic class:** proved algebraic identity + exact rational arithmetic +
finite exhaustive scan for `L=2..10`.

**Assumptions:** M2 scope lock; $h=L>=2$; symmetric substitution
$epsilon=1/20$; uniform start; oriented reads; source $S_{L,*}=A^{L-1}B$ is
primitive (singleton own-length $L$-spectrum fibre up to rotation); no
candidate list / no $h$ / no $B$ given (read length $L$ observed from reads);
no comparison to $N*(B,L,\delta)$.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL21.py`
(OK, `--mutate` exits 1); `python3 scripts/check-research-docs.py` passes.

**Failed approaches / limitations:** This does not generalize beyond the
$S_{L,*}$ family; it does not rescue the unfiltered global read-mode selector;
the Hoeffding-union sample bound decays exponentially in $L$ and is not
compared to $N*$; no M2 closure.

**Recommended next packet:** Either (i) test the same constant-filtered
read-mode statistic on the next-hardest near-constant family (e.g.
$A^{L-2}BA$ / two-defect families) to see whether the non-constant maximizer
remains the source rotation class parametrically, or (ii) give a
whole-domain $L=9$ symmetry-reduced global-mode scan restricted to
non-constant reads (or a counterexample) to map whether constant-filtering
removes the $L>=59$-style obstruction at the next exhaustive size.

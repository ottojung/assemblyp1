# `R2_open'` at `L >= 400`: the worst-case separation `W*`, the variance ledger beyond `S_h`, and the candidate-list obligation (#506 milestone 2, `X8'`)

Status: **research note, partial result; repaired after independent audit,
the repair independently re-audited** in `r2-open-wstar-reaudit-506.md`
(`a80efda`), and the re-audit's residual findings folded into the body in the
`r2-open-wspec-506.md` packet: all ten audit findings are repaired and no
theorem has a new error. The three residual items are now repaired in the
body: Sec. 5.1 is requalified to **comparable** reduced lengths (the general
bound forces `max(a,b)/min(a,b) = O(1)`, not bounded `a,b`; `F_L` is the case
`a = 1` where comparable is bounded), Proposition 6.1 is stated on rotation
classes so the union bound does not charge rotations, Block G carries the
full letter `l1 = 8/lcm` (split `4/lcm` for `A` and `4/lcm` for `C+G+T`), and
Remark 4.1 is restricted to non-rotation pairs. Earlier status: **research
note, partial result; repaired after independent audit.**
Session 49, 2026-12-12, branch `research/506-s49-r2wfix-20261212`, based on
`research/506-s49-r2wstar-20261212` at `b6daa59a`; the independent audit of the
original note is `research/506-s49-r2waudit-20261212` at `6235ee6`
(`docs/research/r2-open-wstar-audit-506.md` on that branch). Exactly
`epsilon = 1/20` throughout; no other noise rate is considered. No Lean
formalization, no manuscript change, no milestone completion. **Full `X8'` and
milestone 2 remain open.**

Repaired after the audit at `6235ee6`, with the audit's findings as the
checklist:

1. Theorem 3.2 now proves every `k >= 1` (a case split: either the
   `V_S` line applies, or the audited lcm bound already dominates the
   theorem's target), and the quantisation is cited to the rivals note's
   Lemma 4.1 rather than the unequal note's.
2. `W*` is now defined with an explicit quantifier, and every claim is scoped:
   the `F_L` `Theta` is asserted only at `h_T = 2L+1` (where the upper-bound
   witness lives), the sparse-truth lower bound is separated from the
   family-only upper bound, and `p_S != p_T` is cited where the lcm theorem is
   used.
3. Proposition 6.1 is restated as a conditional statement on the single home
   class `{F_L}` with every list member of length `<= B`; the claim that it is
   a promise-certified branch (Definition P) is removed, and the missing
   `(P-sound)` and `VERIFY_u` certificate are named as open.
4. The undefined `beta`-block census (`L in {5,6}`, `beta in {2,3}`) is
   withdrawn; the exact `L = 12` survivor remains.
5. Block J is recomputed with the true read law, and every ratio quoted from
   it (including `0.70`) is corrected; the verifier now also checks the read
   law exactly on the audit's counterexample.
6. A reduction for letter-matching rivals is recorded in Sec. 5.1 (an
   lcm-scale pair would need comparable reduced lengths; for `F_L`, where
   `a = 1`, this is the bounded-index regime `g = Omega(L)`); the question is
   not decided.

This note continues [r2-open-rivals-506.md](r2-open-rivals-506.md) (audited in
[r2-open-rivals-audit-506.md](r2-open-rivals-audit-506.md)), which reduced the
candidate-list route to pinning `W*` within a constant factor and left that
open. It does the following.

* It isolates the exact reason the variance ledger of
  [r2-low-distance-unequal-506.md](r2-low-distance-unequal-506.md) was
  restricted to the family truth `S_h`: the ledger needs
  `Var_X(N_a(X)) = O(L)`, the variance of the letter count in a uniformly
  started clean window, and this variance can be `Theta(L^2)` for clustered
  truths while `L <= h/2` (more generally while `h/L` stays bounded away from
  `1`). It records the exact lag-pair identity for that variance (Lemma 3.1).
* It extends the `L`-factor lower bound from `S_h` to **every truth with at
  most `k` non-`A` letters**, for every `k >= 1` (the statement proves all
  `k`; the `V_S` line is used when `k = O(L)` and the lcm bound otherwise),
  for every unequal-length rival with different letter frequencies
  (Theorem 3.2). This covers the whole sparse part of `R2_open'`; the family
  `S_h` is the case `k = 4`.
* It states exactly what is and is not pinned for `W*` (defined with an
  explicit quantifier in Sec. 1). The `L` factor is proved from below for
  every sparse truth (`<= k` non-`A` letters) against a frequency-mismatched
  rival (Theorem 3.2), and from above only for the family truths `S_h` of the
  run-insert family; for `F_L` the matching upper bound is proved only at
  `h_T = 2L+1`. For an arbitrary truth only the uniform lcm lower bound
  `Omega(g^2/h^4)` is proved and the upper bound `O(L g^2/h^4)` is not; for
  **letter-matching** rivals the strongest proved lower bound is at the lcm
  scale `~1/h^2`, which is exactly where an lcm-scale pair could live.
  **`W*` is not decided within a constant for every unequal pair class.**
* It looks for the lcm-scale alternative and does not find it: a float
  census at small `L` (Block J, evidence only) puts every tested pair,
  including proportional letter-matching pairs, well above `L g^2/H^4`; the
  smallest observed ratio is `13.64` (equal-frequency pair, `L = 6`). This is
  finite evidence only; no impossibility of the lcm scale is claimed.
* For the candidate list it makes a conditional statistical reduction
  explicit with constants on the single home class `{F_L}` (Proposition 6.1;
  no Definition-P claim), and records one exact structural finding: at
  `L = 12` there is a primitive singleton-fibre rival with exactly twice
  `F_L`'s letters and adjacencies and equal lag-`(L-1)`, lag-`(L-2)` pair
  frequencies. Hence count matching at a fixed finite set of statistics
  cannot supply the list-size bound by itself. **The `O(nL)` list is not
  constructed.**

Short answers, in packet order:

* **(a) `W*` within a constant for every unequal pair class: NOT DECIDED.**
  Neither alternative of the packet is proved in general: the ledger is
  extended only to sparse truths (not to clustered ones), and no lcm-scale
  pair is exhibited. What is proved: the lower bound
  `c L g^2/H^4` for every sparse truth (`<= k` non-`A` letters) against a
  frequency-mismatched rival (Thm 3.2); matching upper bounds for the family
  truths `S_h` (run-insert family), and for `F_L` only at `h_T = 2L+1`;
  `Theta(L g^2/h^4)` on the adjacent same-`gcd` mismatch slice; and the
  uniform lcm lower bound `(98/225) g^2/H^4` for all unequal pairs. For an
  arbitrary truth the upper bound `O(L g^2/h^4)` is not proved.
* **(b) Candidate list on `F_L` with certificates: NOT CONSTRUCTED.** A
  conditional statistical reduction for the single home-class element
  `F_L` is proved with explicit constants (Proposition 6.1), assuming a list
  of size `2^{c'u}` containing `F_L` and every near rival of length `<= B`.
  It is not a Definition-P branch: `(P-sound)` over all truths and a
  `VERIFY_u`-accepted certificate are not proved. Containment is open; the
  exact `L = 12` survivor below is the obstruction to the natural
  count-matching construction. A failed construction is not an impossibility
  proof.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | (a) `W*` within a constant for every unequal pair class in `R2_open'`, `L >= 400` | **NOT DECIDED**: lower bound proved for sparse/mismatch truths (Thm 3.2 plus imports); matching upper bounds only for family truths, and for `F_L` only at `h_T = 2L+1`; letter-matching only lcm scale; no lcm-scale pair found |
| 2 | Extend the variance ledger beyond `S_h` | **PARTIAL**: extended to all truths with `<= k` non-`A` letters (Thm 3.2); clustered truths remain open with the exact obstruction (Lemma 3.1) |
| 3 | Counterexample pair at the lcm scale `g^2/h^4` | **NOT FOUND, NOT EXCLUDED**: float evidence at `L = 4..6` only |
| 4 | (b) `O(nL)` candidate list and `(P-sound)`/`(P-complete)` certificates on `F_L` | **NOT CONSTRUCTED**: conditional reduction with constants on the home class `{F_L}` (Prop. 6.1), not Definition P; list-size bound open; structural obstruction recorded |
| 5 | `X8'` / milestone 2 | **OPEN** |

## 1. Setting and imports

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): `eps = 1/20`,
`K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `lambda = 14/15`;
`C_506 = C_506(L)` is the class of primitive circular DNA words with
`h = |S| >= L >= 2` and singleton own-length `L`-spectrum fibre; `q_S` is the
law of one oriented read of length `L` at a uniform start; `n` reads are iid;
the estimator gets neither `h` nor `B`.

```
R2(L)     = {S in C_506 : ceil(6L/5) <= |S| < K},  K = ceil(L sqrt(V^L)),  V = 3307/3136
R2_open'  = {400<=L<410, dmin<8L/25-1} u {410<=L<4000, dmin<29L/100-1}
            u {L>=4000, dmin<13L/50-1}
C(P,Q)    = sup_{0<s<1} -log BC_s(P,Q),   BC_s(P,Q) = sum_y P(y)^{1-s} Q(y)^s
lcm       = lcm(h_S,h_T),   g = gcd(h_S,h_T),   H = max(h_S,h_T), h = H
p_W       = length-L window law of W;  q_W = K^{tensor L} p_W
Rbar_W    = (1/h_W) sum_x R_{W_x},   R_w(y) = prod_{i: w_i != A} K(y_i|w_i)/K(y_i|A)
q0        = K(.|A)^{tensor L},   r^a_i(y) = K(y_i|a)/K(y_i|A)
W*(S; R)  = inf { C(q_S,q_T) : T in R cap C_506, h_T != h_S,
                 T not a rotation of S }        (per truth S)
W*(H; R)  = inf { W*(S; R) : S in H cap C_506 }  (per class H)
W*(S)     = W*(S; C_506),   W*(H) = W*(H; C_506)
```

Every `W*` statement below names its truth or class and its rival set; the
symbol is not used for two different quantifiers.

Imported at audited scopes: the support/TV theorem
`C >= (98/225)/lcm^2` for `p_S != p_T`
([r2-low-distance-closure-506.md](r2-low-distance-closure-506.md) Theorem 3.1,
audited); the Bernstein/Chernoff machinery of
[r2-low-distance-unequal-506.md](r2-low-distance-unequal-506.md)
(Lemmas 4.1-4.3, audited in
[r2-low-distance-unequal-audit-506.md](r2-low-distance-unequal-audit-506.md),
which repairs the Lemma 4.3 proof and keeps its constant); the `F_L` slice
(Theorems 3.4 and 4.4 there); the cross-length `m`-support bound and unique
`K`-mer bound of [nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md)
(Theorem 3, audited); Definition P/V, `X5(2)` and `X5(3)` from
[composition3-promise-506.md](composition3-promise-506.md); and the shared
`VERIFY_u` of [shared-verify-composition-506.md](shared-verify-composition-506.md)
Sec. 2.2. Where a note and its audit disagree, the audit's corrected statement
is used.

Two elementary facts, proved in the unequal note Sec. 1 and reused:
`C(P,Q) <= KL(P||Q) <= chi2(P||Q)`, and for `q0`-products of the factors
`r^a_i`, independence across read positions.

## 2. What was known about `W*` before this note

The uniform lower bound is the lcm theorem (closure note Theorem 3.1, under
`p_S != p_T`; for unequal-length class pairs `p_S != p_T` is
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md)
Proposition 4.1),
`C >= (98/225) g^2/(h_S^2 h_T^2) >= (98/225) g^2/H^4`. The uniform upper bound
is the run-insert family `S_h = A^{h-L-1} C G T A^{L-3} C`,
`T_{h,g} = A^{h+g-L-1} C G T A^{L-3} C` of
[r2-open-rivals-506.md](r2-open-rivals-506.md) Theorem 3.1:
`C <= C_1 L g^2/h^4` with `C_1 = 66009281250`, for the family truth `S_h`,
both words in `C_506 cap R2_open'` for `L >= 400`, `h >= 2L`, `g | h`,
`h+g < K`. The two bounds differ by a factor `L`.

Three slices are recorded from the accepted notes:

* **`F_L` slice** (`h_S = 2L`, `g = gcd(2L,h_T)`, letter-mismatch rivals):
  the lower bound `C >= 49/(43200 L h_T^2)` holds for every `h_T`
  (unequal Theorem 4.4), and the upper bound
  `C <= 143498438/(L(2L+1)^2)` is proved for `T_L` at `h_T = 2L+1`
  (unequal Theorem 3.4). Hence
  `W*({F_L}; {h_T = 2L+1}) = Theta(1/(L h_T^2))` (no letter-matching rival has
  `h_T = 2L+1`, since letter matching forces `2L | h_T`, so the lower bound
  covers the whole rival set), and on any slice of
  `h_T = Theta(L)` containing `2L+1` this is `Theta(1/L^3)`. For other
  `h_T` only the lower bound is imported; at `g = 1` it gives the lower
  bound `c L g^2/H^4`.
* **Adjacent same-`gcd` mismatch slice** (`h_S = h`, `h_T = h+g`):
  `W*({S_h}; {h_T = h+g, letter-mismatch}) = Theta(L g^2/h^4)`
  ([r2-open-rivals-506.md](r2-open-rivals-506.md) Corollary 4.4).
* **Letter-matching rivals** of `F_L` (`2L | h_T`, `g = 2L`): the closure
  bound `C >= 2lambda^4/h_T^2` is `~1/h_T^2`; since `lcm = h_T` and
  `g^2/H^4 = 4L^2/h_T^4 <= 1/h_T^2`, this bound is at the **lcm scale**, not
  at the `L`-scaled one. The `L` factor is not established there.

## 3. The variance ledger and its exact obstruction

The unequal note's ledger bounds `Var_{q0}(Rbar_S)` by counting the nonconstant
window terms of `Sum_S`. For the family truth `S_h` every window contains at
most four non-`A` letters, so the count `N_a(X)` of a letter in a clean window
has variance `O(L)`. For a general truth it need not.

### 3.1 The exact window-variance identity

**Lemma 3.1 (proved here).** Let `W` be a circular word of length `h`, `a` a
letter, `f = freq_a(W)`, and `p_d(a,a) = #{s : W_s = W_{s+d} = a}/h` the lag-`d`
same-letter pair frequency. Then, for `X` uniform on the starts,

```
Var_X(N_a(X)) = L f (1-f) + 2 sum_{d=1}^{L-1} (L-d) (p_d(a,a) - f^2).
```

*Proof.* `N_a(X) = sum_{i=0}^{L-1} 1[W_{X+i} = a]`. Expand the variance of the
sum: `sum_i Var(1_i) + 2 sum_{i<j} Cov(1_i,1_j)`. Each indicator is Bernoulli
`f`, and `Cov(1_i,1_{i+d}) = P(W_{X+i} = W_{X+i+d} = a) - f^2 = p_d(a,a) - f^2`
by circular uniformity; there are `L-d` pairs at distance `d`. `[]`

The identity makes the obstruction exact: a truth with long runs (for example
`A^{h/2} C^{h/2}`) has `p_d(A,A) - f^2 ~ 1/4` for `d << h/2`, so the variance is
`Theta(L^2)` while `L <= h/2` (more generally while `h/L` stays bounded away
from `1`). For `L` close to `h` it can be much smaller (the audit's independent
verifier computes `1/4` at `L = 99` and `0` at `L = 100` for `h = 100`). The
sparse-truth ledger below is therefore the largest class on which the method
as stated works.

### 3.2 The `L`-factor lower bound beyond `S_h`

**Theorem 3.2 (sparse-truth ledger; proved here).** Fix `L >= 400` and an
integer `k >= 1`. Let `S in C_506` be a truth with at most `k` occurrences of
non-`A` letters, and `T in C_506` an unequal-length rival (`h_S != h_T`, `T` not
a rotation of `S`) whose letter frequencies differ from `S`'s. Put
`g = gcd(h_S,h_T)`, `H = max(h_S,h_T)`, `d = max_a |freq_a(S) - freq_a(T)|`.
Then

```
C(q_S,q_T) >= (lambda^2/(96(k+2))) L g^2/H^4.
```

At `k = 4` the constant is `lambda^2/576 = 49/32400`.

*Proof.* The unequal note's Lemma 4.2 applies to the letter count `f_a` of the
maximising letter `a`: under both laws the Bernstein mgf bound holds with
`B = L`, variance proxy `V = L/4 + Var(mu(X))`,
`mu(x) = L/60 + lambda N_a(x)`, and mean gap `Delta = lambda L d`. Since
`d >= g/(2 h_S h_T) >= g/(2H^2)` (the general quantisation Lemma 4.1 of
[r2-open-rivals-506.md](r2-open-rivals-506.md); the unequal note derives it
only for `F_L`, with `d >= g/(4Lh)`, in its Sec. 4), it remains to bound `V`.

No `k = O(L)` restriction is needed. If `k + 2 >= L/48`, the audited lcm bound
(closure Theorem 3.1, under `p_S != p_T`; different letter frequencies give
different first marginals, so `p_S != p_T` holds, cf.
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) Proposition
4.1) gives
`C >= (98/225) g^2/H^4 >= (lambda^2/(96(k+2))) L g^2/H^4`,
because `(98/225)/(lambda^2/96) = 48 >= L/(k+2)`. So assume
`k + 2 < L/48`; then `k < L/48` and `k^2 <= kL <= (k+1)L`.

*Under `q_S`:* `N_nonA(X) <= k`, so for `a = A`,
`Var(N_A) = Var(N_nonA) <= E[N_nonA^2] <= k^2`, and for `a != A`,
`N_a <= k` gives `Var(N_a) <= k^2`. Hence `Var(mu_S) <= lambda^2 k^2` and
`V_S <= L/4 + k^2 <= L/4 + (k+1)L <= (k+2)L`.

*Under `q_T`:* `Var(N_a) <= L E[N_a] <= L^2 freq_a(T)` (as `N_a <= L`).
For `a != A`, `freq_a(T) <= freq_a(S) + d <= k/h_S + d`, so
`Var(N_a) <= L^2(k/h_S + d) <= kL + L^2 d`. For `a = A`, the same display with
`freq_nonA(T) <= k/h_S + d` gives `Var(N_A) <= kL + L^2 d`. Hence
`V_T <= L/4 + lambda^2(kL + L^2 d) <= (k+2)L + L^2 d`.

So `V = max(V_S,V_T) <= (k+2)L + L^2 d`. Two cases, as in the unequal note:

* `L^2 d <= (k+2)L`: `V + L Delta <= (k+2)L + (k+2)L + lambda(k+2)L <=
  3(k+2)L`, so `C >= (1/8) lambda^2 L d^2/(3(k+2)) >=
  lambda^2 L g^2/(96(k+2)H^4)`.
* `L^2 d > (k+2)L`: `V + L Delta <= 3L^2 d`, so
  `C >= (1/8) lambda^2 d/3 = lambda^2 d/24 >= lambda^2 L g^2/(48 H^4)`
  (using `d >= g/(2H^2)` and `L g <= H^2`).

The weaker constant is the first. `[]`

The theorem is the unequal note's Theorem 4.3(ii) with the `S_h`-specific
`V_S <= L` replaced by `V_S <= L/4 + k^2` in the regime `k = O(L)`; for
`k = Omega(L)` the already-audited lcm bound dominates the target, so the
statement holds for every `k >= 1`. The family `S_h` is the case `k = 4`.
The argument uses only the audited Bernstein/Chernoff lemmas, the audited
general quantisation and the audited lcm theorem, so it is a genuine
extension of the class, not of the method.

### 3.3 Why clustered truths are not covered

By Lemma 3.1, `Var_X(N_a(X))` is `Theta(L^2)` for words with two long runs while
`L <= h/2`, so `V` is `Theta(L^2)` there and the same chain gives only
`~g^2/H^4`. A different
statistic would be needed. The nstar8 route makes this precise: it needs the
spread hypothesis `(S)` on `Var_X(E[F1|X])`, whose bounded-parameter subclass
Theorem 4 covers, and it records clustered truths as exactly the missed class
([nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) Sec. 6.3,
audited with repairs). No uniform proof for clustered truths exists.

## 4. What is pinned for `W*`

| Pair class | Lower bound | Upper bound | Status |
|---|---|---|---|
| `F_L` vs mismatch `T` | `49/(43200 L h_T^2)` for every `h_T` (unequal Thm 4.4) | `143498438/(L(2L+1)^2)` for `T_L` at `h_T = 2L+1` (Thm 3.4) | `W*({F_L}; {h_T=2L+1}) = Theta(1/(Lh_T^2))`; lower bound only for other `h_T` |
| adjacent same-`gcd` mismatch | `(lambda^2/3072) L g^2/h^4` (open-rivals Cor 4.4) | `C_1 L g^2/h^4` (family) | `W*({S_h}; {h_T=h+g, mismatch}) = Theta(L g^2/h^4)` |
| sparse truth `S`, any mismatch `T` | `(lambda^2/(96(k+2))) L g^2/H^4` (Thm 3.2) | family only if `S = S_h` | lower bound for every sparse `S`; `Theta` only for `S = S_h` on slices containing the family rival |
| letter-matching rivals of `F_L` | `~2lambda^4/h_T^2` (closure Sec. 4.2) | no better than the family for `F_L` | at the lcm scale from below; `L` factor **OPEN** |
| all unequal pairs | `(98/225) g^2/H^4` (lcm) | `C_1 L g^2/h^4` only for the family truth `S_h` | gap `L` in general; upper bound not proved for an arbitrary truth |

So `W*({S_h}; adjacent mismatch slice)` and `W*({F_L}; {h_T = 2L+1})` are
pinned within a constant, and every sparse truth has the `L`-factor lower
bound. For an arbitrary truth only the lcm lower bound is proved, and the
upper bound `O(L g^2/h^4)` is proved only for the family truths `S_h`. The
letter-matching class is where the `L` factor is genuinely unproved from
below; the next section looks for the opposite alternative there.

**Remark 4.1 (related, outside the unequal-length question).** At `B = L`
every truth has length `L`, so `h_S = h_T = L`, `g = L`, and the lcm scale is
`g^2/h^4 = 1/L^2` while `L g^2/h^4 = 1/L`. The audited full-read sandwich
`N*(L,L,delta) <= 15000 L(t+ln L)` (`X5(3)`) and the two-point bound
`N*(B,L,delta) >= c t/C(S,T)` (with `c = ln 2/6` at `delta <= 1/8`) give, for
every **non-rotation** pair of length-`L` truths (for a rotation pair
`q_T = q_S`, `C = 0`, and the two-point bound is vacuous),
`C(S,T) >= (ln 2/6) t/(15000 L(t+ln L)) >= (ln 2/30000)/(L(3+ln L))` for
`t >= 3`. So the `L` factor is real in the equal-length full-read regime up
to a `ln L`. This does not transfer to unequal lengths, where no upper bound
on `N*` is known.

## 5. The lcm-scale alternative: not found

The packet's alternative to an `L`-factor lower bound is a pair with
`C = O(g^2/H^4)`, which would enlarge `N*` by a factor `L`
([r2-open-rivals-506.md](r2-open-rivals-506.md) Sec. 5). I looked for it in
three structured families at small `L`. For a window `w` and a read `y` the
true residual factor is
`R_w(y) = prod_{i: w_i != A} K(y_i|w_i)/K(y_i|A)`, and
`q_W(y) = q0(y) S_W(y)/h_W` with `S_W(y) = sum_x R_{W_x}(y)`; the float
Chernoff exponent is `sup_{0<s<1} -log sum_y q_S(y)^{1-s} q_T(y)^s`:

| family | `(h_S,h_T)` | `C/(L g^2/H^4)` at `L = 4,5,6` |
|---|---|---|
| `F_L` / `T_L` | `(2L,2L+1)` | `52.94, 68.26, 84.1` |
| two-block proportional `A^L C^L` / `A^L C^L A^{L-1} C^{L-1}` | `(2L,4L-2)` | `18.6, 33.95, 54.05` |
| equal-frequency `A^L C^L` / `A^{L+2} C^{L-2} A^{L-2} C^{L+2}` | `(2L,4L)` | `13.84, 13.7, 13.64` |

Every tested pair is at or above `13.64 L g^2/H^4`; no pair at the lcm scale
was found, and the smallest ratio is bounded away from `0` in the tested
range. This is **finite float evidence only** (Block J of the verifier;
membership in `C_506` is not checked for these small-`L` words), not a proof.
The earlier table, computed with `57^{#matches}` instead of the true residual
law, is superseded: its ratios (`285, 447, 650`; `5.9, 12.9, 24.0`;
`0.70, 0.87, 1.04`) and its `0.70` minimum are withdrawn.

### 5.1 Letter-matching rivals with `h_T = Theta(L)`: a reduction

For a general letter-matching pair (`p_a(S) = p_a(T)` for every letter,
`m >= 2`), write `a = h_S/g`, `b = h_T/g` (coprime), so `H = g max(a,b)` and
`lcm = g a b`. The audited closure bound is `C >= 2lambda^4/lcm^2`
(closure Theorem 3.1 at `m >= 2`), and its ratio to the lcm scale
`g^2/H^4` is

```
(2lambda^4/lcm^2)/(g^2/H^4) = 2lambda^4 max(a,b)^4/(a^2 b^2)
                            = 2lambda^4 (max(a,b)/min(a,b))^2.
```

Hence an lcm-scale pair needs **comparable** reduced lengths
`max(a,b)/min(a,b) = O(1)`, not bounded `a,b`. The `F_L`-specific
`C >= 2lambda^4/h_T^2` of closure Sec. 4.2 is the case `a = 1` (for `F_L`
letter matching forces `2L | h_T`): there comparable is bounded, so an
lcm-scale pair for `F_L` needs `g = Omega(L)` and `h_T = O(L)`. The
distinction is real: the two-block family of Sec. 5 has `a = L`,
`b = 2L-1`, `g = 2`, coprime and comparable reduced lengths, and the ratio
of the proved bound to the lcm scale tends to `8lambda^4`, a constant. This
reduces the search but does **not** decide it: for comparable reduced
lengths the proved lower bound is only a constant (`>= 2lambda^4`) times
the lcm scale, and the `L` factor is unproved. The equal-frequency row of
the float table above is in this regime (`h_T = 4L`, `g = 2L`); its ratios
stay near `13.7`, but that is evidence only. The lcm-scale question stays
**open**.

## 6. The candidate list on the `F_L` slice

### 6.1 A conditional reduction on the home class `{F_L}`

Reduction 6.1 of [r2-open-rivals-506.md](r2-open-rivals-506.md) is restated
here with the `F_L` constants. Only the lower bound
`W*({F_L}; {|T| <= B}) >= c_W/(L B^2)` of the `F_L` slice is used; no
`Theta` is asserted for all `h_T`.

**Proposition 6.1 (conditional statistical reduction on `{F_L}`; proved
here, on rotation classes).** Fix `L >= 400`, `B >= 2L`, `u >= 3`, and
`tau = c_tau/(L B^2)` with an absolute `c_tau > 0`. Suppose an `O(nL)`
procedure on reads `Y` outputs a set `List(Y)` of rotation classes in
`C_506 cap R2_open' cap {|T| <= B}` with

1. `[F_L] in List(Y)`;
2. every rotation class `[T]` with `|T| <= B` and
   `C(q_{F_L},q_T) <= tau` lies in `List(Y)`;
3. `|List(Y)| <= 2^{c' u}`.

Then for the truth `F_L`, maximum likelihood over the classes in `List(Y)`
errs with probability at most `2^{c'u} e^{-n c_W/(L B^2)}`; at
`n >= (c'+1) (ln 2) u L B^2/c_W` the error is at most `2^{-u}`.

*Proof.* Let the truth be `F_L` and let `T` be a class in the list with
`T != F_L` (not a rotation of `F_L`, by the quotient). If `|T| != 2L`, then
`|T| <= B` by the list definition. If `T` is a letter-mismatch rival,
`C(q_{F_L},q_T) >= W*({F_L}; {|T| <= B}) >= c_W/(L B^2)` by the definition
of `W*` and the audited `F_L` lower bound (unequal Theorem 4.4 with
`h_T <= B`); if `T` is letter-matching, the closure bound
`2lambda^4/h_T^2 >= 2lambda^4/B^2` is also at least `c_W/(L B^2)` (as
`2lambda^4 L >= c_W`). If `|T| = 2L`, the equal-length lcm theorem
(closure Corollary 3.2) applies **because `T` is not a rotation of `F_L`**,
and gives `C(q_{F_L},q_T) >= 98/(225 (2L)^2)`, which is at least
`c_W/(L B^2)` because `B >= 2L` and `c_W = 49/43200`. The ML error is at
most the probability that some rival has likelihood at least the truth's,
and a union bound over the at most `2^{c'u}-1` non-truth classes plus the
Chernoff bound `Pr[log(q_T/q_{F_L}) >= 0] <= e^{-n C(q_{F_L},q_T)}` gives at
most `|List| e^{-n c_W/(LB^2)} <= 2^{c'u} e^{-n c_W/(LB^2)}`, which is
`<= 2^{-u}` for `n` as displayed. `[]`

This is conditional and it is **not** Definition P. It proves a statistical
statement for the single home-class element `F_L`; it proves no `(P-sound)`
clause over all truths `|S| <= B`, and it produces no certificate accepted by
`VERIFY_u`. The existence of the list (conditions 1-3) is not proved.
`(P-sound)` and the `VERIFY_u` certificate remain open (Sec. 6.2,
obligations 2-3). The constant `c_W` is the explicit `F_L` constant of the
unequal note; the displayed scale is `u L B^2`, which is `u/W*` up to
constants, i.e., at `N*` scale by two-point.

### 6.2 What a list construction would need, and the obstruction

The natural `O(nL)` construction estimates the low-order statistics of the
truth from the reads (letters, adjacency and lag-pair counts, each computable
in `O(nL)` by sliding windows over the reads) and lists every `T in C_506` of
length `<= B` whose statistics lie in the `tau`-window around the estimates.
Condition 2 follows from the separation bounds (near rivals cannot have
statistics outside the window). Condition 3 is the problem:

* **Withdrawn: the `beta`-block census.** The earlier claim for `L in {5,6}`,
  `beta in {2,3}` ("words whose runs are `A^{b_1} C A^{c_1} CGT ...` with
  `b_j + c_j = beta L - 4`") is withdrawn: the family was not defined
  precisely enough to reproduce and no verifier block covered it (audit
  finding). It is not replaced here.
* **Finite finding (exact, `L = 12`):** there is a primitive singleton-fibre
  word `W = A^9 C A C G T A^9 C A^{21} C G T` of length `48` with exactly
  twice `F_L`'s letter counts and adjacency counts and equal lag-`(L-1)`,
  lag-`(L-2)` pair frequencies. So no theorem of the form "these statistics
  determine the word among `C_506`" can hold, and a list built by matching a
  fixed finite statistic set has no proved size bound.

The second finding does not refute the list route: `W` need not be a *near*
rival (its separation may be far above `tau`), and a list procedure may use
the full read data rather than a fixed statistic set. It does show that the
size bound cannot come from count matching alone. **Remaining obligations,
exactly:**

1. an `O(nL)` list procedure with containment (condition 2) whose output
   size is `2^{c'u}` on the `F_L` slice (condition 3) -- no such procedure is
   constructed here, and none is refuted;
2. `(P-sound)` over all truths `|S| <= B` (the selector's union bound charges
   every branch at the actual truth); Proposition 6.1 gives this only for the
   home-class element `F_L`, not for an arbitrary truth;
3. a certificate `C` accepted by the shared `VERIFY_u` for the emitted word;
   on the `F_L` slice the structural tag `0` accepts `(g, spectrum(g))` but
   carries no `(P-sound)` proof of its own, and the tags `1`-`5` belong to
   the block branches whose home classes do not contain `F_L`
   ([shared-verify-composition-506.md](shared-verify-composition-506.md)
   Sec. 3.1).

The `(P-complete)` half is the list-containment half. Nothing here changes
`VERIFY_u` or any tag.

## 7. Finite verifier

`python3 docs/research/verify_506_r2_open_wstar.py` (standard library only;
exact `int`/`Fraction` in Blocks A-I and in the read-law checks of Block J; the
Block J ratios are clearly labelled float evidence; no Monte Carlo) runs 2138
exact checks:

* **A** channel constants: `K` row sums, `Kdiag = lambda + (1-lambda)/4`,
  `E_{q0} r = 1`, `E_{q0} r^2 = 46327/855 <= 55`.
* **B** the exact window-variance identity of Lemma 3.1 against direct
  enumeration on small words and levels.
* **C** the sparse-truth ledger arithmetic of Theorem 3.2 (case constants for
  `k = 1..8`, the `k = 4` value `49/32400`, the case-2 domination), and the
  `k`-regime split: for `k = 1..2000` at `L = 400`, either
  `L/4 + k^2 <= (k+2)L` or the lcm coefficient dominates the target; the
  audit's boundary `k = 401` holds and `k = 402` fails, and `k = 1000` is
  covered by the lcm bound.
* **D** `F_L`/`T_L` membership data at `L = 400`: lengths, `gcd = 1`,
  primitivity, letter counts, the exact `R2` inequality
  `(2L+1)^2 3136^L < L^2 3307^L`, the induction factor, the `dmin` witnesses
  and the `R2_open'` thresholds.
* **E** the window identity `Sum_T = Sum_S + A^L` and exact singleton-fibre
  verification (BEST theorem, exact determinant) at `L = 27, 50`.
* **F** the variance-ledger bookkeeping: position incidence `<= 5`, ordered
  overlapping pairs `<= 30L` at `L = 400`, `30 * 55^3 = 4991250`, the
  `1/115` minimum, and the equal-length domination
  `98/(225(2L)^2) >= c_W/(L B^2)` used in Proposition 6.1.
* **G** the lcm quantisation on `F_L`/`T_L`: `G`-quantum `= 1/lcm`, full
  letter `l1` distance `= 8/lcm`, split `4/lcm` for `A` and `4/lcm` for
  `C+G+T` (the old label `4/lcm` was the `C+G+T` part only; the exact check
  was correct but the label understated the distance).
* **H** the two-block proportional pair: lengths, `gcd = 2`, coprime reduced
  lengths, proportional compositions `c_S = a d`, `c_T = b d` with
  `sum d = g`, and a nonzero lag-`(L-1)` pair-frequency difference that is a
  multiple of `g/(h_S h_T)`.
* **I** the `L = 12` count-matching survivor: length, doubled letter and
  adjacency counts, equal lag-`(L-1)`/`(L-2)` frequencies, primitivity and
  singleton fibre (BEST).

Block J first checks the true read law exactly (the audit's counterexample
`w = AC`, `L = 2`, `y = AA`: `S_w = 2/57`, where the old formula gave `114`;
and normalization `sum_y q0(y) S_W(y) = h_W`), then prints the float Chernoff
ratios of Sec. 5 with that law. Finite checks are evidence for the finite
instances and endpoint inequalities; universal statements (`L >= 400`, all
rivals) are the arguments in the text.

## 8. What is proved, what is imported, what is open

**Proved here:** Lemma 3.1 (window-variance identity), Theorem 3.2 (sparse-truth
`L`-factor lower bound, for every `k >= 1`), Proposition 6.1 (conditional
statistical reduction on the home class `{F_L}`), and the reduction of
Sec. 5.1.

**Imported (audited):** the lcm theorem; the Bernstein/Chernoff lemmas; the
`F_L` slice bounds; the adjacent-slice `Theta`; the family upper bound;
Definition P/V, `X5(2)`-`X5(3)`; the shared `VERIFY_u`; the nstar8 cross-length
bounds, `p_S != p_T`, and their exact missed class.

**Finite computations (evidence only):** the 2138 exact checks and Block J
ratios of `verify_506_r2_open_wstar.py`.

**Open:** deciding `W*` within a constant for every unequal pair class (in
particular the letter-matching and clustered cases); the lcm-scale pair
question; the `O(nL)` candidate list and its size bound; `(P-sound)` and
`(P-complete)` on `R2_open'`; full `X8'` and milestone 2.

**Failed approaches (recorded, not evidence).** (i) The per-coordinate
product-marginal bound `KL(q_S||q_T) >= sum_i KL((q_S)_i||(q_T)_i)`: it is
false (the product of marginals is not a pushforward of the joint); the true
one-coordinate bound gives only the lcm scale. (ii) The letter-count ledger for
clustered truths: `Var_X(N_a(X)) = Theta(L^2)` for `L <= h/2` (Lemma 3.1).
(iii) Bounding the candidate list by matching a fixed finite statistic set:
refuted by the `L = 12` survivor. (iv) Two-block and equal-frequency
proportional pairs as lcm-scale witnesses: at small `L` the corrected float
ratios are at least `13.64 L g^2/H^4`, far above the lcm scale.

## Ledger

* **Question.** At exactly `epsilon = 1/20`, for unequal-length pairs in
  `R2_open'` at `L >= 400`: (a) decide the worst-case separation `W*` within a
  constant, either by extending the variance ledger beyond the family truth
  `S_h` or by an lcm-scale counterexample (say which); (b) with `W*` pinned,
  build the `O(nL)` candidate list and its `(P-sound)`/`(P-complete)`
  certificates fitting the shared `VERIFY_u`, with explicit constants, for
  `F_L` first; otherwise prove the largest self-contained part and state what
  remains.
* **Result.** (a) **Not decided in general.** New: the window-variance
  identity (Lemma 3.1) and the `L`-factor lower bound for every sparse truth
  (`<= k` non-`A` letters) against every unequal frequency-mismatch rival,
  `C >= (lambda^2/(96(k+2))) L g^2/H^4` (Thm 3.2), for every `k >= 1`. With
  the imported bounds, `W*` is pinned on the adjacent mismatch slice and on
  `{h_T = 2L+1}` for `F_L`; for an arbitrary truth only
  `(98/225) g^2/H^4` is proved from below, and `O(L g^2/h^4)` only for the
  family truths `S_h`; for letter-matching rivals only the lcm scale is
  proved from below. No lcm-scale pair was found (float evidence at
  `L = 4..6`, smallest ratio `13.64`); none is excluded. (b) **List not
  constructed.** A conditional statistical reduction for the home class
  `{F_L}` is proved with constants (Prop. 6.1); it is not Definition P, and
  containment, `(P-sound)` over all truths, the `2^{c'u}` size bound and the
  `VERIFY_u` certificate are open. The exact finite finding: a primitive
  singleton-fibre count-matching survivor exists at `L = 12`, so count
  matching alone cannot bound the list.
* **Epistemic class.** Proved analytic results (Lemma 3.1, Theorem 3.2,
  Proposition 6.1, Sec. 5.1) conditional on audited imports at their scopes;
  exact finite computations (2138 checks); float evidence clearly labelled
  (Block J); explicit open statements. No Lean, no manuscript change, no
  milestone completion, no impossibility proof.
* **Assumptions.** `#506` scope lock; exactly `eps = 1/20`; `C_506`, `R2`,
  `R2_open'` as quoted; Definition P/V and the shared `VERIFY_u`; the audited
  support/TV theorem with cross-length `p_S != p_T`; the audited
  Bernstein/Chernoff lemmas; `X5(2)` with `c_B = 1/52500` and `X5(3)`.
* **Evidence.** The proofs of Secs. 3, 4, 5.1 and 6.1;
  [verify_506_r2_open_wstar.py](verify_506_r2_open_wstar.py) (2138 exact checks
  plus the labelled float ratios); the notes and audits cited in Sec. 1 on
  `origin/optimal-noisy`. This branch is based on
  `research/506-s49-r2wstar-20261212` at `b6daa59a`, itself one commit on
  `5e477498`.
* **Failed approaches.** As listed in Sec. 8.
* **Recommended next packet.** (i) Prove or refute `Var_X(N_a(X)) = O(L)`
  for every near-minimal pair by a stability argument (a close pair forces a
  structured truth), or find a clustered pair with `C = o(L g^2/H^4)`; the
  letter-matching class is the first target. (ii) Look for the lcm-scale pair
  among letter-matching pairs with comparable reduced lengths
  (`max(a,b)/min(a,b) = O(1)`) identified in Sec. 5.1, where the proved lower
  bound is only a constant times the lcm scale; the two-block family is the
  natural first test. (iii) For the list, use the full
  read likelihood rather than count matching, or prove a size bound using
  the structure of near rivals at `tau = Theta(W*)`.
* **Branch and commit.** `research/506-s49-r2wfix-20261212`, based on
  `research/506-s49-r2wstar-20261212` at `b6daa59a`; the verifier and this
  note are committed on the branch (signed), not merged.

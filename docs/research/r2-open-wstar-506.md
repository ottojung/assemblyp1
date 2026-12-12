# `R2_open'` at `L >= 400`: the worst-case separation `W*`, the variance ledger beyond `S_h`, and the candidate-list obligation (#506 milestone 2, `X8'`)

Status: **research note, partial result; not independently audited.**
Session 49, 2026-12-12, branch `research/506-s49-r2wstar-20261212`, based on
`origin/optimal-noisy` at `5e477498`. Exactly `epsilon = 1/20` throughout; no
other noise rate is considered. No Lean formalization, no manuscript change,
no milestone completion. **Full `X8'` and milestone 2 remain open.**

This note continues [r2-open-rivals-506.md](r2-open-rivals-506.md) (audited in
[r2-open-rivals-audit-506.md](r2-open-rivals-audit-506.md)), which reduced the
candidate-list route to pinning `W*` within a constant factor and left that
open. It does the following.

* It isolates the exact reason the variance ledger of
  [r2-low-distance-unequal-506.md](r2-low-distance-unequal-506.md) was
  restricted to the family truth `S_h`: the ledger needs
  `Var_X(N_a(X)) = O(L)`, the variance of the letter count in a uniformly
  started clean window, and this variance can be `Theta(L^2)` for clustered
  truths. It records the exact lag-pair identity for that variance (Lemma 3.1).
* It extends the `L`-factor lower bound from `S_h` to **every truth with at
  most `k` non-`A` letters**, `k` an absolute constant, for every
  unequal-length rival with different letter frequencies (Theorem 3.2). This
  covers the whole sparse part of `R2_open'`; the family `S_h` is the case
  `k = 4`.
* It states exactly what is and is not pinned for `W*`. The `L` factor is
  proved for the sparse/mismatch classes (and was already proved for the
  `F_L` slice); in general only `Omega(g^2/h^4) <= W* <= O(L g^2/h^4)` is
  proved, and for **letter-matching** rivals the strongest proved lower bound
  is at the lcm scale `~1/h^2`, which is exactly where an lcm-scale pair
  could live. **`W*` is not decided within a constant for every unequal pair
  class.**
* It looks for the lcm-scale alternative and does not find it: an exact
  census at small `L` (Block J is float evidence) puts every tested pair,
  including proportional letter-matching pairs, at or above a bounded
  fraction of `L g^2/h^4`; the smallest observed ratio is `0.70` at `L = 4`.
  This is finite evidence only; no impossibility of the lcm scale is claimed.
* For the candidate list it makes the conditional certificate explicit with
  constants on the `F_L` slice (`W* = Theta(1/(Lh^2))` there), and records two
  structural findings: lag-`(L-1)`/`(L-2)` pair frequencies separate `F_L`
  from every count-matching rival in the tested range `L <= 16`, but at
  `L = 12` there is a primitive singleton-fibre rival with exactly twice
  `F_L`'s letters and adjacencies and equal lag-`(L-1)`, lag-`(L-2)` pair
  frequencies. Hence count matching at a fixed finite set of statistics
  cannot supply the list-size bound by itself. **The `O(nL)` list is not
  constructed.**

Short answers, in packet order:

* **(a) `W*` within a constant for every unequal pair class: NOT DECIDED.**
  Neither alternative of the packet is proved in general: the ledger is
  extended only to sparse truths (not to clustered ones), and no lcm-scale
  pair is exhibited. What is proved: `Theta(L g^2/h^4)` for the `F_L` slice,
  for the adjacent same-`gcd` mismatch slice, and now for every pair class
  whose truth side is sparse (`<= k` non-`A` letters) with a
  frequency-mismatched rival; `Omega(g^2/h^4)` and `O(L g^2/h^4)` in general.
* **(b) Candidate list on `F_L` with certificates: NOT CONSTRUCTED.** The
  reduction `ML on a list => (P-complete) + (P-sound)` is proved with
  explicit constants once `W*` is pinned and a list of size `2^{c'u}` with
  containment exists (Proposition 6.1). Containment is open; the two
  structural findings above are the exact obstruction to the natural
  count-matching construction. A failed construction is not an impossibility
  proof.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | (a) `W*` within a constant for every unequal pair class in `R2_open'`, `L >= 400` | **NOT DECIDED**: `L` factor proved on sparse/mismatch classes (Thm 3.2 plus imports), letter-matching only lcm scale; no lcm-scale pair found |
| 2 | Extend the variance ledger beyond `S_h` | **PARTIAL**: extended to all truths with `<= k` non-`A` letters (Thm 3.2); clustered truths remain open with the exact obstruction (Lemma 3.1) |
| 3 | Counterexample pair at the lcm scale `g^2/h^4` | **NOT FOUND, NOT EXCLUDED**: finite evidence at `L = 4..8` only |
| 4 | (b) `O(nL)` candidate list and `(P-sound)`/`(P-complete)` certificates on `F_L` | **NOT CONSTRUCTED**: conditional certificate with constants (Prop. 6.1); list-size bound open; structural obstruction recorded |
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
W*        = inf over unequal-length rivals T of a truth/class of C(q_S,q_T)
            (the closest-rival separation of Reduction 6.1)
```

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

The uniform lower bound is the lcm theorem,
`C >= (98/225) g^2/(h_S^2 h_T^2) >= (98/225) g^2/H^4`. The uniform upper bound
is the run-insert family `S_h = A^{h-L-1} C G T A^{L-3} C`,
`T_{h,g} = A^{h+g-L-1} C G T A^{L-3} C` of
[r2-open-rivals-506.md](r2-open-rivals-506.md) Theorem 3.1:
`C <= C_1 L g^2/h^4` with `C_1 = 66009281250`, both words in
`C_506 cap R2_open'` for `L >= 400`, `h >= 2L`, `g | h`, `h+g < K`. The two
bounds differ by a factor `L`.

Three slices are pinned by the accepted notes:

* **`F_L` slice** (`h_S = 2L`, `g = gcd(2L,h_T)`, letter-mismatch rivals):
  `C >= 49/(43200 L h_T^2)` (unequal Theorem 4.4) and
  `C <= 143498438/(L(2L+1)^2)` for `T_L` (unequal Theorem 3.4), so
  `W* = Theta(1/(L h_T^2))`. At `g = 1`, `h_T = Theta(L)`, this is
  `Theta(L g^2/H^4)`.
* **Adjacent same-`gcd` mismatch slice** (`h_S = h`, `h_T = h+g`):
  `Theta(L g^2/h^4)` ([r2-open-rivals-506.md](r2-open-rivals-506.md)
  Corollary 4.4).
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
`Theta(L^2)`. The sparse-truth ledger below is therefore the largest class on
which the method as stated works.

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
`d >= g/(2 h_S h_T) >= g/(2H^2)` (the quantisation Lemma 4.1 of the unequal
note), it remains to bound `V`.

*Under `q_S`:* `N_nonA(X) <= k`, so for `a = A`,
`Var(N_A) = Var(N_nonA) <= E[N_nonA^2] <= k^2`, and for `a != A`,
`N_a <= k` gives `Var(N_a) <= k^2`. Hence `Var(mu_S) <= lambda^2 k^2` and
`V_S <= L/4 + k^2 <= (k+2)L`.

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
`V_S <= L` replaced by `V_S <= L/4 + k^2`; the family `S_h` is the case
`k = 4`. The argument uses only the audited Bernstein/Chernoff lemmas and the
audited quantisation, so it is a genuine extension of the class, not of the
method.

### 3.3 Why clustered truths are not covered

By Lemma 3.1, `Var_X(N_a(X))` is `Theta(L^2)` for words with two long runs, so
`V` is `Theta(L^2)` and the same chain gives only `~g^2/H^4`. A different
statistic would be needed. The nstar8 route makes this precise: it needs the
spread hypothesis `(S)` on `Var_X(E[F1|X])`, whose bounded-parameter subclass
Theorem 4 covers, and it records clustered truths as exactly the missed class
([nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) Sec. 6.3,
audited with repairs). No uniform proof for clustered truths exists.

## 4. What is pinned for `W*`

| Pair class | Lower bound | Upper bound | Status |
|---|---|---|---|
| `F_L` vs mismatch `T` | `49/(43200 L h_T^2)` (unequal Thm 4.4) | `143498438/(L(2L+1)^2)` for `T_L` (Thm 3.4) | `Theta(1/(Lh_T^2))` |
| adjacent same-`gcd` mismatch | `(lambda^2/3072) L g^2/h^4` (open-rivals Cor 4.4) | `C_1 L g^2/h^4` (family) | `Theta(L g^2/h^4)` |
| sparse truth `S`, any mismatch `T` | `(lambda^2/(96(k+2))) L g^2/H^4` (Thm 3.2) | family if `S = S_h` | `Theta(L g^2/H^4)` on slices containing `S_h` |
| letter-matching rivals of `F_L` | `~2lambda^4/h_T^2` (closure Sec. 4.2) | no better than the family for `F_L` | at the lcm scale from below; `L` factor **OPEN** |
| all unequal pairs | `(98/225) g^2/H^4` (lcm) | `C_1 L g^2/h^4` (family) | gap `L` |

So `W*` is pinned within a constant on the sparse/mismatch classes (including
the `F_L` slice), and is only bracketed by a factor `L` in general. The
letter-matching class is where the `L` factor is genuinely unproved from
below; the next section looks for the opposite alternative there.

**Remark 4.1 (related, outside the unequal-length question).** At `B = L`
every truth has length `L`, so `h_S = h_T = L`, `g = L`, and the lcm scale is
`g^2/h^4 = 1/L^2` while `L g^2/h^4 = 1/L`. The audited full-read sandwich
`N*(L,L,delta) <= 15000 L(t+ln L)` (`X5(3)`) and the two-point bound
`N*(B,L,delta) >= c t/C(S,T)` (with `c = ln 2/6` at `delta <= 1/8`) give, for
**every** pair of length-`L` truths,
`C(S,T) >= (ln 2/6) t/(15000 L(t+ln L)) >= (ln 2/30000)/(L(3+ln L))` for
`t >= 3`. So the `L` factor is real in the equal-length full-read regime up
to a `ln L`. This does not transfer to unequal lengths, where no upper bound
on `N*` is known.

## 5. The lcm-scale alternative: not found

The packet's alternative to an `L`-factor lower bound is a pair with
`C = O(g^2/H^4)`, which would enlarge `N*` by a factor `L`
([r2-open-rivals-506.md](r2-open-rivals-506.md) Sec. 5). I looked for it in
three structured families at small `L`, computing the exact read sums
`S_W(y) = sum_x 57^{matches(y,W_x)}` and the float Chernoff exponent
`sup_{0<s<1} -log sum_y q_S(y)^{1-s} q_T(y)^s`:

| family | `(h_S,h_T)` | `C/(L g^2/H^4)` at `L = 4,5,6` |
|---|---|---|
| `F_L` / `T_L` | `(2L,2L+1)` | `285, 447, 650` |
| two-block proportional `A^L C^L` / `A^L C^L A^{L-1} C^{L-1}` | `(2L,4L-2)` | `5.9, 12.9, 24.0` |
| equal-frequency `A^L C^L` / `A^{L+2} C^{L-2} A^{L-2} C^{L+2}` | `(2L,4L)` | `0.70, 0.87, 1.04` |

Every tested pair is at or above `0.70 L g^2/H^4`; no pair at the lcm scale was
found, and the smallest ratio is bounded away from `0` in the tested range.
This is **finite float evidence only** (Block J of the verifier), not a proof,
and it says nothing about the untested letter-matching classes with
`h_T = Theta(L)` where the proved bounds are weakest. The lcm-scale question
stays **open**.

## 6. The candidate list on the `F_L` slice

### 6.1 The reduction with `W*` pinned

Reduction 6.1 of [r2-open-rivals-506.md](r2-open-rivals-506.md) is restated
here with the `F_L` constants, where `W* = Theta(1/(L h^2))` is pinned.

**Proposition 6.1 (conditional list certificate; reduction, proved here).**
Fix `L >= 400`, `B >= 2L`, `u >= 3`, and `tau = c_tau/(L B^2)` with an
absolute `c_tau > 0`. Suppose an `O(nL)` procedure on reads `Y` outputs a list
`List(Y) subset C_506 cap R2_open'` with

1. `F_L in List(Y)`;
2. every `T in C_506 cap R2_open'` with `|T| <= B` and
   `C(q_{F_L},q_T) <= tau` lies in `List(Y)`;
3. `|List(Y)| <= 2^{c' u}`.

Then the maximum-likelihood word on `List(Y)` is a promise-certified branch
(Definition P) with `N_q = C_q u L B^2` and constants
`c_q = O(C_q)`, where the error is at most
`2^{c'u} e^{-n W*}`; at `n >= (c'+1) (ln 2) u L B^2/c_W` (with
`W* >= c_W/(L B^2)` from the `F_L` slice) it is at most `2^{-u}`.

*Proof.* For `T != F_L` in the list, `C(q_{F_L},q_T) >= W* >= c_W/(LB^2)` by
definition of `W*` and the audited `F_L` slice bounds. The ML error is at most
the probability that some rival has likelihood at least the truth's, and a
union bound over the list plus the Chernoff bound `Pr[log(q_T/q_S) >= 0] <=
e^{-n C(q_S,q_T)}` gives at most `|List| e^{-n W*} <= 2^{c'u} e^{-n c_W/(LB^2)}`,
which is `<= 2^{-u}` for `n >= (c'+1)(ln 2) u L B^2/c_W`. `[]`

This is conditional: it proves the interface, not the existence of the list.
The constant `c_W` is the explicit `F_L` constant of the unequal note; the
displayed scale is `u L B^2`, which is `u/W*` up to constants, i.e., at `N*`
scale by two-point.

### 6.2 What a list construction would need, and the obstruction

The natural `O(nL)` construction estimates the low-order statistics of the
truth from the reads (letters, adjacency and lag-pair counts, each computable
in `O(nL)` by sliding windows over the reads) and lists every `T in C_506` of
length `<= B` whose statistics lie in the `tau`-window around the estimates.
Condition 2 follows from the separation bounds (near rivals cannot have
statistics outside the window). Condition 3 is the problem:

* **Finite finding 1 (exact, `L` in `{5,6}`, `beta` in `{2,3}`):** for the
  `beta`-block family (words whose runs are `A^{b_1} C A^{c_1} CGT ...` with
  `b_j + c_j = beta L - 4`), every word whose lag-`(L-1)` and lag-`(L-2)`
  pair frequencies equal `F_L`'s (scaled) is imprimitive. So in these
  families no primitive rival matches even those two lag statistics, and a
  fortiori none matches `F_L`'s letter, adjacency and transition counts
  together with them. Both lags are `O(nL)`-computable from the reads for
  each fixed lag.
* **Finite finding 2 (exact, `L = 12`):** there is nevertheless a primitive
  singleton-fibre word `W = A^9 C A C G T A^9 C A^{21} C G T` of length `48`
  with exactly twice `F_L`'s letter counts and adjacency counts and equal
  lag-`(L-1)`, lag-`(L-2)` pair frequencies. So no theorem of the form
  "these statistics determine the word among `C_506`" can hold, and a list
  built by matching a fixed finite statistic set has no proved size bound.

The second finding does not refute the list route: `W` need not be a *near*
rival (its separation may be far above `tau`), and a list procedure may use
the full read data rather than a fixed statistic set. It does show that the
size bound cannot come from count matching alone. **Remaining obligations,
exactly:**

1. an `O(nL)` list procedure with containment (condition 2) whose output
   size is `2^{c'u}` on the `F_L` slice (condition 3) -- no such procedure is
   constructed here, and none is refuted;
2. `(P-sound)` of the resulting branch over all truths `|S| <= B` (the
   selector's union bound charges every branch at the actual truth); with
   Proposition 6.1 this reduces to the same list conditions at the actual
   truth, which is exactly `W*` pinning for that truth;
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
exact `int`/`Fraction` in Blocks A-I; Block J is a clearly labelled float
evidence block; no Monte Carlo) runs 126 exact checks:

* **A** channel constants: `K` row sums, `Kdiag = lambda + (1-lambda)/4`,
  `E_{q0} r = 1`, `E_{q0} r^2 = 46327/855 <= 55`.
* **B** the exact window-variance identity of Lemma 3.1 against direct
  enumeration on small words and levels.
* **C** the sparse-truth ledger arithmetic of Theorem 3.2 (case constants for
  `k = 1..8`, the `k = 4` value `49/32400`, the case-2 domination).
* **D** `F_L`/`T_L` membership data at `L = 400`: lengths, `gcd = 1`,
  primitivity, letter counts, the exact `R2` inequality
  `(2L+1)^2 3136^L < L^2 3307^L`, the induction factor, the `dmin` witnesses
  and the `R2_open'` thresholds.
* **E** the window identity `Sum_T = Sum_S + A^L` and exact singleton-fibre
  verification (BEST theorem, exact determinant) at `L = 27, 50`.
* **F** the variance-ledger bookkeeping: position incidence `<= 5`, ordered
  overlapping pairs `<= 30L` at `L = 400`, `30 * 55^3 = 4991250`, the
  `1/115` minimum.
* **G** the lcm quantisation on `F_L`/`T_L`: `G`-quantum `= 1/lcm`, letter
  `l1` distance `= 4/lcm`.
* **H** the two-block proportional pair: lengths, `gcd = 2`, coprime reduced
  lengths, proportional compositions `c_S = a d`, `c_T = b d` with
  `sum d = g`, and a nonzero lag-`(L-1)` pair-frequency difference that is a
  multiple of `g/(h_S h_T)`.
* **I** the `L = 12` count-matching survivor: length, doubled letter and
  adjacency counts, equal lag-`(L-1)`/`(L-2)` frequencies, primitivity and
  singleton fibre (BEST).

Block J prints the float Chernoff ratios of Sec. 5. Finite checks are evidence
for the finite instances and endpoint inequalities; universal statements
(`L >= 400`, all rivals) are the arguments in the text.

## 8. What is proved, what is imported, what is open

**Proved here:** Lemma 3.1 (window-variance identity), Theorem 3.2 (sparse-truth
`L`-factor lower bound), Proposition 6.1 (conditional list certificate with
constants).

**Imported (audited):** the lcm theorem; the Bernstein/Chernoff lemmas; the
`F_L` slice bounds; the adjacent-slice `Theta`; the family upper bound;
Definition P/V, `X5(2)`-`X5(3)`; the shared `VERIFY_u`; the nstar8 cross-length
bounds and their exact missed class.

**Finite computations (evidence only):** the 126 exact checks and Block J of
`verify_506_r2_open_wstar.py`.

**Open:** deciding `W*` within a constant for every unequal pair class (in
particular the letter-matching and clustered cases); the lcm-scale pair
question; the `O(nL)` candidate list and its size bound; `(P-sound)` and
`(P-complete)` on `R2_open'`; full `X8'` and milestone 2.

**Failed approaches (recorded, not evidence).** (i) The per-coordinate
product-marginal bound `KL(q_S||q_T) >= sum_i KL((q_S)_i||(q_T)_i)`: it is
false (the product of marginals is not a pushforward of the joint); the true
one-coordinate bound gives only the lcm scale. (ii) The letter-count ledger for
clustered truths: `Var_X(N_a(X)) = Theta(L^2)` (Lemma 3.1). (iii) Bounding the
candidate list by matching a fixed finite statistic set: refuted by the
`L = 12` survivor. (iv) Two-block and equal-frequency proportional pairs as
lcm-scale witnesses: at small `L` they sit at `>= 0.70 L g^2/H^4`.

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
  `C >= (lambda^2/(96(k+2))) L g^2/H^4` (Thm 3.2). With the imported bounds,
  `W* = Theta(L g^2/h^4)` on the sparse/mismatch classes (including `F_L` and
  the adjacent slice), and `Omega(g^2/h^4) <= W* <= O(L g^2/h^4)` in general;
  for letter-matching rivals only the lcm scale is proved from below. No
  lcm-scale pair was found (finite evidence at `L = 4..8`, smallest ratio
  `0.70`); none is excluded. (b) **List not constructed.** The conditional
  certificate is proved with constants (Prop. 6.1) on the `F_L` slice where
  `W*` is pinned; containment and the `2^{c'u}` size bound are open. Exact
  finite findings: lag-`(L-1)`/`(L-2)` pair frequencies separate all tested
  count-matching rivals at `L <= 16`, but a primitive singleton-fibre
  count-matching survivor exists at `L = 12`, so count matching alone cannot
  bound the list.
* **Epistemic class.** Proved analytic results (Lemma 3.1, Theorem 3.2,
  Proposition 6.1) conditional on audited imports at their scopes; exact
  finite computations (126 checks); float evidence clearly labelled (Block J);
  explicit open statements. No Lean, no manuscript change, no milestone
  completion, no impossibility proof.
* **Assumptions.** `#506` scope lock; exactly `eps = 1/20`; `C_506`, `R2`,
  `R2_open'` as quoted; Definition P/V and the shared `VERIFY_u`; the audited
  support/TV theorem with cross-length `p_S != p_T`; the audited
  Bernstein/Chernoff lemmas; `X5(2)` with `c_B = 1/52500` and `X5(3)`.
* **Evidence.** The proofs of Secs. 3, 4 and 6.1;
  [verify_506_r2_open_wstar.py](verify_506_r2_open_wstar.py) (126 exact checks
  plus the labelled evidence block); the notes and audits cited in Sec. 1, at
  `origin/optimal-noisy` `5e477498`.
* **Failed approaches.** As listed in Sec. 8.
* **Recommended next packet.** (i) Prove or refute `Var_X(N_a(X)) = O(L)`
  for every near-minimal pair by a stability argument (a close pair forces a
  structured truth), or find a clustered pair with `C = o(L g^2/H^4)`; the
  letter-matching class with `h_T = Theta(L)` is the first target. (ii) Look
  for the lcm-scale pair among letter-matching pairs, where the proved lower
  bound is only `~1/h_T^2`. (iii) For the list, use the full read likelihood
  rather than count matching, or prove a size bound using the structure of
  near rivals at `tau = Theta(W*)`.
* **Branch and commit.** `research/506-s49-r2wstar-20261212`, based on
  `origin/optimal-noisy` at `5e477498`; the verifier and this note are
  committed on the branch (signed), not merged.

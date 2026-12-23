# X10 O7 interior: antipodal membership for every even h, interior ordered 2-mer separation at the benchmark budget, and ZC interior mean-blindness

Status: **research note, new partial result (one concrete interior-coordinate
candidate: a pair-level separation at the antipodal family, an exact ZC
mean-blindness theorem and an exact r-threshold); not yet independently
audited. O7 stays OPEN and E27 keeps its label; no milestone completion is
claimed.** Session 50, 2026-12-23, branch `research/506-s50-o7interior-20261223`,
based on `origin/optimal-noisy` (`fdf4c27b`). It takes the next packet
recommended by the merged o7-orient audit (R-O7OR-1--R-O7OR-6):
"a candidate using interior coordinates (not endpoint-only) with both an
orientation-odd and an orientation-even component, e.g. a mixed ordered
`r`-mer aggregate at the antipodal family, checking membership of the
antipodal pair for all even `h` ...; plus the quantitative question whether any
orientation-odd statistic can separate the reversal family at `C N*` at the
`B = L` scale". The results are: (1) the antipodal pair `x = A^{h-2}CG`,
`g = rev(x)` is in class, in two distinct classes, for **every** even
`h >= 6` (Theorem 1; o7orient had verified only `h = 6, 8`); (2) the ordered
adjacent-pair aggregate `V_ord` - the concrete interior-coordinate candidate
with both an orientation-odd part `N - N^T` and an orientation-even part
`N + N^T` - separates the antipodal pair at the benchmark budget `C_0 N*`
for every even `h <= 59471` (both errors at most `2^-95` at the pinned
`h = 38722`), although every endpoint-based statistic is blind on the same
pair (Theorem 2); (3) at ZC
every ordered `r`-mer feature with `r <= L-1` has zero mean difference, so the
whole interior aggregate is mean-blind there and ZC still forces an endpoint
component (Theorem 4); (4) the conjunction `V_ord and V_end` is
`(P-complete)+(P-sound)` at **both** stress instances (Theorem 5); (5) at the
`B = L` scale the reversal family is separable at `C N*` by the same
orientation-odd aggregate (Corollary 6), so it is not a bottleneck there.
Exactly `epsilon = 1/20` symmetric substitution; no Lean; no manuscript change.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
No other noise rate is considered.

Open-leaf context: O7 and E27 in [m2-gap-map-506.md](m2-gap-map-506.md);
Definition P/V in [composition3-promise-506.md](composition3-promise-506.md)
§3.2 and the shared verifier interface in
[shared-verify-composition-506.md](shared-verify-composition-506.md).

Sources read (repaired/audited forms, on `origin/optimal-noisy`): the scope
lock above; the O7/E27 entry; [x10-o7-orient-506.md](x10-o7-orient-506.md) and
[x10-o7-orient-506-review.md](x10-o7-orient-506-review.md) (R-O7OR-1--R-O7OR-6:
antipodal endpoint obstruction, ZC antisymmetric blindness, reversal
boundary); [x10-o7-agg-506.md](x10-o7-agg-506.md) (ZC exact structure, endpoint
separation, reversal boundary for per-read aggregates);
[x10-o7-off-506.md](x10-o7-off-506.md) (`W_r(g)`-projection obstruction);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(Definition V, the `2 x 10^15` composition constants, `c_B = 1/52500`,
`c_= = 10^-8`); [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
(audited: `10^{-8} L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)`);
[b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) §0 (the reflection identity,
audited). No `BTAG`, Lemma SEP, fixed-order/sub-`L/8`, `T(g)`- or
`W_r(g)`-projection, and no endpoint-only reversal-invariant aggregate is
retried at its ruled-out scope.

Companion finite verifier:
[verify_506_x10_o7_interior.py](verify_506_x10_o7_interior.py) (standard
library only; integers and `Fraction`s; no randomness; no floating point in
any decision; no substring tests; own code). Default run:
`OK (x10-o7-interior-506, 5154 checks)`; `--mutate` adds nine semantic
mutation checks: `OK (x10-o7-interior-506, 5163 checks, mutations included)`.
Under one second, a few tens of MB.

Labels: **proved here**, **imported audited** (named note with an independent
PASS audit, at that scope), **imported standard**, **verified finite** (exact
bounded computation; listed instances only), **computed exact**, **open**,
**boundary/obstruction**.

## 0. Result

Setting: `Sigma = {A,C,G,T}`, `epsilon = 1/20`, `K(a,a) = 19/20`,
`K(a,b) = 1/60` for `a != b`, `p_x(w) = D_w(x)/|x|` the normalised length-`L`
window spectrum of the circular word `x`, `q_x = K^{tensor L} p_x`,
`T(x) = supp(p_x)`, `C_506(L)` the truth class of the scope lock, `N*` the
minimax sample requirement. `(PV)` is the pairwise reading of Definition P
(imported audited): for a fixed candidate `g` and truth `S`, `(P-complete)`
requires `Pr_g[V accepts g] >= 1-alpha` and `(P-sound)` against `S` requires
`Pr_S[V accepts g] <= alpha` at the relevant error level.

Family (used in Theorems 1-3, 5, Corollary 6):
`x_h = A^{h-2} C G`, `g_h = rev(x_h) = G C A^{h-2}`; the **antipodal instance**
is `h` even, `L = h/2+1`, `B = h`.

1. **Theorem 1 (antipodal membership for every even h; proved here).** For
   every even `h >= 6` with `L = h/2+1`: `x_h` is primitive, its `L`-window
   fibre is exactly its rotation class (size `h`), `g_h` is primitive with
   fibre its rotation class, and `g_h` is not a rotation of `x_h`. Hence
   `x_h, g_h in C_506(L)` in two distinct classes, for every even `h`.
   o7orient Remark 4.1 verified the instances `h = 6, 8` only.

2. **Theorem 2 (interior ordered adjacent-pair separation at the antipodal
   family; proved here, pinned computed exact).** Let `V_ord(g,Y)` accept iff
   `|N_{ab}/(n(L-1)) - P^{(2)}_g(a,b)| <= P^{(2)}_g(a,b)/20` for all 16
   ordered pairs `(a,b)`, where `N_{ab}` counts adjacent ordered pairs in the
   reads and `P^{(2)}_g(a,b) = Pr_{Z~q_g}[Z_0=a, Z_1=b]`. Then `V_ord` is
   deterministic and worst-case `O(nL)`, every cell has mass in
   `[1/3600, (19/20)^2]` under every read law, and for every even `h` with `6 <= h <= 59471`
   and `L = h/2+1`, at `n = C_0 4h^4(h+3)`, `C_0 >= 1` (so `n >= C_0 N*(h,L,1/8)`
   by `X5(2)`),
   `Pr_{g_h}[V_ord accepts] >= 1 - 32 exp(-n/2928000)` and
   `Pr_{x_h}[V_ord accepts] <= exp(-E)`, `E = n p (z-1)^2/(2z)`,
   `p = P^{(2)}_{x}(G,C) = P^{(2)}_g(G,C) - 196/(225h)`,
   `z = (19/20) P^{(2)}_g(G,C)/p`. At the pinned `h = 38722` (`L = 19362`),
   `E >= 10^16` and `32 exp(-n/2928000) <= 2^-95`, so both errors are at most
   `2^-95`. The condition `(19/20)P_g > p` is exactly `h < 59472`: it holds at
   `h = 59471`, is an equality at `h = 59472`, and fails at `h = 59473`.
   Meanwhile the endpoint marginal is symmetric at the same instance
   (`P_x(a,b) = P_g(a,b)` for `(a,b) = (Y_0,Y_{L-1})`, o7orient Theorem 3,
   imported audited; verified finite here at `h = 6, 8, 10`), so this is a
   separation by interior coordinates where endpoint coordinates see nothing.

3. **Theorem 3 (r-threshold and the even part; proved here).** At the
   antipodal family, `r = 1` is blind: the letter-composition aggregate is
   reversal-invariant (o7orient Theorem 1, imported audited, and at this pair
   the two words have the same letter multiset). `r = 2` separates (Theorem
   2). The threshold is exactly `r = 2`. Moreover for every sample
   `N_{ab}(rev Y) = N_{ba}(Y)`, so the orientation-even part `N + N^T` has the
   same law under `x` and under any rotation of `rev(x)`, and the
   orientation-odd part `N - N^T` changes sign in law and mean; hence no
   function of the even part alone separates the family, and any separation
   by a function of `N` uses the odd part (R-O7IN-5: this is the precise
   statement, not "all separating power is in `N - N^T`" for a joint
   function of both parts).

4. **Theorem 4 (ZC interior mean-blindness; proved here).** For the ZC pair
   `S = A^{L+5}C`, `g = A^{L+12} C A^{L-2} C` and
   `D = q_S - q_g = (98/(225h)) alpha^{(x)(L-2)} (x) (delta_C-delta_A) (x)
   (delta_A-delta_C)`, every per-read feature `phi` that does not depend on
   both endpoints satisfies `sum_y D(y) phi(y) = 0`. In particular every
   ordered `r`-mer feature with `r <= L-1` is mean-blind at ZC, and so is
   every interaction kernel `f = sum_k phi_k (x) psi_k` whose factors are such
   features. The ordered adjacent-pair aggregate is therefore mean-blind at
   ZC, while the endpoint pair has the audited nonzero gap `98/(225h)` on the
   `(C,C)` and `(A,A)` cells, both `-98/(225h)` (o7agg Theorem 1, imported audited). Verified
   finite at `L = 2..5`.

5. **Theorem 5 (the mixed candidate at both stress instances; proved here).**
   Let `V_end(g,Y)` be the ordered endpoint band of o7orient Proposition 5
   (all 16 cells, `|N^{(e)}_{ab}/n - P_g(a,b)| <= P_g(a,b)/20`) and
   `V_mix = V_ord and V_end`. Then `V_mix` is deterministic and `O(nL)`, and
   it is `(P-complete)` and `(P-sound)` with both errors at most `2^-94` at
   the ZC instance (`L = 19362`, `n = C_0 4m^4(m+3)`, `m = 2L+12`) and at the
   antipodal instance (`h = 38722`, `L = 19362`, `n = C_0 4h^4(h+3)`), at
   `n >= C_0 N*(B,L,1/8)`. At each instance soundness is carried by one
   component and completeness by both. This is a pair-level stress pass on
   two explicit in-class instances, not a shared certificate.

6. **Corollary 6 (the B = L scale; proved here).** At `h = L` (so `x_L =
   A^{L-2}CG` is in `C_506(L)` automatically), the same `V_ord` is
   `(P-complete)` and `(P-sound)` against `rev(x_L)` with both errors at most
   `2^-95` at `n = 2^20 L (t+2)`, `t = 3`, at `L = 19362` and (verified finite) for every `L in [59,1200]`. Since
   `N*(L,L,delta) >= 10^{-8} L(t+ln L)` (imported audited, and formalized in
   `Noisy5LowerBoundAssembly.feasible5U_NstarLB_le`), this `n` is at most
   `2 x 10^14 N*`, so the separation holds at `C N*` with `C = 2 x 10^14`.
   The reversal family at the `B = L` scale is therefore not a bottleneck for
   an orientation-odd `O(nL)` statistic; `N*(L,L) = Theta(L(t+ln L))` is
   dictated by other pairs.

7. **Not done.** No shared `(P-sound)` certificate is constructed, no
   uniform `B`-scaled separation lemma over all truths and all wrong
   candidates is proved, and O7/E27 remain **OPEN**.

## 1. Setting and imports

As in [x10-o7-orient-506.md](x10-o7-orient-506.md) §1. Imported audited
facts at their cited scope:

- **(R)** The reversal pushforward: `q_{rev x}(y) = q_x(rev y)` (o7agg
  Lemma 3, audited; the reflection identity of
  [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) §0 at `J = [0,L-1]`).
- **(T1)** Theorem 1 of o7orient, audited: if `F(rev Y) = F(Y)` for every
  sample then `F` has the same law under `x` and under any rotation of
  `rev(x)`; for a per-read aggregate the mean identity
  `E_x[T] - E_{x'}[T] = n sum_y q_x(y)(phi(y)-phi(rev y))` holds.
- **(T3)** Theorem 3 of o7orient, audited: at even `h`, `L = h/2+1`, every
  function of the ordered or unordered endpoint counts of the sample has the
  same law under `x` and `rev(x)` (the ordered endpoint marginal is
  symmetric).
- **(T4)** Theorem 4 of o7orient, audited: `D(rev y) = D(y)` and every
  antisymmetric per-read feature is mean-blind at the ZC pair.
- **(ZC)** Theorem ZC / Remark ZC-1 of [x10-o7-sep-506.md](x10-o7-sep-506.md),
  audited: at `L = 19362`, `m = 2L+12`, `B = m`, `n = C_0 4 m^4 (m+3)`,
  `u = 3`, the ZC pair satisfies `S,g in C_506(L)`, `g` not a rotation of
  `S`, `h = |S| <= B` and `n >= C_0 N*(B,L,1/8)` (pinned for `C_0 <= 10^12`).
- **(ZC-T1)** Theorem 1 of o7agg, audited: the tensor form of `D` quoted in
  Theorem 4.
- **(ZC-E)** Theorem 2 and Proposition 5 of o7agg/o7orient, audited: the
  endpoint aggregate separates the ZC pair with both errors at most `2^-95`
  at the pinned budget.
- **(X5)** `N* >= c_B B^4 t/L` for `B > L` with `c_B = 1/52500`
  (`X5(2)`, audited; formalized) and `N* >= c_= L(t+ln L)` at `B = L` with
  `c_= = 10^-8` (`X5(4)`, audited;
  `Noisy5LowerBoundAssembly.feasible5U_NstarLB_le`).
- **(NS)** [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md),
  audited: `10^{-8} L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)`.

Imported standard: `K(a|z) = 1/60 + (14/15) 1{z=a}`; Bernstein's and
Chernoff's inequalities; `ln z >= 2(z-1)/(z+1)`; `exp(-s) <= 2^{-s}`;
`e^s >= 1+s+s^2/2` (used only to justify `ln 2 <= 3/4`).

## 2. Membership of the antipodal pair for every even h

Throughout, `x = x_h = A^{h-2}CG` and `g = g_h = rev(x) = G C A^{h-2}`.

**Theorem 1 (membership; proved here).** *Let `h >= 6` be even and
`L = h/2+1`. Then `x` and `g` are primitive, `D_L(y) = D_L(x)` implies that
`y` is a rotation of `x`, `D_L(y) = D_L(g)` implies that `y` is a rotation of
`g`, and `g` is not a rotation of `x`. Hence `x, g in C_506(L)`.*

*Proof.* Primitivity: `x` has exactly one `C`; a period `d` maps that position
to itself, so `h | d`. Same for `g`.

Fibre: let `y` be circular of length `h` with `D_L(y) = D_L(x)`. Counting
letter occurrences over windows (each position lies in exactly `L` windows)
gives `L #C(y) = L #C(x) = L`, so `#C(y) = 1`; likewise `#G(y) = 1`. The
number of windows containing both letters is determined by the multiset:
for two positions at cyclic distance `d`, it is
`max(0,L-d) + max(0,L-(h-d))`. For `h = 2L-2` and `L >= 4` this equals
`L-1` only at cyclic distance `1`, i.e. `d in {1, h-1}` (for `2 <= d <= L-2`
it is `L-d`, at `d = L-1` and `d = L` it is `2`, and for the remaining `d`
the value is smaller or is the symmetric distance), and `x` has its two
letters adjacent, so `y` has them adjacent too: `y` is a rotation of
`A^{h-2}CG` or of `A^{h-2}GC`. The orientation is read off the multiset: the
`L-1` windows of `x` containing both letters are `A^s C G A^{L-2-s}`,
`0 <= s <= L-2`, each containing the substring `CG`, while those of
`A^{h-2}GC` are `A^s G C A^{L-2-s}`, each containing `GC` and none
containing `CG`; the two multisets are disjoint and `x` has `L-1` windows
of the first kind, so `D_L(y) = D_L(x)` forces the `CG` orientation, i.e.
`y` is a rotation of `x`. (The remaining windows need not coincide - for
`A^{h-2}GC` the `C`-only window is `C A^{L-1}`, not `A^{L-1}C` - but they
are not needed; R-O7IN-3.) The same argument with `g` (whose windows are the
reverses) gives its fibre.

Non-rotation: rotations of `x` have `C` immediately followed by `G`; `g` has
`G` immediately followed by `C` and no `CG`, so `g` is not a rotation of `x`.

The verifier checks the census exhaustively at `h = 4, 6, 8` and every
structural step for all even `h in [6, 120]`. `[]`

**Remark 1.1.** The proof uses only `h = 2(L-1)`, i.e. exactly the antipodal
family of o7orient Theorem 3, so Theorems 2-3 below and the endpoint
obstruction are about the same family. At `h = L` membership is automatic
(every primitive word of length `L` is in `C_506(L)`), which is used in
Corollary 6.

## 3. The ordered adjacent-pair aggregate

**Definition 1 (ordered adjacent-pair aggregate; defined here).** For a
sample `Y = (Y_1,...,Y_n)` and a candidate `g`,
`N_{ab} = #{i, j : 0 <= j <= L-2, (Y_i)_j = a, (Y_i)_{j+1} = b}` and
`P^{(2)}_g(a,b) = Pr_{Z ~ q_g}[Z_0 = a, Z_1 = b]`. The verifier `V_ord(g,Y)`
accepts iff `|N_{ab}/(n(L-1)) - P^{(2)}_g(a,b)| <= P^{(2)}_g(a,b)/20` for
every ordered pair `(a,b) in Sigma^2`. Its odd and even components are
`N - N^T` and `N + N^T`.

**Lemma 1 (mass, cost; proved here).** For every circular `x` and every
ordered pair, `1/3600 <= q_x(a,b) <= (19/20)^2`. `V_ord` runs in worst-case
`O(nL)` word-RAM time and its decision uses `O(1)` integers per read after an
`O(|g|L)` preprocessing.

*Proof.* `q_x(a,b) = sum_v p_x(v) K(a|v_0)K(b|v_1)` is an average of products
of two channel entries, each in `[1/60, 19/20]`. Cost: `O(|g|L)` for the
spectrum of `g` and `P^{(2)}_g`, then one pass over the reads, `O(1)` per
letter pair, inside the mandatory `O(nL)` input scan. `[]`

**Lemma 2 (exact cell identities; proved here).** For every `h >= 2`,
`L >= 2`:

```
P^{(2)}_{x_h}(C,G) = P^{(2)}_{g_h}(G,C) = (1/h)[ (19/20)^2 + (h-1)/3600 ]
P^{(2)}_{x_h}(G,C) = P^{(2)}_{g_h}(C,G) = (1/h)[ 2(19/20)(1/60) + (h-2)/3600 ]
P^{(2)}_{x_h}(C,G) - P^{(2)}_{g_h}(C,G) = 196/(225h) = -[ P^{(2)}_{x_h}(G,C) - P^{(2)}_{g_h}(G,C) ] .
```

*Proof.* `P^{(2)}_x(a,b) = (1/h) sum_i K(a|x_i) K(b|x_{i+1})`. For `x_h` and
`(a,b) = (C,G)` the two factors are maximal (`19/20`) at the same unique `i`
(the `C` is followed by the `G`), and every other term is `1/3600`. For
`(a,b) = (G,C)` the maxima occur at two different `i`, and every other term
is `1/3600`. For `g_h` the roles are exchanged. Finally
`(19/20)^2 - 2(19/20)(1/60) + 1/3600 = (19/20-1/60)^2 = (14/15)^2 = 196/225`. `[]`

**Theorem 2 (separation at the antipodal family; proved here).** *Let `h` be
even, `h <= 59471`, `L = h/2+1`, `B = h`, `n = C_0 4h^4(h+3)` with
`C_0 >= 1`. Then `n >= C_0 N*(h,L,1/8)` and*

```
Pr_{g_h}[V_ord accepts] >= 1 - 32 exp(-n/2928000) ,
Pr_{x_h}[V_ord accepts] <= exp(-E) ,  E = n(L-1) p (z-1)^2/(2z) ,
p = P^{(2)}_{x_h}(G,C) ,  z = (19/20) P^{(2)}_{g_h}(G,C)/p .
```

*At the pinned `h = 38722`: `E >= 10^20`, `32 exp(-n/2928000) <= 2^-95`, so
both errors are at most `2^-95`.*

*Proof.* Budget: `(X5)` with `B = h > L`, `t = 3`, gives
`N* >= h^4/(17500 L)`; and
`n 17500 L/h^4 = 4 C_0 (h+3) 17500 L >= 1`.

Completeness: under `g`, `Z_i = sum_{j=0}^{L-2} 1{(Y_i)_j (Y_i)_{j+1} = (a,b)}`
are iid in `[0,L-1]` with mean `(L-1)P` (the read law `q_g` is stationary under
cyclic shifts of the read, so every adjacent pair has the law `P`) and
variance at most `(L-1)^2 P` (since `Z_i^2 <= (L-1) Z_i` pointwise).
Bernstein with `t = (L-1)P/20` gives per cell
`2 exp(-n P /400/(2+1/30)) = 2 exp(-3nP/2440)`, and `P >= 1/3600` with a
union over 16 cells gives `32 exp(-n/2928000)`.

Soundness: acceptance forces `N_{GC}/(n(L-1)) >= (19/20)P^{(2)}_g(G,C) = a`.
Under `x` the mean is `p < a` for `h <= 59471`: by Lemma 2,
`a - p = 196/(225h) - P^{(2)}_g(G,C)/20`, which is positive exactly for
`h < 59472` (the verifier pins the sign at `59471`, the exact equality at
`59472` and the failure at `59473`). The multiplicative Chernoff bound for
the per-read sums `Z_i in [0,L-1]` with mean `(L-1)p` at threshold
`(L-1)a = (1+eta)(L-1)p`, `eta = z-1`, applied to `Z_i/(L-1) in [0,1]`,
gives `exp(-n p (z ln z - z + 1)) <= exp(-n p (z-1)^2/(2z))` since
`ln z >= 2(z-1)/(z+1)`. (The factor `(L-1)` cancels: the exponent of a
`[0,L-1]`-valued sum is the `[0,1]` exponent, not `(L-1)` times it -
R-O7IN-1.)

Pins: exact rational comparisons in the verifier; `2^-95` via
`E >= 95 ln 2` and `ln 2 <= 3/4` (`e^{3/4} >= 1+3/4+9/32 > 2`). `[]`

**Remark 2.1 (contrast with the endpoint obstruction at the same pair).** At
the same instances the endpoint marginal is symmetric and equal for `x` and
`g` ((T3), imported audited; verified finite at `h = 6, 8, 10` in the
verifier), so every function of the endpoint counts is blind, while the
adjacent-pair marginals differ (`P_x != P_g`, verified finite). The interior
coordinate is what separates.

**Theorem 3 (the r-threshold; proved here).** *At the antipodal family the
letter-composition aggregate (`r = 1`, `M_1`) is blind, while an ordered
`r = 2` aggregate separates (Theorem 2). For every sample,
`N_{ab}(rev Y) = N_{ba}(Y)`; hence the even part `N + N^T` is reversal
invariant, has the same law under `x` and under any rotation of `rev(x)`,
and `E_x[N+N^T] = E_{g}[N+N^T]`, while the odd part satisfies
`E_x[N-N^T] = -E_{g}[N-N^T]`.*

*Proof.* `M_1` is a function of the letter multiset, which is reversal
invariant, so `(T1)` applies; at this pair the two words have the same letter
multiset. The identity `N_{ab}(rev Y) = N_{ba}(Y)` is coordinatewise. `[]`

## 4. Interior mean-blindness at ZC

**Theorem 4 (proved here).** *Let the ZC pair be as in the scope lock,
`h = L+6`, and `D = q_S - q_g`. Let `phi : Sigma^L -> R` be a per-read
feature that does not depend on both endpoints, i.e.
`phi(y) = f(y_0,...,y_{L-2})` or `phi(y) = f(y_1,...,y_{L-1})` (or `phi`
depends only on interior coordinates). Then `sum_y D(y) phi(y) = 0`. In
particular every ordered `r`-mer feature with `r <= L-1` satisfies this, and
every interaction kernel `f(y,z) = sum_k phi_k(y) psi_k(z)` whose factors are
such features has `E_S[F_f] = E_g[F_f]`.*

*Proof.* By (ZC-T1),
`D(y) = (98/(225h)) alpha^{(x)(L-2)}(y_1..y_{L-2}) (delta_C-delta_A)(y_0)
(delta_A-delta_C)(y_{L-1})`. If `phi` does not depend on `y_{L-1}`, the factor
`sum_{y_{L-1}} (delta_A-delta_C)(y_{L-1}) = 0`; if it does not depend on
`y_0`, the other factor sums to zero. An `r`-mer at positions `j..j+r-1`
includes both endpoints only if `j = 0` and `r = L`. For the kernel: by the
o7orient Theorem 4 expansion (R-O7OR-2, for the symmetric part),
`E_S[F]-E_g[F] = 2C(n,2) sum D(y) q_g(z) f_s(y,z) + C(n,2) sum D(y)D(z) f_s(y,z)`;
each term is a finite linear combination of `sum D phi_k` factors, all zero.
`[]`

**Remark 4.1 (what Theorem 4 does and does not say).** It is a mean
statement, not a full-law statement: `V_ord` is mean-blind at ZC, so it cannot
be the shared `(P-sound)` check on its own, but its fluctuations there are
not obstructed by this theorem. It also says that the ZC stress test forces
an endpoint component, exactly as o7orient Theorem 4 forced an
orientation-even one. Verified finite at `L = 2..5` (788 interior features at
`L = 5`, all zero, and the endpoint cells nonzero).

## 5. The mixed candidate at the two stress instances

**Theorem 5 (proved here).** *Let `V_end` be the ordered endpoint band of
o7orient Proposition 5 and `V_mix = V_ord and V_end`. `V_mix` is
deterministic and worst-case `O(nL)`. At the ZC instance (`L = 19362`,
`m = 2L+12`, `B = m`, `n = C_0 4m^4(m+3)`, `C_0 >= 1`, pinned for
`C_0 <= 10^12` by `(ZC)`) and at the antipodal instance (`h = 38722`,
`L = 19362`, `B = h`, `n = C_0 4h^4(h+3)`) both*

```
Pr_{candidate}[V_mix accepts] >= 1 - 2^-94 ,   Pr_{truth}[V_mix accepts] <= 2^-94 .
```

*Proof.* Completeness: at each instance both components accept the candidate
with probability at least `1-2^-95` (Theorem 2 here for `V_ord`; Bernstein
for `V_end` around its own mean, all cells of mass at least `1/3600`; at ZC
o7agg Theorem 2 / o7orient Proposition 5), and a union bound gives
`1-2^-94`. Soundness: at the ZC instance `V_end` rejects the truth with
probability at least `1-2^-95` (o7agg Theorem 2 / o7orient Proposition 5);
at the antipodal instance `V_ord` rejects the truth with probability at least
`1-2^-95` (Theorem 2). In both cases
`Pr_truth[V_mix accepts] <= Pr_truth[that component accepts] <= 2^-95`. `[]`

**Remark 5.1.** The conjunction is the point: a disjunction would not be
sound at ZC (`V_ord` accepts under both `S` and `g` there, by Theorem 4 and
completeness), and would not be sound at the antipodal instance (`V_end` is
blind there, (T3)). This is still a pair-level stress pass: it says the
candidate survives the two audited obstructions at their instances, not that
it is a shared `(P-sound)` certificate for the benchmark.

## 6. The B = L scale

**Corollary 6 (proved here at the pin, verified finite on a range).** *Let
`h = L`, `x = A^{L-2}CG`, `g = rev(x)`, `t = 3` and `n = 2^20 L (t+2)`. At
`L = 19362`, `Pr_g[V_ord accepts] >= 1-2^-95` and
`Pr_x[V_ord accepts] <= 2^-95`; the same two exact rational inequalities are
verified for every `L in [59,1200]`. Since `n <= 2 x 10^14 N*(L,L,1/8)` by
`(X5)(4)` and `t+2 <= (5/3)(t+ln L)`, the separation holds at `C N*` with
`C = 2 x 10^14`.*

*Proof.* `x, g in C_506(L)` for `L >= 3`: at `h = L` the fibre is the
rotation class for every primitive word, both words are primitive, and `g`
is not a rotation of `x` for `L >= 3`. Lemma 2 is independent of `L` and
gives the same cell values, so the Bernstein and Chernoff parts of the proof
of Theorem 2 apply verbatim with `h = L` (they use only Lemma 2, not
`L = h/2+1`); the displayed thresholds are checked exactly in the verifier.
Budget:
`n/N* <= 2^20 L(t+2)/(10^{-8} L(t+ln L)) = (2^20/10^{-8})(t+2)/(t+ln L)` and
`t+2 <= (5/3)(t+ln L)` for `t >= 3`, giving `(5/3) 2^20 10^8 < 2 x 10^14`. `[]`

**Remark 6.1 (the boundary this gives and the one it does not).** At the
`B = L` scale the reversal pair is separable at `C N*`: the reversal family
is not what makes `N*(L,L)` large (that is `(NS)` and other pairs). The
constant `C = 2 x 10^14` is far from sharp; whether `C = O(1)` or even `1`
suffices is open. The exact KL divergence of the pair at `h = L` is not
established asymptotically here; `O(1)` reads would suffice if it stayed
bounded below, which is recorded as open, not claimed.

## 7. What this does not give

No shared `(P-sound)` certificate is constructed; no `B`-scaled separation
lemma uniform over all truths and all wrong candidates is proved. Theorems
2 and 5 are pair-level statements on explicit in-class instances. Theorem 4
is a mean statement, not a lower bound. `(O3)`, Lemma W in general,
`(H-cov)`, `(6.1)` for `L >= 601`, the pair form and O7/E27 remain **OPEN**.
No lower bound and no milestone completion is claimed, and no noise rate
other than `1/20` is considered.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_o7_interior.py` (exact, own code):

- `[A]` the antipodal fibre census, exhaustive over all words at `h = 4, 6, 8`:
  the fibre is the rotation class of size `h`, both words are primitive,
  `rev(x)` is not a rotation.
- `[B]` the structural membership proof for every even `h in [6,120]`: the
  `A^L` multiplicity `h/2-2`, distinctness of the other windows, one `C`-only
  and one `G`-only window, `L-1` windows with both letters, the exact
  distance-forcing function, and the disjointness of the `CG` and `GC`
  both-window sets.
- `[C]` the exact adjacent-pair marginals at `h = 6, 8, 10`: the gap
  `196/(225h)` in both signs, the closed forms, the mass range, the
  normalisation, and the contrast (equal endpoint marginals, different
  adjacent-pair marginals).
- `[D]` the pinned instance `h = 38722`: `a > p`, `E >= 10^16`, the
  completeness exponent `>= 105`, the exact budget ratio `70000 L (h+3)`, and
  the exact boundary (`a > p` at `59471`, equality at `59472`, failure at
  `59473`).
- `[E]` ZC interior mean-blindness at `L = 2..5`: every ordered `r`-mer
  feature with `r <= L-1` that misses an endpoint has zero mean difference,
  deterministic product features too, while the endpoint pair has the
  audited nonzero gap.
- `[F]` the `h = L` instance: primitivity, non-rotation, the same gap at
  `h = 6, 8, 10`; at `L = 19362` the pinned exponent, completeness and the
  `X5(4)` budget check; and the Corollary 6 thresholds at every `L` in
  `[59,1200]`.
- `[G]` (`--mutate` only) nine checks over six wrong variants: a flipped
  soundness cell, the full gap as a control against a half gap, a wrong
  antipodal distance, an orientation swap in the membership proof, a wrong
  channel (both as a non-stochastic row and against the correct row sum), and
  an endpoint feature claimed interior are each detected.

Peak memory is a few tens of MB and the default run is under a second.

## Ledger

**Question.** After the merged o7-orient audit, deliver the smallest decisive
step for one concrete interior-coordinate candidate with both an
orientation-odd and an orientation-even component, computable in `O(nL)`:
a `(P-complete)+(P-sound)` separation at `C N*` on an explicit in-class
family matching Definition P/V, a certified obstruction for the candidate
class, or a sharp quantitative boundary at the `B = L` scale - at exactly
`epsilon = 1/20`, without retrying `BTAG`, Lemma SEP, fixed-order/sub-`L/8`,
`T(g)`/`W_r(g)`-projections or endpoint-only reversal-invariant aggregates.

**Result.** (i) The antipodal pair `A^{h-2}CG`/`rev` is in class in two
distinct classes for every even `h` (Theorem 1), extending the verified
instances `h = 6, 8`. (ii) The ordered adjacent-pair aggregate `V_ord` -
interior coordinates, odd part `N-N^T`, even part `N+N^T` - separates the
antipodal pair at `C_0 N*` for every even `h <= 59471` with the exact
boundary `h = 59472` (both errors at most `2^-95` at the pinned
`h = 38722`), while endpoint statistics are blind there (Theorem 2,
Remark 2.1). (iii) The `r`-threshold is exactly
`r = 2`, and the even part is reversal-blind (Theorem 3). (iv) At ZC every
ordered `r`-mer feature with `r <= L-1` is mean-blind (Theorem 4), so ZC
forces an endpoint component; the conjunction `V_ord and V_end` is
`(P-complete)+(P-sound)` at both stress instances (Theorem 5). (v) At
`B = L` the reversal family is separable at `C N*`, `C = 2 x 10^14`
(Corollary 6). O7/E27 remain **OPEN**.

**Epistemic class.** Proved here: Theorems 1-5, Lemmas 1-2, Remark 2.1,
Corollary 6 (elementary combinatorics, the channel's tensor structure,
Bernstein and Chernoff). Imported audited: (R), (T1), (T3), (T4), (ZC),
(ZC-T1), (ZC-E), (X5), (NS). Imported standard: the inequalities listed in
§1. Verified finite: the census at `h = 4, 6, 8`, the structural steps at
every even `h in [6,120]`, the exact marginals at `h = 6, 8, 10`, the ZC
interior sums at `L = 2..5`, the mutation checks. Computed exact: the pinned
exponents and the boundary `h = 59472`. Open: the shared certificate, the
uniform `B`-scaled separation lemma, O7.

**Assumptions.** The scope lock of issue #506 milestone 2 at exactly
`epsilon = 1/20`; Definition P/V; the repaired forms of the cited notes; no
new axiom/sorry/admit.

**Evidence.** This note; `verify_506_x10_o7_interior.py` (`5154` checks
default, `5163` with mutations, under a second, 28 MB peak); the
audited sources named in §1.

**Failed approaches.** Reversal-invariant per-read aggregates (o7agg), the
endpoint aggregate at the antipodal family (o7orient Theorem 3), the
`T(g)`- and `W_r(g)`-projections (o7proj/o7off), `BTAG`/Lemma SEP (o7sep),
fixed-order and sub-`L/8` families: all ruled out at their scope and not
retried. Within this packet: soundness of `V_ord` beyond `h = 59472` fails
at the exact `a > p` boundary; a disjunction `V_ord or V_end` is not sound at
either stress instance (each component is blind, or mean-blind, at the
other's instance); and no asymptotic KL lower bound for the `B = L` reversal
pair is proved.

**Recommended next packet.** An independent audit of this note. Then: a
candidate that combines the two coordinates inside one statistic (rather
than a conjunction of two band checks) and is proved sound against all
truths at an explicit `B`-scaled family; or the exact KL divergence of the
`B = L` reversal pair as `L -> infinity` (whether `O(1)` reads separate);
or a proof that the antipodal pair is the worst case for the interior
aggregate. Every candidate should still be checked against ZC and the
antipodal family, and against Definition P/V at the benchmark budget.

**Branch and commit.**
`research/506-s50-o7interior-20261223`, based on `origin/optimal-noisy`
(`fdf4c27b`); commits signed per `AGENTS.md`.

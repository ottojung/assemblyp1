# X10 O7 KL bound: a matching lower bound `KL >= 1/(4L)` for the `B = L` reversal pair

Status: **research note, new partial result (a matching `1/L` lower bound on
the KL divergence of the audited `B = L` reversal pair via a sub-Gaussian mgf
bound); not yet independently audited.** O7 stays **OPEN** and E27 keeps its
label; no milestone completion is claimed. Session 51, 2026-12-23, branch
`research/506-s50-o7klbound-20261223`, based on `origin/optimal-noisy`
(`b19e4b6b`). It takes the matching-lower-bound recommendation of the merged
o7combined audit (R-O7CO-1--R-O7CO-4): "a matching lower bound `KL >= c/L`
for the `B = L` reversal pair ... which would settle whether `Theta(L)` reads
are necessary". The results are: (1) the exact per-hidden-rotation mean
`E_i[z] = a = 36264704/12825` for every rotation `i` (Lemma 2.1; the audited
o7combined note proves the value, this note re-derives it with the
telescoping display); (2) a sub-Gaussian mgf bound
`E exp(t(z - E z)) <= exp((5/2) 57^4 L t^2)`, from a 5-colouring of the read
cycle and Hoeffding (Lemma 3.3); (3) the matching lower bound
`KL(q_x||q_g) >= 2a^2/(5 · 57^4 L) >= 1/(4L)` (Theorem 4.1); (4) for this pair
`Theta(L)` reads are necessary and sufficient: `n = o(L)` cannot separate
(imported audited) and `n = 40L` reads do, with sum error at most `1/8`
(Corollary 5.1). Exactly `epsilon = 1/20` symmetric substitution; no Lean; no
manuscript change.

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
lock above; the O7/E27 entry; [x10-o7-combined-506.md](x10-o7-combined-506.md)
and [x10-o7-combined-506-review.md](x10-o7-combined-506-review.md)
(R-O7CO-1--R-O7CO-4: the reflection step, the cross-term constants, the
budget range, the `[C]` verifier bound); [x10-o7-interior-506.md](x10-o7-interior-506.md)
and [x10-o7-interior-506-review.md](x10-o7-interior-506-review.md)
(R-O7IN-1--R-O7IN-5: Theorem 1 antipodal membership, Theorem 4 ZC interior
mean-blindness, Corollary 6, Remark 6.1); [x10-o7-orient-506.md](x10-o7-orient-506.md)
and [x10-o7-orient-506-review.md](x10-o7-orient-506-review.md)
(R-O7OR-1--R-O7OR-6: Theorem 3 antipodal endpoint obstruction, Theorem 4 ZC
antisymmetric mean-blindness); [shared-verify-composition-506.md](shared-verify-composition-506.md)
(Definition V). No ruled-out class is retried: this note is about one explicit
`B = L` pair and an information bound, not about a certificate family.

Companion finite verifier:
[verify_506_x10_o7_klbound.py](verify_506_x10_o7_klbound.py) (standard
library only; exact integers and `Fraction`s; no randomness; no floating
point in any decision; no substring tests; own code).

Labels: **proved here**, **imported audited** (named note with an independent
PASS audit, at that scope), **imported standard**, **verified finite** (exact
bounded computation; listed instances only), **computed exact**, **open**.

## 0. Result

Setting as in §1: `Sigma = {A,C,G,T}`, `epsilon = 1/20`,
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`p_x(w) = D_w(x)/|x|`, `q_x = K^{tensor L} p_x`, `C_506(L)` the truth class
of the scope lock, `N*` the minimax sample requirement. Reads are circular
words `y in Sigma^L` (indices mod `L`), `rev(y) = y_{L-1} ... y_0`. The pair
is `x = x_L = A^{L-2}CG`, `g = g_L = rev(x) = G C A^{L-2}`, of length
`h = m = L`; membership in `C_506(L)` and non-rotation for `L >= 3` is
imported audited (o7combined Lemma 2.1).

With `t(u,v) = 57^{-[u=A]-[v=A]+[u=C]+[v=G]}`,
`T(y) = sum_{j=0}^{L-1} t(y_j,y_{j+1})` and `z(y) = T(y) - T(rev y)`:

1. **Lemma 2.1 (per-rotation mean; proved here, computed exact).**
   `E_i[z] = a := 36264704/12825 = 2827.657231...` for **every** hidden window
   start `i` (all `L >= 3`); consequently `E_x[z] = a` and `E_g[z] = -a`.
   The value is the audited o7combined Lemma 3.1 constant; the per-`i`
   constancy is also o7combined Lemma 4.3's proof step, re-derived here.

2. **Lemma 3.1 (range; proved here).** Each term
   `xi_j = t(Y_j,Y_{j+1}) - t(Y_j,Y_{j-1})` takes values in an interval of
   length `2(57^2 - 57^{-2}) < 2·57^2`.

3. **Lemma 3.2 (colouring; proved here).** For every `L >= 2` there is
   `chi: Z_L -> {1,...,5}` such that `chi(j) = chi(j')` implies the circular
   distance of `j,j'` is at least `3` (so the `Y`-windows
   `{j-1,j,j+1}` are disjoint).

4. **Lemma 3.3 (sub-Gaussian mgf; proved here).** For every `L >= 3` and
   every real `t`,
   ```
   E_x exp(t(z - E_x z)) <= exp((5/2) 57^4 L t^2) ,
   E_g exp(t(z - E_g z)) <= exp((5/2) 57^4 L t^2) .
   ```

5. **Theorem 4.1 (matching KL lower bound; proved here).** For every
   `L >= 3`,
   ```
   KL(q_x||q_g) >= sup_{t in R} [2 a t - (5/2) 57^4 L t^2]
                 = 2 a^2/(5 · 57^4 L) >= 1/(4L) .
   ```
   Together with the audited upper bound `KL <= 1.06 x 10^16 / L`
   (o7combined Theorem 4.2, Lemma 4.3), this gives
   `KL(q_x||q_g) = Theta(1/L)` for the pair, with both constants explicit.

6. **Corollary 5.1 (`Theta(L)` reads for the pair).** `n = o(L)` reads
   cannot separate the pair (imported audited, o7combined Corollary 4.4);
   `n = 40L` reads do, with sum error at most `1/8` (proved here, sign test).
   So the critical read count of this pair is `Theta(L)`.

7. **Applicability (§6; verified finite).** The mean-difference route is
   empty at the ZC pair (`E_S[z] = E_g[z] = 0` at `L = 3,4`, consistent with
   the audited ZC interior mean-blindness) and does not transfer directly to
   the antipodal family (`E_i[z]` is not constant in `i` there). The `B = L`
   ratio is pair-class (imported audited o7combined Lemma 2.2). No
   Definition P/V label is changed: no certificate or verifier is
   constructed.

8. **Not done.** The exact limit `lim L KL` is **not** determined; only
   `1/(4L) <= KL <= 1.06 x 10^16/L`. The constants are not optimized (the
   lower one is loose by many orders). No shared `(P-sound)` certificate, no
   uniform `B`-scaled separation lemma, no lower bound at ZC or the antipodal
   family, and no general lower bound on `N*` is proved. O7/E27 remain
   **OPEN**.

## 1. Setting

`Sigma = {A,C,G,T}`, `epsilon = 1/20`,
`K(a|z) = (1/60)(1 + 56[a=z])`, `K^{tensor L}(y|w) = 60^{-L} 57^{d(y,w)}`
with `d` the number of matching positions. For a circular word `x` of length
`h`, `D_w(x) = #{s : x_{s..s+L-1} = w}` and `p_x(w) = D_w(x)/h`,
`q_x = K^{tensor L} p_x`. A read `y` is a circular word of length `L`;
`rev(y) = y_{L-1} ... y_0`; indices of `y` are mod `L`. The pair is
`x = A^{L-2}CG`, `g = rev(x) = GCA^{L-2}`; both have length `h = L`, so
`B = L`.

Define, on reads,
```
t(u,v) = 57^{-[u=A]-[v=A]+[u=C]+[v=G]} ,   T(y) = sum_j t(y_j, y_{j+1}) ,
T^rev(y) = sum_j t(y_j, y_{j-1}) ,          z(y) = T(y) - T^rev(y) .
```

**Fact 1.1 (reflection; proved here).** `q_{rev x}(y) = q_x(rev y)`,
`z(rev y) = -z(y)`, hence `E_g[z] = -E_x[z]` and `E_g[f(z)] = E_x[f(-z)]`
for every function `f`.

*Proof.* `D_w(rev x) = D_{rev w}(x)`, so `p_{rev x}(y) = p_x(rev y)`, and
`K^{tensor L}(y|w) = 60^{-L}57^{d(y,w)} = K^{tensor L}(rev y|rev w)`.
`T(rev y) = sum_j t(y_{L-1-j}, y_{L-2-j}) = sum_j t(y_j, y_{j-1}) = T^rev(y)`.
`.`

**Fact 1.2 (hidden window at `h = L`; proved here + imported standard).**
`x` is primitive (o7combined Lemma 2.1, imported audited), so its `L`
windows are its `L` distinct rotations and `p_x(rot_i x) = 1/L`. Hence
```
q_x(y) = (1/L) sum_{i=0}^{L-1} P_i(y) ,  P_i(y) = prod_j K(y_j | x_{i+j})
       = 60^{-L} 57^{d(y, rot_i x)} ,
```
and, under `P_i`, the letters `Y_0,...,Y_{L-1}` are independent with
`Pr[Y_j = u] = 1/60 + (14/15)[u = x_{i+j}]`. Write `E_i` for the mean under
`P_i`, and `U_j = x_{i+j}` (so `U` is `L`-periodic).

## 2. The mean constant

**Lemma 2.1 (proved here; computed exact).** *For every `L >= 3` and every
`i`, `E_i[z] = a = 36264704/12825`. Consequently `E_x[z] = a` and (Fact 1.1)
`E_g[z] = -a`.*

*Proof.* With `c = 1/60`, `dm = 14/15`, `A(w) = sum_u t(u,w)`,
`B(w) = sum_v t(w,v)` and `S = sum_{u,v} t(u,v)`, independence gives
```
E_i[t(Y_j,Y_{j+1})] = c^2 S + c dm (B(U_j) + A(U_{j+1})) + dm^2 t(U_j,U_{j+1}) ,
E_i[t(Y_j,Y_{j-1})] = c^2 S + c dm (B(U_j) + A(U_{j-1})) + dm^2 t(U_j,U_{j-1}) .
```
Summing the difference over `j` and using that `U` is `L`-periodic, the two
`A`-sums are both `sum_w A(w)` after a cyclic shift, so they cancel, and
```
E_i[z] = dm^2 sum_j (t - t^T)(U_j,U_{j+1}) ,   t^T(u,v) = t(v,u) .
```
The adjacent-pair multiset of `x` is `(A,A)` repeated `L-3` times plus
`(A,C), (C,G), (G,A)`, independent of `i`, and `(t-t^T)(A,A) = 0`, so
```
E_i[z] = dm^2 (t(A,C) - t(C,A) + t(C,G) - t(G,C) + t(G,A) - t(A,G))
       = (196/225)(1/57 - 1 + 3249 - 1 + 1/57 - 1)
       = (196/225)(3246 + 2/57) = 36264704/12825 .
```
`.` (The value is the audited o7combined Lemma 3.1 constant; the display is
recomputed in the verifier, together with the per-`i` constancy at
`L = 3..6` by brute force.)

## 3. Range, colouring and the mgf bound

**Lemma 3.1 (range; proved here).** For letters `u,v,w`,
`t(u,v) - t(u,w)` lies in `[57^{-2} - 57^2, 57^2 - 57^{-2}]`, an interval of
length `2(57^2 - 57^{-2}) < 2·57^2`.

*Proof.* `t` takes values in `[57^{-2}, 57^2]`. `.`

**Lemma 3.2 (colouring; proved here).** For every `L >= 2` there is
`chi: Z_L -> {1,...,5}` with: if `chi(j) = chi(j')` and `j != j'`, the
circular distance of `j,j'` is at least `3`.

*Proof.* Greedy in the order `0,1,...,L-1`: when `j` is coloured, only
positions at circular distance `1` or `2` can already be coloured, at most
four in all (for `j = L-2` these are `L-4, L-3, L-1, 0`; for `j = L-1` they
are `L-3, L-2, 0, 1`). Hence at most four colours are forbidden and five
suffice. `.`

**Lemma 3.3 (sub-Gaussian mgf; proved here).** *For every `L >= 3` and every
real `t`,*
```
E_x exp(t(z - E_x z)) <= exp((5/2) 57^4 L t^2) ,   E_g exp(t(z - E_g z)) <= exp((5/2) 57^4 L t^2) .
```

*Proof.* Fix `i` and write `z = sum_j xi_j`, `xi_j = t(Y_j,Y_{j+1}) -
t(Y_j,Y_{j-1})`; `xi_j` is a function of `(Y_{j-1},Y_j,Y_{j+1})`. Fix the
colouring of Lemma 3.2 and put `Z_r = sum_{chi(j)=r} xi_j`, `n_r` its number
of terms. Given `i`, the terms of `Z_r` are independent (their `Y`-windows
are disjoint) with ranges below `2·57^2`, so Hoeffding gives, for real `s`,
```
E_i exp(s (Z_r - E_i Z_r)) <= exp(s^2 n_r (2 · 57^2)^2/8) = exp(s^2 n_r 57^4 / 2) .
```
Generalized Hölder with the five positive factors
`exp(t(Z_r - E_i Z_r))` and exponents `p_r = 5`:
```
E_i exp(t(z - E_i z)) <= prod_r (E_i exp(5t(Z_r - E_i Z_r)))^{1/5}
                       <= exp((1/5) sum_r (25 t^2 n_r 57^4/2)) = exp((5/2) 57^4 L t^2) ,
```
using `sum_r n_r = L`. Since `E_i[z] = a = E_x[z]` (Lemma 2.1), averaging
over `i` gives the first display. For the second, Fact 1.1 and `E_g[z] = -E_x[z]`
give `E_g exp(t(z - E_g z)) = E_x exp(-t(z - E_x z))`, and the first display
with `-t` applies. `.`

## 4. The KL lower bound

**Theorem 4.1 (matching lower bound; proved here).** *For every `L >= 3`,*
```
KL(q_x||q_g) >= 2 a^2/(5 · 57^4 L) = 0.30298... / L >= 1/(4L) .
```

*Proof.* Donsker-Varadhan (imported standard):
`KL(P||Q) = sup_f (E_P f - log E_Q e^f)`. Take `f = t z`, `t` real. By
Lemmas 2.1 and 3.3,
```
KL(q_x||q_g) >= t(E_x z - E_g z) - log E_g exp(t(z - E_g z))
              >= 2 a t - (5/2) 57^4 L t^2 .
```
The supremum of the right side is attained at `t = a/((5/2)57^4 L)` and
equals `(2a)^2/(4 · (5/2)57^4 L) = 2a^2/(5 · 57^4 L)`. Finally
`2a^2/(5 · 57^4) >= 1/4` is the exact rational inequality
`8 a^2 >= 5 · 57^4` (both sides are exact rationals; the verifier checks
it). `.`

The audited upper bound is `KL <= 1.06 x 10^16/L` (o7combined Theorem 4.2
with Lemma 4.3), so the two bounds leave the rate `1/L` determined and only
the constant open: `0.30298... <= liminf L KL <= limsup L KL <= 1.06 x 10^16`.

The finite exact values of o7combined §0 item 6
(`KL = 6.130995, 6.010866, 6.000537, 5.988037, 5.975672, 5.963393, 5.951200`
at `L = 3..9`) are far from the asymptotic regime and are consistent with
both bounds; they neither support nor refute a particular limit.

## 5. `Theta(L)` reads

**Corollary 5.1 (proved here for (ii); (i) imported audited).** *For the
`B = L` reversal pair:*

(i) *`n = o(L)` reads do not separate: for every test, the sum error is at
least `1 - sqrt(n KL/2) >= 1 - sqrt(n · 5.3 x 10^15/L)`, which tends to `1`
(the average error to `1/2`) (Pinsker and the audited upper bound;
o7combined Corollary 4.4).*

(ii) *`n = 40L` reads suffice: the sign test "accept `x` iff
`sum_{k=1}^{n} z(Y_k) > 0`" has sum error at most `1/8`.*

*Proof of (ii).* For `n` reads, `z_1 + ... + z_n` has mean `n a` under `x`
and `-n a` under `g`, and mgf bound `exp(± n t a + n (5/2)57^4 L t^2)` by
Lemma 3.3. With `t = a/(5 · 57^4 L)` both error probabilities are at most
`exp(-n a^2/(10 · 57^4 L))`; at `n = 40L` this is `exp(-4a^2/57^4)`, and
`4a^2/57^4 >= 3` exactly, so the sum error is at most `2 e^{-3} < 1/8`
using `e^3 > 20` (`20 e^{-3} < 1`). `.`

So the critical read count of this pair lies in
`[L/(4 · 1.06 x 10^16), 40 L]`: it is `Theta(L)`. The constants are not
optimized.

## 6. ZC, the antipodal family, and Definition P/V

**`B = L` pair class.** At `h = L` the ratio is `q_x(y)/q_g(y) = T(y)/T(rev y)`,
a function of the ordered adjacent-pair multiset of the read (imported
audited o7combined Lemma 2.2; recomputed finite at `L = 3..6`).

**ZC pair.** `S_L = A^{L+5} C`, `g_L = A^{L+12} C A^{L-2} C` (h from x10-o7-sep,
audited form). Verified finite at `L = 3,4`: `E_S[z] = E_g[z] = 0` exactly
(consistent with the audited ZC interior mean-blindness of o7interior
Theorem 4, since `z` is a function of interior 2-mer counts). The mean
difference is zero, so the proof of Theorem 4.1 gives nothing at ZC; this
note makes no ZC claim. The pair-class witness `AAAC` vs `AACA` (equal
adjacent-pair multisets, different ratios at ZC) is recomputed.

**Antipodal family.** `x = A^{h-2}CG`, `g = rev(x)`, `h` even, `L = h/2+1`
(imported audited o7interior Theorem 1 for membership). Verified finite at
`h = 6,8,10`: `E_i[z]` takes two values, `0` and `a`, so it is **not**
constant in `i`, and the step `E_i[z] = E_x[z]` of Lemma 3.3 fails there.
`E_x[z] != 0` and `E_g[z] = -E_x[z]` still hold, but no lower bound is
claimed for this family; a transfer would need a control of the fluctuation
of `E_i[z]`.

**Definition P/V and the benchmark budget.** No certificate, verifier or
selector is constructed, so no Definition P/V label changes; Theorem 4.1 is
a pairwise information bound, not a `(P-sound)` or `(P-complete)` claim. At
the benchmark budget, `n = 40L` is below `C N*` for the composition
constants: with the audited lower bound `N* >= 10^{-8} L (t + ln L)`
(`(X5)(4)`) and `C = 3 x 10^14` (`C_BL`, shared-verify-composition), the
budget at `L = 19362`, `t = 3` is at least `3 x 10^14 · 10^{-8} · 19362 · 12`,
far above `40 · 19362` (the verifier checks the arithmetic with the certified
`ln 19362 > 9`).

## 7. What this does not give

The exact constant `lim L KL` is **not** determined: only
`1/(4L) <= KL <= 1.06 x 10^16/L`. The lower constant is not optimized; a
variance-aware Bernstein/Freedman bound with the exact conditional variances
(see the ledger) would improve it. No shared `(P-sound)` certificate, no
`B`-scaled separation lemma uniform over truths and candidates, no lower bound
at ZC or the antipodal family and no general lower bound on `N*` is proved.
`(O3)`, Lemma W in general, `(H-cov)`, `(6.1)`, the pair form and O7/E27
remain **OPEN**. No claim is made for any noise rate other than `1/20`, and
no milestone is claimed.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_o7_klbound.py` (exact, own code):

- `[A]` the `t` table, the cycle sum `185024/57`, `a = 36264704/12825`, the
  brute-force `E_x[z]` and `E_g[z] = -a` at `L = 3..6`, `E_i[z] = a` for
  every `i` at `L = 3..6`, and `Var_x[z] = Var_g[z]`.
- `[B]` the exact range of `xi_j`, and the greedy colouring at `L = 2..30`:
  same-colour circular distances `>= 3`, at most five colours, exactly five
  at `L = 5` (so the bound is attained).
- `[C]` the Hölder/Hoeffding arithmetic, the exact sub-Gaussian moment
  checks `E_x[(z-a)^{2k}] <= (2k-1)!! V^k` (`V = (5/2)57^4 L`) at `L = 3..5`,
  `k = 1..4`, a certified rational mgf comparison at `L = 3..5`, and
  `Var_g[z] <= V` at `L = 3..6`.
- `[D]` the exact maximizer and value `2a^2/(5 · 57^4 L)`, the pinned
  constant `c_0 = 2a^2/(5 · 57^4)`, `1/4 <= c_0 < 1/2`, `c_0 <= 1.06 x 10^16`,
  and `c_0/L <= chi^2(q_x||q_g)` at `L = 3..6` (consistent with
  `KL <= chi^2`).
- `[E]` applicability: the `B = L` pair-class property at `L = 3..6`; ZC
  mean-blindness `E_S[z] = E_g[z] = 0` at `L = 3,4`; the antipodal per-`i`
  non-constancy at `h = 6,8,10`; the `AAAC`/`AACA` witnesses; the benchmark
  budget arithmetic.
- `[F]` (`--mutate` only) semantic mutations, each detected by the check it
  attacks: the wrong `t` range, the sign of `E_g[z]`, three colours at
  `L = 5`, a rounded `a`, an over-large lower constant, the ZC pair replaced
  by the `B = L` pair, and `20L` instead of `40L` reads.

Peak memory and runtime are small (well under the limits); see the run
recorded in the branch.

## Ledger

**Question.** For the `B = L` reversal pair `x = A^{L-2}CG`, `g = rev(x)`
(both in `C_506(L)` for `L >= 3`), is there a matching lower bound
`KL(q_x||q_g) >= c/L` with explicit `c > 0`, so that `Theta(L)` reads are
necessary? (Next packet of the merged o7combined audit, at exactly
`epsilon = 1/20`; alternative considered there: the antipodal family.)

**Result.** Yes for this pair: `KL(q_x||q_g) >= 2a^2/(5 · 57^4 L) >= 1/(4L)`
with `a = 36264704/12825` (Theorem 4.1), matching the audited upper bound
`KL <= 1.06 x 10^16/L`; hence `KL = Theta(1/L)` and the pair needs
`Theta(L)` reads (`n = o(L)` fails, `n = 40L` suffices for sum error
`1/8`). The exact limit constant stays open.

**Epistemic class.** Proved here: Fact 1.1, Fact 1.2, Lemma 2.1, Lemma 3.1,
Lemma 3.2, Lemma 3.3, Theorem 4.1, Corollary 5.1(ii). Imported audited:
`B = L` membership and the pair-class ratio (o7combined Lemma 2.1, 2.2),
the mean constant `a` and the upper bound `KL <= 1.06 x 10^16/L`
(o7combined Lemma 3.1, Theorem 4.2, Lemma 4.3), no-`o(L)`-reads
(o7combined Corollary 4.4), ZC interior mean-blindness (o7interior
Theorem 4), antipodal membership (o7interior Theorem 1), the benchmark
sandwich `(X5)(4)`, `C_BL` (shared-verify-composition). Imported standard:
Donsker-Varadhan, Hoeffding, generalized Hölder, Pinsker. Verified finite:
the per-`i` means at `L = 3..6`, the moments at `L = 3..5`, the variances at
`L = 3..6`, the ZC and antipodal instances at small sizes, the pair-class
property at `L = 3..6`. Computed exact: `a`, `c_0 = 2a^2/(5 · 57^4)`, the
cycle sum. Open: the exact limit `lim L KL`, the optimal constant, the
antipodal family, O7/E27.

**Assumptions.** The scope lock of issue #506 milestone 2 at exactly
`epsilon = 1/20`; Definition P/V; the repaired forms of the cited notes; no
new axiom/sorry/admit. The constants are deliberately unoptimized.

**Evidence.** This note;
[verify_506_x10_o7_klbound.py](verify_506_x10_o7_klbound.py) (exact checks
listed in §8); the audited sources named in the header.

**Failed approaches.** Nothing already ruled out was retried. Within this
packet: a direct variance-aware Bernstein/Freedman bound with the exact
conditional variances of the hidden chain was not completed; the crude
Hoeffding range bound was used instead (it loses a factor of order
`Var/V`). The mean-difference route gives zero at ZC and does not transfer
to the antipodal family because `E_i[z]` fluctuates there. The exact limit
constant is not accessible from the two bounds alone.

**Recommended next packet.** An independent audit of this note. Then a
variance-aware refinement (Bernstein/Bennett per colour class with the exact
conditional variance of the 16-state hidden chain, or a local expansion of
the pair-count law) to raise the lower constant, and the same question for
the antipodal family with a control of the `E_i[z]` fluctuation. Every
candidate should still be checked against ZC and against Definition P/V at
the benchmark budget.

**Branch and commit.** `research/506-s50-o7klbound-20261223`, based on
`origin/optimal-noisy` (`b19e4b6b`); commits signed per `AGENTS.md`.

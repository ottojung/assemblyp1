# A uniform-in-`h` fluctuation bound for Lemma 5.2: the exact scale, an `h`-uniform Bernstein bound, and the exact selection obstruction (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **research note, partial result; exact scaling, an `h`-uniform bound and an exact obstruction.**
Session 50, 2026-12-22, branch `research/506-s50-o2uniform-20261222`, based on
`origin/optimal-noisy` at `aaa2d3ed`. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion.
**`O2`, `E13`, `X8'`, `(P-complete)` and `(P-sound)` on `R2_open`, `(SUP')`
and milestone 2 remain open; no leaf is upgraded.** This note is
**unaudited**; its labels are the note's own. Independent audit
(2026-12-22): [x10-o2-uniform-506-review.md](x10-o2-uniform-506-review.md),
overall PASS with repairs `R-O2U-1..7`, applied below with dated notes.

This note is the packet recommended by
[x10-o2-fluct-506-review.md](x10-o2-fluct-506-review.md) §11: the
fluctuation term of Lemma 5.2 with the correct scale. It works on
[r2-sup3-506.md](r2-sup3-506.md) §5.2 in its repaired form (audits
[r2-sup3-audit-506.md](r2-sup3-audit-506.md),
[r2-sup3-reaudit-506.md](r2-sup3-reaudit-506.md); repairs `R1-R14` in
force), on [x10-o2-fluct-506.md](x10-o2-fluct-506.md) (`R-O2FL-1..6`), and
on [x10-o2-support-506.md](x10-o2-support-506.md) (`R-O2SU-1..7`). It does
not reopen any recorded failed approach.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`).

Companion finite check:
[`verify_506_x10_o2_uniform.py`](verify_506_x10_o2_uniform.py) (standard
library only; exact `int`/`Fraction` arithmetic; logarithms as certified
rational intervals from a positive `atanh` series with a geometric
remainder; no floating point in any decision; no randomness; every block
fatal on failure; `108` checks by default and `2107` with `--slow`,
including ten semantic mutations that are required to fail). It checks
finite instances and exact arithmetic of Sec. 2-Sec. 4; it checks no
analytical proof.

## 0. Verdicts, in packet order

| # | Item | Verdict |
|---|---|---|
| 1 | The exact scaling of the fluctuation | **DETERMINED at one differing coordinate (proved here, Theorem 2.3); upper scale in general.** For the two-word one-coordinate mixture at mass difference `s` the per-read chi-square is exactly `s^2 K_1` and the per-read KL is `(s^2/2) K_1 + O(s^3)`, `K_1 = 45472/855`; for a general mixture Theorem 2.2 proves only `chi2 <= K_2 s^2` and `KL <= chi2`, and `s^2 K_1` is neither an upper nor a lower bound (audit `R-O2U-1`). At `s = 1/h` (the proved lower bound, not attained, `R-O2U-7`) the exact two-point instance is `Theta(h^{-2})` and every instance has `chi2 = O(h^{-2})`, so the fluctuation of `J` reads is at most on the scale `h^{-1} sqrt(J t)` and the recorded `O(sqrt(J t))` is larger by `Theta(h)`. The profile maximum over the simplex is a separate term of size `O(ln J + x)` (Theorem 3.2), not of size `sqrt(J t)`. |
| 2 | The uniform-in-`h` fluctuation bound | **PROVED here with exact constants (Theorem 3.1, Theorem 3.2).** Bernstein for the fixed model with an `h`-independent sup norm: `b = |U| ln 60 + KL <= 6 ln 60 + ln 3 < 25.67`. The profile maximum over all models and all weights is at most `G(x) = 1 + x + 2 ln(1944000 J) + 18 ln 2` with probability `>= 1 - e^{-x}`. Neither constant depends on `h` or `L`. |
| 3 | The exact obstruction at the tightest instance | **PROVED here, conditionally on `Uhat = U` and the plurality event (Theorem 4.2, Corollary 4.3).** On `R2_small` with a component `c_G >= 2`, at mass deficit `s = 1/h` (the proved lower bound; it is not attained, `R-O2U-7`), the selection rule fails to select `G` with probability at least `1 - e^{-50} - e^{-50}` for every `h` with `H_0 <= h < K(400) = 16356417` (`L = 400`, `J <= Jmax`, `H_0 = 3014267`). `(MAR)` also fails for every `h >= 199144` there, so this is not a counterexample to Lemma 5.2: it is the exact obstruction to proving it by any improvement of the fluctuation bound. Since `(DET)` fails at the instance, `Uhat = U` is not discharged there (audit `R-O2U-4`). |
| 4 | Lemma 5.2 as a whole | **OPEN.** The present-class half is proved from `(DET)` (imported audited, `R-O2FL` Theorem 2.1); the separation half has the scale and the uniform bound above, the sup over weights remains open, and the obstruction of item 3 is conditional (`Uhat = U`) and does not close it. No counterexample to Lemma 5.2 is claimed. |
| 5 | `(DET)` | **Unaffected.** `(DET)` is the split-set condition of Lemma 5.1 and says nothing about the model-selection step (`R-O2FL` Sec. 7). |

Labels: **proved here** is a mathematical argument in this note;
**imported audited** a statement of a merged note with its recorded audit
status; **computed exact** a finite exact computation, evidence for the
listed instances only; **computed float** is not used for any decision;
**open** no proof.

## 1. Setting: the selection step of Lemma 5.2

### 1.1 The benchmark and the cluster (imported audited)

`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`;
`C_506 = C_506(L)` is the class of primitive circular DNA words `S` with
`h = |S| >= L >= 2` and singleton own-length `L`-spectrum fibre; reads are
`n` iid oriented uniform-start length-`L` windows with every coordinate
independently substituted with probability `1/20`; `R2 = {S in C_506 :
ceil(6L/5) <= h < K}`, `K = ceil(L sqrt(V^L))`, `V = 3307/3136`, and
`R2_open = R2 \ (W_band u H_gamma3)` at `L >= 400`
([r2-open-wspec-506.md](r2-open-wspec-506.md) §1.1, repaired form `R1-R4`,
**imported audited**). `Kguard(L) = L 2^{ceil(L/25)} + L` and
`K <= Kguard` (imported audited, [r2-sup2-506.md](r2-sup2-506.md)).

On the slice of this note, `S in C_506 cap R2`, `L >= 400`,
`tau = 8L/25 - 1`, `G_tau` is the graph on the distinct `L`-windows with
edges `d(w,w') < tau`, and `G` is a component of `G_tau` with at most
`3` distinct windows and diameter at most `2` (the class `R2_small` of
[r2-sup5-506.md](r2-sup5-506.md), **imported audited with repairs**). Write
`c_G = |{w in G}|`, `M_G = sum_{w in G} m_w`, `beta*_w = m_w/M_G`, so
`c_G <= M_G <= h` and `sum_w beta*_w = 1`. Let `U` be the set of
coordinates at which the windows of `G` are not all equal; `|U| <= 3`
([r2-sup3-506.md](r2-sup3-506.md) Lemma 5.1, **imported audited**).

A cluster is a set of `J` reads, iid from the mixture

```
q(y) = sum_{w in G} beta*_w q_w(y),   q_w(y) = prod_{i in U} K(w_i, y_i),
y in Z_4^U,                                                      (1.1)
```

on an exact cluster ([r2-sup3-506.md](r2-sup3-506.md) Lemma 4.1(2),
**imported audited**). Candidate models are `W`, at most three distinct
words of the form (plurality word outside `U`, letters `a(i)` at
`i in U`), with weights `beta` on the simplex,

```
p_{W,beta}(y) = sum_{w in W} beta_w prod_{i in U} K(w_i, y_i).     (1.2)
```

`loglik(W) = max_beta sum_{r=1}^J log p_{W,beta}(Y_r)`. **Selection:** the
smallest model whose `loglik` is within the margin `M = L` of the maximum
over all models, ties broken lexicographically
([r2-sup3-506.md](r2-sup3-506.md) §5.2, **imported audited** with `R4` and
the selection condition of `R-O2FL-4`).

### 1.2 What is compared

For a model `W` and a weight `beta` put

```
ell_beta(y) = log(p_{W,beta}(y)/q(y)),
KL_beta     = KL(q || p_{W,beta}) = -E_q ell_beta,
chi2_beta   = chi2(q || p_{W,beta}) = sum_y (q(y)-p_{W,beta}(y))^2/p_{W,beta}(y),
S_beta      = - sum_{r=1}^J ell_beta(Y_r),     E S_beta = J KL_beta.   (1.3)
```

`G` is selected only if every smaller model is separated from `G`'s
log-likelihood by the margin. Since `beta*` is feasible for `G`,
`loglik(G) >= sum_r log q(Y_r)`. The sufficient condition used by the
sketch is `S_beta > M` for every smaller `W` and every `beta`
([r2-sup3-506.md](r2-sup3-506.md) §5.2, **imported audited**), and the
selection reduction is the one repaired by `R-O2FL-4`: `G` must also be
within `M` of the maximum over all models.

## 2. The exact per-read law and the exact scale

### 2.1 The `h`-uniform floor

**Theorem 2.1 (h-uniform floor). [proved here]** In the setting of
Sec. 1, for every pattern `y in Z_4^U`, every model `W` with `k <= 3`
words and every `beta` on its simplex:

```
q(y)      >= 60^{-|U|} >= 60^{-3},
p_{W,beta}(y) >= max_w beta_w 60^{-|U|} >= (1/3) 60^{-3} = 1/648000.
```

Consequently

```
KL_beta  <= ln 3 + |U| ln 60 <= ln 3 + 3 ln 60 < 13.41,
b_beta   := sup_y (ell_beta(y) - E ell_beta) <= |U| ln 60 + KL_beta
         <= 6 ln 60 + ln 3 < 25.67.
```

None of these constants depends on `h`, `L`, `S`, `J` or `B`.

*Proof.* Every entry of `K` is at least `1/60`, so every product over at
most three coordinates is at least `60^{-3}`, giving `q(y) >= 60^{-3}`.
For `p`, `max_w beta_w >= 1/k >= 1/3`. Then
`KL(q||p) = sum q ln(q/p) <= ln(1/min p) <= ln(3 * 60^3) = ln 3 + 3 ln 60`.
Finally `ell_beta - E ell_beta = ln(p/q) + KL_beta` and
`ln(p/q) <= ln(1/min q) <= |U| ln 60`. `[]`

The constant `b_beta` is the sup norm of the centered log ratio; the
recorded sketch treated it as growing with `h`
([x10-o2-fluct-506.md](x10-o2-fluct-506.md) §4, "the term that is not
controlled is the sup-norm term ... which grows with `h`"). Theorem 2.1
shows it is uniformly bounded on the whole class: the noise floor
`K >= 1/60` is what makes it so. This does not make the crude route close
(that is the separate mean obstruction of Sec. 4), but the sup-norm term is
not an `h`-dependent obstruction.

### 2.2 The exact two-point factors

**Theorem 2.2 (two-point factors and the s^2 bound). [proved here]**
For `a != b` in `Z_4`,

```
sum_y K(a,y)^2/K(b,y) = 46327/855 = 1 + K_1,    K_1 = 45472/855,
sum_y K(a,y)^2/K(a,y) = 1.
```

Hence for `q = sum_w beta*_w q_w` as in (1.1) and a one-word model
`W = {w1}`:

```
chi2(q||q_{w1}) <= K_2 s^2,     K_2 = (46327/855)^2 - 1 = 2145459904/731025,
s = 1 - beta*_{w1} = (M_G - m_{w1})/M_G >= 1/h,                    (2.1)
```

and `KL(q||q_{w1}) <= chi2(q||q_{w1})`.

*Proof.* In the first sum the term `y = a` is `(19/20)^2/(1/60)`, the term
`y = b` is `(1/60)^2/(19/20)` and the other two are `1/60` each; the total
is `21660/400 + 20/68400 + 1/30 = 46327/855`. For the second, every term is
`K(a,y)`, so the sum is `1`. At a differing coordinate the product formula
`1 + chi2(prod a_i || prod b_i) = prod_i (1 + chi2(a_i || b_i))` over the
coordinates gives a factor `1 + K_1` per differing coordinate and `1` per
agreeing one; with `d(w,w1) <= 2`, `sqrt(chi2(q_w||q_{w1})) <= sqrt(K_2)`.
The triangle inequality in the norm `|| . ||_{q_{w1}}` gives
`chi2(q||q_{w1}) = || sum_w beta*_w (q_w - q_{w1})/sqrt(q_{w1}) ||^2
<= ( sum_w beta*_w sqrt(chi2(q_w||q_{w1})) )^2
<= ( K_2^{1/2} sum_{w != w1} beta*_w )^2 = K_2 s^2`. Finally
`KL(q||p) <= chi2(q||p)` is `E log(q/p) <= log E(q/p)`. `[]`

### 2.3 The scale: `s = 1/h` gives `h^{-1}`, not `1`

**Theorem 2.3 (exact scale at one coordinate). [proved here; the exact
values with certified brackets are computed exact, verifier Block B]**
Let `h >= 400`, `s = 1/h`, `a != b`, `q = (1-s) q_a + s q_b` and
`p = q_a` on one coordinate. Then

```
chi2(q||p) = s^2 K_1     exactly,
KL(q||p)   = (s^2/2) K_1 + R,   |R| <= (1/6) s^3 60 K_2 / (1 - 60 s)^2.   (2.2)
```

Hence `h^2 KL -> K_1/2 = 22736/855` as `h -> infinity`. At `h = 400`,
`h = 10^5` and `h = 10^7` the exact certified values are
`h^2 KL in (25.4514, 25.4515)`, `(26.5869, 26.5870)` and
`(26.5917, 26.5918)`, and `h^2 chi2 = K_1 = 53.1836...` exactly.

*Proof.* Write `u = (q_b - q_a)/q_a`, so `q = p(1 + s u)` and
`sum q_a u = 0`, `sum q_a u^2 = K_1` (Theorem 2.2). Then
`(1 + s u) log(1 + s u) = s u + s^2 u^2/2 - s^3 u^3/(6(1 + xi u)^2)` for
some `xi in (0,s)`, and `1 + xi u >= 1 - s max|u| >= 1 - 60 s`. Summing
against `q_a` gives (2.2) with `sum q_a |u|^3 <= max|u| sum q_a u^2
<= 60 K_1`. `[]`

**The scale (proved here from Theorem 2.3 and Theorem 2.2).** In the exact two-point one-coordinate
instance of Theorem 2.3 at `s = 1/h` the per-read mean is
`KL = K_1/(2h^2) + O(h^{-3})` and the per-read chi-square is exactly `K_1/h^2`:
both are `Theta(h^{-2})`. The lower bound `s >= 1/h` is not shown to be
attained: `s = 1/h` forces `M_G = h` and `m_max = h-1`, hence two distinct
windows, which is impossible for a primitive word (R-O2U-7). For a general mixture
only `chi2 <= K_2 s^2 <= K_2/h^2` and `KL <= chi2` are proved, and the exact
constant is not `K_1` there (audit `R-O2U-1`). Over `J` reads the standard
deviation of `S_beta` is at most `sqrt(J K_2 t)/h` and the signal is
`J KL_beta <= J K_2/h^2`; they are comparable when `J = Theta(h^2)`. The
recorded `O(sqrt(J log(1/eps)))` ([r2-sup3-506.md](r2-sup3-506.md) §5.2,
**imported audited** as a sketch) is the `s = Theta(1)` scale: at `s = 1/h`
it is `Theta(h)` times the true chi-square scale. It is not merely
conservative: it hides the fact that in the exact instance both sides of the
separation are of order `h^{-2}` per read, so that the decisive ratio is
`h/sqrt(J)` and not `sqrt(J)`.

R-O2U-1 (audit, 2026-12-22). The delivered §0 row 1 and scale paragraph stated
the exact `s^2 K_1` expansion for a general mass deficit. It is proved only for
the two-point one-coordinate mixture (Theorem 2.3). With three windows at one
coordinate and weights `1/3` each (`s = 2/3`) the exact chi-square is
`92512/7695`, less than `s^2 K_1 = 181888/7695`, while with weights
`1/2, 1/2` on two windows (`s = 1/2`) it is `23128/855`, larger than
`s^2 K_1`; so `s^2 K_1` bounds it on neither side (verifier Block G). Theorem
2.2's `K_2 s^2` remains the proved upper bound, and the scale conclusion
(`h^{-1} sqrt(J t)` as an upper scale, attained in order at the abstract exact
instance) is unchanged. The statements are narrowed above.

R-O2U-7 (audit, 2026-12-22). The lower bound `s = 1 - max_w beta*_w >= 1/h`
is correct, but it is not attained. `s = 1/h` means
`(M_G - m_max)/M_G = 1/h`, i.e. `M_G (h-1) = h m_max`; since
`gcd(h, h-1) = 1` and `M_G <= h`, this forces `M_G = h` and `m_max = h-1`.
The remaining windows then have total multiplicity `1`, so there is exactly
one other window and `c_G = 2`. Both transitions between the two windows
occur (both occur in the word), so `w_2 = shift(w_1) + c` and
`w_1 = shift(w_2) + c'`, hence `w_1 = shift^2(w_1) + cc'` and both windows
have period 2; then every window has period 2 and `S` has period 2 (or
period 1 for odd `h`), contradicting primitivity. So no `S in C_506` has a
mass vector with `s = 1/h`: the exact instance of Theorem 2.3 is an abstract
two-point mixture, and the example `M_G = h`, `m = (h-1, 1)` in Corollary 4.3
does not exist. The corollary is explicitly vacuous in that case; whether
`s` can be small enough on `R2_small` for the obstruction to bite is open.

The second correction is the profile term. `max_beta` over the simplex is
not a fluctuation of the sum at a fixed `beta`: it is the gain of a
maximum of a concave function. Theorem 3.2 gives a rigorous upper bound of
size `O(ln J + x)`, independent of `h`; the recorded `sqrt(J t)` is the
wrong shape for it.

## 3. The uniform-in-h fluctuation bound

### 3.1 Bernstein at the exact scale

**Theorem 3.1 (h-uniform Bernstein). [proved here; the variance identity
is imported audited]**
In the setting of Sec. 1, for every model `W`, every `beta` and every
`t >= 0`,

```
P( J KL_beta - S_beta >= sqrt(2 J chi2_beta t) + (2/3) b_beta t ) <= e^{-t},
b_beta <= |U| ln 60 + KL_beta <= 6 ln 60 + ln 3 < 25.67.            (3.1)
```

Consequently, if `J KL_beta - M >= sqrt(2 J chi2_beta t) + (2/3) b_beta t`
then `P(S_beta <= M) <= e^{-t}`. The constants `60` and `3` do not depend
on `h` or `L`.

*Proof.* `Var(ell_beta) <= E ell_beta^2 <= chi2_beta`: this is Theorem
4.1(3) of [x10-o2-fluct-506.md](x10-o2-fluct-506.md) (**imported
audited**, `R-O2FL`), `E_q (log X)^2 <= chi2(q||p)` for `X = p/q`, from
`(log x)^2 <= x + 1/x - 2` and `E 1/X = 1 + chi2`. The centered summands
`ell_beta - E ell_beta` are iid, have mean `0`, variance at most
`chi2_beta` and are bounded above by `b_beta` (Theorem 2.1); Bernstein's
inequality for iid summands (standard mathematics: the mgf bound
`log E e^{theta X} <= theta^2 V/(2(1 - theta b/3))` for
`0 <= theta < 3/b`) gives (3.1). `[]`

R-O2U-2 (audit, 2026-12-22). The delivered (3.1) had the tail reversed:
`S_beta - J KL_beta = -sum_r (ell_beta - E ell_beta)`, so it is the lower tail
of `S_beta` that Bernstein does *not* bound with `b_beta` (the reversed
summands have the one-sided bound `ln 648000 - KL_beta`, which can exceed
`b_beta`). The display is corrected to the upper tail of the centered sum,
which is exactly what the `Consequently` line and Theorem 5.1 item 2 use; the
proof text is unchanged and now matches the display.

### 3.2 The profile maximum over the simplex

**Theorem 3.2 (profile e-value bound). [proved here]**
For every `x > 0`, with

```
G(x) = 1 + x + 2 ln(1944000 J) + 18 ln 2,
```

the maximum over all models `W` of (1.2) and all `beta` on their simplices
satisfies

```
P( max_{W,beta} sum_{r=1}^J log(p_{W,beta}(Y_r)/q(Y_r)) >= G(x) ) <= e^{-x}.   (3.2)
```

*Proof.* For fixed `W`, `beta`, the likelihood ratio
`Lambda(beta) = prod_r p_{W,beta}(Y_r)/q(Y_r)` has `E_q Lambda(beta) = 1`
exactly, because `p_{W,beta}` is a probability on the same space. For a
`delta`-net of the simplex in `l_1` (`delta <= 1`, at most `(3/delta)^{k-1}
<= (3/delta)^2` points, `k <= 3`) and `|beta - beta'|_1 <= delta`, every
`y` has `|p_beta(y) - p_{beta'}(y)| <= delta max_w prod_i K(w_i,y_i) <= delta`
and `min(p_beta(y),p_{beta'}(y)) >= 1/648000` (Theorem 2.1), so
`|log p_beta(y) - log p_{beta'}(y)| <= 648000 delta` and over `J` reads
`sum_r log p_beta(Y_r) <= sum_r log p_{beta'}(Y_r) + 648000 J delta`.
Taking `delta = 1/(648000 J)`, a union bound over the net gives, for
`x' > 0`,

```
P( max_beta sum_r log(p_beta/q) >= x' + 1 ) <= (1944000 J)^2 e^{-x'}.
```

There are at most `C(66,3) = 45760 < 64^3 = 2^18` models; another union
bound with `x' = x + 18 ln 2 + 2 ln(1944000 J)` gives (3.2). `[]`

R-O2U-3 (audit, 2026-12-22). The delivered proof chose `x' = x + 18 ln 2`,
which leaves the net factor uncanceled: the resulting bound is
`(1944000 J)^2 e^{-x}`, not `e^{-x}`. The correct choice is displayed. The
statement (3.2) is unchanged and correct.

**Remark 3.3 (what the two bounds do and do not give). [proved here]**
Theorem 3.1 controls, for each fixed `beta`, the lower fluctuation of
`S_beta` at the exact scale, with `h`-independent constants; Theorem 3.2
controls the upper fluctuation of the profile maximum, which is what the
obstruction below needs. Neither controls `min_beta S_beta`, i.e., the
lower fluctuation of the profile, and that is exactly what the separation
`S_beta > M` for every `beta` requires. Section 4 shows that this cannot be
repaired uniformly.

## 4. The exact obstruction

### 4.1 The exact Chernoff obstruction for one submodel

**Theorem 4.1 (one-submodel obstruction). [proved here]**
In the setting of Sec. 1 let `W1 = {w1}` be a one-word submodel and
`chi2_1 = chi2(q||q_{w1})`. For every `phi in [0,1]`,

```
P( - sum_r log(q_{w1}(Y_r)/q(Y_r)) >= M ) <= e^{-phi M} (1 + chi2_1)^{phi J}.  (4.1)
```

Hence, if `M >= J ln(1 + chi2_1)`,

```
P( S_1 <= M ) >= 1 - e^{-(M - J ln(1+chi2_1))},   S_1 = -sum_r log(q_{w1}/q).   (4.2)
```

*Proof.* `E_q (q/q_{w1})^phi <= (E_q (q/q_{w1}))^phi = (1 + chi2_1)^phi` for
`phi in [0,1]` by Jensen (concavity of `u -> u^phi`) and Theorem 2.2.
Markov on `(prod_r q_{w1}(Y_r)/q(Y_r))^{-phi}` gives (4.1); at
`phi = 1` under the stated hypothesis, (4.2). `[]`

The exponent in (4.1) is `phi (M - J ln(1+chi2_1))` for `phi in [0,1]`,
so the best member of this family is `phi = 1` when `M >= J ln(1+chi2_1)`
(and no positive exponent is possible otherwise): (4.2) is optimal in this
family. No choice of `phi` gives a positive exponent when
`M < J ln(1+chi2_1)`: this is the exact mean obstruction.

### 4.2 The selection obstruction

**Theorem 4.2 (selection obstruction). [proved here]**
In the setting of Sec. 1, let `G` be a component with `c_G >= 2`,
`W1 = {w1}` a one-word submodel of `G`, `chi2_1 = chi2(q||q_{w1})`, `J` the
cluster read count and `M = L`. If `M - G(x) >= J ln(1 + chi2_1)`, then on
the split-set event `Uhat = U` (Lemma 5.1) and the plurality event

```
P( the selection rule does not select G ) >=
    1 - e^{-x} - exp( -(M - G(x) - J ln(1+chi2_1)) ).              (4.3)
```

*Proof.* By Theorem 3.2, with probability `>= 1 - e^{-x}` every model
`W` and weight `beta` has `sum_r log(p_{W,beta}(Y_r)/q(Y_r)) <= G(x)`;
since `loglik(G) >= sum_r log q(Y_r)`, this gives
`max_W loglik(W) <= sum_r log q(Y_r) + G(x)`. By Theorem 4.1 with `M`
replaced by `M - G(x)`, with probability `>= 1 - exp(-(M - G(x) -
J ln(1+chi2_1)))` one has `sum_r log q_{w1}(Y_r) >= sum_r log q(Y_r) -
(M - G(x)) >= max_W loglik(W) - M`. Hence `W1` is within `M` of the
maximum; it has one word and `G` has `c_G >= 2`, so the smallest model
within `M` of the maximum is not `G`. `[]`

R-O2U-4 (audit, 2026-12-22). The selection rule of [r2-sup3-506.md](r2-sup3-506.md)
§5.2 is defined on `Uhat = U` (Lemma 5.1); the delivered theorem named only the
plurality event. The hypothesis is added here and in Corollary 4.3 and the
ledger. `(DET)` implies `Uhat = U`, but `(DET)` fails at the instance of
Corollary 4.3 (`J/h^2 <= Jmax/H_0^2 < 0.07` against `2 ln(8 L Bcap/eps) > 59`
at `Bcap >= h` and `eps = 1/1000`), so the obstruction is conditional: by itself it does not
show that the algorithm fails there.

### 4.3 The tightest instance and the exact threshold

**Corollary 4.3 (tightest instance, L = 400). [proved here; the threshold arithmetic is computed exact, verifier Block E]**
Let `L = 400`, `Kguard = 26214800`, `Jmax = 60 L Kguard = 629155200000`,
`K_2 = 2145459904/731025`, `x = 50`, and

```
T = L - G_{max}(50) - 50,     G_{max}(50) = 1 + 50 + 2 ln(1944000 Jmax) + 18 ln 2,
H_0 = smallest h with h^2 T >= Jmax K_2.
```

Then `T in (203.22, 203.23)` and `H_0 = 3014267`, with
`H_0 < K(400) = 16356417`. For every `h` with `H_0 <= h < K(400)` (so
`h in R2`), every component with
`c_G >= 2`, every mass vector with `s = 1 - max_w beta*_w = 1/h` (no such
mass vector exists, R-O2U-7, so the statement is vacuous), every
`J <= Jmax`, on `Uhat = U` and the plurality event, the selection rule fails with

```
P( selection != G ) >= 1 - e^{-50} - e^{-50}.                       (4.4)
```

Moreover `(MAR)`, `26 J/h^2 >= L + 18 ln 2`, fails for every `h >= 199144`
and every `J <= Jmax`.

*Proof.* `ln(1+z) <= z` and Theorem 2.2 give `J ln(1+chi2_1) <= J chi2_1
<= Jmax K_2 s^2 = Jmax K_2/h^2 <= T` for `h >= H_0`; Theorem 4.2 with
`x = 50` gives (4.4). The bounds on `T` and the two boundary inequalities
`H_0^2 T >= Jmax K_2 > (H_0-1)^2 T` are exact rational comparisons with
certified log brackets (verifier Block E). For `(MAR)`:
`26 Jmax/h^2 <= L + 18 ln 2` holds for
`h^2 >= 26 Jmax/(L + 18 ln 2) = 39658087869.3...`, and
`199143^2 < 39658087869.3... < 199144^2` (verifier Block E). `[]`

At `h = 10^7` the exponent of (4.3) is `> 234` (exact bracket), so the
obstruction there is overwhelming. The threshold `H_0` is exact for this
bound: `(H_0-1)^2 T < Jmax K_2` (pinned), so at `h = H_0 - 1` the mean
term `Jmax K_2/h^2` already exceeds `T` and the exponent is at most `50`
up to the width of the log bracket.

R-O2U-5 (audit, 2026-12-22). The delivered corollary said "for every
`h >= H_0`" without the `R2` upper bound; `R2` has `h < K`, so the range is
`H_0 <= h < K(400)`. It is nonempty because `H_0 < K(400)`, but `h >= H_0`
alone includes `h` outside `R2`. The statement and the §0 row 3 are narrowed.

**Remark 4.4 (general margin). [proved here; computed exact]**
Theorem 4.2 and its corollary are stated for the margin `M = L` of
Lemma 5.2, but the proof only uses `M > G(x) + J ln(1+chi2_1)`. For a
general margin `M` the threshold is
`H_0(M) = smallest h with h^2 (M - G_{max}(x) - r) >= Jmax K_2`, which is
decreasing in `M`. At `L = 400`, `x = r = 50`: `H_0(400) = 3014267` and
`H_0(200) = 23918654 > K(400)`, so at `L = 400` the obstruction is
non-empty for the margin `L` and empty for the margin `200` (and for
`M <= G_{max}(50) + 50` there is no obstruction at all). This is a
statement about where the bound bites, not about the truth of the lemma
with either margin.

**What the obstruction is and is not. [proved here]**

* It is a statement about the selection rule of Lemma 5.2, not about the
  lemma: at `h >= H_0` the hypothesis `(MAR)` fails as well (Corollary
  4.3), so Lemma 5.2 is vacuous there and is not refuted. No
  counterexample to Lemma 5.2, and none to `(SUP')` or `O2`, is claimed.
* It is not an artefact of the crude Bernstein bound: Theorem 4.1 is a
  Chernoff bound whose exponent `phi (M - J ln(1+chi2_1))` is the sharpest
  this second-moment family gives, and it is positive only if
  `M > J ln(1+chi2_1)`. As long as `J chi2_1 <= M/2`, no bound of that
  family can prove the separation; a genuinely different bound would have
  to beat `E(q/q1)^phi <= (1+chi2_1)^phi`.
* It is uniform in `h` above `H_0` and in `n`, `B`, `u`: `J <= Jmax` and
  `chi2_1 <= K_2 s^2` are the only inputs.

### 4.4 The ladder instances are not obstructed

**Computed exact (verifier Block F, evidence only). [computed exact]**
At `L = 400`, with `V_2` (two words `AC`, `GT` at `|U| = 2`, masses
`1/2, 1/2`) and `V_3` (three words `AC`, `GT`, `CA`, masses `1/3` each)
of [x10-o2-support-506.md](x10-o2-support-506.md) Sec. 2:

| instance | `chi2(q||q_{AC})` | `KL(q||q_{AC})` | `J chi2` at `J = 30L = 12000` |
|---|---|---|---|
| `V_2` | `K_2/4 = 733.716...` exactly | `> 3` | `> 8.8 x 10^6` |
| `V_3` | `171793216/263169 = 652.786...` | `in (3.99, 4)` | `> 7.8 x 10^6` |

On the clustering event `J >= 30L = 12000` (Lemma 4.1(3) of
[r2-sup3-506.md](r2-sup3-506.md), **imported audited**), so even at the
smallest allowed `J` both `J chi2_1` are vastly larger than `M = L`: the
hypothesis of Theorem 4.2 fails at the ladder, the obstruction is a
large-`h` phenomenon, and it does not contradict the audited `(MAR)` at
`V_2`, `V_3`.

## 5. What this gives for Lemma 5.2 and `(DET)`

**Theorem 5.1 (assembled). [proved here from audited imports]**

1. `(DET)` is **unaffected**: it is the split-set condition of Lemma 5.1
   (`J/h^2 >= 2 ln(8 L Bcap/eps)`), it is used before selection, and this
   note proves nothing new about it. The present-class half of Lemma 5.2
   is implied by `(DET)` (Theorem 2.1 of
   [x10-o2-fluct-506.md](x10-o2-fluct-506.md), **imported audited**).
2. The separation half of Lemma 5.2 needs `S_beta > M` for every smaller
   model and every weight. For a fixed `beta` this is Theorem 3.1's
   explicit condition; it is satisfied in particular when
   `J KL_beta - M` exceeds the right-hand side of (3.1).
3. The sup over `beta` is **not** controlled: Theorem 4.2 shows that, at
   the tightest instance, the selection rule fails for `h >= H_0`, and
   Theorem 4.1 shows that no exponential bound of this family can have a
   positive exponent when `M <= J ln(1+chi2_1)`.
4. Lemma 5.2 as a whole is **OPEN**. No counterexample is claimed.

## 6. What is proved and what remains for `O2`

**Proved here.** Theorem 2.1 (the `h`-uniform floor), Theorem 2.2 (the
two-point factors and the `K_2 s^2` bound), Theorem 2.3 (the exact scale
and the limit `K_1/2`), Theorem 3.1 (the `h`-uniform Bernstein bound),
Theorem 3.2 (the profile e-value bound), Theorem 4.1 (the one-submodel
Chernoff obstruction), Theorem 4.2 (the selection obstruction), Corollary
4.3 (the threshold `H_0 = 3014267` at `L = 400`), Remark 3.3, Theorem 5.1.

**Imported audited.** The benchmark, `C_506`, `R2`, `K`, `Kguard`,
`R2_small`, `tau`, `G_tau`, `|U| <= 3`, the cluster lemma, the selection
rule and the margin `M = L` ([r2-sup3-506.md](r2-sup3-506.md) §5.2 with
`R1-R14`, [r2-sup2-506.md](r2-sup2-506.md),
[r2-sup5-506.md](r2-sup5-506.md)); the variance identity
`Var(ell) <= chi2` ([x10-o2-fluct-506.md](x10-o2-fluct-506.md) Theorem
4.1); the present-class implication from `(DET)` (ibid. Theorem 2.1); the
ladder parameters ([x10-o2-support-506.md](x10-o2-support-506.md) §2).

**Computed exact (evidence only).** The certified brackets of `h^2 KL` at
`h = 400, 10^5, 10^7`; `G_{max}(50)`, `T`, `H_0` and the exponent at
`h = 10^7`; the `V_2`/`V_3` chi-squares and KL brackets.

**Open.** The sup over `beta` in the separation for `h < H_0`; the exact
optimal Chernoff exponent of the profile; the whole of `(SUP')` on
`R2_open`; the weight clause `(I)` (refuted at the ladder for the audited
route, [x10-o2-support-506.md](x10-o2-support-506.md) Theorem 6.1); the
branch `X8'` with `(P-complete)` and `(P-sound)`; `O2`, `E13` and
milestone 2. `O2` stays **OPEN**.

## 7. Failed approaches

* **Closing the separation by a sup-norm union bound over the simplex.**
  It is not the `h`-dependence that fails (Theorem 2.1 bounds the sup norm
  uniformly), it is the mean: Theorem 4.1 shows the exponent cannot be
  positive once `M <= J ln(1+chi2_1)`.
* **Deriving the selection from `(DET)`.** `(DET)` is a split-set
  condition; at its own boundary it says `J/h^2 >= 2 ln(8 L Bcap/eps)`,
  which is a statement about `h` and `J` only and gives no lower bound on
  the model-separation likelihood beyond what `(MAR)` already assumes.
* **Treating the profile maximum as a `sqrt(J t)` fluctuation.** The
  maximum over the simplex is a concave-maximum gain; its rigorous upper
  bound is `O(ln J + x)` (Theorem 3.2), and it can only hurt the lower
  direction.
* **Using the exact second-order constant `26/h^2` as a proved input.**
  It is not proved; the proved two-point value is `K_1` at a differing
  coordinate with an `O(s^3)` remainder (Theorem 2.3), and the obstruction
  of Corollary 4.3 is stated so that it does not depend on the second-order
  constant (it uses the upper bound `K_2 s^2`).

## 8. Ledger

* **Question.** Is there a uniform-in-`h` fluctuation bound for the
  separation step of Lemma 5.2 with the correct scaling, and what is its
  exact status?
* **Result.** The correct upper scale is `h^{-1} sqrt(J t)` (in the exact
  two-point instance the per-read KL and chi-square are `Theta(h^{-2})` at
  mass deficit `1/h`; in general `chi2 <= K_2/h^2`), not
  `sqrt(J t)`: the recorded scale is `Theta(h)` too large and has the
  wrong shape for the profile maximum (`O(ln J + x)`). An `h`-uniform
  Bernstein bound is proved with `b <= 6 ln 60 + ln 3 < 25.67`, and an
  exact profile e-value bound with `G(x) = 1 + x + 2 ln(1944000 J) +
  18 ln 2`. The exact obstruction is proved conditionally on `Uhat = U`:
  at `s = 1/h` (not attained, `R-O2U-7`) the selection rule fails with
  probability `>= 1 - 2 e^{-50}` for every `h` with `H_0 <= h < K`
  (`H_0 = 3014267`, `L = 400`); `(MAR)` and `(DET)` fail there too, and
  `Uhat = U` is not discharged, so Lemma 5.2 is not refuted. Lemma 5.2
  stays **OPEN**; `O2` and `E13` stay **OPEN**.
* **Epistemic class.** Theorems 2.1, 2.2, 2.3, 3.1, 3.2, 4.1, 4.2,
  Corollary 4.3 and Theorem 5.1 are proved here (with the stated audited
  imports and conditional hypotheses); the numerical brackets are
  computed exact evidence; the status of Lemma 5.2 and of the sup over
  weights is open. No general lower bound for `O(nL)` algorithms is
  claimed.
* **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 400`;
  `S in C_506 cap R2`; `R2_small` (`c_G <= 3`, diameter `<= 2`); the exact
  cluster of Lemma 4.1; `Uhat = U` (the split-set event of Lemma 5.1); the
  plurality event; `J <= m <= 60 L Kguard`; `M = L`.
* **Evidence.** The proofs above and the exact verifier
  [`verify_506_x10_o2_uniform.py`](verify_506_x10_o2_uniform.py)
  (`108` checks default, `2107` with `--slow`, ten semantic mutations).
* **Failed approaches.** Recorded in Sec. 7.
* **Recommended next packet.** (a) Close the sup over weights for
  `h < H_0`: a localized Bernstein over `beta` near the KL minimizer with
  the exact curvature, and the exact profile expansion. (b) Decide whether
  a different selection rule (margin `O(1)` instead of `L`, or a
  likelihood-ratio threshold calibrated by the profile) can be certified on
  `R2_small` below `H_0`. (c) The weight clause `(I)` is obstructed at the
  ladder for the audited route; a different weight estimator remains open.
* **Branch and commit.** `research/506-s50-o2uniform-20261222`, based on
  `origin/optimal-noisy` at `aaa2d3ed`.

# The Lemma 5.2 fluctuation bound: exact status, exact constants and the exact obstruction (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **research note, partial result; exact evaluation and obstruction.**
Session 50, 2026-12-22, branch `research/506-s50-o2fluct-20261222`, based on
`origin/optimal-noisy` at `62e0d12a`. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion.
**`O2`, `E13`, `X8'`, `(P-complete)` and `(P-sound)` on `R2_open`, `(SUP')`
and milestone 2 remain open; no leaf is upgraded.** This note is
**unaudited**; its labels are the note's own. Independent audit
(2026-12-22): [x10-o2-fluct-506-review.md](x10-o2-fluct-506-review.md), overall
PASS with repairs `R-O2FL-1..6`, applied below with dated notes.

This note is the packet recommended by
[x10-o2-support-506-review.md](x10-o2-support-506-review.md) §12 item (a):
"the Lemma 5.2 fluctuation bound is the nearest decisive target". It works
on [r2-sup3-506.md](r2-sup3-506.md) §5.2 in its repaired form (audits
[r2-sup3-audit-506.md](r2-sup3-audit-506.md),
[r2-sup3-reaudit-506.md](r2-sup3-reaudit-506.md), repairs `R1-R14` in
force), together with the `O2` series
[x10-o2-support-506.md](x10-o2-support-506.md) (`R-O2SU-1..7`) and
[x10-o2-constant-506.md](x10-o2-constant-506.md) (`R-O2C-1..8`). It does not
reopen any recorded failed approach.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`).

Companion finite check:
[`verify_506_x10_o2_fluct.py`](verify_506_x10_o2_fluct.py) (standard
library only; exact `int`/`Fraction` arithmetic; logarithms as certified
rational intervals from a positive `atanh` series with a geometric
remainder; no floating point in any decision; no randomness; every block
fatal on failure; a mutation block that requires real checks to fail on
semantically changed inputs). It checks the finite instances and the
exact arithmetic of Sec. 2-Sec. 5; it checks no analytical proof.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | the present-class inequality of Lemma 5.2 | **PROVED** from `(DET)`: the coefficient is `kappa(h) J/h^2` with `kappa(h) >= kappa(400) = 2689600000/1241 > 2.16 x 10^6`, so `(DET)` gives it with a factor `> 4.3 x 10^6` (Theorem 2.1). |
| 2 | `(MAR)` as a separation certificate | **NOT SUFFICIENT** under the sketch's own `KL >= (3/2)/h^2`: it gives an expected gap of at most `(3L + 54 ln 2)/52 < L`, short of the margin `M = L`; the shortfall-to-mean ratio is at most `49/3` (asymptotically `49/3`, `15.8` at `L = 400`) (Theorem 3.1). `(MAR)` is calibrated to the second-order constant `26/h^2`, which is **not proved** (Sec. 4). |
| 3 | the fluctuation term `O(sqrt(J log(1/eps)))` | **OPEN**, and mis-scaled: the exact per-read variance is at most the reverse chi-square, which is `Theta(1/h^2)` at a mass difference `1/h`, so the scale is `sqrt(J t)/h`, not `sqrt(J t)` (Theorem 4.1). The max over the simplex and the sup-norm term are not closed by the crude bound (Theorem 4.2). |
| 4 | Lemma 5.2 as a whole | **OPEN**: the present-class half is proved, the separation half is a sketch; no counterexample is claimed (Theorem 6.1). |
| 5 | Lemma 5.1 / the `(DET)` split set | unaffected: `(DET)` is sufficient there (imported audited, `r2-sup3` §5.1). |

Labels: **proved here** is a mathematical argument in this note;
**imported audited** a statement of a merged note with its recorded audit
status; **computed exact** a finite exact computation, evidence for the
listed instances only; **open** no proof.

## 1. Lemma 5.2 exactly, and its margin

`r2-sup3` §5.2, on `Uhat = U` (Lemma 5.1) and the plurality event: for
each model `W` of at most three distinct words of the form (plurality word
outside `U`, letters `a(i)` at `i in U`) and each read of the cluster,
`p_{W,beta}(y_U)` is the mixture probability of the read's pattern with
`beta` on the simplex, and `loglik(W) = max_beta sum_reads log
p_{W,beta}(y_U)`. **Selection:** the smallest model whose `loglik` is
within a margin

```
M = L
```

of the maximum, ties broken lexicographically. **Lemma 5.2:** the selected
model is `G` exactly, on that event, provided

```
(MAR)      J * (1/h)^2 * 26  >=  L + ln(64^3)                (separation)
           J * (41/60)^2 / (1/30 + 41/(90 h))  >=  ln(8 L Bcap/eps)   (present class)
```

The present-class inequality is stated in `r2-sup3` to be implied by
`(DET)`. The proof sketch gives only the quadratic separation bound
`KL >= (1/h)^2 * 3/2` (for a candidate that omits or merges a true
window), says "the expected log-likelihood deficit is `J` times this",
and says "the fluctuation term `O(sqrt(J log(1/eps)))` is **not** derived
in full". The number of models is at most `64^3`.

For a candidate `W` and `beta`, write

```
q(y)    = p_{G,beta*}(y),   beta*_w = m_w/M_G,      (the truth)
p_beta(y) = p_{W,beta}(y),
ell_beta(y) = log(p_beta(y)/q(y)),                  (per-read log ratio)
S_beta  = - sum_{r=1}^{J} ell_beta(Y_r).            (per-candidate gap)
```

Then `E_q ell = -KL(q||p)` and `E_q S = J KL(q||p)`. `G` is selected if
every smaller model has `loglik(W) < loglik(G) - M` and, in addition,
`max_W loglik(W) - loglik(G) <= M` (the second condition is the sketch's
claim that a spurious window gains at most `O(1) < M`, which is not proved
here); since `loglik(G) >= sum log q`, it suffices that for every smaller `W`
and every `beta`

```
S_beta  >  M  =  L                               (with probability 1 - eps')
```

because `loglik(W) = max_beta sum log p_beta <= max_beta (sum log q - M)` is
what has to fail to happen. The comparison `S_beta` against `M` is the
whole separation problem; the two sufficient inequalities above are an
attempt to settle it by bounding `E S` and the fluctuation separately.

R-O2FL-4 (audit, 2026-12-22). The selection reduction omitted the condition
that `G` be within `M` of the maximum over all models: a larger (spurious or
same-size) model beating `G` by more than `M` would make `G` ineligible
whatever the smaller models do. The sentence is narrowed above; the
sketch's `O(1)` gain for an added window is not proved, and the status of
Lemma 5.2 is open either way.

## 2. The present-class inequality is implied by `(DET)`

**Theorem 2.1 (proved here).** Let `h >= L >= 400` and

```
kappa(h) = h^2 (41/60)^2 / (1/30 + 41/(90 h)).
```

Then `kappa` is increasing on `h > 0` and `kappa(h) >= kappa(400) =
2689600000/1241 > 2167284`. Hence `(DET)`, `J/h^2 >= 2 ln(8 L Bcap/eps)`,
implies

```
J (41/60)^2 / (1/30 + 41/(90 h)) = kappa(h) (J/h^2)
   >= (2689600000/1241) * 2 ln(8 L Bcap/eps)  >  4.3 x 10^6 ln(8 L Bcap/eps).
```

*Proof.* `1/30 + 41/(90h) = (3h + 41)/(90h)`, so `kappa(h) =
(1681/3600) * 90h^3/(3h+41) = (1681/40) h^3/(3h+41)`. Its derivative has
the sign of `3h^2(3h+41) - 3h^3 = 3h^2(2h+41) > 0`. At `h = 400`,
`kappa = (1681/40) * 64000000/1241 = 1681 * 1600000/1241 = 2689600000/1241`.
Numerically `2689600000/1241 = 2167284.4...`. `[]`

This half of Lemma 5.2 is in good shape: `(DET)` is stronger than needed by
a factor of more than `4.3 x 10^6`. Nothing below improves or weakens it.

## 3. `(MAR)` does not cover the margin

**Theorem 3.1 (proved here; exact arithmetic).** Grant the sketch's
separation constant `KL >= (3/2)/h^2`. Then `(MAR)` implies

```
E S  >=  J KL  >=  (3/2)(L + ln(64^3))/26  =  (3L + 54 ln 2)/52  <  L,
```

so the expected gap is below the margin for every `L >= 1`, with shortfall

```
L - E S  <=  (49 L - 54 ln 2)/52  =  376.203...   at  L = 400
```

(the shortfall is only *upper*-bounded: `E S` is lower-bounded, `376.203...`
at `L = 400`).

*Proof.* `ln(64^3) = 18 ln 2`. `(3L + 54 ln 2)/52 < L` iff `54 ln 2 <
49 L`, true since `54 ln 2 < 38 < 49`. At `L = 400`: `(49*400 - 54 ln
2)/52 = 376.203...` (`54 ln 2 = 37.43`) `[]`

R-O2FL-1 (audit, 2026-12-22). The first version had the shortfall inequality
reversed (`L - E S >= ... >= 376.2 at L = 400`) and said `(MAR)` is short "by
a factor `>= 49/3`". Since `E S` is only lower-bounded, the shortfall is at
most the displayed quantity; the ratio `(L - E S)/E S` is at most
`(49L - 54 ln 2)/(3L + 54 ln 2) = 49/3 - 936 ln 2/(3L + 54 ln 2) < 49/3`
(`15.81` at `L = 400`), with limit `49/3`; equivalently
`L/E S >= 52L/(3L + 54 ln 2) > 16.8` at `L = 400`. The conclusion that the
mean alone does not cover the margin is unchanged.

So `(MAR)` leaves the mean short of the margin by a ratio at most
`49/3 = 16.3` (the limit as `L -> infinity`; `15.8` at `L = 400`) even
before any fluctuation is added. A condition of the same shape that would
cover the mean is `(3/2) J/h^2 >= L`, i.e. `J/h^2 >= 2L/3`; `(MAR)` gives
`J/h^2 >= L/26`.

**Remark 3.2 (computed exact).** The second-order constant is larger than
`3/2`. At the one-coordinate instance (`h = 400`, truth masses
`(399/400, 1/400)` on two words differing at one coordinate, candidate the
first word), the exact `KL` is `(2843/3000) ln(2843/2850) + (19/1000)
ln(57/50) = 0.00015907...`, i.e. `25.45/h^2`, and the exact chi-square is
`(49/9000000)(20/19 + 60) = 53.18/h^2`. As `h -> infinity` the ratio
`h^2 KL` tends to `(1/2)(14/15)^2(20/19 + 60) = 22736/855 = 26.59...`,
consistent with the constant `26` of `(MAR)`. This is a finite
exact computation, evidence for the listed instance, not a proof of
`KL >= 26/h^2`; the proved bound stays `3/2`.

## 4. The fluctuation term: exact identities and the right scale

**Theorem 4.1 (proved here).** Let `q` be a probability vector on a finite
set, `p` a probability vector with `p > 0`, `X = p/q`, `ell = log X`.

1. `E_q X = 1` and `E_q (1/X) = sum_y q(y)^2/p(y) = 1 + chi2(q||p)` with
   `chi2(q||p) = sum_y (q(y)-p(y))^2/p(y)`.
2. `(log x)^2 <= x + 1/x - 2` for every `x > 0`.
3. Hence `E_q ell^2 <= chi2(q||p)` and `Var_q(ell) <= chi2(q||p)`.
4. Bernstein: let `b` be a uniform upper bound on `ell - E ell`
   (e.g. `b = 2 max_y |log(q(y)/p(y))|`). Then for
   `Z = sum_{r=1}^J ell(Y_r)` and `V = Var(ell)`,
   `P(Z >= E Z + sqrt(2 J V t) + (2/3) b t) <= e^{-t}`.

*Proof.* (1) is direct. (2): put `y = sqrt(x)`; for `y >= 1`,
`2 ln y <= y - 1/y` (equal at `1`, derivative `2/y <= 1 + 1/y^2` iff
`(y-1)^2 >= 0`), and the expression `x + 1/x - 2 = (y - 1/y)^2` is
symmetric under `x -> 1/x`. (3): `E[1/X] - 1 = sum q^2/p - 1 = sum
(q-p)^2/p`. (4) is the standard Bernstein inequality for independent
summands bounded above. `[]`

The scale: at a mass difference `1/h` on one coordinate, `chi2 =
Theta(1/h^2)` with an explicit constant: at least `2(14/15)^2/(19/20) =
1568/855 = 1.83` per differing coordinate from the single-letter term, and
`45472/855 = 53.18` when both letters are counted. So the fluctuation over
`J` reads is `O(sqrt(J t)/h)`, not the sketch's `O(sqrt(J t))`: the printed
term is larger than the true scale by a factor `h`. This is a repair in the
conservative direction (if it could be derived it would suffice), but it
also shows the sketch is not tracking the right quantity.

**The max over `beta`.** `loglik(W) = max_beta sum log p_beta` over a
simplex of dimension at most `2`. A grid or chaining argument covers it and
adds `ln N` to `t`; at resolution `1/J` on a `2`-simplex, `N = O(J^2)`, so
`ln N = O(ln J)`. This term is finite and small; the term that is not
controlled is the sup-norm term `(2/3) b t` with `b = 2 max |log(q/p)|`,
which grows with `h` and with the smallest candidate weight.

**Theorem 4.2 (proved here; the crude bound does not close).** Take
`V <= chi2(q||p)` and `t = ln(64^3/eps) + ln N >= 72` at `eps = 1/1000`
(the last inequality at `J = Theta(Jmax)`, where `ln N = 2 ln J + O(1)`;
for smaller `J` both `t` and `2JV` are smaller and the bound below is
larger).

1. With the sketch's `KL = (3/2)/h^2` and the identification
   `V = chi2 = 2KL` (an extra hypothesis, not implied by `KL` alone: the
   exact one-coordinate instance has `chi2/KL = 2.09` at `h = 400`), so
   `V = 3/h^2`, and `(MAR)`, `M - E S <= 376.203...` at `L = 400`,
   `2 J V = 6 J/h^2 = 95.2`, and the exponent is at most
   `376.21^2/(95.2 + 48 b)`. It reaches `72` only for `b <= 38.9` (and in fact
   only for `b <= 6.11`). So the crude bound is not automatic even in the
   most favourable case; it is a condition on the sup norm.
2. With the second-order constant `KL = 26/h^2` and `V = 2KL = 52/h^2`
   (the same extra hypothesis) the mean already satisfies
   `E S = L + 18 ln 2 > M`, so `M - E S = -18 ln 2` is negative and the
   one-sided upper Bernstein bound has no positive deviation to bound: it
   gives no estimate for the lower-tail event `S <= M`, whatever `b` is; a
   two-sided form gives exponent at most `(18 ln 2)^2/(2 J V) < 1`.

R-O2FL-2 (audit, 2026-12-22). Two narrowings in Theorem 4.2. The shortfall
again had the direction reversed (`M - E S >= 376.2`; it is `<=`), and
`V = 2KL` is not a consequence of `KL = c/h^2` -- the exact one-coordinate
instance has `h^2 chi2 = 53.18` against `h^2 KL = 25.45` -- so it is stated as
an added hypothesis. The `t >= 72` inequality holds at `J = Theta(Jmax)`
only, and the exact threshold in `b` for `t = 72` is `6.113`; `38.9` is the
threshold of the upper bound `376.21^2/(95.2 + 48b)`. The conclusion that the
crude sup-norm route does not close is unchanged.

The sharp route avoids `b`: it needs the local quadratic expansion of the
concave maximum, which the sketch does not do.

## 5. The exact obstruction

**Theorem 5.1 (proved here; exact).** Let `L = 400`, `h in R2` and
`J <= 60 L Kguard(L) = 629155200000`. With `V = 1/h^2`, `t = ln(1000)`
and the most optimistic separation `KL = (3/2)/h^2`, the ratio

```
R = sqrt(2 J V t) / (J KL) = sqrt(8 t h^2 / (9 J))
```

is `> 1` for every `h >= 321000`. At `h = 10^7` and `J = 629155200000`,
`R = 31.24...` (`R^2 = 975.9...`).

*Proof.* `R > 1` iff `8 t h^2 > 9 J`; `J <= 60 L Kguard` gives it for
`h^2 > 9 * 60 * 400 * 26214800/(8 ln 1000) = 1.0246... x 10^11`, whose
square root lies in `(320000, 321000)`. `h = 10^7` is at most
`Kguard = 26214800`. `[]`

This is the exact obstruction: the fluctuation-to-signal ratio grows like
`h/sqrt(J)`, and `h` can be as large as `K-1` while `J` is capped at
`60 L Kguard`. The region `h > 320000` is nonempty inside `R2`, so no
separation argument of the form "signal `C J/h^2` beats fluctuation
`sqrt(J t)/h`" can hold uniformly over the class with a fixed `C`: at
`L = 400` the boundary is
`C >= sqrt(2 t)(K-1)/sqrt(60 L Kguard) = 76.65` (with `K(400) = 16356417`),
and the requirement grows with `L` (`272.5` at `L = 500`, `12243` at
`L = 800`). `(MAR)` has `C = 26`.

R-O2FL-3 (audit, 2026-12-22). The first version wrote `C >=
sqrt(2 t Kguard/(60 L)) = 122.8 at L = 400`. That uses `h = Kguard`, but on
`R2` one has `h < K = ceil(L sqrt(V^L))`, and `K < Kguard` (at `L = 400`,
`K = 16356417 < 26214800`). With `h <= K-1` the L=400 boundary is `76.65`;
`122.8` is not attained. The conclusion that no fixed `C` suffices is
unchanged (it is now stronger: the requirement grows with `L`), and
`(MAR)`'s `C = 26` fails either way.

**Theorem 5.2 (proved here; exact).** At the `(MAR)` boundary, with the
second-order constant `KL = 26/h^2` and `V = 52/h^2`, the noncentrality of
the log-likelihood-ratio is `lambda = 2 J KL = 52 J/h^2 = 2L + 36 ln 2`
exactly. Hence the noncentrality exceeds the margin
`2M = 2L` by only `36 ln 2 = 24.95`, which is less than one standard
deviation `sqrt(2 + 4 lambda) = 57.5` (and less than the cruder
`sqrt(2 lambda) = 40.6`) at `L = 400`: `(36 ln 2)^2 = 622.7 < 4L + 72 ln 2 =
1649.9`. A noncentral chi-square with these parameters has its upper tail
there, so `P(LR <= 2M)` is not small (about `0.33` by the exact 1-df
normal-square identity; `0.27` is the cruder normal approximation with mean
`lambda` and standard deviation `sqrt(2 lambda)`); the exact tail is not
computed here. `(MAR)` is a mean condition and not a tail condition.

*Proof.* `J/h^2 = (L + 18 ln 2)/26` gives `52 J/h^2 = 2L + 36 ln 2`. `[]`

R-O2FL-5 (audit, 2026-12-22). The standard deviation of a 1-df noncentral
chi-square with noncentrality `lambda` is `sqrt(2 + 4 lambda) = 57.5`, not
`sqrt(2 lambda) = 40.6`; the latter is the normal approximation with mean
`lambda`. With the exact identity `P((Z + sqrt(lambda))^2 <= T) =
Phi(sqrt(T) - sqrt(lambda)) - Phi(-sqrt(T) - sqrt(lambda))` the value is
`0.3308`, not `0.27`. The conclusions ("not small", "below one standard
deviation") are unchanged.

Theorem 5.2 uses the unproved second-order constant; with the proved
`KL = 3/(2h^2)` the mean is `47.6` against `800`, i.e. `17x` short
(Theorem 3.1). Either way `(MAR)` does not establish the separation.

## 6. What `(DET)` and `(MAR)` give, exactly

**Theorem 6.1 (proved here; assembled).**

1. `(DET)` is **sufficient** for Lemma 5.1 and for the present-class
   inequality of Lemma 5.2 (Theorem 2.1). The first is imported audited
   (`r2-sup3` §5.1 with `R4`); the second is proved here.
2. `(MAR)` is **not sufficient** for the separation half of Lemma 5.2: it
   is short of the margin under the sketch's own `KL` (Theorem 3.1) and is
   a mean condition at its second-order constant (Theorem 5.2).
3. The fluctuation term is **open**: not derived, mis-scaled in the sketch,
   and not closable uniformly by the crude sup-norm bound (Theorem 5.1,
   Theorem 4.2).
4. No counterexample to Lemma 5.2 is claimed; the lemma may well be true.
   What is established is that the sketch's constants do not prove it and
   that the two sufficient inequalities do not jointly imply it.

## 7. Failed approaches

* **Closing the fluctuation by a sup-norm union bound over the simplex.**
  The linear term `(2/3) b t` with `b = sup(ell - E ell)` is not dominated
  at the `(MAR)` boundary (Theorem 4.2): under the sketch's `KL` it needs
  `b <= 38.9`, and under the second-order constant no positive deviation
  exists at all.
* **Using the sketch's printed chi-square arithmetic.** `2(14/15)^2/(19/20)
  = 1568/855 = 1.83`, not `>= 3` as printed. The correct one-coordinate
  value, summing both letters, is `(14/15)^2(20/19 + 60) = 45472/855 =
  53.18`. The printed line is arithmetically wrong as written; with both
  terms the conclusion `>= 3` is true.
* **Deriving the separation from `(DET)`.** `(DET)` gives `J/h^2 >=
  2 ln(8 L Bcap/eps)`; at `L = 400`, `Bcap = 800`, `eps = 1/1000` that is
  `43.3`, while the margin needs a multiple of `L = 400` in the same
  units. `(DET)` says nothing about the model-selection step.
* **Treating `(MAR)` as a tail condition.** At its boundary the margin lies
  within `0.44` standard deviations of the noncentrality (`0.61` with the
  cruder `sqrt(2 lambda)`; Theorem 5.2), so
  there is no large-deviation room; the tail is not `eps`.

## 8. Ledger

* **Question.** Determine the exact status of the Lemma 5.2 fluctuation
  bound of [r2-sup3-506.md](r2-sup3-506.md) §5.2: prove Lemma 5.2 with
  exact constants, or find its exact obstruction; state what it gives for
  `(DET)` and `(MAR)`.
* **Result.** The present-class inequality is implied by `(DET)` with a
  factor `> 4.3 x 10^6` (Theorem 2.1). `(MAR)` does not cover the margin
  `M = L` under the sketch's own `KL >= (3/2)/h^2` (Theorem 3.1), and at
  its second-order calibration `26/h^2` the likelihood-ratio mean sits
  only `36 ln 2` above the margin, below one standard deviation (Theorem
  5.2). The fluctuation term is open, mis-scaled (`sqrt(J t)/h`, not
  `sqrt(J t)`; Theorem 4.1), and the crude bound is not uniform
  (Theorem 5.1: the fluctuation-to-signal ratio exceeds `1` for every
  `h >= 321000` at `L = 400`, and is `31.24` at `h = 10^7`). Lemma 5.2 stays
  **OPEN**; no counterexample is claimed.
* **Epistemic class.** Theorems 2.1, 3.1, 4.1, 5.1, 5.2 and 6.1 are proved
  here (elementary exact arithmetic and concentration); Remark 3.2 is
  computed exact (evidence for the instance); the status of Lemma 5.2 is
  open. No general lower bound for `O(nL)` algorithms is claimed.
* **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 400`;
  `h in R2` (so `h < K <= Kguard`); `J <= m <= 60 L Kguard`; the clustering
  event of Lemma 4.1; the sketch's `KL` bound when granting it explicitly;
  the identification `V = chi2 = 2KL` where Theorem 4.2 or 5.2 uses it.
* **Evidence.** The proofs above and the exact verifier
  `verify_506_x10_o2_fluct.py`.
* **Failed approaches.** Recorded in Sec. 7.
* **Recommended next packet.** (a) A rigorous second-order KL lower bound
  `KL >= c/h^2` with `c` near `26` (an exact chi-square expansion with an
  error term), replacing the proved `3/2`; (b) the sharp local expansion of
  the concave maximum over the simplex (bounded score, third-moment
  control) to replace the `b`-dependent Bernstein term by the noncentral
  chi-square tail; (c) re-calibrate `(MAR)` to a tail inequality once (a)
  and (b) exist. All three are named milestone obligations, not new
  problems.
* **Branch and commit.** `research/506-s50-o2fluct-20261222`; the note was
  written on `origin/optimal-noisy` at `62e0d12a`, an ancestor of the merged
  tip `1954559a` (packet tip `d96a2ef4`). Audited on
  `research/506-s50-o2fluctaudit-20261222`.

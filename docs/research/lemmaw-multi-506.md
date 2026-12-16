# Multi-coordinate far averages at `B ~ L`: exact covariances, a sharpened
# universal margin bound, and an anti-concentration bound that does not
# rescue the DF route (#506, milestone 2, leaf O7)

Status: **research note; independently audited 2026-12-16, PASS with
repairs R-AUD1--R-AUD7 in
[lemmaw-multi-506-review.md](lemmaw-multi-506-review.md).** Session 50, 2026-12-16, branch
`research/506-s50-o7multi-20261216`, based on
`origin/research/506-s50-o7phi-20261216` with `origin/optimal-noisy` merged
in. It attacks gap-map leaf O7 (Lemma W near `B ~ L`) on the
multi-coordinate question left open by
[lemmaw-chern-506.md](lemmaw-chern-506.md) Section 6 items 1--2 and
[lemmaw-phi-margin-506.md](lemmaw-phi-margin-506.md) Section 5, building on
the audited chern note (PASS with repairs R-CH-1--R-CH-9 in
[lemmaw-chern-506-review.md](lemmaw-chern-506-review.md)) and on the
phi-margin note, which was unaudited when this packet read it and was
independently audited (PASS with repairs R-P1--R-P13) on `optimal-noisy`
while it ran; nothing below relies on it. It does **not** prove Lemma W
in general, does not close O7 (O7 stays **OPEN**, E27 keeps its label),
proves no general lower bound, and claims no milestone completion.
Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); Lemma W
in [b-gt-l-width9-506.md](b-gt-l-width9-506.md); Theorems NearDF / NearNF
in [lemmaw-near-506.md](lemmaw-near-506.md) (audited PASS with repairs
R-NEAR-1--R-NEAR-5); Theorem MU, Theorem 2.5, Lemmas 2.1--2.4 of
[lemmaw-mu-506.md](lemmaw-mu-506.md) (audited PASS with repairs
R-MU-1--R-MU-9); Theorems CHERN-1--CHERN-3 and Lemma 4.1 of
[lemmaw-chern-506.md](lemmaw-chern-506.md) (audited as repaired);
Theorems T1--T3 of [lemmaw-phi-margin-506.md](lemmaw-phi-margin-506.md)
(audited on `optimal-noisy` after this packet read it; used as context
only).

Companion finite verifier:
[`verify_506_lemmaw_multi.py`](verify_506_lemmaw_multi.py) (standard
library only; integers and `Fraction`s only; no randomness; no floating
point in any decision; 1050 exact checks).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **imported standard** (textbook inequality in
explicit form), **verified finite** (exact bounded computation; listed
instances only), **evidence**, conjectures labelled **open**.

## 0. Result

Fix `L >= 2`, `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^{-1}`, `K_L = floor(L/25)`, `eta_L = (59/56)^L 59^{-(K_L+1)}`, and
for `0 <= d <= L`

```
P_d(k)  = Pr[ Bin(L-d,1/20) + Bin(d,59/60) = k ]      (mu Lemma 2.3),
a_d     = 59^{K_L+1} sum_{k>K_L} P_d(k) (-1/59)^k,
m_d     = 59^{2(K_L+1)} sum_{k>K_L} P_d(k) 59^{-2k}.
```

For a truth `x`, a candidate `g`, a width-`L` window `w` and a read `Y`:
`F_w(Y) = T_w(Y) 1[k(Y,w) > K_L]`, `A(w) = (1/n) sum_i F_w(Y_i)`,
`phi_x(w) = E_x[F_w] = eta_L sum_v p_x(v) a_{d_H(v,w)}`,
`Delta(w) = phi_g(w) - phi_S(w)`, and `M_x(w,w') = Cov_x(F_w,F_{w'})`.

**Theorem A (exact per-coordinate moments; imported audited Theorem 2.5,
regrouped, plus proved here).** *For every truth `x`, window `w` and `d`:*
`E_x[F_w] = eta_L sum_v p_x(v) a_{d(v,w)}` and
`E_x[F_w^2] = eta_L^2 sum_v p_x(v) m_{d(v,w)}`; hence
`Var_x(A(w)) = (1/n)(sum_v p_x(v) m_{d(v,w)} - (sum_v p_x(v) a_{d(v,w)})^2)`.

**Theorem M1 (sharpened universal far-mean bound; proved here).** *For
every `L >= 2` and `0 <= d <= L`:*

```
|a_d| <= 2 e^{-L/1000}.
```

*Consequently, for every two circular truths `S, g` (any lengths) and
every width-`L` window `w`:*

```
|phi_g(w) - phi_S(w)| <= 4 eta_L e^{-L/1000}.       (M1)
```

**Theorem M2 (far-average anti-concentration; proved here).** *For every
`L >= 10000`: `m_0 >= e^{-L/550}`. For every `L >= 10^5`, every candidate
`g` with `|g| = m' <= 2L+12` and every tested `w in supp(p_g)`:*

```
Var_g(F_w) >= (1/(16L)) e^{-L/550} eta_L^2,
sd_g(A(w)) >= e^{-L/1100} eta_L / (4 sqrt(L n)).
```

*This is the variance lower bound requested as chern Section 6 item 2.*

**Theorem M3 (single-coordinate exact-scale obstruction; proved here).**
*For every `L >= 10^5`, every in-class pair with `m' <= 2L+12` and every
tested `w`:*

```
Delta(w)^2 / Var_g(F_w) <= 256 L e^{-L/5500},
```

*and with `n <= 5121 L^5` reads (the `C0 = 1` slice of (JNEAR)) the best
single-coordinate two-point signal-to-noise ratio satisfies*

```
n Delta(w)^2 / Var_g(F_w) <= 5.24*10^6 L^6 e^{-L/5500} < 1   (L >= 600000).
```

*So the exact-scale standardised mean gap is `< 1`: the mean shift is an
order of magnitude below the true per-read spread (not only below the
Bernstein proxy `s_H` of the chern note). This obstructs the mean-shift
route but does not by itself rule out a threshold test, which would need
shape (local-limit) input beyond means and variances; see `§6`.
(Audit repair R-AUD3, 2026-12-16: the former `no test separates, even
at the exact optimal threshold` gloss is narrowed, and the `C0 = 1`
slice is labelled.)*

**Theorem M4 (multi-coordinate linear obstruction; proved here under the
covariance hypothesis (H-cov)).** *(H-cov): the smallest eigenvalue of the
exact per-read covariance normalised by `eta_L^2` satisfies
`lambda_min(M_g/eta_L^2) >= 1/(24L)` (the verifier's `M_g` is this
normalised matrix; all SNR quotients are scale-free).
Under (H-cov), for the two-run witness family (`K = |T(g)| <= L+2`),
every weight vector `c in R^{T(g)}` gives for the statistic
`sum_w c_w A(w)` has*

```
n (c.Delta)^2 / (c^T M_g c) <= 384 n K L e^{-L/500}
                            <= 3.93*10^6 L^7 e^{-L/500} < 1   (L >= 10^5),
```

*with `n <= 5121L^5` (the `C0 = 1` slice of (JNEAR)). Hence the
standardised linear gap is `< 1` for every weight vector; as in M3 this
obstructs the linear mean-shift route but does not disprove separation
without shape input. (H-cov) is **verified finite** for `L = 4..10` (exact rational `LDL^T`), and is **open** in
general. (Audit repair R-AUD4, 2026-12-16: (H-cov) normalised, the
separation gloss narrowed, the witness scope and `C0 = 1` slice
labelled.)*

**Theorem M5 (exact finite multi-coordinate table; verified finite
`L = 4..10`).** *For the two-run pair `S_L = A^{L+5}C`,
`g_L = A^{L+12}CA^{L-2}C` and `T(g_L) = supp(p_{g_L})` (`K = L+2`): the
optimal (oracle) linear gain over the best single window is
`Delta^T M_g^{-1} Delta / max_w Delta(w)^2/M_g(w,w)`, equal to*

| L | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|
| gain | 1.341 | 1.352 | 1.353 | 1.348 | 1.339 | 1.328 | 1.316 |

*so combining all `L+2` windows buys a factor at most `1.36` (peaking at
`L = 6`; nonincreasing from `L = 6` on), not
`sqrt(K)`; at `L = 10` the uniform far average `Abar = (1/K) sum_w A(w)`
has signal-to-noise `0.001436` against the oracle `0.019442` (a factor
`13.5` worse), and the oracle grows with `j` windows as
`0.003228, 0.004692, 0.004823, 0.017773, 0.018628, 0.018959, 0.019134,
0.019242, 0.019316, 0.019369, 0.019410, 0.019442` (`j = 1..12`),
saturating after a few windows. For the audited
order-2-equal in-class pair `AACACC`/`AACCAC` (`L = 4,5`, small-`L`
surrogate for the nonconstructive Blind family) the gains are `2.399` and
`4.981` -- the largest amplification observed, at `L` far outside the
Section 1.2 regime. (Audit repair R-AUD5, 2026-12-16: all joint-derived
values recomputed after the `1/30` joint-law correction R-AUD6.)*

**Plain answer (per family).**

- **Two-run family at `B ~ L`:** No. The single-coordinate mean-shift
  route is obstructed at the exact scale (M3, unconditional); every linear
  multi-coordinate mean-shift combination is obstructed under (H-cov)
  (M4); and the exact finite covariances (M5) show the oracle
  multi-coordinate gain over one window is `<= 1.36` (peaking at `L = 6`),
  so there is no numerical hint of amplification. Neither M3 nor M4
  disproves a threshold test exploiting shape beyond means and variances
  (open `§6`).
- **Blind prime-`h` family at `B ~ L`:** Inapplicable: no Blind pair
  occurs at `B ~ L`, since `h > 2^{L-2} > B_L` (phi-margin note, Section 5,
  imported). At its own `B = h` the far-average regime is vacuous
  (`n e^{-L/1250} >> 1`), so the multi-coordinate far-average question
  does not apply there either; status **open**.
- **Condition under which multi-coordinate could work:** only if a pair
  had `Delta(w)` of the order of the true spread of `A(w)` at many
  coordinates. The bounds here exclude exactly that for linear statistics
  (with (H-cov)), but they do **not** exclude a nonlinear conjunction of
  intervals that exploits a difference between the two joint laws beyond
  a mean shift; that is reduced to (6.1) and stays **open**.

Lemma W in general and O7 remain **OPEN**; E27 keeps its label; no other
leaf is upgraded.

## 1. Setting, definitions, imports

Benchmark, read law, `C_506`, `N*`, `U`, Definition P/V and Lemma W are as
in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) Sections 0--1 and
[composition3-promise-506.md](composition3-promise-506.md) Sections 1--3
(imported at their audited scopes). Class DF0 is class DF of
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.1; the witness
candidates have `m' = |g| <= 2L+12` (repair R-CH-7 of the chern audit).

Imported audited inputs, at their stated scopes:

- (JMU) Theorem 2.5, Lemma 2.1 (`T_w(Y) = (59/56)^L (-1/59)^{k}`), Lemma
  2.3 (window decomposition), Lemma 2.4 and Theorem MU of
  [lemmaw-mu-506.md](lemmaw-mu-506.md) (audited PASS with repairs).
- (JC) Theorems CHERN-1--CHERN-3, Lemma 4.1 and the definitions
  `eta_L`, `phi_x`, `F_w`, `Z_w` of [lemmaw-chern-506.md](lemmaw-chern-506.md)
  as repaired R-CH-1--R-CH-9 (audited PASS).
- (JNEAR) Section 1.2 of [lemmaw-near-506.md](lemmaw-near-506.md)
  (audited): `B_L = 2L+12`, `n_L = ceil(4 C0 B_L^4 (B_L+3))`,
  `n_L <= 5121 max(C0,1) L^5` for `L >= 10`.
- (JPHI) Theorems T1--T3 of
  [lemmaw-phi-margin-506.md](lemmaw-phi-margin-506.md) are used only as
  context, not as a proof input (independently audited on `optimal-noisy`
  after this packet read them); M1--M4 below are independent of them.

Everything else is proved here or finite (verifier). The per-read identity
`T_w(Y) = (59/56)^L (-1/59)^{k(Y,w)}` is (JMU) Lemma 2.1.

### 1.1 Multi-coordinate statistics

For a tested set `T = T(g) subset supp(p_g)`, `|T| = K`, the far-average
vector is `A = (A(w))_{w in T}`. The natural multi-coordinate statistics
are:

- **linear:** `S_c = sum_w c_w A(w)` with weights `c` computable from
  `(g, T, n, u, L)` (or arbitrary, for upper bounds);
- **far average:** `Abar = (1/K) sum_w A(w)` (the special case
  `c_w = 1/K`);
- **maximum:** `M_T = max_w A(w)`, and the two-sided
  `M_T^{abs} = max_w |A(w)|`.

Exact first and second moments of `A` are Theorem A; the covariance
`M_x(w,w') = (1/n)(E_x[F_w F_{w'}] - phi_x(w) phi_x(w'))` is computed
exactly by the verifier for the listed finite instances (block [B], [C];
the verifier stores the `eta_L^2`-normalised matrix, and every SNR
quotient below is scale-free).
For linear `S_c`: mean `c.phi_x`, variance `(1/n) c^T M_x c`; the
signal-to-noise ratio of `S_c` between `S` and `g` is

```
SNR_c^2 = n (c.Delta)^2 / (c^T M_g c).                 (1.1)
```

The maximum is not linear; Section 6 states what is and is not bounded for
it.

## 2. A sharpened universal far-mean bound (Theorem M1)

**Lemma 2.1 (pmf ratio; proved here).** *For `S_d = Bin(L-d,1/20) +
Bin(d,59/60)` with pmf `P_d` and `S_d > 0`:*

```
P_d(k+1)/P_d(k) <= ((L-k)/19 + 59 d)/(k+1).
```

*Proof.* `(L-k) P_d(k) = sum_i (1-r_i) Q_i(k)` and
`(k+1) P_d(k+1) = sum_i r_i Q_i(k)` where `Q_i` is the law of
`S_d - X_i`. At a match position `r_i = 1/20 = (1-r_i)/19`; at a mismatch
`r_i = 59/60 = 59(1-r_i)`. Hence
`(k+1)P_d(k+1) <= (1/19)(L-k)P_d(k) + 59 d P_d(k)`. []

**Lemma 2.2 (alternating unimodal bound; proved here).** *If
`Q(K+1), Q(K+2), ...` is unimodal (increasing then decreasing), then
`|sum_{k>K} (-1)^k Q(k)| <= 2 max_{k>K} Q(k)`.*

*Proof.* Pair consecutive terms on each side of a maximum and use
monotonicity of the magnitudes; the two sides contribute at most one max
each. []

**Lemma 2.3 (binomial lower-tail certificate; proved here).** *For every
`L >= 2`: `P_0(K_L+1) <= e^{-L/1000}`, where `P_0 = Bin(L,1/20)`.*

*Proof.* Put `k_L = K_L+1 = floor(L/25)+1` and `p_L = P_0(k_L)`. The
ratio `R_L = p_L / p_{L-25}` (for `L >= 26`, `k_L = k_{L-25}+1`) is the
rational function `R_L = [prod_{i=0}^{24}(L-i)] / [(M+1)
prod_{i=0}^{23}(24M+r-1-i)] * (1/20)(19/20)^{24}` on the residue class
`L = 25M+r`, `0 <= r < 25`. The verifier proves exactly, by expanding
`(975/1000) B(M) - A(M)` in powers of `t` at `M = 2+t` for each of the 25
residues and checking that every coefficient is `>= 0` (block [D]), that
`R_L <= 0.975` for every `L >= 50`. Since `0.975 <= e^{-1/40}`
(certified exactly by `0.975^{240} <= (600/1631)^6`, using
`e <= 1631/600`), induction from the exact base `L = 2..74` gives
`p_L <= e^{-L/1000}` for every `L >= 2`. []

**Theorem M1.** *For every `L >= 2`, `0 <= d <= L`: `|a_d| <= 2
e^{-L/1000}`; consequently `|Delta(w)| <= 4 eta_L e^{-L/1000}`.*

*Proof.* Let `Q(k) = P_d(k) 59^{-(k-K-1)}`, so that
`a_d = sum_{k>K} (-1)^{k-K-1} Q(k)`. `P_d` is log-concave (convolution
of log-concave Bernoulli laws), hence so is `Q`, hence `Q` is
unimodal. For `L <= 693`, `|a_d| <= sum_{k>K} P_d(k) <= 1` (each
`59^{K+1-k} <= 1` for `k >= K+1`) and
`1 <= 2 e^{-693/1000} <= 2 e^{-L/1000}` (exact:
`1631^693 <= 2^1000 600^693` with `e <= 1631/600`; audit R-AUD1),
covering all `d`; assume `L >= 694` below.

*Case `d <= L/50`.* For `k >= K+1`, the `Q` ratio is at most
`(L/19 + 59L/50)/(59(K+1)) <= 25/1121 + 1/2 < 1`, so `Q` decreases from
`K+1`; by Lemma 2.2, `|a_d| <= Q(K+1) = P_d(K+1)`. Moreover
`P_d(K+1) <= P_0(K+1)`: `Bin(d,59/60)` dominates `Bin(d,1/20)` in
likelihood-ratio order (pmf ratio `(1121/3)^j 57^{-d}`, increasing in
`j`), and `b(i) = Bin(L-d,1/20)(i)` is nondecreasing for
`i <= K+1` since `K+1 <= L/25+1 <= (L-d+1)/20` (as `d <= L/50` and
`L >= 106`, i.e. `d <= 0.02L <= 0.2L-19`; exact anchor
`950 <= 9*106`; audit R-AUD1), so with `h(j) = b(K+1-j)` decreasing,
`E_q[h] <= E_{q'}[h]` by the one-crossing identity. Hence
`P_d(K+1) <= P_0(K+1) <= e^{-L/1000}` by Lemma 2.3.
(Audit repair R-AUD1, 2026-12-16: the former justification via
stochastic dominance was false -- e.g. `P_1(3) > P_0(3)` at `L = 50`
-- and the unimodality/`|a_d| <= 1` justifications are corrected.)

*Case `d > L/50`.* Let `T0 = L/4000`. For `k >= K+1+T0` we have
`Q(k) <= 59^{-(k-K-1)} <= 59^{-T0} <= e^{-L/1000}` (as
`ln 59 >= 4`, exact: `1631^4 <= 59*600^4`). For `k <= K+1+T0`,
`Q(k) <= P_d(k) <=
Pr[S_d <= K+1+T0]`. Now `E S_d = L/20 + (14/15)d >= (103/1500) L`
for `d >= L/50`, and `K+1+T0 <= 0.0403 L + 1`. For `L >= 693` the
target is below the mean, and the Chernoff bound with the elementary
second-order bound `D(x||m) >= (m-x)^2/(2m)` (Taylor at `x <= m`) gives
`Pr[S_d <= xL] <= exp(-L (m-x)^2/(2m))` with `m = 103/1500`,
`x <= 403/10000 + 1/600`: `(m-x)^2/(2m) >= 1/250` (verifier block [D],
exact rationals; audit R-AUD1: the former `m = 687/10000` exceeded the
true mean floor `103/1500`). Hence `|a_d| <= 2 e^{-L/1000}` for
`L >= 693`. The `L <= 693` case is covered by the trivial paragraph
above. []

## 3. Far-average anti-concentration (Theorem M2)

**Lemma 3.1 (second moment dominates the first tail term; proved here).**
*For every `L, d`: `m_d >= P_d(K_L+1)`.*

*Proof.* `m_d = sum_{k>K} P_d(k) 59^{-2(k-K-1)}` and the `k = K+1` term is
`P_d(K+1)`. []

**Lemma 3.2 (exact lower bound for the first tail term; proved here).**
*For every `L >= 10000`: `P_0(K_L+1) >= e^{-L/550}`.*

*Proof.* The same 25-step ratio `R_L` of Lemma 2.3 is `>= 0.966` for every
`L >= 3000`: the verifier expands `A(M) - (966/1000) B(M)` in powers of
`t` at `M = 120+t` for all 25 residues and checks every coefficient is
`>= 0` (block [D]). Since `0.966 = 483/500 >= e^{-1/22}`
(exact: `(500/483)^{22} <= 65/24 <= e`, integers plus
`e >= 1+1+1/2+1/6+1/24`; audit R-AUD2) and
`e^{-25/550} = e^{-1/22}`, the ratio dominates the decay. The
base `P_0(K+1) >= e^{-L/550}` at `L = 10000..10024` is checked exactly in
the verifier (block [D]) via the exact 11th power at `L = 10000` against
`(24/65)^{200}` (11 is the denominator of `10000/550`) plus exact ratios
(`P_L^{11} >= (24/65)^{floor(L/50)} >= e^{-L/50}` since
`e >= 65/24`). Then
`P_L = R_L P_{L-25} >= 0.966 P_{L-25} >= e^{-L/550}` for every
`L >= 10000`. (Audit repair R-AUD2, 2026-12-16: the former conversion
via `600/1631` was invalid, since `e < 1631/600`.) []

**Theorem M2.** *For `L >= 10000`, `m_0 >= e^{-L/550}`. For `L >= 10^5`,
every candidate with `m' <= 2L+12` and every `w in supp(p_g)`:
`Var_g(F_w) >= (1/(16L)) e^{-L/550} eta_L^2`.*

*Proof.* `Var_g(F_w) = sum_v p_g(v) m_{d(v,w)} - phi_g(w)^2
>= p_g(w) m_0 - phi_g(w)^2` (the `v = w` term, `d = 0`, `p_g(w) >= 1/m'`)
`>= (1/(2L+12)) e^{-L/550} - 16 e^{-L/500}` by Theorem M1 and Lemma 3.2.
The verifier checks exactly (block [F]) that
`e^{L/5500} >= 86 L` at `L = 10^5` and that `86 L >=
128 L (2L+12)/(3(L-2))` there with `e^{1/5500} >= 1+1/L`, so
`e^{L/5500} >= 128L(2L+12)/(3(L-2))` for all `L >= 10^5`; this is exactly
the inequality
`(1/(2L+12) - 1/(16L)) e^{-L/550} >= 16 e^{-L/500}`, i.e.
`Var_g(F_w) >= (1/(16L)) e^{-L/550} eta_L^2`. []

*Remark.* Theorem M2 is the anti-concentration bound of chern Section 6
item 2 in variance form. Its exponent `1/550` is `1.61` times the limiting
exponent of `m_0` (`D(1/25||1/20) = 0.001126...`), so the bound is sharp in
order but weaker by a constant factor in the exponent; no constant is
claimed.

## 4. The exact-scale obstruction

**Theorem M3.** *For every `L >= 10^5`, every pair with `m' <= 2L+12` and
every tested `w`: `Delta(w)^2/Var_g(F_w) <= 256 L e^{-L/5500}`, and with
`n <= 5121 L^5` reads the single-coordinate SNR is `< 1` for
`L >= 600000`.*

*Proof.* By Theorem M1, `Delta(w)^2 <= 16 e^{-2L/1000} eta_L^2`; by
Theorem M2, `Var_g(F_w) >= (1/(16L)) e^{-L/550} eta_L^2`. The quotient is
`256 L e^{-L(2/1000-1/550)} = 256 L e^{-L/5500}`. Multiply by
`n <= 5121 L^5`: `5.24*10^6 L^6 e^{-L/5500} < 1` at `L = 600000` (verifier
block [F], exact integer/exponential certificate) and the left side is
decreasing for `L >= 33000`. []

*Interpretation.* The chern note compared `Delta` with the Bernstein
proxy `s_H ~ eta_L/sqrt(n)`. M3 compares it with the exact spread lower
bound `sqrt(Var_g/n) >= e^{-L/1100} eta_L/sqrt(Ln)`: the ratio is
`<= sqrt(256 L) e^{-L/11000}`, which still goes to `0`. Hence better
concentration alone cannot revive the single-coordinate mean-shift
route; the missing factor is not in the constants. Whether a threshold
test could exploit shape beyond the mean gap is the open `§6` question
(audit R-AUD3).

**Theorem M4 (conditional on (H-cov)).** *Assume the `eta_L^2`-normalised
per-read covariance satisfies `lambda_min(M_g/eta_L^2) >= 1/(24L)` (the
verifier's matrix). Then for every `c`,
`SNR_c^2 = n (c.Delta)^2/(c^T M_g c) <=
384 n K L e^{-L/500} <= 3.93*10^6 L^7 e^{-L/500} < 1` for `L >= 10^5`.*

*Proof (in `eta_L^2` units).* `(c.Delta)^2 <= ||c||^2 ||Delta||^2
<= ||c||^2 K * 16 e^{-2L/1000} eta_L^2` and
`c^T M_g c = eta_L^2 c^T (M_g/eta_L^2) c >= eta_L^2 ||c||^2/(24L)`. The
`eta_L^2` cancels; the quotient is `384 n K L e^{-L/500}`. With
`K <= L+2`, `n <= 5121L^5` (the `C0 = 1` slice): `<= 384*5121*2 L^7
e^{-L/500} = 3.93*10^6 L^7 e^{-L/500}`, which is `< 1` at `L = 10^5` and
decreasing for `L >= 3500` (verifier block [F]). [] (Audit R-AUD4.)

*Status of (H-cov).* **Verified finite** for `L = 4..10` (audited at
`L = 4..12`): the verifier computes the exact rational
`eta_L^2`-normalised covariance `M_g` and checks
`M_g/eta_L^2 - (1/(24L)) I` is positive semidefinite by an exact `LDL^T`
decomposition with nonnegative pivots (block [E]). It is **open** in
general. Even without it, the finite computations show no amplification
(Section 5), so (H-cov) is not contradicted but also not proved.
(Audit R-AUD4.)

## 5. Exact finite multi-coordinate computations

All entries are exact rationals in the verifier; decimals are for display.

**Two-run family, `L = 4..10`, `T = supp(p_{g_L})` (`K = L+2`).** The
tested windows are `A^L`, `CA^{L-2}C`, `CA^{L-1}`, `A^{L-1}C` and the
`L-2` middle words `A^a C A^{L-1-a}`. At `L = 10`:

| `w` | `Delta/eta` | `Var_g/eta^2` |
|---|---|---|
| `AAAAAAAAAA` | `+0.028586` | `0.253161` |
| `AAAAAAAAAC` | `-0.028586` | `0.212684` |
| `CAAAAAAAAA` | `-0.028586` | `0.212684` |
| `CAAAAAAAAC` | `+0.028586` | `0.055317` |
| each middle `A^a C A^{9-a}` | `-0.018693` | `0.207912` |

The four extreme windows carry the same margin in modulus; the middle
ones carry `0.654` of it. The oracle linear gain over the best single
window (M5 table) is `1.316` at `L = 10`, peaks at `1.353` at `L = 6`
and is nonincreasing from `L = 6` on (all `<= 1.36`); the uniform far
average is much worse because the margins have
mixed signs (`sum_w Delta(w)` is small). The growth of the oracle SNR with
the number `j` of windows, taking them in decreasing `|Delta|`, is
`0.003228, 0.004692, 0.004823, 0.017773, 0.018628, 0.018959, 0.019134,
0.019242, 0.019316, 0.019369, 0.019410, 0.019442` for `j = 1..12`: a jump
when the two `+-0.028586` single-`C` windows enter, then saturation. The
growth is not `sqrt(j)`; the exact covariance has a few dominant
directions. (Audit repair R-AUD5, 2026-12-16: corrected after the `1/30`
joint-law fix R-AUD6.)

**Blind prime-`h` family.** No exact small-`L` instance exists: Theorem
Blind of [lemmaw-select-506.md](lemmaw-select-506.md) (audited) is
nonconstructive (pigeonhole) and only for `L >= 32` with
`h = Theta(2^L)`. As an audited small-`L` in-class pair with equal order-2
profiles, the pair `AACACC`/`AACCAC` at `L = 4,5` is computed instead
(clearly not the Blind family): oracle gains `2.399`
and `4.981`, i.e. combining windows helps much more here than for the
two-run family, but these instances are far outside the Section 1.2
regime. (Audit repair R-AUD5.)

**Max statistic.** For a conjunction of intervals, the acceptance region
is a box; the max statistic is its one-sided version. The exact finite
covariances show that the `K` coordinates are strongly correlated: the
participation ratio `(tr M)^2/tr(M^2)` of the exact covariance is
`1.57--1.65` for `L = 4..10` (verified finite), i.e. the effective number
of independent windows is `O(1)`, which is why the oracle gain stays
below `1.36`. (Audit repair R-AUD5.)

## 6. What remains open (precise)

The bounds of this note control FIRST moments (M1) and SECOND moments
(M2). A general DF0 conjunction `A in box` can in principle separate two
truths through a difference of the joint laws that is invisible to both.
The precise remaining criterion is:

```
(6.1)  exists a box I = prod_w [p_g(w)-tau_w, p_g(w)+tau_w]  with
       Pr_g[A in I] >= 7/8   and   Pr_S[A in I] <= 1/8.
```

By Lemma 4.1 of (JC), completeness already forces `ell_w < phi_g(w)+s_H`
at every tested `w`; (6.1) is the exact positive statement that the
multi-coordinate route needs. Proving `(6.1)` impossible needs a joint-law
comparison: `TV(law_g(A), law_S(A)) <= 3/4` would suffice (since
`Pr_g[I] + Pr_S[I^c] <= 1 + TV`). The per-coordinate part of that
comparison is exactly the one-dimensional mean-shift problem for sums of
iid `F_w`; Theorems M1--M2 bound its mean shift and spread, but no upper
bound on the point masses of `A(w)` (a local limit theorem) is proved
here, so `TV` is not bounded in this packet. This is the same item as
chern Section 6 item 2, now reduced to a concrete two-sample problem.

Unchanged residues: read-dependent thresholds/subsets (outside DF0);
Blind pairs at own `B = h` (near-event, not far-average); cross-length
`lcm` residual; out-of-class candidates; `U < L` completeness.

No general lower bound is claimed. O7 stays **OPEN**.

## 7. Finite verifier

`python3 docs/research/verify_506_lemmaw_multi.py` (exact
integer/`Fraction` arithmetic; no randomness; no floating point in any
decision; prints `OK (1050 exact checks)`, about 19 s):

- [A] `a_d` by direct one-read enumeration at `L = 4,5,6`; the identity
  (ID) `sum_d (-1)^d C(L,d) Phi_d = (59/60)^L sum_{k>K} C(L,k)59^{-k}` and
  the `K_L = 0` closed forms, `L = 2..24`.
- [B] Two-run family `L = 4..10`: the four-word spectrum difference
  `+u_L, +u_L, -u_L, -u_L`; exact per-window variances nonnegative; the
  exact oracle SNR `Delta^T M^{-1} Delta` and the best diagonal SNR, with
  gain `<= 1.4` (peaking at `L = 6`, then nonincreasing); uniform
  far-average `<=` oracle; the prefix growth at `L = 10`.
  (Audit R-AUD6: the mixed-case joint weight is `1/30`, not `1/15`.)
- [C] Order-2 pair `AACACC`/`AACCAC`, `L = 4,5`: exact covariances, gain
  `<= 5` (values `2.399`, `4.981`; audit R-AUD5).
- [D] `25`-step ratio certificates: `R_L <= 0.975` for `L >= 50` and
  `R_L >= 0.966` for `L >= 3000` by polynomial coefficient certificates on
  all 25 residues; power certificates `0.975^240 <= (600/1631)^6` and
  `0.966 = 483/500 >= e^{-1/22}` via `(500/483)^{22} <= 65/24 <= e`;
  base `P_0(K+1) <= e^{-L/1000}` for `L = 2..74`;
  base `P_0(K+1) >= e^{-L/550}` at `L = 10000..10024` via `(24/65)`;
  the rational Chernoff inequality of Theorem M1 (audit R-AUD1/R-AUD2).
- [E] (H-cov) instances `L = 4..10`: exact rational `LDL^T` of the
  `eta_L^2`-normalised `M_g/eta_L^2 - (1/(24L)) I` has nonnegative pivots
  (audit R-AUD4).
- [F] `n_L <= 5121 L^5`; the obstruction thresholds `5.24*10^6 L^6
  e^{-L/5500} < 1` at `L = 600000` and `3.93*10^6 L^7 e^{-L/500} < 1` at
  `L = 10^5`; monotonicity steps; `e^{L/5500} >= 86L` at `L = 10^5`.

## 8. Ledger

**Question.** At exactly `epsilon = 1/20`, near `B ~ L`: since one
coordinate at a time is too weak (T2/T3 of the phi-margin note), can a test
that combines many windows separate the in-class pairs? Formulate the
statistics, compute exact means and variances at small `L`, and either
prove a far-average anti-concentration bound giving separation at the
sample size of the scope lock, or prove that combining cannot beat the
per-window margin bound.

**Result.** Multi-coordinate combining does **not** beat the exponential
margin decay at `B ~ L` for linear far-average statistics. Proved here:
a sharpened universal far-mean bound `|Delta| <= 4 eta_L e^{-L/1000}`
(M1, from an exact ratio induction on `P_0(floor(L/25)+1)`); a far-average
anti-concentration (second-moment) bound `Var_g(F_w) >=
(1/(16L))e^{-L/550} eta_L^2` for `L >= 10^5` (M2, the variance lower bound
requested by chern item 2); the exact-scale single-coordinate obstruction
`Delta^2/Var <= 256 L e^{-L/5500}` with `SNR^2 < 1` beyond `L = 600000`
(M3, the `C0 = 1` slice); and, under the explicit covariance hypothesis
`(H-cov)` `lambda_min(M_g/eta_L^2) >= 1/(24L)`, the multi-coordinate
linear obstruction `SNR^2 <= 3.93*10^6 L^7 e^{-L/500} < 1` for `L >= 10^5`
(M4). Neither M3 nor M4 disproves a threshold test exploiting shape
beyond means and variances (open `§6`). Verified
finite: exact covariances and oracle gains for the two-run family
`L = 4..10` (gain `<= 1.36`, peaking at `L = 6`; uniform average
`13.5x` worse at `L = 10`) and for the order-2 pair (gains `2.399`,
`4.981`); (H-cov) at `L = 4..10` (audited at `4..12`). The Blind prime-`h` family has no small-`L`
instance (nonconstructive, `L >= 32`), is inapplicable at `B ~ L`, and is
open at its own `B`. The nonlinear conjunction case is reduced to the
explicit criterion (6.1); no impossibility is claimed for it. O7 remains
**OPEN**; E27 keeps its label.

**Epistemic class.** Proved here modulo audited imports: Theorem A
(regrouping of audited Theorem 2.5), Lemmas 2.1--2.3, Theorems M1--M3,
Lemma 3.1--3.2, Theorem M2, and Theorem M4 conditional on (H-cov).
Verified finite: [B]--[F]. Imported audited: (JMU), (JC), (JNEAR).
Imported standard: the Chernoff bound and the second-order Taylor bound
`D(x||m) >= (m-x)^2/(2m)` for `x <= m`. Open: (H-cov) in general; the
joint-law comparison (6.1); Blind at own `B`. Not Lean. No general
word-RAM or benchmark lower bound is claimed.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon = 1/20`; DF0 as defined (read-independent thresholds,
candidate-only subsets, `u = 3`, `n = n_L` at `B_L = 2L+12`); the audited
imports at their scopes; (H-cov) explicitly where used.

**Evidence.** Sections 2--5 proofs; `verify_506_lemmaw_multi.py` blocks
[A]--[F] (1050 exact checks); `verify_506_lemmaw_multi_audit.py` blocks
[A]--[G] (5959 exact checks, no shared code), which additionally checks
the `§5` display decimals, the participation range, the `L = 10` prefix
growth values and the order-2 gain values (audit R-AUD7).

**Failed approaches.**
- *Naive `sqrt(K)` amplification.* The exact covariance kills it: the
  tested windows are functions of nearly the same mismatch count, the
  spectrum has a few dominant directions, and the oracle gain is at most
  `1.36` for the two-run family (and `4.981` for the order-2 pair at
  `L = 5` -- a bounded factor, not a growing one).
- *Bernstein-scale variance proxy `eta_L^2`.* Using `E F^2 <= eta_L^2`
  gives a noise floor far above the true one; the sharpened mean bound is
  exactly compensated by the true second moment, so the ratio is governed
  by `e^{-L/5500}`, not by `e^{-L/4000}`. Neither the proxy nor T2 alone
  decides the sign; the exact `m_0`-type bound of M2 does.
- *Anti-concentration as a positive route.* The variance lower bound M2
  does not give separation: it makes the necessary side of the chern
  criterion sharper but the mean margin decays at the same exponential
  rate (M3). Moreover a small standardised gap alone never rules out a
  threshold test (exact equal-mean/equal-variance 29/32-vs-0 example,
  audit R-AUD3); separation needs shape input.
- *The joint law.* The packet's mixed-case joint weights summed to
  `31/30`; the correct `(1,1)` weight is `1/30`. All joint-derived
  numbers were recomputed (audit R-AUD5/R-AUD6); the thesis is unchanged.
- *Blind pair at small `L`.* Not constructive: the audited existence is a
  pigeonhole at `L >= 32`; the order-2 pair is an audited small-`L`
  substitute, and it is outside the regime.
- *A general "no conjunction" theorem.* Not proved: it needs a joint-law
  comparison (6.1), i.e. a local limit theorem upper bound on the point
  masses of `A(w)` under both truths, which is not available here.

**Recommended next packet.** (i) Local limit theorem for `A(w)`: an upper
bound on `max_s Pr_x[A(w) = s]` of order `1/sqrt(n Var)` with exact
constants, which combined with M1--M2 would bound the per-coordinate TV
and settle (6.1) negatively. (ii) Prove or refute (H-cov) in general
(eigenvalue lower bounds for the exact geometric covariance). (iii) Blind
pairs at own `B = h`: the near-event regime, a separate criterion.
(iv) Cross-length `{lcm > Lambda}` residual and the out-of-class candidate
gate, unchanged.

**Branch and commit.** `research/506-s50-o7multi-20261216`, based on
`origin/research/506-s50-o7phi-20261216` with `origin/optimal-noisy`
merged in; this note, `verify_506_lemmaw_multi.py` and the O7 gap-map
entry are committed on it (signed; see branch history). Not merged into
`optimal-noisy` or `main` by this packet.

## 9. Audit repairs (2026-12-16)

Applied by the independent audit
[lemmaw-multi-506-review.md](lemmaw-multi-506-review.md)
(PASS with repairs R-AUD1--R-AUD7); the audit's independent verifier is
[`verify_506_lemmaw_multi_audit.py`](verify_506_lemmaw_multi_audit.py)
(no shared code with `verify_506_lemmaw_multi.py`).

- **R-AUD1 (§2, Theorem M1).** The `P_d(K+1) <= P_0(K+1)` sentence via
  stochastic dominance was false (exact counterexample `P_1(3) > P_0(3)`
  at `L = 50`); replaced by the likelihood-ratio-order argument for
  `L >= 106, d <= L/50`, with the `L <= 693` trivial paragraph moved
  first. Unimodality now via log-concavity of `P_d`. Mean constant
  `0.0687` corrected to `103/1500`. `|a_d| <= 1` now direct, not via
  Theorem MU.
- **R-AUD2 (§3, Lemma 3.2).** The lower-bound conversion via `600/1631`
  was invalid (`e < 1631/600`); replaced by the `e >= 65/24` chain with
  `(500/483)^{22} <= 65/24` and the `(24/65)` base.
- **R-AUD3 (§4, Theorem M3).** The `no test separates / exact optimal
  threshold` gloss narrowed to the SNR inequality (with the exact
  equal-mean/equal-variance separation counterexample); the `C0 = 1`
  slice labelled.
- **R-AUD4 (§4, Theorem M4).** (H-cov) normalised to `M_g/eta_L^2`;
  the separation gloss narrowed; the witness scope and `C0 = 1` slice
  labelled; the proof written in `eta_L^2` units.
- **R-AUD5 (§0, §5, §7, §8).** All joint-derived numbers recomputed
  with the corrected joint law: gains, peak at `L = 6`, participation
  `1.57--1.65`, `L = 10` oracle/average `0.019442`/`0.001436` (`13.5x`),
  prefix growth, order-2 gains `2.399`/`4.981`.
- **R-AUD6 (packet verifier).** `joint_second` mixed-case weight
  `1/15 -> 1/30` (the old weights summed to `31/30`); the `shown`
  table, the peak/monotone checks and the `14 -> 13` factor updated in
  place; check count unchanged at 1050.
- **R-AUD7 (status, §7, §9).** Status line points at the audit; `§7`
  points at the audit verifier for the display values; this log added.

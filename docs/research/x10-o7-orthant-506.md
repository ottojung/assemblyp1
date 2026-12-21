# X10 O7 orthant: multi-coordinate lower-orthant bounds at the two-run pair - the pointwise-domination, union-bound and second-moment routes are all obstructed at `L = 20000`

Status: **research note; unaudited.** Session 50, 2026-12-21, branch
`research/506-s50-o7orthant-20261221`, based on `origin/optimal-noisy`
(`394889fc`). Exactly `epsilon = 1/20`; no Lean. It attacks O7 (the shared
`(P-sound)` certificate self-check, E27) at the two-run pair and `L = 20000`,
where the single-coordinate certificate is obstructed
([x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) Theorem D, repairs
R-O7MP-1--R-O7MP-7 in force). It proves the exact pointwise-domination
reduction for multi-coordinate bounds, and shows with exact constants that
the three natural multi-coordinate routes (a dominating per-read statistic,
the union bound over the coordinate family, and the second-moment
`(H-cov)` route) all fail at `L = 20000`. It does **not** decide `(M0)` or
`(6.1)` at `L = 20000`, does not prove Lemma W in general and does not close
O7 (O7 stays **OPEN**, E27 keeps its label); milestone 2 is not claimed.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Read first on `origin/optimal-noisy`, only in repaired form: the scope lock;
the O7 and E27 entries of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) with
[x10-o7-m0pair-506-review.md](x10-o7-m0pair-506-review.md) (R-O7MP-1--7);
[x10-o7-agg2-506.md](x10-o7-agg2-506.md) with its review (R-O7AG-1--4);
[x10-o7-qpair-506.md](x10-o7-qpair-506.md) with its review (R-O7PQ-1--5);
[x10-o7-quant-506.md](x10-o7-quant-506.md) with its review (R-O7Q-1--7);
[x10-o7-m0-506.md](x10-o7-m0-506.md) with its review (R-O7M0-1--8; Corollary
M0-7 withdrawn); [x10-o7-mw-506.md](x10-o7-mw-506.md) with its review
(R-O7MW-1--6); [x10-o7-be-506.md](x10-o7-be-506.md) with its review
(R-O7BE-1--4); and the earlier O7 notes with their reviews.

Companion finite verifier:
[`verify_506_x10_o7_orthant.py`](verify_506_x10_o7_orthant.py) (standard
library only; integers and `Fraction`s only; no randomness; no floating
point in any decision; own code, no code shared with any other 506
verifier; `OK (4420 exact checks)` in about 2.3 minutes; blocks [A]--[I],
the helper checks in the unnamed bucket `?`).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **imported standard** (textbook inequality in
explicit form), **verified finite** (exact bounded computation; listed
instances only), **computed exact**, **computed float (evidence only)**,
**conjectured**, **open**, **refuted**.

## 0. Result

Setting as in [x10-o7-qpair-506.md](x10-o7-qpair-506.md) §1 and
[x10-o7-mw-506.md](x10-o7-mw-506.md) §1 (imported audited): the two-run pair
`S_L = A^{L+5}C` (length `h = L+6`) and `g_L = A^{L+12} C A^{L-2} C` (length
`m = 2L+12 = 2h`), the channel `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`K_L = floor(L/25)`, `eta_L = (59/56)^L 59^{-(K_L+1)}`, `B_L = 2L+12`,
`n_L = ceil(4 B_L^4 (B_L+3))`,
`P_d(k) = [z^k] (19+z)^{L-d}(1+59z)^d/(20^{L-d}60^d)`,
`k(Y,w) = #{i : Y_i != w_i}`,
`f(k) = (59/56)^L (-1/59)^k 1[k > K_L]`, `F_w(Y) = f(k(Y,w))`,
`A(w) = (1/n) sum_i F_w(Y_i)`, `phi_x(w) = E_x[F_w]`,
`p_x(w) = D_w(x)/|x|`, `T(g) = supp(p_g)`, and

```
(6.1)  exists a box I = prod_w [p_g(w)-tau_w, p_g(w)+tau_w]  with
       Pr_g[A in I] >= 7/8   and   Pr_S[A in I] <= 1/8 ;
ell*_w = u_g(w,7/8) = max{ell : Pr_g[A(w) >= ell] >= 7/8} .
```

`(M0)` is the quantile statement `u_g(7/8) < v_S(1/8)` of
[x10-o7-quant-506.md](x10-o7-quant-506.md) §3.3; at a pair with inert upper
box side `(6.1)` holds iff `u_g(7/8) >= v_S(1/8)` (Lemma 3 of
[x10-o7-sparse-506.md](x10-o7-sparse-506.md), imported audited with
R-O7SP-9/R-O7SP-10), so the convention-free statement proved below is the
box statement: **no box exists**. The recorded state is `(6.1)` proved on
`[4,464] u [466,600]`, refuted at `L = 465`, `(M0)` false on `[25,2000] \
{465}` and at `5000, 10000, 15000`, and `(M0)` open for `L >= 2001` outside
the pins (R-O7MP-1).

**Theorem 1 (pointwise domination; proved here).** *Fix `L >= 2`, `n >= 1`.
For every read `Y` and every window `w in T(g)`,
`k(Y,w) = k(Y,A^L) + delta_w(Y)` with `delta_w(Y)` in `{-2,...,2}`. Hence for
every function `psi` of one read with `psi(Y) <= min_{w in T(g)} F_w(Y)` and
every threshold vector `ell`,*

```
{ (1/n) sum_i psi(Y_i) >= max_w ell_w }  subset of  { A >= ell } .
```

*In particular, with `phi(k) = min_{|d| <= 2} f(k+d)`,*

```
Pr_S[ A >= ell ]  >=  Pr_S[ A_phi >= max_w ell_w ] ,   A_phi = (1/n) sum_i phi(k(Y_i,A^L)) .
```

*If moreover `c >= ell*_w` for every `w` (certified upper quantile bounds)
and `Pr_S[A_phi >= c] > 1/8`, then no box exists, i.e. `(6.1)` is false.*

*Proof.* The shift identities are [x10-o7-mw-506.md](x10-o7-mw-506.md)
Lemma 2.1 and Corollary 2.2 (imported audited): `delta = 0` at `A^L`,
`delta_j = 1[Y_j=A] - 1[Y_j=C]` in `{-1,0,1}` at `w_j`, and
`delta_0 + delta_{L-1}` in `{-2,...,2}` at `B`. Since `|d| <= 2` covers all of
them, `F_w(Y) = f(k+delta_w) >= min_{|d|<=2} f(k+d) = phi(k)`, so
`A(w) >= A_phi` for every `w`, and the containment follows. For the last
sentence: a box with `Pr_g[I] >= 7/8` and the inert upper side has
`I cap supp = {A >= ell}` with `ell_w = p_g(w) - tau_w`, and
`Pr_g[A(w) >= ell_w] >= Pr_g[I] >= 7/8` gives `ell_w <= ell*_w` (Lemma 3.1 of
[x10-o7-qpair-506.md](x10-o7-qpair-506.md), narrowed R-O7PQ-1). Hence
`Pr_S[I] <= Pr_S[A >= ell]` and `Pr_S[A >= ell] >= Pr_S[A >= ell*] >=
Pr_S[A_phi >= c] > 1/8`, contradicting `Pr_S[I] <= 1/8`. []

**Theorem 2 (every pointwise statistic is obstructed at `L = 20000`; proved
here, exact constants checked by the verifier).** *At the pair, `L = 20000`,
`n = n_L`, let `psi` be any function of one read with
`|psi| <= eta_L` and `psi <= min_{w in T(g)} F_w`, and let `c` be any certified upper bound
`c >= max_w ell*_w` (the verifier's `c` satisfies `c >= u_g(w,7/8)` for every
`w` by a one-dimensional Berry-Esseen upper tail bound). Put
`z = sqrt(n) (c - E_S[psi]) / sqrt(Var_S[psi])`. Then `z > 10^4`.*

*Proof.* Write `psi = F_{A^L} - xi`, so `xi >= 0` and `xi <= 2 eta_L`
(`-eta_L <= psi` and `F_{A^L} <= eta_L`). Let `a = c - E_S[F_{A^L}]`,
`b = sd_S(F_{A^L})`, `x = E_S[xi]`, `s^2 = 2 eta_L`. From `Var[xi] <= E[xi^2] <=
2 eta_L E[xi] = s^2 x` and the triangle inequality,
`sqrt(Var[psi]) <= b + s sqrt(x)`, while `c - E[psi] = a + x`. Hence

```
z >= sqrt(n) h(x),   h(x) = (a + x) / (b + s sqrt(x)) ,  x >= 0 ,
min_{x >= 0} h = [a s^2 + (w - b)^2] / (s^2 w) ,   w = sqrt(b^2 + s^2 a) .
```

*The verifier checks `a_lo s^2 + (w_lo - b_hi)^2 > 10^4/isqrt(n) * s^2 *
w_hi` for `a_lo <= a`, `b_hi >= b`, `w_lo <= w <= w_hi`, so
`h_min > 10^4/sqrt(n)` and `z > 10^4`.* *If `Var_S[psi] = 0` the statistic is
constant, `E_S[psi] <= mu_S(A^L) < c`, so `Pr_S[A_psi >= c] = 0` and the route
fails as well.* []

The exact values are in §3. For every pointwise statistic the domination
costs at least `a_lo = c - mu_S(A^L) > 5.57e-978` in the mean, and the
canonical `phi` loses a further `mu_S(A^L) - E[phi] ~ 6.9e-977` (`E[phi]` is
far below even `mu_S(A^L)`), so `z ~ 2.0005e6` for it, while the Berry-Esseen
lower bound for `Pr[A >= c]` is only useful for `z <= 1.1`. Hence **no**
pointwise-domination statistic can certify the orthant at `L = 20000`.

**Theorem 3 (the union bound is obstructed; proved here, exact constants).**
*At `L = 20000`, `n = n_L`, for the middle window `w_1` (and `w_1` alone,
without any joint input),*

```
Pr_S[ A(w_1) < U_{w_1} ]  >=  Phi(z_S) - eps_S  >  148/10000 ,
z_S = sqrt(n)(U_{w_1} - phi_S(w_1)) / sd_S(F_{w_1})  in  [-2173/1000, -2172/1000] ,
```

*so the union bound `Pr_S[A >= ell*] >= 1 - sum_w Pr_S[A(w) < ell*_w]` is at
most `1 - (L-2)(148/10000) < 0 < 1/8`.*

*Proof.* `U_w = phi_g(w) - (23/20) sd_g(w)/sqrt(n)` is an upper bound of
`ell*_w` (Berry-Esseen upper tail, Theorem QT of
[x10-o7-be-506.md](x10-o7-be-506.md) imported audited at R-O7BE-1--4, with
`Phi_hi(23/20) + eps < 7/8` checked exactly). Berry-Esseen from below for the
`S`-law gives `Pr_S[A(w_1) < U] >= Phi(z_S) - eps_S`, `eps_S` the exact
error bound; `Phi(z_S) >= 148/10000` by the rational erf bounds. The `L-2`
middle windows are exchangeable with `w_1`, so their failure masses add. []

**Theorem 4 (the second-moment route is closed; imported audited).** `(H-cov)`
fails for every `L >= 20000` (Theorem HC of
[x10-o7-quant-506.md](x10-o7-quant-506.md) §2, audited R-O7Q-1--R-O7Q-7).

**What remains open, exactly.** At `L = 20000`, `n = n_L`, whether
`Pr_S[A >= ell*] >= 1/8`. It is a joint lower-orthant bound over the
`L+2 = 20002` coordinates, no route above reaches it, and the exact value is
not computable at `n_L`. `(M0)` and `(6.1)` at `L = 20000` stay **OPEN**.

## 1. Setting and imports

The pair, the read law `q_x = (1/|x|) sum_r K^{tensor L}(.|w^r(x))`, the
window family `T(g) = {A^L} u {w_j : 0 <= j <= L-1} u {B}` with
`w_j = A^j C A^{L-1-j}`, `B = C A^{L-2} C` and the multiplicities
`13, 2, ..., 2, 1, 1, 1` are as in [x10-o7-qpair-506.md](x10-o7-qpair-506.md)
§1--§2, in repaired form (R-O7PQ-1--5, R-O7MW-1--6). Imported audited
inputs, at their stated scopes:

- the shift identities and the exact three-value mean structure
  (`Delta(A^L) = Delta(B) = D_A = (G_0-2G_1+G_2)/m`,
  `Delta(w_0) = -D_A`, `Delta(w_j) = D_M`) of
  [x10-o7-mw-506.md](x10-o7-mw-506.md) Lemmas 2.1, 3.3;
- the closed-form per-read moments `G_d`, `G2_d` of the same note, Lemmas
  4.1--4.3, repaired R-O7MW-4;
- the profile table (clean-window counts at each Hamming distance) of the
  same note, Lemma 3.3;
- the box normal form and the inert-upper-side criterion
  ([x10-o7-sparse-506.md](x10-o7-sparse-506.md) Lemma 3, R-O7SP-9/10), and
  `eta_L < min_w p_g(w)` for `L >= 25`
  ([x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) Lemma 1, repaired R-O7MP-7);
- the single-coordinate obstruction at `L = 20000`
  ([x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) Theorem D);
- the `(6.1)`-positive range and the failure at `465`
  ([x10-o7-anti2-506.md](x10-o7-anti2-506.md),
  [x10-o7-anti3-506.md](x10-o7-anti3-506.md),
  [x10-o7-anti6-506.md](x10-o7-anti6-506.md), audited).

Imported standard: Berry-Esseen with constant `1` (as stated in
[x10-o7-be-506.md](x10-o7-be-506.md), audited R-O7BE-1), Chebyshev/Cantelli,
and the rational erf bounds of §4 (re-derived here, not imported).

## 2. The pointwise domination

The proof of Theorem 1 is in §0. Two details.

- The statistic `phi` is the exact minimum over the five shifts
  `{-2,...,2}` of `f`, compared by value: a negative term beats a positive
  one, the smallest odd exponent is the most negative and the largest even
  exponent the smallest positive. The verifier checks the comparison
  against a full read enumeration at `L = 3, 4` (block [G]); an earlier
  version of this packet compared only exponents and was caught exactly by
  that check, which is why the enumeration check is in the verifier.
- The containment is per read and per window, so it needs no independence
  and no moment hypothesis. It is the strongest statement of its form: any
  `psi <= min_w F_w` gives the same containment.

## 3. The exact values at `L = 20000`

All brackets are exact rational comparisons in the verifier
(`L = 20000`, `K_L = 800`, `h = 20006`, `m = 40012`,
`n_L = 410245525631200707804160`), with `eta_L` the reference scale:

```
eta_L                in [6.71786e-966, 6.71787e-966]
mu_x(w)/eta_L        (x = S)                       (x = g)
  A^L                [-2.338960e-12, -2.338950e-12]   [-2.338960e-12, -2.338950e-12]
  middle w_j         [-1.879520e-12, -1.879510e-12]   [-1.879520e-12, -1.879510e-12]
  end w_0, w_{L-1}   [-1.879520e-12, -1.879510e-12]   [-1.879520e-12, -1.879510e-12]
  B                  [-1.508590e-12, -1.508580e-12]   [-1.508600e-12, -1.508590e-12]
sd_x(F_w)/eta_L
  A^L                [1.545907e-6, 1.545908e-6]       [1.545908e-6, 1.545909e-6]
  middle w_j         [1.385802e-6, 1.385803e-6]       [1.385802e-6, 1.385803e-6]
  end w_0, w_{L-1}   [1.385802e-6, 1.385803e-6]       [1.385801e-6, 1.385802e-6]
  B                  [1.241564e-6, 1.241565e-6]       [1.241566e-6, 1.241567e-6]
E_S[phi]/eta_L       [-1.258910e-11, -1.258900e-11]
sd_S(phi)/eta_L      [3.547670e-6, 3.547680e-6]
c/eta_L              [-1.508600e-12, -1.508590e-12]   (c = U_B, the largest)
z^2 = n(c-E[phi])^2/Var[phi]  in [4.00198e12, 4.00199e12],  z ~ 2.0005e6
```

**Computed exact (verified finite):** every line of the table, by blocks
[C], [D] and [I] of the verifier.

**Consequences (proved here).**

- `D_A = Delta(A^L) < 0` (`D_A/eta_L in [-2.723960e-18, -2.723950e-18]`)
  and `D_M < 0` (`D_M/eta_L in [-2.212530e-18, -2.212520e-18]`) at
  `L = 20000` (the means), so the sign pattern is
  `Delta(B) = Delta(A^L) < 0`, `Delta(w_0) > 0`, `Delta(w_j) < 0`; the exact
  sign of `D_A` is not decided in general
  (R-O7MW-1 records that it flips with `L`).
- Theorem 2: `a = c - mu_S(A^L) >= 5.57e-978`, so for every pointwise `psi`,
  `z > 10^4` (the verifier's exact check `a_lo s^2 + (w_lo-b_hi)^2 >
  10^4/isqrt(n) * s^2 w_hi` holds with a factor of about 30).
- Theorem 3: `z_S(w_1) in [-2173/1000, -2172/1000]`, so
  `Phi(z_S) >= 148/10000` and the union bound is negative.

## 4. The union bound

The verifier computes `U_{w_1}` exactly from the moment brackets, brackets
`z_true = sqrt(n)(U - phi_S(w_1))/sd_S(F_{w_1})` from below by
`(isqrt(n)+1)(U - muS)/sd_S_lo` (valid because `U - muS < 0`), and bounds
`D(a) = integral_0^a e^{-t^2/2} dt` from above by the alternating erf series
at the short upper rational `a_hi = 2173/1000` (the terms decrease since
`a^2/6 <= (12/5)^2/6 < 1`). With `1/sqrt(2 pi) <= 2/5` (from `pi > 25/8`),
`Phi(-a) >= 1/2 - (2/5) D(a)`, so `Pr_S[A(w_1) < U] >= 1/2 - (2/5) D_hi -
eps_S`, and `19998` times that exceeds `7/8` by a factor of about `300`.

## 5. The second-moment route

`(H-cov)` is `lambda_min(M_g/eta_L^2) >= 1/(24L)` for the per-read
covariance `M_g` of the window family. Theorem HC (imported audited) gives
`lambda_min <= (103/100) T_L <= (103/100) exp(-L/1000) < 1/(24L)` for every
`L >= 20000`, so the route through the minimum eigenvalue is closed at
`L = 20000`. It remains verified finite at `L = 4..10` and undecided on
`11..19999`.

## 6. What this implies for O7 and E27

O7 is the shared `(P-sound)` certificate self-check. The pair at
`B_L = 2L+12` is one instance of the box criterion on which the shared check
depends. This packet adds no decided `L`: it proves the exact reduction for
pointwise multi-coordinate bounds and shows that the three natural
multi-coordinate routes cannot decide `L = 20000`. The exact remaining
statement is `Pr_S[A >= ell*] >= 1/8` (a joint orthant lower bound over the
`20002` coordinates), or an explicit box for the other direction. This is
not a proof of O7: O7 asks for a uniform-in-`B` `(P-sound)` certificate.
**O7 stays OPEN; E27 keeps its label.** The pair window stays
`L >= 2001` outside the pins (R-O7MP-1).

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o7_orthant.py` prints
`OK (4420 exact checks)` in about 2.3 minutes (blocks [A]--[I] plus the
helper checks in `?`, every block count asserted; every block failure is
fatal; exact integers and `Fraction`s only, 40-digit
`isqrt` brackets for every square root, rational erf bounds for every
normal probability). Blocks:

- [A] the setting pins (lengths, `n_L`, the `eta_L` bracket, the inert upper
  side, the profile sums);
- [B] the closed forms of `G_d`, `G2_d` against the direct binomial
  convolution at `L = 2..12`, `d <= 3`, and `P_d` normalisation;
- [C] the exact window moments at `L = 20000`, pinned by rational brackets;
- [D] the `phi` moments, the certified `c`, and the exact obstruction
  `z^2 in [4.00198e12, 4.00199e12]`;
- [E] the union-bound obstruction (`z_S` bracket, `Phi` lower bound,
  `(L-2)(Phi - eps) > 7/8`);
- [F] cross-checks against audited mw values (Table 1 `D_A` signs, R-O7MW-1
  shift signs and `|shift| >= 60` at the fourteen exceptions, the best
  positive shift `1.284...` at `L = 465`), and the failure of the `phi`
  route at `L = 464, 465, 466, 600, 601` (as it must be: `(6.1)` holds at all
  except `465`, and the route is only sufficient);
- [G] full read enumeration at `L = 3, 4`: the pointwise domination, the
  shift range, the exact mixture moments against the closed form, and the
  orthant containment at `n = 1` with the exact atom quantiles;
- [H] semantic mutations, each detected by the corresponding check
  (the `|d| <= 1` truncation of `phi`, a sign flip in `f`, dropping
  `sqrt(n)`, using `alpha` for `eta` in `eps`, a wrong middle `S`-profile,
  a one-window union bound, a reversed bracket direction);
- [I] the general pointwise obstruction of Theorem 2 (exact inequality with
  a factor-10 margin).

## 8. Recorded failed approaches (not retried as stated)

- *A pointwise statistic dominating every window coordinate* (Theorem 1's
  route). Obstructed at `L = 20000` by Theorem 2: the domination forces
  `E[psi] <= mu_S(A^L)`, which is `5.57e-978` below the certified `c`; at
  `n_L` that is more than `10^4` average standard deviations.
- *The union bound over the coordinate family.* Obstructed by Theorem 3:
  the `L-2` exchangeable middle windows each carry certified `S`-failure
  mass `>= 148/10000`.
- *The second-moment multi-coordinate route via `(H-cov)`.* Refuted for
  `L >= 20000` ([x10-o7-quant-506.md](x10-o7-quant-506.md) Theorem HC).
- *The single-coordinate witness route.* Obstructed at `L = 20000`
  ([x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) Theorem D).
- *The marginal lower bound at `u_g(w,7/8)`, the Hellinger/TV route and the
  product-of-marginals comparison.* Recorded as invalid or closed at their
  scopes in the earlier packets (m0pair §8, R-O7MP-2/R-O7MP-3) and not
  retried.

## Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock, can a
multi-coordinate lower-orthant bound at the two-run pair decide `(M0)` at
`L = 20000`, where the single-coordinate certificate is obstructed
([x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) Theorem D)? If not, give the
exact obstruction with exact values at the tightest instance.

**Result.** No decision. Proved here: the exact pointwise-domination
reduction (Theorem 1), and the obstruction of every pointwise-domination
statistic at `L = 20000` with exact constants (Theorem 2: `z > 10^4` for
every `psi <= min_w F_w`), of the union bound (Theorem 3:
`(L-2)(Phi(z_S) - eps) > 7/8` with `z_S in [-2173/1000, -2172/1000]`), and of
the second-moment route (Theorem 4, imported audited). Computed exact at
`L = 20000`: the window moments, `E[phi]`, `Var[phi]`, `c`, and
`z ~ 2.0005e6` for the canonical `phi`. The exact remaining statement is
`Pr_S[A >= ell*] >= 1/8` (a joint orthant lower bound over `20002`
coordinates), or an explicit box for the other direction; `(M0)` and
`(6.1)` at `L = 20000` stay **OPEN**.

**Epistemic class.** Proved here: Theorem 1, Theorem 2 (with the exact
inequality checked by the verifier), Theorem 3 (from the audited Berry-Esseen
statement and the exact moments), the rational `Phi` bounds. Imported
audited: the shift identities and mean structure, the closed-form moments,
the profile table, the box normal form, the inert upper side, the
single-coordinate obstruction, the `(6.1)` range, Theorem HC. Verified
finite (exact): every bracketed value of §3, the mw cross-checks, the `L = 3,
4` enumeration. Open: `Pr_S[A >= ell*] >= 1/8` at `L = 20000`, `(M0)` and
`(6.1)` there, `(MW)`, the pair form of Theorem Q, Lemma W in general, O7 in
general.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; the two-run pair at `B = B_L`; `n = n_L` for every finite
computation; the audited imports at their scopes.

**Evidence.** Sections 2--5; [verify_506_x10_o7_orthant.py](verify_506_x10_o7_orthant.py),
`OK (4420 exact checks)` in about 2.3 minutes under a 1.5 GB virtual-memory
limit, own code, no shared code, exact integers and fractions only.

**Failed approaches.** Section 8.

**Recommended next packet.** The exact remaining object is the joint law of
`(A(w))_w` under both truths at `n_L`. Two concrete continuations: (a) an
exact two-coordinate Berry-Esseen bound (anti5 Theorem 1, repaired constants)
for the binding pair `(B, A^L)` with the exact 2-D moments, to bracket
`Pr_S[A(B) >= ell*_B, A(A^L) >= ell*_{A^L}]` and decide whether the joint
drops below `1/8`; or (b) a min-over-`L` comparison for the `L-2`
exchangeable middle windows, which is the term that makes the union bound
fail. A uniform-in-`L` proof of either is what O7 actually needs.

**Branch and commit.** `research/506-s50-o7orthant-20261221`, based on
`origin/optimal-noisy` (`394889fc`); commit recorded in the final packet
ledger.

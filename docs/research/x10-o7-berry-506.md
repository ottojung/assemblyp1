# X10 O7 berry: exact two-coordinate Berry-Esseen bound at the binding pair `(B, A^L)` — the joint orthant mass does not drop below `1/8`

Status: **research note; independently audited with repairs
(R-O7BE2-1--R-O7BE2-4), see
[x10-o7-berry-506-review.md](x10-o7-berry-506-review.md).** Session 50,
2026-12-22, branch
`research/506-s50-o7berry-20261221`, based on `origin/optimal-noisy`
(`0db5c984`). Exactly `epsilon = 1/20`; no Lean. It answers question 1 of the
recommended next packet of
[x10-o7-orthant-506.md](x10-o7-orthant-506.md) §Ledger / its audit §6: an
exact two-coordinate Berry-Esseen bound (anti5 Theorem 1, repaired constants)
for the binding pair `(B, A^L)` with exact 2-D moments, bracketing the joint
orthant mass and deciding whether it drops below `1/8`.

It proves the two-coordinate exclusion at both `L = 465` and `L = 20000` (every
pair threshold with `Pr_g >= 7/8` has `Pr_S >= 0.270` respectively `0.977`),
brackets the joint orthant mass at the `ell*` of the orthant route
(`[0.230, 0.275]` at `465`, `[0.971, 0.994]` at `20000`) and thereby shows
that **the specific `ell*` tested by the orthant route does not drop below
`1/8`**. It does **not** decide `(M0)` or `(6.1)` at `L = 20000`, does not
prove a uniform-in-`L` comparison, does not prove Lemma W and does not close
O7 (O7 stays **OPEN**, E27 keeps its label); milestone 2 is not claimed.
Question 2 of the recommendation (the min-over-`L` comparison for the `L-2`
exchangeable middle windows) is recorded as the still-open direction.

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
[x10-o7-orthant-506.md](x10-o7-orthant-506.md) with
[x10-o7-orthant-506-review.md](x10-o7-orthant-506-review.md) (R-O7OR-1--6);
[x10-o7-anti5-506.md](x10-o7-anti5-506.md) with its review
(R-O7A5-1--6, anti5 Theorem 1 with the repaired constants of §§3/4/8);
[x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) with its review (R-O7MP-1--7);
[x10-o7-agg2-506.md](x10-o7-agg2-506.md) with its review (R-O7AG-1--4);
[x10-o7-quant-506.md](x10-o7-quant-506.md) with its review (R-O7Q-1--7);
[x10-o7-m0-506.md](x10-o7-m0-506.md) with its review (R-O7M0-1--7,
Corollary M0-7 withdrawn); [x10-o7-mw-506.md](x10-o7-mw-506.md) with its
review (R-O7MW-1--6); and the earlier O7 notes with their reviews.

Companion finite verifier:
[`verify_506_x10_o7_berry.py`](verify_506_x10_o7_berry.py) (standard library
only; integers and `Fraction`s only; no randomness; no floating point in any
decision; own code, no code shared with any other 506 verifier; default
`OK (233 exact checks)`, block counts `A=27 B=36 C=90 D=18 E=20 F=32 G=10`,
peak RSS under 43 MB; `--quick` for development).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **imported standard** (textbook inequality in
explicit form), **verified finite** (exact bounded computation; listed
instances only), **computed exact** / **computed certified interval**,
**computed float (evidence only)**, **conjectured**, **open**, **refuted**.

## 0. Result

Setting as in [x10-o7-orthant-506.md](x10-o7-orthant-506.md) §0 (imported
audited): the two-run pair `S_L = A^{L+5}C` (`h = L+6`) and
`g_L = A^{L+12} C A^{L-2} C` (`m = 2L+12 = 2h`), the channel
`K(a,a) = 19/20`, `K(a,b) = 1/60`, `K_L = floor(L/25)`,
`eta_L = (59/56)^L 59^{-(K_L+1)}`, `B_L = 2L+12`,
`n_L = ceil(4 B_L^4 (B_L+3))`, `P_d(k) = [z^k] (19+z)^{L-d}(1+59z)^d /
(20^{L-d} 60^d)`, `k(Y,w) = #{i : Y_i != w_i}`,
`F_w(Y) = (59/56)^L (-1/59)^{k(Y,w)} 1[k(Y,w) > K_L]`,
`A(w) = (1/n) sum_i F_w(Y_i)`, `phi_x(w) = E_x[F_w]`, and

```
(6.1)  exists a box I with Pr_g[A in I] >= 7/8 and Pr_S[A in I] <= 1/8 ;
(M0)   no such box (at an inert upper side) ;
ell*_w = u_g(w,7/8) = max{ell : Pr_g[A(w) >= ell] >= 7/8} .
```

The binding pair is `(w_1, w_2) = (B, A^L)` with `B = C A^{L-2} C`: these
are the two windows whose mean gap is `D_A = (G_0 - 2G_1 + G_2)/m`
(imported audited, mw Lemma 3.3), and the orthant note's Theorem 1 reduces
every joint lower-orthant bound to a statistic dominated by them.

**Theorem 1 (exact 2-D moments at the binding pair; proved here).** *For each
truth `x in {S,g}` and each `a,b >= 0` with `a+b <= 4`,
`M_x(a,b) = E_x[F_B^a F_{A^L}^b]` is computed exactly as follows. Group the
starts by `(letter at position 0, letter at position L-1, #C in the middle)`;
at each group, sum the two endpoint letters (16 product-channel outcomes,
grouped by `e_1` and `e_2`), and for the `L-2` middle positions use the
truncated binomial tail

```
E[ S^{t} 1[t > J] ] = (19/20 + S/20)^{n_A} (1/60 + 59 S/60)^{c}
                      - (19/20)^{n_A} sum_{i <= min(c,J)} binom(c,i) (1/60)^{c-i}
                        (59/60)^i S^i sum_{t <= J-i} binom(n_A,t) (1/19)^t S^t ,
```

with `S = (-1/59)^{a+b}` and
`J = max(K_L - e_1 if b > 0, K_L - e_2 if a > 0)` (the `A^L` indicator uses
`e_1`, the `B` indicator uses `e_2`; `K_L - min(e_1, e_2)` when both are
active). The inner sum costs `O(K_L)` terms, so each length costs
`O(K_L)` big-integer work rather than `O(L)` coefficient storage.* The four
window profiles of the mw note (imported audited) recover `M_x(0,1)` and
`M_x(1,0)` as consistency checks; full read enumeration at `L = 2,3,4`
recovers all 14 monomials `a+b <= 4` for both truths (verifier block [C]).

Computed exact (verifier block [D]; all values divided by `eta_L^k`):

| quantity | `S`, `L = 465` | `g`, `L = 465` | `S`, `L = 20000` | `g`, `L = 20000` |
|---|---|---|---|---|
| `mu_B/eta` | `-0.028137166419` | `-0.028137162479` | `-1.508589e-12` | `-1.508591e-12` |
| `mu_A/eta` | `-0.048534174682` | `-0.048534170743` | `-2.338954e-12` | `-2.338957e-12` |
| `Var_B/eta^2` | `0.028012500704` | `0.028012477712` | `1.541484e-12` | `1.541486e-12` |
| `Var_A/eta^2` | `0.047211698409` | `0.047211675577` | `2.389831e-12` | `2.389834e-12` |
| `Cov/eta^2` | `5.92269e-5` | `-3.28764e-5` | `6.161809e-14` | `6.151343e-14` |
| `rho` | `0.0016286` | `-0.000904` | `0.032104` | `0.032049` |

The `L = 465` row reproduces the anti4/anti5 audited table; the `L = 20000`
row reproduces the orthant note's `mu`, `sd` and `D_A` pins and supplies the
covariance and fourth moments that were not needed there.

**Theorem 2 (the repaired 2-D Berry-Esseen error at the binding pair;
proved here from anti5 Theorem 1, imported audited at R-O7A5-1--6).** *With
`Sigma` the exact `2 x 2` covariance, `rho_3 = E|X|^3`, `rho_4 = E|X|^4`
(Euclidean), `sigma_1^2 = Sigma_11`, `rho_1 = E|X_1|^3/sigma_1^3`, `C_1 =
0.4748`, at `eps = 10^{-30}` the bound of anti5 Theorem 1 in its proved form
(Sections 3/4/8; R-O7A5-2/R-O7A5-3: `(5/12) tr(Sigma) rho^{1/3}/sqrt(n)` and
`(13/75) E|X|^4/n`) evaluates with the exact moments to*

```
E_2D(S) <= 2.08e-7 ,   E_2D(g) <= 2.08e-7     at L = 465 ;
E_2D(S) <= 2.39e-6 ,   E_2D(g) <= 2.39e-6     at L = 20000 .
```

*The `rho_4` term uses `E|X|^4 = E[X_B^4] + 2 E[X_B^2 X_A^2] + E[X_A^4]`
with exact centred moments; `rho_3 <= 8 eta (Var_B + Var_A)` and
`rho_1 <= 2 eta/sigma_1` use the audited pointwise bound `|F_w| <= eta_L`
(be §2). `det Sigma > 0` is checked exactly at both lengths.* Thus the
Gaussian comparison is accurate to far below `1/8` at both lengths; in
particular the anti7 obstruction (the error bound diverges like
`1/sqrt(n_L T_L)`) applies to the four-coordinate *trace* terms, not to this
two-coordinate moment set, whose variance is `Theta(eta_L^2)`.

**Theorem 3 (two-coordinate exclusion at the binding pair; proved here).**
*At `n = n_L` and both lengths, for every `(a,b) in R^2`:*

```
Pr_g[ A(B) >= a, A(A^L) >= b ] >= 7/8
    ==>  Pr_S[ A(B) >= a, A(A^L) >= b ] >= 1/8 .
```

*Certified: `>= 0.270` at `L = 465` and `>= 0.977` at `L = 20000`
(verifier block [F]).* The proof is anti5 Theorem 2's chain: `Pr_g >= 7/8`
forces `q > 1.198` with `Phi(q) = 7/8 - E_2D(g)`, hence each standardised
threshold satisfies `z_i <= d_i - q s_{g,i}` where `d_i = sqrt(n) Delta_i/
sd_{S,i} < 0` at `20000` (opposite signs at `465`: `d_B = 1.2841`,
`d_A = 0.9891`), and

```
Pr_S >= Phi(q s_{g,1} - d_1) Phi(q s_{g,2} - d_2) - |rho_S|/5 - E_2D(S) .
```

This is the exact analogue of the audited anti5 exclusion at `L = 465`,
now at the *binding* pair that the orthant note needs, and at `20000` where
the single-coordinate certificate is obstructed. It kills the two-coordinate
sufficient route at both lengths (`(6.1)` cannot be witnessed using only
`B` and `A^L` at these thresholds), but a witness using the other `L`
coordinates is not excluded (anti5's R-O7A5-1 applies verbatim).

**Theorem 4 (the joint orthant mass at `ell*`; computed certified interval).**
*Let `ell*` be the vector of `u_g(w,7/8)` and consider the two coordinates
`ell*_B = U_B`, `ell*_{A^L} = U_A` where
`U_w = phi_g(w) - z_U sd_g(w)/isqrt(n_L)` with
`z_U = (11/10)(isqrt(n_L)+1)/isqrt(n_L)` is a certified upper bound of
`u_g(w,7/8)` (the reverse Berry-Esseen inequality, orthant note R-O7OR-3),
and `t_w = phi_g(w) - (6/5) sd_g(w)/isqrt(n_L) <= ell*_w` is the certified
lower bound (Theorem QT, be note, audited). At `n = n_L`:*

```
L = 465   :  Pr_S[A(B) >= ell*_B, A(A^L) >= ell*_{A^L}] in [0.2300, 0.2746] ;
L = 20000 :  Pr_S[A(B) >= ell*_B, A(A^L) >= ell*_{A^L}] in [0.9717, 0.9932] .
```

*The lower bracket uses `1 - Phi(z_U,B) - Phi(z_U,A) +
Phi(z_U,B)Phi(z_U,A) - |rho_S|/5 - E_2D - E_1B - E_1A` with
`z_S(U) = (0.184, -0.111)` at `465` and `(-2.505, -2.229)` at `20000`; the
upper bracket uses the lower bounds `t_w`. Both exceed `1/8`.* Consequently
**the specific `ell*` of the orthant route does not drop below `1/8` at
either length**: at `L = 20000` the two binding coordinates carry joint
`S`-mass `>= 0.9717`, i.e. they cannot certify `(M0)` (no box) — they point
the *other* way, towards `(6.1)` holding. This is evidence at the single
instance `L = 20000`, not a uniform theorem: the middle-window comparison
(question 2) remains open, and the full joint orthant over all `L+2`
coordinates at band thresholds is not computed.

**What is not proved.** `(M0)` and `(6.1)` at `L = 20000` stay **OPEN**: a
two-coordinate orthant is not the full `(L+2)`-coordinate orthant, and
Theorem 3 shows only that the two binding coordinates alone cannot give a
`(7/8,1/8)` witness. A witness could still use the `L-2` middle windows;
conversely their union bound is vacuous (orthant Theorem 3), which is exactly
the obstruction the min-over-`L` question addresses. No uniform-in-`L`
statement is proved, no general lower bound, no milestone completion.

## 1. Setting and imports

The pair, read law, window family `T(g) = {A^L} u {w_j} u {B}`, the
`(6.1)`/`(M0)` convention and the recorded ranges are as in the orthant note
§0--§1 (imported audited, R-O7OR-1--6). Imported audited inputs, at their
stated scopes:

- anti5 Theorem 1 (2-D Berry-Esseen for quadrants, repaired constants
  R-O7A5-2/R-O7A5-3) and Theorem 2's chain, from
  [x10-o7-anti5-506.md](x10-o7-anti5-506.md) with its review
  (R-O7A5-1--6);
- the shift identities, exact three-value mean structure and closed-form
  per-read moments `G_d, G2_d` of [x10-o7-mw-506.md](x10-o7-mw-506.md)
  (R-O7MW-1--6), and the window profiles used in block [B];
- be Theorem QT, the reverse Berry-Esseen quantile bound and the pointwise
  `|F_w| <= eta_L`, from [x10-o7-be-506.md](x10-o7-be-506.md) (R-O7BE-1--4)
  and the orthant note (R-O7OR-3);
- the `L = 465` moment table (anti4/anti5) and the `L = 20000` moment pins
  (orthant §3), reproduced exactly in block [D];
- the inert upper side `eta_L < 1/B_L` for `L >= 25` (m0pair Lemma 1,
  R-O7MP-7) and the obstruction of the single-coordinate route at
  `L = 20000` (m0pair Theorem D);
- the record that `(H-cov)` is false for `L >= 20000`
  ([x10-o7-quant-506.md](x10-o7-quant-506.md), R-O7Q-1--7) and that the union
  bound over the middle windows is vacuous (orthant Theorem 3, R-O7OR-2).

Imported standard: the one-dimensional Berry-Esseen constant `C_1 = 0.4748`
(Shevtsova), Stein's lemma, Taylor with Lagrange remainder, the rational
erf/normal-CDF bounds of [x10-o7-be-506.md](x10-o7-be-506.md) §4 and
`|Phi_2(a,b;rho) - Phi(a)Phi(b)| <= |rho|/5` for `|rho| <= 1/2`.

## 2. The exact joint moments

The derivation of Theorem 1 is in §0. Two implementation notes recorded for
auditability: the endpoint letters are grouped by `e_1 = #{Y_0 != A} +
#{Y_{L-1} != A}` and `e_2 = #{Y_0 != C} + #{Y_{L-1} != C}` (so
`delta = e_2 - e_1`), and the
middle-`C` binomial head is multiplied by `S^i` before the inner prefix sum
— omitting that factor is a real mutation killed by the `L = 2,3,4` full
read enumeration in block [C]. The `O(K_L)` recurrence for `P_d(k)`
(m0pair §4, imported audited) is used at `L = 20000` to keep memory small;
the full coefficient arrays are used only at `L <= 200`. Block [B] checks the
two implementations agree and that the one-window closed forms reproduce the
means and second moments.

## 3. The 2-D Berry-Esseen evaluation and the exclusion

Theorem 2's term-by-term evaluation is in the verifier block [E]; the
dominant term at both lengths is `2 C_1 rho_1/sqrt(n)`, which is
`2.08e-7` at `465` and `2.39e-6` at `20000`. The smoothing boundary term is
`3 eps (2/5)/sigma_1 ~ 7.2e-30` / `9.7e-25`, and the remaining three terms
are below `1e-70`. In particular the `rho_4` term is entirely negligible at
both lengths; this is why the anti7 divergence does not apply here.

Theorem 3's chain is anti5's with the binding pair's exact `d_i`, `s_{g,i}`
and `rho_S` substituted. At `L = 20000` both `Delta_i` are negative and
`|d_i| ~ 1.1--1.4`, so the certified `Pr_S` lower bound is `> 0.97`; at
`465` the two `Delta_i` are the positive anti4 values `1.284, 0.989` and the
bound is `> 0.270`, matching the audited anti5 exclusion at the `(A^L, 2C)`
pair (there the two coordinates are the same windows in the other order).

## 4. The mass at `ell*` and what it says

Theorem 4's brackets are computed from the exact moments and the rational
`Phi` bounds (verifier block [F]). At `L = 20000` the `z_S(U)` values are
`-2.505` and `-2.229`, so the *upper*-bound thresholds `U` sit well inside
the `S` bulk: the joint lower orthant at them has mass about `0.97--0.99`,
not below `1/8`. Using the *lower*-bound thresholds `t` gives the upper end
of the bracket. Both ends use the exact covariance through `|rho_S|/5` and
the exact one-dimensional Berry-Esseen errors `C_1 rho_i/sqrt(n)`.

This is the exact answer to the question as posed at the orthant pair: the
binding pair's joint mass does **not** drop below `1/8`. It is not a decision
of `(M0)`: a two-coordinate orthant lower bound `> 1/8` is a failure of the
two-coordinate *sufficient* route to `(M0)`, not a proof that no full box
exists. The remaining object is still the joint law of all `L+2` coordinates
at band thresholds, and specifically the `L-2` middle windows, whose union
bound is vacuous.

## 5. Recorded failed approaches (not retried as stated)

- *The pointwise-domination statistic of orthant Theorem 1.* At `L = 20000`
  it has `z > 10^4`, so the Berry-Esseen lower bound for the upper tail is
  useless (orthant Theorem 2, R-O7OR-1). Not retried; the binding pair is a
  two-coordinate statistic outside that class.
- *The union bound over the `L-2` middle windows.* Vacuous by orthant
  Theorem 3 (repaired R-O7OR-2); their `S`-failure masses sum to `> 7/8`.
- *The second-moment `(H-cov)` route.* Refuted for `L >= 20000` (quant
  Theorem HC).
- *The single-coordinate witness route.* Obstructed at `L = 20000`
  (m0pair Theorem D) and at `20000` by the orthant note. Its failure is what
  motivates the binding pair.
- *The marginal lower bound at `u_g(w,7/8)`, the Hellinger/TV route and the
  product-of-marginals comparison.* Closed or invalid at their scopes in
  earlier packets (m0pair §8, R-O7MP-2/3); the product comparison is further
  obstructed for `L >= 10^5` (joint J2(b)). Not retried.
- *The four-coordinate Berry-Esseen chain of anti6.* Its error bound diverges
  for `L >= 80000` (anti7, audited), so it is not uniform in `L`. Not retried;
  the present bound is for two coordinates and is not claimed uniform either.

## 6. What this implies for O7 and E27

O7 is the shared `(P-sound)` certificate self-check. The pair at
`B_L = 2L+12` is one instance of the box criterion on which the shared check
depends. This packet delivers the recommended two-coordinate bound at the
binding pair: the exact 2-D moments, the repaired Berry-Esseen error, the
two-coordinate exclusion and the joint mass bracket at `ell*`. It shows that
the specific orthant-route vector `ell*` does not drop below `1/8` at
`465` or `20000`, and it kills the two-coordinate sufficient route at both.
It is not a uniform-in-`B` `(P-sound)` certificate, and it does not decide the
full `(M0)`/`(6.1)` statement at `20000`. **O7 stays OPEN; E27 keeps its
label.** The pair window stays `L >= 2001` outside the pins (R-O7MP-1).

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o7_berry.py` prints
`OK (233 exact checks)` in under 20 minutes with peak RSS under 43 MB
(exact integers and `Fraction`s only; 40-digit `isqrt` brackets for every
square root, exact integer cube-root brackets for `rho^{1/3}`, rational
normal-CDF and `pi` bounds; every block count asserted; every block failure
fatal; no substring parsing; `--quick` for development). Blocks:

- [A] setting pins (lengths, `K_L`, `n_L`, eta bracket at `20000`, inert
  upper side, profile sums);
- [B] `P_d` by direct coefficients against the `O(K_L)` recurrence, and the
  closed-form means/second moments against the exact joint moments;
- [C] full read enumeration at `L = 2,3,4`: all 14 monomials `a+b <= 4` for
  both truths;
- [D] exact 2-D moments at `465` and `20000`, pinned against the anti5 and
  orthant tables, plus the correlation pins `0.0016286` and `-0.000904`;
- [E] every constant of repaired anti5 Theorem 1, the exact `E_2D` pins
  (`2.08e-7`, `2.39e-6`), `det Sigma > 0`;
- [F] the QT/reverse-BE threshold bracket, the `d_i` pins, the exclusion
  pins (`0.270`, `0.977`) and the joint mass brackets (`[0.230,0.2746]`,
  `[0.9717,0.9932]`);
- [G] six real semantic mutations (`K_L -> K_L+1`, dropping the factor `4`
  in `n_L`, a sign flip in the truncated alternating sum, `Cov -> -Cov`,
  a wrong quantile `q = 1/2`, a wrong eta exponent), each killed by a named
  exact check.

## 8. Audit repairs (R-O7BE2-1--R-O7BE2-4, 2026-12-22)

Applied by the independent audit
[x10-o7-berry-506-review.md](x10-o7-berry-506-review.md) (audit verifier
[verify_506_x10_o7_berry_audit.py](verify_506_x10_o7_berry_audit.py), no
shared code, `OK (265 exact checks)`). The exact moments, the `L = 465` and
`L = 20000` tables, `E_2D`, the exclusion pins, `d_i`, `z_S(U)` and the
one-window closed forms were independently reproduced.

- **R-O7BE2-1 (2026-12-22).** Theorem 1 displayed `J = K_L - b` when `b > 0`
  and `J = K_L + delta` when `a > 0`; `J` is a threshold on the middle
  mismatch count and must depend on the endpoint counts, not on the exponents
  `a, b`. The rule used by the exact computation is
  `J = max(K_L - e_1 if b > 0, K_L - e_2 if a > 0)`. Section 2's
  `delta = #{Y_0 = C} + #{Y_{L-1} = C} - e_1` is likewise corrected to
  `delta = e_2 - e_1` with `e_2 = #{Y_0 != C} + #{Y_{L-1} != C}`.
- **R-O7BE2-2 (2026-12-22).** Theorem 4's certified mass interval was rounded
  to nearest instead of outward: the computed exact brackets are
  `[0.2300085, 0.2745291]` at `L = 465` and `[0.9717848, 0.9931571]` at
  `L = 20000`, so the upper end at `465` is `0.2746` (not `0.2745`) and the
  lower end at `20000` is `0.9717` (not `0.9718`); the Result's
  `[0.972, 0.993]` and the `0.9718` of Theorem 4 are corrected likewise
  (`[0.971, 0.994]`, `0.9717`). The interval still excludes `1/8`.
- **R-O7BE2-3 (2026-12-22).** The packet verifier's `[D]` `sd` pins were
  vacuous on the upper side: `lo[:-2] + "9"` turns `1.545907e-6` into
  `1.545907e9`. Replaced by the explicit brackets `[1.545907e-6,
  1.545908e-6]` and `[1.241564e-6, 1.241565e-6]`.
- **R-O7BE2-4 (2026-12-22).** The packet verifier's `[F]` used the upper
  `sd_g` bracket in `eps_g = 2 eta/(sd_g sqrt n)`, which makes the error
  bound smaller than certified. With the lower bracket (an upper bound on
  `eps_g`) the QT and reverse-BE checks still hold with margin `> 2.2e-4`.

## Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock, prove an
exact two-coordinate Berry-Esseen bound for the binding pair `(B, A^L)` at
the two-run pair with exact 2-D moments, bracket the joint orthant mass and
decide whether it drops below `1/8` (orthant packet, recommendation (a));
otherwise give the exact obstruction and state what remains for O7.

**Result.** Proved here: Theorem 1 (exact 2-D monomial moments `a+b <= 4`
for both truths), Theorem 2 (repaired anti5 Theorem 1 evaluated to
`E_2D <= 2.08e-7` at `465` and `2.39e-6` at `20000`), Theorem 3 (the
two-coordinate exclusion: `Pr_g >= 7/8` implies `Pr_S >= 0.270` at `465`
and `>= 0.977` at `20000`), Theorem 4 (the joint orthant mass at `ell*`
bracketed in `[0.2300,0.2746]` and `[0.9717,0.9932]` — it does **not** drop
below `1/8`). Computed exact: every moment, threshold, correlation and
`Phi` bracket listed. Open: `(M0)` and `(6.1)` at `20000`, the full
`(L+2)`-coordinate orthant at band thresholds, the min-over-`L` comparison
for the `L-2` exchangeable middle windows (recommendation (b)), a
uniform-in-`L` proof, Lemma W in general, O7 in general. No obstruction that
closes O7 was found; no general lower bound is claimed.

**Epistemic class.** Proved here: Theorems 1--4 (from the verifier's exact
arithmetic and the audited imports at their scopes). Imported audited: anti5
Theorem 1 (R-O7A5-2/3 constants), be Theorem QT and the reverse Berry-Esseen
bound (R-O7BE-1/4, R-O7OR-3), mw's shift identities, mean structure and
closed forms (R-O7MW-1--6), m0pair Lemma 1/Theorem D (R-O7MP-1--7), the
orthant note's Theorems 1--3 and the `L = 20000` pins (R-O7OR-1--6), quant
Theorem HC (R-O7Q-1--7). Imported standard: 1-D Berry-Esseen with
`C_1 = 0.4748`, Stein's lemma, Taylor, rational erf/`pi` bounds. Verified
finite (exact): the `L = 2,3,4` enumeration and the two pinned lengths.
Computed float (evidence only): none load-bearing (the `--show` displays are
decimals of exact brackets). Conjecture: none relied on.

**Assumptions.** The #506 benchmark and scope lock; exactly `epsilon = 1/20`;
the two-run pair at `B = B_L`; `n = n_L` with `C0 = 1` for every finite
computation; the audited imports at their stated scopes; `L = 465` and
`L = 20000` are single tested lengths, not a uniform range.

**Evidence.** Sections 1--4;
[verify_506_x10_o7_berry.py](verify_506_x10_o7_berry.py), `OK (233 exact
checks)`, block counts `A=27 B=36 C=90 D=18 E=20 F=32 G=10`, peak RSS under
43 MB, no shared code.

**Failed approaches.** Section 5.

**Recommended next packet.** Question 2 of the orthant recommendation: the
min-over-`L` comparison for the `L-2` exchangeable middle windows, which is
the term that makes the union bound fail; combined with a full
`(L+2)`-coordinate orthant lower bound at band thresholds. A
uniform-in-`L` version of either is what O7 actually needs. This
two-coordinate packet is a component of that input, not a substitute for it.

**Branch and commit.** `research/506-s50-o7berry-20261221`, based on
`origin/optimal-noisy` (`0db5c984`); commits recorded in the branch history.
Not merged into `optimal-noisy` or `main` by this packet.

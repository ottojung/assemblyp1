# X10 O7 uniformorth: the min-over-`L` comparison at the two-run pair - proved at `L = 465` by a union bound, obstructed at `L = 20000`

Status: **research note; unaudited.** Session 50, 2026-12-22, branch
`research/506-s50-o7uniformorth-20261222`, based on `origin/optimal-noisy`
(`71992ea6`). Exactly `epsilon = 1/20`; no Lean. It attacks O7 (the shared
`(P-sound)` certificate self-check, gap-map entry E27) through the two
statements left open by
[x10-o7-windows-506.md](x10-o7-windows-506.md) after its audit
(R-O7WD-1--R-O7WD-7): the min-over-`L` comparison `(MinL)` and the full
orthant `(Orth)`. It proves `(MinL)` at `L = 465`, records the exact
obstruction of the same route at `L = 20000`, and proves no uniform-in-`L`
statement. O7 stays **OPEN**; E27 keeps its label; milestone 2 is not claimed.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Read first on `origin/optimal-noisy`, only in repaired form: the scope lock;
the O7 and E27 entries of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-windows-506.md](x10-o7-windows-506.md) with its review
(R-O7WD-1--7); [x10-o7-orthant-506.md](x10-o7-orthant-506.md) with its review
(R-O7OR-1--6); [x10-o7-berry-506.md](x10-o7-berry-506.md) with its review
(R-O7BE2-1--4); [x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) with its review
(R-O7MP-1--7); [x10-o7-agg2-506.md](x10-o7-agg2-506.md) with its review
(R-O7AG-1--4); [x10-o7-quant-506.md](x10-o7-quant-506.md) with its review
(R-O7Q-1--7); [x10-o7-m0-506.md](x10-o7-m0-506.md) with its review
(R-O7M0-1--7, Corollary M0-7 withdrawn); and the earlier O7 notes with their
reviews.

Companion finite verifier:
[verify_506_x10_o7_uniformorth.py](verify_506_x10_o7_uniformorth.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; own code, no code shared with any other 506
verifier; `OK (105 exact checks)` in a few seconds at a few MB; blocks
`A=5 B=72 C=8 D=8 E=8 F=4`, every block count asserted, every block failure
fatal).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **imported standard** (textbook inequality in
explicit form), **verified finite** (exact bounded computation; listed
instances only), **computed exact**, **open**, **refuted**.

## 0. Result

Setting as in [x10-o7-orthant-506.md](x10-o7-orthant-506.md) §0 (imported
audited, R-O7OR-1--6): the two-run pair `S_L = A^{L+5}C` (`h = L+6`) and
`g_L = A^{L+12} C A^{L-2} C` (`m = 2L+12 = 2h`), the channel
`K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `K_L = floor(L/25)`,
`eta_L = (59/56)^L 59^{-(K_L+1)}`, `B_L = 2L+12`,
`n_L = ceil(4 B_L^4 (B_L+3))`,
`f(k) = (59/56)^L (-1/59)^k 1[k > K_L]`, `F_w(Y) = f(k(Y,w))`,
`A(w) = (1/n) sum_i F_w(Y_i)`, `phi_x(w) = E_x[F_w]`,
`w_j = A^j C A^{L-1-j}` (`0 <= j <= L-1`), and

```
(6.1)  exists a box I = prod_w [p_g(w)-tau_w, p_g(w)+tau_w]
       with Pr_g[A in I] >= 7/8 and Pr_S[A in I] <= 1/8 ;
ell*_w = u_g(w,7/8) = max{ell : Pr_g[A(w) >= ell] >= 7/8} ,  ell*_mid = ell*_{w_1} ;
(MinL)  Pr_S[ M >= ell*_mid ] >= 1/8 ,   M = min_{1<=j<=L-2} A(w_j) ;
(Orth)  Pr_S[ A >= ell* ] >= 1/8 .
```

`(Orth)` implies `(MinL)` (the full orthant is contained in the
middle-window event). Neither is decided in general; `(6.1)` at the pair is
proved on `[4,2000] \ {465}`, refuted at `465`, and pinned at
`5000, 10000, 15000` ([x10-o7-m0pair-506.md](x10-o7-m0pair-506.md),
R-O7MP-1--7).

**Theorem 1 (union bound for `(MinL)`; proved here).** *Fix `L >= 4`,
`n >= 1` and any real `t`. Then*

```
Pr_S[ M >= t ]  >=  Pr_S[ A(w_1) >= t ] - (L-3) Pr_S[ A(w_2) < t] .
```

*Proof.* `{A(w_1) >= t} \ {M >= t} = {A(w_1) >= t, some 2 <= j <= L-2 :
A(w_j) < t}` is contained in the union of the `L-3` events
`{A(w_1) >= t > A(w_j)}`, each of which is contained in
`{A(w_j) < t}` and has the same probability as `{A(w_2) < t}` ... the
containment is used, not the equality: the middle windows are exchangeable
([x10-o7-windows-506.md](x10-o7-windows-506.md) Lemma E1, repaired
R-O7WD-2), so `Pr_S[A(w_j) < t]` is the same for every middle `j`. Hence
`Pr_S[A(w_1) >= t] - Pr_S[M >= t] <= (L-3) Pr_S[A(w_2) < t]`. []

**Theorem 2 (proved here).** *At the pair, `L = 465`, `n = n_L`, put
`t = phi_g(w_1) - (6/5) sd_g(w_1) / isqrt(n_L)`. Then `t <= ell*_mid`
(imported audited: Theorem QT of
[x10-o7-be-506.md](x10-o7-be-506.md), R-O7BE-1--4), and with
`s = sqrt(n_L) (phi_S(w_1) - t)/sd_S(w_1)`,*

```
s in (253, 254)  and  Pr_S[ M >= ell*_mid ] >= 1 - (L-1)/(1+s^2) > 99/100 > 1/8 ,
```

*i.e. `(MinL)` holds at `L = 465`.*

*Proof.* By Cantelli (imported standard, one-sided Chebyshev) applied to
`A(w_1)` and to `-A(w_1)` under `S`:
`Pr_S[A(w_1) >= t] >= 1 - Var_S/(Var_S + (phi_S - t)^2) = 1 - 1/(1+s^2)` and
`Pr_S[A(w_2) < t] <= 1/(1+s^2)`. Insert into Theorem 1 and use exchangeability,
`Pr_S[M >= ell*_mid] >= Pr_S[M >= t]`. The exact verifier checks
`1/(1+s^2) < 1/60000` and `(1+s^2) - (L-1) > (7/8)(1+s^2)` (R-O7UO-1: the
displayed form was garbled), i.e. `1 - (L-1)/(1+s^2) > 7/8 > 1/8`; the sharp
union bound is `1 - (L-2)/(1+s^2)` (the `L-1` is a one-term overcount) and the
displayed `99/100` is the conservative form (`464/60001 < 1/100`). []

**The exact values at `L = 465`** (computed exact, certified rational
brackets, verifier block [C]; `eta_L` the reference scale):

```
phi_S(w_1)/eta_L in [-3.79219e-2, -3.79218e-2]      sd_S(F_{w_1})/eta_L in [0.193221, 0.193222]
phi_g(w_1)/eta_L in [-3.79228e-2, -3.79227e-2]      sd_g(F_{w_1})/eta_L in [0.193223, 0.193224]
E_S|F_{w_1}|^3/eta_L^3 > 0   (positive, used only for the variance check)
```

so `phi_S(w_1) - phi_g(w_1) > 8.9e-7 eta_L` (the `S` mean is far *above* the
`g` mean at the middle window) and `s > 253`.

**Theorem 3 (the same route at `L = 20000` is obstructed; the value is
imported audited).** *For the middle window at `L = 20000`, `n = n_L`, the
audited orthant bound gives `z_S = sqrt(n)(t - phi_S(w_1))/sd_S(F_{w_1})` in
`[-2223/1000, -2222/1000]` at the same `t`*
([x10-o7-orthant-506.md](x10-o7-orthant-506.md) Theorem 3 in the repaired
form R-O7OR-2). *Hence `s <= 2223/1000`, and the union-bound criterion
`1 - (L-1)/(1+s^2) >= 1/8` needs `s^2 >= 8(L-1)/7 - 1 = 22855`, for which
`s >= 151.2` is sufficient (R-O7UO-3: `151.2^2 > 22855`): the criterion
fails, and the union bound is vacuous there (`(L-3)/(1+s^2) > 1/8`).*

**Uniform in `L`: open.** The exact criterion of Theorem 1 combined with
Cantelli is

```
(MinL) at L  follows if  s_L >= sqrt( (8/7)(L-1) - 1 ) ,
s_L = sqrt(n_L) (phi_S(w_1) - t_L)/sd_S(w_1) ,
```

with `s_465 > 253` and `s_20000 <= 2.223`. No uniform lower bound on `s_L` is
proved: the sign of the mean difference `Delta(w_j)` flips with `L`
(R-O7MW-1), so there is no monotonicity in `L`, and the two computed lengths
fall on opposite sides. `(MinL)` for all `L`, `(Orth)`, `(M0)` and `(6.1)` at
`L = 20000`, Lemma W in general and O7 remain **OPEN**.

## 1. Setting and imports

The pair, the read law `q_x = (1/|x|) sum_r K^{tensor L}(.|w^r(x))`, the
window family and `(6.1)` are as in [x10-o7-orthant-506.md](x10-o7-orthant-506.md)
§0--§1 (imported audited). Imported audited inputs, at their scopes:

- the middle-window exchangeability and `ell*_mid` well-definedness
  ([x10-o7-windows-506.md](x10-o7-windows-506.md) Lemma E1, R-O7WD-2);
- Theorem QT (`u_g(w,7/8) >= phi_g(w) - z sd_g(w)/sqrt n` for every rational
  `z` with `Phi(z) - rho_g/(sigma_g^3 sqrt n) >= 7/8`) of
  [x10-o7-be-506.md](x10-o7-be-506.md) (R-O7BE-1--4);
- the `z_S` bracket at `L = 20000` of
  [x10-o7-orthant-506.md](x10-o7-orthant-506.md) Theorem 3 (R-O7OR-2);
- the recorded positive range, the failure at `465` and the pins
  ([x10-o7-anti2-506.md](x10-o7-anti2-506.md),
  [x10-o7-anti3-506.md](x10-o7-anti3-506.md),
  [x10-o7-anti6-506.md](x10-o7-anti6-506.md),
  [x10-o7-m0pair-506.md](x10-o7-m0pair-506.md)).

Imported standard: Cantelli's inequality (one-sided Chebyshev) in the form
`Pr[X - E X <= -a] <= Var/(Var + a^2)` and `Pr[X - E X >= a] <= Var/(Var+a^2)`.

## 2. The exact one-window engine

For a truth `x` and a middle window `w_j`, a start window `u` has
`d(u,w_j) = #{i != j : u_i != A} + 1[u_j != C]`, and the mismatch law is
`P_d(k) = [z^k] (19+z)^{L-d}(1+59z)^d / (20^{L-d} 60^d)` (mw profile,
imported audited R-O7MW-1--6). The verifier generates the coefficients by
the exact three-term recurrence

```
19 (k+1) c_{k+1} = (L + 1120 d - 1122 k) c_k + 59 (L-k+1) c_{k-1} ,
c_k = [z^k] (19+z)^{L-d}(1+59z)^d
```

(checked against direct polynomial expansion for `L = 2..7`, `d <= 2`, and
normalised: `sum_k c_k = 20^{L-d} 60^d`), and accumulates the three weighted
tails `sum_{k>K_L} (-1)^k 59^{L-k} c_k`, `sum 59^{2(L-k)} c_k`,
`sum 59^{3(L-k)} c_k` on the fly (no coefficient storage, low memory). This
gives `phi_x(w_j)/eta_L`, `Var_x(F_{w_j})/eta_L^2` and
`E_x|F_{w_j}|^3/eta_L^3` exactly as rationals, averaged over the `h` resp.
`m` starts. Block [E] validates the engine against full read enumeration at
`L = 3, 4` for both truths.

## 3. The exact obstruction at `L = 20000`

At `L = 20000` the `S` mean at the middle window is only about `2.22`
standard deviations above the threshold `t` (the imported `z_S` bracket;
R-O7UO-2: the note said one), so Cantelli gives nothing: `s_L ~ 2.22`
against the required `151.2`. This is exactly the
regime the orthant note recorded: the middle windows are the term that makes
the union bound fail. The obstruction is a property of this route, not a
proof that `(MinL)` is false at `20000`; an exact computation of the joint
middle-window mass at `n_L` is not available.

## 4. Recorded failed approaches (not retried as stated)

- *Bernstein on the average of the per-read minima.* The step from the average
  to `M` is reversed (R-O7WD-1); withdrawn, `(MinL)`/`(Orth)` stay open.
- *Pointwise-domination statistics.* `z > 10^4` at `L = 20000`
  (R-O7OR-1).
- *Two-coordinate Berry-Esseen at the binding pair `(B, A^L)`.* It brackets
  the joint mass above `1/8` at both lengths and kills only the
  two-coordinate sufficient route (R-O7BE2-1--4).
- *Second-moment route via `(H-cov)`.* Refuted for `L >= 20000`
  ([x10-o7-quant-506.md](x10-o7-quant-506.md) Theorem HC, R-O7Q-1--7).
- *The single-coordinate witness route.* Obstructed at `L = 20000`
  ([x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) Theorem D, R-O7MP-1--7).

## 5. What this implies for O7 and E27

O7 is the shared `(P-sound)` certificate self-check and the pair at
`B_L = 2L+12` is one instance of the box criterion it depends on. This note
decides the middle-window min comparison `(MinL)` at one length (`465`) by a
union bound with exact one-window moments, records the exact failure of that
route at `20000`, and proves no uniform-in-`L` statement: the sign of the mean
difference is length-dependent (R-O7MW-1) and no monotone quantity controls
`s_L`. It does not prove `(Orth)` (only its necessary consequence at `465`),
does not decide `(M0)`/`(6.1)` at `20000`, does not prove Lemma W and does not
close O7. **O7 stays OPEN; E27 keeps its label.**

## 6. Finite verifier

`python3 docs/research/verify_506_x10_o7_uniformorth.py` prints
`OK (105 exact checks)` in a few seconds at a few MB (blocks `A=5 B=72 C=8
D=8 E=8 F=4`, every block count asserted, every block failure fatal; exact
integers and `Fraction`s only; 40-digit `isqrt` brackets for every square
root). Blocks: [A] setting pins (`K_L`, `B_L`, `n_L`, lengths, the inert upper
side `eta_L (2L+12) < 1`); [B] the `P_d` recurrence against direct expansion
and normalisation; [C] the exact middle-window moments at `465` with 6-digit
pins; [D] the `t < phi_S` side condition, the `s` bracket `(253, 254)`, the
Cantelli product `(L-2)/(1+s^2) < 1/100`, the `(MinL)` inequality, and the
`L = 20000` obstruction from the imported `z_S` bracket (the Theorem QT
hypothesis itself is checked in the audit verifier, R-O7UO-6); [E] full read
enumeration at `L = 3, 4` against the engine; [F] three semantic mutations
(`K_L -> K_L+1`, dropping `sqrt(n)`, equating the two means), each killed
(R-O7UO-7: the block attributions are corrected; the count stays `105`).

## 7. Audit repairs (R-O7UO-1--R-O7UO-7, 2026-12-22)

Applied by the independent audit
[x10-o7-uniformorth-506-review.md](x10-o7-uniformorth-506-review.md) (audit
verifier
[verify_506_x10_o7_uniformorth_audit.py](verify_506_x10_o7_uniformorth_audit.py),
`OK (2240 exact checks)`, no shared code). Theorems 1--3 and every displayed
constant were independently reproduced; the repairs are display and
verifier-coverage items.

- **R-O7UO-1 (note, Theorem 2 proof).** The displayed equivalent of
  `1 - (L-1)/(1+s^2) > 7/8` was written
  `(1+s^2)/(1+s^2) - (L-1) > 7/8 (1+s^2)`; corrected to
  `(1+s^2) - (L-1) > (7/8)(1+s^2)`. The sharp union bound is
  `1 - (L-2)/(1+s^2)`; the note's `L-1` is a valid one-term overcount.
- **R-O7UO-2 (note, §3).** "only about one standard deviation above the
  threshold" corrected to about `2.22` (`s = -z_S in [2.222, 2.223]`).
- **R-O7UO-3 (note, Theorem 3).** `s >= 151.2` is a sufficient rounded
  threshold, not the exact one; the exact requirement is `s^2 >= 22855`
  (`sqrt(22855) = 151.178...`).
- **R-O7UO-4 (packet verifier, `[D]`).** `need20 = isqrt(8(L-1)1000/7)` was
  `4.78`, not `151.2` (mis-scaled by `10^3`); it is now
  `isqrt(8(L-1)10^6/7) > 100`, so the check tests the stated threshold.
- **R-O7UO-5 (packet verifier, `[D]`).** The second `s` check tested
  `s_lo < 254`, which does not certify the claimed upper end; it is replaced
  by the genuine upper bracket `s_hi < 254` from `sqrt(n) < isqrt(n)+1`,
  `t >= mG - (6/5) sdG_hi/isq` and `sdS >= sdS_lo`. The count stays `105`.
- **R-O7UO-6 (coverage).** The Theorem QT hypothesis at `z = 6/5`,
  `Phi(6/5) - rho_g/(sigma_g^3 sqrt n) >= 7/8`, is not checked by the packet
  verifier (it is cited as imported); the audit verifier checks it in the
  conservative form `Phi_lower(6/5) - 2/(sd_g_lo isqrt(n)) >= 7/8`.
- **R-O7UO-7 (note, §6).** The block attributions are corrected: the `s`
  bracket is in `[D]`, not `[C]`; the Cantelli product checked is
  `(L-2)/(1+s^2) < 1/100`; and `[D]` checks only `t < phi_S`, not the QT
  hypothesis (R-O7UO-6).

## Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock, prove or
refute the min-over-`L` comparison
`(MinL) Pr_S[min_j A(w_j) >= ell*_mid] >= 1/8` for the `L-2` exchangeable
middle windows of the two-run pair (uniformly in `L` if possible), or give the
exact obstruction; `(Orth)` is the same question for the full
`(L+2)`-coordinate orthant at band thresholds.

**Result.** Proved here: Theorem 1 (union bound for `(MinL)`) and Theorem 2
(`(MinL)` at `L = 465`: the exact middle-window moments give
`s = sqrt(n_L)(phi_S(w_1) - t)/sd_S(w_1) > 253`, so Cantelli and the union
bound give `Pr_S[M >= ell*_mid] > 99/100 > 1/8`). Recorded: the same route at
`L = 20000` is obstructed by the audited `z_S` bracket (`s <= 2.223` against
the required `151.2`; the union bound is vacuous). `(MinL)` in general,
`(Orth)`, `(M0)`/`(6.1)` at `20000`, Lemma W and O7 stay **OPEN**; no
uniform-in-`L` statement is proved.

**Epistemic class.** Proved here: Theorems 1--2 (from the verifier's exact
arithmetic and the audited imports at their scopes). Imported audited: middle
exchangeability (R-O7WD-2), Theorem QT (R-O7BE-1--4), the `z_S` bracket
(R-O7OR-2), the recorded ranges. Imported standard: Cantelli. Computed exact
(certified rational brackets): the `L = 465` middle-window moments and `s`.
Verified finite: the `L = 3, 4` read enumeration. Open: as in Result.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; the two-run pair at `B = B_L`; `n = n_L` with `C0 = 1` for
every finite computation; the audited imports at their stated scopes;
`L = 465` and `L = 20000` are single tested lengths, not a uniform range.

**Evidence.** Sections 2--3; [verify_506_x10_o7_uniformorth.py](verify_506_x10_o7_uniformorth.py),
`OK (105 exact checks)`, blocks `A=5 B=72 C=8 D=8 E=8 F=4`, few MB peak, no
shared code.

**Failed approaches.** Section 4.

**Recommended next packet.** A uniform-in-`L` input on the mean difference
`Delta(w_j)` (its sign flips with `L`, R-O7MW-1) is what the Cantelli route
needs: either a proof that `Delta(w_j) >= c sd/\sqrt n` on an infinite range,
or a joint middle-window computation that does not go through the mean. The
other route is the full `(L+2)`-coordinate orthant via the middle-pair
covariance (an exact 2-D moment computation like
[x10-o7-berry-506.md](x10-o7-berry-506.md), but for two middle windows, where
the correlation is close to `1` and the Berry-Esseen error, not the Gaussian
band, is the binding term).

**Branch and commit.** `research/506-s50-o7uniformorth-20261222`, based on
`origin/optimal-noisy` (`71992ea6`); commit recorded in the branch history.
Not merged into `optimal-noisy` or `main` by this packet.

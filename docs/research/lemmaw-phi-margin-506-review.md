# Independent audit of `lemmaw-phi-margin-506.md` (#506, milestone 2, O7): PASS with repairs R-P1--R-P13

Status: **audit review**. Session 50, 2026-12-16, branch
`research/506-s50-o7phiaudit-20261216`, based on
`origin/research/506-s50-o7phi-20261216` (tip `c1bf195c`) with
`origin/optimal-noisy` merged in. Audited: the note
[lemmaw-phi-margin-506.md](lemmaw-phi-margin-506.md), its finite verifier
[verify_506_lemmaw_phi_margin.py](verify_506_lemmaw_phi_margin.py), and the
O7 gap-map entry in [m2-gap-map-506.md](m2-gap-map-506.md).

Scope of this audit: exactly `epsilon = 1/20`, the #506 milestone-2 scope
lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Nothing here closes O7, upgrades a leaf or proves a general lower bound;
E27 keeps its `OPEN` label.

Method: line-by-line proof reading; the audited imports (JC), (JMU),
(JNEAR), (J5), (J3), (J6), (JBLIND), (JO2) read at their recorded scopes in
[lemmaw-chern-506.md](lemmaw-chern-506.md) with its repairs R-CH-1--R-CH-9
[lemmaw-chern-506-review.md](lemmaw-chern-506-review.md),
[lemmaw-mu-506.md](lemmaw-mu-506.md) with R-MU-1--R-MU-9
[lemmaw-mu-506-review.md](lemmaw-mu-506-review.md),
[lemmaw-near-506.md](lemmaw-near-506.md),
[psound-wide-506.md](psound-wide-506.md),
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) and
[lemmaw-select-506.md](lemmaw-select-506.md); every finite and numerical
claim recomputed from scratch in
[verify_506_lemmaw_phi_margin_audit.py](verify_506_lemmaw_phi_margin_audit.py)
(standard library only, exact integers and `Fraction`s, no code shared
with the packet verifier, no floating point in any decision). The
transcendental constants are bounded by explicit rational Taylor
intervals.

## 0. Verdicts

| item | claim | verdict |
| --- | --- | --- |
| 1 | T1: definitions `phi_g`, `phi_S`, `Delta`, `u_L`, the tested windows; the four-word support claim and the closed forms, reproduced exactly | **PASS with repairs** (R-P1) |
| 2 | T2: every step of the proof (ratio bound, Chernoff, the mgf case split at `d = L/28`, the constants `100`, `200`, `1/4000`, `L >= 5000`); the bound tested numerically | **PASS with repairs** (R-P2; proof correct, no pair or window breaks the bound) |
| 3 | T3: the comparison uses the repaired chern quantities and `s_H`, `s_B` at their audited definitions; the regime hypotheses `L >= L_D(C0)`, (T-D) are the chern/near ones; "route fails" only for single-coordinate (THREAD) at `B ~ L` | **PASS with repairs** (R-P3, R-P4, R-P5, R-P6, R-P7, R-P13) |
| 4 | Scope: O7 OPEN, no leaf upgraded or wrongly downgraded, Blind and non-two-run claims at their real strength, next routes stated as open | **PASS** |
| 5 | The packet verifier: rerun, its 789 checks test the stated claims and are not tautologies | **PASS with repairs** (R-P8, R-P10, R-P12) |

AUDIT-STATUS: <<item 1 **PASS with repairs** (definitions phi_g, phi_S, Delta, u_L = 1/|g_L| and the tested windows correct; the four-word spectrum difference (+u_L on A^L and CA^{L-2}C, -u_L on CA^{L-1} and A^{L-1}C), the distance quadruples (0,2,1,1), (2,0,1,1), (1,1,0,2), (1,1,2,0), (1,3,2,2), the tested max/min formula and the K_L = 0 closed forms V = V0, W = -V1 reproduce exactly for L = 2..24 (all-window by triple enumeration and word-type brute force; general-L spots 25..60); R-P1: (J6) gives class membership for L >= 10, not only there); item 2 **PASS with repairs** (ratio bound, Chernoff and the mgf case split at d = L/28 rechecked step by step; the constants 100, 200 and 1/4000 are correct, and the case-2 exponent coefficient is exactly -9/1400; a full exact scan at L = 5000 over every d gives max |a_d| <= 1/100 (numerically ~1.3e-4), far below the bound 100 e^{-5/4} >= 200/7, so no pair or window breaks it; R-P2: |a_d| <= 1 follows from the pointwise |F| <= eta_L, not from |phi| <= e^{-gamma L} and eta_L >= e^{-gamma L}/59, which give only 59); item 3 **PASS with repairs** (the comparison uses the R-CH-1 quantiles s_H = 3 eta_L sqrt(ln 64/n), s_B = 3 eta_L sqrt(ln(64|T|)/n), the Section 1.2 parameters B_L = 2L+12, n_L <= 5121 max(C0,1) L^5 and (T-D) at L >= L_D(C0); 200 e^{-L/4000} < s_H is correct; R-P3: C_* = 182080000/33 = 40000*5121*8/297, the displayed 40000*5121*8/33 is 9 C_* > 10^7; R-P4: the ln L step holds at L0 and needs monotonicity of L/2000 - 5 ln L; R-P5/R-P6: Delta < s_H rules out (THREAD) and the 2 s_H form, but not an ell_w optimised between the two one-sided tails (~0.77 s_H), and the s_H/s_B roles in the "no other choice" sentence were interchanged; R-P7: joint completeness is >= 27/32 in general and 29/32 at one coordinate, not 7/8); item 4 **PASS** (O7 stays OPEN, E27 keeps its label, Blind is labelled open at its own B, multi-coordinate amplification and anti-concentration stay open, no general lower bound, no milestone claim, no leaf upgraded or downgraded); item 5 **PASS with repairs** (packet verifier reruns OK (789 exact checks) and is substantive overall; R-P10: one block-[D] check was tautological, the L = 5 minimum check only tested a sign, the L0 check was evaluated at an upper bound of L0, and the Blind check tested the non-decisive inequality direction - all repaired in place, count unchanged at 789; independent audit verifier 34,256 exact checks, no shared code)>>

No item is a FAIL. Lemma W and O7 stay **OPEN**; E27 keeps its label.

## 1. Item 1 - T1: definitions, four-word support, closed forms

**Definitions.** `phi_x(w) = E_x[T_w(Y) 1[k(Y,w) > L/25]]` with
`K_L = floor(L/25)`, `Delta(w) = phi_g(w) - phi_S(w)`, and
`u_L = 1/(2L+12) = 1/|g_L|` for the two-run words
`S_L = A^{L+5}C` (`h = L+6`) and `g_L = A^{L+12} C A^{L-2} C`
(`h = 2L+12`). The tested windows are `w in T(g) subset supp(p_g)`.
These agree with the chern note's `phi` and with DF0
([lemmaw-near-506.md](lemmaw-near-506.md) Section 1.1). The far-mean
decomposition `phi_x(w) = sum_v p_x(v) Phi_{d(v,w)}` is Theorem 2.5 of
[lemmaw-mu-506.md](lemmaw-mu-506.md) regrouped by Hamming distance; the
audit verifier recomputes `Phi_d` from the double binomial sum
`P_d(k) = sum_j C(d,j)C(L-d,k-j)(59/60)^j(1/60)^{d-j}(1/20)^{k-j}(19/20)^{L-d-k+j}`
and independently from the integer polynomial
`(19+z)^{L-d}(1+59z)^d`, for every `d <= L`, `L = 2..24` (both agree).

**Four-word support (Lemma 3.1).** Direct cyclic counts: in `S_L` the
`A`-run has length `L+5`, so `A^L` occurs 6 times and each
`A^a C A^{L-1-a}` once; in `g_L` the first `A`-run has length `L+12`
(13 windows `A^L`), the second `L-2` (none), and the two `C`s are
cyclically `L-1` apart, giving one each of `C A^{L-2} C`, `C A^{L-1}`,
`A^{L-1} C` and two of each middle `A^a C A^{L-1-a}`, `1 <= a <= L-2`.
Normalising by `h` gives exactly `+u_L, +u_L, -u_L, -u_L` on the four
words and 0 elsewhere. The audit verifier checks the equality of the two
spectrum-derived distributions for every `L = 2..24` (and the support
size `L+2`); nothing is missing.

**Distance quadruples and closed forms (Lemma 3.2).** The quadruples at
`A^L`, `C A^{L-2} C`, `C A^{L-1}`, `A^{L-1} C` and the middle windows are
`(0,2,1,1)`, `(2,0,1,1)`, `(1,1,0,2)`, `(1,1,2,0)`, `(1,3,2,2)`, giving
`+V, +V, -V, -V, +W` with `V = Phi_0 + Phi_2 - 2 Phi_1`,
`W = Phi_1 + Phi_3 - 2 Phi_2`. For `K_L = 0` (`L <= 24`),
`Phi_0 = 1 - beta_L`, `Phi_d = -beta_L 57^{-d}` (`d >= 1`),
`beta_L = (1121/1120)^L`, so `V = V0 = 1 - beta_L (56/57)^2` and
`W = -V1 = -beta_L (1/57)(56/57)^2`, matching the note. The all-window
maximum is `u_L max(V0,V1)` and the minimum its negative; the crossover
`V1 > V0` is exactly at `L = 21` (checked for `L = 2..24`), and
`V0 > 0` holds for `L <= 24` (`V0` changes sign between `L = 24` and
`L = 40`, consistent with the `39.66` crossover). The audit verifies the
all-window extrema both by `(D, alpha, gamma)` enumeration and by a
word-type brute force over `{A,C,other}^L` for `L = 2..8`, and the
tested formulas for `L = 2..24` and `L in {25,26,30,40,50,60}`.

**Table.** The Section 5 tested maxima are reproduced exactly for the
listed `L` (rounded to 6 decimals) and decrease monotonically for every
`L = 2..24` (the monotonicity claim is not tested by the packet
verifier; the audit verifier tests it). The starred all-window maxima at
`L = 21..24` are correct. The order-2 window names in Section 5 are
attained but not unique (`AACC` ties at `L = 4`; `CAGCA` ties `CATCA` at
`L = 5`); that is not an error, and `min = -max` holds exactly at both
`L`.

**Repair R-P1.** (J6) asserts two-run membership for `L >= 10`; it does
not assert non-membership below, so "only for `L >= 10`" was removed.
The cross-reference for the exact values now points to Section 5.

Verdict: **PASS with repairs**.

## 2. Item 2 - T2: the universal exponential bound

**Lemma 4.1 (ratio bound).** `(L-k)P_d(k) = sum_i (1-r_i)Q_i(k)` and
`(k+1)P_d(k+1) = sum_i r_i Q_i(k)` are exact by counting zero and one
coordinates of outcomes with `S_d = k`; `r_i = (1-r_i)/19` at match
positions and `r_i = 59(1-r_i)` at mismatch positions, and
`sum_{i mism}(1-r_i)Q_i(k) = E[#mismatches with X_i = 0; S_d = k]
<= d P_d(k)`. Hence the stated bound. The audit verifier checks
`19(k+1)N(k+1) <= (L-k+1121d)N(k)` in the integer scaled form for all
`L = 2..40`, `d <= L`, `k < L` (no counterexample).

**Lemma 4.2 (Chernoff).** Markov on `e^{-S_d/5}`, the product form, the
factor `r -> 1 - r(1-e^{-1/5})` decreasing in `r` with `r_i >= 1/20`, and
`e^{-1/5} <= 5/6` give `E[e^{-S_d/5}] <= (119/120)^L`; then
`(K_L+1)/5 - L ln(120/119) <= -L/3000 + 1/5` from
`ln(120/119) >= 1/120` and `K_L+1 <= L/25+1`. The audit verifier checks
`P_d(K+1) <= (119/120)^L` exactly for all `L = 2..120`, `d <= L`, and
the integer forms `600*120^{120} >= 1631*119^{120}` and
`(6/5)^5 <= 65/24`.

**Lemma 4.3 and the case split.** Case `d <= L/28`: the ratio is at most
`(L-k)/(1121(k+1)) + d/(k+1) <= 25/1121 + 25/28 <= 23/25`; the geometric
sum gives `(25/2) P_d(K+1)`, and `(25/2) e^{1/5} <= 100` together with
`e^{-L/3000} <= e^{-L/4000}` gives the bound. Case `d > L/28`: dropping
the truncation, `E[59^{-S_d}] = (1122/1180)^{L-d} 30^{-d}`; with the
three logarithm bounds the exponent is
`(L/25+1)(409/100) - (L-d)(63/1250) - 17d/5`, decreasing in `d`
(coefficient `63/1250 - 17/5 < 0`), so it is largest at `d = L/28`,
where it is `-9L/1400 + 409/100 <= ln 100 - L/4000` for `L >= 5000`. The
audit verifier checks the coefficient identity `-9/1400`, the case-1
rational inequalities, the logarithm bounds as integer powers, and
`409/100 < 30 <= 173*5000/28000`. The constants `100` (from `25/2` and
`e^{1/5} <= 8`), `200` (from `sum_v |p_g - p_S| <= 2`) and `1/4000` are
therefore correct, and `L >= 5000` is more than enough (`L >= 2400`
already gives the case-1 exponential comparison).

**Numerical test.** A full exact scan at the boundary `L = 5000` (where
the exponential factor is largest) over every `d = 0..L`, in the integer
scaled form `a_d = -T_d/(20^{L-d}60^d)` for `d >= 1` (cross-checked
against the direct `Phi_d/eta_L` at `L = 24`), gives
`max_d |a_d| <= 1/100` - far below `100 e^{-5/4} >= 200/7` - so no pair
or window breaks the bound. The scan is exact; the displayed `1/100` is
a deliberate understatement with a wide margin.

**Repair R-P2.** `|a_d| <= 1` does not follow from
`|phi_x(w)| <= e^{-gamma L}` and `eta_L >= e^{-gamma L}/59` (that gives
`|a_d| <= 59`). It follows from the sharper pointwise `|F| <= eta_L` of
(JC) Lemma 2.1, which is also the first line of the MU proof. The
parenthetical is corrected; the conclusion is unchanged.

Verdict: **PASS with repairs**.

## 3. Item 3 - T3: threshold comparison, regime, scope of the failure

**Quantities and regime.** The comparison uses the repaired chern
quantiles of R-CH-1: `s_H(n) = 3 eta_L sqrt(ln 64/n)`,
`s_B(n,T) = 3 eta_L sqrt(ln(64|T|)/n)` (tail `1/(32|T|)` under
`49n >= 24 + 4 bitlen(|T|)`), with `eta_L = (59/56)^L 59^{-(K_L+1)}`,
`B_L = 2L+12`, `n_L = ceil(4 C0 B_L^4(B_L+3))` and
`L_D(C0) = 163872*5040*1250^7 max(C0,1)`, exactly as in
[lemmaw-chern-506.md](lemmaw-chern-506.md) Section 2 and
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2. The threshold
`L_D` is the near note's sufficient form for (T-D) (`8*20484 = 163872`
is exact), and `L_D >= 5000`, `L_D >= 100` hold. The header condition
`G m'^4*3 <= n_L L` is *not* implied by `L >= L_D(C0)` for very small
`C0` (R-P13): at `m' = B_L` it is `C0 L(2L+15) >= 7.5*10^8`, which at
`L = L_D(C0)` needs `C0 >= 2.42*10^{-54}`; in general it holds for
`L >= max(L_D(C0), 27387/sqrt(C0))`. T3's own proof does not use the
header. The note does not mention (T-N); it also holds at `L >= L_D`
(`binom(L,9)` dwarfs `max(C0,1) L^6`), so the listed regime inputs are
the near note's, with the header threshold corrected above.

**The comparison.** `n_L <= 5121 max(C0,1) L^5` (exact grid arithmetic,
checked for `L = 10..400` and all `C0` of the grid), so
`s_H(n_L) >= 3 eta_L sqrt((33/8)/(5121 M L^5))`; `(UB)` gives
`Delta <= 200 eta_L e^{-L/4000}`; and
`200 e^{-L/4000} < 3 sqrt((33/8)/(5121 M L^5))` follows from
`e^{L/2000} > C_* M L^5` by squaring. The remaining chain
`L/2000 >= 1617/100 + ln M + 5 ln L` is verified by the audit as follows:
`f(L) = L/2000 - 5 ln L` is increasing for `L >= 10^6` and
`f(10^6) = 500 - 5 ln 10^6 >= 1617/100 + ln M` for `M <= 8*10^13`
(with `ln 10 <= 231/100` and `ln M` upper bounds), so the inequality holds
for every `L >= 10^6`, in particular for `L >= L_D`. Hence every tested
`Delta(w) < s_H(n_L) <= s_H(n_L) + s_B(n_L,|T|)`, at every fixed `C0`.
The audit verifier also checks a concrete instance at `L = 10^6`
(`200 e^{-L/4000} < 3 sqrt((33/8)/(5121 L^5))` via `e >= 2`).

**Repairs R-P3, R-P4.** The displayed constant
`C_* = 40000*5121*8/33` is `9 * 182080000/33 > 10^7`; the correct value is
`C_* = 182080000/33 = 40000*5121*8/297 <= 10^7`. The `ln L` bound
`ln L <= ln 10^6 + ln(1+ln M)` holds at `L = L0`, not for every
`L >= L0`; the note now applies it at `L0` and uses monotonicity of
`f` for `L >= L0`.

**What the failure does and does not rule out (R-P5, R-P6).** `(THREAD)`
is the sufficient form stated in chern Section 6 item 1, and it fails.
The note's sentence "no other choice of `ell_w` is certified" was wrong
in two ways: the roles of `s_H` and `s_B` were interchanged (completeness
at one coordinate needs `ell_w <= phi_g - s_H`; rejection of `S` needs
`ell_w >= phi_S + s_H`), and there *is* a weaker sufficient form: any
`ell_w` between `phi_S + t` and `phi_g - t` with
`x(t) = n t^2/(2 eta_L^2 + (40/59)eta_L t) >= ln 16` (each side has tail
`<= 1/16`), which needs only `t ~ 0.385 s_H` and hence
`Delta >~ 0.77 s_H` at large `n`. Since `Delta < s_H`, that form is not
excluded by T3. It is still far above what any pair can reach at the
claimed `L`: `(UB)` is `200 eta_L e^{-L/4000}`, which is
incomparably smaller than `s_H` at `L >= L_D`, but the note makes no
explicit comparison against the optimised threshold, so the honest
statement is the narrowed one now in the note: `(THREAD)` and the
`2 s_H` form fail; the optimised form is not decided. The `2 s_H` form
follows since `s_B >= s_H`.

**Repair R-P7 (completeness constant).** The DF0 check with
`ell_w = phi_g - s_B` at a single coordinate is complete with
probability `>= 29/32` (`1 - 1/16 - 1/32`), and rejects `S` at that
coordinate with probability `>= 29/32`. Jointly over `|T|` tested
coordinates the completeness bound is
`1 - |T| n_L e^{-L/1250} - 1/32 >= 27/32`, below `7/8`; it is `7/8` only
for `|T| <= m'/2` (e.g. the two-run candidate at `L >= 10`, or a single
coordinate). Section 6 now states this.

**Blind pairs (R-P8).** The note correctly says Blind pairs do not occur
at `B ~ L` (`h > 2^{L-2} > B_L`) and that at their own `B = h` the
far-average regime is vacuous (`n e^{-L/1250} >> 1` at the `N*` lower
bound). Its non-decision comparison, however, used (J5) (an *upper* bound
on `n`), which bounds the threshold from *below*; showing that `(UB)`
does not decide needs the opposite. Using the (J3) lower bound
`n >= C0 h^4/(20000 L)`, the threshold is at most
`3(sqrt(42/10) + sqrt(42/10 + (7/10)L)) sqrt(20000 L/(C0 h^4))`
(using `|T| <= m' <= h`), and `200 e^{-L/4000}` exceeds it by a factor
`~ h^2 e^{-L/4000} -> infinity`; the audit verifier checks this at
`L = 32`, `h = 2^{30}+1`, `C0 = 1`. The conclusion (non-decision) is
unchanged; the factor `h^{5/2}` became `h^2` and the import `(J5)` became
`(J3)`.

Verdict: **PASS with repairs**.

## 4. Item 4 - Scope

- O7 stays **OPEN** and Lemma W in general stays **OPEN** in the note,
  its ledger, and the O7 gap-map entry; E27 keeps its `OPEN` label; no
  other leaf is upgraded or downgraded. The audit changes nothing in the
  gap map's labels or tree (the gap-map verifier stays green).
- Blind pairs are labelled **open** at their own `B = h` and
  inapplicable at `B ~ L`; nothing is claimed for the existential pairs.
- Multi-coordinate threading and far-average anti-concentration are
  labelled **open** (chern Section 6 items 1--2), and the finite margins
  are explicitly labelled outside the Section 1.2 regime, with no Lemma
  W conclusion drawn from them.
- No general lower bound, no milestone completion, no runtime claim is
  made; the note says this repeatedly and the O7 entry repeats it. The
  `(THREAD)` failure is a statement about one sufficient criterion, and
  after R-P5/R-P6 the note no longer claims more.
- The order-2 pair is a single finite instance; the note says so and does
  not upgrade it.

Verdict: **PASS**.

## 5. Item 5 - The packet verifier

`python3 docs/research/verify_506_lemmaw_phi_margin.py` prints
`OK (789 exact checks)` in about 20 s. A census of its checks (instrumenting
`check`) shows mostly substantive loop checks: 299 `K_L = 0` closed
forms, 69+69 finite threshold comparisons, 23 each of the two-run
spectrum/tests/closed-form checks, 18 direct-enumeration cross-checks,
and the constant checks. Defects found:

- **Tautology.** Block [D] built `rec = {4: dt, 5: dt}` from the computed
  maxima and then checked `rec[L] == dt` - true by construction.
- **Weak check.** The `L = 5` all-window minimum was checked only as
  `dn < 0`, while the note claims the minima are negated (`dn == -da`).
- **Wrong endpoint.** Block [E] evaluated
  `L0v/2000 >= 1617/100 + lnM + 5 lnL0v` at an *upper* bound
  `L0v >= L0`; `f(L) = L/2000 - 5 ln L` is increasing, so this does not
  establish the inequality at `L0`.
- **Wrong direction.** Block [G]'s Blind non-decision check compared
  `(UB)` against a *lower* bound of the threshold (see R-P8).

These are repaired in place (R-P10): the tautology is replaced by a check
at the note's named window, the minimum check is `dn == -da` for both
`L`, the `L0` check is at `f(10^6)` (with monotonicity documented), and
the Blind check uses the threshold upper bound. The check count stays
`789`, and the repaired verifier reruns `OK (789 exact checks)`.

The audit's independent verifier
[verify_506_lemmaw_phi_margin_audit.py](verify_506_lemmaw_phi_margin_audit.py)
runs `OK (34256 exact audit checks)` in about 40 s: `Phi_d` by two
formulas, (ID) at `K >= 1`, the full alternating sum, the two-run
spectrum/tests/closed forms and table, the order-2 named windows, the
ratio bound, the Chernoff intermediate, the case-split constants, a full
`L = 5000` scan, the `C_*` and `L_D` chain, and the corrected Blind
non-decision bound.

Verdict: **PASS with repairs**.

## 6. Repairs

R-P1--R-P13 are listed in Section 9 of
[lemmaw-phi-margin-506.md](lemmaw-phi-margin-506.md) and applied there
(and R-P10 in its verifier). They are corrections of statements or of
check content, not of the main results: T1, T2 and the central
comparison of T3 stand as proved.

## 7. What remains open

O7 and Lemma W remain **OPEN**; E27 keeps its label. The margin at own
`B = h` for Blind pairs, the optimised single-coordinate threshold, the
necessary threading interval with negative margin, multi-coordinate
amplification and far-average anti-concentration all remain open. The
recommended next routes (multi-coordinate threading, far-average
anti-concentration) are stated as open in the note.

Overall for merge into `optimal-noisy`: **PASS with repairs R-P1--R-P13 (applied); nothing is upgraded, O7 stays OPEN**

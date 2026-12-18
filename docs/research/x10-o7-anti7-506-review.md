# X10 O7 anti7 audit: the uniform-in-`L` brackets and the divergence of the four-coordinate Berry-Esseen error reproduce exactly; the `T/100` step, the window, the table and Theorem 3's scope are repaired

Status: **independent audit; PASS with repairs R-O7A7-1--R-O7A7-14,
2026-12-18.** Session 50, 2026-12-18, branch
`research/506-s50-o7anti7audit-20261218`, based on
`origin/research/506-s50-o7anti7-20261218` at `57fa56ea` with
`origin/optimal-noisy` merged in. It audits
[x10-o7-anti7-506.md](x10-o7-anti7-506.md) (packet verifier
[verify_506_x10_o7_anti7.py](verify_506_x10_o7_anti7.py), `377` exact
checks) at the scale of its own claims. It does **not** settle `(6.1)` for
any `L`, does not prove Lemma W, does not close O7 (O7 stays **OPEN**, E27
keeps its label), proves no general lower bound and claims no milestone
completion. Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); the box
normal form LLT-1, the Hellinger criterion LLT-2 and the per-read law LLT-3
in [lemmaw-llt-506.md](lemmaw-llt-506.md); the coefficient saddle and
`(6.1*)` in [lemmaw-saddle-506.md](lemmaw-saddle-506.md); the exact support
J1 and the product-law obstruction J2 in [x10-o7-joint-506.md](x10-o7-joint-506.md);
the band reduction A3 and the marginal obstruction A4 in
[x10-o7-anti-506.md](x10-o7-anti-506.md); `(H-cov)` and M1--M5 in
[lemmaw-multi-506.md](lemmaw-multi-506.md); `B_L`, `n_L` in
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2.

Companion verifier of this audit:
[verify_506_x10_o7_anti7_audit.py](verify_506_x10_o7_anti7_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; no code shared with the packet verifier or
with any other 506 verifier; `OK (560 exact checks)` in about 200 s idle and 516 s under host
load, peak RSS 105 MB; `--only=BLOCKS` runs a subset of the ten blocks).

Labels: **proved here**, **imported audited**, **imported standard**,
**verified finite**, **evidence**, **open**.

## 0. Verdicts

AUDIT-STATUS: <<item 1 **PASS with repairs** (Lemmas 2.1-2.3 re-derived line by line and checked by direct start counting for L = 2..12, both truths, all four window types; the profile formulas, the difference (1,-2,1,0)/m resp. (-1,2,-1,0)/m, the T_L G_d structure with G_0 = 1 and the (SD) collapse are correct; R-O7A7-1: the S-profile of w_2 was displayed without its leading 0 - it is (0,4,12,2L-4)/m; R-O7A7-2: B(k) is used in Lemma 2.2 without a definition; the finite-verification claim for (SD) is repaired as R-O7A7-14); item 2 **PASS with repairs** (Lemma 3.1 correct after R-O7A7-3: the denominator step is L/25-3, not L/25-2, and 25/(19(1-75/L)) <= 27/20 holds for L >= 2960; Lemma 3.2 correct; Lemma 3.3 brackets correct, G_1 in [0.8037,0.8075] at the samples, G_2 in [0.6449,0.6490], G_3 in [0.5165,0.5193]; Lemma 3.4 correct; Lemma 3.5's variance brackets T/8 <= Var <= 11T/10 and |s_i-1| <= 2/(5L) are correct, but its ratio proof used the false line |t_0-2t_1+t_2| <= T/100 - R-O7A7-4: the exact closed form gives 0.0341 T at L = 5000 and <= 0.0386 T for all L >= 5000, so T/25 suffices and the conclusion is unchanged; R-O7A7-7: p_S(1) != p_g(1); Lemma 3.6 is correct after R-O7A7-5 (same T/100 defect, G_2 <= 2/3 proved); R-O7A7-6: the display constant is 0.1768, not 0.1767; Lemma 3.7 correct: rho_1 >= 1/(25 sqrt T_L)); item 3 **PASS with repairs** (Theorem 2's chain is correct: 2 C_1 rho_1/sqrt(n) >= (2*0.4748/25)/sqrt(T n) >= (1/27)/sqrt(T n), T n <= 5121 L^5 e^{1-L/888}, and at L = 80000 sqrt(T n) <= 6.5e-6 <= 0.296, with L^{5/2} e^{-L/1776} decreasing for L > 4440; R-O7A7-8: the step Phi(q s_i - d_i)^2 - E <= 9/16 - 1/8 needs q s_i - d_i <= q, which is false in general; the correct bound is 9/16 + 0.41/L - E and the union bound is -1/8 + 0.82/L < 0 < 1/8, so the conclusion stands; the section 4 table reproduces row by row after R-O7A7-11: three |d_i| entries were not the rounding of the certified value (848 -> 847, 1.40 -> 1.41, 0.0076 -> 0.0075) and the column headed x_L is m x_L = a_0-2a_1+a_2); item 4 **PASS with repairs** (Theorem 3.1's obstruction is correctly restricted to the truth S_L at w = A^L: Lemma 3.7 uses only p_S and P_1, so it holds for every g with A^L in T(g); it rules out the anti6 four-coordinate union-bound chain, not (6.1) itself - R-O7A7-9 narrows Theorem 3's "every certificate that compares with a Gaussian comparison law", which overclaimed; (6.1) at the pair stays OPEN for L > 600); item 5 **PASS** (every change of Section 6 checked; no merged claim on origin/optimal-noisy relies on the chain being uniform in L - the only places where uniform-in-L appears are the recommendation of anti6 Section 8(i) and its repetition in the anti6 review's recommended next packet, both hypothetical and both now superseded by Theorem 2; anti6 Theorem A at L = 465 is untouched, its error lower bound there being 2.8e-9; the ranges [4,464], 465, [466,600] are unchanged); item 6 **PASS with repairs** (the bounded-window claim is correct in kind but its upper end was wrong - R-O7A7-10: |d_i| <= 1/10 from L = 26000 (0.0669; not at 25000, 0.1117) and E_lb <= 1/8 at L = 50500 (0.1241) but not at 52000 (0.2705), so the window is roughly [2.5e4, 5.1e4], not [2.8e4, 4.6e4]; the |d_i| <= 1/10 at 30000 and the leading errors 1.6e-2 at 40000, 4.4e-2 at 42000, 0.20 at 45000 and 2.7 at 50000 are exact; the compound Poisson heuristic is correctly labelled conjectured and R-O7A7-13 adds that label in Section 0(ii); (6.1) is stated OPEN for L > 600); item 7 **PASS** (O7 OPEN, E27 keeps its label, no leaf upgraded, milestone 2 not claimed complete, no claim removed by an earlier audit reintroduced - the repaired atom form 59^{K+1-k}, the box normal form, the Hellinger product identity and the two-coordinate non-equivalence are all used only in their audited forms); item 8 **PASS with repairs** (the packet verifier reruns OK (377 exact checks) in 108-269 s at 24 MB and its claims are tested at their stated strength overall: real mutations of the profile count, the 27/20 ratio, the variance ceiling and K_L+1 are killed, while only weakened predicates survive - the endpoint chain has a very large margin (sqrt(T n) ~ 5e-8 against the displayed 0.296) and the D0 check uses 0.001126, weaker than the needed 1/888; R-O7A7-12: the note said 372 checks in about 80 s at 23 MB in three places; the |Q| <= T/100 claim it verified was false and is repaired; the (SD) identity is checked by the audit verifier, not by the packet verifier as the note said (R-O7A7-14)); overall all eight items **PASS with repairs** (R-O7A7-1--R-O7A7-14; O7 remains OPEN)>>

| # | Claim | Verdict |
|---|---|---|
| 1 | Section 2: Lemmas 2.1--2.3 (profiles, `T_L G_d`, `R`/`h` coefficients) | **PASS with repairs** (R-O7A7-1, R-O7A7-2, R-O7A7-14) |
| 2 | Section 3: Lemmas 3.1--3.7 and Theorem 1, `L >= 5000` | **PASS with repairs** (R-O7A7-3--R-O7A7-7) |
| 3 | Theorem 2 (Section 4) and the table | **PASS with repairs** (R-O7A7-8, R-O7A7-11) |
| 4 | Theorem 3 / Theorem 3.1 (uniform in the candidate) | **PASS with repairs** (R-O7A7-9) |
| 5 | Section 6: merged O7/E27 statements | **PASS** |
| 6 | Computed/certified/conjectured claims, labelled at their strength | **PASS with repairs** (R-O7A7-10, R-O7A7-13, plus R-O7A7-11, R-O7A7-12) |
| 7 | Scope: O7, E27, milestone 2, no reintroduced claim | **PASS** |
| 8 | The packet verifier: rerun, strength, mutations | **PASS with repairs** (R-O7A7-12, R-O7A7-14) |

The note has no verdict table of its own (it is a research note); the rows
checked are the theorem displays of Section 0, the table and window
paragraph of Section 4, the block list of Section 7 and the claim list of
Section 6.

## 1. Target, inputs and method

I did not write the target. I read the scope lock, the O7 and E27 entries of
the gap map, the target note and its verifier, and the earlier `x10-o7-*`
notes and reviews it cites, with their repairs in force (R-O7A5-1--6,
R-O7A6-1--6, R-O7A2-1--9, R-O7A3-1--5, R-A1--A5, R-V1--V4, R-J1--J4 for the
`x10-o7-*` family; R-LLT-1--7, R-CH-1--9, R-MU-1--9, R-SAD-1--8,
R-AUD1--7, R-NEAR-1--6 for JLLT, JC, JMU, JSAD, JMULTI, JNEAR), and the
audited imports the note uses: (JLLT) LLT-1--3 of
[lemmaw-llt-506.md](lemmaw-llt-506.md), (JC) Lemma 2.1/CHERN-1 of
[lemmaw-chern-506.md](lemmaw-chern-506.md), (JMU) Theorem 2.5 of
[lemmaw-mu-506.md](lemmaw-mu-506.md), (JSAD) Theorem S2/Corollary S4 of
[lemmaw-saddle-506.md](lemmaw-saddle-506.md), (JA5) the repaired Theorem 1 of
[x10-o7-anti5-506.md](x10-o7-anti5-506.md), (JA6) Theorems A/B of
[x10-o7-anti6-506.md](x10-o7-anti6-506.md), and (JNEAR)
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2.

I re-derived the theorems by hand and wrote an independent exact verifier
with a different internal route from the packet: the per-read atoms are
integer tail sums over the exact binomial coefficients of
`(19+z)^(L-d) (1+59z)^d` (the packet keeps one `Fraction` per series term),
the profiles are direct start scans for both truths at every small `L`
(the packet checks formulas against a fixed table at `L = 4..12`), `G_d`
comes from my own polynomial recurrence for `R^d` (the packet sums its own
power series), logarithms are plain `Fraction` interval arithmetic on the
atanh series with outward rounding to a fixed grid (the packet uses
fixed-point scaling), `e^{-x}` upper bounds are reciprocal Taylor sums, and
the note's table is checked value by value with an exact significant-digit
rounding rule. No line of the packet verifier is imported or copied.

## 2. Item 1: Section 2, Lemmas 2.1--2.3 (PASS with repairs)

**Lemma 2.1 (window profiles).** Re-derived for each of the four window
types and checked by direct start counting at `L = 2..12` for both truths
(my block [A]). The formulas `(12,2L)/m`, `(13,2L-2,1)/m`,
`(4,12,2L-4)/m`, `(1,2,13,2L-4)/m`, `(2,12,2L-2)/m`, `(1,14,2L-3)/m` are
correct and `p_g - p_S` is exactly `(1,-2,1,0)/m` at `w_1, w_2` and
`(-1,2,-1,0)/m` at `w_3, w_4`. The count in the proof ("`12` in `m`-units"
for `S = A^{L+5}C` against `A^L`) is right: six windows of the doubled
`h`-cycle at `d = 0` and `L` at `d = 1`.

- **R-O7A7-1.** The `S`-profile of `w_2 = C A^{L-2} C` is displayed
  `(4, 12, 2L-4)/m`, but the `d = 0` entry is `0` (at `L = 4`: `{1: 2,
  2: 6, 3: 2}` over `h = 10`, i.e. `(0,4,12,4)` in `m = 20` units). The other
  windows list every entry, so the omission is a display slip; it is
  corrected in the note.

**Lemma 2.2 (`T_L G_d` structure).** `P_d = P_0 R^d` is LLT-3's operator
identity and `P_0 = Bin(L,1/20)`, so `P_d(K+1) = T_L G_d` with
`G_d = sum_j [R^d]_j B(K+1-j)/B(K+1)`. Verified exactly at `L = 465, 5000,
30000` (my `G_d` series equals `P_d(K+1)/T_L` to all computed digits). The
`(SD)` collapse `t_0-2t_1+t_2 = (56^2/9) sum h_j B(K+1-j)` is correct and my
block [D] verifies the identity exactly at every `L in CHECK_L`.

- **R-O7A7-2.** `B(k)` is used in Lemma 2.2 but never defined. It is
  `B(k) = binom(L,k) 19^{L-k} = 20^L P_0(k)`; added in the note.

**Lemma 2.3 (`R` and `h` coefficients).** The coefficients
`r_0 = 1/57`, `r_j = (1120/57)(-1)^{j-1} 19^{-j}` are correct (my own
recurrence reproduces them), and the bounds
`|[R^d]_j| <= 20^d (j+d)^d 19^{-j}`, `|h_j| <= 2j 19^{-j}` follow as
displayed. The `h` bound is crude (`h_j ~ (j+1) 19^{-j}`) but valid.

- **R-O7A7-14.** The note says "(Verified finite: the identity
  `Q(K+1) = t_0-2t_1+t_2` is checked exactly at every `L` in `CHECK_L` in
  the verifier's [E] block.)" The packet verifier's [E] block checks
  `|a_0-2a_1+a_2| <= T/8` and the pins, but not that identity. My audit
  verifier checks it (block [D]); the note now attributes it there.

## 3. Item 2: Section 3, Lemmas 3.1--3.7 and Theorem 1 (PASS with repairs)

All seven lemmas were re-derived. The exact values in brackets are from my
verifier (samples `L = 465, 5000, 8000, 30000, 80000`; `L >= L_0 = 5000`
throughout).

**Lemma 3.1 (consecutive ratios).** Correct: `Term_i(k+1)/Term_i(k) =
(L-d-k+i)/(19(k+1-i))`, monotone bounds, `27/20`.

- **R-O7A7-3.** The step `k+1-d >= L/25 - 2` is not justified: only
  `K >= L/25 - 1` is guaranteed, so `k+1-d >= K+1-3 >= L/25 - 3`. The
  resulting bound is `25/(19(1-75/L)) <= 27/20`, which holds for
  `L >= 2960` (checked: `500 <= 513 - 38475/L` iff `L >= 2959.6`). The
  conclusion is unchanged; the verifier checks the true termwise inequality
  for every `k >= K_L` at the sampled `L`.

**Lemma 3.2 (alternating corrections).** Correct: with `r = 27/20`,
`(r/59)/(1-r/59) = 0.02342 <= 1/42` and `(r/59^2)/(1-r/59^2) = 3.88e-4 <=
1/2500`.

**Lemma 3.3 (`G_d` brackets).** Correct. Exact at the samples `L = 5000, 8000, 12345, 30000, 80000`:
`G_1 in [0.8037, 0.8075]`, `G_2 in [0.6449, 0.6490]`, `G_3 in [0.5165, 0.5193]`;
all inside `[3/4,9/10]`, `[2/5,9/10]`. The
factor bound `19(L/25+1)/(24L/25-1) <= 4/5` holds for `L >= 2475`.

**Lemma 3.4 (`T_L`).** Correct: `D(1/25||1/20) = 0.0011267... > 1/888 =
0.0011261...` (margin 5.8e-7), `|dD/dp| <= ln(29/19) < 1` on
`[1/30,1/20]`, and `|p-1/25| <= 1/L`. The two conclusions
`T_L <= exp(-L D(...))` and `T_L <= exp(1-L/888)` both reproduce.

**Lemma 3.5 (variance and ratio).** The conclusions
`T_L/8 <= Var_x/eta_L^2 <= (11/10) T_L` and `|s_i-1| <= 2/(5L)` hold at
every sample (e.g. `Var_S(w_1)/T = 0.8079` at `L = 5000`; `|s_i-1| <=
9.1e-7`, against `2/(5L) = 8e-5`). The upper and lower variance arguments
are correct. The ratio argument has a false line:

- **R-O7A7-4.** `|t_0-2t_1+t_2| <= T/100` is false. With
  `Q = t_0-2t_1+t_2`, `j = K+1`,
  `Q/T_L = (56^2/9)/(361 L(L-1)) ((L-20j)^2 - L - 360j)`
  (derived from the coefficient `[z^(K+1)]` of `(19+z)^(L-2) (1-z)^2` and verified exactly at
  `465, 5000, 20000, 30000, 50000, 80000`; it is `0.0341 T_L` at
  `L = 5000`). Since `0 <= L-20j <= L/5`, the bracket is at most
  `L^2/25`, hence `Q/T_L <= (3136/9)/(361*25) L/(L-1) < 1/25` for
  `L >= 5000`, and `Q >= 0` for `L >= 586`. So `T/25` is a valid
  replacement and the chain still gives `|s_i-1| <= 2/(5L)`.
- **R-O7A7-7.** `p_S(1) = p_g(1) = (2L-2)/(2L+12)` is false: `p_S(1) =
  2L/m` and `p_g(1) = (2L-2)/m`; both are `>= 1/2`, which is all the
  argument uses.

**Lemma 3.6 (standardised means).** The conclusion
`|d_i| <= sqrt(n_L T_L)/(2 sqrt2 B_L)` holds at every sample (it is very
loose there: `1.4e-14` against `0.1768 sqrt(Tn)/L` at `L = 80000`).

- **R-O7A7-5.** The proof uses the same false `T/100` (via `H_h`). With
  `|Q| <= T_L/25` and `G_2 <= 2/3` (`P_2(K+1) = sum_j binom(2,j)
  (59/60)^j (1/60)^{2-j} Pr[Bin(L-2,K+1-j)]`; each ratio against `T_L` is
  at most `1.108`, `0.853`, `0.644`, so `G_2 <= 0.651`), the chain is
  `|a_0-2a_1+a_2| <= T_L(1/25 + (1/42)(1+2(9/10)+2/3)) <= 0.1226 T_L <=
  T_L/8`. The conclusion is unchanged.

- **R-O7A7-6.** `1/(2 sqrt2) / 2 = 0.17677...`, so the display `= 0.1767...`
  is too small; it is `<= 0.1768`.

**Lemma 3.7 (third moment).** Correct: `P_S(K+1) >= p_S(1) P_1(K+1) >=
(1/2)(3/4)T_L`, `|(-1)^{K+1} - phi_S/eta_L| >= 1 - 1/2`, so
`E|X_1|^3 >= (3/64) T_L`, and with `sigma_1^2 <= (11/10)T_L`,
`rho_1 >= (3/64)/(11/10)^{3/2}/sqrt(T_L) >= (3/64)(6/7)/sqrt(T_L) >=
1/(25 sqrt(T_L))` (since `(7/6)^2 = 49/36 >= 1331/1000 = (11/10)^3` and
`18/448 >= 1/25`). My block [E] checks the two rational steps and the
chain at every sample.

**Theorem 1 (all seven parts).** `(i)`--`(iv)` and `(vii)` are as above;
`(v)`, `(vi)` after the repairs. The statement is correct for
`L >= 5000` (with `K_L >= 200`).

## 4. Item 3: Theorem 2 (PASS with repairs)

**The chain.** `2 C_1 rho_1/sqrt(n_L) >= (2*0.4748/25)/sqrt(T_L n_L) =
0.037984/sqrt(T_L n_L) >= (1/27)/sqrt(T_L n_L)` is correct, and it is
uniform in the candidate `g` because `rho_1` is a functional of the truth
`S_L` at `w = A^L` only. `T_L n_L <= 5121 L^5 e^{1-L/888}` is correct
(Lemma 3.4 and (JNEAR) with `C0 = 1`). At `L = 80000`:
`sqrt(5121 e) L^{5/2} e^{-L/1776} <= 0.296` is true but extremely loose: it
is `<= 6.5e-6` (my block [F]). `L^{5/2} e^{-L/1776}` is decreasing for
`L > 4440`. So `E(L) >= (1/27)/sqrt(T_L n_L) >= 1/8` for every
`L >= 80000` is correct, and my block [G] confirms `E_lb = 727` at
`L = 80000` with the lower-bound `rho_1`.

- **R-O7A7-8.** The sentence "each pairwise bound is at most
  `Phi(q s_i - d_i)^2 - E <= 9/16 - 1/8 = 7/16`" needs
  `q s_i - d_i <= q`, which is not established (and false when
  `s_i > 1`). What holds is `q s_i - d_i <= q + 0.27/L` (Theorem 1(v),
  (vi): `q(s_i-1) <= 0.6745*2/(5L)`, `|d_i| <= 1/L^2` at `L >= 80000`),
  giving `Phi(q+0.27/L)^2 <= 9/16 + 0.41/L` and a union bound
  `<= -1/8 + 0.82/L < 0 < 1/8` for `L >= 80000`. The conclusion is
  unchanged.

**The table (Section 4).** Recomputed row by row with my own exact code
(block [G]). After the repairs every entry is the correct rounding of the
certified value except that the column headed `x_L` is `m x_L`:

- **R-O7A7-11.** `|d_1|` at `L = 5000` is `847.475...`, displayed `848`;
  `|d_2|` at `20000` is `1.40524...`, displayed `1.40`; `|d_3|` at `30000`
  is `0.00754996...`, displayed `0.0076`. The other entries reproduce
  (including `L = 465`: `0.989, 1.284, 1.112` and `E_lb = 2.8e-9`, which is
  anti6's row with the sign convention of the note). The column
  `x_L` contains `a_0-2a_1+a_2 = m x_L` (e.g. `-3.711e-6` at `465`), not
  `x_L = 3.94e-9`; it is relabelled `m x_L`.

The note's `|d_i|` uses `n_L = 4 B_L^4 (B_L+3)` (`C0 = 1`) and the exact
`Var_S`, as anti6; the `L = 465` row matches the audited anti6 pins.

## 5. Item 4: Theorem 3 / Theorem 3.1 (PASS with repairs)

**What Theorem 3.1 proves.** Lemma 3.7's chain uses `p_S(1)`, `P_1(K+1)`
and `Var_S` at `w_1 = A^L`, and Theorem 2's error term is
`2 C_1 rho_1/sqrt(n_L)` with the S-side moments; `T(g)` enters only through
`A^L in T(g)`. So the statement holds for every candidate `g` with
`L <= |g| <= U` and `A^L in T(g)`, and it is not special to `g_L`. This is
correct as stated, including the remark that for `A^L not in T(g)` nothing
is asserted.

**What it rules out.** It rules out the anti6 four-coordinate chain (the
union bound of two pairwise Gaussian comparisons at `w_1..w_4`) certifying
a `(7/8,1/8)` witness for `L >= 80000`; it does **not** rule out `(6.1)`
itself - `(6.1)` at the pair is verified true on `[4,464] u [466,600]` and
refuted at `465`, and stays **OPEN** for `L > 600`. My block [G] confirms
`T n -> 0` and `E_lb` huge at `80000`, and the earlier rows confirm the
positive range.

- **R-O7A7-9.** Theorem 3 in Section 0 says "every certificate that
  compares the far-average vector `A` at the window `A^L` with a Gaussian
  comparison law ... can neither be made uniform in `L` nor be repaired by
  changing the pair", which overclaims: a Gaussian comparison not of this
  union-bound form, or a pair with `A^L not in T(g)`, is not covered (the
  note's own Theorem 3.1 says so). Narrowed in the note.

## 6. Item 5: Section 6, the audited O7/E27 statements (PASS)

Each change in the note's Section 6 is checked:

- **No merged claim is wrong.** I searched every merged `*-506.md` note
  for reliance on a uniform-in-`L` four-coordinate chain. The only
  occurrences of the idea are the *recommendation* of anti6 Section 8(i)
  ("a uniform-in-`L` version of the four-coordinate bound ... could prove no
  `k`-coordinate witness for all large `L`") and its repetition in the
  recommended next packet of [x10-o7-anti6-506-review.md](x10-o7-anti6-506-review.md).
  Both are hypothetical, neither is a theorem, and both are now superseded
  (the specific bound cannot be uniform). No merged theorem states or needs
  uniformity in `L`.
- **anti6 Theorem A at `L = 465`.** Untouched: the error lower bound of
  Theorem 2 at `L = 465` is `2.8e-9` (my block [G]), so the certified
  `0.2028 > 1/8` stands.
- **Range claims.** `[4,464]`, `465`, `[466,600]` are unchanged and
  correctly described (the audited sweep of anti2/anti3 covers them).
- **Corollary S4.** Unchanged and not used here, as stated.
- **O7 and E27.** O7 stays **OPEN** (the entry is updated with a pointer and
  an AUDIT-STATUS), E27 keeps `LABEL: OPEN`.
- **The note's Section 5 proposal** to replace O7's slice line is a
  proposal, labelled as such, and does not change the entry.

## 7. Item 6: claims labelled computed, certified or conjectured (PASS with repairs)

- **The bounded window (roughly `[2.8e4, 4.6e4]`).** Correct in kind,
  wrong at its upper end.

  - **R-O7A7-10.** With `|d_i| <= 1/10` and `E_lb <= 1/8` as the note's own
    criteria: `|d_i| = 0.1117` at `25000` (fails), `0.0669` at `26000`
    (holds); `E_lb = 0.1241` at `50500` (holds) and `0.2705` at `52000`
    (fails). The window is roughly `[2.5e4, 5.1e4]`, and the note's own
    table row `L = 50000` has `E_lb = 0.096 <= 1/8`, contradicting the
    stated `4.6e4`.
- **`|d_i| <= 1/10` at `L = 30000`.** Exact: `max |d_i| = 0.00843` (my
  block [G]). Correct.
- **The leading error `2.7` at `L = 50000`** (and `1.6e-2` at `40000`,
  `4.4e-2` at `42000`, `0.20` at `45000`). Recomputed from the exact
  third moment in integer arithmetic (my block [H]): all four displays are
  the correct two-digit roundings. Correct.
- **The compound Poisson heuristic.** Correctly labelled
  **conjectured** in Section 5 ("expected by a wide margin", "not proved"):
  the exact intensity ratios at `L = 60000` are `|p_g(j)/p_S(j)-1| <=
  1/100` for `j = 0..3` (my block [H]), which is the exact input; the
  max-type comparison itself is not proved.
  - **R-O7A7-13.** Section 0(ii) stated "the correct comparison law is a
    compound Poisson/max-type law" without the conjectured label; it now
    carries it.
- **`(6.1)` OPEN for `L > 600`.** Correctly stated (Section 0, Section 5,
  Section 6, ledger).
- **The failed-approaches list (Section 8).** All five are real: the
  uniform four-coordinate bound fails by Theorem 2; the Hellinger/TV
  certificate is closed at `L >= 10^5` (Corollary S4, R-O7A6-6);
  the two-coordinate reduction is only sufficient (R-O7A5-1);
  `Gap >= 3/4 => (6.1)` is not used (R-SAD-6); exact enumeration is `3^L`
  (J1).

## 8. Item 7: scope (PASS)

- O7 stays **OPEN**; the E27 entry keeps `LABEL: OPEN` and its
  AUDIT-STATUS; Lemma W is untouched; no leaf is upgraded or downgraded;
  milestone 2 is not claimed complete.
- No claim removed by an earlier audit is reintroduced: the atom form
  `59^{K_L+1-k}` (R-LLT-3), the box normal form at its scope (LLT-1), the
  Hellinger product identity (R-J5), the two-coordinate non-equivalence
  (R-O7A5-1), `Gap >= 3/4` (R-SAD-6) and the `L >= 10^5` scope of
  Corollary S4 (R-O7A6-6) are all used only in their audited forms.
- Exactly `epsilon = 1/20`, no other noise rate, no Lean, no
  `sorry`/`axiom`.

## 9. Item 8: the packet verifier (PASS with repairs)

`python3 docs/research/verify_506_x10_o7_anti7.py` reruns
`OK (377 exact checks)` in 108 s on an idle host and 269 s under load, at
24 MB peak RSS (the note said 372 checks, 80 s, 23 MB: R-O7A7-12).

**What it checks well.** The pins are real exact-rational identities: the
profiles at `L = 4..12` for both truths (block [A]), the `D(.)` brackets
and `ln T_L <= -L D_low` ([C]), the `G_d` brackets with a tail bound ([D]),
`a_d`/`m_d` brackets, the variance brackets and `s_i` ([E]), the `L = 465`
pins against anti6 ([E]), the rational chain and the endpoint ([F]), and
the sparse intensity ratios ([H]). Its [G] mutation pairs are all genuine
before/after parameter changes (unlike anti6's R-O7A6-4):
`a_0(1+1/1000)`, `Var_g/2`, `G_1 + [R_1]_1 down_1`, `(a_0-2a_1+a_2)+T/10`
and `(8/7)^2` each break a named check.

**Mutations of the verifier itself** (my runs; the mutant must fail):

| mutation | result |
|---|---|
| `w3_g = (1,14,2L-3)` -> `(1,14,2L-2)` | killed ([A]) |
| termwise ratio `27/20` -> `21/20` | killed ([B]) |
| variance ceiling `(11/10)T` -> `T/2` | killed ([E]) |
| `k1(L) = L//25+1` -> `L//25` | killed ([E] pins) |
| endpoint error `>= 1/8` -> `>= 1/4` | survives (the chain gives `sqrt(Tn) <= 6.5e-6`, so it proves far more than `1/4`) |
| `ln T <= -L D_lo` -> `<= -L D_lo/2` | survives (a weakened predicate is trivially true) |

The two survivors only show slack, not a defect: the endpoint check is
very loose, and a weakened check cannot be killed by design.

**Coverage remarks (not repairs).**

- `C[D0]` checks `D(1/25||1/20) >= 0.001126`, which is weaker than the
  `>= 1/888` the proof needs (`1/888 = 0.0011261...`). My verifier checks
  the needed form.
- The `T_L <= exp(1-L/888)` form of Lemma 3.4 is not checked (only the
  `D` form); it follows from the checked form and `D >= 1/888 - 1/L`, and
  my verifier checks it.
- The (SD) identity is not checked in the packet verifier (R-O7A7-14).
- The `e^{-L/888}` and `0.296` constants are loose by factors `> 10^5`;
  the conclusion has a huge margin.

- **R-O7A7-12.** The note's `372 exact checks`, `about 80 s` and `23 MB`
  are corrected to `377`, `about 110 s` and `24 MB` in the three places
  (the gap-map entry already said 377).

## 10. Repairs applied

In [x10-o7-anti7-506.md](x10-o7-anti7-506.md) (Section 9 records them):

- **R-O7A7-1** (Lemma 2.1): `w_2`/`S` profile `(0,4,12,2L-4)/m`.
- **R-O7A7-2** (Lemma 2.2): `B(k) = binom(L,k)19^{L-k}` defined.
- **R-O7A7-3** (Lemma 3.1): `L/25 - 3` and `1-75/L`; valid for `L >= 2960`.
- **R-O7A7-4** (Lemma 3.5): `|t_0-2t_1+t_2| <= T/25` (exact closed form),
  not `T/100`; `T/24`, `T/23` downstream; conclusion unchanged.
- **R-O7A7-5** (Lemma 3.6): same repair, with `G_2 <= 2/3`.
- **R-O7A7-6** (Theorem 1(vi)): `<= 0.1768`, not `= 0.1767`.
- **R-O7A7-7** (Lemma 3.5): `p_S(1) = 2L/m != p_g(1) = (2L-2)/m`.
- **R-O7A7-8** (Theorem 2): the `9/16` step needs the `0.27/L` correction.
- **R-O7A7-9** (Theorem 3): narrowed to the anti6 four-coordinate chain at
  `A^L`.
- **R-O7A7-10** (Section 4): window `[2.5e4, 5.1e4]`, not `[2.8e4, 4.6e4]`.
- **R-O7A7-11** (Section 4 table): `848 -> 847`, `1.40 -> 1.41`,
  `0.0076 -> 0.0075`; `x_L` column relabelled `m x_L`.
- **R-O7A7-12** (Section 0/7/8): `377` checks, `110 s`, `24 MB`.
- **R-O7A7-13** (Section 0(ii)): the compound Poisson comparison is
  labelled conjectured.
- **R-O7A7-14** (Lemma 2.2): the (SD) identity is checked by the audit
  verifier, not by the packet verifier.

No O7 status, label or imported theorem changed. Lemma W and O7 stay
**OPEN**; E27 keeps its label.

## 11. Ledger

**Question.** Are the anti7 note's closed forms in `L` (Section 2), its
uniform brackets for `L >= 5000` (Section 3), its Theorem 2 (the
Berry-Esseen error `>= 1/8` for every `L >= 80000`), its Theorem 3/3.1
(uniform in the candidate), its Section 6 changes, its computed/certified/
conjectured labels and its verifier correct and honestly scoped?

**Result.** Yes with the repairs above. Independently reproduced: the
window profiles at `L = 2..12`; `G_d` and the `(SD)` identity; the
brackets `T_L <= e^{1-L/888}`, `3/4 <= G_1 <= 9/10`, `2/5 <= G_d <= 9/10`,
`T/8 <= Var <= 11T/10`, `|s_i-1| <= 2/(5L)`, `rho_1 >= 1/(25 sqrt T_L)`;
the error lower bound `>= (1/27)/sqrt(T_L n_L) >= 1/8` for `L >= 80000`
(with `E_lb = 727` at `80000`); and the whole Section 4 table after three
display corrections. The one false inequality used in proofs is
`|t_0-2t_1+t_2| <= T/100`; the exact closed form gives `<= T/25`, and both
affected lemmas keep their conclusions. The window, the table and
Theorem 3's wording are repaired. O7 stays **OPEN**; E27 keeps its label;
`(6.1)` for `L > 600` stays open.

**Epistemic class.** Independent audit of a research note: exact finite
recomputation plus re-derived proofs. The audit promotes no label of the
target.

**Assumptions.** The scope lock; exactly `epsilon = 1/20`; the two-run
pair `S_L = A^{L+5}C`, `g_L = A^{L+12}C A^{L-2}C`; `B_L = 2L+12`, `n_L`
with `C0 = 1`; `L >= 5000` for the uniform lemmas and `L >= 80000` for the
lower bound; the audited imports at their scopes.

**Evidence.** [verify_506_x10_o7_anti7_audit.py](verify_506_x10_o7_anti7_audit.py)
(`OK (560 exact checks)`, 197-516 s depending on host load, 105 MB, no shared code), the packet
verifier rerun (`OK (377 exact checks)`), the mutation runs of Section 9,
and the repairs of Section 10.

**Failed approaches.** None of the audit's own computations failed except
three defects in its first drafts (an inverted `D` term, a wrong power step
in the atanh recurrence, and an `R^d` coefficient overwritten before use),
each fixed and re-checked. In the target: the `T/100` bound is false; the
window's upper end is wrong; Theorem 3 overstates its scope; the packet
verifier's endpoint chain is very loose.

**Recommended next packet.** As the note's Section 5: the sparse-regime
max-type comparison (a coupling of the compound Poisson intensities),
which is the remaining route to decide `(6.1)` at the pair for large `L`
in the expected negative direction; and the width-`L` spectrum statistic
route whose signal is `sqrt(n/L)`.

**Branch and commit.** `research/506-s50-o7anti7audit-20261218`, based on
`origin/research/506-s50-o7anti7-20261218` at `57fa56ea` with
`origin/optimal-noisy` merged; this review, the audit verifier, the note
repairs and the O7 gap-map AUDIT-STATUS are committed there (signed). Not
merged into `optimal-noisy` or `main` by this packet.

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-O7A7-1--R-O7A7-14; O7 remains OPEN)

# Independent audit of the O4 law8 note: the diagonal reduction, the certified stream and the retired Fisher route (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs R-X8-1-R-X8-6 (applied on
this audit branch, Section 9 of the note); the repaired note is not
re-audited.** No general lower bound; no milestone completion;
`(Info-Upper)` stays a **conjecture** and `O4` stays **OPEN**. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered.
Session 50, 2026-12-18, branch `research/506-s50-o4law8audit-20261218`,
based on `origin/research/506-s50-o4law8-20261218` (`2aea947e`) with
`origin/optimal-noisy` merged first. I did not write the audited note and I
did not reuse its verifier code.

Audit target: [x10-o4-law8-506.md](x10-o4-law8-506.md), author verifier
[verify_506_x10_o4_law8.py](verify_506_x10_o4_law8.py). Rerun: `OK: 706701
exact checks passed` in 141.9 s; `--mutations`: `10 of 10 mutations caught`
in 6.7 s; `--far 1000000`: `(MI) certified for every pair` in 11.3 s
(`gA_4`) and 21.3 s (`gT_4`), `N(S_1-1) = 1200.778283431...` (the note's
timings, `36 s`, `47 s`, `43 MB` and "about 5 minutes" for the default
table, are machine-dependent; on this machine the default is 2 min 22 s).

Companion verifier of this audit:
[verify_506_x10_o4_law8_audit.py](verify_506_x10_o4_law8_audit.py),
written from the definitions and sharing no code with the author's
verifier: the `m = 4` chain laws by a transfer DP over the four noisy
letters (the author enumerates all `4^4` words), the cumulants by the
moment-cumulant recursion (the author uses the log series), the exact
kernel on `3 <= N <= 40` with exact `Fraction`s (the author uses
floor/ceil intervals), an own `Decimal` stream at precision 60 with an own
error bound `EPS = 32 N 10^-59` and an own Cramer tilt grid (the author
uses `s = 8` and `12 M 10^-38`), and exact `Fraction` exponential bounds
throughout. Default run: `OK: 14880 exact checks passed` in 395.3 s
(61 sampled points in `[41,3000]`, both ends included, the ladder
`5000..10^5`, both bulk laws); `--far 1000000`: 19.0 s + 29.8 s, 36 MB peak.

Labels as in the audited note: **proved here**, **imported audited**,
**computed exact** (evidence for the displayed instances only), **computed
certified interval**, **computed float** (evidence only), **heuristic**
(never a premise), **conjecture** (never a premise), **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Proposition 8.1 ((MI) for every pair reduces to the diagonal bounds `Var_A(A_{K-j}/A_K) <= b_j^2/N`): the proof line by line, every constant and the exact form of `b_j` | **PASS with repair R-X8-1** (the Cauchy-Schwarz upper bound is exact: `T-1 = Cov - tau_j - tau_{j'} + tau_j tau_{j'} <= Cov <= sqrt(Var_j Var_{j'})`; the lower bound is Lemma Z2, and `R_j` is indeed nondecreasing since `rho(k) = A_{k-1}/A_k` is nondecreasing for a log-concave `A`. But the Markov line `tau_j <= 1/1200` is only justified for `j <= N+1` (it needs the integer-tail form `P(X>t) <= E[X]/(t+1)` with `2N-j+1 >= N`), and it is false in general for `j <= 9` (at `N = 3`, `j = 9`: `tau_9 = 1`); the final step `b_j b_{j'} >= 2` is far too weak - it only covers `N <= 1200`, while the true `b_j b_{j'} >= b_1^2 = 1225` covers `N <= 735000`, and beyond that Theorem 7.4 gives `tau_j <= (2N+1) e^{-7N}`. The exact form `b_j = ceil(sqrt(sup_{3<=N<=200} N(S_j-1)))` reproduces exactly for `j = 1..9` (with `b_0 = 1`), and `gT_4`'s suprema are below `gA_4`'s for every `j`) |
| 2 | The exact computations: all 55 pairs on `3 <= N <= 40` for both bulk laws, `N(S_1-1) = 1201.323686...` at `N = 3`, the `N^{-2}` coefficient in `(1.21,1.22)` at `N = 1000` | **PASS with repair R-X8-2** (reproduced with my own exact `Fraction`s: every `0 <= j <= j' <= 9` at every `3 <= N <= 40` for both `gA_4` and `gT_4`; `N(S_1-1) = 1201.3236860707...` at `N = 3`; `N^2(S_1-1-1/(N kappa_2)) = 1.2122...` at `N = 1000` from my certified stream, inside `(1.21,1.22)`. The only defect is a label: `N = 1000` is a certified-interval value, not "exact", and the note calls it exact in Section 5 and in the Ledger) |
| 3 | The certified intervals: the explicit error bound (rounding, truncation and tail all counted); an independent certification of (MI) on a sample of `[41,3000]` with both ends and at least 50 points, the ladder `5000..10^5`, and `N = 10^6` if affordable | **PASS with repair R-X8-3** (the bound `EPS(N) = 12 M 10^{-38}` is valid with a large margin: with the rounding unit `u = 10^{-39}` the accumulated relative error is below `52 M u = 0.52 M 10^{-38}`, well inside `12 M 10^{-38}`; but the itemisation forgot the denominator `D = 60^{4N}` and the fact that Python's `decimal` power is only "almost always correctly rounded", so `c_0 = p_0^N` cannot be charged two roundings with certainty. My own stream (precision 60, `EPS = 32 N 10^-59`, own Cramer tilt grid, exact rational exponential bounds) certifies `Var_j <= b_j^2/N` and the pair lower bound for all 55 pairs at 61 points of `[41,3000]` (41 and 3000 included), the ladder `5000, 10^4, 2*10^4, 5*10^4, 10^5`, and `N = 10^6`, both laws) |
| 4 | Theorem 7.5 retired: the retirement stated where Thm 7.5 is cited, and no merged claim relies on it; every place it was cited | **PASS** (the retirement is stated in the law8 note's Status item 3, Section 6, Section 8 and Ledger, and in the gap map's law7 and law8 paragraphs. Complete citation list: `x10-o4-law7-506.md` Sections 7, 10 and 11 and its Status/Ledger (the theorem and repair R-X7-4); `x10-o4-law7-506-review.md` Sections 0, 6, 11, Ledger (FAIL as stated); `x10-o4-law8-506.md` (retirement); `m2-gap-map-506.md` lines 3534-3537, 3563-3567, 3571, 3588. No other note cites it, and no merged claim uses it as a premise - the only consumer would have been the conditional `L chi^2` constant, which is conditional on (MI), not on Theorem 7.5) |
| 5 | The Edgeworth `n = 5` floor `343.6 K^5 N^{-3/2}` and the crossover `N ~ 2.1*10^8` against the `(1,1)` margin; recheck the constant and the crossover; state the gap | **PASS with repairs R-X8-4, R-X8-5** (the floor reproduces exactly: `343 < (kappa_5/120) kappa_2^{-5/2} < 344` with `sqrt_upper(kappa_2)`, the `K = 4` value is `3.52*10^5`, the margin `b_1^2 - 1/kappa_2 = 24.2217...`, and `(3.52*10^5/24.2217)^2 = 2.11*10^8 > 10^8`; `N_main = 29763.96...` with `b_1 = 35` and `1321801.87...` with `b_1^2 = 1201.3237`. But `C_rem` is `1589/486000 = 3.2695...*10^{-3}`, not the displayed `3.2706*10^{-3}`; the crossover compares the exponent-remainder floor with the margin and is not a lower bound on the error of `T_{1,1}`; the Gaussian tail magnitude `sqrt(N) e^{-K^2/2}` is wrong (it is `~ e^{-K^2/2}/K`); and `1200.7783/N` at `N = 10^6` is a certified interval, not "the exact kernel". **The gap**: the all-`N` exact/certified table ends at `N = 3000`, the ladder reaches `10^5` and one `N = 10^6`; the Edgeworth route is obstructed below `N ~ 2.1*10^8` and no `N0'` is proved at any `N`, so `3001 <= N` is open with no method in sight, and above `2.1*10^8` only the obstruction stops applying) |
| 6 | The failed approaches: uniform Fisher/convolution inequality false; first-order Fourier LLT error `Theta(N^{-1/2})`; second-order Edgeworth with the repaired remainder; naive forward exact recurrence | **PASS with repair R-X8-6** (Fisher: `P = Q = (1/2,1/2)` gives `I_d(P) = 0`, `I_d(P*P) = 3/8`, and my second counterexample `Q = (1/4,1/4,1/2)`, `Q * gT_4` gives `I_d(Q*gT_4) > I_d(Q)`; the support-boundary failure is exact. First-order LLT: `kappa_3 != 0`, and the `N^{-1/2}` coefficient `|kappa_3| M_3(1)/6` is `25.8...` (`M_3 <= sqrt(M_2 M_4) = sqrt(20)/kappa_2^{3/2}`), so the error is `Theta(N^{-1/2})` (the `n = 4` term is `O(1/N)`; its coefficient `498` is larger than the `n = 3` one, so it only wins for `N >~ 400` - the `Theta` is asymptotic). Second-order: as in item 5. Naive recurrence: in **exact** integers the forward recurrence is exact at every `k <= 2N` (checked at `N = 12`); the "cancellation beyond `k = N+1`" is a fixed-precision statement (the term `p_1(N-k+1)` turns negative), while the exact table's real obstruction is cost `O(N)` digits per coefficient and `O(N^2)` word operations per `N` - the note's wording is narrowed) |
| 7 | Scope: O4 stays OPEN; (Info-Upper) stays a conjecture; no leaf upgraded; milestone 2 not claimed complete; no claim removed by earlier audits reintroduced; no merged theorem contradicted | **PASS** (Status, Section 8 and the Ledger keep `O4` **OPEN** and `(Info-Upper)` a **conjecture**; no leaf is upgraded and no milestone completion is claimed. No removed claim is reintroduced: the two-sided (MI) with `0 <= j, j' <= 9` is used, `1/kappa_2 = 12960000/10793 = 1200.778282...`, the `rho` nondecreasing direction is right, `c = p_1(p_0+p_2)/5` and the Cauchy reading `|arg phi| <= pi/2` are quoted as imported. No merged theorem is contradicted: Theorem 7.4 is used at its repaired scope and Theorem 7.5 is retired, not contradicted - it was never merged as a proved uniform bound) |
| 8 | The verifier: rerun it (default, mutations and `--far` if affordable); the checks test the stated claims at the stated strength and are not vacuous (mutations, including statement-level ones) | **PASS with recorded limits** (rerun: `706701` checks in 141.9 s; `10 of 10` committed mutations caught; `--far 10^6` passes in 11.3 s + 21.3 s. My 20 additional statement-level mutations: caught are the `tau_hi` direction and the `S_1` monotonicity direction; **15 survive**, among them the removal of the pair-lower `tau` check, a `1000x` slack there, doubling the diagonal upper tolerance, and range reductions of the certified sweep, the ladder, the `certify` loop and the Fisher identity list. The windows for `b_1^2/N_main/floor1` and the `N^2` coefficient survive when widened. Not vacuous overall, but the pair lower bound and the exact ranges are not tested at their stated strength. The docstring of block `[B]` says the exact interval "must contain" the streamed one while the code only checks intersection) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-X8-1-R-X8-6 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.>>

## 1. Method and scope

I read the target from scratch on its branch and did not write it. Before
judging it I read the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the O4
entry of [m2-gap-map-506.md](m2-gap-map-506.md), and the earlier law notes
with their reviews:
[x10-o4-law-506.md](x10-o4-law-506.md) /
[x10-o4-law-506-review.md](x10-o4-law-506-review.md) (R-L1-R-L5),
[x10-o4-law2-506.md](x10-o4-law2-506.md) /
[x10-o4-law2-506-review.md](x10-o4-law2-506-review.md) (R-A1-R-A4),
[x10-o4-law3-506.md](x10-o4-law3-506.md) /
[x10-o4-law3-506-review.md](x10-o4-law3-506-review.md) (R-X3-1-R-X3-11),
[x10-o4-law4-506.md](x10-o4-law4-506.md) /
[x10-o4-law4-506-review.md](x10-o4-law4-506-review.md) (R-X4-1-R-X4-12),
[x10-o4-law5-506.md](x10-o4-law5-506.md),
[x10-o4-law6-506.md](x10-o4-law6-506.md) /
[x10-o4-law6-506-review.md](x10-o4-law6-506-review.md) (R-X6-1-R-X6-10),
and [x10-o4-law7-506.md](x10-o4-law7-506.md) /
[x10-o4-law7-506-review.md](x10-o4-law7-506-review.md) (R-X7-1-R-X7-6).
Their repairs stay in force; the target reintroduces none of the repaired
statements, and its one slip (the Markov scope in Proposition 8.1) is a
new, weaker version of the `j = 0` row issue already recorded as R-X4-2.

The target has no verdict table of its own; I checked every numbered claim
of its Status and every theorem, proposition, computation and label of its
Sections 1-8.

## 2. Item 1: Proposition 8.1 (PASS with repair R-X8-1)

**The upper bound is correct.** `T_{j,j'} = E_A[R_j R_{j'}] =
Cov(R_j,R_{j'}) + (1-\tau_j)(1-\tau_{j'})`, and
`(1-\tau_j)(1-\tau_{j'}) = 1 - (\tau_j+\tau_{j'}) + \tau_j\tau_{j'} <= 1`,
so `T-1 <= Cov <= sqrt(Var_j Var_{j'})`.

**The lower bound is correct.** `R_j` is nondecreasing (a product of the
nondecreasing `rho(k) = A_{k-1}/A_k`, which is nondecreasing for a
log-concave `A`), so Chebyshev's sum inequality gives
`T >= E[R_j]E[R_{j'}] = (1-\tau_j)(1-\tau_{j'}) >= 1 - (\tau_j+\tau_{j'})`.
`E_A[R_j] = sum_{k=j}^{M} A_{k-j} = 1 - tau_j` with
`tau_j = P(X > M-j)`, as stated.

**The reduction is correct.** If `Var_j <= b_j^2/N` for all `j`, then
`sqrt(Var_j Var_{j'}) <= b_j b_{j'}/N`, and with
`tau_j + tau_{j'} <= b_j b_{j'}/N` the two-sided (MI) follows for
`j, j' >= 1`; the `j = 0` row is Lemma Z0 (`T_{0,j} = 1 - tau_j` and
`N tau_j <= 1` for `j <= N+1`, `tau_j <= 1 <= b_j/N` otherwise).

**R-X8-1 (the Markov line).** The proof says `tau_j <= 1/1200` "(Markov,
Lemma X3 scope)" for `j = 1..9`. Lemma X3's scope is `j <= 3 <= N`, and
the plain Markov bound `E[X]/(M-j) = (N/1200)/(2N-j)` exceeds `1/1200` as
soon as `j > N+1`; at `N = 3`, `j = 9` the exact value is `tau_9 = 1`. The
integer-tail form `P(X > t) <= E[X]/(t+1)` gives `tau_j <= 1/1200` for
`j <= N+1`, and `j > N+1` forces `N <= 7`, where `b_j b_{j'}/N >=
1225/7 >= 2 >= tau_j + tau_{j'}`. Finally `2/1200 <= b_1^2/N` holds for
`N <= 735000`; beyond, with the tilt `s = 8`,
`I(u) >= 8u - log psi(8) >= 7` (both laws have `log psi(8) < 8`), so
`tau_j <= (2N+1)e^{-7N} <= b_1^2/(2N)`. My verifier checks each of these
pieces exactly, including the `N = 735000` boundary.

**The exact form of `b_j`.** `b_j = ceil(sqrt(sup_{3<=N<=200} N(S_j-1)))`
reproduces for `j = 1..9`; my exact diagonal on `3 <= N <= 200` gives the
suprema `1201.32368607, 1.310616885*10^6, 3.202890484*10^9,
1.800951848*10^13, 2.412492236*10^17, 6.497766233*10^21,
3.842366554*10^24, 1.120943601*10^29, 6.509337100*10^31`, so
`b = [1, 35, 1145, 56595, 4243763, 491171278, 80608723056,
1960195539707, 334804958323590, 8068046294131618]`, and `b_j^2` is above
each supremum while `(b_j-1)^2` is below. `gT_4`'s suprema are smaller for
every `j` (`22.462879...` at `j = 1`), so the same `b` serves both laws.

## 3. Item 2: the exact computations (PASS with repair R-X8-2)

Reproduced with my own code and exact `Fraction`s (the integer atoms of
`law^N` by direct convolution, `T_{j,j'} = (1/D) sum_k c_{k-j}c_{k-j'}/c_k`
summed as exact rationals):

- for `gA_4 = (12949201, 10798, 1)/60^4` and
  `gT_4 = (12347649, 609102, 3249)/60^4`, every `0 <= j <= j' <= 9` at
  every `3 <= N <= 40` satisfies `|T_{j,j'}-1| <= b_j b_{j'}/N` (both
  sides, including pairs beyond the support, where `T = 0`);
- `N(S_1-1) = 1201.3236860707...` at `N = 3`;
- `N^2(S_1 - 1 - 1/(N kappa_2))` at `N = 1000` is `1.2122...`, inside
  `(1.21,1.22)`; the odd `n = 3` contribution is `-1.44*10^6/N^2`, six
  orders of magnitude larger.

The chain laws themselves reproduce independently by a transfer DP:
`gA_4 = (12949201, 10798, 1)/60^4`, `gT_4 = (12347649, 609102, 3249)/60^4`,
and the cumulants by the moment-cumulant recursion
(`kappa_1 = 1/1200`, `kappa_2 = 10793/12960000`,
`kappa_3 = 1077901/1296000000`,
`kappa_4 = 23222289553/27993600000000`,
`kappa_5 = 6930521859041/8398080000000000`).

**R-X8-2 (label).** Section 5 says "exact at `N = 1000`" and the Ledger lists
the `N^{-2}` coefficient under "Computed exact"; the value comes from the
certified stream (a `Decimal` interval), so it is a **computed certified
interval**, not exact. The exact table ends at `N = 40`.

## 4. Item 3: the certified intervals (PASS with repair R-X8-3)

**The error bound is valid.** With precision `P = 40` the rounding unit is
`u = 10^{-39}` and `d = 10^{-(P-2)} = 100 u`. All quantities are positive on
the truncation range `k <= K = N+1` (the coefficients of
`p_1(N-k+1)` and `p_2(2N-k+2)` are nonnegative there), so relative errors
add: at most `4` roundings per step over `K <= M` steps, `4` per ratio term
(two products, one division, one accumulation, nine terms), one for the
final ratio, and the denominator `D = 60^{4N}` and the power `c_0 = p_0^N`.
This is below `52 M u = 0.52 M 10^{-38} < 12 M 10^{-38}`, so the claimed
`EPS(N)` holds. My argument does not rely on `decimal` power being correctly
rounded (it is only "almost always"): I charge `N` roundings for each power.

**The truncation and tail are valid.** For `k > K`, `R_j` nondecreasing gives
`sum_{k>K} c_{k-j}^2/c_k <= R_j(M) P(X > K-j)`, and Theorem 7.4 with an
increasing rate `I` gives `P(X > t) <= (M+1) e^{-N I((t+1)/N)}`. Both laws
have `(K-j+1)/N > mu` for `N >= 41`, so the Cramer exponent applies.

**Independent certification.** My own stream (Section 0) certifies
`Var_j <= b_j^2/N` for `j = 1..9` and `tau_j + tau_{j'} <= b_j b_{j'}/N` for
all 55 pairs at 61 points of `[41,3000]` (41 and 3000 included), at the
ladder `5000, 10^4, 2*10^4, 5*10^4, 10^5` and at `N = 10^6`, for both laws.
It also reproduces the displayed kernel values:
`N(S_1-1) = 1200.779494...` at `N = 1000`, `1200.778294...` at `N = 10^5`
and `1200.778283...` at `N = 10^6`.

**R-X8-3 (the itemisation).** The text lists the roundings of the `c_k`
chain, "two for `c_0 = p_0^N`", the ratios, products and accumulations, but
not the power `D = 60^{4N}` nor the fact that `decimal` powers are not
guaranteed correctly rounded. The bound itself survives (the slack is a
factor 20).

## 5. Item 4: Theorem 7.5 retired (PASS)

Every citation of Theorem 7.5:

- `x10-o4-law7-506.md` - Section 7 (the theorem, repaired R-X7-4), Status,
  Section 10, the Ledger and the repair list of Section 11;
- `x10-o4-law7-506-review.md` - Section 0 item 5 (FAIL as stated), Section 6,
  Section 11 and the Ledger;
- `x10-o4-law8-506.md` - Status item 3, Section 6 ("Theorem 7.5 is
  retired"), Section 8 and the Ledger ("Retired: Theorem 7.5");
- `m2-gap-map-506.md` - lines 3534-3537 and 3588 ("Theorem 7.5 is
  retired"), 3563-3567 and 3571 (the law7 audit verdict).

No other note cites it. No merged claim relies on it: it was never a proved
uniform bound (R-X7-4), and the only downstream use would be the
conditional `L chi^2` constant, which is conditional on (MI), not on
Theorem 7.5. The retirement is therefore stated everywhere the theorem is
cited outside its home note, and the home note already records the exact
counterexample and the unproved uniform constant.

## 6. Item 5: the Edgeworth floor and the crossover (PASS with R-X8-4, R-X8-5)

Reproduced exactly with rational bounds: `kappa_5/120 = 6.877...*10^{-6}`,
`kappa_2^{-5/2} = 4.996...*10^7`, hence the `K`-floor coefficient is
`343.6...` (`343 < ... < 344`), the `K = 4` floor is `3.52*10^5`, the margin
`b_1^2 - 1/kappa_2 = 24.2217...`, the crossover
`(3.52*10^5/24.2217)^2 = 2.11*10^8 > 10^8`, and
`N_main = 3359232000000/112862401 = 29763.96...` (`b_1 = 35`) resp.
`839808000000000000/635350894213 = 1321801.87...` (`b_1^2 = 1201.3237`),
increasing when `b_1` is sharpened (R-X7-5).

**R-X8-4.** `C_rem = (1589/1000) 3^{-6} (3/2) = 1589/486000 = 3.26954...*10^{-3}`,
not `3.2706*10^{-3}`. Also, "the central remainder alone exceeds the
margin" compares the exponent-remainder floor with the margin; it does not
prove that the error of `T_{1,1}` is at least that large (the ratio factors
`E_{k-j}E_{k-j'}/E_k` could cancel part of it), and `1200.7783/N` at
`N = 10^6` is a certified interval, not "the exact kernel". The
route-level reading is the correct one.

**R-X8-5.** The Gaussian tail beyond `|x| = K` is of order
`e^{-K^2/2}/K`, not `sqrt(N) e^{-K^2/2}`.

**The gap.** Exact/certified (MI): every `N` in `[3,3000]`, the ladder
`5000..10^5`, and `N = 10^6`, both laws. The Edgeworth bound with the
explicit remainder is obstructed (not merely unproved) below
`N ~ 2.1*10^8`; no `N0'` at which it becomes effective is proved. The open
range is therefore `N > 3000` (with the isolated ladder points certified),
and for `3001 <= N <= 2.1*10^8` there is no method at all; above
`2.1*10^8` only the obstruction stops applying, nothing is proved.

## 7. Item 6: the failed approaches (PASS with repair R-X8-6)

- **Fisher/convolution.** False as stated: `P = Q = (1/2,1/2)` gives
  `I_d(P) = 0` and `I_d(P*P) = 3/8`; the Cauchy-Schwarz step also fails at
  the support boundary. My second exact counterexample
  `Q = (1/4,1/4,1/2)`, `Q * gT_4` confirms it off the uniform case.
- **First-order Fourier LLT.** The error is `Theta(N^{-1/2})`: `kappa_3 != 0`
  and the leading coefficient `|kappa_3| M_3(1)/6` is `25.8...`. The `n = 4`
  coefficient (`498...`) is larger, so the `n = 3` term only dominates for
  `N` above about `400` - the claim is asymptotic, as stated.
- **Second-order Edgeworth with the repaired remainder.** As in item 5: the
  obstruction is to the route, and the crossover is a comparison of bounds.
- **Naive forward exact recurrence.** In exact integers the recurrence is
  exact for every `k <= 2N` (checked at `N = 12`); "cancels beyond
  `k = N+1`" is a fixed-precision statement. **R-X8-6**: the exact table's
  real obstruction is cost, not correctness.

## 8. Item 7: scope (PASS)

`O4` stays **OPEN**, `(Info-Upper)` stays a **conjecture**, `(Info-Off)` is
untouched, Corollary 6.2 stays conditional, no leaf is upgraded and
milestone 2 is not claimed complete. The note uses the repaired two-sided
(MI) with `0 <= j, j' <= 9`, the repaired `1/kappa_2`, the repaired `rho`
direction and the imported constants at their audited scopes. No merged
theorem is contradicted. One display limit: `22.46` for `gT_4`'s `j = 1`
supremum is rounded down (`22.462879...`); it is descriptive, not a bound.

## 9. Item 8: the verifier (PASS with recorded limits)

Rerun: `OK: 706701 exact checks passed` in 141.9 s (default), `10 of 10
mutations caught`, `--far 10^6` passes (11.3 s + 21.3 s). The substantive
blocks are real computations: chain laws against `4^4` enumeration, the
stream against a direct convolution at `N <= 8`, the exact all-pairs table on
`[3,40]`, the certified sweep on `[41,3000]` and the ladder, the Edgeworth
constants, the Fisher counterexample and the finite `S_1` table.

Recorded limits. My additional 20 statement-level mutations leave 15
survivors: removing or widening the pair-lower `tau` check, doubling the
diagonal upper tolerance, reducing the certified sweep (`3000 -> 300`), the
ladder (`-> (5000,)`), the `certify` loop to one `N` and the Fisher identity
list to `(3,4)`, widening the `N^2` window to `(1.2,1.23)`, the `floor1`
window to `340 <`, the `N_main35` window to `1 <`, the `gT_4` display window
and the `N = 3` window. Caught are the `tau_hi` direction and the `S_1`
monotonicity direction. So the verifier is not vacuous, but several of its
checks are far from tight (the margins at the certified `N` are huge) and
some ranges are not asserted. The block `[B]` docstring says the exact
interval "must contain" the streamed one; the code only checks intersection.

## 10. Repairs applied

All are applied in [x10-o4-law8-506.md](x10-o4-law8-506.md) Section 9
(dated) and marked inline where the text is changed:

- **R-X8-1** (Proposition 8.1): the Markov scope (`j <= N+1`), the
  `j > N+1` case, `b_j b_{j'} >= b_1^2 = 1225` instead of `>= 2`, and the
  Cramer bound beyond `N = 735000`.
- **R-X8-2** (Section 5, Ledger): the `N^{-2}` coefficient at `N = 1000` is a
  certified interval, not exact.
- **R-X8-3** (Section 3): the error-bound itemisation includes the
  denominator power and the "almost always correctly rounded" power.
- **R-X8-4** (Section 5): `C_rem = 3.2695...*10^{-3}`; the crossover is a
  comparison of bounds; the `N = 10^6` kernel is a certified interval.
- **R-X8-5** (Section 5): the Gaussian tail magnitude.
- **R-X8-6** (Ledger, failed approaches): the forward recurrence is exact in
  exact integers; the fixed-precision cancellation and the exact cost.

## Ledger

- **Question.** Is the O4 law8 note correct at its stated scope:
  Proposition 8.1 (the reduction of (MI) to the diagonal), the exact
  all-pairs table, the certified stream and its error bound, the retirement
  of Theorem 7.5, the Edgeworth floor and crossover, the recorded failed
  approaches, the scope and the companion verifier?
- **Result.** Yes after repairs R-X8-1-R-X8-6. Independently confirmed: the
  chain laws and cumulants, all 55 pairs on `3 <= N <= 40` for both laws,
  the `b_j` and their suprema on `3 <= N <= 200`, `N(S_1-1) = 1201.323686...`
  at `N = 3`, the `N^{-2}` coefficient `1.2122...` at `N = 1000`, (MI) at
  61 sampled points of `[41,3000]`, the ladder and `N = 10^6`, the kernel
  values `1200.779494 / 1200.778294 / 1200.778283`, the Edgeworth floor
  `343.6`, the crossover `2.11*10^8`, both `N_main` values, the Fisher
  counterexample and the finite `S_1` table. Corrected: the Markov scope and
  the reduction constant in Proposition 8.1, the `N^{-2}` label, the error
  itemisation, `C_rem`, the crossover reading, the tail magnitude and the
  naive-recurrence wording.
- **Epistemic class.** Independent audit with exact rational computation and
  rigorous intervals; the target remains a partial research note:
  `(Info-Upper)` is a conjecture and O4 is OPEN.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the `B = L`
  slice; `m = 4`, `N = e-3`; the imports at their audited scopes; the
  repairs R-L1-R-L5, R-A1-R-A4, R-X3-1-R-X3-11, R-X4-1-R-X4-12,
  R-X6-1-R-X6-10 and R-X7-1-R-X7-6 stay in force.
- **Evidence.** [verify_506_x10_o4_law8_audit.py](verify_506_x10_o4_law8_audit.py)
  (`14880` exact checks, 395.3 s default, `49 s` for `--far 10^6`, 36 MB
  peak, standard library only); the reruns, mutation runs and `--far` run of
  the author's verifier.
- **Failed approaches.** The two-sided Edgeworth bound as a route below
  `N ~ 2.1*10^8` (the explicit `n = 5` floor exceeds the margin); the exact
  forward table at large `N` (cost, not correctness); the uniform Fisher
  route (false convolution step, retired).
- **Recommended next packet.** Prove the diagonal bound
  `S_1(N) <= 1 + b_1^2/N` for all `N >= 3` by a stability argument for the
  Fisher inequality at the log-concave `gA_4^N` or a saddle-point estimate
  on `S_1` that keeps the exact lattice half-step; then the off-diagonal
  entries follow from Proposition 8.1.
- **Branch and commit.** `research/506-s50-o4law8audit-20261218`, based on
  `origin/research/506-s50-o4law8-20261218` (`2aea947e`) with
  `origin/optimal-noisy` merged first; signed commit per `AGENTS.md`,
  pushed by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-X8-1-R-X8-6 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.

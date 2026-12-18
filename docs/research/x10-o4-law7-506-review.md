# Independent audit of the O4 law7 note: the second-order Edgeworth obstruction and the uniform Fisher bound (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs R-X7-1-R-X7-6 (applied on
this audit branch, Section 11 of the note); the repaired note is not
re-audited.** One packet item, Theorem 7.5, is **FAIL as stated** (its
convolution inequality is false) and is repaired by narrowing it to what is
proved plus a finite computation; every other item passes after the
repairs. No general lower bound; no milestone completion; `(Info-Upper)`
stays a **conjecture** and `O4` stays **OPEN**. Exactly `eps = 1/20`
symmetric substitution; no other noise rate is considered. Session 50,
2026-12-18, branch `research/506-s50-o4law7audit-20261218`, based on
`origin/research/506-s50-o4law7-20261218` (`010d7d10`) with
`origin/optimal-noisy` merged first. I did not write the audited note and I
did not reuse its verifier code.

Audit target: [x10-o4-law7-506.md](x10-o4-law7-506.md), author verifier
[verify_506_x10_o4_law7.py](verify_506_x10_o4_law7.py) (rerun: `OK: 43584
exact checks passed` in 3 min 35 s; its `--mutations` mode aborts after six
caught mutations on a stale mutation string, see Section 10).

Companion verifier of this audit:
[verify_506_x10_o4_law7_audit.py](verify_506_x10_o4_law7_audit.py)
(written from the definitions, sharing no code with the author's verifier:
the `m = 4` chain laws from a polynomial transfer matrix instead of brute
force or a count DP, the cumulants from the moment-cumulant recursion
instead of a log series, the `(MI)` supremum from exact rationals on
`3 <= N <= 40` combined with rigorous integer intervals on `41 <= N <= 200`
instead of crude intervals on the whole range, the Cramer tilt from the
exact quadratic for `w = e^s` instead of a float search, `43766` exact
checks, about 2.5 min (4.5 min wall on a loaded machine), 50 MB peak,
standard library only).

Labels as in the audited note: **proved here**, **imported audited**,
**computed exact** (evidence for the displayed instances only),
**computed certified interval**, **computed float** (evidence only),
**heuristic** (never a premise), **conjecture** (never a premise),
**open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Theorem 7.1: the second-order Edgeworth expansion of the bulk law with its explicit exponential remainder; the derivation and every constant, the numbers reproduced | **PASS with repairs R-X7-1** (the `q_3, q_4` coefficients are correct: `q_3 = kappa_3 H_3/(6 kappa_2^{3/2})`, `q_4 = kappa_4 H_4/(24 kappa_2^2) + kappa_3^2 H_6/(72 kappa_2^3)`, and the H6 coefficient of `q_3^2/2` is exactly the last term; I reproduce `C_rem = (1589/1000) 3^{-(nmax+1)} (3/2)` and the cumulants `kappa_1..kappa_5` exactly. But the Cauchy remainder after `nmax` terms is `C_rem N^{(1-nmax)/2} E|s|^{nmax+1}` **without** the division by `(nmax+1)!` in the display: with the factorial `Ee(60000,1) = 2.15*10^-3`, without it `0.1218`; the `|t| > 1` tail display also drops a factor `2 pi` from the line that precedes it. The quoted `Ee(60000,1) < 3*10^-3`, `Ee(10^5,1) < 4*10^-4`, `Ee(10^6,1) < 2*10^-5` are therefore not established as displayed; the corrected values are still small and the theorem survives with the enlarged `Ee`) |
| 2 | Proposition 7.2: the odd `n = 3` correction does not cancel in `T_{j,j'} - 1`, with its exact Gaussian coefficient, checked exactly | **PASS with repair R-X7-2** (the derivation is correct: `T^{(1)} = c_3[(s-a)^3 + (s-a')^3 - s^3]` from `E_{N(s,1)}[H_3(x-a)] = (s-a)^3`, and the integer identity `j'^3 + j^3 - (j+j')^3 = -3 j j' (j+j')` is exact, checked for six pairs; so the coefficient is `-3 c_3 j j' (j+j')/V^{3/2}`, non-zero with the negative sign. The display "with `V = N kappa_2` it is `-6 c_3/(N^2 kappa_2^{3/2})`" conflates the coefficient `-6 c_3/(N^{3/2} kappa_2^{3/2})` with its contribution to `T`, which carries one more `N^{-1/2}`; the magnitude `1.4*10^6/N^2 < ... < 1.5*10^6/N^2` is correct for the contribution) |
| 3 | Proposition 7.3: the Gaussian main term `e^{jj'/V}` alone exceeds the `(MI)` margin `b_j b_{j'}/N` below an explicit `N`, including `N >= 29763` with `b_1 = 35` | **PASS with repair R-X7-5** (the proof is exact: `e^w - 1 >= w + w^2/2`, then `1/(2 N kappa_2^2) > b_1^2 - 1/kappa_2` iff `N < 1/(2 (b_1^2 - 1/kappa_2) kappa_2^2)`; I reproduce `N_main = 3359232000000/112862401 = 29763.96...` with `b_1 = 35` and `N_main = 839808000000000000/635350894213 = 1321801.87...` with `b_1^2 = 1201.3237`, and the two boundary instances fail at `N = 1321000` and hold at `N = 1322000`. The reading "the exact gap is `200 < N < 29763` at the very best" is backwards: `N_main` is **increasing** when `b_1` is sharpened, so with the sharpest admissible `b_1^2 = 1201.3237` the main-term obstruction reaches `N = 1321802`) |
| 4 | Theorem 7.4: the Cramer / saddle-point tail `A_k <= exp(-N I(k/N))` with the exact rate function; the proof and its hypotheses | **PASS with repair R-X7-3** (the proof is the standard Chernoff bound: `A_k <= P(X >= k) <= e^{-sk} psi(s)^N` by Markov on `e^{sX}`, then the supremum over `s >= 0`; it holds for every `N >= 1` and every `k`, and is trivial on the left of the mean. I check the bound exactly for all `k` at `N = 3..6` and selected `k` at `N = 12`, and `I(u) > 0` for `u > mu`, `I(1/1200) = 0`. The "optimal rational tilt `s = 7.09...`" at `N = 12, k = 12` is wrong: `7.0894 = log(p_0/p_1)` is the real part of the zero of `phi`, while the optimal tilt is `s = log sqrt(p_0/p_2) = 8.1882...`; the certified bound is below `10^-30` with either, but the note's `s` is not the optimum) |
| 5 | Theorem 7.5: the uniform Fisher-information bound `S_1(A) <= 1207.2195...` for every `N >= 1`; the proof line by line, small `N`, the constant | **FAIL as stated** (Theorem 7.5(2), `I_d(P*Q) <= min(I_d(P), I_d(Q))`, is false: `P = Q = (1/2,1/2)` has `I_d(P) = 0` and `I_d(P*P) = 3/8`. The Cauchy-Schwarz step also breaks at the support boundary (`b_y = P_{w-y} = 0` with `a_y != 0`). The constant is not `1 + I_d + p_0`: `1 + I_d(gA_4) + p_0 = 168940818849589/139942080000`, while the displayed `168940818827993/139942080000` is `S_1(gA_4)` itself, smaller by `2 p_2`; there is no equality at `N = 1`. Repaired R-X7-4: item (1) holds with `A_M` (the last atom, not the maximal atom); (2) is replaced by the exact counterexample; (3) is exact-verified on `1 <= N <= 40` only and is not proved) |
| 6 | The exact two-sided `(MI)` table on `3 <= N <= 200` for both bulk laws with explicit `b_j`; reproduced by my own code by a different method; the range stated; labelled computed, not proved | **PASS** (reproduced exactly: both `gA_4` and `gT_4`, every `3 <= N <= 200`, every `0 <= j <= j' <= 9`, including pairs beyond the support; the displayed `b_j = [1, 35, 1145, 56595, 4243763, 491171278, 80608723056, 1960195539707, 334804958323590, 8068046294131618]` are exactly my `ceil(sqrt(sup))`, the suprema are attained at `N = max(3, ceil(j/2))`, the displayed 7-digit suprema are upper bounds, and `gT_4`'s suprema are below `gA_4`'s. Labels: Section 8 is headed "Computed exact" and ends "This is evidence for the displayed range only, **not** a proof for any `N`" - correct) |
| 7 | The stated obstruction and gap: the certified range at best `N >= 29763`, hence the exact gap `200 < N < 29763` at the very best; obstruction to this route only, not to `(MI)`; what could close it | **PASS with repair R-X7-5** (the note is clear that this is a main-term obstruction to the Gaussian route, not to `(MI)`: Proposition 7.3 says "no bound of the form `T_{1,1} <= e^{1/V}(1+o(1))` ... can certify `(MI)`", and Section 5 records that the exact `T_{1,1}-1 = 1/V + O(N^{-2})` is far below the Gaussian. The phrase "at the very best" is repaired as in item 3. What could close the gap: a larger exact computation is hopeless (the exact kernel at one `N` costs `O(N)` big-integer divisions of `O(N)`-bit numbers, so `N = 29763` is about `(29763/200)^3` times the 20 s of `N <= 200`); a sharper `b_1` makes the Gaussian threshold worse, not better; the promising route is a direct proof of `S_1(N) <= 1 + C/N` (or of the two-sided `(MI)`) by a stability argument for the Fisher inequality or a saddle-point estimate on the exact sum, exactly as the note recommends) |
| 8 | Whether any proved result here (in particular Theorem 7.5) already gives a usable bound for the information slice by itself, or only as an input; no overclaim | **PASS** (the note says plainly that Theorem 7.5 is "a uniform **constant** bound, not a `1/N` bound: it does not prove `(MI)`"; a constant `S_1 <= 1207.22` bounds `T_{1,j}` by Cauchy-Schwarz only by a constant, which is not enough for the `1/N` chain. Nothing here proves `(Info-Upper)`, `(Info-Off)` or any decoder. After R-X7-4 the theorem is weaker still, so the statement is if anything conservative) |
| 9 | Scope: O4 stays OPEN; `(Info-Upper)` stays a conjecture; no leaf upgraded; no claim removed by earlier audits reintroduced; no merged theorem contradicted | **PASS** (Status and Section 10 keep `O4` **OPEN** and `(Info-Upper)` a conjecture; the repaired `(MI)` form `0 <= j, j' <= 9` is used (not the pre-R-X4-2 form); `1/Var = 1200.778282` (not `1200`); no `rho` monotonicity slip; Lemmas C0, X1-X3 are quoted at their repaired scopes; `|phi| <= e^{-c t^2}` with the repaired `c`; the Cauchy constant uses the repaired `|arg phi| <= pi/2` reading. No merged theorem is contradicted) |
| 10 | The verifier: rerun; its checks test the stated claims and are not vacuous (at least 9 mutations, including statement-level ones) | **PASS with recorded limits and R-X7-6** (rerun: `OK: 43584 exact checks passed` in 3 min 35 s, so the note's and the gap map's `43582` and `2m20` are wrong. Mutations: the committed `--mutations` mode defines 9 but **aborts** on the stale mutation "main threshold" after catching 6; of 10 further mutations I tried, 2 are caught, 7 survive and one is not unique (`Ee(60000,1)` threshold, `NMI` 200 -> 100, the `(MI)` lower side slack, the displayed `b_1` slack, a Cramer range reduction, the margin window, a `Cramer bound < 1` mutation is not unique, the `N^2` coefficient window). The checks are not vacuous overall - the chain laws, the Fisher identity at small `N`, the `S_1` constant and the `(MI)` upper side are real - but the note's `Ee(60000,1) < 3*10^-3` is not asserted (only `< 1/100`), the `Ee` powers `N^{1-n/2}` are computed as **floats** (`Fraction ** Fraction` returns a float), so the "exact rational inequalities" claim is wrong, and the `Ee` values depend on the factorial issue of R-X7-1) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-X7-1-R-X7-6 (applied on this audit branch); every packet item passes after the repairs except item 5, Theorem 7.5, which is FAIL as stated and is repaired by narrowing it to a finite computation, and O4 stays **OPEN**.>>

## 1. Method and scope

I read the target from scratch on its branch and did not write it. Before
judging it I read the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the O4
entry of [m2-gap-map-506.md](m2-gap-map-506.md), and the earlier notes it
cites with their reviews:
[x10-o4-law-506.md](x10-o4-law-506.md) /
[x10-o4-law-506-review.md](x10-o4-law-506-review.md) (Lemma L1, repairs
R-L1-R-L5), [x10-o4-law3-506.md](x10-o4-law3-506.md) /
[x10-o4-law3-506-review.md](x10-o4-law3-506-review.md) (Lemmas C0, X1-X3,
the `(MI)` formulation, repairs R-X3-1-R-X3-11),
[x10-o4-law5-506.md](x10-o4-law5-506.md) and
[x10-o4-law6-506.md](x10-o4-law6-506.md) /
[x10-o4-law6-506-review.md](x10-o4-law6-506-review.md) (the `m = 4` chain
laws, `|phi|^2`, the exponential bound, the Cauchy remainder, repairs
R-X6-1-R-X6-10), plus the law4 note and review behind them (R-X4-1-R-X4-12).
Their repairs stay in force; the target does not reintroduce any of them
(checked in Section 9 below).

My verifier recomputes the objects from the definitions: the residue-chain
laws by a polynomial transfer matrix over the four noisy letters, the
powers by exact integer convolution, the cumulants by the moment-cumulant
recursion, the kernel entries by integer floor/ceil intervals (with exact
rational diagonals on `3 <= N <= 40`), the Cramer bound by the exact
quadratic for the tilt `w = e^s`, and the Fisher quantities by exact
rational arithmetic. Floats appear nowhere in my verifier.

## 2. Item 1: Theorem 7.1 (PASS with repair R-X7-1)

**What is right.** `q_3(x) = (kappa_3/(6 kappa_2^{3/2})) H_3(x)` and
`q_4(x) = (kappa_4/(24 kappa_2^2)) H_4(x) + (kappa_3^2/(72 kappa_2^3)) H_6(x)`
are the standard second-order Edgeworth coefficients of
`log(A_k/G_k)`; the `H_6` term is exactly half the square of the `H_3`
term, which I check through the exact polynomial identity
`H_3^2 = H_6 + 9 H_4 + 18 H_2 + 6`. The cumulants `kappa_1..kappa_5`
reproduce exactly by the moment-cumulant recursion, as does
`1/kappa_2 = 12960000/10793 = 1200.778282...` and the bounds
`1/kappa_2 <= 1201`, `1/sigma <= 34.7`. The `M_n(K)` display for even `n`
is the exact moment sum, and the log-convexity bound for odd `n` is the
repaired R-X6-3 form.

**The remainder constant (R-X7-1).** With `|log phi| <= 1589/1000` on
`|z| <= 3` and `t = s/sqrt(N)`, `|t| <= 1`, the Taylor remainder of
`log phi` after `nmax` terms is bounded by Cauchy's coefficient estimate

```
|R_{nmax}(z)| <= M (|z|/3)^{nmax+1} / (1 - |z|/3)
                <= M 3^{-(nmax+1)} (3/2),   M = 1589/1000,
```

so

```
N |R| <= C_rem N^{(1-nmax)/2} |s|^{nmax+1},   C_rem = (1589/1000) 3^{-(nmax+1)} (3/2),
```

and there is no `(nmax+1)!` in the denominator: the factorial belongs to the
Taylor coefficient, not to the Cauchy bound on the remainder. The verifier
computes both versions with exact integer powers (for even `n`; the odd ones
by log-convexity, with the shift bounded by `K/sqrt(kappa_2)`):

```
Ee(60000,1) = 2.15*10^-3  with the displayed (nmax+1)!,
            = 0.1218      without it;
Ee(10^6,1)  = 1.01*10^-5  with,  4.41*10^-4 without.
```

The numbers `Ee(60000,1) < 3*10^-3`, `Ee(10^5,1) < 4*10^-4`,
`Ee(10^6,1) < 2*10^-5` therefore are not established by the proof as
displayed. The `|t| > 1` tail row of `Ee` also drops a `2 pi` from the
preceding line (`|int_{1<|t|<=pi} phi^N e^{-ikt} dt| <= 2 pi exp(-cN)`,
divided by `G_k >= exp(-K^2/2)/sqrt(2 pi V)`), so it is larger than
displayed; using `2 pi < 44/7` as stated gives `(44/7) sqrt(2 pi V)` rather
than `sqrt(2 pi V)`. The theorem's statement survives with a larger `Ee`
(still `O(N^{-2})` plus an exponential tail at `nmax = 5`), and its
asymptotic content is unchanged; only the quoted constants are narrowed.
The derivation's `exp(y^2/(2 kappa_2)) = exp(x^2/2)` step also has the wrong
sign for the exact Gaussian prefactor (`exp(-(N-1) x^2/(2N))`), but since
that factor is at most one and `exp(K^2/2)` is used as an upper bound, this
only makes the bound looser, not false.

## 3. Item 2: Proposition 7.2 (PASS with repair R-X7-2)

The decomposition `T_{j,j'} = E_G[r_j r_{j'} E_{k-j} E_{k-j'}/E_k]` is exact
for every `N` (the `G` factors cancel), and to first order in `1/sqrt(N)`

```
T = E_G[r_j r_{j'} (1 + q_3(x-a)/sqrt(N) + q_3(x-a')/sqrt(N) - q_3(x)/sqrt(N))] + O(1/N),
a = j/sqrt(V), a' = j'/sqrt(V).
```

Under `G`, `E_G[r_j r_{j'} f(x)] = e^{jj'/V} E_{N(s,1)}[f(x)]` by completing
the square (`r_j r_{j'} = exp(s x - (j^2+j'^2)/(2V))` and
`e^{s^2/2} = e^{(j+j')^2/(2V)}`), and
`E_{N(s,1)}[H_3(x-a)] = (s-a)^3` because the third centred moment of
`N(s,1)` is `(s-a)^3 + 3(s-a)` and the `-3(x-a)` term cancels the `3(s-a)`.
Hence the bracket is `(s-a)^3 + (s-a')^3 - s^3`, and with
`s-a = j'/sqrt(V)`, `s-a' = j/sqrt(V)`, `s = (j+j')/sqrt(V)` it is
`(j'^3 + j^3 - (j+j')^3)/V^{3/2} = -3 j j' (j+j')/V^{3/2}`; the integer
identity is checked exactly for six pairs. So the odd correction is
non-zero for `j, j' >= 1` and vanishes for `j = 0` or `j' = 0`, and the
`q_3` term cancels for even test functions - all as the note says.

The display "For `(j,j') = (1,1)` the coefficient is `-6 c_3/V^{3/2}`; with
`V = N kappa_2` it is `-6 c_3/(N^2 kappa_2^{3/2})`" is repaired: the first
expression is `-6 c_3/(N^{3/2} kappa_2^{3/2})`, and the second is its
contribution to `T` after multiplying by `N^{-1/2}`. The magnitude
`kappa_3/kappa_2^3 = 1.439*10^6` per `N^2` is correct (`1.4*10^6 < ... <
1.5*10^6` checked exactly).

## 4. Item 3: Proposition 7.3 (PASS with repair R-X7-5)

The inequality `e^w >= 1 + w + w^2/2` (`w >= 0`) is checked by exact series
bounds, and

```
1/V + 1/(2V^2) > b_1^2/N  <=>  1/(2 N kappa_2^2) > b_1^2 - 1/kappa_2
                         <=>  N < 1/(2 (b_1^2 - 1/kappa_2) kappa_2^2).
```

Exact arithmetic reproduces `N_main = 3359232000000/112862401 =
29763.960...` for `b_1 = 35` and `N_main = 839808000000000000/635350894213
= 1321801.869...` for `b_1^2 = 1201.3237`; at `N = 1321000` the lower bound
`1/V + 1/(2V^2) = 9.0941*10^-4` just exceeds `1201.3237/N = 9.0940*10^-4`, and at `N = 1322000` it
is below. The proposition is correct.

**R-X7-5 (the "at the very best" reading).** `N_main` is *decreasing* in
`b_1^2`, so a sharper (smaller) `b_1` makes the obstruction *longer*: any
admissible `b_1^2 >= sup N(S_1-1) ~ 1201.3237` gives `N_main <= 1321802`,
and `29763` is only the value at `b_1 = 35`. The Status and Section 10
sentence "the exact gap is `200 < N < 29763` at the very best" is
therefore backwards; it should say "with `b_1 = 35`; a sharper `b_1` only
increases the threshold". This does not touch the obstruction itself, which
is an obstruction to the Gaussian-main-term route, not to `(MI)`.

## 5. Item 4: Theorem 7.4 (PASS with repair R-X7-3)

The proof is correct: for `s >= 0`, `A_k = P(X=k) <= P(X>=k) <=
e^{-sk} E[e^{sX}] = e^{-sk} psi(s)^N` (Markov), so
`A_k <= exp(-N(s k/N - log psi(s)))` for every `s >= 0`, and the infimum is
`exp(-N I(k/N))`. It holds for every `N >= 1` and `k`, and for `k/N <= mu`
it is the trivial `A_k <= 1`. I check it exactly for all `k` at `N = 3..6`
and for selected `k` at `N = 12` (using the exact optimal tilt from the
quadratic `p_2(u-2) w^2 + p_1(u-1) w + p_0 u = 0`, `w = e^s`), and I check
`I(u) > 0` for `u = 1, 3/2` and `I(1/1200) = 0`.

**R-X7-3.** The note's "optimal rational tilt `s = 7.09...`" at `N = 12,
k = 12` is not the tilt: `7.0894... = log(p_0/p_1)` is `-log` of the real
part of the zero of `phi`. The optimal tilt at `u = 1` is
`w = sqrt(p_0/p_2)`, i.e. `s = 8.1882...` (I check `e^8.188 < w < e^8.189`
and `log(p_0/p_1) in (7.08, 7.09)` exactly). The certified bound is below
`10^-30` with either value, so the displayed conclusion holds; only the
word "optimal" and the value are wrong. The note also does not say that
`I(u) = 0` for every `u <= mu` and `I(u) = +infinity` for `u > 2`; the
statement "equality at `k = N mu`" is true but not exhaustive.

## 6. Item 5: Theorem 7.5 (FAIL as stated; repaired R-X7-4)

**Item (1)** is correct for `A_M` the *last* atom: expanding
`sum_{k>=1} (A_{k-1}-A_k)^2/A_k` gives `S_1 - 2(1-A_M) + (1-A_0)`, i.e.
`S_1 - 1 = I_d + A_0 - 2 A_M`; exact checks at `N = 1, 2, 3, 5, 8, 12, 20`.
The note writes `A_max`, but `A_M = p_2^N = 60^{-4N}` is the *smallest*
positive atom, not the maximal one (`A` is maximal near its mean
`N/1200`); the notation is wrong even though the formula uses `A[-1]`.

**Item (2) is false.** `P = Q = (1/2,1/2)` gives `I_d(P) = 0` and
`I_d(P*P) = 3/8` (the convolution is `(1/4,1/2,1/4)`):
`(1/2-1/4)^2/(1/2) + (1/4-1/2)^2/(1/4) = 1/8 + 1/4 = 3/8 > 0 = min(0,0)`.
The same failure occurs with `P = (1/4,1/4,1/2)`, `Q = gT_4`
(`I_d(P*Q) = 13.66 > 0.125 = I_d(P)`). The proof's Cauchy-Schwarz step
`(sum_y Q_y a_y)^2/(sum_y Q_y b_y) <= sum_y Q_y a_y^2/b_y` also breaks at
the support boundary: for `P` supported on `{0,...,M}` and `w-y = M+1` one
has `b_y = P_{w-y} = 0` while `a_y = -P_M != 0`. The displayed
`I_d(P*Q) <= I_d(P)` is not merely unproved, it is false.

**Item (3).** From (1) with the true contraction (whatever its correct
boundary form) one gets at best a uniform *constant*, and the displayed
constant is not `1 + I_d + p_0`:
`1 + I_d(gA_4) + p_0 = 168940818849589/139942080000 = 1207.219578625...`,
whereas `168940818827993/139942080000 = S_1(gA_4) = p_0^2/p_1 + p_1^2/p_2 =
1207.219578471...`, smaller by exactly `2 p_2 = 1/6480000`. So the claimed
equality and the "equality at `N = 1`" are both false as exact statements
(they agree to 13 digits). The inequality `S_1(gA_4^N) <= 1207.2195...` is
verified exactly for `1 <= N <= 40` (my verifier), but it is not proved for
every `N`.

**R-X7-4 (applied).** Theorem 7.5 is narrowed: (1) with `A_M`; (2) is
replaced by the exact counterexample and the boundary remark; (3) becomes
"computed exact on `1 <= N <= 40`: `S_1(gA_4^N) <= S_1(gA_4) =
1207.219578471...`", labelled computed, not proved. The constant in the
Status and the Ledger is relabelled accordingly.

## 7. Item 6: the exact (MI) table (PASS)

I reproduce the table with my own code and a different method: exact
rational diagonals on `3 <= N <= 40` (which determine every supremum,
since the suprema sit at `N = 3, 4, 5`), and rigorous integer floor/ceil
intervals for all pairs on the whole range `3 <= N <= 200`, for **both**
bulk laws `gA_4` and `gT_4`, every `0 <= j <= j' <= 9`, including pairs with
`j' > 2N` (where `T = 0` and the lower side needs `b_j b_{j'} >= N`). The
result:

- `b_j = ceil(sqrt(sup_{3<=N<=200} N(T_{j,j}-1)))` is exactly
  `[1, 35, 1145, 56595, 4243763, 491171278, 80608723056, 1960195539707,
  334804958323590, 8068046294131618]`, matching the note;
- the exact suprema (upper bounds) are `1201.323686..., 1310616.885...,
  3.202890484*10^9, 1.800951814*10^13, 2.412492235*10^17, 6.497766232*10^21,
  3.842366553*10^24, 1.120943601*10^29, 6.509337100*10^31`, and the note's
  7-digit displays are upper bounds of them;
- every pair satisfies `-b_j b_{j'}/N <= T_{j,j'} - 1 <= b_j b_{j'}/N`;
- the `gT_4` suprema are far smaller (`22.46` at `j = 1`), so the same `b_j`
  serves both laws;
- the suprema are attained at `N = max(3, ceil(j/2))` (`3` for `j <= 6`,
  `4` for `j = 7, 8`, `5` for `j = 9`), as the note says.

The note labels this computed exact and says explicitly it is "not a proof
for any `N`". Correct.

## 8. Item 7: the obstruction and the gap (PASS with R-X7-5)

The note distinguishes its obstruction from `(MI)` correctly in
Proposition 7.3 and Section 5 ("no bound of the form
`T_{1,1} <= e^{1/V}(1+o(1))`"), and Section 10 keeps the upper half of
`(MI)` for `j, j' >= 1` open. The gap statement is repaired as in Section
4 above: `29763` is the `b_1 = 35` threshold, and with the sharpest
admissible `b_1` it is `1321802`.

What could close the gap, in order of promise: (a) a direct proof of
`S_1(N) <= 1 + C/N` (or of the two-sided `(MI)`) by a stability argument
for the Fisher/convolution inequality, or a saddle-point estimate on the
exact sum - this is the only route that can give the `1/N` order uniformly,
because the Edgeworth expansion's error is itself `Theta(N^{-1/2})` in the
worst case and the Gaussian main term overshoots; (b) a proof of the
Gaussian second-difference inequality plus the MGF bound, which still
needs `N >> 1200 (j+j')^2`; (c) a larger exact computation, which is
hopeless to `N = 29763` (the cost grows like `N^3` in bit operations: about
`(29763/200)^3 ~ 3*10^6` times the 20 s of the `N <= 200` table) but could
extend the verified range to a few thousand with the Riccati recurrence.
(a) is the most promising and is exactly what the note recommends.

## 9. Item 9: scope (PASS)

- `O4` stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf is
  upgraded, no milestone completion is claimed.
- No claim removed by an earlier audit is reintroduced: the `(MI)` range is
  `0 <= j, j' <= 9` (R-X6-9 / R-X4-2); `1/Var = 1200.778282` (R-X3-5);
  `c = p_1(p_0+p_2)/5` (R-X6-1); `|arg phi| <= pi/2` for the Cauchy
  constant (R-X6-2); the odd-moment log-convexity (R-X6-3); the `|phi|`
  lower bound with `e^3, e^6` (R-X6-2); no `rho` monotonicity slip.
- No merged theorem is contradicted: Lemma X3 is used only for its
  conclusion, Lemma L1 at its repaired scope, Lemma Z0 for the `j = 0` row.

## 10. Item 10: the verifier (PASS with recorded limits, R-X7-6)

`python3 verify_506_x10_o4_law7.py` prints `OK: 43584 exact checks passed`
in 3 min 35 s (the note and the gap map say `43582` and `2m20`).

Mutation testing. The committed `--mutations` mode defines 9 mutations but
**aborts** on the seventh, "main threshold", because its search string
`check(F(1321000) < N_main < F(1322000)` no longer occurs in the file (the
boundary instances are now separate checks); the six that run are all
caught. I additionally tried ten mutations on a copy: caught are `G_T`
(`609102 -> 609103`) and the uniform `S_1` identity (dropping `+ 2*gA[2]`);
**survivors** are the `Ee(60000,1)` threshold (`< 1/100` instead of
`< 3*10^-3`, so `< 1/10` also passes), `NMI` `200 -> 100`, the `(MI)` lower
side slack (`tol -> tol*1000`), the displayed `b_1` slack
(`<= 1201.324 -> <= 1202`), a Cramer range reduction `(3,4,6,8,10,12) ->
(3,4)`, the margin window `24 < margin < 25 -> 23 < margin < 26`, the
`N^2` coefficient window, and the "Cramer bound `< 1`" mutation is not
unique.

Further limits: `Ee` mixes exact Fractions with **floats** for the
half-integer powers `N^{1-n/2}` (`Fraction ** Fraction` returns a float),
so the note's "exact rational inequalities" is wrong; `Ee(60000,1) < 3*10^-3`
is not asserted; block `[E]` skips pairs beyond the support, so the lower
side there is unchecked; and the `Ee` constants inherit R-X7-1.

**R-X7-6 (applied to the note text).** The note's mutation sentence is
narrowed to what the committed mode does, and the check count and runtime
in the gap-map paragraph are corrected to `43584` and 3 min 35 s.

## 11. Repairs applied

All are applied in [x10-o4-law7-506.md](x10-o4-law7-506.md) Section 11
(dated) and marked inline where the text is changed:

- **R-X7-1** (Theorem 7.1 and Section 3): the Cauchy remainder has no
  `(nmax+1)!`; the `|t| > 1` tail row drops a `2 pi`; `Ee(60000,1) =
  2.15*10^-3` with the display and `0.1218` with the corrected Cauchy term,
  so the quoted `3*10^-3 / 4*10^-4 / 2*10^-5` are not established; `q_3`,
  `q_4` and `C_rem` are confirmed.
- **R-X7-2** (Proposition 7.2): the coefficient `-6 c_3/(N^{3/2}
  kappa_2^{3/2})` versus its contribution `-6 c_3/(N^2 kappa_2^{3/2})`.
- **R-X7-3** (Theorem 7.4): `s = 7.09` is `log(p_0/p_1)`, not the optimal
  tilt `8.188...`; `I(u) = 0` for `u <= mu` and `I(u) = +infinity` for
  `u > 2`.
- **R-X7-4** (Theorem 7.5): `A_max -> A_M`; item (2) is false (exact
  counterexample `(1/2,1/2)`); the Cauchy-Schwarz boundary; the constant is
  `S_1(gA_4)`, not `1 + I_d + p_0` (off by `2 p_2`); no equality at `N = 1`;
  the uniform bound is computed exact on `1 <= N <= 40` only.
- **R-X7-5** (Proposition 7.3, Status, Section 10): the `N_main` monotonicity
  and the `1321802` threshold.
- **R-X7-6** (the verifier paragraph and the gap-map numbers): the aborted
  mutation mode, the survivors, the float powers, `43584` checks, 3 min
  35 s.

## Ledger

- **Question.** Is the O4 law7 note correct at its stated scope: Theorem
  7.1 (second-order Edgeworth with an explicit remainder), Proposition 7.2
  (the odd correction does not cancel), Proposition 7.3 (the Gaussian main
  term exceeds the `(MI)` margin), Theorem 7.4 (Cramer), Theorem 7.5 (the
  uniform Fisher bound), the exact `(MI)` table, the obstruction and the
  scope?
- **Result.** Yes after repairs R-X7-1-R-X7-6, except Theorem 7.5, which
  is FAIL as stated: its convolution inequality is false (exact
  counterexample) and its constant is not proved. Independently confirmed:
  the chain laws and cumulants, `q_3/q_4`, `C_rem`, `N_main` (both values),
  the odd-correction identity and its sign, the Cramer bound and rate
  function, the `(MI)` table on `3 <= N <= 200` for both laws with the
  exact `b_j`, and the `N^2` coefficient `1.2122` at `N = 1000`. Corrected:
  the Cauchy factorial, the tail factor, the tilt, `A_max`, the constant,
  the `N_main` monotonicity, and the verifier's mutation mode.
- **Epistemic class.** Independent audit with exact computation; the note
  under audit remains a partial research note: `(Info-Upper)` is a
  conjecture and O4 is OPEN.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the `B = L`
  slice; `m = 4`, `N = e - 3`, `D' = e + 1`, `d in {e, D'}`; Lemma L1,
  Lemmas C0/X1-X3 and the SEQ-TC framework at their audited scopes; the
  repairs R-L1-R-L5, R-A1-R-A4, R-X3-1-R-X3-11, R-X4-1-R-X4-12 and
  R-X6-1-R-X6-10 stay in force.
- **Evidence.** [verify_506_x10_o4_law7_audit.py](verify_506_x10_o4_law7_audit.py)
  (`43766` exact checks, about 2.5 min, 50 MB peak, standard library only, 13 of 13
  own mutations caught); the rerun and mutation runs of the author's
  verifier.
- **Failed approaches.** The naive discrete Fisher contraction of
  Theorem 7.5(2) (false); the term-by-term Edgeworth bound with the
  displayed `Ee` (the Cauchy constant is short by `(nmax+1)!`); the
  Gaussian-main-term route below `N = 1321802` (Proposition 7.3, sharpest
  `b_1`); a larger exact `(MI)` computation to `N = 29763` (cubic cost).
- **Recommended next packet.** Prove `S_1(N) <= 1 + C/N` (or the two-sided
  `(MI)`) by a stability argument for the Fisher inequality or a
  saddle-point estimate on the exact sum, and repair or retire
  Theorem 7.5.
- **Branch and commit.** `research/506-s50-o4law7audit-20261218`, based on
  `origin/research/506-s50-o4law7-20261218` (`010d7d10`) with
  `origin/optimal-noisy` merged first; signed commit per `AGENTS.md`,
  pushed by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-X7-1-R-X7-6 (applied on this audit branch); every packet item passes after the repairs except item 5, Theorem 7.5, which is FAIL as stated and is repaired by narrowing it to a finite computation, and O4 stays **OPEN**.

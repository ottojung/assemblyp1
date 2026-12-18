# Independent audit of the O4 law9 note: the exact reformulations, the half-step saddle point and its crossover, the comparison obstruction, and the proved finite range (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs R-O4L9-1-R-O4L9-5
(applied on this audit branch)**. No general lower bound; no milestone
completion; `(Info-Upper)` stays a **conjecture** and `O4` stays **OPEN**.
Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. Session 50, 2026-12-18, branch
`research/506-s50-o4law9audit-20261218`, based on
`origin/research/506-s50-o4law9-20261218` (`49ebba62`) with
`origin/optimal-noisy` merged first. I did not write the audited note and I
did not reuse its verifier code.

Audit target: [x10-o4-law9-506.md](x10-o4-law9-506.md) at
`origin/research/506-s50-o4law9-20261218` (`49ebba62`), author verifier
[verify_506_x10_o4_law9.py](verify_506_x10_o4_law9.py). Rerun on this
machine: `--quick` `OK: 45358 exact checks passed` in 33.1 s;
`--sweep 41:200` `OK: 40320 exact checks` in 2.2 s; `--pin 3000`
`N(S_1-1) = 1200.778686087` in 252 checks; `--mutations` `13 of 14
mutations caught` after the harness repair R-O4L9-4 (before it, `14 of 14`
vacuously, see item 8); the default run and `--pin 10^5` were killed by the
environment (`SIGKILL`, no output), as the note itself records for long
runs.

Companion verifier of this audit:
[verify_506_x10_o4_law9_audit.py](verify_506_x10_o4_law9_audit.py),
written from the definitions and sharing no code with the author's
verifier: the `m = 4` chain laws enumerated from the substitution model, the
cumulants from the log series written here, the coefficients of `law^N` from
the forward Riccati recurrence, an own `Decimal` certified stream at
precision 50 with its own error analysis (`EPS = 64 M u`, derived below),
own rational exponential/logarithmic brackets, and exact `Fraction`s for
every comparison. Default run: `OK: 80627 exact checks passed` in 94.5 s
(37 MB peak RSS; 79.7-153.7 s depending on load), including the exact moment-bound range
`[278, 57401]`, the crossover brackets, the obstruction profile, the exact
all-pairs table on `[3,40]` and a certified sample of 151 points of
`[41,4000]` plus `N = 1000, 5000` for both bulk laws. `--quick`: `15341`
checks in 23.2 s. `--mutations 0:20`: `20 of 20 mutations caught`.
`--far 100000`: both laws certified in 130.1 s, `N(S_1-1) =
1200.7782943...`.

Labels as in the audited note: **proved here**, **imported audited**,
**computed exact** (evidence for the displayed instances only), **computed
certified interval**, **computed float** (evidence only), **heuristic**
(never a premise), **conjecture** (never a premise), **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Lemma 9.1 (the shifted form `S_1 = sum_{k<M} A_k^2/A_{k+1}`, the chi-square identity with boundary terms, the translation symmetry, `E_A[rho] = 1 - A_M`, the `E_A[rho f]` identity), each proof line and each identity exactly at small `N` | **PASS** (all four parts and all proof lines are correct: (1) is the index shift `sum_{k=0}^{M-1} A_k^2/A_{k+1} = sum_{k=1}^{M} A_{k-1}^2/A_k`; (2) expands `sum_{k=1}^M (A_{k-1}-A_k)^2/A_k = S_1 - 2(1-A_M) + (1-A_0)`, giving `S_1 - 1 = chi^2 + A_0 - 2 A_M`; (3) is the same sum shifted; (4) is `sum_k A_k rho(k) f(k) = sum_k A_{k-1} f(k) = sum_i A_i f(i+1)` for `i <= M-1`, the `f(M+1) = 0` convention making the last term vanish. Reproduced with my own exact `Fraction`s for `N = 1..10`: the shifted form, both chi-square sides and their equality, the boundary identity, the mean and the shift identity for three different `f` (including `f = rho` and a constant `f`)) |
| 2 | Lemma 9.2 (the moment-generating identity for every rational `c`): the proof, and exact checks at small `N` and several rational `c` | **PASS** (the proof is one line: `sum_k A_k e^{ck} = phi(e^c)^N` since `A = gA_4^N`, `phi(c) = p_0 + p_1 e^c + p_2 e^{2c}`; verified with my own exact integer coefficients at `N = 1..10` in the exact generating form `sum_k A_k t^k = (p_0+p_1 t+p_2 t^2)^N` at `t = 5/3, -2/7, 1`, and in the mgf form `e^{-cN mu} phi(c)^N` with rigorous rational `e^c` brackets at `c = 1/7, 2/5, -1/3`) |
| 3 | Proposition 9.3 (half-step saddle point): the derivation line by line, the hypothesis `A_{k-1}/A_k <= exp((k - 1/2 - N mu)/V + eta)`, the conclusion, the conditionality, the exact cumulants, and an independent recomputation of the crossover | **PASS with repair R-O4L9-5** (the derivation is correct: `S_1 = sum_k A_k rho(k)^2 <= e^{2eta} sum_k A_k e^{2Phi(k)}`, `2Phi(k) = 2(k-Nmu)/V - 1/V`, Lemma 9.2 at `c = 2/V` gives `e^{-2Nmu/V} phi(2/V)^N`, and `N(log phi(t) - mu t) = N sum_{r>=2} kappa_r t^r/r!` with `N kappa_2 t^2/2 = 2/V`; the proposition is explicitly titled "conditional on the comparison" and the proof says "Suppose". The cumulants are exact: `kappa_1 = 1/1200`, `kappa_2 = 10793/12960000`, `kappa_3 = 1077901/1296000000`, recomputed from the model (and `kappa_4`, `kappa_5`). My own crossover with my own `kappa_r` (`r <= 16`) and my own rational remainder: `exp(E) - (1+1225/N)` is `+2.360e-11` at `N = 110449` and `-1.988e-9` at `110450`, positive at `30000, 10^5` and negative at `2*10^5`; `1/V = 0.0108717...`, `1225/N = 0.011091...`, the `kappa_3` exponent term `1.9*10^6/N^2` at `N = 110450` all reproduce. R-O4L9-5: the hypothesis is written "for every `k` with `A_k > 0`", which includes `k = 0` where `rho(0) = A_{-1}/A_0` is undefined; it must be `1 <= k <= M` (the `S_1` sum starts at `k = 1`)) |
| 4 | The obstruction (Section 4): recompute `max_k (log rho(k) - Phi(k))` exactly at `N = 3000` and by a certified stream at `10^4, 3*10^4`, hence `N * max`; confirm the comparison is false (airtight: a true comparison would close the route); confirm the loss `e^{2 eta}` exceeds the margin `24.22/N` at every computed point | **PASS with repairs R-O4L9-1, R-O4L9-2** (the numbers reproduce: `0.1821918635` at `k = 3`, `0.0591391` at `k = 8`, `0.0199870` at `k = 25`, so `N * max = 546.58, 591.39, 599.61`; my exact rational brackets at `N = 3000` give `log rho(2)-Phi(2) = 0.1767268...`, `log rho(3)-Phi(3) = 0.1821918...`, and `log rho(3) - Phi(3) > 0.182 > 0` is an airtight exact bracket, so `(C_0)` is **false** - a true comparison would indeed have closed the route; the far tail is `-1191.39` at `k = M = 3000`, `k_T = 46.2056...`, and `e^{2 eta} > 1 + 24.2217/N` at all three points, as does `N e^{2 eta} > N + 24.2217`. But R-O4L9-1: the note says `N(S_1-1) = 1208.23` at `N = 3000`, which is `1200.7786860...` (`--pin 3000` and my own stream agree to the last displayed digit), and R-O4L9-2: the displayed `-c_3 H_3'(z)/sqrt V ~ -kappa_3/(2 kappa_2^2 N) = -54.7/N` is `-599.6/N`; the exact maximum `546.6/N` is the same magnitude as the `H_3` term alone (`600.6/N` at `k = 3`), so the conclusion that the increment has an `O(1)` coefficient is supported rather than weakened) |
| 5 | Theorem 9.4 (the Riccati denominator bound and the finite range): the proof, `Q = 3.2711...`, `c = 1/16`, the tail, the range `278 <= N <= 57401`, whether the verifier evaluates that range, the endpoint values, and the labelling | **PASS** (the proof is correct line by line: `rho(k) = k p_0/(p_1(N-k+1) + p_2(2N-k+2) rho(k-1)) <= k p_0/(p_1(N-k+1))` for `k <= N+1`; on `k <= K0 = floor(cN)`, `N-k+1 > N-k` and `(1-x)^{-2} = sum (r+1)x^r <= 1 + 2x + Qx^2` on `[0,c]` with the `r >= 2` tail `x^2 sum (i+3)x^i <= x^2 (3-2c)/(1-c)^2`; the extension to all `k` is a polynomial factor; the tail uses `rho` nondecreasing, `rho(M) = N p_1/p_2` and Theorem 7.4 with the tilt `s = 4`. `Q = 736/225 = 3.27111...`, `c = 1/16`, and the raw moment formulas are exact at `N = 3` against the exact coefficients. My own exact rational sweep over **every** `N` in `[278, 57401]` passes with the worst margin `-2.086e-9` at `N = 57401`, and fails at `N = 277` (`+2.39e-2`) and `N = 57402` (`+4.36e-9`). The author verifier evaluates exactly `range(278, 57402)` plus both endpoints; the note states "proved here ... for `278 <= N <= 57401`" and the open range `N >= 57402` in the Status, Section 5, Section 7 and the Ledger) |
| 6 | The certified `(MI)` table: what is exactly certified (`[3, 2041]` with the final verifier, `[3001, 4000]`, the ladder, both bulk laws) versus computed, the `O(N)`-memory stream and its explicit error bound, and the recorded `--far 10^6` kill | **PASS with repairs R-O4L9-3, R-O4L9-4** (the stream is `O(N)` digits of memory per `N` (a window of 10 `Decimal`s and 9 accumulators) and `O(N)` time; its error bound `EPS(N) = 12 M 10^{-38}` is valid: I re-derive the itemisation as below `4M + 27M + 2N + 1 ~ 33.5 M u` with `u = 10^{-39}`, so the note's `42 M u` and my `64 M u` both sit below `120 M u`; `[3,40]` exact reproduces independently for all 55 pairs and both laws, with the suprema `1201.323686...` and `22.462879...` and the `b_j` as exact ceilings; my own stream certifies `Var_j <= b_j^2/N` and the pair lower bound at 151 points of `[41,4000]` (both ends included) and at `N = 1000, 5000, 10^5`, both laws, and reproduces `N(S_1-1) = 1200.779494...` at `1000` and `1200.778294...` at `10^5`. But R-O4L9-3: the author's stream used `gA_4`'s Cramer rate for the `gT_4` rows, so the `gT_4` certifications were not valid (with the correct rate the `s = 8` tilt is useless and the diagonal upper fails at `N = 41`, `j = 1`); and R-O4L9-4: the mutation harness was vacuous. The `--far 10^6` kill is recorded in the Status, Section 6 and the Ledger; the default run is killed on this machine too) |
| 7 | Scope: O4 stays OPEN; `(Info-Upper)` stays a conjecture; no leaf upgraded; milestone 2 not claimed complete; no claim removed by an earlier audit reintroduced; no general lower bound; Theorem 7.5 retired and unused | **PASS** (the Status, Section 7 and the Ledger keep `O4` **OPEN** and `(Info-Upper)` a **conjecture**; no leaf is upgraded and no milestone completion is claimed; Theorem 7.5 is stated retired in Section 1, and every line mentioning it says "retired" or "not used", checked mechanically; the note works only on the `B = L` slice, `e = L/4`, and the obstruction is a route-level negative claim, not a general lower bound ("computed at three points; the all-N statement is not proved"). The repaired imports are used as repaired: the two-sided `(MI)` with `0 <= j, j' <= 9`, `1/kappa_2 = 1200.778282...`, Proposition 8.1 with R-X8-1 and the `(1,1)` margin `24.2217...`, the `N^{-2}` coefficient as a certified interval (R-X8-2), `C_rem` (R-X8-4) and the Gaussian tail (R-X8-5). No removed claim is reintroduced) |
| 8 | The verifier: rerun (`--quick`, default, `--mutations`, `--far` if affordable); the checks test the stated claims at the stated strength and are not vacuous (further mutations, statement-level ones); single values pinned by exact parsing rather than substring tests | **PASS with repairs R-O4L9-3, R-O4L9-4** (reruns: `--quick` `OK: 45358` checks in 33.1 s; default and `--pin 10^5` killed by the environment; `--sweep 41:200` OK; `--pin 3000` OK; after the repairs `--sweep 41:600` passes both laws (`141120` checks, 61.2 s) and `--mutations` catches 13 of 14. The chained blocks are real computations. Deficiencies: R-O4L9-3 (the `gT_4` Cramer rate), R-O4L9-4 (mutants written outside the note's directory, so block `[F]`'s missing-note failure "caught" every mutant; with the mutant next to the note, mutation 8 - a tightened `0.1821` window - survives), plus two recorded limits: block `[F]` pins values by substring (`"110450"`, `"278 <= N"`, `"0.182191863"`, `"42 M u"`, ...) rather than exact parsing, and `if K + 1 > N // 1200` is always true (`N//1200 <= N < N+2`), so its `else` branch is dead. My eight further statement-level mutations of the author's verifier all survive (`tau` pair lower check slackened, the `an >= 0` positivity check removed, the crossover target slackened, the `k = 2` window slackened, the `k in (1,5)` negativity list shortened, the Cramer argument `K-j` instead of `K-j+1`, `MU` changed by `p_2`, the `gT_4` supremum comparison removed): the windows and tails have large margins. The note's `12 of 12` in the gap map is stale: the final verifier defines 14 mutations) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4L9-1-R-O4L9-5 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.>>

## 1. Method and scope

I read the target from scratch on its branch and did not write it. Before
judging it I read the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the O4
entry of [m2-gap-map-506.md](m2-gap-map-506.md), and the earlier law notes
with their reviews:
[x10-o4-law-506.md](x10-o4-law-506.md) /
[x10-o4-law-506-review.md](x10-o4-law-506-review.md) (R-L1-R-L5),
[x10-o4-law3-506.md](x10-o4-law3-506.md) /
[x10-o4-law3-506-review.md](x10-o4-law3-506-review.md) (R-X3-1-R-X3-11),
[x10-o4-law4-506.md](x10-o4-law4-506.md) /
[x10-o4-law4-506-review.md](x10-o4-law4-506-review.md) (R-X4-1-R-X4-12),
[x10-o4-law6-506.md](x10-o4-law6-506.md) /
[x10-o4-law6-506-review.md](x10-o4-law6-506-review.md) (R-X6-1-R-X6-10),
[x10-o4-law7-506.md](x10-o4-law7-506.md) /
[x10-o4-law7-506-review.md](x10-o4-law7-506-review.md) (R-X7-1-R-X7-6), and
[x10-o4-law8-506.md](x10-o4-law8-506.md) /
[x10-o4-law8-506-review.md](x10-o4-law8-506-review.md) (R-X8-1-R-X8-6).
Their repairs stay in force; the target reintroduces none of the repaired
statements. Theorem 7.5 is retired and the target does not use it.

The target has no verdict table of its own, so I checked every numbered
claim of its Status and every lemma, proposition, theorem and computation
of its Sections 2-8.

## 2. Item 1: Lemma 9.1 (PASS)

Line by line as in the verdict table. The one convention that matters: `rho(0)`
does not exist, and every sum below starts at `k = 1`, so nothing depends on
it. Exactly checked for `N = 1..10` (the shifted form, `chi^2(A(.-1)||A) =
chi^2(A||A(.+1))`, `S_1-1 = chi^2 + A_0 - 2A_M`, `E_A[rho] = 1-A_M`, and
`E_A[rho f] = E_A[f(X+1)]` for `f = rho`, a constant and a quadratic).

## 3. Item 2: Lemma 9.2 (PASS)

Exactly checked for `N = 1..10` at `t = 5/3, -2/7, 1` (the generating form,
which is the identity at `t = e^c`) and with rigorous `e^c` brackets at
`c = 1/7, 2/5, -1/3`.

## 4. Item 3: Proposition 9.3 and the crossover (PASS with R-O4L9-5)

The derivation is correct and explicitly conditional. The Gaussian reading
is exact: for `A_k` proportional to `e^{-(k-mu)^2/(2V)}`, `rho(k) =
e^{(k-1/2-mu)/V}`, so `(C_0)` is an equality there, and `S_1 = e^{1/V}`
(checking `A_k rho(k)^2 = e^{1/V} A_{k-2}` termwise and summing). The
Poisson reading is exact too: `rho(k) = k/lambda` termwise, hence `S_1 =
1 + 1/lambda`. Without the half-step the same computation gives `e^{2/V}`.

The crossover is an independent certified reproduction: my `kappa_r` from
the log series, my own rational Taylor remainder with the Cauchy bound on
`|z| = 8` (`|log phi| < 7` there, since `|phi|` lies between `0.029` and
`4.17`, with no zero in `|z| <= 8` because the zeros are at `Re z =
log sqrt(p_0/p_2) = 8.188...`). The margin `+2.360e-11` at `110449` and
`-1.988e-9` at `110450` also match the note's `2.4*10^-11` and
`-2.0*10^-9` after rounding, and the note's own radius-`1/4` remainder
agrees with mine where both are valid (`4t < 1`).

**R-O4L9-5.** `(C_eta)` is written for every `k` with `A_k > 0`, but
`A_0 > 0` and `rho(0) = A_{-1}/A_0` is undefined; the hypothesis is needed
for `1 <= k <= M` only (the `S_1` sum starts at `k = 1`).

## 5. Item 4: the obstruction (PASS with R-O4L9-1, R-O4L9-2)

Reproduced with my own exact coefficients at `N = 3000` (rational `log`
brackets from the atanh series) and my own 60-digit stream at `10^4` and
`3*10^4`:

```
N        max_k (log rho(k) - Phi(k))    argmax k    N * max
3000     0.1821918635...                3           546.58
10000    0.0591391000...                8           591.39
30000    0.0199870305...                25          599.61
```

The negative claim is airtight: at `N = 3000`, `k = 3`, the exact rational
bracket gives `log rho(3) - Phi(3) > 0.182 > 0`, i.e. `rho(3) > e^{Phi(3)}`,
so `(C_0)` is false (and a true comparison would indeed close the route).
The error is negative at `k = 1` (`-0.1164...`) and very negative in the far
tail (`-1191.39` at `k = M`), so the Gaussian ratio is neither a uniform
upper nor lower bound. `k_T = 46.2056...` at `N = 3000`, so `(C_0)` holds for
every `k >= 47` by the trivial bound. At all three points `e^{2 eta} >
1 + 24.2217/N` and `N e^{2 eta} > N + 24.2217`, so the loss exceeds the
margin in both readings.

**R-O4L9-1.** `N(S_1-1) = 1208.23` at `N = 3000` is wrong. The final
verifier's `--pin 3000` prints `1200.778686087` and my stream brackets the
same value; the exact limit reading is `1/kappa_2 + 1.21/N = 1200.778686...`.

**R-O4L9-2.** `-kappa_3/(2 kappa_2^2 N) = -54.7/N` is `-599.6/N`:
`kappa_3/(2 kappa_2^2) = 1077901*64800/116488849 = 599.6...`. The `H_3`
increment alone at `k = 3` is `3 c_3/sqrt(NV) = 600.6/N`, the same
magnitude as the exact maximum `546.6/N`, so the qualitative conclusion
(the increment is `O(1/N)` with an `O(1)` coefficient) is confirmed.

## 6. Item 5: Theorem 9.4 (PASS)

The proof is correct as summarised in the verdict table. The range was
recomputed exactly with `Fraction`s at every `N` (not sampled): all of
`[278, 57401]` passes; `277` and `57402` fail; the worst margin is
`-2.0855e-9` at `57401` (the note's `2.1*10^-9`). The verifier's
non-quick `block_G` evaluates exactly `range(278, 57402)` and asserts both
endpoint failures; the note labels the result a proved finite range and
states the open range `N >= 57402`. The constant is genuinely above one:
`(p_0/p_1)^2 (mu^2 + 2 mu^3 + Q mu^4) = 1.0003708...`, and the exact-series
limit `(p_0/p_1)^2 mu^2/(1-mu)^2 = 1.000370...` is also above one
(heuristic reading, as labelled).

## 7. Item 6: the certified table (PASS with R-O4L9-3, R-O4L9-4)

What I verified independently: `[3,40]` exact for all 55 pairs and both
laws; the suprema and `b_j` as exact ceilings; `gT_4`'s suprema below
`gA_4`'s; the stream (O(N) memory) at 151 points of `[41,4000]` and
`1000, 5000, 10^5`, both laws, with `Var_j <= b_j^2/N` and
`tau_j + tau_{j'} <= b_j b_{j'}/N`; `N(S_1-1) = 1200.779494...` at `1000`
and `1200.778294...` at `10^5`.

The error bound: with `u = 10^{1-P}` the Riccati chain costs at most
`N u + 4k u` per coefficient (`k <= M` steps: two products, one addition,
one division), the ratio terms `9 x (2 x 5M u + 5M u)` for the accumulation,
`N` for each of `c_0 = p_0^N` and `D = 60^{4N}`, and one for the final
ratio: below `33.5 M u = 0.335 M 10^{-38}`. The note's itemisation (`42 M
u`) and my charge (`64 M u`) are both inside `12 M 10^{-38} = 120 M u`, so
the claim holds with a factor above 3 to spare.

**R-O4L9-3.** The author's `kernel_diagonals` calls
`cramer_rate_lower(F(K-j+1, N))` without the law, so the `gT_4` rows use
`gA_4`'s `psi(8)` and hence `gA_4`'s rate function - an unsound tail bound
for `gT_4`. With the law passed, `psi_T(8) = 2368.75...`, so the single
tilt `s = 8` gives a negative "rate" and the diagonal upper fails at
`N = 41`, `j = 1`: the `gT_4` rows were never validly certified by this
verifier. Repaired by passing the law and taking the best of the grid
`s in {1,2,4,8}`; after the repair `--sweep 41:600` passes both laws. (The
same call is at `verify_506_x10_o4_law8.py` line 211, merged; the law8
audit certified `gT_4` with its own stream, so no merged conclusion rests
on it.) I also note that `if K + 1 > N // 1200` is always true, so the
`else` branch is dead code.

**R-O4L9-4** (mutation harness). See item 8.

What remains in the environment: the default run, `--pin 10^5` and
`--far 10^6` are killed (`SIGKILL`) on this machine; the note records the
`10^6` kill. `[2042,4000]` and the ladder points `10^4, 2*10^4, 5*10^4` are
said to be verified with an earlier revision of the stream; with the
repaired final verifier only `[41,600]` was rechecked here, and my own
stream covers the sample above.

## 8. Item 7: scope (PASS)

`O4` stays **OPEN**, `(Info-Upper)` stays a **conjecture**, `(Info-Off)` is
untouched, Corollary 6.2 stays conditional, no leaf is upgraded and
milestone 2 is not claimed complete. Theorem 7.5 is retired and unused. No
claim removed by an earlier audit is reintroduced, and no merged theorem is
contradicted.

## 9. Item 8: the verifier (PASS with R-O4L9-3, R-O4L9-4; limits recorded)

Reruns as in the verdict table. The substantive blocks are real
computations: chain laws against `4^4` enumeration, `[B]` the exact
identities, `[D]` the crossover, `[E]` the obstruction, `[G]` the moment
range, `[C]` the certified sweep.

**R-O4L9-4.** In mutation mode the mutant is written to the system
temporary directory. Block `[F]` resolves the note relative to the mutant's
own `__file__`, so it fails on the missing note and **every** mutant counts
as caught: `14 of 14` is vacuous. Running with `TMPDIR` set to the note's
directory (or after the repair) gives `13 of 14`, with mutation 8 (the
lower end of the `k = 3` window tightened from `0.182` to `0.1821`)
surviving.

Recorded limits. Block `[F]` pins single values by substring rather than
exact parsing; the audit's verifier parses them with regular expressions and
compares numerically. Eight further statement-level mutations of the
author's verifier all survive, because the windows and tail bounds have
large margins. The gap map's law9 progress paragraph says `12 of 12
mutations caught`, but the final verifier defines 14.

## 10. Repairs applied

The note repairs are in [x10-o4-law9-506.md](x10-o4-law9-506.md) Section 9
(dated) and marked inline where the text changed; the verifier repairs are
in [verify_506_x10_o4_law9.py](verify_506_x10_o4_law9.py) with comments.

* **R-O4L9-1** (Section 4 item 3): `N(S_1-1) = 1208.23` at `N = 3000` is
  `1200.778686...`.
* **R-O4L9-2** (Section 4 item 3): `-54.7/N` is `-599.6/N`.
* **R-O4L9-3** (verifier): the Cramer rate is computed with the law and a
  tilt grid.
* **R-O4L9-4** (verifier): mutants are written next to the note.
* **R-O4L9-5** (Proposition 9.3): the comparison hypothesis is for
  `1 <= k <= M`.

## Ledger

- **Question.** Is the O4 law9 note correct at its stated scope: the exact
  reformulations of `S_1`, the mgf identity, the conditional half-step
  saddle point and its crossover, the pointwise-comparison obstruction, the
  Riccati denominator bound on a finite range, the certified table, the
  scope and the companion verifier?
- **Result.** Yes after repairs R-O4L9-1-R-O4L9-5. Independently
  reproduced: the chain laws from the model, the cumulants, the identities
  of Lemmas 9.1-9.2 exactly, the crossover (`110449` above, `110450`
  below, margins `2.36e-11` / `-1.99e-9`), the obstruction profile
  (`0.18219, 0.05914, 0.01999` at `k = 3, 8, 25`), the exact moment-bound
  range `[278, 57401]` with both endpoint failures, the exact `[3,40]`
  table and its suprema, and the stream at a sample of `[41,4000]` plus the
  ladder points `1000, 5000, 10^5` for both laws. Corrected: the
  `N = 3000` kernel value, the `H_3` increment, the comparison hypothesis
  range, the `gT_4` Cramer rate and the vacuous mutation harness.
- **Epistemic class.** Independent audit with exact rational computation
  and rigorous intervals; the target remains a partial research note:
  `(Info-Upper)` is a conjecture and O4 is OPEN.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the `B = L`
  slice; `m = 4`, `N = e-3`; the imports at their audited scopes; the
  repairs R-L1-R-L5, R-X3-1-R-X3-11, R-X4-1-R-X4-12, R-X6-1-R-X6-10,
  R-X7-1-R-X7-6 and R-X8-1-R-X8-6 stay in force.
- **Evidence.** [verify_506_x10_o4_law9_audit.py](verify_506_x10_o4_law9_audit.py)
  (`80627` exact checks, 94.5 s default, 37 MB peak, standard library
  only; `--quick` `15341` in 23.2 s; `20 of 20` own mutations caught;
  `--far 100000` in 130.1 s); the reruns, chunks and mutation runs of the
  author's verifier.
- **Failed approaches.** The first-order pointwise comparison (false, as the
  note shows and I confirm); the uniform Fisher/convolution inequality
  (false, retired); the two-sided Edgeworth with the explicit remainder
  (obstructed below `N ~ 2.1*10^8`); a naive exact table at large `N`
  (cost).
- **Recommended next packet.** As the note: a sharp form of the moment
  bound (a constant below one), a weighted second-order saddle point with an
  explicit remainder, or a Riccati stability argument; before extending the
  certified table further, repair the `gT_4` tail bound (R-O4L9-3) and
  verify the remaining ladder points with the repaired final verifier.
- **Branch and commit.** `research/506-s50-o4law9audit-20261218`, based on
  `origin/research/506-s50-o4law9-20261218` (`49ebba62`) with
  `origin/optimal-noisy` merged first; signed commit per `AGENTS.md`,
  pushed by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4L9-1-R-O4L9-5 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.

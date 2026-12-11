# Independent audit of the R2 low-distance note (`r2-low-distance-506.md`) (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-r2laudit-20261211`, based on `origin/optimal-noisy` at
`914a27ed`. The auditor wrote neither the audited note nor its verifier. The
audited objects are `docs/research/r2-low-distance-506.md` and
`docs/research/verify_506_r2_low_distance.py`, fetched from
`origin/research/506-s49-r2low-20261211` at `7b90c7f7` (one commit on top of
the then-current `origin/optimal-noisy`; the branch was not edited).

Context read on `origin/optimal-noisy`: [r2-gamma-band-506.md](r2-gamma-band-506.md)
with [r2-gamma-band-audit-506.md](r2-gamma-band-audit-506.md) (`B_gamma`,
`Clust_gamma`, the `Bcap = 4000` repair, the three `Clust` budget-line
repairs); [r2-residual-band-506.md](r2-residual-band-506.md) with
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md) (the
decomposition, `F_L`, the `theta`-gap lemma, the `61/240` method boundary,
the TV-exponent and `|S| >= 130` repairs); [composition3-promise-506.md](composition3-promise-506.md)
with [composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `X8'`, `X5(2)`, `X5(3)`, `X2'(c)`);
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md) (`Clust`, `t0 = 3`,
`nb = u+1`, the two-binomial capture law, A.2.1-A.2.8);
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with
[middle-band4-audit-506.md](middle-band4-audit-506.md) (`LenCert`, `(C1)`,
Lemma 6.1); [r2-composite-check-506.md](r2-composite-check-506.md) with
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md) (the
two-point bound at `N*`, the oracle Bayes test at `6 N*`);
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) Sec. 7
(`X5(2)`, `c_B = 1/52500`); [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
(`X5(3)`); [r2-length-composite-506.md](r2-length-composite-506.md) with
[r2-length-composite-audit-506.md](r2-length-composite-audit-506.md) (`B*`, its
Sec. 6 repairs, the `J <= min(Bcap,Kguard)` length guards).

Controlling plan and scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2; exactly `epsilon = 1/20`; primitive circular
singleton own-length `L`-spectrum fibre truths with unknown `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; `N_A <= C N*` uniformly in `B >= L`,
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)`). This audit settles no
milestone, supplies no estimator, proves no general lower bound, and makes no
Lean claim.

Companion finite verifier:
[`verify_506_r2_low_distance_audit.py`](verify_506_r2_low_distance_audit.py)
(standard library only; an independent re-implementation importing neither
the audited verifier nor any shipped verifier; exact integer/`Fraction`
arithmetic; 4893 checks, ends `r2-low-distance audit checks passed`).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Imports used at their audited, corrected statements with hypotheses met | **PASS with repairs** (Sec. 2): `X5(2)`, `X5(3)`, the two-point bound and the `B*` guards are used correctly; the `Clust` pruning line repeats the audit-repaired `p_ma`-for-`q1` step, the `R_j <= 2jh` budget is still uncharged, and one `192 B^4/L` line should read `384`. |
| 2 | `B_gamma2` promise-certified on `H_low`, `C0 = 10^10`, `c_q = 4.2e9`, `N_q = ceil(30000 B^4(u+1)/L)`, `N_q <= c_q N*` | **PASS with repairs** (Sec. 3): the constants, the `X5(2)` chain, `C0 c_B/30000 = 400/63`, the gap margin `M = 171/2500`, `theta > 1/10`, and the `L = 400` endpoint are correct; the `(P-complete)` half inherits the `Clust` pruning repair of item 1, the `3 tau` margin is not displayed, and the `m'` guard is `m'L >= 6000 Bcap^3`, not `6000 Bcap^3`. |
| 2a | Gap margin `M = (6/5)gamma - (53/20)theta - 1/25`, its `theta > 1/10` requirement, the `L = 400` endpoint | **PASS with one arithmetic repair** (Sec. 3.4): `M(8/25,13/125) = 171/2500`; `theta > 1/10` is exactly the bad-index condition; `M(61/240,1/10) = 0`; at `L = 400` no `theta` works for `gamma <= 31/100`. The displayed `(gamma-2theta)L - 1 >= 44` is false: the value is `219/5 = 43.8`. |
| 3 | Worst-case `O(nL)` word-RAM time | **PASS** (Sec. 4). |
| 4 | The negative claims below `8/25`: `F_L`, the `(C1)`-word, and the failure of the nearest-distance route below `61/240` | **PASS** (Sec. 5): `F_L`'s partner distance `2` and `sum delta = 1` hold at `L = 27,30,50,400`; every final separation check rejects it; `(C1)` arithmetic holds; the `61/240` algebra is exact (a method boundary, not a lower bound). |
| 5 | `(LOW-ML)`, `(LOW-ML-STAT)`, `(LOW-ML-ALG)` stated exactly, and honesty about what remains of `R2` | **PASS with repairs** (Sec. 6): the statement is a genuine open target, but it ranges over `C_506(B)` (so it presumes `B`, which the estimator does not get), is stated only for `L >= 400`, and "the ML word" needs a tie convention; the `R2` partition and the open list are otherwise honest. |
| 6 | The audited verifier runs, its 2883 checks are meaningful, exact arithmetic where claimed | **PASS with repairs** (Sec. 7): it runs and ends `r2-low-distance checks passed (2883 checks)`; the arithmetic is exact except the declared KL floats; but the `eps_L` endpoint and the range endpoint are transcribed too weakly (they do not test the claimed inequalities), and the delta pattern at `L = 400` is not checked. |
| 7 | Merge safety | **PASS** (Sec. 8): the branch is one commit on top of the current tip, `git merge-base` is the tip, and `git log origin/optimal-noisy..BRANCH \| grep -c 'Merge pull request'` is `0`. |

Headline: **the core mathematics stands after repairs.** The new gap at
`gamma = 8/25`, `theta = 13/125` (`>= delta-bar/27`), the `B_gamma2` constants
and `N_q <= c_q N*`, the Definition-P soundness conversion at `1/20`, the
`61/240` boundary, and the `F_L`/`(C1)` negative statements are correct. The
two substantive repairs are the `Clust` pruning line (the audited correction
was not applied, and the note's own `q1 <= 2^{-L/8}` is too lossy there) and
two mis-transcribed endpoint checks in the verifier. Full `X8'`, the
`61/240 < gamma < 8/25` sub-band, `(C1)`-word and `(G<400)` remain open;
milestone 2 is not complete.

## 1. Method

I re-derived each analytic claim from the definitions and the cited audited
statements before reading the audited verifier. I ran the audited verifier
separately: `python3 verify_506_r2_low_distance.py` prints
`r2-low-distance checks passed (2883 checks)`. I then inspected every block
against the claim it names and recomputed the finite constants
independently in `verify_506_r2_low_distance_audit.py`. No verdict rests on
agreement between agents: each is either a re-derivation in this note or an
exact finite computation in my verifier.

## 2. Item 1: the imports

### 2.1 `X5(2)` and `X5(3)`

`X5(2)` is `N*(B,L,delta) >= c_B B^4 t/L` for `B > L` with `c_B = 1/52500`
([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
Sec. 7: `N* >= (ln 2)/(684 v5) B^4 t/L`, `v5 = 45472/855`). The hypothesis
`B > L` is met on `H_low`: `S in R2` gives `|S| >= ceil(6L/5) > L` and
`B >= |S|`. The constant is valid because
`(ln 2)/(684 v5) >= 1/52500` (the note's use is the audited one).
`X5(3)` is `N*(L,L,delta) >= 10^{-8} L(t + ln L)`
([full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) Sec. 0), quoted
as composition3 `X5` item 3. It is listed as an import; in the `B_gamma2`
argument the `B = L` case needs nothing beyond `Bcap >= L`, so no unproved
use is made of it.

### 2.2 The two-point bound

[r2-composite-check-506.md](r2-composite-check-506.md) Theorem 2.6 and
Corollary 2.7 give, for every pair `S != T` of rotation classes with
`|S|,|T| <= B`, `n0 D(q_S,q_T) >= ((u-2) ln 2)/2` at `n0 = N*(B,L,2^-u)`,
hence both Bayes errors `<= 2^-u` at `6 n0`. The audit
([r2-composite-check-audit-506.md](r2-composite-check-audit-506.md) Sec. 2)
marks it PASS with repairs (a `P`/`Q` interchange in Lemma 2.2's display and
a non-sharp `C0` formula; `C0 = 6` is the minimal integer at `u = 3`). The
note quotes it as an **oracle** test that knows the pair, which is exactly
its scope; it does not claim it is implementable.

### 2.3 `Clust` and `B*` at their repaired scopes

`B*`'s architecture is imported with its Sec. 6 audit repairs, including the
deterministic length guards `J <= Bcap` **and** `J <= Kguard`
([r2-length-composite-506.md](r2-length-composite-506.md) Sec. 4). That is
what lets the returned `g` satisfy the gap lemma's hypotheses
`J = |g| <= Kguard` and `g` simple; the new note does not restate the guards
but says "all other guards ... as in `B_gamma`", and `B_gamma` has them.

The `Clust` import is at the repaired scope of
[r2-gamma-band-audit-506.md](r2-gamma-band-audit-506.md) Sec. 2.5, which records
three budget-line repairs. The new note applies the two-binomial capture law,
`t0 = 3`, `nb = u+1` and the `M2 = 0` event for the majority step, but:

* **First-pass pruning.** The pruning paragraph bounds the loss by
  `J_x p_ma <= 30L p_ma`, arguing that a read is "assigned elsewhere only on
  the pairwise misassignment event ... not on the weaker capture event". The
  audit's repair 1 says the first pass captures a read when it is within
  `k_L` of a seed, so the bound must use `q1`, not `p_ma`. If the leader pass
  assigns to the nearest seed, the `p_ma` argument could be right, but the
  note does not say so and does not address the audit. With the audited
  `q1` form and the note's own proved `q1 <= 2^{-L/8}`, the Markov bound is
  **not** `1/1000`: at `L = 400`, `Kguard = 26214800`,
  `h < Kguard`, `m <= Kguard*60L`, so
  `m h q1 <= 14649 > 6 = 15L/1000` (my verifier). The note's own Chernoff
  method at `gamma = 8/25` gives the much sharper `q1 <= 2^{-71}` (exact
  `Fraction`; about `2^{-71.89}`), and then `m h q1 < 1/100` and
  `P(M >= 15L) <= 1/1000` holds. So the repair is:
  either state the nearest-seed assignment explicitly or use a sharper `q1`
  than `2^{-L/8}`.
* **`R_j <= 2jh`.** The audited Lemma 3.4 absorbs the event that the `j`-th
  read of `x` is processed after more than `2jh` total reads. It is
  `e^{-Omega(L)}`, but it is still not charged in the new note. Charging it
  as a seventh `1/1000` budget still gives `7/1000 < 1/48`.

One displayed line is also numerically loose: "`n_b >= 30000 B^4/L - 1 >=
192 B^4/L`, so `U >= B`". Since `N_A = floor(n_b/2)`, `U >= B` needs
`N_A >= 192 B^4/L`, i.e. `n_b >= 384 B^4/L` (up to lower-order terms). The
actual `30000 B^4/L` is ample, so the conclusion holds; the constant `192`
should be `384` (or the step written as `N_A >= n_b/2 - 1`).

### 2.4 The gap-lemma source

Theorem 4.1 adapts the `theta`-gap of
[r2-residual-band-506.md](r2-residual-band-506.md) Sec. 5.1 at `theta = 13/125`
with the audit's repairs (the Markov-mgf form of Lemma 5.2(a), the TV exponent).
I re-derived all six steps; see Sec. 3.4. The TV coefficient is now derived
correctly: `TV * range <= delta-bar * (16L^2/theta) 2^{-[(6/5)gamma - 2/25]L +
16/5}` with `(6/5)(8/25) - 2/25 = 38/125`, and the endpoint holds with a wide
margin. The residual note's own TV display had the wrong exponent; the new
note does not repeat that error.

## 3. Item 2: `B_gamma2` under Definition P

### 3.1 The statement versus Definition P

`B_gamma2` is `B_gamma` with `k_L = ceil(L/4)`, `Bcap` constant `30000`,
`m'` guard `6000 Bcap^3`, `Sep_{8/25}`, gap `1/27`,
`N_q = ceil(30000 B^4(u+1)/L)`, `C0 = 10^10`, `c_q = 4200000000`
(Theorem 4.2). Definition P
([composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2) requires
`(P-complete)` for every `S in H_q`, `B >= |S|`, `u >= 3`,
`n >= N_q` with `N_q <= c_q N*`, and `(P-sound)` for every truth `|S| <= B`
at `n >= C0 N*`. The note's home class is
`H_low = {S in R2 : L >= 400, dmin(S) >= (8/25)L - 1}`, and it proves both
clauses. The statement's shape matches Definition P; the only notational
slip is `m'` guard `6000 Bcap^3` in the constants table, which the proof
itself uses as `m' L >= 6000 Bcap^3` (i.e. `m' >= 6000 Bcap^3/L`).

### 3.2 `N_q <= c_q N*`

Exactly: `ceil(x) <= 2x` for `x >= 1` (and
`x = 30000 B^4(u+1)/L >= 1` on `H_low`), `(u+1) <= (4/3)u` for `u >= 3`, and
`X5(2)` gives `B^4 u/L <= 52500 N*`. Hence
`N_q <= 2*30000*(4/3)*52500 N* = 4200000000 N*`. My verifier checks the
constant. `c_q` is then `4.2e9`, not the `8.6016e8` of the `7/20` band.

The interface soundness constant: under `n >= C0 N*`,
`nL >= C0 c_B B^4 u = (10^10/52500) B^4 u`, so
`B^4 <= nL/(30000u)` because `C0 c_B/30000 = 400/63 >= 1`; hence
`B <= Bcap` by the definition of `Bcap` (and `B = L` is trivial since
`Bcap >= L`). Both are verified.

### 3.3 Completeness and soundness

* (P-complete): per block `n_b >= 30000 B^4/L - 1 >= 6144 B^4/L`, so
  Theorem 3.1's `Clust` succeeds with failure `<= 1/48`; the purity test
  fails with probability `<= 3/256` (Bernstein with the range term at
  `gamma = 8/25`, `tau <= 1/40` since `m' >= 6000L^2`); total
  `1/48 + 3/256 < 1/24`; the `u+1`-block majority with `p < 1/24` fails with
  probability `<= 2^{-u}` because `D(1/2||1/24) >= ln 2` (`144 >= 92`, my
  verifier). The guards pass by Sec. 3.2 and the `m'` chain
  `6000(202/2250000)^{3/4} <= 6` (`6000^4*202^3 <= 6^4*2250000^3`).
* (P-sound): under the promise `B <= Bcap`, so
  `m'L >= 6000 Bcap^3 >= 6000|S|^3` and `m' >= 6000|S|^3/L`. Theorem 4.1
  gives the mean gap `>= delta-bar/27 >= L/(27|S|)`. On the simulation event
  (`<= 1/256`) a passing purity test needs a `Dbar` deviation
  `>= delta-bar/54`; Hoeffding gives
  `exp(-2m'(delta-bar/54)^2/L^2) = exp(-m'delta-bar^2/(1458L^2))
   <= exp(-m'/(1458|S|^2)) <= exp(-6000|S|/(1458L)) <= exp(-6000/1458)`.
  The last is `<= 1/60`: `e^{6000/1458} >= (245/243)^{500} >= 60` (from
  `e^x >= (1+x/n)^n`, `n = 500`; exact integer check in my verifier). Then
  `1/60 + 1/256 < 1/20`, and the majority over `u+1` blocks with `p < 1/20`
  fails with probability `<= 2^{-u}` because `D(1/2||1/20) >= ln 2`
  (`100 >= 76`).

The `delta-bar/54` deviation presumes the margin `3 tau <= delta-bar/54`.
This is true but is not displayed. Squaring, it needs
`m' >= 656100 |S|^2/L`, hence `|S| >= 109.35` given `m' >= 6000|S|^3/L`;
the benchmark has `|S| >= L >= 400`. It should be stated.

### 3.4 The gap constants

At `gamma = 8/25`, `theta = 13/125 = 0.104`:

* `theta > 1/10`, and `1 - 1/(10 theta) = 1/26 > 0`.
* `2 theta = 0.208 < gamma = 0.32`; `(gamma - 2 theta)L - 1 = 219/5 = 43.8`
  at `L = 400` (the note displays `>= 44`, which is false by `1/5`; the
  positivity and the increment `2 theta L + 1 = 84.2 < gamma L - 1 = 127`
  are unaffected).
* `P = theta L = 41.6`, `P(P+1)/2 = 886.08 >= 400`, and
  `theta^2 L + theta = 4.4304 >= 2`.
* `M = (6/5)(8/25) - (53/20)(13/125) - 1/25 = 171/2500 = 0.0684`.
* `eps_L` endpoint: `4L^2 2^{11/5} <= 2^{ML}` at `L = 400` is
  `2^{27.13} <= 2^{27.36}`, i.e. after raising to the fifth power twice,
  `(4*400^2*50)^25 2^55 <= 2^684` (true, margin `~5.7` bits). The audited
  verifier only checks `A^5 2^11 <= 2^684`: that is the fifth root of the
  needed left side compared with `2^684` instead of `2^{684/5}`, so it is
  far weaker.
* Range endpoint: `4L^2 2^{-[(6/5)gamma - 1/25]L + 11/5} <= 1/100`. The
  correct coefficient is `(6/5)(8/25) - 1/25 = 43/125`; the note displays
  `2/25` (coefficient `38/125`), which is more conservative and still true.
  Fifth-power form: `(4L^2)^5 2^11 100^5 <= 2^688` (true; the `38/125`
  version with `2^608` is also true). The audited verifier uses
  `(6/5)gamma - 1 = -77/125`, i.e. `2^{1232}` on the right, which tests
  nothing.
* TV endpoint: `(16L^2/theta) 2^{-(38/125)L + 16/5} <= 1/1000`, fifth-power
  form `(16L^2/theta)^5 1000^5 2^16 <= 2^608` (true, wide margin). This
  audited verifier check is correct.
* Assembly: `1/26 - 1/1000 = 487/13000 >= 1/27` (`487*27 = 13149 >= 13000`).
  The note's shorthand "(14/15)delta_z - eps_L ... >= (1/26 - 1/1000)
  delta-bar" suppresses the mixture step; it is valid because
  `14/15 - eps_L >= 14/15 - 1/50 >= 1/26`.

### 3.5 Proposition 4.3 and Proposition 4.4

`M` is decreasing in `theta`, so `theta > 1/10` and `M > 0` force
`(6/5)gamma > (53/20)(1/10) + 1/25 = 61/200`, i.e. `gamma > 61/240`; and
`M(61/240,1/10) = 0` (exact). This is a statement about the
nearest-distance route, not the problem, and the note says so.

At `L = 400`, the best case is `theta -> 1/10`, where
`M <= (6/5)gamma - 61/200`. At `gamma = 31/100` this is `67/1000`, and the
endpoint needs `A 2^{11/5} <= 2^{M L}` with `A = 4L^2*50`; raising to the
fifth power gives `A^5 2^11 <= 2^134`, which is false (`A^5 2^11` is about
`2^{135.66}`). For every smaller `gamma` and larger `theta`, `M` is smaller,
so the endpoint fails too. This is correct. Note that `gamma = 8/25 = 0.32`
is above `31/100`, where it holds (Sec. 3.4), so there is no contradiction
with Theorem 4.1.

## 4. Item 3: worst-case `O(nL)` word-RAM

* `Clust`: `m <= Kguard*60L`, `U <= (N_A L/192)^{1/4}`, so `mUL = O(nL)`
  (the audited ceiling), and `nb` blocks give `O(nb n_b L) = O(nL)`.
* B-read distances: `m' J L <= (n_b/U) J L <= n_b L` because the returned
  `J` is at most the number of seeds `U`.
* Final `Sep_{8/25}`: `J^2 L <= Bcap^2 L <= nL` because `Bcap^4 <=
  nL/(30000u) <= n^2` (`L <= n`).
* Guards and `Bcap`/`Kguard` by saturated binary search are `O(L)` words of
  preprocessing.

This is the same accounting as the audited `B_gamma` and is correct.

## 5. Item 4: below `8/25`

### 5.1 `F_L`

At `L >= 27`, `F_L = A^{L-1}C G T A^{L-3}C` has length `2L`, lies in
`C_506` and `R2` (primitive, distinct windows and `(L-1)`-mers, `2L < K`),
and has `Hamming(W_x, W_{x+L}) = 2` for every `x`, so `dmin <= 2`. Against
`T = A^{L-1}C` the nearest-window distance sequence is
`delta_1 = 1`, `delta_z = 0` for `z != 1`, `sum delta = 1`. I recomputed
this at `L = 27, 30, 50` **and `L = 400`** by exact integer window encoding
(the audited verifier checks the delta pattern only at the first three; it
checks the partner distance at `400`). Every final separation check
rejects `F_L` at `L = 400`: `Sep_{8/25}` needs `25*2 >= 3175`,
`Sep_{7/20}` needs `40 >= 2780`, `WinSep` needs `10 >= 795`; all false. So
`B*`, `B_gamma` and `B_gamma2` are incomplete on `F_L` with probability `1`,
as the note says. The `sum delta = 1` refutes `B*` Lemma 5.1(iii) without
`WinSep`; this is a source fact from the residual note, rechecked.

### 5.2 `(C1)`

Source facts ([middle-band4-c1-length-506.md](middle-band4-c1-length-506.md)
Theorem 2.1, Lemma 6.1, audited): `(C1)` truths at `L >= 2^40` with
`ceil(6L/5) <= h <= min(L^2,K-1)` have their length certified by `LenCert`
at `65536 B^4 t/L` reads in `O(nL)` work; there are `(C1)` truths with
`dmin <= L/5` and non-`WinSep` windows; the word is not recovered. The
arithmetic: at `L = 400`, `b = 9`, `a = 345`, `24a = 8280 > L`, so `(C1)` is
empty; at `L = 2^40`, `24a < L`, `ceil(6L/5) <= L^2`, and
`L/5 < min(7L/20 - 1, 8L/25 - 1)`. I checked these exactly. The note's
"only certified length" is accurate.

### 5.3 The `61/240` route

Sec. 3.5 confirms the exact boundary. The note correctly calls it a method
boundary of the nearest-distance route (not a lower bound), and `F_L`
witnesses that the `delta`-sequence really collapses. The qualitative remark
that at `61/240` the finite `L = 400` seed budget is not closed "although the
asymptotic `q1` rate `0.053...` bits still exceeds the `h`-exponent `0.04`
bits" is plausible at the optimal threshold (`k ~ 94` gives `~0.052` bits)
but is not checked by the verifier and is not a proved statement. It should
stay a remark.

## 6. Item 5: `(LOW-ML)` and honesty

The statement (Sec. 5.4) is:

* `(LOW-ML-STAT)`: for every `L >= 400`, `B >= L`, `S in C_506` with
  `|S| <= B`, `u >= 3`, `n >= C N*(B,L,2^-u)`, the ML word over `C_506(B)`
  is a rotation of `S` with probability `>= 1 - 2^-u`;
* `(LOW-ML-ALG)`: an `O(nL)` worst-case algorithm computing such an ML word,
  or an `O(nL)` certificate that a word is a global ML maximizer over
  `C_506(B)`, accepted by a fixed `VERIFY_u`.

Three exactness repairs:

1. **`B` is not known to the estimator.** `C_506(B)` is defined with `B`,
   which the scope lock says the estimator does not get. As a *statistical*
   target (`(LOW-ML-STAT)`) that is legitimate, but `(LOW-ML-ALG)` must then
   either use a data-derived cap `Bcap(n,L,u)` or be stated as using `B` (and
   so not be length-blind). The note says "the argument is length-blind" in
   Sec. 5.4, which the `C_506(B)` formulation does not support as written.
2. **`L >= 400` only.** `(LOW-ML)` is stated for `L >= 400`. The note's claim
   that it "would discharge `X8'`" is then too strong: `X8'` also needs
   `L < 400`, which the note itself lists as `(G<400)` open. The honest form
   is "would discharge the `L >= 400` part of `X8'`".
3. **Tie convention.** "The maximum-likelihood word" is not unique in
   general. Say "every (equivalently some fixed tie-breaking) ML word".

Everything else in Sec. 6 is honest: the partition of `R2` into the three
certified bands and `R2_open` is exact set algebra; the open list
(`F_L` with no Definition-P verified form, `(C1)`-word, the oracle pair test
vs. the candidate-only GLR, `(G<400)`) is accurate; and no general lower
bound or milestone completion is claimed.

## 7. Item 6: the audited verifier

`python3 verify_506_r2_low_distance.py` runs in about 1.5 s and ends
`r2-low-distance checks passed (2883 checks)`. Most checks come from the
`Sep` integer-form loop and the `F_L` window scan; they are exact integer
comparisons. The `Fraction` computations are exact; the two KL values are
deterministic float evaluations of an exact rational sum, as the header says
(and `kl > 0.0` is a float check, though positivity already follows from the
exact differing read).

What is **not** meaningful as labelled:

* `eps_L endpoint` (block 2): checks `A^5 2^11 <= 2^684` instead of
  `A^25 2^55 <= 2^684` (`A = 4*400^2*50`); the former is the fifth root of
  the latter's left side compared with `2^684` rather than `2^{684/5}`, and
  holds with enormous room.
* `range endpoint` (block 2): uses `coef = (6/5)gamma - 1 = -77/125`
  (sign and value both differ from the claimed `38/125` or the correct
  `43/125`), so it compares against `2^1232`.
* `uniqueness at 400` / `increment at 400` check `44.8 > 1` and `> 2`; they
  do not test the displayed `>= 44` (which is false).
* The `F_L` delta pattern is checked at `L = 27,30,50` only, while the
  verdict table says finite checks at `L = 400` too. My verifier adds
  `L = 400`.
* The `majority completeness` check `144 >= 92` is meaningful only as
  `D(1/2||1/24) >= ln 2`; the label does not say which `p` it refers to.
  `100 >= 76` is `D(1/2||1/20) >= ln 2`.

None of these hides a false claim: the two endpoints are true, just not
tested by the audited script. The universal statements are analytic in the
note, as its header says.

## 8. Item 7: merge safety

On `origin/optimal-noisy` at `914a27ed`:

```
git merge-base origin/optimal-noisy 7b90c7f7   = 914a27ed
git rev-list --count origin/optimal-noisy..7b90c7f7 = 1
git log origin/optimal-noisy..7b90c7f7 | grep -c 'Merge pull request' = 0
```

The branch is a clean fast-forward on the current tip and contains no merge
commits. The commit `7b90c7f7` is attributed to Otto Jung with the
`Co-authored-by: Antonina Agent ...` trailer, as the repository's policy
requires. (Its GPG status shows `U` in this checkout because the key is not
available locally; that is a local-verification limitation, not a finding
about the branch.)

## 9. What remains open

Nothing here changes the audited note's status: `B_gamma2` is a
promise-certified branch on the subclass `H_low` of `X8'`, after the repairs
of Secs. 2-3. Full `X8'` on `R2`, the `61/240 < gamma < 8/25` sub-band,
`(C1)`-word recovery, `(G<400)` and the uncoupled `(COMP)/(O3)` items remain
open. Milestone 2 is not complete.

## Ledger

* **Question.** Independently audit the R2 low-distance note: its imports,
  the promise certification of `B_gamma2` on `dmin >= (8/25)L - 1`, the
  `O(nL)` work, the negative claims below `8/25` (`F_L`, `(C1)`, the
  `61/240` boundary), the exactness of `(LOW-ML)`, the 2883-check verifier
  and merge safety.
* **Result.** All seven packet items pass, four with repairs. Correct and
  independently confirmed: the gap `E_S[d_g] - E_g[d_g] >= delta-bar/27` at
  `gamma = 8/25`, `theta = 13/125` (`M = 171/2500`); `B_gamma2` with
  `C0 = 10^10`, `c_q = 4.2e9`, `N_q = ceil(30000 B^4(u+1)/L)` and
  `N_q <= c_q N*`; `C0 c_B/30000 = 400/63`; the `m'` chain and the
  soundness conversion (`1/60 + 1/256 < 1/20`); `M(61/240,1/10) = 0` and
  `gamma > 61/240` necessary; the `L = 400` endpoint failure at
  `gamma <= 31/100`; `F_L` at `L = 400`; the `(C1)` arithmetic; `O(nL)`;
  merge safety. Repairs: the `Clust` pruning line must use `q1` (with a
  sharper bound than `2^{-L/8}`) or state nearest-seed assignment, and the
  `R_j` budget must be charged; `(gamma-2theta)L - 1 = 43.8`, not `>= 44`;
  the `3 tau` margin and the `m'L >= 6000 Bcap^3` form should be displayed;
  the `192` should be `384`; two verifier endpoint checks are too weak;
  `(LOW-ML)` needs a tie convention, a `B`-source, and is only `L >= 400`.
* **Epistemic class.** Independent audit: analytic re-derivations
  conditional on the audited imports at their repaired scopes; exact finite
  computations (my 4893-check verifier and the audited 2883-check verifier);
  explicit open items. No Lean, no lower bound, no milestone completion.
* **Assumptions.** `#506` scope lock; exactly `epsilon = 1/20`;
  Definition P/V of composition3 (audited); `X5(2)` with `c_B = 1/52500`;
  `X5(3)`; the audited two-point bound at `6N*`; `B*` with its Sec. 6
  repairs; `Clust` at its repaired scope (`t0 = 3`, `nb = u+1`, the
  two-binomial capture law); the residual gap lemma at its audited repairs.
* **Evidence.** This note's re-derivations;
  [`verify_506_r2_low_distance_audit.py`](verify_506_r2_low_distance_audit.py)
  (4893 exact checks); the audited `verify_506_r2_low_distance.py` (2883
  checks, run separately); the audited notes cited in Sec. 0.
* **Failed approaches.** Trusting the audited verifier's `eps_L` and range
  endpoint checks (they are not the claimed inequalities). Using the note's
  `q1 <= 2^{-L/8}` in the first-pass pruning budget (`m h q1 = 14649 > 6` at
  `L = 400`). Quoting `(gamma-2theta)L - 1 >= 44`. Treating the `B_gamma2`
  `m'` guard as `m' >= 6000 Bcap^3` without the `/L`. Reading `(LOW-ML)` as
  a length-blind statement while it maximizes over `C_506(B)`.
* **Recommended next packet.** (i) Repair the audited note: sharpen Lemma
  3.1's `q1` (or state the nearest-seed rule) and charge the `R_j` budget;
  fix the two verifier endpoint transcriptions and the `43.8`/`192`
  arithmetic; add the `3 tau` margin. (ii) Then attack the genuine open
  middle: `(LOW-ML-STAT)`/`(LOW-ML-ALG)` with a data-derived cap, or the
  `61/240 < gamma < 8/25` sub-band at finite `L`.
* **Branch and commit.** `research/506-s49-r2laudit-20261211`, based on
  `origin/optimal-noisy` at `914a27ed`; this note and its verifier are
  committed on that branch (signed commits). Not merged.

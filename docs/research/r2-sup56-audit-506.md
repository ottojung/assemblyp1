# Independent audit of `R2_small` sup5 and sup6 (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **research audit note.** Session 50, 2026-12-13, branch
`research/506-s50-sup6audit-20261213`, based on
`origin/research/506-s50-sup6-20261213` (`5112518b`), which merges
`origin/research/506-s50-sup5-20261213` (`407b39b2` for the sup5 note).
The audited notes are [r2-sup5-506.md](r2-sup5-506.md) and
[r2-sup6-506.md](r2-sup6-506.md); their verifiers are
`verify_506_r2_sup5.py` and `verify_506_r2_sup6.py`. They were written by
other workers; this audit is independent. Exactly `epsilon = 1/20`
symmetric substitution throughout; no other noise rate is considered. No
Lean, no manuscript change, no milestone completion.
**`(SUP')` on all of `R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain
open.**

**Later refutation (do not read this audit as final on the block
assignment).** The independent R2 route audit
[r2-route2-audit-506.md](r2-route2-audit-506.md) at `9584c38c` refuted the
pigeonhole step of sup5 Lemma 5.2(1): the `D1+1` blocks overlap at
position `D1`. Consequently `D_{jj} >= 1-p0` and `||A^{-1}||_inf <= 8/3`
are false for the block assignment, and this audit's verdicts "Lemma 5.2
Part 1 is correct" and "Lemma 6.2 correct" are **wrong** on that point.
The rest of this audit's verdicts and its repairs R-1..R-19 stand; see the
markings below.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion finite check:
[`verify_506_r2_sup56_audit.py`](verify_506_r2_sup56_audit.py) (standard
library only; exact `int`/`Fraction` arithmetic, rigorous rational
logarithm and square-root bounds, no floating point in any assertion, no
randomness). It was written from the definitions and imports neither
audited verifier. It checks the finite and exact-arithmetic claims, the
recorded numbers, and the exact counterexamples or repaired inequalities
of this audit (Blocks A-L).

Epistemic conventions: **source fact** = imported from an audited note at
its stated scope; **finite computation** = exact arithmetic on a finite
set, evidence only; **proof** = a universal argument; **conjecture** =
explicitly unproved. The audit verdicts are `PASS`, `PASS with repairs`,
`FAIL`.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | sup5: setting, `R2_small` definition, equality with sup3's `R2_tri^m`, coverage bookkeeping | **PASS** |
| 2 | sup5: imports and their audited scopes | **PASS with repairs** (R-17) |
| 3 | sup5: assignment and tails (Lemmas 5.1-5.3), mass inversion (Lemmas 6.1-6.2), proportions (Lemma 7.1) | **PASS with repairs** (R-1, R-2, R-3), **partly REFUTED later** by `r2-route2-audit-506.md` (`9584c38c`): the pigeonhole step of Lemma 5.2(1) is false, so `D_{jj} >= 1-p0` and the `8/3` bound are invalid (the R-1..R-3 repairs stand) |
| 4 | sup5: accuracy inequality `(I_5)`, rounding and weights (Lemma 8.1, Theorem 8.2) | **PASS with repairs** (R-4, R-5, R-6) |
| 5 | sup5: Theorem 9.1 and the `O(nL)` word-RAM claim | **PASS with repairs** (R-5, R-7) |
| 6 | sup5: true status of `(DET)`, `(MAR)`, `(I)`, the guard and `R2_small`; dependence on uniformity | **PASS** |
| 7 | sup6: Lemma 2.1 (per-coordinate variance) | **PASS with repairs** (R-1, R-2, R-8, R-9) |
| 8 | sup6: Lemma 2.2 (Bernstein tail) | **PASS with repairs** (R-10) |
| 9 | sup6: Remark 2.3 (rounding threshold essentially optimal) | **PASS** |
| 10 | sup6: Theorem 3.1 (`M_G <= 3` closes uniformly for `L <= 10^1200`) | **FAIL** (R-11) |
| 11 | sup6: Table 3.1 and the exact `(I_6)` grid | **PASS with repairs** (R-18) |
| 12 | sup6: Table 4.1, exact crossover `L_cross(C_0) = 715` for the worst case | **FAIL as "worst case"** (R-12); PASS for the named family `M_G = floor(h/2)` |
| 13 | sup6: Lemma 5.1, Theorem 5.2, the honest caveat and the `B = L` threshold | **PASS with repairs** (R-13, R-14, R-15) |
| 14 | sup6: `(DET)`/`(MAR)` non-uniformity and the failing instance | **PASS** |
| 15 | sup6: Conjecture 6.1 and its finite evidence | **PASS with repairs** (R-16) |
| 16 | sup6: imports, status labels and ledger | **PASS with repairs** (R-15, R-17) |
| 17 | both: scope lock, exactly `epsilon = 1/20`, no general lower bound, no milestone completion | **PASS** |

No item is a FAIL of the overall `R2_small` branch: sup5 is honestly
conditional, and sup6's failures are in a uniform range claim and in a
worst-case label, not in the repaired instance or the structural boundary.
The full list of repairs is in Sec. 6.

## 1. What was audited, and how

The sup5 note was read at `407b39b2` (branch
`origin/research/506-s50-sup5-20261213`, merged into the sup6 base) and the
sup6 note at `5112518b`. The imports were checked against
[composition3-promise-506.md](composition3-promise-506.md) (`X5`),
[r2-sup3-506.md](r2-sup3-506.md) with its audit
[r2-sup3-audit-506.md](r2-sup3-audit-506.md) and re-audit
[r2-sup3-reaudit-506.md](r2-sup3-reaudit-506.md),
[x8-route-506.md](x8-route-506.md) with its audit
[x8-route-audit-506.md](x8-route-audit-506.md), and
[r2-sup4-506.md](r2-sup4-506.md) (UNAUDITED, re-derived in sup5).

For every numbered lemma and theorem I re-derived the statement and the
proof, and for every displayed number I recomputed it with exact integer
or `Fraction` arithmetic and rigorous rational log/square-root bounds.
The reference values below are from
`verify_506_r2_sup56_audit.py`; the sup5/sup6 verifiers themselves also
run clean in this worktree (`100` and `133` checks).

## 2. sup5: `(SUP')` on `R2_small`

### 2.1 Definitions, `R2_small` and coverage (PASS)

`R2_small = { S in C_506 : L >= 400, ceil(6L/5) <= h < K, every component
has size <= 3 and diameter <= 2 }` is exactly sup3's

```
R2_tri^m = { S in C_506 cap R2 : L >= 400, every component size <= 3,
             diameter <= 2 }
```

(r2-sup3-506.md Sec. 1.2). The bookkeeping `Bcap`, `Kguard`,
`Bcap_eff`, `Bcap_eff >= h`, `B <= Bcap` under
`n >= 30000 B^4 u/L`, `Bcap^4 <= nL/(30000u)` for `Bcap > L`, and the
`(SUP')` formulation are correct. `R2` forces `h >= ceil(6L/5) > L`, so
`B >= h` implies `B > L`; this matters because `X5(2)` is stated for
`B > L` only ([composition3-promise-506.md](composition3-promise-506.md)
X5 item 2), and sup5's use of it is therefore in scope. The guard
`B^3 >= 0.024 L^2 Bcap_eff` is exactly sup3 Lemma 4.5's sufficient region
(`0.024 = 3/125`), and at the promise scale it holds because
`B >= h >= 6L/5 > sqrt(3/125) L` and `Bcap_eff <= B`.

### 2.2 Imports (PASS with repairs)

* sup3 (`C_0 = 1575000000`, Theorems 7.1/8.1 at `2^-u`, `(DET)`,
  `(MAR)`, guard, `O(nL)`): correctly quoted. Sup3 is independently
  re-audited PASS.
* `X5(2)` `N* >= c_B B^4 t/L`, `c_B = 1/52500`: correctly quoted; `C_0 c_B
  = 30000` is exact.
* wspec/wlist/gamma-band facts: at their audited scopes.
* sup4: labelled UNAUDITED and re-derived. Correct label.
* x8 route note: sup5 cites `55196d6c` as UNAUDITED "an audit is running".
  This is stale in the sup6 base: `x8-route-audit-506.md` (PASS with
  repairs) is merged before `b566b9dc`, and the repaired note
  (`e760f25d`) is the one on `origin/optimal-noisy`. Sup6 repeats the
  "UNAUDITED" label although it points at the audit. Repair R-17.

None of these import errors changes a conclusion, but the x8 label is
factually wrong on the sup6 base.

### 2.3 Assignment, mass and proportions (PASS with repairs)

**Lemma 5.1 (at most one representative matches).** Correct: two matches
would give `d(w0,w0') <= 2D1 < tau`, contradicting the separation
`>= tau` of distinct components.

**Lemma 5.2 (correctness and the misassignment threshold).** ~~Part 1 is
correct.~~ **[REFUTED later by `r2-route2-audit-506.md` at `9584c38c`:
the `D1+1` blocks overlap at `D1`, so one mismatch at `D1` defeats every
block; the success bound is `(D1+1)(19/20)^{L-D1}`, not `1-p0`.]** Part 2
is **not**: the triangle inequality gives

```
d(w0(G),w0(G')) <= (s+2) + D1,   tau <= d(w0,w0'),
s >= tau - 2 - D1 = 4L/25 - 2 + {4L/25 - 1} >= 4L/25 - 2,
```

not `s >= tau/2`. At `L = 400`: `D1 = 63`, `tau = 127`, so
`s >= 62`, whereas `tau/2 = 63.5`. The note's justification
`D1 <= tau/2` would need `D1 <= tau/2 - 2`, which is false. The same error
is in sup4 Lemma 2.2 (`s >= tau - 2 - D1 >= tau/2`), which sup5
re-derived and reproduced. Consequently the tail `q` must be

```
q = P(Bin(L,1/20) >= ceil(tau - 2 - D1)),
```

not `P(Bin(L,1/20) >= ceil(tau/2))`. At `L = 400` this is
`P(>= 62) = p0 = 4.094... x 10^-15`, 12.96 times the recorded
`q = P(>=64) = 3.160... x 10^-16`. Repair R-1. All downstream uses survive
with the corrected `q`: exactly, `q <= p0`, `h q <= 2^{-L/20}` and
`4 h q <= 1 - p0` hold at `L in {400, 401, 714, 715, 1000, 4000}` with
`h = Kguard` (Block B). The sup5/sup6 verifiers check only the old `q`.

**Lemma 6.1 (structure of `A`).** (1) is correct with the corrected `q`
~~and `D_{jj} >= 1-p0`~~ **[the `D_{jj} >= 1-p0` part is REFUTED later,
audit `9584c38c`: `D_{jj} <= a`]**.
(2) claims `rho = h q/(1-p0) <= 1/4` from `h q <= 1/4` and
`1-p0 >= 1/2`. Those give only `rho <= 1/2`; the bound `1/(1-p0) <= 2`
multiplies, it does not divide. The true statement `rho <= 1/4` is
equivalent to `4 h q <= 1 - p0`, which is true (exactly checked) but must
be proved, e.g. from `h q <= 2^{-L/20}` and `p0 <= 1 - 4*2^{-L/20}`.
Repair R-2. The same step is in x8 Lemma 4.4(2) and sup6 Lemma 2.1.
(3) then follows.

**Lemma 6.2 (unbiased mass estimator).** ~~Correct: `E[J/n] = A theta`,
Hoeffding per coordinate, union over `r <= h`, multiply by
`||A^{-1}||_inf <= 8/3`; the exponent choice gives exactly `eta`.~~
**[The `8/3` bound is REFUTED later, `r2-route2-audit-506.md`
`9584c38c`; unbiasedness stands, the error bound does not.]**

**Lemma 7.1 (proportions).** The identity
`theta_w = x_w theta_C` and the display `(*)` are correct. Two terms are
not accounted for:

* the Chernoff event `J_G >= n1 M_G/(2h)` has failure
  `exp(-n1 M_G/(8h))`, which is not in the failure budget (it is
  astronomically small at the promise scale, but it is an event);
* the contamination fraction `gamma` is an additive term of the error.
  The note folds it into `eps`/`eta` without a high-probability bound.
  The displayed `gamma <= 2 q h/((1-p0)M_G)` follows from Markov on the
  foreign assigned count only with probability `1/2`; with a `2nq` bound
  and the `1/2`-Chernoff for `J_G` it is `4 q h/((1-p0) M_G)`.

Repair R-3: either bound the foreign count with multiplicative Chernoff
and add both events to the budget, or add `gamma` to the left side of
`(I_5)` (it is `O(qh/M_G)`, and under `(DET)` it is a small fraction of
`Delta`; this needs to be written).

### 2.4 `(I_5)`, rounding and weights (PASS with repairs)

`(I_5)` is defined explicitly as `(I_5_pair)`/`(I_5_triple)` with
`E_mass`, `t_P`, `t_T`, `Delta = 1/(2hBcap_eff)`. The exact grid verdicts
in Sec. 10 are correct on the grid used
(`L in {400,401,1000,4000}`, `h in {ceil(6L/5),2L,10L} cap R2`,
`|G| in {2,3}`, `B = h = Bcap`, `u = 3`): it holds at `L = 400, 401` and
fails at `L = 1000, 4000`. The recorded failing instance
`(1000,1200,1200,2,pair)` is exact: `E_mass^2 / Delta^2 ~ 1.56 > 1`
(Block E). The tightest holding grid point is `(401,482,3,triple)`,
whose left side is above `0.9 Delta` (Block E).

Two statements are overstated:

* "it holds at `L = 400, 401` for every `h` and both models": only the
  three grid values of `h` and `|G| in {2,3}` were evaluated. At `L = 400`,
  `h = 480`, `M_G = 120` both models already fail (an `(I_6)` row of
  sup6 Table 3.1 is recorded there), so the unqualified "both models" is
  false off the tested `|G|`.
  Repair R-19: say "for the grid values of `h` and `|G| in {2,3}`".
* After Theorem 8.2: "Directly, `(SUP')` only needs
  `max_w |...| <= 1/(8hBcap)`; `(I_5)` (with the stricter
  `1/(2hBcap_eff)`) implies this." This is backwards:
  `1/(2hBcap) = 4/(8hBcap) > 1/(8hBcap)`, so `(I_5)`'s threshold is
  looser than the `(SUP')` tolerance (the note's own Block G checks
  `Delta = 4 * tol`). The `(SUP')` weight clause is met because
  `(I_5)` plus sup3 Lemma 6.5 gives **exact** `m` (error 0), not because
  `Delta` is stricter. Repair R-4.

**Lemma 8.1 / Theorem 8.2.** Lemma 8.1 claims `1 - 2^{-u+1}`; Theorem 8.2
claims `1 - 2^{-u}`. The latter does not follow from the budget:
`2^{-(u+1)} + 2^{-u}/4 + 2^{-u}/4 + 2^{-u}/10 = (11/10) 2^{-u} > 2^{-u}`
(Block K). Repair R-5. The budget can be repaired without changing
`eta` or `eps` by using the exact majority exponent: the per-block failure
is `<= 15/1000`, so the majority over `nb = u+1 >= 4` blocks fails with
probability `<= 2^{-nb D(1/2||15/1000)}` and
`D(1/2||15/1000) > 1.3`, giving `<= 2^{-5.2} = 0.028` at `u = 3`
(`<= 0.028 * 2^{-u}`); with mass `1/4`, proportion `1/4` and hash `1/10`
the total is `<= 0.63 * 2^{-u}`. (Equivalently, reallocate to
`eta = eps = 2^{-u}/8`, for which the `(I_5)` grid still holds, tightest
ratio `0.9956` at `(401,482,3,triple)`.) The claim `nb = u+2` blocks in
Theorem 8.2/9.1 is inconsistent with the procedure, which uses
`n_b = floor(n/(u+1))`, i.e. `nb = u+1` blocks (sup3 Theorem 7.1 already
gives `2^{-(u+1)}` with `u+1`). Repair R-6.

### 2.5 Theorem 9.1 and the `O(nL)` claim (PASS with repairs)

**Theorem 9.1** is correctly stated as conditional:
`S in R2_small`, `B >= h`, `u >= 3`, `n >= C_0 N*`, guard,
`(DET)`, `(MAR)`, `(I_5)`; then `Ahat = A_S`, `|Ahat| <= Bcap`, exact
`(m,h)` and weights, probability `>= 1 - 2^{-u}`, `O(nL)`, using neither
`h` nor `B`. The proof assembles Theorems 4.1, Lemmas 5.3, 6.2, 7.1 and
8.2, and is sound modulo R-1, R-3, R-5, R-6. The probability claim
inherits R-5.

**Work.** The operation counts are right: steps 1-4 `O(nL)`; the mass
step `O(h^2 L + h^3) = O(nL)` because `h^2 L <= h^3 <= h^4 <= nL`
(`h <= Bcap`, `Bcap^4 <= nL/(30000u)`); proportions and rounding
`O(nL)`. The word-RAM accounting is not complete: `A` and `A^{-1}` are
exact rational objects whose entries have bit length growing with `L`
(a binomial denominator `20^L` already appears in `p0`), so "bounded-word
arithmetic" and `O(nL)` do not follow from the operation count. A repair
exists and should be stated: solve `A theta_hat = J/n` by the Neumann
series `sum_k (-D^{-1}O)^k D^{-1} J/n` with `||D^{-1}O|| <= 1/4`,
truncated at `O(log(1/Delta)) = O(L)` terms and `O(L)`-bit fixed point;
`h^2 L * M(L) <= nL` at `n >= 30000 L^3 u` (as `h^4 <= nL`), and `p0, q`
cost `O(L)` big-integer terms absorbed by `L^2 <= nL`. Repair R-7.

### 2.6 Status of the hypotheses (PASS)

Sup5 is explicit that `(DET)`/`(MAR)` are not uniform (sup3 Remark 7.1a:
they fail at `(400,800,800,2)` with `m = 2500 B^3/L`, and at
`h = floor(K/2)` for large `L`), that `(I_5)` is not proved uniformly
(finite grid only), and that the guard may ABSTAIN outside
`B^3 >= 0.024 L^2 Bcap_eff`. Its conclusions do not depend on
`(DET)`/`(MAR)` being uniform: they are hypotheses, and the note says so.
`R2_small` is correctly a partial subclass. This is the right status.

## 3. sup6: sharpened mass, exact grid, crossover and the structural boundary

### 3.1 Lemma 2.1 (PASS with repairs)

Statement: `c =` row `G` of `A^{-1}`, `sum_j c_j = 1`,
`|c_j| <= 16hq/3` for `j != G`, and
`Var(theta_hat_G) <= (theta_G(1-theta_G) + 2^{-L/20})/n`.

* `sum_j c_j = 1` is **false**. From `c^T A = e_G^T` and
  `1^T A = 1^T` one gets `1^T A^{-1} = 1^T` (column sums of `A^{-1}`),
  not `A^{-1} 1 = 1` (row sums). Counterexample (Block D):
  `A = [[3/4, 1/8], [1/4, 7/8]]` is column-stochastic with diagonal
  `>= 3/4` and off-diagonal `<= 1/4`, and the first row of `A^{-1}` sums
  to `6/5 != 1`. Repair R-8.
* The final bound is true in the regime but does not follow from the
  displayed per-term checks. The three corrections are each claimed
  `<= 2^{-L/20}`, and their sum is not `<= 2^{-L/20}`; with the corrected
  `q` the crude `(32/3) h q` term alone exceeds `2^{-L/20}` at
  `L = 400` (Block C). A repaired derivation: from `c^T A = e_G^T`,
  `A = D(I + D^{-1}O)`, `S := sum_i |c_i|` satisfies `S <= 2`
  (`c_G <= (1+qS)/(1-p0)` and `S <= c_G + qS/(1-p0)` give
  `S <= 1/((1-p0)(1-2q/(1-p0))) <= 2`); hence `|c_j| <= 2q` for
  `j != G`, `|c_G - 1| <= 2(p0 + q)`, and
  `Var*n = theta(1-theta) + (p_G-theta_G) + 2(c_G-1)p_G + sum e_j^2 p_j
   <= theta(1-theta) + 4p0 + 8q + 16q^2 <= theta(1-theta) + 2^{-L/20}`,
  the last inequality checked exactly (Block C). Repair R-9.
* `rho <= 1/4` repeats R-2; `q` repeats R-1.

### 3.2 Lemma 2.2 (PASS with repairs)

The Bernstein application is right in substance (`|Z_i| <= 11/3`,
`sum Var <= n v`, `M = 11/3`), but the displayed tail is off by a factor
two: the standard inversion with `Lambda = ln(2h/eta)` gives probability
at most `2 exp(-Lambda) = eta/h`, not `eta/(2h)`. The union over `h`
components then gives `eta`, which is exactly what the note needs.
Repair R-10: replace `eta/(2h)` by `eta/h` (or use
`Lambda = ln(4h/eta)` and keep `eta/(2h)`).

### 3.3 Remark 2.3 (PASS)

The rounding threshold: acceptance at `h` needs
`Delta < 1/(2hBcap_eff)`; rejection of `h' < h` needs
`Delta <= (1/h - 1/(2Bcap_eff))/(h-1)`. Acceptance is binding exactly when
`2h - 1 <= 2Bcap_eff`, which holds since `Bcap_eff >= h` (Block J). The
remark is correct, and it is correctly labelled as an argument that no
sharpening is available on the rejection side.

### 3.4 Theorem 3.1 (FAIL)

Statement: for every `L >= 400` with `ln(64L) < 937.5u`, every `h in R2`,
every `B >= h`, every component with `M_G <= 3`, and every
`n >= C_0 N*`, `(I_6)` holds for both models.

The proof bounds only the mass term: it displays

```
8 v_G Lambda h^2 Bcap^2 / n <= 32 Lambda L/(30000 h u)
                           <= 32 ln(64L)/(30000 u) < 1.        (3.1)
```

and concludes `(I_6)`. But `(I_6)` is
`E_mass + (M_G/h) t_P <= Delta` (pair) or
`E_mass + (M_G/h) 3 t_T <= Delta` (triple), and `E_mass` also contains the
linear Bernstein term `(22/9) Lambda/n`; `(3.1)` has neither the linear term
nor the proportion term. For the pair model the two omitted terms are
small and can be added to the display, but this must actually be done
(repair R-11, part 1).

For the **triple** model the claim is false in the stated range, not just
unproved. At the tuple `L = 10^1200`, `h = ceil(6L/5)`, `B = h`,
`M_G = 3`, `u = 3`, the triple proportion term is

```
prop^2 = (M/h)^2 * 9 * (15/14)^2 * ln(8hL/eps) * h/(n1 M)
       >= 30.99 * ln(8hL/eps)/(h n),
```

so, with `Delta^2 = 1/(4h^4)` and `n = 30000 h^4 u/L`,

```
ratio^2 = prop^2/Delta^2 >= 123.96 * ln(8hL/eps) * h^3/n
        = 6.35 ... > 1
```

(exact rational lower bound with `n1 <= n`; Block G), while the pair
model gives `0.678 ... < 1`. The bound `Bcap_eff^2/n` is non-increasing in `n`, so
this failure holds for every `n >= C_0 c_B B^4 u/L`, hence for every
`n >= C_0 N*`. The same bound already exceeds `1` at `L = 10^190`
(ratio squared `1.009...`), so the triple range ends near `L ~ 10^188`,
a thousand orders of magnitude below the claimed `10^1200`. If no
component with `M_G = 3` exists the claim is vacuous there, but the note
does not prove that, and its own Conjecture 6.1 predicts `M_G = c_G <= 3`
including triples. Repair R-11, part 2: either restrict the triple model
to the exact triple range, or prove that `R2_small` has no triple component
with `M_G <= 3`, or improve the triple error bound (the constant `3` of
Lemma 8.2 is the loss). The same issue makes the verdict "YES for
`M_G <= 3` for all `L <= 10^{1200}`" wrong as stated: it is yes for the
pair model and no for the triple model.

### 3.5 Table 3.1 and the `(I_6)` grid (PASS with repairs)

Every displayed row was recomputed exactly and holds, including the
recorded sup5 failing instance `(1000,1200,1200,2,pair)` and the
`G in {h/4,h/2,h-1}` verdicts (`(400,480,240,pair)` holds,
`(1000,1200,600,pair)` and `(4000,4800,2400,pair)` fail,
`(1000,1200,300,pair)` holds, `(400,480,120,triple)` fails). One caveat:
`verify_506_r2_sup6.py` uses `T = 2^{-(L//20)}`, which for `20 nmid L` is
strictly larger than the stated `2^{-L/20}`, so its Block C checks are
weaker than the note's claim. An exact comparison via 20th powers
confirms the true claim (Block L). Repair R-18 (verifier only).

### 3.6 Table 4.1 and the crossover (FAIL as "worst case")

The numbers for the named family are right: `h = ceil(6L/5)`,
`B = h`, `M_G = floor(h/2)`, `u = 3`, `n = n_prom(C_0)` gives `(I_6)`
HOLDS at `L = 714` and FAILS at `L = 715` (exact; both within 0.1% of
the boundary, so the verdict is robust against the `2^{-L/20}` bracket).
But `M_G = floor(h/2)` is not the worst case. `(I_6)` has the proportion
term `(M/h) t`, whose square grows like `M`, so the worst `M_G` lies above
`h/2`. Exact scan: at `L = 625` every `M_G` holds; at `L = 626`
(`h = 752`) the first failure is at `M_G = 550`, and at `L = 714`
`M_G = 430` already fails while `M_G = 428` holds.
Hence the first failing `L` on this family is `626`, not `715`, and the
sentence "the worst case is `M_G = floor(h/2)` (`v = 1/4`)" is wrong: it
is the worst case for the variance alone. Repair R-12: relabel Table 4.1
as the `M_G = floor(h/2)` family and state the true worst-case crossing
(`626` with the audited log bounds; the robust statement is that it is far
below 715).

### 3.7 Lemma 5.1, Theorem 5.2, the caveat and the `B = L` threshold (PASS with repairs)

**Lemma 5.1 (Cramer-Rao).** The conclusion
`Var >= theta(1-theta)/(5n)` is true, but the proof is not:

* `J = (J_1,...,J_r)` is **not** a vector of independent
  `Bin(n,p_j)`; it is multinomial (with an unassigned category whose
  derivative is zero because each read from a component is assigned
  somewhere). The correct information for `theta_G` is
  `I = sum_j A_{jG}^2/p_j`, not `sum_j A_{jG}^2/(p_j(1-p_j))`.
* With `I = sum_j A_{jG}^2/p_j`, `p_j >= A_{jG} theta_G` gives
  `I <= 2/theta_G`, hence `Var >= theta_G/(2n) >= theta(1-theta)/(5n)`.
* In the note's independent-binomial expression, the factor
  `1/(1-p_j)` is dropped (it is `>= 1`), so the displayed upper bound on
  `I` is not justified as written; with it kept, the constant `1/5` does
  not follow from that route.

Repair R-13: rewrite the lemma for the multinomial `J` and use
`I <= 2/theta_G`. The theorem's conclusion `(5.2)` survives.

**Theorem 5.2** is then correct: Markov on `(theta_hat - theta)^2` gives
`3/4`, and `2 sqrt(Var) >= 1/sqrt(5n)` at `theta = 1/2`. The `X5(2)`-scale
threshold `L_CR(C_0) = 112500` is exact (`112499` false, `112500` true;
Block H; the closed form `C u/42000 = 112500` at `C_0`).

**The caveat is honest.** `N*` is not pinned for `B > L` (`X5` item 5
OPEN), so failure at the `X5(2)` scale does not refute `N_A <= C N*`;
the note says exactly this and does not claim a general lower bound.

**The `B = L` number `12008221` is not exact.** It is the exact threshold of
the predicate when `ln L` is replaced by the coarse audited upper bound
`23*(7/10) + 0.43`. With a high-precision rigorous `ln` bound the predicate
already holds at `L = 12008220`, and the exact threshold is `11935304`
(Block H). Repair R-14: call it a rigorous sufficient threshold, or use a
tighter log bound. (At `B = L` the truth has `h = L` and every `m_w = 1`,
so the target is met without estimating the mass; the note says this.)

**Ledger inconsistency.** The verdict table says `L_CR = 112500`, the
ledger says "cannot reach `Delta` at the `X5(2)` scale for `L >= 45000`
(exact, `C_0`)". The correct number is `112500`; `45000` is wrong.
Repair R-15.

### 3.8 `(DET)`/`(MAR)` (PASS)

The failing instance `(L,h,B,M_G) = (400,800,800,2)` at
`m = 2500 B^3/L` is exact: `J/h^2 = 25/2` while
`2 ln(8LBcap/eps) > 43` (Block I), and `Bcap_eff = B` there. The
non-uniformity agrees with sup3 Remark 7.1a. The conclusion "no constant
`C_0` repairs them" is sup3's audited statement, correctly cited.

### 3.9 Conjecture 6.1 and its evidence (PASS with repairs)

Conjecture 6.1 (`m_w = 1` for every window, hence `M_G = c_G <= 3`) is
explicitly conjectural; that is correct. The evidence labels are not:

* the search is at `L = 60`, which is **outside** `R2_small`'s
  `L >= 400`, and it does not check `R2` membership
  (`h >= ceil(6L/5)`, `h < K`) nor the singleton own-length spectrum
  fibre condition of `C_506`. The words found are not `R2_small`
  members;
* the `h = L+1` example at `L = 100` is outside `R2` entirely
  (`h = L+1 < 6L/5`);
* "a word with a repeated window is not in `R2_small`" is illustrated by
  one word at `L = 100`, not proved in general.

Repair R-16: label these as structural illustrations outside the class,
and state the structural argument as heuristic evidence, not a check of
`R2_small`.

### 3.10 Imports, status labels and ledger (PASS with repairs)

The sup5 import is correctly labelled UNAUDITED (this audit is its first
independent audit). The x8 label is stale (R-17). The sup3 label and
`X5` labels are right. The ledger's `45000` is wrong (R-15); the epistemic
class correctly separates the proved lemmas, the exact finite computations
and Conjecture 6.1.

## 4. Does anything overstate?

* **sup5** does not overstate uniformity: it says in the title, verdict
  table and Secs. 10-11 that `(DET)`, `(MAR)`, the guard and `(I_5)` are
  non-uniform hypotheses and that `(SUP')` on all of `R2_open`, `(PSOUND)`
  and milestone 2 remain open. Its overstatements are local: the
  `2^-u` probability (R-5), the "stricter" tolerance sentence (R-4), and
  the unqualified "every `h`/both models" grid sentence (R-19).
* **sup6** overstates in two places: Theorem 3.1 claims a uniform range
  for both models that fails for the triple model (R-11), and Table 4.1
  calls `M_G = floor(h/2)` the worst case (R-12). Its structural-boundary
  section is honestly caveated and does not claim a refutation of
  `N_A <= C N*`.
* **Nothing in sup5 depends on `(DET)`/`(MAR)` being uniform.** Sup5
  assumes them and records that they are not uniform; sup6's failing
  instance confirms it. The one place where sup6 comes close to a uniform
  claim is Theorem 3.1, and that failure is in `(I_6)`, not in
  `(DET)`/`(MAR)`.
* The class `R2_small`, the guard and the `(I)` statuses are stated with
  their true status. `(P-sound)` is not claimed. No general lower bound
  is claimed: Theorem 5.2 is explicitly for unbiased estimators that are
  functions of the assignment counts, and the note says the target is not
  refuted.

## 5. Scope lock

Both notes stay at exactly `epsilon = 1/20`, use the primitive circular
singleton-spectrum class, common read length `L`, get neither `h` nor `B`,
and target `N_A <= C N*` uniformly. No other noise rate, no fixed-`L`
extension, no exact leading constant, no milestone completion. The
`B = L` side remark in sup6 is about the benchmark's `B = L` case, not a
new goal. PASS.

## 6. Repairs

* **R-1 (sup5 Lemma 5.2, Sec. 5, Lemma 6.1; sup6 Lemma 2.1; origin sup4
  Lemma 2.2).** The misassignment threshold is
  `s >= tau - 2 - D1 = 8L/25 - 3 - floor(4L/25 - 1)`, not `tau/2`; at
  `L = 400`, `62` not `63.5`. Define
  `q = P(Bin(L,1/20) >= ceil(tau-2-D1))`. At `L = 400` this is
  `p0 = 4.094... x 10^-15` (12.96 times the old `q`). All downstream
  inequalities still hold (`q <= p0`, `h q <= 2^{-L/20}`,
  `4h q <= 1-p0`; Block B). Fix sup4 Lemma 2.2's line
  "`>= tau/2` (using `D1 <= tau/2`)" as well. **[The pigeonhole step of
  Lemma 5.2(1) is separately REFUTED by `r2-route2-audit-506.md`
  (`9584c38c`); this repair R-1 does not address it.]**
* **R-2 (sup5 Lemma 6.1(2); sup6 Lemma 2.1; x8 Lemma 4.4(2)).**
  `h q <= 1/4` and `1-p0 >= 1/2` give `rho <= 1/2`, not `1/4`. Prove
  `4 h q <= 1-p0` (exact, from `h q <= 2^{-L/20}` and `p0 <= 1/4`), or
  state it as a checked inequality.
* **R-3 (sup5 Sec. 7, Theorem 9.1).** Bound the contamination `gamma` on a
  high-probability event (multiplicative Chernoff for the foreign assigned
  count) and add `exp(-n1 M_G/(8h))` to the failure budget; or add
  `gamma` to the left side of `(I_5)`. With Markov alone the displayed
  `gamma` is a factor-2 underestimate and holds only with probability
  `1/2`.
* **R-4 (sup5 after Theorem 8.2).** `1/(2hBcap_eff)` is not stricter than
  the `(SUP')` tolerance `1/(8hBcap)`; it is four times looser. The weight
  clause is met because `(I_5)` yields exact `m` (error `0`), not by the
  threshold comparison.
* **R-5 (sup5 Theorem 8.2 and 9.1).** The union bound is
  `(11/10) 2^{-u} > 2^{-u}`. Use the sharper majority bound
  `2^{-nb D(1/2||15/1000)}` with `D > 1.3` (total `<= 0.63 2^{-u}`), or
  reallocate to `eta = eps = 2^{-u}/8` (grid still holds, tightest
  `0.9956` at `(401,482,3,triple)`), and update the display.
* **R-6 (sup5 Theorem 8.2/9.1).** The procedure uses `nb = u+1` blocks
  (`n_b = floor(n/(u+1))`), not `u+2`; sup3 Theorem 7.1 already gives
  `2^{-(u+1)}` for `u+1`. Also "Under Theorem 8.1" should be "Under
  Lemma 8.1", and Lemma 8.1's `1-2^{-u+1}` should be reconciled with the
  final constant.
* **R-7 (sup5 Sec. 6, Theorem 9.1; inherited by sup6).** The `O(nL)`
  word-RAM claim must account for the bit length of the exact rational
  `A`, `A^{-1}` (binomial denominators), not only the operation count.
  Use the Neumann series with `O(L)`-bit fixed point and `h^2 L <= nL`;
  or state the arithmetic model explicitly.
* **R-8 (sup6 Lemma 2.1).** `sum_j c_j = 1` is false; `1^T A = 1^T` gives
  column sums of `A^{-1}`, not row sums. Counterexample
  `A = [[3/4,1/8],[1/4,7/8]]` gives row sum `6/5`. Remove the claim or
  replace it by the correct `S = sum_i |c_i| <= 1/(1-2q)`.
* **R-9 (sup6 Lemma 2.1).** The corrections do not sum to
  `2^{-L/20}` from the displayed per-term checks, and the crude bound
  fails with the corrected `q`. Use
  `Var*n <= theta(1-theta) + 4p0 + 8q + 16q^2` (exact check, Block C).
* **R-10 (sup6 Lemma 2.2).** The tail is `eta/h`, not `eta/(2h)`, with
  `Lambda = ln(2h/eta)`; or use `Lambda = ln(4h/eta)`.
* **R-11 (sup6 Theorem 3.1).** (a) `(3.1)` omits the linear Bernstein term
  and the proportion term; add them. (b) The triple-model claim is false
  at `L = 10^1200` (and already at `L = 10^190`) for `M_G = 3`,
  `h = ceil(6L/5)`, `B = h`: the triple proportion term alone exceeds
  `Delta` (ratio squared `6.35` at `10^1200`, exact). Restrict the triple
  model to its exact range, or prove no triple component with `M_G <= 3`
  exists, or improve the triple constant. The verdict "YES for `M_G <= 3`
  for all `L <= 10^{1200}`" is wrong; the pair model is fine there.
* **R-12 (sup6 Table 4.1).** `L_cross(C_0) = 715` is correct for the
  family `M_G = floor(h/2)`, but that is not the worst case. The first
  failure over `M_G` is at `L = 626` (`h = 752`, `M_G in [550,572]`);
  at `L = 714`, `M_G = 430` already fails. Relabel the table and state the
  true worst-case crossing (or the robust "far below 715").
* **R-13 (sup6 Lemma 5.1).** `J` is multinomial, not independent
  binomials. Use the multinomial information `I = sum_j A_{jG}^2/p_j`
  and `I <= 2/theta_G`; the conclusion `(5.1)` and Theorem 5.2 survive.
* **R-14 (sup6 `B = L` threshold).** `12008221` is the threshold for the
  coarse `ln` upper bound, not the exact predicate: with a high-precision
  rigorous bound it is `11935304`. Say "sufficient threshold" or use a
  tighter log bound.
* **R-15 (sup6 ledger).** `L >= 45000` should be `L >= 112500` (the
  `X5(2)`-scale threshold, matching the verdict table and Block F).
* **R-16 (sup6 Sec. 6 evidence).** The `L = 60` search and the
  `L = 100`, `h = L+1` examples are outside `R2_small`
  (`L >= 400`, `h >= 6L/5`) and do not check `R2` membership or the
  `C_506` spectrum-fibre condition. Relabel them as structural
  illustrations; keep Conjecture 6.1 as a conjecture.
* **R-17 (import status labels).** In the sup6 base the x8 route note is audited (PASS with repairs, `x8-route-audit-506.md`, repairs applied at `e760f25d`), not UNAUDITED; sup5 should cite the repaired version rather than `55196d6c`. Sup6 should not call it UNAUDITED while pointing at its audit.
* **R-18 (sup6 verifier Block C).** `T = 2^{-(L//20)}` is larger than
  the stated `2^{-L/20}` at `L` not divisible by 20. Compare via 20th
  powers (the true claim holds; Block L).
* **R-19 (sup5 Sec. 10).** "holds at `L = 400, 401` for every `h` and
  both models" should be "for the grid values of `h` and `|G| in {2,3}`";
  both models already fail at `(400,480,120)`.

## 7. What this audit does and does not establish

It establishes which statements of sup5 and sup6 survive an independent
check and which need repair. It does not change the goal: `(SUP')` on all
of `R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain open. The sup5
branch is a correct conditional assembly after the repairs; the sup6
branch repairs the recorded `(I_5)` instance and gives a real structural
boundary, but its uniform Theorem 3.1 range and its worst-case crossover
label are not correct as stated.

## Ledger

* **Question.** Are the sup5 and sup6 notes, at exactly `epsilon = 1/20`
  on `R2_small`, correct in every theorem, lemma, imported scope, finite
  claim and crossover number, with their conditional assumptions stated
  at their true status?
* **Result.** 15 items PASS or PASS with repairs, 2 FAIL: sup6 Theorem
  3.1 is false in its claimed range for the triple model (exact ratio
  squared `6.35 > 1` at `L = 10^1200`, already `> 1` at `L = 10^190`), and
  sup6's "worst case `M_G = floor(h/2)`" crossover label is wrong (the
  first failure over `M_G` is at `L = 626`, not `715`). The recorded
  `(I_5)` failing instance `(1000,1200,1200,2,pair)` is exact and is
  repaired by the Bernstein mass; the `(DET)` failing instance
  `(400,800,800,2)` is exact; the `X5(2)`-scale threshold `112500` is
  exact. 19 repairs are listed in Sec. 6.
* **Epistemic class.** Independent audit: exact finite computations and
  rational-arithmetic checks in
  [`verify_506_r2_sup56_audit.py`](verify_506_r2_sup56_audit.py), plus
  re-derived analytic arguments. Source facts are labelled; the sup5/sup6
  claims are not promoted.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  the definitions of the audited notes; the audited imports at their
  scopes (`X5(2)` for `B > L`, sup3 PASS, x8 PASS with repairs).
* **Evidence.** Secs. 2-5; [`verify_506_r2_sup56_audit.py`](verify_506_r2_sup56_audit.py)
  (999 exact checks); the sup5 and sup6 verifiers (100 and 133 checks,
  both pass but check the old `q` and the `2^{-(L//20)}` proxy).
* **Failed approaches.** Treating `M_G = floor(h/2)` as the worst case
  (the proportion term grows with `M_G`); bounding the triple model by
  the variance term alone; deriving `rho <= 1/4` from `h q <= 1/4` alone;
  using `s >= tau/2` for misassignment; summing the probability budget as
  if it were `2^{-u}`; treating the `B = L` threshold as exact with the
  coarse log bound.
* **Recommended next packet.** (i) Repair sup6 Theorem 3.1: the exact
  triple-model range, or a proof that no triple component with
  `M_G <= 3` exists in `R2_small` (this is the same question as
  Conjecture 6.1's `M_G = c_G`); (ii) locate the true worst-case
  crossover and decide whether the boundary is structural for the worst
  `M_G` (not only `h/2`); (iii) the uniform-in-`L` upper bound for `N*`
  (`X5` item 5), which is what would turn Theorem 5.2 into a statement at
  `n = C N*`; (iv) `R2_big` and `(PSOUND)` as in sup5 Sec. 11.
* **Branch and commit.** `research/506-s50-sup6audit-20261213`, based on
  `origin/research/506-s50-sup6-20261213` (`5112518b`); this note and its
  verifier are committed on the branch (signed), not merged.

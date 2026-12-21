# Independent audit of the O2 exact-constant note (`x10-o2-constant-506.md`) (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **independent audit**, session 50, 2026-12-21, branch
`research/506-s50-o2constantaudit-20261221`, based on
`origin/research/506-s50-o2constant-20261221` at `03853945` with
`origin/optimal-noisy` (`a8d890e8`) merged in. The auditor wrote neither the
audited note nor its verifier. The audited objects are
[x10-o2-constant-506.md](x10-o2-constant-506.md) and
[verify_506_x10_o2_constant.py](verify_506_x10_o2_constant.py); the audited
verifier is unchanged. The repairs below are applied to the note and to the
`O2` entry of the gap map on this audit branch only. Exactly `epsilon = 1/20`
symmetric substitution throughout; no other noise rate is considered. No
Lean, no manuscript change, no milestone completion. **`(SUP')` on all of
`R2_open`, `(P-complete)` and `(P-sound)` on `R2_open`, `(PSOUND)`, `X8'`,
`O2` and milestone 2 remain open; no leaf is upgraded.**

Notes read first on `origin/optimal-noisy` (accepted state):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock), the `O2` and `E13` entries of [m2-gap-map-506.md](m2-gap-map-506.md)
with all their `AUDIT-STATUS` paragraphs,
[x10-o2-polylog-506.md](x10-o2-polylog-506.md) with
[x10-o2-polylog-506-review.md](x10-o2-polylog-506-review.md)
(`R-O2PL-1..5`), [x10-o2-threshold-506.md](x10-o2-threshold-506.md) with
[x10-o2-threshold-506-review.md](x10-o2-threshold-506-review.md)
(`R-O2T-1..9`), [x10-o2-qs-506.md](x10-o2-qs-506.md) with
[x10-o2-qs-506-review.md](x10-o2-qs-506-review.md) (`R-O2Q-1..10`),
[x10-o2-mid-506.md](x10-o2-mid-506.md) with
[x10-o2-mid-506-review.md](x10-o2-mid-506-review.md) (`R-O2M-1..7`),
[x10-o2-agg-506.md](x10-o2-agg-506.md) with
[x10-o2-agg-506-review.md](x10-o2-agg-506-review.md) (`R-O2A-1..8`),
[x10-o2-sup-506.md](x10-o2-sup-506.md) with
[x10-o2-sup-506-review.md](x10-o2-sup-506-review.md) (`R-O2S-1..4`),
[x10-o2-win-506.md](x10-o2-win-506.md) with
[x10-o2-win-506-review.md](x10-o2-win-506-review.md) (`R-O2W-1..8`),
[r2-pos-506.md](r2-pos-506.md) with [r2-pos-506-review.md](r2-pos-506-review.md)
(`R-O2P-1..9`). Where a note and its audit disagree, the audited (repaired)
statement is used.

Companion checker written for this audit:
[verify_506_x10_o2_constant_audit.py](verify_506_x10_o2_constant_audit.py)
(standard library only; exact `int`/`Fraction`; no floating point in any
decision; no randomness; every block fatal; no code shared with the audited
verifier, which this audit executes only as a black box in its mutation
matrix; `181` independent exact checks in about `4` s at `14` MB peak).

## 0. Verdicts

AUDIT-STATUS quote for the `O2` entry:

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2C-1..8 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | The two-sided window for the constant of `h*(L)`: exact endpoints, exact derivation of each side, and that it is a window, not the exact constant; every arithmetic step | **PASS with repairs.** The endpoints `phi*/mu0 > 0.508` and `phi*/ln2 < 1.233` are correct and the Result claims only a window. The sharp maximum is correct in substance (`O(log s/s)` rate included); the algorithm's `mu0` is correct in the limit; the FKG lower bound is correct after conditioning. Three proof steps needed repair: the source-vote tail, the answer-size equality, the FKG conditioning. | R-O2C-1..6 |
| 2 | The minimax/worst-case threshold discussion, if present: labelled open or proved exactly | **PASS.** It is labelled **open** and not attempted, per the packet's stop rule; `Q_s` unboundedness is imported, not reproved, and no threshold is claimed. | -- |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part with your own code | **PASS with repair.** The audited verifier reruns `OK: 123 exact checks passed` in about `18` s. The note's count is `122`; corrected. My checker recomputes the constants, the sharp maximum, the algorithm's arithmetic, the `mu_k` values and the window with independent code. | R-O2C-7 |
| 4 | Imports: every imported statement at its audited scope, in repaired form; no claim removed by an earlier audit reintroduced | **PASS with repairs.** Two violations: `R-O2T-3` is quoted in a strictly stronger form than audited, and the answer-size equality removed by `R-O2T-6` is reintroduced. Both are repaired in place. Everything else is at its repaired scope, and the withdrawn fixed-truth Theorem 4.1 of `x10-o2-qs-506.md` is not used (`R-O2Q-6`). | R-O2C-2, R-O2C-3 |
| 5 | The failed approaches are recorded, not used | **PASS.** The eleven recorded approaches plus the fixed-truth and adaptive union-bound routes are listed and none is constructed; the note's own new failed route (the `O(1/s)` rate) is recorded as `R-C-1`. | -- |
| 6 | Scope: `O2` stays OPEN, `E13` stays OPEN, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom, sorry or admit | **PASS.** Both entries stay `OPEN` in the note and the gap map; no branch is constructed; the only channel constants are `19/20` and `1/60`; the target touches documentation only (three files, no Lean), and no axiom, `sorry` or `admit` is added. | -- |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing (not substring), non-vacuous; at least ten further mutations including statement-level ones | **PASS with observations.** The count `123` is asserted; every block raises; the checks are exact `Fraction`/`int` computations; it never reads the note, so statement-level mutations of the note survive by construction. Of `14` black-box mutations, `9` were killed and `5` survived as slack weakenings (or as the removed count assertion). | -- |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair.** The delivered paragraph is `UNAUDITED`, upgrades no label and keeps `O2`/`E13` `OPEN`; its verifier count `122` is corrected to `123`, and this audit's `AUDIT-STATUS` quote is added. | R-O2C-8 |

No item FAILs. The repairs are listed in Section 9 and are applied in
[x10-o2-constant-506.md](x10-o2-constant-506.md) and in the `O2` entry of
[m2-gap-map-506.md](m2-gap-map-506.md) with dated notes.

## 1. The two-sided window (item 1)

**The Result claims only a window.** Every occurrence of the exact constant in
the note is marked open or "not proved": the title says "the two-sided
constant window", the Result says "Not proved; the constant is narrowed to a
proved two-sided window", and Sections 4.3, 5 and the Ledger say "The exact
constant is **OPEN**". The only "exact" claims are for the sharp maximum
(`M(h) = (phi*+o(1)) ...`, Theorem 2.2), the limiting constants of the two
techniques (Theorems 3.1, 3.2, 4.3, 4.4) and the sharp-maximum constant
`phi*` itself. I found no sentence claiming the exact constant of `h*(L)`.
After `R-O2C-5` the family-optimality sentence is an up-to-`o(1)` statement.

**The endpoints.** With `alpha = log_4(20/19)`, `phi* = alpha^alpha
(1-alpha)^{1-alpha}` and `mu0` the root of `(1+mu)e^{-mu} = 1/2`:

* `phi* = 0.853601...`, `mu0 = 1.678346...`, `ln 2 = 0.693147...`;
* `phi*/mu0 = 0.508596...` and `phi*/ln2 = 1.231486...`;
* the certified brackets used in the proof are `0.853 < phi* < 0.854`,
  `1.67834 < mu0 < 1.67835`, `0.693 < ln 2 < 0.694`, which give
  `0.508 < phi_lo/mu_hi < phi*/mu0 < phi_hi/mu_lo < 0.509` and
  `1.229 < phi_lo/ln2_hi < phi*/ln2 < phi_hi/ln2_lo < 1.233`.

My Block A certifies the constants from exact power comparisons
(`20^1000 > 4^37 19^1000`, `20^27 < 4 19^27`) and my own atanh/Taylor series
with remainder bounds; Block F certifies the four window displays and
`mu0/ln2 < 2.422`. All hold. The window factor `mu0/ln2 = 2.421...`.

**Theorem 2.2 (sharp maximum).** I re-derived the change of variables
`p = s - log_4 s + c`: `4^{-p} = h^{-1} s 4^{-c}`, so
`p + (h-1)4^{-p} = s[1 + 4^{-c} + (c - log_4 s)/s - 4^{-c}/h]` and
`f_h(p) = h^{-alpha} s^{alpha-1} phi(c)/(1+R)` with
`R = R_0/(1+4^{-c})`, `R_0 = (c-log_4 s)/s - 4^{-c}/h`. The three-region
argument is correct (the `c >= C_0` and `c <= -C_0` tails are bounded by
`4^{-alpha C_0}` and `4^{-(1-alpha)C_0}`, both `< 0.6 < phi*` at `C_0 = 10`),
and the `O(log s/s)` rate of `R-C-1` is right: `R` carries `log_4 s/s`, so the
error is not `O(1/s)`. The proof needed `d >= s + C_0`, not the delivered
`d >= s`, and had the sign of the curvature of `log phi` at `c*` wrong
(`R-O2C-1`). In `R2`, `d = L - 2 >= s + 10` (`s < log_4 L + L/50` and
`L - 2 - L/50 - log_4 L >= 398 - 8 - 4.33 > 10` at `L = 400`, increasing), so
the repair is complete in every use. My Block B checks the normalized maximum
against `phi*` with the exact remainder error at `s = 16, 20, 30, 64`, and the
exact rational identity at `s = 4^j`, `j = 1..4`.

**Theorem 3.1 (algorithm constant `mu0`).** Re-derived. With
`t = ceil(mu0/q)`, `q = (19/20)^p` and `p` the exact maximizer:
expected cost `t(p + (h-1)4^{-p} + q)`. Multiplying by
`phi* h^{-alpha} s^{alpha-1}` and using `p = s - log_4 s + c` gives the
leading constant `mu0` (the `-mu0 log_4 s/s` correction makes the normalized
cost approach `mu0` from below; my exact values are `1.815` at `s = 16`,
`1.730` at `s = 30`, `1.683` at `s = 60`, `1.667` at `s = 100`, all computed
with `Fraction`s). Two proof steps were wrong as delivered:

* the source-vote step cited `R-O2T-3` for `e^{-mu}(1+mu)`; the audited
  `R-O2T-3` is `e^{-(mu-1)}(1+mu)`, which is `5.28... > 1/2` at `mu0` and
  proves nothing. I re-proved the `e^{-mu}` form for `t >= 4` from
  `ln(1-q) <= -q-q^2/2` and `ln(1-q+mu) <= ln(1+mu) - q/(1+mu)`: the exponent
  difference is `q[mu(1-mu)/(2(1+mu)) + q/2] <= 0` exactly when
  `t >= (1+mu)/(mu-1)`, true for `mu >= mu0 > 5/3` and `t >= 4`. Moreover
  `t >= 4` always holds here: the maximizer has `p >= 12` (`f_h` is increasing
  on `[0,12]` for `s >= 16`, since `X = (h-1)4^{-p} >= (4^16-1)4^{-11} >
  31/14`), so `q <= (19/20)^12` (`R-O2C-2`);
* the cost step used `E|A_i| = (h-1)4^{-p} + q`, the equality removed by
  `R-O2T-6`; the audited upper bound is `h4^{-p} + p^2 2^{-p} + q`, whose extra
  term is `O(h^{alpha-1/2} s^{2-alpha}) = o(1)` in the normalized cost
  (`R-O2C-3`).

The ceiling term `t - mu0/q` is at most `1`, so it contributes at most
`(p + h4^{-p} + q) h^alpha s^{-alpha} = O(h^{-alpha}s^alpha)`, which is what
`R-O2C-3` adds to the error term of the theorem (at `s = 16` it is about
`0.4`, larger than `log s/s`, so the delivered `O(log s/s)` is not uniform
over the stated `s >= 16`). My Block C checks, at `(s,L) = (24,3000)`,
`(36,2*10^5)`, `(48,10^8)`, `(64,10^12)`: `h in R2`, the exact maximizer,
`t >= 4`, `t >= (1+mu)/(mu-1)`, the exact binomial tail against certified
`e^{-mu}(1+mu) <= 1/2 + 1/100`, the false two-vote bound `< 1/10`, success
`> 0.4`, and the cost with the audited answer-size bound.

**Theorem 3.2 (lower-bound constant `ln 2`).** Re-derived. `Hit_i` is the
complement of `E_i = union_{p in P_i}{D_p = 1}`, and `P(E_i) = q_i =
1-(19/20)^{|P_i|}`. One correction: `P_i` is a function of the read middle
`m`, so the `D_p` are not unconditionally iid with `E_i` fixed. Conditioned on
`m`, `P_i` is fixed and the exact posterior is `P(z*_p = m[p] | m) = 19/20`
independently, so the `D_p` are iid Bernoulli `(1/20)`; Harris applies for each
`m` and averaging gives (3.2) with `mu = E[sum_i q_i]` (`R-O2C-4`). The rest is
exact: `prod(1-q_i) >= e^{-mu/(1-q_max)}` from `-ln(1-q) <= q/(1-q)`, the
`+1/h` guess term is the audited one, `q_max <= (C/(h-1))^alpha = o(1)` for
`C/h -> 0` follows from `E|A_i| >= (h-1)4^{-|P_i|}` (the transfer formula's
cycle factors are each at least `4^{-k}`), and `L/h*(L) -> 0` follows from the
audited sandwich `h*(L) >= c_1(L/log L)^{1/alpha}` (`R-O2T-7`). My Block D
certifies the elementary inequalities and the product bound on four families.

**Theorem 3.3 (the window).** Both directions follow: the lower side from
Theorem 3.1 at cost `<= L` (solving `L = mu0 h^alpha s^{1-alpha}/phi*`), the
upper side from Theorem 3.2 at `h = h*(L)`. The `h in R2` membership for
large `L` is the repaired `R-O2PL-1` route. The side condition `t p <= d` of
Theorem 3.1 follows for large `s` as in `R-O2PL-1`: `t p + s4^{-c} <=
t(p+(h-1)4^{-p}+q) <= L` and `s4^{-c} >= 2`. This is a window, not the exact
constant, and the note says so.

**Theorems 4.3 and 4.4.** `mu_k` is increasing and `mu_2 = mu0` is the
smallest for `k >= 2` (my Block E brackets `mu_1 = ln 2`, `mu_2 = mu0`,
`mu_3`, `mu_4` and checks the order). The proof of item 2 used the Poisson
upper tail as an exact bound for the binomial one; it is only `+ O(q)`
(`t = 4`, `q = 42/100`, `k = 2`: exact `0.5590...` against `0.5005...`), so
the optimality is up to `o(1)` (`R-O2C-5`). Theorem 4.4's family needs
`t p <= d` and exists only in the limit `d -> infinity`; its cost display is
the query cost, and its variational computation is in Theorem 4.3's proof
(`R-O2C-6`).

## 2. The minimax/worst-case threshold (item 2)

There is no new threshold claim. The note's verdict row 2 says **NOT
ATTEMPTED** per the packet's stop rule, and it is labelled **open** in
Sections 4.3 and 5 ("`Q_s` unbounded on `R2_small`; `OPT-BLK`'s cost is
average-case"). The `Q_s` unboundedness is the audited `x10-o2-qs-506.md`
Theorem 3.2 at `R-O2Q-1..4`/`R-O2Q-8`, quoted, not reproved. This is exactly
the allowed treatment: open, or proved exactly. PASS.

## 3. Exact computations (item 3)

* `python3 docs/research/verify_506_x10_o2_constant.py` reruns
  `OK: 123 exact checks passed` in about `18` s (standard library, exact
  `int`/`Fraction`, no randomness, fatal blocks, count asserted against
  `PINNED = 123`). The note's Ledger says `122` (`R-O2C-7`).
* [verify_506_x10_o2_constant_audit.py](verify_506_x10_o2_constant_audit.py)
  runs `OK: 181 exact audit checks passed` in about `4` s at `14` MB peak,
  with no shared code. It recomputes: the constants `37/1000 < alpha < 1/27`,
  `0.853 < phi* < 0.854`, `1.67834 < mu0 < 1.67835`, `0.693 < ln 2 < 0.694`,
  `(1+mu0)/(mu0-1) < 4`, `47/20 < c* < 12/5`, `V^25 < 4 < V^60`; the sharp
  maximum at `s = 16, 20, 30, 64` (not the audited grid) with the exact
  remainder error, and the exact identity at `s = 4^j`; `p >= 12` and
  `t >= 4`; `OPT-BLK` at `(24,3000)`, `(36,2*10^5)`, `(48,10^8)`,
  `(64,10^12)` (not the audited instances) including the repaired tail
  bound; the FKG inequalities; `mu_1..mu_4` by exact bisection with the
  binomial/Poisson counterexample; and the window brackets. All pass.
* Neither verifier checks any analytical proof; both say so.

## 4. Imports (item 4)

Checked one by one against the repair tables of the accepted audits:

* at their repaired scope: `C_506`, `R2`, `K`, `N*`, Definitions V/P
  (composition3 §1, §3.2); `R2_small` and `G_tau` (r2-sup3 §1.1, r2-sup5
  §1.2); `SQ` and `(5.3)` with its `+1/h` (`R-O2M-4`, `R-O2Q-6`); the sharp
  maximum (`R-O2T-1`), the impossibility (`R-O2T-2`), the sandwich
  (`R-O2T-7`), the agreement bound (`R-O2T-5`); `Q_s` unboundedness
  (`R-O2Q-1..4`, `R-O2Q-8`); `h*(L)` (polylog Definition 3.1);
* **not** at the audited scope: `R-O2T-3` is used as `e^{-mu}(1+mu)` instead
  of `e^{-(mu-1)}(1+mu)` (`R-O2C-2`), and the answer-size equality removed by
  `R-O2T-6` is reintroduced (`R-O2C-3`);
* no removed claim is otherwise reintroduced: not the withdrawn fixed-truth
  Theorem 4.1 (`R-O2Q-6`), not the `h^{-alpha}/log h` maximum
  (`R-O2Q-7`), not the `h/4^s` floor (`R-O2M-1`), not the unqualified
  `c_z <= 3` (`R-O2A-8`), not the withdrawn primitivity exponent or the
  `(L-1)`-profile implication (`R-O2Q-3`, `R-O2Q-5`). The header lists
  `R-O2P-1..9` as in force without using an `r2-pos` statement, which is
  harmless.

## 5. Failed approaches (item 5)

Checked one by one: the fixed-point contraction, the constant-cap mass
interface, the two non-search interfaces, the sub-read branches, the score
self-check, the marginal-Eulerian interface, the Eulerian support step, the
A-family exact-window search (inconclusive, not refuted, `R-O2A-5`), the
exact-lookup middle interface, the distance-query exact normalizer, the
capped range-DFS trie, the fixed-truth averaging route (`R-O2Q-6`) and the
adaptive union-bound route. None is retried or used as a positive result.
The note's own new failed approach (the `O(1/s)` rate) is recorded as
`R-C-1` and not used. PASS.

## 6. Scope (item 6)

* `O2` and `E13` stay **OPEN** in the note and in the gap map; no leaf is
  upgraded; milestone 2 is not claimed complete.
* Exactly `epsilon = 1/20`: the only channel constants are `19/20` and
  `1/60`.
* No new axiom, `sorry` or `admit`: the target commit `03853945` touches
  three documentation files only (`x10-o2-constant-506.md`,
  `verify_506_x10_o2_constant.py`, `m2-gap-map-506.md`); no Lean file.
* The goal is not changed and no other noise rate is considered; the note is
  explicit that its positive side is average-case over the uniform ensemble
  in the query-only model `SQ`, not a minimax algorithm, and constructs no
  branch. PASS.

## 7. The verifier (item 7)

Rerun: `123` exact checks, about `18` s, standard library only, exact
`int`/`Fraction`, no floating point in any decision, no randomness.

* **Count pinned?** Yes: `PINNED = 123` and the final `assert CHECKS ==
  PINNED`.
* **Every block failure fatal?** Yes: plain `raise AssertionError` outside the
  mutation helper.
* **Exact parsing (not substring)?** There is no parsing at all: the verifier
  never reads the note (no `open(`, `Path(` or `read_text`). Statement-level
  mutations of the note survive by construction -- a coverage limit, not a
  false claim.
* **Non-vacuous?** Yes: real exact inequalities at pinned instances. Some
  checks are weak: `check(best >= f_h(h, best_p - 1) if best_p else True, ...)`
  is a no-op at `best_p = 0`, and the docstring is stale (`1.67835 < mu0 <
  1.67836` and `|R| <= 1/100` and `1.232` against the code's `1.67834`,
  `1/50`, `1.233`); the code is what runs and it is correct.
* **Further mutations.** I ran `14` black-box mutations with my own driver
  (no shared code). Killed (`9`): the count pin `123 -> 122`; the `phi` floor
  `853 -> 854`; `MU_HI -> MU_LO`; the `j = 4` maximizer pin; the `|R|` pin
  `1/50 -> 1/1000`; the `t` pin at `s = 262`; the `p` pin at `s = 262`; the
  sharp instance `262 -> 263`; and the trivialized source-mutation check.
  Survived (`5`), all slack weakenings or removals: the final count
  assertion replaced by `assert True` (then nothing is pinned); `t p <= L-2`
  weakened to `t p <= L`; `cost <= L` weakened to `cost <= 2L`; the
  sharp-instance margin `3/5 -> 4/5`; the `V` certificate `4 -> 5`. A
  statement-level mutation of the note (weakening a `liminf` bound) survives
  because no verifier reads the note.
* **Coverage limits.** One instance per block, no note pins, and the mutation
  block checks only a handful of named inequalities.

## 8. The gap-map update (item 8)

The delivered paragraph is headed `UNAUDITED`, says "upgrades no label" and
keeps `O2`/`E13` `OPEN`: the labelling is correct. Its statements match the
note at the repaired scope (the sharp maximum with `phi*`, the `mu0`
algorithm, the `ln 2` lower bound, the window, the open exact constant). Two
sentences are corrected: the verifier count `122` is `123`, and "`mu0` is exactly optimal"
is only up to `o(1)` (`R-O2C-5`, `R-O2C-8`). This
audit's `AUDIT-STATUS` quote is added after the paragraph. No label changes:
`O2` and `E13` stay **OPEN**.

## 9. Repairs (R-O2C-1..8)

| Repair | Where | Change |
|---|---|---|
| R-O2C-1 | [x10-o2-constant-506.md](x10-o2-constant-506.md) Theorem 2.2 proof | The range of `c` needs `d >= s + C_0` (not `d >= s`); it holds in `R2` with `C_0 = 10`. The curvature of `log phi` at `c*` is negative, not positive; only its magnitude is bounded away from `0`. |
| R-O2C-2 | Theorem 3.1 proof, source votes | `e^{-mu}(1+mu)` is not `R-O2T-3` (which is `e^{-(mu-1)}(1+mu)`); it is proved for `t >= 4` from `ln(1-q) <= -q-q^2/2` and `ln(1-q+mu) <= ln(1+mu)-q/(1+mu)`, and `t >= 4` because the maximizer has `p >= 12`. |
| R-O2C-3 | Theorem 3.1 statement and cost step | The answer-size equality is replaced by the audited `R-O2T-6` upper bound `h4^{-p}+p^2 2^{-p}+q` (its extra term is `o(1)` normalized); the error term is `O(log s/s + h^{-alpha}s^alpha)` to include the ceiling term, which is not `O(log s/s)` at `s = 16`. |
| R-O2C-4 | Theorem 3.2 statement and proof | The FKG step is conditioned on the read middle `m`: `P_i = P_i(m)` is then fixed and the `D_p` are iid Bernoulli `(1/20)`; averaging gives (3.2) with `mu = E[sum_i q_i]`. |
| R-O2C-5 | Theorem 4.3 item 2 and proof; §0 row 1; Ledger | The Poisson upper tail is not an exact bound for the binomial one (exact counterexample `t = 4`, `q = 42/100`, `k = 2`: `0.5590...` against `0.5005...`); the comparison is `+O(q)`, so `mu0` is optimal in the family up to `o(1)`, not exactly. |
| R-O2C-6 | Theorem 4.4 statement and proof; (4.1) | The block family needs `t p <= d`, so it exists in the limit `d -> infinity`; the cost display is the query cost `sum_i (p_i+(h-1)4^{-p_i})`; the variational computation is Theorem 4.3's proof, not Theorem 4.2; (4.1)'s limit is a `liminf` (existence is not proved). |
| R-O2C-7 | [x10-o2-constant-506.md](x10-o2-constant-506.md) Ledger, Evidence | The verifier count `122` is corrected to `123`. |
| R-O2C-8 | `O2` entry of [m2-gap-map-506.md](m2-gap-map-506.md) | The progress paragraph's verifier count `122` is corrected to `123`, and `mu0` "exactly optimal" is corrected to "optimal up to `o(1)`" (`R-O2C-5`); the `AUDIT-STATUS` quote is added; no label changes. |

## 10. What this audit does not do

It does not re-audit the imported machinery (`C_506`, `R2`, `R2_small`,
`R2_open`, the one-read law, Theorem 5.3 and its `+1/h` term, the `Q_s`
refutation, `h*(L)`'s definition); it takes them at their recorded repaired
status. It constructs no branch, proves no lower bound for general `O(nL)`
algorithms, and does not touch `(PSOUND)`, `X8'`, `O2` or milestone 2. It does
not close the exact constant of `h*(L)`, the minimax threshold, or the
adaptive and comparison-augmented lower bounds.

## Ledger

**Question.** At exactly `epsilon = 1/20`, under the #506 scope lock, in the
`O2`/`E13` setting: is the O2 exact-constant note
`x10-o2-constant-506.md` (`research/506-s50-o2constant-20261221`) correct in
its two-sided window for the constant of `h*(L)`, and does it claim only what
it achieves?

**Result.** PASS with repairs R-O2C-1..8, applied. The core results hold:
the exact sharp maximum `M(h) = (phi*+o(1)) h^{-alpha} s^{alpha-1}` with
`phi* = 0.8536...`; the algorithm's constant `mu0 = 1.6783...`; the FKG lower
bound `ln 2`; and the window `0.508 < liminf c(L) <= limsup c(L) < 1.233`.
The repairs add the missing `d >= s + C_0` range and correct the curvature
sign in the sharp-maximum proof; replace the misquoted `R-O2T-3` tail by a
proved `t >= 4` binomial bound; replace the answer-size equality removed by
`R-O2T-6` by the audited upper bound and widen the error term for the ceiling;
condition the FKG step on the read middle; narrow the family optimality to
`o(1)` and Theorem 4.4 to the limit case; and correct the verifier count
`122 -> 123`. The exact constant of `h*(L)`, the minimax/worst-case
threshold, adaptive and comparison-augmented queries, and the branch remain
**OPEN**; `O2` and `E13` stay **OPEN** and no leaf is upgraded.

**Epistemic class.** Independent audit of a research note: hand
re-derivations plus an independent exact finite verifier. Agreement is not a
proof promotion.

**Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 400` for the
`R2` statements; the subset-query model with query-only access (`R-O2M-4`);
the uniform-truth ensemble for the positive side and for `h*(L)`; `h in R2`;
`s >= 16` where stated.

**Evidence.** [verify_506_x10_o2_constant_audit.py](verify_506_x10_o2_constant_audit.py)
(`181` exact checks, about `4` s, `14` MB peak, no shared code); the audited
verifier `OK: 123 exact checks passed`; the re-derived arguments of Sections
1-8 and the mutation matrix of Section 7.

**Failed approaches.** None of my own against the note's claims. Three of my
intermediate suspicions did not survive checking and are recorded for
completeness: I first read the ceiling term of Theorem 3.1 as an `O(1)`
constant (it is `O(h^{-alpha}s^alpha)`, because the normalizer carries
`h^alpha`); I first thought the variational optimum of `(p+h4^{-p})/q` was
far from `c*` (an algebra slip; the exact stationarity gives `c = c* +
O(log s/s)`); and I first expected the binomial lower tail to be above the
Poisson one for all `t`, which the exact computation at `t = 4`, `q = 42/100`
refutes in the other direction for the upper tail.

**Recommended next packet.** (a) An identification-based lower bound for the
exact constant: bound `P(one hit identifies)` or the posterior mass after the
transcript, e.g. by a second-moment argument on the candidate set. (b) An
algorithm below `mu0`: a non-vote decision rule or an unequal-length scheme.
(c) The minimax/worst-case threshold (`Q_s`-aware structure or a lower bound
covering large `Q_s`). (d) The support-recovery half `(DET)`/`(MAR)`/guard/
`(I)`.

**Branch and commit.** `research/506-s50-o2constantaudit-20261221`, based on
`origin/research/506-s50-o2constant-20261221` (`03853945`) with
`origin/optimal-noisy` (`a8d890e8`) merged; see the tip commit for this
review, the independent verifier and the repairs.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2C-1..8 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

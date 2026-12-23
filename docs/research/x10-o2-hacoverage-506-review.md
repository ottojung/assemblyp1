# O2 A-line coverage audit: uniform-in-`h'` identification and the coverage boundary (#506, O2/E13, exactly `epsilon = 1/20`)

Status: **independent audit of the O2 A-line coverage packet.** It audits
[x10-o2-hacoverage-506.md](x10-o2-hacoverage-506.md) and
[verify_506_x10_o2_hacoverage.py](verify_506_x10_o2_hacoverage.py) (packet
commit `65a6baba`, branch `research/506-s50-o2hacoverage-20261223`, audited at
its tip after `origin/optimal-noisy` at `6e29c8ce`). Exactly `epsilon = 1/20`
symmetric substitution throughout; no other noise rate is considered. No Lean
or manuscript file is touched, and no gap-map label is changed: `O2`/`E13`
stays **OPEN**. Repairs `R-O2HC-1..6` are applied on this audit branch.

The note was read against its statements, and the statements were re-derived
from the definition `q_S(y) = (1/h) sum_r prod_i K(S_{r+i},y_i)`; every finite
value was recomputed with independent code
([verify_506_x10_o2_hacoverage_audit.py](verify_506_x10_o2_hacoverage_audit.py),
`5082` exact checks, no shared code with the packet verifier, standard library
only, about `2` s and `13` MB peak). Agreement among notes does not promote a
claim to a stronger epistemic class; the imported audited facts are used only
in their repaired forms ([r2-open-506.md](r2-open-506.md) R1-R4,
[x10-o2-qeval-506.md](x10-o2-qeval-506.md) R-O2QE-1..7,
[x10-o2-coverage-506.md](x10-o2-coverage-506.md) R-O2CV-1..4,
[composition3-promise-506.md](composition3-promise-506.md) Definitions V/P).

## 0. Verdicts

AUDIT-STATUS (this audit, for `O2`/`E13` A-line coverage): **PASS with repairs R-O2HC-1..6** (applied on this audit branch; the near-region union bound needs two candidates per distance, the far-region exponent display is at the best-case truth and the packet verifier computes it in floating point, one cell-law wording, the `h = L` use of the qeval formulas, and the `chi^2 >= 2(1-2^{1-u})^2/N*` simplification). `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| Item | Verdict | Repairs |
|---|---|---|
| 1. Uniform-in-`h'` analysis of the A-line likelihood process; uniformity proved; Theorem 5.3's pairwise bounds converted into `(P-complete)` on `H_A` or the exact failure point stated | **PASS with repairs** (uniformity is genuinely proved over the finite cap; the `(P-complete)` gap is stated exactly) | R-O2HC-1, R-O2HC-2, R-O2HC-5 |
| 2. Coverage argument for `(P-sound)` correct, or failure honestly reported with explicit constants | **PASS with repairs** (the boundary is honest and exact; one proof sentence and one simplified constant) | R-O2HC-4, R-O2HC-6 |
| 3. No `O2` closure without the full package; proved/imported/computed/open distinctions kept | **PASS** | -- |
| 4. Exactly `epsilon = 1/20`; no numpy; no new axiom/`sorry`/`admit` | **PASS** (no Lean file is touched) | -- |
| 5. Verifier runs, pinned and non-vacuous; independent audit verifier supplied | **PASS with repairs** (one block asserts on floating-point values) | R-O2HC-3 |

No item is FAIL. Item 1's theorem is correct as a uniform probability
statement; its remaining gaps are two omissions in the displayed union bound
and one mis-stated far-region exponent, none of which changes a conclusion.
Item 2's boundary is a correct, honestly scoped reduction. Item 5's verifier is
pinned and non-vacuous but its far-region block is not exact.

## 1. Item 1: the uniform-in-`h'` analysis

**What is re-derived.** Theorem 3.1: for `L >= 400`, `h0 >= 6L/5`, `u >= 3`,
`B >= h0` and `n >= C_A N*(B,L,2^-u)`, `C_A = 2^27`, the maximizer of
`f_n(h) = sum_j log(1+delta_j/h)` over `[L, Hcap]`,
`Hcap = max(L, floor((nL/u)^{1/4}))`, is `h0` with probability at least
`1-2^-u`. The proof is sound in outline and each step re-derives:

- **Chernoff/Bhattacharyya.** For `h != h0`, Markov on `prod_j sqrt(q_h/q_h0)`
  gives `Pr_{h0}[f_n(h) >= f_n(h0)] <= H(h,h0)^n`. Correct.
- **`1-H` to chi-square.** With `Z = q_b/q_a - 1` under `q_a`,
  `1-H = E[(sqrt(1+Z)-1)^2/2]` (using `E Z = 0`) and
  `(sqrt(1+Z)+1)^2 <= 2(2+Z) <= 2(2+M)` give
  `H <= exp(-chi^2(q_a||q_b)/(4(2+M)))`. Correct, and symmetric in the pair,
  so the direction `a = max`, `b = min` is legitimate.
- **A-line inputs.** `chi^2 = d^2/(a b^2) E_P[delta^2/(a+delta)] >=
  d^2 v L/(a b^2 (a+56L))` and `M <= d 56L/(b(a-L))` are Theorem 5.2(3),(5)
  of the audited qeval note in their repaired form. Correct.
- **Near region `a <= 2b`.** `M <= 280`, `a b^2 (a+56L) <= (292/3) h0^4`,
  exponent `>= a_I d^2` with `a_I >= c_A u`,
  `c_A = 2^27 v/(52500*109792) = 1.23839...` (`a_I = 3.71517...` at `u = 3`).
  Every step is exact and I recomputed the constants.
- **Far region `a > 2b`.** The two cases `h > 2h0` and `h < h0/2` give
  `chi^2 >= 3vL/(292 h0^2)` and `>= vL/(229 h0^2)`, `2+M <= 338`, hence
  exponent `>= n v L/(309608 h0^2)`. Correct.

**R-O2HC-1 (the near-region count).** The union is over `h`, and in the near
region there are **two** values `h = h0 +- d` at each distance `d` (for
`d <= h0/2`; e.g. `h0 = 100`, `L = 80`, `Hcap = 200` has `70` candidates while
`sum_d 1 = 50`). The displayed bound `sum_{d>=1} exp(-c_A u d^2) <= 2^-u` and
the verifier's `TAIL` therefore do not bound the union probability; the
correct bound is `2 sum_d exp(-c_A u d^2)`. It still closes: the two-sided tail
is `0.0493... < 1/8` at `u = 3` and at most `2^-u` for `u = 3,4,5,10,100`
(exact in the audit verifier).

**R-O2HC-2 (the far-region exponent display).** The note says "at the least
promise `n`, `h0 = 6L/5`, `Hcap < 4096` and the exponent is `758.857...`". But
`h0 = 6L/5` is the *best* case of the bound `n v L/(309608 h0^2)`, which
decreases in `h0`; the worst case is `h0 = Hcap` (`h0 <= B <= Hcap` is
established). Correctly, with `z = Hcap = (nL/u)^{1/4}`, the exponent is at
least `V u z^2/309608`; at the least promise `z = 3413` and the bound is
`6002.87...`, giving a far-region contribution `<= 3413 e^{-6002.87}`. The
pinned `758.857...` is the value of the exponent at `h0 = 6L/5` divided by
`L` (the exponent there is `303542.89...`), not the exponent; it is nevertheless
a valid lower bound on the worst case (`758.857 <= 6002.87`), so no conclusion
changes. The product `z exp(-V u z^2/309608)` is decreasing for
`z^2 > 309608/(2Vu)`, satisfied at the least promise.

**R-O2HC-5 (`h = L`).** The union `[L, Hcap]` contains `h = L`, where the
qeval formulas are stated for `h, h' > L`. The identities hold at `h = L` by
the same algebra (the audit verifier checks the closed form and the delta
identity at `h = L` and the chi-square formula at `b = L`), so this is a
coverage-of-hypotheses gap in the citation, not in the mathematics.

**The `(P-complete)` question.** The note does **not** claim `(P-complete)`,
and Remark 3.3 and the `§0` table state the exact failure: Theorem 3.1 is
`h`-correctness on `H_A` with `c_q = C_A`, but no certificate accepted by a
fixed `VERIFY_u` is constructed, and nothing is said about `(P-sound)`. That
is the exact point of failure of the conversion (Definition P needs
`out_q` to return a verified pair). The uniform statement itself is proved:
the union is over the finite integer set `[L, Hcap]`, `Hcap` depends only on
`(n, L, u)`, and `B <= Hcap` at the promise scale (`C_A c_B = 2556.53...`).
`H_A` membership of the family is the audited r2-open Theorem 2.2 (import,
not re-proved).

## 2. Item 2: coverage

**Correct reductions.** Proposition 4.2 is a faithful unpacking of
Definition P: `(P-complete)` at `h in H_A` and `(P-sound)` at `S` give the two
error displays, and the two-point argument gives
`TV(q_h^{tensor n}, q_S^{tensor n}) >= 1 - 2^{1-u}` (consistent with the
imported Lemma 5.3). Proposition 4.3 (the A-line score depends on `Y` only
through `(n_A,n_C)`) follows from Lemma 2.1. Proposition 4.5 uses the repaired
qeval Theorem 2.2(4). Proposition 4.6 correctly observes that pairwise
separation is free at `N*` and that the difficulty is simultaneity.

**R-O2HC-4 (Proposition 4.4, one sentence).** The conclusion is correct: if
`law(n_A,n_C | q_S) = law(n_A,n_C | q_h)` then `(Kf_S)_c = (Kf_h)_c` for
`c = A, C` and `(Kf_S)_G + (Kf_S)_T = (Kf_h)_G + (Kf_h)_T`; since
`K(a,G) = K(a,T)` for every `a`, the last sum gives both coordinates, and
`K` invertible gives `f_S = f_h`. The proof sentence "the cell law determines
`E[n_c]` for every letter `c`" is imprecise -- the `(n_A,n_C)` law determines
`E[n_G]+E[n_T]`, not the two separately -- but the missing step is one line as
above. The m = 1 and m >= 2 conclusions are exact and the verifier checks the
`m = 2` second-moment mismatch.

**R-O2HC-6 (`chi^2 >= 2(1-2^{1-u})^2/N*`).** In the verifier's Block G comment
(which underpins the `C_pair` display of Proposition 4.6) this is read off
"Lemma 5.3 + Cauchy-Schwarz". At `n = N*`, `chi^2 >= 4 tv^2` with
`tv = 1-2^{1-u}`, and `(1+c)^{N*} - 1 >= 4 tv^2` gives
`c >= ln(1+4tv^2)/N*`; the simplification `2 tv^2/N*` needs
`ln(1+4tv^2) >= 2 tv^2`, which holds at `u = 3` (`ln(13/4) = 1.1789... >= 9/8`)
but fails from `u = 4` on (`ln(65/16) = 1.402 < 49/32`, exact in the audit
verifier). The quoted `C_pair <= 2085` at `u = 3` is exact
(`2084.98...`); at `u >= 4` the values are arithmetic of the displayed formula,
not a derived statement. No conclusion depends on it.

**The boundary is honest.** Boundary 4.6 states exactly what is missing. The
two displays are a *necessary* condition on a promise-certified branch with
`H_A subseteq H_q` (take `E` = "verified output lying in `H_A`": completeness
gives the first, soundness the second), not a sufficient one -- `(P-sound)`
also constrains verified wrong outputs outside `H_A`. The note says "must
exhibit", so it is stated one-directionally, and the profile event
`{argmax f_n = h}` is not itself a branch output event (it carries no
certificate); the note attributes to Theorem 3.1 only the first half. The
obstruction is located exactly: the `1`-mer statistic is not separating
(`m >= 2`, letter permutations fixing `A,C`), the full read is
(Proposition 4.5), and the missing object is one composite `O(nL)` test with a
uniform level. Explicit constants are present (`M <= 280`, `C_pair <= 2085`,
`C <= 1.23 x 10^8`, `4538.85...` at the pin).

## 3. Item 3: no closure and the epistemic distinctions

PASS. The `§0` table marks "`O2` closed" **NO** and "`(P-complete)` on `H_A`"
**NO (verified-certificate form OPEN)**; `§5` separates proved here
(Lemmas 2.2, 2.3, 3.2, Theorem 3.1, Propositions 4.2-4.4, the reductions),
imported audited (the A-line law, `H_A` membership, `X5(2)`, the minimax
separation, Definitions V/P), computed exact (the verifier) and open
(`(P-sound)`, the certificate, the composite test, `(SUP')`, `X8'`, `O2`,
milestone 2); `§7` and the Ledger repeat "not claimed". No leaf is upgraded,
no milestone is claimed, and no general lower bound is asserted. The title's
"exact boundary" is a boundary statement of the missing object, not a closure.

## 4. Item 4: scope and hygiene

PASS. Exactly `epsilon = 1/20`: `K(a,a) = 19/20`, `K(a,b) = 1/60` for
`a != b`, and no other noise rate appears. The packet verifier imports only
`fractions`, `itertools`, `math`; no numpy. The packet adds only the note and
its verifier (no Lean file), so there is no new `axiom`, `sorry` or `admit`;
this audit adds no Lean file either.

## 5. Item 5: the verifiers

**Packet verifier.** `python3 docs/research/verify_506_x10_o2_hacoverage.py`
prints `TOTAL CHECKS: 4048` and `ALL CHECKS PASSED` in about `9-11` s at
`13` MB peak, matching the note's `4048` and "about `9` s". The total is pinned
(`PINNED = 4048`), and the checks are non-vacuous: exhaustive closed-form
instances, exact moments, certified unimodality, pinned constants, cell-law
forcing and semantic mutations.

**R-O2HC-3 (Block D is not exact).** `C0_SQRT = V * (CA * CB * U) ** F(1, 2) /
(...)` evaluates `Fraction ** Fraction(1,2)`, which Python returns as a
`float`; `FAR_EXP` and the five `D far ...` assertions are then floating-point
comparisons, contradicting the note's "no floating point in any assertion".
The pinned `758.857...` is also not the quantity described (R-O2HC-2). The
conclusions of the block are true, but the block is not an exact certificate;
the audit verifier redoes the far region with exact rationals.

**Independent audit verifier.**
[verify_506_x10_o2_hacoverage_audit.py](verify_506_x10_o2_hacoverage_audit.py)
(no shared code, written for this audit) prints `TOTAL CHECKS: 5082` and
`ALL AUDIT CHECKS PASSED` in about `2` s at `13` MB peak. It independently
checks: (A) the A-line closed form, the delta identity and the power-sum form
against the definition, including `h = L`; (B) the exact moments under `P` and
`q_h`; (C) the profile shape by exact rational comparison (no logarithms), on
histograms that fall, rise-then-fall and still rise; (D) the near-region
two-sided tail `<= 2^-u` for `u = 3,4,5,10,100` and the far region at the
worst truth `h0 = Hcap` (`Hcap = 3413`, exponent `>= 6002.87`), with the total
below `1/8` at `u = 3`; (E) the cap constant; (F) sufficiency, the exact
`(n_A,n_C)`-law forcing at small lengths, the `m = 2,3` mean/second-moment
behaviour, and the singleton own-length fibre of `A^{h-1}C` at small `L`;
(G) the `TV`/`chi^2` formulas against brute force and `C_pair` at `u = 3`;
(H) the `u = 3` chi-square step and its failure at `u = 4`; (I) semantic
mutations (closed-form coefficient, `v`, `M = 560`, chi-square denominator).

## 6. Repairs applied on this branch

- **R-O2HC-1** ([x10-o2-hacoverage-506.md](x10-o2-hacoverage-506.md) Theorem 3.1 Region 1, `§6` Block D description and [verify_506_x10_o2_hacoverage.py](verify_506_x10_o2_hacoverage.py)): the near-region union has two candidates per distance, so the tail must be doubled; `2 sum_d exp(-c_A u d^2) <= 2^-u` holds for `u >= 3`.
- **R-O2HC-2** (Theorem 3.1 Region 2 and its verifier block): the far-region exponent is evaluated at the worst truth `h0 = Hcap = (nL/u)^{1/4}`, where it is `>= V u z^2/309608` (`6002.87...` at the least promise), not at `h0 = 6L/5`; the pinned `758.857` is a valid lower bound but not the exponent, and the exponent is `sqrt(u)`-scaled, not linear.
- **R-O2HC-3** ([verify_506_x10_o2_hacoverage.py](verify_506_x10_o2_hacoverage.py) Block D): `C0_SQRT`/`FAR_EXP` are floats by `Fraction ** Fraction(1,2)`; the note's "no floating point" claim covers them only after this is repaired to exact rational bounds.
- **R-O2HC-4** (Proposition 4.4 proof): the `(n_A,n_C)` law determines `E[n_G]+E[n_T]`, not `E[n_G]` and `E[n_T]` separately; the coordinates are recovered from `K(a,G) = K(a,T)`, and the conclusion is unchanged.
- **R-O2HC-5** (Theorem 3.1 proof): the A-line formulas are used at `h = L`, outside qeval Theorem 5.2's stated `h > L`; the identities hold there by the same algebra.
- **R-O2HC-6** ([verify_506_x10_o2_hacoverage.py](verify_506_x10_o2_hacoverage.py) Block G comment): `chi^2 >= 2(1-2^{1-u})^2/N*` needs `ln(1+4tv^2) >= 2tv^2`; valid at `u = 3` (the pinned `C_pair`), not for `u >= 4`. The exact form is `chi^2 >= ((1+4tv^2)^{1/N*}-1)`.

## Ledger

- **Question.** Is the O2 A-line coverage packet correct? (Exactly
  `epsilon = 1/20`, `X8'` on `R2_open`: a uniform-in-`h'` analysis of the
  A-line likelihood process, and a coverage argument for `(P-sound)` or the
  exact boundary.)
- **Result.** Theorem 3.1 is a correct uniform-in-`h'` probability bound
  (`C_A = 2^27`) after R-O2HC-1, R-O2HC-2 and R-O2HC-5; it is `h`-correctness
  on `H_A`, explicitly not `(P-complete)` (no verified certificate) and not
  `(P-sound)`. The coverage section is a correct boundary with explicit
  constants after R-O2HC-4 and R-O2HC-6: the A-line `1`-mer statistic is not
  separating, the full read is, and the missing object is one composite
  `O(nL)` test. Nothing upgrades `O2`.
- **Epistemic class.** Independent audit of a research note, with repairs
  applied. The finite claims are exact computations; Theorem 3.1 remains the
  packet's research result, re-derived here.
- **Assumptions.** Scope lock
  ([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)); exactly
  `epsilon = 1/20`; `L >= 400`; `u >= 3`; `B >= h0`; Definitions V/P; the
  word-RAM model for every cost statement.
- **Evidence.** [x10-o2-hacoverage-506.md](x10-o2-hacoverage-506.md);
  [verify_506_x10_o2_hacoverage.py](verify_506_x10_o2_hacoverage.py) (`4048`
  checks, about `11` s, `13` MB);
  [verify_506_x10_o2_hacoverage_audit.py](verify_506_x10_o2_hacoverage_audit.py)
  (`5082` checks, about `2` s, `13` MB); the imported audited notes cited in
  the packet note's `§1`.
- **Failed approaches.** Treating the near-region tail as one term per
  distance (R-O2HC-1); evaluating the far region at `h0 = 6L/5` (R-O2HC-2);
  using floating point for the far-region pin (R-O2HC-3); deriving all four
  letter means from the `(n_A,n_C)` law (R-O2HC-4); using qeval Theorem 5.2 at
  `h = L` without extending it (R-O2HC-5); simplifying
  `((1+4tv^2)^{1/N*}-1)` to `2tv^2/N*` for every `u` (R-O2HC-6).
- **Recommended next packet.** The same as the note's: a `(P-sound)`
  goodness-of-fit for the A-line at `C N*` -- one computable full-read
  statistic with level `2^-u` over `{q_h}` and power `2^-u` against every
  `S in C_506 \ H_A`, using the `m`-fold family `A^{mh-m}C^m`, or a proof that
  no such statistic exists in a stated `O(nL)` interface class. A second
  packet: a certificate verifier `VERIFY_u` for the A-line profile
  maximizer, to turn Theorem 3.1 into the verified form of `(P-complete)` on
  `H_A`. Do not upgrade `O2` without the full `(P-complete)` + `(P-sound)` +
  certificate + `O(nL)` package.
- **Branch/commit.** `research/506-s50-o2hacoverageaudit-20261223`, based on
  `origin/research/506-s50-o2hacoverage-20261223` (`65a6baba`) with
  `origin/optimal-noisy` (`6e29c8ce`) merged; the audit commits contain this
  review, the audit verifier and the `AUDIT-STATUS` paragraph in the `O2`
  section of [m2-gap-map-506.md](m2-gap-map-506.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O2HC-1..6** (repairs applied on this audit branch); the uniform-in-`h'` identification holds with `C_A = 2^27`, coverage `(P-sound)` is not proved, `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

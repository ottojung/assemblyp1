# Independent audit of the two-sided kernel note at `e = L/4` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs R-X4-1-R-X4-12 (applied on
this audit branch, Section 9 of the note); the repaired note is not
re-audited.** The note's own conclusion is unchanged: `(Info-Upper)` stays
a **conjecture**, no leaf is upgraded and O4 stays **OPEN**.

Audit target: `x10-o4-law4-506.md` on
`origin/research/506-s50-o4law4-20261217` at `2e380857` (the note commit is
`22d62c90`). Own verifier:
[verify_506_x10_o4_law4_audit.py](verify_506_x10_o4_law4_audit.py)
(standard library only; exact integer/rational arithmetic; no code shared
with the target verifier or any earlier 506 verifier; different methods
throughout: the chain laws by brute force over all `4^m` noisy words, the
powers by direct convolution and by Kronecker packing, `U'_0, V'_0` from
the full pooled zero atom divided by the bulk zero atom). It prints
`OK: 11471 exact checks passed` in about 35 s (15 MB peak memory); its own
mutation run catches 6 of 6.

Branch `research/506-s50-o4law4audit-20261217`, based on
`research/506-s50-o4law4-20261217` with `origin/optimal-noisy` merged.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `U'_0, V'_0 >= (39/400)^{3(m-1)}` (Lemma Z3) | **PASS with repair R-X4-1** (the displayed product identity is false; the conclusion is true and is now proved at `m = 4`, the only case used) |
| 2 | The `j = 0` row: `T_{0,j} = 1 - tau_j`, `N tau_j <= 1`, `b_0 = 1` | **PASS with repair R-X4-2** (the identity is exact; `N tau_j <= 1` fails at `j > M`; the sum display lacked `60^{-4N}` and its numeric was wrong) |
| 3 | The lower half `T_{j,j'} >= (1-tau_j)(1-tau_{j'})` (Lemma Z2) | **PASS with repair R-X4-3** (the parenthetical monotonicity direction is backwards; the conclusion is exact and is checked for all pairs on the range) |
| 4 | The exact `T_{j,j'}(N)` computation on `3 <= N <= 20, 50, 100`, `j, j' <= 9`, explicit `b_j`, labels | **PASS with repairs R-X4-4-R-X4-6** (full range reproduced, both laws; three `j = 1` entries, the `2700` count and the `gA_4`-only scope corrected; the labels are right) |
| 5 | The Riccati recurrence and the binomial comparison with its counterexample | **PASS with minor repair R-X4-9** (both proofs correct line by line; the equality condition needs `k >= 2`) |
| 6 | The conditional derivation of `L chi^2 <= C` (goal 3) | **PASS with repair R-X4-7** (correctly conditional, hypothesis is exactly the missing upper half; the algebra is right, the quoted constants are not) |
| 7 | The failed approaches | **PASS with repairs R-X4-8, R-X4-11** (the binomial obstruction exact; the MGF requirement reproduced; the `R_1(M)` constant and the `kappa` intermediate corrected) |
| 8 | Scope: O4 OPEN, no leaf upgraded, no earlier repair reintroduced, no merged theorem contradicted | **PASS** |
| 9 | The companion verifier: rerun, checks non-vacuous | **PASS with recorded limits** (`3016` checks in about 12 s; 8 of 8 own mutations caught; 7 of 8 additional weakening mutations survive, so it does not cover the note's full claims) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-X4-1-R-X4-12 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.>>

## 1. Method and scope

I read the target from scratch on its branch and did not write it. Before
judging it I read the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the O4
entry of [m2-gap-map-506.md](m2-gap-map-506.md), and the earlier notes it
cites with their reviews:
[x10-o4-seq-506.md](x10-o4-seq-506.md) /
[x10-o4-seq-506-review.md](x10-o4-seq-506-review.md) (`H_d`, `Z_e^{T,C}`,
Lemma INFO, SEQ-TC, repairs S-A1-S-A7),
[x10-o4-law-506.md](x10-o4-law-506.md) /
[x10-o4-law-506-review.md](x10-o4-law-506-review.md) (Lemma L1, repairs
R-L1-R-L5),
[x10-o4-law2-506.md](x10-o4-law2-506.md) /
[x10-o4-law2-506-review.md](x10-o4-law2-506-review.md) (repairs
R-A1-R-A4) and [x10-o4-law3-506.md](x10-o4-law3-506.md) /
[x10-o4-law3-506-review.md](x10-o4-law3-506-review.md) (Lemmas C0, X1, X2,
X3, repairs R-X3-1-R-X3-11). Those repairs stay in force; the target
reuses the repaired two-sided missing input R-X3-8, the `1/Var(gA_4) =
1200.778` constant R-X3-5 and `U'_0, V'_0 > 0` R-X3-3, and reintroduces none
of them.

My verifier recomputes every object from the definitions by a different
route than the target: the `m = 4` chain law is enumerated over all `4^4`
noisy words with the exact letter weights (the target uses a two-state DP);
`p(x)^N` is computed by repeated convolution and independently by
Kronecker substitution into one big integer (the target uses the derivative
recurrence P1); `U'_0, V'_0` are the full pooled zero atom over all `e`
residue chains divided by the filler zero atom to the `e-3` (the target
recomputes only the at-most-three marker chains and fills with `gA_4`).

Not reproduced, for resource reasons: nothing of the note's exact range.
The note's resource-limited `L = 8192` exact run is not reproducible here
either and stays labelled as such.

## 2. Item 1: `U'_0, V'_0` (PASS with repair R-X4-1)

The exact values at `e = 64` reproduce with my code
(0.3220879506179..., 0.2864595500675..., 0.9743924826011...,
0.2865212097593... for `u_e, v_e, u_{e+1}, v_{e+1}`), as do the quoted
rounded values `0.322088, 0.286460, 0.974392, 0.286521`, the lower bound
`(39/400)^9 = 7.96*10^-10` and the exact minimum over the 256 truth chains
at `m = 4`, `13289/1440000` at `TCTC`.

The proof line is wrong. `chain_law(0) = prod_{edges} (1 -
P(Y_i=T) P(Y_{i+1}=C))` is not an identity: the chain `TCT` gives
`7/72` against `140361/1440000` (my [A], exact). The product is not a
lower bound, so the "hence" does not follow. The conclusion is true: at
`m = 4` conditioning on `Y_2, Y_3` gives the displayed term for the two
cases `(b_2, b_3) != (T, C)` and `= (T, C)`, both `>= (39/400)^3`; the
three chain factors of `u_d(0), v_d(0)` then give `(39/400)^9`. For
`m > 4` only `chain_law(0) >= (1/20)^m` is proved. `m = 4` is the whole
`e = L/4` family, so goal 2 is intact.

The trend sentence was also wrong: `u_e(0)` is exactly constant in `e`
(my verifier checks the four values are equal), and `v_e(0)`, `u_{e+1}(0)`,
`v_{e+1}(0)` increase; the note said `d = e` decreases.

## 3. Item 2: the `j = 0` row (PASS with repair R-X4-2)

`T_{0,j} = sum_k A_k A_{k-j}/A_k = sum_{k>=j} A_{k-j} = P(X <= M-j) =
1 - tau_j` is exact, also for `j > M` with `tau_j = 1`; my verifier checks
it for all `j <= 9` on the whole range.

`N tau_j <= 1` is false as stated for `j <= 9` and all `N >= 3`: at
`N = 3`, `j = 9` (and `j = 7, 8`) the support is `M = 6 < j`, so
`tau_j = 1` and `N tau_j = 3`; at `N = 4`, `j = 9` it is `4`. The
companion verifier only checks `j <= 6`, which hides this. The displayed
sum was also missing the `60^{-4N}` denominator of the integer `p_i`
(with it the sum at `N = 10` is `3.8*10^-8` for `gA_4`, `0.271` for
`gT_4`, both `< 1`, and decreasing in `N >= 10`; the quoted
`< 9*1.5*10^-3` is not the value). The repaired lemma is `1 <= j <=
min(9, N+1)`; the remaining pairs have `tau_j <= 1 <= b_j/N` since
`b_j >= b_5 = 4.91*10^8`. `b_0 = 1` works on the whole range.

## 4. Item 3: Chebyshev lower half (PASS with repair R-X4-3)

`R_j(k) = A_{k-j}/A_k` is `0` for `k < j` and `prod_{i<j} rho(k-i)` on
`[j, M]`. Log-concavity of `A` gives `rho(k) = A_{k-1}/A_k`
**nondecreasing** (the note and the law3 note both write "nonincreasing";
the ratio sequence of a log-concave sequence is increasing). Hence `R_j`
is nondecreasing on `[0, M]` and Chebyshev's sum inequality gives
`T_{j,j'} = E_A[R_j R_{j'}] >= E[R_j] E[R_{j'}]`, with
`E[R_j] = 1 - tau_j`. `(1-tau)(1-tau') >= 1 - tau - tau'` is exact.
I check the resulting inequality exactly for every pair `j, j' <= 9` at
every `N` in the range (no violation), and `R_j` monotone. With
`N tau_j <= 1` (item 2) the lower half follows for every pair except
`(0,0)` where `b_0 b_0 = 1 < 2` but `T_{0,0} = 1`.

## 5. Item 4: the exact computation (PASS with repairs R-X4-4-R-X4-6)

Reproduced by my own code (direct convolution; exact `Fraction`s), for the
**whole claimed range**: `N in {3,...,20, 50, 100}`, all `0 <= j <= j' <= 9`
(2000 ordered pair checks) for `gA_4`, and the same for `gT_4`; the
`b_j^2` list (`1201.3237, 1.310617*10^6, 3.202890*10^9, 1.800952*10^13,
2.412492*10^17, 6.497766*10^21, 3.842367*10^24, 1.120944*10^29,
6.509337*10^31`); the supremum locations (`N = 3` for `j <= 6`, `4, 4, 5`
for `j = 7, 8, 9`); the diagonal table rows `j = 1..6` at
`N = 3, 4, 5, 10, 20, 50, 100` and `j = 7, 8, 9` at their suprema; and the
full `j = 1` row at every `N` in the range.

Three entries of the `j = 1` row are wrong in the note: `N(T_11-1)` is
`1201.1543` at `N = 4` (not `1201.32`), `1201.0652` at `N = 5` (not
`1201.29`) and `1200.8029` at `N = 50` (not `1200.81`). The other table
entries reproduce to the displayed digits. The note also says `2700` pair
checks; the `[G]` block has `20 * 100 = 2000`. The labels are correct: the
range is "computed exact ... for the displayed `N` only", the supremum
over all `N` is "not proved", and the upper half for `j, j' >= 1` is
"open". The companion verifier checks `gA_4` only; I verified that the
`gT_4` instance holds with the same `b_j` on the same range, but that is
not in the note's verifier.

## 6. Item 5: Riccati and the binomial comparison (PASS with minor repair R-X4-9)

Lemma Q1: `p q' = N p' q` with `q = p^N`; the coefficient of `x^{k-1}` is
`p_0 k A_k + p_1 (k-1) A_{k-1} + p_2 (k-2) A_{k-2} = N p_1 A_{k-1} + 2 N
p_2 A_{k-2}`, i.e. the three-term recurrence; dividing by `A_k` and using
`A_{k-2}/A_k = rho(k) rho(k-1)` gives the Riccati form. The base is
`rho(1) = A_0/A_1 = p_0/(N p_1)`. I check the recurrence exactly for
`N = 1..20, 50, 100` and every `k` (the target checks `N <= 10`).

Lemma Q2: `rho_B(k) = k p_0/(p_1(N-k+1))`; `rho_A(k) <= rho_B(k)` is the
Riccati recurrence with a nonnegative dropped term; `E_0 = 1` because
`s q = p_0`; `E_k/E_{k-1} = rho_B(k)/rho_A(k) >= 1` telescopes to
`A_k >= s^N B_k`. The reverse is false exactly: at `N = 2`, `k = 2`,
`A_2 = p_1^2 + 2p_0p_2 = 142495206 > 116596804 = p_1^2 = s^2 B_2` (integer
values, my [D]). One precision: equality `A_k = s^N B_k` holds at
`k = 0, 1` for every `p_2`; the `iff p_2 = 0` is only for `k >= 2`.

## 7. Item 6: the conditional derivation of `L chi^2 <= C` (PASS with repair R-X4-7)

The statement is explicitly conditional ("Conditional statement (not
proved)"), and its only missing hypothesis is the upper half of (MI): the
lower half is Lemma Z2 and the `U'_0, V'_0` bounds are Lemma Z3. The
derivation is correct: `sum c_j = 0` gives `sum c c' T = sum c c' (T-1)`,
`|sum c c' (T-1)| <= (sum |c_j| b_j)^2/N` by (MI), and Lemma X2 plus
Lemma C0 give the two terms; `L/N = 4e/(e-3) <= 8` for `e >= 6` is exact,
and `L KL <= L chi^2` is `KL <= log(1+chi^2) <= chi^2`.

The explicit constants are wrong. At `e = 512` I recompute `c_0 =
0.652305` and `c_1 = -0.651278` (matching the note), `|c_j| <= 1.03*10^-3`
for `j >= 2` (matching), but the exact coefficients decay much faster:
`c_2 = -1.0269*10^-3`, `c_3 = -5.37*10^-7`, `c_4 = -1.07*10^-10`,
`c_5 = -6.5*10^-15`, `c_6 = -1.4*10^-21`, `c_j = 0` for `j >= 7`; the
`d_V` coefficients are small in the same way. Hence `S_c = sum |c_j| b_j =
24.43` and `S_v = 17.23`, dominated by `j = 1` for `c`, not by `j = 9`:
`8(S_c^2/u_0 + S_v^2/v_0)` is `9.0*10^12` with `u_0 = v_0 = (39/400)^9`
and `2.3*10^4` with the exact `U'_0 = 0.322088`, `V'_0 = 0.286460`. The
note said `2*10^27` and `10^12`, as if every `|c_j|` attained its bound.
The conditional nature and the separate unproved `c`-summability are
stated correctly.

## 8. Item 7: the failed approaches (PASS with repairs R-X4-8, R-X4-11)

1. The plain binomial upper bound is false exactly: item 5. **PASS.**
2. The MGF route: `R_j R_{j'} <= e^{t(X-mu)}` with `t = (j+j')/V` follows
   from the assumed `log R_1(k) <= (k-mu)/V` (the sum of the two
   geometric sums loses at most `(j(j-1)+j'(j'-1))/(2V) >= 0`), and
   `log E_A[e^{t(X-mu)}] = (j+j')^2/(2V) + O(...)`. The inequality is
   unproved; I reproduce the "true at every computed point" claim for
   `N = 1..20, 50, 100, 200` (the maximum is always at `k = 1`; `-3.212`
   at `N = 200`). **PASS** as a labelled heuristic.
3. The Chernoff/Markov tail: the inequality
   `sum_{k>K} A_{k-1}^2/A_k <= R_1(M) P(X >= K)` is valid, but
   `R_1(M) = A_{M-1}/A_M = N p_1/p_2` is `10798 N` for `gA_4`
   (`187.5 N` for `gT_4`), not `~10^{15} N`. The conclusion is narrowed to
   the exact values of `R_1(M) P(X >= N)`: `9.0` at `N = 1`, `0.018` at
   `N = 2`. **PASS with repair R-X4-8.**
4. In Section 4, `kappa_l ~ 2 p_2 l/(p_1 N)` is wrong (`rho_A ~ 1` on the
   bulk gives `kappa_l ~ 2 p_2/p_1`); the final `~10^-7 N` is right
   (exact check: `2 p_2 N/(1200 p_1) = 1.54*10^-7 N`). **Repair R-X4-11.**

## 9. Item 8: scope (PASS)

O4 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf is
upgraded, Corollary 6.2 stays conditional, and no milestone completion is
claimed. No claim removed by an earlier audit is reintroduced: the note
uses the two-sided R-X3-8 form, the R-X3-5 constant and the R-X3-3
positivity, quotes Lemma L1 at R-L1-R-L5, and keeps the SEQ-TC steps as
conjectures. No merged theorem is contradicted. The one slip it shares
with the merged law3 note (`rho` "nonincreasing") is corrected here with
a dated repair; the law3 conclusion is unaffected.

## 10. Item 9: the companion verifier (PASS with recorded limits)

`python3 docs/research/verify_506_x10_o4_law4.py` prints
`OK: 3016 exact checks passed` in 11.8 s. Its checks are real
computations (chain laws against `4^4` brute force, Riccati at `N <= 10`,
binomial comparison, the `j = 0` identity, Chebyshev, the `(MI)` range,
the fixed-point diagonal values), and its own 8 mutations are all caught.

Recorded limits: the checks cover less than the note claims. Seven
additional weakening mutations survive: `[C]` direct-convolution check
`N <= 4` (the `else True` branch), `[E]` `T_{0,j}` only `j <= 4` and
`N tau_j` only `j <= 6` (the general `j <= 9` is unchecked), `[F]`
Chebyshev only `j, j' <= 4` and `N <= 8`, `[H]` only `e in {8,16,32,64}`,
the `[G]` fixed point only `j <= 2` and `N in {200,400,800}`, and the
`[G]` pair loop narrowed to `j <= 5`. The `[I]` block is substring-only.
The `[G]` fixed-point error allowance is `2N` ulp, one ulp short of the
`2N+1` nonzero terms, harmless at the observed margin. The `[B]` mutation
`d` list to `e` only is caught (by the `checked >= 18` assertion).

## 11. Repairs applied

All are applied in [x10-o4-law4-506.md](x10-o4-law4-506.md) Section 9
(dated 2026-12-18), with the inline text marked:

R-X4-1 Lemma Z3: the false product identity, the proof at `m = 4` by
conditioning on `Y_2, Y_3`, the general-`m` remark, `(39/400)^9`;
R-X4-2 Lemma Z0: the false `A_{M-l} = 0`, the missing `60^{-4N}`, the
`j > M` counterexample and the narrowed `j` range, the corrected sum
value, the narrowed (MI);
R-X4-3 Lemma Z2: the `rho` direction, the `(0,0)` pair;
R-X4-4 Section 6: the three `j = 1` entries and the row-rise wording;
R-X4-5 Section 6 and Ledger: `2000` pair checks, `3016` exact checks;
R-X4-6 Section 6: the `gA_4`-only scope of the companion verifier;
R-X4-7 Section 7: the exact `c_j` decay, `S_c = 24.43`, `S_v = 17.23`,
the corrected conditional constants;
R-X4-8 Section 7: `R_1(M) = 10798 N`;
R-X4-9 Section 4: the equality condition at `k = 0, 1`;
R-X4-10 Section 2: `Var(gT_4)` is not computed by the companion verifier;
R-X4-11 Section 4: the `kappa_l` intermediate;
R-X4-12 Section 5: the trend in `e`.

## Ledger

- **Question.** Is the law4 note correct at its stated scope: Lemma Z3
  (uniform positivity of `U'_0, V'_0`), the `j = 0` row, the Chebyshev
  lower half, the exact two-sided kernel on the computed range with
  explicit `b_j`, the Riccati recurrence and the binomial comparison, the
  conditional goal 3, the recorded obstructions, and the companion
  verifier?
- **Result.** Yes after repairs R-X4-1-R-X4-12. Independently confirmed:
  the chain laws, the `e = 64` values `0.322088, 0.286460, 0.974392,
  0.286521`, the full `(MI)` range for both bulk laws, `b_j^2` and the
  supremum locations, Chebyshev for every pair, the Riccati recurrence to
  `N = 100`, the binomial comparison and its exact counterexample.
  Corrected: Lemma Z3's proof line (the conclusion is proved at `m = 4`),
  the `j > M` tail case, the `rho` direction, three table entries, two
  counts, the `gA_4`-only scope, the `e = 512` constants and the
  `R_1(M)` constant.
- **Epistemic class.** Independent audit with exact rational computation;
  the target remains a partial research note: `(Info-Upper)` is a
  conjecture and O4 is OPEN.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the `B = L`
  slice; Lemma L1, Lemma X1, Lemma X2, Lemma X3 and SEQ-TC at their
  audited scopes; the earlier repairs R-L1-R-L5, R-A1-R-A4 and
  R-X3-1-R-X3-11 stay in force.
- **Evidence.** [verify_506_x10_o4_law4_audit.py](verify_506_x10_o4_law4_audit.py)
  (`11471` exact checks, about 35 s, 15 MB peak memory, 6 of 6 mutations
  caught); the rerun of the target verifier (`3016` checks) and its
  mutation probes.
- **Failed approaches / limits.** The target verifier's checks do not
  cover `[C]` beyond `N = 4`, `[E]/[F]` beyond `j = 6 / 4`, the `gT_4`
  instance or the `[I]` text semantics; these are recorded, not repaired
  in the target's verifier.
- **Recommended next packet.** Prove the upper half of (MI) for
  `j, j' >= 1` (the Gaussian second-difference inequality
  `log R_1(k) <= (k-mu)/V`, or a local limit theorem with Edgeworth
  correction), which is unchanged by this audit.
- **Branch and commit.** `research/506-s50-o4law4audit-20261217`, based on
  `research/506-s50-o4law4-20261217` with `origin/optimal-noisy` merged,
  signed commit per `AGENTS.md`, pushed by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-X4-1-R-X4-12 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.

# Independent audit: x10-o7-selfnorm-506 (self-normalized KL refinement and the all-`h` antipodal block-variance bound)

Status: **independent audit note.** Session 51, 2026-12-23. Branch
`research/506-s50-o7selfnormaudit-20261223`, based on
`origin/research/506-s50-o7selfnorm-20261223` at
`48ce6731b4f6b1584bef01ed9f2d656a78855b3d`; `origin/optimal-noisy` at
`6e29c8ce` is merged into it first (clean auto-merge; both sides of the
gap-map entry kept). Overall **FAIL as stated for the `B = L` constant,
PASS for the antipodal theorem**; the constant the note's own argument
proves is `a/2 = 1413.828...`, not `a = 2827.657...`.

Target (read from scratch; I did not write it):

- [x10-o7-selfnorm-506.md](x10-o7-selfnorm-506.md)
- [verify_506_x10_o7_selfnorm.py](verify_506_x10_o7_selfnorm.py)

Scope lock (read): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon = 1/20`, primitive circular
singleton own-length-`L`-spectrum fibre truths, unknown `h,B`, common `L`,
`n` iid uniform-start oriented reads, the estimator gets neither `h` nor
`B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`).

References read (repaired/audited forms, on `origin/optimal-noisy`): the
O7/E27 entry of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-variance-506.md](x10-o7-variance-506.md) and
[x10-o7-variance-506-review.md](x10-o7-variance-506-review.md)
(R-O7VA-1--R-O7VA-7; the exact variance `Var_x[z] = 2aL + c_0`, the
Bennett-per-block bound and the repair R-O7VA-1 that the antipodal
proposition needs the block-variance sum); [x10-o7-klbound-506.md](x10-o7-klbound-506.md)
and [x10-o7-klbound-506-review.md](x10-o7-klbound-506-review.md)
(R-O7KL-1--R-O7KL-4; the mean constant `a` and the audited `KL >= 1/(4L)`);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(Definition V, `C_BL = 3 x 10^14`, `c_= = 10^-8`); the interface
[composition3-promise-506.md](composition3-promise-506.md) §3.2
(Definition P/V).

Independent audit verifier (new, stdlib only, no shared code with the target
verifier): [verify_506_x10_o7_selfnorm_audit.py](verify_506_x10_o7_selfnorm_audit.py).
It uses integers and `Fraction`s only (no floating point in any decision)
and takes different routes from the target: the cyclic Doob martingale
from the definitional conditional law `M_j = E[z|F_j]` (not from the
increment formulas); the pins `b`, `v*` by exact equality of the maxima over
every local configuration at `L = 4..12`; the `psi` identity and the constant
actually proved; the antipodal partition rebuilt from its written
specification; the ZC read law in scaled integer form
`q_x(y) = mass_x(y)/(|x| 60^L)`. Run: `OK (x10-o7-selfnorm-506 audit, 4149
checks)` and `OK (x10-o7-selfnorm-506 audit, 4156 checks, mutations
included)`, about 21 s at 16 MB, also under `ulimit -v 1500000`.

Packet verifier, before the repairs: `python3 docs/research/verify_506_x10_o7_selfnorm.py`
gives `OK (x10-o7-selfnorm-506, 9540 checks)` (1m32s, 16 MB) and `--mutate`
gives `OK (x10-o7-selfnorm-506, 9548 checks, mutations included)`; per block
`[A] 48`, `[B] 8047`, `[C] 899`, `[D] 96`, `[E] 440`, `[F] 10`, matching §9.
After the repairs: `OK (x10-o7-selfnorm-506, 9469 checks)` and `OK
(x10-o7-selfnorm-506, 9477 checks, mutations included)`, with `[D] 25`.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The self-normalized refinement is correct: predictable-variation concentration and every hypothesis (martingale increments, conditional variance) | **PASS with repairs** (R-O7SN-2; the martingale, `v_j`, the concentration of `V`, the supermartingale and the Cauchy-Schwarz step are correct; the `psi` of Lemma 4.2 is `s^2/(1-2bs/3)`) |
| 2 | The all-`h` antipodal variance bound: complete and correct finite case analysis on the `O(1)` boundary configurations | **PASS** |
| 3 | Explicit constants correctly derived; ZC and Definition P/V at the benchmark budget; no O7 closure | **FAIL as stated** (R-O7SN-1: the proved constant is `a/2`, not `a`, and the pins `2200`/`2780` are invalid; the ZC, Definition P/V, benchmark-budget and no-closure parts PASS) |
| 4 | O7/E27 remains OPEN; exactly `epsilon = 1/20`; no new axiom/sorry/admit | **PASS** |
| 5 | Verifier reruns and is pinned/non-vacuous; independent audit verifier provided | **PASS with repairs** (R-O7SN-3) |

AUDIT-STATUS: <<Independent audit `o7selfnormaudit-20261223` ([x10-o7-selfnorm-506-review.md](x10-o7-selfnorm-506-review.md) §0): overall **FAIL as stated for the `B = L` constant, PASS for the antipodal theorem** (R-O7SN-1--R-O7SN-3; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`). Target verifier rerun after the repairs `OK (x10-o7-selfnorm-506, 9469 checks)` and `--mutate` `OK (x10-o7-selfnorm-506, 9477 checks, mutations included)`; independent verifier [verify_506_x10_o7_selfnorm_audit.py](verify_506_x10_o7_selfnorm_audit.py) `OK (x10-o7-selfnorm-506 audit, 4149 checks)`, no shared code. R-O7SN-1: Corollary 5.1 substituted `psi = 1/(2L(L-b/3))` (the header `kappa_s`), but Lemma 4.2 forces `psi = s^2/(1-2bs/3)`; the proved constant is `a/2 = 1413.83...`, not `a = 2827.66...`, and the pins `L KL >= 2200` at `10^4` and `2780` at `10^5` are invalid (exact grid values about `1225.45` and `1394.52`). R-O7SN-2: the Lemma 4.3 factorization is an inequality, not an identity. R-O7SN-3: the target verifier's `[D]` pinned the wrong `psi` and several mutation checks were weak; repaired. The antipodal all-`h` block-variance bound (Theorem 6.4) is correct and complete.>>

## 1. Item 1: the self-normalized refinement

**PASS with repairs (R-O7SN-2).** I re-derived the martingale from its
definition and recomputed the finite claims with my own code.

- **Martingale (Lemma 1.1).** Under `P_i` the read letters are independent
  with `Pr[Y_j = u] = 1/60 + (14/15)[u = U_j]`. I rebuilt
  `M_j = E[z | F_j]` by exact enumeration of the conditional law at `L = 4`
  (every `i`, every read, using the full joint law) and checked
  `sum_j d_j = z - a` on every read, `E[d_j | F_{j-1}] = 0`, and
  `v_j = E[d_j^2 | F_{j-1}]` (audit verifier `[B]`). The three increment
  displays are correct: for `1 <= j <= L-2` the `psi` terms cancel, and at
  `j = L-1` the increment is `z - M_{L-2}`.
- **Conditional variances (Lemma 2.1).** The displays are the conditional
  second moments given `F_{j-1}`; `V = sum v_j` and
  `E V = sum E d_j^2 = Var(z) = 2aL + c_0` (o7variance Lemma 2.2, imported
  audited) are correct. The exact pins are attained: `max |d_j| =
  181888/57 = 3191.017...` and `max v_j = 361776687104/731025 =
  494889.623...` over every configuration at `L = 4..12` (audit verifier
  `[A]`; the target verifier only checks `<=`).
- **Concentration of `V` (Lemma 3.1).** `W' = sum_{j=1}^{L-2}(v_j(Y_{j-1}) -
  E v_j)` has `L-2` independent centred summands (functions of the distinct
  letters `Y_0..Y_{L-3}`), each in an interval of length at most `v*`;
  Popoviciu gives `sigma'^2 <= (L-2)v*^2/4`, Bennett gives the mgf bound, and
  `Pr(W' + w_last >= r) <= Pr(W' >= r - v*)` handles the correlated last
  term. Correct. (For `c < 0` the mgf bound follows by applying the positive
  case to `-X_k`, which has the same variance and `-X_k <= v*`; only `c >= 0`
  is used later.)
- **Exponential supermartingale (Lemma 4.1).** Bernstein's lemma for the
  increments, `kappa_t = t^2/(2(1-|t|b/3))`, gives
  `E[e^{theta d_j}|F_{j-1}] <= exp(kappa_theta v_j)`, so
  `exp(theta S_j - kappa_theta V_j)` is a supermartingale. Correct.
- **Cauchy-Schwarz step (Lemma 4.2).** With `t = 2s`,
  `2 psi = kappa_{2s} = (2s)^2/(2(1-2bs/3))`, i.e.
  `psi = s^2/(1-2bs/3)`. Correct, and this is the `psi` of Theorem 4.1/4.2.
- **Laplace transform of `V` (Lemma 4.3).** The conclusion is correct, but
  the displayed line `E exp(cV) = exp(cEV) E exp(cW') E exp(c w_last)` is not
  an identity: `w_last = v_{L-1} - E v_{L-1}` is a function of
  `(Y_{L-2}, Y_0)`, and `W'` depends on `Y_0` as well. Repair (R-O7SN-2):
  `E[e^{cW'} e^{c w_last}] <= e^{c v*} E e^{cW'}` because
  `e^{c w_last} <= e^{c v*}` pointwise, then Bennett for `W'`; the display
  follows unchanged.
- **Theorems 4.1 and 4.2.** Correct with `psi = s^2/(1-2bs/3)`:
  `E_x` is the average of `E_i` and `log` of an average is at most the
  maximum of the logs; Donsker-Varadhan with `f = s(z+a)` gives
  `E_x f = 2as`, and the reflection `E_g e^f = E_x e^{-s(z-a)}` is Fact 1.2.
  The defect is only in the constant substituted afterwards (item 3).

## 2. Item 2: the all-`h` antipodal block-variance bound

**PASS.** I rebuilt the partition from the written specification and
recomputed `C_i = sum_k Var_i(B_k)` from the definitions `G_2` and `G_3`.

- **Local structure (Lemma 6.1).** The read cycle has length `L = h/2+1`
  on the `h`-cycle: `h/2` consecutive genome pairs plus the wrap pair. The
  only non-`A` letters are at `h-2` (`C`) and `h-1` (`G`), so the non-`AA`
  pairs are `AC, CG, GA` and the non-`AAA` triples are `AAC, ACG, CGA, GAA`.
  The offset of `i` from the boundary block determines the case, and since
  `h/2 >= 3` at most one of the two arc endpoints lies in `{h-2,h-1}`.
- **Mean (Lemma 6.2).** `E_i[z] = (14/15)^2 W_i` is the telescoping identity
  of o7klbound Lemma 2.1 applied to the read cycle (it does not need
  `h = L`). The five cases give `W_i = Sigma` for `r = h-2` and `u = h-1`,
  `0` for `r = h-1` and `u = h-2`, and `{0, Sigma}` in the neither case. In
  that case the arc cannot split the boundary block: its endpoints are not
  in `{h-2,h-1}` and the block has span `3 <= h/2`, so it is fully inside or
  fully outside; the complementary pair `{r, r+h/2}` contains it in exactly
  one arc. Hence exactly `h/2` rotations give `Sigma` and `h/2` give `0`.
  Re-derived and checked at `h = 6..120` (audit verifier `[E]`).
- **Periodicity (Lemma 6.3).** Inserting four consecutive `AA` read
  positions adds two blocks of size `2`, i.e.
  `2(G_2(AA) + 2G_3(AAA)) = 4(G_2 + G_3) = 4 kappa`, while `h` grows by `8`
  and `L` by `4`; the partition pattern is preserved because `L` grows by an
  even number. The existence of an insertion point for `L >= 8` (only `O(1)`
  positions are near the boundary, the wrap or the initial block) is argued
  informally, but the conclusion is checked computationally far beyond the
  base range: `max_i` and `min_i` of `C_i - kappa L` are 8-periodic at
  `h = 14..252` (the audit verifier; the target checks to `120`).
- **Theorem 6.4.** The base table at even `h = 14..20` covers all four
  residues mod `8`, and `h = 6..12` is direct, so no configuration is
  missed. The exact maxima are `lambda`, `lambda + G_3(AAA)`,
  `lambda + 2G_3(AAA)`, `lambda + 3G_3(AAA)` for `h = 6,0,2,4 mod 8`
  (verified independently for `h = 6..260`; `G_3(AAA) = -1568/15 < 0`), and
  `C_i <= kappa L + lambda` holds for every even `h = 6..260` and every
  rotation. The partition properties (covering, sizes `2..5`, even block
  count, same-class disjointness of the conservative `Y`-supports) are
  checked at `L = 8..40`. The total-variance range `min_i Var_i[z] = 2aL`,
  `max_i Var_i[z] = 2aL + c_0` is also correct at `h = 6..120`.
- **Corollary 6.5.** Correct now that (H-bvar) and (H-mean) of o7variance
  Proposition 5.2 are discharged: `c_anti -> a^2/(4 kappa) = 347.04...`.
- Recorded, not changed: "Direct exact computation at `h = 6..13`" and "the
  base table at `h = 14..21`" include odd `h`, which are outside the family
  (only even `h` give an integer `L = h/2+1`); harmless wording.

## 3. Item 3: the explicit constants

**FAIL as stated (R-O7SN-1).** The note's chain is correct up to Theorem
4.2, but the constant it finally claims does not follow.

- **The `psi` overload.** The header (§0) defines
  `psi(s) = s^2/(2(1-bs/3))`, which is `kappa_s`. Lemma 4.2's proof forces
  `2psi = kappa_{2s}`, i.e. `psi(s) = s^2/(1-2bs/3)`, and Theorem 4.1/4.2
  are displayed with that one. Corollary 5.1 then substitutes
  `psi = 1/(2L(L-b/3)) = kappa_{1/L}`, which is the header's, not the proved
  one.
- **The correct constant.** With `s = c/L` and the proved
  `psi(s) = s^2/(1-2bs/3)`, Theorem 4.2 gives
  `L KL >= 2ac - 2ac^2 + O(1/L)` uniformly for `c` in a compact set: the
  `c_0`, `sigma'^2` and `v*` terms are `O(1/L)`. Hence
  `liminf L KL >= sup_c (2ac - 2ac^2) = a/2 = 1413.828...`, at `c = 1/2`.
  The value `a` is not proved.
- **The finite pins.** The note's `F(10^4) = 2204.913...` and
  `F(10^5) = 2787.187...` are the values with `psi = kappa_s`. With the
  proved `psi`, exact evaluation at the grid maximiser (`c = k/200`) gives
  `L KL >= 1225.45` at `L = 10^4`, `>= 1394.52` at `10^5` and `>= 1411.90`
  at `10^6`; so `L KL >= 2200` at `10^4` and `>= 2780` at `10^5` are false
  lower bounds. The repaired limit `a/2` is still above the audited
  `a^2/kappa = 1388.170...` (because `kappa > 2a`), but at `L = 10^4` the
  proved value is below it.
- **ZC.** The pair `S_L = A^{L+5}C`, `g_L = A^{L+12}CA^{L-2}C` has
  `E_S[z] = E_g[z] = 0` at `L = 3,4`, recomputed with the scaled integer
  read law (audit verifier `[F]`); this is consistent with the audited ZC
  interior mean-blindness (o7interior Theorem 4). The note makes no ZC
  claim. Correct.
- **Definition P/V.** No certificate, verifier or selector is
  constructed, so no label changes; the note says so. Correct.
- **Benchmark budget.** `C_BL = 3 x 10^14` is the `B = L` constant of
  [shared-verify-composition-506.md](shared-verify-composition-506.md) §4.5,
  `N* >= 10^{-8} L(t+ln L)` is `(X5)(4)`, `e^9 < 19362` is certified, and at
  `L = 19362`, `t = 3`: `N* > 2.3 x 10^{-3}`, `C_BL N* > 6.9 x 10^{11}`,
  far above the pair-level `Theta(L)` read counts. Correct.
- **No O7 closure.** O7 stays OPEN and E27 keeps its label throughout.

## 4. Item 4: O7/E27, `epsilon`, axioms

**PASS.** O7 **OPEN** and "E27 keeps its label" appear in the status line,
Result items 7 and 8, §8 and the ledger; the gap map's ENTRY E27 still has
`LABEL: OPEN` and the O7 entry is present. Exactly `epsilon = 1/20` is used
(`K(a,a) = 19/20`, `K(a,b) = 1/60`, `57 = 1+56`), with no other rate. No
Lean file is touched, and the note contains no `axiom`, `sorry` or `admit`
(the words occur only in "no new axiom/sorry/admit").

## 5. Item 5: the verifiers

**PASS with repairs (R-O7SN-3).**

- **Target verifier.** It reruns as pinned (`9540`, `9548` with mutations;
  per block `48/8047/899/96/440/10`) in about 1.5 minutes at 16 MB, and is
  non-vacuous overall: `[B]` brute-forces the read law at `L = 4,5`,
  checks orthogonality, the martingale property, `E V = 2aL+c_0` and the
  ranges at `L = 4..24`; `[C]` checks the Bennett remainder, the
  `sigma'^2` bound and a certified mgf comparison; `[E]` the antipodal
  instances; `[F]` the labels.
- **R-O7SN-3.** `[D]` evaluated `F_limit` with `psi_fun = kappa_s`, so it
  certified the constant the note does not prove. `[A]` checks
  `v_j <= v*` and `|d_j| <= b` but never their equality (the pins are
  sharp only by the mutations `v*-1`, `b-1`, which check `> pin - 1`,
  not equality). "Mutation psi denominator" only compared two rational
  functions at one point, and "mutation `E V` without `c_0`" was the
  tautology `2a*10 != 2a*10 + c_0`. Repaired: `[D]` now checks
  `kappa_{2s} = 2 psi(s)` and `kappa_s != psi(s)`, the exact grid pins, the
  failure of the old `2200`/`2780` pins, the `a^2/kappa` comparison and
  `a/2 > a^2/kappa`; the mutations now reject the header `psi = kappa_s`
  and the mean without `c_0`. Count `[D] 96 -> 25`, total `9540 -> 9469`
  (`9548 -> 9477` with mutations).
- **Independent audit verifier.** [verify_506_x10_o7_selfnorm_audit.py](
  verify_506_x10_o7_selfnorm_audit.py) (standard library only, no shared
  code, exact `Fraction`s): the definitional Doob martingale, the exact
  pins, the `sigma'^2` bound, the `psi` identity and the corrected constant,
  the antipodal partition and all-`h` bound, ZC and the budget. `OK
  (x10-o7-selfnorm-506 audit, 4149 checks)` default and `4156` with
  `--mutate`, about 21 s at 16 MB.

## 6. Repairs (R-O7SN-1--R-O7SN-3)

- **R-O7SN-1 (note §0 items 5 and 7, §5, §8, ledger; target verifier
  `[D]`).** One `psi` is used throughout, `psi(s) = s^2/(1-2bs/3)` (half of
  `kappa_{2s}`, the one Lemma 4.2 proves). The claimed constant becomes
  `a/2`, the pins become the exact grid values at `L = 10^4, 10^5, 10^6`
  (`>= 1225, 1394, 1411`), and the comparisons are `kappa/(2a) = 1.018...`
  over o7variance and `5655.3...` over `1/4`. No proved conclusion of the
  antipodal part changes.
- **R-O7SN-2 (note §3, Lemma 4.3 proof).** The factorization line is
  replaced by the inequality `E[e^{cW'}e^{cw_last}] <= e^{cv*} E e^{cW'}`;
  the display is unchanged.
- **R-O7SN-3 (target verifier `[D]`, `[A]`-adjacent mutations).** The `[D]`
  block now tests the proved `psi` and the corrected constants; the two
  weak mutations are replaced by semantic ones; the exact pins `b`, `v*`
  are pinned by equality in the independent audit verifier.

All are applied on this audit branch; R-O7SN-1 changes the note's headline
constant, R-O7SN-2 and R-O7SN-3 change no conclusion.

## 7. Gap-map / docs checks

After the AUDIT-STATUS paragraph was added to the O7/E27 entry:

- `python3 docs/research/verify_506_m2_gap_map.py` ->
  `OK: 1761 gap-map checks passed`;
- `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed`.

The O7/E27 entry keeps its OPEN label; only an AUDIT-STATUS paragraph is
added after the `o7selfnorm` NOTE paragraph.

## 8. Scope / epistemic boundary

The audited results are: the cyclic Doob martingale and its exact
conditional variances for the `B = L` reversal pair, the concentration of
the predictable variation, the self-normalized mgf bound and the KL bound
`liminf L KL >= a/2 = 1413.828...` (repaired from the claimed `a`), and the
all-`h` antipodal block-variance bound `sum_k Var_i(B_k) <= kappa L +
lambda`, which discharges (H-bvar) and (H-mean) of o7variance Proposition
5.2 and gives `c_anti -> a^2/(4kappa) = 347.04...`. They are not a shared
`(P-sound)` certificate, not a `B`-scaled separation lemma uniform over
truths and candidates, not a general lower bound on `N*`, and not a
milestone completion. `(O3)`, Lemma W in general, `(H-cov)`, `(6.1)`, the
pair form and O7/E27 remain **OPEN**. No statement is made for another
noise rate, and no Readme/manuscript/Lean change is involved.

Overall for merge into `optimal-noisy`: **PASS with repairs for the antipodal theorem and the martingale framework; FAIL as stated for the `B = L` constant (R-O7SN-1: the argument proves `liminf L KL >= a/2 = 1413.83...`, not `a = 2827.66...`; the pins `2200`/`2780` are invalid; R-O7SN-2/R-O7SN-3 are minor. The cyclic martingale, the predictable-variation concentration, the exact pins `b`, `v*`, the antipodal all-`h` bound and the ZC/Definition P/V/benchmark checks are correct. O7/E27 remain OPEN.)**

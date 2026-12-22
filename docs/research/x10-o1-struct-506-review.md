# Independent audit of `x10-o1-struct-506.md`: the joint-weight structure theorem, the exact families and the rank-one obstruction (#506, milestone 2, leaf O1, gap-map entry E10)

Status: **independent audit; PASS with repairs R-O1ST-1-R-O1ST-8, applied on
this audit branch to the note and to one cross-normalized check of its packet
verifier; no Lean; no manuscript change.** Session 50, 2026-12-22, audit branch
`research/506-s50-o1structaudit-20261222`, based on the packet branch
`origin/research/506-s50-o1struct-20261222` at `dafa4575` (packet commit
`ead5b6c5`), with `origin/optimal-noisy` at `f280baf1` merged first (it was
already an ancestor of `dafa4575`). Exactly `epsilon = 1/20` symmetric
substitution; no other noise rate. Milestone 2 is **not** claimed, no general
lower bound is proved, and leaf `O1` stays **OPEN** on `Res400`.

Audited object: [x10-o1-struct-506.md](x10-o1-struct-506.md) with its verifier
[verify_506_x10_o1_struct.py](verify_506_x10_o1_struct.py), and the `O1`
paragraph it added to [m2-gap-map-506.md](m2-gap-map-506.md).

Independent verifier written for this audit:
[verify_506_x10_o1_struct_audit.py](verify_506_x10_o1_struct_audit.py)
(standard library only, exact integers and `Fraction`s, no floating point in
any decision; `769` checks with a pinned total, every block failure fatal,
about `1` min `40` s and `17` MB peak RSS on this machine; it shares no code
with the packet verifier and runs `15` mutations of the packet verifier in its
block `[M]`).

Inputs read on `origin/optimal-noisy` (tip `f280baf1`) and checked against
their sources in repaired form: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the `O1`
and `E10` entries of [m2-gap-map-506.md](m2-gap-map-506.md) with every
`AUDIT-STATUS`; [x10-o1-jointw-506.md](x10-o1-jointw-506.md) with
[x10-o1-jointw-506-review.md](x10-o1-jointw-506-review.md) (R-O1JW-1..7);
[x10-o1-span3-506.md](x10-o1-span3-506.md) with
[x10-o1-span3-506-review.md](x10-o1-span3-506-review.md) (R-O1SP-1..3);
[x10-o1-band-506.md](x10-o1-band-506.md) with
[x10-o1-band-506-review.md](x10-o1-band-506-review.md) (R-O1B-1..7);
[x10-o1-tb2-506.md](x10-o1-tb2-506.md) with
[x10-o1-tb2-506-review.md](x10-o1-tb2-506-review.md) (R-O1TB2-1..5);
[x10-o1-pair-506.md](x10-o1-pair-506.md) with
[x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) (R-O1P-1..3);
[x10-o1-rig2-506.md](x10-o1-rig2-506.md) with
[x10-o1-rig2-506-review.md](x10-o1-rig2-506-review.md) (R-O1R2-1..3);
[x10-o1-r04-506.md](x10-o1-r04-506.md) with its review (R-O1R4-1..4);
[x10-o1-jp-506.md](x10-o1-jp-506.md) with its review (R-O1JP-1..7); and the
earlier `O1` notes recorded there with their reviews. Only repaired forms are
used; every earlier repair stays in force.

## 0. Verdicts

| # | Packet item | Audit verdict |
|---|---|---|
| 1 | The structure theorem for `(4.1)` if proved: exact statement, proof line by line, the classification of optimizers on small instances | **PASS with repairs** R-O1ST-1, R-O1ST-6, R-O1ST-7. Theorems 2.2-2.5, Corollaries 2.4 and 2.6 are correct; Theorem 3.1's inequality is only true in the ambient normalization; the `f = 0` and zero-vector cases are narrowed. At `P` and `B` the optimizer is exact (`z* = u tensor u`, `u = (28/29)(1,-1,0,0)`), elsewhere none is claimed |
| 2 | The claim that a centered product weight reaches the `J*` threshold: exact statement, constants, proved or open | **PASS with repairs** R-O1ST-4, R-O1ST-5. The note proves no such claim; it records the imported status of [x10-o1-tb2-506.md](x10-o1-tb2-506.md) Theorem 3.1 (`560 L mu^{r0} <= C_eff`, `mu = 1935/3136`) and of [x10-o1-band-506.md](x10-o1-band-506.md) Theorem 2.3. After the repairs the recorded status is exact: closed at `r0 = L`, `r0 = L-1`, `r0 <= 16`, band up to the pinned crossovers, **OPEN** beyond |
| 3 | Every exact computation: rerun the verifier, recompute a meaningful part with own code | **PASS with repair** R-O1ST-2. Packet verifier reruns `OK: 473 checks passed`; my verifier reproduces Table 3.1, every witness pin, the recursion weights, the weighted slice bound, the box counts and the pair numbers. The pair value `0.50748...` is the marginal `kappa`, not `kappa_best` |
| 4 | Imports at their audited scope in repaired form; no claim removed by an earlier audit reintroduced | **PASS with repairs** R-O1ST-4, R-O1ST-6, R-O1ST-3. `r0 <= L-1` appears only as **OPEN** (R-O1P-1) and no nonnegativity argument is retried; `r0 in [4,L]` keeps the triple-balanced qualifier (R-TB1); the `every L` `r0 <= 16` sentence had lost R-O1TB2-3's qualifier; the `Var`/`E[Z^2]` direction of R-O1JW-3 reappeared in Sec. 4.3 |
| 5 | The failed approaches recorded, not used | **PASS**. (i)-(iii) are accurate and unused; my exact ascent confirms the denominator explosion (though not the exact displayed sequence) and the nonzero residual of the rounded terminal on `A`, `G`, `C` |
| 6 | Scope: `O1` OPEN on `Res400`, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`, no new axiom/sorry/admit | **PASS**. `E10` stays `LABEL: OPEN`; no other noise rate; no `axiom`, `sorry` or `admit` in the note or the verifiers |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing (not substring), non-vacuous; at least 10 further mutations including statement-level ones | **PASS with repair** R-O1ST-2. `CHECKS_PINNED = 473` asserted at the end; `check` raises; all decisions are exact `==` on integers/`Fraction`s/tuples (the only strings are canonical `str(Fraction)` compared for exact equality, never substrings). `15` mutations of the packet verifier, statement-level included, are all caught (my block `[M]`); the one cross-normalized check is repaired |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repairs** R-O1ST-2, R-O1ST-5. The paragraph is labelled "not independently audited" and upgrades nothing, but it repeats the pair normalization slip and the unqualified band sentence; the `AUDIT-STATUS` appended below records both |

The honest summary: the mathematical core of the note is correct. The cosine
form, the exact slice update and its equality criterion, the fixed-point
characterization, the exact recursion with its equality criterion, the `L = 2`
reduction and its quadratic critical system all re-derive exactly, and the
finite verifier is honest and non-vacuous. The defects are of normalization
and attribution, not of the main identities: the coordinate-subset inequality
compares `kappa_best(L)` with a marginal-normalized `kappa_B` (false at
`|B| = 1`), the `(0,2)` marginal of `E` is read as a `kappa_best` witness
(it is not; its ambient value is `0.34498...`, below the full-space witness
`0.49834...`), the `J*`-ratio direction repeats R-O1JW-3, and the every-`L`
`r0 <= 16` sentence lost the qualifier of R-O1TB2-3. No leaf is upgraded:
`O1` stays **OPEN** on `Res400`.

## 1. The structure theorem (item 1) -- PASS with repairs R-O1ST-1/6/7

**Theorem 2.2 (cosine form).** Re-derived: with `D = diag(mu)` symmetric,
`<z,z*>_D = z^T D D^{-1} f = <f,z>` and `||z*||_D^2 = f^T D^{-1} f = Varf`, so
`kappa = <f,z>^2/((z^T D z) Varf) = cos_D(z,z*)^2`. The equality case is the
Cauchy-Schwarz proportionality. The statement needs `f != 0` (`z* = 0` makes
`cos_D` undefined); R-O1ST-6 adds it, together with the note that `f = 0`
gives `kappa = 0`.

**Theorem 2.3 (exact slice update).** Re-derived: with `z = z_t tensor z'`,
`R = (sum_a z_t(a) b_a)^2/(sum_a z_t(a)^2 g_a)`, and Cauchy-Schwarz with
weights `g_a > 0` gives `R <= sum_a b_a^2/g_a`, with equality iff
`z_t(a) sqrt(g_a)` is proportional to `b_a/sqrt(g_a)`, i.e.
`z_t ~ U_t(z') = (b_a/g_a)`. The "iff" is with the zero-vector convention when
`b = 0` (then both sides vanish for every `z_t`); R-O1ST-7 records the
convention. The update is idempotent and depends on `z'` only (checked
exactly).

**Corollary 2.4.** A maximizer with `g_a > 0` must satisfy `z_t ~ U_t(z')` for
every `t`, since otherwise the strict slice improvement would raise `R`. The
converse inequality is Theorem 2.3. Correct.

**Theorem 2.5 (exact recursion).** Re-derived: `cos_a^2` with `mu_a`
normalized is exactly `kappa_a(z') = <f_a,z'>_{mu_a}^2/((z'^T diag(mu_a) z')
Varf_a)`, `F_a = sum_{y'} f(a,y')^2/mu(a,y')`, `w_a = F_a/Varf`, and
`sum_a w_a = 1`. Hence `kappa(z) <= sum_a w_a kappa_a(z') <=
sum_a w_a kappa_best(a)`. For the equality case: equality forces
`z_t ~ U_t(z')` and `cos_a^2 = kappa_best(a)` for every `w_a > 0`; conversely a
simultaneously optimal `z'` gives `z = U_t(z') tensor z'` with `kappa(z) =
sum_a w_a kappa_best(a)`, so `kappa_best(L)` equals it. The `g_a > 0`
condition of the construction holds because `z'` is optimal for a positive
weight, hence nonzero, and `mu > 0` everywhere. Correct.

**Corollary 2.6.** At `L = 2` every slice is one coordinate, `kappa_best(a) =
1` in the marginal normalization, so the recursion is `kappa_best <= 1`.
Correct.

**Theorem 3.1 (coordinate-subset families) -- repaired by R-O1ST-1.** The
identity `R(z) = R_B(z_B)` for `z` supported on `B` is correct: `f_B` and
`mu_B` are the marginals and the products factor. What follows is
`kappa_best(L) = max R/Varf >= max R_B/Varf = kappa_B^amb`, not
`kappa_best(L) >= kappa_B^marg = max R_B/Varf_B`. The two differ by
`Varf_B/Varf <= 1` (chi-square data processing), and the literal marginal
form is false: `|B| = 1` gives `kappa_B^marg = 1` for every instance, while on
`A` the exact branch and bound certifies `kappa_best(A) <= 99/100`. Table 3.1
lists the ambient values, and the packet verifier's `[D]` computes exactly
those; the note was internally inconsistent. The repair separates the two
notations in Sec. 1.2, restates the theorem, relabels the table and corrects
verdict row 5. Item 1's attainment sentence is narrowed for `f_t = 0`
(R-O1ST-7).

**Theorem 3.2 (`L = 2` reduction).** Re-derived: `(3.1)` is Theorem 2.3 with
`z' = v`, `t = 0` (`g_i = MU_i.v^2`, `b_i = F_i.v`), and `u_i = b_i/g_i`.
For `(3.2)`, `d/dv_k sum_i r_i^2/g_i = 2 sum_i [u_i F_ik - u_i^2 MU_ik v_k]`
with `r_i = F_i.v`, `g_i = MU_i.v^2`, `u_i = r_i/g_i`, which vanishes exactly
at `(F^T u)_k = v_k h_k`, `h_k = sum_i MU_ik u_i^2`; on `P^3` the constraint is
irrelevant because the objective is homogeneous of degree `0` (Euler). The last
identity `sum_i u_i^2 g_i = <f,u tensor v> = sum_j v_j^2 h_j` contracts both
equations. Correct. The exact fixed point at `P` and `B` is
`u = v = (28/29)(1,-1,0,0)` and gives `z* = u tensor u`, `kappa = 1`
(re-verified independently).

**Theorem 2.4/4.1 (the obstruction).** Correctly labelled **OPEN**: the
identifications are Theorems 2.2, 3.2, Corollary 2.4; no closed form is
claimed. The `[]` after an open proposition is cosmetic.

**Classification of optimizers on small instances.** At `P` and `B` the
optimizer is exact and unique up to scale (`z* = u tensor u`); the verifier
checks the two critical equations, the cross identity and all `36` minors.
At `A`, `G`, `C`, `E` only rounded witnesses are claimed, and the note says so;
the rounded terminal is not asserted to be a fixed point. My check confirms a
nonzero residual on `A`, `G`, `C`. No false classification is claimed.

## 2. The centered product weight and `J*` (item 2) -- PASS with repairs R-O1ST-4/5

The note proves no new `J*` statement. Its Sec. 4.3 records the imported
status; the exact statements and constants are those of the repaired sources:
`J* = {some (v,c_v) : G_v^2 >= (560 L/C_eff) V_v}` (jp Definition 5.2),
`mu = 1935/3136` for the centered weight, `N_v = N_phi >= 1`, `V_v <= mu^{r0}`
(tb2 Lemmas 2.1-2.3), so `S in J*` whenever `560 L mu^{r0} <= C_eff`
(tb2 Theorem 3.1). Closed: `r0 = L`, `r0 = L-1`, `r0 <= 16`, and the band
`17 <= r0 <= L-2` by padding up to `L = 8208484465` at `C'` (or
`147753722246` at `C_Q(3)`). Open: the band beyond those crossovers, where the
`mu^{r0}` bound still meets the threshold only up to `L = 8212494130` at `C'`
and no `O(nL)` read budget is certified for every separating `A`.

Two repairs. R-O1ST-4: the note said the every-`L` `r0 <= 16` coverage is
tb2 Corollaries 3.2-3.4; it is the fixed-degree arm of pair Proposition 5.7,
and tb2 Corollary 3.4 only reaches `L = 5067339331` at `C'` (R-O1TB2-3). R-O1ST-5:
the band is not "unchanged and still lacking an `O(nL)` read budget" without
qualification; the padded arm closes it up to the pinned crossovers, and only
beyond them does the budget obstruction stand. The `mu^{r0}` threshold
statement is used exactly as repaired by R-O1TB2-4.

## 3. Every exact computation (item 3) -- PASS with repair R-O1ST-2

**Packet verifier.** `python3 docs/research/verify_506_x10_o1_struct.py`
prints `OK: 473 checks passed` (about `3` s here); the total is pinned and
asserted at the end, every `check` raises, and all decisions are exact.

**Independent recomputation.** My verifier (`769` checks) recomputes with its
own code: the whole `G_2` table and both support sums; `mu` a positive law,
`sum f = 0`, `z* mu = f`, `Varf > 0`, `z*` attaining `chi^2`, `sum_a F_a =
Varf`, for all six instances; the cosine form, the slice inequality, the exact
slice maximum, the equality criterion and the idempotence of the update; the
whole of Table 3.1 (one-factor and single-pattern values, attainment and
argmax); the `L = 2` reduction on five instances with two `v` each, `Phi(-v) =
Phi(v)`, the exact fixed point and the exact decision at `P`, `B`; all six
rounded ascents (six starts, strict monotonicity, `25`-digit pins, improvement
over the jointw pins); the recursion weights, the recursion inequality with
independent `cos_a`, and a weighted slice lower bound `>= 993/1000` from my
own slice witnesses; the branch and bound at `A` (`99/100`, `16407` boxes),
`G` (`3/5`, `10743` boxes), the `E` slice (`999/1000` not certified at cap
`2000`, certified at `154617` boxes with cap `200000`) and the pair
(`19/20`, `1535` boxes). Every pinned value reproduces exactly.

**The pair normalization (R-O1ST-2).** The verifier's `[H]` computes
`kappa_{(0,2)}^marg = val/S2` (`S2 = Varf_{(0,2)}`), pinned at
`0.5074818563273244962096736...`. The ambient value of the same witness is
`val/Varf = (Varf_{(0,2)}/Varf) kappa^marg` with
`Varf_{(0,2)}/Varf = 484015732803649553222799442105354357907770/
712002855172722249057922542543481965697967 = 0.67979...`, i.e.
`0.3449834516678167632919915...`, which is **below** the full-space witness
`0.4983434193330018614027864...`. The certified pair upper end `19/20` is
likewise marginal (ambient `0.64581...`); it bounds the subfamily only, never
`kappa_best(E)`. The note's `E` pair row, verdict row 7, Theorem 4.2 item 2
("far above the witness `0.50748...`") and the gap-map sentence were corrected
accordingly, and the packet verifier's comparison `pair witness beats full
ascent witness` (marginal against ambient) is replaced by the ambient check
(same check count `473`).

## 4. Imports (item 4) -- PASS with repairs R-O1ST-3/4/6

Each import is used at its audited scope in repaired form:

* jointw Theorems 3.4-3.5 (R-O1JW-5): attainment/purity; the `f != 0`
  hypothesis is restored by R-O1ST-6.
* jointw Lemma 3.1 and Theorem 3.2 (R-O1JW-2): product weights are pure
  tensors; the slice decomposition. The note's `F_a` is the repaired form
  `sum_{y'} f(a,y')^2/mu(a,y')` and its `(2.2)` is an inequality with equality
  at the optimal slice, exactly as repaired.
* jp Lemma 2.1, Theorems 2.2, 3.2, 4.1-4.2, Definition 5.2, Theorems 5.3, 6.1
  (R-O1JP-1..7): kernels, moments, chain form, `J*`, completeness, cost.
* tb Corollary 4.3 (R-TB1) and pair Corollary 4.2 (R-O1P-1): `r0 <= L`, and
  `r0 in [4,L]` only for triple-balanced truths.
* tb2 Theorem 3.1, Corollaries 3.2-3.4, Sec. 4.2 (R-O1TB2-1..5): after
  R-O1ST-4 the every-`L` `r0 <= 16` attribution is correct.
* band Theorem 2.3 (R-O1B-1..7): the padded arm; the `span A = L-1` case is
  covered by the centered weight at the larger crossover (R-O1B-1), so the
  recorded band range is valid in both cases.

No claim removed by an earlier audit is reintroduced **as proved**:
`r0 <= L-1` is mentioned only as **OPEN** (R-O1P-1) and the circulation
nonnegativity argument is not retried; `r0 in [4,L]` carries the
triple-balanced qualifier; the `r0 = 3` full-span refutation is not reused;
`Var_P` does not appear. Two repaired claims were weakened again in prose and
are re-repaired: R-O1ST-4 (R-O1TB2-3) and R-O1ST-3 (R-O1JW-3). R-O1ST-3: the
note said "`(4.1)` maximizes an upper bound for the `J*` ratio"; since
`Var <= E[Z^2]`, the second-moment ratio `N_v^2/E[Z_v^2] = p^2 h^2 kappa` is a
**lower** bound for `N_v^2/Var_S`, and the upper-bound chain is
`G_v^2/V_v <= N_v^2/Var_S <= chi^2`.

## 5. Failed approaches (item 5) -- PASS

* (i) Certifying the recursion value by branch and bound on the slices: the
  `2000`-box cap is hit at target `999/1000` (reproduced; `2001` boxes). I also
  record that the same slice target *is* certifiable with a larger cap
  (`154617` boxes), so the obstruction is the chosen cap and the weak
  recursion bound, not an impossibility. Not used.
* (ii) Exact unrounded ascent: the denominators explode. My exact ascent on
  `A` gives maximum-entry denominator bit lengths `17, 77, 420, 2111, 10634`
  (the note displays `16, 70, 387, 1939, 9736`); the displayed sequence is
  procedure-dependent and I do not reproduce it exactly, but the qualitative
  claim (about five bits per bit, limited to a handful of steps) is confirmed.
  Not used.
* (iii) Fixed-point identity for the rounded terminal: I confirm a nonzero
  residual on `A`, `G` and `C`; only `P` and `B` carry an exact identity. Not
  used.

## 6. Scope (item 6) -- PASS

Exactly `epsilon = 1/20` (no other rate appears); `O1` stays **OPEN** on
`Res400`; ENTRY `E10` stays `LABEL: OPEN`; no leaf is upgraded; milestone 2 is
not claimed; no general lower bound is claimed. The note and both verifiers
contain no `axiom`, `sorry` or `admit` (exact word scan); nothing touches Lean
or the manuscript.

## 7. The packet verifier (item 7) -- PASS with repair R-O1ST-2

The check total `473` is pinned and asserted at the end; `check` raises, so
every block failure is fatal (the only `try` is the deliberate cap test, whose
raise is itself asserted); every decision is an exact `==` on integers,
`Fraction`s, tuples or dictionaries, the only string comparisons being exact
equality of canonical `str(Fraction)` renderings - there is no substring test
and no floating point. The checks are non-vacuous: my independent verifier
reproduces every value they assert (the trivial `S2 * 19/20 < S2` is a
sanity check, not a certificate). Two `[B]` checks are definitional
(`z* mu = f` and `chi2 = p^2 h^2 Varf` restate the construction of `setup`);
my verifier replaces them by independent statements (`<z,z*>_D = <f,z>` on
explicit tensors and `N(z*)^2/Var(z*) = chi^2`).

**Further mutations.** My block `[M]` mutates copies of the packet verifier in
`15` ways and requires each to be caught; all `15` are, each by the intended
assertion: the pinned total `473 -> 474`; the `A` witness pin; the pair box
count `1535 -> 1536`; the pair target `19/20 -> 1/2` (box cap); the weighted
slice bound `993/1000 -> 994/1000`; the `G_2` value `3307 -> 3308`; the `chi^2`
constant `p^2 h^2 -> p h^2`; the slice equality replaced by `True`; a
one-factor pin; the purity count `0 -> 1`; the jointw-pin comparison
`> -> >= 1`; the `E` weight `w_0` pin; the pair ambient comparison; a mutation
of the kernel-mutation assertion; and the removal of `block_A()`. As in every
verifier of this chain, same-count weakenings can survive; the semantic
mutations do not.

## 8. The gap-map update (item 8) -- PASS with repairs R-O1ST-2/5

The packet added a "Progress, not a closure (2026-12-22, O1 joint-weight
structure packet)" paragraph to the `O1` entry. It is accurate in the note and
verifier counts, the block properties, the theorems, the witness values, the
recursion weights and lower bound, the obstruction, and it keeps every open
label and `O1` **OPEN** on `Res400`; it is explicitly labelled "not
independently audited" and upgrades no label (`E10` is untouched). Two clauses
were inaccurate: "the `(0,2)`-marginal of `E` gives `0.50748...` with a
certified pair upper end `19/20`" (marginal, not `kappa_best`) and the band
status. The `AUDIT-STATUS` appended below records both; `E10` keeps
`LABEL: OPEN`.

## The note's ledger, row by row

* **Question.** Matches the packet (O1/E10, structure theorem or exact
  obstruction); no change.
* **Result.** Every clause now holds after R-O1ST-1..5: the cosine form, the
  fixed points, the recursion, the families (ambient form), the `L = 2`
  reduction, the witness pins and the exact decisions at `P`, `B`, the
  rank-one obstruction, the recursion value `U >= 0.993`, the `2000`-box cap,
  and the band status with the crossover qualifier.
* **Epistemic class.** Accurate: new proofs modulo audited imports, exact
  finite computations, certified rational enclosures, open remainders. The
  pair "bracket" is marginal (R-O1ST-2).
* **Assumptions.** The #506 benchmark, exactly `epsilon = 1/20`, oriented
  uniform-start reads, `N*` knows `B` but not `h`, the audited imports,
  `Q <= 1021`, `C = 2^4149`: all as in the scope lock.
* **Evidence.** Correct after R-O1ST-2: the pair upper end is marginal.
* **Failed approaches.** Accurate and unused (Sec. 5 above).
* **Recommended next packet.** (a) the centered-weight / certified-upper-end
  directions remain **OPEN** (the band beyond the crossovers); (b) `TB cap
  C_506` and the two-petal fronts; (c) the audit is this review.
* **Branch and commit.** The note says it is based on `origin/optimal-noisy`
  at `62e0d12a`; that is a historical statement of the packet branch, whose
  audited tip `dafa4575` merges `origin/optimal-noisy` at `f280baf1`. Not a
  defect.

## Repairs applied on this branch

* **R-O1ST-1 (Sec. 1.2, Theorem 3.1, Table 3.1, verdict row 5).** Separate
  `kappa_B^marg = max R_B/Varf_B` from
  `kappa_B^amb = max R_B/Varf = (Varf_B/Varf) kappa_B^marg`; only
  `kappa_best(L) >= kappa_B^amb` is proved. The literal marginal inequality is
  false (`|B| = 1`: `kappa_B^marg = 1`, `kappa_best(A) <= 99/100`).
* **R-O1ST-2 (Sec. 3.3, Theorem 3.3 table, verdict row 7, Theorem 4.2 item 2,
  Ledger Evidence, Sec. 5, gap-map paragraph, packet verifier `[H]`).**
  `0.50748...` is `kappa_{(0,2)}^marg`; the ambient value is `0.34498...`,
  below the full witness `0.49834...`. The pair upper end `19/20` is marginal
  (ambient `0.64581...`). The packet verifier's cross-normalized comparison is
  replaced by the ambient one, same check count.
* **R-O1ST-3 (Sec. 4.3 first paragraph).** The second-moment ratio is a lower
  bound for `N^2/Var_S`, not an upper bound for the `J*` ratio; the
  upper-bound chain is `G_v^2/V_v <= N_v^2/Var_S <= chi^2`.
* **R-O1ST-4 (Sec. 4.3 second paragraph).** The every-`L` `r0 <= 16` coverage
  is pair Proposition 5.7; tb2 Corollary 3.4 only reproduces it to
  `L = 5067339331` at `C'` (R-O1TB2-3).
* **R-O1ST-5 (Sec. 4.3 second paragraph, Ledger Result).** Qualify the band
  statement by the pinned padded-arm crossovers (`8208484465` at `C'`,
  `147753722246` at `C_Q(3)`); beyond them (and beyond `8212494130` at `C'`
  for the threshold itself) the `O(nL)` budget is uncertified.
* **R-O1ST-6 (Theorem 2.2, Sec. 1.2).** Add `f != 0` to the cosine form and to
  the attainment criterion; `f = 0` gives `kappa = 0` and breaks
  "`kappa_best = 1` iff `z*` pure".
* **R-O1ST-7 (Theorem 2.3, Corollary 2.4, Theorem 3.1 item 1).** The
  equality/proportionality statements use the convention that every vector is
  proportional to the zero vector; the one-factor maximum is attained at
  `z_t = f_t/mu_t` only when `f_t != 0`.
* **R-O1ST-8 (Theorem 4.2 item 1, verdict row 9).** The `L = 2` caps are the
  audited jointw verifier computation, not this note's `[G]`; and `L = 2` is
  not "only brackets" (`P`, `B` exact, `C` witness only).

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1ST-1-R-O1ST-8 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**.

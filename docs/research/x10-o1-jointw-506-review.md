# Independent audit of `x10-o1-jointw-506.md`: the exact full-window joint weight, the product-weight arm and the certified enclosures (#506, milestone 2, leaf O1, gap-map entry E10)

Status: **independent audit; PASS with repairs R-O1JW-1-R-O1JW-7, applied on
this audit branch to the note, the packet verifier and the O1 entry of
[m2-gap-map-506.md](m2-gap-map-506.md); no Lean; no manuscript change.**
Session 50, 2026-12-21, audit branch
`research/506-s50-o1jointwaudit-20261221`, based on the target branch
`origin/research/506-s50-o1jointw-20261221` at `b6182fe7`, with
`origin/optimal-noisy` at `0db5c984` merged first. Exactly `epsilon = 1/20`
symmetric substitution; no other noise rate. Milestone 2 is **not** claimed,
no general lower bound is proved, and leaf `O1` stays **OPEN** on `Res400`.

Audited object:
[x10-o1-jointw-506.md](x10-o1-jointw-506.md) (the note) and its verifier
[verify_506_x10_o1_jointw.py](verify_506_x10_o1_jointw.py). Independent
verifier written for this audit:
[verify_506_x10_o1_jointw_audit.py](verify_506_x10_o1_jointw_audit.py)
(standard library only, exact integers and `Fraction`s, `1856` checks with a
pinned total, every block failure fatal, about `17` s and `17` MB peak RSS;
it shares no code with the packet verifier).

Inputs read on `origin/optimal-noisy` (tip `0db5c984`): the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the `O1`
and `E10` entries of [m2-gap-map-506.md](m2-gap-map-506.md) with every
`AUDIT-STATUS` paragraph; [x10-o1-r04-506.md](x10-o1-r04-506.md) with
[x10-o1-r04-506-review.md](x10-o1-r04-506-review.md) (R-O1R4-1..4);
[x10-o1-span3-506.md](x10-o1-span3-506.md) with
[x10-o1-span3-506-review.md](x10-o1-span3-506-review.md) (R-O1SP-1..3);
[x10-o1-band-506.md](x10-o1-band-506.md) with
[x10-o1-band-506-review.md](x10-o1-band-506-review.md) (R-O1B-1..7);
[x10-o1-tb2-506.md](x10-o1-tb2-506.md) with
[x10-o1-tb2-506-review.md](x10-o1-tb2-506-review.md) (R-O1TB2-1..5);
[x10-o1-pair-506.md](x10-o1-pair-506.md) with
[x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) (R-O1P-1..3);
[x10-o1-rig2-506.md](x10-o1-rig2-506.md) with
[x10-o1-rig2-506-review.md](x10-o1-rig2-506-review.md) (R-O1R2-1..3); and
the earlier `O1` notes [x10-o1-d0-506.md](x10-o1-d0-506.md),
[x10-o1-jp-506.md](x10-o1-jp-506.md), [x10-o1-rig-506.md](x10-o1-rig-506.md),
[x10-o1-lens-506.md](x10-o1-lens-506.md),
[x10-o1-share-506.md](x10-o1-share-506.md),
[x10-o1-l5-506.md](x10-o1-l5-506.md) and
[x10-o1-tbdec-506.md](x10-o1-tbdec-506.md) with their reviews. Only repaired
forms are used, and every earlier repair stays in force.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `w* = K^{tensor L} z*` with `z* = (mu_S - mu_C)/mu_S`, and `z*` is the optimizer | **PASS**: re-derived exactly; `z*` attains `chi^2` and no `z` beats it; the upper-bound step was written backwards and is repaired (R-O1JW-1) |
| 2 | `chi^2 = p^2 h^2 sum_y (mu_S-mu_C)^2/mu_S`: the constant and the sum | **PASS**: the constant is `(p h)^2` (not `p h^2`), the sum is `f^T diag(mu)^{-1} f`; all five pinned values of the note reproduce exactly |
| 3 | The second-moment matrix, its inverse `K^{tensor L} diag(mu_H)^{-1} K^{tensor L}`, and the covariance | **PASS with repair** R-O1JW-4 (the covariance formula mixed the `w` matrix with the `z` vector; it is `diag(mu_H) - mu_H mu_H^T` in `z` and the matrix minus `P_H P_H^T` in `w`) |
| 4 | The claim that r04 Theorems 4.1-4.2 already audit the same statement | **PASS**: the r04 audit re-derived and checked exactly the full-family statement (Theorems 4.1-4.2 and Remark 4.3 as repaired by R-O1R4-3); the overlap is exact and the new content is the product arm |
| 5 | Every exact computation: rerun the verifier, recompute a meaningful part | **PASS with repair** R-O1JW-7 (the enclosures are second-moment ratios `N_v^2/E[Z_v^2]`, not `N_v^2/Var_S`); packet verifier `1005`, audit verifier `1856` exact checks |
| 6 | Imports at their audited scope, in repaired form; no removed claim reintroduced | **PASS with repairs** R-O1JW-1/R-O1JW-3: `r0 <= L-1` is not used, but the pre-repair variance reasoning of R-O1R4-3 reappeared in Theorem 2.2 and Theorem 3.6 |
| 7 | The failed approaches recorded, not used | **PASS**: (i)-(iv) are accurate and none is used |
| 8 | Scope: `O1` OPEN, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`, no new axiom/sorry/admit | **PASS** |
| 9 | The verifier: counts pinned, failures fatal, exact parsing, non-vacuous; further mutations | **PASS with repair** R-O1JW-6 (the `[F]` "one-quarter bound" check was `1/4 <= 1`, vacuous); `16` further mutations, including statement-level ones, pass in the audit verifier |
| 10 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS**: the target-branch paragraph is accurate and says "not independently audited"; `E10` stays `OPEN`; this `AUDIT-STATUS` is appended |

**AUDIT-STATUS (2026-12-21, O1 full-window product-weight audit).**
Independent audit [x10-o1-jointw-506-review.md](x10-o1-jointw-506-review.md)
§0. Verdicts of [x10-o1-jointw-506.md](x10-o1-jointw-506.md) (verifier
written for the audit,
[verify_506_x10_o1_jointw_audit.py](verify_506_x10_o1_jointw_audit.py),
`1856` exact checks with a pinned total, about `17` s and `17` MB peak RSS;
the packet verifier reruns green at `1005` checks, about `16` s and `12` MB
peak RSS): Overall for merge into `optimal-noisy`: **PASS with repairs**
R-O1JW-1-R-O1JW-7 (applied on this audit branch); every packet item passes
after the repairs and O1 stays **OPEN**. The exact full-window weight
`w* = K^{tensor L} z*`, `z* = (mu_S - mu_C)/mu_S`, and the exact value
`chi^2 = p^2 h^2 sum_y (mu_S-mu_C)^2/mu_S` are re-derived and checked exactly,
the second-moment matrix `M^{tensor L} diag(mu_H) (M^{tensor L})^T` and its
inverse `K^{tensor L} diag(mu_H)^{-1} K^{tensor L}` are checked entrywise at
`L = 2` against a direct read-law enumeration, every pinned value of the note
is reproduced, and the product-arm claims are checked: product weights are
exactly the pure tensors, the slice decomposition is an inequality with
equality at the optimal slice, `kappa <= 1`, and `G_v^2/V_v <= chi^2` on the
product arm. The repairs are: R-O1JW-1 the upper-bound proof of Theorem 2.2
used `Var <= z^T D z` in the wrong direction (the shift to mean zero replaces
it); R-O1JW-2 the `F_a` display omitted the factor `mu_t(a)` and Theorem 3.2
(3.2) were stated as equalities for every `z_t` (they are inequalities with
equality at the optimum); R-O1JW-3 the middle equality
`N^2/Var = p^2 h^2 kappa` of Theorem 3.6 is false when the mean is nonzero
(the final `J*` bound is unaffected); R-O1JW-4 the covariance coordinates;
R-O1JW-5 the rank-`1` purity criterion is rank at most `1`; R-O1JW-6 the
packet verifier's vacuous `1/4` check; R-O1JW-7 the ratio name in Proposition
3.8. Nothing is upgraded: `J* = TB`, `TB cap C_506`, `r0 <= L-1` (R-O1P-1),
the shared-one exclusion and length rigidity stay **OPEN**, ENTRY E10 stays
`LABEL: OPEN`, no branch, selector or constant changes, `O1` stays **OPEN**
on `Res400`, milestone 2 is not claimed, exactly `epsilon = 1/20`, and there
is no `axiom`/`sorry`/`admit`.

## 1. The optimal weight and value (items 1-2) -- PASS

**Re-derivation.** With `z = M^{tensor L} w` (so `w = K^{tensor L} z`) and
`P_S = c_S/h`, `P_C = c_C/p`, `mu = K^{tensor L} P_S`, `mu_C = K^{tensor L} P_C`,
`f = mu - mu_C`:

```
p F_w(S) - h F_w(C) = p h (<P_S,w> - <P_C,w>) = p h <P_S-P_C, K^{tensor L} z>
                   = p h <K^{tensor L}(P_S-P_C), z> = p h <f,z> =: N_w,
```

using `K` symmetric. Also `Var_w = z^T D z - <mu,z>^2`, `D = diag(mu)`.
Cauchy-Schwarz with the positive definite form `D^{-1}` gives
`<f,z>^2 <= (f^T D^{-1} f)(z^T D z)`, with equality iff `z` is proportional
to `z* = D^{-1} f = f/mu`. Since `<mu,z*> = sum_y f(y) = 0`, at `z*` the
variance is `z*^T D z*`, so `N_{w*}^2/Var_{w*} = (p h)^2 f^T D^{-1} f`. The
round trip `w* = K^{tensor L} z*`, `M^{tensor L} w* = z*`, is exact.

**The one defect.** For an arbitrary `z` the note wrote
"`Var_w = z^T D z - <mu,z>^2 <= z^T D z`, which gives the `<=` direction".
Dividing by the smaller `Var` gives a **lower** bound on `N^2/Var`, not an
upper bound. The correct step, now in the note (R-O1JW-1): the vector
`z - <mu,z> 1` has mean zero and the same `N_w` and `Var_w` (because
`<mu,1> = 1` and `<f,1> = 0`), and Cauchy-Schwarz applied to it gives
`N_w^2/Var_w <= chi^2`. This is exactly the reasoning of r04 Remark 4.3 as
repaired by R-O1R4-3; the pre-repair sentence had been removed there and was
reintroduced here. The statement was always correct and is audited in r04;
only the proof sentence is repaired. The maximum domain is also narrowed to
`w` with `Var_w > 0` (the only degenerate `z` is proportional to `1`, where
`N_w = 0`).

**The constant and the sum.** `N_w = p h <f,z>` gives the constant
`(p h)^2 = p^2 h^2`, and `f^T D^{-1} f = sum_y (mu_S-mu_C)^2/mu_S`. The
wrong constant `p h^2` and the wrong optimizer `f/mu^2` are rejected by the
audit verifier. All the note's pinned values reproduce exactly:

| Instance | `chi^2` | `sum_y f^2/mu` |
|---|---|---|
| `A` | `2300974144/3222875` | `2300974144/261052875` |
| `G` | `14147787931648/6615116775` | `55264796608/6615116775` |
| `C` | `14392587187536010432/52928564888252625` | `3598146796884002608/4287213755948462625` |
| `E` | `1116420476910828486522822546708179722214412256/183183836863596703586933181028963441729065` | `1116420476910828486522822546708179722214412256/41216363294309258307059965731516774389039625` |
| `P` | `9834496/189225` | `153664/189225` |

The packet verifier pins `chi^2` only for `A`; the other four are pinned here
by the audit verifier (R-O1JW-7's note).

## 2. The second-moment matrix, inverse and covariance (item 3) -- PASS with repair R-O1JW-4

I re-derive Theorem 2.1: conditioning on the clean start `x` and using
`G_2(x;a,b) = sum_y K(x,y) M(a,y) M(b,y)`,

```
E[Z_P Z_P'] = sum_x (c_H(x)/H) prod_t G_2(x_t;P_t,P'_t)
            = sum_y mu_H(y) prod_t M(P_t,y_t) M(P'_t,y_t),
```

the `(P,P')` entry of `Sigma_H = M^{tensor L} diag(mu_H) (M^{tensor L})^T`.
`M` is symmetric, so `Sigma_H^{-1} = K^{tensor L} diag(mu_H)^{-1} K^{tensor L}`
exactly. Since `K > 0` entrywise and `mu_H` is a probability read law,
`mu_H(y) > 0` for every `y`, so `Sigma_H` is positive definite (the r04
statement says inverse "on the range"; the positive-definite form is a valid
strengthening). In `z` coordinates the mean is `<mu_H,z>` and the covariance
is `diag(mu_H) - mu_H mu_H^T`.

The audit verifier checks, at `L = 2` on the two truths `S = 02130` and
`S = 0021`, that the support-sum matrix equals the direct read-law
enumeration entry by entry (`256` entries each), that it is symmetric, that
the displayed inverse is exact, that `<mu,z> = <P_S,w>`, that the quadratic
form matches, and that the covariance equals `diag(mu_H) - mu_H mu_H^T` in
`z` and `Sigma_H - P_H P_H^T` in `w`.

**Repair R-O1JW-4.** Remark 2.3 (and the honest summary, the ledger
`Question` and the packet statement) said "the covariance is the
second-moment matrix minus `mu_H mu_H^T`". In `w` coordinates the mean is
`<P_H,w>`, so the covariance is `Sigma_H - P_H P_H^T`; `mu_H mu_H^T` is only
the right subtraction in `z` coordinates, where the second-moment matrix is
`diag(mu_H)`. The note now states both forms; the audit verifier checks the
`w` form and rejects `Sigma_H - mu_H mu_H^T`. This is the repaired form
R-O1B-4 of [x10-o1-band-506.md](x10-o1-band-506.md) as recorded in
[x10-o1-band-506-review.md](x10-o1-band-506-review.md) §4 and
[x10-o1-span3-506-review.md](x10-o1-span3-506-review.md) §3.

## 3. The r04 overlap (item 4) -- PASS, exact overlap

[x10-o1-r04-506-review.md](x10-o1-r04-506-review.md) §2 audits item 2 of the
r04 packet as **PASS**: Theorem 4.1 is re-derived (second moment, symmetry,
exact inverse, mean, covariance in `z`), checked at `L = 2` on two truths by
direct read-law enumeration, and Theorem 4.2 is re-derived with `z*`
attaining `chi^2`, plus `N^2 <= chi^2 Var(z)` and equality at `z*`; the
Remark 4.3 repair R-O1R4-3 makes (4.2) the exact variance optimum, not an
upper bound. So the overlap claimed by the note's verdict row 1 is **exact**
for the full-family statement, with the variance exactness coming through
Remark 4.3.

What is new in this note is not that statement but the product arm: Lemma
3.1 (product weights = pure tensors), Theorem 3.2 (slice decomposition),
Theorems 3.4-3.5 (attainment and purity), Theorem 3.6 (the bound for the
product arm), Theorem 3.7 (constant factors), Proposition 3.8 (certified
enclosures) and the obstruction in Sec. 4. The note also adds an independent
re-derivation of the r04 statement and the positive-definite form. The
verdict row "PROVED here ... imported audited" is therefore accurate as a
statement about two proofs of one statement, not as a claim of new content.

## 4. Every exact computation (item 5) -- PASS with repair R-O1JW-7

**Packet verifier rerun:** `python3 docs/research/verify_506_x10_o1_jointw.py`
prints `OK: 1005 checks passed` (`CHECKS_PINNED = 1005`, asserted at the end;
every block raises on failure), about `16` s and `12` MB peak RSS here.

**Independent verifier:** `python3
docs/research/verify_506_x10_o1_jointw_audit.py` prints
`OK: 1840 checks passed` (total pinned at the end), about `17` s and `17` MB
peak RSS, with no code shared with the packet verifier. It recomputes, among
others: the four `G_2` values and `V < alpha^2`; the full second-moment
matrix and its inverse; the abstract full-window optimum for an arbitrary
positive `mu` and arbitrary `f` with `sum f = 0` at `h = 7`, `p = 5`; the
slice inequality and equality; the minor counts `(0,36)`, `(25,36)`,
`(718,720)`; all `chi^2` and `sum f^2/mu` pins; exact product witnesses; and
the branch-and-bound upper ends.

**Product witnesses.** The lower ends of Proposition 3.8 are verified with
witnesses found by my own exact coordinate ascent (each coordinate step is
the exact maximizer of a 2x2 generalized eigenproblem, iterated over random
seeds), not copied from the packet verifier. The witnesses reach or exceed
every pinned lower end (`A`: `>=` its pin, `G`: `>=` its pin, `C`: `>=`,
`E`: `>=`), so the lower bounds hold.

**Upper ends.** My own interval branch and bound certifies `kappa <= 99/100`
for `A` and `kappa <= 3/5` for `G`, and rejects `53/100` for `G` (below the
true value) within a small box cap. The box restriction to `z'_0 in [0,1]`
is justified by the sign invariance of `kappa`, which the verifier checks.

**Repair R-O1JW-7.** Sec. 3.5 said the enclosures are "truth-level ratios
`N_v^2/Var_S`". The verifier computes `N_v^2/E_{mu_S}[Z_v^2] = p^2 h^2
kappa`; the two agree only for mean-zero witnesses, which is not claimed.
The note now names the second-moment ratio.

## 5. Imports (item 6) -- PASS with repairs R-O1JW-1 and R-O1JW-3

Every entry of the note's import table is used at its audited scope:

* **Full-window optimum**: [x10-o1-r04-506.md](x10-o1-r04-506.md) Theorems
  4.1-4.2 and Remark 4.3 (R-O1R4-3), audited; full window `r = L`, `q = 1`,
  all weights. Used for the exactness statement, not for a branch claim.
* **Raw kernels**: [x10-o1-jp-506.md](x10-o1-jp-506.md) Lemma 2.1
  (R-O1JP-1..7): the four `G_2` values, exactly the repaired values.
* **Joint moments**: jp Theorems 2.2, 3.2, 4.1-4.2: support-sum mean and
  covariance, the chain variance form and its exact maximum.
* **Joint arm and `J*`**: jp Definition 5.2, Theorems 5.3 and 6.1: `J*` is
  the subset of `PB1` where some `(v,c_v)` has
  `G_v^2 >= (560 L/C_eff) V_v`, with `(P-complete)` on `J*` and cost
  `P r q` per read.
* **`r0` range**: [x7-o1-tb-506.md](x7-o1-tb-506.md) Corollary 4.3 (R-TB1)
  and [x10-o1-pair-506.md](x10-o1-pair-506.md) Corollary 4.2 (R-O1P-1):
  `r0 <= L`, and `r0 in [4,L]` only for triple-balanced truths.

No removed claim is reintroduced as a proved statement: `r0 <= L-1` is not
used anywhere (it is listed only as open, R-O1P-1), the pre-repair band ratio
is not used (R-O1B-4), and the full-span statement at `r0 = 3` is not reused
(R-O1SP). The one reintroduction is the **reasoning** removed by R-O1R4-3:
the sentence "`Var <= z^T D z` gives the upper bound" in Theorem 2.2, and its
variant "`N^2/Var = p^2 h^2 kappa`" in Theorem 3.6. Both are repaired here
(R-O1JW-1, R-O1JW-3); the statements were already correct.

## 6. Failed approaches (item 7) -- PASS

1. "The full-window optimum is itself a product weight": false in general
   (A's `z*` has `25` of `36` minors nonzero, recomputed here); not used.
2. "The product optimum from the sum of per-slice maxima": the sum is
   `sum_a F_a = sum f^2/mu`, so it gives only `kappa <= 1`; not used.
3. "A certified upper end at `L >= 3` by the same branch and bound": the box
   dimension is `4^{L-1}`; recorded, not retried. My own `G` run at the
   below-value target `53/100` also fails to certify, consistent with the
   record.
4. "`r0 <= L-1` from the vertex-degree circulation": removed by R-O1P-1;
   the note does not use or retry it.

## 7. Scope (item 8) -- PASS

The note keeps exactly `epsilon = 1/20`, claims no branch, selector or
constant change, proves no general lower bound, upgrades no leaf, and says
`O1` stays **OPEN** on `Res400` and milestone 2 is not claimed. It contains
no `axiom`, `sorry` or `admit` (checked). ENTRY E10 stays `LABEL: OPEN`.

## 8. The verifier (item 9) -- PASS with repair R-O1JW-6

The packet verifier has a pinned total (`1005`, asserted at the end), every
failure raises, all comparisons are exact (`==` on integers, `Fraction`s,
tuples or sets; the only strings compared are `str(Fraction)` renderings of
exact values), and the blocks are non-vacuous except one:

* **R-O1JW-6:** in `[F]`, `check(Fr(1,4) <= Fr(1), 'one-quarter bound')` is
  vacuous. It is replaced by `all(m >= Fr(1,4) for m in maxes.values())`,
  where `maxes` are the pinned `max_a w_a` of the five instances; the total
  stays `1005`.

Two further observations, covered without changing the packet verifier: it
does not pin `chi^2`/`sum f^2/mu` for `G`, `C`, `E`, `P` (the audit verifier
does), and its `[B]` variance bound is checked only for the sampled `z` (the
audit verifier checks the abstract instance).

**Further mutations.** The audit verifier runs `16` additional mutations,
each asserting that the mutated statement is rejected: a mutated `K` entry and
a mutated `M` entry break `M K = I`; a mutated `mu` entry breaks the
second-moment identity; a mutated `z*` entry breaks the optimal value; the
constant `p h^2` is rejected; `z* = f/mu^2` is not optimal; the `w`-coordinate
covariance `Sigma - mu mu^T` is rejected; the unscaled `F_a` breaks
`sum F_a = sum f^2/mu`; the slice equality for an arbitrary `z_t` fails; the
statement `N^2/Var = kappa chi^2` fails on a product `z` with nonzero mean;
the statement "the variance bound is attained iff `z*` is pure" fails on
`S = 0220`, `C = 2112` (`z*` impure, `z* - 1` pure, `chi^2` attained); "rank
`1` iff all minors vanish" fails on the zero tensor; a one-entry mutation of
a pure tensor fails the minor test; `G_2(a;a,a) = alpha^2` is rejected; a
wrong minor count is rejected; and a one-entry mutation of a witness loses
its pin.

## 9. The gap-map update (item 10) -- PASS

The target branch added a "Progress, not a closure" paragraph to the `O1`
entry. It is accurate: it quotes the verifier count and block properties,
names the note's claims, keeps `J* = TB`, `TB cap C_506`, `r0 <= L-1`, the
shared-one exclusion and length rigidity **OPEN**, keeps `O1` OPEN on
`Res400`, says milestone 2 is not claimed, and explicitly labels the note
"not independently audited". `E10` is not upgraded. This audit appends the
`AUDIT-STATUS` above; it does not change the label.

## 10. The note's ledger, row by row

* **Question.** The task question (the exact full-window weight and the bound
  it gives the product arm) is answered; the phrase "inverse covariance" was
  corrected to "inverse second moment" (R-O1JW-4).
* **Result.** Every clause now holds in its repaired form: the weight and
  value (R-O1JW-1), the matrix/inverse/covariance (R-O1JW-4), the product arm
  (R-O1JW-2, R-O1JW-3), the certified enclosures (R-O1JW-7), the obstruction,
  and the `r0 = 4` fallback (already covered by r04, `FS(4)` OPEN).
* **Epistemic class.** Correct after the repairs: new proofs for the product
  arm modulo the audited imports; exact finite computations and certified
  rational enclosures; open remainders listed. Not an upgrade.
* **Assumptions.** The #506 benchmark, exactly `epsilon = 1/20`, oriented
  uniform-start reads, `N*` knows `B` but not `h`, the audited imports,
  `Q <= 1021` and `C = 2^4149`: all as in the scope lock.
* **Evidence.** The proofs (with the repaired steps) and both verifiers.
* **Failed approaches.** Accurate and not used (Sec. 6 above).
* **Recommended next packet.** (a) A structure theorem for (4.1) or a proof
  that a centered product weight reaches the `J*` threshold; (b) `TB cap
  C_506` and the two-petal fronts; (c) independent audit -- done by this
  review.
* **Branch and commit.** `research/506-s50-o1jointw-20261221` at `b6182fe7`,
  based on `origin/optimal-noisy` at `86c20c2c`; this audit branch is
  `research/506-s50-o1jointwaudit-20261221`, based on it with
  `origin/optimal-noisy` at `0db5c984` merged.

## Repairs applied on this branch

* **R-O1JW-1 (note: Theorem 2.2 statement and proof).** The maximum is taken
  over `w` with `Var_w > 0` (the degenerate `z` proportional to `1` has
  `N_w = 0`), and the upper-bound step is the shift `z - <mu,z> 1` to mean
  zero followed by Cauchy-Schwarz. The earlier sentence used
  `Var <= z^T D z` in the wrong direction; this repeats the pre-repair
  reasoning removed by R-O1R4-3.
* **R-O1JW-2 (note: Theorem 3.2, (3.2), verdict row 4).** `F_a` is
  `sum_{y'} f(a,y')^2/mu(a,y') = mu_t(a) sum_{y'} f_a^2/mu_a`; the equality
  without the factor `mu_t(a)` is false whenever `mu_t(a) != 1`. Theorem 3.2
  and (3.2) are inequalities for every `z_t`, with equality at
  `z_t = diag(g)^{-1} b`; the theorem assumes `f != 0` (else `kappa = 0` and
  `w_a` is undefined).
* **R-O1JW-3 (note: Theorem 3.6, verdict row 6, ledger Result).** The middle
  equality `N^2/Var = p^2 h^2 kappa` is false in general; the correct chain
  is `G_v^2/V_v <= N_v^2/Var_S <= chi^2` and separately
  `N_v^2/E[Z_v^2] = p^2 h^2 kappa <= chi^2`. The `J*` conclusion is
  unchanged because Theorem 2.2 bounds `N^2/Var` directly. The attainment
  sentence distinguishes the second-moment bound (attained iff `z*` pure)
  from the variance bound (attained iff some `z* + t 1` is pure).
* **R-O1JW-4 (note: Remark 2.3, honest summary, ledger Question).** The
  covariance is `diag(mu_H) - mu_H mu_H^T` in `z` coordinates and the
  second-moment matrix minus `P_H P_H^T` in `w` coordinates; "inverse
  covariance" became "inverse second moment".
* **R-O1JW-5 (note: Theorem 3.5, verdict row 5).** "rank `1`" narrowed to
  "rank at most `1`" (rank `1` when `f != 0`; the zero tensor has all minors
  zero and rank `0`).
* **R-O1JW-6 (packet verifier `[F]`).** The vacuous `Fr(1,4) <= Fr(1)` check
  is replaced by a real `max_a w_a >= 1/4` check on the pinned instances;
  the total remains `1005`.
* **R-O1JW-7 (note: Sec. 3.5).** The enclosures are `N_v^2/E[Z_v^2]`, not
  `N_v^2/Var_S`.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1JW-1-R-O1JW-7 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**.

# Independent audit of the O2 supclose note (`x10-o2-supclose-506.md`) (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **independent audit**, session 50, 2026-12-22, branch
`research/506-s50-o2supcloseaudit-20261222`, based on
`origin/research/506-s50-o2supclose-20261222` at `cf362c9b`, with
`origin/optimal-noisy` (`ddce6217`) merged in (it was not an ancestor).
The auditor wrote neither the audited note nor its verifier. The audited
objects are `docs/research/x10-o2-supclose-506.md` and
`docs/research/verify_506_x10_o2_supclose.py`; the audited packet verifier
is unchanged. The repairs below are applied to the note and to the `O2`
entry of the gap map on this audit branch only. Exactly `epsilon = 1/20`
symmetric substitution throughout; no other noise rate is considered. No
Lean, no manuscript change, no milestone completion. **`(SUP')` on all of
`R2_open`, `(P-complete)` and `(P-sound)` on `R2_open`, `(PSOUND)`,
`X8'`, `O2` and milestone 2 remain open; no leaf is upgraded.**

Read first in the accepted/repaired state on `origin/optimal-noisy`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock); the `O2` and `E13` entries of
[m2-gap-map-506.md](m2-gap-map-506.md) with all their `AUDIT-STATUS`
paragraphs; [x10-o2-uniform-506.md](x10-o2-uniform-506.md) with
[x10-o2-uniform-506-review.md](x10-o2-uniform-506-review.md)
(`R-O2U-1..7`); [x10-o2-fluct-506.md](x10-o2-fluct-506.md) with
[x10-o2-fluct-506-review.md](x10-o2-fluct-506-review.md)
(`R-O2FL-1..6`); [x10-o2-support-506.md](x10-o2-support-506.md) with
[x10-o2-support-506-review.md](x10-o2-support-506-review.md)
(`R-O2SU-1..7`); [x10-o2-constant-506.md](x10-o2-constant-506.md) with
[x10-o2-constant-506-review.md](x10-o2-constant-506-review.md)
(`R-O2C-1..8`); [x10-o2-mid-506.md](x10-o2-mid-506.md) with
[x10-o2-mid-506-review.md](x10-o2-mid-506-review.md) (`R-O2M-1..7`); and
the earlier `O2` notes and reviews. Where a note and an audit disagree, the
audited (repaired) statement is used.

Companion verifier written for this audit (no code shared with the packet
verifier): [verify_506_x10_o2_supclose_audit.py](verify_506_x10_o2_supclose_audit.py)
(standard library only; exact `int`/`Fraction`; logarithms from my own
positive `atanh` series with binary range reduction and a geometric
remainder, not the packet's code; no floating point in any decision; no
randomness; every block fatal; `292` exact checks including a
`14`-mutation black-box matrix on the packet verifier; about `2` min and
`21` MB peak).

## 0. Verdicts

AUDIT-STATUS quote for the `O2` entry:

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2SC-1..10 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | Close the sup over weights for `h < H_0`: exact statement, range, proof line by line, or the exact obstruction | **PASS with repairs.** The exact statement (Theorem 4.1) is proved: closure above `M + fluctuation`, the Cantelli obstruction below `M - G(x)`, and Theorem 3.3 is a correct localized Bernstein bound over the simplex. The claimed range is not established: the pair at `J = 30L`, the thresholds `H_close`/`H_fail` and the replacement of `H_0` are quadratic-model statements (items 2 and 4). | R-O2SC-1..6 |
| 2 | The exact best bound obtained and the exact gap to the target, recomputed exactly | **FAIL as written; narrowed.** The quadratic-model values `1282, 9149, 25717, 123420, 257039` all recompute exactly, but they are not bounds of Theorem 4.1 (`1910` of additive term omitted, `K_1/2` is not a finite-`s` lower bound, `s = 1/h` is not attained). With the proved constants and the full criterion the closure is proved for `h <= 32203` (one word) and `h <= 2283` (all models at the floor), and no obstruction is proved; the "exact gap" is not established. | R-O2SC-3..6 |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part with my own code | **PASS with repairs.** The packet verifier reruns `OK: 156 checks passed`; my independent code reproduces `K_1`, `K_2`, the one-word pins, the exact pair minimizer `beta = 1/2`, the `kappa` bracket, the Hessian identities, both vertex coefficients and every quadratic threshold, and it refutes the pair closure at `J = 30L` and the additive-free thresholds. | R-O2SC-3, R-O2SC-6 |
| 4 | Imports at their audited scope, in repaired form; no claim removed by an earlier audit reintroduced | **FAIL as written.** The note reintroduces the `s^2 K_1` coefficient for a general mixture, removed by `R-O2U-1`, and the attainment of `s = 1/h`, removed by `R-O2U-7`; the identity `kappa(W) = KL_1(s)` is refuted at `V_3`. The other imports are at their repaired scope (`R-O2FL-4`, `R-O2SU-7`, `R-O2U-4`'s `Uhat = U` is carried). | R-O2SC-4, R-O2SC-5 |
| 5 | The failed approaches are recorded, not used | **PASS.** Sec. 7 records four (sup-norm union bound, `K_2 s^2` as fluctuation scale, profile maximum as `sqrt(J t)`, a large universal `kappa` from TV); none of them is used as a proof. The general-mixture use of `K_1` is repaired under item 4. | -- |
| 6 | Scope: `O2` stays `OPEN`, `E13` stays `OPEN`, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom, `sorry` or `admit` | **PASS.** The note keeps every label `OPEN`; the `E13` entry stays `LABEL: OPEN`; the only noise rate stated is `1/20`; no `axiom`, `sorry` or `admit` appears; the branch touches documentation only. | -- |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing (not substring), non-vacuous; at least 10 further mutations including statement-level ones | **PASS with observations.** `EXPECTED = 156` is pinned and every `check` raises; there is no parsing (it reads no document). But the `kappa` lower bound is grid-only, the `E v = 1` check is approximate, and all ten delivered "semantic mutations" are self-contained false assertions rather than mutations of its own inputs. My `14` black-box mutations, including statement-level ones, are all killed. | R-O2SC-8 |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair.** The delivered paragraph is labelled `UNAUDITED` and upgrades no label, but it had a stale verifier count (`144` against the packet's `156`). Corrected; the `AUDIT-STATUS` quote is added. | R-O2SC-9 |

No item is a bare PASS for the central numeric claims. The repairs are
listed in §11 and are applied in
[x10-o2-supclose-506.md](x10-o2-supclose-506.md) and in the `O2` entry of
[m2-gap-map-506.md](m2-gap-map-506.md) with dated notes. The note's own
`O2`, `E13`, `X8'`, `(P-complete)`, `(P-sound)` and `(SUP')` labels stay
`OPEN`.

## 1. What stands: the reduction to `kappa` and the criterion

The central statement of the note is Theorem 4.1, and it is correct.

* Theorem 3.3: for a fixed model `W` and weight `beta`, `ell_beta(Y_r)`
  are iid with mean `-KL_beta`, variance at most `chi2_beta`
  ([x10-o2-fluct-506.md](x10-o2-fluct-506.md) Theorem 4.1, repaired
  `R-O2FL-1..6`) and centred sup norm at most
  `B = 6 ln 60 + ln 3 < 25.67`
  ([x10-o2-uniform-506.md](x10-o2-uniform-506.md) Theorem 2.1, repaired
  `R-O2U-1..7`); Bernstein plus an `l_1` net of spacing `1/J` gives (3.4)
  with the `3` paying for the net.
* Theorem 4.1(2): on the profile e-value event `G(x)` (uniform note
  Theorem 3.2, repaired `R-O2U-3`), selection of `G` forces
  `Z_W < G(x) - M`; Cantelli gives
  `P(Z_W >= mu - b) >= b^2/(J V_0 + b^2)`, and `b >= a`. Correct.
* Theorem 4.1(1): correct except for the union bound over the at most
  seven strict submodels (`R-O2SC-2`).
* Theorem 3.2: `E[Q^T H^{-1} Q] = J(k - 1^T H^{-1} 1)` and
  `tr((H|)^{-1}(Cov|)) = k - 1` are correct; at the pair I verify exactly
  `beta_0 = 1/2` is the minimizer, `H = ((85876755863),(17503712887),
  (85876755863))/51690234375`, `1^T H^{-1} 1 = 1` and the tangent trace is
  `1`.
* Lemma 2.1, Theorem 2.2 and Lemma 2.3: correct; `K_1 = 45472/855`,
  `K_2 = 2145459904/731025 = 2934.865...`, and `KL_1(s) >= 20 s^2` for
  `s <= 1/400`.

The note answers the packet question honestly: the sup over weights is
not closed, it is reduced to the scalar `kappa`, and the obstruction is a
Cantelli statement independent of Bernstein. That part is what makes the
note valuable; the audit does not change it.

## 2. The pair `V_3 = S`: `kappa` is exact, the closure at `J = 30L` is not

The derivative of `KL(q||p_beta)` is a rational function of `beta`; at
`beta = 1/2` it is exactly `0`, and the second derivative is a positive
rational everywhere (convexity). Hence the minimizer is exactly `1/2`
(no grid is needed) and

```
1.8871257 < kappa < 1.8871258,   chi2(q||p_{1/2}) = 325.9058...
```

The note's bracket `1.887 < kappa < 1.888` is therefore correct. The
chi-square, however, is not small. `p -> chi2(q||p)` is convex
(`((q-p)^2/p)'' = 2q^2/p^3 > 0`) and `beta -> p_beta` is affine, so the
maximum is at an endpoint:

```
chi2_max(W) = chi2(q||q_AC) = 171793216/263169 = 652.7866...
```

At `J = 30L = 12000` and `t = 111` the fluctuation is
`sqrt(2 J chi2_max t) = 41710...`, while `J kappa - M = 22244`; with the
additive term the criterion fails by far. It also fails at
`t = 50 ln 2`. It holds at `J = Jmax`, and is certified for `J >= 43117`
(`t = 111`) and `J >= 13754` (`t = 50 ln 2`). So only the mean condition
`J kappa > M` holds at `30L`, not Theorem 4.1's criterion (`R-O2SC-3`).

## 3. The general-mixture coefficient (`R-O2SC-4`)

For a one-word `W`, `kappa(W)` is the minimum over the hull of the other
words of `KL((1-s) q_w1 + s q_out || q_w1)`, and the minimum is at a
vertex (convexity in `q_out`). It equals `KL_1(s)` only when the closest
word differs in one coordinate; for a general mixture it is larger. Exact
instance: at `V_3`, `KL(q||q_AC) in (3.99080, 3.99081)` while
`2 KL_1(2/3) = 3.96159...`.

Moreover `K_1/2` is the limit of `KL_1(s)/s^2` from below, not a lower
bound: `KL_1(1/480)/(1/480)^2 < 25.64 < K_1/2 = 26.59`. The proved
one-word coefficient is `20` (Lemma 2.3), and for a general mixture the
audited variance bound is `chi2 <= K_2 s^2`, not `K_1 s^2`. This is exactly
the claim removed by `R-O2U-1` of the uniform audit, reintroduced.

## 4. `s = 1/h` is not attained (`R-O2SC-5`)

`R-O2U-7` records that `s = 1/h` forces `M_G = h` and `m = (h-1,1)`, two
distinct windows in a primitive word, which is impossible. The closure
rows are still valid as lower bounds (the mass deficit is `>= 1/h` and
`kappa` is increasing in it), but the obstruction row is not: for an
attained `s > 1/h`, `kappa` is larger, so `J kappa <= M - G(50)` does not
follow. The claimed replacement of `H_0 = 3014267` on the obstruction side
is therefore not a proved statement.

## 5. The additive Bernstein term (`R-O2SC-6`)

The note's thresholds solve the quadratic inequality
`(J c/H^2 - M)^2 >= 2 J v t/H^2`, i.e. they drop
`(2/3) B t + 3 + (k-1) ln(3J)`, which is `> 1910` at `t = 111` and about
`620` at `t = 50 ln 2`. This is not negligible against `M = 400`. Exact
recomputation at `J = Jmax`:

| `c` | `v` | quadratic (`t = 111`) | full (`t = 111`) | full (`t = 50 ln 2`) |
|---|---|---|---|---|
| `K_1/2` | `K_1` | `123420` | `68227` | `106435` |
| `20` | `K_2` | -- | `18418` | `32203` |
| `98/75` | `K_2` | `1282` | `1278` | `2283` |
| `98/75` | `K_1` | `9149` | -- | -- |
| `K_1/2` | `K_2` | `25717` | -- | -- |

In particular `h = 123420` is not closed by Theorem 4.1.

## 6. Theorem 3.1's remainder (`R-O2SC-1`)

The Taylor expansion gives the exact second-order term
`-(1/2) sum_r (d·w_xi(Y_r))^2`, not its mean `-(J/2) d^T H d`; the
difference contains `J E_q (d·w_0)^2`, which is not controlled by the
empirical sum in (3.2), and the displayed proof bounds only the third-order
term. Exact counterexample: the pair, `beta_0 = 1/2`, `d = (1/12,-1/12)`,
one read at `y* = (0,3)` (where `p_1 = p_2`). Then
`p_{beta_0+d}(y*) = p_0(y*)` and `d·w(y*) = 0`, so
`Z_{beta_0+d} = Z_0`, `d·Q = 0`, and
`R = (1/2) d^T H d = 4273315186/465212109375 > 0`, while the claimed bound
is `0`. Theorems 3.2, 3.3 and 4.1 do not use (3.2).

## 7. Lemma 5.1 (`R-O2SC-7`)

The altitude step ("a triangle with all sides `>= 14/15` has altitude at
least the equilateral one") is false: `p1 = (0,0)`, `p2 = (19/20,0)`,
`p3 = (19/40,161/200)` has all pairwise distances `>= 14/15` and altitude
`161/200 = 0.805 < (14/15) sqrt(3)/2`. For the actual `q_w` the conclusion
does hold: the exhaustive exact check at `|U| <= 3` (`w1 = 0^d` without
loss by letter permutation) gives minimum distance `14/15` at `d = 1` and
`413/450` at `d = 2, 3`, so the floor is at least `2(413/450)^2 > 98/75`.
The constant `98/75` is true but its recorded proof is not.

## 8. The verifier (`R-O2SC-8`)

The packet verifier reruns `OK: 156 checks passed` in about `10` s. Its
count is pinned and every check is fatal, and it never parses a document
(so "exact parsing" is not applicable). Its weaknesses: the `kappa`
lower bound is the minimum over a grid `beta = num/400` with no off-grid
certificate; the `E v = 1` identity is checked with a `1e-6` tolerance
although it is exact at `beta = 1/2`; and the ten "semantic mutations" of
Block H are self-contained false assertions (for example
`F(171,190) == F(17,19)` and `(1+c)^2` with constants that occur nowhere in
Blocks A-G) rather than mutations of the verifier's inputs. The audit
verifier certifies the minimizer exactly and runs `14` black-box mutations
of the packet source, including the check-count pin, `K_1`, `K_2`, the
chi-square exponent, the `kappa` pin, `H_fail`, `H_close`, the floor
threshold, the altitude constant, a vertex coefficient, the `(DET)`
direction, the `G(50)` bracket, a surviving mutation and the channel row
sum.

## 9. The gap map (`R-O2SC-9`)

The Progress paragraph said `144` checks while the note and the verifier say
`156`; corrected. The `E13` entry stays `LABEL: OPEN`, the `O2` section
stays `OPEN`, and the new `AUDIT-STATUS` paragraph upgrades no label.

## 10. Independence

The audit verifier was written from scratch: it shares no function or
constant table with the packet verifier, uses its own logarithm bracketing
(`atanh` with binary range reduction, the packet also uses `atanh` but a
different implementation), and executes the packet verifier only as a
black box in the mutation block. Both files were re-read in full; the
auditor did not write either.

## 11. Repairs (R-O2SC-1..10)

| # | Location | Repair |
|---|---|---|
| R-O2SC-1 | Theorem 3.1, §0 row 1, §6, ledger | The remainder bound (3.2) is marked not proved, with the exact counterexample; the curvature identities stand. |
| R-O2SC-2 | Theorem 4.1(1) | The missing model union bound: the conclusion is `1 - 7 e^{-t}` (or `ln 7` is added to the threshold). |
| R-O2SC-3 | §0 row 1, §5.1, ledger | "Closed at every `J >= 30L`" is retracted: `chi2_max = 171793216/263169`; the full criterion fails at `30L` and holds at `Jmax` (`J >= 43117` at `t = 111`, `13754` at `t = 50 ln 2`); only the mean condition holds at `30L`. |
| R-O2SC-4 | §5.2, §0 row 1, ledger | `kappa(W) = KL_1(s)` per differing coordinate is narrowed to `kappa(W) >= KL_1(s)` (vertex minimum), refuted at `V_3` (`3.99080...` against `3.96159...`), and `K_1/2` is the limit, not a finite-`s` floor; `chi2 <= K_2 s^2` for a general mixture (`R-O2U-1`). |
| R-O2SC-5 | §5.3, Theorem 5.2, ledger | `s = 1/h` is not attained (`R-O2U-7`); the obstruction row is conditional on it and is not established. |
| R-O2SC-6 | §5.3, Theorem 5.2 | The additive Bernstein term is restored; the threshold table is recomputed at `t = 111` and at `t = 50 ln 2`. |
| R-O2SC-7 | Lemma 5.1 | The altitude step is false in general (exact counterexample); the exact enumeration at `|U| <= 3` gives `413/450` and the stronger floor `2(413/450)^2`. |
| R-O2SC-8 | Companion-verifier paragraph, ledger | The packet verifier's grid-only `kappa`, approximate `E v = 1` and vacuous mutations are recorded; the audit verifier supplies the exact minimizer and the black-box mutations. |
| R-O2SC-9 | `O2` entry of [m2-gap-map-506.md](m2-gap-map-506.md) | Verifier count `144 -> 156`; `AUDIT-STATUS` added; no label change. |
| R-O2SC-10 | Remark 5.3 | The `2600` is the value at the limit coefficient; with the proved `20` it is `1956 > M`, so the conclusion survives; at the floor `127.7 < M` (`165.1` at the exact Pinsker distance). |

## 12. What this audit does not do

It does not re-audit the imported machinery (`r2-sup2`, `r2-sup3`,
`r2-sup5`, `r2-open`, `x10-o2-fluct`, `x10-o2-support`,
`x10-o2-uniform`), it constructs no branch, proves no lower bound for
general `O(nL)` algorithms, and does not touch `(PSOUND)`, `X8'`, `O2`,
`E13` or milestone 2. It does not determine the smallest attained mass
deficit on `R2_small`, does not close the sup over weights, and does not
decide the interior infimum of `kappa(W)/s_W^2`.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2SC-1..10 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

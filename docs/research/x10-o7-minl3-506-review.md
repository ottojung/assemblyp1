# Independent audit of `x10-o7-minl3-506.md` (#506, milestone 2, leaf O7, E27): FAIL as stated (R-O7M3-1); PASS with repairs after correction

Status: **audit review; independent.** Session 51, 2026-12-23, branch
`research/506-s50-o7minl3audit-20261222`, based on
`origin/research/506-s50-o7minl3-20261222` (`5cb8c117`) with
`origin/optimal-noisy` merged in. Exactly `epsilon = 1/20`; no Lean. It
audits [x10-o7-minl3-506.md](x10-o7-minl3-506.md) (packet `o7minl3`) against
its companion verifier [verify_506_x10_o7_minl3.py](verify_506_x10_o7_minl3.py),
and the O7 pointer it added to [m2-gap-map-506.md](m2-gap-map-506.md). I
wrote none of the audited material: every claim below is re-derived or
recomputed from scratch.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
`#506`, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Read first on `origin/optimal-noisy`, only in repaired form: the scope lock;
the O7 and E27 entries of [m2-gap-map-506.md](m2-gap-map-506.md) (all
`AUDIT-STATUS` paragraphs);
[x10-o7-minl2-506.md](x10-o7-minl2-506.md) with
[x10-o7-minl2-506-review.md](x10-o7-minl2-506-review.md) (R-O7ML-1--2);
[x10-o7-uniformorth-506.md](x10-o7-uniformorth-506.md) with its review
(R-O7UO-1--7); [x10-o7-windows-506.md](x10-o7-windows-506.md) with its review
(R-O7WD-1--7); [x10-o7-berry-506.md](x10-o7-berry-506.md) with its review
(R-O7BE2-1--4); [x10-o7-orthant-506.md](x10-o7-orthant-506.md) with its review
(R-O7OR-1--6); [x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) with its review
(R-O7MP-1--7); [x10-o7-quant-506.md](x10-o7-quant-506.md) with its review
(R-O7Q-1--7); [x10-o7-be-506.md](x10-o7-be-506.md) with its review
(R-O7BE-1--4); [x10-o7-mw-506.md](x10-o7-mw-506.md) with its review
(R-O7MW-1--6); and the earlier O7 notes with their reviews.

Companion verifier of this audit:
[verify_506_x10_o7_minl3_audit.py](verify_506_x10_o7_minl3_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; no text parsing at all; own code, no code
shared with the packet verifier or any other 506 verifier; `OK (949 exact
checks)` in about 5m45s by default, also under a 1.5 GB address-space limit
(`ulimit -v 1500000`, 5m37s); blocks `A=12 B=842 C=14 D=10 E=9 F=20
G=30 H=12`, every block count asserted, every block failure fatal). Its
engine is independent: coefficients by binomial-sum descent (not the
`o7minl2`/`o7minl3` forward recurrence), the three tails from closed full
sums with the `59`-weights folded into exact three-term recurrences, start
profiles by prefix sums, `ln` brackets from `ln q = e ln 2 + 2 atanh((m-1)/(m+1))`.
It is validated against direct polynomial expansion (`L <= 8`), the closed
full sums and the weighted tails (`L <= 40`), the start profiles
(`L <= 39`) and the exact read law (`L <= 5`), and it reproduces the audited
pins of `o7minl2`/`o7uniformorth` at `465` and `o7orthant` at `20000`.

Labels: **PASS**, **PASS with repairs**, **FAIL**; the repairs are
`R-O7M3-1--R-O7M3-3` recorded in this review.

## 0. Verdicts

| # | Claim | Verdict |
|---|---|---|
| 1 | The extended exact range of `L` for `(MinL)`: exact statement, every moment used, proof line by line | **FAIL** (R-O7M3-1; R-O7M3-3) |
| 2 | The exact obstruction beyond the range: the precise failing quantity with exact values at the first failing `L` | **PASS** |
| 3 | Every exact computation: verifier rerun and a meaningful part recomputed with my own code | **PASS** |
| 4 | Imports: every imported statement at its audited scope, repaired form, nothing withdrawn reintroduced | **PASS** |
| 5 | The failed approaches recorded, not used | **PASS** |
| 6 | Scope: O7 OPEN, E27 label, milestone 2 not claimed, `epsilon = 1/20`, no new axiom/sorry/admit | **PASS** |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing, non-vacuous, further mutations | **PASS with repair** (R-O7M3-2) |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS** (its `(MinL)` sentence inherits R-O7M3-1) |

AUDIT-STATUS: <<Independent audit `o7minl3audit` (2026-12-23), [x10-o7-minl3-506-review.md](x10-o7-minl3-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_minl3_audit.py](verify_506_x10_o7_minl3_audit.py), `OK (949 exact checks)`, own code): overall **FAIL as stated, PASS with repairs after correction** (R-O7M3-1--R-O7M3-3; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **FAIL** (R-O7M3-1: the last step of Theorem 1 is reversed - for `t <= ell*_mid`, `{M >= ell*_mid}` is a subset of `{M >= t}`, so `Pr_S[M >= ell*_mid] <= Pr_S[M >= t]`, not `>=`; exact counterexample at `L = 4`, `n = 4`, `t = -1000 eta_L`: `Pr_S[M >= ell*_mid] = 2591/2880 = 0.89952...` while the claimed bound is at least `1 - 2/(1+E) > 0.89952`; the proof establishes the `t`-version, which is true; the `(MinL)` range claim at `ell*_mid` is not established; also R-O7M3-3: the displayed and pinned `E` is `s^2/2` to 1.6e-5 relative, above the exact `E`); item 2 **PASS** (at `L = 475`: `K_L = 19` odd, `(phi_S - phi_g)/eta_L in [-3.6858417e-7,-3.6858416e-7]`, `t_hi >= phi_S`, `u <= 0`, no exponent; `17750` fails with `E < 9.33647` against `ln(8*17748/7) = 9.9176...`); item 3 **PASS** (the packet verifier reruns `OK (515)`; my independent engine reproduces the whole sweep, the parity law, the Cantelli records `1012/1009`, the `220` sign-law failures in `[25,376]`, Theorem QT at every `L`, the pins and the `z_S` bracket); item 4 **PASS** (imports at their repaired scopes; R-O7WD-1 not retried, Theorem Q, Corollary W4 and the `(Orth)` refutation not used); item 5 **PASS** (six failed approaches recorded, none used); item 6 **PASS** (O7 OPEN, E27 label kept, milestone 2 not claimed, exactly `epsilon = 1/20`, no axiom/sorry/admit); item 7 **PASS with repair** (R-O7M3-2: "no code shared with any other 506 verifier" is false - `check`, `mark`, `moments`, `pd_direct`, `sqrt_bracket` are byte-identical to [verify_506_x10_o7_minl2.py](verify_506_x10_o7_minl2.py); counts pinned, every block failure fatal, no text parsing, non-vacuous, 11 semantic mutations); item 8 **PASS** (the pointer is labelled unaudited and upgrades no label; its counts `515/519` are current; its `(MinL)` sentence inherits R-O7M3-1)>>

## 1. Item 1: the extended exact range for `(MinL)` -- FAIL (R-O7M3-1)

**The exact statement.** With `M = min_{1<=j<=L-2} A(w_j)` and
`ell*_mid = u_g(w_1,7/8) = max{ell : Pr_g[A(w_1) >= ell] >= 7/8}` (the
`1/8`-quantile of `A(w_1)` under `g`), `(MinL)` is
`Pr_S[M >= ell*_mid] >= 1/8`. The note's Theorem 1 states, for any real `t`
with `t <= ell*_mid` and `t < phi_S(w_1)`, with
`u = n(phi_S(w_1) - t)`, `v = Var_S(F_{w_1})` and
`E = u^2/(2nv + (4/3)eta_L u)`:

```
Pr_S[ M >= ell*_mid ] >= 1 - (L-2) e^{-E} .
```

**The proof.** The union bound and Bernstein give, correctly,
`Pr_S[M >= t] >= 1 - (L-2)e^{-E}` (the `L-3` middle windows are
exchangeable with `w_1`, and `|F - EF| <= 2 eta_L`). The final line of the
proof is "Sum and use `Pr_S[M >= ell*_mid] >= Pr_S[M >= t]` for
`t <= ell*_mid`". This is **reversed**: for `t <= ell*_mid` the event
`{M >= ell*_mid}` is contained in `{M >= t}`, so
`Pr_S[M >= ell*_mid] <= Pr_S[M >= t]`. The proof establishes only the
`t`-version, and `(MinL)` at `ell*_mid` does not follow. The direction
`t <= ell*_mid` is itself the audited Theorem QT of
[x10-o7-be-506.md](x10-o7-be-506.md) (R-O7BE-1--4), so the two cannot be
reconciled by swapping the inequality.

**Exact counterexample (block [D] of the audit verifier), inside the
stated hypotheses `L >= 4, n >= 1`.** `L = 4`, `n = 4`,
`S = A^9 C`, `g = A^16 C A^2 C`, `t = -1000 eta_L`:

```
t < phi_S(w_1) ,   t <= ell*_mid   (both hypotheses hold)
ell*_mid = -22007/1404928 ,   Pr_S[M >= ell*_mid] = 2591/2880 = 0.89952...
the exact check 1 - 2/(1+E) > 2591/2880 passes (it needs E > 18.9), and
1 - 2 e^{-E} >= 1 - 2/(1+E), so the claimed bound exceeds 0.89952... .
```

So the conclusion of Theorem 1 is false at an instance that satisfies its
hypotheses. (The `t`-statement at the same instance is true:
`Pr_S[M >= t] = 1`.)

**Dated repair note R-O7M3-1 (2026-12-23).** Theorem 1 of the note must be
restated for the event `{M >= t}` only, or `t >= ell*_mid` must be assumed
(which Theorem QT refutes in the intended regime). With the restatement the
headline "the improved certificate proves `(MinL)` at every even-`K_L`
length of `[450,4024]`" is not established: recovering `(MinL)` needs an
upper bound `ell*_mid <= t'` with a certified `t'` for which the Bernstein
exponent at `t'` still clears `ln(8(L-2)/7)` - a Berry-Esseen upper bound
converse to Theorem QT, which is not in the note's imports. The numeric
content of Theorems 2--4 (the sweep of `E`, the parity law, the obstruction)
is unaffected and reproduces exactly. The same reversed step is present in
Theorem 1 of `o7minl2`, so the `(MinL)` range recorded there is affected by
the same qualification; that is outside this packet's scope but should be
repaired there too.

**R-O7M3-3 (display).** At `L = 465` the exact exponent is
`E in [32148.0908, 32148.0910]`, while the note displays `E = 32148.606...`
and the verifier pins `E in [32148.60, 32148.67]`: the displayed value is
`s^2/2` (the note says `E ~ s^2/2` in §3), which is `1.6e-5` relative above
the exact `E`. Same at `15000` (exact `E in [85.24736, 85.24737]`, displayed
`85.24746`) and the other pins. No verdict changes: the pass lengths have
margins of five orders or more, and the exact two-sided brackets decide
every `L` in the sweep with the same pass/fail set. The pins should be
labelled `s^2/2` approximations, not certified `E` brackets.

## 2. Item 2: the exact obstruction and the first sampled failure -- PASS

**At `L = 475`** (`K_L = 19` odd, `n = n_L`), my exact computation
reproduces every displayed quantity of Theorem 4:

```
(phi_S(w_1) - phi_g(w_1))/eta_L in [-3.6858417e-7, -3.6858416e-7]   (NEGATIVE)
t_hi = phi_g - (6/5) sd_g/(isqrt(n)+1) >= phi_S(w_1)
u = n(phi_S - t) <= 0 for every t >= t_lo, hence E is undefined
s_hi < 0  (no Cantelli branch either)
```

This is an obstruction of the certificate, not a refutation of `(MinL)`,
as the note says. `475` is indeed the first failing length after `465`: the
even-`K_L` blocks pass on `[450,4024]` and `K_475 = 19` is odd.

**At `L = 17750`** (first sampled failure of the pins): my exact bracket is
`E in [9.33646, 9.33647]`, against the requirement
`ln(8*17748/7) = 9.9176...`; FAIL is certified. At `15000` the Cantelli
requirement `sqrt((8/7)14998-1) = 130.9...` exceeds `s in [13.0573, 13.0574]`
while `E in [85.24736, 85.24737] >= ln(17140.6) = 9.749...`: the contrast
the note draws is exact.

## 3. Item 3: every exact computation -- PASS

- **The packet verifier rerun:** `OK (515 exact checks)` in about 7 minutes
  (default). I did not repeat `--long`; its block `G` lengths `17250`,
  `17500`, `17375` are inside my own exact sweep/pins, which agree.
- **My own engine** (in the audit verifier, 842 checks in block [B]):
  binomial-sum coefficient descent, closed full sums, the `59`-weighted
  tails as three-term recurrences with exact integer division, prefix-sum
  start profiles, `atanh` log brackets and 30-digit `isqrt` brackets. It
  agrees with direct polynomial expansion, the full sums and the read-law
  enumeration at small `L`, and reproduces the audited pins at `465`
  (`s in (253,254)`, `sd_S/eta ~ 0.1932213587`, `sd_g/eta ~ 0.1932234930`,
  `phi_S/eta ~ -0.0379218541`) and `20000`
  (`z_S in [-2223/1000, -2222/1000]`).
- **The full sweep `[4,4024]`** (block [F]) reproduces every recorded
  figure exactly: Bernstein `2024` passes / `1997` failures; the seven
  even-`K_L` failure intervals `[50,69] [100,120] [150,169] [200,216]
  [250,263] [300,309] [350,354]` (`107` lengths); `110` odd-`K_L` passes,
  all at `L <= 376`; `pass <=> K_L even` on `[450,4024]`; Cantelli
  `1012`/`1009` on `[4,2024]` with the `o7minl2` failing set; `220`
  sign-law failures from `25` to `376`; Theorem QT at every `L`; no
  undecided length; and both criteria agreeing at every `L`.
- The pins of Theorem 3 are decided exactly (block [G]): `15000`, `16000`,
  `17000`, `17250`, `17500` pass; `17750`, `18000`, `19000`, `20000` fail.

## 4. Item 4: imports -- PASS

Every imported input is used at its repaired scope (R-O7WD-2
exchangeability, R-O7UO-1--7 union bound, R-O7BE-1--4 Theorem QT,
R-O7OR-2 the `z_S` bracket, R-O7MW-1--6 the mismatch profile, R-O7ML-1--2
the Cantelli records). Nothing withdrawn is reintroduced: the withdrawn
Bernstein-to-`M` step (R-O7WD-1) is explicitly not retried and the note
says why (it is applied to the fixed windows, not to the average of per-read
minima); Theorem Q, Corollary W4 and the `(Orth)` refutation are not used
anywhere. Bernstein and Cantelli are imported in explicit one-sided forms.

## 5. Item 5: failed approaches -- PASS

Six are recorded in the ledger and none is used: Bernstein on the average of
the per-read minima (R-O7WD-1), the two-coordinate Berry-Esseen route
(R-O7BE2-1--4), the second-moment `(H-cov)` route (Theorem HC, R-O7Q-1--7),
the single-coordinate witness route (Theorem D, R-O7MP-1--7), the
pointwise-domination statistics (R-O7OR-1), and an assumed monotonicity of
`s_L` or `E_L` in `L` (the sign flips with `K_L`).

## 6. Item 6: scope -- PASS

`epsilon = 1/20` exactly; O7 remains **OPEN**; E27 keeps its label
(`LABEL: OPEN`); milestone 2 is not claimed; no Lean file is touched and no
`axiom`/`sorry`/`admit` is introduced (the packet is a note, a Python
verifier and a gap-map paragraph). No leaf is upgraded.

## 7. Item 7: the verifier -- PASS with repair R-O7M3-2

The packet verifier `OK (515 exact checks)` (and `519` with `--long`) has
its block counts asserted (`A=6 B=420 C=14 D=12 E=16 F=40 H=7`, `G=4`),
every block failure fatal, no text parsing, and it is non-vacuous: each
check compares recomputed exact values (the engine against direct
expansion, the sweep against recorded counts, the pins against exact
brackets). It has five semantic mutations in block H.

**R-O7M3-2 (dated repair note, 2026-12-23).** The note's description of the
verifier - "own code, no code shared with any other 506 verifier" - is
false. Five top-level functions are byte-identical to
[verify_506_x10_o7_minl2.py](verify_506_x10_o7_minl2.py): `check`, `mark`,
`moments`, `pd_direct` and `sqrt_bracket` (the first two are harness
utilities; the last three are the engine's moment and profile code). The
packet verifier's value is not lost - it cross-validates the `o7minl2`
records by construction - but the description should say "shares engine code
with `o7minl2`", and the independence of an audit must come from a
separately written engine, which this audit's verifier provides.

My verifier's own properties: every block count asserted
(`A=12 B=842 C=14 D=10 E=9 F=20 G=30 H=12`), every block failure fatal, no
text parsing at all, non-vacuous, and `11` semantic mutations in block [H]
(wrong `K_L`, wrong normalisation, dropped side condition, wrong threshold
constant `z`, wrong `S1` weight, missing parity sign, wrong `eta` exponent,
dropped letter class, opposite parity law, dropped noise-class factor, and
the statement-level `E < s^2/2`).

## 8. Item 8: the gap-map update -- PASS

The `o7minl3` paragraph is labelled "(2026-12-22, `o7minl3` packet;
unaudited)", upgrades no label, and its counts (`OK (515)`, `519` with
`--long`) are current. Its `(MinL)` sentence inherits R-O7M3-1: after the
repair it must say that the certificate proves the `t`-version, not
`(MinL)` at `ell*_mid`. This audit's AUDIT-STATUS paragraph is added to the
same entry; the gap-map verifier still passes (`OK: 1623 gap-map checks
passed`).

## 9. Repairs

- **R-O7M3-1** (item 1, substantive): the final containment step of
  Theorem 1 is reversed; the theorem is false as stated (exact `L = 4`,
  `n = 4` counterexample); restate for `{M >= t}` or add a certified upper
  bound for `ell*_mid`.
- **R-O7M3-2** (item 7, description): "no code shared with any other 506
  verifier" is false; five functions are byte-identical to the `o7minl2`
  verifier.
- **R-O7M3-3** (item 1, display): the displayed and pinned `E` values are
  `s^2/2` to `1.6e-5` relative, not certified `E` brackets.

Overall for merge into `optimal-noisy`: **FAIL as stated** (R-O7M3-1: the `ell*_mid` conclusion of Theorem 1 is refuted, so the `(MinL)` range claim is not established; the `t`-version, the sweep, the obstruction, the pins and items 2--8 reproduce exactly; merge after the restatement and a re-audit of the repaired theorem).

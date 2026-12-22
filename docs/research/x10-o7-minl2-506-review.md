# Independent audit of `x10-o7-minl2-506.md` (#506, milestone 2, leaf O7, E27): PASS with repairs R-O7ML-1--R-O7ML-2

Status: **audit review; independent.** Session 50, 2026-12-22, branch
`research/506-s50-o7minl2audit-20261222`, based on
`origin/research/506-s50-o7minl2-20261222` (`5b9bd0bc`) with
`origin/optimal-noisy` (`a873b406`) merged in (it is already an ancestor).
Exactly `epsilon = 1/20`; no Lean. It audits
[x10-o7-minl2-506.md](x10-o7-minl2-506.md) (packet `o7minl2`) against its
companion verifier [verify_506_x10_o7_minl2.py](verify_506_x10_o7_minl2.py),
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
[x10-o7-uniformorth-506.md](x10-o7-uniformorth-506.md) with its review
(R-O7UO-1--7); [x10-o7-windows-506.md](x10-o7-windows-506.md) with its
review (R-O7WD-1--7); [x10-o7-berry-506.md](x10-o7-berry-506.md) with its
review (R-O7BE2-1--4); [x10-o7-orthant-506.md](x10-o7-orthant-506.md) with
its review (R-O7OR-1--6); [x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) with
its review (R-O7MP-1--7); [x10-o7-quant-506.md](x10-o7-quant-506.md) with
its review (R-O7Q-1--7); [x10-o7-be-506.md](x10-o7-be-506.md) with its
review (R-O7BE-1--4); [x10-o7-mw-506.md](x10-o7-mw-506.md) with its review
(R-O7MW-1--6); and the earlier O7 notes with their reviews.

Companion verifier of this audit:
[verify_506_x10_o7_minl2_audit.py](verify_506_x10_o7_minl2_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; no text parsing at all; own code, no code
shared with the packet verifier or any other 506 verifier; `OK (619 exact
checks)` in about 170-180 s by default (also under a 1.5 GB address-space
limit) and `OK (629 exact checks)` in about 320 s with `--long`; blocks
`A=6 B=545 C=20 D=7 E=13 F=16 G=12 H=10` (`H` only with `--long`), every
block count asserted, every block failure fatal).

Labels: **PASS**, **PASS with repairs**, **FAIL**; the repairs are
`R-O7ML-1--R-O7ML-2` in the packet note's §8.

## 0. Verdicts

| # | Claim | Verdict |
|---|---|---|
| 1 | The extended exact range of `L` for `(MinL)`: exact statement, every moment used, proof line by line | **PASS** |
| 2 | The exact obstruction beyond the range: the precise failing quantity with exact values at the first failing `L` | **PASS with repair** (R-O7ML-1) |
| 3 | Every exact computation: verifier rerun and a meaningful part recomputed with my own code | **PASS** |
| 4 | Imports: every imported statement at its audited scope, repaired form, nothing withdrawn reintroduced | **PASS** |
| 5 | The failed approaches recorded, not used | **PASS** |
| 6 | Scope: O7 OPEN, E27 label, milestone 2 not claimed, `epsilon = 1/20`, no new axiom/sorry/admit | **PASS** |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing, non-vacuous, further mutations | **PASS** (with recorded coverage limits) |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repairs** (R-O7ML-2, stale counts) |

AUDIT-STATUS: <<Independent audit `o7minl2audit-20261222` (2026-12-22), [x10-o7-minl2-506-review.md](x10-o7-minl2-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_minl2_audit.py](verify_506_x10_o7_minl2_audit.py), `OK (619 exact checks)`, no shared code): overall **PASS with repairs** (R-O7ML-1--R-O7ML-2; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **PASS** (Theorem 1 re-derived: the containment gives the `L-3` union bound, Cantelli gives both terms, the exact criterion is `s^2 >= (8/7)(L-2)-1` and the verifier's `(8/7)(L-1)-1` is stronger; the moment list is exactly what the certificate uses); item 2 **PASS with repair** (R-O7ML-1: the two `phi` displays at `L = 475` are 10 times too large, exact `0.0437450784...` and `0.0437454470...`; the `Delta` bracket, `t_hi >= phi_S`, `s <= 0` and the required `s^2 >= 3785/7` are correct); item 3 **PASS** (the packet verifier reruns `OK (515)` and `--long OK (539)`; my independent engine reproduces the whole sweep: the displayed failing union, 1012/1009, the `[450,2024]` block law, 220 sign-law failures in `[25,376]`, Theorem QT at every swept `L`, and the pins `500, 1000, 5000, 10000, 15000, 20000`; both the packet's stronger criterion and the exact weaker one are decided at every `L` and agree); item 4 **PASS** (exchangeability R-O7WD-2, Theorem QT R-O7BE-1--4, the `z_S` bracket R-O7OR-2, the mw profile R-O7MW-1--6 and the union bound R-O7UO-1--7 are used at their repaired scopes; the withdrawn Bernstein-to-`M` step, Corollary W4, the `(Orth)` refutation, Theorem Q and Corollary M0-7 are not reintroduced); item 5 **PASS** (six failed approaches recorded and used in no proof); item 6 **PASS** (O7 OPEN, E27 label kept, milestone 2 not claimed, exactly `epsilon = 1/20`, no axiom/sorry/admit); item 7 **PASS** (counts pinned, every failure fatal, no text parsing, non-vacuous; 16 further mutations, 7 killed, 9 recorded survivors are statement-level weakenings or a vacuity); item 8 **PASS with repairs** (the pointer is labelled unaudited and upgrades no label; its counts `513/537` are stale - the branch tip prints `515/539` - and R-O7ML-2 narrows the even-`K_L` range sentence; this AUDIT-STATUS is added)>>

## 1. Item 1: the extended exact range for `(MinL)` -- PASS

**The exact statement.** With `M = min_{1<=j<=L-2} A(w_j)` and
`ell*_mid = u_g(w_1,7/8)`, `(MinL)` is `Pr_S[M >= ell*_mid] >= 1/8`.
The note's Theorem 1 is the imported audited union bound plus Cantelli:

```
Pr_S[M >= t] >= Pr_S[A(w_1) >= t] - (L-3) Pr_S[A(w_2) < t]      (R-O7UO-1--7)
Pr_S[A(w_1) >= t] >= 1 - 1/(1+s^2),  Pr_S[A(w_2) < t] <= 1/(1+s^2)
  => Pr_S[M >= t] >= 1 - (L-2)/(1+s^2),   s = sqrt(n)(phi_S(w_1)-t)/sd_S(w_1) .
```

Both hold for `t < phi_S(w_1)`: the first is Cantelli's lower tail for
`-A(w_1)`, the second its upper tail for `A(w_2)`, using exchangeability
(`phi_S(w_2) = phi_S(w_1)`, same variance, R-O7WD-2). I re-derived the
containment `{A(w_1) >= t} \ {M >= t} subset union_{2<=j<=L-2} {A(w_j) < t}`
directly (the minimiser cannot be `j = 1` when `A(w_1) >= t > M`), and the
count `L-3`. The conclusion `Pr_S[M >= ell*_mid] >= Pr_S[M >= t]` for
`t <= ell*_mid` is monotonicity in the threshold only.

**The exact criterion.** `1-(L-2)/(1+s^2) >= 1/8` is
`s^2 >= (8/7)(L-2)-1 = (8L-23)/7`; the verifier's sufficient form
`s^2 >= (8/7)(L-1)-1 = (8L-15)/7` is indeed stronger. My independent sweep
checks both, and the exact one is decided at every `L in [4,2024]` too, with
the same pass set, so no length is misclassified by the stronger form.

**Every moment used.** The certificate uses `n_L`; `E_S[F_{w_1}]`,
`E_g[F_{w_1}]`; `E_S[F_{w_1}^2]`, `E_g[F_{w_1}^2]` through `Var`;
and `E|F-EF|^3 <= 2 eta_L Var` (from `|F| <= eta_L`) for the Theorem QT
hypothesis `rho_g/(sigma_g^3 sqrt n) <= 2 eta_L/(sd_g sqrt n)`. I checked the
last step (`|F-EF| <= 2 eta_L` pointwise) and the list: no third moment, no
joint moment and no other window enters. The note's `rho_g <= 2 eta_L Var_g`
in Theorem 3's QT check is exactly this.

**Uniform in `L`.** None is proved, and the note says so in the Status, §0,
§5 and the ledger. `s_465 > 253` and `s_15000 ~ 13.06`, `s_20000 ~ 2.22`
against thresholds `sqrt((8/7)(L-1)-1)` are two regimes, not monotone.

## 2. Item 2: the exact obstruction at `L = 475` -- PASS with repair R-O7ML-1

The first failing length after `465` is `475` (my sweep agrees). At `475`,
`K_L = 19` is odd and `n = n_L`; my exact values:

```
phi_S(w_1)/eta_L = 0.0437450784267...      sd_S(F_{w_1})/eta_L = 0.20683348902...
phi_g(w_1)/eta_L = 0.0437454470108...      sd_g(F_{w_1})/eta_L = 0.20683427551...
Delta = phi_S - phi_g = -3.68584164e-7 eta_L   (NEGATIVE)
t_hi = phi_g - (6/5) sd_g/(isqrt(n)+1) = 0.0437454427... eta_L >= phi_S
s_hi = -101.2612... < 0,   required s^2 >= 3785/7  (sqrt = 23.2533...)
```

Every conclusion of Theorem 3 reproduces: the negative mean difference, the
failure of the Cantelli lower branch (`s <= 0`), the exact requirement. The
`Delta` bracket `[-3.6858417e-7,-3.6858416e-7] eta_L`, the two `sd`
brackets and the `3785/7` are correct. The one defect is the two `phi`
displays: the note wrote `0.43745078/0.43745079` and
`0.43745447/0.43745448`, `10` times the exact values (the companion
verifier's pins, `[0.043745078,0.043745079]` and
`[0.043745447,0.043745448]`, were already right). Repaired as R-O7ML-1.

## 3. Item 3: every exact computation -- PASS

**Packet verifier rerun.** `python3 docs/research/verify_506_x10_o7_minl2.py`
prints `OK (515 exact checks)` in 64 s and `--long` prints
`OK (539 exact checks)` in 114 s, matching the note's counts (the gap-map
pointer's `513/537` is stale, item 8).

**Independent recomputation.** [verify_506_x10_o7_minl2_audit.py](verify_506_x10_o7_minl2_audit.py)
uses a different route throughout: the coefficients by the binomial sum
`sum_j C(d,j) 59^j C(L-d,k-j) 19^(L-d-k+j)` from
`b_{i+1} = (b_i//19)(n-i)/(i+1)`, the window profiles by prefix sums over the
doubled truth, exact rational squared bounds
`s^2 = n(mS-t)^2/Var_S` instead of `isqrt` brackets, and the closed full sums
`1120^L`, `66140^{L-d} 3540^d`, `3902202^{L-d} 3482^d 59^d`. It is cross-checked
against direct polynomial expansion and the packet recurrence at `L = 2..80`,
against the exact read law `q_x` (all `4^L` reads) at `L = 2..6` for both
truths, and against the direct full sums at `L = 2..30`. It reproduces:

- the exact failing set of Theorem 2 (the nine small intervals and every odd
  `K_L` block `q = 19..79`), `1012` holding and `1009` failing lengths, no
  undecided length;
- the block law `holds <=> K_L even` on `[450,2024]` (`800` lengths) and the
  pass set as the displayed union of blocks;
- `sign(Delta) = (-1)^{K_L}` on `[377,2024]`, `220` failures from `25` to
  `376`, and no others;
- Theorem QT's hypothesis at every swept `L`;
- `s ~ 1202.178` at `L = 2000`, and the pins `s in (135.16062,135.16064)`,
  `(677.6395,677.6396)`, `(796.731,796.732)`, `(119.073,119.074)`,
  `(13.0573,13.0574)`, `(2.222608,2.222609)` at
  `500, 1000, 5000, 10000, 15000, 20000`, with the last reproducing
  `-s in [-2223/1000,-2222/1000]` (audited R-O7OR-2);
- at `465`, `s in (253,254)`, the Cantelli product `< 1/60000` and the union
  bound `> 99/100`.

The target verifier's own arithmetic was not reused; the two routes agree on
every displayed value except the R-O7ML-1 display.

## 4. Item 4: imports -- PASS

Every imported statement is used at its audited, repaired scope:

- middle-window exchangeability and `ell*_mid` well-definedness:
  [x10-o7-windows-506.md](x10-o7-windows-506.md) Lemma E1, R-O7WD-2 (the
  repaired proof from middle-permutation invariance of the truth's window
  multiset; my prefix-sum profiles use the same start-window distance);
- Theorem QT: [x10-o7-be-506.md](x10-o7-be-506.md), R-O7BE-1--4, with its
  hypothesis checked at this instance (R-O7UO-6's conservative form);
- the `z_S` bracket: [x10-o7-orthant-506.md](x10-o7-orthant-506.md) Theorem
  3, R-O7OR-2;
- the profile `P_d` and its recurrence:
  [x10-o7-mw-506.md](x10-o7-mw-506.md), R-O7MW-1--6 (my binomial route
  agrees with the recurrence);
- the union bound: [x10-o7-uniformorth-506.md](x10-o7-uniformorth-506.md)
  Theorem 1, R-O7UO-1--7;
- imported standard: Cantelli's inequality.

No claim removed by an earlier audit is reintroduced: the withdrawn
Bernstein-to-`M` step (R-O7WD-1), Corollary W4, the `(Orth)` refutation,
Theorem Q and Corollary M0-7 do not appear as premises; `(H-cov)` appears only
as a refuted route in §4.

## 5. Item 5: the failed approaches -- PASS

The ledger records six approaches and §4 of the parent route records them:
Bernstein on the average of the per-read minima (withdrawn, R-O7WD-1), the
two-coordinate Berry-Esseen route (R-O7BE2-1--4), the second-moment
`(H-cov)` route (Theorem HC, R-O7Q-1--7), the single-coordinate witness route
(Theorem D, R-O7MP-1--7), the pointwise-domination statistics (R-O7OR-1), and
assuming monotonicity of `s_L` in `L` (the sign flips with `K_L`, R-O7MW-1).
None is used in a proof or a verifier block.

## 6. Item 6: scope -- PASS

The note keeps O7 **OPEN** and E27's label unchanged in the Status, §0, §5,
§6 and the ledger; it claims no milestone completion, no general lower bound
and no uniform-in-`L` result; it uses exactly `epsilon = 1/20` and the #506
benchmark throughout (the channel `19/20`, `1/60`, `59/56` are this rate).
There is no Lean change on the branch, and an exact word search over my files
finds no `axiom`, `sorry` or `admit`.

## 7. Item 7: the verifier -- PASS (with recorded coverage limits)

**What is good.** The block counts are asserted (`A=6 B=420 C=14 D=17 E=9
F=44 H=5`, `G=24` with `--long`, total `515/539`); every failed `check` raises
`SystemExit`, so every block failure is fatal; the verifier reads no file and
has no substring test - all comparisons are exact `Fraction`/integer; and it
is non-vacuous overall (`[B]` the recurrence against direct expansion, `[C]`
the `465` pins, `[D]` the `475` obstruction, `[E]` the full sweep, `[F]/[G]`
the pins).

**Further mutations.** I applied 16 textual mutations to a copy of the packet
verifier and ran each one (full default mode), beyond its own four `[H]`
mutations:

| id | mutation | outcome |
|---|---|---|
| m01 | `K_L = L//25` -> `L//24` in `certificate` | KILLED `[C]` mS pin |
| m02 | `n = 4B^4(B+3)` -> `4B^4(B+2)` | KILLED `[C]` s_lo pin |
| m03 | channel denominator `60^d` -> `59^d` | KILLED `[C]` mS pin |
| m04 | `F2` extra factor `59` | KILLED `[B]` S2 |
| m05 | `t_hi` uses `sdG[1]` instead of `sdG[0]` | SURVIVED (weaker bracket) |
| m06 | `s_hi` uses `sdS[1]` instead of `sdS[0]` | SURVIVED (weaker bracket) |
| m07 | hold criterion `8L-15` -> `8L-16` | SURVIVED (weakened pin) |
| m08 | fail criterion `8L-15` -> `8L-16` | SURVIVED (weakened pin) |
| m09 | failing set `==` -> `subset` | SURVIVED (weakened pin) |
| m10 | pass count `1012` -> `1011` | KILLED `[E]` |
| m11 | last sign failure `376` -> `375` | KILLED `[E]` |
| m12 | `t_hi >= mS` -> `t_lo >= mS` | SURVIVED (still true here) |
| m13 | `Km = min(K,L)` -> `min(K+1,L)` | KILLED `[B]` S1 |
| m14 | tail weight `w1 *= 59` -> `*= 58` | KILLED `[B]` fast == slow |
| m15 | QT check uses `sdG[1]` | SURVIVED (weaker bracket) |
| m16 | block-law check replaced by `True` | SURVIVED (vacuity) |

So 7 killed and 9 survivors, all statement-level weakenings or a vacuity -
the same pattern recorded in earlier O7 audits. They are coverage limits, not
wrong claims: the exact constants they weaken are independently pinned by my
audit verifier (the `[450,2024]` block law, the counts, the `s` brackets and
the QT margin). Two further coverage notes: `[A]`'s `n` check compares `n`
with the same expression that defines it (a tautology), and `[D]` repeats
`s_hi < 0` as its last check. Neither affects a claim.

## 8. Item 8: the gap-map update -- PASS with repairs

The added O7 paragraph is labelled "(2026-12-22, `o7minl2` packet;
unaudited)" and upgrades no label: it states O7 remains **OPEN** and E27
keeps its label, and records the failing set, the block law, the `475`
obstruction, the pins and the open crossing. Three inaccuracies, repaired in
place: the verifier counts were `513/537` (the branch tip prints `515/539`;
the paragraph predates the last commit), and the sentence "the even-`K_L`
range ends in `(10000,15000)`" is the same unproved location claim as in the
note (R-O7ML-2). Everything else, including `s in (796,797)` and
`(119,120)`, the `15000`/`20000` values and the reproduced `z_S` bracket, is
accurate. The AUDIT-STATUS above is appended to the entry.

## Repairs (R-O7ML-n)

Applied in [x10-o7-minl2-506.md](x10-o7-minl2-506.md) §8 with a dated note
(R-O7ML-1) and inline (R-O7ML-2):

- **R-O7ML-1 (2026-12-22).** Theorem 3's two `phi` displays were `10` times
  too large; corrected to `[0.043745078,0.043745079]` and
  `[0.043745447,0.043745448]`. The `Delta` bracket and every conclusion were
  already correct.
- **R-O7ML-2 (2026-12-22).** "The even-`K_L` range ends in `(10000,15000)`"
  (Theorem 5, §5, the ledger and the gap-map pointer) is narrowed: the
  certificate holds at `10000` and fails at `15000`, and `[2025,9999]` was
  not swept, so the crossing's location is open.

## Branch and commit

`research/506-s50-o7minl2audit-20261222`, based on
`origin/research/506-s50-o7minl2-20261222` (`5b9bd0bc`) with
`origin/optimal-noisy` (`a873b406`) merged in; commits recorded in the
branch history. Not merged into `optimal-noisy` or `main` by this packet.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O7ML-1--R-O7ML-2** (theorems and every display independently reproduced by a different exact engine; the 10x `phi` display and the unproved even-`K_L` range sentence are repaired; the packet verifier is exact and fatal with recorded statement-level mutation survivors; O7 stays **OPEN**, E27 keeps its label, no uniform-in-`L` statement is proved, milestone 2 is not claimed)

# Independent audit of `x10-o7-windows-506.md` (#506, milestone 2, leaf O7, E27): FAIL as written, repairs R-O7WD-1--R-O7WD-7

Status: **audit review; independent.** Session 50, 2026-12-22, branch
`research/506-s50-o7windowsaudit-20261222`, based on
`origin/research/506-s50-o7windows-20261222` (`531a6f8d`) with
`origin/optimal-noisy` (`6dd93537`) merged. Exactly `epsilon = 1/20`; no
Lean. It audits [x10-o7-windows-506.md](x10-o7-windows-506.md)
(packet `o7windows`) against its companion verifier
[verify_506_x10_o7_windows.py](verify_506_x10_o7_windows.py), and the O7
pointer it added to [m2-gap-map-506.md](m2-gap-map-506.md).

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
`#506`, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

The audit was written from scratch against the setting of
[x10-o7-orthant-506.md](x10-o7-orthant-506.md) §0--§1 (repaired
R-O7OR-1--R-O7OR-6) and reads the earlier O7 notes in their repaired forms. It
shares no code with the packet verifier or with any other 506 verifier.
Independent audit verifier:
[verify_506_x10_o7_windows_audit.py](verify_506_x10_o7_windows_audit.py),
`OK (301 exact checks)` in about 4.5 minutes, 490 MB peak RSS, exact integers
and `Fraction`s only, no randomness, no floating point in any decision;
`--quick` gives `OK (264 exact checks)` at `L = 465` only.

## 0. Verdicts

| item | subject | verdict |
|---|---|---|
| 1 | The min-over-`L` comparison: exact statement and proof, or exact refutation | **FAIL** (R-O7WD-1) |
| 2 | The full `(L+2)`-coordinate orthant lower bound at band thresholds | **FAIL** (R-O7WD-1) |
| 3 | A uniform-in-`L` version, if claimed | **PASS** (not claimed) |
| 4 | Every exact computation: verifier rerun, independent recomputation | **PASS with repairs** (R-O7WD-4, R-O7WD-7) |
| 5 | Imports at their audited scopes, repaired form, nothing withdrawn reintroduced | **PASS with repairs** (R-O7WD-2) |
| 6 | Failed approaches recorded, not used | **PASS with repair** (R-O7WD-6) |
| 7 | Scope: O7 OPEN, E27 label, milestone 2 not claimed, `epsilon = 1/20`, no axiom/sorry/admit | **PASS** |
| 8 | The verifier: counts, fatality, exact parsing, non-vacuity, further mutations | **PASS with repairs** (R-O7WD-3, R-O7WD-5) |
| 9 | The gap-map update: accurate, labelled unaudited, no label upgraded | **FAIL with repair** (R-O7WD-1) |

AUDIT-STATUS: <<Independent audit `o7windowsaudit-20261222` (2026-12-22), [x10-o7-windows-506-review.md](x10-o7-windows-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_windows_audit.py](verify_506_x10_o7_windows_audit.py), `OK (301 exact checks)` (`OK (264 exact checks)` with `--quick`), no shared code): overall **FAIL as written** (R-O7WD-1--R-O7WD-7; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **FAIL** (R-O7WD-1: Theorem W3's middle containment is reversed - `(1/n) sum_i m(Y_i) <= M = min_j A(w_j)` pointwise, so Bernstein bounds the average of the minima from above and yields `Pr_S[M >= t] >= Pr_S[(1/n) sum_i m(Y_i) >= t]`, not an upper bound; exact instance at `L = 4` with reads `AACA`, `AAGC`: average of minima `-1/6962`, minimum of averages `29/3481`; the refutation is withdrawn and `(MinL)` stays OPEN); item 2 **FAIL** (R-O7WD-1: Corollary W4 and the refutation of `(Orth)` rest on W3; withdrawn, `(Orth)` stays OPEN); item 3 **PASS** (no uniform-in-`L` version is claimed and the note says so); item 4 **PASS with repairs** (every displayed exact value independently recomputed by a different method: the four min-moment rows, the four single-window rows, the exponent lower bounds `8.206253...e13` and `5.519212...e11`, the gaps `1.107607...e-1` / `5.416858...e-12` and the ratios `1.69875...e7` / `1.28466...e6` all reproduce; R-O7WD-4: `[D]` truncates without a certified tail, so the `sd_g(w_1)` entering `t` is not a rigorous bracket in the packet, though the audit's exact value confirms the QT margin); item 5 **PASS with repairs** (R-O7WD-2: Lemma E1's proof is invalid - rotating the truth does not act on the read coordinates, exact `q_g(AAAC) != q_g(AACA)` at `L = 4` - but the conclusion is reproved here from the invariance of the truth's window multiset under middle permutations, and verified finite for `L = 3..15`; every other import is at its audited repaired scope and no withdrawn claim is reintroduced); item 6 **PASS with repair** (R-O7WD-6: the two-coordinate bullet's final clause is narrowed); item 7 **PASS** (O7 OPEN, E27 label kept, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom/sorry/admit); item 8 **PASS with repairs** (counts pinned, every block failure fatal, no text parsing, non-vacuous; 18 further mutations, 11 killed and 7 survivors, every survivor explained, two of them killed at the full scope; R-O7WD-5: the `1/sqrt(2 pi)` bracket took its lower bound from the wrong side of the `pi` bracket and is repaired; R-O7WD-3: `[B]` does not test the per-read min identity it advertises); item 9 **FAIL with repair** (the O7 pointer's central "refuted" claim is wrong, R-O7WD-1; it is labelled unaudited and upgrades no label, and this AUDIT-STATUS is added)>>

The decisive finding is item 1. The note's Theorem W3 bounds from above the
probability that the **average of the per-read minima** exceeds `t`, while
the object it needs is the probability that the **minimum of the window
averages** exceeds `t`. These are not the same, and they go in opposite
directions: the average of the minima is always the smaller one. The rest of
the note (the per-read reduction, the exact moments, the exponent
arithmetic) is correct and is reproduced independently; the headline
conclusion is not established.

## 1. Item 1: the min-over-`L` comparison -- FAIL (R-O7WD-1)

**The exact statement.** With `T(g) = {A^L} u {w_j : 0 <= j <= L-1} u {B}`,
`A(w) = (1/n) sum_i F_w(Y_i)`, `M = min_{1 <= j <= L-2} A(w_j)`,
`ell*_w = u_g(w,7/8)` and `ell*_mid = ell*_{w_1}`, the comparison is

```
(MinL)   Pr_S[ M >= ell*_mid ] >= 1/8 ,
```

i.e. the joint lower bound over the `L-2` middle windows at the band
thresholds (the middle factor of `(Orth)`).

**What the note establishes.** Theorem W1, `m(Y) := min_{1<=j<=L-2}
F_{w_j}(Y) = min_{d in D(Y)} f(k(Y,A^L)+d)` and `M >= (1/n) sum_i m(Y_i)`, is
correct and is verified here exhaustively for `L = 4..6` against the direct
`min_j F_{w_j}(Y)` (the packet's own `[B]` does not test this, R-O7WD-3).
Theorem W2's four moment rows are correct (Section 4 below). The note's
`t = phi_g(w_1) - (6/5) sd_g(F_{w_1})/isqrt(n_L)` satisfies `t <= ell*_mid`
by Theorem QT of [x10-o7-be-506.md](x10-o7-be-506.md) (R-O7BE-1--4), whose
hypothesis holds here with margin about `0.0099` (Section 4).

**The exact refutation of the claimed refutation.** Write
`avg m = (1/n) sum_i m(Y_i)`. For every realisation, each `m(Y_i)` is at
most `F_{w_j}(Y_i)` for every middle `j`, so `avg m <= A(w_j)` for every `j`
and

```
avg m  <=  M = min_j A(w_j) ,      hence
{ avg m >= t }  subset of  { M >= t } ,      Pr_S[M >= t] >= Pr_S[avg m >= t] .
```

The note's chain has `Pr_S[M >= t] <= Pr_S[avg m >= t]`, the reverse
inequality. Bernstein's inequality can bound the right-hand term from above;
nothing in the note bounds the left-hand term.

An exact instance inside the pair's read support, `L = 4`, `n = 2`, reads
`Y_1 = AACA` and `Y_2 = AAGC` (every read has positive mass): the per-window
values `F` are `(1/59, 0)` for `Y_1` and `(-1/3481, 1/59)` for `Y_2`, so

```
avg m = (min(1/59,0) + min(-1/3481,1/59))/2 = -1/6962 = -0.00014363... ,
M     = min((1/59-1/3481)/2, (0+1/59)/2)   = 29/3481 = 0.00833093... .
```

At `t = 1/1000` we have `M >= t` and `avg m < t`: the containment claimed by
Theorem W3 fails at this instance. (The packet's own `[G]` mutation `m5`
already uses `E[m] <= E[F_{w_1}]`, the same monotonicity, without drawing the
consequence.)

**Is it a genuine comparison, not the vacuous union bound?** It is not a
union bound: the packet does aim at a joint bound via one statistic. But the
statistic is a lower bound of `M`, so the resulting comparison is in the
wrong direction and gives no joint upper bound. `(MinL)` stays **OPEN**; no
exact refutation of it exists in the packet. The exact remaining obstruction
is precisely the missing upper bound on `Pr_S[M >= t]`.

## 2. Item 2: the full `(L+2)`-coordinate orthant -- FAIL (R-O7WD-1)

The exact statement is

```
(Orth)   Pr_S[ A >= ell* ] >= 1/8 ,   ell*_w = u_g(w,7/8) .
```

The containment `{A >= ell*} subset {M >= ell*_mid}` is correct (it needs
`ell*_{w_j} >= ell*_mid` for every middle `j`, which is Lemma E1, repaired
R-O7WD-2). The refutation of `(Orth)` then cites Theorem W3, which is
withdrawn (R-O7WD-1). Hence no refutation of `(Orth)` is established either,
and `(Orth)` stays **OPEN** at both lengths.

Independent evidence points away from a refutation: the audited berry packet
[x10-o7-berry-506.md](x10-o7-berry-506.md) brackets the joint `S`-mass of the
two binding coordinates `(B, A^L)` at `ell*` from below by `0.9717` at
`L = 20000` (Theorem 4 there, audited R-O7BE2-1--4). That does not include
the middle coordinates, but it shows the fixed vector `ell*` is not a point
where the lower-orthant mass collapses.

## 3. Item 3: a uniform-in-`L` version -- PASS

The note claims none: "No uniform-in-`L` version of Theorem W3 or of
`(MinL)`/`(Orth)` is proved: the exact moments are computed at two lengths
only". The two lengths `465, 20000` are pinned instances, and the inert
statement is not used to conclude anything for other `L`. PASS.

## 4. Item 4: the exact computations -- PASS with repairs

**Packet verifier rerun.** `python3 docs/research/verify_506_x10_o7_windows.py`
prints `OK (101 exact checks)` in 76 s at 203 MB peak RSS (the note said about
72 s under 200 MB; R-O7WD-7). The block counts are exactly
`A=23 B=14 C=12 D=11 E=17 F=14 G=10`, as displayed.

**Independent recomputation.** I wrote a different engine: for each start
type I form the exact generating polynomial of `k` in integer arithmetic and
split every moment at `k = K_L + 3`, where the per-read minimum is a fixed
geometric sequence on each parity class. The tail is then the closed form
`sum_{k>=K+3,k=p} P[k] 59^{-k} = (1/2)[P(1/59) - pre + (-1)^p (P(-1/59) - pre')]`,
so only the coefficients of degree `<= K_L + 2` are needed and **no
truncation remains**. The method is validated against full read enumeration
at `L = 4..6` for both truths (`E[m]`, `E[m^2]` exactly equal) and against
full-degree coefficient sums for every mask and every delta set at `L = 4,5`.

Exact values (all confirmed against the note's displayed digits):

| truth | `L` | `E[m]/eta_L` | `E[m^2]/eta_L^2` | `sd(m)/eta_L` |
|---|---|---|---|---|
| `S` | 465 | `-0.148683504181` | `0.148640177641` | `0.355715326104` |
| `g` | 465 | `-0.148683267517` | `0.148639942509` | `0.355715094520` |
| `S` | 20000 | `-7.29637827296e-12` | `7.29391485304e-12` | `2.70072487547e-6` |
| `g` | 20000 | `-7.29638675343e-12` | `7.29392333072e-12` | `2.70072644499e-6` |

Single-window values at `w_1 = A C A^{L-2}`:

| truth | `L` | `phi_x(w_1)/eta_L` | `sd_x(F_{w_1})/eta_L` |
|---|---|---|---|
| `S` | 465 | `-0.0379218540739` | `0.193221358693` |
| `g` | 465 | `-0.0379227478800` | `0.193223492997` |
| `S` | 20000 | `-1.87951458920e-12` | `1.38580213492e-6` |
| `g` | 20000 | `-1.87951680172e-12` | `1.38580295039e-6` |

The `L = 20000` values lie in the audited orthant brackets
`[-1.879520, -1.879510]e-12` (mean, both truths) and
`[1.385802, 1.385803]e-6` (sd, both truths).

The note's §3 constants also reproduce: `t - mu_S >= 0.110760752051 eta_L`
at `465` and `>= 5.41685887490e-12 eta_L` at `20000`; the Bernstein lower
bounds are `8.20625306796e13` and `5.51921220771e11` (so "at least
`8.2062e13`" and "at least `5.5192e11`" hold); the gap is `1.69875607e7` and
`1.28466267e6` standard deviations of the average. Every one of these is an
exponent for the **average of the minima** (R-O7WD-1).

**R-O7WD-4.** `[D]` sums the single-window series only up to `Kcut` and
bounds no tail (unlike `[E]`), so the `sd_g(w_1)` that enters `t` is not a
rigorous bracket in the packet. The exact values above confirm it a
posteriori; the QT hypothesis is far from tight, so no decision changes.

## 5. Item 5: the imports -- PASS with repairs

Every imported statement is used at its audited, repaired scope:

- mw's shift identities `delta_j = 1[Y_j=A]-1[Y_j=C] in {-1,0,1}` for
  middle windows ([x10-o7-mw-506.md](x10-o7-mw-506.md), R-O7MW-1--6): used in
  Theorem W1, correct. The "three-value mean structure" is cited but not
  used.
- sparse Lemma 3 (box normal form, quantile form, R-O7SP-9/10) and m0pair
  Lemma 1 (inert upper side, R-O7MP-7): cited as setting; not used in any
  proof here. Not a defect, but the citation is heavier than the use.
- be Theorem QT ([x10-o7-be-506.md](x10-o7-be-506.md), R-O7BE-1--4): used
  for `t <= ell*_mid`; the hypothesis is checked in the verifier.
- the reverse Berry-Esseen quantile bound (orthant R-O7OR-3): checked in
  `[F]` and used by the berry note, not by Theorem W3.
- m0pair Theorem D, orthant Theorem 3 and quant Theorem HC: cited in §4
  (failed approaches) only.

No claim withdrawn by an earlier audit is reintroduced: Theorem Q appears
only as "refuted in general, open at the pair", and Corollary M0-7 is not
mentioned. The only import-level defect is Lemma E1 itself:

**R-O7WD-2.** Lemma E1 says that rotating the truth "maps `w_j` to
`w_{j+1}`". Rotating the truth leaves the read law unchanged, but the read is
a **linear** length-`L` window of the circular truth, so a cyclic shift of the
read coordinates is not a symmetry: at `L = 4`, `q_g(AAAC) = 365693/7200000`
while `q_g(AACA) = 1961047/21600000` (exact, both truths checked). The
conclusion is nevertheless true, and the audit reproves it: every length-`L`
window of `g_L` is `A^{L-2}` in its middle, so the window multiset
`{A^L x 13} u {w_j x 2 : middle} u {w_0, w_{L-1}} u {B}` is invariant under
every permutation of the middle positions (and the endpoint swap); the read
law is a mixture of the windows, so it is invariant too; and
`F_{w_j}(pi Y) = F_{w_{pi^{-1}(j)}}(Y)`. The middle permutations act
transitively. The same argument applies to `S_L` (its multiset is invariant
under all permutations). The equality of the middle means is verified
finite for `L = 3..15` for both truths.

## 6. Item 6: the failed approaches -- PASS with repair

Section 4 records the union bound, the pointwise-domination statistic, the
`(H-cov)` route, the single-coordinate route, the two-coordinate Berry-Esseen
orthant and Theorem Q. None of them is used in a proof. One clause overclaims:

**R-O7WD-6.** The two-coordinate bullet ends "the binding pair is above
`1/8`, the middle block is not". The second half is the withdrawn claim; the
middle block's joint mass is not computed.

## 7. Item 7: scope -- PASS

The note's Status keeps O7 **OPEN**, E27's label unchanged, milestone 2 not
claimed, exactly `epsilon = 1/20`; there is no Lean change on the branch
(only `docs/research` files), so no axiom, `sorry` or `admit` can have been
introduced. No other noise rate is considered.

## 8. Item 8: the verifier -- PASS with repairs

The verifier reruns `OK (101 exact checks)` (76 s, 203 MB). Every block count
is pinned; every failed check raises `SystemExit`, so every block failure is
fatal; there is no text parsing at all (no substring test); and it is not
vacuous: `[B]` is an exhaustive enumeration, `[C]` compares the recurrence
with a direct expansion, `[D]/[E]` pin exact values, `[F]` checks the QT and
reverse-BE side conditions with rational `Phi` bounds, and `[G]` kills real
mutations.

**Further mutations.** I ran 18 mutations of the packet verifier (beyond its
own eight `[G]` mutations), in `--quick` mode; two of the survivors were rerun
at the full scope. Outcome: **11 killed, 7 survivors, all explained.**

| mutation | quick | full | explanation |
|---|---|---|---|
| `mval` min -> max | killed | | `[E]` mean bracket fails |
| tail sign flipped | killed | | inexact-division assertion |
| delta set drops `O` | killed | | `[B]` enumeration changes |
| `f` exponent `K+1-k -> K-k` | killed | | inexact-division assertion |
| single-window base `59 -> 1` | survived | killed | no `[D]` pin at `465`; the `20000` pin catches it |
| `sd_hi -> sd_lo` in `t_lo` | survived | | invalid lower bound, but larger, so every inequality passes |
| sign of the `6/5` threshold | survived | | the QT check is not tied to the `z` used in `t_lo` |
| `mu_hi` `E1hi -> E1lo` | survived | | `E1lo` is not an upper bound of `mu`; the gap only grows |
| `var_hi` `E2hi -> E2lo` | survived | | the denominator only shrinks |
| `n_L` `B^4 -> B^3` | killed | | `[A]` and the exponent pins |
| `eta` exponent `K+1 -> K` | killed | | `[A]` eta pin at `20000` |
| Chernoff tail -> 0 | killed | | `[G]` m6 |
| Chernoff tail drops `mu` | killed | | `[E]` tail check |
| tighten middle mean pin | survived | killed | the pin is checked only at `20000` |
| `Phi` lower bracket -> 1 | killed | | `[F]` `Phi(0) = 1/2` |
| tighten the `465` exponent pin to `8.3e13` | killed | | exact exponent `8.2062...e13` |
| `isq -> isq+1` | survived | | still a valid, weaker bound |
| QT check at `z = 1/2` | killed | | `Phi(1/2) < 7/8` |

The survivors are all statement-level weakenings that the verifier cannot
see: it never tests the direction of an interval bracket, never ties the QT
`z` to the threshold, and has no pin at `L = 465` for `[D]`. Two further
observations:

- **R-O7WD-3.** The `[B]` docstring says the per-read min identity is
  tested; the block's brute force computes `min_{d in D} f(k+d)` on both
  sides, so only the moment engine is tested. The identity itself is correct
  (checked directly by the audit verifier).
- **R-O7WD-5.** `inv_sqrt_2pi_bracket` took `lo` from `sqrt_bracket(106/666)`,
  which is the `pi_lo` side; the correct lower bound is
  `sqrt_bracket(113/710)[0]`. The returned value happened to be valid, but
  for the wrong reason. Repaired in the packet verifier; the count stays
  `101`.

Finally, `[A]`'s `n_L` check compares `n_of(L)` with the same expression that
defines it (a tautology); the real pin is at `20000`, skipped under
`--quick`.

## 9. Item 9: the gap-map update -- FAIL with repair

The added O7 paragraph is labelled "unaudited" and upgrades no label, and it
is accurate on the parts it repeats from the note (moments, exchangeability,
exponent pins). Its central claim - "So the min-over-`L` comparison and the
full `(L+2)`-coordinate orthant lower bound `Pr_S[A >= ell*] >= 1/8` are
**refuted** at both lengths (the middle-window joint failure is essentially
certain, not merely beyond the union bound)" - is wrong (R-O7WD-1), as is
"the `g` rows differ in the last pinned digit" (they differ in the
second-to-last: `-1.486835` vs `-1.486833`, `-7.296378` vs `-7.296387`). The
AUDIT-STATUS added below the paragraph records the withdrawal; O7 remains
**OPEN** and E27 keeps its label.

## Repairs (R-O7WD-n)

Applied in [x10-o7-windows-506.md](x10-o7-windows-506.md) §7 and to its
verifier:

- **R-O7WD-1 (2026-12-22).** Theorem W3's step `Pr_S[M >= t] <=
  Pr_S[avg m >= t]` is false (`avg m <= M`); Theorem W3's `M` form,
  Corollary W4, and every "refuted" claim for `(MinL)`/`(Orth)` are
  withdrawn. `(MinL)` and `(Orth)` stay OPEN.
- **R-O7WD-2 (2026-12-22).** Lemma E1's proof is replaced (the truth
  rotation is not a read symmetry; exact `L = 4` counterexample); the
  conclusion is reproved from middle-permutation invariance of the window
  multiset and verified finite for `L = 3..15`.
- **R-O7WD-3 (2026-12-22).** `[B]`'s advertised per-read min identity is not
  tested by the packet verifier; recorded, the identity is correct.
- **R-O7WD-4 (2026-12-22).** `[D]`'s single-window moments are truncated
  without a certified tail; the exact values are recomputed in the audit.
- **R-O7WD-5 (2026-12-22).** `inv_sqrt_2pi_bracket` repaired to the correct
  sides of the `pi` bracket (no count change).
- **R-O7WD-6 (2026-12-22).** The two-coordinate bullet of §4 is narrowed.
- **R-O7WD-7 (2026-12-22).** The verifier's memory pin is raised to about
  205 MB (203 MB measured) and the runtime is stated as measured.


## Branch and commit

`research/506-s50-o7windowsaudit-20261222`, based on
`origin/research/506-s50-o7windows-20261222` (`531a6f8d`) with
`origin/optimal-noisy` (`6dd93537`) merged; commits recorded in the branch
history. Not merged into `optimal-noisy` or `main` by this packet.

Overall for merge into `optimal-noisy`: **FAIL as written; PASS with repairs after R-O7WD-1--R-O7WD-7 (the refutation is withdrawn, `(MinL)`/`(Orth)` stay OPEN, O7 remains OPEN)**

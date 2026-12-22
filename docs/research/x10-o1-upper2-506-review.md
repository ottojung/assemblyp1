# Independent audit of the O1 upper-end packet (#506, milestone 2, leaf O1, `X7'` on `R3`, gap-map entry E10)

Status: **independent audit; PASS with repairs R-O1UP-1-R-O1UP-6, applied on
this branch to [x10-o1-upper2-506.md](x10-o1-upper2-506.md) and to the `O1`
paragraph of [m2-gap-map-506.md](m2-gap-map-506.md); no Lean; no manuscript
change.** Session 50, 2026-12-22, branch
`research/506-s50-o1upper2audit-20261222`, based on
`origin/research/506-s50-o1upper2-20261222` at `288133b9` with
`origin/optimal-noisy` (`6dd93537`) merged first (already an ancestor).
Exactly `epsilon = 1/20` symmetric substitution; no other noise rate.
Milestone 2 is **not** claimed, no general lower bound is proved, and leaf
O1 stays **OPEN** on `Res400`.

Audited target: [x10-o1-upper2-506.md](x10-o1-upper2-506.md) with its exact
verifier [verify_506_x10_o1_upper2.py](verify_506_x10_o1_upper2.py), and the
`O1` paragraph it added to [m2-gap-map-506.md](m2-gap-map-506.md).

Inputs read at their audited scope (only repaired forms are used, and every
earlier repair stays in force): the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the `O1`
and `E10` entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all
`AUDIT-STATUS` paragraphs;
[x10-o1-struct-506.md](x10-o1-struct-506.md) with
[x10-o1-struct-506-review.md](x10-o1-struct-506-review.md) (R-O1ST-1-R-O1ST-8);
[x10-o1-jointw-506.md](x10-o1-jointw-506.md) with
[x10-o1-jointw-506-review.md](x10-o1-jointw-506-review.md) (R-O1JW-1-R-O1JW-7);
[x10-o1-span3-506.md](x10-o1-span3-506.md) with
[x10-o1-span3-506-review.md](x10-o1-span3-506-review.md) (R-O1SP-1-R-O1SP-3);
[x10-o1-band-506.md](x10-o1-band-506.md) with
[x10-o1-band-506-review.md](x10-o1-band-506-review.md) (R-O1B-1-R-O1B-7);
[x10-o1-tb2-506.md](x10-o1-tb2-506.md) with
[x10-o1-tb2-506-review.md](x10-o1-tb2-506-review.md) (R-O1TB2-1-R-O1TB2-5);
[x10-o1-pair-506.md](x10-o1-pair-506.md) with
[x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) (R-O1P-1-R-O1P-3);
[x10-o1-rig2-506.md](x10-o1-rig2-506.md) with
[x10-o1-rig2-506-review.md](x10-o1-rig2-506-review.md) (R-O1R2-1-R-O1R2-3);
and the earlier `O1` notes with their reviews.

Independent verifier written for this audit (no code reuse):
[verify_506_x10_o1_upper2_audit.py](verify_506_x10_o1_upper2_audit.py)
(standard library only; exact integers and `Fraction`s; no floating point in
any decision; `601` checks with a pinned total that is asserted at the end;
every block failure fatal; about `1.5` min and `17` MB peak RSS). It rebuilds
the channel and its inverse from the model, computes the kernels from them,
carries the last-coordinate kernel as an exact affine/quadratic function of
`beta`, re-implements the support-sum second moment over read windows,
re-derives the family identity and its numerator bound on several
instances, repeats the padded chain bound and the coincidence count, runs
every crossover by its own binary search, checks the monotone bounds, and
runs `25` mutations of the packet verifier on copies.

## 0. Verdicts

| # | Packet item | Audit verdict |
|---|---|---|
| 1 | The centered-weight upper-end statement: exact range, constants, proof | **PASS with repairs** R-O1UP-1 (the sum of the four numerators is `>=`, not `=`), R-O1UP-2 (`(3.3)` needs `beta >= 411/784`, not `29/56`), R-O1UP-3 (the `c(d) <= 1` step is false at an interior `t`), R-O1UP-6 (the bit count) |
| 2 | Certified upper end, no gap to the lower part, exact crossovers | **PASS with repair** R-O1UP-5 (the binding-row argument needs the `mu^{r0}` factor); the partition and every crossover are exact |
| 3 | `TB cap C_506` or the two-petal fronts, if reached | **PASS** (not reached: both stay **OPEN**, no claim is made) |
| 4 | Every exact computation: rerun, recompute independently | **PASS** (packet verifier green at `511`; every pin reproduced by the independent verifier) |
| 5 | Imports at their audited scope, repaired form, no removed claim reintroduced | **PASS** (`r0 <= L-1` unused and OPEN, R-O1P-1; `r0 in [4,L]` only for triple-balanced; full-span `r0 = 3` not reused) |
| 6 | Failed approaches recorded, not used | **PASS** |
| 7 | Scope: O1 OPEN, no leaf upgraded, milestone 2 not complete, `epsilon = 1/20`, no axiom/sorry/admit | **PASS** |
| 8 | The verifier: pinned counts, fatal blocks, exact parsing, non-vacuous, 10+ further mutations | **PASS with caveats** (`25` mutations: `17` caught, `8` survivors, all weakenings, equivalents, or the labelled weaker check; see Sec. 8) |
| 9 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair** R-O1UP-7 (`508` is corrected to the pinned `511`); an `AUDIT-STATUS` is appended and `E10` stays `LABEL: OPEN` |

The honest summary: the new mathematics is correct after the repairs. The
per-shift chain bound is a genuine refinement of the centered bound
(`mu^r Phi` with `Phi` exact at `q = 1`), the family identity at a free
offset is exact algebra, the padded chain bound holds, the upper half of the
band is decided for every `L >= 400`, and the lower half is certified up to
the exact crossover `L* = 9008603253` at `C_eff = C'`, with the exact
ceiling `9008603255.54...` of the method. The defects are local: two
displayed statements are stronger than what is proved, one kernel bound has
too weak a `beta` threshold, one counting sentence is false in a case the
applications do not use, and two proof sentences need the right comparison
quantity. Nothing is upgraded: `J* = TB` is not proved, `TB cap C_506`,
`r0 <= L-1` (R-O1P-1), the shared-one exclusion and length rigidity stay
**OPEN**, `ENTRY E10` stays `LABEL: OPEN`, and `O1` stays **OPEN** on
`Res400`.

## 1. The centered-weight upper end (item 1) -- PASS with repairs R-O1UP-1, R-O1UP-2, R-O1UP-3, R-O1UP-6

**What is claimed.** Lemma 2.1 bounds the per-shift second moment by
`mu^r Phi(A,q)`, `Phi = (1/q^2) sum_{|d|<=q-1} (q-|d|) rho^{r-s(d)}`,
`s(d) = |A cap (A+d)|`, `rho = (9/16)/mu = 196/215`; Corollaries 2.2-2.3 give
the uniform forms and `Phi(A,1) = 1`; Lemma 3.1 gives the family identity at
a free offset and the numerator bound; Lemma 3.2 gives the last-coordinate
kernels; Lemma 3.3 gives the padded chain bound; Theorems 4.1-4.3 and 5.1
give the certificate, the two halves of the band and the ceiling.

**What the audit finds.** Lemma 2.1 is re-derived line by line and is
correct: for a placement pair with shift `d` the shared read positions are
exactly `j + (A cap (A+d))`, the shared factor is `G_2` with `|G_2| <= mu`,
the `2(r-s(d))` single positions carry `|G_1| <= 3/4`, so the pair product is
at most `mu^r rho^{r-s(d)}`, and averaging over the `q^2` pairs gives `Phi`.
Corollary 2.2 is correct (`A cap (A+d) != A` for `d != 0`, and
`s(d) = 0` for `|d| >= r`); Corollary 2.3 is exact (`q = 1` has only
`d = 0`, `s(0) = r`); the equality word of Remark 2.4 is exact (the constant
word attains every per-position bound). Lemma 3.1 is exact algebra: expanding
`v_a = delta - (1/4)1` and summing `u_c` over the four letters gives
`(1-4 beta) <E, tensor v ⊗ 1>`, and balance below `r0` kills every proper
subset. The padded chain bound (Lemma 3.3) is correct in its two
applications. The defects found are the following.

* **R-O1UP-1 (the sum of the four numerators).** The displayed first half of
  (3.2) was an equality, `sum_c N_{v^(c)} = (4 beta-1) N_phi'`. The proof
  gives only `>=` (the four signed terms sum to `(1-4 beta)(+- N_phi')`, so
  the sum of absolute values is at least the absolute value of the sum), and
  the equality is false in general. Explicit counterexample, pinned in the
  independent verifier `[C]`: `S = 000`, `C = 01`, `L = 2`, `A' = (0,)`,
  `phi' = (0,)`, `beta = 1`, `t = 1`: the four numerator values are
  `9/4, 21/4, 3, 3` with sum `27/2`, while `(4 beta-1) N_phi' = 9`. The
  pigeonhole bound `max_c >= (4 beta-1) N_phi'/4`, the only part used, is
  correct. The display is repaired to `>=`.
* **R-O1UP-2 (the `beta` threshold of (3.3)).** Lemma 3.2 claimed
  `|G_2^{u_c,v_a}(x)| <= 3 beta/4 + 57/3136` for `beta >= 29/56`. At
  `beta = 29/56` the case `x = c = phi` gives `1305/3136`, larger than
  `1275/3136 = 3 beta/4 + 57/3136`; the exact threshold is
  `beta >= 411/784` (equality there). The hypothesis of (3.3)-(3.4) is
  narrowed to `411/784`; (3.5) keeps `29/56`. Every application has
  `beta = L >= 400`. The second and third case values in the proof are
  correct but their labels are interchanged (the maximum is at
  `x = c != phi`); the note now says so.
* **R-O1UP-3 (the coincidence count in Lemma 3.3).** The proof said at most
  one last-coordinate coincidence occurs because "if `t+d in A'` then
  `d < 0`, if `t-d in A'` then `d > 0`". That is false when `t` lies inside
  the span of `A'`: `A' = (0,2)`, `t = 1`, `d = 1` has both `t-d = 0` and
  `t+d = 2` in `A'`, so `c(d) = 2`, and the written step
  `(1+x)^c <= (1+x)` fails at `c = 2`. The proof is repaired by the exact
  case distinction: `c = 2` forces `s'(d) <= r0-2` (if `s' = r0-1` then
  `I = A' cap (A'+d)` is `d`-invariant, and then `t-d` and `t` would be the
  unique leaving/entering elements, contradicting `t not in A'`), and
  `rho (1+x) <= 1` for `beta >= 29/56`, so the claimed bound holds. The two
  applications are untouched: Theorem 4.1 has `t = L-q > span A'`, and
  Theorem 4.2 has `q_B = 1`, where only `d = 0` occurs.
* **R-O1UP-6 (word size).** Remark 4.1a said "a product of `r0+1 <= L`
  factors, hence `O(L)` bits". That inference would be `O(L log L)` if every
  factor were `O(log L)`-bit. The count is `O(L)` because only the last
  coordinate carries a `1-L` or `-L` entry; the sum over `n` reads is
  `O(L + log n)` bits, and on `R3` (`L = O(log n)`, R-O1JP-3) it is `O(1)`
  words. The sentence is corrected; the conclusion stands.

## 2. The certified upper end and the join with the lower part (item 2) -- PASS with repair R-O1UP-5

**What is claimed.** Theorem 4.2: every `TB` truth with `17 <= r0 <= L-2` and
`L < 2(r0+1)` is in `J*` for every `L >= 400`. Theorem 4.3: for
`L >= 2(r0+1)` (so `q = floor(L/(r0+1)) >= 2`) and `q < q_A`, `S in J*` for
`400 <= L <= 9008603215` (proved), with the exact certificate at
`L* = 9008603253`.

**What the audit finds.** The partition is exact and has no gap: for `L`
even the lower range is `17 <= r0 <= L/2-1` and the upper `L/2 <= r0 <= L-2`;
for `L` odd they are `17 <= r0 <= (L-3)/2` and `(L-1)/2 <= r0 <= L-2`. So for
every `L <= L*` every `r0 in [17, L-2]` is covered. The crossovers are
recomputed independently and every one reproduces:

* `L* = 9008603253`: certificate true at `L*` (ratio prefix
  `1.000000000030`), false at `L*+1` (`0.999999999919`), and the exact
  binary search on the monotone range `[10^5, 10^12]` returns `L*`;
* coarse rigorous bound `9008603215` (`LB(400) >= UB3(400)`, derivative
  comparison at `94914`, every row `[400, 94914]`, then binary search);
* ceiling floor `9008603255` (`C'/(560 mu^17 rho) = 9008603255.541166...`),
  `L* < ceiling`, `ceiling - L* < 3`;
* centered base `8212494130` (`8212494130.632...`), placement-only
  `8592147143` (`8592147143.97...`), `beta = 1024` gives `9003991963`,
  `beta = L/4` gives `9008603251`, `beta = L` gives `L*`;
* `D'(L) = 18, 27, 42, 56` at `L = 10^10, 10^12, 10^15, 10^18`, and
  `D'(10^10) > 17` (the `r0 = 17` row fails there);
* the upper-half bound: `560*400*mu^200 < C'`, `560*401*mu^200 < C'`, and
  `(402/400) mu < 1`, so `L mu^{floor(L/2)}` is maximized at `400` or `401`.

**R-O1UP-5 (binding row).** The proof of Theorem 4.3 argued "the bracket
increases with `r0` ... so `r0 = 17` is the binding row". The bracket does
increase with `r0`, but that alone would make the larger `r0` harder. The
right side of (4.1) is `mu^{r0}` times the bracket, and it decreases:
`mu * M < rho L^2 (1+x)` for `L >= 400`, so
`mu^{r0+1} bracket(r0+1) <= mu^{r0+1} M < mu^{r0} rho L^2 (1+x)
<= mu^{r0} bracket(r0)`. The sentence is corrected; the conclusion is
unchanged (and independently checked at `L = 400, 401, 1000, 10^5,
9008603215, L*`).

## 3. `TB cap C_506` and the two-petal fronts (item 3) -- PASS

Not reached. The note's verdict row 10 and Sec. 6 leave `TB cap C_506`
neither empty nor nonempty, and the two-petal fronts (`r0 = 4` for every
triple-balanced truth, length rigidity) are named only as recommended next
work. The gap-map paragraph repeats "neither shown empty nor nonempty". No
claim is made and nothing is upgraded.

## 4. Exact computations (item 4) -- PASS

The packet verifier reruns green: `511 exact checks`, `OK`, about `3.7` s
(the note says about `9` s; the gap map said `508` checks, R-O1UP-7). The
independent verifier reproduces every pinned computation of the note with
its own code: the centered kernel values and `mu`, `Phi` and `s(d)` on the
pinned instances, the second-moment pins, the equality word, the family
identity and the numerator values (including the mixed-sign instance), the
padded direct second moments, the diagonal product `mu^r M`, all crossovers,
the `D'(L)` rows, the ratio prefixes, and the ceiling. No pin disagreed.

## 5. Imports (item 5) -- PASS

Every import of the table is used at its audited scope, in repaired form:

* centered kernels, isolation and the centered chain bound: `tb2` Lemmas
  2.1-2.3 (R-O1TB2-1-R-O1TB2-5 do not touch these statements; `mu` is the
  exact maximum and `mu < V`);
* padding: `band` Theorem 2.3 and Lemmas 2.1-2.2 with R-O1B-1 (the Theorem
  2.3 statement now carries `span A <= L-2`) and R-O1B-2 (`beta >= 29/56`
  for `M(beta)`). The note's own Lemma 3.3 handles the span-`L-1` case by
  choosing a free offset, so R-O1B-1's excluded case is covered here by a
  different (and proved) route;
* joint arm and `J*`: `jp` Definition 5.2, Theorems 4.1-4.2, 5.3 and 6.1
  with R-O1JP-3 (the bit accounting, addressed by Remark 4.1a and R-O1UP-6),
  R-O1JP-4 (the `TB` qualifier), R-O1JP-5 (numbering) and R-O1JP-7
  (cross-reference); the constants `52500 C_eff`, `105000 C_eff`,
  `560 L/C_eff` are the audited ones;
* branch constants: `C' = 1252698796` is the audited branch constant
  (recorded in the gap map and the plan; it originates in
  [x7-residual-506.md](x7-residual-506.md) Sec. 1, audited in
  [x7-residual-audit-506.md](x7-residual-audit-506.md)). The note's row cites
  `x7-q3` for it; that citation is imprecise (the value is correct), a
  caveat only;
* fixed-degree coverage: `pair` Proposition 5.7 (degrees `4 <= r <= 16` for
  every `L >= 400`), with R-O1P-1: `r0 <= L-1` is **not** used and stays
  OPEN, `r0 in [4,L]` is used only for triple-balanced truths (R-TB1), and
  the full-span conjecture at `r0 = 3` is not reused (R-O1SP).

No claim removed by an earlier audit is reintroduced: the note explicitly
records `r0 <= L-1` as OPEN and unused (R-O1P-1), the pair condition at
`r0 = 4` is not assumed, and no full-window or vertex-degree argument is
revived.

## 6. Failed approaches (item 6) -- PASS

Ledger (i)-(v) record the placement-only refinement (crossover
`8592147143`, not enough), the uncentered coordinate inside `A'`, adding `j`
uncentered coordinates, the shared-one equal-`(2,3)` pair search, and the
`r0 <= L-1` circulation argument removed by R-O1P-1. None is used or
retried in the proofs: the certificate uses the padded family at
`t = L-q > span A'`, and the ceiling paragraph explains why more coordinates
do not remove `rho`.

## 7. Scope (item 7) -- PASS

The note keeps exactly `epsilon = 1/20`, states `O1` **OPEN** on `Res400`,
milestone 2 **not** claimed, no general lower bound, no leaf upgraded, and
no Lean/manuscript change. There is no `axiom`, `sorry` or `admit` anywhere
in the diff, and no new selector, branch or constant. `TB cap C_506` is
neither shown empty nor nonempty; `r0 <= L-1` stays OPEN; `E10` stays
`LABEL: OPEN`.

## 8. The verifier (item 8) -- PASS with caveats

The packet verifier pins its total (`CHECKS_PINNED = 511`, asserted at the
end), every block failure is fatal (`check` raises, `main` propagates), there
is no text parsing or substring test (there is no argument parsing at all),
and the checks are non-vacuous (exact kernels, exact moments, exact
crossovers). Its block `[G]` runs semantic mutations; note that item `(4)`
of that block is not a rejection but an assertion that a weaker check still
passes, which is labelled as such.

Further mutations of the packet verifier on copies (`25` in total, run by
the independent verifier `[G]`): `17` are caught, including `mu`, `rho`
(both directions), `L*`, the `q` division, the `Phi` exponent, the second
moment divisor, the `Kx` constant, the family-sum sign, the pinned total, the
left side `(4L-1) -> (4L-2)`, the `/ C` -> `* C` on the right side, the
`s(d)` pin, the coarse crossover, the centered base, a narrowed kernel family
and a narrowed `Phi(A,1)` range. The `8` survivors are exactly: the weakened
uniform-form right side (`197/215`), the weakened `rho^r` check (`+1`), the
weakened jump check (`loss >= -1`, vacuous when the jump is an increase, see
R-O1UP-4), the equivalent `Amax(18)` row, the labelled weaker `q+1` check,
a weakened second-moment comparison, a weakened `mu < V`, and a weakened
padded-bound comparison. None of them turns a checked statement into a false
one; as in the rest of this chain, only removals and weakenings survive.

## 9. The gap-map update (item 9) -- PASS with repair R-O1UP-7

The `O1` paragraph of [m2-gap-map-506.md](m2-gap-map-506.md) states the new
results accurately (per-shift bound, family identity, kernel maximum, padded
chain bound, the upper half for every `L`, the certificate to `L*`, the
ceiling), is labelled "not independently audited" (now superseded by the
appended `AUDIT-STATUS`), and upgrades no label: `E10` stays `LABEL: OPEN`
and `O1` stays `OPEN`.

**R-O1UP-7 (verifier count).** The paragraph said the packet verifier has
`508` checks; the pinned total is `511` (the last target commit,
`288133b9`, is exactly "pin D'(L) rows and the verifier total"). The number
is corrected in place. An `AUDIT-STATUS` paragraph quoting this review is
appended to the `O1` entry, and it keeps `E10` at `LABEL: OPEN`.

## Repairs applied on this branch

* **R-O1UP-1 (Lemma 3.1, (3.2)).** `sum_c N_{v^(c)} = (4 beta-1) N_phi'` is
  narrowed to `>=`; the equality is false at the pinned mixed-sign instance
  (`27/2 != 9`). The pigeonhole bound is unchanged.
* **R-O1UP-2 (Lemma 3.2).** The hypothesis of (3.3)-(3.4) is narrowed from
  `beta >= 29/56` to `beta >= 411/784` (exact threshold; at `29/56` the
  maximum is `1305/3136 > 1275/3136`); (3.5) keeps `29/56`; the two middle
  case labels are corrected.
* **R-O1UP-3 (Lemma 3.3).** The false `c(d) <= 1` sentence is replaced by
  `c(d) in {0,1,2}` with the case distinction `c = 2 => s' <= r0-2`, which
  restores the claimed bound; the applications are unaffected.
* **R-O1UP-4 (Remark 4.3c).** The jump is `+1.1097...*10^{-10}` of
  `(4.1)/L^2` at `L = 100000`, not below `10^{-12}`; the monotonicity
  conclusion is unchanged, and the vacuity of the packet verifier's
  `loss <= growth/2` assertion is noted.
* **R-O1UP-5 (Theorem 4.3 proof).** The binding-row sentence now uses
  `mu M < rho L^2 (1+x)` instead of the bracket increase alone.
* **R-O1UP-6 (Remark 4.1a).** The bit count is justified by the single
  `O(log L)`-bit coordinate.
* **R-O1UP-7 (gap map).** `508` is corrected to `511`; the `AUDIT-STATUS` is
  appended; `E10` stays `LABEL: OPEN`.

## Verifier

`python3 docs/research/verify_506_x10_o1_upper2_audit.py` (`601` exact
checks, pinned total, about `1.5` min, `17` MB peak RSS). It uses no code of the
packet verifier except in block `[G]`, which copies and mutates it as
described.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O1UP-1-R-O1UP-7** (applied on this audit branch); every packet item passes after the repairs and `O1` stays **OPEN**.

# Independent audit of the exact joint-pattern covariance packet (#506, milestone 2, leaf O1, `X7'` on `R3`, gap-map entry E10)

Status: **independent audit; PASS with repairs R-O1JP-1-R-O1JP-7, applied on
this branch to [x10-o1-jp-506.md](x10-o1-jp-506.md) and the O1 gap-map entry;
no Lean; no manuscript change.** Session 50, 2026-12-20, branch
`research/506-s50-o1jpaudit-20261220`, based on
`origin/research/506-s50-o1jp-20261220` at `c0743dc6`, with
`origin/optimal-noisy` at `79a9533b` merged first (it is the branch's base;
both sides of the gap map kept). Exactly `epsilon = 1/20` symmetric
substitution; no other noise rate. Milestone 2 is **not** claimed, no general
lower bound is proved, and leaf O1 stays **OPEN**.

Audited target: [x10-o1-jp-506.md](x10-o1-jp-506.md) with its exact verifier
[verify_506_x10_o1_jp.py](verify_506_x10_o1_jp.py), and the O1 paragraph it
added to [m2-gap-map-506.md](m2-gap-map-506.md).

Inputs read on `origin/optimal-noisy`, the target branch and this branch, at
their audited scope: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O1 and
E10 entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all `AUDIT-STATUS`
paragraphs; [x10-o1-pair-506.md](x10-o1-pair-506.md) /
[x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) (R-O1P-1-R-O1P-3);
[x10-o1-rig-506.md](x10-o1-rig-506.md) /
[x10-o1-rig-506-review.md](x10-o1-rig-506-review.md) (R-O1R-1-R-O1R-6);
[x7-q3-506.md](x7-q3-506.md) / [x7-q3-audit-506.md](x7-q3-audit-506.md)
(R1-R5); and the earlier O1 packets with their reviews --
[x7-o1-arm-506.md](x7-o1-arm-506.md) /
[x7-o1-arm-review-506.md](x7-o1-arm-review-506.md) (R1-R4),
[x7-o1-tag0-506.md](x7-o1-tag0-506.md) /
[x7-o1-tag0-review-506.md](x7-o1-tag0-review-506.md) (R1-R5),
[x7-o1-tb-506.md](x7-o1-tb-506.md) /
[x7-o1-tb-review-506.md](x7-o1-tb-review-506.md) (R-TB1-R-TB7),
[x7-o1-r0-506.md](x7-o1-r0-506.md) /
[x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) (R-r0-1-R-r0-6),
[x10-o1-share-506.md](x10-o1-share-506.md) /
[x10-o1-share-506-review.md](x10-o1-share-506-review.md) (R-S1-R-S8),
[x10-o1-fibre-506.md](x10-o1-fibre-506.md) /
[x10-o1-fibre-506-review.md](x10-o1-fibre-506-review.md) (R-F1-R-F2),
[x10-o1-l5-506.md](x10-o1-l5-506.md) /
[x10-o1-l5-506-review.md](x10-o1-l5-506-review.md) (R-L5-1-R-L5-4), and
[x7-balance-506.md](x7-balance-506.md) with
[x7-balance-audit-506.md](x7-balance-audit-506.md). Only repaired forms are
used; every earlier repair stays in force.

Independent verifier written for this audit:
[verify_506_x10_o1_jp_audit.py](verify_506_x10_o1_jp_audit.py) (no code
reuse; standard library only; exact integers and `Fraction`s, no floating
point in any decision; `2846` checks and `164` exact pins in the default run,
about `7` s; `20846` checks with `--wide`, about `16` s; peak RSS well under
`1.5` GB). It recomputes the kernels from the substitution matrix, the
pattern and product-weight moments by a direct read-law enumeration, the
base bound, the chain form on the *actual* word chain `C^{m0+k} W`,
Theorem 4.2 on random exact instances, the `L = 400` constants, the cost
inequalities and the bit-width questions, and it runs `14` semantic
mutations of the packet verifier on copies (all `14` caught).

## 0. Verdicts

| # | Packet item | Audit verdict |
|---|---|---|
| 1 | Per-coordinate second moment `V = 3307/3136` at a match, `Var(Z_P) <= V^{span+1}` | **PASS with repair** R-O1JP-1 (the values and the statement are exact; the proof's union-of-intervals count is false and is replaced by the at-most-`r` shared positions) |
| 2 | Exact mean/covariance of pattern and product-weight statistics as support sums | **PASS** (Theorem 2.2 and Theorem 3.2 re-derived and matched against direct read-law enumeration; every displayed formula is correct) |
| 3 | Chain variance `(A+kB)/H_k - (a+kb)^2/H_k^2`, linear derivative numerator, `O(1)` exact maximum after `O(q^2 s r)`, repairing Proposition 4.6's cost sentence | **PASS with repair** R-O1JP-3 on the word-RAM bit accounting of Theorem 6.1 (the rational form, the exact maximum and the `O(q^2 s r)` accumulation are correct; the claim "`O(r)` bits is `O(1)` words since `n >= L^3`" is not) |
| 4 | Joint arm `(P-sound)` at `52500 C_eff`, `(P-complete)` on `J*` at `105000 C_eff`, triangle factor `P` replaced by `kappa <= P`; constants, tag interface, side conditions | **PASS with repairs** R-O1JP-2 (Theorem 5.5's `a_i` was left free), R-O1JP-5 (duplicate number `5.3`); the constants `52500 C_eff`, `105000 C_eff = c_eff`, the `560 L/C_eff` threshold, the absorption `3 C_eff U^4/(28L) => 60 V_v U^4`, the `(T1)-(T3)` interface and the side conditions match the audited forms |
| 5 | `TB subset J*` not proved, vertex degree forces `P = O(1)`, `TB`/`r0 <= L-1`/shared-one/rigidity open | **PASS with repair** R-O1JP-4 (the note called `TB` the triple-balanced set, removed by R-TB1); the two obstruction sentences and the open labels are otherwise correct |
| 6 | Failed approaches recorded, not used | **PASS** (triangle-bound certification, base alone at the vertex, `P = O(L)` at the vertex, full-window `C`-set statistic: all recorded and none used in a proof) |
| 7 | Scope: O1 OPEN, no leaf upgraded, milestone 2 not claimed, no merged theorem contradicted, `epsilon = 1/20`, no axiom/sorry/admit, no earlier-audit removal reintroduced | **PASS with repairs** R-O1JP-4 (the `TB` equality) and R-O1JP-7 (misleading `R-O1P-1` cross-reference); no other removal is reintroduced, and the scope claims hold |
| 8 | The verifier: rerun, non-vacuous, exact parsing, further mutations including statement-level | **PASS with caveats** (rerun `OK 281 checks passed (173 pinned exact values)`, about `1.0` s; exact `==` decisions only; every semantic mutation I tried is caught; the survivors are check removals/weakenings or mutations that are equivalent on the pinned instance; the `[D]` chain multiset is synthesized from the chain identity rather than recomputed from the words, though the identity holds for the pinned instance) |
| 9 | The gap-map update: O1 entry accurate, labelled unaudited, upgrades no label | **PASS with repair** R-O1JP-4 (the `r0 in [4,L]` sentence needs the triple-balanced qualifier); the paragraph's counts, constants and the "not independently audited" label are accurate, and no label is upgraded |

The honest summary: the new mathematics of the packet is correct after the
repairs -- the matched-position second moment is exactly `V = 3307/3136`,
the support-sum mean/covariance formulas are exact, the chain variance is
the displayed Möbius rational function with a linear derivative numerator,
its maximum over the whole chain is `O(1)` after one accumulation, and the
joint arm's constants and tag interface are the audited ones. The defects
are local: a wrong count in the proof of Corollary 2.3, an undefined `a_i`
in Theorem 5.5, an invalid word-size step in Theorem 6.1, an unqualified
`r0 in [4,L]` that R-TB1 had removed, a duplicate corollary number, one
unproved existence assertion, and one misleading cross-reference. No label
is upgraded: `TB` stays **OPEN** and `O1` stays **OPEN**.

## 1. The kernels and the base (item 1)

`k2(x; a, b)` is recomputed from `K(x,y) = 19/20` if `x = y` else `1/60` and
`M(a,y) = 59/56` if `a = y` else `-1/56`. The audit verifier pins `G_2` at
all `64` letter triples (`16` diagonal, `48` off-diagonal) and `G_1` at all
`16` pairs:

* `G_2(x; a, a) = V = 3307/3136` at `x = a` and `59/3136` otherwise;
* `G_2(x; a, b) = -57/3136` for `x in {a,b}` and `-1/3136` otherwise
  (`a != b`);
* `V = (19/20)(59/56)^2 + (1/20)(1/56)^2 = 3307/3136`,
  `alpha^2 - V = 174/3136 > 0` and `alpha^2/V = 3481/3307`;
* `|G_2(x; a, b)| <= V` at every triple.

So the matched-position second moment is exactly `V`, not
`alpha^2 = 3481/3136`, as claimed.

The statement `Var(Z_P) <= V^{span+1}` is true. In the support-sum formula a
read position contributes a `G_2` factor only when both placements use it;
for a fixed placement difference each offset meets at most one other offset,
so there are at most `r` shared positions, and `r <= span + 1`. Each term is
therefore at most `V^r <= V^{span+1}`, the average over the `q q'` placements
is harmless and `sum_w c_S(w) = h`. The audit verifier checks the bound (and
the tighter `V^r`) on `30` random small instances by exact read-law
enumeration.

The proof as delivered says instead that the used positions "lie in the
union of the two placement intervals, of size at most `span + 1`". That is
false: at `L = 10`, span `2`, placements `j = 0`, `j' = 5`, the union is
`{0,1,2,5,6,7}`, size `6 > 3`. **R-O1JP-1** replaces the sentence by the
shared-position count; the statement and its label are unchanged.

## 2. The exact moments as support sums (item 2)

**Theorem 2.2** is re-derived. Given the clean start `x`, read coordinates are
independent, so the expectation of a placement product factors over the used
positions into `G_1` (one letter) or `G_2` (two letters). Averaging `x`
uniformly and using `S_{x+t} = w_t` gives
`(1/h) sum_w c_S(w) G_{j,j'}(w)`, and the `q q'` placement average minus the
product of the means is the covariance. The mean is `d_h(P)/h`.

**Theorem 3.2** is the same computation with the linear kernels
`G_1^v(x) = v_i(x)` and `G_2^v`, and `E[Z_v] = F_v(S)/h`. **Lemma 3.1**'s
closed form groups the double sum into the four kernel cases; I checked it
against the direct double sum at every `x` for every pair of a pinned triple
of vectors. The pairwise-covariance sentence is the same formula with the
mixed kernels and `F_v F_{v'}/(h^2)` subtracted.

My verifier matches `brute` (full read-law enumeration) with `formula` for
all eight pinned pattern instances and two pinned product-weight words, and
pins `Var = 390571/59006976` for `CAG (0,1) AC`. The formulas are exact, not
asymptotic. One verifier caveat (item 8): the `[B]` support-sum pin happens
to be insensitive to dropping its second offset factor on `CAG`, so that one
pin is weaker than it looks; the eight brute-vs-formula comparisons carry the
content.

## 3. The chain form, the exact maximum and the cost (item 3)

**Lemma 3.3, Theorem 4.1, Theorem 4.2** are re-derived:

* `F_v(H_k) = a + kb` by linearity of `F_v` and
  `c_{H_k} = c_{H_-} + k 1_C`;
* the adjacent mean gap is `(b H_k - p a)/(H_k H_{k+1})`, independent numerator
  `N_v = |p a - H_- b|`, and on `E` it equals `|p F_v(h) - h F_v(C)|`;
* `Sigma(k) = (A + kB)/H_k - (a + kb)^2/H_k^2` with
  `n_2 = Bp - b^2`, `n_1 = Ap + B H_- - 2ab`, `n_0 = A H_- - a^2`;
* `f' = Q/D^3` with `Q(k) = (2 n_2 H_- - p n_1) k + (n_1 H_- - 2 p n_0)`
  linear, so the integer maximum is at `{0, K}` or adjacent to the unique
  root.

The audit verifier recomputes the chain on the **actual** words
`C^{m0+k} W` (`C = AAC`, `W = A`, `H_k = 7+3k`, `k = 0..8`), not from
synthesized counts: every `Sigma(k)` equals the rational form and is
positive, the maximum is interior at `k = 1` with value
`133155536643/1542048972800`, the triangle variance at `r = 3`, `q = 2` is
`395045292497/61681958912`, and their ratio is
`9876132312425/133155536643` (`74 < ratio < 75`, so "about `74`" is right).
Theorem 4.2's candidate set attains the grid maximum on `2000` random exact
instances (`20000` with `--wide`) and on the degenerate coefficient cases.

The cost repair of Proposition 4.6's scope sentence is correct: for a fixed
weight, `A` and `B` each need `O(q^2 s r)` exact operations (the `q^2`
placement pairs times `s` support windows times `r` positions), and the
maximum then costs `O(1)` rational operations. This is the same order as the
covariance at one spectrum, so the obstruction sentence no longer applies to
the exact-covariance route (it remains a statement about the triangle route).

The word-RAM step is not correct as written. The note says exact rationals
have "`O(r)` bits at `r <= L`, i.e. `O(1)` words ... since `n >= L^3` gives
`log n >= 3 log L`". The bit size is `O(r + log n)` for `O(1)`-bit weight
entries (`O(r log n)` for general `O(log n)`-bit training weights), and
`n >= L^3` gives a lower bound on `log n`, not `L = O(log n)`: at `L = 400`,
`n = L^3` the word width is `35` bits, so `400`-bit values are `12` words,
not `O(1)`. The needed `L = O(log n)` does hold on the branch's home slice `R3`:
`h >= K = ceil(L sqrt(V^L))` and `U^4 <= nL/2^28` give
`n >= 2^28 L^3 V^{2L}`, hence `L <= 7 log_2 n` (checked exactly for
`2 <= L <= 400` and at `1000`, `4000`). **R-O1JP-3** corrects the bit count,
adds the `O(1)`-bit weight hypothesis (or `r = O(1)`) to Theorem 6.1 item 3,
and cites `R3` for `L = O(log n)`. With it, the `O(nL)` conclusion follows
from the two displayed guards.

## 4. The joint arm (item 4)

The constants and interface match the audited ones:

* `C' = 1252698796`, `C_eff = max(C_Q(Q), C')`,
  `C_{0,7}^{eff} = 52500 C_eff`, `c_eff = 105000 C_eff`; on `J*` one has
  `B >= |S| >= K > L`, so `X5(2)` (proved for `B > L`) applies, and with
  `N_7 = ceil(C_eff B^4 u/L)` one gets `N_7 <= 105000 C_eff N*`;
* `(T1)` is `(G1)`, `(T2)` is `G_v > 0`, `(T3)` is
  `m G_v^2 >= 60 V_v U^4`, exactly the tag-0/tb shape with the exact chain
  maximum in place of `Var_r(P)`;
* the per-group failure is
  `V_v 4U^4/(m G_v^2) <= 1/15`, the majority is the imported lemma, and the
  off-event charge is `2^{-u-7}`, so the total is below `2^{-u}`;
* the gap bound `G_v/U^2` is correct because every eligible length lies in
  `[L, U]`, so two adjacent eligible lengths `H`, `H+p` satisfy
  `H(H+p) <= U^2`;
* on `J*`, `G_v^2 >= (560 L/C_eff) V_v` and the absorption
  `m >= 3 C_eff U^4/(28L)` give `m G_v^2 >= 60 V_v U^4`, which is `(T3)`.

**Theorem 5.5** is correct once `a_i` is defined. As delivered it says
"rescale the weight to `w_i = s_i a_i/sqrt(Vmax_i)` with `a_i >= 0`" and then
asserts `G = sum_i a_i^2`, which is false for a free `a_i`: the mean-gap
numerator is `sum_i s_i a_i N_i/sqrt(Vmax_i)`. The intended (and only used)
choice is `a_i = N_i/sqrt(Vmax_i)`, i.e. `w_i = s_i N_i/Vmax_i`; then
`G = sum a_i^2`, and the proof's Cauchy-Schwarz/PSD chain gives
`V_v <= (sum a_i)^2`, hence `kappa <= (sum a_i)^2/sum a_i^2 <= P`, and
`kappa <= 1` in the diagonal case. **R-O1JP-2** writes the definition
explicitly; the theorem's content is unchanged.

The explicit-factor corollary was numbered `5.3`, the same number as
Theorem 5.3. **R-O1JP-5** renumbers it `5.3a` (nothing cites it).

## 5. `TB`, the vertex degree and the open remainders (item 5)

`TB subset J*` (and `J* = TB`) is **not proved**; the note says so in Sec. 7
and the Ledger, and `TB ∩ C_506` emptiness/nonemptiness stays **OPEN**. At
the vertex degree `(r,q) = (L-1,2)` the per-read budget `P r q = O(L)` forces
`P = O(1)`, so `kappa` is bounded by an absolute constant there; the note
states this. `r0 <= L-1` is **not proved** (R-O1P-1), and the shared-one
exclusion and length rigidity stay **OPEN** conjectures of the share and rig
notes; the note changes no two-petal statement.

One sentence was reintroduced after R-TB1 removed it: "`TB` is the set of
triple-balanced truths with `r0 in [4, L]`". `TB = PB1 \ A3*`; at larger `L`
it also contains truths with nonzero sub-threshold triple numerators, whose
`r0` can be `3` ([x7-o1-tb-review-506.md](x7-o1-tb-review-506.md) R-TB1).
The `r0 in [4, L]` statements in the verdict table row 11, Sec. 7 item 4 and
the Ledger had the same missing qualifier. **R-O1JP-4** qualifies them to
triple-balanced truths (and keeps `r0 >= 3` in general visible).

## 6. Failed approaches (item 6)

All four are recorded in the Ledger and none is used:

1. joint certification through the triangle bound -- Proposition 4.6 is
   cited as an obstruction and the note uses the exact covariance instead;
2. the exact base alone at the vertex degree -- the note states the base
   threshold still needs `N_P >= 533` at `L = 400`, which I recompute
   (`532^2 < 560 V^{L-1} L/C' <= 533^2`), and does not claim coverage;
3. `P = O(L)` at the vertex degree -- the per-read budget fails, as
   Theorem 6.1 states;
4. the full-window `C`-set statistic -- the `Theta(pL)` per-read cost is the
   tag-0 recorded obstruction, and the note does not use it.

## 7. Scope (item 7)

`O1` stays **OPEN**, `TB` stays **OPEN**, no leaf is upgraded, milestone 2 is
not claimed complete, and no merged theorem is contradicted: the note uses
`V = 3307/3136` and the branch constants in the same form as the audited pair
and tb notes, keeps `r0 <= L` and `r0 in [4,L]` only for triple-balanced
truths, and leaves `r0 = L-1` open (R-O1P-1). The noise rate is exactly
`epsilon = 1/20`, and neither the note nor its verifier contains `axiom`,
`sorry` or `admit`.

The two scope defects are R-O1JP-4 (the `TB` equality) and R-O1JP-7: the
sentence about the `L = 400` radii cited "(R-O1P-1 scope)", although R-O1P-1
concerns `r0 <= L-1`, not the radius. The citation is removed; the radius
`R0 = 22` itself is the audited pair-note value.

## 8. The verifier (item 8)

Rerun: `python3 docs/research/verify_506_x10_o1_jp.py` prints
`OK 281 checks passed (173 pinned exact values)` in about `1.0` s. The total
`(281, 173)` is pinned, so a deleted block or an added check fails.

* **Exact parsing.** Every decision is `==` on integers, `Fraction`s,
  strings or dictionaries of them; there is no substring test.
* **Non-vacuous.** All blocks execute, and my independent verifier
  reproduces every number they check (kernels, eight pattern instances, two
  product-weight words, the actual chain, the `L = 400` radii, `533`, the
  `10^11` comparison, the cost inequalities).
* **Further mutations.** In my verifier, `14` mutations of copies are all
  caught, including statement-level ones: the base pin, the cross kernel,
  `Kmax`, the `A` solve, endpoint-only candidates, the `G_2^v` sign, the
  `V_rmax` pin, `V^2 > alpha^2`, a dropped block, a dropped self-test, a
  shifted critical point, one digit of the chain maximum, a self-test made
  true, and a dropped second placement. In an earlier exploratory batch,
  survivors were only: replacing one pinned `SMALL` instance (coverage, not
  a false statement), `q*q -> q` at the pinned instance where `q = 1`
  (equivalent), `560 -> 559` (the margin is large), `2^28 -> 2^20` in a
  training check and `check(...) -> check(True)` (weakenings), `max(values)`
  replaced by `fval(1)` (equal at this instance), the support-sum pin above
  (coincidentally equal), and removing the total pin (a check removal).
* **Caveat.** The `[D]` chain counts are built as `c_{H_-} + k c_C`, the
  chain identity itself, rather than from the words; I checked that the
  identity holds for the pinned instance (`k = 0..4`), and the note's
  algebra is what the block tests. The verifier checks no analytical proof.

## 9. The gap-map update (item 9)

The O1 paragraph states the counts (`281`, `173`, totals pinned), the
constants, the repaired Proposition 4.6 cost sentence, the `(P-sound)` scale
`52500 C_eff`, `(P-complete)` on `J*`, `kappa <= P`, the two cost guards and
the vertex `P = O(1)` accurately. It is labelled "not independently audited"
(correct before this audit) and upgrades no label: `O1` stays **OPEN** and
ENTRY E10 stays `LABEL: OPEN`. The only inaccurate clause is the unqualified
`r0 in [4,L]`, which is corrected with R-O1JP-4. An `AUDIT-STATUS` paragraph
is appended to the O1 entry.

## Repairs applied (2026-12-20)

* **R-O1JP-1 (Corollary 2.3 proof).** The union of the two placement
  intervals has up to `2(span+1)` positions, not `span+1`; the proof now
  counts the at most `r <= span+1` positions shared by both placements. The
  statement `Var(Z_P) <= V^{span+1}` is unchanged.
* **R-O1JP-2 (Theorem 5.5).** `a_i` is defined as `N_i/sqrt(Vmax_i)` (so
  `w_i = s_i N_i/Vmax_i`); the assertion `G = sum a_i^2` then follows. The
  theorem is unchanged.
* **R-O1JP-3 (Theorem 6.1 item 3 and proof).** The bit count is
  `O(r + log n)` for `O(1)`-bit weight entries (`O(r log n)` in general), and
  the `O(1)`-words step needs `r = O(log n)`, which follows on `R3` from
  `h >= K` and `U^4 <= nL/2^28` (`L <= 7 log_2 n`), not from `n >= L^3`.
  Item 3 adds the `O(1)`-bit weight entries hypothesis (or `r = O(1)`).
* **R-O1JP-4 (`TB`/`r0` qualifiers: verdict row 11, Sec. 7 item 1, Sec. 7
  item 4, Ledger, gap-map paragraph).** `TB` is not the triple-balanced set
  at larger `L` (R-TB1); the `r0 in [4,L]` statements are qualified to
  triple-balanced truths, with `r0 >= 3` in general.
* **R-O1JP-5 (numbering).** The explicit-`N*` corollary `5.3` (duplicate of
  Theorem 5.3) is renumbered `5.3a`, also in the Epistemic class.
* **R-O1JP-6 (Corollary 5.4).** "`J*` contains truths with ..." asserted an
  existence that is not proved; the sentence is now conditional and says so.
* **R-O1JP-7 (Remark 2.4).** The cross-reference "(R-O1P-1 scope)" is
  removed; R-O1P-1 concerns `r0 <= L-1`, not the `L = 400` radius.

## Verifier

`python3 docs/research/verify_506_x10_o1_jp_audit.py` (`2846` checks,
`164` exact pins; `--wide` `20846` checks) checks, independently and
exactly: `[A]` the kernels from the substitution matrix and the base; `[B]`
the support-sum moments against direct enumeration, the base bound and the
shared-position count (with the union counterexample); `[C]` the
product-weight closed form, moments and affinity; `[D]` the actual word
chain, the rational form, the linear derivative, the pinned maximum, the
triangle ratio and Theorem 4.2 on random exact instances; `[E]` the
`L = 400` radii with minimality, `533`, `10^11` and `alpha^2/V`; `[F]` the
cost inequalities, the failed `n = L^3` word-width step and the `R3` bound
`L <= 7 log_2 n`; `[G]` the `14` mutations of the packet verifier. It checks
no analytical proof.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1JP-1-R-O1JP-7 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**.

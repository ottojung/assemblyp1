# O5 at `B = L`: the completed order-3 tree certificate and the `Q` window (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **research note, proved here modulo the labelled audited imports of
Section 1, plus exact finite verification; unaudited; it is not Lean-checked,
no general lower bound is claimed, no milestone completion is claimed, and the
universal O5 statement stays OPEN. O5 stays OPEN.**

Session 50, 2026-12-22, branch `research/506-s50-o5order3c-20261222`, based on
`origin/optimal-noisy` (`a873b406`). This packet takes up the order-3 input of
[x10-o5-order3b-506.md](x10-o5-order3b-506.md) (with its independent audit
[x10-o5-order3b-506-review.md](x10-o5-order3b-506-review.md), repairs
R-O5O3B-1--R-O5O3B-6 in force) and the `Q` window of
[x10-o5-qbound-506.md](x10-o5-qbound-506.md) (with
[x10-o5-qbound-506-review.md](x10-o5-qbound-506-review.md), repairs
R-O5QB-1--R-O5QB-5 in force). It uses only the repaired forms of the merged
record: the corrected tree value `W_tree = 0.006366676148` (R-O5O3B-1), the
safe one-sided displays (R-O5O3B-2), `s = sqrt(ln 2/(2L)) = 0.0294352505...` at
`L = 400` (R-O5R9-1), `Q` (not `S1`) as the located step (R-O5R7-2, R-O5R8-2),
`X6080 in RES''` (R-O5R9-5), no `Tau = T_run` (R-O5R9-4), and no `Psi = s`
crossing claim beyond a screen (R-O5F-5, R-O5R11-2). Exactly `eps = 1/20`; no
other noise rate is considered, and the goal is unchanged.

## 0. Result

At the slice `B = L`, `L >= 400`, `S in SING` with `c*` the least singleton
letter at `p`, `Z`-coordinates `Z[t] = S[p+t]`, `O_d` the event "origin `d` is
hit", `N` the number of hit origins, `N_A = N - 1` on `O_0`,
`P_d = P[all hit origins = d]`, `P = sum_d P_d = P[N = 1]`,
`P_0 = P[N = 1, origin 0]`, `p_loc = P[O_0] = 0.770221670140...`,
`J(0,d) = P[O_0 cap O_d]`, `Sigma0 = sum_{d != 0} J(0,d)`,
`alpha = P[N >= 2, O_0] = p_loc - P_0`, `K = Sigma0 - alpha`,
`Q = P - P_0`, `Psi_0 = 2 P_0 - P - 1/10`, and
`S_k := sum_{|A| = k} P[O_0 cap bigcap_{a in A} O_a] = E[C(N_A, k) 1_{O_0}]`
(`k >= 1`, `S_1 = Sigma0`):

* **(a) Goal 1 is not closed; the order-3 tree family is exactly exhausted.**
  The repaired baseline tree (R-O5O3B-1 in force) is reproduced exactly,
  `W_tree = 0.006366676148367`, and the edge set is completed to **all**
  `C(399,2) = 79401` pairs of nonzero origins (Lemma 3.1, Theorem 3.4). Over
  the complete edge set the maximum spanning tree is exactly
  `W_full = 0.006366766337923`: the completion moves the constant by
  `W_full - W_tree = 0.000000090189556` only. Since Kruskal over the complete
  edge set returns the true maximum over all spanning trees, no Hunter tree
  can give more: the tree family is exhausted, not merely unexplored.
* **(b) The exact pair sum gives the first evaluated upper certificate
  (Theorem 4.1, Corollary 4.2).** `S_2 = 0.321530983717791` exactly
  (`NearNear + NearFarClose + NearFarSpread + FarFarClose + FarFarSpread`),
  hence `K <= S_2`, i.e. `0.006366766... <= K <= 0.321530983...`. The
  order-2 certificate is now evaluated; it is far above `K_req =
  0.252948587`.
* **(c) The exact remaining gap to the `Q` target at `P = 1/3`
  (computed exact).** The best order-3 constant gives
  `K_req - W_full = 0.246581820809...` (9 decimals `0.246581821`; safe floor
  `0.246581820`), and on the `Q` scale
  `Q <= 0.349478541742891` against the gate constant
  `(7/30 - s)/2 <= 0.101949042`, an exact gap of `0.247529500357667`. At
  `P = 1/3` the tree would have to reach `0.252000...` (`39.6` times
  `W_full`); the cap `K = 0.262179576` does not exclude that a priori, but
  the exact maximum tree does. The nearest exact `Q` value on the record is
  `0.097855853182032` (`Y105`), `0.004093188203` below the gate.
* **(d) Goal 2: the next higher-order terms give no evaluated lower bound
  (Proposition 4.4).** Order 4 is an upper term only:
  `A_4 = A_3 + S_4` with `S_4 >= Quad_far = 0.000119026880... > 0`, so it
  raises the upper certificate `K <= A_4` and leaves `A_3 = S_2 - S_3`
  unchanged. Order 5 needs an upper bound on `S_5` (only
  `S_5 >= Quint_far = 0.000001061094150...` is known), and every later lower
  certificate needs an upper bound on an odd intersection sum. With the exact
  `S_2`, the three-term window is `S_3 in [0.006261562929..., S_2 - K_req) =
  [0.006261562929..., 0.068582396570...)`: widened from the order3b end
  `0.009031877` by the completed pair sum, and still without an upper bound on
  `S_3`.
* **(e) Status.** The far-singleton case of O5 is neither proved nor
  refuted; `RES''' = empty` is neither proved nor refuted; `(DICH)` is open;
  O5 stays **OPEN**; no milestone is completed.

**Not proved.** `K > K_req` uniformly on the band (equivalently `Psi_0 > s` on
the far-singleton subclass of `RES'`); `Q <= (7/30 - s)/2` at `P = 1/3` or on
`{P > 1/3} cap RES'` (Proposition 2.4 of [x10-o5-qbound-506.md](x10-o5-qbound-506.md)
shows it sufficient); an upper bound on `S_3` (or on any odd `S`); `Psi > s`
on `{1/3 < P <= c+s} cap RES'`; `RES'''` emptiness; slice `(P-sound)` on the
rest of `RES''`; `(P-complete)` on `U \ E_16`; `B > L`; composition into
`X10'`. No general lower bound is claimed.

The universal O5 statement stays **OPEN**; O5 stays **OPEN**.

## 1. Setting and imports

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`s = sqrt(ln 2/(2L))`, `L >= 400` for the slice statements, `u >= 3`, and
`C_506`, `H_10`, `N*`, Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) (imported audited).
At the slice `C_506(L) = H_10(L)` is the set of primitive length-`L` words and
one read has law `q_S(y) = (1/L) sum_x prod_i K(S_{x+i}, y_i)`.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P/V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-DEF) | `ANCHOR`, `SING`, `H^(16)`, located reads, hit origins, `O(nL)` length-blind work, located-count gate | [x10-anchor-506.md](x10-anchor-506.md) + audit | imported audited |
| (I-Z) | `Z`-coordinate product law; independence on disjoint position sets | [x10-o5-mass-506.md](x10-o5-mass-506.md) Section 2 + [audit](x10-o5-mass-review-506.md) | imported audited |
| (I-RES8) | Theorem 2.1, Corollary 2.2 (`RES''' = {S in RES' : P > 1/3, Psi <= s}`), Corollary 2.3 (`Psi_0 <= s` on `RES'''`), Lemma 3.1 (far singleton: `T_exact = 0`, `Psi = Psi_0`) and Theorem 3.2 (the `RES'''` characterisation at its `RES'` scope; R-O5QB-4) | [x10-o5-res8-506.md](x10-o5-res8-506.md) + [audit](x10-o5-res8-506-review.md) (R-O5R8-1--R-O5R8-7) | imported audited |
| (I-RES10) | Theorem 2.1 (`RES''' <= {1/3 < P <= c + s}`) | [x10-o5-res10-506.md](x10-o5-res10-506.md) + [review](x10-o5-res10-506-review.md) (R-O5R10-1--R-O5R10-3) | imported audited |
| (I-RES12) | Theorem 2.3 (`P[N = 0] < z_need` on `RES'''`) | [x10-o5-res12-506.md](x10-o5-res12-506.md) + [review](x10-o5-res12-506-review.md) (R-O5R12-1--R-O5R12-2) | imported audited |
| (I-RES14) | Theorem 2.1 (the `RES'''` box incl. `Q > (7/30 - s)/2`) and Theorem 2.2 (the box is satisfiable at the exact tuple) | [x10-o5-res14-506.md](x10-o5-res14-506.md) + [review](x10-o5-res14-506-review.md) (R-O5R14-1) | imported audited |
| (I-FS) | Lemma 2.1 (`Q` form `Psi_0 = P - 2Q - 1/10 = P_0 - Q - 1/10`) | [x10-o5-fs-506.md](x10-o5-fs-506.md) + [audit](x10-o5-fs-506-review.md) (R-O5F-1--R-O5F-8) | imported audited |
| (I-QB) | Lemma 2.2 (the box's `Q` line), Lemma 2.3 (gate collapse), Proposition 2.4 (a sufficient `Q` bound) | [x10-o5-qbound-506.md](x10-o5-qbound-506.md) + [audit](x10-o5-qbound-506-review.md) (R-O5QB-1--R-O5QB-5) | imported audited |
| (I-QS) | the exact `Q` frontier rows (`Y105`, `Y110`, `Y120` at `L = 400`) | [x10-o5-qsearch-506.md](x10-o5-qsearch-506.md) + [audit](x10-o5-qsearch-506-review.md) (R-O5QS-1--R-O5QS-2) | imported audited |
| (I-JL) | Lemma 2.1 (clustering identity), Theorem 2.2 (`K` form), Theorem 3.1 (order-2 ceiling), Corollary 3.2, and the exact `Pair_far`, `NearFar`, `Triple_far` | [x10-o5-jointlaw-506.md](x10-o5-jointlaw-506.md) + [audit](x10-o5-jointlaw-506-review.md) (R-O5JL-1--R-O5JL-8) | imported audited |
| (I-O3) | Lemma 2.2 (Hunter tree with triple weights) and Theorem 2.3 (the tree cap `w(T) <= K`) | [x10-o5-order3-506.md](x10-o5-order3-506.md) + [audit](x10-o5-order3-506-review.md) (R-O5O3-1--R-O5O3-6) | imported audited |
| (I-O3B) | Theorem 2.1 (the alternating expansion and its signs), Theorem 3.1 (order 4 is an upper term only), Proposition 3.2 (later orders need odd-sum upper bounds), Lemma 4.1 (the five pair classes), and the repaired displays | [x10-o5-order3b-506.md](x10-o5-order3b-506.md) + [audit](x10-o5-order3b-506-review.md) (R-O5O3B-1--R-O5O3B-6) | imported audited |

No unaudited statement is used as a premise. The exact constant
`p_loc = 2019089894973348173767/2621440000000000000000 = (19/20)^16 (7/4) =
16 q^16 - 15 q^17 = 0.770221670140...` (`q = 19/20`) is recomputed in the
verifier two ways.

## 2. The `Q` window, restated in repaired form

**Lemma 2.1 (`Q` form; imported audited, (I-FS)).** `Psi_0 = P - 2Q - 1/10 =
P_0 - Q - 1/10`, hence `Psi_0 > s <=> Q < (P - 1/10 - s)/2`.

**Lemma 2.2 (the box forces `Q` above the target's end; imported audited,
(I-QB) Lemma 2.2).** On `RES'''`, `Psi_0 <= s`, so `Q >= (P - 1/10 - s)/2`;
with `P > 1/3` this is `Q > (7/30 - s)/2`. At `P = 1/3` the two ends coincide.

**Proposition 2.3 (a sufficient `Q` bound; imported audited, (I-QB)
Proposition 2.4).** If `Q <= (7/30 - s)/2` at a word with `P > 1/3`, then
`Psi_0 >= P - 1/3 + s > s`. So `Q <= (7/30 - s)/2` on `{P > 1/3}` would empty
`RES'''`; `Q <= 1/10` suffices since `1/10 < (7/30 - s)/2`.

The remaining object is exactly this: a proof of `Q <= (7/30 - s)/2` on
`{P > 1/3}`, or of `Psi_0 > s` on the far-singleton subclass. The recorded box
is satisfiable with `Psi_0 < s` ((I-RES14) Theorem 2.2), so no conjunction of
the recorded inequalities proves it; a genuinely new input is needed.

## 3. The complete pair-edge set and the exact tree

Fix `S = F1_140 = A C A^140 G T^257` (`L = 400`, `c* = C` at `p = 1`), the
tightest above-gate word of the record (`P = 0.335228692...`,
`Psi_0 = +0.047897... > s`). A tree certificate is a spanning tree `T` of the
`399` vertices `{d != 0}` with edge weight `P[O_0 O_a O_b]`, and
`w(T) = sum_{(a,b) in T} P[O_0 O_a O_b]`.

Table 1: the exact far sums at `F1_140` (`p_loc sum` over pairwise-far origin
sets, (I-Z)):

| term | value |
|---|---|
| `Pair_far` | 0.126308236 |
| `Triple_far` | 0.006261563 |
| `Quad_far` | 0.000119027 |
| `Quint_far` | 0.000001061 |

**Lemma 3.1 (the five pair classes; class 1-4 imported audited (I-O3B)
Lemma 4.1, class 5 sharpened here).** *Every unordered pair `{a,b}` of nonzero
origins is in exactly one class: (1) both near (`|a|,|b| <= 30`); (2) one near
and `|a-b| >= 31`; (3) one near and `|a-b| <= 30`; (4) both far
(`|a|,|b| >= 31`) and `|a-b| >= 31`; (5) both far and `|a-b| <= 30`. The exact
weights are: (1) a three-origin joint DP; (2) `J(0,a) f(b)`; (3) a three-origin
joint DP over a span of at most `91` positions; (4) `p_loc f(a) f(b)`;
(5) `p_loc P[O_a O_b]`, a two-origin joint DP times `p_loc`.*

*Proof.* The classes are a partition. Class 2: the windows at `0` and `a`
overlap but `b` is disjoint from both, so the events factor ((I-Z)). Class 4:
all three windows are pairwise disjoint. Class 5: `O_0` is disjoint from both
`O_a` and `O_b`, so `P[O_0 O_a O_b] = P[O_0] P[O_a O_b] = p_loc P[O_a O_b]`
((I-Z)); this is a product of `p_loc` with a two-origin joint, not of
one-origin masses, and it is the only class the order3b edge set omitted
besides class 3. Class 3 spans at most `15 + 30 + 30 + 15 + 1 = 91` positions.
`[]`

*Remark 3.1a.* The order3b note recorded classes 3 and 5 as "not products" and
omitted them from the tree. Class 5 is a `p_loc`-product (Lemma 3.1), and
class 3 is an exact joint DP; the repaired value `W_tree = 0.006366676148` is
unchanged, because it was computed on the smaller edge set. The near residues
`L-30..L-1` are never treated as far origins here (R-O5O3B-1).

**Lemma 3.2 (counts; computed exact).** *At `L = 400` the classes have
`1770`, `19410`, `930`, `47586` and `9705` unordered pairs respectively, total
`79401 = C(399,2)`.*

**Theorem 3.3 (the exact maximum spanning tree; computed exact).** *Kruskal
over the complete edge set of Lemma 3.1 returns
`W_full = 0.006366766337923`; over the repaired baseline edge set (classes
1, 2, 4) it returns `W_tree = 0.006366676148367` (the repaired display
`0.006366676148`). Hence no spanning tree has weight above `W_full`, and
`W_full - W_tree = 0.000000090189556`.*

Table 2: the tree ledger at `F1_140` (`T_star`, `K` and `K_req` are the
imported audited displays carried with their rounding radii):

| quantity | value |
|---|---|
| `T_star` | 0.005069709 |
| `W_tree` | 0.006366676148 |
| `W_full` | 0.006366766338 |
| `K` | 0.262179576 |
| `K_req` | 0.252948587 |

**Theorem 3.4 (the cap is not attained; computed exact).** *The tree cap is
`w(T) <= K = 0.262179575773...` ((I-O3) Theorem 2.3), so `W_full = 0.006366766`
is `2.43%` of the cap. Since `K > K_req = 0.252948587` (`K - K_req =
0.009230988...`), the cap alone does not exclude the tree route; the exact
maximum `W_full` shows that the tree family cannot reach `K_req` at this
word.*

## 4. The pair ledger, the upper certificate and the higher-order terms

**Theorem 4.1 (the complete pair sum; computed exact, class 3 as the repaired
display).**

Table 3: the pair ledger at `F1_140` (every class, its exact count and its
exact sum):

| class | pairs | value |
|---|---|---|
| `NearNear` | 1770 | 0.004772078 |
| `NearFarSpread` | 19410 | 0.113648232 |
| `NearFarClose` | 930 | 0.017251919 |
| `FarFarSpread` | 47586 | 0.126308236 |
| `FarFarClose` | 9705 | 0.059550519 |
| `S_2` | 79401 | 0.321530984 |

The class-1, class-2 and class-4 sums reproduce the audited displays; class 3
is the repaired category-DP display and is independently reproduced by the
direct per-pair sum in the verifier; class 5 is new.

**Corollary 4.2 (the order-2 upper certificate; proved here from (I-O3B)
Theorem 2.1).** *`K <= A_2 = S_2`, i.e. `K <= 0.321530983717791`, hence
`0.006366766... <= K <= 0.321530983...` at `F1_140`.*

**Theorem 4.3 (the best order-3 constant and the exact gap; computed exact).**
*The best lower certificate the order-3 argument gives is
`K >= W_full = 0.006366766337923`. On the `Q` scale,
`Q = P - P_0 <= P + Sigma0 - p_loc - W_full <= 0.349478541742891`, against the
gate constant `(7/30 - s)/2 <= 0.101949042`: the exact gap is
`0.247529500357667`. In `K` units the gap is
`K_req - W_full = 0.246581820809...`.*

**Proposition 4.4 (the next higher-order terms; proved here from (I-O3B)
Theorem 3.1 and Proposition 3.2).** *With `A_m = sum_{k=2}^m (-1)^k S_k`:
`A_4 = A_3 + S_4` and `S_4 >= Quad_far = 0.000119026880... > 0`, so order 4
raises only the upper certificate (`K <= A_4`) and leaves the lower one
`A_3 = S_2 - S_3` unchanged; `A_5 = A_3 + (S_4 - S_5)` needs an upper bound on
`S_5`, of which the record has none (`S_5 >= Quint_far =
0.000001061094150...`); and every later lower certificate needs an upper bound
on an odd sum. With `S_2` exact, a three-term certificate
`alpha <= Sigma0 - S_2 + S_3` (i.e. `K >= S_2 - S_3`) would need
`S_3 < S_2 - K_req = 0.068582396570...`, while only
`S_3 >= Triple_far = 0.006261562929...` is known: the window is
`[0.006261562929..., 0.068582396570...)`.*

*Repair notes (2026-12-22, independent audit R-O5O3C-1--R-O5O3C-3).*
* **R-O5O3C-1** (Section 1, `(I-RES8)` row). `T_exact = 0` and `Psi = Psi_0` are
  (I-RES8) Lemma 3.1's far-singleton conclusion; Theorem 3.2 is the `RES'''`
  characterisation that uses it. The row is corrected (the same citation
  repair as R-O5QB-4 in the qbound note).
* **R-O5O3C-2** (Result (d), Proposition 4.4, Section 6, ledger). Several
  decimals used one-sidedly were nearest roundings that exceed the exact
  value: `Triple_far = 0.006261562929...` (written `...930`),
  `Quad_far = 0.000119026880...` (written `...881`) and
  `Quint_far = 0.000001061094150...` (written `...151`). They are replaced by
  truncated (safe) displays; no mathematical conclusion changes (the values
  are positive and every gap display stays below its exact value).
* **R-O5O3C-3** (Result (c), Theorem 4.3, Proposition 4.4, Section 6). The
  values `K_req - W_full = 0.246581820662077` and `S_2 - K_req =
  0.068582396718` were computed from the 9-decimal display `K_req =
  0.252948587`, not from `K_req`. With the exact `K_req` bracket they are
  `0.246581820809...` and `0.068582396570...`. The second is the sufficient
  upper bound on `S_3`, so the displayed `...718` was on the unsafe side; the
  repaired end `0.068582396570...` is below the exact bound.

## 5. What is not proved

* `K > K_req` on the band; `Psi_0 > s` on the far-singleton subclass of
  `RES' cap {1/3 < P <= c - 2 z_0 + s}`.
* `Q <= (7/30 - s)/2` at `P = 1/3` or on `{P > 1/3}`, or any `Q` upper bound
  below `(P - 1/10 - s)/2` on the band.
* An upper bound on `S_3` (or on any odd `S`), hence any evaluated order-3
  certificate beyond the exact tree; any evaluated order-5 certificate.
* `Psi > s` on `{1/3 < P <= c+s} cap RES'`; `RES'''` emptiness `(DICH)`;
  slice `(P-sound)` on the rest of `RES''`; `(P-complete)` on `U \ E_16`;
  `B > L`; composition into `X10'`.
* Any general lower bound or milestone completion.

## 6. Failed approaches

None is retried here; each is recorded so a later packet does not repeat it.

* *The tree/union family*: capped at `K` by (I-O3) Theorem 2.3; the exact
  maximum over the complete edge set is `W_full = 0.006366766`, `2.5%` of
  `K_req`. Completing the edge set changes it by `9.0 x 10^-8`; no tree can
  do better.
* *The three-term Bonferroni certificate*: needs `S_3 < 0.068582396`; the
  record has no upper bound on `S_3` (only `S_3 >= 0.006261562929...`).
* *The near-near three-origin input*: exactly `0.004772078` at `F1_140`,
  exhausted (x10-o5-order3-506.md Section 4).
* *The no-hit route*: proves the target only where `P[N = 0] >= z_need`,
  disjoint from `RES'''` ((I-F2) Lemma 2.3, (I-RES12)).
* *The recorded box*: satisfiable with `Psi_0 = -1/20 < s` ((I-RES14)
  Theorem 2.2); it forces `Q` above the target's end, not below it
  ((I-QB) Lemma 2.2).
* *The nearest exact `Q` frontier*: the closest exact approach to the `Q` gate
  constant is `0.004093` at `Y105` (I-QS); the float screen finds no higher
  above-gate `Q`.
* *The exact pair data alone*: `S_2` gives the upper certificate `K <=
  0.321531`, not a lower one; the order-2 ceiling ((I-JL) Theorem 3.1) says a
  bound depending only on pair data and upper bounds on intersections is at
  best the union bound.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o5_order3c.py` (standard library; the
`Word` class and the rigorous constant brackets of the merged O5 verifier
[verify_506_x10_o5_fs.py](verify_506_x10_o5_fs.py), the family word and the
hit marginal of [verify_506_x10_o5_order3.py](verify_506_x10_o5_order3.py) are
imported; exact `Fraction`/integer arithmetic in every exact decision; no
randomness; one process):

* `[0]` constants: `p_loc` two ways and as an exact fraction, the `ln 2` and
  `s(400)` brackets, `c`, `z_need`, the gate constant in
  `(0.101949, 0.101950)`, and `1 - p_loc - z_need = (7/30 - s)/2`;
* `[A]` the alternating expansion as exact algebra at every `j = 1..30`,
  `m = 2..8`, the remainder sign and the `j = 0` correction;
* `[B]` the structure of `F1_140` (length, `SING`, `c* = C`, `p = 1`,
  primitivity, exact cyclic runs, the far singleton);
* `[C]` the exact located masses: `f(d)` for every origin, `J(0,+-s)` with
  `J <= f`, `S_sum` and `Sigma0` against the audited displays, `f(0) = p_loc`;
* `[D]` the far sums: `Pair_far` and `Triple_far` against the audited
  displays, `Quad_far`, `Quint_far` and the strict decrease;
* `[E]` the complete edge set: the five class counts (`1770`, `19410`, `930`,
  `47586`, `9705`), the three audited class sums, the class-3 and class-5
  sums, and the total `79401 = C(399,2)`;
* `[F]` the two Kruskal trees on the same sorted list: the repaired baseline
  `W_tree` against `0.006366676148` (rounded down), the complete `W_full`,
  `W_full >= W_tree`, the cap `W_full <= K`, and `K` against its display;
* `[G]` the `S_2` ledger, `K <= S_2`, the `K_req` bracket, the tree and
  `Q`-side gaps `> 0.24`, the completeness ratio and the nonempty three-term
  window;
* `[P]` the note tables and the O5 gap-map paragraph, pinned by exact parsing
  of the cells (a cell is compared with the exact value at its printed
  precision, never by substring), with real semantic mutations shown to be
  caught.

Every block failure is fatal: `check` appends to `FAILS` and `main` returns
`1` when it is nonempty; the total check count is asserted. Peak memory is a
few hundred MB (the `79401`-edge list of exact fractions), well under the
`1.5 GB` limit; the default run is about `2.5` minutes on this host.

## 8. Gap-map update

*Gap-map update made by this packet:* a progress paragraph under O5 in
[m2-gap-map-506.md](m2-gap-map-506.md). The O5 label and `ENTRY E23` are
unchanged (OPEN).

## 9. Honesty

**Proved here (from the definitions and the labelled audited imports):**
Lemma 3.1 (classes 1-4 imported audited, class 5 sharpened), Lemma 3.2
(counts, computed exact), Theorems 3.3 and 3.4 (computed exact finite
certificates), Theorem 4.1 (computed exact), Corollary 4.2, Theorem 4.3
(computed exact), Proposition 4.4.

**Computed exact (finite instances):** at `F1_140`, the five class sums, the
complete pair sum `S_2`, both maximum spanning trees, and the gaps.

**Computed float (evidence only):** none; no proof line uses a float.

**Imported audited:** the Section 1 table at its scopes; the exact `P`,
`P_0` displays of `F1_140` (15-decimal roundings, carried with the rounding
radius `5 x 10^-16`); the 9-decimal displays of `Sigma0`, `K`, `K_req`,
`Pair_far`, `NearFar`, `Triple_far`, `T_star` and `NearFarClose` (carried with
their rounding radii).

**Open:** `K > K_req` on the band; `S_3`'s upper bound; any odd-sum upper
bound; `RES'''` emptiness; `(P-sound)` on the rest of `RES''`; `(P-complete)`
on `U \ E_16`; `B > L`; composition into `X10'`. No general lower bound is
claimed and no milestone is completed. O5 stays **OPEN**.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O5 at the gate: with the corrected tree certificate, what is the best
  constant the order-3 argument gives, does it reach
  `Q <= (7/30 - s)/2` at `P = 1/3`, and if not, what is the exact remaining
  gap and what does the next higher-order term give?
- **Result.** Goal 1 not closed. The repaired baseline tree is reproduced
  (`0.006366676148`) and the edge set is completed to all `79401` pairs: the
  exact maximum spanning tree is `W_full = 0.006366766338` (only
  `9.0 x 10^-8` above the baseline), so the tree family is exactly exhausted.
  The complete pair sum is `S_2 = 0.321530984`, giving the evaluated upper
  certificate `K <= S_2`. Exact remaining gap: `K_req - W_full =
  0.246581821` (`0.247529500` on the `Q` scale, against the gate
  `(7/30 - s)/2 = 0.101949041...`). Order 4 is an upper term only
  (`S_4 >= Quad_far`), order 5 needs an upper bound on `S_5`, and the
  three-term window is `S_3 in [0.006261562, 0.068582396)` with no upper bound
  on `S_3`.
- **Epistemic class.** Analytical research note with exact finite
  verification: structural lemmas from audited imports, exact finite
  certificates, exact values on an explicit word; unaudited, not
  Lean-checked, no milestone completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; Definition P/V; the Section 1 imports at their scopes and
  repaired forms.
- **Evidence.** Sections 2-4; `verify_506_x10_o5_order3c.py` (exact rational
  arithmetic in every exact decision, every count asserted, the check count
  and `OK` printed).
- **Failed approaches.** Section 6: the tree family (exhausted at
  `0.006366766`), the three-term certificate (no `S_3` upper bound), the
  near-near input (exhausted), the no-hit route (disjoint from `RES'''`), the
  recorded box (satisfiable), the `Q` frontier search.
- **Recommended next packet.** A rigorous upper bound on `S_3` (or any odd
  intersection sum) - the only missing side of the three-term certificate,
  now in the window `[0.006261562, 0.068582396)`; or a proof that
  `P[N = 0] >= z_need` on `RES'''`; or a counterexample where `Q` at the gate
  exceeds `(7/30 - s)/2` (none is known).
- **Branch and commit.** `research/506-s50-o5order3c-20261222`, based on
  `origin/optimal-noisy` (`a873b406`); signed commits per `AGENTS.md`, pushed
  to `origin` by the ssh URL.

# O5 at `B = L`: the alternating order ledger - why order 4 cannot strengthen the lower bound, and the certified tree certificate (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **research note, proved here modulo the labelled audited imports of
Section 1, plus exact finite verification; unaudited; it is not Lean-checked,
no general lower bound is claimed, no milestone completion is claimed, and the
universal O5 statement stays OPEN. O5 stays OPEN.**

Session 50, 2026-12-22, branch `research/506-s50-o5order3b-20261222`, based on
`origin/optimal-noisy` (`dc74b3f8`). This packet takes up the order-3 lower
bound of [x10-o5-order3-506.md](x10-o5-order3-506.md) (with its audit
[x10-o5-order3-506-review.md](x10-o5-order3-506-review.md), repairs
R-O5O3-1--R-O5O3-6 in force) and the order-2 ceiling of
[x10-o5-jointlaw-506.md](x10-o5-jointlaw-506.md) (with
[x10-o5-jointlaw-506-review.md](x10-o5-jointlaw-506-review.md), repairs
R-O5JL-1--R-O5JL-8 in force). It uses only the repaired forms of the merged
record: `s = sqrt(ln 2/(2L)) = 0.0294352505...` at `L = 400` (R-O5R9-1), the
res9 Corollary 3.2 condition as the first display only (R-O5R9-2), `Q` (not
`S1`) as the located step (R-O5R7-2, R-O5R8-2), `X6080 in RES''` (R-O5R9-5),
no `Tau = T_run` (R-O5R9-4), and no `Psi = s` crossing claim beyond a screen
(R-O5F-5, R-O5R11-2). Exactly `eps = 1/20`; no other noise rate is
considered, and the goal is unchanged.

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

* **(a) Goal 1 is not closed; the alternating structure of every order is
  settled and the order-4 term is shown not to enter the lower side.**
  * *Lemma 2.1 (the per-`j` identity; proved here).* For every integer
    `j >= 1` and every `m >= 2`,
    ```
        j - 1  =  sum_{k=2}^{m} (-1)^k C(j,k)  +  (-1)^{m+1} C(j-1,m) ,
    ```
    and `C(j-1,m) >= 0`.
  * *Theorem 2.1 (the alternating expansion; proved here).* With
    `A_m := sum_{k=2}^{m} (-1)^k S_k` and `E'[X] := E[X 1_{O_0} 1_{N_A >= 1}]` the expectation over the event
    `O_0` restricted to `N_A >= 1`,
    ```
        K  =  A_m  +  (-1)^{m+1} E'[C(N_A - 1, m)] .
    ```
    Hence `K >= A_m` for `m` odd and `K <= A_m` for `m` even: odd orders are
    lower certificates, even orders upper certificates.
  * *Theorem 3.1 (order 4 is an upper term only; proved here).*
    `A_4 = A_3 + S_4` with `S_4 >= Quad_far > 0` (the exact far product). The
    order-4 term therefore raises the upper certificate `A_4` and leaves the
    lower certificate `A_3 = S_2 - S_3` unchanged.
  * *Proposition 3.2 (what every later order gives; proved here).* For odd
    `m >= 5`, `A_m = A_3 + sum_{t=2}^{(m-1)/2} (S_{2t} - S_{2t+1})`. Every added
    pair needs an **upper** bound on the odd sum `S_{2t+1}`, and no upper bound
    on any odd `S` exists in the record (`S_3 >= Triple_far`,
    `S_5 >= Quint_far` are lower bounds). The order-5 term in particular gives
    `A_5 = A_3 + (S_4 - S_5)` with `S_4 >= Quad_far` and `S_5` unbounded above
    on record: it yields no evaluated lower bound.

* **(b) Computed exact at `F1_140` (Tables 1-3, Section 4).**
  * The far sums through order five: `Pair_far = 0.126308236`,
    `Triple_far = 0.006261563`, `Quad_far = 0.000119026881`,
    `Quint_far = 0.000001061094151`.
  * The maximum spanning tree over the certified edge set (near-near joint
    DPs, near-far products only at distance at least `31` from both origins,
    far-far spread products; Kruskal) is `W_tree = 0.006366676148`, a lower
    bound on the true maximum (the non-product near-far close edges are
    omitted), against the recorded star `T_star =
    0.005069709` and the cap `K = 0.262179576`. It is `2.52%` of
    `K_req = 0.252948587`: the gap `K_req - W_tree = 0.246581911`
    (`0.247529591` on the `Q` scale, where the certificate gives
    `Q <= 0.349478633` against the gate constant `(7/30 - s)/2 <=
    0.101949042`).
  * The exact pair lower bound `S_2 >= 0.261980464819` (Lemma 4.1: four of
    its five pair classes, class 5 omitted; the near-far close class is
    computed by the `R = 60` category DP, and the others are recomputed by
    the verifier from the recorded definitions). Since
    `S_3 >= Triple_far = 0.006261562930...`, a three-term certificate
    `alpha <= Sigma0 - Sum_pairs + Sum_triples` would need
    `S_3 < S_2 - K_req`, whose right side is at least `0.009031877`: the
    allowed window for `S_3` is `[0.006261562, S_2 - K_req)` and no upper
    bound on `S_3` exists.

* **(c) Status.** The far-singleton case of O5 is neither proved nor refuted;
  `RES''' = empty` is neither proved nor refuted; `(DICH)` is open; O5 stays
  **OPEN**; no milestone is completed.

**Not proved.** `K > K_req` uniformly on the band (equivalently `Psi_0 > s` on
the far-singleton subclass of `RES'`); `Q <= (7/30 - s)/2` at `P = 1/3`; an
upper bound on `S_3` (or on any odd `S`); the exact value of `S_2` (only the
lower bound above); `Psi > s` on `{1/3 < P <= c+s} cap RES'`; `RES'''`
emptiness; slice `(P-sound)` on the rest of `RES''`; `(P-complete)` on
`U \ E_16`; `B > L`; composition into `X10'`. No general lower bound is
claimed.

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
| (I-GATE) | if `P <= 1/3` then `ANCHOR` abstains except with probability `3 x 2^{-(u+2)} <= 2^-u`; slice `(P-sound)` with `C_0 <= 6 x 10^8` | [x10-o5-vote-506.md](x10-o5-vote-506.md) Thm. 4.1 as repaired (R-O5V-1) + [audit](x10-o5-vote-review-506.md) | imported audited |
| (I-Z) | `Z`-coordinate product law; independence on disjoint position sets | [x10-o5-mass-506.md](x10-o5-mass-506.md) Section 2 + [audit](x10-o5-mass-review-506.md) | imported audited |
| (I-RES8) | Theorem 2.1 (`RED_exact <=> Psi > 0 and 2L Psi^2 > ln 2`), Corollary 2.2 (`RES''' = {S in RES' : P > 1/3, Psi <= s}`), Corollary 2.3 (`Psi_0 <= s` on `RES'''`), Lemma 3.1 and Theorem 3.2 (far singleton: `T_exact = 0`, `Psi = Psi_0`) | [x10-o5-res8-506.md](x10-o5-res8-506.md) + [audit](x10-o5-res8-506-review.md) (R-O5R8-1--R-O5R8-7) | imported audited |
| (I-RES14) | Theorem 2.1 (the `RES'''` box incl. `Q > (7/30 - s)/2`) and Theorem 2.2 (the box is satisfiable at the exact tuple) | [x10-o5-res14-506.md](x10-o5-res14-506.md) + [review](x10-o5-res14-506-review.md) (R-O5R14-1) | imported audited |
| (I-JL) | Lemma 2.1 (clustering identity), Theorem 2.2 (`K` form), Theorem 3.1 (order-2 ceiling), Corollary 3.2, and the exact order-3 terms `Pair_far`, `NearFar`, `Triple_far` | [x10-o5-jointlaw-506.md](x10-o5-jointlaw-506.md) + [audit](x10-o5-jointlaw-506-review.md) (R-O5JL-1--R-O5JL-8) | imported audited |
| (I-O3) | Lemma 2.2 (Hunter tree with triple weights) and Theorem 2.3 (the tree cap `w(T) <= K`) | [x10-o5-order3-506.md](x10-o5-order3-506.md) + [audit](x10-o5-order3-506-review.md) (R-O5O3-1--R-O5O3-6) | imported audited |
| (I-FS) | Lemma 2.1 (`Q` form) and Lemma 2.2 (saturation at a far counter) | [x10-o5-fs-506.md](x10-o5-fs-506.md) + [audit](x10-o5-fs-506-review.md) (R-O5F-1--R-O5F-8) | imported audited |
| (I-F2) | Lemma 2.3 (the no-hit threshold) and Theorem 2.6 (the exact obstruction) | [x10-o5-far2-506.md](x10-o5-far2-506.md) + [audit](x10-o5-far2-506-review.md) (R-O5F2-1--R-O5F2-3) | imported audited |
| (I-QS) | Lemma 2.3 (the `P_0` line) and the exact `Q` search | [x10-o5-qsearch-506.md](x10-o5-qsearch-506.md) + [audit](x10-o5-qsearch-506-review.md) (R-O5QS-1--R-O5QS-2) | imported audited |
| (I-QB) | Lemma 2.2 (the box's `Q` line) and Proposition 2.4 (a sufficient `Q` bound) | [x10-o5-qbound-506.md](x10-o5-qbound-506.md) + [audit](x10-o5-qbound-506-review.md) (R-O5QB-1--R-O5QB-5) | imported audited |
| (I-RES12) | Theorem 2.3 (`P[N = 0] < z_need` on `RES'''`) | [x10-o5-res12-506.md](x10-o5-res12-506.md) + [review](x10-o5-res12-506-review.md) (R-O5R12-1--R-O5R12-2) | imported audited |

No unaudited statement is used as a premise. The exact constant
`p_loc = 2019089894973348173767/2621440000000000000000 = (19/20)^16 (7/4) =
16 q^16 - 15 q^17 = 0.770221670140...` (`q = 19/20`) is recomputed in the
verifier two ways.

## 2. The alternating expansion

Fix a word `S in SING` and write `P_j = P[N_A = j, O_0]` (`j >= 0`), so
`S_k = sum_j C(j,k) P_j`, `K = sum_j (j-1)_+ P_j` and `P[N_A >= 1] = alpha`.

**Lemma 2.1 (the per-`j` identity; proved here).** *For every integer `j >= 1`
and every `m >= 2`,*
```
    j - 1  =  sum_{k=2}^{m} (-1)^k C(j,k)  +  (-1)^{m+1} C(j-1,m) ,
```
*and `C(j-1,m) >= 0`.*

*Proof.* The standard identity `sum_{k=0}^{m} (-1)^k C(j,k) = (-1)^m C(j-1,m)`
gives `sum_{k=2}^{m} (-1)^k C(j,k) = (-1)^m C(j-1,m) - 1 + j`, and moving the
last term to the left gives the display. `C(j-1,m) >= 0` because `j-1 >= 0`.
`[]`

**Theorem 2.1 (the alternating expansion; proved here from Lemma 2.1).**
*With `A_m := sum_{k=2}^{m} (-1)^k S_k` and `E'[X] := E[X 1_{O_0} 1_{N_A >= 1}]`,*
```
    K  =  A_m  +  (-1)^{m+1} E'[C(N_A - 1, m)] .
```
*Hence `K >= A_m` for `m` odd and `K <= A_m` for `m` even.*

*Proof.* Multiply Lemma 2.1 by `P_j` and sum over `j >= 1`: the left side is
`sum_{j>=1} (j-1) P_j = K` (the `j = 0` term of `(j-1)_+` is `0`), the first
right sum is `sum_{k=2}^m (-1)^k S_k = A_m` (the `j = 0` row contributes
`C(0,k) = 0` for `k >= 2`), and the last is the displayed expectation. The
sign claim is `C(j-1,m) >= 0` on `j >= 1`. `[]`

*Remark 2.1a.* For `m = 3`: `K = S_2 - S_3 + E'[C(N_A-1,3)]`, i.e.,
`alpha <= Sigma0 - Sum_pairs + Sum_triples` (the Bonferroni-3 upper bound for
the union `alpha`). For `m = 4`: `K = S_2 - S_3 + S_4 - E'[C(N_A-1,4)]`.

## 3. The order-4 term

**Theorem 3.1 (order 4 is an upper term only; proved here).** *At every word,*
```
    A_4 - A_3  =  S_4  >=  Quad_far  :=  p_loc sum_{far quadruples} f(a) f(b) f(c) f(d)  > 0 ,
```
*with the sum over four-element sets of origins pairwise at cyclic distance at
least `31` (hence also from `0`). In particular `K <= A_4` and `K >= A_3`, and
the order-4 term does not change the lower certificate `A_3 = S_2 - S_3`.*

*Proof.* `A_4 - A_3 = (-1)^4 S_4 = S_4`, and `S_4 >= Quad_far` because the
disjoint-window sets contribute exactly `p_loc prod f` by (I-Z) (each 16-window
is a function of disjoint position sets, all pairwise at distance at least
`31`). The signs are Theorem 2.1 at `m = 3, 4`. `[]`

**Proposition 3.2 (what every later order gives; proved here).** *For odd
`m = 2t+1 >= 5`,*
```
    A_m - A_3  =  sum_{t'=2}^{t} (S_{2t'} - S_{2t'+1}) .
```
*Every added pair contains an odd sum `S_{2t'+1}` with a negative coefficient.
The record has lower bounds on the odd sums (`S_3 >= Triple_far`,
`S_5 >= Quint_far`, Theorem 3.1's far products) and no upper bound on any of
them. Hence no order `m >= 4` term yields an evaluated lower bound beyond
`A_3`'s.*

*Proof.* The display is the definition of `A_m`. To lower-bound `S_{2t'} -
S_{2t'+1}` one needs an upper bound on `S_{2t'+1}`; the far triples/quadruples
give only `S_{2t'+1} >=` the far product (nonnegative disjoint-window terms).
`[]`

*Remark 3.2a.* This is the order-3 analogue of the order-2 ceiling
((I-JL) Theorem 3.1): the moment hierarchy alternates, and every improvement of
the lower side must pass through an upper bound on an odd intersection sum,
which the model does not supply (its multi-origin values are exact products on
disjoint windows and lower bounds in general). `Quad_far = 0.000119027` and
`Quint_far = 0.000001061` at `F1_140` (Table 1) show the scale of the two sides.

## 4. Exact results

**Computed exact** (standard library only, `Fraction`/integer arithmetic, no
randomness; the values are exact rationals rounded at the shown precision by
exact rational rounding; the near-near joint DPs are the pending-mask DP of
[verify_506_x10_o5_order3.py](verify_506_x10_o5_order3.py), the `R = 60`
category DP and the Kruskal pass are in
[verify_506_x10_o5_order3b.py](verify_506_x10_o5_order3b.py)).

Table 1: the exact far sums at `F1_140` (`p_loc sum` over pairwise-far origin
sets, (I-Z)):

| term | value |
|---|---|
| `Pair_far` | 0.126308236 |
| `Triple_far` | 0.006261563 |
| `Quad_far` | 0.000119026881 |
| `Quint_far` | 0.000001061094151 |

Table 2: the tree certificate at `F1_140` (`W_tree` is the maximum spanning
tree over the certified edge set: all `1770` near-near joint weights, the
near-far products at distance at least `31` from both origins, and the far-far
spread products; near-far and far-far pairs at distance at most `30`, and the
near residues `L-30..L-1` in the near-far loop, are not products and are
omitted, so `W_tree` is a lower bound on the true maximum):

| quantity | value |
|---|---|
| `T_star` | 0.005069709 |
| `W_tree` | 0.006366676148 |
| `K` | 0.262179576 |
| `K_req` | 0.252948587 |

Table 3: the pair ledger at `F1_140` (the four classes of Lemma 4.1 used by the
lower bound, class 5 omitted; the last row is
`NearNear + NearFar + Pair_far + NearFarClose`, displayed rounded - its safe
floor is `0.261980464819`):

| term | value |
|---|---|
| `NearNear` | 0.004772078 |
| `NearFar` | 0.113648232 |
| `NearFarClose` | 0.017251919 |
| `S_2 lower` | 0.261980464820 |

**Lemma 4.1 (the pair classes; proved here).** *Every unordered pair
`{a,b}` of nonzero origins is in exactly one class: (1) both near
(`|a|,|b| <= 30`), (2) one near and `|a-b| >= 31`, (3) one near and
`|a-b| <= 30`, (4) both far and `|a-b| >= 31`, (5) both far and
`|a-b| <= 30`. On classes 1, 2, 4 and 5 the value of `P[O_0 cap O_a cap O_b]`
is respectively a joint DP, `J(0,a) f(b)`, `p_loc f(a) f(b)` and a joint DP;
class 3 is a joint event over a span of at most `90` positions.*

*Proof.* The classes are a partition by the near/far status and the pairwise
distance. Class 2: `O_0, O_a` overlap but `O_b` is disjoint from both, so
`P = J(0,a) f(b)`. Class 4: all three windows pairwise disjoint, so
`P = p_loc f(a) f(b)`. Class 3: `|a| <= 30`, `|b-a| <= 30` give
`|b| <= 60`, and the union of the three windows spans at most `91` positions.
Class 5: `O_0` is disjoint from `O_a, O_b`. `[]`

*Repair notes (2026-12-22, independent audit R-O5O3B-1--R-O5O3B-6).*
* **R-O5O3B-1** (Result (b), Table 2, Section 4, Section 6, ledger, gap map).
  The tree's near-far loop ran over `b = 1..L-1` and skipped only the signed
  near set, so the positive representatives `b = L-30..L-1` were treated as
  far origins and given the product `J(a) f(b)`. They are the near residues
  `-30..-1`; the product is not the three-origin probability there, and on the
  selected tree it overestimates `30` edges by `4.622406 x 10^-6` in total.
  With those duplicates removed the certified tree is `W_tree =
  0.006366676148`, not `0.006371297532`; the dependent displays are corrected
  (`K_req - W_tree = 0.246581911`, `Q <= 0.349478633`, `Q`-gap `0.247529591`,
  `2.52%` unchanged). The conclusion - far from the target - is unchanged.
* **R-O5O3B-2** (Result (b), Section 4, ledger, gap map). Rounding directions
  were wrong where a displayed number was used as a one-sided bound:
  `S_2 >= 0.261980464820` (exact `0.261980464819634...`),
  `S_2 - K_req >= 0.009031878` (`0.009031877672...`),
  `S_3 >= Triple_far = 0.006261563` (`0.006261562929...`),
  `(7/30 - s)/2 <= 0.101949041` (`0.101949041385...`),
  `Q <= 0.349474011` (`0.349474011257...`) are replaced by safe displays
  `0.261980464819`, `0.009031877`, `0.006261562930...`, `0.101949042` and
  `0.349478633`; the gaps `0.246577289` and `0.247524970` are replaced by
  `0.246581911` and `0.247529591`.
* **R-O5O3B-3** (Section 1). `(I-F2)`, `(I-QS)` and `(I-RES12)` were used in
  Section 6 but not declared in the import table; the three audited rows are
  added.
* **R-O5O3B-4** (Result (b), Table 3). Lemma 4.1 has five pair classes; the
  lower bound uses four of them and omits class 5 (both far and close). The
  wording now says so, and Table 3 notes that the last cell is a rounded
  display whose safe floor is `0.261980464819`.
* **R-O5O3B-5** (packet verifier). `[E]` now skips the near residues in the
  near-far loop (the repair above); `[P]` no longer pins the wrong `S_2` token,
  parses every decimal of the gap paragraph against an exact value, and pins
  statement-level claims with statement-level mutations. The check count is
  updated.
* **R-O5O3B-6** (gap map). The O5 paragraph now carries the corrected
  `W_tree`-dependent values and `S_2 >= 0.261980464819` (the earlier
  `0.261980464538` was a transcription error); it stays labelled unaudited.

**What the exact values decide.**

* *The tree is the best evaluated order-3 certificate and it is far from the
  target.* `W_tree = 0.006366676` is the best certified lower bound on `K` the
  Hunter family gives on the computed edge set (it dominates the recorded star
  `0.005069709` by `0.001297`), and `K_req - W_tree = 0.246581911`. On the `Q`
  scale the certificate reads `Q <= 0.349478633` at `F1_140` against the gate
  constant `(7/30 - s)/2 <= 0.101949042`, a gap of `0.247529591`. The cap
  `w(T) <= K` ((I-O3) Theorem 2.3) is `0.262179576 > K_req`, so the cap alone
  does not exclude the tree route at this word; the exact value does not
  approach it.
* *The pair side does not exclude the three-term certificate.* The exact
  classes give `S_2 >= 0.261980464819 > K_req`. A three-term certificate needs
  `S_2 - S_3 > K_req`, i.e., `S_3 < S_2 - K_req`, and with the lower bounds
  `S_2 - K_req >= 0.009031877` and `S_3 >= 0.006261562` the window is
  `[0.006261562, S_2 - K_req)`. No upper bound on `S_3` exists, so the
  certificate is neither proved nor excluded.
* *The order-4 cell.* `A_4 = A_3 + S_4 >= A_3 + 0.000119027`: the upper
  certificate moves up by at least the far quadruple sum, away from `K`, while
  the lower certificate `A_3` is untouched.

## 5. What is not proved

* `K > K_req` on the band; `Psi_0 > s` on the far-singleton subclass of
  `RES' cap {1/3 < P <= c - 2 z_0 + s}`.
* `Q <= (7/30 - s)/2` at `P = 1/3`, or any `Q` upper bound below
  `(P - 1/10 - s)/2` on the band.
* An upper bound on `S_3` (or on any odd `S`), hence any evaluated
  order-3 certificate beyond the tree; the exact value of `S_2`.
* `Psi > s` on `{1/3 < P <= c+s} cap RES'`; `RES'''` emptiness `(DICH)`;
  slice `(P-sound)` on the rest of `RES''`; `(P-complete)` on `U \ E_16`;
  `B > L`; composition into `X10'`.
* Any general lower bound or milestone completion.

## 6. Failed approaches

None is retried here; each is recorded so a later packet does not repeat it.

* *The tree/union family*: capped at `K` by (I-O3) Theorem 2.3; the certified
  tree lower bound over the computed edge set is `0.006366676`, `2.5%` of
  `K_req`.
* *The near-near three-origin input*: exactly `0.004772078` at `F1_140`
  ([x10-o5-order3-506.md](x10-o5-order3-506.md) Section 4), the largest
  near-near edge below `5 x 10^{-5}` (computed here in `[E]`); exhausted
  there.
* *The three-term Bonferroni certificate*: needs `S_3 < S_2 - K_req`; the pair
  side gives `S_2 - K_req >= 0.009032` and the triple side gives
  `S_3 >= 0.006262`, with no upper bound on `S_3` (Section 4).
* *The no-hit route*: proves the target only where `P[N = 0] >= z_need`,
  disjoint from `RES'''` ((I-F2) Lemma 2.3, (I-RES12)).
* *The recorded box*: satisfiable with `Psi_0 = -1/20 < s` ((I-RES14)
  Theorem 2.2, (I-F2) Theorem 2.6); it forces `Q` above the target's end, not
  below it ((I-QB) Lemma 2.2).
* *The nearest exact `Q` frontier*: the closest exact approach to the `Q` gate
  constant is `0.004093` at `Y105` (I-QS), and the float screen finds no higher
  above-gate `Q`.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o5_order3b.py` (standard library; the
`Word` class and the rigorous constant brackets of the merged O5 verifier
[verify_506_x10_o5_fs.py](verify_506_x10_o5_fs.py) and the pending-mask DP of
[verify_506_x10_o5_order3.py](verify_506_x10_o5_order3.py) are imported; exact
`Fraction`/integer arithmetic in every exact decision; no randomness; one
process):

* `[0]` constants: `p_loc` two ways and as an exact fraction, the `ln 2` and
  `s(400)` brackets, `c`, `z_need`, the gate constant in
  `(0.101949, 0.101950)`, and the identity
  `1 - p_loc - z_need = (7/30 - s)/2` at both brackets of `s`;
* `[A]` the alternating expansion as exact algebra: Lemma 2.1 at every
  `j = 1..30` and `m = 2..8`, the remainder sign, the `j = 0` correction, and
  `C(j,2) - (j-1) = C(j-1,2)`;
* `[B]` the structural facts of `F1_140` (length, `SING`, `c* = C`, `p = 1`,
  primitivity, exact cyclic runs, the far singleton);
* `[C]` the exact located masses at `F1_140`: `f(d)` for every origin,
  `J(0,+-d)` with `J <= f`, `S_sum` and `Sigma0` against the audited displays,
  and `K` against its audited cell;
* `[D]` the far sums: `339` far origins, `Pair_far` and `Triple_far` against
  the audited displays, `Quad_far`, `Quint_far` and the strict decrease;
* `[E]` the tree: the `1770` near-near joint weights, the near-far and
  far-far spread products, Kruskal, the exact weight, the cap against `K`, the
  recorded star reproduced edge by edge, and `W_tree >= T_star`;
* `[F]` the `R = 60` category DP (`P[O_0] = p_loc`, its near-near moment equal
  to the `R = 30` DP), the spread part by exact products, the near-far close
  class, and the pair lower bound against `K_req`;
* `[G]` the gap arithmetic: the `K_req` bracket containing the audited ledger
  value, the tree gap `> 0.24`, the `Q`-side gap `> 0.24`, and the tree below
  `3%` of `K_req`.

Every block failure is fatal: `check` appends to `FAILS` and `main` returns
`1` when it is nonempty; the total check count is asserted. Peak memory is a
few hundred MB (the edge list of about `69000` exact fractions and the state
dictionaries), well under the `1.5 GB` limit; the default run is under two
minutes on this host (about `46` s for the joint-weight and Kruskal blocks).

## 8. Gap-map update

*Gap-map update made by this packet:* a progress paragraph under O5 in
[m2-gap-map-506.md](m2-gap-map-506.md). The O5 label and `ENTRY E23` are
unchanged (OPEN).

## 9. Honesty

**Proved here (from the definitions and the labelled audited imports):**
Lemma 2.1, Theorem 2.1 (the alternating expansion and its signs), Theorem 3.1
(order 4 is an upper term only), Proposition 3.2 (every later order needs an
odd-sum upper bound), Lemma 4.1 (the pair classes).

**Computed exact (finite instances):** at `F1_140`, the far sums through
order five; the maximum spanning tree weight over the certified edge set and
the star; the near-far close class and the pair lower bound; the `R = 60`
category-DP cross-checks.

**Computed float (evidence only):** none; no proof line uses a float.

**Imported audited:** the Section 1 table at its scopes; the exact `P`, `P_0`
displays of `F1_140` (15-decimal roundings, carried with the rounding radius
`5 x 10^-16`); the 9-decimal displays of `Sigma0`, `K`, `K_req`, `Pair_far`,
`NearFar`, `Triple_far` and `T_star` (carried with their rounding radii).

**Open:** `K > K_req` on the band; `S_3`'s upper bound; `S_2`'s exact value;
`RES'''` emptiness; `(P-sound)` on the rest of `RES''`; `(P-complete)` on
`U \ E_16`; `B > L`; composition into `X10'`. No general lower bound is
claimed and no milestone is completed. O5 stays **OPEN**.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O5 at the gate: strengthen the order-3 lower bound to reach
  `Q <= (7/30 - s)/2` at `P = 1/3` - or give the exact best constant the
  order-3 argument yields with the exact gap - and if that fails, add the next
  higher-order term and state exactly what it gives.
- **Result.** Goal 1 not closed. Proved: the alternating expansion
  `K = A_m + (-1)^{m+1} E'[C(N_A-1,m)]` (lower certificates at odd `m`, upper
  at even `m`); the order-4 term is an upper term only
  (`A_4 - A_3 = S_4 >= Quad_far = 0.000119027 > 0`); every order `>= 5` lower
  certificate needs an upper bound on an odd intersection sum, which the
  record does not have. Computed exact: the far sums through order five; the
  best certified tree lower bound over the computed edge set
  `W_tree = 0.006366676148`
  (recorded star `0.005069709`, cap `K = 0.262179576`), i.e. `2.52%` of
  `K_req = 0.252948587`, gap `0.246581911` (`0.247529591` on the `Q`
  scale against `(7/30 - s)/2 <= 0.101949042`); and the pair lower bound
  `S_2 >= 0.261980464819 > K_req`, which leaves the three-term certificate
  undecided with the narrow window
  `[0.006261562, S_2 - K_req)`, `S_2 - K_req >= 0.009031877`.
- **Epistemic class.** Analytical research note with exact finite
  verification: two structural theorems from audited imports, one exact
  finite certificate, exact values on an explicit word; unaudited, not
  Lean-checked, no milestone completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; Definition P/V; the Section 1 imports at their scopes.
- **Evidence.** Sections 2-4; `verify_506_x10_o5_order3b.py` (blocks `[0]`,
  `[A]`, `[B]`, `[C]`, `[D]`, `[E]`, `[F]`, `[G]`, exact rational arithmetic in
  every exact decision, the check count and `OK` printed).
- **Failed approaches.** Section 6: the tree/union family (capped at `K`,
  certified `0.006366676`), the near-near three-origin input (exhausted), the
  three-term certificate (needs an `S_3` upper bound), the no-hit route
  (disjoint from `RES'''`), the recorded box (satisfiable), the `Q` frontier
  search (closest exact approach `0.004093`).
- **Recommended next packet.** A rigorous upper bound on `S_3` (the only
  missing side of the three-term certificate) or on any odd intersection sum -
  e.g. a fourth-order intersection upper bound from disjoint-window products
  plus a certified near-block DP; or the exact value of `S_2` (the far-far
  close sum with a full-width pending mask); or a counterexample where `Q` at
  the gate exceeds `(7/30 - s)/2` (none is known).
- **Branch and commit.** `research/506-s50-o5order3b-20261222`, based on
  `origin/optimal-noisy` (`dc74b3f8`); signed commits per `AGENTS.md`, pushed
  to `origin` by the ssh URL.

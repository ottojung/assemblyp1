# O5 at `B = L`: the general order-`k` certificate for `Q` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, entry E23)

Status: **research note, proved here modulo the labelled audited imports of
Section 1, plus exact finite verification; unaudited; it is not Lean-checked,
no general lower bound is claimed, no milestone completion is claimed, and the
universal O5 statement stays OPEN. O5 stays OPEN.**

Session 50, 2026-12-22, branch `research/506-s50-o5orderk-20261222`, based on
`origin/optimal-noisy`. This packet takes up the alternating order expansion of
[x10-o5-order3b-506.md](x10-o5-order3b-506.md) (with its independent audit
[x10-o5-order3b-506-review.md](x10-o5-order3b-506-review.md), repairs
R-O5O3B-1--R-O5O3B-6 in force), the completed order-3 tree of
[x10-o5-order3c-506.md](x10-o5-order3c-506.md) (with audit
[x10-o5-order3c-506-review.md](x10-o5-order3c-506-review.md), repairs
R-O5O3C-1--R-O5O3C-4), the order-4 term of
[x10-o5-order4-506.md](x10-o5-order4-506.md) (with audit
[x10-o5-order4-506-review.md](x10-o5-order4-506-review.md), repairs
R-O5O4-1--R-O5O4-5), and the order-2 ceiling of
[x10-o5-jointlaw-506.md](x10-o5-jointlaw-506.md) (with audit
[x10-o5-jointlaw-506-review.md](x10-o5-jointlaw-506-review.md), repairs
R-O5JL-1--R-O5JL-8). It uses only the repaired forms of the merged record:
`s = sqrt(ln 2/(2L)) = 0.0294352505...` at `L = 400` (R-O5R9-1), `Q` (not `S1`)
as the located step (R-O5R7-2, R-O5R8-2), `X6080 in RES''` (R-O5R9-5), no
`Tau = T_run` (R-O5R9-4), the safe truncated far-sum displays (R-O5O3C-2) with
the `K_req`-derived gap displays (R-O5O3C-3), and the repaired order-4 ceiling
`Q_lb4 <= Q <= 0.349478541742891` (R-O5O4-1). Exactly `eps = 1/20`; no other
noise rate is considered, and the goal is unchanged.

## 0. Result

At the slice `B = L`, `L >= 400`, `S in SING` with `c*` the least singleton
letter at `p`, `Z`-coordinates `Z[t] = S[p+t]`, `O_d` the event "origin `d` is
hit", `N` the number of hit origins, `N_A = N - 1` on `O_0`,
`P_d = P[all hit origins = d]`, `P = sum_d P_d = P[N = 1]`,
`P_0 = P[N = 1, origin 0]`, `p_loc = P[O_0] = 0.770221670140...`,
`J(0,d) = P[O_0 cap O_d]`, `Sigma0 = sum_{d != 0} J(0,d)`,
`alpha = P[N >= 2, O_0] = p_loc - P_0`, `K = Sigma0 - alpha`,
`Q = P - P_0`, `Psi_0 = 2 P_0 - P - 1/10`,
`s = sqrt(ln 2/(2L))`,
`S_k := sum_{|A| = k} P[O_0 cap bigcap_{a in A} O_a] = E[C(N_A, k) 1_{O_0}]`
(`k >= 1`, `S_1 = Sigma0`),
`A_k := sum_{j=2}^{k} (-1)^j S_j` (`k >= 2`),
`K_req := Sigma0 + (P + 1/10 + s - 2 p_loc)/2`,
`Q_box := (P - 1/10 - s)/2`,
`B_k := P - p_loc + Sigma0 - A_k`:

* **(a) Goal 1: the general order-`k` certificate for `Q`, stated exactly and
  proved with exact constants.** Theorem 2.1 (the alternating expansion):
  ```
      K = A_k + (-1)^{k+1} E'[C(N_A - 1, k)] ,
      E'[X] := E[X 1_{O_0} 1_{N_A >= 1}] .
  ```
  hence `K >= A_k` for `k` odd and `K <= A_k` for `k` even. Turning the two
  `K` bounds into `Q` bounds through `Q = P - p_loc + Sigma0 - K`:
  ```
      k odd:   Q <= B_k              (Q upper certificate),
      k even:  Q >= B_k              (Q lower certificate),
      B_k - Q_box = K_req - A_k      (all k).
  ```
  The target `Q < Q_box` (equivalently `Psi_0 > s`) therefore requires, at an
  odd order, `A_k > K_req`; at an even order the certificate points the wrong
  way (a `Q` lower bound).

* **(b) The pattern from orders 2, 3, 4 (instantiated, exact constants).**
  * Order 2 (`k = 2`, even): `A_2 = S_2`, `K <= S_2`, `Q >= B_2`.
    At `F1_140`, `S_2 = 0.321530983717791` exactly (imported audited,
    (I-O3c) Theorem 4.1), so `K <= 0.321530983717791`, far above
    `K_req = 0.252948587...`. The order-2 ceiling ((I-JL) Theorem 3.1):
    no function of the two-point data `J(0,d)`, even with upper bounds on
    intersections, certifies `K > 0` beyond the union bound, so order 2 gives
    no `Q` upper bound. Wrong direction for the target.
  * Order 3 (`k = 3`, odd): `A_3 = S_2 - S_3`, `K >= A_3`, `Q <= B_3`.
    Since `S_3` has no evaluated value, the certificate is evaluated through
    the tree: `K >= W_full` gives `Q <= P - p_loc + Sigma0 - W_full`.
    Best evaluated `Q` upper bound:
    `Q <= 0.349478541742891` (imported audited, (I-O3c) Theorem 4.3).
  * Order 4 (`k = 4`, even): `A_4 = A_3 + S_4`, `K <= A_4`,
    `Q >= B_4 = B_3 - S_4`. The order-4 term
    `A_4 - A_3 = S_4 >= Quad_far > 0` (Theorem 3.3) raises the *upper*
    certificate for `K` and *lowers* the `Q` lower end. Order 4 gives no `Q`
    upper bound; every even order has the same sign.

* **(c) Best constant for every `k`, and the exact gap to the gate.**
  The gate is `G := (7/30 - s)/2`; at `L = 400`, `G <= 0.101949042`
  (imported audited bracket), and `Q <= 1/10` suffices for the target
  ((I-QB) Proposition 2.4) but is not reached.
  | `k` | parity | certificate | best constant it gives | vs gate |
  |---|---|---|---|---|
  | `2` | even | `Q >= B_2`, `K <= S_2` | lower bound only | n/a (wrong direction) |
  | `3` | odd | `Q <= B_3` (via `K >= W_full`) | `Q <= 0.349478541742891` | gap `0.247529500357667` **(best)** |
  | `4` | even | `Q >= B_4 = B_3 - S_4` | lower bound only | n/a (wrong direction); `S_4 >= Quad_far = 0.000119026880715... > 0` |
  | odd `k >= 5` | odd | `Q <= B_k` | obstructed (Goal 2) | n/a (obstructed) |
  | even `k >= 6` | even | `Q >= B_k` | lower bound only | n/a (wrong direction) |
  The best constant the pattern gives, at `k = 3`, is `0.349478541742891`,
  against `G <= 0.101949042`, an exact gap of
  `0.247529500357667` (`K_req - W_full = 0.246581820809...` in `K` units).
  It neither reaches the gate nor even `1/10`.

* **(d) Goal 2: the exact obstruction.** At odd `k >= 5`,
  `B_k = B_{k-2} - S_{k-1} + S_k`, so `B_k < B_{k-2}` (a tighter `Q` upper
  bound) requires `S_{k-1} > S_k`, i.e. an **upper bound on the odd sum**
  `S_k`. The record supplies only *lower* bounds on the odd sums
  (`S_3 >= Triple_far = 0.006261562929...`, `S_5 >= Quint_far =
  0.000001061094150...`, Theorem 3.1's far products) and no upper bound on any
  odd intersection sum (Corollary 3.2 of the joint-law note: functions of the
  two-point data plus intersection upper bounds cannot beat the union bound;
  the model's multi-origin values are exact disjoint-window products and lower
  bounds in general). Hence every order-`k >= 5` upper certificate is
  obstructed by the missing odd-sum upper bounds: the order-3 value
  `0.349478541742891` remains the best certified `Q` upper bound, and even an
  unobstructed order-5 gain would be bounded by a far product (~`1e-4`),
  nowhere near the `0.2475` gap. At `F1_140` the three-term window is
  `S_3 in [0.006261562929..., S_2 - K_req) = [0.006261562929..., 0.068582396570...)`,
  with no upper bound on `S_3`. Even orders give `Q` lower bounds (wrong
  direction); order 4's obstruction is exact: `A_4 - A_3 = S_4 >= Quad_far >
  0` (`Quad_far = 0.000119026880715...` at `F1_140`).

* **(e) Status.** The far-singleton case of O5 is neither proved nor refuted;
  `RES''' = empty` is neither proved nor refuted; `(DICH)` is open; O5 stays
  **OPEN**; no milestone is completed.

**Not proved.** `K > K_req` uniformly on the band (equivalently `Psi_0 > s`
on the far-singleton subclass of `RES'`); `Q <= (7/30 - s)/2` at `P = 1/3` or
on `{P > 1/3}`; an upper bound on `S_3` or on any odd `S`; `Psi > s` on
`{1/3 < P <= c+s} cap RES'`; `RES'''` emptiness; slice `(P-sound)` on the
rest of `RES''`; `(P-complete)` on `U \ E_16`; `B > L`; composition into
`X10'`. No general lower bound is claimed.

The universal O5 statement stays **OPEN**; O5 stays **OPEN.**

## 1. Setting and imports

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`s = sqrt(ln 2/(2L))`, `L >= 400` for the slice statements, `u >= 3`, and
`C_506`, `H_10`, `N*`, Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) (imported
audited). At the slice `C_506(L) = H_10(L)` is the set of primitive length-`L`
words and one read has law
`q_S(y) = (1/L) sum_x prod_i K(S_{x+i}, y_i)` on cyclic words.

The model in one paragraph (imported; restated to fix notation): for `S in
SING` with `c*` the least singleton letter at `p`, the anchor windows are
`W_j = S[p-j .. p-j+15]`, `j = 0..15`; a hit of a read `Y` is a pair `(j,t)`
with `Y[t..t+15] = W_j`, its origin is `t+j`, and a read is *located* if all
its hit origins coincide. In `Z`-coordinates (`Z[v]` a noisy copy of
`S[p+v]`, `K` as above) a hit at origin `d` is a `16`-window containing `d`
on which the read matches the truth shifted by `d`. `N` is the number of
distinct hit origins of one read.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P/V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-DEF) | `ANCHOR`, `SING`, `H^(16)`, located reads, hit origins, `O(nL)` length-blind work, located-count gate | [x10-anchor-506.md](x10-anchor-506.md) + audit | imported audited |
| (I-Z) | `Z`-coordinate product law; independence on disjoint position sets | [x10-o5-mass-506.md](x10-o5-mass-506.md) Section 2 + [audit](x10-o5-mass-review-506.md) | imported audited |
| (I-FS) | Lemma 2.1 (`Q` form `Psi_0 = P - 2Q - 1/10 = P_0 - Q - 1/10`) and Lemma 2.2 (saturation at a far counter) | [x10-o5-fs-506.md](x10-o5-fs-506.md) + [audit](x10-o5-fs-506-review.md) (R-O5F-1--R-O5F-8) | imported audited |
| (I-JL) | Lemma 2.1 (clustering identity), Theorem 2.2 (`K` form), Theorem 3.1 (order-2 ceiling), Corollary 3.2, the order-3 terms `Pair_far`, `NearFar`, `Triple_far` | [x10-o5-jointlaw-506.md](x10-o5-jointlaw-506.md) + [audit](x10-o5-jointlaw-506-review.md) (R-O5JL-1--R-O5JL-8) | imported audited |
| (I-O3) | Lemma 2.2 (Hunter tree with triple weights) and Theorem 2.3 (the tree cap `w(T) <= K`) | [x10-o5-order3-506.md](x10-o5-order3-506.md) + [audit](x10-o5-order3-506-review.md) (R-O5O3-1--R-O5O3-6) | imported audited |
| (I-O3B) | Theorem 2.1 (the alternating expansion and its signs), Theorem 3.1 (order 4 is an upper term only), Proposition 3.2 (later orders need odd-sum upper bounds), Lemma 4.1 (the five pair classes) | [x10-o5-order3b-506.md](x10-o5-order3b-506.md) + [audit](x10-o5-order3b-506-review.md) (R-O5O3B-1--R-O5O3B-6) | imported audited |
| (I-O3C) | Theorem 4.1 (`S_2 = 0.321530983717791` exact), Theorem 4.3 (`Q <= 0.349478541742891`, `W_full = 0.006366766337923`, gap `0.247529500357667`), Proposition 4.4 (three-term window) | [x10-o5-order3c-506.md](x10-o5-order3c-506.md) + [audit](x10-o5-order3c-506-review.md) (R-O5O3C-1--R-O5O3C-4) | imported audited |
| (I-O4) | Theorem 3.2 (the order-4 `Q` certificate), Theorem 3.3 (`A_4 - A_3 = S_4 >= Quad_far > 0`), Proposition 3.4 (box comparison), Corollary 3.5 (no `Q` upper bound from order 4) | [x10-o5-order4-506.md](x10-o5-order4-506.md) + [audit](x10-o5-order4-506-review.md) (R-O5O4-1--R-O5O4-5) | imported audited |
| (I-QB) | Lemma 2.2 (the box's `Q` line), Proposition 2.4 (`Q <= 1/10` suffices) | [x10-o5-qbound-506.md](x10-o5-qbound-506.md) + [audit](x10-o5-qbound-506-review.md) (R-O5QB-1--R-O5QB-5) | imported audited |
| (I-RES8) | Corollary 2.2 (`RES''' = {S in RES' : P > 1/3, Psi <= s}`), Corollary 2.3 (`Psi_0 <= s` on `RES'''`), Lemma 3.1 (far singleton: `T_exact = 0`, `Psi = Psi_0`) | [x10-o5-res8-506.md](x10-o5-res8-506.md) + [audit](x10-o5-res8-506-review.md) (R-O5R8-1--R-O5R8-7) | imported audited |

No unaudited statement is used as a premise. The exact constant
`p_loc = 2019089894973348173767/2621440000000000000000 = (19/20)^16 (7/4) =
16 q^16 - 15 q^17 = 0.770221670140...` (`q = 19/20`) is recomputed in the
verifier two ways.

## 2. The general order-`k` certificate

Throughout `A_d = O_0 cap O_d` for `d != 0`, `m_d = P[A_d] = J(0,d)`,
`t_{ab} = P[A_a cap A_b] = P[O_0 cap O_a cap O_b]`, `Sigma0 = sum_d m_d`,
and on `O_0`, `N_A := N - 1 = sum_{d != 0} 1_{A_d}`.

**Lemma 2.1 (the per-`j` identity; proved here).** *For every integer `j >= 1`
and every `m >= 2`,*
```
    j - 1  =  sum_{k=2}^{m} (-1)^k C(j,k)  +  (-1)^{m+1} C(j-1,m) ,
```
*and `C(j-1,m) >= 0`.*

*Proof.* The standard identity `sum_{k=0}^{m} (-1)^k C(j,k) = (-1)^m C(j-1,m)`
gives `sum_{k=2}^{m} (-1)^k C(j,k) = (-1)^m C(j-1,m) - 1 + j`, and moving
the last term to the left gives the display. `C(j-1,m) >= 0` because `j-1 >= 0`.
`[]`

**Theorem 2.1 (the alternating expansion; proved here from Lemma 2.1).** *With*
`A_k := sum_{j=2}^{k} (-1)^j S_j` *and*
`E'[X] := E[X 1_{O_0} 1_{N_A >= 1}]` *(the expectation over `O_0` restricted to*
`N_A >= 1`),*
```
    K  =  A_k  +  (-1)^{k+1} E'[C(N_A - 1, k)] .
```
*Hence `K >= A_k` for `k` odd and `K <= A_k` for `k` even: odd orders are*
*lower certificates for `K`, even orders upper certificates.*

*Proof.* Multiply Lemma 2.1 by `P_j = P[N_A = j, O_0]` and sum over `j >= 1`:
the left side is `sum_{j>=1} (j-1) P_j = K` (the `j = 0` term of
`(j-1)_+` is `0`), the first right sum is `sum_{k=2}^k (-1)^k S_k = A_k`
(the `j = 0` row contributes `C(0,k) = 0` for `k >= 2`), and the last is the
displayed expectation. The sign claim is `C(j-1,k) >= 0` on `j >= 1`. `[]`

**Remark 2.1a.** For `m = 2`: `K = S_2 - E'[C(N_A-1,2)]`, i.e. `K <= S_2`
(order-2 upper certificate; the union bound `alpha <= Sigma0` is `K >= 0`).
For `m = 3`: `K = S_2 - S_3 + E'[C(N_A-1,3)]`, i.e. `K >= S_2 - S_3`
(Bonferroni-3). For `m = 4`: `K = S_2 - S_3 + S_4 - E'[C(N_A-1,4)]`.

**Lemma 2.2 (the `Q` conversion; proved here from Lemma 2.1 and (I-FS)).**
*`Q = P - P_0 = P - p_loc + Sigma0 - K`. Define*
`B_k := P - p_loc + Sigma0 - A_k`. *Then*
```
    k odd:   Q <= B_k              (Q upper certificate),
    k even:  Q >= B_k              (Q lower certificate),
    B_k - Q_box = K_req - A_k      (all k).
```

*Proof.* `Q = P - p_loc + Sigma0 - K`. For odd `k`, `K >= A_k` gives
`-K <= -A_k`, hence `Q <= B_k`. For even `k`, `K <= A_k` gives `-K >= -A_k`,
hence `Q >= B_k`. The identity: `B_k - Q_box = P - p_loc + Sigma0 - A_k
- (P - 1/10 - s)/2 = P/2 - p_loc + Sigma0 + 1/20 + s/2 - A_k = K_req - A_k`,
using `K_req = Sigma0 + (P + 1/10 + s - 2 p_loc)/2`. `[]`

**Corollary 2.2 (the target in `B_k` form).** *`Psi_0 > s` (equivalently
`Q < Q_box`) is certified at odd `k` exactly by `A_k > K_req`, since then
`B_k - Q_box = K_req - A_k < 0`, i.e. `Q <= B_k < Q_box`. On `RES'''`,
`Psi_0 <= s` ((I-RES8) Corollary 2.3), so `Q >= Q_box` there; with `P > 1/3`
this is `Q > (7/30 - s)/2`. At `P = 1/3` the two ends coincide ((I-O3C)
Section 2).*

## 3. The pattern from orders 2, 3, 4

**Order 2 (`k = 2`, even).** `A_2 = S_2`, `K <= A_2 = S_2`,
`Q >= B_2 = P - p_loc + Sigma0 - S_2`. The order-2 ceiling ((I-JL)
Theorem 3.1): every bound `alpha <= g((m_d))` valid for all event systems with
marginals `m_d = J(0,d)` satisfies `g >= min(1, sum_d m_d)`, so no function of
the two-point data certifies `K > 0` beyond `K >= 0`; adjoining intersection
upper bounds changes nothing (the disjoint realization has zero intersections,
Corollary 3.2). At `F1_140`, `S_2 = 0.321530983717791` exactly (imported
audited, (I-O3c) Theorem 4.1), so `K <= 0.321530983717791`, far above
`K_req = 0.252948587...`. Order 2 gives a `Q` lower bound only: wrong
direction for the target.

**Order 3 (`k = 3`, odd).** `A_3 = S_2 - S_3`, `K >= A_3`,
`Q <= B_3 = P - p_loc + Sigma0 - S_2 + S_3`. Since `S_3` has no evaluated
value, the certificate is evaluated through the tree cap: `K >= W_full`
((I-O3) Theorem 2.3) gives `Q <= P - p_loc + Sigma0 - W_full`. At
`F1_140`, `W_full = 0.006366766337923` (imported audited, (I-O3c) Theorem 3.3),
so the best evaluated `Q` upper bound is
`Q <= Q_O3C := P - p_loc + Sigma0 - W_full = 0.349478541742891`
(imported audited, (I-O3c) Theorem 4.3). The tree cap `K = 0.262179576...`
exceeds `K_req` by `0.009230988...`, so the cap alone does not exclude the
route, but the exact maximum tree `W_full` cannot reach `K_req` at this word.

**Order 4 (`k = 4`, even).** `A_4 = A_3 + S_4`, `K <= A_4`,
`Q >= B_4 = B_3 - S_4`. The order-4 term
`A_4 - A_3 = S_4 >= Quad_far > 0` (Theorem 3.3 of the order-4 note, imported
audited) raises the *upper* certificate `K <= A_4` and *lowers* the `Q` lower
end: `Q_lb4 = Q_ub3 - S_4`. Order 4 gives no `Q` upper bound; every even
order has the same sign (`K <= A_k`).

## 4. Best constant for every `k`; exact gap to the gate

The gate is `G := (7/30 - s)/2`. At `L = 400`, `s = sqrt(ln 2/800)` with
rigorous bracket `0.029435250... <= s <= 0.029435251...`, so
`G <= 0.101949042` (imported audited upper bracket). `Q <= 1/10` suffices for
the target ((I-QB) Proposition 2.4) since `1/10 < G`, but it is not reached.

| `k` | parity | certificate form | best constant it gives | position vs gate |
|---|---|---|---|---|
| `2` | even | `Q >= B_2`, `K <= S_2` | lower bound only | n/a (wrong direction) |
| `3` | odd | `Q <= B_3` (via `K >= W_full`) | `Q <= 0.349478541742891` | gap `0.247529500357667` **(best)** |
| `4` | even | `Q >= B_4 = B_3 - S_4` | lower bound only | n/a (wrong direction) |
| odd `k >= 5` | odd | `Q <= B_k` | obstructed: no odd-sum upper bound | n/a (obstructed) |
| even `k >= 6` | even | `Q >= B_k` | lower bound only | n/a (wrong direction) |

*Exact gap at `k = 3` (best):* `Q_O3C - G >= Q_O3C - 0.101949042 =
0.247529499742891`, and the record's exact Q-scale gap is
`0.247529500357667` (imported audited, (I-O3c) Theorem 4.3). In `K` units,
`K_req - W_full = 0.246581820809...`. The best certified `Q` upper bound is
`0.349478541742891`, which neither reaches `G` nor even `1/10`.

*Why no higher order improves it.* Odd `k >= 5` would need `A_k > K_req`,
i.e. upper bounds on the odd sums `S_3, S_5, ..., S_k`; none exist in the
record (Goal 2 below). Even orders give `Q` lower bounds, never `Q` upper
bounds. So `k = 3` is the best the pattern certifies, and the gap
`0.247529500357667` stands.

## 5. The exact obstruction (Goal 2)

**Obstruction at odd `k >= 5` (missing odd-sum upper bounds).** From the
definition of `A_k`,
```
    B_k = B_{k-2} - S_{k-1} + S_k        (k odd, k >= 5).
```
So `B_k < B_{k-2}` (a tighter `Q` upper bound than order `k-2`) requires
`S_{k-1} > S_k`, i.e. a lower bound on `S_{k-1} - S_k`, which in turn
requires an **upper bound on `S_k`** (odd). The record has only lower bounds
on the odd sums: `S_3 >= Triple_far = 0.006261562929...` and `S_5 >=
Quint_far = 0.000001061094150...` (the disjoint-window far products), and no
upper bound on any odd intersection sum (Corollary 3.2 of the joint-law note).
Therefore every order-`k >= 5` upper certificate is obstructed: `B_k` cannot be
certified below `B_3`, and the order-3 value `0.349478541742891` remains the
best certified `Q` upper bound. Even an unobstructed order-5 gain would be
bounded by a far product (`S_4 - S_5` at the `1e-4` scale at `F1_140`),
nowhere near the `0.2475` gap.

*Exact values at `F1_140` (computed exact, Table 1 of the order-4 note):*
`Pair_far = 0.126308236114382...`, `Triple_far = 0.006261562929628...`,
`Quad_far = 0.000119026880715...`, `Quint_far = 0.000001061094150...`,
with the strict decrease `Pair > Triple > Quad > Quint > 0`. The three-term
window (Proposition 4.4 of the order-3c note, with `S_2` exact) is
`S_3 in [0.006261562929..., S_2 - K_req) = [0.006261562929..., 0.068582396570...)`:
the lower end is the far-triple product, the upper end is exact from `S_2`,
and no upper bound on `S_3` exists.

*Obstruction at even `k` (wrong direction).* Order 2 and order 4 are upper
certificates for `K` (`K <= A_k`), hence `Q` lower certificates (`Q >= B_k`);
they can never certify `Q < Q_box`. The order-4 obstruction is exact:
`A_4 - A_3 = S_4 >= Quad_far = 0.000119026880715... > 0` at `F1_140`, so
order 4 strictly lowers the `Q` lower end (`Q_lb4 = Q_ub3 - S_4`) and gives no
`Q` upper bound; every even order has the same sign ((I-O3B) Theorem 2.1).

**Conclusion of Goal 2.** The general pattern is obstructed at every
odd `k >= 5` by the missing upper bounds on odd intersection sums
(`S_3, S_5, ...`, none available; only lower bounds from far products), and at
every even `k` by the wrong sign (`Q` lower bound, never `Q` upper bound).
The best certified `Q` upper bound is therefore the order-3 value
`0.349478541742891`, exact gap `0.247529500357667` to `G <= 0.101949042`,
and it does not reach the gate (nor even `1/10`).

## 6. What is proved and what remains

**Proved here (from the definitions and the labelled audited imports):**
Lemma 2.1 (per-`j` identity), Theorem 2.1 (alternating expansion and its
signs), Lemma 2.2 (`Q` conversion; `Q <= B_k` at odd `k`, `Q >= B_k` at even
`k`, `B_k - Q_box = K_req - A_k`), Corollary 2.2 (target in `B_k` form), the
order-2/3/4 instantiations with exact constants, the best-constant table,
and the exact obstruction (Goal 2).

**Computed exact (finite instances):** at `F1_140`, the far sums through
order five, `S_2 = 0.321530983717791`, `W_full = 0.006366766337923`,
`K_req = 0.252948587...`, the gaps `0.246581820809...` (`K` units) and
`0.247529500357667` (`Q` units), and the three-term window for `S_3`.

**Computed float (evidence only):** none; no proof line uses a float.

**Imported audited:** the Section 1 table at its scopes; the `P`, `P_0`,
`Sigma0`, `K`, `K_req` displays; `S_2`, `W_full`, `Q_O3C`, `Quad_far`,
`Triple_far`, `Quint_far`, `Pair_far`; the gate bracket; the order-4 ceiling
`Q_lb4 <= Q <= 0.349478541742891`.

**Open:** `K > K_req` uniformly on the band (equivalently `Psi_0 > s` on the
far-singleton subclass of `RES'`); `Q <= (7/30 - s)/2` at `P = 1/3` or on
`{P > 1/3}`; an upper bound on `S_3` or on any odd `S` (the Goal-2
obstruction); `Psi > s` on `{1/3 < P <= c+s} cap RES'`; `RES'''` emptiness
`(DICH)`; slice `(P-sound)` on the rest of `RES''`; `(P-complete)` on
`U \ E_16`; `B > L`; composition into `X10'`. No general lower bound is
claimed and no milestone is completed. O5 stays **OPEN.**

## 7. Failed approaches

None is retried here; each is recorded so a later packet does not repeat it.

* *Using an even order as a `Q` upper certificate*: impossible by sign
  (Theorem 2.1; order 4 is `K <= A_4`, i.e. a `Q` lower bound).
* *The order-4 term as a `Q` upper bound*: `A_4 - A_3 = S_4 >= Quad_far >
  0` (`Quad_far = 0.000119026880715...` at `F1_140`) strictly lowers the `Q`
  lower end; order 4 gives no `Q` upper bound (Theorems 3.2-3.3 of the
  order-4 note).
* *Order `k >= 5` upper certificates*: each added pair `(S_{k-1} - S_k)`
  needs an upper bound on the odd sum `S_k`; the record has only lower bounds
  on odd sums (Goal 2).
* *The tree/union family*: capped at `K` ((I-O3) Theorem 2.3); the exact
  maximum over the complete edge set is `W_full = 0.006366766338`, `2.43%` of
  the cap and `2.5%` of `K_req`; no tree reaches `K_req` at `F1_140`.
* *The three-term Bonferroni certificate*: needs `S_3 < S_2 - K_req`, i.e.
  `S_3 < 0.068582396570...`, while `S_3 >= 0.006261562929...` and no upper
  bound on `S_3` exists (window `[0.006261562929..., 0.068582396570...)`).
* *The near-near three-origin input*: exactly `0.004772078` at `F1_140`,
  `24.8%` of the `0.019253682` requirement; exhausted (x10-o5-order3-506.md
  Section 4).
* *The no-hit route*: proves the target only where `P[N = 0] >= z_need`,
  disjoint from `RES'''` ((I-F2) Lemma 2.3, (I-RES12)).
* *The recorded box*: satisfiable with `Psi_0 = -1/20 < s` ((I-RES14)
  Theorem 2.2); it forces `Q` above the target's end, not below it
  ((I-QB) Lemma 2.2).
* *The `Q`-at-the-gate search*: the exact frontier stays below the gate
  constant, closest approach `0.004093` below it at `Y105` (I-QS); the float
  screen finds no higher above-gate `Q`.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_o5_orderk.py` (standard library; the
`Word` class and the rigorous constant brackets of the merged O5 verifier
[verify_506_x10_o5_fs.py](verify_506_x10_o5_fs.py) and the pending-mask hit
marginal of [verify_506_x10_o5_order3.py](verify_506_x10_o5_order3.py) are
imported; exact `Fraction`/integer arithmetic in every exact decision; no
randomness; one process):

* `[0]` constants: `p_loc` two ways and as an exact fraction, the `ln 2` and
  `s(400)` brackets, the gate bracket `(7/30 - s)/2`, `z_need` and the
  identity `1 - p_loc - z_need = (7/30 - s)/2`;
* `[A]` the exact algebra on arbitrary finite event systems (rational atom
  spaces): the `Q` identity, `K = E[(N_A - 1)_+ 1_{O_0}]`, the per-`j`
  identity, the alternating expansion with its signs for every `k = 2..8`,
  `A_4 - A_3 = S_4`, the `Q` bracket (`Q <= B_k` at odd `k`, `Q >= B_k` at
  even `k`), and the identities `Q - Q_box = (s - Psi_0)/2`,
  `Psi_0 - s = 2(K - K_req)`, `B_k - Q_box = K_req - A_k`;
* `[F]` the far sums at `F1_140`: the hard-core DP validated against exhaustive
  subset enumeration on a toy and against a direct pair loop; `339` far
  origins; `f(0) = p_loc`; `Pair_far`/`Triple_far` against their audited
  displays; the exact `Quad_far`/`Quint_far`; the strict decrease;
* `[B]` the structural facts of `F1_140` (length, `SING`, `c* = C`, `p = 1`,
  primitive, cyclic runs, far singleton `G`, 339 far origins);
* `[G]` the obstruction arithmetic: `K > K_req` at `F1_140`, `S_2 =
  0.321530983717791` exact and `K <= S_2`, `K <= S_2` far above `K_req`,
  the order-3 tree bound `Q_O3C` inside its bracket, the exact gap
  `0.247529500357667` safe floor, the three-term window for `S_3`,
  `Q <= 0.349478541742891` not reaching `G` nor `1/10`, and `Q` at `F1_140`
  below the gate;
* `[P]` the note's tables pinned by exact parsing of the cells (a cell is
  compared with the exact value at its printed precision, never by substring),
  the statement-level pins, and real semantic mutations (a table digit, a sign,
  a swapped difference, `upper -> lower`, the ceiling and gap digits,
  `OPEN -> CLOSED`) shown to be caught.

Every block failure is fatal: `check` appends to `FAILS` and `main` returns
`1` when it is nonempty; the total check count is asserted. Peak memory is a
few tens of MB, well under the `1.5 GB` limit; the default run is well under
one minute on this host, far under the twenty-minute default.

The O5 statement itself stays OPEN: this verifier certifies the finite and
algebraic claims of the note, not a proof of the far-singleton target.

## 9. Gap-map update

*Gap-map update made by this packet:* a progress paragraph under O5 in
[m2-gap-map-506.md](m2-gap-map-506.md). The O5 label and `ENTRY E23` are
unchanged (OPEN). The paragraph records the general order-`k` certificate,
the best constant `Q <= 0.349478541742891` at `k = 3`, the exact gap
`0.247529500357667` to `(7/30 - s)/2 <= 0.101949042`, the exact obstruction
(odd `k >= 5` need odd-sum upper bounds; even orders give `Q` lower bounds),
and that O5 stays **OPEN**.

## 10. Honesty

**Proved here (from the definitions and the labelled audited imports):**
Lemma 2.1, Theorem 2.1, Lemma 2.2, Corollary 2.2, the order-2/3/4
instantiations, the best-constant table, and the exact obstruction (Goal 2).

**Computed exact (finite instances):** at `F1_140`, the far sums through
order five, `S_2`, `W_full`, the gaps, and the three-term window for `S_3`.

**Computed float (evidence only):** none.

**Imported audited:** the Section 1 table at its scopes; the `P`, `P_0`,
`Sigma0`, `K`, `K_req` displays; `S_2`, `W_full`, `Q_O3C`, `Quad_far`,
`Triple_far`, `Quint_far`, `Pair_far`; the gate bracket; the order-4 ceiling.

**Open:** `K > K_req` on the band; `Q <= (7/30 - s)/2` at `P = 1/3`; an
upper bound on `S_3` or any odd `S`; `RES'''` emptiness; `(P-sound)` on the
rest of `RES''`; `(P-complete)` on `U \ E_16`; `B > L`; composition into
`X10'`. No general lower bound is claimed and no milestone is completed. O5
stays **OPEN.**

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O5 at the gate: what exactly does the general order-`k` certificate for
  `Q` give (the pattern from orders 2, 3, 4), with exact constants, what is
  the best constant for every `k` and the exact gap to `(7/30 - s)/2`, and if
  the pattern is obstructed, what is the exact obstruction?
- **Result.** Goal 1 delivered exactly: `K = A_k + (-1)^{k+1} E'[C(N_A-1,k)]`
  with `A_k = sum_{j=2}^k (-1)^j S_j`; `Q <= B_k` at odd `k` and `Q >= B_k`
  at even `k`, `B_k = P - p_loc + Sigma0 - A_k`, `B_k - Q_box = K_req - A_k`;
  order 2 gives `Q >= B_2` only (order-2 ceiling, no `Q` upper bound), order 3
  gives the best certified `Q` upper bound `Q <= 0.349478541742891`, order 4
  gives `Q >= B_4 = B_3 - S_4` only (`S_4 >= Quad_far > 0`, wrong direction).
  Exact gap at `k = 3` to the gate `(7/30 - s)/2 <= 0.101949042` is
  `0.247529500357667`; neither the gate nor `1/10` is reached. Goal 2:
  obstructed at every odd `k >= 5` (need upper bounds on odd sums `S_3, S_5, ...`
  which the record lacks; only lower bounds from far products exist) and at
  every even `k` (wrong sign). Exact `F1_140` values: `Pair_far =
  0.126308236114382...`, `Triple_far = 0.006261562929628...`,
  `Quad_far = 0.000119026880715...`, `Quint_far = 0.000001061094150...`;
  three-term window `S_3 in [0.006261562929..., 0.068582396570...)` with no
  upper bound on `S_3`.
- **Epistemic class.** Analytical research note with exact finite
  verification: proved forms from audited imports, exact values on an explicit
  word, a validated exact DP; unaudited, not Lean-checked, no milestone
  completion, no general lower bound. O5 stays **OPEN.**
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; Definition P/V; the Section 1 imports at their scopes
  and repaired forms.
- **Evidence.** Sections 2-5; `verify_506_x10_o5_orderk.py` (blocks `[0]`,
  `[A]`, `[F]`, `[B]`, `[G]`, `[P]`, exact rational arithmetic in every exact
  decision, the check count and `OK` printed).
- **Failed approaches.** Section 7: the even-order `Q` upper certificate
  (impossible by sign), the order-4 `Q` upper bound (wrong sign, `S_4 >=
  Quad_far > 0`), order-`k >= 5` upper certificates (missing odd-sum upper
  bounds), the tree/union family (capped at `K`), the three-term certificate
  (no `S_3` upper bound), the near-near input (exhausted), the no-hit route
  (disjoint from `RES'''`), the recorded box (satisfiable), the `Q`
  frontier search.
- **Recommended next packet.** A rigorous upper bound on `S_3` (or on any odd
  intersection sum `S_{2t+1}`) in the window
  `[0.006261562929..., 0.068582396570...)`, e.g. a fourth-order intersection
  upper bound from disjoint-window products plus a certified near-block DP; or
  the exact value of `A_k` at some odd `k >= 5`; or a counterexample where
  `Q` at the gate exceeds `(7/30 - s)/2` (none is known).
- **Branch and commit.** `research/506-s50-o5orderk-20261222`, based on
  `origin/optimal-noisy`; signed commits per `AGENTS.md`, pushed to `origin`
  by the ssh URL.

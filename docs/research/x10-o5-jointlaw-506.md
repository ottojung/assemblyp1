# O5 at `B = L`: the order-2 ceiling for `Q` and the exact clustering ledger at the tightest shapes (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **research note, proved here modulo the labelled audited imports of
Section 1, plus exact finite verification; unaudited; it is not Lean-checked,
no general lower bound is claimed, no milestone completion is claimed, and the
universal O5 statement stays OPEN. O5 stays OPEN.**

Session 50, 2026-12-21, branch `research/506-s50-o5jointlaw-20261221`, based on
`origin/optimal-noisy` (`0db5c984` when the packet started; merged with
`012ebd1f` before this audit). This packet takes up the joint-law input for
`Q` recommended by [x10-o5-qbound-506.md](x10-o5-qbound-506.md) (with its audit
[x10-o5-qbound-506-review.md](x10-o5-qbound-506-review.md), repairs
R-O5QB-1--R-O5QB-5 in force), [x10-o5-qsearch-506.md](x10-o5-qsearch-506.md)
(with [x10-o5-qsearch-506-review.md](x10-o5-qsearch-506-review.md), repairs
R-O5QS-1--R-O5QS-2 in force), [x10-o5-far2-506.md](x10-o5-far2-506.md) (with
[x10-o5-far2-506-review.md](x10-o5-far2-506-review.md), repairs
R-O5F2-1--R-O5F2-3 in force) and [x10-o5-fs-506.md](x10-o5-fs-506.md) (with
[x10-o5-fs-506-review.md](x10-o5-fs-506-review.md), repairs R-O5F-1--R-O5F-8 in
force), on the far-singleton reduction of [x10-o5-res8-506.md](x10-o5-res8-506.md)
(repairs R-O5R8-1--R-O5R8-7) and the constraint box of
[x10-o5-res14-506.md](x10-o5-res14-506.md) (repair R-O5R14-1). It uses only the
repaired forms of the merged record: `s = sqrt(ln 2/(2L)) = 0.0294352505...` at
`L = 400` (R-O5R9-1), the res9 Corollary 3.2 condition as the first display only
(R-O5R9-2), `Q` (not `S1`) as the located step (R-O5R7-2, R-O5R8-2), the `RES'`
intersection in the `RES'''` characterisation (R-O5F-2, R-O5QB-1), `X6080 in
RES''` (R-O5R9-5) and no `Tau = T_run` (R-O5R9-4). Exactly `eps = 1/20`; no
other noise rate is considered, and the goal is unchanged.

## 0. Result

At the slice `B = L`, `L >= 400`, `S in SING` with `c*` the least singleton
letter at `p`, `Z`-coordinates `Z[t] = S[p+t]`, `P_d = P[all hit origins = d]`,
`P = sum_d P_d = P[N = 1]`, `P_0 = P[N = 1, origin 0]`, `f(sigma) = P[hit at
origin sigma]`, `p_loc = f(0) = 0.770221670140...`, `J(0,sigma) = P[hit at 0 and
at sigma]`, `Sigma0 = sum_{sigma != 0} J(0,sigma)`, `alpha = P[N >= 2, O_0]`,
`Q = P - P_0`, `Psi_0 = 2 P_0 - P - 1/10`, `s = sqrt(ln 2/(2L))`:

* **(a) Goal 1 is not closed; two exact forms are proved and the first
  structural ceiling of the `Q` route is established.**
  * *Lemma 2.1 (the clustering identity).* `alpha = p_loc - P_0` and
    ```
        K  :=  Sigma0 - alpha  =  E[(N - 2)_+ 1_{O_0}] ,
        Psi_0  =  2 p_loc - P - 1/10 - 2 Sigma0 + 2 K .
    ```
  * *Theorem 2.2 (the target in `K` form).*
    ```
        Psi_0 > s   <=>   K  >  Sigma0 + (P + 1/10 + s - 2 p_loc)/2  =:  K_req .
    ```
  * *Theorem 3.1 (the order-2 ceiling; proved here).* Fix any events `A_d`
    (`d` in a finite set) and let `alpha = P[union A_d]`, `m_d = P[A_d]`. Every
    bound `alpha <= g((m_d))` valid for all such systems satisfies
    `g((m_d)) >= min(1, sum_d m_d)`. Consequently no input that is a function
    of the two-point probabilities `J(0,d)` alone (or of them together with
    upper bounds on the intersection probabilities of any order) can improve
    on the union bound `alpha <= Sigma0`.
  * *Corollary 3.2 (what a new input must be).* A strict improvement needs a
    **lower** bound on a multi-origin probability `P[O_0 cap O_{d_1} cap ...
    cap O_{d_k}]`, `k >= 2` - a clustering input; every higher-order value the
    model supplies is an upper bound (or an exact disjoint-window product,
    already used by the tree bound). This is the precise sense in which a
    "genuinely new joint-law input" is a positive-correlation statement.

* **(b) Computed exact: the clustering ledger at eight audited far-singleton
  `RES'` words (Table 1, Section 4).** At the tightest above-gate shape at `L = 400`,
  `F1_140` (`P = 0.335228692`): `Sigma0 = 0.790838286`,
  `alpha = 0.528658710`, `K = 0.262179576`, `K_req = 0.252948587`. Hence a
  proof must certify at least `96.5%` of the exact clustering excess; the union
  bound certifies only `K >= 0`, which is `0.252949` below the threshold
  `K_req`, and the maximum-spanning-tree
  correction of [x10-o5-res13-506.md](x10-o5-res13-506.md) is at most
  `0.006241` on its family, which is `2.4%` of `K` at `F1_140`. On `B_139` (`L = 500`)
  the required fraction is `96.7%` at the `L = 400` bracket `S_HI` (`96.1%` at
  `s(500)`), since every row uses `S_HI`, which bounds `s(L)` for all
  `L >= 400`. The below-gate words `W_lo` and `B_151`
  have `Psi_0 < s` (negative slack), bracketing the audited margin line (the
  crossing itself is only screened, not located: R-O5F-5, R-O5R11-2);
  `F1_141` is below the gate but above the margin line.

* **(c) Computed exact: the order-3 accounting at `F1_140`.** The pair and
  triple sums of the inclusion-exclusion correction that are exactly
  computable from disjoint windows are
  ```
      Pair_far = 0.126308236 ,   NearFar = 0.113648232 ,   Triple_far = 0.006261563 .
  ```
  The three-term Bonferroni certificate `alpha <= Sigma0 - Sum_pairs +
  Sum_triples` needs `Sum_pairs - Sum_triples > K_req`, hence
  `Sum_pairs > 0.259210` (using `Sum_triples >= Triple_far`), hence the
  **uncomputed** near-near pair sum would have to exceed `0.019253`. No
  rigorous upper bound on `Sum_triples` is available in the record, so this
  route is not certified; the alternating tail is a near-cancellation:
  `Sigma0 = 0.79` is three times `K`, and `Sum_pairs` must reach `0.259`
  against the computable `0.240`.

* **(d) Status.** The far-singleton case of O5 is neither proved nor refuted;
  `RES''' = empty` is neither proved nor refuted; `(DICH)` is open; O5 stays
  **OPEN**; no milestone is completed.

**Not proved.** `K_req < K` uniformly on the band (equivalently
`Psi_0 > s` on the far-singleton subclass of `RES'`); `Psi > s` on
`{1/3 < P <= c+s} cap RES'`; `RES'''` emptiness; slice `(P-sound)` on the rest
of `RES''`; `(P-complete)` on `U \ E_16`; `B > L`; composition into `X10'`. No
general lower bound is claimed.

The universal O5 statement stays **OPEN**; O5 stays **OPEN**.

## 1. Setting and imports

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`L >= 400` for the slice statements, `u >= 3`, and `C_506`, `H_10`, `N*`,
Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) (imported
audited). At the slice `C_506(L) = H_10(L)` is the set of primitive length-`L`
words and one read has law `q_S(y) = (1/L) sum_x prod_i K(S_{x+i}, y_i)` on
cyclic words.

The model in one paragraph (all of it imported from the record, restated here
only to fix notation): for `S in SING` with `c*` the least singleton letter at
`p`, the anchor windows are `W_j = S[p-j .. p-j+15]`, `j = 0..15`; a hit of a
read `Y` is a pair `(j,t)` with `Y[t..t+15] = W_j`, its origin is `t+j`, and the
read is *located* if all its hit origins coincide. In `Z`-coordinates (the
read rotated so the true origin is `0`: `Z[v]` is a noisy copy of `S[p+v]`,
each position independently, `K` as above) a hit at origin `d` is a `16`-window
containing `d` on which the read matches the truth shifted by `d`. Then
`f(d) = P[O_d]` is the probability of a hit at `d`, `N` is the number of
distinct hit origins, `P = P[N = 1]`, `P_0 = P[N = 1, O_0]`, and for `d != 0`
the origin-`d` event `O_d` is a union of at most `16` window events. The
special value `f(0) = p_loc` is `S`-independent: the `16` windows around the
true origin are exactly the `16`-windows containing it, so a hit there is
exactly an error-free window, and `p_loc = P[exists] = 16 q^16 - 15 q^17 =
(19/20)^16 (7/4)`.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P/V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-DEF) | `ANCHOR`, `SING`, `H^(16)`, located reads, hit origins, `O(nL)` length-blind work, located-count gate | [x10-anchor-506.md](x10-anchor-506.md) + audit | imported audited |
| (I-GATE) | if `P <= 1/3` then `ANCHOR` abstains except with probability `3 x 2^{-(u+2)} <= 2^-u`; slice `(P-sound)` with `C_0 <= 6 x 10^8` | [x10-o5-vote-506.md](x10-o5-vote-506.md) Thm. 4.1 as repaired (R-O5V-1) + [audit](x10-o5-vote-review-506.md) | imported audited |
| (I-Z) | `Z`-coordinate product law; independence on disjoint position sets | [x10-o5-mass-506.md](x10-o5-mass-506.md) Section 2 + [audit](x10-o5-mass-review-506.md) | imported audited |
| (I-TRA) | the trace identity `P_d = (T_d - W)/60^L`, `W` the no-hit trace | [x10-o5-trace-506.md](x10-o5-trace-506.md) + [review](x10-o5-trace-506-review.md) | imported audited |
| (I-RES') | `RES'` Definition 6.1 of the res note | [x10-o5-res-506.md](x10-o5-res-506.md) + review (R-O5R-1--4) | imported audited |
| (I-WIT) | `RED_exact` Definition 4.3, `RES'''` Definition 4.6 | [x10-o5-wit-506.md](x10-o5-wit-506.md) + [review](x10-o5-wit-506-review.md) (R-W1--R-W2) | imported audited |
| (I-RES5) | the joint-law identity `2P_0 - P - 1/10 = Phi + E[(N - 2 1_{O_0})1_{N>=2}] >= Phi` | [x10-o5-res5-506.md](x10-o5-res5-506.md) + [audit](x10-o5-res5-506-review.md) | imported audited |
| (I-RES8) | Theorem 2.1 (`RED_exact <=> Psi > 0 and 2L Psi^2 > ln 2`), Corollary 2.2 (`RES''' = {S in RES' : P > 1/3, Psi <= s}`), Corollary 2.3 (`Psi_0 <= s` on `RES'''`), Lemma 3.1 and Theorem 3.2 (far singleton: `T_exact = 0`, `Psi = Psi_0`, `RES''' <=> {P > 1/3, Psi_0 <= s}` on `RES'`) | [x10-o5-res8-506.md](x10-o5-res8-506.md) + [audit](x10-o5-res8-506-review.md) (R-O5R8-1--R-O5R8-7) | imported audited |
| (I-RES12) | Theorem 2.3 (`P[N = 0] < z_need` on `RES'''`) | [x10-o5-res12-506.md](x10-o5-res12-506.md) + [review](x10-o5-res12-506-review.md) (R-O5R12-1--R-O5R12-2) | imported audited |
| (I-RES13) | the Hunter tree bound `P_0 >= p_loc - Sigma0 + Tree`, exact `Tree = 0.006009 / 0.006055 / 0.006241` on its three-word family | [x10-o5-res13-506.md](x10-o5-res13-506.md) + [review](x10-o5-res13-506-review.md) (R-O5R13-1--R-O5R13-4) | imported audited |
| (I-RES14) | Theorem 2.1 (the `RES'''` box incl. `Q > (7/30 - s)/2`) and Theorem 2.2 (the box is satisfiable at the exact tuple) | [x10-o5-res14-506.md](x10-o5-res14-506.md) + [review](x10-o5-res14-506-review.md) (R-O5R14-1) | imported audited |
| (I-FS) | Lemma 2.1 (`Q` form) and Lemma 2.2 (saturation of the res9 condition at a far counter) | [x10-o5-fs-506.md](x10-o5-fs-506.md) + [audit](x10-o5-fs-506-review.md) (R-O5F-1--R-O5F-8) | imported audited |
| (I-F2) | Theorem 2.6 (the exact obstruction) | [x10-o5-far2-506.md](x10-o5-far2-506.md) + [audit](x10-o5-far2-506-review.md) (R-O5F2-1--R-O5F2-3) | imported audited |
| (I-QB) | Lemma 2.2 (the box's `Q` line), Proposition 2.4 (a sufficient `Q` bound) | [x10-o5-qbound-506.md](x10-o5-qbound-506.md) + [audit](x10-o5-qbound-506-review.md) (R-O5QB-1--R-O5QB-5) | imported audited |
| (I-QS) | Lemma 2.1 (`Q` form), Lemma 2.2 (`Q` above the gate is necessary), Lemma 2.3 (the `P_0` line) | [x10-o5-qsearch-506.md](x10-o5-qsearch-506.md) + [audit](x10-o5-qsearch-506-review.md) (R-O5QS-1--R-O5QS-2) | imported audited |

No unaudited statement is used as a premise. The exact constant
`p_loc = 2019089894973348173767/2621440000000000000000 = (19/20)^16 (7/4) =
16 q^16 - 15 q^17 = 0.770221670140...` (`q = 19/20`) is recomputed in the
verifier two ways.

## 2. The exact clustering form

`N` is the number of distinct hit origins of a read, `O_d` the event that `d`
is one of them, and `J(0,d) = P[O_0 cap O_d]` (exact by the record for the near
`d`, and `p_loc f(d)` for `|d| > 30` by disjointness, (I-Z)).

**Lemma 2.1 (the clustering identity; proved here from the definitions).**
*With `alpha = P[N >= 2, O_0] = p_loc - P_0`,*
```
    Sigma0 - alpha  =  E[(N - 2)_+ 1_{O_0}]  =:  K ,
    Psi_0  =  2 p_loc - P - 1/10 - 2 Sigma0 + 2 K .
```

*Proof.* `P_0 = P[N = 1, O_0]` and `P[O_0] = p_loc` give
`alpha = p_loc - P_0`. On `O_0` one has `N >= 1`, so
`sum_{d != 0} 1_{O_d} = N - 1` there and
`Sigma0 = E[(N-1) 1_{O_0}] = E[(N-2) 1_{N>=2} 1_{O_0}] + E[1_{N>=2} 1_{O_0}]
= K + alpha`. Then `Psi_0 = 2P_0 - P - 1/10 = 2p_loc - 2alpha - P - 1/10`. `[]`

*Remark 2.1a (relation to the audited joint-law form).* (I-RES5) gives
`2P_0 - P - 1/10 = Phi + E[(N - 2 1_{O_0})1_{N>=2}]` with
`Phi = p_loc - Sigma0 - S1 - 1/10`; since
`E[(N - 2 1_{O_0})1_{N>=2}] = K + E[N 1_{N>=2} 1_{O_0^c}]`, Lemma 2.1 isolates
the `O_0` part `K` of that excess. The two forms agree exactly (checked in the
verifier on a rational grid).

**Theorem 2.2 (the target in `K` form; proved here from Lemma 2.1).**
```
    Psi_0 > s   <=>   K > Sigma0 + (P + 1/10 + s - 2 p_loc)/2 =: K_req .
```

*Proof.* Substitute Lemma 2.1: `2K > P + 1/10 + s - 2p_loc + 2Sigma0`. `[]`

*Remark 2.2a.* `K` is exactly the excess multiplicity mass: the expected
number of hit origins beyond a pair, counted only over reads with a hit at the
true origin. The target is a lower bound on `K`; the union-bound route is
`K >= 0`.

## 3. The order-2 ceiling

**Theorem 3.1 (proved here).** *Let `(A_d)` be finitely many events on a
probability space and `alpha = P[union_d A_d]`, `m_d = P[A_d]`. Let `g` be any
real function such that `alpha <= g((m_d))` holds for every probability space
and every family of events with `P[A_d] = m_d`. Then `g((m_d)) >= min(1,
sum_d m_d)`.*

*Proof.* If `sum_d m_d <= 1`, take a probability space with pairwise disjoint
events of probabilities `m_d`: then `alpha = sum_d m_d` and the assumed bound
gives `g >= sum_d m_d`. If `sum_d m_d > 1`, the events can be chosen to cover
the space: greedily, `A_d` contains all of the uncovered mass and fills its
remaining mass `m_d` inside the already covered set, which is possible since
`m_d <= 1`; then `alpha = 1` and `g >= 1 = min(1, sum_d m_d)`. `[]`

*Repair note (2026-12-22, independent audit R-O5JL-1).* The earlier proof
stopped at the trivial bound `alpha <= 1` for `sum_d m_d > 1`, which does not
by itself give `g >= 1`; the covering construction above does, and the audit
verifier checks it exactly on rational atom spaces.

**Corollary 3.2 (what a new input must be; proved here).** *Apply Theorem 3.1
with `A_d = O_0 cap O_d`, `d != 0`, so `m_d = J(0,d)` and `alpha` is the
`alpha` of Lemma 2.1. Then:*
```
    no bound on alpha that is a function of the two-point data (J(0,d))_d
    can be strictly below min(1, Sigma0) .
```
*Moreover, adjoining any upper bounds `P[A_d cap A_{d'}] <= u_{d,d'}` (the
form every higher-order value of the model takes outside the disjoint-window
product) changes nothing: the disjoint realization has zero intersections.*

*Proof.* Theorem 3.1 with the marginals `J(0,d)`; the disjoint realization
satisfies `P[A_d cap A_{d'}] = 0 <= u_{d,d'}` for every upper bound `u >= 0`.
`[]`

*Remark 3.2a.* The disjoint-window values `E[1_{O_0}1_{O_{d_1}}...] =
p_loc prod f(d_i)` are exact, and the Hunter tree bound (I-RES13) is the
optimal way to subtract them one-connected-set at a time; its correction is
`0.006009`-`0.006241` on the audited family. Corollary 3.2 says that everything
that is not a *lower* bound on an intersection is already spent. In particular
the far-singleton `Q` bound cannot be proved by any refinement of the
union/Hunter first-moment family - which is exactly what the fourteen `res`
packets, `fs`, `far2`, `qbound` and `qsearch` observed experimentally.

## 4. The exact clustering ledger

**Definition 4.1 (the family; all words imported audited, in `RES'` with a far
singleton, `L >= 400`).** The constructions are literal; each verifier run
rebuilds them and asserts the length and `SING` with `c* = C`.

```
    F1_139 = A   C A^139 G T^258     F1_140 = A   C A^140 G T^257
    F1_141 = A   C A^141 G T^256     B_139  = A   C A^139 G T^358   (L = 500)
    B_151  = A   C A^151 G T^346     Y105   = A^2 C A^105 G T^291
    Y120   = A^2 C A^120 G T^276     W_lo   = A^2 C A^150 G T^246
```

The sources of the imported exact `P`, `P_0` are
[x10-o5-far2-506.md](x10-o5-far2-506.md) (`F1_*`),
[x10-o5-qbound-506.md](x10-o5-qbound-506.md) (`B_*`),
[x10-o5-qsearch-506.md](x10-o5-qsearch-506.md) (`Y105`, `Y120`; `Y120` is the
`W_hi` of [x10-o5-fs-506.md](x10-o5-fs-506.md)) and
[x10-o5-fs-506.md](x10-o5-fs-506.md) (`W_lo`), each with its audit PASS and
repairs. The imported `P`, `P_0` displays are 15-decimal roundings (Table 1
shows them at 9 decimals); the verifier carries them with
the rounding radius `5 x 10^-16`, and every decision below (the gate `P`
against `1/3`, the sign of the slack) has a margin above `5 x 10^-4`, twelve
orders of magnitude above the rounding.

**Table 1 (computed exact here except `P`, `P_0`, which are imported audited
displays; `s` at its upper bracket `S_HI` where a decision is taken,
`Amax = p_loc - (P + 1/10 + s)/2`, `slack = Amax - alpha = P_0 - (P + 1/10 +
s)/2`, `K_req = Sigma0 - Amax`; the last two columns are the decisions
`P > 1/3` and `Psi_0 > s`).**

| word | L | P | P_0 | Psi_0 | S_sum | Sigma0 | K | Amax | slack | K_req | P > 1/3 | Psi_0 > s |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `F1_139` | 400 | 0.337649817 | 0.243783612 | +0.049917407 | 1.047191648 | 0.784692761 | 0.258254703 | 0.536679136 | +0.010241078 | 0.248013624 | yes | yes |
| `F1_140` | 400 | 0.335228692 | 0.241562960 | +0.047897228 | 1.055170553 | 0.790838286 | 0.262179576 | 0.537889699 | +0.009230989 | 0.252948587 | yes | yes |
| `F1_141` | 400 | 0.332823660 | 0.239362536 | +0.045901413 | 1.063149457 | 0.796983811 | 0.266124677 | 0.539092215 | +0.008233081 | 0.257891596 | no | yes |
| `Y105` | 400 | 0.427841155 | 0.329985302 | +0.132129449 | 0.781243622 | 0.579290509 | 0.139054141 | 0.491583467 | +0.051347099 | 0.087707042 | yes | yes |
| `Y120` | 400 | 0.382081605 | 0.285308776 | +0.088535948 | 0.908716443 | 0.677472838 | 0.192559944 | 0.514463242 | +0.029550349 | 0.163009596 | yes | yes |
| `W_lo` | 400 | 0.303814505 | 0.213282980 | +0.022751455 | 1.163662085 | 0.873837496 | 0.316898806 | 0.553596792 | -0.003341898 | 0.320240704 | no | no |
| `B_139` | 500 | 0.333930279 | 0.240493682 | +0.047057086 | 1.060750270 | 0.795135905 | 0.265407918 | 0.538538905 | +0.008810918 | 0.256597000 | yes | yes |
| `B_151` | 500 | 0.306209682 | 0.215483338 | +0.024756993 | 1.156497125 | 0.868882207 | 0.314143875 | 0.552399204 | -0.002339129 | 0.316483003 | no | no |

**What the exact values decide.**

* *The row `Psi_0` reproduces the audited displays digit for digit* at the
  shown precision (`F1_140 +0.047897`, `B_139 +0.047057`, `Y105 +0.132129`,
  `W_lo +0.022751`, `Y120 +0.088536`), so the `K` ledger is consistent with
  the record's own exact values.
* *Every above-gate family word has `slack > 0.008`*: `Psi_0 > s` holds there,
  hence none is a `RES'''` member - the same decision as the record, now with
  the exact decomposition `K = K_req + slack` shown.
* *The required clustering fraction.* At `F1_140`,
  `K_req / K = 0.252948587 / 0.262179576 = 0.9648`; at `B_139` it is `0.9668`.
  Any proof through Lemma 2.1 must certify that fraction of the exact excess,
  while the largest tree correction recorded on the O5 family (`0.006241`,
  imported audited) is `2.4%` of `K` at `F1_140`.
* *The below-gate words* `W_lo` and `B_151` have negative slack
  (`Psi_0 < s`); they are below the gate, where (I-GATE) covers them - this
  reproduces the audited observation that the margin line is crossed below the
  gate, and it shows the ledger's sign convention.
* *A `Psi_0` at the gate.* `F1_141` is below the gate (`P = 0.332824`) but
  above the margin line (`slack = +0.008233`), so the gate crossing and the
  margin crossing are distinct events, as the record's screen suggested.

**The order-3 accounting at `F1_140` (computed exact).** By the Bonferroni
inequalities for `A_d = O_0 cap O_d`,
```
    alpha  <=  Sigma0 - Sum_pairs + Sum_triples .
```
The exactly computable disjoint-window parts are
```
    Pair_far   = p_loc sum_{a<b far} f(a) f(b)          = 0.126308236 ,
    NearFar    = sum_{|a|<=30} J(0,a) sum_{b far from 0,a} f(b) = 0.113648232 ,
    Triple_far = p_loc sum_{a<b<c far} f(a) f(b) f(c)    = 0.006261563 ,
```
with `Sum_pairs >= Pair_far + NearFar = 0.239956468` and
`Sum_triples >= Triple_far`. A three-term certificate would need
`Sum_pairs - Sum_triples > K_req = 0.252948587`, hence
`Sum_pairs > 0.259210150`, hence the near-near part
`Sum_pairs - 0.239956468 > 0.019253682`. The near-near pairs are three-origin
probabilities `P[O_0 cap O_a cap O_b]` with `a`, `b` within `30` of `0`; up
to `1770` unordered pairs of them, each a joint DP over a span of up to
ninety-one positions, are not computed here. The upper bound on `Sum_triples` is the harder blocker:
no rigorous upper bound is available in the record beyond the trivial ones.

*Repair notes (2026-12-22, independent audit R-O5JL-2--R-O5JL-7; the
R-O5JL-1 note is in Section 3).*
* **R-O5JL-2** (Section 0(b)): the union bound certifies `K >= 0`, which is
  `0.252949` *below* `K_req`, not above it; the direction is corrected.
* **R-O5JL-3** (Section 0(b), Table 1): every row uses the `L = 400` upper
  bracket `S_HI >= s(L)`. The `B_139` fraction is `96.7%` at `S_HI` and
  `96.1%` at `s(500)` (`K_req = 0.255043`, slack `0.010365`; `B_151` slack
  `-0.000785`), both now stated.
* **R-O5JL-4** (Section 0(b)): "margin-line crossings" is narrowed to
  "bracketing the margin line", since the crossing itself is only screened
  (R-O5F-5, R-O5R11-2).
* **R-O5JL-5** (Section 0(c)): `Sigma0 = 0.79` is three times `K`, not an
  order of magnitude larger; the sentence now states the exact comparison.
* **R-O5JL-6** (Section 4): the 15-decimal statement refers to the imported
  `P`, `P_0` displays; Table 1 shows them at 9 decimals.
* **R-O5JL-7** (header, ledger): the branch was merged with
  `origin/optimal-noisy` at `012ebd1f`, so the stale `0db5c984` tip is
  qualified.

## 5. What remains

* The universal inequality `K > K_req` on the band
  `{1/3 < P <= c - 2 z_0 + s} cap RES'` (equivalently `Psi_0 > s` on the
  far-singleton subclass, or `RES'''` empty). By Corollary 3.2 it must be a
  lower bound on a multi-origin probability.
* `Psi > s` on the rest of `{P > 1/3} cap RES'`; slice `(P-sound)` on the rest
  of `RES''`; `(P-complete)` on `U \ E_16`; `B > L`; composition into `X10'`.
* Any general lower bound or milestone completion.

## 6. Failed approaches

None is retried here; each is recorded so a later packet does not repeat it.

* *The union bound and its refinements* (`Sigma0`, the Hunter tree): capped by
  Corollary 3.2; the largest recorded tree correction (`0.006241`) is `2.4%`
  of the exact excess `K` at `F1_140`. (The record's `res13` and `qbound` packets reached the same wall
  experimentally.)
* *The no-hit route*: proves the target only where `P[N = 0] >= z_need`,
  disjoint from `RES'''` (I-RES12, and [x10-o5-far2-506.md](x10-o5-far2-506.md)
  Lemma 2.3). Not retried.
* *The run structure*: saturated at a far counter (I-FS Lemma 2.2). Not
  retried.
* *The recorded box*: satisfiable with `Psi_0 = -1/20 < s` (I-F2 Theorem 2.6,
  I-RES14 Theorem 2.2). Not retried.
* *The `Q`-at-the-gate search*: the exact frontier stays below the gate
  constant, its closest approach `0.004093` at `Y105` (I-QS). This note
  explains why the search cannot decide the statement: the missing input is a
  clustering lower bound, not a larger exact range.
* *A direct Bonferroni-3 certificate*: the computable pair sums are
  `0.019253` short of what a three-term certificate needs, and the triple-sum
  upper bound is unavailable (Section 4).

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o5_jointlaw.py` (standard library; the
`Word` class and the rigorous constant brackets of the merged O5 verifier
[verify_506_x10_o5_fs.py](verify_506_x10_o5_fs.py) are imported; exact
`Fraction`/integer arithmetic in every exact decision; no randomness):

* `[0]` constants: `p_loc` two ways and as an exact fraction, `ln 2` and
  `s(400)` brackets by squaring, `c`, the gate constant in
  `(0.101949, 0.101950)`, `1/10` below it, `z_need`, and the no-hit identity
  `1 - p_loc - z_need = (7/30 - s)/2` at three values of `s`;
* `[A]` the exact algebra on grids: the clustering identity, the `K`-form
  target, the `Q`-form target, and the disjoint realization attaining
  `min(1, sum m_d)`;
* `[B]` the DP machinery against the audited record: on `X6080` the 31-window
  hit DP and the 62-window joint DP reproduce the audited `S_sum`,
  `Sigma0 = 0.614381772331950` and `S1 = 0.236488421773056` to every printed
  digit, with `J(0,s) <= min(f(s), p_loc)` at every near `s`;
* `[V]` the fast far-pair and far-triple aggregation against a direct
  `O(n^3)` loop at a toy word with a nontrivial far set;
* `[L]` the ledger of Table 1 at the eight family words, the sign decisions
  (robust to the rounding radius), and the order-3 accounting;
* `[E]` the note table, the order-3 line and the O5 gap-map paragraph, pinned
  by exact parsing of the cells at their printed precision (never by
  substring), with real semantic mutations shown to be caught (a table cell,
  a row label, a sign, the gate classification and a gap-map decimal).

Every block failure is fatal: `check` appends to `FAILS` and `main` returns
`1` when it is nonempty. The counts are asserted by the block structure (eight
family words, `60` near offsets, `16` anchor windows). Peak memory is a few
hundred MB at most, well under the `1.5 GB` limit; the default run is under a
minute on this host.

## 8. Gap-map update

*Gap-map update made by this packet:* a progress paragraph under O5 in
[m2-gap-map-506.md](m2-gap-map-506.md). The O5 label and `ENTRY E23` are
unchanged (OPEN).

## 9. Honesty

**Proved here (from the definitions and the labelled audited imports):**
Lemma 2.1 (the clustering identity), Theorem 2.2 (the `K` form), Theorem 3.1
(the order-2 ceiling), Corollary 3.2 (the clustering necessity).

**Computed exact (finite instances):** for the eight words of Definition 4.1,
`S_sum`, `Sigma0` and `K` by the 31-window hit DP and the 62-window joint DP,
`Amax`, the slack and `K_req`; the order-3 terms at `F1_140`; the `X6080`
validation.

**Computed float (evidence only):** none is used; no proof line uses a float.

**Imported audited:** the Section 1 table at its scopes; the exact `P` and
`P_0` displays of the eight words (15-decimal roundings, carried with the
rounding radius `5 x 10^-16`); the audited `X6080` displays used for
validation.

**Open:** the universal clustering bound `K > K_req`; `Psi > s` on the band;
`RES'''` emptiness; `(P-sound)` on the rest of `RES''`; `(P-complete)` on
`U \ E_16`; `B > L`; composition into `X10'`. No general lower bound is
claimed and no milestone is completed. O5 stays **OPEN**.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O5 at the gate: find a genuinely new joint-law input for `Q` - a lower
  bound on `P[N = 0] + P[N >= 2, O_0^c]` beyond the no-hit floor (equivalently
  an upper bound on `Q`), or a `P_0` lower bound above `(P + 1/10 + s)/2` not
  via the union bound - that gives `Q <= (7/30 - s)/2` at `P = 1/3`; or the
  exact obstruction.
- **Result.** Goal 1 not closed, goal 3 delivered. Proved: the clustering
  identity `K = Sigma0 - alpha = E[(N-2)_+ 1_{O_0}]` with
  `Psi_0 = 2p_loc - P - 1/10 - 2Sigma0 + 2K`; the `K`-form target
  `K > K_req`; the order-2 ceiling (no function of the two-point data, or of
  them plus any intersection upper bounds, beats the union bound); and the
  consequence that a new input must be a multi-origin **lower** bound. Computed
  exact: the ledger at eight audited far-singleton `RES'` words; at
  `F1_140` (the tightest above-gate shape at `L = 400`) a proof must certify
  `96.5%` of `K = 0.262179576` while the tree certifies `2.4%`; the order-3
  accounting
  leaves the near-near pair sum above `0.019253` and the triple-sum upper bound
  unavailable.
- **Epistemic class.** Analytical research note with exact finite
  verification: two proved structural forms and a proved ceiling, exact values
  on explicit words, a validated exact DP; unaudited, not Lean-checked, no
  milestone completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; Definition P/V; the Section 1 imports at their scopes.
- **Evidence.** Sections 2-4; `verify_506_x10_o5_jointlaw.py` (blocks
  `[0]`, `[A]`, `[B]`, `[V]`, `[L]`, `[E]`, exact rational arithmetic in every
  exact decision, check count and `OK` printed).
- **Failed approaches.** Section 6: the union bound and the Hunter tree
  (capped by the ceiling), the no-hit route (disjoint from `RES'''`), the run
  structure (saturated), the recorded box (satisfiable), the `Q`-at-the-gate
  exact search (below the gate constant), and the direct Bonferroni-3
  certificate (pair sums short, triple upper bound unavailable).
- **Recommended next packet.** A universal lower bound on a multi-origin
  probability, in the most promising order-3 form: a bound on
  `P[O_0 cap O_a cap O_b]` for near `a`, `b` from a joint DP, plus a rigorous
  upper bound on `Sum_triples`, aiming at the near-near requirement
  `> 0.019253` at `F1_140`; or a proof that some exactly computable
  clustering term is positive on a genuine subclass (e.g. where the truth has
  a long periodic run), which would give the first `K`-based class beyond the
  union bound. The alternative remains an exact counterexample search where
  `Q` at the gate exceeds `(7/30 - s)/2` (no such word is known).
- **Branch and commit.** `research/506-s50-o5jointlaw-20261221`, based on
  `origin/optimal-noisy` (`0db5c984` at packet start, merged with `012ebd1f`
  before the audit); signed commits per `AGENTS.md`, pushed
  to `origin` by the ssh URL.

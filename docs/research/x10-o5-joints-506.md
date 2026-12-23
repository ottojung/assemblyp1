# O5 at `B = L`: exact joints for the close terms, corrected `T4` decomposition and the exact weighted pair mass (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, entry E23)

Status: **research note. The T4 close-pair overcount is corrected: a component
decomposition of the close graph gives `T4` exactly by local moment DPs, and at
`F1_140` the exact `T4 = 0.019376637889487...` replaces the merged bounds
`0.136436550288036` (mass) and `4.508355036005` (pair count). The exact
`X`-weighted pair mass is computed (`74.89862116977755...`), which decides the
open constant of the massfix note: the required uniform mass is
`0.010778996618404...`, below the attained sharp bound `1/60`, so the
uniform-mass route cannot close the window. The improved rigorous bound is
`S_3 <= 0.077643756942676...`, against the window end `0.068582396570765...`:
not closed. Unaudited, not Lean-checked; O5 stays OPEN and no milestone is
completed. No general lower bound is claimed.**

Session 51, 2026-12-23, branch `research/506-s50-o5joints-20261223`, based on
`origin/optimal-noisy`. This packet answers the recommended next step of
[x10-o5-massfix-506.md](x10-o5-massfix-506.md) (audit
[x10-o5-massfix-506-review.md](x10-o5-massfix-506-review.md), repairs
R-O5MF-1..6 in force): exact multi-origin joints for the close terms, via a
restructured moment DP, or a corrected decomposition without close-pair
overcount. The second route is delivered. Exactly `eps = 1/20`; slice
`B = L`; no other noise rate is considered.

## 0. Result

At the slice `B = L`, `L >= 400`, `S in SING` (exactly one `C`, at `p`), with
`Z[v] = S[(p+v) mod L]` circular, `w = 16`, `off = w-1 = 15`, the read law in
`Z`-coordinates (`read[i] = Z[i]` with probability `19/20`, each other letter
with probability `1/60`, independently), origins `d in Z(L)`,
`O_d` = "there is `j in [0,15]` with `read[d+u] = Z[u]` for all `u in
[-j, 15-j]`", `f(d) = P[O_d]`, `p_loc = f(0)`,
`P2(b,c) = P[O_b cap O_c]`, `Near = {d : 1 <= cyc(d,0) <= 30}`,
`Far = {d : cyc(d,0) >= 31}`, `N_near`, `N_far` the hit counts on `Far`/`Near`
(nonzero origins), `N_A = N_near + N_far` on `O_0`:

```
  T1 = E[C(N_near,3) 1_{O_0}],   T2 = E[C(N_near,2) C(N_far,1) 1_{O_0}],
  T3 = E[C(N_near,1) C(N_far,2) 1_{O_0}],   T4 = E[C(N_far,3) 1_{O_0}] - Triple_far,
  Triple_far = p_loc * sum_{a<b<c far, pairwise far} f(a) f(b) f(c),
  S_3 = T1 + T2 + T3 + T4 + Triple_far.
```

* **(a) Corrected T4 decomposition (Theorem 2.1, proved here).** On a far
  triple `{x,y,z}` let `e` be its number of close pairs (`cyc <= 30`) and call
  it a *single edge*, a *path* or a *triangle* for `e = 1, 2, 3`. With
  ```
      E1 = sum_{close pair {b,c} subset Far} P2(b,c) sum_{d in Far isolated from b,c} f(d),
      E2 = sum_{path triples} P[O_x O_y O_z],   E3 = sum_{triangle triples} P[O_x O_y O_z],
  ```
  the component classes give `T4 = p_loc (E1 + E2 + E3)`; moreover, with
  `M_y = E[1_{O_y} C(k_y,2)]`, `k_y` = far hits within `30` of `y`, and
  `R_x = E[1_{O_x} C(r_x,2)]`, `r_x` = far hits in `(x, x+30]`,
  ```
      E2 + 3 E3 = sum_y M_y,      E3 = sum_x R_x,
      T4 = p_loc ( E1 + sum_y M_y - 2 sum_x R_x ).
  ```
  Every piece is a two- or three-origin joint over a window of at most `91`
  positions, computed exactly by a pending-mask moment DP. This is the
  "decomposition that does not overcount close pairs": a path is counted once,
  not twice, and a triangle is counted exactly once.
* **(b) Exact T4 at `F1_140` (computed exact).**
  ```
      E1 = 0.018211927155663...,   sum_y M_y = 0.007015112010682...,
      sum_x R_x = 0.000034908359503...,
      T4 = 0.019376637889487...
  ```
  against the merged bounds `T4 <= 0.136436550288035563` (massfix) and
  `T4 <= 4.508355036005...` (pair overcount of R-O5S3N-1): the overcount bound
  is loose by a factor `232.7` and the mass bound by `7.0`.
* **(c) Exact `X`-weighted pair mass (computed exact; Theorem 3.1 context).**
  With `X_{b,c} = |(N(b) union N(c)) cap Far \ {b,c}|` as in R-O5S3N-1:
  ```
      Xbar = sum_{b<c close far} P2(b,c) X_{b,c} / sum P2(b,c) = 74.89862116977755...,
  ```
  while the unweighted mean count is `71.393611540443...`. The exact `W` of
  massfix Section 5.3 is `W = 60 NNSUM + 60 NFCLOSE + p_loc sum_{b<c} P2(b,c) X_{b,c}
  = 5.781691547683492...`, hence the required per-origin mass is
  ```
      M_req = (0.0685823965707656 - Triple_far) / W = 0.010778996618404...  <  1/60.
  ```
  Since the sharp context-free mass `1/60` is attained (massfix Theorem 4.1),
  no uniform-mass argument of that shape can close the window. This settles the
  open constant of R-O5MF-5 exactly (the weighted mean is not the unweighted
  one).
* **(d) Improved rigorous bound on `S_3` (Theorem 4.1 and Theorem 4.2,
  proved here).**
  ```
      T2 <= 0.005026827563237...,   T3 <= 0.046967429357429...,
      T4  =  0.019376637889487...   (exact),
      S_3 <= 0.077643756942676...
  ```
  against the merged massfix bound `0.22226520766780003`: improved by a factor
  `2.86`. The window end is `0.068582396570765...`, so the window is **not**
  closed at `F1_140` by this bound; the gap is `0.009061360371911...`. The
  remaining slack is localized: `T4` is exact and `T2` is nearly so, so almost
  all of it is the chain term of `T3` (Section 4, second display).
* **(e) Cross-checks reproduced exactly.** `p_loc`, `S_far`, `S_near`,
  `Sigma0`, `Sigma0_near`, `NNSUM`, `NFCLOSE`, `FFFAR_sum`, `FFCLOSE_sum`,
  `Triple_far`, and `S_2 = 0.321530983717791...` through the exact pair
  decomposition `S_2 = NearNear + NearFarSpread + NearFarClose +
  FarFarSpread + FarFarClose`.

**Not proved.** A `B`-uniform or word-uniform upper bound; the window
uniformly; `S_3` exactly (no exact all-origin joint DP is claimed here); the
trace identity in pure Python at this scale (Section 5.1); `K > K_req` on the
band; `Q <= (7/30-s)/2`; `Psi_0 > s` on `RES'''`; `RES'''` emptiness;
`(P-sound)` on the rest of `RES''`; `(P-complete)` on `U \ E_16`; `B > L`;
composition into `X10'`. No general lower bound is claimed. O5 stays **OPEN**.

## 1. Setting and imports

Exactly `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`s = sqrt(ln2/(2L))`, `L >= 400`, slice `B = L`, `S in SING`. In `Z`-coordinates
the truth has its unique `C` at `0`. The main word is
`F1_140 = A C A^140 G T^257` (`L = 400`, singleton `C` at `p = 1`), so
`Z = C A^140 G T^257 A`.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P/V, `C_506`, `H_10`, `N*` | composition3 + audit | imported audited |
| (I-Z) | `Z`-coordinate product law; disjoint-window independence | x10-o5-mass-506 + audit | imported audited |
| (I-O3C) | `S_2 = 0.321530983717791` exact; pair ledger; window end | x10-o5-order3c-506 + audit (R-O5O3C-1--4) | imported audited |
| (I-OK) | alternating expansion, signs, `Q` conversion | x10-o5-orderk-506 + audit (R-O5O5-1--3) | imported audited |
| (I-O4) | `Triple_far = 0.006261562929628...` exact far DP | x10-o5-order4-506 + audit (R-O5O4-1--5) | imported audited |
| (I-S3UB) | window `[Triple_far, S_2-K_req)`, two-point obstruction | x10-o5-s3ub-506 + audit (R-O5S3-1--2) | imported audited |
| (I-S3N) | `S_3 - Triple_far = T1+T2+T3+T4`; `NNSUM`, `NFCLOSE`, `T2_disjoint` | x10-o5-s3near-506 + audit (R-O5S3N-1--3) | imported audited |
| (I-MF) | exact staircase mass; `X <= 89`; `1/60` attained; `W(D)` convention | x10-o5-massfix-506 + audit (R-O5MF-1--6) | imported audited |

The window end is imported from (I-S3UB)/(I-O3C) as the audited bracket
`[0.0685823965707651, 0.0685823965707656]` (R-O5S3N-2, R-O5O3C-3); it is not
rederived here. No unaudited statement is used as a premise.

## 2. The corrected T4 decomposition

The close graph on `Far` has an edge `{b,c}` iff `cyc(b,c) <= 30`. On a far
triple its connected components are singletons, edges, paths or triangles.

**Theorem 2.1 (exact component decomposition; proved here).** *With `E1, E2,
E3` as in Section 0:*
```
    T4 = p_loc (E1 + E2 + E3),     E2 + 3 E3 = sum_y M_y,     E3 = sum_x R_x.
```
*Proof.* `T4 = sum_{far triples not pairwise far} P[O_0 O_x O_y O_z]`. Since
`0` is far from every far origin, `P[O_0 O_x O_y O_z] = p_loc P[O_x O_y O_z]` by
(I-Z), and the triples with `e >= 1` split into the three component classes.
For a single edge `{b,c}` with `d` isolated, the three windows are pairwise
disjoint, so `P[O_b O_c O_d] = P2(b,c) f(d)`, giving `E1`. For `M_y`: a pair
`{x,z} subset N(y)` is a path at `y` when `x,z` are far, and a triangle when
they are close; every path triple is counted at its unique middle vertex and
every triangle at each of its three vertices, hence `E2 + 3E3 = sum_y M_y`. For
`R_x`: a far hit pair `{y,z} subset (x, x+30]` is automatically pairwise close,
and every triangle is counted at its unique leftmost origin, hence `E3 =
sum_x R_x`. `[]`

Every term of `E1`, `M_y`, `R_x` is a joint over origins in a window of at most
`61 + 30 = 91` positions (`M_y`, `R_x`) or a product of a pair joint and `f`
(`E1`), so all are exact by span or window moment DPs. At `F1_140`,
`sum_y M_y = 0.007015112010682...` and `2 sum_x R_x = 0.000069816719006...`:
the triangle correction is small but not negligible for the exactness of `T4`.

## 3. Exact values at `F1_140`

All values are exact `Fraction`s computed by `verify_506_x10_o5_joints.py`
(standard library only, no numpy, no randomness, one process); the 15-digit
displays are the exact values rounded at that precision.

| quantity | value | kind |
|---|---:|---|
| `p_loc` | `0.770221670140590` | exact, = `(19/20)^16 (7/4)` |
| `S_far` | `0.807772652171853` | exact |
| `S_near` | `0.247397900402255` | exact |
| `Sigma0_near` | `0.168674284541243` | exact |
| `Sigma0` | `0.790838285790941` | exact |
| `NNSUM` | `0.004772077715322` | exact |
| `NFCLOSE` | `0.017251918822457` | exact |
| `FFFAR_sum` | `0.163989460451466` | exact |
| `FFCLOSE_sum` | `0.077316078223672` | exact |
| `T1` | `0.000011299202894` | exact |
| `Triple_far` | `0.006261562929628` | exact |
| `S_2` | `0.321530983717791` | exact |
| `E1` | `0.018211927155663` | exact |
| `sum_y M_y` | `0.007015112010682` | exact |
| `sum_x R_x` | `0.000034908359503` | exact |
| `T4` | `0.019376637889487` | exact |
| `T2 upper` | `0.005026827563237` | certified upper bound |
| `T3 upper` | `0.046967429357429` | certified upper bound |
| `S_3 upper` | `0.077643756942676` | certified upper bound |
| `Xbar` | `74.898621169777550` | exact |
| `W` | `5.781691547683492` | exact |
| `M_req` | `0.010778996618404` | exact |
| window end | `0.068582396570765` | imported audited bracket (I-S3UB)/(I-O3C) |

## 4. Improved bounds on `T2` and `T3`

**Theorem 4.1 (`T2`; proved here).** *With `U_{a,b} = (N(a) union N(b)) cap Far`
for a near pair `a<b` and `P_3(a,b) = P[O_0 O_a O_b]`:*
```
    T2 = sum_{a<b near} P_3(a,b) (S_far - sum_{c in U_{a,b}} f(c))
         + sum_{a<b near} sum_{c in U_{a,b}} P[O_0 O_a O_b O_c],
    sum_{c in U} P[O_0 O_a O_b O_c] <= P_3(a,b) |U| / 60,
```
*hence `T2 <= 0.005026827563237...` (the first sum is `T2_disjoint =
0.002894131396569749...` exactly, the second at most `0.002132696166667...`).*

*Proof.* For `c` far and outside `U_{a,b}`, the four windows `0, a, b, c` are
pairwise disjoint and `P_4 = P_3 f(c)` by (I-Z); the two sums are the split of
`T2` over `c`. For `c in U` use (I-MF): `c` is far from `0`, and
`P[O_c | O_0 O_a O_b] <= 1/60` (condition on a realised alignment window of
each of `0, a, b` and average over realisations: `P[O_c | W] <= kappa_C(c) =
1/60` outside the fixed positions, and the fixed-window case gives `0`). `[]`

**Theorem 4.2 (`T3`; proved here).** *With `F(a) = sum_{b<c both far from a}
P2(b,c)`, `U'_{a,b} = U_{a,b} \ {b}` and `P_3(a,b) = P[O_0 O_a O_b]` for close
near-far pairs `(a,b)`:*
```
    T3 = sum_{a near} P(0,a) F(a) + sum_{a near} H(a),
    H(a) <= sum_{b close a} P_3(a,b) [ S_far - sum_{c in U} f(c) + |U'| / 60 ],
```
*hence `T3 <= 0.046967429357429...`.*

*Proof.* Split the far pair `{b,c}` by whether at least one member is in
`N(a) cap Far`. Both outside: `P_4 = P(0,a) P2(b,c)` by (I-Z), summing to
`P(0,a) F(a)`. At least one inside: overcount by summing over `b in N(a) cap
Far` and all far `c != b`; for `c` outside `U`, the four windows are disjoint
so `P_4 = P_3 f(c)`, and for `c in U'` use `P[O_c | O_0 O_a O_b] <= 1/60`
(I-MF, by the same conditioning on a realised alignment window of `0, a, b`
and averaging as in Theorem 4.1). `[]`

`F(a)` is computed exactly as `(S_a^2 - sum_{Far_a} f^2)/2 + sum_{close pairs
subseteq Far_a} (P2 - f f)`, `S_a = sum_{Far_a} f`, using the exact close-pair
joints; the covariance correction is `sum_{close pairs} (P2 - f f) = FFCLOSE_sum
- sum_{close pairs} f f`.

## 5. The weighted pair mass and what remains

### 5.1 What the exact joints decide

`s3near`/`massfix` left the exact `X`-weighted pair mass open: the bound
`M_needed <= 0.020052036287205380` was rigorous only at `X >= 30`, and
`0.011182703986839298` assumed the weighted mean equalled the unweighted one.
The exact value is `Xbar = 74.898621169777550...` (Section 0(c)), so
`M_req = 0.010778996618404...`: below `1/60 = 0.016666...`. Since `1/60` is
attained (I-MF), no proof that bounds every close origin by a common mass can
close the window: the remaining route must use the actual joint distribution,
not a per-origin mass.

### 5.2 What remains

* **The exact `S_3`.** The `T4` part is exact; `T2` is bounded by
  `0.002132696166667...` away from exact worst case (all in the `U` mass), and
  `T3` by `0.046967429357429` with the chain term
  `sum_{a,b} P_3(a,b) sum_{c in U'} P[O_c | O_0 O_a O_b]` bounded by
  `|U'|/60`. The exact `S_3` needs these chain sums exactly, i.e. 4-origin
  joints for the `930` near-far-close pairs against their `~75` close
  neighbours (about `70 000` exact joints), or an exact all-origin cyclic
  moment DP.
* **The trace route.** An exact cyclic moment DP over the pending-mask state
  `(automaton state, 15-bit mask)` would give `S_3` directly. The forward
  reachable state set at `F1_140` has `949` states, but the trace needs the
  pairing `sum_s (M^L)[s,s]`, which costs `|states| x |states| x L` state
  visits in the straightforward form (`~3.6e8`) and does not fit the default
  budget in pure Python. This is the exact obstruction, not a lower bound on
  `S_3`.

## 6. Finite verifier

`python3 docs/research/verify_506_x10_o5_joints.py` (standard library only, no
numpy, exact `Fraction`/integer arithmetic, no randomness, one process, about
`5.4` minutes, peak memory well under `1.5` GB):

* `[A]` exhaustive validation against literal enumeration of every read on
  short words: `hit_prob`, `joint_prob`, `window_moment` (two-sided,
  one-sided, anchored and filtered) and the full `T4` decomposition, the last
  also at larger `w` against direct triple sums;
* `[B]` the `F1_140` record against the audited displays (`p_loc`, `S_far`,
  `S_near`, `Sigma0`, `Sigma0_near`, `NNSUM`, `NFCLOSE`, `FFFAR_sum`,
  `FFCLOSE_sum`, `Triple_far`, `T1`) and the exact `S_2` decomposition;
* `[C]` exact `T4`, its pieces, and `T4 <=` pair overcount `<=` mass bound;
* `[D]` exact weighted pair mass, `W`, and `M_req < 1/60`;
* `[E]` `T2`, `T3` bounds, nonnegativity, and the `S_3` bound against the
  window;
* `[F]` note pins by exact decimal strings and semantic mutations.

## 7. Honesty

**Proved here:** Theorem 2.1 (the corrected `T4` decomposition), Theorem 4.1
(`T2` bound), Theorem 4.2 (`T3` bound), and the exact `F(a)` formula.

**Computed exact:** all `[B]`-`[D]` values, the close-pair joints,
`Xbar`, `W`, `M_req`, `T4` and its pieces.

**Imported audited:** the Section 1 table (including the window end bracket).

**Context, not used:** the exact `S_3 = 0.066372967749...` at `F1_140` cited in
[x10-o5-massfix-506.md](x10-o5-massfix-506.md) Section 5.4 (external trace DP).
The bound `S_3 <= 0.077643756942676` is consistent with it but does not rely on
it.

**Open:** everything listed in Section 0, in particular a uniform bound and
the exact `S_3`. O5 stays **OPEN**; no milestone is completed.

## Ledger

- **Question.** Deliver exact multi-origin joints for the close terms of the O5
  order-3 decomposition at `F1_140` (restructured moment/trace DP accumulating
  `X`-weighted pair masses, or a corrected decomposition without close-pair
  overcount) and the resulting rigorous `S_3` bound against the window.
- **Result.** The corrected decomposition is delivered: `T4` is exact by local
  moment DPs (`0.019376637889487...` against the merged bounds `0.136436...`
  and `4.508...`). The exact `X`-weighted pair mass is `Xbar =
  74.89862116977755...`, so `W = 5.781691547683492...` and the required uniform
  mass is `0.010778996618404... < 1/60`: the uniform-mass route cannot close.
  The improved rigorous bound is `S_3 <= 0.077643756942676...` (`T2 <=
  0.005026827563237`, `T3 <= 0.046967429357429`, `T4` exact), a factor `2.86`
  below the massfix bound `0.222265207668` and `0.009061360371911` above the
  window end `0.068582396570765`: the window is not closed at `F1_140`.
- **Epistemic class.** Proved decomposition and bound theorems from the
  literal read law, plus exact finite computation at `F1_140`; unaudited; not
  Lean-checked; no general statement.
- **Assumptions.** Exactly `eps = 1/20`; #506 scope lock; slice `B = L`;
  `L >= 400`; `S in SING`; Definition P/V; Section 1 imports at their audited
  scope.
- **Evidence.** Sections 2-5; `verify_506_x10_o5_joints.py` (514 checks,
  including exhaustive small-scale validation).
- **Failed approaches.** Exact all-origin cyclic moment DP (the trace pairing
  costs `|states|^2 L`; the state space is small but the pairing is the
  obstruction); per-pair 4-origin chain joints for all `930` near-far-close
  pairs (about `70 000` joints, beyond the default budget in pure Python);
  uniform per-origin mass `1/60` (now excluded exactly by `M_req < 1/60`).
- **Recommended next packet.** Exact `T3` chain sums: either a batched
  moment DP that accumulates the `930` near-far-close chain masses, or the
  exact cyclic trace with the pairing implemented in a compiled/vectorized
  engine (then `S_3` is decided at `F1_140` outright); alternatively extend the
  exact `T4` engine to a certified family of words and study the margin
  `S_2 - K_req - S_3`.
- **Branch and commit.** `research/506-s50-o5joints-20261223`, based on
  `origin/optimal-noisy`; signed commits per `AGENTS.md`.

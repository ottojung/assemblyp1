# Cross-length separation at the L/B^4 scale (#506, nstar8): a singleton-fibre
structural lemma, the strongest proved bound, the exact missed class, and
the composition question

Status: **research note, partial result, independently audited** in
`nstar8-audit-506.md` (Lemma A passes with one repair: an out-branching vertex
is the tail of at least one multiplicity-1 segment, exactly one iff its total
outdegree is at least 3, two iff it is 2; Theorems 2 and 3 pass; Theorem 4
passes with repairs and stays conditional on the spread hypothesis; the
composition claim passes with a qualification: Theorem 3.1' of
`composition2-promise-506.md` uses only `X5` items 1-4 and does not need
cross-length (US), but "equivalent" overstates the length-first remark),
session 49, branch
`research/506-s49-nstar8-20261211` (base `origin/optimal-noisy` at `6d8e091`).
The uniform cross-length separation
`KL(q_S || q_T) >= c L / B^4` is **not decided**: no uniform proof and no
counterexample were found. What is proved here is

* a structural lemma for primitive singleton-fibre truths at level `L`
  (Lemma A, via the BEST theorem): every branching vertex of the
  order-`(L-1)` de Bruijn graph has exactly two outgoing (and two incoming)
  edge types, one of multiplicity `1`; in particular some `L`-mer occurs
  exactly once;
* from it, a total-variation bound at every level `K <= L` in terms of the
  number of unique `K`-mers (Theorem 2), and a clean proof that
  `p_S != p_T` for distinct class truths of different lengths;
* the strongest unconditional bound obtained by combining the audited
  `m`-support bound with Theorem 2 (Theorem 3), and a proved
  Donsker--Varadhan bound showing `(US)` holds on an explicit
  "spread, bounded `m` and diameter" subclass (Theorem 4), which includes
  all non-proportional pairs satisfying a stated variance hypothesis and
  in particular the one-`C` family;
* the exact inequality-level missed class for those bounds, structural
  necessary conditions for any counterexample, and a finite search
  (census minima `5.336` and `6.701`; no family with ratio tending down).

On the composition question: the promise composition
(`composition2-promise-506.md` on the unverified branch
`research/506-s49-compose2-20261211`, read in its worktree) does **not**
use `(US)` at the `L/B^4` scale, and a weaker cross-length bound would
not by itself make a length-first reduction competitive; see Sec. 8.
No Lean formalization, no manuscript claim, no milestone completion.

Built on the accepted notes on this branch:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope),
[nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md)
with [nstar5-audit-506.md](nstar5-audit-506.md) (`g >= 2`, `|A| >= 2`, the
`k* = 2` bound, the witness `000111`/`00001111`),
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) with
[nstar6-audit-506.md](nstar6-audit-506.md) (same-length closed at
`8 lambda^4/h^2`; Sec. 7 there records the cross-length `m`-bound),
[composition-506.md](composition-506.md) with
[composition-audit-506.md](composition-audit-506.md) (`X1`--`X10`, `X5` item 5
open but not needed). The `nstar7` note on branch
`research/506-s49-nstar7-20261211` at `d1edacd` is treated as unverified;
its `k*`-level bound is in any case dominated by Theorem 3 below
(Sec. 5.3). Audited facts reused are cited as such; everything labelled
**proved here** is proved in this note, except the standard BEST theorem,
which is cited explicitly in Lemma A.

## 1. Question and outcome

At exactly `eps = 1/20`, let `S, T` be primitive circular DNA truths of
lengths `h < h'`, `L <= h`, `h' <= B`, each with singleton own-length
`L`-spectrum fibre, and `q_S != q_T` the read laws. Is

> **(US)** `KL(q_S || q_T) >= c L / B^4` for an absolute `c > 0`,
> uniformly in `L >= 2`?

| Item | Status here |
| --- | --- |
| Singleton-fibre structure at level `L` (Lemma A) | **PROVED here** modulo the cited BEST theorem; finite census in verifier |
| `p_S != p_T`, TV bound by unique `K`-mers (Theorem 2) | **PROVED here** |
| Unconditional bound, all cross pairs (Theorem 3) | **PROVED here** (re-derived): `KL >= (1/2)(4lambda^2)^m g^2/(h^2h'^2)`, max with the `u_T(K)` bound |
| `(US)` on spread + bounded `m`, diameter subclass (Theorem 4) | **PROVED here**; includes spread non-proportional pairs and the one-`C` family |
| `(US)` uniformly in `L` | **OPEN**; no counterexample found (Sec. 7) |
| Missed class for Theorem 3 | **Exact inequalities** in Sec. 6 |
| Does the composition need cross `(US)`? | **No** for Theorem 3.1' as stated; **yes** for a generic KL self-check / sharp `N*` upper bound at `B^4t/L` (Sec. 8) |

## 2. Setting and notation

The channel is `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`, `K = lambda I + (1-lambda) Pi`, `Pi = 11^T/4`.
For a circular word `W` of length `h >= L`, `p_W` is its length-`L`
window law, `P_W^{(K)}` its length-`K` window law (`K <= L`), and
`q_W = K^{tensor L} p_W`. Write

    g = gcd(h,h'),  h = g a,  h' = g b,  gcd(a,b)=1, a<b,
    unit = g/(h h')           (the lattice step for window-law differences)
    D = p_S - p_T,  D^{(K)} = P_S^{(K)} - P_T^{(K)},
    m = min{ |J| : J nonempty, D_J != 0 }   (D_J = marginal on coordinates J)
    k* = min{ K : P_S^{(K)} != P_T^{(K)} }.

Compositions are *proportional* if `c_T/h' = c_S/h` (then `m >= 2`), else
`m = 1`. For primitive proportional survivors `g >= 2` and
`c_S = a d, c_T = b d` with `sum d = g` (nstar5 Lemma 3.1, audited;
recalled in Sec. 5.2). Entries of every `D^{(K)}` and every marginal
`D_J` are integer multiples of `unit`: indeed
`c_S/h - c_T/h' = (h'c_S - h c_T)/(h h')` and `g | (h'c_S - h c_T)`.

Data processing (KL decreases under marginalization) and Pinsker
(`KL >= (1/2)||.||_1^2`) are used only in the valid direction. No lower
bound is pushed through read-side averaging anywhere below.

## 3. Lemma A: structure of a singleton-fibre truth at level L

**Lemma A (proved here, modulo BEST).** Let `S` be a primitive circular
word of length `h >= L >= 2` over a finite alphabet, with singleton
own-length `L`-spectrum fibre. Let `G_S` be its order-`(L-1)` de Bruijn
multigraph (vertices = occurring `(L-1)`-mers, edges = occurring
`L`-mers, multiplicity `m_e` = count in `S`). Then:

1. if every vertex has outdegree_simple `= 1` (one outgoing edge type),
   `G_S` is a simple directed cycle, every `m_e = 1`, and every `L`-mer
   is unique;
2. otherwise every vertex with outdegree_simple `>= 2` has exactly two
   outgoing edge types, with multiplicities `(1, outdeg-1)`; likewise
   for indegree_simple `>= 2` with incoming types;
3. in all cases some `L`-mer occurs exactly once. More precisely the
   edges partition into segments (maximal paths through
   `(1,1)`-vertices, indeg_simple = outdeg_simple = 1) plus the branching
   vertices; all edges of a segment have the same multiplicity, the
   multiplicity-`1` segments are exactly the unique `L`-mers, each
   out-branching vertex is the tail of exactly one multiplicity-`1`
   segment, and `u_S := \#\{unique\ L\text{-}mers\} >= 1` (with
   `u_S = h` in case 1).

*Proof.* Words with the same `L`-spectrum as `S` are exactly the
Eulerian circuits of `G_S` read as words; singleton fibre says there is
one rotation class, primitivity that its `h` rotations are distinct
linear words.

Case 1 is direct: connectedness forces a simple cycle, balance at each
vertex forces consecutive edge multiplicities to be equal, all equal
some `m`, the word is the cycle repeated `m` times, primitivity forces
`m = 1`.

Assume branching exists. Fix an out-branching vertex `v` as root `r`.
We use the **BEST theorem** (van Aardenne-Ehrenfest--Smith/de Bruijn;
standard, cited here): in a strongly connected Eulerian digraph, the
number of Eulerian circuits starting with a specified edge *instance*
`e*` out of `r` (edges distinguished by instance) is
`T_r * prod_u (outdeg(u)-1)!`, where `T_r` is the number of arborescences
directed toward `r` (loops never lie in an arborescence) and `outdeg`
counts loops.

Count linear words starting at `r` whose first edge *type* is a fixed
type `e0` out of `r`. Each such word corresponds to exactly
`(prod_e m_e!)/m_{e0}` labelled circuits with the first instance fixed
(the `(m_{e0}-1)!` assignments of the remaining `e0`-instances and
`m_e!` for other types), independently of the word. Hence, by BEST,

    \#linear words = T_r * prod_u (outdeg(u)-1)! * m_{e0} / prod_e m_e!.

Singleton fibre plus primitivity says these linear words are exactly
the `m_{e0}` rotations of `S` at occurrences of `r` followed by `e0`.
Cancelling `m_{e0} > 0`,

    T_r * prod_u (outdeg(u)-1)! = prod_e m_e!.        (*)

Write `F_u = (outdeg(u)-1)! / prod_{e out of u} m_e!`, so (*) is
`T_r * prod_u F_u = 1`.

An arborescence toward `r` exists in the underlying simple graph
(following the Eulerian circuit from any vertex reaches `r`; remove
loops and take a reverse BFS tree). Fix one, with edge type `e_u` out of
each `u != r`. Choosing an instance of each `e_u` independently gives
`prod_{u != r} m_{e_u}` distinct arborescences, so
`T_r >= prod_{u != r} m_{e_u}` and therefore

    1 >= F_r * prod_{u != r} (m_{e_u} F_u).           (**)

Each factor is `>= 1`:

* `u` simple (one type, multiplicity `m`): `m F_u = m (m-1)!/m! = 1`.
* `u` branching, `e* = e_u`: `m_{e*} F_u` is the multinomial coefficient
  `(d_u-1)! / ((m_{e*}-1)! prod_{e != e*} m_e!)`, a positive integer.
* root `r` branching: `F_r >= 1`. Indeed for parts `m_1..m_k >= 1`,
  `k >= 2`, `S = sum m_i`, one has `prod m_i! <= (S-1)!`: merge two
  parts via `a! b! <= (a+b-1)!` (ratio `C(a+b-1,a)/b >= 1`, with
  equality iff `min(a,b) = 1`) and induct; the stronger
  `prod m_i! <= (S-k+1)!` holds with equality iff the parts are
  `(S-k+1, 1, ..., 1)` up to order. Hence `F_r >= 1`, and `F_r = 1`
  forces `k = 2` and `min m_i = 1` (for `k >= 3`,
  `prod m_i! <= (S-2)! < (S-1)!`).

By (**), every factor in (**) equals `1`. Thus `r` has exactly two
outgoing types, multiplicities `(1, outdeg(r)-1)`. For any other
branching `u`, its multinomial factor is `1`, so at most one part
`(m_{e_u}-1, m_e (e != e_u))` is nonzero; the other parts are `>= 1`,
forcing exactly two types and `m_{e_u} = 1`. Since `r` was an arbitrary
out-branching vertex, every out-branching vertex has the stated form.
Applying the same argument to the reversed word (whose de Bruijn graph
is `G_S` with edges reversed; singleton fibre and primitivity are
preserved) gives the in-branching form.

For (3): balance at an internal `(1,1)`-vertex equates the
multiplicities of its incoming and outgoing segment edges, so segments
have constant multiplicity. The multiplicity-`1` outgoing edge at each
out-branching vertex starts a multiplicity-`1` segment; distinct tails
give distinct segments, each contributing at least one unique `L`-mer.
In case 1 all `h` edges are unique. `[]`

Remarks. (i) The bound `u_S >= 1` is sharp: at `L = 2` the word
`AABAB` over `{A,B}` has spectrum `AA:1, AB:2, BA:2`, a unique
Eulerian circuit (one out-branching vertex `A`, whose two excursions
are the loop `AA` and the twice-traversed `ABA`), and `u_S = 1`
(the loop family of Sec. 7 at `L = 4` has one out-branching and one
in-branching vertex joined by a unique segment of length `2`).
The verifier checks the branching form on all small singleton words.
(ii) Lemma A is exactly the level-`L` stability statement the packet
asked for, in structural form: the `L`-window law of a class truth is
not an arbitrary distribution on `h` points; its support graph has a
forced unique edge at every branching vertex.

## 4. Window-law distance from unique K-mers

For `1 <= K <= L` let `u_W(K)` be the number of `K`-mers occurring
exactly once in `W`, and `U_W(K)` the set of such `K`-mers.

**Proposition 4.1 (proved here).** For cross-length class pairs,
`D^{(K)} != 0` for `K = L` (in fact `p_S != p_T`), and

    ||D^{(K)}||_1 >= u_T(K) * unit,
    ||D^{(K)}||_1 >= |U_S(K) union U_T(K)| * unit   if a > 1.

*Proof.* If `p_S = p_T`, take `w` unique in `S` (Lemma A). Then
`1/h = n_T(w)/h'`, so `n_T(w) = h'/h = b/a`; integrality forces
`a = 1` and `n_T(w) = b`. Then `T`'s spectrum is `b` times `S`'s, i.e.
the spectrum of `S^b`; `T` singleton at length `h'` forces
`T` a rotation of `S^b`, imprimitive, contradiction. Hence
`D^{(L)} != 0` (and `m, k*` are well defined as in Sec. 2).

Let `w` be unique in `T` at level `K`, with `s = n_S(w)`. Then
`|s/h - 1/h'| = unit * |s b - a|` (common denominator `h h'`, numerator
`g(sb-a)`). This is nonzero: `s b = a` with `gcd(a,b)=1`, `b > a >= 1`
is impossible for integer `s >= 0`. Hence `>= unit`. Summing over the
disjoint `w in U_T(K)` gives the first bound. If `w` is unique in `S`
(count `t` in `T`), the difference is `unit * |b - t a|`, nonzero when
`a > 1` (as `t a = b` forces `a | b`, hence `a = 1`); summing over the
union gives the second bound. `[]`

**Theorem 2 (proved here).** For any `1 <= K <= L`,

    KL(q_S || q_T) >= (1/2) (28/31)^{2K} u_T(K)^2 g^2/(h^2 h'^2),

and with `|U_S(K) union U_T(K)|` in place of `u_T(K)` when `a > 1`.

*Proof.* Marginalize the read to its first `K` letters:
`KL(q_S||q_T) >= KL(K^{tensor K} P_S^{(K)} || K^{tensor K} P_T^{(K)})
>= (1/2) ||K^{tensor K} D^{(K)}||_1^2` (data processing, Pinsker).
`||K^{-1}||_{1->1} = 31/28` exactly (column sums
`59/56 + 3/56`; `K^{-1} = (15/14) I - (1/14) Pi`), the `l1` operator
norm of a Kronecker product is the product of the norms, so
`||K^{tensor K} v||_1 >= (28/31)^K ||v||_1` for every signed `v`.
Combine with Proposition 4.1. `[]`

## 5. The strongest unconditional bound

### 5.1 Support lemma and collapse (re-derived)

**Lemma 5.1.** A nonzero signed measure on `Sigma^m` with all
marginals of order `< m` zero has support at least `2^m`.
(Proof: Fourier slicing on the last coordinate as in the audited
nstar6 note: degree `>= m` in the character basis; each slice on
`m-1` coordinates has degree `>= m-1`; one nonzero slice forces its
degree-`(m-1)` coefficients to vanish by the trivial-character
equations, hence the slice is zero, contradiction; so at least two
slices are nonzero and induction applies. The audited repair of the
one-slice case is in [nstar6-audit-506.md](nstar6-audit-506.md) Sec. 2.)

**Lemma 5.2.** If `|J| = m` is minimal with `D_J != 0`, then
`K^{tensor m} D_J = lambda^m D_J`.
(Proof: expand `K^{tensor m} = sum_T lambda^{m-|T|}(1-lambda)^{|T|} Pi_T`;
`Pi_T D_J` is the marginal on `J \ T` tensored with uniform, zero for
`T != empty` by minimality (order `< m`) and for `T = J` by total mass
zero; only `lambda^m D_J` survives.)

### 5.2 Theorem 3

**Theorem 3 (proved here; cross-length form of the audited nstar6
argument, cf. nstar6-audit Sec. 7).** For cross-length pairs as above,

    KL(q_S || q_T) >= (1/2) (4 lambda^2)^m g^2/(h^2 h'^2),     (M)

    KL(q_S || q_T) >= (1/2) (28/31)^{2K} u'(K)^2 g^2/(h^2 h'^2)
                     for every K <= L,                          (U)

where `u'(K) = u_T(K)` if `a = 1` and
`|U_S(K) union U_T(K)|` if `a > 1`. The maximum of (M) and (U) over `K`
is the strongest unconditional bound proved here.

*Proof of (M).* Marginalize to `J` of size `m` with `D_J != 0`.
By Lemma 5.2 and data processing + Pinsker,
`KL >= (1/2) lambda^{2m} ||D_J||_1^2`. By Lemma 5.1
`|supp D_J| >= 2^m` and every nonzero entry is a multiple of `unit`,
so `||D_J||_1 >= 2^m unit`. (U) is Theorem 2. `[]`

Corollaries. Non-proportional (`m = 1`):
`KL >= 2 lambda^2 g^2/(h^2h'^2)`. Proportional (`m >= 2`, primitive so
`g >= 2` by nstar5 Lemma 3.1: if `g = 1` then `c_T = (b/a)c_S` forces
`a | c_S`, a point mass, contradicting primitivity):
`KL >= 8 lambda^4 g^2/(h^2h'^2) >= 32 lambda^4/B^4`.
At `m = 2`, (M) is exactly the audited nstar5 `k* = 2` bound.

### 5.3 Relation to the k*-level bound

The unverified nstar7 note proves (on its branch)
`KL >= 8 lambda^4 (28/31)^{2k*-4} g^2/(h^2h'^2)` for proportional
pairs. Since `(28/31)^{2k*-4} <= 1` and `m >= 2`, (M) dominates it for
every proportional pair, with no `k*` hypothesis. We therefore do not
rely on the nstar7 branch for any bound used here; its `g = 3`
classification (`k* = 3`) is consistent with, but not needed for,
Theorem 3.

## 6. A proved spread-case (US), and the exact missed class

### 6.1 Donsker--Varadhan bound for a sum statistic

**Lemma 6.1 (DV--Bennett).** Let `P, Q` be laws, `G` bounded with
`|G - E_Q G| <= M`, `sigma^2 = Var_Q(G) > 0`,
`Delta = E_P G - E_Q G > 0`. Then
`KL(P||Q) >= min(Delta^2/(4 sigma^2), sigma^2/M^2)`. Consequently, if
`sigma_low^2 <= sigma^2 <= sigma_up^2` are known bounds, then
`KL >= min(Delta^2/(4 sigma_up^2), sigma_low^2/M^2)`.

*Proof.* Donsker--Varadhan: `KL >= t Delta - log E_Q e^{t(G-E_QG)}`
for `t >= 0`. Bennett's mgf bound for a centred variable bounded
above by `M` gives
`log E_Q e^{tX} <= sigma^2 (e^{tM}-1-tM)/M^2 <= sigma^2 t^2` for
`0 <= tM <= 1` (using `e^y-1-y <= y^2` on `[0,1]`). Optimizing
`t Delta - sigma^2 t^2` over `[0, 1/M]` gives the first claim
(maximized at `t = Delta/(2sigma^2)` if admissible, else at `1/M`,
where the value is `>= sigma^2/M^2`). The `min` over the interval for
`sigma^2` follows since `min(Delta^2/(4s), s/M^2)` increases then
decreases in `s`, so its minimum on an interval is at an endpoint,
which simplifies to the stated form. `[]`

### 6.2 Theorem 4 (spread + bounded m, diameter)

Fix integers `M0 >= 1`, `D0 >= 0` and `C1 >= 0`. Let `J` attain `m`,
`diam(J) = max J - min J <= D0`, `m <= M0`. Let
`D0`-step translates `Tsel = {0, D0+1, 2(D0+1), ...} intersect
[0, L-1-diam(J)]` (pairwise disjoint supports `J+t`), `n = |Tsel|`,
`f` the indicator of the positive part of `K^{tensor m} D_J` on
`Sigma^m`, and `F1(y) = sum_{t in Tsel} f(y_{J+t})`. Assume the
**spread hypothesis**

    Var_{X uniform on T} ( E[F1 | X] ) <= C1 * n,               (S)

where `X` is the latent start in `T` and the inner expectation is over
the channel noise. Then

    KL(q_S || q_T) >= c(M0,D0,C1) * L / B^4,

with `c = min{ lambda^2/(D0+1), lambda^2/(8(D0+1)(C1+1/4)),
60^{-M0}/2 } > 0` (the first term covers `L < 2D0+2` via (M)).

*Proof.* Assume `L >= 2D0+2`, so `n >= L/(2(D0+1))`. Per translate,
`E_S f - E_T f = (1/2)||K^{tensor m} D_J||_1
= (1/2) lambda^m ||D_J||_1 >= (1/2)(2lambda)^m unit` (Lemmas 5.1--5.2),
so `Delta >= n (2lambda)^m unit / 2`.
Given `X`, the selected terms are independent (disjoint coordinates),
each Bernoulli with mean `phi` in `[60^{-m}, 1-60^{-m}]` (the positive
set is nonempty and not all of `Sigma^m`; every pattern has noisy
probability at least `60^{-m}`), so conditional variances lie in
`[60^{-M0}/2, 1/4]` summed: `Var(F1|X) in [n 60^{-M0}/2, n/4]`.
With (S), `sigma^2 = Var_T(F1)` satisfies
`n 60^{-M0}/2 <= sigma^2 <= n(C1+1/4)`, and `F1 in [0,n]` so
`M = n` in Lemma 6.1. The two terms of Lemma 6.1 are at least
`L lambda^2/(8(D0+1)(C1+1/4) B^4)` (using `(2lambda)^{2m} >= 4lambda^2`,
`unit^2 >= 1/B^4`, `n >= L/(2(D0+1))`) and
`60^{-M0}/(2n) >= (60^{-M0}/2)(L/B^4)(B^4/L^2) >= (60^{-M0}/2)(L/B^4)`
(using `B^4 >= L^2`). For `L < 2D0+2`, (M) with `m >= 1`, `g >= 1`
gives `KL >= 2lambda^2/B^4 >= lambda^2 L/((D0+1)B^4)`. `[]`

Special cases. (i) *Non-proportional pairs* (`m = 1`, `J` a singleton,
`D0 = 0`, `M0 = 1`, `Tsel` = all positions): (US) holds with
`c = min(0.871/(8C1+2), 1/120)` under (S) alone.
(ii) *One-`C` family* `S = A^{h-1}C`, `T = A^h C`: with
`f = 1_{C}`, `E[F|X]` takes two values differing by `14/15`
(a window contains `C` at most once), so
`Var(E[F|X]) <= (14/15)^2 L/h' <= 1 <= C1 n` with `C1 = 1`, `n = L`.
Hence (US) holds for this family with `c = 1/120` by Theorem 4
(the sharp constant from the `nstar-scale` analysis is `v5/2`;
ours is weaker but uniform and proved by this route).
(iii) The verifier checks (S) with `C1 = 1` and the DV bound
numerically/exactly on one-`C` instances.

### 6.3 Exactly which pairs Theorem 3 misses

For a target constant `c > 0`, Theorem 3 proves
`KL >= c L/B^4` for a pair iff

    (4lambda^2)^m g^2 B^4/(h^2h'^2) >= 2cL,            (i)
    (28/31)^{2K} u'(K)^2 g^2 B^4/(h^2h'^2) >= 2cL
      for some 1 <= K <= L.                            (ii)

The **missed pairs** are those failing both. In normalized form
(`h,h'` of order `B`, `g = O(1)`): (i) fails iff
`(4lambda^2)^m = O(L)`, i.e. `m <= (ln L)/(ln(4lambda^2)) + O(1)`;
(ii) fails iff `u'(K) = O(sqrt(L) (31/28)^K)` for every `K`.
A counterexample sequence with `KL = o(L/B^4)`, `L -> infinity`, must
therefore satisfy, along a subsequence:

* `m = O(log L)` (in fact `(4lambda^2)^m g^2 B^4/(h^2h'^2) = o(L)`);
* `g^2 B^4/(h^2h'^2) = o(L)` (so `g = o(sqrt L)` and
  `B^2/(h h') = o(sqrt L)` in the normalized reading);
* `u'(K) = o(sqrt(L) (31/28)^K (h h')/(g B^2))` for every `K`
  (few unique `K`-mers at every scale, relative to `B`);
* it escapes Theorem 4 for every fixed `(M0,D0,C1)`: no subsequence
  has `m <= M0`, `diam(J) <= D0`, and (S) with constant `C1` for
  some `J` attaining `m` (otherwise Theorem 4 gives
  `KL >= c L/B^4` with `c > 0` depending on the bounds, along that
  subsequence).

Non-proportional pairs with `||Delta||_1 = O(g sqrt(L))` (in
particular the minimal `||Delta||_1 = 2g` shape, which forces
`b c_S - a c_T` to be a single `+-1` pair and, for `g = 1`, counts
given by residues mod `h` as in Sec. 6.3 of the working analysis)
and proportional pairs with `m = 2` or `3`, `g = O(1)`,
`h h' = Theta(B^2)`, and few unique `K`-mers are exactly the
inequality-level missed class. This is a statement about the proof,
not about actual KL: the one-`C` family is in the missed class for
Theorem 3(i) yet satisfies (US) by Theorem 4(ii).

## 7. Finite evidence (no counterexample found)

Companion verifier
[verify_506_nstar8.py](verify_506_nstar8.py) (standard library only)
checks, with exact rational arithmetic for the finite algebraic
claims and float logs for KL values (labelled evidence):

* Lemma A form on all binary singleton words with `h <= 9`,
  `L = 2, 3` (42 and 65 rotation classes) and all DNA singleton words
  with `h <= 6`, `L = 2` (640 classes): branching form and
  `u_S >= 1` in every case;
* the BEST singleton equation
  `T_r prod(outdeg-1)! = prod m_e!` (with `T_r` by exact determinant)
  on six examples, and the BEST count against explicit enumeration
  on the non-singleton witness `000101` at `L = 2` (fibre size 2);
* Theorem 3 (both bounds) on all binary singleton cross pairs with
  `h' <= 8`, `L = 2` (418 pairs) and `L = 3` (845 pairs), float KL;
  census minima of `KL/(L/h'^4)`: `5.336` at `L = 2`
  (`00001`/`000001`, one-`C`) and `6.701` at `L = 3`
  (`0111111`/`01111111`), reproducing nstar5;
* the spread hypothesis and DV bound on one-`C` instances
  (exact moments; e.g. `h = 20, L = 4`: `Var(E[F|X]) = 0.134 <= L`,
  `KL = 1.98e-4 >= 9.6e-5` DV bound);
* family ratios to `L/B^4` (float): one-`C` with `h = 2L`,
  `L = 2..7`, minimum `5.47`; adjacent domain walls
  `A^aB^a`/`A^{a+1}B^{a+1}`, minimum `55.7` in the tested range;
  the `beta = 1` loop family `00011(0011)^{m-1}` (singleton for
  `L >= 4`), minimum `110.5`; the proportional pair
  `001`/`000101` at `L = 3` (`k* = 3`), ratio `140.6`.

All ratios are far above `1`; the minima grow with `L` in the tested
ranges. This is finite evidence only and does not prove (US).

## 8. Does the composition need cross-length (US)?

Read: [composition-506.md](composition-506.md) Secs. 3--4 (Theorem 3.1,
`X1`--`X10`, `X5`), [composition-audit-506.md](composition-audit-506.md),
and `composition2-promise-506.md` on branch
`research/506-s49-compose2-20261211` (Definition P, Theorem 3.1',
unverified, read in its worktree). Answer in three parts.

1. **The conditional composition theorem does not use (US).**
   Theorem 3.1' assumes `X1'`--`X5'` (dispatch, conversion, selector,
   partition, yardstick items 1--4: all proved without any pair
   separation) and the five promise branches `X6'`--`X10'`. Its
   yardstick use is only the *lower* bound
   `N* >= c_B B^4 t/L` (`X5` item 2), so that branches at scale
   `c B^4 t/L` are competitive. The uniform upper bound
   `N* <= C B^4 t/L` (`X5` item 5) is explicitly recorded as open and
   not needed. Pair separation (US) is a route to item 5 only;
   even if (US) held, it would not by itself give item 5 (a union
   bound over all truths of length `<= B` numbers `~4^B`, far beyond
   what a per-pair `KL >= cL/B^4` controls at `n ~ B^4 t/L`).

2. **A generic likelihood self-check at the competitive scale would
   need (US) for cross-length pairs.** The open shared obligation in
   compose2 is a promise-sound self-check: given a candidate `g`
   (possibly of length different from the truth `S`), accept only if
   `g` is a rotation of `S` with error `<= 2^{-u}` at
   `n >= C_0 N*`. A check based on the likelihood ratio
   `q_g` vs `q_S` errs with exponent `n * KL(q_S||q_g)`; at
   `n ~ B^4 t/L` this is `>= ct` for all candidates iff
   cross-length `KL >= c' L/B^4`. With only the proved
   `KL >= c/B^4`, the same check is sound only at `n ~ B^4 t`,
   which is competitive iff `N* >= c'' B^4 t` -- false as a proved
   uniform statement (we know `N* >= c_B B^4 t/L`; the sharp upper
   bound that would make `B^4 t` non-competitive is exactly the open
   `X5` item 5). Specific structural certificates (dense prefix,
   middle-band windows, etc.) might avoid a generic KL check, but
   no such all-regime self-check is proved; this is the (P-sound)
   gap recorded for `X6'`--`X10'`.

3. **Estimating the length first does not circumvent cross-length
   separation.** Exact length estimation is itself discrimination
   between `S` (length `h`) and the closest truth `T` of length
   `h' != h`: if `KL(q_S||q_T) = o(L/B^4)` along a sequence, then at
   `n ~ B^4 t/L` the `n`-fold laws have `TV -> 0` and no estimator
   (length-first or otherwise) distinguishes them with error
   `<= 1/8`. Conversely, the dispatch ceiling `U` in the composition
   estimates `B` from `n` alone (no reads), under the promise
   `n >= C N*`; it does not estimate `h` from reads. Same-length
   separation is now closed (`8 lambda^4/h^2`, audited nstar6), so a
   length-first scheme would still need exactly the cross-length
   bound (US) for its first step, at the same scale. A weaker bound
   `KL >= c/B^4` gives length estimation only at scale `B^4 t`
   (pairwise), not at the competitive `B^4 t/L` scale, unless
   `N*` is in fact larger by a factor `L` -- which is open. If a
   counterexample to (US) existed, `N*` would be larger along that
   sequence, raising the allowance `C N*`; Theorem 3.1' itself would
   be unaffected (it never assumed (US)), and branches proved
   correct at scale `c B^4 t/L <= (c/c_B) N*` would remain
   competitive. What would fail is the sharp scale
   `N* = Theta(B^4 t/L)` and any branch or self-check whose proof
   assumes separation at the `L/B^4` scale.

Conclusion: the composition reduction survives with or without
cross-length (US); (US) at `L/B^4` is needed for the sharp
`N* = Theta(B^4 t/L)` scale and for any generic KL-based
promise-sound self-check at that scale, and a weaker `c/B^4` bound
does not suffice for either at the competitive scale. Length-first
estimation is equivalent to the cross-length problem, not a way
around it.

## 9. Failed approaches and limitations

* **Affinity / mixture bridge.** Invalid (nstar4 audit); not used.
* **`k*`-marginal with `lambda^{2k*}` tensor identity.** False for
  `k* >= 3`; the exact form loses `(30/31)^{k*}` (nstar7, unverified)
  and is dominated by (M) in any case.
* **Full-length `l1` bound.** `||K^{tensor L} D||_1` contracts by up
  to `(28/31)^L`; Theorem 2 quantifies exactly how many unique
  patterns would be needed to survive this, and the one-`C` family
  shows the generic contraction bound is far from tight.
* **Sum statistic without a spread hypothesis.** The conditional
  mean `E[F|X]` is a sliding window sum; for clustered truths its
  variance over `X` can be `Theta(L^2)` (the unverified nstar7
  clustered `g = 3` family is the recorded example; our loop and
  domain-wall families are spread for the statistics tested).
  Theorem 4 makes the needed variance hypothesis explicit instead
  of hiding it.
* **Counting distinct `L`-mers alone.** `u_S >= 1` (Lemma A) gives
  only `TV_L >= unit/2` in the worst case (`a = 1`, `u_T = 1`);
  the segment-length refinement (`u_S` = total length of
  multiplicity-`1` segments) is included in Theorem 2 via `u_T(K)`
  at every level, but a uniform lower bound on segment lengths
  beyond `1` is false (words with `u_S = 1` exist).
* **Counterexample families tested.** One-`C`, domain walls,
  `beta = 1` loop words, the `g = 3` pair `001`/`000101`: all ratios
  `>= 5.3` and growing in the tested ranges (Sec. 7). No family with
  `KL = o(L/B^4)` was found; exact KL for large `L` is out of
  computational reach (`4^L` outcomes), so this is evidence only.

**Conjecture (labelled, unproved).** (US) holds, plausibly with
`c = 5` as in nstar5 Conjecture 7.1 (census minima `5.336`, `6.701`
reproduced here). A uniform proof likely needs Theorem 4 with the
spread hypothesis proved from Lemma A's segment structure (either
the word is spread at scale `L` for the relevant pattern, or a
multiplicity-`1` segment/boundary contributes directly), rather
than any single marginal bound.

## Ledger

* **Question.** For #506-class truths `S, T`, `eps = 1/20`,
  `L <= h < h' <= B`, is `KL(q_S||q_T) >= c L/B^4` uniformly?
  Prove it (e.g. by level-`L` singleton-fibre stability), exhibit
  `KL = o(L/B^4)`, or state the strongest proved bound and exact
  missed class; and say whether the composition needs (US) at this
  scale or a weaker bound suffices via prior length estimation.
* **Result.** Not decided uniformly. Proved: Lemma A (singleton-fibre
  de Bruijn structure via BEST: branching vertices have exactly two
  types, one multiplicity `1`; some `L`-mer is unique; segment
  decomposition); Theorem 2 (TV/KL bound by unique `K`-mer counts at
  every level); Theorem 3 (strongest unconditional bound
  `max{(M),(U)}`, in particular `KL >= 8 lambda^4 g^2/(h^2h'^2)` for
  proportional pairs and `>= 2 lambda^2 g^2/(h^2h'^2)` otherwise);
  Theorem 4 ((US) on the spread + bounded-`m`/diameter subclass,
  including spread non-proportional pairs and one-`C`).
  Missed class: inequalities (i)--(ii) of Sec. 6.3, with necessary
  conditions `m = O(log L)`, `g^2B^4/(h^2h'^2) = o(L)`, few unique
  `K`-mers at all scales, and escape from every fixed-parameter
  spread subclass. No counterexample found (census minima `5.336`,
  `6.701`; tested family ratios `>= 5.47`).
  Composition: Theorem 3.1' (promise form) does not need (US);
  a generic KL self-check / sharp `N*` scale does, and prior length
  estimation is equivalent to cross-length discrimination, so the
  weaker `c/B^4` bound suffices only at the non-competitive
  `B^4 t` scale.
* **Epistemic class.** Proved analytical lemmas/theorems above
  (Lemma A modulo the cited standard BEST theorem), exact finite
  rational checks, and float-log census/family evidence (labelled);
  the uniform `(US)` question is explicitly open. No Lean claim.
* **Assumptions.** Exactly `eps = 1/20`; primitive circular
  singleton own-length `L`-spectrum fibre truths; `L <= h < h' <= B`,
  `L >= 2`; common read length `L`; oriented uniform-start reads.
* **Evidence.** `verify_506_nstar8.py` (29 checks, ends
  `all checks passed`): Lemma A census (binary `h <= 9`, DNA `h <= 6`),
  BEST equation checks, Theorem 3 census (`L = 2`: 418 pairs;
  `L = 3`: 845 pairs), exact DV moments on one-`C`, family ratios.
* **Failed approaches.** Affinity bridge; `lambda^{k*}` identity;
  full-length contraction bound; sum statistic without spread;
  distinct-`L`-mer counting without segment lengths;
  counterexample families (all tested ratios `>> 1` and growing).
* **Recommended next packet.** Prove the spread hypothesis (S) from
  Lemma A's segment structure, or find the clustered boundary
  contribution that replaces it: either every class pair satisfies
  (S) for some bounded `(m, diam)` after passing to a segment pattern,
  or a multiplicity-`1` segment of length `>= cL` (or a boundary
  between long segments) supplies `KL >= cL/B^4` directly. In
  parallel, search for a counterexample in the exact missed class
  of Sec. 6.3 (`m = 2`, `g = 2` or `3`, `h,h' = Theta(B)`,
  `u_T(K)` small at all `K`, spread escaping every fixed bound).
* **Branch and commit.** `research/506-s49-nstar8-20261211`;
  commits recorded in the branch history (signed; base
  `origin/optimal-noisy` at `6d8e091`).

# Proportional cross-length pairs with k* >= 3 at 5% noise: the k*-level bound, the g = 3 structure, and the exact missed class (#506)

Status: **research note, partial result, independently audited** in
`nstar7-audit-506.md` (Lemma 3.1 and Theorem 1 pass; Theorem 2 passes with
three repairs: it needs equal 2-marginals and `L >= 3`, and the divisibility
is `a | c1(S)` and `b | c1(T)`; the Azuma and random-sign prose is heuristic;
the uniform question stays open), session 49, branch
`research/506-s49-nstar7-20261211`. The uniform separation
`KL(q_S || q_T) >= c L / B^4` for proportional cross-length pairs with
`k* >= 3` is **not decided**: no valid proof uniform in `L` and no
counterexample were found. What is proved here is a strengthening of
the audited all-`k*` bound (the exponent improves from `L` to `k*`
and the constant from `2` to `8`, by data processing to the noisy
`k*`-marginal, the exact Lemma-B form at level `k*`, and a support
lemma using both end marginals of the level-`k*` difference), a
complete structural description of the first open case
(`g = 3`, `d = (2,1)` forces `k* = 3`), the exact inequality-level
class that the proved bound misses, and a proved obstruction to the
direct sum-statistic proof route. No Lean formalization, no
manuscript claim, and no claim that milestone 2 is complete.

Built on the accepted notes
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(scope), [nstar3-uniform-separation-506.md](nstar3-uniform-separation-506.md),
[nstar4-audit-506.md](nstar4-audit-506.md) (the affinity-bridge
refutation), [nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md)
(`g >= 2`, `|A| >= 2`, the `k* = 2` lattice bound, the witness
`000111`/`00001111`), and [nstar5-audit-506.md](nstar5-audit-506.md)
(repaired general bound `2 (28/31)^{2L} g^2/(h^2 h'^2)`; `g = 3`,
`d = (2,1)` named as the first open structure). Audited facts reused
below are cited as such; everything else labelled **proved here** is
proved in this note.

## 1. Question and outcome

At exactly `eps = 1/20`, let `S, T` be primitive circular truths of
lengths `h < h' <= B` with `L <= h`, singleton own-length
`L`-spectrum fibres, proportional compositions
`c_T/h' = c_S/h`, and first differing window order `k* >= 3`
(`P_S^{(k)} = P_T^{(k)}` for `k < k*`, `P_S^{(k*)} != P_T^{(k*)}`).
Is

> **(US)** `KL(q_S || q_T) >= c L / B^4` for an absolute `c > 0`,
> uniformly in `L >= 2`?

| Item | Status here |
| --- | --- |
| Proportional, any `k* >= 2` | **PROVED here**: `KL >= 8 lambda^4 (28/31)^{2k*-4} g^2/(h^2h'^2)` (Theorem 1; at `k* = 2` this is the audited nstar5 bound) |
| Normalized form, primitive pairs | **PROVED**: `KL >= 32 lambda^4 (28/31)^{2k*-4} / B^4` |
| `g = 3`, `d = (2,1)`, primitive | **PROVED here**: `k* = 3` exactly (Theorem 2), with `||D_3||_1 = (4/3)|c1(S)/a - c1(T)/b| >= 4/(3ab)` |
| (US) uniformly in `L` | **OPEN**; no counterexample found in the tested families (ratios to `L/B^4` are 238--1647, Sec. 6) |
| Pairs the proved bound misses | **Exact condition** in Sec. 5; in normalized form every pair with `L > (32 lambda^4/c)(28/31)^{2k*-4}` (for `k* = 3`: `L > 19.8/c`) |
| Direct sum-of-triples statistic route | **PROVED obstruction** for the clustered `g = 3` family: `Var(F) >= c L^2` along a sequence (Sec. 7) |

The known audited bounds are: non-proportional pairs
`KL >= 2 lambda^2/(h^2 h'^2)`; proportional `k* = 2` pairs
`KL >= 8 lambda^4 g^2/(h^2 h'^2)`; general proportional pairs
`KL >= 2 (28/31)^{2L} g^2/(h^2 h'^2)` (nstar5 note and audit). The
new bound replaces the exponent `2L` by `2k* - 4` (with the
`lambda^4` prefactor) and is therefore stronger for every pair, by
an exponential factor when `k* << L` and by a constant factor
`4 lambda^4/(28/31)^4 ~= 4.56` even at `k* = L`. It still does not
contain the factor `L` in `(US)`.

## 2. Setting and notation

The 5% channel is `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b` on
a 4-letter alphabet, `lambda = 14/15`,
`K = lambda I + (1 - lambda) Pi`, `Pi = 11^T/4`. For a circular word
`S` of length `h`, `n_S(w)` is the integer count of length-`L`
windows equal to `w`, `p_S = n_S/h`, `P_S^{(k)}` the length-`k`
window law, and `q_S = K^{tensor L} p_S` the read law. Write

    g = gcd(h,h'),  h = g a,  h' = g b,  gcd(a,b) = 1,  a < b.

Proportionality is `c_T = (b/a) c_S`; then `c_S = a d`,
`c_T = b d` for a nonnegative integer vector `d` with `sum d = g`
(the nstar5 Lemma 3.1 argument: primitivity forces `g >= 2`, at most
`g` letters occur, and every positive letter count is a multiple of
`h/g` resp. `h'/g`). The level-`k` difference is
`D_k = P_T^{(k)} - P_S^{(k)}`; its entries are
`(h N_T(w) - h' N_S(w))/(h h')` with `N` integer counts, hence
multiples of `g/(h h')`. Marginalizing a read to its first `k`
letters and applying `K^{tensor k}` to `P_S^{(k)}` gives the noisy
`k`-marginal; data processing (KL decreases under marginalization)
and Pinsker (`KL >= (1/2)||.||_1^2`) are used only in this valid
direction. No lower bound is pushed through read-side averaging or
mixture convexity anywhere below.

## 3. The support lemma at the first differing level

**Lemma 3.1 (proved here).** Let `k* >= 2` and
`D = D_{k*} != 0`. Then `D` has at least four nonzero entries, each
in absolute value at least `g/(h h')`; hence
`||D||_1 >= 4g/(h h')`.

**Proof.** By minimality of `k*`, the `(k*-1)`-window laws agree, so
both end marginals of `D` vanish: summing over the last coordinate
gives the difference of the first `(k*-1)`-marginals, and summing
over the first coordinate gives the difference of the last
`(k*-1)`-marginals. Pick a nonzero entry `D(p0, z1) != 0` with
prefix `p0` (first `k*-1` letters). Row-sum vanishing for the row
`p0` forces a second nonzero entry `(p0, z2)`, `z2 != z1`. The
suffix marginal for the suffix of the first entry (its last
`k*-1` letters) sums `D(x, suffix)` over the first letter `x`; the
term `x = p0`'s first letter is nonzero, so another term with a
different first letter is nonzero. That entry has a different
prefix row, which also contains at least two nonzero entries by its
row sum. The four entries are distinct. The lattice statement is in
Sec. 2. `[]`

Remark. For `k* = 2` this is the audited four-entry argument. For
`k* >= 3` it uses *both* end marginals, which the level-`L` tensor
does not have (it has only zero 1-marginals, where the support-2
tensor of the nstar5 audit is a counterexample to four entries).
This is exactly why the bound below is stated at level `k*`, not
level `L`.

## 4. The unified bound

**Theorem 1 (proved here).** For proportional cross-length pairs
with `k* >= 2`,

    KL(q_S || q_T) >= 8 lambda^4 (28/31)^{2k* - 4} g^2/(h^2 h'^2).

In particular, for primitive pairs (`g >= 2`, audited) with
`h' <= B`,

    KL(q_S || q_T) >= 32 lambda^4 (28/31)^{2k* - 4} / B^4.

**Proof.** Three steps, each in the valid direction.

(i) *Exact form at level k*.* Expand
`K^{tensor k} = sum_J lambda^{k-|J|} (1-lambda)^{|J|} Pi_J`, where
`Pi_J` averages the coordinates in `J`. The term `Pi_J D` is a
multiple of the marginal of `D` on the complement of `J`. It
vanishes if the complement is contained in `{1,...,k-1}` or in
`{2,...,k}` (both marginals vanish by Lemma 3.1, and further
marginalization preserves vanishing), i.e. if `k in J` or
`1 in J`. The surviving terms are `J subseteq {2,...,k-1}`, giving
the exact identity (the level-`k` form of nstar4 Lemma B)

    K^{tensor k*} D_{k*} = lambda^{k*} A^{tensor (k*-2)} D_{k*},
    A = I + ((1-lambda)/lambda) Pi = I + (1/56) 11^T

on the middle `k*-2` coordinates (empty tensor = identity if
`k* = 2`).

(ii) *Inverse norm of A.* `A^{-1} = I - (1/60) 11^T` (since
`(I + aJ)(I + bJ) = I` for `a = 1/56`, `b = -1/60`:
`a + b + 4ab = 0`), with absolute column sum `59/60 + 3/60 = 31/30`.
The `l1` operator norm of a matrix is its maximum absolute column
sum, and that of a tensor power is the product, so
`||A^{tensor (k*-2)} v||_1 >= (30/31)^{k*-2} ||v||_1` for every
signed `v`. Hence
`||K^{tensor k*} D||_1 >= lambda^{k*} (30/31)^{k*-2} ||D||_1`.

(iii) *Data processing and Pinsker.* Marginalizing the read to its
first `k*` letters gives the noisy `k*`-marginals
`K^{tensor k*} P_S^{(k*)}`, `K^{tensor k*} P_T^{(k*)}`, whose
difference is `K^{tensor k*} D`. Data processing gives
`KL(q_S||q_T) >= KL(k*-marginals) >= (1/2)||K^{tensor k*} D||_1^2`.
With Lemma 3.1,
`KL >= (1/2) lambda^{2k*} (30/31)^{2k*-4} (4g/(h h'))^2
     = 8 lambda^4 (28/31)^{2k*-4} g^2/(h^2 h'^2)`,
using `lambda * 30/31 = 28/31`. `[]`

At `k* = 2` this is `8 lambda^4 g^2/(h^2 h'^2)`, the audited nstar5
Proposition 5.2, recovered by the same argument. For `k* >= 3` it
improves the audited general bound `2 (28/31)^{2L} g^2/(h^2h'^2)`:
the exponent `2L` becomes `2k* - 4` and the constant `2` becomes
`8 lambda^4 (28/31)^{-4} ~= 9.13` in units of `(28/31)^{2k*}`.

## 5. The g = 3, d = (2,1) structure: k* = 3 exactly

**Theorem 2 (proved here).** Let `S, T` be primitive proportional
cross-length pairs with `g = 3` and reduced composition
`d = (2,1)` (after relabelling the two occurring letters `X, Y`;
`h = 3a`, `h' = 3b`, `a < b`, compositions `(2a,a)`, `(2b,b)`).
Then `k* = 3` exactly, and with `c1(W)` = number of `YX`-gaps of
size 1 in `W` (equivalently the number of length-3 windows `YXY`),

    ||D_3||_1 = (4/3) |c1(S)/a - c1(T)/b| >= 4/(3ab),

and Theorem 1 gives
`KL >= 8 lambda^4 (28/31)^2 / (9 a^2 b^2) ~= 0.550/(a^2 b^2)`.

**Proof.** Equal 2-window laws give scaled integer counts
`n_S(xy) = a e_{xy}`, `n_T(xy) = b e_{xy}` (since
`b n_S = a n_T` and `gcd(a,b) = 1`), where `e` has row and column
sums `(2,1)`. Writing `e_XX = t` forces
`e = [[t, 2-t],[2-t, t-1]]`; nonnegativity gives `t in {1,2}`.
Both letters occur in a circular word, so `XY` and `YX` transitions
occur, hence `e_XY, e_YX >= 1`, forcing `t = 1`:
`e = [[1,1],[1,0]]`, the loop-plus-two-cycle of the nstar5 audit.
In particular there is no `YY` adjacency. The `X`-gaps between
successive `Y`s are `>= 1` and sum to `2a` (resp. `2b`) over `a`
(resp. `b`) gaps. Length-3 window counts are, with
`c1 = c1(W)`: `YXY: c1`, `XXX: c1`, `XXY: a-c1`, `YXX: a-c1`,
`XYX: a`, all others `0` (a gap of size `g` contributes
`max(g-2,0)` windows `XXX`, one `XXY` iff `g >= 2`, one `YXY` iff
`g = 1`, one `XYX` per `Y`). Hence the 3-window laws agree iff
`c1(S)/a = c1(T)/b`. If they agreed, `b | c1(S)` and
`c1(S) <= a < b` would give `c1(S) = 0`, so every gap of `S` is
`>= 2`; summing to `2a` over `a` gaps gives all gaps `= 2`. The
same holds for `T`, giving `T = (YXX)^b` with `b >= 2`,
imprimitive, a contradiction. Thus the 3-window laws differ; the
1- and 2-window laws agree by proportionality and by `e`, so
`k* = 3`. The displayed `||D_3||_1` is the sum of the four pattern
differences `+- (1/3)|c1(S)/a - c1(T)/b|`; it is nonzero, and
integrality (`b c1(S) - a c1(T)` a nonzero integer) gives the lower
bound. `[]`

So the first open case named by the audit is not a family with
arbitrarily large `k*`: within the class it is exactly `k* = 3`,
and the only missing ingredient for `(US)` there is the factor
`L` (the bound is `Theta(1/(a^2b^2)) = Theta(1/B^4)`).

## 6. Exactly which pairs the proved bound misses

Theorem 1 implies `KL >= c L/B^4` for a given absolute `c` exactly
when

    L <= (8 lambda^4 / c) (28/31)^{2k*-4} g^2 B^4/(h^2 h'^2).   (*)

The **missed pairs** (relative to this bound and the target with
constant `c`) are those failing `(*)`. Two useful readings:

* *Normalized (worst-case) reading.* Using only `g >= 2` and
  `h h' <= B^2`, the proved bound is
  `32 lambda^4 (28/31)^{2k*-4}/B^4`, which implies the target only
  if `L <= (32 lambda^4/c)(28/31)^{2k*-4}`. For `k* = 3` the
  right side is `~= 19.8/c`; for larger `k*` it decays
  exponentially in `k*`. Thus in normalized form the bound misses
  every pair with `L` larger than an absolute constant (depending
  on `c` and exponentially small in `k*`), including all `g = 3`,
  `d = (2,1)` pairs with large `L` (their `k* = 3` by Theorem 2)
  and all pairs with `k* = Theta(L)` and large `L`.
* *Exact reading.* Pairs with `g^2 B^4/(h^2 h'^2)` large (short
  words relative to `B`, or `g` close to `h`) can satisfy `(*)`
  for larger `L`. For the `g = 3` family of Theorem 2, `(*)` is
  `L <= (44.6/c)(b/a)^2` (using
  `g^2 B^4/(h^2h'^2) = 9 (3b)^4/(9a^2 9b^2) = 9b^2/a^2` and
  `8 lambda^4 (28/31)^2 * 9 ~= 44.6`); with `b = a+2` (clustered /
  spread below) this is `L <=~ 44.6/c`, and with `b >> a` it
  permits larger `L`. No pair is claimed to actually violate
  `(US)`; "missed" means only that Theorem 1 does not prove the
  target for it.

For `L` bounded in terms of `c` and `k*`, `(*)` can hold; e.g. at
`k* = 3` and `b/a` bounded below, small `L` are covered. The
uniform-in-`L` question is precisely the regime `L -> infinity`
with `k*` fixed (`= 3` in the `g = 3` case) or growing.

## 7. Why the direct sum statistic cannot supply the factor L

A natural proof attempt for `k* = 3` is the statistic
`F(y) = #{i <= L-2 : (y_i,y_{i+1},y_{i+2}) = YXY}` (or any fixed
linear functional of the length-3 read marginals), whose mean
difference is `(L-2)` times a fixed multiple of
`Delta = |c1(S)/a - c1(T)/b|`. This route is obstructed, as a
method, by the clustered `g = 3` family: take `b = a + 2` (`a` odd),
`S` with gaps `[1]^x [4] [3]^{a-x-1}`, `x = (a+1)/2`, and `T`
analogously (`y = (a+3)/2` gaps of size 1; then
`b x - a y = 1`, so `Delta = 1/(ab)`). For starts (`X` = clean
window start) lying deep inside the alternating (`1010...`) block,
`E[F|X] >= (19/20)^3 (L-3)/2`; for starts deep inside the sparse
(`0001`-repeating) block, every clean triple has
`P(noisy triple = YXY) <= (1/60)(19/20)^2 < 0.016`, so
`E[F|X] <= 0.016 (L-2)`. For `L >= 8` and `a >= 8L` both kinds of
starts have probability at least `1/4` (the alternating segment has
length `a+1` and the sparse segment length `2a-6` inside a word of
length `3a`, so interior starts are `(a+1-L)/(3a)` and
`>= (2a-6-L)/(3a)` of all starts), and the two conditional means
differ by at least `L/4`. By the law of total
variance applied to `E[F|X]`,

    Var_{q_T}(F) >= Var(E[F|X]) >= c0 L^2

with an absolute `c0 > 0` along this sequence. The mean difference
is `(L-2) * O(Delta) = O(L/(ab))`, so the mean/standard-deviation
ratio is `O(1/(ab))`: threshold, Chebyshev, or Pinsker arguments
using only the first two moments of `F` lose the factor `L`
entirely. Random signs do not repair this in general: they make the
*expected* variance `O(L)`, but they also reduce the coherent mean
difference from `L Delta` to `sqrt(L) Delta`, leaving the same
ratio; and a martingale (Azuma) variance proxy for `F` under the
mixture `q_T` is not `O(L)`, because one revealed letter can move
the posterior over the latent start (hence over the expected sum of
*all* future terms) by `O(L)`. This is a statement about this
statistic and this method, not about `(US)`: the full read law
carries strictly more information (Sec. 8), and no direction of
mixture convexity is invoked.

## 8. Finite evidence (no counterexample in the tested families)

The companion verifier
[verify_506_nstar7_kstar3.py](verify_506_nstar7_kstar3.py) checks,
for three explicit `g = 3` families (adjacent-defect:
gaps `[1,3,2,...]`; clustered: `[1]^x[4][3]^...`; spread:
alternating `1,3` with one `4`), at the displayed parameters:
primitivity, singleton own-length fibre at the stated `L`
(exact Eulerian-circuit enumeration in the order-`(L-1)` de Bruijn
graph, counting circuits through the rarest `L`-mer), `k* = 3`,
`Delta = 1/(ab)`, `|supp D_3| = 4`, `||D_3||_1 = 4g/(h h')`
exactly, the identity `K^{tensor 3} D_3 = lambda^3 A_2 D_3` in exact
rational arithmetic, and the certified Pinsker bound from the exact
noisy 3-marginal. Full-read `KL` values below use exact integer
read probabilities with floating-point logs (numeric evidence, not
certified brackets); in every row the exact Pinsker bound already
exceeds the Theorem 1 bound, as proved.

| family | a, b | L | KL (numeric) | KL / (L/B^4) |
| --- | --- | --- | --- | --- |
| adjacent-defect | 10, 11 | 7 | 0.00141 | 238 |
| adjacent-defect | 20, 21 | 9 | 0.000206 | 361 |
| clustered | 21, 23 | 7 | 0.000500 | 1619 |
| spread | 21, 23 | 9 | 0.000654 | 1647 |

The ratios are far above 1 throughout, and larger for the
clustered/spread families than for adjacent-defect at comparable
parameters. This is finite evidence only: it does
not prove `(US)`, and the families tested are the natural
minimal-defect ones, not an exhaustive search. The verifier also
checks `Var(F)/L^2 ~= 0.025 > 0.02` for the clustered `T` at
`L = 9`, consistent with Sec. 7.

## 9. Failed approaches and limitations

* **Affinity bridge through read-side averaging.** Invalid
  (nstar4 audit); not used here. All steps above are data
  processing (marginalization) and Pinsker in the correct
  direction, plus exact linear algebra at level `k*`.
* **Tensor identity `K^{tensor k*} D = lambda^{k*} D`.** False for
  `k* >= 3` (nstar3 counterexample); replaced here by the exact
  `lambda^{k*} A^{tensor(k*-2)}` form, whose `l1` loss is
  `(30/31)^{k*-2}`, not `1`.
* **Support bound from zero 1-marginals at level L.** False
  (support-2 tensor, nstar5 audit); the four-entry bound is
  recovered at level `k*` from *both* end marginals (Lemma 3.1).
* **Sum of local statistics / random signs / Azuma proxy.**
  Obstructed on the clustered family (Sec. 7): the latent start
  (alternating vs sparse block) is a common cause of all local
  terms, so the variance is `Theta(L^2)`, and posterior updates
  move future expectations by `O(L)` per letter.
* **Component-assignment (rarest-pattern) arguments.** Plausible
  (boundary windows occur once and carry weight `1/h` vs `1/h'`),
  but a uniform proof needs a stability statement for the
  singleton-fibre condition at level `L` (how many `L`-mers are
  rare, and how separated their noisy laws are) that is not
  proved here. The finite families above have unique boundary
  `L`-mers, but no general counting theorem is claimed.
* **Counterexample search.** The adjacent-defect, clustered, and
  spread `g = 3` families all have ratios growing away from the
  target; no family with `KL = o(L/B^4)` was found. Exact `KL` at
  large `L` is out of reach (`4^L$` reads), so this is evidence,
  not a decision.

**Conjecture (labelled, unproved).** `(US)` might still hold: a
proof would likely need the singleton-fibre stability at level
`L` (rare-pattern structure) rather than any marginal at level
`<= k*`, since every fixed-level marginal loses the factor `L` in
the clustered regime. This note neither proves nor refutes it.

## Ledger

* **Question.** For proportional cross-length #506-class pairs
  (primitive, singleton own-length `L`-spectrum fibre,
  `L <= h < h' <= B`) with `k* >= 3` at `eps = 1/20`, is
  `KL(q_S||q_T) >= c L/B^4` for an absolute `c > 0`, uniformly in
  `L >= 2`? Decide it, or prove the strongest uniform bound and
  name exactly the missed pairs.
* **Result.** Not decided. Proved: the unified bound
  `KL >= 8 lambda^4 (28/31)^{2k*-4} g^2/(h^2h'^2)`
  (Theorem 1, via the both-end-marginals support lemma, the exact
  level-`k*` form `lambda^{k*} A^{tensor(k*-2)}`, and data
  processing + Pinsker — no mixture-convexity step), improving
  the audited `2 (28/31)^{2L} g^2/(h^2h'^2)`; and for the first
  open case `g = 3`, `d = (2,1)` the exact value `k* = 3` with
  `||D_3||_1 >= 4/(3ab)` (Theorem 2). The bound implies `(US)`
  with constant `c` exactly when `(*)` holds; in normalized form
  it misses all pairs with
  `L > (32 lambda^4/c)(28/31)^{2k*-4}` (for `k* = 3`:
  `L > 19.8/c`), including large-`L` `g = 3` pairs and
  `k* = Theta(L)` pairs. A proved variance obstruction shows the
  direct sum-statistic route cannot supply the factor `L` on the
  clustered family. No counterexample was found (tested ratios
  238--1647).
* **Epistemic class.** Two proved analytical theorems, one proved
  method-obstruction for a specific family/statistic, exact
  finite rational computations, and numeric-log KL evidence
  (labelled); the uniform question is explicitly open.
* **Assumptions.** Exactly `eps = 1/20`; primitive circular
  singleton-fibre truths; `L <= h < h' <= B`, `L >= 2`; common
  read length `L`; proportional compositions; `k* >= 3` (the
  bound is stated and proved for `k* >= 2`).
* **Evidence.** `verify_506_nstar7_kstar3.py` (55 checks, ends
  `OK`): exact `D_3`, support/lattice, Lemma-B identity,
  `||A^{-1}||_1 = 31/30`, `e`-enumeration, singleton fibres by
  Eulerian DFS, exact Pinsker bounds, and numeric KL table.
* **Failed approaches.** Affinity bridge; `lambda^{k*}` tensor
  identity; support-2 level-`L` bound; sum-of-triples statistic
  (variance `Theta(L^2)` on clustered family); random-sign and
  Azuma repairs (mean difference and posterior-increment obstructions);
  rare-pattern/component arguments without a singleton-stability
  theorem; counterexample families (all tested ratios >> 1).
* **Recommended next packet.** Prove or refute a singleton-fibre
  stability statement at level `L` usable for a component
  argument: e.g. every primitive singleton-fibre word has an
  `L`-mer occurring once, with quantitative separation of its
  noisy law from the competing word's pattern laws — or exhibit
  a class pair violating it with `KL = o(L/B^4)`. In parallel,
  classify `k* >= 4` via reduced triple distributions `m` with
  both 2-marginals equal to `e` (sum `g`, connected support).
* **Branch and commit.** `research/506-s49-nstar7-20261211`;
  commits recorded in the branch history (signed; base
  `origin/optimal-noisy` fast-forwarded to include the integrated
  nstar5 note and audit).

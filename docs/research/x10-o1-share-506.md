# The shared-one exclusion for two-petal truths: support rigidity, a necklace bound on the fibre, and exact evidence for the degree-3 exclusion (#506, milestone 2, leaf O1)

Status: **research note; new proofs here modulo the audited imports named
below; exact finite searches as evidence; no Lean; no manuscript change;
not independently audited.** Session 50, 2026-12-15/16, branch
`research/506-s50-o1share-20261215`, based on `origin/optimal-noisy` at
`61002386`. Exactly `epsilon = 1/20` symmetric substitution; no other noise
rate. Milestone 2 is **not** claimed, no general lower bound is proved, and
leaf O1 stays **OPEN**.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; estimator gets neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Inputs read on `origin/optimal-noisy`: the O1 entry of
[m2-gap-map-506.md](m2-gap-map-506.md); [x7-o1-r0-506.md](x7-o1-r0-506.md)
with its audit [x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) (repairs
R-r0-1-R-r0-6); [x7-o1-tb-506.md](x7-o1-tb-506.md) with
[x7-o1-tb-review-506.md](x7-o1-tb-review-506.md); [x7-o1-tag0-506.md](x7-o1-tag0-506.md)
with [x7-o1-tag0-review-506.md](x7-o1-tag0-review-506.md); and
[x7-o1-arm-506.md](x7-o1-arm-506.md) with
[x7-o1-arm-review-506.md](x7-o1-arm-review-506.md).

Companion finite check:
[`verify_506_x10_o1_share.py`](verify_506_x10_o1_share.py) (standard
library only; exact integers and `Fraction`s; no floating point in any
decision; 75 checks). It checks the exact constants and cutoffs, the
necklace counts, the fibre examples cited below (recomputed with an exact
Euler enumeration), the two-petal numerator formula with the repaired
factor `m2`, support equality on witnesses, the r0 pair tables, the
degree-2-only shared-one example, and two small exhaustive truth searches.
It checks no analytical proof, and the exhaustive statements are complete
only for the stated bounds.

Labels: **proved here** (argument below from the Sec. 1 imports),
**imported audited**, **verified finite** (exact bounded computation),
**open**, **conjecture** (labelled), **refuted** (for the named method
only).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Support equality at a balanced degree, in the direction needed: at degrees `<= 3` every pattern of the light cycle `Y` also occurs (with positive count) in the heavy cycle `C` | **PROVED here** (Lemma 3.1, Corollary 3.2) |
| 2 | Necklace bound on the fibre, `F(m 1_C + m2 1_Y) >= N(m,m2)`; hence singleton fibre forces `min(m,m2) = 1` when the petals are edge-disjoint | **PROVED here** (Lemma 4.1) |
| 3 | Sharpened two-petal reduction: for a `PB1` truth with two-petal form, edge-disjoint petals and singleton fibre, `min(m,m2) = 1`, `r0` is the minimal separating degree of `(Y, C)`, and triple balance makes `C, Y` equal at degrees `2,3` | **PROVED here** (Theorem 4.3) |
| 4 | Shared-one exclusion: no pair of simple cycles with equal normalized degree-`2,3` marginals and `gcd(|C|,|Y|) > 1` shares exactly one vertex | **OPEN** (Conjecture 5.1). No counterexample in the exact searches of Sec. 6 (complete for the binary `L = 6` vertex universe); not proved |
| 5 | `k >= 2` shared vertices force fibre `>= 2` (edge-disjoint petals) | **OPEN** (Conjecture 5.2); verified finite on the examples of Sec. 6.3; not proved |
| 6 | The `t_w >= 2` question of [x7-o1-r0-review-506.md](x7-o1-r0-review-506.md)'s recommended packet (b) | **SUPERSEDED in the needed form**: the singleton step needs `F >= 2`, obtained from Lemma 4.1 without any `t_w` estimate; `F >= 2` for `k >= 2` is Conjecture 5.2 |
| 7 | Conjecture 5.1 (`r0 = 4` for every triple-balanced truth) | **OPEN**; now reduced (for two-petal truths) to Conjectures 5.1-5.2 of this note |
| 8 | O1 / Milestone 2 / Lean / manuscript | **OPEN / NOT CLAIMED / NOT DONE / NOT CHANGED** |

The honest summary: the shared-one exclusion is **not** proved. What is
proved here is the structural reduction that isolates it: support equality
at every balanced degree, the necklace bound that kills the `m, m2 >= 2`
part of a two-petal truth, and the exact form of `r0` for two-petal truths.
The exclusion itself is open, and the exact searches of Sec. 6 (including a
complete enumeration of the binary `L = 6` vertex universe) find no
counterexample. Nothing is upgraded.

## 1. Setting and imports

### 1.1 Benchmark and notation

Exactly as in [x7-o1-r0-506.md](x7-o1-r0-506.md) Sec. 1.1 (which follows
[x7-o1-tb-506.md](x7-o1-tb-506.md) Sec. 1.1): `epsilon = 1/20`,
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`, `lambda = 14/15`,
`alpha = 59/56`; `C_506` the primitive circular DNA truths of length
`h >= L >= 2` with singleton own-length `L`-spectrum fibre; `n` iid
uniform-start oriented length-`L` reads; the estimator sees `n, L, delta`
and the reads, never `h` or `B`; regimes `R0`-`R4`,
`K = ceil(L sqrt(V^L))`, `K4 = max(64K, ceil((D K L)^{1/4}))`,
`V = 3307/3136`, `D = 4^L`, `R3 = {K <= h < K4}`, `c_B = 1/52500`,
`X5(2)`: `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`; on `R3`,
`not (D) <=> h^4 < L 4^L`.

For a circular word `X` of length `N` and offsets `A` (a set of positions
in `[0, L-1]`) write `T_A(X)(phi) = #{x mod N : X_{x+a} = phi(a) for every
a in A}`; `M_t(X) = T_{0,t}(X)`. **`r`-balance** of `S` against `C` means
`T_A(S) = (h/p) T_A(C)` for every `A` with `|A| = r`; equivalently every
degree-`r` numerator vanishes, `N_P(S) = |p d_h(P) - e_P h| = 0`, in the
notation of [x7-o1-tb-506.md](x7-o1-tb-506.md) Sec. 1.1. `PB1` and `Res*`
are as in [x7-o1-tag0-506.md](x7-o1-tag0-506.md) Sec. 4.1; `TB = PB1 \ A3*`
is the triple-balanced (or triple-subthreshold) remainder. The **minimal
separating degree** `r0(S, C)` is the least `r >= 1` for which `S` is not
`r`-balanced against `C`; for triple-balanced truths `r0 in [4, L]`
([x7-o1-r0-506.md](x7-o1-r0-506.md) Sec. 1.1).

A **two-petal form** of a truth is a window multiset
`c_S = m 1_C + m2 1_Y` with `m, m2 >= 1` and `C, Y` distinct simple cycles
of its spectrum graph ([x7-o1-r0-506.md](x7-o1-r0-506.md) Sec. 3.4). The
**fibre** of a window multiset `c` is the set of circular words whose
length-`L` window multiset is `c`; `F(c)` is its size. `C_506` truths have
`F(c_S) = 1`.

### 1.2 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| Degree-`r` tag-0 arm | `PB1`, `A3*`, `TB`, `Ar*`; the arm is `(P-sound)` at `52500 C_eff` and `(P-complete)` on `Ar*`; `S = C^m W` with `C` the varying cycle; pair balance | [x7-o1-tb-506.md](x7-o1-tb-506.md) Secs. 1-4 as repaired by [x7-o1-tb-review-506.md](x7-o1-tb-review-506.md) (PASS with repairs R-TB1-R-TB7) |
| Structural lemmas | support equality at a balanced degree (Lemma 3.1/Corollary 3.2 there); two-petal reduction (Theorem 3.5 there, with the repaired parts (1) and (4)) | [x7-o1-r0-506.md](x7-o1-r0-506.md) as repaired by [x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) (PASS with repairs R-r0-1-R-r0-6) |
| Euler-fibre identity | `t_w prod_v (out(v)-1)! = prod_e c(e)! sum_{T in Fibre(c)} 1/per(T)`, and in particular `F(c) >= t_w prod(out-1)!/prod c!` | [x7-o1-r0-506.md](x7-o1-r0-506.md) Theorem 3.4 (elementary BEST; audited) |
| Pair-balance divisibility | pair balance forces `gcd(p,w) > 1` | [x7-multi-506.md](x7-multi-506.md) Thm. 5.1 (audited) |
| Bouquet fibre | a bouquet `m 1_X + 1_Y` with `X, Y` sharing one vertex has a singleton fibre | [x7-o1-arm-506.md](x7-o1-arm-506.md) Thm. 2.4 (audited) |

No import is used outside its audited scope.

## 2. The configuration

Conjecture 5.1 of [x7-o1-r0-506.md](x7-o1-r0-506.md) says that every
triple-balanced truth has `r0 = 4`. The r0 note reduces the two-petal case
to a question about two words: by Theorem 3.5(3) there, `r0(S, C)` is the
minimal separating degree of `Y` and `C`, so a two-petal truth with
`r0 >= 5` would be a pair of simple cycles with equal normalized degree-`2`
and degree-`3` marginals. Its Sec. 5 item 1 asks whether such a pair can
share exactly one vertex. This note attacks that question.

**Why sharing a vertex is the relevant configuration.** If `C` and `Y` are
vertex-disjoint, the two petals meet nowhere and the fibre contains the
`gcd`-many pure interleavings, so the interesting singleton cases have a
nonempty intersection. The searches of Sec. 6 confirm the picture: no
equal-`2,3` pair found in any range shares exactly one vertex, while many
share `2`, `3`, ... vertices or none.

## 3. Support rigidity

### 3.1 Support equality

**Lemma 3.1 (proved here; the support form of [x7-o1-r0-506.md](x7-o1-r0-506.md)
Lemma 3.1 in the direction used below).** Let `S` be `r`-balanced against
`C` for some `r >= 1`. Then for every offset set `A` with `|A| = r` and
every letter map `phi` on `A`:

```
T_A(C)(phi) > 0   implies   T_A(S)(phi) > 0,
```

and in fact `T_A(S)(phi) = (h/p) T_A(C)(phi)`.

*Proof.* Balance gives `T_A(S)(phi) = (h/p) T_A(C)(phi)` with `h/p > 0` and
both counts nonnegative. `[]`

**Corollary 3.2 (proved here).** Let `S` be a `PB1` truth whose window
multiset has the two-petal form `m 1_C + m2 1_Y`. Then:

1. if `S` is pair-balanced, every letter pair of `Y` occurs in `C` at the
   same lag, and every letter of `Y` is a letter of `C`;
2. if `S` is triple-balanced, every letter triple of `Y` at every offset triple occurs in `C` (so `Y`'s alphabet and triple supports are contained in `C`'s);
3. if `S` is 4-balanced, the same holds for every quadruple.

*Proof.* `T_A(S) = m T_A(C) + m2 T_A(Y)` and `h = mp + m2 |Y|`; the
balance equation `T_A(S) = (h/p) T_A(C)` becomes
`T_A(Y) = (|Y|/p) T_A(C)` ([x7-o1-r0-506.md](x7-o1-r0-506.md) Theorem
3.5(2)). Apply Lemma 3.1 to `Y` and `C` with `r = 1, 2` (pair balance
gives `r = 2`, hence `r = 1` by summation) and `r = 3` (triple balance)
or `r = 4`. `[]`

Corollary 3.2 is a one-directional statement: it says `Y` is a
pattern-subset of `C`, not the converse. It is the exact rigidity available
at degree 3, and it is what makes the shared-one configuration special: a
vertex shared by `C` and `Y` is an `(L-1)`-mer present in both, and at
degree `L-1` (not available) the containment would be the vertex containment.
The searches of Sec. 6.4 show the direction is sharp at degree 3: unbalanced
pairs do have triples of `Y` absent from `C`.

## 4. The fibre of a two-petal multiset

### 4.1 The necklace bound

**Lemma 4.1 (necklace switching; proved here).** Let `C` and `Y` be two
distinct simple cycles of the spectrum graph with disjoint edge sets, and
`m, m2 >= 1`. Let `N(m,m2)` be the number of binary necklaces with `m` beads
of one colour and `m2` of the other. Then

```
F(m 1_C + m2 1_Y) >= N(m,m2).
```

In particular `F = 1` forces `min(m, m2) = 1`, and `m, m2 >= 2` gives
`F >= 2`.

*Proof.* The edge types of `C` and `Y` are disjoint, so in any fibre word
every window is either a `C`-window or a `Y`-window, and the word decomposes
into maximal runs of `C`-windows and of `Y`-windows. Each `C`-run is a
consecutive sequence of edges of the simple cycle `C`, hence spells a power
of `C` up to rotation; likewise for `Y`. Take any cyclic arrangement of `m`
`C`-runs and `m2` `Y`-runs (a binary necklace) and fill every `C`-run with
the whole lap `C` and every `Y`-run with the whole lap `Y`: this is an Euler
circuit of `c`, hence a fibre word. The arrangement is recovered from the
word (a window type determines its colour, and the runs are maximal), and
different necklaces give different words. So `F >= N(m,m2)`. The necklace
count `N` equals `1` exactly when `min(m, m2) = 1` (the minor-colour beads
are then adjacent in one block) and is `>= 2` otherwise. `[]`

The bound is exact on the audited bouquet: at `L = 2`, `C = 01`, `Y = 02`
(one shared vertex), `F(1 1_C + 1 1_Y) = 1` and `F(2 1_C + 2 1_Y) = 2 = N(2,2)`
(verifier [B2-B3]); the two fibre words at `(2,2)` are `01020102` and
`01010202` (verifier). At `L = 4`
with edge-disjoint `A = 001`, `B = 00011` sharing two vertices,
`F(1 1_A + 1 1_B) = 2` and `F(2 1_A + 2 1_B) = 10 >= N(2,2) = 2` (verifier
[B6-B7]).

**Remark 4.2 (edge-disjointness is used).** The run decomposition needs a
window type to belong to exactly one petal. Without it the argument does
not apply, and the examples of Sec. 6.3 show why no easy repair exists: with
shared edges the fibre can be small relative to `N` (the fibre quotients of
a shared-edge pair at `(m, m2) = (1,1)` can be `1` while `N(1,1) = 1` is
vacuous, and larger at other multiplicities). No statement is made here for
shared-edge petals.

### 4.2 The sharpened two-petal reduction

**Theorem 4.3 (proved here).** Let `S in PB1` be a truth whose window
multiset has the two-petal form `c_S = m 1_C + m2 1_Y` with `C, Y` simple
cycles with disjoint edge sets and `F(c_S) = 1`. Then:

1. `min(m, m2) = 1` (Lemma 4.1);
2. if `S` is triple-balanced, `C` and `Y` have equal normalized degree-`2`
   and degree-`3` marginals, and `r0(S, C)` is the minimal separating
   degree of `Y` and `C` ([x7-o1-r0-506.md](x7-o1-r0-506.md) Theorem 3.5(2)-(3));
3. if in addition `C` and `Y` share a vertex, then Conjecture 5.1 for `S`
   is equivalent to: `C` and `Y` do not have equal marginals at every
   degree `<= 4`.

*Proof.* (1) is Lemma 4.1. (2) is the imported reduction. (3) is the
definition of `r0` in the two-petal form: `r0 = 4` iff degrees `2, 3` equal
and degree `4` not equal, and `r0 >= 5` iff degree `4` also equal. `[]`

So, under the two-petal hypothesis with edge-disjoint petals, a triple-
balanced truth with `r0 >= 5` exists exactly if there is a pair of simple
cycles with equal normalized marginals at degrees `2, 3, 4` (and then all
higher degrees up to `L`). The shared-one question of the r0 note is the
`k = 1` case of this pair problem.

## 5. The two exclusions

**Conjecture 5.1 (shared-one exclusion; open).** There is no pair of
distinct simple cycles `C, Y` of a spectrum graph with
`gcd(|C|, |Y|) > 1`, equal normalized degree-`2` and degree-`3` marginals,
and exactly one shared vertex. (Equivalently, with the `PB1` pair-balance
hypotheses: no two-petal truth `S = C^m W` with `C, Y` sharing exactly one
vertex is triple-balanced at `r0 >= 5`.) For `|C|, |Y| >= 2` the gcd
condition is automatic: equal degree-1 marginals with `gcd(|C|,|Y|) = 1`
force `|C|` to divide every letter count of `C`, hence one letter and a
non-primitive word, a contradiction ([x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) Sec. 2.1).

Status: **open**. Evidence: Sec. 6.3-6.4 (exact searches, complete for the
binary `L = 6` vertex universe: zero counterexamples among 29384 equal-
`2,3` pairs). What a proof would need: degree-3 information beyond support
containment -- the support containment of Corollary 3.2 is compatible with
sharing one vertex, and the counterexample of Sec. 6.4 (degree 2 only)
shows that degree 2 alone is not enough.

**Conjecture 5.2 (`k >= 2` gives fibre `>= 2`; open).** Two distinct simple
cycles with disjoint edge sets sharing `k >= 2` vertices have
`F(1 1_C + 1 1_Y) >= 2` (hence no singleton fibre).

Status: **open**; verified finite on the examples of Sec. 6.3 (`k = 2`:
`F = 2`; `k = 4`: `F = 4` on the `L = 6` mechanism). It would strengthen
Theorem 4.3(3) to "sharing a vertex implies sharing exactly one". It is the
correct replacement for the r0 note's `t_w >= 2` step: `F >= 2` is what the
singleton hypothesis negates, and the Euler-fibre identity only gives
`F >= t_w prod(out-1)!/prod c!`.

**Reduction of Conjecture 5.1 (conditional).** Assume Conjectures 5.1 and
5.2. Let `S in PB1` have two-petal form with edge-disjoint petals, `S`
triple-balanced, `F(c_S) = 1`. Lemma 4.1 gives `min(m,m2) = 1`. The spectrum
graph of a single circular word is connected, so `C` and `Y` share at least
one vertex; by Conjecture 5.2 (k >= 2 would give `F >= 2`) they share exactly
one; by Conjecture 5.1 they cannot have equal degree-`2,3` marginals. But
triple balance gives exactly that (Theorem 4.3(2)), a contradiction. Hence,
conditionally, **no two-petal `PB1` truth is triple-balanced**, so no two-petal
truth has `r0 >= 5`: Conjecture 5.1 holds for two-petal truths (in the strong
form that their minimal separating degree is at most 3). This is a
conditional proof, not a proof; the multi-petal case (Sec. 6.5) is untouched
by it.

## 6. Exact searches (finite evidence)

Every search below is over exact integer data, no floating point in any
decision, complete only for the stated bounds. A simple cycle of length `n`
in the order-`(L-1)` de Bruijn graph is a primitive word of length `n` with
`n` distinct `(L-1)`-mers.

### 6.1 Truth searches

Primitive circular words `S` of length `n in [L, nmax]` with singleton
own-length-`L` spectrum fibre (exact capped Euler enumeration), then every
simple cycle `C` of the spectrum graph with `L <= |C| < |S|` tested for
exact pair and triple balance:

| `L` | `q` | `nmax` | singleton-fibre `S` | cycles tested | pair+triple balanced |
|---|---|---|---|---|---|
| 4 | 2 | 16 | 1040 | 15292 | **0** |
| 5 | 2 | 16 | 3955 | 30678 | **0** |
| 6 | 2 | 21 | (r0 note) | - | **0** |
| 3 | 4 | 10 | (r0 note) | - | **0** |
| 7 | 2 | 20 | 95970 | 92209 | **0** |

The `L = 6` and `L = 3` rows are the ranges of
[x7-o1-r0-506.md](x7-o1-r0-506.md) Sec. 4.1 (reproduced in its audit); the
`L = 4, 5` rows are reproduced by the verifier [G] of this note; the
`L = 7` row extends the search. No triple-balanced truth was found in any
range, so in particular no `r0 >= 5` example.

### 6.2 Pair tables

Pairs of distinct simple cycles with `gcd(|C|, |Y|) > 1` and equal
normalized degree-`2,3` marginals; the entry is the shared-vertex histogram:

| `L` | `q` | `nmax` | pairs | shared-vertex histogram | equal degree 4 |
|---|---|---|---|---|---|
| 5 | 2 | 18 | 12 | 12(1), 13(2), 14(3), 15(4), 16(2) | 0 |
| 6 | 2 | 18 | 21 | 4(1), 6(1), 7(2), 8(2), 10(1), 16(2), 17(4), 18(8) | 0 |
| 6 | 2 | 32 | 29384 | (complete B(2,5) universe) | 336 |
| 7 | 2 | 16 | 6 | 0(1), 2(1), 4(2), 8(2) | 0 |
| 7 | 2 | 24 | 386 | | 0 |
| 8 | 2 | 22 | 75 | | 0 |

The first, second, fourth rows reproduce the r0 note's tables exactly
(verifier [E] checks the first, second, fourth). At `(6,2,32)` the whole
binary `L = 6` vertex universe `B(2,5)` (1024 vertices, all cycles) is
enumerated: no pair shares exactly one vertex; the 336 degree-4-equal
pairs all share edges, and their fibre
quotients `t_w prod(out-1)!/prod c!` at `(m,m2) = (1,1)` are at least `4`
(exact minimum over the 29384 pairs; at the degree-4-equal pairs at least
`2048`), so none is a singleton-fibre two-petal candidate by the Euler-
fibre identity. At `(7,2,24)` and `(8,2,22)` no degree-4-equal pair occurs.
The `(6,2,32)` and `(7,2,24)`, `(8,2,22)` rows are new ranges of this note
(`(6,2,32)` by the exact script used for the r0 searches extended).

### 6.3 Shared-one scans at degree 2

Pairs of simple cycles sharing exactly one vertex with equal normalized
degree-2 marginals (no degree-3 condition), counted over all such pairs:

| `L` | `q` | `nmax` | shared-one degree-2 pairs |
|---|---|---|---|
| 6 | 2 | 18 | 2 |
| 7 | 2 | 16 | 82 |
| 8 | 2 | 18 | 694 |
| 9 | 2 | 18 | 2172 (histogram entry) |
| 6 | 2 | 32 | 2 (complete) |
| 10 | 2 | 20 | 8754 |
| 4 | 4 | 12 | 24 |

In every range, **none** of these degree-2 shared-one pairs is also equal at
degree 3: the shared-one scans with the degree-3 test return zero everywhere
(Sec. 5.1's exclusion holds in these ranges). Examples for the fibre facts
of Remark 4.2 and Sec. 5: at `L = 6` the shared-one degree-2 pair
`0001011 / 0001101` has `gcd = 7` and unequal degree-3 marginals (verifier
[F]); the edge-disjoint pair of Sec. 4.1 at `L = 4` shares two vertices and
has fibre `2`.

### 6.4 Degree 2 alone does not exclude

The `L = 6` pair `C = 0001011`, `Y = 0001101` shares exactly one vertex, has
`gcd(|C|,|Y|) = 7` and equal normalized degree-2 marginals, but unequal
degree-3 marginals (verifier [F]). So the shared-one exclusion is genuinely
a degree-3 statement: at degree 2 it is false.

### 6.5 Multi-petal configurations

The two-petal form is not universal: [x7-o1-r0-506.md](x7-o1-r0-506.md)
Sec. 4.4 records a dumbbell graph (three petals, two branch vertices) with a
unique Euler word. Nothing here treats the multi-petal case; the truth
searches of Sec. 6.1 cover it directly (they do not use the two-petal form),
and they find no triple-balanced truth in their ranges.

## 7. Verifier

`python3 docs/research/verify_506_x10_o1_share.py` (75 checks) checks:
`[A]` the constants and cutoffs (`L* = 91154`, the `L = 400` triple and
quadruple thresholds `< 1`) and the necklace counts `N(m,m2)`;
`[B]` the fibre examples of Sec. 4.1 by exact Euler enumeration (the
bouquet at `L = 2`: `F = 1` at `(1,1)` and `F = 2 = N(2,2)` at `(2,2)`; the
edge-disjoint pair at `L = 4`: `F = 2` at `(1,1)` and `F = 10` at `(2,2)`;
the `L = 6` mechanism: 4 shared vertices, edge-disjoint, `F = 4` at `(1,1)`
and `F = 164` at `(2,2)`);
`[C]` the two-petal numerator formula with the repaired factor `m2`
(`N_P = p m2 |e_Y - (|Y|/p) e_C|`) on the `L = 2` bouquet, including the
instance where the formula without `m2` is wrong;
`[D]` support equality on witnesses (the `p = 401` pair's degree-2 pair
support containment, and a triple of `Y` absent from `C` for an unbalanced
pair);
`[E]` the pair tables of Sec. 6.2 for `(5,2,18)`, `(6,2,18)`, `(7,2,16)`;
`[F]` the `L = 6` shared-one degree-2 example of Sec. 6.4;
`[G]` the truth searches at `(4,2,16)` and `(5,2,16)` (counts `1040`,
`3955`, zero triple-balanced).

Finite checks are evidence for the named instances only. The general
exclusions remain conjectures.

## Ledger

**Question.** At exactly `epsilon = 1/20` (scope lock; estimator knows
neither `h` nor `B`; `N_A <= C N*` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case `O(nL)`), make progress on Conjecture 5.1 of
[x7-o1-r0-506.md](x7-o1-r0-506.md) via the shared-one exclusion: for edge-
disjoint pairs of cycles with equal marginals, prove they cannot share
exactly one vertex in the way that would force `r0 > 4`, or exhibit an
explicit exact triple-balanced truth with `r0 > 4`, and settle the `t_w >= 2`
case the r0 note leaves open.

**Result.** Neither alternative is settled. Proved here: support
containment at every balanced degree (Lemma 3.1, Corollary 3.2); the
necklace switching bound `F(m 1_C + m2 1_Y) >= N(m,m2)` for edge-disjoint
petals, which forces `min(m,m2) = 1` for every two-petal truth with
singleton fibre (Lemma 4.1); the sharpened two-petal reduction
(Theorem 4.3). The shared-one exclusion is stated as Conjecture 5.1 and the
`k >= 2` fibre statement as Conjecture 5.2; both are **open**, with no
counterexample in exact searches whose binary `L = 6` range is the complete
vertex universe `B(2,5)` (29384 equal-`2,3` pairs, none sharing exactly one
vertex; no degree-4-equal pair with a singleton fibre quotient). The
`t_w >= 2` question is superseded: the singleton step needs `F >= 2`, which
Lemma 4.1 supplies for `m, m2 >= 2` without any `t_w` estimate; for
`k >= 2` it is Conjecture 5.2. No explicit triple-balanced truth with
`r0 >= 5` was found (none exists in the searched ranges). Conjecture 5.1
stays **open** and O1 stays **OPEN**.

**Epistemic class.** New analytical proofs (Lemma 3.1, Corollary 3.2,
Lemma 4.1, Theorem 4.3) modulo the audited imports of Sec. 1.2; exact finite
computations ([verify_506_x10_o1_share.py](verify_506_x10_o1_share.py),
75 checks, and the searches of Sec. 6, complete only for the stated
bounds); explicitly labelled open conjectures. Not an audit, not a Lean
result; nothing is upgraded.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; the audited branch assembly and constants at their stated
scopes; fixed `Q <= 1021` with `C = 2^4149`.

**Evidence.** Proofs in Secs. 3-5; the exact searches of Sec. 6 (complete
only for the stated bounds); the verifier of Sec. 7, all 75 checks passing.

**Failed approaches.** (i) Proving the shared-one exclusion from degree-2
data: refuted by the `L = 6` example of Sec. 6.4 (one shared vertex, equal
degree-2 marginals). (ii) Using the `t_w` count as the singleton test: the
Euler-fibre identity gives only `F >= t_w prod(out-1)!/prod c!`, and the
fibre can be much larger than the quotient (the `per(T) > 1` words); the
necklace argument replaces it. (iii) A splicing argument "swap tails at a
shared vertex": invalid, because swapping tails of different lengths does
not preserve the edge multiset (the `k = 2` example has fibre exactly `2`,
not the `4` a careless splice would give). (iv) The run decomposition
without edge-disjointness: no proof, and the shared-edge examples of Sec. 6
do not support one.

**Recommended next packet.** (a) Prove or refute Conjecture 5.2
(`k >= 2` implies fibre `>= 2` for edge-disjoint simple cycles) via the
Euler-fibre identity and the arborescence count of the two-cycle graph;
(b) prove or refute Conjecture 5.1 at degree 3, using the support
containment of Corollary 3.2 plus the exact degree-3 counts at the shared
vertex (the only vertex where both words are constrained); (c) extend the
pair search to the complete binary `L = 7` universe (`nmax = 64`), which is
feasible with the exact signature grouping, and to DNA `L = 4` with larger
`nmax`; (d) a multi-petal analysis via the Euler-fibre identity.

**Branch and commit.** `research/506-s50-o1share-20261215`, based on
`origin/optimal-noisy` at `61002386`; this note, its verifier and the O1
gap-map update are committed on it (signed).

# Independent audit of the minimal-separating-degree note: support rigidity, the Euler-fibre identity, two-petal reduction and the exact searches (#506, milestone 2, leaf O1)

Status: **independent audit; PASS with repairs R-r0-1-R-r0-6, applied
on this branch to [x7-o1-r0-506.md](x7-o1-r0-506.md) and to its verifier;
no Lean; no manuscript change.** Session 50, 2026-12-15, branch
`research/506-s50-o1r0audit-20261215`, based on
`origin/research/506-s50-o1r0-20261215` at `0b5508bb` with
`origin/optimal-noisy` at `36f0d083` merged first. Audited object:
[x7-o1-r0-506.md](x7-o1-r0-506.md) with
[verify_506_x7_o1_r0.py](verify_506_x7_o1_r0.py), against leaf O1 of
[m2-gap-map-506.md](m2-gap-map-506.md),
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
[m2-plan-506.md](m2-plan-506.md) §3.3 (with its dated Correction), and
the audited notes [x7-o1-tb-506.md](x7-o1-tb-506.md) with
[x7-o1-tb-review-506.md](x7-o1-tb-review-506.md) (PASS with repairs
R-TB1-R-TB7), [x7-o1-tag0-506.md](x7-o1-tag0-506.md) with
[x7-o1-tag0-review-506.md](x7-o1-tag0-review-506.md) (PASS with repairs
R1-R5), and [x7-o1-arm-506.md](x7-o1-arm-506.md) with
[x7-o1-arm-review-506.md](x7-o1-arm-review-506.md) (PASS with repairs
R1-R4). Exactly `epsilon = 1/20`; milestone 2 is **not** claimed and O1
stays **OPEN**.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; estimator gets neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion independent verifier (own code, standard library only; exact
integers and `Fraction`s; no floating point in any decision; shares no
function with the author's verifier and does not import it):
[`verify_506_x7_o1_r0_audit.py`](verify_506_x7_o1_r0_audit.py) (74 exact
checks, passes in about two minutes). It re-derives the constants and the
exact cutoff, checks support equality and the mixture lemma on witnesses,
exhausts the Euler-fibre identity on small multigraphs (including the
`per(T)` correction), recomputes the two-petal counterexamples, the
homometric family table, the collision pair, the dumbbell and the
insertion decomposition, and repeats in full the four exhaustive searches
of Sec. 4.1 and the four pair searches of Sec. 4.2 of the note. It checks
no analytical proof.

Labels: **proved here** (my own argument), **imported audited**,
**verified finite** (exact bounded computation), **open**, **refuted**
(for the named object only).

## 0. Verdicts

| # | Packet item | Verdict | Where |
|---|---|---|---|
| 1 | Lemmas and theorems 2.1, 3.1, 3.2, 3.3, 3.4, 3.5: statement, hypotheses, proof; 3.4 against BEST | **PASS with repairs** R-r0-1, R-r0-2, R-r0-3 | Sec. 1 |
| 2 | The searches: completeness of the reduction, independent recomputation, homometric family | **PASS with repairs** R-r0-4, R-r0-5 | Sec. 2 |
| 3 | Failed approaches stated accurately (collision pair, dumbbell), recomputed | **PASS** | Sec. 3 |
| 4 | Scope: Conjecture 5.1 open, searches bounded, O1 OPEN, nothing upgraded | **PASS** | Sec. 4 |

Overall for merge into `optimal-noisy`: **PASS with repairs** R-r0-1-R-r0-6 (repairs applied on the audit branch); every packet item passes after the repairs and O1 stays OPEN.

The repairs, all applied on this branch:

* **R-r0-1 (Theorem 3.5(4)).** The displayed numerator was
  `p |e_Y - (|Y|/p) e_C|`; the proof in the same theorem derives
  `p m2 (e_Y - (|Y|/p) e_C)`, and the missing factor `m2` matters already
  at `L = 2` with `c = 1 1_C + 2 1_Y` (`C = ab`, `Y = ac`): the true
  numerator for the pair `(a,b)` is `4`, the displayed formula gives `2`
  (my verifier [D1-D3]). The statement now carries `m2`.
* **R-r0-2 (Theorem 3.5(1)).** "`S` has singleton fibre (the bouquet
  argument)" is false for `m2 >= 2`: the note's own Sec. 3.3 example
  `2 1_C + 2 1_Y` has two fibre words (per `1` and `2`), and in the
  one-shared-vertex bouquet the fibre elements are the binary necklaces
  with `m` and `m2` beads, so singleton holds exactly for `m = 1` or
  `m2 = 1` (the imported form is `m2 = 1`). The primitivity equivalence
  `gcd(m, m2) = 1` is correct and kept.
* **R-r0-3 (Sec. 3.3 examples).** "Two simple cycles sharing `k`
  vertices: `t_w = k` ... and the fibre has `k` words" is not a theorem
  and "a singleton fibre therefore forces `k = 1`" is false. Two
  edge-disjoint cycles sharing three vertices have `t_w = 4`; the word
  `S = 0011001` at `L = 3` has `c_S = 1_C + 1_Y` with `C = 0011`,
  `Y = 0010` sharing three vertices and one edge, `t_w = 4`, and a
  singleton fibre (my verifier [C9-C10]). The text now states the
  checked instances only.
* **R-r0-4 (Sec. 4.3 prose).** "`Y = rev(C)`, so all marginals agree at
  every degree" is false at degree 4 in general (the family's own last
  bullet shows unequal degree-4 marginals), and "(and at `L <= 4` also
  for `k != j`)" is not exact: at `L = 4` equality for `k != j` holds
  exactly when `min(k, j) >= 2` (my verifier [E5]). The table itself is
  correct.
* **R-r0-5 (Sec. 4.2 conclusion 1).** The sentence "two petals must share
  exactly one vertex for a singleton fibre" is not valid in general
  (R-r0-3), so the shared-vertex table alone is not the exclusion it is
  presented as. The conclusion is restored exactly: for every listed
  pair and every `m, m2 >= 1` with `gcd(m, m2) = 1` and
  `m |C| + m2 |Y| <= nmax`, the Euler-fibre quotient
  `t_w prod(out-1)!/prod c!` differs from `1`, so no two-petal truth with
  a singleton fibre occurs in these ranges (my verifier [J]); the
  exhaustive Sec. 4.1 search excludes triple-balanced truths with
  `h <= nmax` directly.
* **R-r0-6 (author's verifier [G3]).** `simple_cycles_word` returns
  cycles as sequences of `(L-1)`-mers while `balanced` expects letter
  words, so `balanced(Sg, cyc, ...)` compared tuples of vertex tuples with
  letter tuples and could never be true: `[G3]` was vacuous. The cycle is
  now converted to its letter word `tuple(v[0] for v in cyc)` before the
  balance test; the verifier still passes 47 checks and the mathematical
  statement it checks is unchanged (the full search in Sec. 2 below
  confirms zero hits independently).

## 1. Lemmas and theorems

### 1.1 Lemma 2.1 (elementary)

`r0 >= 5` iff `S` is triple-balanced and 4-balanced; `r0 = 4` iff triple-
balanced with some nonzero degree-4 numerator. The proof is the downward
closure: balance at `r` implies balance at `r' < r` by summing
`T_A(S) = (h/p) T_A(C)` over the `r - r'` extra coordinates and their
letter values (each extension counted once on both sides). I re-derived
the summation; it is exact. Given `PB1` (pair balance), the two
equivalences are correct. **PASS.**

### 1.2 Lemma 3.1 and Corollary 3.2 (support equality)

If `S` is `r`-balanced then `T_A(S)(phi) = (h/p) T_A(C)(phi)` with
`h/p > 0` and nonnegative integer counts, so the supports at every `A`
with `|A| = r` coincide. Correct. The corollary applies it at `r = 1, 2`
(pair balance gives `r = 2`, and `r = 1` by 1.1) and at `r = 3, 4` under
triple/quadruple balance, so `S` and `C` have the same letter, pair,
triple and quadruple supports. I checked the mechanism (`L = 6`) has equal
supports at degrees 1-3 and differing quadruple counts at `(0,1,2,4)`
(my [B1-B2]), and that different letter supports fail degree 1 [B3]. This
is a genuine strengthening of the divisibility bound of Lemma 4.1 of
[x7-o1-tb-506.md](x7-o1-tb-506.md) (multiplicities bounded vs sets
equal). **PASS.**

### 1.3 Lemma 3.3 (insertion decomposition)

`S = C^m W` contains `C^m` as a contiguous block, so with `W` at
`[0, w)` and `C^m` at `[w, w+mp)` the `mp - L + 1` starts
`w <= x <= w + mp - L` have windows inside the block, at residues
`x - w mod p`; `mp - L + 1 >= (m-1)p + 1` because `p >= L`, so every
residue occurs at least `m - 1` times. Hence `c_S >= (m-1) 1_C`, `R` is
nonnegative, `|R| = h - (m-1)p = p + w`, Eulerian as a difference of
Eulerian vectors, and
`T_A(R) = (h/p - (m-1)) T_A(C) = ((p+w)/p) T_A(C)` by linearity, at the
degrees where balance is assumed. I re-derived every step and checked the
instance at `p = 7`, `m = 2` exactly: `R >= 0`, `|R| = 14`, Eulerian,
pair marginals `2 x C` (my [H1-H4]). The window `x = w + mp - L` is
inside the block since its last position is `w + mp - 1`; the count of
residues is exact. **PASS.**

### 1.4 Theorem 3.4 (Euler-fibre identity)

Statement: `t_w(G) prod_v (out(v)-1)! = prod_e c(e)! sum_{T in Fibre(c)} 1/per(T)`,
with `Fibre(c)` the cyclic edge-type Euler sequences (fibre words up to
rotation) and `per(T)` the number of rotations fixing the linear edge
sequence `T`.

Proof: BEST gives the number of Euler circuits with distinguishable
parallel arcs as `t_w prod_v (out(v)-1)!`; a type sequence `T` lifts to
`prod_e c(e)!/per(T)` distinguishable circuits (assign the `c(e)` labels
modulo the rotations fixing `T`, a free action); distinct `T` give distinct
lifts; the bijection with fibre words is exact (a cyclic edge sequence
determines the word by the first letters of its windows, and conversely).
I re-derived the orbit count and the bijection, and I checked the identity
by brute force on Eulerian multigraphs: both directions of a two-vertex
graph with multiplicities `1, 2, 3`, the dumbbell graph, and the
`2 1_C + 2 1_Y` example, comparing the exact brute-force
`sum_T 1/per(T)` with `t_w prod(out-1)!/prod c!` (my [C1-C5]). The
`per` correction is real (the example gives `3/2` with fibre `2`). The
examples of the note also reproduce: `L = 6` mechanism `t_w = 4 = fibre`,
`L = 7` pair `t_w = 2 = fibre`, `m = 2` bouquet at `p = 7`
`t_w = 64`, quotient `1`, fibre `1` [C6-C8]. The singleton consequence
(the used direction) is exact. **PASS.**

### 1.5 Theorem 3.5 (two-petal reduction)

Parts (2) and (3) are correct: `T_A(S) = m T_A(C) + m2 T_A(Y)` and
`h = mp + m2 |Y|`, so balance against `C` is exactly
`T_A(Y)/|Y| = T_A(C)/p`, and `r0` is the minimal separating degree of
`Y` and `C`; I checked (2) and (3) on the `L = 6` mechanism where the
minimal separating degree is `4` (my [D5-D6]). The primitivity
equivalence in (1) is correct. Part (1)'s singleton claim and part (4)
are false as written (R-r0-2, R-r0-1), with the counterexamples above
(my [D1-D4]). The theorem is conditional on the two petals sharing
exactly one vertex, and the note says so. **PASS with repairs R-r0-1,
R-r0-2.**

### 1.6 Lemma 5.2 (mixture lemma)

Let `S` be 4-balanced against the simple cycle `C`, `w` a window of `S`,
`A = {a1 < a2 < a3}`, and `Occ_C(w|_A)` the positions of `C` carrying
`w|_A`. For `i` outside `A`, the 4-pattern `A u {i}` occurs at `x` in
`S`, so by support equality it occurs at some `y` in `C`; then
`q = y` is in `Occ_C`, and `w_i = C_{y+i-a1}`. For `i` in `A` the claim
is the definition. Correct. I checked it on the explicit 4-balanced pair
`01001011/01101001` at `L = 4` (every window of `S`, every triple, every
position) [B4]. **PASS.**

## 2. The searches

### 2.1 The reductions and their completeness

**Sec. 4.1.** Every truth is a primitive circular word `S` (a necklace,
enumerated once), of length `n in [L, nmax]`, with singleton fibre. The
fibre test is a capped Euler search on the spectrum graph: two Euler
circuits spelling the same rotation class are one fibre word, and the
search stops at two classes, so it returns exactly "singleton" or "not".
For each kept `S`, every simple cycle `C` of the spectrum graph with
`L <= |C| < |S|` is tested for exact pair and triple balance: this is a
superset of the `PB1` varying cycles (which are simple, heavy, `p >= L`,
`p < h`), so a negative result covers all `PB1` truths in the bound. The
balance test loops over all offset sets of size `<= 3` and all letter
maps, with the cross-multiplied exact comparison `m_S p = m_C h`. The
reduction is complete for the stated bound. (The only convention to note:
the fibre is the set of rotation classes of words, which is what
`C_506`'s singleton fibre means.)

**Sec. 4.2.** A simple cycle of the order-`(L-1)` de Bruijn graph is a
primitive word with distinct `(L-1)`-mers, enumerated once per rotation
class; grouping by the exact normalized degree-2 signature and testing the
degree-3 signature gives exactly the stated pairs. `gcd(|C|, |Y|) > 1` is
not an extra restriction: equal degree-1 marginals (implied by degree 2)
with `|C|, |Y| >= 2` would force `|C| = |Y|` if the gcd were `1`, hence a
gcd `= |C| > 1`, a contradiction; so the gcd is `> 1`. Lengths are up to `nmax`; I also ran the search at `pmin = 1`,
`pmin = 2` and `pmin = L` and the result is identical, so short cycles do
not matter. The shared-vertex count is the intersection of the two
`(L-1)`-mer vertex sets, and degree-4 equality is the normalized equality
at every size-4 offset set.

### 2.2 Sec. 4.1 recomputation (full)

| `L` | `q` | `nmax` | singleton-fibre `S` | pair+triple-balanced |
|---|---|---|---|---|
| 4 | 2 | 16 | 1040 | 0 |
| 5 | 2 | 16 | 3955 | 0 |
| 6 | 2 | 21 | 106657 | 0 |
| 3 | 4 | 10 | 105658 | 0 |

All eight entries reproduce exactly: the note's counts and my independent
run [I] agree (the table shows them once). The `L = 6` run reaches `n = 21`
and the `q = 4` run reaches `n = 10`, so the two largest claimed ranges
are covered, not just the smaller ones. **PASS.**

### 2.3 Sec. 4.2 recomputation (full)

| `L` | `q` | `nmax` | pairs | shared-vertex counts | degree-4 equal |
|---|---|---|---|---|---|
| 5 | 2 | 18 | 12 | 12(1), 13(2), 14(3), 15(4), 16(2) | 0 |
| 6 | 2 | 18 | 21 | 4(1), 6(1), 7(2), 8(2), 10(1), 16(2), 17(4), 18(8) | 0 |
| 7 | 2 | 16 | 6 | 0(1), 2(1), 4(2), 8(2) | 0 |
| 5 | 3 | 12 | 3 | 12(3) | 0 |

All entries reproduce exactly, including the shared-vertex histograms and
zero degree-4 equal pairs [J]. In addition, for every listed pair and
every fitting `(m, m2)` with `gcd = 1` the Euler quotient is not `1`
(R-r0-5), so the two-petal conclusion of that section is exact after the
repair. **PASS with repair R-r0-5.**

### 2.4 Homometric family

For `1 <= k, j <= 6` and `3 <= L <= |C|`, `C_{k,j} = 0^k 100 1^j 011` and
`Y_{k,j} = 0^k 110 1^j 001` are primitive; for `k = j`, `Y` is a rotation
of `rev(C)`; the shared-vertex count is never `1` (values `0, 2, 4, 5, 6,
7, 8, 10, 12, 13, 14` occur); equal degree-2,3 marginals hold at every `L`
for `k = j`, and for `k != j` at `L = 3` always, at `L = 4` exactly when
`min(k, j) >= 2`, and sporadically at `L >= 5`; at `L >= 6` degree-4 equality occurs only at full
sharing. All reproduce [E1-E6] except the two prose points repaired in
R-r0-4. **PASS with repair R-r0-4.**

## 3. Failed approaches

* **Collision pair** `X = AAAAACAAAACC`, `Y = AAAAACCAAAAC` at offsets
  `< 6`: equal marginals at degrees 2, 3 and 4, different rotation
  classes, and `X` has a repeated `(L-1)`-vertex [F1-F3]. Recomputed
  exactly.
* **Dumbbell**: cycles through `{a, x}`, `{a, y, b, z}`, `{b, t}`: out
  degree 2 exactly at `a` and `b`, `t_w = 1` at every root,
  `prod (out-1)! = 1 = prod c!`, exactly one Euler word and it is
  primitive [G1-G4]. Recomputed exactly.

Both are stated accurately in the note (Sec. 4.4 and Sec. 5 / verdict 7),
and the collision pair is correctly described as not a pair of simple
cycles. **PASS.**

## 4. Scope

* Conjecture 5.1 (`r0 = 4` for every triple-balanced truth) is labelled
  **open** in Sec. 5 and "NOT PROVED" in the verdict table; nothing in the
  note upgrades it.
* Every search is labelled complete only for its stated bounds, and the
  note says explicitly that it is finite evidence, not a proof that `TB`
  is empty.
* O1 is **OPEN**, milestone 2 is **NOT CLAIMED**, no Lean, no manuscript
  change, no general lower bound. The note's status line, table and
  ledger agree.
* The note does not claim the two-petal reduction applies to every truth
  (Sec. 4.4 records the dumbbell as a non-bouquet unique-fibre graph).
  After R-r0-3/R-r0-5 the remaining conditional statements are stated as
  conditional.

**PASS.**

## 5. Verifiers

* The author's `verify_506_x7_o1_r0.py` passes 47 checks. Its exhaustive
  block `[G]` is only `L = 4, q = 2, n <= 10`, not the full searches of
  Sec. 4; its `[G3]` was vacuous before R-r0-6. It checks no analytical
  proof, as its docstring says.
* This audit's `verify_506_x7_o1_r0_audit.py` passes 74 checks in about
  two minutes, with its own code, and includes all eight searches in
  full.

## Ledger

**Question.** Independently audit [x7-o1-r0-506.md](x7-o1-r0-506.md) at
exactly `epsilon = 1/20`: its lemmas and theorems on the structure of
triple-balanced truths and the minimal separating degree `r0` (Lemma 2.1,
Lemma 3.1/Corollary 3.2, Lemma 3.3, the Euler-fibre identity Theorem 3.4,
the two-petal reduction Theorem 3.5), its exact exhaustive searches, its
failed-approach examples, and its scope.

**Result.** All four packet items pass after repairs. Lemma 2.1, Lemma
3.1/Corollary 3.2, Lemma 3.3 and the Euler-fibre identity are correct
(the identity checked against BEST and by brute force on small graphs,
including the `per(T)` correction); the two-petal reduction is correct in
(2), (3) and its primitivity claim, but its singleton sentence fails for
`m2 >= 2` (R-r0-2) and its numerator in (4) was missing the factor `m2`
(R-r0-1). All eight exhaustive searches reproduce exactly: singleton
counts `1040, 3955, 106657, 105658` with zero pair+triple-balanced truths,
and the four pair tables with zero degree-4 equal pairs. The homometric
family table reproduces, with two prose overstatements repaired
(R-r0-4). The collision pair and the dumbbell are accurate. The scope is
correct: `r0 = 4` remains Conjecture 5.1, open, and O1 stays OPEN. The
author's verifier [G3] was vacuous and is repaired (R-r0-6).

**Epistemic class.** Independent audit with exact finite computation (my
verifier) over the note's analytical proofs; no Lean; no manuscript
change. The lemmas are re-derived here, and the exhaustive searches are
re-run on independent code.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; the audited imports at their stated scopes; fixed
`Q <= 1021` with `C = 2^4149`.

**Evidence.** This note; `verify_506_x7_o1_r0_audit.py` (74 checks,
passes); rerun of the repaired `verify_506_x7_o1_r0.py` (47 checks,
passes); `verify_506_m2_gap_map.py` (OK); `scripts/check-research-docs.py`
(passes).

**Failed approaches.** Searching for a counterexample to the Euler-fibre
identity on small Eulerian multigraphs: none (the two-vertex cases, the
dumbbell and `2 1_C + 2 1_Y` all satisfy it exactly). Treating the
shared-vertex count as the fibre size for two cycles in general: refuted
by `t_w = 4` at `k = 3` and by the singleton `S = 0011001` with three
shared vertices. Treating Theorem 3.5(1) as unconditional: refuted by the
note's own `2 1_C + 2 1_Y` example. Trusting the author's `[G3]`: vacuous
as written.

**Recommended next packet.** (a) Prove that two edge-disjoint simple
cycles with equal normalized degree-2,3 marginals cannot share exactly
one vertex (the repaired Sec. 5 item 1), or find a shared-one pair; (b) a
proof of `t_w >= 2` for edge-disjoint two-cycle bouquets with `k >= 2`
(which would justify the singleton-forces-`k=1` step under edge
disjointness); (c) extend the exact truth search to `L = 7, 8` binary
(`nmax` around `21-24`) and to larger `q`; (d) a multi-petal analysis via
the Euler-fibre identity (the dumbbell and its arborescence structure).

**Branch and commit.** `research/506-s50-o1r0audit-20261215`, based on
`origin/research/506-s50-o1r0-20261215` at `0b5508bb` with
`origin/optimal-noisy` at `36f0d083` merged; this note, the independent
verifier, the R-r0-1-R-r0-3 repairs to [x7-o1-r0-506.md](x7-o1-r0-506.md),
the R-r0-6 repair to [verify_506_x7_o1_r0.py](verify_506_x7_o1_r0.py) and
the O1 `AUDIT-STATUS` update of [m2-gap-map-506.md](m2-gap-map-506.md) are
committed on it (signed).

Overall for merge into `optimal-noisy`: **PASS with repairs**

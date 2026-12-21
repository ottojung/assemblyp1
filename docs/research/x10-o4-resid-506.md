# Beyond pairs on the `RES \ H_R1` slice: the fixed-width spectrum is blind up to `L/5`, order 3 does not separate, and the `10`-mer classification on `NP1-home` is obstructed (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **research note; partial and unaudited.** It works in the slice
`B = L` (`h = L`) of the `X10'` decoder remainder E22 of leaf O4. It proves
three obstructions and one positive instance for the "statistic beyond the
pair pattern" route. (1) An explicit pair in `RES \ H_R1` at `L = 2000` has
identical `j`-window multisets for **every** `j <= 400`, in distinct rotation
classes: no fixed-width `k`-mer spectrum up to `L/5` separates the piece.
(2) An explicit pair in `RES \ H_R1` at `L = 2400` has identical full
order-3 profiles, in distinct classes: order 3 does not separate the piece.
(3) On `NP1-home`, the exact `10`-mer multiset does not classify: the audited
pair of [x10-o4-ho-506.md](x10-o4-ho-506.md) Theorem 2.4 lies in `NP1-home`
with equal `9`- and `10`-window multisets and distinct classes. (4) For the
pair of (2), the full order-8 profile **does** separate it (the audited
family theorem [x10-o4-sep2-506.md](x10-o4-sep2-506.md) Theorem 4.1 at
`k = 8`), so the frontier of that pair is exactly between 3 and 4. It is
**not** a closure of E22: no `O(nL)` decoder of the whole piece is proved,
and O4 stays **OPEN**. Not Lean-checked. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered. No general lower bound and
no milestone completion is claimed.

Session 50, 2026-12-21, branch `research/506-s50-o4resid-20261221`, based on
`origin/optimal-noisy` (`5cc61a48`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output). This packet works in the slice `B = L` (`h = L`) and touches only
the `B = L` decoder remainder E22 of leaf O4.

Companion exact verifier:
[verify_506_x10_o4_resid.py](verify_506_x10_o4_resid.py) (standard library
only; exact integers and `fractions.Fraction`; no randomness; no floating
point in any decision; `--long` mode; the mutation block runs by default).

Labels: **proved here** (argument from the literal read law and the labelled
audited imports), **imported audited** (proved in a named merged note with an
independent audit PASS at that scope, with its repairs in force), **computed
exact** (exact bounded computation; evidence only for the displayed
instances), **open**, **conjecture** (labelled; none is used as a premise).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`L >= 2`, and `C_506`, `H_10`, `N*`, Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2,
3.2 (imported audited). At `B = L` every truth has `h = L`, so
`C_506(L) = H_10(L)` is the set of primitive length-`L` words (I-SPEC).

* **The fixed-width spectrum is blind on the piece (Section 2; proved here +
  computed exact).** At `L = 2000` the pair `S`, `S'` of Theorem 2.1 (four
  blocks `C^4, C^4, G^4, G^4` versus `C^4, G^4, C^4, G^4` on an `A`
  background, gaps `400, 450, 500, 634`) lies in `RES \ H_R1`, in distinct
  rotation classes, and has identical cyclic `j`-window multisets for every
  `1 <= j <= 400`. Hence no branch whose word-side data are a function of
  the `j`-window multiset for one `j <= 400` (in particular no `10`-mer,
  `100`-mer or `400`-mer spectrum decoder) can be `(P-complete)` on
  `RES \ H_R1` at `L = 2000`.
* **Order 3 does not separate the piece (Section 3; proved here + computed
  exact).** The cyclic `Z_12` sets `D = {0,1,2,4,5,9}` and
  `D' = {0,1,2,5,9,10}` are 3-homometric and non-congruent (exact deck
  equality). Scaling by `q = 200` into `Z_2400` and placing `C` at `qD` and
  `G` at `qD + 50` gives two length-`2400` words in `RES \ H_R1` with equal
  full order-3 profiles and distinct classes (Theorem 3.4). Hence the full
  order-3 profile is not a separating family of the piece.
* **The positive side (Section 4; imported audited + computed exact).** The
  same pair satisfies the hypotheses of [x10-o4-sep2-506.md](x10-o4-sep2-506.md)
  Theorem 4.1 at `k = 8` (three letters, `m_C = m_G = 6 <= 8`, aperiodic
  cross-difference multiset), so its full order-8 profile separates it from
  every non-rotation. Its order-3 profile does not separate it (Theorem 3.4)
  and its order-4 profile does (the `Z_12` sets are not 4-homometric), so the
  largest `k` at which this pair is `k`-homometric is exactly `3`.
* **The `10`-mer classification on `NP1-home` is obstructed (Section 5;
  imported audited + proved here).** For every `p >= 30`, `L = p^3`, the
  audited pair of [x10-o4-ho-506.md](x10-o4-ho-506.md) Theorem 2.4 (two
  one-defect `p`-periodic words with majority of minimal period `p`, equal
  `9`- and `10`-window multisets and equal counts, distinct classes) lies in
  `NP1-home`; the membership is checked here from the exact parameters
  (`L >= 2000`, `p | L`, `2p <= L`, `p <= H_max`, `M = p^2 >= 123`, one
  defect). Hence no certificate whose word-side data are `D_9(g)`,
  `D_10(g)`, `counts(g)` and `[g]` is both sound at the selector interface
  and `(P-complete)` on `NP1-home`.
* **What remains (Section 6).** No `O(nL)` decoder of `RES \ H_R1` (or of
  the other two E22 pieces) is proved. The fixed-order routes are refuted here
  only up to the stated orders (the `3`-point profile and the fixed-width
  spectra up to `L/5`); order `k >= 4` is open (in particular `4 <= k <= L/5`),
  as are the whole-read routes (order `> L/5`, or a full-read likelihood/guard
  statistic). O4 and E22 stay **OPEN**; milestone 2 is not complete;
  `(Info-Upper)` stays a **conjecture**.

## 1. Setting, imports and notation

At the slice `B = L` a truth has `h = L` and the read is a full noisy
rotation `Y = S_{x+R}`, `R` uniform in `Z_L`, each coordinate independently
through `K`. For a circular word `X` of length `N`: `m_a(X)` is the
multiplicity of letter `a`; `D_k(X)` is the multiplicity map of the cyclic
`k`-windows; `N_d(a,c;X) = #{i in Z_N : X_i = a, X_{i+d} = c}`;
`counts(X)` is the letter multiplicity vector.

**Order-`k` profile (definition of [x10-o4-sep2-506.md](x10-o4-sep2-506.md)
Definition 1.1, imported).** For a set `D` of `k` distinct offsets and a
pattern `p: D -> {A,C,G,T}`,
`T_D(p; X) = #{i in Z_L : X_{i+d} = p(d) for every d in D}`; the order-`k`
profile of `X` is the collection of all `T_D(p; X)`. Two words are
`k`-homometric if their order-`k` profiles agree. The `k`-window multiset
`W_k(X)` is the multiset of the `L` cyclic `k`-windows; it is the part of the
profile at `D = {0,...,k-1}`, and the profile determines and is determined by
the counts `T_D` for all `D`.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P (both clauses), Definition V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + [audit](composition3-audit-506.md) | imported audited |
| (I-SPEC) | at `h = L`, `C_506(L) = H_10(L)` = primitive length-`L` words | composition3 Section 1.1 | imported audited |
| (I-DEF) | `H_10`, `SING`, `SUPERLIN`, `A_dag`, `H_V`, `H_ACAG^bal`, `H_R1`, `R1mult`, `NP1-home`, `RES`, `VC`, `H_max` | [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Sections 2, 5.2 + [reaudit](full-read-bl-anchor-reaudit-506.md); [x10-decoder-506.md](x10-decoder-506.md) Section 2; [x10-o4-np1-506.md](x10-o4-np1-506.md) Section 2 + [review](x10-o4-np1-506-review.md) | imported audited |
| (I-PIECE) | `H_10 \ VC = (RES \ H_R1) u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)) u (NP1-home \ VC)` (disjoint union) | [x10-decoder-506.md](x10-decoder-506.md) Section 6.2 | imported audited |
| (I-CLASS) | the rotation classes with a given `10`-mer multiset are the Euler circuits of `G10(T)`, `E <= 1` gives one class | [x10-o4-slice-506.md](x10-o4-slice-506.md) Lemma 4.1, Theorem 3.4 + [review](x10-o4-slice-506-review.md) (R-O4SL-1--7) | imported audited |
| (I-PROF) | the order-`k` profile of a marker word `A`-elsewhere is determined by the letter counts and the labelled `j`-point correlations of the marker set, `j <= k` | [x10-o4-sep2-506.md](x10-o4-sep2-506.md) Lemma 3.2 + [review](x10-o4-sep2-506-review.md) (R-O4S2-3, R-O4S2-4 in force) | imported audited |
| (I-FAM) | order-`k` separating family on three-letter words: `2 <= k <= L`, two letters of multiplicity `<= k`, aperiodic cross-difference multiset | [x10-o4-sep2-506.md](x10-o4-sep2-506.md) Theorem 4.1 + [review](x10-o4-sep2-506-review.md) (R-O4S2-1 in force) | imported audited |
| (I-RIG10) | for every `p >= 30`, `L = p^3`: one-defect `p`-periodic `S, g` with majority minimal period `p`, `p <= H_max(L)`, equal `9`/`10`-window multisets, equal counts, distinct classes | [x10-o4-ho-506.md](x10-o4-ho-506.md) Theorem 2.4 + [review](x10-o4-ho-506-review.md) (R-O4H-2, R-O4H-3 in force) | imported audited |

No unaudited statement is used as a premise; the `SUPERLIN` component
readings (`REFL`, `C2odd`, `C3neq`) are the recorded interpretations (F11;
remainder note R-3), and `REFL` enters only Theorem 2.2 as stated there.
Exactly `eps = 1/20`; no other noise rate appears.

## 2. A pair in `RES \ H_R1` blind to every fixed-width spectrum up to `L/5`

**Definition 2.1 (block pair).** Let `L >= 400`, let `j >= 1`, and let
`g_0, g_1, g_2, g_3` be distinct positive integers with `g_i >= max(j, 9)` and
`g_0+g_1+g_2+g_3 = L - 16`. Put

```
S  = A^{g_0} C^4 A^{g_1} C^4 A^{g_2} G^4 A^{g_3} G^4,
S' = A^{g_0} C^4 A^{g_1} G^4 A^{g_2} C^4 A^{g_3} G^4      (cyclic words).
```

**Theorem 2.1 (proved here).** *With the notation of Definition 2.1:*

1. `S` and `S'` are primitive;
2. `[S] != [S']`;
3. `W_t(S) = W_t(S')` as multisets for every `1 <= t <= min_i g_i`.

*Proof.* (3) Fix `t <= min g_i`. A window of length `t` meets at most one
block: if it met the letters of two blocks, their closest letters are
`g_i + 1` apart, so `t >= g_i + 2`, contradicting `t <= g_i`. A window
meeting no block is `A^t`. A window meeting a block lies within distance `t-1`
of it, where the word is all `A` (no other block is that close), so its content
depends only on the block word (`C^4` or `G^4`) and on the window's offset
relative to the block. Each block of length 4 is met by exactly `t + 3`
windows. The two words have the same two `C^4` blocks and the same two `G^4`
blocks, so the total multiset is the same:
`(L - 4(t+3))` copies of `A^t` plus the four block-local contributions.

(1) Let `r` be a period of `S`. Since `S` has `8` letters `C` and `8` letters
`G`, `r` maps each block onto a block of the same letter. The cyclic
block-letter sequence for `S` is `C C G G`: no nonzero shift preserves it
(shifts `1` and `3` change a `C` into a `G`, and shift `2` maps the two `C`
blocks to the two `G` blocks). Hence `r` fixes every block, so `r` is `0 mod L`.
The same argument for `S'`, whose block-letter sequence is `C G C G`: the only
nonzero shift preserving it is the shift by `2`, which would force `g_1 = g_3`
and `g_2 = g_0` (the following gaps of blocks `0,1` to equal those of blocks
`2,3`), contradicting the distinctness of the gaps; shifts `1` and `3` change a
letter. Hence `r` is `0 mod L` there too.

(2) A rotation carrying `S` to `S'` would induce an isomorphism of the cyclic
block-letter sequences `C C G G` and `C G C G`, which is impossible (one has
two equal adjacent letters, the other alternates). `[]`

**Theorem 2.2 (proved here; membership computed exact).** *At `L = 2000` with
`(g_0,g_1,g_2,g_3) = (400,450,500,634)` and `j = 400`, the words `S, S'` of
Definition 2.1 lie in `RES \ H_R1` and in distinct rotation classes, and
`W_t(S) = W_t(S')` for every `1 <= t <= 400`.*

*Proof of the memberships.* All are exact set statements from the
definitions (I-DEF); the verifier checks the finite ones.

* `counts(S) = (1984, 8, 8, 0)`: no letter has multiplicity `1`, `2` or `3`,
  so `S` is in none of `SING`, `C2odd`, `C3neq`.
* `S` is not in `H_R1`: `A^8` is a vertex of `G9(D(S))` (the gaps exceed 8)
  and its non-loop out-edges are two `A^8C` edges and two `A^8G` edges, so
  the non-loop out-multiplicity is `4 > 1` and `R1mult` fails.
* `S` is not in `H_V`: for `L >= 100`, `H_V` is contained in `R1` (I-DEF),
  and `R1` fails under both readings: `R1mult` fails at `A^8` (out-multiplicity
  `4 > 1`), and there are two distinct non-loop out-edges there (`A^8C` and
  `A^8G`), so the distinct-edge reading fails too.
* `S` is not in `H_ACAG^bal`: that class requires a `C`-block and a `G`-block
  of length at least `ceil(L/8) = 250`, while every block of `S` has length 4.
* `S` is not in `NP1-home`: every `S in NP1-home` has some divisor period
  `q` of `L` with `q <= H_max = sqrt(L/ln L)` and total defect `1`, which
  forces `D_q(S) <= 2`. Here `H_max < 19` (exact bracket: `ln L > 7` and
  `2000/7 < 361 = 19^2`). For `4 <= q <= 400` and every block with start
  `y`, the four positions `y - q + s` (`s = 0,1,2,3`) satisfy
  `S_{y-q+s} = A` (the preceding gap has length at least `q`) and
  `S_{y-q+s+q} = S_{y+s}` is a block letter, a mismatch; the positions of
  different blocks lie in distinct gaps, so `D_q(S) >= 16 > 2`. For
  `q = 1, 2, 3` the exact counts are `D_q(S) = 8, 16, 24 > 2` (verifier
  [D]).
* `S` is not in `A_dag`: every occurring `9`-mer has multiplicity at least 2
  (a `9`-window meets at most one block, and the two blocks of each letter
  have identical all-`A` neighbourhoods), so no `9`-mer is unique and the
  admission of `A_dag` fails.
* `S` is not in `REFL` under the reading `[rev S]` in the pair class of `S`
  (an interpretation: [x10-res-audit-506.md](x10-res-audit-506.md) F11 records
  that the repository does not fix the `REFL` definition): the exact `C`-`G`
  pair counts of `S` and `G`-`C` pair counts differ at some lag, while
  reversing swaps them, so a word pair-equivalent to its reversal would need
  the two to agree (verifier [D]).
* `S in H_10` by Theorem 2.1(1). Hence `S in RES` and `S notin H_R1`, i.e.
  `S in RES \ H_R1` (and likewise `S'`). `[]`

**Corollary 2.3 (proved here).** *At `L = 2000` no statistic that is a
function of the `t`-window multiset for a single `t <= 400` separates
`RES \ H_R1`: the pair `S, S'` of Theorem 2.2 has the same value of every such
statistic and the classes are distinct. In particular no branch whose
word-side data are a fixed-width `k`-mer spectrum with `k <= 400` can be
`(P-complete)` on the piece at `L = 2000`.*

*Proof.* Immediate from Theorem 2.1(3) and Theorem 2.2. `[]`

*Remark 2.4.* The pair is blind to all widths up to `400` at once, not only
to one width. It does **not** refute the full order-`k` profile (which also
contains non-contiguous patterns); that is Section 3. The verifier's `[D]`
block checks `W_t` equality exactly at sampled widths (including every
multiple of the block length) and at every `t <= 400` under `--long`, and it
checks that at `t = 402 > min gap` the pair is separated. The proved bound
`t <= min_i g_i` is not sharp for the displayed gaps: the same proof gives
equality up to `t = min_i g_i + 1 = 401`, and `402` is the first separating
width (checked by the audit verifier).

## 3. Order 3 does not separate `RES \ H_R1`

**Definitions 3.1 (correlations and homometry).** For `D subset Z_R` and
`t_1, ..., t_m in Z_R`,
`Corr_D(t_1,...,t_m) = #{x in Z_R : x + t_i in D for all i}`. A set pair
`D, D'` is `k`-homometric (in `Z_R`) if all `m`-point correlations agree for
every `1 <= m <= k`; this is equivalent to equality of the multiset of
translated `m`-subsets for every `m <= k`.

**Lemma 3.1 (scaling; proved here).** *Let `q | L`, `D subset Z_{L/q}` and
`qD = {q d mod L : d in D}`. For every `t_1, ..., t_m in Z_L`: if all `t_i`
are congruent to `-r mod q`, then
`Corr_{qD}(t_1,...,t_m) = Corr_D(s_1,...,s_m)` with `s_i = (t_i + r)/q mod L/q`;
otherwise `Corr_{qD}(t_1,...,t_m) = 0`.*

*Proof.* Write `x = qy + r'` with `0 <= r' < q`. Then `x + t_i in qD` for all
`i` requires `r' + t_i = 0 mod q` for all `i`, i.e. all `t_i` equal
`-r' mod q`; then `(x + t_i)/q = y + (t_i + r')/q`. The count over `x` is the
count over `y in Z_{L/q}`, which is `Corr_D(s)`. If the congruences disagree,
both sides are `0`. `[]`

**Lemma 3.2 (marker labelling; proved here).** *Let `C subset Z_L`,
`sigma >= 1`, `M = C u (C + sigma)`, disjoint, and let the letter of `x in M`
be `C` if `x in C` and `G` if `x in C + sigma`. For letters `l_1,...,l_m` in
`{C,G}` and offsets `t_i`:*

```
#{x in Z_L : x + t_i in M and M_{x+t_i} = l_i for all i}
  = Corr_C(t_1 - sigma [l_1 = G], ..., t_m - sigma [l_m = G]).
```

*Proof.* `x + t_i in M` with label `C` means `x + t_i in C`; with label `G`
means `x + t_i - sigma in C`. `[]`

**Lemma 3.3 (imported audited, (I-PROF)).** *The order-`k` profile of a word
of the form `A` elsewhere, `C`/`G` on a marker set `M`, is determined by the
letter counts and the labelled `j`-point correlations of `M` for `j <= k`
([x10-o4-sep2-506.md](x10-o4-sep2-506.md) Lemma 3.2, R-O4S2-3 and R-O4S2-4 in
force).*

**Theorem 3.4 (proved here; the homometry computed exact).** *Let `L = 2400`,
`q = 200`, `sigma = 50`, `D = {0,1,2,4,5,9}`, `D' = {0,1,2,5,9,10}`,
`C = qD`, `C' = qD'`, and let `S` have `C` at `C` and `G` at `C + sigma`,
`S'` have `C` at `C'` and `G` at `C' + sigma`, and `A` elsewhere. Then `S` and
`S'` have equal full order-3 profiles, are in distinct rotation classes, and
both lie in `RES \ H_R1`.*

*Proof.* `D` and `D'` are 3-homometric and non-congruent in `Z_12`
(computed exact, verifier [A]: the translated `m`-subset decks agree for
`m = 1,2,3` and fail at `m = 4`). By Lemma 3.1 with `q = 200` (`200 | 2400`),
`C` and `C'` are 3-homometric in `Z_2400`. By Lemma 3.2 the labelled `j`-point
correlations of `M = C u (C + 50)` and `M'` agree for `j <= 3`; by Lemma 3.3
the order-3 profiles of `S` and `S'` agree. If a rotation carried `S` to
`S'`, it would carry the `C`-position set `C` to `C'`; but `C = qD` and
`C' = qD'` are non-congruent: if `C + t = C'` then `t = 0 mod q` (residues),
so `D + t/q = D'`, contradicting the non-congruence in `Z_12`. The `RES \ H_R1` memberships are the exact finite
checks of Section 2's method (counts `(2388,6,6,0)`, no unique `9`-mer,
`R1mult` failure with non-loop out-multiplicity `12` at `A^8`, fold defects
`12 > 1` at every divisor `q <= 18`, `C`-`G` pair counts differing from
`G`-`C`, primitive, verifier [C]). `[]`

**Corollary 3.5 (proved here).** *The full order-3 profile does not separate
`RES \ H_R1`. Hence no branch whose word-side data are the order-3 profile
can be `(P-complete)` on the piece.*

*Proof.* Theorem 3.4 exhibits one colliding pair in the piece. `[]`

*Remark 3.6.* The pair is exactly 3-homometric at the word level: it is not
4-homometric. Indeed the order-4 profile entry at a 4-tuple `E` with every
letter `C` is the `4`-point correlation of the marker set `C`, so a
4-homometric word pair would give equal 4-point correlations of `C` and `C'`,
i.e. (Lemma 3.1) a 4-homometric `Z_12` pair, which does not exist. The order-4 profile therefore
separates this pair; whether it separates the whole piece is **open**
(Section 6).

## 4. The positive side of the frontier

**Theorem 4.1 (imported audited, (I-FAM)).** *Let `2 <= k <= L` and let `X`
be a circular DNA word of length `L` that uses at most three distinct letters
and has two distinct letters `a, b` with `m_a, m_b <= k` and
`Delta = {beta - alpha : alpha in A, beta in B}` aperiodic (no nonzero `t`
with `Delta + t = Delta`). Then every circular DNA word of length `L` with
the same order-`k` profile as `X` is a rotation of `X`*
([x10-o4-sep2-506.md](x10-o4-sep2-506.md) Theorem 4.1, R-O4S2-1 in force).

**Corollary 4.2 (proved here; the hypotheses computed exact).** *The word
`S` of Theorem 3.4 satisfies the hypotheses of Theorem 4.1 at `k = 8`, so its
full order-8 profile separates it from every non-rotation. Together with
Theorem 3.4 and Remark 3.6, the largest `k` at which this pair is
`k`-homometric is exactly `3`: order 3 is blind on the pair and order 4
separates it, while order 8 is injective on the class of Theorem 4.1
containing it.*

*Proof.* `S` uses the three letters `A, C, G`; `m_C = m_G = 6 <= 8`; and
`Delta = {g - c} = 50 + 200 (D' - D)` is aperiodic: a period `t` of `Delta`
is `0 mod 200` by its support, `t = 200 s`, so `s` is a period of the
cross-difference multiset `D' - D`, and the verifier checks exactly that no
nonzero `s in Z_12` is one. `2 <= 8 <= 2400`. The last sentence combines Theorem 4.1
with Theorem 3.4 and Remark 3.6: Theorem 4.1 makes the order-8 profile
injective on the class containing `S`. `[]`

## 5. The `10`-mer classification on `NP1-home` is obstructed

`NP1-home(L)` (I-DEF, from [x10-o4-np1-506.md](x10-o4-np1-506.md) Section 2)
is defined for `L >= 2000`: `S` admits `S_x = V_{x mod p}` off exactly one
position, with `V` of minimal cyclic period `p`, `p | L`, `2p <= L` and
`p <= H_max = sqrt(L/ln L)`.

**Theorem 5.1 (imported audited pair + proved here membership).** *For every
`p >= 30` and `L = p^3` there are words `S, g` of length `L` with: both lie in
`NP1-home`; `D_9(S) = D_9(g)` and `D_10(S) = D_10(g)` as multiplicity
multisets; `counts(S) = counts(g)`; and `[S] != [g]`. Hence no certificate
predicate that is a function of `(D_9(g), D_10(g), counts(g), [g])` is both
sound at the selector interface and `(P-complete)` on `NP1-home`.*

*Proof.* The pair is the one of [x10-o4-ho-506.md](x10-o4-ho-506.md)
Theorem 2.4 (imported audited, R-O4H-2 and R-O4H-3 in force): with
`10 <= delta <= p-20` and `delta+10 <= y <= p-10`, `V = A^p` with `G` at `0`
and `C` at `delta`, `C_b = A^p` with `C` at `0` and `G` at `delta`,
`M = p^2`, `S = C_b^M` with position `y` changed to `T`, and `g = V^M` with
position `y` changed to `T`. The memberships in `NP1-home` are checked here
from the parameters (proved here): `L = p^3 >= 27000 >= 2000`; `p | L`;
`2p <= L`; `p <= H_max` because `p^2 ln L = 3 p^2 ln p <= p^3` for
`p >= 30` (`3 ln p <= p`, exact bracket in verifier [F]); `M = p^2 >= 900
>= 123`; each word is one-defect `p`-periodic off its background, and each
background has minimal period `p` (a proper divisor `q` of `p` that is also a
period would fix the marker positions `0` and `delta`, but then the residue
class `0` would contain both `G` and `C`). The pair and its equalities
are the imported theorem; the verifier rechecks the `p = 30` instance
exactly (`delta = 10`, `y = 20`). The final sentence is the selector
interface argument of Theorem 2.7 of [x10-o4-ho-506.md](x10-o4-ho-506.md)
(R-O4H-4 in force): a payload that is a function of those data is the same
for `S` and `g`, so accepting the truth `S` accepts the non-rotation `g`.
`[]`

## 6. What is proved and what remains for O4 / E22

**Proved or computed exact in this note.** The block pair (Theorem 2.1,
Theorem 2.2, Corollary 2.3): fixed-width `k`-mer spectra up to `k = 400` do
not separate the piece at `L = 2000`. The `Z_12` order-3 collision lifted to
a piece pair (Theorem 3.4, Corollary 3.5): the full order-3 profile does not
separate the piece at `L = 2400`. The positive order-8 instance for that
pair (Corollary 4.2). The `NP1-home` `10`-mer obstruction (Theorem 5.1),
whose pair and equalities are imported audited.

**Open (the remainder of E22 / O4).**

1. An `O(nL)` decoder on `RES \ H_R1`. The full order-3 profile is refuted
   for this piece (Theorem 3.4), and so is every fixed-width `k`-mer
   spectrum up to `k = L/5` (Corollary 2.3). No order `4 <= k <= L/5` is
   known to separate the whole piece or to fail; no `k`-homometric pair in
   the piece is constructed for `k >= 4` (Section 8).
2. The `E <= 1` intersection with the piece, the lister `(H-List)` with its
   cost budget, and the general `(P-sound)` clause of tag `22`
   ([x10-o4-slice-506.md](x10-o4-slice-506.md) Section 7, R-O4SL-2/R-O4SL-3
   in force).
3. The `((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1))` piece and the
   `NP1-home \ VC` tag-level certificate (blocked by the `RIG` refutation,
   R-O4NP in force; the `10`-mer route additionally blocked by Theorem 5.1).
4. Full `(P-sound)` for `B > L`: the guard half is `Psi_long` (E20,
   PROVED-AUDITED), the slice half is O5 (E23, **OPEN**).

O4 stays **OPEN**: the full statement (an `O(nL)` slice decoder with a
`VERIFY_u` certificate on all three E22 pieces plus full `(P-sound)`
uniformly in `B >= L`) is not proved and not audited. E22 stays **OPEN**.
Milestone 2 is not complete. `(Info-Upper)` stays a **conjecture**.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o4_resid.py` (standard library only;
exact integers and `Fraction`s; no randomness; no floating point in any
decision; `--long` widens the window-equality block to every `t <= 400`;
the mutation block runs by default):

* [A] the `Z_12` pair `{0,1,2,4,5,9}` / `{0,1,2,5,9,10}`: exact `m`-deck
  equality for `m = 1,2,3`, inequality at `m = 4`, non-congruence, equal
  difference multisets, no nonzero period of `D - D`, and the exact bracket
  `e^7 < 2000`;
* [B] Lemma 3.1 literally: `Corr_{10D}(t) = Corr_D(s)` for all `t in Z_120^2`,
  and the scaled 3-deck equality and non-congruence at `L = 2400`;
* [C] the `L = 2400` pair: equal `3`- and `9`-window multisets, primitive,
  distinct classes, exact counts `(2388,6,6,0)`, no unique `9`-mer, `R1mult`
  failure, differing `C`-`G`/`G`-`C` pair counts, fold defects at every
  divisor in range, and a brute-force order-3 profile equality at the scaled
  `L = 36` instance;
* [D] the `L = 2000` block pair: exact `j`-window equality at sampled widths
  (every width under `--long`), primitivity, distinct classes, exact counts
  `(1984,8,8,0)`, no unique `9`-mer, `R1mult` failure, differing
  `C`-`G`/`G`-`C` pair counts, fold defects;
* [E] the Theorem 4.1 hypotheses at `k = 8` on the `L = 2400` pair
  (three letters, multiplicities, aperiodic `Delta`), and the exact frontier
  (3-homometric, not 4-homometric);
* [F] the `NP1-home` instance at `p = 30`, `L = 27000`: structural parameters
  (`p | L`, `2p <= L`, `M >= 123`, exact `ln` bracket `p^2 ln L <= L`), equal
  `9`/`10`-window multisets, equal counts, distinct classes, `D_p = 2`, the
  one-defect profiles and the minimal periods of the majorities;
* [G] real semantic mutations, each caught: a moved `Z_12` element, a
  lengthened block, a defect inside a marker window, `k` below a
  multiplicity; and base cases asserted not caught (the first separating
  width `j = 402`) plus a non-vacuity control (a one-defect word is excluded by
  the defect test);
* [H] exact sentence pins of this note with asserted occurrence counts and
  statement-level mutations of the note text, each caught.

Every block failure is fatal; the total check count is asserted per mode.

## 8. Limitations and failed approaches

* **Pair-only separation.** Refuted on the piece by
  [x10-o4-slice-506.md](x10-o4-slice-506.md) Theorem 5.1 (imported audited).
* **`10`-mer multiset plus any fixed lag family.** Refuted on `NP1-home` by
  [x10-o4-ho-506.md](x10-o4-ho-506.md) Theorem 2.5 (imported audited).
* **`10`-mer classification on `NP1-home`.** Refuted within `NP1-home` by
  Theorem 5.1.
* **Fixed-width `k`-mer spectra on the piece.** Refuted up to `k = L/5` by
  Corollary 2.3.
* **Order-3 profile on the piece.** Refuted by Corollary 3.5.
* **Order `k >= 4` on the piece.** Open. The set-level exhaustive searches
  for non-congruent `k`-homometric pairs in `Z_R` at `k = 4` (`(m,R)` equal
  to `(8,16)`, `(9,18)`) and at `k = 5` (`(8,16)`) found none; a `k = 5`
  search at `(10,20)` was killed by the environment. These are finite
  searches and are not a theorem. The `k = 3` pair exists (`Z_12`) and is
  used.
* Exactly `eps = 1/20`. No Lean, no manuscript change, no milestone
  completion, no general lower bound.

## 9. Repairs applied by the independent audit (2026-12-21)

This audit is [x10-o4-resid-506-review.md](x10-o4-resid-506-review.md)
(R-O4RS-1--R-O4RS-9). The repaired note is unaudited.

- **R-O4RS-1 (Theorem 2.1(1)).** The letter-preserving-shift sentence was
  wrong: for `S` no nonzero shift preserves `C C G G`, and for `S'` the shift
  by `2` preserves `C G C G` and forces `g_1 = g_3`, `g_2 = g_0`, which
  contradicts the distinctness of the gaps (the earlier text wrote
  `g_1 = g_2`, `g_3 = g_0` and called the shift by `2` letter-preserving for
  `S`). The conclusion is unchanged and is also computed exact for the
  displayed instances.
- **R-O4RS-2 (Theorem 2.2, `H_V`).** `R1mult` failure alone does not refute
  the distinct-edge reading of `R1`; at `A^8` there are two distinct non-loop
  out-edges (`A^8C`, `A^8G`), so both readings fail. The reason is corrected;
  the conclusion is unchanged.
- **R-O4RS-3 (Theorem 2.2, `NP1-home`).** The four positions before each
  block are in the preceding gap only when `q >= 4`; `D_1(S) = 8`,
  `D_2(S) = 16`, `D_3(S) = 24` directly, and `D_q(S) >= 16` for
  `4 <= q <= 400`. The earlier "`D_q(S) >= 16` for every `q <= 400`" was
  wrong at `q = 1`; the exclusion (`D_q > 2`) is unchanged.
- **R-O4RS-4 (Corollary 4.2).** `Delta = {g - c}` is `50 + 200 (D' - D)`,
  not `50 + 200 (D - D)`; the cross-difference multiset `D' - D` differs from
  `D - D` (multiplicity `5` versus `6` at `0`), and the aperiodicity is
  checked for `D' - D`.
- **R-O4RS-5 (Remark 2.4, Section 7 [G]).** The bound `t <= min_i g_i` is
  not sharp: at `L = 2000` the pair still has equal `j`-window multisets at
  `j = 401`, and `j = 402` is the first separating width (checked by the audit
  verifier).
- **R-O4RS-6 (Theorem 2.2, `REFL`).**
  [x10-res-audit-506.md](x10-res-audit-506.md) F11 records that the repository
  does not fix the `REFL` definition; it does not record the reading that
  puts `[rev S]` in `S`'s pair class. The note states that reading explicitly
  as an interpretation; the exclusion (a pair class containing the reversal
  needs the `C`-`G` and `G`-`C` lag counts to agree, which is false) is
  unchanged under that reading.
- **R-O4RS-7 (Result, "what remains").** "The surviving decoder routes are
  whole-read, not fixed-order" overstated: only order `<= 3` and fixed-width
  spectra up to `L/5` are refuted here; order `k >= 4` (in particular
  `4 <= k <= L/5`) is open. Narrowed.
- **R-O4RS-8 (Remark 3.6).** The all-`C` correlation is an order-4 profile
  entry directly; the "sum over remaining offsets" phrasing was unnecessary
  (the profile is indexed by exactly-`4` sets). Reworded, conclusion
  unchanged.
- **R-O4RS-9 (companion verifier).** The totals are now asserted
  (`208809` default, `209194` with `--long`); `[E]` checked a tautology
  (`len({0,1,2}) == 3`) and used `200 (D' - D)` without the `50` shift, both
  repaired without changing the count; the note's claim of a `--mutations`
  mode is corrected to "the mutation block runs by default". `[H]` remains a
  list of normalised substring pins: `19` of `22` statement-level mutations
  tested by the audit survive it; exact whole-statement parsing is supplied
  by [verify_506_x10_o4_resid_audit.py](verify_506_x10_o4_resid_audit.py).

## Ledger

- **Question.** At exactly `eps = 1/20`, gap-map leaf O4, E22 at the slice
  `B = L`: find a residual decoder with a statistic beyond the pair pattern
  (order-`k` separation on `RES \ H_R1` with exact `k` and parameters, or a
  certified `10`-mer classification on `NP1-home`), or give the exact
  obstruction; then the `L in [400, 2000)` range if the first goal is done;
  then state exactly what is proved and what remains.
- **Result.** Both named routes are obstructed. Proved here: the block pair
  is primitive, distinct and blind at every width up to `L/5`
  (Theorem 2.1), and at `L = 2000` it lies in `RES \ H_R1` (Theorem 2.2,
  membership computed exact), so no fixed-width spectrum up to `400`
  separates the piece (Corollary 2.3). The `Z_12` 3-homometric set pair
  scales and lifts to a `RES \ H_R1` word pair at `L = 2400` with equal full
  order-3 profiles (Theorem 3.4), so order 3 does not separate the piece
  (Corollary 3.5); the same pair is separated at order 8 by the audited
  family theorem (Corollary 4.2) and at order 4 by the exact frontier. The
  audited `p >= 30` pair lies in `NP1-home` and has equal `10`-window
  multisets with distinct classes (Theorem 5.1), so the `10`-mer
  classification on `NP1-home` is impossible. O4 stays **OPEN**; E22 stays
  **OPEN**; milestone 2 is not complete; `(Info-Upper)` stays a conjecture.
- **Epistemic class.** Analytical research note: new theorems proved from
  the literal read law and audited imports; exact bounded computation as
  evidence for displayed instances; not Lean-checked; unaudited.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the slice
  `B = L`; `L = 2000` and `L = 2400` for the membership statements,
  `L = p^3` for the `NP1-home` obstruction; Definition P/V; the imports of
  Section 1 at their audited scopes with their repairs in force. No claim
  removed by an earlier audit is reintroduced.
- **Evidence.** Sections 2-5; `verify_506_x10_o4_resid.py` blocks [A]-[H].
- **Failed approaches.** Pair-only separation (audited); `10`-mer plus fixed
  lag family (audited); `10`-mer classification on `NP1-home` (Theorem 5.1);
  fixed-width spectra on the piece up to `L/5` (Corollary 2.3); order-3
  profile on the piece (Corollary 3.5); order `k >= 4` (open, finite searches
  found no set-level colliding pair at the listed sizes).
- **Recommended next packet.** An independent audit of this note; then
  either an order-`k` (`k >= 4`) collision in the piece (a `k`-homometric
  set pair of higher order, or a proof that none exists), or a whole-read
  certificate for `RES \ H_R1` (the fixed-order route is now obstructed),
  or the `B > L` slice half (O5).
- **Branch and commit.** `research/506-s50-o4resid-20261221`, based on
  `origin/optimal-noisy` (`5cc61a48`); signed commits per `AGENTS.md`,
  pushed by the ssh URL `git@github.com:ottojung/assemblyp1.git`.

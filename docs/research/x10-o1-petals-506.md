# The two-petal front of `TB`: short-petal shared-one exclusion, the boundary case `p = q = L`, and an exact `B(2,7)` search at `L = 8` (#506, milestone 2, leaf O1, gap-map entry E10)

Status: **research note; new proofs here modulo the audited imports named
below; exact finite computations; no Lean; no manuscript change;
independently audited 2026-12-22 (PASS with repairs R-O1PE-1-R-O1PE-5;
[x10-o1-petals-506-review.md](x10-o1-petals-506-review.md); repairs applied
in place below).** Session 50, 2026-12-22, branch
`research/506-s50-o1petals-20261222`, based on `origin/optimal-noisy` at
`ddce6217`. Exactly `epsilon = 1/20` symmetric substitution; no other noise
rate. Milestone 2 is **not** claimed, no general lower bound is proved, and
leaf O1 stays **OPEN** on `Res400`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Inputs read on `origin/optimal-noisy` (tip `ddce6217`): the O1 and E10
entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all `AUDIT-STATUS`
paragraphs; [x10-o1-upper2-506.md](x10-o1-upper2-506.md) with
[x10-o1-upper2-506-review.md](x10-o1-upper2-506-review.md) (R-O1UP-1..7);
[x10-o1-struct-506.md](x10-o1-struct-506.md) with
[x10-o1-struct-506-review.md](x10-o1-struct-506-review.md) (R-O1ST-1..8);
[x10-o1-jointw-506.md](x10-o1-jointw-506.md) with
[x10-o1-jointw-506-review.md](x10-o1-jointw-506-review.md) (R-O1JW-1..7);
[x10-o1-span3-506.md](x10-o1-span3-506.md) with
[x10-o1-span3-506-review.md](x10-o1-span3-506-review.md) (R-O1SP-1..3);
[x10-o1-band-506.md](x10-o1-band-506.md) with
[x10-o1-band-506-review.md](x10-o1-band-506-review.md) (R-O1B-1..7);
[x10-o1-tb2-506.md](x10-o1-tb2-506.md) with
[x10-o1-tb2-506-review.md](x10-o1-tb2-506-review.md) (R-O1TB2-1..5);
[x10-o1-pair-506.md](x10-o1-pair-506.md) with
[x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) (R-O1P-1..3);
[x10-o1-rig2-506.md](x10-o1-rig2-506.md) with
[x10-o1-rig2-506-review.md](x10-o1-rig2-506-review.md) (R-O1R2-1..3);
the earlier O1 notes -- [x10-o1-rig-506.md](x10-o1-rig-506.md),
[x10-o1-share-506.md](x10-o1-share-506.md),
[x10-o1-l5-506.md](x10-o1-l5-506.md),
[x10-o1-lens-506.md](x10-o1-lens-506.md),
[x10-o1-fibre-506.md](x10-o1-fibre-506.md),
[x10-o1-d0-506.md](x10-o1-d0-506.md),
[x10-o1-tbdec-506.md](x10-o1-tbdec-506.md),
[x10-o1-r04-506.md](x10-o1-r04-506.md),
[x10-o1-jp-506.md](x10-o1-jp-506.md),
[x7-o1-arm-506.md](x7-o1-arm-506.md),
[x7-o1-tag0-506.md](x7-o1-tag0-506.md),
[x7-o1-tb-506.md](x7-o1-tb-506.md) and
[x7-o1-r0-506.md](x7-o1-r0-506.md) -- with their reviews; and the balance
note [x7-balance-506.md](x7-balance-506.md) with
[x7-balance-audit-506.md](x7-balance-audit-506.md). Only repaired forms are
used; R-O1UP-1..7, R-O1ST-1..8, R-O1JW-1..7, R-O1SP-1..3, R-O1B-1..7,
R-O1TB2-1..5, R-O1P-1..3, R-O1R2-1..3, R-O1R-1..6, R-O1L-1..7,
R-O1T-1..8, R-O1JP-1..7, R-O1D-1..3, R-S1..8, R-F1..2, R-L5-1..4,
R-TB1..7, R-r0-1..6, R1..R5 and every earlier repair stay in force.

Companion finite check:
[`verify_506_x10_o1_petals.py`](verify_506_x10_o1_petals.py) (standard
library only; exact integers and tuples only; no floating point in any
decision; the check total is pinned in the script and asserted at the end;
every block failure is fatal; block `[G]` runs semantic mutations). The
`L = 8` search is the corrected searcher
[`verify_506_x10_o1_petals_search.go`](verify_506_x10_o1_petals_search.go)
(standard library only; run `go run verify_506_x10_o1_petals_search.go 7 24
summary.txt` for cycle lengths `<= 25`).

Labels: **proved here** (argument below from the Sec. 1 imports),
**imported audited**, **computed exact** (exact bounded computation,
evidence for the finite statement only), **open**, **conjecture**
(labelled), **obstructed** (for the named method or resource only).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Short-petal exclusion: no two distinct simple cycles sharing exactly one vertex have equal normalized degree-`2,3` marginals when `min(|C|,|Y|) <= L-1` | **PROVED here** (Theorem 3.1) |
| 2 | Boundary case: the same exclusion when `|C| = |Y| = L` | **PROVED here** (Theorem 3.2) |
| 3 | Consequence: a two-petal `TB` truth has petals with `|C| >= L`, `|Y| >= L`, not both `L`; conditionally on the shared-one exclusion no two-petal `TB` truth exists that is triple-balanced (in particular at `L = 400` or with `p = q`) | **PROVED reduction** (Theorem 4.1, Corollary 4.2 as repaired R-O1PE-1); the exclusion itself is **OPEN** |
| 4 | `TB cap C_506` empty or nonempty | **OPEN** (unchanged). No `TB` truth is exhibited and none is excluded |
| 5 | Exact `B(2,7)` search (`L = 8`) for cycle lengths `<= 25`: `938076` simple cycles, `257` equal groups, `287` pairs, `0` mixed-length groups, `0` shared-one pairs | **COMPUTED EXACT** (Sec. 5, single corrected implementation; cross-checked in Python at cycle lengths `<= 16`) |
| 6 | Primitive-necklace censuses at `L = 8` (`maxlen 16`) and `L = 9` (`maxlen 14`): no unequal-length equal-`(2,3)` pair with a simple member, no shared-one pair | **COMPUTED EXACT** (Sec. 5.2, complete only for the stated bounds) |
| 7 | Length rigidity at `L >= 5` (Conjecture 2.3 of [x10-o1-rig-506.md](x10-o1-rig-506.md)) and shared-one exclusion at `L >= 5` (Conjecture 5.1 of [x10-o1-share-506.md](x10-o1-share-506.md)) | **OPEN** (unchanged). The two-petal front is narrowed to `p, q >= L` |
| 8 | `r0 <= L-1`; `J* = TB`; `O1` / milestone 2 / Lean / manuscript | **OPEN** (R-O1P-1) / **OPEN** / **OPEN / NOT CLAIMED / NOT DONE / NOT CHANGED** |

The honest summary: the two-petal route to a `TB` truth needs a pair of
simple cycles sharing exactly one vertex with equal normalized degree-`2,3`
marginals. Two new cases of that exclusion are proved: a petal shorter than
`L` is impossible (Theorem 3.1, using the audited short-length rigidity), and
the boundary `p = q = L` is impossible (Theorem 3.2, a boundary-bigram
argument). Hence a two-petal `TB` truth would have both petals of length at
least `L` and not both equal to `L`. The remaining exclusion in that range is
**OPEN**, and `TB cap C_506` is neither shown empty nor nonempty. The exact
`B(2,7)` search at `L = 8` extends the finite evidence for both length
rigidity and the shared-one exclusion to cycle length `25` (`0` mixed-length
groups, `0` shared-one pairs among `938076` simple cycles), with a corrected
searcher: the audited `uint64` vertex mask is exact only for `K <= 6`, and at
`K = 7` it silently truncates. No branch, selector, constant or label
changes.

## 1. Setting and imports

### 1.1 Benchmark and notation

Exactly as in [x10-o1-pair-506.md](x10-o1-pair-506.md) Sec. 1.1 (which
follows [x7-o1-tb-506.md](x7-o1-tb-506.md) Sec. 1.1, source facts):
`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`lambda = 14/15`, `alpha = 59/56`; `C_506` the primitive circular DNA truths
of length `h >= L >= 2` with singleton own-length `L`-spectrum fibre; `n`
iid uniform-start oriented length-`L` reads; the estimator sees `n, L,
delta` and the reads, never `h` or `B`. Regimes `R0`-`R4`,
`K = ceil(L sqrt(V^L))`, `K4 = max(64K, ceil((D K L)^{1/4}))`,
`V = 3307/3136`, `D = 4^L`, `R3 = {K <= h < K4}`, `c_B = 1/52500`,
`X5(2)`: `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`. On `R3`,
`not (D) <=> h^4 < L 4^L`.

A **simple cycle** at window length `L` is a circular word all of whose
`(L-1)`-mers are distinct; its **vertices** are those `(L-1)`-mers and its
**length** is the number of them. An **equal-`(2,3)` pair** is a pair of
distinct simple cycles with `T_A(C)/|C| = T_A(Y)/|Y|` for every offset set
`A subset [0,L-1]` with `|A| in {2,3}` (pattern by pattern), where
`T_A(X)(phi) = #{x mod |X| : X_{x+a} = phi(a) for every a in A}`. For
`S = C^m W` the definitions of `PB1`, `TB`, `A3*`, pair balance, `r0`,
`d_h(P)`, `e_P` and `N_P` are those of [x10-o1-pair-506.md](x10-o1-pair-506.md)
Sec. 1.1: `PB1` is the set of truths `S in C_506 cap R3` with `L >= 400`,
`B >= |S|`, `u >= 3`, `n >= N_7(B,L,u)`, `D <= n/4`, eligible chain `J = 1`,
varying cycle `C` of length `p >= L`, `S = C^m W` with `W` nonempty and
pair-balanced against `C`; `TB = PB1 \ A3*`. The **two-petal form** is
`c_S = m 1_C + m2 1_Y` with `C, Y` simple cycles with disjoint edge sets.

### 1.2 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| Short-length rigidity | `min(p,q) <= L-1` implies `p = q` for two simple cycles with equal normalized degree-`2` marginals | [x10-o1-rig-506.md](x10-o1-rig-506.md) Theorem 2.1 (R-O1R-1..6) |
| Shared-one exclusion at `L = 3,4` | no pair of distinct simple cycles sharing exactly one vertex has equal normalized degree-`2,3` marginals | [x10-o1-l5-506.md](x10-o1-l5-506.md) Theorem 2.1 (R-L5-1..4) |
| Two-petal reduction | `r0(S,C)` is the minimal separating degree of `(Y,C)`; triple balance is equality of the normalized degree-`2,3` marginals of the petals | [x10-o1-share-506.md](x10-o1-share-506.md) Theorem 4.3 (R-S3) |
| Necklace bound | for edge-disjoint petals sharing a vertex, `F(m 1_C + m2 1_Y) >= N(m,m2)`; in particular `F = 1` forces `min(m,m2) = 1` | [x10-o1-share-506.md](x10-o1-share-506.md) Lemma 4.1 (R-S1) |
| `k >= 2` fibre bound | edge-disjoint petals sharing `k >= 2` vertices give fibre `>= 2` for all multiplicities | [x10-o1-fibre-506.md](x10-o1-fibre-506.md) Theorem 2.1 (R-F1..F2) |
| Balance algebra | two-petal form plus `r`-balance gives `T_A(Y) = (|Y|/p) T_A(C)` at every `|A| = r` | [x10-o1-l5-506.md](x10-o1-l5-506.md) Lemma 1.1 (R-L5-1..4) |
| `r0` bounds | `r0 <= L`; `r0 in [4,L]` for triple-balanced truths | [x7-o1-tb-506.md](x7-o1-tb-506.md) Corollary 4.3 (R-TB1); [x10-o1-pair-506.md](x10-o1-pair-506.md) Corollary 4.2 (R-O1P-1) |
| Complete small universes | `B(2,4)` (`L = 5`) and `B(2,5)` (`L = 6`): no unequal-length equal-`(2,3)` group, no shared-one pair | [x10-o1-rig-506.md](x10-o1-rig-506.md) Proposition 2.6 (R-O1R-4); [x10-o1-share-506-review.md](x10-o1-share-506-review.md) Sec. 4 |
| `B(2,6)` partial search | `L = 7`, cycle lengths `<= 38`: no mixed-length group, no shared-one pair | [x10-o1-rig2-506.md](x10-o1-rig2-506.md) Sec. 2.5 (R-O1R2-1..3) |
| Centered weight on `TB` | `S in J*` whenever `560 L mu^{r0} <= C_eff`; `r0 = L`, `r0 = L-1`, `r0 <= 16` covered | [x10-o1-tb2-506.md](x10-o1-tb2-506.md) Theorem 3.1, Corollaries 3.2-3.4 (R-O1TB2-1..5) |

No import is used outside its audited scope.

## 2. The two-petal front, exactly

**Definition 2.1.** A **two-petal `TB` truth** is a truth `S in TB` whose window
multiset has the two-petal form `c_S = m 1_C + m2 1_Y` with `C, Y` simple
cycles with disjoint edge sets, `m, m2 >= 1`.

**Theorem 4.1 (proved here from the audited imports).** Let `S` be a
two-petal `TB` truth. Then:

1. `min(m,m2) = 1` (necklace bound at `F(c_S) = 1`);
2. the petals share exactly one vertex (connectivity gives `k >= 1`; if
   `k >= 2`, the `k >= 2` fibre bound contradicts the singleton fibre);
3. `C` and `Y` have equal normalized degree-`2,3` marginals (triple balance
   plus the two-petal reduction) [Audit repair R-O1PE-1 (2026-12-22): this
   item is proved only when `S` is triple-balanced. `TB = PB1 \ A3*` is
   exactly the triple-balanced case at `L = 400`, but at larger `L` it also
   contains sub-threshold truths (R-TB1 of
   [x7-o1-tb-506.md](x7-o1-tb-506.md)), so triple balance is not automatic.
   It is automatic (i) whenever `560 V3max L <= C'`, where `V3max = 9 alpha^6
   + 1/4 >= Var_P`: a nonzero triple numerator is a nonzero integer
   `N_P >= 1`, hence already meets the `A3*` threshold, so `TB` forces every
   `N_P = 0`; this holds at `L = 400` and for every `L <= 178114`, and (ii)
   for `p = q` at every `L >= 400`: there `N_P = m2 p |d_Y(P) - d_C(P)|` is a
   nonzero multiple of `p >= L`, and `L^2 >= 560 V3max L/C'`. For `p != q` at
   large `L` it remains an additional hypothesis. Items (4) and (5) do not
   use it: their proofs use only equal degree-`2` marginals (R-O1PE-2).];
4. `|C| >= L` (the varying cycle of a `PB1` truth) and `|Y| >= L` (Theorem
   3.1 below, since `|Y| <= L-1` is excluded);
5. not `|C| = |Y| = L` (Theorem 3.2 below).

*Proof.* (1) is the necklace bound; (2) is connectivity (Theorem 4.3(1) of
the share note: the spectrum graph of the single word `S` is connected, so
`C` and `Y` meet) plus the fibre bound; (3) is Theorem
4.3(2) of the share note under triple balance (R-O1PE-1); (4) and (5) are
Theorems 3.1 and 3.2. `[]

**Corollary 4.2 (conditional; proved here from the audited imports).**
Assume the shared-one exclusion (Conjecture 5.1 of
[x10-o1-share-506.md](x10-o1-share-506.md)): no pair of distinct simple
cycles sharing exactly one vertex has equal normalized degree-`2,3`
marginals. Then there is no two-petal `TB` truth that is triple-balanced; in
particular none at `L = 400`, none at any `L` with `560 V3max L <= C'`, and
none with equal petal lengths `p = q`. [Audit repair R-O1PE-1 (2026-12-22):
the unconditional "no two-petal `TB` truth" needs item (3), which is not
established for `p != q` at large `L`; the cases listed are exactly the ones
where item (3) is proved.]

*Proof.* Item (3) of Theorem 4.1 gives the equal marginals and item (2) gives
exactly one shared vertex, contradicting the exclusion. `[]`

So the two-petal front is the shared-one exclusion in the remaining
range for triple-balanced `S` (and for `p = q` at every `L`), plus the
sub-threshold case `p != q` at large `L` that R-O1PE-1 leaves aside, and by
Theorem 4.1 that range is `|C|, |Y| >= L` with
`(|C|,|Y|) != (L,L)`. Length rigidity (Conjecture 2.3 of
[x10-o1-rig-506.md](x10-o1-rig-506.md)) would force `|C| = |Y|` in every
searched range; it does not by itself exclude the equal-length pairs with
length `> L` (at `p = q` the vertex marginal separates, so `r0 <= L-1`,
which `TB` permits: `r0` is only bounded by `L` and `A3*` tests degree `3`).
The shared-one exclusion at `|C|, |Y| >= L` is **OPEN**.

**TB cap.** `TB cap C_506` (whether `TB` is empty or nonempty) stays
**OPEN**. No `TB` truth is exhibited and none is excluded. The two-petal
route above is one sufficient construction; a `TB` truth could also be
non-two-petal. On the product-weight arm the centered weight already covers
`r0 = L`, `r0 = L-1` and `r0 <= 16`, and the band `17 <= r0 <= L-2` is open
beyond the padded-arm crossovers (imported audited, R-O1TB2, R-O1B); that
arm decides no `TB` truth either way.

## 3. Two new cases of the shared-one exclusion

Throughout this section `C, Y` are distinct simple cycles at the same window
length `L`, sharing exactly one vertex `v` (an `(L-1)`-mer), with equal
normalized degree-`2` and degree-`3` marginals; `p = |C|`, `q = |Y|`.

### 3.1 A short petal is impossible

**Theorem 3.1 (proved here).** If `min(p,q) <= L-1`, no such pair exists.

*Proof.* Suppose `min(p,q) <= L-1`. The audited short-length rigidity
(Theorem 2.1 of [x10-o1-rig-506.md](x10-o1-rig-506.md); it uses only the equal
normalized degree-`2` marginals and the simplicity of both cycles) gives
`p = q <= L-1`. Rotate `C` and `Y` so that the shared window `v` starts at
position `0`. Since `v` is a factor of the infinite periodic word `C^inf`
and has length `L-1 >= p`, it contains a full period of `C`: so
`C^inf = u^inf` for `u = v[0..p-1]`, a rotation of `C`. The same `v` is a
factor of `Y^inf`, so `Y^inf = u^inf` as well. A primitive circular word of
length `p` is a period of `u^inf` exactly when it is a rotation of `u`; hence
`C` and `Y` are rotations of each other, i.e. the same cycle, and their
vertex sets coincide (size `p >= 1`), contradicting exactly one shared
vertex. `[]`

### 3.2 The boundary `p = q = L`

**Theorem 3.2 (proved here).** If `p = q = L`, no such pair exists.

*Proof.* Rotating both words, `C` is the circular word `(v, c)` and `Y` is
`(v, y)` with `c, y` single letters and `c != y` (otherwise `C = Y`). Equal
normalized marginals with `p = q` give equal integer bigram counts
`M_1(C) = M_1(Y)`. Write `s = v_0`, `u = v_{L-2}` and `B_v` for the multiset of
bigrams of `v` at positions `0..L-3`. Then

```
M_1(C) = B_v + { (u,c), (c,s) },      M_1(Y) = B_v + { (u,y), (y,s) },
```

so `{ (u,c), (c,s) } = { (u,y), (y,s) }` as multisets. If `c != y`, compare
the two-element multisets: either `(u,c) = (u,y)` (impossible), or
`(u,c) = (y,s)` and `(c,s) = (u,y)`, which gives `u = y`, `c = s`, `c = u`,
`s = y`, hence `c = y`; if the elements within a side coincide, then
`u = c = s` (or `u = y = s`) and the other side must be `2{(u,u)}`, forcing
`c = y`. Every case contradicts `c != y`. `[]`

[Audit repair R-O1PE-2 (2026-12-22): both proofs use only the equal
normalized degree-`2` marginals -- Theorem 3.1 through short-length rigidity
and Theorem 3.2 through the bigram counts at `A = (0,1)` -- and the
simplicity of both cycles; the degree-`3` hypothesis of the statements is not
used. This is what keeps Theorem 4.1(4)-(5) valid under R-O1PE-1.]

Theorems 3.1 and 3.2 are sharp statements about what the audited `L = 3,4`
method gives at general `L`: at `L >= 5` no offset triple is a vertex, and the
`L = 5` exhibit of [x10-o1-l5-506.md](x10-o1-l5-506.md) Proposition 3.1 shows
that the pinning sentences fail. The remaining range is `p, q >= L` with
`(p,q) != (L,L)`; no pair is known there in any searched range and none is
excluded.

## 4. Exact computations at `L = 8`

### 4.1 The corrected `B(2,7)` searcher

The audited searcher [verify_506_x10_o1_rig2_search.go](verify_506_x10_o1_rig2_search.go)
stores the set of visited vertices of `B(2,K)` in a `uint64` mask. At `K <= 6`
there are at most `64` vertices and the mask is exact. At `K = 7` there are
`128` vertices: in Go, `1 << uint(nv)` with `nv >= 64` is `0` in a `uint64`, so
the visited check is always false for vertices `>= 64`, repeated vertices are
admitted, and the recorded "length" is the popcount of the truncated mask, not
the cycle length. The `K = 6` results (including the audited cap-37 table)
are unaffected; a `K = 7` run of the unmodified searcher is not an enumeration
of simple cycles (e.g. at cap 20 it reported `133953` records with a length
histogram starting `len 0: 1, len 1: 21`, where the exact counts are
`101958` records and `len 1: 2`).

[verify_506_x10_o1_petals_search.go](verify_506_x10_o1_petals_search.go) is a
copy of the audited searcher with the mask widened to `[4]uint64` (enough for
`K <= 8`); nothing else is changed. Its grouping hashes the exact normalized
degree-`2,3` marginals for every cycle of length `n > K`, so equal data
always give equal hashes and a hash collision can only create a false
positive group; every mixed-length or shared-one candidate is re-checked
exactly. [Audit repair R-O1PE-5 (2026-12-22): for `n <= K` the hash only
covers the offsets `t < n` (the code loops `t <= K && t < n`), so for those
short cycles it is a projection of the exact signature, not the exact
signature. This still gives no false negatives, and the audit's independent
searcher, which uses every offset modulo `n`, reproduces the cap-25 summary
exactly (`257` groups, `287` pairs, max group `4`, `0` mixed, `0`
shared-one).]

### 4.2 Runs

All runs on `billy-dev`, foreground, standard library only.

| run | cycle lengths | cycles | equal groups | max group | pairs | mixed-length | shared-one |
|---|---|---|---|---|---|---|---|
| `7 13` | `<= 14` | 1990 | 2 | 2 | 2 | 0 | 0 |
| `7 15` | `<= 16` | 6130 | 6 | 2 | 6 | 0 | 0 |
| `7 24` | `<= 25` | 938076 | 257 | 4 | 287 | 0 | 0 |

The first two rows are reproduced exactly by an independent Python
enumeration in the verifier (`[E]`, per-length counts and group data); the
third row is the single corrected implementation (about `1` min `24` s; its
`938076` records of `48` bytes are about `45` MB plus the Go runtime), pinned
in the verifier as computed data. A further run at `7 28` (cycle lengths
`<= 29`) was killed by `SIGKILL` and is not reported; this is a resource
obstruction, not a mathematical one.

The per-length simple-cycle counts at cycle lengths `<= 25` are

```
  1:2      2:1      3:2      4:3      5:6      6:9      7:18     8:30
  9:50     10:85    11:154   12:271   13:482   14:877   15:1502  16:2638
  17:4618  18:8105  19:14262 20:24931 21:43912 22:76236 23:132632
  24:229990 25:397260
```

This extends the `B(2,6)` evidence of [x10-o1-rig2-506.md](x10-o1-rig2-506.md)
to `L = 8`: in the range searched, no equal-`(2,3)` group has two lengths and
no equal pair shares exactly one vertex.

### 4.3 Primitive-necklace censuses

One representative per rotation class of every primitive binary word of
length `<= maxlen`, grouped by exact normalized degree-`2,3` signature;
complete only for the stated bounds.

| `L` | `maxlen` | words | equal groups | pairs | unequal pairs | both simple | one simple | shared-one |
|---|---|---|---|---|---|---|---|---|
| 8 | 14 | 2538 | 4 | 4 | 0 | 0 | 0 | 0 |
| 8 | 16 | 8800 | 54 | 54 | 0 | 0 | 0 | 0 |
| 9 | 14 | 2538 | 2 | 2 | 0 | 0 | 0 | 0 |

These are new rows in the census series (`L = 5, 6, 7` are imported audited or
recorded in R-O1R2); they are finite evidence only.

## 5. Verifier

`python3 docs/research/verify_506_x10_o1_petals.py` (`111` exact checks;
exact integers and tuples; the check total is pinned and asserted at the
end; every block failure is fatal):

* `[A]` arithmetic of the setting: the vertex counts `2^{L-1}` at `L = 5..9`,
  the mask boundary `64` for `K = 6` and `128` for `K = 7`, and the exact
  popcounts of the pinned 128-bit masks;
* `[B]` the boundary theorem: over the alphabet `{0,1,2,3}`, every simple
  circular word of length `L = 5, 6, 7`, grouped by exact normalized
  degree-`2,3` signature, has no shared-one pair; the simple-word and group
  counts are pinned;
* `[C]` the short-petal proof step: for `L = 5, 6` and all primitive binary
  words of length `p <= L-1`, two words **of the same length** sharing a
  window of length `L-1` are rotations of each other (the period argument),
  with the pair count pinned [Audit repair R-O1PE-3 (2026-12-22): without the
  equal-length restriction the sentence is false -- at `L = 6` the primitive
  words `0011` and `001101` share the windows `00110` and `10011` and are not
  rotations -- and the verifier always skips unequal lengths; the period
  argument is applied only after length rigidity gives `p = q`.];
* `[D]` the primitive censuses of Sec. 4.3 recomputed exactly;
* `[E]` the `B(2,7)` cross-check: own Python enumeration of the simple cycles
  of `B(2,7)` to length `16`, the per-length table, and the exact group data
  `6` groups / `6` pairs / `0` mixed / `0` shared-one, matching the searcher's
  cap-15 row; the cap-24 summary is pinned as data;
* `[F]` the two-petal arithmetic: the necklace count `N(m,1) = 1` and the
  Euler-fibre quotient `Q = binom(m+1,m)/(m+1) = 1` for `1 <= m <= 8`; on an
  explicit equal-`(2,3)` pair of `B(2,4)` at `L = 5` sharing `k >= 2`
  vertices, the two-petal word `S = C Y` is triple-balanced against `C` at
  every triple and shares `k >= 2` [Audit repair R-O1PE-4 (2026-12-22): the
  bullet said `B(2,5)` (the block uses `db_cycles(4, ...)`, i.e. `B(2,4)`) and
  claimed a fibre check that the packet verifier does not perform; the
  independent audit verifier checks `F >= 2` with explicit bounded witnesses
  and checks the necklace construction at `(m,m2) = (2,2)`.];
* `[G]` semantic mutations: a mutated census field, a mutated per-length
  count, a mutated mask popcount, a mutated group count and a truncated mask
  are each rejected by the assertion that accepts the true datum.

The verifier checks no analytical proof; its exhaustive statements are
complete only for the stated bounds.

## Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock (leaf
O1, `X7'` on the dense-intermediate regime `R3`, gap-map entry `E10`;
estimator knows neither `h` nor `B`; `N_A <= C N*` uniformly in `B >= L`,
`0 < delta <= 1/8`; worst-case `O(nL)`): for `TB = PB1 \ A3*`, exhibit a `TB`
truth in `C_506` with every membership side condition, or prove `TB cap C_506`
empty; alternatively, on the two-petal front, prove the two-petal part of
`TB` empty (via length rigidity or another exact argument) or exhibit a
two-petal `TB` truth; then state exactly what is proved and what remains.

**Result.** `TB cap C_506` is **neither shown empty nor nonempty**; no `TB`
truth is exhibited. On the two-petal front, two new cases of the shared-one
exclusion are proved: no equal-`(2,3)` simple-cycle pair sharing exactly one
vertex has `min(|C|,|Y|) <= L-1` (Theorem 3.1), and none has
`|C| = |Y| = L` (Theorem 3.2). Consequently every two-petal `TB` truth would
have `min(m,m2) = 1`, exactly one shared vertex, and petals with
`|C|, |Y| >= L`, not both `L` (Theorem 4.1); conditionally on the full
shared-one exclusion and triple balance -- in particular at `L = 400`, where
`TB` is exactly the triple-balanced case, or with equal petal lengths -- no
two-petal `TB` truth exists (Corollary 4.2 as repaired R-O1PE-1). The
remaining shared-one range `p, q >= L` is **OPEN**, as are length rigidity at
`L >= 5` and the `TB` cap. New exact computation: at `L = 8` the corrected
`B(2,7)` search over cycle lengths `<= 25` covers `938076` simple cycles with
`257` equal groups and `287` pairs, `0` mixed-length groups and `0`
shared-one pairs (cross-checked in Python at lengths `<= 16`); the primitive
censuses at `L = 8` (`maxlen 16`) and `L = 9` (`maxlen 14`) have no
unequal-length pair with a simple member and no shared-one pair. The audited
searcher's `uint64` mask is exact only for `K <= 6`; the `L = 8` run uses a
widened copy.

**Epistemic class.** New analytical proofs (Theorems 3.1, 3.2, 4.1,
Corollary 4.2; Theorem 4.1(3) and Corollary 4.2 as narrowed by R-O1PE-1)
modulo the audited imports of Sec. 1.2; exact finite
computations (`verify_506_x10_o1_petals.py` and the corrected Go searcher,
complete only for the stated bounds); explicitly labelled open remainders
(shared-one exclusion at `p, q >= L`, length rigidity, `TB cap C_506`,
`r0 <= L-1`, `J* = TB`). Not an audit, not a Lean result; nothing is
upgraded.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; oriented uniform-start reads of common length `L`; `N*`
knows `B` but not `h`; the audited imports at their stated scopes; fixed
`Q <= 1021` with `C = 2^4149`.

**Evidence.** Proofs in Secs. 2-3; exact computations in Sec. 4 by
[verify_506_x10_o1_petals_search.go](verify_506_x10_o1_petals_search.go) and
the Python cross-check and censuses of
[verify_506_x10_o1_petals.py](verify_506_x10_o1_petals.py) (pinned totals,
fatal blocks, semantic mutations, no floating point).

**Failed approaches.** (i) Extending the `B(2,7)` search to cycle lengths
`<= 29`: the run was killed by `SIGKILL` (resource), not retried. (ii)
Using the audited searcher unchanged at `K = 7`: its `uint64` mask truncates
and admits repeated vertices, so the output is not a simple-cycle
enumeration; replaced by the widened copy. (iii) Proving the shared-one
exclusion from the agreement-profile triple counts: the bound
`q' <= 1 + (q-1) C(m-1,3)` is immediate and yields no exclusion (recorded in
[x10-o1-rig2-506.md](x10-o1-rig2-506.md) Sec. 3.2, R-O1R2-2; not retried).
(iv) The general-degree vertex circulation argument for `r0 <= L-1` is
invalid (R-O1P-1) and is not used.

**Recommended next packet.** (a) The shared-one exclusion in the remaining range
`p, q >= L`: use the branching bigram of the functional-continuation lemma
with the exact continuation counts `p' m`, `q' m`, or the equal-length trade
structure (a nonzero difference with zero `2,3` marginals has Fourier
support of weight at least four, so the minimal trade involves four
coordinates). (b) An independent audit of this note. (c) The
`TB` cap itself: any of the recorded routes needs the shared-one exclusion,
length rigidity or a new non-marginal arm.

**Branch and commit.** `research/506-s50-o1petals-20261222`, based on
`origin/optimal-noisy` at `ddce6217`; this note, its verifiers and the O1
gap-map update are committed on it (signed).

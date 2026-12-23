# The two-petal TB part at `p,q >= L`: forced long petals, the shared-one/length-rigidity boundary, and the exact remaining witness shape (#506, milestone 2, leaf O1, gap-map entry E10)

Status: **research note; small new reductions proved here modulo the audited
imports named below; exact finite checks; no Lean; no manuscript change; not
independently audited.** Session 50, 2026-12-23, branch
`research/506-s50-o1sharelen-20261223`, based on `origin/optimal-noisy` at
`6ac6b249`. Exactly `epsilon = 1/20` symmetric substitution; no other noise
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

Inputs consulted on `origin/optimal-noisy`: the O1 and E10 entries of
[m2-gap-map-506.md](m2-gap-map-506.md) with all `AUDIT-STATUS` paragraphs;
[x10-o1-r06-506.md](x10-o1-r06-506.md) with
[x10-o1-r06-506-review.md](x10-o1-r06-506-review.md) (R-O1R6-1..6);
[x10-o1-rig-506.md](x10-o1-rig-506.md) with
[x10-o1-rig-506-review.md](x10-o1-rig-506-review.md) (R-O1R-1..6);
[x10-o1-share-506.md](x10-o1-share-506.md) with
[x10-o1-share-506-review.md](x10-o1-share-506-review.md) (R-S1..8);
[x10-o1-fibre-506.md](x10-o1-fibre-506.md) with
[x10-o1-fibre-506-review.md](x10-o1-fibre-506-review.md) (R-F1..2);
[x10-o1-l5-506.md](x10-o1-l5-506.md) with
[x10-o1-l5-506-review.md](x10-o1-l5-506-review.md) (R-L5-1..4);
[x10-o1-rig2-506.md](x10-o1-rig2-506.md) with
[x10-o1-rig2-506-review.md](x10-o1-rig2-506-review.md) (R-O1R2-1..3);
[x10-o1-pair-506.md](x10-o1-pair-506.md) with
[x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) (R-O1P-1..3);
[x10-o1-lens-506.md](x10-o1-lens-506.md) with
[x10-o1-lens-506-review.md](x10-o1-lens-506-review.md) (R-O1L-1..7);
[x7-o1-r0-506.md](x7-o1-r0-506.md) with
[x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) (R-r0-1..6);
[x7-o1-tb-506.md](x7-o1-tb-506.md) with
[x7-o1-tb-review-506.md](x7-o1-tb-review-506.md) (R-TB1..7);
and [x10-o1-r04-506.md](x10-o1-r04-506.md) with
[x10-o1-r04-506-review.md](x10-o1-r04-506-review.md) (R-O1R4-1..4).
Only repaired forms are used. In particular `r0 <= L-1` is **not** used or
reintroduced (R-O1P-1); `r0 in [4,L]` is used only for triple-balanced
truths (R-TB1); `TB = PB1 \ A3*` is kept.

Companion finite check:
[`verify_506_x10_o1_sharelen.py`](verify_506_x10_o1_sharelen.py) (standard
library only; exact integers and tuples; no floating point in any decision;
the check total is pinned in the script and asserted at the end; every block
failure is fatal; block `[F]` runs semantic mutations). It checks the small
finite reduction claims and boundary examples of this note and no analytical
proof.

Labels: **proved here** (argument below from the Sec. 1 imports),
**imported audited**, **computed exact** (exact bounded computation,
evidence for the finite statement only), **open**, **conjecture**
(labelled), **obstructed** (for the named method only).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | PB1 two-petal form forces both petal lengths `>= L` (`p >= L` by PB1, `q >= L` by length rigidity under `min(p,q) <= L-1`) | **PROVED here** (Lemma 2.2) |
| 2 | The edge-disjoint singleton-fibre two-petal TB part of PB1 is exactly the shared-one equal-`(2,3)` simple-pair configuration with `p,q >= L` and `min(m,m2) = 1` | **PROVED here as a reduction** (Theorem 2.3), modulo the audited imports |
| 3 | Shared-one exclusion at `p,q >= L` would empty that edge-disjoint two-petal TB part | **PROVED here** (Corollary 2.4) |
| 4 | Length rigidity (`|C| = |Y|`) for that part would reduce it to the equal-length case: prime+window gives rotation/exclusion (imported); composite or out-of-window is still open | **PROVED here as a reduction** (Proposition 2.5); not an emptying of the part |
| 5 | Shared-one exclusion at `p,q >= L` | **OPEN**. No counterexample in the audited/recorded searches; no proof |
| 6 | Length rigidity at `p,q >= L` (the whole remaining case of Conjecture 2.3 for PB1 two-petal truths) | **OPEN**. No unequal-length simple-simple equal-`(2,3)` pair is known in any recorded range |
| 7 | `TB cap C_506`; general `r0 <= L-1` (R-O1P-1); shared-edge/non-edge-disjoint two-petal cases; multi-petal TB | **OPEN** (unchanged) |
| 8 | `O1` / Milestone 2 / Lean / manuscript | **OPEN / NOT CLAIMED / NOT DONE / NOT CHANGED** |

The honest summary: neither the shared-one exclusion at `p,q >= L` nor length
rigidity for the two-petal TB part is proved here. The decisive narrowing
that is proved is smaller but exact: in the PB1 two-petal setting the
`p,q >= L` condition is forced (not an extra hypothesis), so the whole
remaining length-rigidity case is exactly the relevant one; and the
edge-disjoint singleton-fibre two-petal TB part is exactly a shared-one
equal-`(2,3)` simple pair with `p,q >= L`, `min(m,m2)=1`. This makes the
witness boundary explicit: a counterexample to the shared-one exclusion in
this part would be two simple cycles of lengths `>= L` sharing exactly one
`(L-1)`-mer vertex, edge-disjoint, with equal normalized degree-2 and
degree-3 marginals, whose `m 1_C + m2 1_Y` lift has singleton fibre; no such
object is known. O1 stays OPEN.

## 1. Setting and imports

### 1.1 Benchmark and notation

Exactly as in [x10-o1-r06-506.md](x10-o1-r06-506.md) Sec. 1.1 and
[x10-o1-share-506.md](x10-o1-share-506.md) Sec. 1.1: `epsilon = 1/20`,
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`, `lambda = 14/15`,
`alpha = 59/56`; `C_506` the primitive circular DNA truths of length
`h >= L >= 2` with singleton own-length `L`-spectrum fibre; `n` iid
uniform-start oriented length-`L` reads; the estimator sees `n, L, delta`
and the reads, never `h` or `B`. For a circular word `X` of length `N` and
offsets `A subset [0,L-1]`,
`T_A(X)(phi) = #{x mod N : X_{x+a} = phi(a) for every a in A}`. `PB1`, `TB`,
`A3*`, `r0` are as in the audited O1 chain (R-TB1, R-O1P-1).

A **two-petal form** is `c_S = m 1_C + m2 1_Y` with `m,m2 >= 1` and `C,Y`
distinct simple cycles of the same spectrum graph. The fibre `F(c)` is the
set of circular words whose length-`L` window multiset is `c`; singleton
fibre means `F(c)=1`. Petals are **edge-disjoint** if no length-`L` window
(edge) lies on both cycles.

### 1.2 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| `PB1`/`TB`/`r0` | `TB = PB1 \ A3*`; for triple-balanced truths `r0 in [4,L]`; `r0 <= L-1` is not used as a general theorem (R-O1P-1) | [x7-o1-tb-506.md](x7-o1-tb-506.md) (R-TB1..7); [x10-o1-pair-506.md](x10-o1-pair-506.md) (R-O1P-1) |
| Support equality / balance algebra | for two-petal `S`, `r`-balance gives `T_A(Y) = (|Y|/p) T_A(C)` for every `|A|=r`; degree-2 balance implies degree-1 balance | [x7-o1-r0-506.md](x7-o1-r0-506.md) Lemma 3.1 (R-r0-1..6); [x10-o1-share-506.md](x10-o1-share-506.md) Cor. 3.2 (R-S1..8); [x10-o1-l5-506.md](x10-o1-l5-506.md) Lemma 1.1 (R-L5-1..4) |
| Two-petal singleton-fibre reduction | edge-disjoint two-petal PB1 truth with singleton fibre: petals share a vertex (connected support), `min(m,m2)=1`, and triple balance is equal normalized degree-2,3 marginals of `(C,Y)` | [x10-o1-share-506.md](x10-o1-share-506.md) Thm. 4.3 (R-S3), Lemma 4.1 (R-S1) |
| `k>=2` shared vertices | edge-disjoint `C,Y` sharing `k>=2` vertices: `F(m 1_C + m2 1_Y) >= 2` for all `m,m2>=1` | [x10-o1-fibre-506.md](x10-o1-fibre-506.md) Thm. 2.1 (R-F1..2) |
| Length rigidity (short) | simple cycles, equal normalized degree-2 marginals: `min(p,q) <= L-1 => p=q` | [x10-o1-rig-506.md](x10-o1-rig-506.md) Thm. 2.1 (R-O1R-1..6) |
| Length rigidity `L=3,4` | every equal-`(2,3)` simple-cycle pair has `p=q` | [x10-o1-rig-506.md](x10-o1-rig-506.md) Thm. 2.2 (R-O1R-3) |
| Equal-length prime rotation | prime `p`, equal degree-2,3 marginals, same length `p`, `L>=2p/3+1` => rotation; hence triple-balanced equal-length prime two-petal shared-one truth is not in PB1 | [x10-o1-r04-506.md](x10-o1-r04-506.md) Thm. 2.1, Cor. 2.2-2.3 (R-O1R4-1..4) |
| Shared-one exclusion | no equal-`(2,3)` simple pair shares exactly one vertex (open in general; proved at `L=3,4`) | [x10-o1-share-506.md](x10-o1-share-506.md) Conj. 5.1 (R-S1..8); [x10-o1-l5-506.md](x10-o1-l5-506.md) Thm. 2.1 (R-L5-1..4) |
| Fine-Wilf shared-one constraint | shared-one simple pair has `p+q-gcd(p,q) >= L` | [x10-o1-lens-506.md](x10-o1-lens-506.md) Lemma 3.1 (R-O1L-1..2) |
| Search boundary | complete `B(2,4), B(2,5)` and extended `B(2,6)`/primitive censuses: no shared-one equal-`(2,3)` pair; no unequal-length simple-simple equal-`(2,3)` pair known | [x10-o1-rig-506.md](x10-o1-rig-506.md) Prop. 2.6; [x10-o1-share-506.md](x10-o1-share-506.md) Sec. 6.2; [x10-o1-rig2-506.md](x10-o1-rig2-506.md) Sec. 2.4-2.5 (R-O1R2-1..3) |

No import is used outside its audited scope.

## 2. The forced-long-petal reduction

### 2.1 The target object

The "two-petal TB part" addressed here is the edge-disjoint two-petal
subcase of `TB`: a truth `S in TB = PB1 \ A3*` whose window multiset has a
two-petal form `c_S = m 1_C + m2 1_Y` with `C,Y` distinct simple cycles,
edge-disjoint, and `F(c_S)=1` (the latter is part of `S in C_506`). This is
the same object isolated by [x10-o1-share-506.md](x10-o1-share-506.md)
Theorem 4.3 and used by the O1 two-petal route; it is not claimed to cover
non-edge-disjoint two-petal forms or multi-petal TB truths.

**Lemma 2.1 (imported audited reduction).** Let `S in TB` have edge-disjoint
two-petal form `c_S = m 1_C + m2 1_Y` with `F(c_S)=1`. Then `C` and `Y` share
exactly one vertex, `min(m,m2)=1`, and `C,Y` have equal normalized degree-2
and degree-3 marginals.

*Proof.* Connectivity of the support of a single circular word gives at least
one shared vertex. Repaired Lemma 4.1 of
[x10-o1-share-506.md](x10-o1-share-506.md) gives `F >= N(m,m2)` for
edge-disjoint petals sharing a vertex, hence `F=1` forces `min(m,m2)=1`
(Theorem 4.3(1) there). The fibre bound
[x10-o1-fibre-506.md](x10-o1-fibre-506.md) Theorem 2.1 gives `F>=2` for
edge-disjoint petals sharing `k>=2` vertices, so `F=1` forces `k=1`. Triple
balance of `S` gives equal normalized degree-2,3 marginals of `(C,Y)` by the
balance algebra (Theorem 4.3(2) of the share note; Lemma 1.1 of the L5 note).
`[]`

### 2.2 Both petals are forced long

**Lemma 2.2 (proved here).** Let `S in PB1` have two-petal form
`c_S = m 1_C + m2 1_Y` with `C,Y` distinct simple cycles and `p = |C| >= L`
the varying-cycle length (the PB1 condition). If `S` is pair-balanced against
`C` (in particular if `S in TB`), then `q = |Y| >= L`.

*Proof.* Pair balance gives equal normalized degree-2 marginals, hence equal
normalized degree-1 marginals by summing one coordinate:
`T_0(Y) = (q/p) T_0(C)` (Sec. 1.2 imports). Assume for contradiction that
`q <= L-1`. Then `min(p,q) = q <= L-1`, and Theorem 2.1 of
[x10-o1-rig-506.md](x10-o1-rig-506.md) (imported audited, R-O1R-1..6)
applies to the simple pair `(C,Y)` with equal normalized degree-2 marginals:
it gives `p = q`. But `p >= L` while `q <= L-1`, contradiction. Therefore
`q >= L`. `[]`

**Remark 2.2a.** The Fine-Wilf condition `p+q-gcd(p,q) >= L` of
[x10-o1-lens-506.md](x10-o1-lens-506.md) Lemma 3.1 is automatic when
`p,q >= L` (`p+q-gcd(p,q) >= max(p,q) >= L`), so it gives no further
restriction in this forced-long regime. The nontrivial content of Lemma 2.2
is that the short-cycle length-rigidity theorem already excludes the
`q <= L-1` side completely.

### 2.3 The exact reduction

**Theorem 2.3 (proved here as a reduction).** A PB1 truth
`S = C^m W in TB` with edge-disjoint two-petal form `c_S = m 1_C + m2 1_Y`
and singleton fibre (`F(c_S)=1`) satisfies (1)-(5) below; conversely, any
configuration satisfying (1)-(5) is pair- and triple-balanced as a two-petal
form, and its membership in the named benchmark subpart is exactly the
remaining `C_506 cap PB1 cap R3` condition (primitive, singleton own-length
`L`-spectrum fibre, PB1/R3 arithmetic).

1. `C,Y` are distinct simple cycles, edge-disjoint, sharing exactly one
   vertex;
2. `p = |C| >= L` and `q = |Y| >= L`;
3. `min(m,m2)=1`;
4. `T_A(Y) = (q/p) T_A(C)` for every offset set `A` with `|A| in {2,3}`
   (equal normalized degree-2,3 marginals);
5. `F(c_S)=1` (singleton fibre, part of `C_506`).

*Proof.* Forward direction: (1),(3),(4) are Lemma 2.1; (2) is Lemma 2.2
together with the PB1 condition `p>=L`; (5) is `S in C_506`. Converse: (4)
is exactly triple balance in the two-petal algebra (Sec. 1.2); (5) and the
primitive/own-length-fibre/PB1/R3 conditions are the remaining benchmark
membership conditions, not consequences of (1)-(4) alone. `[]`

This is a reduction/characterization of the named subpart, not a proof that
it is empty. (Repair R-O1SLN-1, 2026-12-23: narrowed the converse wording so
the "exactly" claim cannot be read as asserting full `C_506/PB1/R3` membership
from (1)-(5) alone; the forward/converse content is unchanged.)

## 3. What would empty this part, and what would not

**Corollary 2.4 (proved here).** Assume the shared-one exclusion at
`p,q >= L`: there is no pair of distinct simple cycles `C,Y` with
`p,q >= L`, `gcd(p,q)>1`, equal normalized degree-2,3 marginals, and exactly
one shared vertex. Then the edge-disjoint singleton-fibre two-petal part of
`TB` is empty.

*Proof.* By Theorem 2.3 any member gives such a pair (the `gcd(p,q)>1`
condition is automatic for equal degree-1 marginals on primitive/simple
lengths `>=2`, as recorded in [x10-o1-share-506.md](x10-o1-share-506.md)
Conjecture 5.1 and [x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) Sec. 2.1).
The assumption rules it out. `[]`

**Proposition 2.5 (proved here as a reduction; not an emptying).** Assume
length rigidity for the relevant part: every equal-`(2,3)` simple pair
arising from Theorem 2.3 satisfies `p=q`. Then:

1. if `p` is prime and `L >= 2p/3 + 1`, the pair is a rotation by
   [x10-o1-r04-506.md](x10-o1-r04-506.md) Theorem 2.1/Corollary 2.2, which
   contradicts distinctness of the two cycles (a rotation of a simple cycle
   is the same cycle);
2. if `p=q` is composite, or if `p=q` but the window condition
   `L >= 2p/3 + 1` is not available, the rotation conclusion is not proved
   here and the part is not emptied by length rigidity alone
   (Remark 2.4 of [x10-o1-r04-506.md](x10-o1-r04-506.md)).

In particular, length rigidity alone does not by itself empty the whole
edge-disjoint two-petal TB part; it reduces it to the equal-length case,
which is closed only under the additional prime+window hypothesis.

*Proof.* (1) is exactly Corollaries 2.2-2.3 of
[x10-o1-r04-506.md](x10-o1-r04-506.md) (R-O1R4-1..4): equal degree-2,3
marginals at the same prime length under the window condition force a
rotation. A two-petal form requires distinct cycles, so this is impossible.
(2) records the audited boundary: the prime proof does not extend to
composite `p`, and the window condition is an assumption. `[]`

**Remark 3.1 (what "empties the two-petal TB part" means here).** Corollary
2.4 empties the edge-disjoint singleton-fibre two-petal subpart. It does not
empty non-edge-disjoint two-petal forms, multi-petal TB truths, or `TB` as a
whole. The shared-edge `r=1` residual is a separate case: the Euler-fibre
quotient can be `1` when `min(m,m2)=1`
([x10-o1-rig-506.md](x10-o1-rig-506.md) Thm. 3.2, Cor. 3.3), so the fibre
argument used here does not apply.

## 4. Obstruction / witness boundary

Neither target is proved.

### 4.1 Shared-one exclusion at `p,q >= L` (open)

The shared-one exclusion (Conj. 5.1 of the share note) is open at `L >= 5`.
Restricting to `p,q >= L` does not simplify the known obstruction: the
Fine-Wilf condition is automatic (Remark 2.2a), and the degree-3 information
beyond support containment identified in the share note remains the missing
ingredient. The audited/recorded searches find no counterexample:

| source | range | equal-`(2,3)` pairs | shared-one among them |
|---|---:|---:|---:|
| share note Sec. 6.2 | complete `B(2,5)`, `L=6` | 29384 | 0 |
| share note Sec. 6.2-6.3 | `L=5..10` partial ranges | see tables | 0 |
| rig2 note Sec. 2.5/3.4 | `B(2,6)`, `L=7`, lengths `<=38` | 1,535,363 | 0 |
| lens note Sec. 3.5 | primitive binary necklaces, `L=5`, lengths `<=16` | 4032 | 0 |

These are finite evidence only (complete only where stated). A witness for
this part would be an explicit equal-`(2,3)` simple pair with `p,q>=L`,
one shared vertex, edge-disjoint, singleton fibre of `m 1_C + m2 1_Y`.

### 4.2 Length rigidity for the two-petal TB part (open)

Length rigidity (Conj. 2.3 of the rig note) is open for `L>=5`. Lemma 2.2
shows this is not a side case for PB1: it is exactly the whole remaining
case. The obstruction is the one recorded by rig/rig2: degree-2 marginals do
not determine length for non-simple primitive words (rig Prop. 2.5 gives
unequal-length degree-2 groups), while the simple-cycle vertex-distinctness
constraint has not been turned into a length proof. The rig2 functional-
continuation lemma (Lemma 2.1 there) gives a sufficient condition
(no branching => `p=q`) but not a proof that branching is impossible.

Recorded boundary examples (all imported audited/computed exact): the rig
note Prop. 2.5 has unequal-length degree-2 equal pairs but their members
are not both simple; the lens note has 38 unequal-length equal-`(2,3)`
pairs at `L=5` up to length 16, all with `q=2p` and none with two simple
members (`min(p,q)<=L-1` would force `p=q` for simple members anyway, and
all these have `p>=6>=L`). No unequal-length simple-simple equal-`(2,3)`
pair is known.

A witness against length rigidity in this part would be an edge-disjoint
shared-one equal-`(2,3)` simple pair with `p!=q`, `p,q>=L`, and singleton
fibre. No such witness is known.

### 4.3 Why this does not empty `TB`

Even if Corollary 2.4's hypothesis were proved, it would remove only the
edge-disjoint singleton-fibre two-petal subpart. The remaining TB surface is
unchanged: non-edge-disjoint two-petal configurations (where the fibre/necklace
argument used here does not apply), multi-petal TB truths, the shared-edge
`r=1` quotient-one residual, the `r0`-separation/`TB cap C_506` question,
and the general O1 residual. Also `r0 <= L-1` is not reproved (R-O1P-1).

## 5. Consequence for O1

This note does not close O1 and does not add a selector branch. It sharpens
the two-petal boundary:

- The `p,q >= L` regime is forced for PB1 two-petal truths (Lemma 2.2), so
  future length-rigidity work cannot avoid it.
- The edge-disjoint singleton-fibre two-petal TB part is exactly a
  shared-one equal-`(2,3)` long-petal pair (Theorem 2.3).
- Shared-one exclusion at `p,q >= L` would empty that subpart (Corollary
  2.4); length rigidity would only reduce it to the equal-length case, with
  the prime+window subcase already excluded and the composite/out-of-window
  subcase still open (Proposition 2.5).

No label is upgraded. `TB cap C_506` remains open, `r0 <= L-1` remains open
(R-O1P-1), shared-one exclusion remains open, length rigidity remains open,
and `O1` remains **OPEN** on `Res400`.

## Ledger

| Field | Value |
|---|---|
| Question | Prove the shared-one exclusion at `p,q >= L`, or prove length rigidity, for the two-petal TB part (whichever is the smallest decisive step that empties that part or sharply narrows it); if neither is provable now, give the exact obstruction/witness boundary. |
| Result | Neither proved. Proved reductions: for a PB1 two-petal truth, `p>=L` and pair-balance force `q>=L` (Lemma 2.2), so `p,q>=L` is the whole remaining case. The edge-disjoint singleton-fibre two-petal TB part is exactly a shared-one equal-`(2,3)` simple pair with `p,q>=L` and `min(m,m2)=1` (Theorem 2.3). Shared-one exclusion at `p,q>=L` would empty that subpart (Corollary 2.4). Length rigidity would reduce it to the equal-length case; prime+window is excluded by imported rotation, but composite/out-of-window remains open (Proposition 2.5). |
| Epistemic class | New small reductions/proofs here modulo audited imports; exact finite boundary checks by verifier; no closure. |
| Assumptions | #506 scope lock; exactly `epsilon=1/20`; audited imports at stated scopes; R-O1P-1/R-TB1/R-S*/R-F*/R-O1R* in force. |
| Evidence | `docs/research/verify_506_x10_o1_sharelen.py` (pinned total, fatal blocks, semantic mutations) checks the finite reduction/boundary claims; analytical reductions in Secs. 2-3. |
| Failed approaches / not proved | Did not prove shared-one exclusion at `p,q>=L` (degree-3 support-containment obstruction remains). Did not prove length rigidity at `p,q>=L`. Did not empty non-edge-disjoint or multi-petal TB parts. Did not prove `TB cap C_506` empty/nonempty. |
| Recommended next packet | (a) Independent audit of this note/verifier. (b) A genuine degree-3 shared-one exclusion argument (or an explicit witness) in the long-petal regime `p,q>=L`, since it would empty the edge-disjoint singleton-fibre two-petal TB subpart. (c) Length rigidity for simple equal-`(2,3)` pairs at `p,q>=L` using simplicity/vertex-distinctness beyond the no-branching sufficient condition. |
| Branch / commit | `research/506-s50-o1sharelen-20261223` / (this commit) |

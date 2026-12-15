# A stronger obstruction for the sparse coarse stage in part (iv): arbitrary candidate generation with per-candidate full-scan inversion is exponential in L (#506, milestone 2, leaf O1 part (iv))

Status: **research note; new proofs here modulo the audited imports named
below; no Lean; no manuscript change; not independently audited.**
Session 50, 2026-12-15, branch `research/506-s50-x7sparse-20261215`, based
on `origin/optimal-noisy` at `8142e481`.
Exactly `epsilon = 1/20` symmetric substitution; no other noise rate.
Milestone 2 is **not** claimed and no general lower bound is proved.
It addresses gap-map leaf O1 part (iv)
([m2-gap-map-506.md](m2-gap-map-506.md) Sec. O1): the sparse coarse stage
for `not-(D)` truths with the runtime guard `D > n/4`, left open by
[x7-balance-506.md](x7-balance-506.md) Sec. 5 (Proposition 5.1: direct
per-candidate inversion on the observed-window candidate set costs
`>= (2L-1) n1 L` on the ring family).

**Question (as posed).** Give an `O(nL)` coarse stage for part (iv) that
avoids per-candidate sparse inversion (single shared pass answering every
candidate from a compressed count structure, or a pruning rule leaving
`O(1)` candidates before inversion), with `(P-complete)` and `(P-sound)`
on the part-(iv) truths with exact constants; or prove an obstruction for
a stated class of coarse stages stronger than the per-candidate one on
record, with an explicit family.

**Result (second alternative).** Theorem 2.1 below obstructs the class
`S` of coarse stages that implement the audited monotone interface
(support `A` plus frequencies `z` on the training split) by evaluating
each candidate frequency as an exact full-scan sum over all training
reads — with **arbitrary** candidate generation (any data-dependent
candidate list, even containing exactly `A`; even with unbounded
generation work). On the explicit family `S = B B G^{L-1}` (`B` a binary
de Bruijn cyclic word), every `S`-stage meeting the interface at `u = 7`
costs `>= s * n1 * L` elementary factor multiplications with probability
`>= 127/128 >= 99/100`, where `s = p + 2L - 2`, `p = 2^{l'} >= K/3`.
The ratio to `nL` is `>= K/9 >= L (21/20)^{L/2}/9`: exponential in `L`,
against Proposition 5.1's linear `(2L-1)/3` on the ring family with the
candidate set fixed to the observed windows. Sec. 3 records, precisely,
where the two suggested escapes stand: shared-structure evaluation is
**outside** class `S` and is not obstructed (the natural shared passes
are costed and fail for their own reasons); pruning to `O(1)` candidates
before inversion is impossible inside `S` (correctness needs the
candidate list to contain `A`, of size `s`); the level-`l` sketch route
is proved to identify the level-`l` support inside `O(nL)` (Lemma 3.4)
but its completion step to level `L` remains open in general. Part (iv)
outside class `S` stays **OPEN**. O1 as stated stays **OPEN**.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; estimator gets neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion finite check:
[`verify_506_x7_sparse.py`](verify_506_x7_sparse.py) (standard library
only; exact integers and `Fraction`s; no floating point in any decision;
16093 checks). It checks the constants of Sec. 2, the scaled family of
Sec. 2.2, the truncation tails of Sec. 3.2, and the sketch-guard
arithmetic of Sec. 3.3; it does not check any analytical proof.

Labels: **proved here** (argument below from the Sec. 1.3 imports),
**imported audited**, **verified finite** (exact bounded computation),
**open**, **obstructed** (for the named class/method only).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Class `S` (arbitrary candidate generation + per-candidate full-scan exact inversion) on part (iv) | **OBSTRUCTED, stronger than Proposition 5.1** (Theorem 2.1): cost `>= s n1 L >= (K/3) n1 L`, probability `>= 127/128`, on the explicit de Bruijn-squared family; ratio to `nL` exponential in `L`. Class strictly larger (any candidate list, generation cost free) and bound exponentially larger (`p` vs `2L-1`). |
| 2 | Pruning to `O(1)` candidates before inversion | **Impossible inside `S`** (correctness forces `C ⊇ A`, `\lvert A\rvert = s` on the family). A pruning statistic that itself determines the support is a different stage (Sec. 3.3, open). |
| 3 | Single shared pass / compressed count structure answering every candidate | **Not obstructed** (outside `S`); **no such evaluator is proved here**. Dense zeta transform `Theta(LD)` and trie DP are costed in Sec. 3.1 and fail there; subset-truncation evaluation is obstructed at the constant input (Sec. 3.2; scope there: all-input evaluators only, no read-model obstruction). |
| 4 | Level-`l` sketch support identification | **PROVED here** (Lemma 3.4) inside `O(nL)` at the `C'` scale; completion to level `L` **OPEN** in general. |
| 5 | Part (iv) in general / leaf O1 | **OPEN** (outside class `S`). No closure claim. |
| 6 | Milestone 2 / Lean / manuscript | **NOT CLAIMED / NOT DONE / NOT CHANGED** |

## 1. Setting, interface, imports

### 1.1 Benchmark and part (iv)

Exactly as in [x7-balance-506.md](x7-balance-506.md) Sec. 1.1 (source
facts): `epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`lambda = 14/15`, `alpha = 59/56`; `C_506` the primitive circular DNA
truths of length `h >= L >= 2` with singleton own-length `L`-spectrum
fibre; `n` iid uniform-start oriented length-`L` reads; the estimator
sees `n, L, delta` and the reads, never `h` or `B`. Regimes
`K = ceil(L sqrt(V^L))`, `K4 = max(64K, ceil((D K L)^{1/4}))`,
`V = 3307/3136`, `D = 4^L`, `R3 = {K <= h < K4}`, `c_B = 1/52500`.
On `R3`, `not-(D)` iff `h^4 < L 4^L`.

Part (iv) (as in [x7-tail-506.md](x7-tail-506.md) Sec. 5 and
[x7-balance-506.md](x7-balance-506.md) Sec. 5): truths in `R3` failing
`(D)`, at read counts `n >= N_7(B,L,u)` where the dense-stage runtime
guard `D <= n/4` fails, i.e. `n < 4D = 4^{L+1}`; there the dense stage's
`Theta(LD)` transform exceeds the `O(nL)` budget. The extended tag-0
branch of [x7-residual-506.md](x7-residual-506.md) /
[x7-multi-506.md](x7-multi-506.md) is promise-certified only under the
guard replacement `D <= n/4`; part (iv) is the complementary range.

### 1.2 The coarse-stage interface

The audited downstream (monotone chain + fine arms) consumes from the
coarse stage, on the training split `n1 = floor(n/2)`:

* exact rational estimates `z_w` with `|z_w - p(w)| < u` for **all**
  length-`L` words `w`, where `p(w) = c(w)/h`, `u = 1/(64U)`, `U` the
  stage ceiling (largest integer with `C U^4 u <= nL` for the branch
  constant `C`, searched on `[0, n+L+1]`);
* the support `A = {w : z_w > 2u}`, which equals the true support on
  the good event `E` (probability `>= 1 - 2^{-u-7}` at scale);

see [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
Sec. 2 (audited). The estimator's ceiling satisfies `U >= B >= h` at
`n >= N_7(B,L,u) = ceil(C_eff B^4 u/L)` (audited absorption). Cost
accounting is the audited one: each exact-rational factor multiplication
in `prod_i M(w_i, Y_i)` (with `M^{-1}(a,a) = 59/56`,
`M^{-1}(a,b) = -1/56`, never `0`) is one elementary operation; cf.
[x7-q3-506.md](x7-q3-506.md) Sec. 2 (work paragraph) and
[x7-balance-506.md](x7-balance-506.md) Proposition 5.1(iii).

### 1.3 Imports (each at its audited stated scope)

| Import | Statement used | Source |
|---|---|---|
| Dense coarse interface | Sec. 1.2 above: estimates, support threshold, event `E` form; `U >= B >= h` at scale; `n1 >= n/3` | [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) Secs. 1-2 (audited), [x7-residual-506.md](x7-residual-506.md) Sec. 4.1 (audited) |
| Extended branch constants | `C' = 1252698796`, `C_eff = max(C_Q(Q), C')`, `C_Q(2) = 626502316 < C'`; `N_7 = ceil(C_eff B^4 u/L)`; scheduling tag 0, `Q <= 1021`, `C = 2^4149` unchanged | [x7-q3-506.md](x7-q3-506.md) Secs. 3-5, [x7-balance-506.md](x7-balance-506.md) Sec. 1.2 (both audited) |
| Part-(iv) per-candidate obstruction | Direct summation over `Cobs` (distinct observed training windows) costs `>= (2L-1) n1 L` w.p. `>= 99/100` on the ring family; `Q`-scale scope (R2): part-(iv) range at `n >= N_7` needs `N_7 < 4D` | [x7-balance-506.md](x7-balance-506.md) Prop. 5.1 + audit Sec. 2 R2 (audited PASS with R1-R3) |
| Rooted count | Linear Euler circuits starting with a fixed multiplicity-1 edge are in bijection with rotation classes in the fibre | [x7-q3-506.md](x7-q3-506.md) Lemma 7.2 (audited) |
| Count-one primitivity | A multiplicity-1 window excludes a proper-power period | proved inline in Sec. 2.2 (same argument as audited RA6 of [x7-tail-506.md](x7-tail-506.md)) |

No import is used outside its audited scope. In particular the dense
stage itself (guard `D <= n/4`, `Theta(LD)` tensor inversion) is used
only as the interface definition of Sec. 1.2.

## 2. The obstruction for class `S`

### 2.1 The class

**Definition (class `S`; per-candidate full-scan evaluation).** A
deterministic coarse stage is in `S` if, on training reads
`Y_1, ..., Y_{n1}` (`n1 = floor(n/2)`), length `L`, exponent `u`:

1. it computes an arbitrary finite candidate list `C` of length-`L`
   words as **any** function of the input (generation work unrestricted:
   included are `Cobs`, any pruned/filtered list, any sketch-completed
   list, and even the oracle list `A` itself);
2. for each `w in C` it computes the exact inverted frequency
   `z_w = (1/n1) sum_j prod_{i=1}^L M^{-1}(w_i, Y_{j,i})` by evaluating
   all `L` factors for every training read;
3. it outputs `Ahat = {w in C : z_w > 2/(64U)}` and `z|_C` (words
   outside `C` carry implicit frequency `0`).

A stage in `S` **meets the interface** on a truth `S` at read count `n`
if with probability `>= 1 - 2^{-u}` over the reads (the `(P-complete)`
rate at exponent `u`) it outputs `Ahat = A` (true support) and
`|z_w - p(w)| < 1/(64U)` for `w in C` — the output Sec. 1.2 requires.
[Proposition 5.1 is the special case `C = Cobs` with this evaluation.]
The class `S` is strictly larger: candidate generation is unconstrained,
and the evaluation cost `|C| * n1 * L` is charged for every list,
including the best possible `C = A`.

### 2.2 The explicit family

For `L >= 400` let `K = ceil(L sqrt(V^L))`, let `l'` be the least
integer `>= 1` with `2^{l'+1} >= K - L + 1`, `p = 2^{l'}`, and let `B`
be a cyclic binary word of length `p` over `{A, C}` in which every
binary word of length `l'` occurs exactly once cyclically (a binary de
Bruijn cycle of order `l'`). Existence: the binary de Bruijn graph of
order `l'` (vertices `(l'-1)`-mers, edges `l'`-mers) is balanced
(indegree = outdegree `= 2`) and weakly connected, hence has an Euler
circuit (classical theorem; Hierholzer's algorithm constructs one —
standard mathematics, verified finite in the verifier for the scaled
cases). Set

```
S_L = B B G^{L-1}   (cyclic concatenation),   h = 2p + L - 1.
```

**Lemma 2.1 (family properties; proved here modulo the classical Euler
fact; verified finite on scaled analogues, verifier [B]).** For every
`L >= 400`:

1. `l' <= L - 1`, and `K <= h < 2K` (in fact `h < 2K - L + 1 < 64K`);
2. `S_L` is primitive with singleton own-length `L`-spectrum fibre,
   i.e. `S_L in C_506`;
3. the distinct length-`L` windows are exactly: the `p` windows of
   `B^infty` (each occurring twice if its cyclic start `x <= p - L`,
   once otherwise) and `2L - 2` junction windows containing `G`, each
   once. Hence `s := |A| = p + 2L - 2 >= p`;
4. `S_L in R3` with `not-(D)` (`h^4 < L 4^L`), and at the `C'` scale
   with `u = 7` the part-(iv) range
   `N_7(h,L,7) <= n < 4^{L+1}` is nonempty. At a general fixed `Q`
   (with `C_eff = max(C_Q(Q), C')`) the range is nonempty for all
   `L` above an explicit `Q`-threshold.

*Proof.* (1) `l' <= L-1` follows from `2^L >= K - L + 1`: since
`K <= L V^{L/2} + 1`, it suffices that `(2/V^{1/2})^L >= L + 2`.
Now `(2/V^{1/2})^2 = 4/V = 12544/3307 > 361/100` (exact:
`1254400 > 1193827`; verifier [D]), so `2/V^{1/2} > 19/10`, and
`(19/10)^L >= (19/10)^{400} > 3^{200} >= 729 > L + 2` at `L = 400`,
with the ratio `(19/10)(L+2)/(L+3) > 1` giving all `L >= 400`. The
inequalities `2p >= K - L + 1` (definition of `l'`) and
`p < K - L + 1` (minimality; if `l' = 1` use `K - L + 1 > 2`) give
`K <= h = 2p + L - 1 < 2K - L + 1 < 64K <= K4`. Verifier [A] checks
`l'(400) = 23`, `p = 8388608`, `h = 16777615`, `K(400) = 16356417`.

(3) Windows of `B^infty`: a length-`L` window is determined by its
first `l'` letters (`l' <= L` by (1)); the `p` cyclic `l'`-windows of
`B` are distinct, so the `p` length-`L` windows of `B^infty` are
distinct; they contain no `G`. Windows of `S_L` starting in `BB` and
staying inside `BB` are `B^infty` windows; the window at cyclic start
`x in [0,p)` occurs at starts `x` (first `B`, always a `B^infty`
window) and `x + p` (second `B`, a `B^infty` window iff `x + L <= p`,
else a junction window containing `G^{L-1}`-prefix letters); no other
start gives it (starts are covered by the two cases and junction
windows contain `G`). Junction windows: starts `2p - a`,
`a = 1, ..., L-1` (in the last `L-1` positions of the second `B`) have
trailing `G`-count `L - a` (the `B`-letters are `A/C`), distinguishing
them; starts `2p + b`, `b = 0, ..., L-2` (in `W = G^{L-1}`) have leading
`G`-count `L - 1 - b`; the two families differ in first letter (`A/C`
vs `G`); across families and against `B`-windows they are disjoint
(`G`-presence), and within a family the distinguishing count makes
them distinct. Total `p + 2L - 2` distinct windows; multiplicities as
stated. (Same pattern as [x7-balance-506.md](x7-balance-506.md)
Prop. 5.1(i), with the `m = 2` boundary effect replacing `m - occ`.)

(2) Singleton fibre by forced walk. Vertices `(L-1)`-mers:
`B`-vertices `v_x` (`x mod p`), the `B^infty` `(L-1)`-mers, pairwise
distinct (first `l'` letters distinct, `l' <= L-1`) and `G`-free;
junction-internal vertices at starts `2p - L + 2, ..., 2p + L - 2`
(`2L - 3` of them), containing `G`, distinct (same `G`-count
argument), disjoint from `B`-vertices. The `(L-1)`-mer at start
`2p - L + 1` is `v_{p-L+1}` (last `L-1` letters of `B^2`); at start
`0` it is `v_0`. Edges (with multiplicity): **A-arc**
`e_x : v_x -> v_{x+1}` twice for `x = 0, ..., p - L`; **C-arc**
`e_x : v_x -> v_{x+1}` (`x+1 mod p`) once for `x = p-L+1, ..., p-1`;
**light path** from `v_{p-L+1}` to `v_0` through the junction vertices
(`2L - 2` edges, once each). Indegree = outdegree at every vertex
(`v_{p-L+1}`: in `e_{p-L}` twice, out `e_{p-L+1}` + light-first;
`v_0`: in `e_{p-1}` + light-last, out `e_0` twice; A-internal `2 = 2`;
C-internal and junction-internal `1 = 1`). Any Euler circuit traverses
the light path as one contiguous block (internal vertices have
indegree = outdegree `= 1`). The remaining trail from `v_0` to
`v_{p-L+1}` using A twice and C once is forced edge-word by edge-word:
at `v_0` and at each A-internal vertex the only available out-edge
type is the next A-edge; at the first arrival at `v_{p-L+1}` the only
available out-edge in the remaining graph is the first C-edge (A ends
there; the light edge is excluded, the block being removed); along C
each vertex has a unique out-edge type; at the second arrival at
`v_0` only the second A-copy remains, forced to `v_{p-L+1}`. Hence
every Euler circuit is a rotation of `light * A * C * A` (blocks as
edge words), and `S_L` itself traverses `A * C * A * light`. Unique
cyclic circuit: singleton fibre. Primitivity: junction windows have
multiplicity `1`; a proper-power period `d | h`, `d < h`, would give
every window multiplicity divisible by `h/d >= 2`. So
`S_L in C_506`. (Also verified finite by rooted Euler count `= 1`,
Lemma 7.2 import, on scaled analogues; verifier [B].)

(4) `R3` by (1). `not-(D)`: `h < 2K <= 4L V^{L/2}` (using
`L V^{L/2} >= 2`, indeed `>= 11L`), so `h^4 <= 256 L^4 V^{2L}`, and
`h^4 < L 4^L` follows from `(4/V^2)^L > 256 L^3`: at `L = 400`
exact (verifier [A]: `(4/V^2)^{400} > 256 * 400^3`, with
`4/V^2 = 39337984/10936249`); for `L > 400` the ratio
`(4/V^2) (L/(L+1))^3 >= (4/V^2)(400/401)^3 > 1` (exact, verifier [A];
`(L/(L+1))^3` increasing) propagates it. Range at `C'` scale, `u = 7`:
`N_7 = ceil(C' h^4 7/L) <= 7 * 256 * C' L^3 V^{2L} + 1 < 4^{L+1}` iff
`(4/V^2)^L > 3136 C' L^3 + 1/4`: exact at `L = 400` (verifier [A]),
same monotonicity for `L > 400`. General fixed `Q`: replace `C'` by
`C_eff(Q)`; `(4/V^2)^L / L^3 -> infinity` (successive ratio
`-> 4/V^2 > 1`), so a threshold `L_Q` exists; `L_Q <= 400` whenever
`C_eff(Q) <= C'`, e.g. `Q <= 2` (`C_Q(2) < C'`, verifier [A],
`C_Q` increasing by [x7-q3-506.md](x7-q3-506.md) Sec. 3.1 import). `[]`

### 2.3 Main theorem

**Theorem 2.1 (obstruction for class `S`; proved here modulo the
Sec. 1.3 imports and verified finite in verifier [A]/[B]/[E]).** Let
`L >= 400`, `S = S_L` the family of Lemma 2.1, `B := h` (the length
bound), `u = 7`, and `n` with `N_7(h,L,7) <= n < 4^{L+1}` at the `C'`
scale (nonempty by Lemma 2.1(4); general fixed `Q` for `L >= L_Q`).
Let `T` be any coarse stage in class `S` (Sec. 2.1) meeting the
interface on `S` at `n` with probability `>= 1 - 2^{-7}`. Then

```
cost(T) >= s * n1 * L       with probability >= 127/128 >= 99/100
```

over the reads, where `s = p + 2L - 2 >= p >= K/3` and
`n1 = floor(n/2) >= n/3`. Consequently

```
cost(T) / (nL) >= s/3 >= K/9 >= L (21/20)^{L/2} / 9,
```

unbounded exponentially in `L`: no stage in `S` is `O(nL)` uniformly
in `L` on part-(iv) truths. In particular no pruning rule inside `S`
leaves `O(1)` candidates before inversion on this family.

*Proof.* On the interface-success event (`Ahat = A`), `Ahat ⊆ C` forces
`C ⊇ A`, so `|C| >= s` and, evaluation being a full scan with all
factors nonzero, `cost(T) = |C| * n1 * L >= s * n1 * L`. The success
event has probability `>= 1 - 2^{-7} = 127/128 >= 99/100` by the
interface definition at `u = 7`. Bounds: `n1 >= n/3` for `n >= 2`
(imported split); `s >= p >= (K - L + 1)/2 >= K/3` since
`K >= L V^{L/2} >= 11L >= 3L - 3` (`V^{L/2} >= (21/20)^{L/2} >= 1 + L/40
>= 11` by Bernoulli, `L >= 400`); `K >= L (21/20)^{L/2}` from
`V > 21/20`. Verifier [E] checks at `L = 400`: `s = 8389406`,
`s/3 > 10000 * (2L-1)/3`. `[]`

**Comparison with Proposition 5.1 (strengthening, exact).**
Proposition 5.1 charges the single implementation `C = Cobs` (distinct
observed training windows) on the ring family, cost `>= (2L-1) n1 L`,
ratio `(2L-1)/3` — linear in `L`. Theorem 2.1 (i) allows **any**
candidate generation, including `C = A` exactly and unbounded
generation work; (ii) gives cost `>= s n1 L` with `s >= p >= K/3`,
`K = Theta(L V^{L/2})` — exponential in `L`; the ratio
`K/9` vs `(2L-1)/3` at `L = 400` exceeds `10^4` (verifier [E]).
The improvement is driven by the family: `m = 2` repetitions of an
exponentially long block give `s = Theta(h)`, against `s = Theta(L)`
for fixed-length blocks repeated `Theta(K/L)` times. Scope: the
obstruction is for class `S` only. It is not a lower bound for sparse
stages in general (`S` excludes shared-structure evaluation, sketch
statistics, and approximate inversion; see Sec. 3).

*Remark (randomized stages).* The same bound holds for randomized
`S`-stages by conditioning on internal coins (cost is `|C| n1 L` for
every coin outcome on the success event). The audited branch is
deterministic; no generality is lost or gained here.

## 3. The suggested escapes, precisely

### 3.1 Single shared pass / compressed count structure

Outside class `S` by definition (candidates answered from a shared
structure without per-candidate full scans). **No such evaluator is
proved here and none is obstructed in general.** The natural shared
passes, with exact accounting (accounting, not lower bounds):

* *Dense zeta/Tensor transform.* Computing `z_w` for all `4^L` words
  from the noisy histogram costs `Theta(L D)` (`D = 4^L`): the dense
  stage itself, affordable exactly under the guard `D <= n/4` that
  part (iv) violates. At minimal scale `n = N_7` its ratio to `nL` is
  `D/N_7 ~ (4/V^2)^L / poly(L)`, exponential — this is why the guard
  exists.
* *Trie DP.* Insert training reads into a depth-`L` trie (`<= n1 L`
  nodes). Evaluating one candidate by DP over the trie visits every
  node in the worst case (`Theta(n1 L)` per candidate, e.g. reads
  pairwise far apart so no prefix sharing): the same total as class
  `S`. Batching `s` candidates needs per-node aggregates of all
  candidate suffix products; no sublinear-in-`s` batching over the
  trie is known to us (statement of absence, not a lower bound).

So the shared-pass escape, if it exists, needs a structure answering
exact `z_w` for `w in C` in amortized `o(n1 L)` per candidate. None is
constructed here; Sec. 3.2 obstructs one natural family of evaluators.

### 3.2 Subset-truncation evaluators (obstructed in-window)

Write `M^{-1}(a,y) = beta (60 * 1[y=a] - 1)`, `beta = 1/56`, and expand
`prod_i M^{-1}(w_i, Y_i) = beta^L sum_S 60^{|S|} (-1)^{L-|S|} 1[Y
matches w on S]`. A **subset-truncation evaluator** keeps only terms
with `|S| >= L - k + 1` (granting `O(1)` subset-frequency queries from
a shared structure, optimistically).

**Proposition 3.1 (proved here; verified finite [C]/[D]).** On the
constant read multiset (every read `= w`), the `k`-truncated evaluator
has error `(60/56)^L R_k` with `R_k = sum_{j >= k} C(L,j) (-1/60)^j`
(exact identity, verifier [C]). For every `L >= 400` and every
`1 <= k <= L/16`, this error exceeds the interface tolerance
`1/(64U) <= 1/(64K)` (using `U >= h >= K` at scale). Hence accuracy
forces `k > L/16`, i.e. at least `C(L, floor(L/16)) >= 2^{0.31 L}/(L+1)`
subset terms per candidate (`H_2(0.06) >= 0.31`; ingredients exact in
verifier [D]); over the `s` candidates of Theorem 2.1 this exceeds the
`O(nL)` budget at minimal scale `n = N_7(h,L,7)` already at `L = 400`
(exact: `s * C(400,376) > 1000 * N_7 * 400`, verifier [D]) and
asymptotically (exponent `0.31 + log_2(V)/2 = 0.348` vs budget exponent
`2 log_2 V = 0.153` plus polynomial factors; `V^{12} <= 2`, verifier
[D]).

*Proof.* Constant input: every read equals `w`, matches on every `S`;
kept sum `= beta^L sum_{m > L-k} C(L,m) 60^m (-1)^{L-m}`; omitted sum
(substituting `j = L - m`) `= (60/56)^L R_k`. Tolerance: at scale
`U >= B >= h >= K` (Sec. 1.2 import), so `1/(64U) <= 1/(64K)`.
Write `t_j = C(L,j) 60^{-j} > 0`; `R_k = sum_{j>=k} (-1)^j t_j`;
`t_j/t_{j-1} = (L-j+1)/(60j)`.
Case `k = 1`: `R_1 = (59/60)^L - 1`, `|R_1| >= 1 - e^{-L/60} >= 1/2`
(`L >= 42`); error `>= (60/56)^L / 2 >= 1/2 > 1/(64K)`.
Case `2 <= k <= L/61`: `R_k = (59/60)^L - P_{k-1}` with
`P_{k-1} = sum_{j<k} (-1)^j t_j` alternating with increasing terms
(`t_j/t_{j-1} >= 1` for `j <= (L+1)/61`), so
`|P_{k-1}| >= t_{k-1} - t_{k-2} = t_{k-1} (1 - rho')`,
`1 - rho' = (L - 61k + 62)/(L - k + 2) >= 62/(L+2)`, and
`t_{k-1} >= t_1 = L/60`. Hence
`|R_k| >= (L/60)(62/(L+2)) - (59/60)^L >= 1 - e^{-L/60} >= 1/2`
(`62L/(60(L+2)) >= 1` for `L >= 60`); error as before.
Case `L/61 <= k <= L/16`: `t_j` decreasing for `j >= k`
(`t_{j+1}/t_j <= 1` iff `j >= (L-60)/61`), alternating decreasing, so
`|R_k| >= t_k (1 - rho_k)`, `1 - rho_k = (61k + 60 - L)/(60(k+1)) >=
1/(k+1) >= 1/(2L)`. Entropy bound `C(L,k) >= 2^{L H_2(k/L)}/(L+1)`
(max-term argument: with `p = k/L` the binomial term `a_k` is maximal
in `sum_j C(L,j) p^j (1-p)^{L-j} = 1`) gives
`t_k >= 2^{L(H_2(p) - 6p)}/(L+1)` (using `60^k <= 2^{6k}`). Now
`H_2(p) - 6p` is decreasing for `p >= 1/65` (derivative
`log_2((1-p)/p) - 6 <= 0`), hence `>= H_2(1/16) - 3/8 >= 1/3 - 3/8 =
-1/24` on `[1/61, 1/16]`, using `H_2(1/16) >= 1/3`
(`(16/15)^{45} >= 16`, exact ingredient, verifier [D]). So
`err >= (60/56)^L 2^{-L/24} / (2L(L+1))`, with `(60/56)^L >= 2^{L/11}`
(`(15/14)^{11} >= 2`, verifier [D]), while
`1/(64K) <= 2^{-L/30}/(64L)` (`(21/20)^{15} >= 2`, verifier [D]);
`err/tol >= 2^{109L/1320} * 32/(L+1) > 1` for `L >= 400`: with
`f(L) = 2^{109L/1320} * 32/(L+1)`, `f` is increasing for `L >= 400`
(`2^{109/1320} > 402/401`, exact) and `f(400) > 1`
(`2^{43600} * 32^{1320} > 401^{1320}`, exact) (audit repair R1; the bare
`109/1320 > 1/20` and `2^{1/20} > (L+1)/L`, from `(1+1/L)^L < 3 < 2^{20}`,
give only `> 32/L`). The three cases cover `1 <= k <= L/16`.
Verifier [C] recomputes the grid `k <= L/16` exactly for
`L <= 100` (minimal admissible `k` there is in fact `>= L/8`) and
[D] the endpoint `err(400, 25) > 1/(64K(400))`. Subset count:
admissible `k > L/16` keeps `sum_{j<k} C(L,j) >= C(L, floor(L/16))`
terms per candidate; `floor(L/16)/L >= 0.06` for `L >= 400` and
`H_2(0.06) >= 0.31` (`(3/50)*4 + (47/50)*(2/25)`, using
`50^{25} >= 4 * 47^{25}`, verifier [D]) give the stated bound. `[]`

Scope: this obstructs subset-truncation evaluators (with granted
`O(1)` queries). It does not obstruct shared structures of other forms,
nor exact shared evaluation in amortized `o(n1 L)` per candidate.
The error bound is at the constant read multiset: it obstructs
evaluators required to be accurate on every input multiset. Under the
probabilistic interface of Sec. 1.2 the constant multiset has
probability at most `h^{-n1}` under any truth, so no read-model
obstruction follows from this proposition, and none is claimed
(audit repair R2).

### 3.3 Level-`l` sketch: support proved, completion open

**Lemma 3.4 (sketch support identification; proved here modulo the
Sec. 1.3 imports; guard arithmetic verified finite [D]).** Fix
`1 <= l <= L` with `4^l <= n1` (runtime guard; else the stage abstains).
From the first `l` coordinates of the `n1` training reads, form the
level-`l` noisy histogram and its tensor inverse, giving estimates
`z^(l)_v` for all `v in {A,C,G,T}^l`, in work `O(n1 l + l 4^l) <= O(nL)`.
At `n >= N_7(B,L,u)` with branch constant `C_eff >= 147456` (in
particular at the `C'` scale), with probability `>= 1 - 2^{-u-7}` all
`|z^(l)_v - p^(l)_v| < 1/(64U)`, where `p^(l)` is the true level-`l`
window law of `S`; hence `A_l = {v : z^(l)_v > 2/(64U)}` is exactly
the true level-`l` support.

*Proof.* Identical to Sec. 1.2 at length `l` (first-`l`-coordinate
samples are iid noisy level-`l` windows with uniform start;
`Var(F^(l)_v) <= V^l`): Bernstein with `a = u + 2l + 8` needs the guard
`n1 >= 16384 U^2 V^l a`. At scale `n1 >= C_eff U^4 u/(3L)` (Sec. 1.3
absorption), `U^2 >= L^2 V^L >= L^2 V^l` (`l <= L`, `U >= h >= K`), and
`a <= 3Lu` (verifier [D] grid; linear in `l`), the guard follows from
`C_eff >= 147456`: indeed `C_eff U^4 u/(3L) >= 16384 U^2 V^l a` is
implied by `C_eff/(3L) >= 16384 * 3L/L^2`, i.e. `C_eff >= 147456`.
Support separation: nonzero `p^(l)_v >= 1/h > 3/(64U)` since `U >= h`.
Union bound over `4^l` words as in Sec. 1.2. `[]`

What remains for a sketch coarse stage is the **completion** step:
from `(A_l, z^(l))` produce the level-`L` candidate list / chain.
Candidates must be length-`L` words whose length-`l` subwindows lie in
`A_l` (paths in the level-`l` support graph). No bound
`#completions = O(h)` at the operating scale `l = min(L, log_4 n1)`
(`l ≍ 4 log_4 h` at `n ≍ N_7`) is proved here, and none is claimed
false in general: completions equal `4^L` (all words) for a de
Bruijn-order-`r` truth with `r > l`, but at scale such truths have
`r ≍ log_4 h < l`, where completions collapse back to `O(h)`; whether
some `C_506` truth at scale has exponentially many completions is
**open**. (On the Sec. 2.2 family completions are `O(h)`: at scale
`l > l'`, the level-`l` graph restricted to `B^infty` windows has
outdegree `1`.) Likewise a pruning statistic that determines the
level-`L` support directly (rather than pre-filtering for inversion)
is exactly such a completion theory and is open. Subsampled
per-candidate evaluation is not obstructed here: the exact identity
`E[F_w^2 | clean = w] = V^L` (per-position second moment
`(59/56)^2 (19/20) + 3 (1/56)^2 (1/60) = V`, verifier [A]) gives
variance `>= (V^L/h - 1/h^2)/n2` for subsamples of size `n2` at a
count-one word — recorded as a necessary-condition heuristic only;
no anti-concentration obstruction is claimed.

## 4. Coverage within O1, and what remains

**Covered by this packet (part (iv) only).** Coarse stages in class
`S` (Sec. 2.1: arbitrary candidate generation, exact per-candidate
full-scan inversion, interface output) are obstructed on part-(iv)
truths, exponentially in `L`, by Theorem 2.1 — strictly stronger than
the per-candidate obstruction on record (Proposition 5.1 of
[x7-balance-506.md](x7-balance-506.md)) in both class and bound.
Inside `S`, pruning to `O(1)` candidates before inversion is
impossible. Subset-truncation shared evaluators are obstructed
(Proposition 3.1, granted `O(1)` queries).

**Not covered; remains open in part (iv).**

* A shared-structure exact evaluator answering every candidate in
  amortized `o(n1 L)` (the first suggested escape): no construction,
  no obstruction beyond Sec. 3.1-3.2 accounting.
* A level-`l` sketch completion theory at scale (Lemma 3.4 supplies
  the support; completion bounded by `O(h)` unproved in general).
* Any coarse stage not factoring through the Sec. 1.2 interface via
  class-`S` evaluation.

Parts (i)-(iii) of the O1 residual (the `not-(D)` characterization is
now instantiated by Lemma 2.1(4) as a truth range, but no decoder for
the range outside `S` is proved; `J >= 2` / large-`l'` fine-stage
residuals) are unchanged. `L < 400` home slice unchanged. **O1 as
stated stays OPEN; no closure claim is made.**

## 5. Finite verifier

`python3 docs/research/verify_506_x7_sparse.py` (16093 checks) checks:

* **[A]** `q2 = V` identity; `V > 21/20`; `K(400) = 16356417` by exact
  integer comparisons; `l'(400) = 23`, `p = 8388608`,
  `h = 16777615`; `K <= h < 64K`; `l' <= L-1`; `not-(D)` at `L = 400`;
  `N_7(h,400,7) < 4^401` at the `C'` scale; `127/128 >= 99/100`;
  `(4/V^2)^{400}` against both sufficient bounds; ratio monotonicity
  base `(4/V^2)(400/401)^3 > 1`; `3p >= K`; `C_Q(2) < C'`;
  `(21/20)^{200} > 11`.
* **[B]** Scaled families
  `(L,l') in (5,3),(6,3),(7,3),(8,4),(9,4),(10,4),(11,4),(12,5)`:
  de Bruijn property of `B`; `s = p + 2L - 2`; multiplicity pattern
  (`2` iff `x <= p - L`); junction windows; `(L-1)`-mer structure
  (distinct `B`-mers, junction-internal count `2L-3`, disjointness,
  exit/entry vertices); primitivity; singleton fibre by rooted
  word-level Euler count `= 1` (DFS nodes `<= 2h`).
* **[C]** Truncation identity on the constant-read input (direct
  `Fraction` computation both sides); grid `err(L,k) > 1/(64K(L))` for
  `k <= L/16`, `L in {16,...,100}`; minimal admissible `k >= L/8` on
  the grid.
* **[D]** Sketch guard: `a <= 3Lu` endpoint grid; `C' >= 147456`;
  entropy ingredients `(16/15)^{45} >= 16`, `V^{12} <= 2`,
  `(15/14)^{11} >= 2`, `(21/20)^{15} >= 2`, `50^{25} >= 4*47^{25}`,
  `4/V > 361/100`; endpoint `err(400,25) > 1/(64K(400))`;
  `s * C(400,376) > 1000 * N_7 * 400`.
* **[E]** Cost numbers at `L = 400`: `s = 8389406`;
  `s/3 > 10000 (2L-1)/3`; `p/(2L-1) > 10000`.

## Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock
(estimator knows neither `h` nor `B`; `N_A <= C N*` uniformly;
worst-case `O(nL)`), for gap-map leaf O1 part (iv) (`not-(D)`,
`D > n/4`): give an `O(nL)` coarse stage avoiding per-candidate sparse
inversion (shared compressed structure, or `O(1)`-candidate pruning)
with `(P-complete)`/`(P-sound)` and exact constants; or prove an
obstruction for a stated class stronger than the per-candidate one on
record, with an explicit family.

**Result.** The obstruction alternative, strengthened. Class `S`
(arbitrary candidate generation — even `C = A`, generation work free —
with exact per-candidate full-scan inversion implementing the audited
interface) is obstructed on part (iv): on the explicit family
`S_L = B B G^{L-1}` (`B` binary de Bruijn of order `l'`, `p = 2^{l'}`,
`h = 2p + L - 1`, `s = p + 2L - 2`), every interface-meeting `S`-stage
at `u = 7` costs `>= s n1 L` with probability `>= 127/128 >= 99/100`
(C' scale, all `L >= 400`; general fixed `Q` above an explicit
threshold), ratio to `nL` at least `K/9`, exponential in `L`
(Theorem 2.1, Lemma 2.1). This strictly strengthens Proposition 5.1
of [x7-balance-506.md](x7-balance-506.md) (class enlarged from
`C = Cobs` to all candidate lists; bound from `(2L-1) n1 L` to
`s n1 L` with `s >= K/3`). Pruning to `O(1)` candidates before
inversion is impossible inside `S`. The shared-structure escape is
outside `S` and is **not** obstructed in general: dense zeta and trie
DP are costed (Sec. 3.1), subset-truncation evaluators are obstructed
at the constant input (Proposition 3.1; read-model scope open, Sec. 3.2). Level-`l` sketch support identification
is proved inside `O(nL)` (Lemma 3.4); its completion step is open.
Part (iv) outside class `S` remains **OPEN**; O1 stays **OPEN**. No
closure claim, no general lower bound, no milestone claim.

**Epistemic class.** New analytical proofs (Lemma 2.1, Theorem 2.1,
Proposition 3.1, Lemma 3.4) modulo audited imports at their scopes and
one classical theorem (Euler circuit in a balanced connected digraph,
used only to name the de Bruijn word `B`; the verifier constructs
small cases independently and checks the defining property); exact
finite computations (`verify_506_x7_sparse.py`, 16093 checks);
explicitly labelled opens (shared-structure evaluation,
sketch completion). Not an audit, not a Lean result.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; Definition P/V interface of Sec. 1.2; audited
imports of Sec. 1.3 at their stated scopes; design `s = 4`,
`G = 10^9` unchanged (no new selector call: this packet changes no
branch; it obstructs a stage class for a future branch).

**Evidence.** Proofs in Secs. 2-3; `verify_506_x7_sparse.py` (exact
integers and `Fraction`s), all checks passing.

**Failed approaches.** Per-candidate inversion on `Cobs` (Proposition
5.1, subsumed). Pruning to `O(1)` candidates inside `S` (impossible:
`C ⊇ A` needed, `|A| = s` exponential). Dense zeta transform in part
(iv) (`Theta(LD)` vs budget; Sec. 3.1). Trie DP batching (per-candidate
`Theta(n1 L)` worst-case accounting; no batching found; Sec. 3.1).
Subset truncation with `k <= L/16` (error obstruction, proved;
Sec. 3.2) — and per-candidate subset counts alone do not beat the
budget at `L = 400` (constants dominate; only the `s`-total does,
exact check [D]). Sketch completion bounded by `O(h)` at scale
(unproved in general; de Bruijn-order truths show the bound fails
off-scale, Sec. 3.3). Subsampled evaluation anti-concentration
(singleton `F_w` is heavy-tailed; variance identity recorded,
obstruction not claimed, Sec. 3.3). Counting the DFS Euler circuits
by edge copies (overcounts parallel copies `2^{#doubled}`; fixed to
word-level branching in the verifier).

**Recommended next packet.** Independent audit of this note
(especially the forced-walk fibre argument of Lemma 2.1(2) and the
three-case truncation bound of Proposition 3.1). Then either (a) a
shared-structure exact evaluator with amortized `o(n1 L)` per
candidate (e.g. tensor-network contraction over the read trie with a
proved batching bound), or (b) a sketch-completion theory bounding
completions at scale `l ≍ 4 log_4 h` for `C_506` truths in `R3`, or
(c) an explicit `C_506` part-(iv) truth at scale with exponentially
many level-`l` completions (closing the sketch route).

**Branch and commit.** `research/506-s50-x7sparse-20261215`, based on
`origin/optimal-noisy` at `8142e481`; this note,
`verify_506_x7_sparse.py`, and a progress entry in
[m2-gap-map-506.md](m2-gap-map-506.md) Sec. O1 are committed on it
(signed).

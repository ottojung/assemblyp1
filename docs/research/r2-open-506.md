# `R2_open` at `L >= 400`: sub-read interfaces cannot be promise-certified (#506 milestone 2, `X8'`, exactly `epsilon = 1/20`)

Status: **research note, partial result, obstruction only.** Session 50,
2026-12-15, branch `research/506-s50-r2open-20261215`, based on
`origin/optimal-noisy` at `e2d20e06`. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion.
**`(SUP')` on all of `R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain
open.**

This note answers packet O2 of [m2-gap-map-506.md](m2-gap-map-506.md):
`X8'` on `R2_open = R2 \ (W_band u H_gamma3)`, `R2 = {6L/5 <= h < K}`,
`L >= 400`. It does not construct a branch and does not shrink
`R2_open`. It proves an obstruction for a clearly stated class of
interfaces, the *sub-read* interfaces: any branch whose producer and whose
certificate verifier together inspect, on every read, only positions whose
union has extent at most `L-1` is not promise-certified on any home class
that contains one of two explicit truths. The obstruction is not
superseded by the blindness statements on record: those bound the *law of
a statistic*, whereas
Theorem 3.2 rules out the *promise-certified branch interface itself*, i.e.
the conjunction of `(P-complete)` and `(P-sound)` of
[composition3-promise-506.md](composition3-promise-506.md) §3.2. It also
quantifies the frontier: every certified `m`-full-read branch has `m >= 345`
at `u = 3` (Proposition 4.2; a necessary condition, not shown tight).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Companion finite check:
[`verify_506_r2_open.py`](verify_506_r2_open.py) (standard library only;
exact integers and `Fraction`s; no floating point in any decision; no
randomness; 65 exact checks). It checks the finite instances and exact
arithmetic listed in §6; it does not check any analytical proof.

## 0. Verdicts, in packet order

| # | Packet item | Verdict |
|---|---|---|
| 1 | A branch on `R2_open` with `(P-complete)`, `(P-sound)` and a certificate | **NOT DELIVERED (OPEN).** No branch on `R2_open` is constructed. |
| 2 | Shrink `R2_open` to an explicit smaller residual with a proved branch on the rest | **NOT DELIVERED.** The residual is not shrunk; §2 shows it is nonempty for every `L >= 400` and every `h in R2`, and it contains the explicit pair of [r2-mass-506.md](r2-mass-506.md) Theorem 4.2. |
| 3 | An obstruction for a clearly stated interface class, stronger than those on record | **DELIVERED for the sub-read class (after audit repair R1).** Theorem 3.2: no branch whose whole interface (producer and verifier together) is sub-read is promise-certified on a home class containing one of the two explicit truths `S`, `T` of §2.1. Corollary 3.3 covers read-local content confined to one interval of length `L-1` per read; a full read-local de Bruijn walk is not sub-read. Proposition 4.2: every certified `m`-full-read branch has `m >= 345` at `u = 3` (necessary, not shown tight). |

Nothing open is called proved. No lower bound for general `O(nL)`
word-RAM algorithms is claimed: the obstruction is for a stated interface
class.

## 1. Setting, scope lock and imports

### 1.1 Benchmark and interfaces

Fix `L >= 2`. `C_506 = C_506(L)` is the class of primitive circular DNA
words `S` of length `h = |S| >= L` whose own-length `L`-spectrum fibre is a
singleton. Reads are `n` iid oriented uniform-start length-`L` windows of
`S`, each coordinate independently substituted with probability `1/20`:
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`
([composition3-promise-506.md](composition3-promise-506.md) §1.1, audited).
`N*(B,L,delta)` is the minimax requirement with a comparator that knows
`B` but not `h` (ibid. §1.2). Definition V (a fixed deterministic
`O(nL)` certificate verifier `VERIFY_u`, no soundness assumed of it) and
Definition P (a promise-certified branch with `(P-complete)` and
`(P-sound)`) are ibid. §3.2, audited. I use the definitions verbatim:

* **(P-complete)** for every `S in H_q`, every `B >= |S|`, every integer
  `u >= 3`, and every `n >= N_q(B,L,u)` with
  `N_q(B,L,u) <= c_q N*(B,L,2^-u)`, `out_q` returns a verified certificate
  for a rotation of `S` with probability at least `1 - 2^-u`;
* **(P-sound)** for every `L >= 2`, every `B >= L`, every `S in C_506`
  with `|S| <= B`, every integer `u >= 3`, and every
  `n >= C_0 N*(B,L,2^-u)`,
  `Pr[out_q returns a verified (g,C) with g not a rotation of S] <= 2^-u`.

All probabilities are over the reads and the branch's coins.

### 1.2 The residual band

`K = ceil(L sqrt(V^L))`, `V = 3307/3136`,
`R2 = {S in C_506 : 6L/5 <= |S| < K}`,
`W_band = {S in R2 : L >= 400, WinSep(2/5 - 1/L)}`, and

```
H_gamma3 = {S in R2 : (400<=L<1000 and dmin >= 8L/25-1)
                   or (1000<=L<4000 and dmin >= 29L/100-1)
                   or (L>=4000 and dmin >= 13L/50-1)},
R2_open  = R2 \ (W_band u H_gamma3)  at L >= 400,
```

where `dmin(S)` is the minimum pairwise Hamming distance of the `h` cyclic
`L`-windows of `S` and `WinSep(rho)` is `dmin >= rho L`
([long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
§1.4, with the tag-5 retune of
[r2-tier-b-shared-retune-506.md](r2-tier-b-shared-retune-506.md)). Since
`2/5 - 1/L` exceeds every tier threshold, `W_band` is contained in
`H_gamma3`; the union in the definition of `R2_open` is harmless and is
kept to match the packet.

### 1.3 Imports, with status

* [composition3-promise-506.md](composition3-promise-506.md) §1, §3.2
  (benchmark, `N*`, Definitions V and P): **audited**
  ([composition3-audit-506.md](composition3-audit-506.md)).
* [r2-mass-506.md](r2-mass-506.md) Theorem 4.1 (blindness of a single
  block) and Theorem 4.2 (the explicit pair `S`, `T` with
  `N_{L-1}(S) = N_{L-1}(T)`, both in `C_506 cap R2`): **audited**
  ([r2-mass-audit-506.md](r2-mass-audit-506.md)).
* [r2-mass-fp-506.md](r2-mass-fp-506.md) §4.1 Theorem 4.1 (multi-block
  blindness of extent `<= L-1`) and §4.2 Proposition 4.2 (extent `L`
  separates the pair): **audited with the stated repair** `E <= k0`, not
  `E <= k0-1` ([r2-mass-fp-audit-506.md](r2-mass-fp-audit-506.md) §0 item 3,
  §4, repair R10). I use the repaired statement.

### 1.4 Refuted routes not repeated

This note repeats none of the following; it goes in a different direction
(namely, it obstructs an interface class rather than analysing an
estimator).

* the fixed-point contraction and the `N*` comparison of the mass
  estimator: `(FP)` is **refuted** as a contraction and the comparison is
  open ([r2-mass-fp-506.md](r2-mass-fp-506.md) §2, audit §0 item 2b);
* the capped trie DFS and its mass interface: the interface **fails** for
  every constant cap, with `Theta(L^2)` visits on explicit truths
  ([r2-budget-506.md](r2-budget-506.md) §0, audited in
  [r2-budget-audit-506.md](r2-budget-audit-506.md));
* the two non-search interfaces (exact-read counting and the
  bounded-support scan) and the non-adaptive separation-certifying
  schemes: they **miss the target** or are exponentially bounded
  ([r2-route2-506.md](r2-route2-506.md) §0, audited in
  [r2-route2-audit-506.md](r2-route2-audit-506.md));
* the finite `Clust` obstruction at `gamma = 0.35`: it is **not** an
  obstruction (the seed inequalities hold for `k = 85..94`,
  [r2-residual-band-audit-506.md](r2-residual-band-audit-506.md) §0);
* the score self-check of Proposition 5.4: it fails as an interface,
  and its score-separation hypothesis is false for close pairs
  ([composition3-promise-506.md](composition3-promise-506.md) §5.2 and
  §6.3 `(F4)`).

## 2. The residual is nonempty, and hosts the explicit pair

### 2.1 The explicit pair of `r2-mass` lies in `R2_open`

Let `L = 400`, `h = 3L = 1200`, let `v` be the `398`-mer `V_BLOCK` of
[r2-mass-506.md](r2-mass-506.md) Theorem 4.2 (carried verbatim in the
verifier), and

```
S = v AC v GT v CA,        T = v GT v AC v CA.
```

**Theorem 2.1 (proved here from audited imports and an exact finite check).**
`S, T in C_506 cap R2_open` at `L = 400`.

*Proof.* The membership `S, T in C_506 cap R2` is
[r2-mass-506.md](r2-mass-506.md) Theorem 4.2 items 3-4 (audited). For
`R2_open` it suffices to show `dmin(S) < 8L/25 - 1 = 127` (tier A) and the
same for `T`, since `dmin < 8L/25 - 1` excludes both `H_gamma3` and
`W_band`. Fix `i in [0, L-2)`. The window of `S` starting at `i` and the
window of `S` starting at `i + L` contain the same copies of `v`, namely
`v[i:]` before the connector and `v[:i]` after it, and they contain the
connector `AC` respectively `GT` at the same relative positions. Hence they
differ exactly in the two connector letters:

```
S[i..i+L)  = v[i:] AC v[:i],
S[i+L..i+2L) = v[i:] GT v[:i],
d_H = 2.
```

So `dmin(S) <= 2 < 127`. The same argument applies to `T` (connectors
`GT` and `AC`). The exact minimum `dmin(S) = dmin(T) = 2` is a finite
computation for this instance and is checked in the verifier (Block B);
only the bound `<= 2` is used. ∎

The membership `S, T in R2_open` is what makes the obstruction below an
obstruction on the residual band rather than on `R2` alone.

### 2.2 An explicit infinite family in `R2_open`

**Theorem 2.2 (proved here).** For every `L >= 400` and every `h` with
`6L/5 <= h < K`, the word `A^{h-1}C` lies in `C_506 cap R2_open`. (At
`L < 400` the definitions of `W_band` and `H_gamma3` have no members, so
the statement extends trivially if `R2_open` is read as `R2` there.)

*Proof.* `A^{h-1}C` contains exactly one `C`, so it is primitive (a period
`p < h` would put `C` at two positions). Its `L`-spectrum multiset is
`A^L` with multiplicity `h-L` together with the `L` words
`A^{L-1-k} C A^k`, `k = 0..L-1`, each once (there are `h-L+L = h`
windows). The de Bruijn multigraph of `(L-1)`-mers has the loop `A^L` at
the vertex `A^{L-1}` with multiplicity `h-L` and the path
`A^{L-1} -> A^{L-2}C -> ... -> C A^{L-2} -> A^{L-1}`. A loop can only be
taken at `A^{L-1}`, and the path leaves and returns to it once, so every
Eulerian circuit is (loops)`^a`, path, (loops)`^{h-L-a}` cyclically; these
are all rotations of one word. Hence the `L`-spectrum determines
`A^{h-1}C` up to rotation: the fibre is a singleton. Finally `A^L` occurs
`h-L` times; on `R2` one has `h-L >= 2` (`h >= 6L/5`, and `R2` is empty for
`L <= 8`), so `dmin = 0` (two equal windows), which is
below every tier threshold and below `2L/5 - 1`. ∎

So `R2_open` is nonempty in every length `h` of `R2` at every `L >= 400`,
and it is not an artefact of one adversarial pair.

## 3. Sub-read blindness and the interface obstruction

### 3.1 Blindness, per read and across reads

**Definition 3.1 (extent; repaired in audit R1).** A query of an algorithm on
a read `Y` is a tuple of positions `p_1 < ... < p_s` of that read; its
*extent* is `p_s - p_1 + 1`. A *sub-read* algorithm is one for which, on
every read, the union of all positions it ever queries has extent at most
`L-1` (equivalently: every read is queried only inside a single interval of
length `L-1`, which may depend on the run). The weaker per-query condition
("every query has extent at most `L-1`") is not sufficient: two extent-`1`
queries at positions `0` and `L-1` recover the extent-`L` two-block statistic
of Proposition 3.4, which is not blind
([r2-open-audit-506.md](r2-open-audit-506.md) §2). A query of the full read
has extent `L` and is not sub-read.

**Lemma 3.1 (per-read blindness; imported audited).** Let `S`, `T` be
cyclic words of equal length `h` with `N_{k0}(S) = N_{k0}(T)`,
`k0 <= h`. For every finite set of positions of a read with extent
`E <= k0`, the joint law of the letters at those positions is the same
under `S` and under `T`
([r2-mass-fp-506.md](r2-mass-fp-506.md) §4.1, repaired statement,
audited).

**Theorem 3.1 (cross-read blindness; proved here).** Let
`S, T` be as in Lemma 3.1 with `k0 = L-1`, and let `A` be any algorithm
(randomized or not, adaptive or not) that is sub-read in the sense of
Definition 3.1 (repaired). Then the transcript
of `A` on `n` iid reads has the same law under `S` and under `T`, for every
`n >= 1`.

*Proof.* Fix a read index `j`. By Definition 3.1 every position ever queried
on read `j` lies in one interval `I_j` of length `L-1` (in the run). By
Lemma 3.1 the joint law of the letters of a read in any fixed interval of
length `L-1` is the same under `S` and `T`, and the reads are independent,
so the joint law of the contents of `(I_1, ..., I_n)` is the same under `S`
and `T` for every fixed tuple of intervals. Condition on the coin sequence
of `A`. By induction on the query index, the transcript so far has the same
law under `S` and `T`; the next query is a deterministic function of the
transcript (given the coins), and the conditional law of its answer given
the transcript is a ratio of marginals of the extent-`<= L-1` joint law on
that read (all positions queried so far and the next query lie in the same
`I_j`), hence is the same under `S` and `T`. Averaging over the coins
concludes. ∎

### 3.2 The obstruction

**Theorem 3.2 (no promise-certified sub-read branch; proved here).** Let
`L = 400` and let `S`, `T` be the pair of §2.1, so that `S, T in C_506`
and both have length `h = 1200`. Let `q = (H_q, N_q, out_q)` be a branch
whose whole interface is sub-read: the union, over the producer `out_q` and
the verifier `VERIFY_u`, of all positions ever queried on any one read has
extent at most `L-1` (Definition 3.1, repaired).
Then `q` is not promise-certified if `H_q` contains `S` or `T`.

*Proof.* Suppose `S in H_q` (the other case is symmetric, since the pair is
symmetric in the blindness statement). Fix `B >= 1200`, `u >= 3`, and
`n = max(N_q(B,L,u), C_0 N*(B,L,2^-u))`, so both the `(P-complete)`
hypothesis at `S` and the `(P-sound)` hypothesis at `T` apply to the same
`n`. By `(P-complete)`, with probability at least `1 - 2^-u` over the reads
of `S` and the coins, the producer returns `(g,C)` with `g` a rotation of
`S` and `VERIFY_u(C, Y, L)` accepting. Apply Theorem 3.1 to the algorithm
that runs the producer and then the verifier: it is sub-read, so the joint
law of the
producer's output and the verifier's acceptance is the same under `T`'s
reads. Hence under `T`, with probability at least `1 - 2^-u`, the same
event occurs: a verified pair `(g,C)` with `g` a rotation of `S`. Since
`S` is not a rotation of `T` (they have the same length and are distinct
rotation classes), this is a verified `g` that is not a rotation of `T`.
As `T in C_506` and `|T| = 1200 <= B`, this contradicts `(P-sound)`, whose
bound is `2^-u < 1 - 2^-u`. ∎

**Remarks.**

1. The theorem is a statement about the *interface*, not about the mass
   estimate: no statistic is estimated. It uses `(P-complete)` and
   `(P-sound)` simultaneously, which is why it is not superseded by the
   blindness statements of §1.3.
2. It is not a statement that `R2_open` is un-branchable: a verifier that
   inspects all `L` positions of a read is outside the class.
3. It applies to every `B >= 1200` and every `u >= 3`; no constant is
   optimized.

### 3.3 Read-local single-interval certificates are sub-read (packet idea (a))

**Corollary 3.3 (proved here, repaired in audit R1).** Consider a
certificate whose acceptance
is a function of the candidate `g` and, on each read, of the letters in one
interval of length at most `L-1` -- this includes one `k`-mer window per
read for `k <= L-1`, at a fixed or adaptively chosen offset, and
overlapping `k`-mer consistency inside such an interval -- and a producer
that likewise uses only such content. Then no
branch with this producer and verifier is promise-certified on a home
class containing `S` or `T`; in particular none covers `R2_open`.

*Proof.* The whole per-read view lies in one interval of length `L-1`; the
conclusion is Theorem 3.2. ∎

The full `(L-1)`-mer profile of a read, and a read-local de Bruijn walk over
all `k`-mers of a read, are **not** of this form: the two `(L-1)`-mer windows
at offsets `0` and `1` already span all `L` positions and determine the read,
so such a walk reads the full `L`-mer. This is the "read-internal overlap
consistency" interface of packet idea (a), restricted to a single interval
per read: it is blind, because all content of both truths inside one
interval of length `L-1` agrees while their `L`-spectra differ.

### 3.4 Sharpness at extent `L`

**Proposition 3.4 (imported audited).** The extent-`L` two-block statistic
(first letter, last letter) has different laws on `S` and `T`
([r2-mass-fp-506.md](r2-mass-fp-506.md) §4.2 Proposition 4.2, audited).
Hence the blindness boundary `L-1` is exact, and Theorem 3.2 cannot be
extended by increasing the extent alone.

## 4. The quantitative frontier: how many full reads are needed

Theorem 3.2 excludes interfaces whose union of inspected positions on any
one read has extent at most `L-1`. Here I quantify how many reads an
`m`-full-read interface must inspect fully before the argument stops. The
computation of `TV` is exact; the resulting threshold is a necessary
condition, not shown tight.

### 4.1 The exact signed mixture and its total variation

**Lemma 4.1 (proved here; finite instance checked).** For the pair of
§2.1 (`L = 400`, `h = 1200`), `N_L(S) - N_L(T)` is supported on six windows with multiplicity
`+1` (three windows) and `-1` (three windows), and every one of the six has
`v` as its middle `L-2` letters. Write the signed terms as
`(a_j, b_j, eps_j)`, `j = 1..6`, where `a_j` and `b_j` are the first and
last letters. Then

```
q_S - q_T = (1/h) R (x) P_v,      R(x,y) = sum_j eps_j K(a_j,x) K(b_j,y),
```

where `P_v` is the law of the noisy copy of `v`, and

```
TV(q_S, q_T) = (1/2) ||q_S - q_T||_1 = ||R||_1 / (2h) = 49/22500.
```

*Proof.* Every length-`L` window of `S` or `T` contains exactly one full
connector, except the windows starting at `L-1`, `2L-1`, `3L-1`, which
contain the last letter of one connector and the first letter of the next;
these are the only windows that see two connectors. Since both words have
the same multiset of connectors `{AC, GT, CA}`, the windows that contain one
whole connector are the same multiset in `S` and in `T`. Hence the
multiplicity difference is supported on the six windows starting at
`kL-1`, `k = 1,2,3`, one `+1` and one `-1` for each `k` (checked exactly).
Each such window is (connector letter) + `v` + (connector letter), so it has
`v` as its middle `L-2` letters; the noisy law of a window is therefore
`K(a,.) (x) P_v (x) K(b,.)`, and the difference of the two mixtures is
`(1/h) R (x) P_v`. Since `P_v` is a probability law,
`||(1/h) R (x) P_v||_1 = (1/h) ||R||_1`, and `TV = ||.||_1/2`. The exact
matrix `R` (entries in `{0, +-196/225}`) gives `||R||_1 = 392/75`, hence
`TV = 49/22500`. All steps are exact and are checked in the verifier
(Block A); the small-`L` instance is checked against a brute-force
enumeration of all `4^L` reads (Block C). ∎

### 4.2 At most `m` full reads

**Definition 4.1.** An *`m`-full-read* algorithm is a sub-read algorithm
(Definition 3.1, repaired: one interval of length `L-1` per read)
that may in addition query the full `L` letters of at most `m` reads
(adaptively chosen; `m` may depend on `n, L, u`).

**Proposition 4.2 (proved here).** Let `q` be a branch whose whole
interface (producer and verifier) is `m`-full-read, with the pair `S`, `T`
of §2.1. If

```
m * (49/22500) < 1 - 2^(1-u),
```

then `q` is not promise-certified on a home class containing `S` or `T`.
At `u = 3` this excludes every `m <= 344`; at `u = 4`, every `m <= 401`; at
`u = 5`, every `m <= 430`. Equivalently, every certified `m`-full-read
branch has `m >= 345` at `u = 3` (and `m >= 402`, `m >= 431` at `u = 4, 5`).

*Proof.* Let `E` be the event "the producer returns `(g,C)`, `g` is a
rotation of `S`, and `VERIFY_u` accepts". By a coupling argument, the
transcripts of the whole computation under `S` and under `T` can be coupled
so that they differ only if the full content of one of the at most `m`
fully-read reads differs. The extent-`<=L-1` marginal is common
(Theorem 3.1); coupling inside its fibres with a maximal coupling makes
the probability that a given fully-read read differs exactly
`TV(q_S,q_T)` (the fibre decomposition is convex, so the maximal coupling
attains `TV`); subadditivity over at most `m` reads gives
`Pr[transcripts differ] <= m TV(q_S,q_T)`. Under `S`,
`Pr[E] >= 1 - 2^-u` by `(P-complete)` at the `n` of Theorem 3.2. Under `T`,
`Pr[E] >= 1 - 2^-u - m TV(q_S,q_T) > 2^-u`, and on `E` the output is a
verified word that is not a rotation of `T`, contradicting `(P-sound)`.
The arithmetic with `TV = 49/22500` is exact:
`344 * 49/22500 < 3/4 <= 345 * 49/22500`, and similarly at `u = 4, 5`. ∎

The bound is a bound on how much full-read content an `m`-full-read
interface needs; it does not exclude full-read verifiers, it says nothing
about branches that are not `m`-full-read for any small `m`, it is not shown
tight (no branch at `m = 345` is constructed), and it is not an improvement
of the open branch.

## 5. What is proved, imported, finite, open

**Proved here.** Theorem 3.1 (cross-read blindness); Theorem 3.2 (no
promise-certified sub-read branch); Corollary 3.3 (read-local
single-interval content is sub-read); Lemma 4.1 (exact signed mixture and
`TV = 49/22500`); Proposition 4.2 (`m`-full-read frontier); Theorem 2.2
(the family `A^{h-1}C` lies in `R2_open`); the `dmin <= 2` half of
Theorem 2.1.

**Imported (audited scopes).** Definitions V and P, the benchmark and
`N*` ([composition3-promise-506.md](composition3-promise-506.md) §1,
§3.2); the explicit pair and its membership in `C_506 cap R2`
([r2-mass-506.md](r2-mass-506.md) Theorem 4.2); per-read blindness and
extent-`L` sharpness ([r2-mass-fp-506.md](r2-mass-fp-506.md) §4.1-4.2,
audited with repair R10); the tier table of `H_gamma3`
([long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
§1.4 and [r2-tier-b-shared-retune-506.md](r2-tier-b-shared-retune-506.md)).

**Finite computations (evidence for the listed instances only).** The
verifier [verify_506_r2_open.py](verify_506_r2_open.py): `N_{L-1}`
equality, the six differing windows and the matrix `R` at `L = 400`;
`dmin = 2` exactly; primitivity; `(L-1)`-mer uniqueness; `h < K`;
`R2_open` membership; the small-`L` exhaustive blindness and brute-force
`TV`; the Eulerian-circuit uniqueness for `A^{h-1}C`; the frontier
arithmetic.

**Open.** A branch on `R2_open` with `(P-complete)` and `(P-sound)`;
`(SUP')` on `R2_open`; `(PSOUND)`; `X8'`; milestone 2. Also open: whether
the sub-read restriction can be weakened further (the exact frontier for
interfaces with an unbounded number of full reads is not determined by
this argument).

## 6. Finite verifier

`python3 docs/research/verify_506_r2_open.py` runs 65 exact checks in about
8 seconds:

* **Block A.** The pair at `L = 400`, `h = 1200`; `N_{L-1}(S) = N_{L-1}(T)`;
  the six differing `L`-windows each with middle `v` and gap `1`; the
  matrix `R`; `||R||_1 = 392/75`; `TV = 49/22500`; the frontier
  inequalities at `u = 3, 4, 5`.
* **Block B.** `dmin(S) = dmin(T) = 2` exactly; `2 < 127`; primitivity;
  every `(L-1)`-mer once; `6L <= 5h`; `h < K` as an exact integer
  inequality.
* **Block C.** A small instance (`L = 6`, `v` a `4`-mer): for every position
  family of extent `<= L-1`, the joint letter law is computed from `S` and
  from `T` with exact `Fraction`s and is equal; at extent `L` it differs;
  and the brute-force `TV` over all `4^6` reads equals `||R||_1/(2h)`.
* **Block D.** `A^{h-1}C` at `L = 9`, `h = 11` (a real `R2` instance): the
  spectrum multiplicities,
  primitivity, a unique Eulerian circuit up to rotation by exhaustive
  enumeration, and `dmin = 0`; the integer checks `6L <= 5h`, `h < K` at
  `L = 400`, `h = 480`.

## Ledger

**Question.** A branch on `R2_open` with `(P-complete)`, `(P-sound)` and a
certificate, or an explicit shrinkage with a proved branch, or an
obstruction for a clearly stated interface class stronger than those on
record.

**Result.** No branch and no shrinkage. A new obstruction for the sub-read
interface class: no branch whose whole interface inspects, on every read,
only positions whose union has extent at most `L-1` is promise-certified on
a home class containing one of two explicit truths, both in
`C_506 cap R2_open` at `L = 400` (Theorem 3.2). Read-local content confined
to one interval of length `L-1` per read is sub-read; a full read-local de
Bruijn walk is not (Corollary 3.3). A quantitative frontier: every certified `m`-full-read
branch has `m >= 345` at `u = 3` (Proposition 4.2; necessary, not shown
tight). `R2_open` is nonempty for every `L >= 400` and every
`h in R2` (Theorem 2.2).

**Epistemic class.** The obstruction and the frontier are proved here
(mathematical proof with exact constants); the pair's membership and the
blindness lemma are imported audited; the finite instances are exact
computations. No branch, no lower bound for general algorithms, no
milestone completion.

**Assumptions.** Exactly `epsilon = 1/20` symmetric substitution; the
scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
Definitions V and P as in composition3 §3.2; `L >= 400` for the
`R2_open` statements.

**Evidence.** [verify_506_r2_open.py](verify_506_r2_open.py), 65 exact
checks, standard library only; the audited imports listed in §5.

**Failed approaches.** The sub-read interface (Theorem 3.2); the full
read-local de Bruijn profile, which is not sub-read (Corollary 3.3). Not
repeated here: the fixed-point
contraction, the capped trie DFS mass interface, the two non-search
interfaces, the finite `Clust` obstruction and the score self-check (§1.4).

**Recommended next packet.** An `m`-full-read branch on `R2_open` must have
`m >= 345` at `u = 3`; the natural next question is whether
the full-read content can be used in an `O(nL)` certificate that is not
fooled by the explicit pair, e.g. by a verifier that tests the exact `L`-mer
multiplicity structure of the candidate against the reads (the open
`(SUP)`/`(PSOUND)` direction of [r2-open-wspec-506.md](r2-open-wspec-506.md)
§5.5), with the pair of §2.1 as the first adversarial instance it must pass.

**Branch and commit.** `research/506-s50-r2open-20261215`, based on
`origin/optimal-noisy` at `e2d20e06`.

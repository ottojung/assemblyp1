# Hamming near-neighbour assignment in the `R2` middle band: an `O(L)`-query exact scheme on the diameter-2 subclass, the factor-complexity floor, and a trie obstruction (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **research note, partial result; independent audit repairs
applied.** Session 50, 2026-12-13, branch
`research/506-s50-nntriefix-20261213`, based on
`origin/research/506-s50-trie-20261213` (`07a52d28`) with
`origin/optimal-noisy` (`214a96ce`) merged in (signed merge `a02ab014`);
the note itself was first written on `research/506-s50-nnsearch-20261213`
(`9f7b7ad9`). Exactly `epsilon = 1/20` symmetric substitution throughout;
no other noise rate is considered. No Lean, no manuscript change, no
milestone completion. **`(SUP')` on all of `R2_open`, `(PSOUND)`, `X8'` and
milestone 2 remain open.** The independent joint audit
`r2-nntrie-audit-506.md` at `e8041c05`
(`origin/research/506-s50-nntrieaudit-20261213`) is PASS with repairs for
this note; all are applied here, each rechecked first. This note builds on
the audited [r2-sup3-506.md](r2-sup3-506.md) and
[x8-route-506.md](x8-route-506.md) on `origin/optimal-noisy`, on the sup4
audit (on `origin/research/506-s50-sup4audit-20261213`, `1e9206ed`), and on
the repaired assignment note [r2-assign-506.md](r2-assign-506.md) (its
independent audit is `r2-assign-audit-506.md` at `f16eeb0b`).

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
[verify_506_r2_nnsearch.py](verify_506_r2_nnsearch.py) (standard library and
`fractions.Fraction` only; exact `int`/`Fraction` arithmetic; no floating
point in any assertion; no randomness; 163175 exact checks). It checks the
finite instances and exact arithmetic named below: the shifted-overlap
identity and its Hamming counterexamples, the factor-complexity floor on
small primitive circular words (exhaustive over two and three letters) and
its sharp example, the `R2_small`/`R2_d2` arithmetic at `L = 400`, the
distance formula and the diameter-2 scan against brute force, the
`L = 2` failure and `L = 3` bound of Lemma 4.1, the `c_G` barrier
arithmetic, the `Ahat = A_S` mass at `L = 400`, the trie
counts, and the exact-agreement identity. It checks finite instances and
exact rational comparisons only; the universal statements are the arguments
in the text.

## 0. Verdicts, in packet order

| # | Packet item | Verdict |
|---|---|---|
| A | Worst-case word-RAM `O(nL)` assignment meeting the mass interface, on `R2_small` or on all of `R2` | **PARTIAL.** On `R2_small` it is **OPEN**; on the general `R2` it is **OPEN**. Proved here on the explicit, nonempty subclass `R2_d2` (every window within Hamming distance `2` of one fixed window): exact `NN(D1)` in `O(L)` worst-case query time after `O(hL)` preprocessing; with `Ahat = A_S` the one-component mass matrix is `1 x 1` and `theta_G = 1` exactly. The mass-matrix conditions hold with zero mass error, but `(I_5)`/`(I_6)` are not thereby satisfied: they also contain the proportion term `(M_G/h) t_P` and `gamma`, and here `c_G = \|A_S\| >= L+1 > 3` (Theorem 4.2, Lemma 4.4). On `R2_small` the cross-assignment matrix has at least `ceil((L+1)/3) = 134` rows at `L = 400` (Corollary 3.2) and no `O(L)` search is given. |
| B | `O(nL)` scheme on an explicit large subclass with a precise remainder | **DONE on `R2_d2`**, remainder `R2 \ R2_d2` (diameter `>= 3`). On the remainder the same preprocessing gives exact distances to all windows in `O(L)` per window (`O(hL)` per query), and the trie DFS is `O(L + V)`; `V = O(L)` is not proved. The subclass is large in `h`: `A^{h-1}C` lies in it for every `h` in the `R2` range (Proposition 4.5). |
| C | An exact lower bound or obstruction for a stated algorithm class | **DONE for the trie-enumeration class.** On `S = A^{h-1}C` and the read `Y = A^L` with budget `D >= 1`, a trie DFS that enumerates `N_D(Y)` visits `L+1 + L(L+1)/2 = 80601` nodes at `L = 400` (Proposition 5.1). The exact-agreement barrier is Theorem 3.2 of the repaired assignment note: `c_G t (19/20)^{L-tau}` with `c_G <= 3` on `R2_small`, conditional on Hypothesis 3.2a; its identity is re-derived exactly here (Sec. 5.3, verifier [G]). |

Nothing open is called proved. No lower bound on the general assignment
problem is claimed; Goal C is met only for the stated algorithm classes.

## 1. Setting, notation and the two subclasses

As in [r2-assign-506.md](r2-assign-506.md) Sec. 1.1 (repaired source, audit
`f16eeb0b`; definitions themselves audited elsewhere) and [r2-sup3-506.md](r2-sup3-506.md)
Sec. 1.1: `epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`;
`C_506 = C_506(L)` is the class of primitive circular DNA words `S` with
`h = |S| >= L >= 2` and singleton own-length `L`-spectrum fibre; `A_S` is the
set of distinct length-`L` windows, `m_w >= 1` their multiplicities,
`sum_w m_w = h`, `theta_w = m_w/h`; `d(w,w')` is Hamming distance. Fix
`L >= 400` and

```
tau = 8L/25 - 1,     G_tau = graph on A_S with edges d(w,w') < tau,
D1 = floor((tau-1)/2),     D3 = D1 - 2.
```

A **component** is a connected component of `G_tau`; its **size** `c_G` is
its number of windows and its **multiplicity** `M_G = sum_{w in G} m_w`
(sup3 R8). Distinct components are at pairwise distance `>= tau`.
`R2 = {ceil(6L/5) <= h < K}`, `K = ceil(L sqrt(V^L))`,
`V = 3307/3136`; `Kguard(L) = L 2^{ceil(L/25)} + L` with `K <= Kguard`;
`Bcap = Bcap_G(n,L,u) = max{L, max{b in Z : 30000 b^4 u <= nL}}` and
`Bcap_eff = min(Bcap, Kguard(L))`. The exact assignment tails are

```
p0 = P(Bin(L,1/20) > D3),      q = P(Bin(L,1/20) >= ceil(tau-2-D1)).
```

`R2_small` is the class of `r2-assign-506.md` Sec. 1.1: `S in R2`, every
component has size `<= 3` and diameter `<= 2`. Define here

```
R2_d2 = { S in C_506 cap R2 : diam(A_S) <= 2 },        (new)
```

where `diam(A_S) = max_{w,w' in A_S} d(w,w')`; there is no size restriction
in `R2_d2`.

At `L = 400` exactly: `tau = 127`, `D1 = 63`, `D3 = 61`,
`tau - 2 - D1 = 62 = D3 + 1`, `Kguard(400) = 26214800`, and

```
p0 = q = 4.094167145720555990... x 10^-15,
4.09 x 10^-15 < p0 < 4.1 x 10^-15,
Kguard(400) p0 = 1.07327... x 10^-7 < 1/4.
```

(Exact rational sums; the inequalities are checked in the verifier [C].)

## 2. Imports, with source and status

Each import is used only at its stated scope.

* **Scope lock.** `joint-input-linear-goal-506.md` (owner directive;
  controlling).
* **Definitions `C_506`, `R2`, `K`, `V`, `q_S`, `N*`, `R2_open`,
  `H_gamma3`, `R2_small`:** [r2-open-wspec-506.md](r2-open-wspec-506.md)
  Sec. 1.1, [r2-low-distance-next-506.md](r2-low-distance-next-506.md)
  Secs. 3.4-3.5 and [r2-sup3-506.md](r2-sup3-506.md) Sec. 1.1 (**audited**,
  repaired, independently re-audited on `origin/optimal-noisy`).
* **`Kguard` and `h < K <= Kguard`:** [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
  Sec. 1.4 (**audited**).
* **The assignment reduction, the mass interface and the barrier:**
  [r2-assign-506.md](r2-assign-506.md), the repaired note on
  `origin/optimal-noisy` (independent audit `r2-assign-audit-506.md` at
  `f16eeb0b`). I use its Lemma 2.1 (a nearby window certifies the
  component), Lemma 2.2 (with the hypothesis "if `G(Y)` is assigned":
  all-window `NN(D1)` guarantees the radius `D1`; `D3` is the
  one-representative-per-component radius; `tau-2-D1` is the conservative
  misassignment threshold, `tau-D1` the sharp one), Sec. 2.3 (`NN(D)` is
  the assignment task), Sec. 5 (the mass interface) and Theorem 3.2 (the
  exact-agreement barrier `c_G t (19/20)^{L-tau}` with `c_G <= 3` on
  `R2_small`, conditional on Hypothesis 3.2a). Its companion verifier is
  `verify_506_r2_assign.py`.
* **sup4 audit:** `r2-sup4-audit-506.md` on
  `origin/research/506-s50-sup4audit-20261213` (`1e9206ed`), an
  **independent audit**; I use only its verdict that the sup4 note's
  assignment lemmas are false and its counterexamples, which are
  re-derived in `verify_506_r2_assign.py`.
* **`R2_pair` nonemptiness context:** [r2-sup2-506.md](r2-sup2-506.md)
  (merged on `origin/optimal-noisy` with independent audit and repairs;
  **audited**). Its Lemma 6.1 is the nonemptiness claim for a pair-component
  subclass.
* **`A^m C` spectrum fibre:** [open-problem.md](../open-problem.md), "For
  each `2 <= L <= m-1`, the primitive circle `A^m C` has just one rotation
  class with the same spectrum". This is a repository source statement,
  not re-proved here.
* **Standard mathematics:** Hamming distance, the binomial distribution,
  Morse-Hedlund's theorem on factor complexity (stated and used in
  Lemma 3.1), the union bound, linear algebra over the rationals, tries.

## 3. Factor complexity: a floor on the number of windows

### 3.1 The shifted overlap is not an aligned agreement

Consecutive circular windows satisfy `w_{i+1}[0..L-1) = w_i[1..L)`: the
shared `(L-1)`-mer is **shifted** by one position. Hamming distance compares
positions with the same index, so this overlap bounds nothing:

* `S = ACAC`, `L = 3`: `w_0 = ACA`, `w_1 = CAC`, `d = 3 = L`;
* `S = (AC)^240`, `L = 400`, `h = 480`: `w_0 = (AC)^200`, `w_1 = (CA)^200`,
  `d = 400 = L`.

Hence the circular order of the windows gives no Hamming adjacency, and the
components of `G_tau` are not collapsed by it. (Both computations in the
verifier [A].) This also means that the packet's hint that consecutive
windows overlap in `L-1` letters cannot be used as a Hamming-closeness
structure; it is an overlap in the edit sense only.

### 3.2 The Morse-Hedlund floor

For a finite word `S` let `p(k)` be the number of distinct length-`k`
factors of the infinite periodic word `S^infty`. If `S` is circular of
length `h`, then `p(k)` is exactly the number of distinct length-`k` windows
of `S`, and `p(L) = |A_S|`.

**Lemma 3.1 (proved here from Morse-Hedlund).** Let `S` be primitive of
length `h >= L >= 1`. Then `|A_S| >= L + 1` if `L < h`, and `|A_S| = h` if
`L = h`.

*Proof.* `S^infty` has minimal period `h` exactly because `S` is primitive.
Morse-Hedlund's theorem (standard): if `p(k) <= k` for some `k`, then the
word is eventually periodic with period at most `k`. Suppose `L < h` and
`p(L) <= L`. Then `S^infty` is eventually periodic with period `p <= L`.
It also has period `h` everywhere, so it is eventually periodic with period
`g = gcd(h,p)`: on a sufficiently long tail both `h` and `p` are periods,
and Fine-Wilf (or the Euclidean argument) gives period `g` there. Since
`g | h`, the `h`-periodicity propagates the tail period to the whole word:
for every index `i` pick `i' = i + th >= N` in the tail; then
`S^infty_i = S^infty_{i'} = S^infty_{i'+g} = S^infty_{i+g}`. So the minimal period divides
`g <= p <= L < h`, a contradiction. Hence
`p(L) >= L + 1`. For `L = h`, distinct starts give distinct rotations
(otherwise `S` has a period `j - i < h`), so `p(h) = h`. `[]`

**Corollary 3.2 (proved here).** On `R2` one has `h >= ceil(6L/5) > L`, so
`|A_S| >= L + 1`. On `R2_small`, where every component has at most three
windows, for every `S in R2_small` the number of components is at least
`ceil((L+1)/3)`, i.e. `134`
at `L = 400`; the cross-assignment matrix of the mass interface has at
least that many rows and columns.

The floor is sharp: for `S = A^{h-1}C` with `h > L`,

```
A_S = {A^L} union {A^j C A^{L-1-j} : 0 <= j <= L-1},   |A_S| = L + 1,
```

because the `L` starts whose window contains `C` put it at the `L` distinct
offsets and all other starts give `A^L` (verifier [B]). Exhaustive checks
over primitive circular words on two letters up to `h = 12` and three
letters up to `h = 9` reproduce the bound and give no counterexample
(verifier [B]).

## 4. The assignment on the diameter-2 subclass

### 4.1 Size

**Lemma 4.1 (proved here, for `L >= 3`).** If `L >= 3` and `diam(W) <= 2`
for a set `W` of length-`L` words, then `|W| <= 6L + 1`.

*Proof.* Fix `w_0 in W` and put `E(w) = {p : w[p] != w_0[p]}` and
`eps(w) = |E(w)| <= 2`. For `w != w'`,

```
d(w,w') = |E(w) symdiff E(w')| + #{p in E(w) cap E(w') : w[p] != w'[p]} <= 2.
```

If `E(w), E(w')` are disjoint `2`-sets, the first term is `4`, impossible;
so the family of `2`-sets is pairwise intersecting. A pairwise intersecting
family of `2`-sets is a star (all sets contain a common point) or a triangle
(three sets on three points). In a star, two members `{p,q}`, `{p,r}` with
`q != r` force `w[p] = w'[p]` (else the distance exceeds `2`), so all star
members share the letter at `p`: at most `3(L-1)` of them (one per second
position and third letter). If the family of `2`-sets is a single set
`{p,q}`, its members are at most `9` words (three letters at `p`, three at
`q`), the compatible `1`-set words at most `6` (only positions `p` and `q`
are possible), and `E = {}` at most one: `1 + 6 + 9 = 16 <= 6L + 1` for
`L >= 3`. A triangle has at most `3`
members. The `1`-sets contribute at most `3L`, and `E = {}` at most one. In
the star case with at least two `2`-sets the total is
`1 + 3L + 3(L-1) + 3 = 6L + 1`. `[]`

The bound is false at `L = 2`: all `16` dinucleotides are pairwise at
Hamming distance at most `2`, while `6L + 1 = 13`; the single-set star
case is exactly this `16`-word family (the `9` words differing from `w_0`
at both positions, the `6` differing at exactly one, and `w_0`). The exact
maximum clique is `16` at `L = 2` and `16 <= 19` at `L = 3` (verifier
[E2]).

### 4.2 Exact `O(L)` queries

**Theorem 4.2 (proved here).** Let `Ahat` be a recovered window set with
`diam(Ahat) <= 2`. After `O(|Ahat| L)`-time preprocessing there is an exact
deterministic word-RAM procedure that, on any read `Y`, returns a window
`w in Ahat` with `d(Y,w) <= D` if one exists (and reports that none exists
otherwise) in `O(L + |Ahat|) = O(L)` worst-case time. With `D = D1` this is
`NN(D1)` on `Ahat`.

**Algorithm 4.3.** Preprocess: fix `w_0 in Ahat`; for every `w in Ahat`
store the list `E(w) = ((p, w[p]))_{p in E(w)}` (length at most `2`).
Query `Y`: compute the bit array `Dset(p) = [Y[p] != w_0[p]]` and
`d_0 = |{p : Dset(p)}|` in `O(L)`.
1. If `d_0 <= D`, return `w_0`.
2. For every stored `w`, compute
   `d = d_0 + sum_{(p,c) in E(w)} (Dset(p) ? -1 : +1) + #{p in E(w) : Dset(p) and Y[p] != c}`
   and return the first `w` with `d <= D`.
3. If no window qualifies, report none.

*Proof.* The displayed sum is exactly
`|Dset symdiff E(w)| + #{p in Dset cap E(w) : Y[p] != w[p]} = d(Y,w)`, by
the case analysis of Lemma 4.1 (checked exhaustively on small instances in
the verifier [E]). If `d_0 > D + 2` then `d(Y,w) >= d_0 - d(w_0,w) >= d_0 - 2 > D`
for every `w`, so step 3 is exact. Otherwise every window is tested with its
exact distance, so the returned window is exact, and one is found whenever
one exists. Work: `O(L)` for `Dset` and `d_0`, then `O(1)` per window because
`|E(w)| <= 2` and `Dset` membership is an array lookup; `|Ahat| <= 6L+1` by
Lemma 4.1 (which needs `L >= 3`; here `L >= 400`). The preprocessing is `O(|Ahat| L) = O(L^2) <= O(hL)` because
`h >= L` on `R2`. `[]`

### 4.3 The mass interface on `R2_d2`

**Lemma 4.4 (proved here).** Let `Ahat = A_S` (support recovered) with
`diam(Ahat) <= 2`. At `L >= 400` (`2 < tau`) `G_tau` on `Ahat` has exactly
one component, with `M_G = h` and `theta_G = 1` exactly. The
cross-assignment matrix of [r2-assign-506.md](r2-assign-506.md) Sec. 5 is
the `1 x 1` matrix `[a]`, `a = P(a read is assigned)`; with `NN(D1)`,
`a >= 1 - p0`, hence `||A^{-1}||_inf = 1/a <= 1/(1-p0) < 2 < 8/3`, and the
plug-in bias is at most `p0/(1-p0) < 10^-14` at `L = 400`. The estimator
`theta_hat = 1` is exact for `theta_G` (error `0 <= Delta` for every
`Delta > 0`), because `theta_G = sum_{w in G} m_w/h = 1` is known without
`h`, whereas `M_G = h` is not. The mass-matrix conditions hold with zero
mass error, but `(I_5)`/`(I_6)` are not thereby satisfied: they also
contain the proportion term `(M_G/h) t_P` and `gamma`, and here
`c_G = |A_S| >= L+1 > 3`, so the `c_G <= 3` barrier and the `R2_small`
interface do not apply.

*Proof.* Any two windows are at distance at most `2 < tau`, so they are in
one component; since `Ahat = A_S`, the component contains every window with
its multiplicity, so `M_G = sum_w m_w = h` and `theta_G = M_G/h = 1`.
Because every read comes from the only component, `theta_G = 1` is known
exactly even though `h` (hence `M_G`) is not. A read from the unique
component has its own window within `D1` whenever its substitution count is
at most `D1`, i.e. except with probability `p0`; hence `a >= 1 - p0`. The
proportion term is `(M_G/h) t_P = t_P > 0`, not zero, and `gamma >= 0`
(sup5 Sec. 8). The remaining assertions are `p0 < 1/2` and arithmetic
(verifier [C], [D]). `[]`

### 4.4 Nonemptiness and relation to `R2_small`

**Proposition 4.5 (proved here, membership cited).** For every `L >= 400`
and every `h` with `ceil(6L/5) <= h < K`, the truth `S = A^{h-1}C` lies in
`C_506 cap R2` and has `diam(A_S) = 2` and `|A_S| = L+1`; hence
`R2_d2` is nonempty.

*Proof.* The window set is the one displayed in Sec. 3.2: `A^L` and the `L`
words with `C` at offset `j`. Any two of them are at distance at most `2`
(through `A^L`) and two different `C`-offsets are at distance exactly `2`.
The spectrum fibre is the cited statement of
[open-problem.md](../open-problem.md), which applies because
`h >= ceil(6L/5) >= L+2` for `L >= 400`; `h >= ceil(6L/5)` gives `R2`'s
lower bound and `h < K` its upper bound. `[]`

`R2_d2` and `R2_small` are disjoint: on `R2_d2` the unique component has
`c_G = |A_S| >= L+1 > 3` windows, while `R2_small` caps component size at
`3`. Thus the `O(L)` solution above does not cover the sup3 home class, and
the `c_G <= 3` barrier does not apply on `R2_d2`; on `R2_small` the
assignment is open.

## 5. The general case and a trie obstruction

### 5.1 The trie search, restated

Algorithm 4.2 of [r2-assign-506.md](r2-assign-506.md) (repaired: "and stop
after the first terminal") builds the trie of `A_S` (`O(hL)` nodes and
time) and runs, for a read `Y`, a DFS with mismatch budget `D1`: at depth
`p` with budget `b`, the child labelled `Y[p]` is followed with budget `b`,
every other child with budget `b-1` if `b >= 1`.
The visited nodes are exactly the prefixes `P` of stored windows with
`d(P, Y[0..p)) <= D1`; the work is `O(L + V)` with `V` the number of
visited nodes, `V <= h(L+1)`.

### 5.2 An exact obstruction for the enumeration variant

**Proposition 5.1 (proved here).** Let `S = A^{h-1}C`, `h > L`, `Y = A^L`
and `D >= 1`. A trie DFS that enumerates `N_D(Y)` (the enumeration
variant: "collect every terminal reached", without the early stop of the
repaired Algorithm 4.2) visits

```
V = (L+1) + L(L+1)/2 = 80601   at L = 400
```

nodes.

*Proof.* The trie nodes are the prefixes of the `L+1` windows. They are
`A^p` for `0 <= p <= L` (`L+1` nodes) and `A^j C A^{p-j-1}` for
`0 <= j < p <= L` (`sum_{j=0}^{L-1} (L-j) = L(L+1)/2` nodes). Every node at
depth `p` is at distance at most `1 <= D` from `Y[0..p) = A^p` (the `A`-nodes
are at distance `0`, the others differ only at the `C`), so all are visited
with budget `D`. `[]` (The count is checked for `L <= 8` by explicit trie
construction in the verifier [F].)

**Remark 5.2 (the obstruction is to enumeration only).** On the same
instance, a DFS that stops at the first terminal and orders the exact child
first reaches `A^L` after `L+1` nodes (verifier [F]). So Proposition 5.1
does not obstruct the early-terminating search; `V = O(L)` for that variant
on general `R2` remains open (Question 4.6 of
[r2-assign-506.md](r2-assign-506.md)).

### 5.3 The exact-agreement barrier

An exact-agreement scheme certifies a component by exhibiting a stored window `w'` and a fixed position set `S` with `Y|_S = w'|_S`. For `s ~ Bin(L,1/20)` the identity

```
E[ C(L-s,k)/C(L,k) ] = (19/20)^k,    k = |S|,
```

is re-derived exactly in the verifier [G] for `L <= 8` and all `k`. Theorem 3.2 of [r2-assign-506.md](r2-assign-506.md) (repaired; audit `f16eeb0b`) then gives agreement probability at most `t(19/20)^{L-tau}` for `t` fixed sets, and for a scheme that assigns the certified component without further verification, correct-assignment probability at most `c_G t (19/20)^{L-tau} <= c_G t 2^{-L/20}` with `c_G <= 3` on `R2_small` (conditional on Hypothesis 3.2a). At `L = 400`: `L - tau = 274`, `(19/20)^274 = 7.875... x 10^-7 < 2^-20 = 9.536... x 10^-7`; with `t = D1+1 = 64` the first bound is `5.04... x 10^-5`, and with `c_G = 3` (the worst case on `R2_small`) it is `1.512... x 10^-4 < 1/5000`. This is a barrier to exact-agreement certification; the diameter-2 scheme of Sec. 4 is not in that class (it computes full Hamming distances).

## 6. What this does not do

* It does not solve `NN(D1)` on general `R2`, nor on `R2_small`; `V = O(L)` is open for the early-terminating trie DFS, and no other `O(L)`-query structure is given there.
* It does not compute the cross-assignment matrix on `R2_small` (`r` up to `h`); on `R2_d2` the matrix is trivial (`1 x 1`) with `Ahat = A_S`, which does not by itself verify `(I_5)`/`(I_6)`.
* It does not prove `(SUP')`, `(PSOUND)`, `X8'` or milestone 2, and it does not claim any lower bound on the general assignment problem.
* It does not use `R2_d2` membership beyond the exact window set of `A^{h-1}C`; the `C_506` membership of that example is the cited source statement.

## 7. What is proved, imported, finite, open

**Proved here.** Lemma 3.1 (Morse-Hedlund floor), Corollary 3.2, Lemma 4.1 (size bound, `L >= 3`), Theorem 4.2 with Algorithm 4.3 (exact `O(L)` query on diameter 2), Lemma 4.4 (mass on `R2_d2`, with `Ahat = A_S`), Proposition 4.5 (nonemptiness), Proposition 5.1 (trie obstruction).

**Imported (audited scopes).** Definitions; `Kguard` and `h < K <= Kguard`; sup2's `R2_pair` nonemptiness context; sup3 and x8-route at their audited scopes.

**Imported (repaired, independently audited).** The assignment reduction and mass interface of [r2-assign-506.md](r2-assign-506.md) (Lemmas 2.1-2.2 with assignedness, Sec. 2.3, Sec. 5, Theorem 3.2 with `c_G <= 3` on `R2_small` and Hypothesis 3.2a), repaired per `r2-assign-audit-506.md` at `f16eeb0b`; the sup4 audit is an independent audit, not a proof.

**Finite computations (evidence only).** The verifier's blocks [A]-[G]; in particular the exhaustive factor-complexity checks and the brute-force comparisons of Algorithm 4.3.

**Open.** `NN(D1)` in `O(L)` worst-case query on general `R2` and on `R2_small`; the exact mass matrix on `R2_small`; `V = O(L)` for the early-terminating DFS; `(SUP')` on all of `R2_open`; `(PSOUND)`; `X8'`; milestone 2.

## Ledger

* **Question.** In the `R2` middle band at exactly `epsilon = 1/20`, after
  the assignment reduction to Hamming near-neighbour search at radius
  `D1 = floor((tau-1)/2)`: is there a worst-case word-RAM `O(nL)`
  assignment meeting the mass interface, on `R2_small`, on all of `R2`, or
  on an explicit subclass; and what exact obstruction exists for a stated
  algorithm class?
* **Result.** A partial answer. On the diameter-2 subclass `R2_d2` (every
  window within Hamming distance 2 of one fixed window, nonempty for every
  `h` in the `R2` range via `A^{h-1}C`) the assignment is exact in `O(L)`
  worst-case query after `O(hL)` preprocessing; with `Ahat = A_S` the mass
  matrix is `1 x 1` and `theta_G = 1` exactly, so the mass-matrix
  conditions hold with zero mass error, but `(I_5)`/`(I_6)` are not thereby
  satisfied (they also contain the proportion term `(M_G/h) t_P` and
  `gamma`, and `c_G = |A_S| >= L+1 > 3`). On `R2_small` and general `R2`
  the assignment remains open; there are at least `ceil((L+1)/3) = 134`
  components on `R2_small` at `L = 400` because the Morse-Hedlund floor
  gives `|A_S| >= L+1`. The trie enumeration variant visits `80601` nodes
  at `L = 400` on `A^{h-1}C`, an exact obstruction to that class; the
  early-terminating variant is `O(L)` on the same instance. `V = O(L)` in
  general is open.
* **Epistemic class.** Proved analytic statements (Lemma 3.1 from the
  standard Morse-Hedlund theorem, Lemma 4.1, Theorem 4.2, Lemma 4.4,
  Propositions 4.5 and 5.1) plus exact finite computations in the companion
  verifier (163175 checks); imports at their audited scopes, with
  `r2-assign-506.md` the repaired version (audit `f16eeb0b`). No Lean, no
  general lower bound, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `L >= 400`; `u >= 3`; `S in C_506`; the definitions of Sec. 1; the word-RAM
  model with exact dictionaries; for the mass statement, the recovered set
  is `Ahat = A_S` and has diameter at most 2.
* **Evidence.** Secs. 3-5; [verify_506_r2_nnsearch.py](verify_506_r2_nnsearch.py)
  (163175 exact checks; the audit-repair checks are in [C], [D] and [E2]); [r2-assign-506.md](r2-assign-506.md) (repaired,
  audit `f16eeb0b`);
  the sup4 audit; [r2-sup3-506.md](r2-sup3-506.md) and
  [x8-route-506.md](x8-route-506.md) (audited).
* **Failed approaches.** Consecutive circular windows as a Hamming
  connectivity structure: the shared `(L-1)`-mer is shifted, and
  `(AC)^240` at `L = 400` has consecutive distance `400 = L`, so components
  are not collapsed. Brute force over all windows: `O(|A_S| L) = O(hL)`
  per read. Random exact-agreement filters with verification: the success
  probability per set is `(19/20)^m`, while keeping the expected false
  candidates `h(1-tau/L)^m` bounded forces `m = Omega(L)` for
  `h = 2^{Omega(L)}`, leaving an exponentially small success probability per
  set and hence exponentially many sets (the trade-off of Theorem 3.2).
* **Recommended next packet.** (i) Decide Question 4.6 for the
  early-terminating trie DFS: an `O(L)`-query structure on general `R2`, or
  a word-RAM lower bound for it. (ii) Extend the diameter-2 scan to the
  component-wise setting of `R2_small`: a `tau`-separated filter that finds
  the read's component among `r = Omega(L)` candidates in `O(L)`, and the
  exact cross-assignment matrix there. (iii) Decide whether the
  diameter-`d` scan generalises with `O(L)` work for `d = O(1)` (the pattern
  family bound is `O(L^{d-1})`).
* **Branch and commit.** `research/506-s50-nntriefix-20261213`, based on
  `origin/research/506-s50-trie-20261213` (`07a52d28`) with
  `origin/optimal-noisy` (`214a96ce`) merged (signed, `a02ab014`); this
  note and `verify_506_r2_nnsearch.py` are committed on the branch (signed),
  not merged.

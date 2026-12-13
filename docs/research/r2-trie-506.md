# The all-read assignment step in the `R2` middle band: an exact `omega(L)` obstruction for the early-terminating trie DFS from de Bruijn truths (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **research note, partial result; independent audit repair
applied.** Session 50, 2026-12-13, branch
`research/506-s50-nntriefix-20261213`, based on
`origin/research/506-s50-trie-20261213` (`07a52d28`) with
`origin/optimal-noisy` (`214a96ce`) merged in (signed merge `a02ab014`).
Exactly `epsilon = 1/20` symmetric substitution throughout; no
other noise rate is considered. No Lean, no manuscript change, no milestone
completion. **`(SUP')` on all of `R2_open`, `(PSOUND)`, `X8'` and milestone 2
remain open.** The independent joint audit `r2-nntrie-audit-506.md` at
`e8041c05` (`origin/research/506-s50-nntrieaudit-20261213`) is PASS with
repairs; the one repair to this note is applied here, each claim rechecked
first: the no-terminal obstruction is **worst-case only**, and its
probability under the read distribution is stated in Lemma 2.3. This note
answers Question 4.6 of
[r2-assign-506.md](r2-assign-506.md) (whose source is **unaudited**; its
independent audit at `f16eeb0b` on
`origin/research/506-s50-assignaudit-20261213` is cited by branch and commit
because it is not on this branch) only for the early-terminating trie DFS, in
the negative, with an exact count. The general existence question for other
algorithms is not decided here.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion finite check: [verify_506_r2_trie.py](verify_506_r2_trie.py)
(standard library only; exact `int` and `Fraction` arithmetic; no floating
point in any decision; no randomness; 7261 exact checks). It checks the
finite instances named below: the FKM de Bruijn sequences up to order 13,
the factor-complexity
formula, the singleton-fibre property by exhaustive enumeration on small
instances, the trie DFS counts on small instances (including the failure of
the per-read form of the lower bound), the `R2` membership arithmetic for
`400 <= L <= 700`, the exact integer inequality used for all `L`, the
`L = 400` instance, and the read-model probabilities (normalisation, full
support, `P(no terminal) <= P(Bin(L,1/20) > D)`, and the exact tail at
`L = 400`). It checks finite instances and exact arithmetic only; the
universal statements are the arguments in the text.

## 0. Verdicts, in packet order

| # | Packet item | Verdict |
|---|---|---|
| A | Question 4.6 for the early-terminating trie DFS: is `V = O(L)`? | **NO, refuted on an explicit family (worst case).** For every `L >= 400` there is an explicit truth `S` in `C_506(L) cap R2` (a binary de Bruijn sequence of order `m = ceil(log2(6L/5)) + ceil(L/100)`) and a read `Y` with no window within `D1`, on which the early-terminating trie DFS visits at least `(D1-m+2) 2^m - 1` nodes (Theorem 3.3). At `L = 400`: `425983 = 1064.9575 L`. Such a read has probability at most `P(Bin(L,1/20) > D1) = 3.1596... x 10^-16` under the read distribution at `L = 400` (Lemma 2.3), so this is a worst-case obstruction, not an expectation or high-probability one. On the FKM instance and `Y = A^400` the count is exactly `1004559` (Sec. 4, verifier [F]). |
| B | Question 4.6 for general algorithms | **PARTIAL.** **YES on `R2_d2`**: the diameter-2 scan of [r2-nnsearch-506.md](r2-nnsearch-506.md) Theorem 4.2 answers exact `NN(D1)` in `O(L)` worst-case query after `O(hL)` preprocessing. **OPEN on `R2_small`** and on general `R2`; this note removes the trie DFS as a candidate there but gives no other algorithm and no lower bound on all algorithms. |
| C | Mass interface as repaired sup5/sup6 state it | **NOT MET by the trie route.** Even with `V = O(L)`, the cross-assignment matrix of the trie assignment is not known to be computable in `O(nL)` (r2-assign Sec. 5.4, unaudited). No option-(a) claim is made. The sup5/sup6 interface is restated from [r2-sup5-506.md](r2-sup5-506.md) Sec. 8 and [r2-sup6-506.md](r2-sup6-506.md) Sec. 3 (audited, repaired) in Sec. 5. |

Nothing open is called proved. No lower bound on the general assignment
problem is claimed; the obstruction is to one stated algorithm class, as the
packet permits.

## 1. Setting, notation and imports

As in [r2-assign-506.md](r2-assign-506.md) Sec. 1.1 (**unaudited** source;
definitions themselves audited elsewhere) and [r2-sup3-506.md](r2-sup3-506.md)
Sec. 1.1: `epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`;
`C_506 = C_506(L)` is the class of primitive circular DNA words `S` with
`h = |S| >= L >= 2` and singleton own-length `L`-spectrum fibre; `A_S` is the
set of distinct length-`L` windows, `m_w >= 1` their multiplicities,
`sum_w m_w = h`; `d(w,w')` is Hamming distance. Fix `L >= 400` and

```
tau = 8L/25 - 1,     G_tau = graph on A_S with edges d(w,w') < tau,
D1 = floor((tau-1)/2) = floor(4L/25) - 1,     D3 = D1 - 2.
```

`R2 = {ceil(6L/5) <= h < K}`, `K = ceil(L sqrt(V^L))`, `V = 3307/3136`.
`R2_small` (sup5/sup6 Sec. 1.2) is the part of `R2` where every component of
`G_tau` has at most three windows and diameter at most two; `R2_d2` (the
nnsearch note) is the part where `diam(A_S) <= 2` globally. For a circular
word `S`, `p_S(k)` denotes the number of distinct length-`k` factors of `S`
equivalently the number of trie nodes of `A_S` at depth `k`, for `0 <= k <= L`.

### 1.1 Imports, with source and status

* **Scope lock.** `joint-input-linear-goal-506.md` (owner directive;
  controlling).
* **Definitions** `C_506`, `R2`, `K`, `V`, `R2_open`, `R2_small`:
  [r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 1.1,
  [r2-low-distance-next-506.md](r2-low-distance-next-506.md) Secs. 3.4-3.5
  and [r2-sup3-506.md](r2-sup3-506.md) Sec. 1.1 (**audited**, repaired,
  independently re-audited on `origin/optimal-noisy`).
* **The assignment reduction, the trie DFS, the mass interface:**
  [r2-assign-506.md](r2-assign-506.md) at `67d87dee`, **UNAUDITED**. I use
  Lemma 2.1, Lemma 2.2 (in the audited form below), Sec. 2.3, the trie
  Algorithm 4.2/Lemmas 4.3-4.4 and Sec. 5, with that status.
* **The independent audit of the above:** `r2-assign-audit-506.md` at
  `f16eeb0b` on `origin/research/506-s50-assignaudit-20261213`, an
  **independent audit**. The corrected statements used here: Lemma 2.2
  needs the hypothesis "if `G(Y)` is assigned"; all-window `NN(D1)`
  guarantees radius `D1` (the radius `D3` belongs to the
  one-representative-per-component rule); the exact-agreement barrier's
  correctness bound carries a factor `c_G <= 3` on `R2_small`; the trie DFS
  is correct with `O(hL)` preprocessing and `O(L+V)` per read, and `V = O(L)`
  is open.
* **The diameter-2 scan and the enumeration obstruction:**
  [r2-nnsearch-506.md](r2-nnsearch-506.md) on this branch (**unaudited**),
  Secs. 3-5.
* **`R2_small`, `(I_5)`, sup5 assignment and mass interface:**
  [r2-sup5-506.md](r2-sup5-506.md) (audited, repaired; its Sec. 5 block
  assignment is the sup4 rule re-derived and has the pigeonhole defect
  recorded in the assign note and its audit: one mismatch at position `D1`
  lies in every one of the `D1+1` overlapping blocks).
* **`(I_6)`, the repaired variance bound:** [r2-sup6-506.md](r2-sup6-506.md)
  (audited, repaired; its Lemma 2.1).
* **Standard mathematics:** de Bruijn sequences exist for every order over a
  two-letter alphabet (FKM/prefer-one construction), Hamming distance,
  Morse-Hedlund factor complexity, tries, Eulerian circuits.

## 2. The exact lower bound for a read with no terminal

**Lemma 2.1 (all shallow nodes are visited when there is no terminal).** Let
`S` be a circular word with `h = |S| >= L`, let `D >= 0`, and let `Y` be a
read with `N_D(Y) = {w in A_S : d(Y,w) <= D} = empty`. Then the
early-terminating trie DFS with budget `D` visits every trie node at depth
`p <= min(D,L)`, and hence

```
V >= sum_{p=0}^{min(D,L)} p_S(p).
```

*Proof.* A terminal is a full window at depth `L`, so with no terminal the
DFS never stops early and visits every node whose prefix has mismatch count
at most `D`. Every prefix of depth `p <= D` has mismatch count at most `p <=
D`, and `p <= L` by the trie depth. `[]`

**Remark 2.2 (the per-read form is false).** The statement is not true for
reads that have a terminal: the DFS is depth-first, so it can reach a
terminal in one branch and stop before visiting a shallow node of a later
branch. The verifier [D] exhibits this on small de Bruijn instances. This is
why Lemma 2.1 is stated for `N_D(Y) = empty`, which is a legitimate input
(Definition 2.3 of r2-assign includes the empty answer), and why the exact
counts in Secs. 3-4 are for such reads.

**Lemma 2.3 (counting; the no-terminal obstruction is worst-case only).**
The number of length-`L` words within Hamming distance `D` of some window is
at most `h * sum_{i=0}^D C(L,i) 3^i`. If this is `< 4^L`, a length-`L` word
with `N_D(Y) = empty` exists; in fact all but that fraction of length-`L`
words are such. Under the read distribution, however, a read with no window
within `D1` has probability at most `P(Bin(L,1/20) > D1)`, which is
`3.1596... x 10^-16` at `L = 400`: the obstruction is worst-case only
(positive probability, no expectation or high-probability obstruction).

*Proof.* The Hamming ball of radius `D` around one word has
`sum_i C(L,i) 3^i` words over a four-letter alphabet; union over the `h`
windows. For the read-distribution bound: a read is a copy of some window
with `s` substituted positions, `s ~ Bin(L,1/20)`; if `s <= D1` its own
window is within `D1`, so a read with no window within `D1` has `s > D1`.
`[]`

For the parameters of Sec. 3 the inequality holds with room to spare. At
`L = 400`: `h = 8192`, the ball has
`sum_{i<=63} C(400,i)3^i < 2^353`, and `8192 * 2^353 < 2^366 < 2^800 = 4^400`
(exact, verifier [E]). Uniformly for `L >= 400`, `D1 >= 4L/25 - 2 >=
0.155L` and

```
sum_{i<=D1} C(L,i) 3^i <= (D1+1) C(L,D1) 3^{D1}
  <= (D1+1) (3eL/D1)^{D1} <= (L+1) 64^{4L/25},
```

using `3eL/D1 <= 3e/0.155 < 64`; with
`m <= L/100 + log2 L + 3` this gives
`log2(h * ball) <= 0.01L + log2 L + 3 + log2(L+1) + 0.96L < 2L = log2 4^L`
for `L >= 400`.

## 3. The de Bruijn family

Fix `m >= 1` and let `S_m` be a binary de Bruijn sequence of order `m`: a
circular word of length `h = 2^m` over `{A,C}` in which every binary `m`-mer
occurs exactly once. Such sequences exist for every `m` (FKM construction,
implemented exactly in the verifier [A] for `m <= 13`). Write `h = 2^m`.

**Lemma 3.1 (`S_m in C_506(L)` for `L >= m+1`).** For `L >= m+1`, `S_m` is
primitive and has singleton own-length `L`-spectrum fibre.

*Proof.* (i) If `S_m` had period `d < h`, it would have at most `d < h`
distinct `m`-mers, contradiction. (ii) Every length-`L` window determines its
first `m`-mer, so the `h` windows of `S_m` are distinct and each has
multiplicity one in the spectrum; the total multiplicity `h` also forces any
`T` with the same spectrum to have length `h`. Every `(L-1)`-mer of `S_m`
contains an `m`-mer (as `L-1 >= m`), so all `h` of them at different
positions are distinct as well. In the de Bruijn graph of the spectrum,
vertices are these `(L-1)`-mers and edges are the `L`-windows; every vertex
has out-degree one and in-degree one, so the graph is a disjoint union of
directed cycles. A circular word `T` with the same `L`-spectrum traverses
every edge once as a closed walk, which lies in one connected component;
hence the graph is one cycle and `T` is a rotation of `S_m`. The fibre is one
rotation class. `[]`

**Lemma 3.2 (exact factor complexity).** For `0 <= k <= m`,
`p_{S_m}(k) = 2^k`; for `m <= k <= L`, `p_{S_m}(k) = 2^m = h`.

*Proof.* For `k <= m` every `k`-mer occurs. For `k >= m`, a `k`-mer
determines its first `m`-mer, hence its start position, so all `h` starts
give distinct `k`-mers (using `k <= L`). `[]`

**Theorem 3.3 (`R2` membership and the exact count).** Let `L >= 400` and
`m = m(L) = ceil(log2(6L/5)) + ceil(L/100)`, `h = 2^m`,
`D1 = floor(4L/25) - 1`. Then `S_m in C_506(L) cap R2`, `D1 >= m`, and for
every read `Y` with `N_{D1}(Y) = empty` the early-terminating trie DFS
visits at least

```
V >= (D1 - m + 2) 2^m - 1
```

nodes, exactly all `sum_{p=0}^{D1} p_{S_m}(p)` nodes at depths at most
`D1`. At `L = 400`: `m = 13`, `h = 8192`, `D1 = 63`, `V >= 425983`.

*Proof.* For `L >= 400`, `m <= L/100 + log2 L + 3 < L` and
`D1 >= 4L/25 - 2 >= L/100 + log2 L + 3 >= m` (because `0.15L >= log2 L + 5`
at `L = 400` and the left side grows faster); Lemma 3.1 gives `C_506(L)`.
`h = 2^m >= 6L/5`
because `m >= log2(6L/5)`, so `h` is above `R2`'s lower end. For the upper
end, `m <= log2(6L/5) + L/100 + 2`, so
`h <= (24L/5) 2^{L/100}`; and `V^{250} = (3307/3136)^{250} > 2^{19}`
(exact integer inequality, verifier [E]) gives `V^{L/2} > 2^{0.038L}`.
Since `log2(24/5) < 19/8` and `19/8 + 0.01L < 0.038L` for `L > 84.82`,
`h < L V^{L/2} <= K`. Lemma 2.1 and Lemma 3.2 give
`sum_{p=0}^{D1} p(p) = (2^{m+1}-1) + (D1-m)2^m = (D1-m+2)2^m - 1`. `[]`

**Corollary 3.4 (`V` is exponential, not `O(L)`).** Along this family
`V >= (D1-m+2)2^m - 1 = Omega(L 2^{L/100}) = 2^{Omega(L)}`, while `L` is
the query parameter. In particular `V/L -> infinity`, and no ordering of
the trie children avoids the count on a no-terminal read.

## 4. The exact total at `L = 400`

For the FKM de Bruijn sequence of order 13 and the read `Y = A^400`, no
window of `A_S` is within `D1 = 63` (the verifier computes
`N_L = |N_63(Y)| = 0` exactly), so the DFS cannot stop early. Counting the
visited nodes depth by depth, using `p(p) = min(2^p, 8192)` for `p <= 63` and
the distinctness of all `p`-prefixes for `p >= 13`:

```
V = sum_{p=0}^{63} p(p)
  + sum_{p=64}^{399} #{i : d(S[i..i+p), A^p) <= 63}
  + N_400,   N_400 = #{i : d(S[i..i+400), A^400) <= 63} = 0
  = 1004559        (exact finite computation, verifier [F]),
```

which is `2511.3975 L`. The guaranteed part of Theorem 3.3 is the `425983`
nodes at depths at most `63` (`1064.9575 L`). These are exact integer
computations at the `R2`-scale instance (`h = 8192 < K`), not asymptotic
evidence; the asymptotic statement is Corollary 3.4.

## 5. What this decides, and the mass interface

**Question 4.6.** It asks (r2-assign Sec. 4.6) whether a deterministic
word-RAM algorithm with `O(hL)` preprocessing and `O(L)` query time solves
`NN(D1)` for every `tau`-separated window set `A_S` with components of
diameter at most two. This note shows that the early-terminating trie DFS is
not such an algorithm on `R2`: its visited-node count is `2^{Omega(L)}` on
an explicit `C_506 cap R2` family and on no-terminal reads. Under the read
distribution such a read has probability at most
`P(Bin(L,1/20) > D1) = 3.1596... x 10^-16` at `L = 400` (Lemma 2.3), so the
obstruction is **worst-case only**: positive probability, but no
expectation or high-probability obstruction. It does not show that no
algorithm exists. What is known about the answer:

* `R2_d2` (global diameter at most two): **YES**, by the exact `O(L)` scan
  of r2-nnsearch Theorem 4.2, with `O(hL)` preprocessing; the mass matrix
  there is `1 x 1` with `theta_G = 1` (r2-nnsearch Lemma 4.4). Both notes are
  unaudited.
* `R2_small` and general `R2`: **OPEN** for algorithms other than the trie.
  Note that `R2_small` is the class where the mass interface has `c_G <= 3`
  (sup5/sup6); the de Bruijn family is not claimed to lie in `R2_small`
  (its components are not analysed).

**Mass interface.** As repaired sup5/sup6 state it: with `A_{ji}` the
probability that a read from a window of component `i` is assigned to `j`,
one needs `A = D + O`, `D_{jj} >= 1-p0`, `O_{ji} <= q`,
`rho = hq/(1-p0) <= 1/4`, and the accuracy inequality (`I_5` in
[r2-sup5-506.md](r2-sup5-506.md) Sec. 8, with `gamma`; `(I_6)` in
[r2-sup6-506.md](r2-sup6-506.md) Sec. 3 with the repaired variance). The
sup5 assignment is the representative block rule, and its pigeonhole step
fails (a mismatch at `D1` lies in every overlapping block; recorded in
r2-assign Sec. 2.2 and its audit). The trie assignment gives the correct
radius but its transition matrix is not known to be computable in `O(nL)`
(r2-assign Sec. 5.4, unaudited), so the trie does not meet the interface even
conditionally on `V = O(L)`. No option-(a) claim is made in this note.

## 6. What is proved, imported, finite, open

**Proved here.** Lemma 2.1 (exact lower bound for no-terminal reads),
Remark 2.2 (scope counterexample, finite), Lemma 2.3 (counting and the
read-model bound), Lemma 3.1
(`C_506` membership of de Bruijn truths), Lemma 3.2 (factor complexity),
Theorem 3.3 (`R2` membership and the exact count), Corollary 3.4.

**Imported (audited scopes).** Definitions; `R2_small`; sup5 Sec. 8 and
sup6 Sec. 3 forms (sup5/sup6 audited and repaired on `origin/optimal-noisy`).

**Imported with status UNAUDITED.** The assignment reduction, trie
correctness/work and Question 4.6 of r2-assign; the diameter-2 scan and the
enumeration obstruction of r2-nnsearch; the independent audit's corrections
are themselves an audit, cited at their branch and commit.

**Finite computations (evidence only).** The verifier's 7261 checks: FKM de
Bruijn sequences to order 13, exhaustive fibre checks for `(m,L) =
(3,4..7), (4,5..6)`, trie DFS counts on small instances, `R2` arithmetic for
`400 <= L <= 700`, the `L = 400` exact total, and the read-model
probabilities including the exact tail `3.1596... x 10^-16` at `L = 400`.

**Open.** Whether any `O(L)`-query algorithm exists on `R2_small` or general
`R2` (Question 4.6 for other algorithms); the component structure of the de
Bruijn family; the exact transition matrix of any assignment; `(SUP')` on all
of `R2_open`; `(PSOUND)`; `X8'`; milestone 2.

## Ledger

* **Question.** Decide Question 4.6 for `tau`-separated window sets: an
  explicit `O(L)`-query assignment on `R2`/`R2_small`/a superclass of
  `R2_d2` meeting the mass interface, or an exact obstruction for the
  early-terminating trie DFS in `R2`.
* **Result.** (b), an exact obstruction. For every `L >= 400`, a binary de
  Bruijn truth `S` of order `m = ceil(log2(6L/5)) + ceil(L/100)` lies in
  `C_506(L) cap R2`, and on any read with no window within `D1` the
  early-terminating trie DFS visits at least `(D1-m+2)2^m - 1` nodes; at
  `L = 400` this is `425983`, and for `Y = A^400` the exact total is
  `1004559`. Hence `V = O(L)` is false for the trie DFS on `R2`. This is a
  **worst-case** statement: under the read distribution a read with no
  window within `D1` has probability at most
  `P(Bin(L,1/20) > D1) = 3.1596... x 10^-16` at `L = 400`, so it is not an
  obstruction in expectation or with high probability. On `R2_d2`
  the answer to Question 4.6 is YES via the diameter-2 scan; on `R2_small`
  and general `R2` the existence question for other algorithms remains
  open. The mass interface is not met by the trie route.
* **Epistemic class.** Proved analytic statements (the lower bound, the
  `C_506`/`R2` membership and the count formula) plus exact finite
  computations in the companion verifier; imports at their audited or
  unaudited scopes as marked. No Lean, no general lower bound, no milestone
  completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `L >= 400`; `S in C_506`; binary alphabet embedded in DNA; reads may be
  arbitrary length-`L` words (the algorithm must answer the empty case;
  worst-case contract: under the read distribution such a read has
  probability at most `3.16 x 10^-16` at `L = 400`); the word-RAM model.
* **Evidence.** Secs. 2-4; [verify_506_r2_trie.py](verify_506_r2_trie.py)
  (7261 exact checks); [r2-nnsearch-506.md](r2-nnsearch-506.md) (unaudited);
  [r2-assign-506.md](r2-assign-506.md) (unaudited) and its audit at
  `f16eeb0b`; [r2-sup5-506.md](r2-sup5-506.md) and
  [r2-sup6-506.md](r2-sup6-506.md) (audited, repaired).
* **Failed approaches.** The per-read lower bound `V >= sum_{p<=D1} p(p)`
  for every read: false, since depth-first search can reach a terminal in
  one branch before a shallow node of another (Remark 2.2). A trie-based
  `O(L)` query: impossible on truths with large factor complexity. The
  `D1+1` overlapping-block pigeonhole: false at a mismatch at position `D1`.
  Treating the no-terminal read as typical: under the read distribution its
  probability is at most `3.1596... x 10^-16` at `L = 400`, so the
  obstruction cannot be promoted to an expected or high-probability one.
* **Recommended next packet.** Decide the remaining Question 4.6 cases:
  an `O(L)`-query structure on `R2_small` (or a lower bound for all
  algorithms), plus the exact transition matrix of the assignment that is
  used; and analyse the component structure of de Bruijn truths in `R2`.
* **Branch and commit.** `research/506-s50-nntriefix-20261213`, based on
  `origin/research/506-s50-trie-20261213` (`07a52d28`) with
  `origin/optimal-noisy` (`214a96ce`) merged (signed, `a02ab014`); this note
  and `verify_506_r2_trie.py` are committed on the branch (signed), not
  merged.

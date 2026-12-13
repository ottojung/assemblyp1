# The budgeted trie DFS in the `R2` middle band: exact `Theta(L^2)` visit lower bounds, the failure of the mass interface for every constant cap, and the `O(nL)` time bound (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **research note, partial result, audit repairs applied.** Session 50,
2026-12-13, branch `research/506-s50-budgetfix-20261213`, based on
`origin/research/506-s50-budgetaudit-20261213` (`784e3b79`, the independent
audit of this note) with `origin/optimal-noisy` merged in (signed). The note
was written on `research/506-s50-budget-20261213` (`64230855`), based on
`origin/research/506-s50-nntriefix-20261213` (`dd815faa`, which contains the
audit repairs of `e8041c05`) with `origin/optimal-noisy` (`ff4c8789`) merged
in (signed merge `810be6c0`). Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **`(SUP')` on all of `R2_open`,
`(PSOUND)`, `X8'` and milestone 2 remain open.** Independently audited at
`784e3b79` ([r2-budget-audit-506.md](r2-budget-audit-506.md)): the negative
result holds, with repairs R-1..R-6, each applied below and rechecked.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Companion finite check: [verify_506_r2_budget.py](verify_506_r2_budget.py)
(standard library only; exact `int` and `Fraction` arithmetic; certified
rational logarithm enclosures; no floating point in any decision; no
randomness; 282 exact checks). It checks the range DFS against a
brute-force trie DFS on small instances (and that the child order changes
the early-terminating count), the exact count of Theorem 3.1 for
`L in {40,60,100,200}`, the exact-`tau` components of the source's former
`L = 20` instance (at `tau = 27/5` it has a diameter-5 component: not
`R2_small`) together with genuine `L = 400`, `h in {480,1024}`
`tau`-separated `R2_small` truths and their unique-terminal reads of
Theorem 3.4, the exact binomial tails and the mass charge of Sec. 4
(including the certified `D(17/25||1/4) > 2/5`), the `c > 1` path length of
Sec. 4.5, the `h >= L` induction of Theorem 4.1, the guard arithmetic of
Lemma 5.1, and the explicit `L = 400` truth of Sec. 4.4 (the `C_506`
certificate, `R2` membership, isolation of `w_max`, the shallow count and
the exact DFS count). It checks finite instances and exact arithmetic only;
the universal statements are the arguments in the text.

## 0. Verdicts, in packet order

| # | Packet item | Verdict |
|---|---|---|
| (1) | Every read with a window within `D1` is fully answered within `c L` visits, for an explicit constant `c`, uniformly in `L, h, B, delta` | **NO, refuted.** It fails on `R2_d2` with the exact count `L(L-1)/2 + D1 + 2` (Theorem 3.1) and on **every** truth of `R2_small` with at least `(D1+1)(D1+2)/2` visits (Theorem 3.4). Since `D1 = floor(4L/25) - 1`, both exceed `c L` for every constant `c` once `L` is large enough. No nonempty natural subclass of `R2` on which (1) holds is exhibited; the largest natural subclasses named in the notes, `R2_small` and `R2_d2`, both fail. |
| (2) | The mass of reads lost to the cap is small enough that the repaired Lemma 2.2 / sup5-sup6 mass interface still holds | **NO in general, with an exact charge.** With lost mass `r` per component the interface needs `1 - p0 - r - h q >= 3/8`; on the truths constructed in Theorem 4.1 the lost mass at `w_max` is `r >= 1 - p0`, so the interface fails for every constant `c`. On the other hand, on the family `A^{2L-1}C` the lost mass is `r <= P(Bin(L,1/20) >= D1)` and `h(p0+r) < 1/8` exactly (Sec. 4.5): there the charge is explicit and the interface holds. |
| (3) | Total worst-case `O(nL)` time including the cap | **YES.** The cap makes one read cost `O(L + min(V,cL)) = O(L)` node visits with `O(1)` work each; preprocessing is `O(hL)`, and `hL <= nL` under the guards (Lemma 5.1). This holds independently of (1) and (2). |

Nothing open is called proved. No lower bound on the general assignment
problem is claimed; the obstruction is to the stated capped DFS.

## 1. Setting, notation and imports

As in [r2-assign-506.md](r2-assign-506.md) Sec. 1.1 (repaired note; its
independent audit is `r2-assign-audit-506.md` at `f16eeb0b`) and
[r2-sup3-506.md](r2-sup3-506.md) Sec. 1.1 (**audited**): `epsilon = 1/20`,
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`; `C_506 = C_506(L)` is the
class of primitive circular DNA words `S` with `h = |S| >= L >= 2` and
singleton own-length `L`-spectrum fibre; `A_S` is the set of distinct
length-`L` windows, `m_w >= 1` their multiplicities, `sum_w m_w = h`,
`theta_w = m_w/h`; `d(w,w')` is Hamming distance. Fix `L >= 400` and

```
tau = 8L/25 - 1,   G_tau = graph on A_S with edges d(w,w') < tau,
D1 = floor((tau-1)/2) = floor(4L/25) - 1,   D3 = D1 - 2,
R2 = { ceil(6L/5) <= h < K },   K = ceil(L sqrt(V^L)),   V = 3307/3136.
```

A **component** is a connected component of `G_tau`; its **size** `c_G` is
its number of windows, `M_G` its multiplicity. Distinct components are at
pairwise distance `>= tau`.
`R2_small` is the class of `r2-assign-506.md` Sec. 1.1: `S in R2`, every
component has size `<= 3` and diameter `<= 2`. `R2_d2 = { S in C_506 cap R2 :
diam(A_S) <= 2 }` is the class of [r2-nnsearch-506.md](r2-nnsearch-506.md)
Sec. 1 (**unaudited** note, pinned at this branch).

For a circular word `S` and `0 <= p <= L`, `p_S(p)` is the number of
distinct length-`p` prefixes of the windows `A_S`, equivalently the number
of trie nodes at depth `p`; `p_S(p)` is also the number of distinct
length-`p` factors of `S`.

Imports, each at its stated scope:

* **Scope lock.** `joint-input-linear-goal-506.md` (owner directive;
  controlling).
* **Definitions, `R2`, `R2_small`, `K`, `V`.** `r2-assign-506.md` (repaired;
  audit `f16eeb0b`) and `r2-sup3-506.md` (**audited**). `R2_d2` is from
  `r2-nnsearch-506.md` (**unaudited**).
* **The trie search, Lemma 2.1, Lemma 2.2 and the mass interface.**
  `r2-assign-506.md` (repaired): Algorithm 4.2, Lemmas 4.3-4.4, Lemma 2.1
  (a nearby window certifies the component), Lemma 2.2 (radius and
  misassignment threshold, with the hypothesis "if `G(Y)` is assigned"),
  Sec. 5 (the cross-assignment matrix `A`, `D_{jj} >= 1-p0`, `O_{ji} <= q`,
  `rho = hq/(1-p0) <= 1/4`, `||A^{-1}||_inf <= 8/3`; the last three are
  conditional on an exact NN(`D1`) assignment).
* **`(I_5)` with `gamma`, `(I_6)` with `v_G`.** [r2-sup5-506.md](r2-sup5-506.md)
  Sec. 8 and [r2-sup6-506.md](r2-sup6-506.md) Sec. 3 (**audited and
  repaired** on `origin/optimal-noisy`), as conditional predicates: sup5
  Lemma 5.2(1) as merged is refuted by
  [r2-route2-audit-506.md](r2-route2-audit-506.md) (`9584c38c`).
* **The `A^m C` spectrum fibre.** [open-problem.md](../open-problem.md):
  "For each `2 <= L <= m-1`, the primitive circle `A^m C` has just one
  rotation class with the same spectrum". A repository source statement,
  not re-proved here.
* **Morse-Hedlund.** Standard; used in the floor `p_S(p) >= p+1` for
  primitive `S` and `p < h`.
* **The de Bruijn construction.** Standard (FKM); used only as a source of
  examples in the verifier and in [r2-trie-506.md](r2-trie-506.md).

The exact tails are `p0 = P(Bin(L,1/20) > D3)` and
`q = P(Bin(L,1/20) >= ceil(tau-2-D1))`; `q <= p0`.

## 2. The capped DFS and the shallow count

**Definition 2.1 (capped early-terminating trie DFS; `r2-assign-506.md`
Algorithm 4.2 with a visit cap).** Build the trie of `A_S`. For a read `Y`,
run the DFS from the root with mismatch budget `D1`: at depth `p` with
budget `b`, follow a child labelled `Y[p]` with budget `b`, and any other
child with budget `b-1` if `b >= 1`; stop at the first terminal (a window
within `D1` of `Y`). With a cap `c L`, stop after `c L` node visits and
return "unassigned" (`G(Y)` undefined).

Children are visited in the order `A < C < G < T`, and a node visit counts
the root. (Algorithm 4.2 as merged does not fix a child order; this is the
order of the source verifier's sorted-range DFS and of the Ledger
assumptions. The order matters for the early-terminating count, but not for
Theorem 3.1's count, which is order-independent given the unique terminal.)

The following two facts are elementary and are used throughout.

**Lemma 2.5 (shallow nodes are always within budget).** For every trie and
every read `Y`, every trie node `v` at depth `p <= D1` satisfies
`d(Y[0..p), v) <= p <= D1`, because both words have length `p`. Hence no
node at depth `<= D1` is ever pruned by the mismatch budget.

**Lemma 2.6 (late unique terminal forces the shallow count).** Suppose
`w_max` is the lexicographically largest window of `A_S` and the only
terminal of `Y`. Then the DFS visits every trie node at depth `p <= D1`
before terminating, so

```
V >= sum_{p=0}^{D1} p_S(p).
```

*Proof.* By Lemma 2.5 every node at depth `p <= D1` is within budget. Since
`w_max` is the largest leaf under the child order `A<C<G<T` of
Definition 2.1, every node precedes `w_max` in DFS preorder
(if `v` is not an ancestor of `w_max`, all leaves below `v` are smaller than
`w_max`). And `w_max` is the only terminal, so the DFS does not stop
earlier. `[]`

**Lemma 2.7 (Morse-Hedlund floor).** Let `S` be primitive with `h = |S|`,
`p < h`. Then `p_S(p) >= p + 1`.

*Proof.* If `p_S(p) <= p`, then `S^infty` is eventually periodic with period
at most `p` (Morse-Hedlund), hence `S` is periodic, contradicting
primitivity. `[]`

Combining Lemmas 2.6 and 2.7:

```
V >= sum_{p=0}^{D1} (p+1) = (D1+1)(D1+2)/2.          (2.1)
```

With `D1 = floor(4L/25) - 1 >= 0.15 L` for `L >= 400`, the right-hand side
is at least `(0.15 L)(0.15 L + 1)/2 > L^2/100`. In particular `V / L >= L/100`
for every such truth and read, which exceeds every constant `c` once
`L > 100 c`.

## 3. Part (1): refuted

### 3.1 An exact count on `R2_d2`

**Theorem 3.1.** Let `L >= 400`, `D1 = floor(4L/25) - 1`, `h = 2L` and
`S = A^{2L-1} C` (the literal `A`-power of length `2L-1` followed by one
`C`). Then:

1. `S in C_506(L) cap R2_d2 subset R2`;
2. `A_S = { A^L } cup { A^{L-1-j} C A^j : 0 <= j <= L-1 }`, so `|A_S| = L+1`;
3. for `Y = C A^{L-D1-1} G^{D1}` (the literal word: `C`, then `L-D1-1`
   copies of `A`, then `D1` copies of `G`), the window `w* = C A^{L-1}` is
   the only window within `D1` of `Y` (`d(Y,w*) = D1`), and the
   early-terminating DFS visits exactly

```
V = L(L-1)/2 + D1 + 2
```

nodes and terminates at `w*`.

*Proof.* (1) `S` is primitive (it has one `C`). The circle `A^{2L-1}C` is
`A^m C` with `m = 2L-1 >= L`, so by the `A^m C` source statement it has one
rotation class with the same spectrum: `S in C_506`. `h = 2L >= 6L/5`, and
`h < K` because `2 < V^{L/2}` for `L >= 27` (`V = 3307/3136 > 1`). Every two
windows differ in at most two positions (each has at most one `C`), so
`diam(A_S) <= 2` and `S in R2_d2`.

(2) A window of `S` is either `A^L` (it avoids the unique `C`) or has the
form `A^{L-1-j} C A^j` (it contains the `C`), `0 <= j <= L-1`; these `L+1`
words are distinct.

(3) Write `n(p) = #{ positions < p where Y is not A }`, so `n(0) = 0`,
`n(p) = 1 + max(0, p-(L-D1))` for `p >= 1` (one `C` at position `0` and the
`G` block at positions `L-D1` to `L-1`). The trie nodes at depth `p` are
`A^p` and `A^q C A^{p-1-q}` for `0 <= q <= p-1`. For `q < p` the mismatch
count of the node against `Y[0..p)` is `n(p)+1` if `Y[q] = A`, `n(p)` if
`Y[q] = G`, and `n(p)-1` if `Y[q] = C` (i.e. `q = 0`). The node `A^p` has
mismatch count `n(p)`. Since `n(p) <= D1` for `p <= L-1`, all `p+1` nodes
are visited at every depth `p <= L-2`. At depth `L-1`: `n = D1`, so `A^{L-1}`,
the `D1-1` nodes with `Y[q] = G`, and `q = 0` are visited, while the
`L-D1-1` nodes with `Y[q] = A` are not: `D1+1` nodes. At depth `L`:
`n = D1+1`, so only `q = 0` is visited, the leaf `w*`. Hence

```
V = sum_{p=0}^{L-2} (p+1) + (D1+1) + 1 = L(L-1)/2 + D1 + 2.
```

Finally `d(Y,w*) = D1` (the `D1` `G`s against `A`s, all other positions
equal), and every other window is at distance `D1+1` or `D1+2` from `Y`:
for `j != L-1` there is a mismatch at position `0` (`C` against `A`), a
mismatch at the `C` of `w_j` (G or A against `C`), and the `G`s against
`A`s. `[]`

**Corollary 3.2.** For every constant `c` and every `L >= 2c + 3`, the capped
DFS with cap `c L` is not complete on `R2_d2` (hence not on `R2`): the read
of Theorem 3.1 has a window within `D1` but exceeds the cap. There is no
constant `c` for which (1) holds uniformly on `R2_d2`.

### 3.2 Every truth of `R2_small` fails

**Definition 3.3 (killable max component).** For `S` with window set `A_S`,
let `G` be the component of `w_max = max A_S` in `G_tau`. Call `G`
**killable** if

```
| union_{w' in G, w' != w_max} { positions where w' differs from w_max } | <= L - D1.
```

Every truth of `R2_small` is killable: each `w' in G` satisfies
`d(w_max,w') <= 2` and `|G| <= 3`, so the union has at most `2(|G|-1) <= 4`
positions, and `4 <= L - D1` for `L >= 400` (`D1 <= 4L/25 < L - 4`).

**Theorem 3.4.** Let `S in C_506 cap R2` be killable. Then there is a read
`Y` with a window within `D1` such that the early-terminating DFS visits at
least `(D1+1)(D1+2)/2` nodes.

*Proof.* Let `T` be the complement of the union in Definition 3.3, so
`|T| >= D1`. Choose `D1` positions of `T` and let `Y` be `w_max` with the
letter at each chosen position changed. Then `d(Y,w_max) = D1`, so `w_max` is
a terminal. For `w' in G`, `w' != w_max`: every changed position is one where
`w'` agrees with `w_max`, so `d(Y,w') = d(w_max,w') + D1 > D1`. For
`w'' not in G`: `d(w_max,w'') >= tau`, so `d(Y,w'') >= tau - D1 > D1`
because `tau > 2D1`. Hence `w_max` is the only terminal, and Lemma 2.6 and
Lemma 2.7 give `V >= (D1+1)(D1+2)/2`. `[]`

**Corollary 3.5.** For every constant `c`, (1) fails on `R2_small` (for every
truth of it) once `L` is large enough; it also fails on `R2_d2` (Theorem
3.1). Hence no constant `c` works on `R2`, and the two natural subclasses
named in the notes both fail.

### 3.3 The largest natural subclass

The condition of Definition 3.3 is sufficient for failure, and it holds on
all of `R2_small`. Theorem 3.1 gives failure on `R2_d2`. The remaining class
`R2 \ (R2_small cup R2_d2)` is not decided here: I do not claim that (1)
fails for every truth of `R2`. What is established is that (1) holds on **no**
subclass containing `R2_small` or `R2_d2`, so the largest natural subclass of
`R2` on which it holds is not known and cannot be either of those. A trivial
subclass on which it does hold for `c >= 1 + 1/L` (in particular any fixed
`c > 1`; `c = 1` does not cover an `L+1`-node path): truths whose lexicographically
first window is within `D1` of every read with a terminal, e.g. reads `Y`
with `d(Y,w_min) <= D1`, which terminate after at most `L+1` visits; this is
a read restriction, not a genome class of the `R2` type.

## 4. Part (2): the mass charge

### 4.1 The exact charge

Let `r_j` be the probability that a read from a window of component `j` has
a window within `D1` (so r2-assign Lemma 2.2 would assign it) but is left unassigned by
the cap, and `r = max_j r_j`. Then a read from `j` is assigned to `j` except
with probability `p0 + r_j` (the `p0` of r2-assign Lemma 2.2 plus the cap event), and
is assigned to `j' != j` with probability at most `q`. Hence `A = D + O`
with `D_{jj} >= 1 - p0 - r` and `O_{ji} <= q`, and

```
||A^{-1}||_inf <= 1/(1 - p0 - r - h q).
```

The mass step used here is the conditional assign-route form (assign
Lemma 5.2, the algebra sup5/sup6 need): it gives `||A^{-1}|| <= 8/3` only
*given* `D_{jj} >= 1 - p0`, i.e. given an exact NN(`D1`) assignment, and it
needs

```
1 - p0 - r - h q >= 3/8.                              (4.1)
```

Two citation facts are on record. First, `sup5` Lemma 5.2(1) as merged is
**refuted** ([r2-route2-audit-506.md](r2-route2-audit-506.md) at
`9584c38c`; marked in [r2-sup5-506.md](r2-sup5-506.md) on
`origin/optimal-noisy`): the `D1+1` blocks all contain position `D1`, so one
mismatch at `D1` defeats every block, and `D_{jj} >= 1-p0` is not proved by
sup5's block assignment. Second, the `8/3` used here is the assign route's,
which is valid exactly conditionally on an exact NN(`D1`) assignment. The
cap destroys that hypothesis: `D_{jj} >= 1 - p0 - r`, and on the truths of
Theorem 4.1 `r_G >= 1 - p0`. The failure conclusion below therefore does
not depend on the refuted sup5 step; it is precisely the destruction of
the assign-route hypothesis.

Since `p0 <= exp(-7L/100) <= 1/8` (r2-assign Sec. 2.4, Chernoff) and
`h q <= 1/8` on `R2` (with `h <= Kguard`), the exact condition (4.1) becomes

```
r <= 5/8 - p0 - h q,
```

and `r <= 3/8` is a sufficient explicit bound. If it holds, the same
`E_mass = (8/3) sqrt(ln(2h/eta)/(2n))` and the same `(I_5)/(I_6)` predicates
as in r2-assign Sec. 5.3 remain valid. The cap does not change `q` (a capped
read is unassigned, not misassigned).

### 4.2 The obstruction, asymptotically for every `c`

**Theorem 4.1.** There is `L_0` (the proof gives `L_0 = 400`: at every
`L >= 400`, `P(good) >= 1 - 1/3 - 2^{-140} > 0`) such that for every
`L >= L_0` there is
`S in C_506(L) cap R2_small` with the following property: for the component
`G = {w_max}`, the lost mass satisfies

```
r_G >= 1 - p0,
```

and `V >= (D1+1)(D1+2)/2` on every read from `w_max` with at most `D1`
substitutions. Hence for every constant `c` and every `L > max(L_0, 100 c)`
the condition (4.1) fails: the repaired Lemma 2.2 / sup5-sup6 mass interface
cannot be maintained by any constant cap.

*Proof.* Let `h = 2^{floor(L/40)}` and let `S` be uniform on `{A,C,G,T}^h`.
Call `S` good if (i) `S` is primitive, (ii) every two windows are at Hamming
distance `>= tau`, (iii) `h >= 6L/5`, `h >= L` and `h < K` (deterministic).

(i) fails with probability at most `sum_{d=1}^{h-1} 4^{d-h} <= 1/3`.

(ii) fails for some pair with probability at most `h^2 e^{-0.4 L}`: for two
windows at shift `delta != 0`, the agreement indicators
`[S[x] = S[x+delta]]`, `x` ranging over the `L` compared positions, are
jointly independent Bernoulli(1/4) (a run of `k` consecutive indicators
involves `k+1` fresh letters and has probability `4^{-k}`; distinct chains
of positions modulo `delta` are disjoint), so the number of agreements is a
sum of independent Bernoulli(1/4)'s, and a Chernoff bound gives
`P(agreements >= L - tau) <= e^{-L D((L-tau)/L || 1/4)} <= e^{-0.4L}`
since `(L-tau)/L = 17/25 + 1/L >= 17/25`, `D(a || 1/4)` is increasing for
`a > 1/4`, and `D(17/25 || 1/4) ~ 0.40787 > 2/5`, certified with rigorous
rational logarithm enclosures in [verify_506_r2_budget.py](verify_506_r2_budget.py)
[D]. Summing over at most `h^2/2` pairs and using `h^2 = 2^{0.05L}` gives
`h^2 e^{-0.4L} <= e^{-0.365L} -> 0`.

(iii) holds for `L >= 400`: `h = 2^{floor(L/40)} >= 2^{L/40 - 1}` and
`2^{L/40-1} >= 6L/5`. The membership bound `h >= L` (hence
`S in C_506(L)`) is an induction: for `L in [40k, 40k+39]`, `h = 2^k` and
`L <= 40(k+1)`, and `2^k >= 40(k+1)` for all `k >= 10` (base
`2^10 = 1024 >= 440`; step `2^{k+1} = 2*2^k >= 80(k+1) >= 40(k+2)`); the
same induction with `80(k+1)` gives `h >= 2L`. And
`h <= 2^{L/40} < L 2^{0.038L} <= K`, because `1/40 < 0.038`,
`2^{-0.013L} < 1 < L`, and `V^{L/2} > 2^{0.038L}` follows from
the exact integer inequality `V^{250} > 2^{19}` (`V = 3307/3136`, as used in
r2-trie-506.md Theorem 3.3).

So for large `L` a good `S` exists. It lies in `C_506`: primitive, and all
`(L-1)`-mers are distinct by (ii) (two equal `(L-1)`-mers would make two
windows differ in at most one position), so the spectrum consists of `h`
distinct windows of multiplicity one and the de Bruijn graph on the `(L-1)`-mers
is one cycle; any circular `T` with the same spectrum has `|T| = h` and
traverses that cycle, hence is a rotation of `S`. It lies in `R2_small`:
(ii) makes every component a singleton (size `1 <= 3`, diameter `0 <= 2`).

Fix `S` and `G = {w_max}`. Let `Y` be a read from `w_max` with `s <= D1`
substitutions. Any terminal `w'` satisfies
`d(w_max,w') <= s + D1 <= 2D1 < tau`, so `w' = w_max`: the unique terminal
is `w_max`, and Lemma 2.6 and Lemma 2.7 give
`V >= sum_{p<=D1} p_S(p) >= (D1+1)(D1+2)/2`, which exceeds `c L` for
`L > 100 c`. This holds for every such `Y`, an event of probability
`1 - P(Bin(L,1/20) > D1) >= 1 - p0`. Hence `r_G >= 1 - p0`. Finally
`1 - p0 - r_G - h q <= -h q < 3/8`: (4.1) fails. `[]`

**Remark 4.2.** The theorem is an existence statement (the probabilistic
method); it does not exhibit the truth. Sec. 4.4 gives an explicit finite
instance at `L = 400`, where the same computation is checked exactly.

### 4.3 Relation to Theorem 3.4

Theorem 4.1's truth has `G(w_max) = {w_max}`, so it is killable and Theorem
3.4 applies as well. The read of Theorem 3.4 has exactly `D1`
substitutions, so under the read law it contributes only its own read
probability to the lost mass; Theorem 4.1 uses isolation of `w_max` to cover
**all** reads with `s <= D1`, which is what gives `r_G >= 1 - p0`.

### 4.4 The explicit finite instance at `L = 400`

The verifier [E] uses the fixed word `S` of length `h = 8192` generated by
the integer recurrence `x_{k+1} = 1103515245 x_k + 12345 mod 2^31`,
`S_k = "ACGT"[(x_k >> 16) mod 4]`, `x_0 = 123456789` (a fixed word; no
randomness in the check). It verifies exactly:

* `S` has no period `2^i < h` (primitive) and all `h` `(L-1)`-mers are
  distinct, so `S in C_506(400)` by the argument of Theorem 4.1;
* `h = 8192 >= 6L/5` and `h^2 3136^L < L^2 3307^L`, i.e. `h < K`: `S in R2`;
* every other window is at distance `>= tau = 127` from `w_max`: `w_max` is
  isolated and `G(w_max) = {w_max}`;
* `sum_{p=0}^{63} p_S(p) = 469367 = 1173.4175 L`;
* the early-terminating DFS on `Y = w_max` visits exactly `644021 =
  1610.0525 L` nodes.

Hence at `L = 400`, for every `c <= 1173`, the lost mass on this truth is
`>= 1 - p0` and (4.1) fails; the exact inequality
`1 - p0 - (1-p0) - h q = -h q < 3/8` is checked in [D].

### 4.5 A truth where the charge succeeds

On the family `S = A^{2L-1} C` of Theorem 3.1 (with `h = 2L`), `A^L` is a
window and is the lexicographically first leaf. For a read from any window
with `s <= D1 - 1` substitutions, `d(Y,A^L) <= s + 1 <= D1`, so `A^L` is a
terminal and the DFS terminates after at most `L+1` visits. Hence the lost
mass satisfies

```
r <= P(Bin(L,1/20) >= D1) =: r_A,
```

and at `L = 400`: `h(p0 + r_A) = 800 (4.094... x 10^-15 + 4.09... x 10^-15) < 1/8`
exactly ([D] checks `h(p0+r_A) < 1/8` and `4hq <= 1-p0`; the weaker
`P(Bin >= D1 - 1) = p0` that the verifier also checks is still
`< 10^-12`). The path to `A^L` has `L+1` nodes, so the cap must satisfy
`cL >= L+1`, i.e. `c >= 1 + 1/L`: the charge is valid for every fixed
`c > 1` (at `L = 400`, `c >= 401/400`), while `c = 1` stops one node short
of the leaf and is false as stated ([D] checks `L+1 > L` and
`L+1 <= (1+1/L)L`). On this family the interface survives.

The two families show that whether the cap can be charged depends on the
truth: it is charged on `A^{2L-1}C` and not on the truths of Theorem 4.1.

## 5. Part (3): the time bound

**Lemma 5.1 (time with the cap).** With the cap `c L`, preprocessing is
`O(hL)` time and words, and one read costs `O(L + min(V, cL)) = O(L)` word
operations (the alphabet has size four, so each visited node does `O(1)`
work; the stack has depth at most `L`; the output is one component label,
`O(1)` words). With `n` reads the total is `O(hL + nL) = O(nL)` for `n >= 1`
by the two-step guard argument (r2-assign Lemma 4.4), not by a bare
`hL <= nL`: under the guards `h <= Bcap` and `Bcap^4 <= nL/(30000u)`, the
fourth-root term dominates when it is `>= L`, so `Bcap <= (nL/(30000u))^{1/4}`
and `hL <= Bcap L <= L(nL)^{1/4} <= nL`, the last step being exactly
`L <= n^3`. And `L <= n^3` is itself forced: `h >= 6L/5 > L` and
`h <= Bcap` give `Bcap > L`, hence `nL > 30000u L^4` and
`n > 30000u L^3`, a fortiori `L <= n^3`. Outside the guards (`h > Bcap`)
the algorithm abstains in the preprocessing scan, still `O(nL)` ([G] checks
the fourth-power arithmetic and a sample guard).

This holds for every constant `c` and is independent of whether the capped
DFS answers the read; the unassigned reads are simply not answered.

## 6. Audit repairs applied (audit `784e3b79`)

The independent audit [r2-budget-audit-506.md](r2-budget-audit-506.md)
(`784e3b79`) passed the negative result with repairs; each was rechecked
before it was applied:

* **R-1 (child order).** Definition 2.1 now states the order
  `A < C < G < T` (and that a visit counts the root); Lemma 2.6's proof
  cites it. [A] checks the order dependence.
* **R-1b (`c > 1`, not `c >= 1`).** Sec. 4.5 now needs `c >= 1 + 1/L`: the
  path to `A^L` has `L+1` nodes, so `c = 1` stops one node short. The same
  off-by-one in Sec. 3.3 is corrected. [D] checks `L+1 > L` and
  `L+1 <= (1+1/L)L`.
* **R-2 (finite `[C]` instance).** The former `L = 20` instance is
  `R2_small` only at the floored `tau = 5`; at the exact `tau = 27/5` it has
  a diameter-5 component. [C] now checks both, and genuine `L = 400`,
  `h in {480,1024}` `tau`-separated `R2_small` truths.
* **R-3 (`A^m C` scope).** The import is marked as the repository source
  statement at its stated scope (the own-length-`L`-spectrum fibre).
* **R-4 (Theorem 4.1 proof).** Criterion (iii) now includes `h >= L`, with
  the induction; the statement records `L_0 = 400` as
  `P(good) >= 1 - 1/3 - 2^{-140} > 0`; and `D(17/25 || 1/4) > 2/5`
  (`~ 0.40787`) is certified by rational logarithm enclosures in [D].
* **R-5 (interface citation).** Sec. 4.1 now cites the conditional
  assign-route form, records that sup5 Lemma 5.2(1) as merged is refuted
  (`9584c38c`), and states that the cap destroys the assign-route
  hypothesis by `r_G >= 1 - p0`.
* **R-6 (Lemma 5.1).** The two-step guard argument replaces the bare
  `hL <= nL` citation, including the ABSTAIN regime; [G] checks the
  fourth-power arithmetic.

## 7. What is proved, imported, finite, open

**Proved here.** Lemma 2.5 (shallow nodes), Lemma 2.6 (late unique terminal),
Lemma 2.7 (Morse-Hedlund floor), Theorem 3.1 (exact count on `R2_d2`),
Corollary 3.2, Theorem 3.4 (killable truths, all of `R2_small`), Corollary
3.5, the charge (4.1), Theorem 4.1 (mass failure for every constant cap),
Lemma 5.1 (the `O(nL)` time bound with the cap).

**Imported (audited or repaired).** Definitions, `R2`, `R2_small`,
`K`, `V`; Lemma 2.1 and Lemma 2.2 of r2-assign (with assignedness); the
cross-assignment mass interface of r2-assign Sec. 5 (conditional on exact
NN(`D1`)); `(I_5)` and `(I_6)` as repaired in sup5/sup6, conditional on a
valid assignment (sup5 Lemma 5.2(1) as merged is refuted, `9584c38c`); the
`A^m C` spectrum statement from `open-problem.md` (a repository source
statement at its stated scope: the own-length-`L`-spectrum fibre used here
is the scope note of R-3); Morse-Hedlund; the de Bruijn construction.

**Imported with status UNAUDITED.** `R2_d2` and the diameter-2 scan of
r2-nnsearch-506.md; the trie-search sections of r2-assign are repaired but
the note itself is not a proof of milestone 2.

**Finite computations (evidence and exact arithmetic only).** The 282
checks of the verifier: the range DFS against brute force and the child-order
dependence, the exact counts for `L in {40,60,100,200}`, the exact-`tau`
component of the former `L = 20` instance (diameter 5: not `R2_small`) and
the genuine `L = 400`, `h in {480,1024}` `R2_small` reads, the exact tails,
charge and certified `D(17/25||1/4) > 2/5` at `L = 400`, the `c > 1` path,
the `h >= L` induction, the guard arithmetic, and the explicit `L = 400`
truth of Sec. 4.4.

**Open.** Whether (1) fails for every truth of `R2` (the residual class
`R2 \ (R2_small cup R2_d2)` is not decided); the exact largest subclass on
which it holds; an explicit (non-existence) truth for Theorem 4.1 (Sec. 4.4
is a finite instance with `c <= 1173`); whether the mass interface can be
maintained for some `c` on all of `R2`; `(SUP')` on all of `R2_open`;
`(PSOUND)`; `X8'`; milestone 2.

## Ledger

* **Question.** Does the capped (`c L` visits) early-terminating trie DFS
  meet the `R2` mass interface with worst-case `O(L)` time per read after
  `O(hL)` preprocessing: (1) are all reads with a window within `D1`
  answered, (2) is the lost mass chargeable against the sup5/sup6 budget,
  (3) is the total time `O(nL)`?
* **Result.** (1) **NO**: exact obstruction `V = L(L-1)/2 + D1 + 2` on
  `S = A^{2L-1}C in C_506 cap R2_d2` with the read
  `Y = C A^{L-D1-1} G^{D1}` (Theorem 3.1), and `V >= (D1+1)(D1+2)/2` on
  every `R2_small` truth (Theorem 3.4); no constant `c` works. (2) **NO in
  general**: there are truths in `C_506 cap R2_small` with lost mass
  `>= 1 - p0`, so `1 - p0 - r - hq >= 3/8` fails for every constant `c`
  (Theorem 4.1); on `A^{2L-1}C` the charge is explicit and succeeds
  (Sec. 4.5). (3) **YES**: `O(hL + nL) = O(nL)` (Lemma 5.1).
* **Epistemic class.** Proved analytic statements in the text plus exact
  finite computations in the companion verifier; independently audited at
  `784e3b79` (PASS with repairs, applied); imports at their audited or
  unaudited scopes as marked. No Lean, no general lower bound, no
  milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `L >= 400`; the word-RAM model; the trie of distinct windows `A_S` with
  the alphabet order `A < C < G < T`; reads may be arbitrary length-`L`
  words (the read law has full support); for the mass part, the read law of
  the model and the sup5/sup6 predicates.
* **Evidence.** Secs. 2-5;
  [verify_506_r2_budget.py](verify_506_r2_budget.py) (282 exact checks);
  [r2-budget-audit-506.md](r2-budget-audit-506.md) and
  [verify_506_r2_budget_audit.py](verify_506_r2_budget_audit.py) (the
  independent audit at `784e3b79`, 279 checks: PASS with repairs);
  [r2-trie-506.md](r2-trie-506.md) and
  [r2-nnsearch-506.md](r2-nnsearch-506.md) (pinned on this branch;
  unaudited as notes, the joint audit `r2-nntrie-audit-506.md` is at
  `e8041c05`); [r2-assign-506.md](r2-assign-506.md) (repaired; audit
  `f16eeb0b`); [r2-sup5-506.md](r2-sup5-506.md) and
  [r2-sup6-506.md](r2-sup6-506.md) (audited and repaired, with the
  `9584c38c` refutation of sup5 Lemma 5.2(1) marked).
* **Failed approaches.** Requiring `V = O(L)` for the uncapped DFS: false
  on `R2` ([r2-trie-506.md](r2-trie-506.md), worst case; and here on
  `R2_d2`/`R2_small` with a terminal). Charging the cap by "bad reads need
  `s >= D1`": true on `A^{2L-1}C` only; isolated-window truths lose the
  whole typical mass. Proving (1) on `R2_d2` or `R2_small`: both are
  refuted. A universal positive mass bound: refuted by Theorem 4.1.
* **Recommended next packet.** Decide (1) on the residual
  `R2 \ (R2_small cup R2_d2)`; find an explicit truth for the isolation
  (a de Bruijn-like family with a proof of pairwise window separation), which
  would make Theorem 4.1 constructive; decide whether any cap meets the
  mass interface on all of `R2`; `(SUP')`, `(PSOUND)`, `X8'`.
* **Branch and commit.** Repairs on
  `research/506-s50-budgetfix-20261213`, based on
  `origin/research/506-s50-budgetaudit-20261213` (`784e3b79`) with
  `origin/optimal-noisy` merged (signed). The original note is `64230855`
  on `research/506-s50-budget-20261213`, itself based on
  `origin/research/506-s50-nntriefix-20261213` (`dd815faa`) with
  `origin/optimal-noisy` (`ff4c8789`) merged (signed merge `810be6c0`);
  this note and `verify_506_r2_budget.py` are committed on the fix branch
  (signed), not merged.

# The all-read assignment in the `R2` middle band: exact reduction to Hamming near-neighbour search, the exact-agreement barrier, and the mass interface for `(I_5)`/`(I_6)` (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **research note, partial result.** Session 50, 2026-12-13,
branch `research/506-s50-assign-20261213`, based on `origin/optimal-noisy`
(`1cb7e820`). Exactly `epsilon = 1/20` symmetric substitution throughout;
no other noise rate is considered. No Lean, no manuscript change, no
milestone completion. **`(SUP')` on all of `R2_open`, `(PSOUND)`, `X8'`
and milestone 2 remain open.**

This note answers the assignment part of the packet that follows
`r2-sup4-506.md` (`origin/research/506-s50-sup4-20261212`, `521701df`)
after its independent audit `r2-sup4-audit-506.md`
(`origin/research/506-s50-sup4audit-20261213`, `1e9206ed`). It does not
edit the sup5/sup6 notes (under repair on another branch); it states
exactly which of their lines it replaces and whether `(I_5)`/`(I_6)`
change.

What is delivered, in one sentence: the assignment problem is **exactly**
Hamming near-neighbour search at radius `D1 = floor((tau-1)/2)` (Sec. 2.3),
every **exact-agreement** scheme (the sup4 block rule, fixed projections,
and every scheme that certifies a component by exact agreement) has
success probability at most `(19/20)^(L-tau) <= 2^(-L/20)` (Sec. 3), so it
cannot supply the `n`-scale mass the sup5/sup6 accuracy inequalities use;
and the mass interface is stated exactly in terms of the assignment
parameters `p0, q` (Sec. 5), with the trie search giving the correct
radius-`D3` assignment whose worst-case node count is the open question
(Sec. 4).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion finite check:
[verify_506_r2_assign.py](verify_506_r2_assign.py) (standard library and
`fractions.Fraction` only; exact `int`/`Fraction` arithmetic; rigorous
rational logarithm and square-root bounds; no floating point in any
assertion; no randomness; 526 exact checks). It checks the counterexamples
of the sup4 audit against the block rule and the radius rule, the exact
binomial tails, the exact-agreement identity, the barrier arithmetic, the
projection trade-off, brute force on a small instance, the mass
arithmetic, and the `(I_6)` verdicts with the old and the new correction
terms. It checks finite instances and exact rational comparisons only;
the universal statements are the arguments in the text.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| i | Deterministic worst-case word-RAM `O(nL)` assignment of all `n` reads, including preprocessing and output | **PARTIAL.** The assignment is exactly Hamming near-neighbour search at radius `D1` (Definition 2.3 and Lemmas 2.1-2.2). The trie search (Algorithm 4.2) is correct and costs `O(hL)` preprocessing plus `O(L + V)` per read, `V` the visited nodes (Lemma 4.4). Whether `V = O(L)` uniformly is **OPEN** (Sec. 4.6). For exact-agreement schemes the deterministic `O(nL)` implementation (suffix index plus offline join) exists, but Theorem 3.2 shows its success is at most `(19/20)^(L-tau)`. |
| ii | Every read within the stated Hamming radius assigned to its component | **PROVED for the radius `D3 = D1-2` conditional on solving NN(D1)** (Lemma 2.2): every read with `s <= D3` is assigned to its component by any procedure that returns the component of a window within `D1`. The trie search does return it; its worst-case time is the open part. |
| iii | Explicit, correct misassignment bound `q` at exactly `1/20` | **PROVED** (Lemma 2.3): `q = P(Bin(L,1/20) >= ceil(tau-2-D1))`, and `q <= p0 = P(Bin(L,1/20) > D3)`; at `L = 400`, `q = p0 = 4.094167... x 10^-15` exactly (the sup4 `q` was `12.95...` times smaller). |
| iv | Valid `n`-scale mass estimate with bias and tail bounds in the form sup5/sup6 need | **PROVED conditional on `p0, q`** (Sec. 5): `A = D + O`, `D_{jj} >= 1-p0`, `O_{ji} <= q`, `rho = hq/(1-p0) <= 1/4`, `||A^{-1}||_inf <= 8/3`, unbiased `A^{-1}J/n`, plug-in bias at most `(p0+q)/(1-p0)`, Hoeffding/Bernstein tails. Under exact agreement, `1-p0 <= (19/20)^(L-tau)` and the mass term exceeds `Delta` by a factor `> 5000` at `(400,480)` (Corollary 3.3). |
| v | Which lines of sup5/sup6 are replaced, and do `(I_5)`/`(I_6)` change | **STATED EXACTLY in Sec. 7.** `(I_5)` is unchanged as a predicate if NN(`D1`) is solved; it is not justified by exact agreement. `(I_6)`'s correction constant changes from `2^{-L/20}` to `2p0 + (32/3)hq + (16hq/3)^2`, which is at most `1.21 x 2^{-L/20}` in the worst case and whose grid verdicts do not change (checked exactly). |

Nothing open is called proved. No lower bound on the assignment problem is
claimed; Theorem 3.2 is a statement about exact-agreement schemes, not
about all algorithms.

## 1. Setting, notation and imports

### 1.1 Benchmark

As in [r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 1.1, the sup3 note
Sec. 1.1 and [x8-route-506.md](x8-route-506.md) Sec. 1 (audited
definitions): `epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for
`a != b`; `C_506 = C_506(L)` is the class of primitive circular DNA words
`S` with `h = |S| >= L >= 2` and singleton own-length `L`-spectrum fibre;
`A_S` is the set of distinct length-`L` windows, `m_w >= 1` their
multiplicities, `sum_w m_w = h`, `theta_w = m_w/h`; `d(w,w')` is Hamming
distance; `K = ceil(L sqrt(V^L))`, `V = 3307/3136`;
`R2 = { ceil(6L/5) <= h < K }`; `N*(B,L,delta)` is the minimax comparator
knowing `B` but not `h`. Fix `L >= 400`,

```
tau = 8L/25 - 1,        G_tau = graph on A_S with edges d(w,w') < tau,
D1 = floor((tau-1)/2),  D3 = D1 - 2.
```

A **component** is a connected component of `G_tau`; distinct components
are at pairwise distance `>= tau` (if `d(w,w') < tau` they are adjacent, so
in the same component). For a component `G`: `c_G = |G|` distinct windows,
multiplicity `M_G = sum_{w in G} m_w`, `theta_G = M_G/h`, and
`theta_C = M_G/h` is the component mass. The diameter of `G` is the
maximum pairwise distance of its windows; on

```
R2_small = { S in C_506 : L >= 400, ceil(6L/5) <= h < K,
             every component has size <= 3 and diameter <= 2 }
```

(sup5/sup6 Sec. 1.2, sup3's `R2_tri^m`) it is at most 2. Also
`Bcap = Bcap_G(n,L,u) = max{L, max{b in Z : 30000 b^4 u <= nL}}`,
`Kguard(L) = L 2^{ceil(L/25)} + L`, `Bcap_eff = min(Bcap, Kguard(L))`, and
`p0, q` are the exact binomial tails of Sec. 2.4.

### 1.2 Imports, with source and status

Each import is used only at its stated scope.

* **Scope lock.** `joint-input-linear-goal-506.md` (owner directive;
  controlling).
* **Definitions** `C_506`, `R2`, `K`, `V`, `q_S`, `N*`, `R2_open`,
  `H_gamma3`, `R2_small`: [r2-open-wspec-506.md](r2-open-wspec-506.md)
  Sec. 1.1, [r2-low-distance-next-506.md](r2-low-distance-next-506.md)
  Secs. 3.4-3.5 (**audited**, with the wsfix repairs), and
  [r2-sup3-506.md](r2-sup3-506.md) Sec. 1.1 (repaired, independently
  re-audited PASS, on `origin/optimal-noisy`).
* **`Kguard` and `h < K <= Kguard`:** [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
  Sec. 1.4 (**audited**).
* **`X5(2)`:** `N*(B,L,2^-u) >= c_B B^4 u/L`, `c_B = 1/52500`
  ([composition3-promise-506.md](composition3-promise-506.md) `X5`;
  **audited**). Used only for the `N*`-scale comparison of Sec. 5.5.
* **`theta_C` rescaling and cross-assignment inversion:**
  [x8-route-506.md](x8-route-506.md) Lemmas 4.3 and 4.4, independently
  audited in [x8-route-audit-506.md](x8-route-audit-506.md) (**audited**;
  PASS with repairs on the lemmas). The `h q <= 1/4` input is Lemma 4.2(3)
  there, also audited; this note re-derives it with the corrected `q`.
* **Elementary log bounds** `ln 2 in [2/3,7/10]`, `ln(1+x) <= x`:
  [r2-gamma-band-506.md](r2-gamma-band-506.md) Sec. 1 (**audited**).
* **sup4 note** `r2-sup4-506.md` (`521701df`) and its independent audit
  `r2-sup4-audit-506.md` (`1e9206ed`): the note is **UNAUDITED and its
  assignment lemmas are false** (the audit's finding); the audit is an
  independent audit whose exact counterexamples I re-derive in Sec. 6. I
  import no statement from the note.
* **sup5/sup6 notes** `r2-sup5-506.md`, `r2-sup6-506.md`
  (`origin/research/506-s50-sup6-20261213`): **UNAUDITED, under repair on
  another branch, not edited here.** Consulted only to state exactly what
  this note replaces (Sec. 7).
* **Standard mathematics:** Hamming distance, the binomial distribution,
  Hoeffding, Bernstein, Chernoff, the union bound, linear algebra over the
  rationals, tries and suffix automata, radix sorting. Stated where used.

## 2. The correct assignment parameters

### 2.1 The component certificate

**Lemma 2.1 (a nearby window certifies the component).** Let `S in C_506`,
let `Y` be a read with underlying window `w in A_S` and `s = d(Y,w)`. If
`Y` is within Hamming distance `D` of some window `w' in A_S` and
`s + D < tau`, then `w'` lies in the component of `w`.

*Proof.* `d(w,w') <= d(w,Y) + d(Y,w') <= s + D < tau`, so `w` and `w'` are
adjacent in `G_tau`. `[]`

**Lemma 2.2 (radius and misassignment threshold).** Suppose an assignment
procedure, on input `Y`, returns a component `G(Y)` with the property that
if some window of `A_S` is within `D` of `Y`, it returns the component of
one such window (any). Let `Y` be a read from a window `w`. Then:

1. every read with `s <= D` is assigned (to some component);
2. if `s <= tau - D - 1`, then `G(Y)` is the component of `w`;
3. if `G(Y)` is not the component of `w`, then `s >= tau - D`.

*Proof.* (1) `w` itself is within `s <= D` of `Y`. (2) Lemma 2.1 with
`s + D <= tau - 1 < tau`. (3) is the contrapositive of (2). `[]`

With `D = D1` the radius of item 2 is `tau - D1 - 1 >= D1` (because
`2D1 <= tau - 1`), so every read with at most `D1` substitutions is assigned
correctly. If the procedure searches only one representative `w0(G)` per
component instead of all windows, `d(w,w0) <= 2` on `R2_small` and the
radius becomes `D3 = D1 - 2`, with misassignment threshold
`tau - 2 - D1`. The rest of this note uses the representative form because
it is the form the sup4 note and the sup5/sup6 assembly use.

### 2.2 What the sup4 note claimed, and the corrected values

The sup4 note (Lemma 2.2) used the `D1+1` overlapping blocks of length
`L - D1` and claimed (1) for `s <= D3` and (2) a misassignment threshold
`tau/2`. The audit found (Sec. 6 below) that (1) is false (one mismatch at
position `D1` lies in every block) and that the proof of (2) gives
`tau - 2 - D1`, not `tau/2` (`tau - 2 - D1 <= tau/2 - 1`). Both are
re-derived exactly in the verifier.

### 2.3 The assignment is a Hamming near-neighbour search

**Definition 2.3 (NN(D)).** Given `A_S` with its component partition and a
read `Y`, return the set `N_D(Y) = {w in A_S : d(Y,w) <= D}`, or at least
one component containing a member of `N_D(Y)` if the set is nonempty.

By Lemma 2.1, if `2D < tau`, all of `N_D(Y)` lies in one component (any two
members are within `2D`). So a procedure that finds one window of
`N_D(Y)` solves the assignment of Lemma 2.2. NN(`D1`) is the exact task;
the rest of this note is about how to solve it and what it costs.

### 2.4 The exact tails

Define

```
p0 = P(Bin(L,1/20) > D3),      q = P(Bin(L,1/20) >= ceil(tau - 2 - D1)).
```

By Lemma 2.2, a read from `G` is assigned to `G` except with probability at
most `p0`, and a misassignment needs at least `ceil(tau-2-D1)`
substitutions, an event of probability at most `q`. Since
`tau - 2 - D1 > D3` (as `2D1 < tau`), `q <= p0`. At `L = 400`:
`D1 = 63`, `D3 = 61`, `tau - 2 - D1 = 62`, and exactly

```
p0 = q = 4.094167145720556... x 10^-15,
q_old = P(Bin >= ceil(tau/2)) = 3.159603895856278... x 10^-16,
p0/q_old = 12.957849403496203... > 12.
```

The universal bounds are the usual Chernoff ones:
`p0 <= exp(-L D(a||1/20))` with `a = (D3+1)/L >= 61/400` and
`D(a||1/20) > 49/1000` (verifier [C]); hence `p0 < 1/2`, and with
`h <= Kguard`, `h p0 <= 1/4` (verifier [C]).

## 3. The exact-agreement barrier

### 3.1 Model

An **exact-agreement scheme** assigns `Y` to a component only after
exhibiting a stored window `w'` of that component and a position set `S`
with `Y[p] = w'[p]` for all `p in S`. The sets `S` come from a family fixed
in advance (the `D1+1` interval blocks of sup4; one or more fixed
projections; any deterministic choice of positions). The scheme may try
`t` sets. It may verify anything else it likes, but the acceptance
certificate is the agreement.

**Lemma 3.1 (the exact-agreement identity).** Let `S` be a fixed set of
`k` positions and `s ~ Bin(L,1/20)` the substitution count of a read from
`w`. Then

```
P(Y|_S = w|_S) = E[ C(L-s,k)/C(L,k) ] = (19/20)^k.
```

*Proof.* Given `s`, the mismatch set is a uniform `s`-subset, so the
probability that `S` avoids it is `C(L-s,k)/C(L,k)`. Averaging over
`s ~ Bin(L,1/20)` gives `(19/20)^k` (checked exactly in the verifier [C];
this is just the probability that `k` positions are all unmismatched).
`[]`

**Theorem 3.2 (barrier).** For any exact-agreement scheme with `t`
position sets and a read from `w`,

```
P(the read agrees with w on some certificate set) <= t (19/20)^{min_i |S_i|}.
```

If the scheme is correct on every truth (the certified component is the
read's component whenever it assigns), and it certifies components without
further verification, then `|S_i| > L - tau` for every used `S_i`, hence

```
P(correct assignment) <= t (19/20)^{L-tau} <= t 2^{-L/20}.
```

*Proof.* The first display is Lemma 3.1 and the union bound. For the
second: if `|S| <= L - tau`, then two windows agreeing on `S` may differ in
`L - |S| >= tau` positions, so an agreement on `S` does not certify that
the agreeing window lies in the read's component; a scheme that certifies
components this way must use `|S| > L - tau`. Finally
`(19/20)^{L-tau} <= 2^{-L/20}` because `L - tau = 17L/25 + 1` and
`(19/20)^{17/25} = 2^{-0.0503...} < 2^{-0.05}` (exact integer comparison in
the verifier [D]). `[]`

**Corollary 3.3 (mass consequence).** Let `a = t(19/20)^{L-tau}`. Under the
hypotheses of Theorem 3.2, `A_GG <= a`. Since `A e_G` is the `G`-th column
of `A` with entries `A_jG`, and `||A e_G||_inf <= max(a, q)`, one has
`||A^{-1}||_inf >= 1/max(a,q)`. Hence the mass term of `(I_5)` is at least

```
(1/max(a,q)) sqrt(ln(2h/eta)/(2n)),
```

which at `(L,h,u,eta) = (400,480,3,1/8)`, `n = 30000 h^4 u/L`, `t = D1+1`
exceeds `Delta = 1/(2 h Bcap_eff)` by a factor `> 5000` (exact check in the
verifier [G]: the factor is `5315.24...`). So an exact-agreement assignment
cannot supply the `n`-scale mass that `(I_5)`/`(I_6)` use.

**Remark 3.4 (the projection trade-off).** For one projection `S` of size
`k`, a window `w'` in another component (so `d(w,w') >= tau`) agrees with
`w` on `S` with probability at most `(1-k/L)^tau`. The expected number of
such false candidates is at most `h(1-k/L)^tau`; keeping it `<= 1`
requires `k >= k*`, and at `k*` the success bound is `(19/20)^{k*}`. At
`L = 400`: `k* = 51` and `(19/20)^51 = 0.0730...`; at `L = 1000`:
`k* = 103`. The verifier [E] checks these values exactly. This is the exact
quantitative form of the obstruction the sup4 audit found in a different
guise.

## 4. Hamming near-neighbour search

### 4.1 The exact task

By Sec. 2.3: given the recovered `A_S` and its component partition, find,
for each read `Y`, one window of `N_{D1}(Y)` if it is nonempty. This is
exact near-neighbour search under the Hamming metric with the promise that
the stored set is `tau`-separated across components and has diameter at
most 2 inside each component (`R2_small`).

### 4.2 The trie search

**Algorithm 4.2 (bounded DFS).** Build a trie of the windows `A_S` (`h`
strings of length `L`, `O(hL)` nodes and time). For a read `Y`, run a DFS
from the root with a mismatch budget `D1`: at depth `p` with budget `b`,
follow a child labelled `Y[p]` with budget `b`, and any other child with
budget `b-1` if `b >= 1`. Collect every terminal reached (a window within
`D1` of `Y`), and stop as soon as one component is known (all found windows
lie in one component by Lemma 2.1, since `2D1 < tau`).

**Lemma 4.3 (correctness).** Algorithm 4.2 returns `N_{D1}(Y)` exactly.

*Proof.* The DFS explores exactly the prefixes `P` of stored windows with
`d(P, Y[0..|P|)) <= D1`; a terminal is reached exactly when the whole
window is within `D1`. `[]`

**Lemma 4.4 (work).** Preprocessing is `O(hL)` time and words. One read
costs `O(L + V)`, where `V` is the number of visited trie nodes,
`V <= sum_{w in A_S} #{p : d(w[0..p), Y[0..p)) <= D1}`; in particular
`V <= h(L+1)`. The output is `O(1)` words per read (one component label).
Total: `O(hL + nL + n V_max)`.

*Proof.* Each visited node is charged to a `(w,p)` pair. `hL <= nL` under
the guards (`Bcap L <= nL`: `Bcap^2 <= sqrt(nL)` and `L <= n`). `[]`

### 4.3 What is proved and what is open

**Proved.** The algorithm is deterministic, exact, and correct at radius
`D3` for every read that has a window within `D1` (Lemma 2.2).
**Open (Sec. 4.6).** A uniform bound `V = O(L)`. The worst case is
`V = O(hL)`: a family of `h` windows sharing a long prefix forces the DFS
down a common path and then into every branch (the verifier [F] exhibits a
finite abstract family with `V >= h + 4` at `h = 8, L = 8`; evidence only,
and the family is not claimed to be a `C_506` truth). Whether a `C_506`
truth can realize such a family is also open.

### 4.4 The exact-match implementation of a single certificate

If one insists on exact agreement (one fixed `S`), the trie of the `h`
projections `w|_S` is `O(h|S|) = O(hL)` preprocessing and `O(|S|)` per read,
deterministic and exact; for the multi-block versions with all offsets,
a suffix automaton of `A_S` gives matching statistics in `O(L)` per read,
and the `(state, offset)` membership queries can be answered offline by
radix sorting the `O(nL)` query pairs against the `O(hL)` stored pairs,
which is `O(nL)` word-RAM work with `O(nL)` words. This is the deterministic
`O(nL)` exact-agreement assignment; by Theorem 3.2 it succeeds with
probability at most `t(19/20)^{L-tau}`.

### 4.5 The read model is not arbitrary queries

A read is a `5%`-noisy copy of a window, so `N_{D1}(Y)` is nonempty with
probability `>= 1 - p0` (`p0 < 10^-14` at `L = 400`). The DFS is therefore
searching in a promised instance. A bound `V = O(L)` on promised instances
is plausible but not proved; the adversarial instances of Sec. 4.3 are not
forbidden by the promise as stated.

### 4.6 The open question

**Question 4.6.** Is there a deterministic word-RAM algorithm with
`O(hL)` preprocessing and `O(L)` query time that solves NN(`D1`) for every
`tau`-separated window set `A_S` with components of diameter at most 2?
Yes would give the packet's assignment; no would not contradict any
audited statement. Neither is claimed here. The trie search is a correct
`O(L)`-query algorithm under the structural assumption `V = O(L)`.

## 5. The mass estimate

### 5.1 The cross-assignment matrix

Let `r <= h` be the components, `J_j` the number of reads assigned to
component `j` by the procedure of Sec. 4, and

```
A_{j,i} = P(a read from a window of component i is assigned to component j).
```

**Lemma 5.1 (structure; re-derives x8 Lemma 4.4(1) at the corrected
thresholds).** `A = D + O` with `D` diagonal, `D_{j,j} >= 1 - p0`, and
`0 <= O_{j,i} <= q` for `i != j`; every column sums to at most 1.

*Proof.* A read from `i` is assigned to `i` except with probability at most
`p0` (Lemma 2.2), and to `j != i` only if it is misassigned, probability at
most `q` (Lemma 2.2(3)). `[]`

**Lemma 5.2 (inversion, bias, tail; x8 Lemma 4.4(2)-(4) at the corrected
tails).** Let `rho = h q/(1-p0)`.

1. `rho <= 1/4` (as `h q <= 1/8` and `p0 < 1/2`, verifier [C]).
2. `A` is invertible and `||A^{-1}||_inf <= (1/(1-rho))/(1-p0) <= 8/3`.
3. `E[J/n] = A theta`, so `theta_hat = A^{-1}(J/n)` is unbiased for
   `theta = (theta_G)`.
4. For every component `G` and `eta in (0,1)`, with probability
   `>= 1 - eta`,

   ```
   |theta_hat_G - theta_G| <= (8/3) sqrt(ln(2h/eta)/(2n)) =: E_mass.
   ```

5. The plug-in `J_G/(n(1-p0))` has bias in
   `[-(p0 theta_G)/(1-p0), (q(1-theta_G) + p0 theta_G)/(1-p0)]`.

*Proof.* (1) `h q <= h p0 <= 1/4` and `1-p0 >= 1/2`. (2) `A = D(I + D^{-1}O)`
with `||D^{-1}O||_inf <= hq/(1-p0) = rho` and `||D^{-1}|| <= 2`, so
`||A^{-1}|| <= (1/(1-rho))·2 <= 8/3`. (3) Linearity. (4) Hoeffding on the
`n` independent indicator coordinates of `J_j/n`, union over `r <= h`
components, times `||A^{-1}||_inf`. (5) `E[J_G/n]` lies between
`theta_G(1-p0)` and `theta_G + (1-theta_G)q`. `[]`

### 5.2 The variance bound

**Lemma 5.3 (per-component variance; sup6 Lemma 2.1 with the exact
corrections).** With `c = (c_j)` the row `G` of `A^{-1}`,

```
Var(theta_hat_G) <= ( theta_G(1-theta_G) + 2 p0
                      + (32/3) h q + (16 h q/3)^2 ) / n =: v_G.
```

*Proof.* As in the sup6 proof (which I re-derive, not audit): `c^T A = e_G^T`
and `1^T A = 1^T` give `c^T 1 = 1`; `||A^{-1}|| <= 8/3` gives
`|c_j| <= (16/3) h q` for `j != G`; then
`Var = (1/n)[theta_G(1-theta_G) + 2(theta_G - p_G) - 2 sum_{j != G} c_j p_j
+ sum_j e_j^2 p_j]` with `e = c - e_G`, and the three correction terms are
at most `2p0`, `(32/3)hq` and `(16hq/3)^2` respectively (using
`p_G >= theta_G(1-p0)` for the first). `[]`

**Lemma 5.4 (Bernstein tail).** With `Lambda = ln(2h/eta)` and
`v >= v_G`,

```
P(|theta_hat_G - theta_G| >= sqrt(2 v Lambda/n) + (22/9) Lambda/n)
  <= eta/(2h),
```

and simultaneously for all `h` components with probability `>= 1 - eta`.

*Proof.* `theta_hat_G - theta_G` is a sum of `n` independent centred
variables bounded by `||c||_inf + theta_G <= 11/3`, with variance at most
`v_G`; Bernstein gives `2 exp(-n t^2/(2v + (22/9)t))`, and solving the
quadratic gives the display; union over the components. `[]`

### 5.3 The accuracy inequalities in the form sup5/sup6 need

With `n1 = n(1-p0)`, `eta = eps = 2^{-u}/4`, `Delta = 1/(2hBcap_eff)`,
`t_P = (15/14) sqrt(ln(4hL/eps) h/(n1 M_G))` and
`t_T = (15/14) sqrt(ln(8hL/eps) h/(n1 M_G))`, the interface needed by the
assembly is:

```
(I_5)   E_mass + (M_G/h) t_P <= Delta          (pair)
        E_mass + (M_G/h) 3 t_T <= Delta        (triple)
(I_6)   E_mass(G) + (M_G/h) t_P <= Delta       (pair)
        E_mass(G) + (M_G/h) 3 t_T <= Delta     (triple)
E_mass(G) = sqrt(2 v_G Lambda/n) + (22/9) Lambda/n.
```

`(I_5)` is exactly the sup5 predicate; `(I_6)` exactly the sup6 one with
`v_G` of Lemma 5.3. `(I_5)` needs `1-p0 >= 1/2` and `rho <= 1/4`; both hold
when NN(`D1`) is solved (Lemma 5.2). `(I_6)` needs the corrections of
Lemma 5.3 small against `theta_G(1-theta_G)`; with `p0 = q <= 4.1 x 10^-15`
at `L = 400` and `h <= Kguard` the whole correction is at most
`1.21 x 2^{-L/20}` (verifier [H]) and at the sup6 grid rows it is far
below `2^{-L/20}`.

### 5.4 What the mass estimate can and cannot do

* **With NN(`D1`) solved:** `p0 = q = 4.1 x 10^-15` at `L = 400`, decaying
  like `2^{-0.05L}`; `E_mass` and `E_mass(G)` are the sup5/sup6 ones, the
  bias is zero for `A^{-1}J/n`, and `(I_5)`, `(I_6)` keep their verdicts
  (Sec. 7).
* **A further requirement on the assignment.** The estimator
  `A^{-1}J/n` needs `A` exactly. For the block rule `A` is computable by a
  per-pair DP in `O(h^2 L)` (x8 Lemma 4.4 and its work remark); for the trie
  search of Sec. 4 it is not obviously computable, so a solution of
  Question 4.6 must also supply the exact transition probabilities in
  `O(nL)`. This is an extra open requirement, recorded here and not hidden.
* **With exact agreement (Theorem 3.2):** `1-p0 <= t(19/20)^{L-tau}`, so
  `||A^{-1}|| >= 1/(t(19/20)^{L-tau} + q)` and the mass term exceeds
  `Delta` by a factor `> 5000` at `(400,480)`. No choice of the certificate
  family repairs this: the bound is on the probability that the read
  agrees with its own window at all.

### 5.5 Scale

At `n = 30000 B^4 u/L` (`= C_0` times the `X5(2)` lower bound for `N*`,
`C_0 = 1575000000`), `Bcap = B` and the comparison of `E_mass` with `Delta`
is the one evaluated in Sec. 5.3. The `h^2 L + h^3` cost of building and
inverting `A` is `O(nL)` there (x8 Sec. 4.4, audited: `nL >= B^4 >= h^4`).

## 6. The sup4-audit counterexamples, re-derived

`L = 400`, `tau = 127`, `D1 = 63`, `D3 = 61`, block length `L - D1 = 337`.

1. **No block for `s = 1`.** `w0 = A^400`, `Y = A^63 C A^336`
   (`s = 1 <= D3`). Position `63 = D1` lies in every block `[j, j+337)`,
   `j = 0..63`, so no block of `Y` equals the corresponding block of `w0`
   (verifier [A1]). The radius-`D1` rule accepts it (`d = 1`).
2. **Misassignment at `s = 62 < tau/2`.** `w0' = 0^400`,
   `Y = 1^63 0^337`, `w0 = 1^63 1^64 0^273`, `w = 1^63 0^2 1^62 0^273`:
   `d(Y,w0') = 63 = D1`, `d(w0,w0') = 127 = tau`, `d(w,w0) = 2`,
   `d(Y,w) = 62`. `Y` shares a block with `w0'` and none with `w0`
   (verifier [A2]), so the sup4 rule assigns a read from `w` to the wrong
   component, while `62 < tau/2 = 63.5` and `62 >= tau - 2 - D1`.
3. **The tails.** The corrected `q` equals `p0` at `L = 400` and is
   `12.95...` times the sup4 `q` (verifier [A3]).

## 7. What this replaces in sup5/sup6, and whether `(I_5)`/`(I_6)` change

The sup5/sup6 texts consulted are `r2-sup5-506.md` and `r2-sup6-506.md` on
`origin/research/506-s50-sup6-20261213` (UNAUDITED, under repair; not
edited here).

**sup5.** Sec. 5 ("The `O(nL)` assignment of all reads", its Lemmas
5.1-5.3 and the tail display `p0 = P(Bin(L,1/20) > D3), q = P(Bin(L,1/20)
>= ceil(tau/2))`) is replaced by Secs. 2-4 here: Lemma 5.1 (uniqueness)
survives (it is Lemma 2.1's uniqueness half), Lemma 5.2(1) and the `tau/2`
threshold do not: the threshold is `tau - 2 - D1` and `q = p0` at
`L = 400`. Lemma 5.3's `O(nL)` claim is reduced to Question 4.6 for the
radius-`D1` search, while the exact-agreement version has the deterministic
`O(nL)` implementation of Sec. 4.4 but success at most
`(19/20)^{L-tau}`. Sec. 6 Lemma 6.1's `D_{jj} >= 1-p0`, `O_{ji} <= q`,
`rho <= 1/4` are now Lemma 5.1/5.2 with the corrected `p0, q`.

**sup6.** Sec. 2's inputs `p0 = P(Bin(L,1/20) > D3)` and
`q = P(Bin(L,1/20) >= ceil(tau/2))` are replaced by Sec. 2.4 here, and the
correction constant `2^{-L/20}` in Lemma 2.1 is replaced by the exact
`2p0 + (32/3)hq + (16hq/3)^2` of Lemma 5.3.

**Do `(I_5)`/`(I_6)` change?**

* `(I_5)`: **no, as a predicate**, if NN(`D1`) is solved: `E_mass` is the
  x8 Lemma 4.4 sup-norm bound `(8/3)sqrt(ln(2h/eta)/(2n))`, unchanged, and
  `p0, q` only enter through `D_{jj} >= 1-p0`, `rho <= 1/4` and the
  factor `n1 = n(1-p0)` of `t_P, t_T`, which hold. **Yes, as a justified predicate**, under exact agreement: the mass
  term then exceeds `Delta` by `> 5000` at `(400,480)`, so the `(I_5)`
  mass step cannot be closed by an exact-agreement assignment.
* `(I_6)`: **the predicate changes** in its correction term (from
  `2^{-L/20}` to the exact sum), but **no verdict changes** on the checked
  rows: the correction enters `v_G` additively, is at most
  `1.21 x 2^{-L/20}`, and at the sup6 Table 3.1 rows checked by the verifier
  the `(I_6)` inequality holds with both corrections (verifier [H], exact
  rational and square-root bounds). At `h = Kguard`, `L = 400`,
  the new correction is `1.2004...` times the old constant.
* `(DET)`, `(MAR)`, the guard and `R2_big` are untouched by this note;
  they remain open exactly as sup5/sup6 state.

## 8. Finite verifier

`python3 docs/research/verify_506_r2_assign.py` (526 exact checks; standard
library and `Fraction` only; no float in any assertion; no randomness)
checks:

* **[A]** the sup4 counterexamples: the `s = 1` read with no matching block,
  the `s = 62` misassignment, and the corrected tail being `p0` and
  `> 12 q_old`;
* **[B]** `2 D1 < tau`, `D3 = D1-2`, `tau - 2 - D1 > D3`,
  `tau - 2 - D1 < tau/2` at `L in {400,401,1000,4000}`;
* **[C]** the identity `E[C(L-s,k)/C(L,k)] = (19/20)^k` by exhaustive exact
  summation for small `L`, `p0 < 1/2` via a rational Chernoff bound,
  `q <= p0`, `h p0 <= 1/8` and `h q <= 1/8` at `h = Kguard`, `p0 < 1/2`,
  and the endpoint/monotonicity arithmetic for the universal `h p0`
  Chernoff bound;
* **[D]** the exact integer comparison `(19/20)^{L-tau} < 2^{-L/20}` and
  its form with a polynomial number of certificate attempts;
* **[E]** the projection trade-off: `k*` (least `k` with
  `h(1-k/L)^tau <= 1`) is `51` at `L = 400` and `103` at `L = 1000`, and
  `(19/20)^{k*} < 1/10` at both;
* **[F]** brute force on a small instance (`L = 8`, binary alphabet,
  `tau = 3`, `D = 1`): the trie DFS equals the brute-force Hamming ball for
  all `256` reads, every nonempty answer lies in one component, and the
  sup4 block rule fails the `s = 1` analogue while the radius rule accepts
  it; a shared-prefix family with `h = 8` where the DFS visits at least
  `h + 4` nodes (evidence only);
* **[G]** the mass arithmetic: `rho <= 1/4`, `1-p0 >= 1/2`,
  `||A^{-1}|| <= 8/3` at `L in {400,1000,4000}`, and the barrier mass error
  `> 1000 Delta` at `(400,480)`;
* **[H]** the `(I_6)` verdicts at the sup6 Table 3.1 rows with the old and
  the new correction terms (both hold), and the `1.21` factor at
  `h = Kguard`, `L = 400`.

The finite blocks are evidence/illustration; no universal statement rests
on them.

## 9. What is proved, imported, finite, open

**Proved here.** Lemma 2.1 (nearby window certifies the component),
Lemma 2.2 (radius `D3`, misassignment threshold `tau-2-D1`), the tail
facts of Sec. 2.4, Lemma 3.1 (exact-agreement identity), Theorem 3.2
(barrier), Corollary 3.3 (mass consequence), Lemma 4.3 (trie DFS
correctness), Lemma 4.4 (work), Lemma 5.1-5.4 (mass interface).

**Imported (audited scopes).** Definitions; `Kguard` and `h < K <= Kguard`;
`X5(2)`; x8 Lemmas 4.2-4.4 (audited, with the corrected tails applied
here); log bounds; standard mathematics.

**Imported with status UNAUDITED or false (not relied on as proved).**
The sup4 note's assignment lemmas (false, per the audit; re-derived in
Sec. 6). The sup5/sup6 notes (UNAUDITED, under repair; only quoted for
Sec. 7).

**Finite computations (evidence only).** The verifier's blocks [A], [C],
[E], [F], [G], [H].

**Open.** Question 4.6 (is `V = O(L)`?); the realizability of a bad DFS
family in `C_506`; `(SUP')` on all of `R2_open`; `(PSOUND)`; `X8'`;
milestone 2.

## Ledger

* **Question.** After the sup4 audit: design and prove a deterministic
  worst-case word-RAM `O(nL)` assignment of all `n` reads to the recovered
  R2 components, with a positive Hamming radius, an explicit misassignment
  bound at `epsilon = 1/20`, and a valid `n`-scale mass estimate that plugs
  into the sup5/sup6 accuracy inequality; then state which sup5/sup6 lines
  are replaced and whether `(I_5)`/`(I_6)` change.
* **Result.** The assignment is exactly Hamming near-neighbour search at
  radius `D1 = floor((tau-1)/2)` (reduction via Lemmas 2.1-2.2); with a
  correct search, the radius is `D3 = D1-2` and `q = p0 = P(Bin(L,1/20) >
  D3) = 4.09 x 10^-15` at `L = 400` (the sup4 `q` was 12.96 times too
  small). Exact-agreement schemes cannot do it: their success is at most
  `t(19/20)^{L-tau} <= t 2^{-L/20}` (Theorem 3.2), which makes the mass
  term exceed `Delta` by `> 5000` at `(400,480)` (Corollary 3.3). The trie
  DFS is a correct radius-`D3` assignment in `O(hL + n(L+V))`; `V = O(L)`
  is open. The mass interface is Lemmas 5.1-5.4. `(I_5)` is unchanged if
  NN is solved and unjustified otherwise; `(I_6)` changes only in its
  correction constant, with no grid verdict changing.
* **Epistemic class.** Proved analytic statements (barrier, mass
  interface, reduction) plus exact finite computations in the companion
  verifier; imports at their audited scopes; the sup4 note's false lemmas
  are re-derived, not trusted; sup5/sup6 quoted, not audited. No Lean, no
  lower bound on the general assignment problem, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `L >= 400`; `u >= 3`; `S in R2_small` where the diameter-2 form is used;
  the definitions of Sec. 1; exact dictionaries for the `O(nL)` claims.
* **Evidence.** Secs. 2-7; [verify_506_r2_assign.py](verify_506_r2_assign.py)
  (526 exact checks); [x8-route-506.md](x8-route-506.md) and its audit;
  [r2-sup3-506.md](r2-sup3-506.md) (repaired, re-audited).
* **Failed approaches.** The `D1+1` overlapping blocks of length `L-D1`
  (sup4; a mismatch at `D1` lies in every block); the threshold `tau/2`
  (wrong by at most 2: the correct one is `tau-2-D1`); fixed projections of
  density close to 1 (success `(19/20)^k`); short blocks with candidate
  verification (candidate lists unbounded); `h = 10^6`-scale arguments from
  an exact-agreement assignment.
* **Recommended next packet.** (i) Decide Question 4.6: a deterministic
  `O(L)`-query Hamming near-neighbour structure for `tau`-separated window
  sets, or a word-RAM lower bound for it (a lower bound would not refute the
  `#506` target, only this route). (ii) Decide Conjecture 6.1 of sup6
  (`R2_small` forces `m_w = 1`?), which would make the mass step trivial.
  (iii) `(DET)`/`(MAR)` uniformity. (iv) `R2_big` and `(PSOUND)`.
* **Branch and commit.** `research/506-s50-assign-20261213`, based on
  `origin/optimal-noisy` (`1cb7e820`); this note and
  `verify_506_r2_assign.py` are committed on it (signed), not merged.

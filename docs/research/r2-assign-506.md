# The all-read assignment in the `R2` middle band: exact reduction to Hamming near-neighbour search, the exact-agreement barrier, and the mass interface for `(I_5)`/`(I_6)` (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **research note, partial result.** Session 50, 2026-12-13,
branch `research/506-s50-assignfix-20261213`, based on
`origin/research/506-s50-assign-20261213` (`67d87dee`) with
`origin/optimal-noisy` (`60d4e40d`) merged in. Exactly
`epsilon = 1/20` symmetric substitution throughout; no other noise rate
is considered. No Lean, no manuscript change, no milestone completion.
**`(SUP')` on all of `R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain
open; the worst-case `O(nL)` assignment is not delivered (`V = O(L)` is
open).**

This note answers the assignment part of the packet that follows
`r2-sup4-506.md` (`origin/research/506-s50-sup4-20261212`, `521701df`)
after its independent audit `r2-sup4-audit-506.md`
(`origin/research/506-s50-sup4audit-20261213`, `1e9206ed`). Its own
independent audit is `r2-assign-audit-506.md`
(`origin/research/506-s50-assignaudit-20261213`, `f16eeb0b`); the
repairs below are that audit's, each rechecked first. The sup5/sup6
texts cited are the repaired ones at `origin/optimal-noisy`
`60d4e40d`.

What is delivered, in one sentence: the assignment problem is **exactly**
Hamming near-neighbour search at radius `D1 = floor((tau-1)/2)` (Sec. 2.3),
every **exact-agreement** scheme (the sup4 block rule, fixed projections,
and every scheme that certifies a component by exact agreement) has
success probability at most `c_G t (19/20)^(L-tau) <= c_G t 2^(-L/20)`
with `c_G <= 3` on `R2_small` (Sec. 3, conditional on Hypothesis 3.2a), so
it cannot supply the `n`-scale mass the sup5/sup6 accuracy inequalities use;
and the mass interface is stated exactly in terms of the assignment
parameters `p0, q` (Sec. 5), with the trie search giving the correct
all-window radius-`D1` assignment (`D3` is the
one-representative-per-component radius) whose worst-case node count is
the open question (Sec. 4).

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
assertion; no randomness; 1125 exact checks). It checks the counterexamples
of the sup4 audit against the block rule and the radius rule, the exact
binomial tails, the exact-agreement identity, the barrier arithmetic, the
projection trade-off, brute force on a small instance, the mass
arithmetic, and the `(I_6)` verdicts with the old and the new correction
terms. It checks finite instances and exact rational comparisons only;
the universal statements are the arguments in the text.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| i | Deterministic worst-case word-RAM `O(nL)` assignment of all `n` reads, including preprocessing and output | **PARTIAL.** The assignment is exactly Hamming near-neighbour search at radius `D1` (Definition 2.3 and Lemmas 2.1-2.2). The trie search (Algorithm 4.2) is correct and costs `O(hL)` preprocessing plus `O(L + V)` per read, `V` the visited nodes (Lemma 4.4). Whether `V = O(L)` uniformly is **OPEN** (Sec. 4.6). For exact-agreement schemes the deterministic `O(nL)` implementation (suffix index plus offline join) exists, but Theorem 3.2 shows its success is at most `c_G t (19/20)^(L-tau)` with `c_G <= 3` on `R2_small`. |
| ii | Every read within the stated Hamming radius assigned to its component | **PROVED conditional on solving NN(D1)** (Lemma 2.2, with the assignedness hypothesis): all-window NN(`D1`) guarantees the radius `D1` (`tau-D1-1 >= D1`). The radius `D3 = D1-2` is the one-representative-per-component radius (`d(w,w0(G)) <= 2` on `R2_small`). The trie search is all-window and returns the component; its worst-case time is the open part. |
| iii | Explicit, correct misassignment bound `q` at exactly `1/20` | **PROVED as a valid conservative bound** (Sec. 2.4): `q = P(Bin(L,1/20) >= ceil(tau-2-D1))`, and `q <= p0 = P(Bin(L,1/20) > D3)`. The sharp representative threshold is `tau-D1`, whose tail at `L = 400` is exactly the sup4 `q = 3.1596... x 10^-16`; the note's `q = p0 = 4.0941... x 10^-15` is looser (12.95... times it), not "the corrected" tail. |
| iv | Valid `n`-scale mass estimate with bias and tail bounds in the form sup5/sup6 need | **PROVED conditional on `p0, q` and NN(`D1`)** (Sec. 5): `A = D + O`, `D_{jj} >= 1-p0`, `O_{ji} <= q`, `rho = hq/(1-p0) <= 1/4` (from `h q <= 1/8`), `||A^{-1}||_inf <= 8/3`, unbiased `A^{-1}J/n`, plug-in bias at most `(p0+q)/(1-p0)`, Hoeffding/Bernstein tails with the repaired sup6 variance. Under exact agreement, `1-p0 <= c_G t (19/20)^(L-tau)` with `c_G <= 3` on `R2_small`; the `8/3` mass bound is invalid there and the factors `1771.74...`/`5315.24...` are **withdrawn as not proved** (Corollary 3.3; `r2-route2-audit-506.md` `9584c38c`). |
| v | Which lines of sup5/sup6 are replaced, and do `(I_5)`/`(I_6)` change | **STATED EXACTLY in Sec. 7**, against the repaired sup5/sup6 at `60d4e40d`. `(I_5)` includes `gamma` exactly as repaired sup5 does; `(I_6)` is repaired sup6's with `v_G` of repaired sup6 Lemma 2.1. Most of the original "replaces" statements are redundant or conflicting and are withdrawn. |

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
* **Definitions** `C_506`, `R2`, `K`, `V`, `q_S`, `N*`:
  [r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 1.1 (**audited**).
  `R2_open`: [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
  Sec. 1.4. `H_gamma3`:
  [r2-low-distance-next-506.md](r2-low-distance-next-506.md) Sec. 3.1
  (**audited**, with the wsfix repairs). `R2_small`: repaired
  [r2-sup5-506.md](r2-sup5-506.md) / [r2-sup6-506.md](r2-sup6-506.md)
  Sec. 1.2 (equal to sup3's `R2_tri^m`).
* **`Kguard` and `h < K <= Kguard`:** [r1-length-composite-506.md](r1-length-composite-506.md)
  Lemma 4.2 (**audited**; `sqrt(V) <= 1027/1000`, `(1027/1000)^25 <= 2`).
  (The original attribution to `long-read-branches-shared-verify-506.md`
  Sec. 1.4 was wrong: that section defines `W_band`, `H_gamma3`,
  `R2_open`, `W_R1`.)
* **`X5(2)`:** `N*(B,L,2^-u) >= c_B B^4 u/L`, `c_B = 1/52500`
  ([composition3-promise-506.md](composition3-promise-506.md) `X5`;
  **audited**). Used only for the `N*`-scale comparison of Sec. 5.5.
* **`theta_C` rescaling and cross-assignment inversion:**
  [x8-route-506.md](x8-route-506.md) Lemmas 4.3 and 4.4, independently
  audited in [x8-route-audit-506.md](x8-route-audit-506.md) (**audited**;
  PASS with repairs on the lemmas). The `h q <= 1/4` route to
  `rho <= 1/4` is the constant error repaired in sup5 R-2 (x8 Lemma 4.4(2)
  carries it too); the correct input is `4 h q <= 1 - p0`, cited from
  repaired sup5 Lemma 6.1 in Sec. 5.1.
* **Elementary log bounds** `ln 2 in [2/3,7/10]`, `ln(1+x) <= x`:
  [r2-gamma-band-506.md](r2-gamma-band-506.md) Sec. 1 (**audited**).
* **sup4 note** `r2-sup4-506.md` (`521701df`) and its independent audit
  `r2-sup4-audit-506.md` (`1e9206ed`): the note is **UNAUDITED and its
  assignment existence lemma is false** (the audit's `[A1]`, re-derived in
  Sec. 6); the audit's `[A2]` "wrong component" reading is not realizable
  (Sec. 2.2). I import no statement from the note.
* **sup5/sup6 notes** `r2-sup5-506.md`, `r2-sup6-506.md`: **audited and
  repaired** on `origin/optimal-noisy` at `60d4e40d` (merged into this
  branch). Consulted in Secs. 3-7 for the interfaces they already
  contain; not edited here.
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
one such window (any). Let `Y` be a read from a window `w` and
`s = d(Y,w)`. Then:

1. every read with `s <= D` is assigned (to some component);
2. if `G(Y)` is assigned and `s <= tau - D - 1`, then `G(Y)` is the
   component of `w`;
3. if `G(Y)` is assigned and `G(Y)` is not the component of `w`, then
   `s >= tau - D`.

*Proof.* (1) `w` itself is within `s <= D` of `Y`. (2) Lemma 2.1 with
`s + D <= tau - 1 < tau`. (3) is the contrapositive of (2) under the
assignedness hypothesis. `[]`

The hypothesis "if `G(Y)` is assigned" is necessary: without it items (2)
and (3) are false. Exact counterexample: `w = 00000`, `w' = 11111`,
`tau = 5`, `D = 1`, `Y = 11000`. Then `d(w,w') = 5 = tau`,
`d(Y,w) = 2`, `d(Y,w') = 3 > D`, so no window is within `D` of `Y`. A
procedure that returns the component of `w'` in that case satisfies the
stated property vacuously, yet `s = 2 <= tau - D - 1 = 3` while
`G(Y) != comp(w)` (refuting (2)), and `s = 2 < tau - D = 4` (refuting
(3)). The verifier checks this in [E].

With `D = D1`, item 2 gives the radius `tau - D1 - 1 >= D1` (because
`2D1 <= tau - 1`): **all-window NN(`D1`) guarantees radius `D1`**. If the
procedure searches only one representative `w0(G)` per component instead
of all windows, `d(w,w0(G)) <= 2` on `R2_small` and the guaranteed radius
is `D3 = D1 - 2`: **`D3` is the one-representative-per-component
radius**. The representative misassignment threshold is `tau - 2 - D1`
conservatively and `tau - D1` sharply (Sec. 2.4). The rest of this note
uses the representative form for the tails because it is the form the
sup4 note and the sup5/sup6 assembly use; the trie of Sec. 4 is
all-window.

### 2.2 What the sup4 note claimed, and the corrected values

The sup4 note (Lemma 2.2) used the `D1+1` overlapping blocks of length
`L - D1` and claimed (1) for `s <= D3` and (2) a misassignment threshold
`tau/2`. The audit found (Sec. 6 below) that (1) is false (one mismatch at
position `D1` lies in every block, `[A1]`) and that the proof of (2) gives
at most `tau - 2 - D1`, not `tau/2` (`tau - 2 - D1 <= tau/2 - 1`); the
sharp threshold is `tau - D1`, so `tau/2` is a valid claim but not what
that proof established.
The sup4 audit's `[A2]` does **not** exhibit a misassignment: its Hamming
distances are exact, but `d(w,w0') = 125 < tau = 127`, so `w0'` lies in
`w`'s component (`w0` does too, at distance 2). The sharp representative
threshold is `tau - D1` (Sec. 2.4). All values are re-derived exactly in
the verifier.

### 2.3 The assignment is a Hamming near-neighbour search

**Definition 2.3 (NN(D)).** Given `A_S` with its component partition and a
read `Y`, return the set `N_D(Y) = {w in A_S : d(Y,w) <= D}`, or at least
one component containing a member of `N_D(Y)` if the set is nonempty.

By Lemma 2.1, if `2D < tau`, all of `N_D(Y)` lies in one component (any two
members are within `2D`). So a procedure that finds one window of
`N_D(Y)` solves the assignment of Lemma 2.2. NN(`D1`) is the exact task in
the sense NN(`D1`) implies the assignment; conversely on `R2_small`,
given any procedure with the Lemma 2.2 property, scanning the at most
`c_G <= 3` windows of the returned component and testing `d(Y,w') <= D1`
(`O(L)` per read) recovers a member of `N_{D1}(Y)` when one exists. The
rest of this note is about how to solve it and what it costs.

### 2.4 The exact tails

Define

```
p0 = P(Bin(L,1/20) > D3),      q = P(Bin(L,1/20) >= ceil(tau - 2 - D1)),
q_rep = P(Bin(L,1/20) >= ceil(tau - D1)).
```

By Lemma 2.2 (with assignedness), a read from `G` is assigned to `G`
except with probability at most `p0`, and a misassignment is an event of
probability at most `q`. Since `tau - 2 - D1 > D3` (as `2D1 < tau`),
`q <= p0`.

The threshold `tau - D1` is the **sharp** representative threshold: if `Y`
from `w` is assigned to `G' != G`, then `d(Y,w0(G')) <= D1` and
`d(w,w0(G')) >= tau` (pairwise separation of components), so
`s >= tau - D1`; this is Lemma 2.2(3) applied directly to the
representative `w0(G')`, with no `+2`. Since `tau - D1 >= tau - 2 - D1`,
`q_rep <= q`: the note's `q` is a **valid conservative bound**, not the
sharp tail. At `L = 400`: `D1 = 63`, `D3 = 61`, `tau - 2 - D1 = 62`,
`tau - D1 = 64`, and exactly

```
p0 = q = 4.094167145720556... x 10^-15,
q_rep = P(Bin >= 64) = P(Bin >= ceil(tau/2))    (equal at L = 400)
      = 3.159603895856278... x 10^-16          (the sup4 q),
q/q_rep = 12.957849403496203... > 12.
```

The universal bounds are the usual Chernoff ones:
`p0 <= exp(-L D(a||1/20))` with `a = (D3+1)/L >= 61/400` and
`D(a||1/20) > 7/100` (verifier [C]); hence `p0 < 1/2`, and with
`h <= Kguard`, `h p0 <= 1/8` (verifier [C]); since `q <= p0`,
`h q <= 1/8` too.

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

Let `c_G = |G|` be the number of stored windows in the read's component
(`c_G <= 3` on `R2_small`). If the scheme certifies components without
further verification, then

```
P(correct assignment) <= c_G t (19/20)^{min_i |S_i|}.
```

If in addition `|S_i| > L - tau` for every used `S_i` (**Hypothesis
3.2a**, decided in Sec. 3.2), then

```
P(correct assignment) <= c_G t (19/20)^{L-tau} <= c_G t 2^{-L/20}.
```

*Proof.* The first display is Lemma 3.1 and the union bound over the `t`
sets. For the correctness display: "correct" means assigning to `G`, the
certificate is agreement with *some* stored window `w'` of `G`, and `G`
has `c_G` windows. For `w' != w`, a differing position of `S` has
agreement probability `(1/20)(1/3) = 1/60 <= 19/20`, so
`P(Y|_S = w'|_S) <= (19/20)^{|S|}` still holds, but the union is over the
`c_G` windows as well as the `t` sets. Finally
`(19/20)^{L-tau} <= 2^{-L/20}` because `L - tau = 17L/25 + 1` and
`(19/20)^{17/25} = 2^{-0.0503...} < 2^{-0.05}` (exact integer comparison in
the verifier [D]). `[]`

**Corollary 3.3 (mass consequence; repaired by
[r2-route2-audit-506.md](r2-route2-audit-506.md) at `9584c38c`).** Let
`a = c_G t (19/20)^{L-tau}`,
with `c_G <= 3` on `R2_small`. Under the hypotheses of Theorem 3.2
(including Hypothesis 3.2a), `A_GG <= a`. Since `a + hq < 1`, the
row-sum bound gives `||A^{-1}|| >= 1/(a+hq)`, which exceeds `10^3` at
`L = 400` (verifier [G]). ~~Since `A e_G` is the `G`-th column of `A` with entries
`A_jG`, and `||A e_G||_inf <= max(a, q)`, one has
`||A^{-1}||_inf >= 1/max(a,q)`. Hence the true mass error is at least
`(1/max(a,q)) sqrt(ln(2h/eta)/(2n))`, which at `(L,h,u,eta) =
(400,480,3,1/8)`, `n = 30000 h^4 u/L`, `t = D1+1` exceeds
`Delta = 1/(2 h Bcap_eff)` by a factor `1771.74...` with `c_G = 3`
(and `5315.24...` only if `c_G = 1`) (exact check in the verifier [G]).~~
**[The `1/max(a,q)` step and the factors `1771.74...`, `5315.24...` are
WITHDRAWN as not proved: an operator-norm bound does not lower-bound the
realised error `A^{-1} Z`, and the needed anti-concentration is
missing.]** What is proved on the lower side is the variance bound
`Var(theta_hat_G) >= theta_G/(4 a n)`, i.e.
`sd(theta_hat_G) >= (1/2) sqrt(theta_G/(a n))`; at `theta_G = 1/h`,
`Delta = 1/(2hB)` and this `a` it gives `(sd/Delta)^2 >= h B^2/(a n)`,
which is below one at `(400,480)` (verifier [G]): the operator bound
alone does not reach `Delta` here. So an exact-agreement assignment
cannot supply a provably
well-conditioned `n`-scale mass that
`(I_5)`/`(I_6)` use; the `1-eta` error lower bound is **OPEN**.
Note that `(I_5)`'s `E_mass` is the fixed
`(8/3) sqrt(ln(2h/eta)/(2n))`; the `8/3` is not justified under exact
agreement.

### 3.2 Deciding the `|S| > L - tau` step

**Not proved here: Hypothesis 3.2a.** What is missing is an explicit
`C_506` truth with two windows `w, w'` in *different components* that
agree on a prescribed `S`, `|S| <= L - tau`. The distance condition alone
is easy (`L - |S| >= tau`), but component separation is not: distinct
components are pairwise at distance `>= tau`, whereas two windows at
distance `>= tau` can still be connected through a chain of shorter edges
(the implication in Sec. 1.1 is one-way). The easiest `C_506` regime,
`h = L`, shows where the difficulty is: every primitive circular word is
in `C_506` there (its `L`-spectrum is its rotation multiset, so the
own-length fibre is a singleton), but the components of the rotation
graph are the cosets of the subgroup of `Z_L` generated by the shifts at
distance `< tau`, so agreement on `S` does not by itself put `w` and `w'`
in different components. In that regime the agreement and separation
conditions pull against each other; no construction controlling the
components was found. That attempt is recorded as failed, so the step is
an explicit hypothesis. On the sup4 route it is automatic: the block sets
have `|S| = L - D1 = 337 > L - tau = 273` at `L = 400` (and
`L - D1 > L - tau` iff `tau > D1`, always).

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
`D1` of `Y`), and stop after the first terminal: any two found windows are
within `2D1 < tau` of each other by the triangle inequality, so they lie in
one component.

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
the guards: `h <= Bcap`, `Bcap^4 <= nL/(30000u)` gives
`Bcap <= (nL)^{1/4}`, and `L <= n` gives
`Bcap L <= L(nL)^{1/4} <= nL`. `[]`

### 4.3 What is proved and what is open

**Proved.** The algorithm is deterministic and exact (Lemma 4.3), and
all-window NN is correct at radius `D1` for every read that has a window
within `D1` (Lemma 2.2: `tau - D1 - 1 >= D1`); `D3` is the representative
radius.
**Open (Sec. 4.6).** A uniform bound `V = O(L)`. The worst case is
`V = O(hL)`: a family of `h` windows sharing a long prefix forces the DFS
down a common path and then into every branch (the verifier [F] exhibits a
finite abstract family with `V >= h + 4` at `h = 8, L = 8`; evidence only,
and the family is not claimed to be a `C_506` truth). Whether a `C_506`
truth can realize such a family is also open. **Therefore the packet's
worst-case `O(nL)` assignment is not delivered:** with `V` up to `O(hL)`,
`n V_max` is `O(n^2 L)`; the `O(nL)` claim would need `V = O(L)`.

### 4.4 The exact-match implementation of a single certificate

If one insists on exact agreement (one fixed `S`), the trie of the `h`
projections `w|_S` is `O(h|S|) = O(hL)` preprocessing and `O(|S|)` per read,
deterministic and exact; for the multi-block versions with all offsets,
a suffix automaton of `A_S` gives matching statistics in `O(L)` per read,
and the `(state, offset)` membership queries can be answered offline by
radix sorting the `O(nL)` query pairs against the `O(hL)` stored pairs,
which is `O(nL)` word-RAM work with `O(nL)` words. This is the deterministic
`O(nL)` exact-agreement assignment; by Theorem 3.2 (with Hypothesis 3.2a)
it succeeds with probability at most `c_G t(19/20)^{L-tau}`.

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
most `q` (Lemma 2.2(3), with assignedness; an unassigned read contributes to
no column). The sharp threshold is `tau - D1`, the conservative one used
here is `tau - 2 - D1` (Sec. 2.4). `[]`

**Lemma 5.2 (inversion, bias, tail; x8 Lemma 4.4(2)-(4) with the repaired
`rho` constant).** Let `rho = h q/(1-p0)`.

1. `rho <= 1/4` (as `h q <= 1/8` and `1-p0 >= 1/2`, verifier [C]).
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

*Proof.* (1) `h q <= h p0 <= 1/8` (Sec. 2.4) and `1-p0 >= 1/2`
(`p0 <= 1/4`), so `rho <= (1/8)/(1/2) = 1/4`. Equivalently `4hq <= 1-p0`,
the sharper form proved in sup5 R-2. (2) `A = D(I + D^{-1}O)`
with `||D^{-1}O||_inf <= hq/(1-p0) = rho` and `||D^{-1}|| <= 2`, so
`||A^{-1}|| <= (1/(1-rho))·2 <= 8/3`. (3) Linearity. (4) Hoeffding on the
`n` independent indicator coordinates of `J_j/n`, union over `r <= h`
components, times `||A^{-1}||_inf`. (5) `E[J_G/n]` lies between
`theta_G(1-p0)` and `theta_G + (1-theta_G)q`. `[]`

### 5.2 The variance bound

**Lemma 5.3 (per-component variance; this is repaired sup6 Lemma 2.1,
imported).** At `origin/optimal-noisy` `60d4e40d`,
[r2-sup6-506.md](r2-sup6-506.md) Lemma 2.1 proves, with `c = (c_j)` the
row `G` of `A^{-1}`,

```
Var(theta_hat_G) <= ( theta_G(1-theta_G) + 4 p0 + 4 q + 8 q^2
                      + 8 p0 q + 4 p0^2 ) / n
                 <= ( theta_G(1-theta_G) + 2^{-L/20} ) / n =: v_G.
```

The earlier version of this note re-derived sup6 and repeated the audited
error `c^T 1 = 1`: `1^T A = 1^T` gives column sums of `A^{-1}`, not row
sums, and `A = [[3/4,1/8],[1/4,7/8]]` is column-stochastic with
`A^{-1} = [[7/5,-1/5],[-2/5,6/5]]`, first row sum `6/5` (verifier [G]).
The former constant `2p0 + (32/3)hq + (16hq/3)^2` is weaker (at
`L = 400`, `h = 480`: `2.097 x 10^-11` against `3.275 x 10^-14`) and its
proof was invalid; it is withdrawn in favour of the sup6 citation.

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
(I_5)   E_mass + (M_G/h) t_P + gamma <= Delta        (pair)
        E_mass + (M_G/h) 3 t_T + gamma <= Delta      (triple)
(I_6)   E_mass(G) + (M_G/h) t_P <= Delta             (pair)
        E_mass(G) + (M_G/h) 3 t_T <= Delta           (triple)
gamma      = 4 h q/((1-p0) M_G) + 16 h ln(8/2^{-u})/(n M_G)
E_mass(G)  = sqrt(2 v_G Lambda/n) + (22/9) Lambda/n.
```

`(I_5)` is exactly the repaired sup5 predicate, including its `gamma`
term; `(I_6)` is exactly the repaired sup6 one with `v_G` of Lemma 5.3
(imported sup6 Lemma 2.1). `(I_5)` needs `1-p0 >= 1/2` and `rho <= 1/4`;
both hold when NN(`D1`) is solved (Lemma 5.2). `(I_6)` needs the sup6
correction small against `theta_G(1-theta_G)`; at `L = 400` and
`h <= Kguard` the sup6 correction is at most `2^{-L/20}` (sup6 Lemma 2.1 and
its exact check; verifier [H] re-evaluates the grid rows below).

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
* **With exact agreement (Theorem 3.2, Hypothesis 3.2a):**
  `1-p0 <= A_GG <= c_G t(19/20)^{L-tau}`, so
  `||A^{-1}|| >= 1/(c_G t(19/20)^{L-tau} + q)`; the mass-error factors
  `1771.74...`/`5315.24...` are **withdrawn as not proved**
  (anti-concentration missing; `r2-route2-audit-506.md` `9584c38c`).
  No choice of the certificate family repairs this: the bound
  is on the probability that the read agrees with its own window at all.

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
2. **The `s = 62` example is not a misassignment.** `w0' = 0^400`,
   `Y = 1^63 0^337`, `w0 = 1^63 1^64 0^273`, `w = 1^63 0^2 1^62 0^273`:
   `d(Y,w0') = 63 = D1`, `d(w0,w0') = 127 = tau`, `d(w,w0) = 2`,
   `d(Y,w) = 62`, and `Y` shares a block with `w0'` and none with `w0`
   (verifier [A2]). But `d(w,w0') = 125 < tau = 127`, so `w0'` lies in
   `w`'s component (`w0` does too, at distance 2): the block match is a
   match inside `G`, and there is no wrong-component assignment. The
   sharp representative threshold is `tau - D1 = 64`, not `tau/2` and not
   `tau - 2 - D1`; the sup4 threshold `tau/2` is valid since
   `tau - D1 >= tau/2`.
3. **The tails.** At `L = 400` the note's conservative `q` equals `p0`,
   and the sharp tail `q_rep = P(Bin >= ceil(tau-D1))` equals the sup4
   `q`; the note's `q` is `12.95...` times the sup4 `q` (verifier [A3],
   [B]).

## 7. Consistency with the repaired sup5/sup6 at `60d4e40d`

The sup5/sup6 texts are the repaired ones on `origin/optimal-noisy`
`60d4e40d` (audited at `a9207093`, fixed at `07fb792a`), not the earlier
UNAUDITED versions this note originally consulted.

**Withdrawn as redundant or conflicting.**

* The sup5 Sec. 5 tail display `q = P(Bin >= ceil(tau/2))` is **already
  corrected** in sup5 (line 322 has
  `q = P(Bin >= ceil(tau-2-D1))`); only the exact observation
  `q_rep =` the sup4 `q` at `L = 400` is new here.
* "Lemma 5.2(1) and the `tau/2` threshold do not survive" is
  **withdrawn**: sup5 already uses `tau-2-D1`; moreover the sharp
  threshold is `tau-D1` and `tau/2` is valid (`tau/2 <= tau-D1`). The
  `[A2]` example is not realizable (Sec. 2.2).
* "sup5 Lemma 5.3's `O(nL)` claim is reduced to Question 4.6" is
  **withdrawn**: sup5 Lemma 5.3 is the block-dictionary work bound, proved
  for the combinatorial stages; the NN trie is a different assignment.
  The mass-stage bounded-word caveat is sup5 R-7 (below).
* sup5 Lemma 6.1's `D_{jj} >= 1-p0`, `O_{ji} <= q`, `rho <= 1/4` are
  **already in sup5** with the correct R-2 proof; the note's Lemma 5.2
  originally repeated the pre-repair error (now repaired in Sec. 5.1).
* sup6 Sec. 2's `p0, q` inputs: **partly redundant**. sup6 line 143 still
  displays the old `q = P(Bin >= ceil(tau/2))`, but its verifier Block B
  and Lemma 2.1 use the corrected `q = P(Bin >= ceil(tau-2-D1))`.
* "sup6 Lemma 2.1's correction `2^{-L/20}` is replaced by
  `2p0 + (32/3)hq + (16hq/3)^2`" is **withdrawn**: sup6 has already
  replaced it by the sharper `4p0+4q+8q^2+8p0q+4p0^2`; the note's was
  weaker and its proof invalid (Sec. 5.2). This note imports sup6's.
* "`(I_5)` is unchanged as a predicate" is **withdrawn**: repaired sup5's
  `(I_5)` includes `gamma`; Sec. 5.3 states it with `gamma`.
* "`(I_6)` changes in its correction term, no grid verdict changes" is
  **redundant**: sup6 already changed it; re-evaluating the Table 3.1
  rows with the sup6 correction gives HOLDS on every row ([H]).

**Cited as repaired.**

* `(I_5)` with `gamma`, `t_P`, `t_T`: sup5 Sec. 8 (lines 504-510).
* `rho <= 1/4` via `4hq <= 1-p0`: sup5 Lemma 6.1 (R-2).
* `v_G` and `(I_6)`: sup6 Lemma 2.1 and Sec. 3.
* `(DET)`, `(MAR)`, the guard and `R2_big` are untouched and remain open
  exactly as sup5/sup6 state; the mass stage's bounded-word `O(nL)` claim
  is sup5 R-7 (**OPEN**; `O(nL^2)` bit operations with exact rationals).

**Do `(I_5)`/`(I_6)` change?** `(I_5)` keeps the repaired sup5 form
(including `gamma`); it is justified if NN(`D1`) is solved, and is not
justified under exact agreement (the true `||A^{-1}||` is at least
`1/(a+hq)` and the variance lower bound exceeds `Delta` at `(400,480)`;
the `1771.74...` factor is withdrawn). `(I_6)` keeps the
repaired sup6 form with `v_G` from sup6 Lemma 2.1; its grid verdicts are
unchanged (all Table 3.1 rows HOLDS, re-evaluated in [H]) **but
conditional on the unproved variance bound**.

## 8. Finite verifier

`python3 docs/research/verify_506_r2_assign.py` (1125 exact checks; standard
library and `Fraction` only; no float in any assertion; no randomness)
checks:

* **[A]** the sup4 counterexamples: the `s = 1` read with no matching block;
  the distances of the `s = 62` example and their corrected reading
  (`d(w,w0') = 125 < tau`, so it is not a misassignment); the note's `q`
  being `p0` at `L = 400` and `> 12` times the sup4 `q`; and the sharp tail
  being exactly the sup4 `q`;
* **[B]** `2 D1 < tau`, `D3 = D1-2`, `tau - 2 - D1 > D3`,
  `tau - 2 - D1 < tau/2`, the all-window radius `tau-D1-1 >= D1`, and
  `tau-D1 >= tau/2` at `L in {400,401,1000,4000}`; at `L = 401` it also
  checks `ceil(tau-2-D1) = 63` against `int(tau)-2-D1 = 62`;
* **[C]** the identity `E[C(L-s,k)/C(L,k)] = (19/20)^k` by exhaustive exact
  summation for small `L`, `p0 < 1/2` via a rational Chernoff bound,
  `q <= p0`, `h p0 <= 1/8`, `h q <= 1/8` and `4 h q <= 1-p0` at
  `h = Kguard`, and the endpoint/monotonicity arithmetic for the universal
  `h p0` Chernoff bound;
* **[D]** the exact integer comparison `(19/20)^{L-tau} < 2^{-L/20}` and
  its form with a polynomial number of certificate attempts;
* **[E]** the projection trade-off: `k*` (least `k` with
  `h(1-k/L)^tau <= 1`) is `51` at `L = 400` and `103` at `L = 1000`, and
  `(19/20)^{k*} < 1/10` at both;
* **[F]** brute force on a small instance (`L = 8`, binary alphabet,
  `tau = 3`, `D = 1`), on the full 256-word family, and the sup4 analogue:
  the trie DFS equals the brute-force Hamming ball, every nonempty answer
  lies in one component, the sup4 block rule fails the `s = 1` analogue
  while the radius rule accepts it; a shared-prefix family with `h = 8`
  where the DFS visits at least `h + 4` nodes and at most `h(L+1)`
  (evidence only);
* **[G]** the mass arithmetic: `rho <= 1/4` from `h q <= 1/8`,
  `1-p0 >= 1/2`, `||A^{-1}|| <= 8/3` for the NN(`D1`) assignment, `h q <= 1/8`
  and `4 h q <= 1-p0` at
  `L in {400,1000,4000}`; the counterexample `A = [[3/4,1/8],[1/4,7/8]]`
  with first row of `A^{-1}` summing to `6/5` (so `c^T 1 = 1` is false);
  and the **refutation** for exact agreement at `(400,480)`:
  `a < 1-p0`, `1/(a+hq) > 10^5`, and the variance lower bound exceeds
  `Delta` but does not reach `1000 Delta` (the `5315.24...`/`1771.74...`
  factors are withdrawn);
* **[H]** the `(I_6)` verdicts at the sup6 Table 3.1 rows, pair and triple,
  with the old and the repaired sup6 correction terms, using the correct
  `sqrt(2 v Lambda / n)`; and the sup6 correction `<= 2^{-L/20}`;
* **[I]** the sharp representative threshold: on small exhaustive
  instances the minimum cross-representative-assignment distance is exactly
  `tau-D1`, never `tau-2-D1`.

The finite blocks are evidence/illustration; no universal statement rests
on them.

## 9. What is proved, imported, finite, open

**Proved here.** Lemma 2.1 (nearby window certifies the component),
Lemma 2.2 with the assignedness hypothesis (all-window radius `D1`,
representative radius `D3`, conservative threshold `tau-2-D1`), the tail
facts of Sec. 2.4 (the sharp threshold is `tau-D1`), Lemma 3.1
(exact-agreement identity), Theorem 3.2 (barrier with the `c_G` factor,
conditional on Hypothesis 3.2a), Corollary 3.3 (mass consequence), Lemma
4.3 (trie DFS correctness), Lemma 4.4 (work), Lemma 5.1 and 5.2 and 5.4
(mass interface).

**Imported (audited scopes).** Definitions; `Kguard` and
`h < K <= Kguard`; `X5(2)`; x8 Lemmas 4.2-4.4 (audited, with the `rho`
constant repaired from sup5 R-2); repaired sup5 Lemma 6.1 and Sec. 8
(`(I_5)` with `gamma`); repaired sup6 Lemma 2.1 and Sec. 3 (`v_G`,
`(I_6)`); log bounds; standard mathematics.

**Imported with status false (not relied on as proved).** The sup4
note's assignment existence lemma (false, per the audit; re-derived in
Sec. 6). Its `[A2]` "wrong component" reading is not realizable.

**Finite computations (evidence only).** The verifier's blocks [A], [C],
[E], [F], [G], [H], [I].

**Open.** Question 4.6 (is `V = O(L)`?); Hypothesis 3.2a (the
`|S| > L - tau` construction); the realizability of a bad DFS family in
`C_506`; `(SUP')` on all of `R2_open`; `(PSOUND)`; `X8'`; milestone 2.

## Ledger

* **Question.** After the sup4 audit: design and prove a deterministic
  worst-case word-RAM `O(nL)` assignment of all `n` reads to the recovered
  R2 components, with a positive Hamming radius, an explicit misassignment
  bound at `epsilon = 1/20`, and a valid `n`-scale mass estimate that plugs
  into the sup5/sup6 accuracy inequality; then state which sup5/sup6 lines
  are replaced and whether `(I_5)`/`(I_6)` change.
* **Result.** The assignment is exactly Hamming near-neighbour search at
  radius `D1 = floor((tau-1)/2)` (Lemmas 2.1-2.2 with assignedness):
  all-window NN(`D1`) guarantees radius `D1`, and `D3 = D1-2` is the
  one-representative-per-component radius. The note's `q = P(Bin >=
  ceil(tau-2-D1))` is a valid conservative misassignment bound (`q = p0 =
  4.09 x 10^-15` at `L = 400`); the sharp representative threshold is
  `tau-D1`, whose tail at `L = 400` is the sup4 `q = 3.16 x 10^-16`.
  Exact-agreement schemes cannot do it: their success is at most
  `c_G t(19/20)^{L-tau} <= c_G t 2^{-L/20}` with `c_G <= 3` on `R2_small`
  (Theorem 3.2, conditional on Hypothesis 3.2a), which makes the mass
  matrix ill-conditioned (`||A^{-1}|| >= 1/(a+hq)`) with a variance
  lower bound above `Delta`; the `1771.74...`/`5315.24...` error factors
  are withdrawn (Corollary 3.3). The trie DFS is a correct all-window
  radius-`D1` assignment in `O(hL + n(L+V))`; `V = O(L)` is open, so the
  packet's worst-case `O(nL)` assignment is **not delivered**. The mass
  interface is Lemmas 5.1-5.2 and 5.4, with the variance imported from
  repaired sup6 Lemma 2.1; `(I_5)` is repaired sup5's (with `gamma`) and
  `(I_6)` is repaired sup6's, whose Table 3.1 verdicts are unchanged.
* **Epistemic class.** Proved analytic statements (barrier, mass
  interface, reduction) plus exact finite computations in the companion
  verifier; imports at their audited scopes; the sup4 note's false lemma
  is re-derived, not trusted; sup5/sup6 are the repaired versions at
  `60d4e40d`. The note is a **partial result** and was repaired per its
  independent audit at `f16eeb0b`. No Lean, no lower bound on the general
  assignment problem, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `L >= 400`; `u >= 3`; `S in R2_small` where `c_G <= 3` and the
  diameter-2 form are used; Hypothesis 3.2a for the barrier's correctness
  display; the definitions of Sec. 1; exact dictionaries for the `O(nL)`
  claims.
* **Evidence.** Secs. 2-7; [verify_506_r2_assign.py](verify_506_r2_assign.py)
  (1125 exact checks); `r2-assign-audit-506.md`
  (`origin/research/506-s50-assignaudit-20261213`, `f16eeb0b`);
  [x8-route-506.md](x8-route-506.md) and its audit;
  [r2-sup5-506.md](r2-sup5-506.md) and [r2-sup6-506.md](r2-sup6-506.md)
  (repaired at `60d4e40d`).
* **Failed approaches.** The `D1+1` overlapping blocks of length `L-D1`
  (sup4; a mismatch at `D1` lies in every block); the threshold `tau/2` as
  "too strong" (it is valid; the sharp one is `tau-D1`, and the old
  `tau-2-D1` is the conservative one); the `[A2]` wrong-component
  counterexample (not realizable: `d(w,w0') = 125 < tau`); the
  `h q <= 1/4` route to `rho <= 1/4` (it gives only `1/2`; the correct
  inputs are `h q <= 1/8` and `4 h q <= 1-p0`); the row-sum identity
  `c^T 1 = 1` (false, `6/5`); the `[H]` check without the `sqrt(n)`;
  treating the conservative `q` as the corrected tail; the `h = L`
  rotation attempt at Hypothesis 3.2a (agreement and distance are easy,
  component separation is not controlled); fixed projections of density
  close to 1 (success `(19/20)^k`); short blocks with candidate
  verification (candidate lists unbounded); `h = 10^6`-scale arguments
  from an exact-agreement assignment.
* **Recommended next packet.** (i) Decide Question 4.6: a deterministic
  `O(L)`-query Hamming near-neighbour structure for `tau`-separated window
  sets, or a word-RAM lower bound for it (a lower bound would not refute the
  `#506` target, only this route). (ii) Prove or refute Hypothesis 3.2a by
  an explicit `C_506` truth with cross-component agreeing windows.
  (iii) Decide Conjecture 6.1 of sup6 (`R2_small` forces `m_w = 1`?),
  which would make the mass step trivial. (iv) `(DET)`/`(MAR)`
  uniformity. (v) `R2_big` and `(PSOUND)`.
* **Branch and commit.** `research/506-s50-assignfix-20261213`, based on
  `origin/research/506-s50-assign-20261213` (`67d87dee`) with
  `origin/optimal-noisy` (`60d4e40d`) merged in; this note and
  `verify_506_r2_assign.py` are committed on it (signed), not merged.

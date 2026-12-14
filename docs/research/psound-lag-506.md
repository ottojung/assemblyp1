# Aggregated lag-marginal self-checks at 5% noise: the two-run family is exactly blind below order `L`, the top lag separates it at `C·N*`, and an order-3 pair obstructs uniform `(P-sound)` (#506, milestone 2, leaf O7)

Status: **research note, no Lean, no milestone completion, not yet
audited**. Session 50, 2026-12-13, branch
`research/506-s50-psound6-20261213`, based on `origin/optimal-noisy` at
`d6733275` (merge 155: [psound-wide-506.md](psound-wide-506.md) with audit
[psound-wide-audit-506.md](psound-wide-audit-506.md), PASS with
R-W1..R-W8). It continues leaf O7 of [m2-gap-map-506.md](m2-gap-map-506.md)
§O7 after [psound-selfcheck-506.md](psound-selfcheck-506.md),
[psound-crosslength-506.md](psound-crosslength-506.md),
[psound-nonspread-506.md](psound-nonspread-506.md),
[psound-noncentral-506.md](psound-noncentral-506.md) and
[psound-wide-506.md](psound-wide-506.md) with their audits. It does not
repeat the ruled-out routes (fixed-`tau` without spread, raw-frequency
checks, width-9 statistics of any form, support-restricted width-`L`
studentised checks, KEY-L positivity at `|g| > L`).

Exactly `epsilon = 1/20` symmetric substitution; no other noise rate.
Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion finite verifier:
[`verify_506_psound_lag.py`](verify_506_psound_lag.py) (standard library
only; integers and `Fraction` only; no randomness; no floating point in any
decision). It checks the finite instances and constant arithmetic of
§§2-6; it checks no analytical proof.

Labels: **PROVED here** (argument in this note from the imports of §1.2),
**imported audited** (named note with an independent PASS audit, at that
scope), **VERIFIED FINITE** (exact bounded computation; for a concrete
word an exhaustive finite check is a proof for that instance), **OPEN**,
**REFUTED**, **OBSTRUCTED** (a named statistic or check family is shown
not to close, with an exact reason; not a refutation of the goal or of the
benchmark).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Aggregated lag-marginal check `Psi_lag` (§2.1): completeness for every truth, soundness under an explicit noncentrality condition, `O(nL)` worst-case time for `O(1)` lags | **PROVED here** (Theorems Lag-a/Lag-b; runtime §2.4). The check is the noisy pair-count analogue of `Psi_N` at every lag of a set `K`, all 16 cells, studentised, with the length header `m <= U` |
| 2 | Two-run family blindness (§3): `D_k(g_L) = 2 D_k(S_L)` for **every** `1 <= k <= L-1` | **PROVED here** (Lemma Blind), strengthening the merged width-9 statement to every width below `L`. Hence every statistic of the reads depending only on marginals of span `<= L-1` -- in particular every lag-`k` pair cell with `k <= L-2`, every short pattern of width `<= L-1` -- has the same law under `S_L` and `g_L`. The minimal marginal span is exactly `L`; the minimal subset-size order is `2` (the pair `{0,L-1}`), so "order" must mean span (repair in §3.2) |
| 3 | The literal all-lags requirement (a lag-pair check with `K = {1,...,L-1}` must reject `g_L` for every `L >= 10`) | **OBSTRUCTED** by item 2: at lags `1..L-2` there is no separation at any `n`; only the top lag `k = L-1` can separate. Conversely the top-lag `CC` cell does reject (§4): the family is not an obstruction to a check that includes `k = L-1`. This is a sub-requirement, not the whole of goal (1) of [psound-wide-506.md](psound-wide-506.md) §1.1 |
| 4 | Top-lag separation on the family (§4): exact `q_S(CC) = (L+118)/(3600(L+6))`, `q_g(CC) = (L+1686)/(3600(L+6))`, gap `98/(225(L+6))`; rejection at `n >= 2^43 N*`, and at `n >= 2^60 N*` together with completeness for `S_L` | **PROVED here** (Lemma Cell, Theorem TopLag) using (X5-2), (U-disp) and the audited family membership. Finite arithmetic VERIFIED FINITE |
| 5 | The audited `L = 10` pair `S = A^15 C`, `g = A^22 C A^8 C` is rejected by the single lag-9 `CC` cell for **every** `n >= 1` (header below `n_hdr`, `CC` test above) | **PROVED here** (Theorem AuditedPair); exact values VERIFIED FINITE |
| 6 | Uniform `(P-sound)` of any lag-pair check over all wrong candidates | **OBSTRUCTED** (§5, VERIFIED FINITE): at `L = 4`, `S = AACACC in C_506(4)` and primitive `g = AACAACCACACC` (m = 12) have identical lag-`k` pair marginals for all `k < L`, with minimal marginal order exactly `3`; at `L = 5` the same with `g = AACACCAACCAC`. Not an identical-read-law pair: the read laws differ at order 3 |
| 7 | `(P-sound)` restricted to class candidates `g in C_506(L)` | **OBSTRUCTED too** (§5, VERIFIED FINITE): `S = AACACC` and `g = AACCAC` are **both** in `C_506(4)` and in `C_506(5)`, have the same length `6`, identical lag-pair marginals and minimal marginal order `3` (`g` is a rotation of `reverse(S)`; the lag-`k` pair matrix of a reversal is the transpose). Census (§6): no cross-length pair-profile group among class words on the tested range, but same-length multi-rotation-class groups exist |
| 8 | Goal (3): `O(mL)` decision for `Phi_L` | **OPEN**, unchanged; not attempted here |

The honest summary: the aggregated lag-marginal route has an exact
dichotomy on the two-run family. Every lag below `L-1` is *exactly* blind
(order-`L-1` marginals agree), while the top lag `k = L-1` separates the
family at `C·N*` with a polynomial threshold. So the family does not
refute the lag-marginal idea, unlike the width-`L` support checks; what
refutes its uniform `(P-sound)` form is a different, finite phenomenon:
pairs whose first differing marginal has order `3` are invisible to
*every* lag-pair statistic at *every* `n`.

## 1. Setting and imports

### 1.1 Benchmark and notation (source facts)

As in [psound-nonspread-506.md](psound-nonspread-506.md) §1.1:
`C_506 = C_506(L)` is the class of primitive circular DNA words `S` of
length `h = |S| >= L` whose own-length `L`-spectrum fibre is a singleton
rotation class; reads are `n` iid oriented uniform-start length-`L`
windows of `S`, each coordinate independently substituted with probability
`1/20`: `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `lambda = 14/15`;
`q_S(y) = (1/h) sum_p prod_i K(S_{p+i}, y_i)`; `N*(B,L,delta)` is the
minimax requirement with a comparator that knows `B` but not `h`
([composition3-promise-506.md](composition3-promise-506.md) §1.2). `t =
log2(1/delta) >= 3`; for an integer exponent `u >= 3` we take `delta =
2^-u`.

For a word `W` and `k <= |W|`, `D_k(W)` is the cyclic `k`-mer count
vector, `P_W^{(k)} = D_k(W)/|W|`, and `P_W(c) = D_c(W)/|W|` for a pattern
`c`. For a read `Y` and `0 <= j <= L-k`, `Y[j..j+k-1]` is the width-`k`
window at `j`.

### 1.2 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| (U-disp) | at `n >= C_0 N*` with `C_0 = 2^60` and `U >= L`, the dispatch ceiling `U` satisfies `B <= U` | [psound-nonspread-506.md](psound-nonspread-506.md) §1.2 via [composition3-promise-506.md](composition3-promise-506.md) §X1' (audited) |
| (X5-2) | `N*(B,L,2^-u) >= B^4 u/(52500 L)` for `B > L` | [composition3-promise-506.md](composition3-promise-506.md) §X5 item 2 (audited) |
| (Fam) | for every `L >= 10`, `S_L = A^(L+5) C` and `g_L = A^(L+12) C A^(L-2) C` are primitive and both in `C_506(L)`, and `S_L` is non-spread | [psound-wide-506.md](psound-wide-506.md) Proposition 4.1, audited PASS in [psound-wide-audit-506.md](psound-wide-audit-506.md) |

No import is used outside its audited scope. In particular `X5(5)` (gap
map O8) and uniform cross-length `(US)` are neither used nor claimed, and
no lower bound for the benchmark is claimed.

## 2. The aggregated lag-marginal check

### 2.1 Definition

Fix `u >= 3`, `eps = 2^-u`, `G' = 2^23`, `C_0 = 2^60`, the dispatch
ceiling

```
U = max { v in [0, n+L+1] : G' v^4 u <= nL },
```

a finite lag set `K` with `1 <= k <= L-1` for `k in K`, and a candidate
`g` of length `m >= 1`. Put `M = 16 |K|` coordinates and

```
z = ln(4 M / eps).
```

For a read `Y` (of length `L`), a lag `k in K` and a letter pair `(a,b)`,
let

```
X(k,a,b) = (1/(L-k)) * # { 0 <= j <= L-k-1 : Y_j = a, Y_{j+k} = b },
```

the within-read pair count at distance `k` averaged over all positions.
Over the `n` reads let

```
qhat(k,a,b) = (1/n) sum_i X_i(k,a,b),      s^2(k,a,b) = (1/n) sum_i (X_i - qhat)^2,
tau(k,a,b)  = sqrt( 24 (s^2 + 2 z/n) z/n ) + 3 z/n,
q_g(k,a,b)  = (1/m) * # { i in Z_m : g_i = a, g_{i+k} = b }.
```

Then

```
Psi_lag(Y,g,u,K) accepts  iff  L <= m <= U  and  |qhat(k,a,b) - q_g(k,a,b)| <= tau(k,a,b)
                               for every k in K and every (a,b) in {A,C,G,T}^2.
```

`Psi_lag` is deterministic and length-blind (it uses only `n, L, u, K`,
the reads and `g`). The header `L <= m <= U` is the convention of the
benchmark (an estimator never outputs a word shorter than `L`); it makes
`q_g` a genuine lag-`k` pair marginal of `g` since `k <= L-1 < L <= m`. It is the lag-aggregated analogue of `Psi_N`
([psound-wide-506.md](psound-wide-506.md) §2.1): the variables are noisy
pair indicators (no deconvolution), and each read contributes `L-k` terms
at lag `k`.

### 2.2 Lemma Lag1 and completeness (Theorem Lag-a)

**Lemma Lag1 (PROVED here; the Bernoulli case of Lemma Z1).** *With the
notation of §2.1, `E X(k,a,b) = q_S(k,a,b)` where `q_S` is the noisy pair
probability, `X in [0,1]`, `sigma^2 = Var(X) <= q_S(1-q_S) <= q_S`, and
with probability at least `1 - eps`, simultaneously for every coordinate
`(k,a,b)`,*

```
sigma^2/4 - 4 z/n <= s^2 <= 2 sigma^2 + 2 z/n,
|qhat - q_S| <= sqrt(2 sigma^2 z/n) + (2/3) z/n.
```

(The lower bound on `s^2` is the one used in Theorem Lag-a below; it is part
of Lemma Z1's conclusion and was omitted from this display.)

*Proof.* `X` is an average of `L-k` indicators of events whose probability
is `q_S` for every `j` (stationarity of the read window), so `E X = q_S`,
`X in [0,1]` and `Var(X) <= E X^2 <= E X = q_S`. The two Bernstein
inequalities for bounded iid variables, the empirical-variance algebra
`(qhat - q_S)^2 <= 4 sigma^2 z/n + 2 z^2/n^2` and the union bound over
`M` coordinates with `4 M e^{-z} = eps` are the proof of Lemma Z1
([psound-nonspread-506.md](psound-nonspread-506.md) §2.3) verbatim with
`b = 1`. `[]`

**Theorem Lag-a (PROVED here from Lemma Lag1).** *Let `L >= 2`, `B >= L`,
`S in C_506` with `h <= B`, `u >= 3`. If `h <= U`, then for every `n >= 1`
and every `g in [S]`,*

```
Pr_S[ Psi_lag accepts g ] >= 1 - 2^-u.
```

*Proof.* `g in [S]` gives `q_g = q_S` at every coordinate. On the event of
Lemma Lag1, `|qhat - q_g| = |qhat - q_S| <= sqrt(2 sigma^2 z/n) +
(2/3) z/n`. If `sigma^2 >= 16 z/n` then `s^2 >= sigma^2/4 - 4z/n` and
`24(s^2 + 2z/n) >= 6 sigma^2 - 48 z/n >= 3 sigma^2 >= 2 sigma^2`; if
`sigma^2 < 16 z/n` the mean bound is `< sqrt(32) z/n + (2/3) z/n < 7 z/n
<= tau` (as `s^2 >= 0`). In both cases `|qhat - q_g| <= tau`. The header
holds because `m = h <= U`. `[]`

### 2.3 Soundness under noncentrality (Theorem Lag-b)

**Theorem Lag-b (PROVED here from Lemma Lag1).** *Let `L >= 2`, `u >= 3`.
For every truth `S`, every candidate `g` with `m <= U` and every
coordinate `(k,a,b)` with*

```
|q_S(k,a,b) - q_g(k,a,b)| > (21/2) sqrt( sigma^2 z/n ) + (27/2) z/n,
```

*where `sigma^2 = Var(X(k,a,b))` under `S`, one has
`Pr_S[ Psi_lag accepts g ] <= 2^-u`.*

*Proof.* On the Lemma Lag1 event (probability `>= 1 - eps`), acceptance
gives

```
|q_S - q_g| <= |q_S - qhat| + |qhat - q_g|
            <= [ sqrt(2 sigma^2 z/n) + (2/3) z/n ]
              + [ sqrt(24 (s^2 + 2z/n) z/n) + 3 z/n ].
```

Insert `s^2 + 2z/n <= 2 sigma^2 + 4z/n` and `sqrt(a+b) <= sqrt a + sqrt b`:

```
sqrt(24 (2 sigma^2 + 4z/n) z/n) <= sqrt(48) sqrt(sigma^2 z/n) + sqrt(96) z/n.
```

Since `sqrt(2) + sqrt(48) <= 3/2 + 7 = 17/2 < 21/2` and
`2/3 + sqrt(96) + 3 <= 2/3 + 49/5 + 3 = 202/15 < 27/2` (VERIFIED FINITE:
`2 <= 9/4`, `48 <= 49`, `96 <= 2401/25`), the displayed gap makes
acceptance impossible on the event. `[]`

The constants `21/2` and `27/2` are sufficient, not tight. They are chosen
so that the finite arithmetic of §4 is a rational computation.

### 2.4 Runtime (PROVED here)

For `|K| = O(1)` the check runs in worst-case `O(nL)` word-RAM operations
on every input, including undersampled ones: one `O(L)` pass per read per
lag accumulates the 16 cell counts (and their second moments) of
`X(k,a,b)`; `q_g(k,a,b)` is one `O(m)` scan per lag, computed only after
the `O(1)` test `m <= U`, and `m <= U <= (nL/(G'u))^{1/4} <= nL`; the header
computes `U` by binary search over `[0,n+L+1]` in `O(log n)` exact
comparisons. With `O(log n + log L)`-bit words the counters and rational
comparisons fit the bounded-word accounting of the scope lock.

For a lag set of size `L-1` (all lags) the same scheme costs `O(nL^2)`
naively: per read, all 16 cell counts at all lags are the cross-correlations
of the read's indicator strings, for which no `O(L)` exact word-RAM
algorithm is known (FFT gives `O(nL log L)`). The fixed-`O(1)`-lag form is
the one used below; `K = {L-1}` costs `O(1)` per read.

## 3. Exact blindness of the two-run family below order L

### 3.1 Lemma Blind

**Lemma Blind (PROVED here).** *For every `L >= 2` and every
`1 <= k <= L-1`,*

```
D_k(g_L) = 2 D_k(S_L),
```

*where `S_L = A^(L+5) C` and `g_L = A^(L+12) C A^(L-2) C`. At `k = L` the
counts differ: `D_L(S_L)(A^L) = 6` and `D_L(g_L)(A^L) = 13`.*

*Proof.* Count cyclic `k`-windows of `S_L` and `g_L` by their number of
`C`s, for `k <= L-1`.

*Zero `C`s.* A window is `A^k`. `S_L` has one `A`-run of length `L+5`, so
`D_k(S_L)(A^k) = L+5-k+1 = L+6-k`. `g_L` has `A`-runs `L+12` and `L-2`, so
`D_k(g_L)(A^k) = (L+13-k) + max(L-1-k, 0) = 2L+12-2k = 2(L+6-k)` because
`k <= L-1`.

*Exactly one `C`.* A window is `A^j C A^(k-1-j)`, `0 <= j <= k-1`. In
`S_L` every such pattern occurs exactly once (the `A`-run has length
`L+5 >= k-1`). In `g_L` it occurs once at each of the two `C`s: at the
first `C` the adjacent runs are `L+12` before and `L-2` after, and
`k-1 <= L-2` makes both fits automatic; at the second `C` they are `L-2`
before and `L+12` after, and `k-1 <= L-2` again. So the count is `2`.

*At least two `C`s.* `g_L` has exactly two `C`s, at cyclic distance
`L-1` (the short `A`-run has `L-2` letters between them) and `L+13`. A
length-`k` window containing both needs `k >= (L-1) + 1 = L`. `S_L` has one
`C`, so it has no such window at any `k`. Hence for `k <= L-1` both counts
are zero.

Summing the three cases gives the identity for `k <= L-1`. At `k = L` the
`A^L` count of `S_L` is `6` and of `g_L` is `13` (the short run no longer
contributes an `A^L` window; the first `C` contributes `13`), and
`13 != 2*6`. `[]`

### 3.2 Corollary Blind

**Corollary Blind (PROVED here).** *Let `L >= 2`. For every coordinate set
`J` contained in an interval of length at most `L-1` (i.e. with span
`max J - min J + 1 <= L-1`), the normalised clean and noisy marginals of
the read laws `q_{S_L}` and `q_{g_L}` at `J` agree; the minimal span at
which they differ is exactly `L`. In particular the contiguous
width-`r` marginals agree for every `1 <= r <= L-1`; consequently every
statistic of the reads that depends only on marginals of span `<= L-1`
has the same law under `S_L` and under `g_L`. In particular, for every
lag set `K` contained in `{1,...,L-2}` and every `n` with
`m_L = 2L+12 <= U`,*

```
Pr_{S_L}[ Psi_lag accepts g_L ] = Pr_{S_L}[ Psi_lag accepts S_L ] >= 7/8
```

*(the last by Theorem Lag-a at `u = 3`), so no such check can reject
`g_L` under `S_L` at any `n`.*

In this subsection the "order" of a marginal is its **span**. Marginals of
subset size `r <= L-1` are *not* all blind: at `L = 4` the order-2
marginal at `{0,3}` already differs, in the `(C,C)` cell, because it is
determined by `D_4`, not by `D_2`. (§5 uses "order" for the subset size;
there the minimal order `3` is a statement about triples.)

*Proof.* A read marginal at coordinate set `J` is `K^{tensor |J|}`
applied to the window marginal at `J`, which is determined by
`D_span(J)` (sum `D_span(J)` over the `span(J)`-mers extending the
observed pattern). By Lemma Blind `D_span(g_L) = 2 D_span(S_L)`, i.e. the
normalised marginals agree, for `span <= L-1`; and `K^{tensor |J|}` is
invertible. At span `L` the window law itself differs (Lemma Blind at
`k = L`), and the pair `{0,L-1}`, `(C,C)` cell, is an explicit difference
(Lemma Cell), so the minimal span is `L`. A lag-`k` pair statistic uses
only span `k+1`; `K` in `{1,...,L-2}` gives `k+1 <= L-1`. Since
`m_L <= U` and `h = L+6 < m_L`, both candidates pass the header, and the
predicted quantities `q_g` also agree. `[]`

Remark. This is the exact reason goal (1) cannot be met in the literal form
"lags `k = 1..L-1` must reject `g_L`": at lags below `L-1` the family is
indistinguishable at every `n`, not only at `C·N*`. It also strengthens the
merged width-9 statement of [psound-wide-506.md](psound-wide-506.md)
Proposition 4.1(iii) from `k = 9` to every `k <= L-1`.

## 4. The top lag separates the family at C·N*

### 4.1 Lemma Cell

**Lemma Cell (PROVED here; VERIFIED FINITE).** *At lag `k = L-1` and cell
`(C,C)`, the clean pair tables of `S_L` and `g_L` are*

```
P_{S_L}: (A,A) = (L+4)/(L+6), (C,A) = (A,C) = 1/(L+6), (C,C) = 0,
P_{g_L}: (A,A) = (2L+9)/(2L+12), (C,C) = (C,A) = (A,C) = 1/(2L+12),
```

*and the noisy pair probabilities are*

```
q_{S_L}(CC) = (L+118)/(3600(L+6)),
q_{g_L}(CC) = (L+1686)/(3600(L+6)),
q_{g_L}(CC) - q_{S_L}(CC) = 1568/(3600(L+6)) = 98/(225(L+6)).
```

*For the audited pair `L = 10`, `S = A^15 C`, `g = A^22 C A^8 C` the same
cell gives `q_S(CC) = 1/450`, `q_g(CC) = 53/1800` and gap `49/1800`.*

*Proof.* The clean tables are direct counts. For `S_L = A^(L+5)C` and lag
`L-1 < h`: the unique `C` is followed by an `A`, and preceded by an `A`;
the other `h-2 = L+4` positions see `(A,A)`. For `g_L`: the two `C`s are at
distance `L-1`, so one position is `(C,C)`, one is `(C,A)` (from the second
`C`, which is followed, `L-1` ahead, by an `A` because `L-1` lands in the
long run: `2L+12 - (L-1) - 1 = L+10 >= 0`), one is `(A,C)`, and the
remaining `m-3 = 2L+9` are `(A,A)`. The noisy value is

```
q_W(CC) = sum_{c,d} K(C,c) K(C,d) P_W(c,d)
        = (19/20)^2 P_W(C,C) + (19/20)(1/60) [P_W(C,*) + P_W(*,C) - 2 P_W(C,C)]
          + (1/60)^2 (1 - P_W(C,*) - P_W(*,C) + P_W(C,C)),
```

with `K(C,C) = 19/20`, `K(C,x) = 1/60` for `x != C`; substituting the two
tables gives the displayed fractions. `[]`

Remark. Both `q_S` and `q_g` tend to the noise floor `1/3600` as `L` grows:
two `A`s substituted to `C` already produce a `CC` pair at the last lag.
What decays is the *gap*, `98/(225(L+6)) = Theta(1/L)`; the variance of the
indicator is `Theta(1)`, not `Theta(1/L)`. This is why the top-lag cell is
analysed separately from the width-`L` support checks.

### 4.2 Theorem TopLag

**Theorem TopLag (PROVED here modulo (Fam), (U-disp), (X5-2); finite
arithmetic VERIFIED FINITE).** *Let `L >= 10`, `u >= 3`, `K = {L-1}`,
`B = 2L+12`. Then:*

* *(a) rejection at `C_1 N*` with `C_1 = 2^43`: for every
  `n >= C_1 N*(B,L,2^-u)`, `Pr_{S_L}[ Psi_lag accepts g_L ] <= 2^-u`;*
* *(b) at `C_0 N*` with `C_0 = 2^60`: for every `n >= C_0 N*(B,L,2^-u)` both
  `Pr_{S_L}[ Psi_lag accepts S_L ] >= 1 - 2^-u` and
  `Pr_{S_L}[ Psi_lag accepts g_L ] <= 2^-u`.*

*Proof.* Write `q = q_{S_L}(CC)`, `gap = q_g - q` from Lemma Cell, and
`z = ln(64/eps) <= (7/10)(u+6) <= (21/10) u` for `u >= 3` (VERIFIED
FINITE).

*Header.* `G' m^4 u <= nL` is needed for `m = B <= U`. With
`m = 2L+12 <= 4L` for `L >= 10` it is enough that `2^23 * 256 L^4 u <= nL`,
i.e. `n >= 2^31 L^3 u`. Now `N*(B,L,2^-u) >= B^4 u/(52500 L)
>= 16 L^4 u/(52500 L) = 16 L^3 u/52500` by (X5-2) (`B > L`), so
`C_1 N* >= 2^43 * 16 L^3 u/52500 >= 2^31 L^3 u` (VERIFIED FINITE:
`2^43*16/52500 = 2.68*10^9 >= 2^31 = 2.15*10^9`).

*Rejection.* By Theorem Lag-b it suffices that

```
gap > (21/2) sqrt(q z/n) + (27/2) z/n.
```

It is enough that each of the two terms is at most `gap/2`, i.e.

```
n >= 441 q z / gap^2     and     n >= 27 z / gap.
```

By Lemma Cell, `q/gap^2 = 3600 (L+118)(L+6)/1568^2`, so

```
441 q z/gap^2 = (441*3600/1568^2) (L+118)(L+6) z <= (13/20)(20.5) L^2 z <= 28 u L^2,
27 z/gap = 27*3600 (L+6) z/1568 <= 62 (L+6) z <= 209 u L,
```

using `(L+118)(L+6) <= 20.5 L^2` and `L+6 <= 1.6 L` for `L >= 10`
(VERIFIED FINITE, quadratic inequalities), and `z <= (21/10) u`. Both are
at most `2^43 N*` because `2^43 N* >= 2^43 * 16 L^3 u/52500
= 2.68*10^9 L^3 u >= 209 u L` for `L >= 10` (VERIFIED FINITE).

*Completeness.* At `C_0 N*`, `U >= L`: `G' L^3 u = 2^23 L^3 u <=
2^60 * 16 L^3 u/52500 = C_0 N* * L` since `2^23 <= 2^60*16/52500`
(VERIFIED FINITE), so `L^4 <= nL/(G'u)` and `L <= U` by maximality. By
(U-disp) (constant `C_0 = 2^60`) `B <= U`, hence `h = L+6 <= B <= U`, and
Theorem Lag-a applies. Rejection at `C_0 N*` follows from (a) since
`C_0 >= C_1`. `[]`

**Theorem AuditedPair (PROVED here; exact values VERIFIED FINITE).** *At
`L = 10`, `u = 3`, `K = {9}`, `S = A^15 C` and `g = A^22 C A^8 C`, for
every `n >= 1` either `m = 32 > U` (the check rejects by its header) or
`Pr_S[ Psi_lag accepts g ] <= 7/8`.*

*Proof.* `U = max{v : 2^23 v^4 * 3 <= 10 n}`. If `n < n_hdr =
ceil(3*2^23*32^4/10) = 2,638,827,906,663` then `32 > U`. If `n >= n_hdr`
then `n >= 10^4`, and Lemma Cell gives `q = 1/450`, `gap = 49/1800`,
so `441 q z/gap^2 <= 441*(1/450)*7*(1800/49)^2 = 9257 <= 10^4` and
`27 z/gap = 27*7*1800/49 = 6943 <= 10^4` (with `z = ln 512 <= 7`). Theorem
Lag-b applies. `[]`

### 4.3 What Theorem TopLag does not give

It does not give `(P-sound)` for all wrong candidates: §5 exhibits primitive
wrong candidates with the same pair marginals. It also does not give a
single absolute `C` from the known `N*` lower bound *without* the header
argument: the header is what bounds `m` and makes the variance at the
separating cell comparable to the gap. With `K` containing several lags,
the constants change but the argument is the same.

## 5. The order-3 obstruction: pair marginals are not (P-sound)

### 5.1 Reversal pairs

**Lemma Rev (PROVED here).** *Let `W` be a circular word and `rev(W)` its
reversal. For every `k` and every `(a,b)`, the lag-`k` pair count of
`rev(W)` is the transpose of that of `W`:*

```
N_k^{rev(W)}(a,b) = N_k^{W}(b,a).
```

*Hence `W` and `rev(W)` have identical lag-`k` pair marginals for every `k`
if and only if every lag-`k` pair-count matrix of `W` is symmetric.*

*Proof.* A position `i` of `rev(W)` is `-i` in `W`; so
`N_k^{rev}(a,b) = #{i : rev_i = a, rev_{i+k} = b}
= #{i : W_{-i} = a, W_{-i-k} = b}
= #{j : W_j = a, W_{j-k} = b}
= #{j : W_{j+k} = a, W_j = b} = N_k^{W}(b,a)`. `[]`

**Reversal preserves class membership (PROVED here).** *`rev` maps the
width-`L` fibre of `W` bijectively onto that of `rev(W)` (a word with the
same `L`-spectrum as `rev(W)` has, reversed, the same `L`-spectrum as
`W`), so `rev(W) in C_506(L)` iff `W in C_506(L)`.*

**Proposition 3wise (VERIFIED FINITE: exhaustive for these words;
membership by complete Euler enumeration).**

*(i) Different lengths. `L = 4`: `S = AACACC` (`h = 6`, `S in C_506(4)`)
and `g = AACAACCACACC` (`m = 12`, primitive) have all lag-`k` pair
marginals equal for `k = 0,1,2,3`, and the minimal marginal order at which
they differ is exactly `3`. `L = 5`: the same `S = AACACC in C_506(5)` and
`g = AACACCAACCAC` (`m = 12`, primitive) have all lag-`k` pair marginals
equal for `k = 0,...,4` and minimal marginal order exactly `3`.*

*(ii) Both in the class, same length. `L = 4` and `L = 5`:
`S = AACACC` and `g = AACCAC` are both in `C_506(L)`, both primitive with
`h = m = 6`, `g` is a rotation of `rev(S)`, and all lag-`k` pair marginals
agree for every `k < L`; the minimal marginal order is exactly `3`.*

*At the coordinate set `(0,1,3)` in (i) the counts are*

```
S:  (A,A,A) = 1, (A,A,C) = 0, (A,C,A) = 1, (A,C,C) = 1, (C,A,A) = 0, (C,A,C) = 2,
g:  (A,A,A) = 1, (A,A,C) = 1, (A,C,A) = 3, (A,C,C) = 1, (C,A,A) = 1, (C,A,C) = 3,
```

*normalised by `h = 6` resp. `m = 12` the differences are `±1/12 =
±1/(hm)`. In (ii) at the same coordinate set the counts are `1,0,1,1,0,2`
for `S` and `0,1,2,0,1,1` for `g`, differences `±1/6 = ±1/h`.*

*In every case `p_S != p_g` and `q_S != q_g` (the read laws differ).*

*Proof.* Exhaustive exact computation with `Fraction` in
[`verify_506_psound_lag.py`](verify_506_psound_lag.py), block [E]: all 16
cells at every lag `k < L`; all coordinate sets of order 1 and 2
(equality); one order-3 set (difference); primitivity by period scan;
width-`L` membership by complete Euler-circuit enumeration: `S` and
`AACCAC` have singleton fibres at `L = 4,5`, while the cross-length `g`'s
have fibres of `4` classes at `L = 4` and `2` at `L = 5` (so they are not
class candidates); `g = AACCAC` is a rotation of `rev(AACACC)`;
`D_L` differs, so `p_S != p_g`, and `K^{tensor L}` is invertible, so
`q_S != q_g`. `[]`

Remark. These are not identical-read-law pairs: their window laws differ at
order 3, so their read laws differ. They are invisible to every pair
statistic because the first differing marginal is a *triple*. The pair in
(ii) is the stronger obstruction: both members are class truths, so no
candidate-side class gate can separate them.

### 5.2 Consequence

**Corollary (OBSTRUCTED; PROVED here from Proposition 3wise).** *No
aggregated lag-pair check -- with any lag set `K`, any studentisation, any
adaptivity or randomisation based on the pair counts, and with or without a
candidate-side gate that accepts both `S` and `g` -- can be `(P-sound)` for
all wrong class candidates. For the pairs above, every check whose
acceptance event depends on the reads only through the lag-`k` pair counts
(`k < L`) and on the candidate only through `m <= U` and the predicted pair
marginals has the same acceptance probability for `S` and `g`, at every `n`
with `m <= U`.*

*Proof.* The pair marginals agree, so the predicted pair marginals agree,
`q_g = q_S` at every coordinate. A lag-pair check's acceptance predicate is
a function of the reads and of `(m, q_g)` only; with `q_g = q_S` and both
headers passing (`L <= m, h <= U`), the acceptance events for candidates
`g` and `S` coincide on every read tuple. Hence `Pr_S[accept g] =
Pr_S[accept S] >= 1 - 2^-u` by completeness, so `(P-sound)` fails. (The
reads are always drawn from the truth `S`; the window law of `g` is not
involved.) In (ii) both candidates pass `Phi_L` by Proposition 3wise. `[]`

## 6. Census, and what remains open

**Census (VERIFIED FINITE: binary primitive words, complete class membership by Euler enumeration).** For `L = 3..6` and lengths `h <= 10` (`h <= 12` at `L = 6`), group every word in `C_506(L)` by its full lag-pair profile `(P_k)_{k=0}^{L-1}` (rotation classes are counted separately):

| `L` | class words | profile groups with two lengths | same-length profile groups | of these, with more than one rotation class |
|---|---|---|---|---|
| 3 | 680 | 0 | 85 | 1 |
| 4 | 1416 | 0 | 135 | 28 |
| 5 | 1788 | 0 | 153 | 45 |
| 6 | 7648 | 0 | 451 | 226 |

So on this finite range two class candidates of *different* lengths always differ in some lag-pair marginal (no counterexample, no proof), while same-length pair-marginal collisions between non-rotation class words are common -- the first is `AAACCACC` vs `AACAACCC` at `L = 3`, and `AACACC` vs `AACCAC` (Proposition 3wise(ii)) at `L = 4,5`. The census is evidence only; the explicit pairs are proofs.

**Conditional separation.** If some lag-`k` pair cell differs, Lemma A of [psound-crosslength-506.md](psound-crosslength-506.md) gives `|P_S - P_g| >= 1/(hm)`, and Theorem Lag-b needs `n >= O(z q (hm)^2)` at that cell (`q` its noisy probability). The known lower bound `N* >= B^4 u/(52500 L)` is not strong enough to turn this into one absolute `C` uniformly in `L` (the worst case has `q = Theta(1)` and `hm = Theta(B^2)`, so the required `C` would grow with `L`); `X5(5)` or a sharper pair-sensitive lower bound would be needed. This is **OPEN**.

**Goal (3).** An `O(mL)` decision for `Phi_L` by BEST plus a dominator/arborescence-uniqueness test is not attempted here; it remains **OPEN** as recorded in [psound-wide-506.md](psound-wide-506.md) §5.

## 7. Finite verifier

`python3 docs/research/verify_506_psound_lag.py` (standard library and `Fraction`; exact; no randomness; no floating point in any decision) checks:

* **[A]** constants: `z <= (7/10)(u+6) <= (21/10)u` for `u = 3..600`; `(L+118)(L+6) <= 20.5 L^2`, `L+6 <= 1.6 L`, `2L+12 <= 4L` for `L >= 10`; `2^43*16/52500 >= 2^31`; `2^23 <= 2^60*16/52500`; `sqrt` bounds `2 <= 9/4`, `48 <= 49`, `96 <= 2401/25`, `3/2+7 <= 21/2`, `2/3+49/5+3 = 202/15 <= 27/2`.
* **[B]** Lemma Blind: for `L = 4..24` and every `k <= L-1`, `D_k(g_L) = 2 D_k(S_L)`; at `k = L`, `A^L` counts `6` vs `13`.
* **[C]** Lemma Cell: the clean pair tables and `q_S, q_g, gap` formulas for `L = 10..60` and the audited pair; the cell values `1/450`, `53/1800`, `49/1800`.
* **[D]** Theorem TopLag arithmetic: `441 q z/gap^2` and `27 z/gap` against the `N*` lower bound at `C_1 = 2^43`, and the header inequality at `C_1 N*`, for `L = 10..200` with exact rationals; the audited-pair thresholds `9257`, `6943` and `n_hdr = 2,638,827,906,663`.
* **[E]** Proposition 3wise and Lemma Rev: for `(AACACC, AACAACCACACC)` at `L = 4`, `(AACACC, AACACCAACCAC)` at `L = 5` (different lengths) and `(AACACC, AACCAC)` at `L = 4,5` (both in class, same length): all lag-pair marginals equal, minimal order `3`, the differing triple counts of §5.1, primitivity, singleton width-`L` fibres for `S` and `AACCAC` (and `4`/`2` classes in the cross-length `g`'s fibres at `L = 4`/`5`), `AACCAC` a rotation of `rev(AACACC)`, the transpose identity of Lemma Rev on a grid, and `D_L` differing.
* **[F]** the census table of §6.

The computations are evidence for the finite instances listed (and, for the concrete words, exhaustive decisions); the all-parameter statements are Lemma Blind, Corollary Blind, Lemma Cell, Theorems Lag-a/Lag-b, TopLag and AuditedPair above, modulo the audited imports of §1.2.

## 8. Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock (leaf O7, cross-length part): does an aggregated lag-marginal check have completeness for every truth, `(P-sound)` noncentrality uniform at `C·N*` for every non-spread truth and wrong candidate length, worst-case `O(nL)` time, and does it reject the family `S_L`/`g_L` for every `L >= 10` and the audited `L = 10` pair? If not, an exact obstruction for lag-pair checks.

**Result.** The check `Psi_lag` is defined and complete (Theorem Lag-a), sound under an explicit noncentrality condition (Lag-b), and `O(nL)` for `O(1)` lags. The two-run family is blind at every marginal order below `L` (Lemma Blind: `D_k(g_L) = 2D_k(S_L)` for `k <= L-1`), so no lag-pair check with lags below `L-1` can reject `g_L` at any `n`; the minimal order is exactly `L`. The top lag `k = L-1`, cell `CC`, separates the family with exact gap `98/(225(L+6))`, and rejects at `n >= 2^43 N*` (Theorem TopLag); the audited `L = 10` pair is rejected for every `n >= 1`. Uniform `(P-sound)` of any lag-pair check is **impossible**, both over all wrong candidates (cross-length pairs, minimal order 3) and over class candidates only (same-length both-in-class pairs, minimal order 3): the pairs of Proposition 3wise are invisible to all pair marginals at every `n`. O7 stays OPEN.

**Epistemic class.** New proofs (Lemma Blind, Corollary Blind, Lemma Cell, Theorems Lag-a/Lag-b/TopLag/AuditedPair) plus exact finite constructions and census (`VERIFIED FINITE`). Not Lean, no audit of this note, no benchmark lower bound, no milestone completion.

**Assumptions.** The #506 benchmark and scope lock; exactly `epsilon = 1/20`; single-strand oriented uniform-start common-length reads; `N*` with a `B`-knowing comparator; the imports of §1.2 at their audited scopes; `u >= 3`.

**Evidence.** §§2-6; `verify_506_psound_lag.py`; the audited notes of §1.2.

**Failed approaches.** (i) Hoping the family is blind only at width 9: it is blind at every order `< L` (Lemma Blind), so the obstruction is stronger than recorded. (ii) Assuming the top-lag `CC` cell has variance `Theta(1/L)` (as the width-9 intuition suggests): the noise floor `(1/60)^2` makes it `Theta(1)`, and the gap is `Theta(1/L)`; the separation survives only because the header bounds `m`, and it yields `n = O(L^2 z)`, polynomially below the header threshold. (iii) Trying to turn the `1/(hm)` gap lemma into one absolute `C`: with `q = Theta(1)` and `hm = Theta(B^2)` the required constant grows with `L` under the known `N*` lower bound. (iv) Hoping a candidate-side class gate rescues pair-marginal checks: the same-length both-in-class pair `AACACC`/`AACCAC` passes `Phi_L` on both sides and still has identical pair marginals.

**Recommended next packet.** (i) A triple-marginal (or higher) aggregated check with a `B`-scaled separation at `C N*`, or an exact obstruction for it (minimal marginal order 4); the pairs here show order 3 is the first live order. (ii) Cross-length both-in-class pairs with equal lag-pair profiles: none in the census, no proof; decide whether pair marginals separate every cross-length pair of class truths. (iii) An `O(mL)` decision for `Phi_L` via BEST + dominator/arborescence uniqueness.

**Branch and commit.** `research/506-s50-psound6-20261213`, based on `origin/optimal-noisy` at `d6733275`; this note and `verify_506_psound_lag.py` are committed on it (signed; see branch history).

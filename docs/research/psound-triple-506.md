# Triple-marginal self-checks at 5% noise: exact top-triple separation of the two-run family, an explicit sound class, and an order-4 obstruction pair (#506, milestone 2, leaf O7)

Status: **research note, no Lean, no milestone completion, independently
audited in [psound-triple-audit-506.md](psound-triple-audit-506.md) (PASS
with repairs R1-R7 applied)**. Session 50, 2026-12-14, branch
`research/506-s50-psound7-20261214`, based on `origin/optimal-noisy` at
`721dd505` (merge 159). It continues leaf O7 of
[m2-gap-map-506.md](m2-gap-map-506.md) §O7 after
[psound-selfcheck-506.md](psound-selfcheck-506.md),
[psound-crosslength-506.md](psound-crosslength-506.md),
[psound-nonspread-506.md](psound-nonspread-506.md),
[psound-noncentral-506.md](psound-noncentral-506.md),
[psound-wide-506.md](psound-wide-506.md) and
[psound-lag-506.md](psound-lag-506.md) with their audits. It does not repeat
the ruled-out routes (fixed-`tau` without spread, raw-frequency checks,
width-9 statistics of any form, support-restricted width-`L` studentised
checks, lag-pair checks as a uniform `(P-sound)` route, KEY-L positivity at
`|g| > L`).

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
[`verify_506_psound_triple.py`](verify_506_psound_triple.py) (standard
library only; integers and `Fraction` only; no randomness; no floating
point in any decision; 2873 exact checks in the default run, 2877 with
`--extended`). It checks the finite instances, the census and the
constant arithmetic of §§2-6; it checks no analytical proof.

Labels: **PROVED here** (argument in this note from the imports of §1.2),
**imported audited** (named note with an independent PASS audit, at that
scope), **VERIFIED FINITE** (exact bounded computation; for a concrete word
an exhaustive finite check is a proof for that instance), **OPEN**,
**REFUTED**, **OBSTRUCTED** (a named statistic or check family is shown not
to close, with an exact reason; not a refutation of the goal or of the
benchmark).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Aggregated triple-marginal check `Psi_tri` (§2.1): completeness for every truth, soundness under an explicit noncentrality condition, `O(nL)` worst-case for `O(1)` triples | **PROVED here** (Theorems Tri-a/Tri-b; runtime §2.4) |
| 2 | Two-run family `S_L`/`g_L` at the top triple `J = (0,1,L-1)`, cell `(C,A,C)` (§3): exact `q_S`, `q_g`, gap, and rejection at `n >= 2^15 N*` | **PROVED here** (Lemma TriCell, Theorem TriLag) |
| 3 | An explicit class where `(P-sound)` at `C N*` is proved: any pair with a triple cell `q_S <= Q_0` and gap `>= b_0/L` (`Q_0 = 1/400`, `b_0 = 931/4500`) is rejected at `C N*` with `C = 2^23` for `B > L` and `C = 2^35` for `B = L` | **PROVED here** (Theorem Tri-c, Corollary TriClass) |
| 4 | The order-3 pairs of [psound-lag-506.md](psound-lag-506.md) §5 (cross-length, and same-length both-in-class) are rejected by `Psi_tri` at explicit `C N*` | **PROVED here** modulo exact finite values (Theorem TriPairs; VERIFIED FINITE) |
| 5 | Uniform `(P-sound)` of any triple-marginal check over all class candidates, together with `(P-complete)` for the truth | **OBSTRUCTED** (§5): the pair `S = AAACAACCCACC`, `g = AAACCACCCAAC` is in `C_506(L)` for `L = 6,7`, has identical marginals at every lag triple, and differs at order 4. No triple-marginal check can be both complete for the truth and uniformly `(P-sound)` at `C N*` |
| 6 | Do triple marginals at all lag triples separate every pair of distinct class truths? | **NO** by item 5: an exact order-4 obstruction pair from the census |
| 7 | Do pair marginals separate every cross-length pair of class truths? | **OPEN**: census evidence only, no collision for `L = 3..8` with `h <= 16` (§6) |
| 8 | Goal (3): `O(mL)` decision for the fibre predicate `Phi_L` | **OPEN**, not attempted here |

The honest summary: triple marginals are the first order above the
lag-pair obstruction. `Psi_tri` is complete for every truth and `O(nL)`
for `O(1)` triples, it separates the two-run family at the top triple with
an explicit constant (`2^15`; the pair analysis proves `2^43`, neither is
optimised), and it is provably `(P-sound)` at `C N*` on an explicit class
of pairs. But the same census that makes this possible also exhibits a
both-in-class pair with **identical triple marginals at every lag triple**:
no triple-marginal check can be uniformly `(P-sound)`. The next live order
is 4.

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

For a coordinate set `J` with `0 in J` and `max J <= L-1`, and a pattern
`x` on `J`, the clean window marginal is
`p_W(J,x) = N_W(J,x)/|W|`, where `N_W(J,x)` is the number of cyclic starts
`i` with `W_{i+j} = x_j` for every `j in J`. It is a projection of
`D_{span(J)}(W)`, and the noisy marginal is
`q_W(J,x) = sum_{x'} (prod_{j in J} K(x'_j, x_j)) p_W(J,x')`. `K` is
invertible (`K = (14/15) I + (1/60) J` with `J` the all-ones matrix,
eigenvalues `1` and `14/15`), so `q_W = q_{W'}` on every coordinate set iff
`p_W = p_{W'}` on every coordinate set.

### 1.2 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| (Z1) | for iid `[0,1]` variables `X_i` with mean `q` and variance `sigma^2`, empirical mean `qhat` and variance `s^2`, and `z = ln(4M/eps)`: with probability `>= 1 - eps`, `sigma^2/4 - 4z/n <= s^2 <= 2 sigma^2 + 2z/n` and `|qhat - q| <= sqrt(2 sigma^2 z/n) + (2/3) z/n` | [psound-nonspread-506.md](psound-nonspread-506.md) §2.3 (Lemma Z1), audited in [psound-nonspread-audit-506.md](psound-nonspread-audit-506.md) |
| (U-disp) | at `n >= C_0 N*` with `C_0 = 2^60` and `U >= L`, the dispatch ceiling `U` satisfies `B <= U` | ibid. §1.2 via [composition3-promise-506.md](composition3-promise-506.md) §X1' (audited) |
| (X5-2) | `N*(B,L,2^-u) >= B^4 u/(52500 L)` for `B > L` (`c_B = 1/52500`) | [composition3-promise-506.md](composition3-promise-506.md) §X5 item 2 (audited); the explicit `c_B` is the sample constant of [composition3-audit-506.md](composition3-audit-506.md) §2.2 |
| (X5-3) | `N*(L,L,delta) >= 10^{-8} L (t + ln L)` | ibid. §X5 item 3 (audited) |
| (Fam) | for every `L >= 10`, `S_L = A^(L+5) C` and `g_L = A^(L+12) C A^(L-2) C` are primitive and both in `C_506(L)`, and `S_L` is non-spread | [psound-wide-506.md](psound-wide-506.md) Proposition 4.1, audited PASS in [psound-wide-audit-506.md](psound-wide-audit-506.md) |

No import is used outside its audited scope. In particular `X5(5)` (gap
map O8) and uniform cross-length `(US)` are neither used nor claimed, and
no lower bound for the benchmark is claimed.

## 2. The aggregated triple-marginal check

### 2.1 Definition

Fix `u >= 3`, `eps = 2^-u`, `G' = 2^23`, `C_0 = 2^60`, the dispatch
ceiling

```
U = max { v in [0, n+L+1] : G' v^4 u <= nL },
```

a finite set `T` of triples `J = (0,a,b)` with `1 <= a < b <= L-1`, and a
candidate `g` of length `m >= 1`. Put `M = 64 |T|` coordinates and

```
z = ln(4 M / eps).
```

For a read `Y` (of length `L`), a triple `J = (0,a,b) in T` and a pattern
`x in {A,C,G,T}^3`, let

```
X(J,x) = (1/(L-b)) * # { 0 <= j <= L-b-1 : Y_j = x_0, Y_{j+a} = x_1, Y_{j+b} = x_2 },
```

the within-read triple count at `J` averaged over all positions. Over the
`n` reads let

```
qhat(J,x) = (1/n) sum_i X_i(J,x),     s^2(J,x) = (1/n) sum_i (X_i - qhat)^2,
tau(J,x)  = sqrt( 24 (s^2 + 2 z/n) z/n ) + 3 z/n,
q_g(J,x)  = sum_{x'} (prod_{j in J} K(x'_j, x_j)) p_g(J,x'),
            p_g(J,x') = (1/m) * # { i in Z_m : g_{i+j} = x'_j for every j in J }.
```

`q_g` is the candidate's *noisy* triple marginal, i.e. the same channel `K`
applied to its clean marginal (as in §1.1); with the clean marginal instead,
`q_g = p_S` but `E qhat = q_S != p_S`, and the completeness theorem below is
false (family of §3, `L = 10`, cell `(C,A,C)`: `q_S = 181/86400`,
`p_S = 0`). The checks below use `T` nonempty, hence `L >= 3`; for `T` empty
the check is the bare header test and `z` is not defined.

Then

```
Psi_tri(Y,g,u,T) accepts  iff  L <= m <= U  and  |qhat(J,x) - q_g(J,x)| <= tau(J,x)
                              for every J in T and every x in {A,C,G,T}^3.
```

`Psi_tri` is deterministic and length-blind (it uses only `n, L, u, T`,
the reads and `g`). The header `L <= m <= U` is the convention of the
benchmark (an estimator never outputs a word shorter than `L`); it makes
`q_g` a genuine triple marginal of `g` since `b <= L-1 < L <= m`. It is the
triple analogue of `Psi_lag` ([psound-lag-506.md](psound-lag-506.md)
§2.1) and of `Psi_N` ([psound-wide-506.md](psound-wide-506.md) §2.1): the
variables are noisy triple indicators (no deconvolution), and each read
contributes `L-b` terms at the triple `J`.

### 2.2 Lemma Tri1 and completeness (Theorem Tri-a)

**Lemma Tri1 (PROVED here; the Bernoulli case of (Z1)).** *With the
notation of §2.1, `E X(J,x) = q_S(J,x)`, `X in [0,1]`,
`sigma^2 = Var(X) <= q_S(1-q_S) <= q_S`, and with probability at least
`1 - eps`, simultaneously for every coordinate `(J,x)`,*

```
sigma^2/4 - 4 z/n <= s^2 <= 2 sigma^2 + 2 z/n,
|qhat - q_S| <= sqrt(2 sigma^2 z/n) + (2/3) z/n.
```

*Proof.* The read start is uniform on `Z_h` and the cyclic word is
rotation invariant, so for every offset `j` the indicator of
`{Y_j = x_0, Y_{j+a} = x_1, Y_{j+b} = x_2}` has the same probability
`q_S(J,x)`; hence `E X = q_S`. `X in [0,1]` and `Var(X) <= E X^2 <= E X`.
Apply (Z1) at `b = 1` to the `M` coordinates and take the union bound with
`4 M e^{-z} = eps`. `[]`

**Theorem Tri-a (completeness; PROVED here from Lemma Tri1).** *Let
`L >= 3`, `B >= L`, `S in C_506` with `h <= B`, `u >= 3`. If `h <= U`,
then for every `n >= 1` and every `g in [S]`,*

```
Pr_S[ Psi_tri accepts g ] >= 1 - 2^-u.
```

*Proof.* `g in [S]` gives `q_g = q_S` at every coordinate. On the event of
Lemma Tri1, `|qhat - q_g| = |qhat - q_S| <= sqrt(2 sigma^2 z/n) +
(2/3) z/n`. If `sigma^2 >= 16 z/n` then `s^2 >= sigma^2/4 - 4z/n` and
`24(s^2 + 2z/n) >= 6 sigma^2 - 48 z/n >= 3 sigma^2 >= 2 sigma^2`; if
`sigma^2 < 16 z/n` the mean bound is `< sqrt(32) z/n + (2/3) z/n < 7 z/n
<= tau` (as `s^2 >= 0`). In both cases `|qhat - q_g| <= tau`. The header
holds because `m = h <= U`. `[]`

### 2.3 Soundness under noncentrality (Theorem Tri-b)

**Theorem Tri-b (PROVED here from Lemma Tri1).** *Let `L >= 3`, `u >= 3`.
For every truth `S`, every candidate `g` with `m <= U` and every
coordinate `(J,x)` with*

```
|q_S(J,x) - q_g(J,x)| > (21/2) sqrt( sigma^2 z/n ) + (27/2) z/n,
```

*where `sigma^2 = Var(X(J,x))` under `S`, one has
`Pr_S[ Psi_tri accepts g ] <= 2^-u`.*

*Proof.* On the Lemma Tri1 event (probability `>= 1 - eps`), acceptance
gives

```
|q_S - q_g| <= |q_S - qhat| + |qhat - q_g|
            <= [ sqrt(2 sigma^2 z/n) + (2/3) z/n ]
              + [ sqrt(24 (s^2 + 2z/n) z/n) + 3 z/n ].
```

Insert `s^2 + 2z/n <= 2 sigma^2 + 4z/n` and
`sqrt(a+b) <= sqrt a + sqrt b`:

```
sqrt(24 (2 sigma^2 + 4z/n) z/n) <= sqrt(48) sqrt(sigma^2 z/n) + sqrt(96) z/n.
```

Since `sqrt(2) + sqrt(48) <= 3/2 + 7 = 17/2 < 21/2` and
`2/3 + sqrt(96) + 3 <= 2/3 + 49/5 + 3 = 202/15 < 27/2`
(VERIFIED FINITE: `2 <= 9/4`, `48 <= 49`, `96 <= 2401/25`), the displayed
gap makes acceptance impossible on the event. `[]`

### 2.4 The explicit class and B-scaled separation (Theorem Tri-c)

**Theorem Tri-c (PROVED here from Theorem Tri-b).** *Let `L >= 3`,
`m >= L`, `u >= 3`, and suppose that at one triple coordinate `J in T`*
`q := q_S(J,x) <= Q` *and* `beta := |q_S(J,x) - q_g(J,x)| >= b`. *Then for
every*

```
n >= max( 441 Q z / b^2,  27 z / b )
```

*one has `Pr_S[ Psi_tri accepts g ] <= 2^-u` (for `m > U` the check
rejects outright, so the header needs no separate case).*

*Proof.* `sigma^2 <= q_S <= Q`. Each of the two terms of Theorem Tri-b is
at most `b/2`: `(21/2) sqrt(Q z/n) <= b/2` iff `n >= 441 Q z/b^2`, and
`(27/2) z/n <= b/2` iff `n >= 27 z/b`. At equality the first term is in
fact `< b/2`: `sigma^2 <= q(1-q) <= Q(1-Q) < Q` for `Q < 1`, and
`sigma^2 <= 1/4 < Q = 1` for `Q = 1`, so the strict hypothesis of
Theorem Tri-b holds. `[]`

**Corollary TriClass (PROVED here; the B-scaled separation).** *Let
`Q_0 = 1/400`, `b_0 = 931/4500`, `|T| = 1`, and suppose a pair `(S,g)` with
`S in C_506`, `|S| <= B`, `L <= m`, has a triple coordinate `J in T` with
`q_S <= Q_0` and `|q_S - q_g| >= b_0/L`. Then, for every `u >= 3`,*

* *if `B > L`: `Pr_S[ Psi_tri accepts g ] <= 2^-u` for every
  `n >= 2^23 N*(B,L,2^-u)`;*
* *if `B = L`: the same for every `n >= 2^35 N*(B,L,2^-u)`.*

*Proof.* Let `mx = max(441 Q_0/b_0^2, 27/b_0) = 27/b_0 = 121500/931`
(VERIFIED FINITE). Then `z <= (13/5)u` for `u >= 3` (as
`z = (8 + u) ln 2` for `|T| = 1`, `ln 2 <= 7/10`, and `5.6 <= 1.9 u`), so
Theorem Tri-c gives rejection at
`n_0 <= L z max(441 Q_0 L/b_0^2, 27/b_0)`
(the first term carries `L^2`, not `L`).

If `B > L`, (X5-2) gives `N* >= B^4 u/(52500 L) >= L^3 u/52500`, hence
`n_0 / N* <= (13/5) 52500 max(441 Q_0 L/b_0^2, 27/b_0)/L^2
<= 2^23` for every `L >= 2`: the ratio is decreasing in `L` and at `L = 2`
it is `33169500000/7448 < 2^23` (VERIFIED FINITE).

If `B = L`, no `N*` bound is needed. If `U < L` then `Psi_tri` rejects
every candidate by its header. If `U >= L` then `G' L^4 u <= n L`, i.e.
`n >= G' L^3 u`, and
`n_0 <= (13/5) u max(441 Q_0 L^2/b_0^2, 27 L/b_0) <= (3393/10) L^2 u
<= G' L^3 u` (VERIFIED FINITE), so Theorem Tri-c rejects. Hence the claim
holds for every `n >= 1`, in particular at `2^35 N*`. (The earlier
`h = m = L` is wrong: `B = L` forces only `h = L`; the candidate length
`m` is not bounded by `B`.) `[]`

The class is explicit: it is the set of pairs whose separating triple cell
is rare (`q_S <= 1/400`) and whose normalised gap is at least
`931/(4500 L)`. It contains the two-run family at every `L >= 10` (§3) and
no check of a guess is needed to decide membership for a concrete pair.
It is not every pair with distinct triple marginals; for those the same
integrality argument gives only `beta >= 1/(60^3 h m)` (the vector
`60^3 h m (q_S - q_g)` is a nonzero integer vector), which yields
`C = O(L)` rather than an absolute constant by this route. That is the
same `L`-factor obstruction that [psound-lag-506.md](psound-lag-506.md) §6
records for pairs, and it is a limitation of the proof, not a lower bound.

### 2.5 Runtime (PROVED here)

For `|T| = O(1)` the check runs in worst-case `O(nL)` word-RAM operations
on every input, including undersampled ones: one `O(L)` pass per read per
triple accumulates the 64 cell counts (and their second moments) of
`X(J,x)`; `q_g(J,x)` is one `O(m)` scan per triple, computed only after
the `O(1)` test `m <= U`, and `m <= U <= (nL/(G'u))^{1/4} <= nL`; the
header computes `U` by binary search over `[0,n+L+1]` in `O(log n)` exact
comparisons. With `O(log n + log L)`-bit words the counters and rational
comparisons fit the bounded-word accounting of the scope lock.

For all triples at all spans the naive cost is `O(nL^3)`; the fixed
`O(1)`-triple form is the one used below.

## 3. The two-run family: exact top-triple separation

Throughout this section `S_L = A^(L+5) C` (`h = L+6`) and
`g_L = A^(L+12) C A^(L-2) C` (`m = 2L+12`), and
`J = (0, 1, L-1)` (span exactly `L`).

### 3.1 Lemma TriCell

**Lemma TriCell (PROVED here; VERIFIED FINITE).** *For every `L >= 10` the
clean triple counts at `J = (0,1,L-1)` are*

```
N_S: (A,A,A) = L+3,  (C,A,A) = 1,  (A,C,A) = 1,  (A,A,C) = 1,  else 0,
N_g: (A,A,A) = 2L+7, (C,A,C) = 1, (C,A,A) = 1, (A,C,A) = 2, (A,A,C) = 1, else 0,
```

*and at the cell `(C,A,C)` the noisy probabilities are*

```
q_S = (57L+6670)/(216000(L+6)),   q_g = (57L+96046)/(216000(L+6)),
q_g - q_S = 931/(2250(L+6)).
```

*Moreover `q_S <= 181/86400` and `q_g - q_S >= 931/(4500L)`.*

*Proof.* The counts are direct. In `S_L` the unique `C` is at position
`L+5`: as first coordinate it gives `(C,A,A)` (both forward offsets land in
the `A`-run), as second coordinate `(A,C,A)`, and as third coordinate
`(A,A,C)`; every other position gives `(A,A,A)`, `L+3` of them. In `g_L`
the `C`s are at `c_1 = L+12` and `c_2 = c_1 + L - 1`: `i = c_1` gives
`(C,A,C)`, `i = c_2` gives `(C,A,A)`, `i = c_1 - 1` and `i = c_2 - 1` give
`(A,C,A)`, `i = 13 = c_1 - (L-1)` gives `(A,A,C)`, and the remaining
`2L+7` positions give `(A,A,A)` (all five indices distinct for
`L >= 10`).

The noisy values follow from `K(C,C) = 19/20`, `K(A,A) = 19/20` and
`K(a,b) = 1/60` for `a != b`:
`q_S = [(L+3)(19/72000) + 2(361/24000) + 1/216000]/(L+6)
= (57L+6670)/(216000(L+6))`, and `q_g` is the same expression with
`(L+3, 2, 1)` replaced by `(2L+7, 4, 2)` over `2(L+6)`, giving
`q_g - q_S = 931/(2250(L+6))`. The two bounds are rational inequalities
valid for every `L >= 10`: `q_S` is decreasing because
`q_S(L) - q_S(L+1)` has numerator `6328 > 0`, so
`q_S <= q_S(10) = 181/86400`; and
`931/(2250(L+6)) >= 931/(4500L)` is `2L >= L+6`, i.e. `L >= 6`. Both are
checked exactly for `L = 10..200`. `[]`

### 3.2 Theorem TriLag

**Theorem TriLag (PROVED here modulo (Fam), (X5-2), (U-disp) and (Z1);
finite arithmetic VERIFIED FINITE).** *Let `L >= 10`, `u >= 3`,
`T = {(0,1,L-1)}`, `B = 2L+12`. Then:*

* *(a) rejection at `C_1 N*` with `C_1 = 2^15`: for every
  `n >= C_1 N*(B,L,2^-u)`, `Pr_{S_L}[ Psi_tri accepts g_L ] <= 2^-u`;*
* *(b) at `C_0 N*` with `C_0 = 2^60`: for every `n >= C_0 N*(B,L,2^-u)`
  both `Pr_{S_L}[ Psi_tri accepts S_L ] >= 1 - 2^-u` and
  `Pr_{S_L}[ Psi_tri accepts g_L ] <= 2^-u`.*

*Proof.* (a) Write `q = q_S`, `gap = q_g - q` from Lemma TriCell. If
`m > U` the check rejects by its header. Otherwise Theorem Tri-c applies
as soon as `n >= n_0 = max(441 q z/gap^2, 27 z/gap)`. Lemma TriCell gives
`441 q/gap^2 <= 24 L^2` and `27/gap <= 131 L`, hence `n_0 <= 24 L^2 z`
for `L >= 10` (as `24 L^2 >= 131 L`; `441 q/(gap^2 L^2)` is decreasing in
`L` and `27/gap = (60750/931)(L+6) <= 131 L` for `L >= 6`), and
`z <= (13/5)u`, so `n_0 <= (312/5) L^2 u`. By (X5-2) with `B = 2L+12 > L`,
`N* >= 16 L^3 u/52500`, so
`2^15 N* >= 2^15 * 16 L^3 u/52500 = (524288/52500) L^3 u
>= (312/5) L^2 u` for `L >= 10` (VERIFIED FINITE: `(524288/52500) L >=
312/5` for `L >= 7`). Hence `n >= 2^15 N* >= n_0`.
(b) Completeness: at `C_0 N*`, `U >= L` as in (a) with `2^23 <= 2^60 *
16/52500`, and `B <= U` by (U-disp); since `h = L+6 <= B`, Theorem Tri-a
applies. Rejection follows from (a) as `2^60 >= 2^15`. `[]`

### 3.3 What Theorem TriLag does not give

It gives no uniform `(P-sound)`: §5 exhibits both-in-class pairs with
identical triple marginals. It does not give a single absolute `C`
without the header discussion of (a): the header argument is what allows
`m > U` to be treated as a rejection. It also uses only one triple; adding
triples changes the constants (`M` and `z`) but not the argument.

## 4. The order-3 pairs are separated

**Theorem TriPairs (PROVED here modulo exact finite values; VERIFIED
FINITE).** *Let `T = {(0,1,3)}`, `u = 3`, and let `(L,S,g)` be one of
the four pairs of [psound-lag-506.md](psound-lag-506.md) §5.1:
`(4, AACACC, AACAACCACACC)`, `(5, AACACC, AACACCAACCAC)` (cross-length) and
`(4 or 5, AACACC, AACCAC)` (both in `C_506(L)`, same length). Then the
check is rejected at the cell `(A,A,C)`:*

```
q_S = 6527/648000,      q_g = 50431/648000 (cross-length) or 6289/43200 (same length),
gap = 686/10125 (cross-length) or 1372/10125 (same length),
```

*and `Pr_S[ Psi_tri accepts g ] <= 1/8` for every
`n >= 2^17 N*(B,L,1/8)` with `B = max(h,m)`.*

*Proof.* The pair marginals agree at every lag (by the cited proposition),
so the first differing order is 3; the exact triple counts at `(0,1,3)`
are those displayed there. The best cell over all 64 is `(A,A,C)` with
`n_0/z = max(441 q/gap^2, 27/gap) = 594772875/614656` (cross-length) or
`594772875/2458624` (same length). With `z <= (13/5) u = 39/5` and
`N* >= B^4 u/(52500 L)` (X5-2; `B >= L+1` in all four cases), `n_0 <=
2^17 N*` (VERIFIED FINITE). `[]`

## 5. The order-4 obstruction: the triple-marginal census

### 5.1 The pair

**Proposition Quad (VERIFIED FINITE: exhaustive for these words;
membership by complete Euler enumeration).** *The words
`S = AAACAACCCACC` and `g = AAACCACCCAAC` have length `12`, are primitive,
are distinct rotation classes, and lie in `C_506(L)` for `L = 6` and
`L = 7`. Their marginals agree at every coordinate set of size `<= 3`
with span `<= L` (hence at every lag triple), and differ at order 4: at
`J = (0,1,2,4)` and pattern `(C,C,A,C)` the normalised counts are `1/12`
for `S` and `1/6` for `g`.*

The profile at order 3 includes every triple `(0,a,b)` with
`1 <= a < b <= L-1` and every pattern, normalised by the length; the
equality is checked for `L = 6` and `L = 7` in
[`verify_506_psound_triple.py`](verify_506_psound_triple.py) block `E`,
both for the clean counts and for the noisy marginals (which is automatic
by invertibility of `K`, and checked directly). The read laws of `S` and
`g` therefore differ, but not before order 4.

### 5.2 Every triple-marginal check is obstructed

**Theorem TriObs (OBSTRUCTED; PROVED here from Proposition Quad and
Theorem Tri-a).** *No aggregated triple-marginal check -- with any lag set
`T`, any studentisation, any adaptivity or randomisation based on the
triple counts, and with or without a candidate-side gate that accepts both
`S` and `g` -- can have both (P-complete) for the truth `S` and (P-sound)
for all wrong class candidates. For the pair of Proposition Quad, every
check whose acceptance event depends on the reads only through the triple
counts at lags `b < L` and on the candidate only through `m <= U` and the
predicted triple marginals has the same acceptance probability for `S` and
`g`, at every `n` with `h <= U`.*

*Proof.* The candidate has the same length (`m = h = 12`), and the triple
marginals agree, so `q_g = q_S` at every coordinate and the headers agree.
A triple-marginal check's acceptance predicate is a function of the reads
and of `(m, q_g)` only; with `q_g = q_S` and both headers passing, the
acceptance events for candidates `g` and `S` coincide on every read tuple.
Hence `Pr_S[accept g] = Pr_S[accept S] >= 1 - 2^-u` by Theorem Tri-a (for
`h <= U`), so `(P-sound)` fails. (The reads are always drawn from the
truth `S`; the window law of `g` is not involved.) Both candidates pass
`Phi_L` by Proposition Quad. At `n >= 2^60 N*(B,L,2^-u)` the header
condition `h <= U` holds, so the obstruction is at the target scale. `[]`

This is the exact analogue at order 3 of [psound-lag-506.md](psound-lag-506.md)
§5.2, and it settles goal (2) negatively: triple marginals do **not**
separate every pair of distinct class truths. It does not rule out
order-4 marginals or every `O(nL)` method.

### 5.3 Census

**Census (VERIFIED FINITE: binary primitive words, complete class
membership by Euler enumeration with early abort; exact grouping by the
full normalised marginal profile).** For each `L` and each length
`h <= H`, group every word of `C_506(L)` by its full lag profile
(rotation classes are counted separately). Columns: class words; pair
groups / multi-rotation-class pair groups / cross-length pair groups;
triple groups / multi-rotation-class triple groups / cross-length triple
groups / multi-rotation-class triple groups with an order-4-separated
pair.

| `L` | `H` | class words | pair groups | pair multi-rot | pair cross-len | triple groups | triple multi-rot | triple cross-len | triple multi-rot with order-4 difference |
|---|---|---|---|---|---|---|---|---|---|
| 3 | 10 | 680 | 85 | 1 | 0 | 86 | 0 | 0 | 0 |
| 4 | 10 | 1416 | 135 | 28 | 0 | 165 | 0 | 0 | 0 |
| 5 | 10 | 1788 | 153 | 45 | 0 | 202 | 0 | 0 | 0 |
| 6 | 12 | 7648 | 451 | 226 | 0 | 704 | 1 | 0 | 1 |
| 7 | 14 | 31634 | 1397 | 894 | 0 | 2459 | 2 | 0 | 2 |
| 8 | 16 | 128818 | 4343 | 3330 | 0 | 8659 | 8 | 0 | 8 |

The pair columns reproduce the merged census of
[psound-lag-506.md](psound-lag-506.md) §6 on its range (`L = 3..6`,
`h <= 10` resp. `12`). Every multi-rotation-class triple group found is a
same-length group (no cross-length triple collision), and each of them
contains an order-4-separated pair. The first is the pair of
Proposition Quad, which occurs already at `L = 6` and repeats at
`L = 7, 8`. The census is evidence and a source of exact witnesses; the
obstruction is the explicit pair, not the census.

## 6. Pair marginals across lengths (goal 3)

**Census (VERIFIED FINITE, same run).** On `L = 3..8` with `h <= 16`,
no two class words of *different* lengths have the same full lag-pair
profile (`pair cross-len = 0` in the table above; same-length collisions
are common). This extends the merged range `L <= 6`, `h <= 12`. It is
evidence only, not a proof, and the question "do pair marginals separate
every cross-length pair of class truths?" stays **OPEN**. (Exact
refutations exist only outside the class: `S = AACC` vs `g = AAACCCAC` at
`L = 2`, [psound-crosslength-506.md](psound-crosslength-506.md) §2, and the
identical-read-law pairs of [psound-noncentral-506.md](psound-noncentral-506.md)
Theorem R, whose longer member is never in the class.)

Goal (3) of the packet (an `O(mL)` decision for `Phi_L`) is not attempted
here; it remains **OPEN** as recorded in [psound-wide-506.md](psound-wide-506.md)
§5.

## 7. Finite verifier

`python3 docs/research/verify_506_psound_triple.py` (standard library and
`Fraction`; exact; no randomness; no floating point in any decision;
2873 checks in about fifteen seconds, dominated by the census):

* **[B]** Lemma TriCell: the exact triple count tables and the closed forms
  `q_S`, `q_g`, gap for `L = 10..60`; `q_S <= 181/86400`,
  gap `>= 931/(4500L)`; monotonicity of `q_S`.
* **[C]** Theorem TriLag arithmetic: `441 q/gap^2 <= 24 L^2`,
  `27/gap <= 131 L`, `z <= (13/5)u`, and
  `2^15 N*_lb >= max(24L^2, 131L)(13/5)u` for `L = 10..200`.
* **[D]** Theorem TriPairs: for the four order-3 pairs, the best triple
  cell and its exact values, `n_0/z`, and `2^17 N*_lb >= n_0` at `u = 3`.
* **[E]** Proposition Quad: for `L = 6,7`, both words primitive, in class,
  distinct rotation classes, every triple marginal equal (clean and
  noisy), the quadruple values `1/12` vs `1/6` at `(0,1,2,4)`, and the
  order-4 profiles different.
* **[F]** The census table of §5.3 (`L = 3..6` by default; `L = 7, 8` with
  `--extended`, several minutes) and the pair cross-length column of
  §6.
* **[H]** Theorem Tri-c/Corollary TriClass constants: `mx = 27/b_0`, the
  corrected `B > L` ratio
  `(13/5) 52500 max(441 Q_0 L/b_0^2, 27/b_0)/L^2 <= 2^23`, the header
  implication for `B = L` (`U >= L` gives `n >= G' L^3 u >= n_0`), and the
  family's cell condition `q_S <= Q_0`, gap `>= b_0/L`.

The computations are evidence for the finite instances listed (and, for
the concrete words, exhaustive decisions); the all-parameter statements
are Theorems Tri-a/Tri-b/Tri-c/TriLag/TriPairs and Corollary TriClass
above, modulo the audited imports of §1.2.

## 8. Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock (leaf
O7): is there a triple-marginal aggregated check with studentised noisy
counts, a header `L <= m <= U`, `B`-scaled separation, completeness for
every truth with `h <= U`, rejection of the order-3 pairs and of the
two-run family, worst-case `O(nL)`, and `(P-sound)` at `C N*` for an
explicit class? Do triple marginals at all lag triples separate every pair
of distinct class truths?

**Result.** `Psi_tri` is defined, complete (Theorem Tri-a), sound under an
explicit noncentrality condition (Tri-b), and `O(nL)` for `O(1)` triples.
At the top triple `J = (0,1,L-1)`, cell `(C,A,C)`, the two-run family has
`q_S = (57L+6670)/(216000(L+6))`, gap `931/(2250(L+6))`, and is rejected at
`n >= 2^15 N*` (Theorem TriLag); the order-3 pairs are rejected at
`2^17 N*` (Theorem TriPairs). `(P-sound)` at `C N*` is proved for the
explicit class `q_S <= 1/400`, gap `>= 931/(4500L)` at one triple cell,
with `C = 2^23` (`B > L`) or `2^35` (`B = L`) (Corollary TriClass). Triple
marginals do **not** separate every pair of class truths: the census gives
the both-in-class pair `AAACAACCCACC`/`AAACCACCCAAC` with identical triple
marginals at every lag and an order-4 difference: no triple-marginal check
is both complete for the truth and uniformly `(P-sound)` (Theorem TriObs).
The pair-marginal cross-length question stays open (no collision in the
extended census).

**Epistemic class.** New proofs (Theorems Tri-a/Tri-b/Tri-c/TriLag/TriPairs,
Lemma Tri1/TriCell, Corollary TriClass, Theorem TriObs) plus exact finite
computations and census (`VERIFIED FINITE`). Not Lean, no benchmark lower
bound, no milestone completion; independently audited in
[psound-triple-audit-506.md](psound-triple-audit-506.md) (PASS with
repairs R1-R7).

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented uniform-start common-length
reads; `N*` with a `B`-knowing comparator; the imports of §1.2 at their
audited scopes; `u >= 3`.

**Evidence.** §§2-6; `verify_506_psound_triple.py`; the audited notes of
§1.2.

**Failed approaches.** (i) Expecting a triple at span `< L` to separate
the two-run family: Lemma Blind makes every marginal of span `<= L-1`
identical, so only span `L` triples can work. (ii) Hoping the top-triple
cell has small per-read variance: at `b = L-1` the per-read variable is a
single indicator and the variance is `Theta(q)`, not `Theta(1/L)`. Both
the pair and the triple cell on this family have `q = Theta(1)` and gap
`Theta(1/L)`, so the triple check is not asymptotically better here; its
exact constant (`2^15`) is smaller only because the pair note also proved
the header at `2^43` and neither constant is optimised. (iii) Trying to
get an absolute `C` for every distinct-triple pair from integrality alone:
the gap `1/(60^3 hm)` against `N* >= B^4 u/(52500 L)` loses a factor `L`.
(iv) Hoping triples suffice for uniform `(P-sound)`: the order-4 census
pair refutes it.

**Recommended next packet.** (i) Order-4 marginals: the first order above
the obstruction, with the same completeness/soundness template and a
census for an order-5 obstruction pair. (ii) Cross-length pair-marginal
separation: a proof or a counterexample beyond the census range. (iii) A
sharper `N*` lower bound (or `X5(5)`) that would remove the `L` factor in
the uniform-`C` comparison. (iv) An `O(mL)` decision for `Phi_L` via BEST
plus a dominator/arborescence-uniqueness test.

**Branch and commit.** `research/506-s50-psound7-20261214`, based on
`origin/optimal-noisy` at `721dd505`; this note and
`verify_506_psound_triple.py` are committed on it (signed; see branch
history). The audit repairs R1-R7 are applied on
`research/506-s50-psound7audit-20261214`, with
[psound-triple-audit-506.md](psound-triple-audit-506.md).

# Two non-search interfaces in the `R2` middle band and why they miss the target: the overlapping-block defect, the separation-certificate barrier, and the exponential sample cost of exact-read counting (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **research note, partial result.** Session 50, 2026-12-13,
branch `research/506-s50-r2route-20261213`, based on
`origin/optimal-noisy` (`fb7ca8f7`). Exactly `epsilon = 1/20`
symmetric substitution throughout; no other noise rate is considered.
No Lean, no manuscript change, no milestone completion. **`(SUP')` on
all of `R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain open. No
`O(nL)` estimator meeting the constant-factor target on `R2_small` is
delivered; the general assignment question stays open.**

This note answers the "route" part of its packet: find an `O(nL)`
word-RAM route through `R2` that does not need a fast all-read
nearest-window assignment, or state a lower bound for a natural class.
It builds on the repaired assignment note
[r2-assign-506.md](r2-assign-506.md) (**repaired, partial**: the
assignment is exactly Hamming near-neighbour search at radius `D1`, the
trie is correct with `O(L+V)` per read, and Hypothesis 3.2a is
explicit), on repaired [r2-sup3-506.md](r2-sup3-506.md),
[r2-sup5-506.md](r2-sup5-506.md) and [r2-sup6-506.md](r2-sup6-506.md),
and on audited [x8-route-506.md](x8-route-506.md). The notes
`r2-nnsearch-506.md` and
`r2-trie-506.md` are cited **unaudited** (they live on
`origin/research/506-s50-nnsearch-20261213` and
`origin/research/506-s50-trie-20261213`); nothing here depends on their
unverified claims.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly
`epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n`
iid uniform-start oriented reads of common length `L`; the estimator
gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1`, including preprocessing and output).

Companion finite check:
[verify_506_r2_route2.py](verify_506_r2_route2.py) (standard library and
`fractions.Fraction` only; exact `int`/`Fraction` arithmetic; no floating
point in any assertion; no randomness). It checks the finite and
arithmetic claims labelled [A]-[E] below; it does not check any
analytical proof.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| i | `O(nL)` estimator avoiding per-read nearest-window search, on `R2_small` or a natural superclass of `R2_d2` in `R2`, meeting `N_A <= C N*` | **NOT DELIVERED on all of `R2_small`.** Two explicit NN-free interfaces are analysed exactly. Exact-read counting (Sec. 4) is a genuine `O(nL)` word-RAM estimator with a tiny bias, but it provably needs `n >= 144 h B^2 (20/19)^L` reads, exponentially above the `X5` lower bound for `N*`; a uniform-in-`L` upper bound for `N*` is open (`X5` item 5), so this is not turned into a proof that it exceeds `C N*`. The bounded-support scan (Sec. 5) is exact `O(L)` per read on `R2_lin(c,d)` with `c,d = O(1)` (a natural superclass of `R2_d2` inside `R2`), conditionally on support recovery, and meets the mass interface there. Neither covers `R2_small` uniformly. |
| ii | Lower bound for a stated natural class | **PROVED for separation-certifying exact-agreement schemes** (Sec. 3): success is at most `c_G t (19/20)^{L-tau} <= c_G t 2^{-L/20}`. With `t = O(L)` certificates (the `O(nL)` budget), success is `2^{-Omega(L)}`. So such a scheme must either use exponentially many certificates or compute approximate (Hamming) matches, i.e. solve the near-neighbour search. |
| iii | The sup4/sup5 block assignment | **REFUTED as a correct assignment** (Sec. 2): the `D1+1` overlapping blocks have a common position `D1`, so one mismatch defeats every block; the pigeonhole step of sup5 Lemma 5.2(1) is false. Its success is at most `(D1+1)(19/20)^{L-D1} = 1.991 x 10^{-6}` at `L = 400` (`5.973 x 10^{-6}` for the all-window variant), and the mass error exceeds `Delta` by more than `1000` on the x8 scale point. |

Nothing open is called proved. The lower bounds are for the stated
classes, not for all estimators.

## 1. Setting, notation and imports

### 1.1 Benchmark

As in [r2-assign-506.md](r2-assign-506.md) Sec. 1.1 (whose definitions
are the audited ones of [r2-open-wspec-506.md](r2-open-wspec-506.md)
Sec. 1.1): `epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for
`a != b`; `C_506 = C_506(L)` is the class of primitive circular DNA
words `S` with `h = |S| >= L >= 2` and singleton own-length `L`-spectrum
fibre; `A_S` is the set of distinct length-`L` windows, `m_w >= 1` their
multiplicities, `sum_w m_w = h`, `theta_w = m_w/h`; `d(w,w')` is Hamming
distance. Fix `L >= 400`, `tau = 8L/25 - 1`, `D1 = floor((tau-1)/2)`,
`D3 = D1 - 2`, `G_tau` the graph on `A_S` with edges `d(w,w') < tau`, and
`R2 = {ceil(6L/5) <= h < K}`, `K = ceil(L sqrt(V^L))`,
`V = 3307/3136`. A **component** is a connected component of `G_tau`;
distinct components are at pairwise Hamming distance `>= tau`.
`R2_small` is the part of `R2` where every component has at most three
windows and diameter at most two (sup5/sup6 Sec. 1.2), and `R2_d2` is
the part where `diam(A_S) <= 2` globally (nnsearch note, unaudited).
`Bcap = Bcap_G(n,L,u) = max{L, max{b in Z : 30000 b^4 u <= nL}}`,
`Bcap_eff = min(Bcap, Kguard(L))`, `Kguard(L) = L 2^{ceil(L/25)} + L`,
and `Delta = 1/(2 h Bcap_eff)`. The exact tails are
`p0 = P(Bin(L,1/20) > D3)` and `q = P(Bin(L,1/20) >= ceil(tau-2-D1))`.
At `L = 400`: `tau = 127`, `D1 = 63`, `D3 = 61`, `L - tau = 273`,
`L - D1 = 337`, and `p0 = q = 4.094167145720555... x 10^{-15}`.

### 1.2 Imports, with source and status

* **Scope lock.** `joint-input-linear-goal-506.md` (owner directive;
  controlling).
* **Definitions and `R2_small`:** [r2-open-wspec-506.md](r2-open-wspec-506.md)
  Sec. 1.1, [r2-low-distance-next-506.md](r2-low-distance-next-506.md)
  Secs. 3.4-3.5, [r2-sup3-506.md](r2-sup3-506.md) Sec. 1.1 and
  [r2-sup5-506.md](r2-sup5-506.md) Sec. 1.2 (**audited**, repaired).
* **`Kguard` and `h < K <= Kguard`:** [r1-length-composite-506.md](r1-length-composite-506.md)
  Lemma 4.2 (**audited**).
* **The assignment reduction and the mass interface:**
  [r2-assign-506.md](r2-assign-506.md) at `origin/optimal-noisy`
  `fb7ca8f7` (**repaired, partial**). I use Lemma 2.1, Lemma 2.2 with
  the assignedness hypothesis, Sec. 2.3 (`NN(D)` is the assignment
  task), the exact-agreement identity Lemma 3.1, Theorem 3.2 and
  Sec. 5, each at that status. Hypothesis 3.2a is cited as an explicit
  open hypothesis, not as proved.
* **The mass-assembly interface:** [r2-sup5-506.md](r2-sup5-506.md)
  Secs. 5-8 and [r2-sup6-506.md](r2-sup6-506.md) Sec. 3 (**audited**,
  repaired); [x8-route-506.md](x8-route-506.md) Lemmas 4.3-4.4 and its
  audit (**audited**).
* **`N*` bounds:** [composition3-promise-506.md](composition3-promise-506.md)
  `X5` item 2, `N*(B,L,delta) >= c_B B^4 t/L`, `c_B = 1/52500`
  (**audited**); `X5` item 5, the uniform-in-`L` upper bound, is **open**
  and is used only as an explicit obstruction to comparing a route cost
  with `N*` itself.
* **Morse-Hedlund floor:** the nnsearch note Lemma 3.1, `|A_S| >= L+1`
  on `R2` (`h > L`). One-line re-derivation: if `p(L) <= L` for the
  primitive circular `S`, then `S^infty` has a period `p <= L` besides
  `h`, hence the period `gcd(h,p) <= L < h`, contradicting primitivity.
  The note is **unaudited**; I use only this elementary statement.
* **Standard mathematics:** Hamming distance, the binomial distribution,
  Chernoff, Bernstein, Hoeffding, the union bound, linear algebra over
  the rationals.

## 2. The overlapping-block defect

### 2.1 The family and the defect

Let `b_j = [j, j + L - D1)` for `j = 0, ..., D1` be the `D1+1`
overlapping blocks of length `L - D1` used by the sup4/sup5 assignment
([r2-sup5-506.md](r2-sup5-506.md) Sec. 5).

**Lemma 2.1 (the common position).** `D1` lies in every `b_j`.

*Proof.* `j <= D1` gives `D1 >= j`, and `D1 < j + L - D1` because
`j + L - D1 >= L - D1 > D1` (`L > 2D1 + 1`). `[]`

**Corollary 2.2 (one mismatch defeats all blocks).** Let `w` be a window
and `Y` a read with `Y[D1] != w[D1]` and `Y[p] = w[p]` for `p != D1`
(one substitution). Then `d(Y,w) = 1` but `Y|_{b_j} != w|_{b_j}` for
every `j`.

This is the sup4-audit `[A1]` counterexample, re-derived. It shows that
the pigeonhole step "`d(Y,w) <= D1` over `D1+1` blocks gives one exact
block" (sup5 Lemma 5.2(1)) is false: it needs the blocks to be
**disjoint**, and the overlapping blocks are not.

### 2.2 The exact success bound

**Lemma 2.3 (clean-block probability).** Let `S` be a fixed position set
of size `k` and `Y` a read from `w`. Then `P(Y|_S = w|_S) = (19/20)^k`.
Consequently, for the `D1+1` overlapping blocks,

```
P(some block of Y equals the corresponding block of w)
  <= (D1+1)(19/20)^(L-D1) <= (D1+1) 2^(-L/20).
```

*Proof.* The identity is [r2-assign-506.md](r2-assign-506.md) Lemma 3.1
(given the substitution count `s`, the mismatch set is a uniform
`s`-subset; average `C(L-s,k)/C(L,k)` over `s ~ Bin(L,1/20)`). The union
bound over the `D1+1` blocks gives the display, and
`(19/20)^(L-D1) < 2^(-L/20)` because `L - D1 > L - tau = 17L/25 + 1` and
`(19/20)^(17/25) < 2^(-1/20)` (exact integer comparison in the verifier
[A]). `[]`

For a read with `s ~ Bin(L,1/20)` substitutions the number of clean blocks
is typically zero: each block has length `337` at `L = 400` and contains
about `16.85` substitutions in expectation. The exact-match interface is
therefore exponentially weak even though it is `O(nL)`.

## 3. The separation-certificate barrier

### 3.1 The class

An **exact-agreement certificate** for a read `Y` is a pair `(S, w')`
with `w'` a stored window and `Y|_S = w'|_S`. An **exact-agreement
scheme** outputs a component only when a certificate matches a stored
window of it; it computes no Hamming distance between `Y` and a stored
window and aggregates no per-position match counts into a distance. It
uses at most `t` certificates per read.

The scheme is **separation-certifying** if every certificate `(S,w')`
that it uses to justify output satisfies `|S| > L - tau`. The reason for
the requirement is exact: if `|S| <= L - tau`, two windows in different
components can agree on `S` (they differ in at least `tau` positions,
which can all lie outside `S`), so a match on `S` does not by itself
identify the component. The construction that would make this precise
for every prescribed `S` is exactly Hypothesis 3.2a of
[r2-assign-506.md](r2-assign-506.md) and is **open**; we do not assume it.
The class below is the class of schemes that are sound by certificates,
i.e. that require `|S| > L - tau`.

### 3.2 The bound

**Theorem 3.1 (barrier).** Let a separation-certifying exact-agreement
scheme use `t` certificates per read, and let `c_G <= 3` be the number of
stored windows in the read's component on `R2_small`. Then for a read
from `w`,

```
P(correct assignment) <= c_G t (19/20)^(L-tau) <= c_G t 2^(-L/20).
```

*Proof.* If the scheme is correct, some certificate `(S,w')` matches the read and `w'` lies in
`w`'s component. There are at most `c_G` choices of `w'` and `t` choices
of `S`. For each, `P(Y|_S = w'|_S) <= (19/20)^{|S|}`: for `w'=w` this is
Lemma 2.3; for `w' != w` a differing position of `S` has agreement
probability `(1/20)(1/3) = 1/60 <= 19/20`, so the same bound holds. Since
`|S| > L - tau`, `(19/20)^{|S|} <= (19/20)^{L-tau}`. The union bound
gives the first display; `(19/20)^{L-tau} < 2^{-L/20}` is exact (verifier
[B]). `[]`

**Corollary 3.2 (the `O(nL)` budget forces failure).** If a scheme uses
`t = O(L)` certificates per read, Theorem 3.1 gives success at most
`c_G O(L) 2^{-L/20} = 2^{-Omega(L)}`. To succeed with constant
probability it needs `t = 2^{Omega(L)}` certificates per read, which is
outside any `O(L)` per-read budget. Hence a separation-certifying
exact-agreement scheme cannot meet the mass interface in `O(nL)` time:
it must either use exponentially many certificates or compute approximate
(Hamming) matches, i.e. solve the near-neighbour search of
[r2-assign-506.md](r2-assign-506.md) Sec. 2.3.

This is the "must solve that search" statement of the packet for the
stated class. It is not a lower bound on all estimators.

### 3.3 The sup4/sup5 assignment is in the class and fails

The sup4/sup5 assignment uses `t = D1+1` blocks of length
`L - D1 > L - tau`, so it is separation-certifying. For its single
representative per component, `c_G = 1` and Theorem 3.1 gives

```
P(correct) <= (D1+1)(19/20)^(L-D1) = 1.9908... x 10^(-6)   at L = 400.
```

For a variant storing all windows of a component, the conservative
`c_G <= 3` gives at most `5.9725... x 10^(-6)`. Both are unconditional:
neither uses Hypothesis 3.2a.

**Mass consequence.** Let `a = 3(D1+1)(19/20)^(L-D1)`. Since
`a >> q` at `L = 400` (`a = 5.97 x 10^{-6}`, `q = 4.09 x 10^{-15}`), the
argument of [r2-assign-506.md](r2-assign-506.md) Corollary 3.3 gives
`||A^{-1}||_inf >= 1/a` and hence, with probability `>= 1-eta`, a mass
error of at least `(1/a) sqrt(ln(2h/eta)/(2n))`. At
`(L,h,u,eta) = (400,480,3,1/8)`, `n = 30000 h^4 u/L`, this exceeds
`Delta = 1/(2hB)` by a factor whose square is at least
`4h^2B^2/(a^2 n)`, which is `> 1000^2` (verifier [C]). So `(I_5)` cannot
hold for this assignment.

## 4. The exact-read counting route

This route uses no nearest-window search at all: it hashes whole reads
into a dictionary of the recovered windows.

### 4.1 The estimator

Assume the support `A_S` and the component partition are recovered
(sup3 Theorem 4.1 on `R2_small`, under its stated hypotheses). Build a
dictionary `w -> component(w)` over `A_S` (`O(hL)` words via a trie or a
perfect hash of the `h` length-`L` strings). For each read `Y`, look up
`Y` itself in `O(L)` time and increment `c_w` for the component of `Y`.
Let `n_G = sum_{w in G} c_w`. On a component `G` with windows
`w_1,...,w_{c_G}` (`c_G = |G|`) put `M_{i,j} = (1/57)^{d(w_i,w_j)}` (so
`M_{i,i}=1`), and

```
theta_hat_G = (1/(n a)) sum_i (M^{-1} n_G)_i,       a = (19/20)^L.
```

The matrix `M` is `c_G x c_G`, `c_G <= 3` on `R2_small`, and is
invertible with `||M^{-1}||_inf <= 1/(1 - 2/57 - 2/57^2) < 2`. Everything
is integer arithmetic except `M^{-1}`, whose entries have denominator
`57^2` (constant); the counts `n_G` are `O(log n)`-bit words. So the
route is `O(nL)` word-RAM.

### 4.2 The kernel

**Lemma 4.1 (exact kernel).** For windows `w, w'` and a read `Y` from
`w'`, `P(Y = w) = a (1/57)^{d(w,w')}`.

*Proof.* At the `L-d` agreeing positions the read must keep the letter
(`19/20` each); at the `d` differing positions it must produce the other
letter (`1/60` each). The product is
`(19/20)^{L-d}(1/60)^d = (19/20)^L ((1/60)/(19/20))^d = a (1/57)^d`. `[]`

**Lemma 4.2 (bias).** `E[n_G]/n = a sum_{w' in G} theta_{w'} (sum_{w in G} M_{w,w'})
+ R_G` with `|R_G| <= 3 a (1/57)^tau`. Consequently
`|E[theta_hat_G] - theta_G| <= 18 (1/57)^tau`.

*Proof.* Summing Lemma 4.1 over `w in G`: for `w' in G` the inner sum is
`sum_w M_{w,w'}`; for `w'` outside `G`, every `d(w,w') >= tau`, so the
inner sum is at most `c_G (1/57)^tau <= 3(1/57)^tau`. Multiplying by
`theta_{w'}` and summing (total mass one) gives `|R_G| <= 3a(1/57)^tau`.
The row vector `1^T M^{-1}` has `l_1` norm at most
`||M^{-1}||_inf c_G < 6`, so the `R_G` term contributes at most
`6 * 3 (1/57)^tau = 18(1/57)^tau` after division by `a`. `[]`

At `L = 400`, `(1/57)^tau = 1.009 x 10^{-223}`, so the bias is
negligible (verifier [D]).

**Lemma 4.3 (variance).** `Var(n_G) <= n P(read in G)`, and
`P(read in G) <= (11/10) a theta_G + 3 a (1/57)^tau`. Hence
`Var(theta_hat_G) <= 5 theta_G/(n a)` and
`sd(theta_hat_G) < 3 sqrt(theta_G/(n a))`.

*Proof.* `n_G` is a count of reads in a union of exact strings, so
`Var(n_G) = n p_G(1-p_G) <= n p_G`. The diagonal events `Y = w'` for
`w' in G` give `p_G >= a theta_G`; the cross terms are at most
`3(1/57)^tau` as in Lemma 4.2, and the within-component off-diagonal
terms add at most `(c_G-1)/57 <= 2/57 < 1/10` times `a theta_G`. For the
variance of the linear form, write
`sum_i (M^{-1} n_G)_i = sum_w beta_w n_w` with
`beta = (M^{-1})^T 1` and `||beta||_inf <= ||M^{-1}||_inf < 2`. Given a
read, the contribution is `beta_w` for one `w` or `0`; its second moment
is at most `4 p_G`. Hence
`Var(theta_hat_G) <= 4 p_G/(n a^2) <= 4.4 theta_G/(n a) + o(theta_G/(n a))
<= 5 theta_G/(n a)`, using `p_G <= (11/10) a theta_G + 3a(1/57)^tau` and
the `o(a theta_G)` bound on the last term (`h <= Kguard`, verifier [D]).
`[]`

### 4.3 Sample cost

To meet `Delta = 1/(2hBcap)` with probability `>= 1-eta` we need
`sd(theta_hat_G) <= Delta/2` for the component with `theta_G >= 1/h`
(there is always one such component, since masses sum to one over at
most `h` components). With `sd < 3 sqrt(theta_G/(n a))` this needs

```
n a >= 9 * 16 h^2 Bcap^2 theta_G = 144 h^2 Bcap^2 theta_G >= 144 h Bcap^2.
```

So the route needs `n >= 144 h B^2/a` reads. Compare this with the
audited `X5` lower bound `N* >= c_B B^4 t/L` at the comparator scale
`B = h` (allowed, and `h < K <= Kguard`):

```
n / (c_B h^4 t/L) >= 144 L/(a c_B h t)
                  >= 144 L/(a c_B Kguard t) = 2^(Omega(L)),
```

using `h >= L`, `h <= Kguard` (the truth is in `R2`) and
`1/a = (20/19)^L` with `Kguard <= 3L 2^{L/25}`; the exponent is
`L(ln(20/19) - ln 2/25) - O(ln L) = Omega(L)`. At `L = 400` the ratio is
already `> 2^20` (verifier [D] checks the integer inequality
`144 * 400 * 52500 * 20^400 > 2^20 * 3 * 26214800 * 19^400`). What is
**not** proved is a comparison with `N*` itself: the audited upper bound is
`N* <= C_L B^4 t` with `C_L` exponential in `L` (`X5` item 5, the uniform
upper bound, is open). So the route is exponentially above the lower
scale of `N*`, but an exponential upper scale for `N*` is not excluded.

**Theorem 4.4.** The exact-read counting route is a deterministic
`O(nL)` word-RAM estimator that never performs a nearest-window search,
has bias at most `18(1/57)^tau`, and its standard deviation forces
`n >= 144 h B^2 (20/19)^L`, which is `2^(Omega(L))` times the audited
`X5` lower bound for `N*`. The same scale is forced for any estimator
whose only information about `theta_G` is the `G`-count: for two truths
differing by `Delta` in a component of mass `theta_G >= 1/h`, that count
is `Bin(n,p)` versus `Bin(n,p+a Delta)` with `p >= a theta_G` and
`p <= 1/2`, whose KL divergence is at most `n a Delta^2/theta_G`;
indistinguishability needs it `O(1)`, so `n = Omega(h B^2/a)`. This is
not a lower bound over all NN-free estimators. Whether the route exceeds
`C N*` is not decided, because the uniform-in-`L` upper bound for `N*` is
open.

This is a fully proved no-go for the route at the lower-bound scale (and
for the stated exact-count class), not an impossibility for all NN-free
estimators and not a target impossibility.

## 5. The bounded-support scan route

**Definition 5.1.** For constants `c, d`,

```
R2_lin(c,d) = { S in R2 : |A_S| <= cL and diam(A_S) <= d }.
```

It contains `R2_d2` (`c = 6, d = 2`, using the unaudited Lemma 4.1 of the
nnsearch note; the proof is elementary). It is a natural superclass of
`R2_d2` inside `R2`. The class `R2_small cap {h <= cL}` is *not* contained
in `R2_lin` in general: its components have diameter at most two, but the
global diameter can be large, and a per-component scan needs one exact
distance per component, which is not supplied here.

**Lemma 5.2 (exact scan).** Let `Ahat` be a known window set and fix
`w_0 in Ahat`. For a read `Y` compute `Dset(p) = [Y[p] != w_0[p]]` and
`d_0 = |Dset|` in `O(L)`. For `w in Ahat` put
`E(w) = {p : w[p] != w_0[p]}`. Then

```
d(Y,w) = d_0 + sum_{p in E(w)} ([p in Dset] ? -1 : +1)
              + #{p in E(w) : p in Dset and Y[p] != w[p]}.
```

If `diam(Ahat) <= d`, then `|E(w)| <= d` for every `w in Ahat`, and
scanning all `|Ahat|` windows costs `O(L + |Ahat| d)`.

*Proof.* Positionwise case analysis from the definition of `Dset`
(checked exhaustively on small instances in the verifier [E]). `[]`

**Theorem 5.3 (route on bounded support, conditional on support).** Let
`H = |A_S|`. On `R2_lin(c,d)` with `c,d = O(1)` and support recovered,
the scan of Lemma 5.2 over all `H <= cL` windows assigns every read to a
component, or reports none, in `O(L)` worst-case time per read after
`O(HL)` preprocessing. The cross-assignment matrix has `r <= H = O(L)`
rows, is `A = D + O` with `D_{jj} >= 1-p0`, `O_{ji} <= q`, `rho <= 1/4`
and `||A^{-1}||_inf <= 8/3`; computing and inverting it costs
`O(H^2 L + H^3) = O(L^3)`, which is `O(nL)` at `n >= C N*` for a universal
`C` (since `n >= c_B B^4 t/L`, `B >= L` and `L >= 400`). On `R2_d2` the
same scan with `c = 6, d = 2` applies, and the component mass is exactly
one.

*Proof.* Lemma 5.2 with `d = O(1)` and `H = O(L)`; the matrix facts are
[r2-assign-506.md](r2-assign-506.md) Lemmas 5.1-5.2 and
[r2-sup5-506.md](r2-sup5-506.md) Sec. 6 (repaired). On `R2_d2` every two
windows are within distance two, so `G_tau` has one component and the
mass is one. `[]`

**What remains.** Support recovery on `R2_d2` and on `R2_lin` is not
proved here; sup3 covers `R2_small` only, and `R2_d2` is outside it
(its unique component has `L+1` windows). The mass
stage inherits sup5's bounded-word caveat (R-7): the rational operations
are `O(nL)`, the bit operations with exact rationals are `O(nL^2)`, and
the `O(L)`-bit-word Neumann repair is not fully verified. The accuracy
inequality `(I_5)` is still not uniform (sup5 Sec. 10). So this is a
route on `R2_lin`, not the uniform target.

## 6. Finite verifier

`python3 docs/research/verify_506_r2_route2.py` checks, with exact
integers and `Fraction` only:

* **[A]** the common position `D1` in all `D1+1` blocks, the one-mismatch
  counterexample, and the exact integer comparison
  `(19/20)^(L-D1) < 2^(-L/20)` at `L = 400, 401, 1000`;
* **[B]** `(19/20)^(L-tau) < 2^(-L/20)` at the same lengths;
* **[C]** the barrier arithmetic at `L = 400`: `3(D1+1)(19/20)^(L-D1) <
  6 x 10^{-6}`, `a > q`, and the squared mass ratio
  `4h^2B^2/(a^2 n) > 1000^2` at `h = B = 480`, `n = 30000 h^4 3/L`;
* **[D]** the exact kernel identity `P(Y=w) = a(1/57)^d`, the channel
  normalisation by exhaustive summation on small alphabets and lengths,
  `(1/57)^tau < 2^{-300}`, `Kguard (1/57)^tau < 1`, and the sample ratio
  `144 L 52500 20^L > 2^20 t Kguard 19^L` at `L = 400, t = 3`;
* **[E]** the distance formula of Lemma 5.2 against brute force on all
  binary words for `L = 6` and all ternary words for `L = 4`, and the
  work inclusion `H^2 L + H^3 <= nL` at `H = 6L+1`, `L = 400`,
  `n = 1575000000 * 3 * L^3`.

The finite blocks are evidence/illustration; no universal statement rests
on them.

## 7. What is proved, imported, finite, open

**Proved here.** Lemma 2.1 and Corollary 2.2 (overlapping-block defect);
Lemma 2.3 (clean-block probability); Theorem 3.1 (separation-certificate
barrier) and Corollary 3.2 (the `O(nL)` budget forces failure), with
Corollary 3.3's numbers (sup4/sup5 assignment refuted, mass consequence);
Lemma 4.1 (exact kernel), Lemma 4.2 (bias), Lemma 4.3 (variance) and
Theorem 4.4 (exact-read sample cost); Lemma 5.2 (exact scan) and
Theorem 5.3 (bounded-support route, conditional on support recovery).

**Imported (audited scopes).** Definitions; `Kguard`; `R2_small`;
sup3 Theorem 4.1; sup5 Secs. 5-8 and sup6 Sec. 3; x8 Lemmas 4.3-4.4;
`X5` item 2.

**Imported (repaired, partial).** [r2-assign-506.md](r2-assign-506.md):
the assignment reduction, the exact-agreement identity, Theorem 3.2 and
the mass interface. Hypothesis 3.2a remains open and is not assumed.

**Imported (unaudited, elementary use only).** The Morse-Hedlund floor
`|A_S| >= L+1` on `R2` and the diameter-2 size bound `|A_S| <= 6L+1`
from `r2-nnsearch-506.md`.

**Finite computations (evidence only).** Verifier blocks [A]-[E].

**Open.** An `O(nL)` estimator meeting `N_A <= C N*` on all of
`R2_small`; `NN(D1)` in `O(L)` query time on `R2_small` or general `R2`
(Question 4.6 of r2-assign); Hypothesis 3.2a; support recovery on
`R2_d2`/`R2_lin`; the bounded-word mass stage; `(DET)`, `(MAR)`, `(I_5)`
uniformity; `(SUP')` on all of `R2_open`; `(PSOUND)`; `X8'`; milestone 2.

## Ledger

* **Question.** At exactly `epsilon = 1/20` in the `R2` middle band,
  find a worst-case `O(nL)` word-RAM estimator, blind to `h` and `B`,
  with `N_A <= C N*` uniformly, on `R2_small` (or a natural superclass of
  `R2_d2` in `R2`), that avoids per-read nearest-window search; or prove
  a lower bound for a stated natural class.
* **Result.** No uniform route is delivered. Exact-read counting is a
  genuine `O(nL)` NN-free estimator with bias at most `18(1/57)^tau`, but
  it needs `n >= 144 h B^2 (20/19)^L`, which is `2^(Omega(L))` times the
  audited `X5` lower bound for `N*`; a comparison with `N*` itself is
  blocked by the open uniform upper bound (`X5` item 5). The sup4/sup5
  overlapping-block assignment is refuted: one
  mismatch at position `D1` defeats every block, its success is at most
  `(D1+1)(19/20)^(L-D1) = 1.99 x 10^{-6}` at `L = 400` (at most
  `5.97 x 10^{-6}` for the all-window variant), and its mass error
  exceeds `Delta` by more than `1000`. For separation-certifying
  exact-agreement schemes the barrier `c_G t (19/20)^(L-tau)` is
  unconditional; with `t = O(L)` certificates the success is
  `2^(-Omega(L))`, so the class must solve the near-neighbour search or
  fail. A bounded-support scan gives an exact `O(L)`-per-read assignment
  on `R2_lin(c,d)` with `c,d = O(1)` (given support recovery), a natural
  superclass of `R2_d2` inside `R2`, where the mass interface is met.
* **Epistemic class.** Proved analytic statements plus exact finite
  arithmetic in the companion verifier. Imports at their audited,
  repaired or marked-unaudited scopes. **Partial result**; no Lean, no
  general lower bound, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `L >= 400`; `u >= 3`; `S in C_506`; the definitions of Sec. 1; the
  word-RAM model with exact dictionaries; for Theorem 5.3, recovered
  support and `|A_S| <= cL`.
* **Evidence.** Secs. 2-5; [verify_506_r2_route2.py](verify_506_r2_route2.py);
  [r2-assign-506.md](r2-assign-506.md) (repaired, partial);
  [r2-sup3-506.md](r2-sup3-506.md), [r2-sup5-506.md](r2-sup5-506.md),
  [r2-sup6-506.md](r2-sup6-506.md), [x8-route-506.md](x8-route-506.md)
  (audited); `r2-nnsearch-506.md` and
  `r2-trie-506.md` (unaudited).
* **Failed approaches.** The overlapping `D1+1` exact blocks (common
  position `D1`); the pigeonhole "one clean block" without disjointness;
  exact-read counting as a constant-factor minimax estimator
  (`2^(Omega(L))` above the `X5` lower scale); certifying a component by a short exact
  agreement (`|S| <= L-tau` does not separate); the trie DFS on de Bruijn
  truths (unaudited trie note).
* **Recommended next packet.** (i) Decide `NN(D1)` in `O(L)` query on
  `R2_small`: either a data structure exploiting `c_G <= 3` and
  `tau`-separation, or a lower bound for a broader class than Sec. 3.
  (ii) Prove support recovery on `R2_d2`, which would combine with
  Theorem 5.3. (iii) Decide Hypothesis 3.2a. (iv) The bounded-word mass
  stage and `(I_5)` uniformity.
* **Branch and commit.** `research/506-s50-r2route-20261213`, based on
  `origin/optimal-noisy` (`fb7ca8f7`); this note and
  `verify_506_r2_route2.py` are committed on it (signed), not merged.

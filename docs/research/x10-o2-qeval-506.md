# O2: an exact `O(L)` evaluator for the cyclic product-sum on the homopolymer `R2_open` family, and the exact separation boundary at `C N*` (#506, X8'/E13, exactly `epsilon = 1/20`)

Status: **research note, one positive evaluator theorem on a named audited
subclass plus boundary results.** Session 51, 2026-12-23, branch
`research/506-s50-o2qeval-20261223`, based on `origin/optimal-noisy`.
Exactly `epsilon = 1/20` symmetric substitution throughout; no other noise rate
is considered. No Lean, no manuscript change, no milestone completion. **No
`(P-complete)`/`(P-sound)` branch is constructed; `(SUP')`, `X8'`, `O2` and
milestone 2 remain open.** This note contains **no NOTE line and no gap-map
entry**: the `O2`/`E13` leaf is not upgraded, and `m2-gap-map-506.md` is not
modified.

This note answers option (1) of the recommendation recorded in
[x10-o2-coverage-506.md](x10-o2-coverage-506.md) §Ledger (audited in
[x10-o2-coverage-506-review.md](x10-o2-coverage-506-review.md), repairs
R-O2CV-1..4): an `O(L)`-amortized exact evaluator for the cyclic product-sum
`q_g(Y)` on a named `R2_open` subclass, with a separation/coverage lemma at
`C N*`, or the sharpest honest boundary.

It delivers: the exact evaluator on the audited homopolymer family
(Theorem 3.2: `O(L)` per read, `O(1)` preprocessing, exact), its extension to
constant-period words with a constant number of defects (Theorem 3.4, with the
exact operation count `tL`), the exact channel-injectivity boundary
(Theorem 2.2, which makes the true LLR separating on **all** of `C_506` and
answers a question left open in the coverage note), the exact shift-ratio
count (Lemma 4.1), the exact profile/trie cost on the audited pair
(Theorem 4.2: `319746` of `481200` nodes), and the exact two-point separation
constants at `C N*` (Theorem 5.3: `C = 4538.85...` at the pinned instance; the
uniform chain gives `C <= 1.23 x 10^8`; an absolute `C` independent of `u`
would follow from the open uniform upper bound `X5(5)`).

It builds only on repaired/audited forms of
[r2-open-506.md](r2-open-506.md) / [r2-open-audit-506.md](r2-open-audit-506.md)
(R1-R4), [r2-mass-506.md](r2-mass-506.md) / [r2-mass-audit-506.md](r2-mass-audit-506.md),
[r2-full-506.md](r2-full-506.md) / [r2-full-audit-506.md](r2-full-audit-506.md),
[x10-o2-llrsuper-506.md](x10-o2-llrsuper-506.md) /
[x10-o2-llrsuper-506-review.md](x10-o2-llrsuper-506-review.md) (R-O2LS-1..5),
[x10-o2-wspanobstr-506.md](x10-o2-wspanobstr-506.md) /
[x10-o2-wspanobstr-506-review.md](x10-o2-wspanobstr-506-review.md)
(R-O2WO-1..7), [x10-o2-coverage-506.md](x10-o2-coverage-506.md) and
[composition3-promise-506.md](composition3-promise-506.md) /
[composition3-audit-506.md](composition3-audit-506.md).
Agreement among notes does not promote a claim to a stronger epistemic class.

Controlling scope: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion finite check:
[verify_506_x10_o2_qeval.py](verify_506_x10_o2_qeval.py) (standard library
only; exact integer/`Fraction` arithmetic; no floating point in any assertion;
no randomness beyond the fixed `V_BLOCK` and fixed-seed words; `387` checks,
about `12` s and `26` MB peak; the total check count is pinned inside the
script).

## 0. Verdict

| Deliverable | Status |
|---|---|
| `O(L)`-amortized exact evaluator for `q_g(Y)` on a named `R2_open` subclass | **YES for the audited homopolymer family** `H_A = {A^{h-1}C}` (Theorem 3.2): exact, `O(L)` per read, `O(1)` preprocessing, `O(nL)` for `n` reads (the `O(1)`-word output is the normal form `(n_A,n_C,n_G,n_T; h)`; materializing the exact rational is `Theta(L)` words and `O(M(L) log L)` bit operations, not `O(L)`). Extended to constant-period words with a constant number of defects and `p | h` (Theorem 3.4; `C_506` membership for `t >= 2` is not claimed). |
| Same evaluator for the full `lse`/LLR on the audited pair | **NO.** The exact per-read task is the `h`-window correlation; the profile/trie route costs exactly `sum_d D_d = 319746` at the pair (Theorem 4.2); exact NTT gives `O(h log h)` (Lemma 2.4); no `O(L)` algorithm is constructed (Theorem 4.3, OPEN). |
| Separation/coverage lemma at `C N*` (Definition P/V) | **PARTIAL.** Full separation of the true LLR on `C_506` is **PROVED** (Theorem 2.2/5.1: `q_g = q_S` iff the `L`-spectra are proportional, iff `[g] = [S]` on `C_506`; this answers the coverage note's open injectivity question). Two-point separation at `C N*`: explicit `C = 4538.85...` at the pinned instance and `C <= 1.23 x 10^8` uniformly (Theorem 5.3); an absolute `C` independent of `u` would follow from the open `X5(5)`. Coverage ((P-sound) against every truth) is **NOT** proved; no branch. |
| `O2` closed | **NO.** No `(P-complete)`, no `(P-sound)`, no certificate, no `O(nL)` package. |

Epistemic reading: the evaluator theorem is a genuine algorithmic result on an
audited `R2_open` family; the separation results are exact two-point statements
about named pairs, not a coverage proof; nothing here is a lower bound for
general `O(nL)` algorithms.

## 1. Setting and imports (audited)

`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`Sigma = {A,C,G,T}`. `C_506 = C_506(L)` is the class of primitive circular DNA
words `S` of length `h = |S| >= L` whose own-length `L`-spectrum fibre is a
singleton; a circular word is a rotation class `[S]`. For one read

```
q_S(y) = (1/h) sum_{x in Z_h} prod_{i=0}^{L-1} K(S_{x+i}, y_i),   y in Sigma^L,
P_w(y) = prod_{i=0}^{L-1} K(w_i, y_i),   N_L(g) = the L-window multiset of g.
```

`N*`, Definition V (the fixed deterministic `O(nL)` verifier `VERIFY_u`) and
Definition P (`(P-complete)`, `(P-sound)`) are as in
[composition3-promise-506.md](composition3-promise-506.md) §1, §1.2, §3.2
(audited). `R2_open = R2 \ (W_band u H_gamma3)`, `R2 = {S in C_506 : 6L/5 <= |S| < K}`
at `L >= 400`, is [r2-open-506.md](r2-open-506.md) §1.2 (audited).
`WSpan(E)` is Definition 2.3 of [x10-o2-llrsuper-506.md](x10-o2-llrsuper-506.md)
(audited).

Imported audited facts, used only in their repaired forms:

- **(R2-pair).** `S_L = v_L AC v_L GT v_L CA` and `T_L = v_L GT v_L AC v_L CA`
  lie in `C_506 cap R2_open` at `L = 400`, `h = 1200`, with `v_400 = V_BLOCK`
  (a `398`-mer) ([r2-mass-506.md](r2-mass-506.md) Theorem 4.2 +
  [r2-open-506.md](r2-open-506.md) Theorem 2.1; audited). At `L = 1000`,
  `h = 3000`, `v_1000` is `random.Random(506).choices("ACGT", k = 998)`
  ([r2-full-506.md](r2-full-506.md) Theorem 4.1).
- **(Profile equality).** `N_k(S_L) = N_k(T_L)` as `k`-mer multisets for every
  `k <= L-1` (r2-mass Theorem 4.2, audited).
- **(R2-open family).** For every `L >= 400` and every `h` with
  `6L/5 <= h < K`, the word `A^{h-1}C` lies in `C_506 cap R2_open`
  ([r2-open-506.md](r2-open-506.md) Theorem 2.2, audited).
- **(Pair structure and connector law).** The `L`-spectra agree on `h-3`
  windows and differ on six; `q_S - q_T = (1/h) R (x) P_v`, `rank R = 2`,
  `||R||_1 = 392/75`, `TV(q_S,q_T) = 49/22500` at `L = 400`
  ([r2-full-506.md](r2-full-506.md) Theorem 2.1, audited).
- **(Necessary condition for branches).** For a promise-certified branch and a
  truth pair, `n D_B(q_S,q_g) >= Lambda_u`,
  `Lambda_u = -ln(2 sqrt(2^-u(1-2^-u)))` (r2-full Theorem 3.1, corrected form,
  audited).
- **(Upoly).** `N*(B,L,2^-u) <= 4 B^4 (B+u)` (audited).
- **(X5(2)).** `N*(B,L,delta) >= c_B B^4 t/L`, `c_B = 1/52500`, `B > L`,
  `t = log2(1/delta)` (composition3-promise §4, audited).
- **(X5(5)).** `N*(B,L,delta) <= C B^4 t/L` uniformly: **OPEN**
  ([nstar-scale-506.md](nstar-scale-506.md) §5, as recorded in
  composition3-promise §4).
- **(No declared-size shortcut).** `(P-sound)` quantifies over every
  `S in C_506` with `|S| <= B` at `n >= C_0 N*(B,L,2^-u)`; a branch complete on
  a simple-spectrum truth violates it on a near-collision family whose size
  tends to infinity, but the promise excludes that family
  ([middle-band-certified-branch-506.md](middle-band-certified-branch-506.md)
  Theorem 3.3 and Lemma 5.2, audited).

## 2. The evaluation problem

Throughout, `g` is a cyclic word of length `h > L` (`R2` has `h >= 6L/5 > L`),
`Y in Sigma^L`, and windows are indexed by their start `x in Z_h`.

**Lemma 2.1 (spectrum form; proved here).** For every `g`, `Y`:

```
q_g(Y) = sum_{w in Sigma^L} (N_L(g)(w)/h) P_w(Y).
```

*Proof.* Regroup the `h` summands `P_{g[x..x+L)}(Y)` by the value of the window.
`[]`

**Theorem 2.2 (channel invertibility and injectivity; proved here).** Let
`K` be the `4 x 4` matrix `K_{ab} = K(a,b)`, and write `theta_g = N_L(g)/h` as a
vector on `Sigma^L`.

1. `K = (14/15) I + (1/60) J`, with eigenvalues `1` (on constants) and `14/15`
   (multiplicity `3`); it is symmetric positive definite.
2. `q_g = K^{tensor L} theta_g`, and `K^{tensor L}` is invertible.
3. Hence `q_g = q_S` if and only if `N_L(g)/|g| = N_L(S)/|S|`. The spectra are
   forced to be proportional, not equal, and `|g| = |S|` is **not** forced:
   at `L = 2`, `S = ACA` and `g = ACAACA` have `N_2(g) = 2 N_2(S)` and
   `q_g = q_S`, although `|g| != |S|` (both lengths are `>= L`).
4. If `g, S in C_506`, then `q_g = q_S` if and only if `[g] = [S]`.

*Proof.* (1) `K(a,b) = 1/60 + (19/20 - 1/60)[a=b] = 1/60 + (14/15)[a=b]`, so
`K = (1/60) J + (14/15) I`. Since `J 1 = 4·1`, `K 1 = (4/60 + 14/15) 1 = 1·1`;
on a sum-zero vector `v`, `J v = 0`, so `K v = (14/15) v`. (2) is Lemma 2.1
written as a tensor. (3) Invertibility gives `theta_g = theta_S`, i.e.
`N_L(g)/h = N_L(S)/h'` with `h = |g|`, `h' = |S|`; this is proportionality
and it does not force `h = h'` (the counterexample above). (4) Suppose
`q_g = q_S`, and let `d = gcd(h,h')`, `h = d m`, `h' = d m'`,
`gcd(m,m') = 1`. By (3), `X = d N_L(g)/h = d N_L(S)/h'` is an integer vector
(Bezout from the two integer multiples `m X`, `m' X`) of total `d`; it is
balanced, and its support is the support of the windows of `g`, which is
connected (consecutive windows overlap). Hence the directed multigraph
with edge multiplicities `X` has an Eulerian circuit `W` of length `d`,
with `N_L(W) = X`. The word `W^m` has length `h` and spectrum
`m X = N_L(g)`; since the fibre of `g` at its own length is a singleton,
`[g] = [W^m]`. If `m >= 2`, `W^m` is a proper power, contradicting
primitivity of `g`; hence `m = 1` and `h = d`. Symmetrically `m' = 1` and
`h' = d`, so `h = h'` and `N_L(g) = N_L(S)`; the singleton fibres then give
`[g] = [S]`. The converse is immediate from Lemma 2.1. `[]`

**Lemma 2.3 (power-sum form; proved here).** For every `g`, `Y`:

```
q_g(Y) = (1/(h 60^L)) sum_{x in Z_h} 57^{m_x(g,Y)},
m_x(g,Y) = #{i in [0,L) : g_{x+i} = Y_i}.
```

*Proof.* `K(a,b) = (1/60) 57^{[a=b]}`; the product over `i` is
`60^{-L} 57^{m_x}`. `[]`

**Lemma 2.4 (baseline exact evaluation costs; standard, constructive).** In
the word-RAM model of the scope lock:

1. **Naive.** `O(hL)` word operations per read, `O(1)` extra space (evaluate
   each window product).
2. **Convolution.** For each letter `a`, convolve the indicator vectors of the
   positions of `a` in `g` and in `Y` (lengths `h` and `L`). The four
   convolutions give all `m_x` exactly, since
   `m_x = sum_a sum_i [g_{x+i}=a][Y_i=a]`. With exact integer NTT modulo a
   few standard NTT primes and CRT (every coefficient is at most `L`, so the
   transform values are exact), this is `O(h log h)` word operations per read
   and `O(h)` words.
3. **Sparse.** Cost `sum_a n_a(g) m_a(Y)` (enumerate matching letter pairs),
   between `O(h)` and `O(hL)`.

*Proof.* Standard; the coefficient bound for exactness is `m_x <= L` and the
transform length is `O(h + L) = O(h)`. `[]`

Judgement (not a theorem): Lemma 2.4 is the known exact landscape. No `O(h)`
(hence no `O(L)` at `h = 3L`) exact algorithm is known for the correlation of
a length-`L` pattern with a length-`h` text, and no lower bound beyond the
trivial one is claimed here.

## 3. A positive evaluator on the audited `R2_open` family

### 3.1 The family

**Definition 3.1 (homopolymer family).**
`H_A(L) = {A^{h-1}C : 6L/5 <= h < K}`. By the imported audited
[r2-open-506.md](r2-open-506.md) Theorem 2.2, every member lies in
`C_506 cap R2_open` at every `L >= 400`. This is a named `R2_open` subclass.

**Lemma 3.1 (its exact spectrum; proved here).** For `g = A^{h-1}C` and
`h > L`:

```
N_L(g) = (h-L) delta_{A^L} + sum_{k=0}^{L-1} delta_{A^{L-1-k} C A^k}.
```

*Proof.* The single `C` at position `h-1` lies in the window at `x` iff
`x <= h-1 <= x+L-1`, i.e. `x >= h-L`. For such `x` write `k = x-(h-L) in [0,L)`;
the window has `L-1-k` leading `A`s, then `C`, then `k` `A`s. The remaining
`h-L` windows are `A^L`. `[]`

### 3.2 The evaluator

**Theorem 3.2 (exact `O(L)` evaluator on `H_A`; proved here).** For every
`L >= 2`, `h > L`, `g = A^{h-1}C` and `Y in Sigma^L`:

```
q_g(Y) = (1/h) (19/20)^{n_A} (1/60)^{L-n_A} [(h-L) + n_A/57 + 57 n_C + n_G + n_T],
```

where `n_a = n_a(Y)` is the count of letter `a` in `Y`. The right-hand side is
computed in `O(L)` word operations per read and `O(1)` preprocessing:

1. one pass over `Y` to get `(n_A,n_C,n_G,n_T)`: `L` letter reads;
2. `O(1)` arithmetic: the exact value is returned in the normal form
   `(n_A,n_C,n_G,n_T; h)`, from which `q_g(Y)` is the displayed closed form; the
   certified log-domain value `log q_g(Y)` at any precision `eta` costs a
   further `O(polylog(1/eta))` word operations on `O(1)`-word mantissas.

Over `n` reads the total is `O(nL)`, including preprocessing. Cost caveat
(stated, as in [x10-o2-eval-506.md](x10-o2-eval-506.md) §2.2 for `|g|`):
materializing the exact rational itself takes `Theta(L)` words (denominator
`h 20^{n_A} 60^{L-n_A}`), so `Omega(L)` is a trivial lower bound and the exact
materialization is `O(M(L) log L)` bit operations, not `O(L)`; the decision
problem only needs the normal form or a certified log bracket.

*Proof.* By Lemma 2.1 and Lemma 3.1, and `P_{A^L}(Y) = (19/20)^{n_A}(1/60)^{L-n_A}`.
For the `C`-windows,
`P_{A^{L-1-k} C A^k}(Y) = P_{A^L}(Y) (K(C,Y_k)/K(A,Y_k))`, and
`K(C,Y_k)/K(A,Y_k)` equals `57` if `Y_k = C`, `1/57` if `Y_k = A`, and `1`
otherwise. Summing over `k` gives `P_{A^L}(Y) (n_A/57 + 57 n_C + n_G + n_T)`.
Cost: one scan and `O(1)` word operations to form the normal form; the
certified log value is `O(1)` log evaluations at the requested precision. `[]`

**Theorem 3.3 (letter relabelling; proved here).** For every permutation `pi` of
`Sigma`: `q_{pi g}(pi Y) = q_g(Y)`. Consequently, for every `X != Z` and
`g = X^{h-1}Z`:

```
q_g(Y) = (1/h) (19/20)^{n_X} (1/60)^{L-n_X} [(h-L) + n_X/57 + 57 n_Z + n_G' + n_T'],
```

where `n_G' + n_T'` counts the letters different from both `X` and `Z`.

*Proof.* `K(pi a, pi b) = K(a,b)` because `K` depends only on equality
([x10-o2-coverage-506.md](x10-o2-coverage-506.md) Lemma 3.2, proved there);
apply Theorem 3.2 after relabelling `A -> X`, `C -> Z`. `[]`

**Theorem 3.4 (constant period with `t` defects; proved here).** Let `u` be a
word of length `p` with `p | h`, let `g` be a cyclic word of length `h > L`
obtained from the periodic word `r -> u_{r mod p}` on `Z_h` by changing exactly
`t` positions `D = {d_1,...,d_t}`, and let `Y in Sigma^L`. Then `q_g(Y)` is
exactly evaluable in `O(pL + tL + tp)` word operations with `O(1)`
preprocessing (the same output-size caveat as Theorem 3.2 applies: the exact
rational occupies `Theta(L)` words for `t >= 1`, while the normal form is
`O(p + tL)` words of exponents).

*Proof.* The hypothesis `p | h` is used in the identity
`g_{(x+i) mod h} = b(x+i)`: reducing `x+i` modulo `h` preserves its residue
modulo `p` only when `p | h` (for `p = 2`, `h = 9`, `L = 4` the formula below
fails on a wrapping window). Put `b(r) = u_{r mod p}` and
`Phi_r(Y) = prod_{i<L} K(b(r+i), Y_i)` for `r in Z_p` (`p` products, `O(pL)`).
For a window at `x` with defect set `D(x) = D cap [x, x+L)` (cyclic) - since
`p | h`, `g[(x+i) mod h] = u[((x+i) mod h) mod p] = u[(x+i) mod p]`, so the
base letter at relative position `i` is `b((x mod p)+i)` -

```
P(w_x,Y) = Phi_{x mod p}(Y) prod_{d in D(x)} rho_d(Y_{(d-x) mod h}),
rho_d(c) = K(g_d,c) / K(b(d),c).
```

Group `x` by the set `D(x)`: as `x` increases the set changes only when a defect
enters (`x = d-L+1`) or leaves (`x = d+1`), so there are at most `2t` intervals.
On an interval with `D(x) = empty` the summand is `Phi_{x mod p}(Y)`, summed by
counting residues, `O(tp)`. On an interval with `D(x) != empty` the inner cost
is `|D(x)|` per position, and the total over all `x` is
`sum_x |D(x)| = tL` (each defect lies in exactly `L` windows, as `L <= h`).
`[]`

**Corollary 3.5.** For `p, t = O(1)`, `q_g(Y)` is `O(L)`-evaluable on this
class. The audited instance is `p = 1`, `t = 1` (`H_A`), where Theorem 3.4
specializes to Theorem 3.2.

**Remark 3.6 (status of the class).** `C_506` membership is audited only for
`t = 1` (`H_A`). For `t >= 2` the evaluator statement does not need it and no
membership claim is made here. The class is an evaluator class, not a claimed
`R2_open` subclass beyond `t = 1`.

## 4. The boundary of the amortization

**Lemma 4.1 (shift ratio and its exact non-unit count; proved here; sharpens
R-O2WO-7).** Let `p_x = P_{g[x..x+L)}(Y) > 0`. Then

```
p_{x+1}/p_x = [K(g_{x+L},Y_{L-1})/K(g_x,Y_0)]
              * prod_{j=1}^{L-1} K(g_{x+j},Y_{j-1})/K(g_{x+j},Y_j),
```

and the number of non-unit factors among the middle `L-1` is **exactly**

```
c(Y) = #{j in [1,L-1] : Y_{j-1} != Y_j}.
```

`c(Y) <= L-1` with equality iff no two adjacent letters of `Y` agree (e.g. an
alternating read), and `c(A^L) = 0`. The middle factors therefore cost exactly
`h c(Y)` non-trivial multiplications over the `h` shifts, worst case
`h(L-1)`; the endpoint factor `K(g_{x+L},Y_{L-1})/K(g_x,Y_0)` is one further
factor per shift and can be non-unit even when `c(Y) = 0` (e.g. `Y = A^L`), so
the full rolling ratio costs `h(c(Y)+O(1))`.

*Proof.* Reindex the numerator of `p_{x+1}/p_x`. A middle factor is
`K(a,Y_{j-1})/K(a,Y_j)` with `a = g_{x+j}`; it equals `1` iff
`Y_{j-1} = Y_j`, else `57` or `1/57`. `[]`

The audited [x10-o2-wspanobstr-506.md](x10-o2-wspanobstr-506.md) Remark 5.3
(R-O2WO-7) records that the ratio is a product of `L` factors and that no
`O(1)` rolling update exists; Lemma 4.1 is the exact count.

**Theorem 4.2 (exact profile/trie cost; proved here).** For a cyclic `g` let
`D_d(g)` be the number of distinct `d`-mers of `g` (`D_0 = 1`). The trie of the
`h` `L`-windows has exactly `sum_{d=0}^{L} D_d(g)` nodes, so the profile-sharing
evaluator of `q_g(Y)` costs exactly that many operations. At the audited pair
`(L,h) = (400,1200)`:

```
sum_{d=0}^{400} D_d = 319746,    h(L+1) = 481200,    ratio = 0.66447...,
D_d = h - #{consecutive sorted windows with LCP >= d},   max LCP = 398.
```

*Proof.* Trie nodes at depth `d` are the distinct length-`d` prefixes of the
windows, i.e. the distinct `d`-mers. The values are computed exactly in the
verifier (Block G) by sorting the `1200` windows and histogramming consecutive
LCPs. `[]`

**Theorem 4.3 (the `O(L)` barrier at the pair; OPEN, with the constructed
landscape).** At `h = 3L` an `O(L)`-per-read exact evaluator is an `O(h)`
algorithm for the exact power sum of the window-match profile. The exact algorithms
constructed on record cost `O(hL)` (naive), `O(h log h)` (NTT, Lemma 2.4) and
the sparse cost of Lemma 2.4(3); the profile route costs `319746` of `481200` nodes at the pair
(Theorem 4.2); in the window-oracle model every strictly monotone aggregator
needs `h` queries per read (imported audited, wspanobstr Theorem 5.1). **No
`O(L)`-per-read exact evaluator for the pair is constructed here, and none is
recorded in the accepted notes.**

**Remark 4.4 (what the defect method does and does not amortize).** The method
of Theorem 3.4 is exact with cost proportional to `sum_x |D(x)| = tL`, the
total defect multiplicity. For a general word relative to a homopolymer base
`t = #{positions != A} = Theta(h)`, so the same method is `Theta(hL)`: the
amortization works exactly while the number of defects is `O(1)`, and stops at
the correlation barrier for general `g`. This is a statement about the method,
not a lower bound.

## 5. Separation at `C N*`

### 5.1 Full separation on `C_506`

**Theorem 5.1 (the true LLR is separating on all of `C_506`; proved here from
Theorem 2.2).** For `g, S in C_506` with `[g] != [S]`, `q_g != q_S`. Hence the
true LLR `ell(C,Y) = log q_C(Y)` is `(g,S)`-separating in the sense of
[x10-o2-coverage-506.md](x10-o2-coverage-506.md) Definition 5.1 for every
distinct pair, and every home class `H subset C_506` is `ell`-separating at
every `B >= sup_{g1 in H} |g1|` (the pair argument of the coverage note Theorem 5.2(2) needs `|g1|, |g2| <= B`).

*Proof.* Theorem 2.2(4). The coverage note's §7 lists as open "whether
`q_{g1} = q_{g2}` can hold for two distinct `C_506` truths of different
lengths"; Theorem 2.2(3) answers it negatively. `[]`

Theorem 5.1 is a law-level necessary condition only: it constructs no branch
and gives no sample-complexity bound (coverage note Theorem 5.1(3)).

### 5.2 Exact A-family read law, TV and chi-square

**Theorem 5.2 (proved here).** Let `h != h'`, both `> L`, let
`P = P_{A^L}`, `T = L + 56 n_C - (56/57) n_A` and `delta = T - L`. Then:

1. `q_h(Y) = P(Y)(h+delta)/h` and `q_h - q_{h'} = P(Y) (T-L)(h'-h)/(hh')`.
2. `TV(q_h,q_{h'}) = |h'-h|/(2hh') E_P|T-L| = |h'-h|/(2hh') (56/57) E|57n_C-n_A|`.
3. `chi^2(q_h || q_{h'}) = (h'-h)^2/(h h'^2) E_P[delta^2/(h+delta)]`.
4. `E_P[delta^2] = v L` with `v = 863968/16245 = 53.1836...`.
5. `E_P[delta^2/(h+delta)] >= vL/(h+56L)` and the ratio
   `M := max |(h'-h) delta/(h'(h+delta))| <= 56L/(h-L)`.

*Proof.* (1) is Theorem 3.2. (2) `TV = (1/2)||q_h - q_{h'}||_1` and the
difference is `P (T-L)(h'-h)/(hh')`, whose `L^1` norm is
`|h'-h|/(hh') E_P|T-L|` (`P` is a probability law). (3) By definition
`chi^2 = E_{q_h}[(q_{h'}/q_h - 1)^2]`, and
`q_{h'}/q_h - 1 = (h'-h) delta/(h'(h+delta))`, with
`E_{q_h}[f] = E_P[(h+delta)/h f]`. (4) `delta` is a sum of `L` iid variables
`X = tau(Y_i) - 1` with `tau(A) = 1/57`, `tau(C) = 57`, `tau(G) = tau(T) = 1`;
`E_P[X^2] = (19/20)(56/57)^2 + (1/60) 56^2 = 863968/16245`. (5) The support bound
`delta <= 56L` and `h+delta >= h-L > 0`; `M` uses the same bounds. `[]`

The verifier checks (2) and (3) against brute-force enumeration at
`L = 4,5,6`, and computes (2)-(5) exactly at `L = 400` with the exact
multinomial law of `(n_A,n_C)` under `P` (weights over the denominator
`60^L`): `E|U| = 118.9618...`, `TV = 2.53107 x 10^{-4}`,
`chi^2 = 4.81550 x 10^{-7}` (the earlier `2.31626 x 10^{-4}` divided by
`h h'` instead of `h h'^2`), `M = 0.00938904` for `(h,h') = (480,481)`.

### 5.3 Two-point separation at `C N*`, with explicit constants

**Theorem 5.3 (proved here).** Let `L >= 400`, `h != h'` in `[6L/5, K)`,
`B = max(h,h')`, `u >= 3`, `t = log2(1/delta) >= 3`. The likelihood-ratio test
between the A-family truths of lengths `h`, `h'` has both errors at most
`H^n <= exp(-n chi^2/(4(2+M)))`, where `H = sum_Y sqrt(q_h(Y) q_{h'}(Y))`,
`chi^2 = chi^2(q_h||q_{h'})` and `M` is as in Theorem 5.2. Hence both errors are
at most `2^-u` at `n = C N*` with

```
C = 4(2+M) u ln2 / (chi^2 N*).
```

Using `N* >= c_B B^4 t/L` (X5(2)) and Theorem 5.2, with `B >= h'`:

```
C <= (u/t) (ln2) 4 (2+M) h(h+56L) / (v c_B h'^2)
   <= (u/t) (ln2) 4 (2+280) (1 + 56·5/6) / (v c_B) <= 1.23 x 10^8,
```

since `M <= 56L/(h-L) <= 280` and `h(h+56L)/h'^2 <= 1 + 56L/h <= 1 + 56·5/6`.
At the pinned instance `(L,h,h',u,t) = (400,480,481,3,3)` the exact value is
`C = 4538.85...` (`< 4539`).

**Boundary.** `u = ti+s <= t+6` (composition3-promise `X2'(b)` with `k <= 16`
branches), so `u/t <= 3` for `t >= 3` (in particular `u/t = O(1)`); an
absolute constant `C` independent of `u` would
follow from the uniform upper bound `X5(5)` (`N* <= C' B^4 t/L`, OPEN): then
`C = O(1)` since `u = O(t)`. Without an upper bound on `N*` the available
constants are `O(u)`. This is exactly the part of the separation that is not
amortized. No claim is made that `X5(5)` is necessary.

*Proof.* (i) LR test: with `Lambda_n = prod_j q_{h'}(Y_j)/q_h(Y_j)`, Markov
gives `P_h[Lambda_n > 1] <= H^n` and `P_{h'}[Lambda_n <= 1] <= H^n`.
(ii) `1 - H = E[(sqrt(1+Z)-1)^2/2]` with `Z = q_{h'}/q_h - 1`,
`E Z = 0`, `E Z^2 = chi^2`; since `(sqrt(1+Z)+1)^2 <= 2(2+Z) <= 2(2+M)`,
`1-H >= chi^2/(4(2+M))`, so `H <= 1 - chi^2/(4(2+M))` and
`-ln H >= 1-H >= chi^2/(4(2+M))`.
(iii) The arithmetical chain is Theorem 5.2(5) with `(h-h')^2 >= 1`. `[]`

## 6. Coverage: exactly what is missing

Definition P's `(P-sound)` quantifies over **every** `S in C_506` with
`|S| <= B` at the same `n >= C_0 N*(B,L,2^-u)`, and `(P-complete)` over a full
home class. The present note establishes neither:

1. **No branch.** Nothing here produces an `O(nL)` algorithm with a verified
   output; the evaluator of Theorem 3.2 is a per-read score, and the exact
   LLR branch would need the evaluator for every candidate, which exists only
   on the named defect class.
2. **Pairwise, not uniform.** Theorem 5.3 controls one pair at a time. A
   `(P-sound)` proof needs one decision rule whose error is at most `2^-u`
   simultaneously against the whole class; the exact-LLR rule is the only
   separating statistic known (Theorem 5.1), and evaluating or thresholding it
   over `C_506` is not known to be `O(nL)`-computable.
3. **No near-collision obstruction.** The middle-band near-collision family is
   excluded by the promise (its `|S_k|` outruns `n`), so `(P-sound)` at
   `C N*` is not refuted; it is open.
4. **What would suffice for `(P-complete)` on `H_A`.** A uniform-in-`h'`
   analysis (`h'` in `[L, B]`) of the A-line likelihood process; the pairwise
   bounds of Theorem 5.3 do not by themselves give it, because the union over
   `h'` is not a finite union and `B` is unbounded. Not done here.

## 7. What is proved, imported, computed, open

**Proved here.** Lemma 2.1 (spectrum form); Theorem 2.2 (channel invertibility
and injectivity); Lemma 2.3 (power-sum form); Lemma 3.1 (homopolymer spectrum);
Theorem 3.2 (exact `O(L)` evaluator); Theorem 3.3 (relabelling); Theorem 3.4
(periodic with defects, exact `tL` operation count) and Corollary 3.5;
Lemma 4.1 (shift ratio and `c(Y)`); Theorem 4.2 (exact profile cost); Theorem
5.1 (full separation); Theorem 5.2 (A-family law, TV, chi-square); Theorem 5.3
(two-point separation at `C N*` with explicit constants).

**Imported audited.** `C_506`, `q_S`, `N*`, Definitions V/P (composition3-promise);
the pair `S,T in C_506 cap R2_open` and the profile equality (r2-mass Theorem
4.2, r2-open Theorem 2.1); `H_A subset C_506 cap R2_open` (r2-open Theorem 2.2);
the pair structure and `TV` (r2-full Theorem 2.1); the branch necessary
condition (r2-full Theorem 3.1); `(Upoly)`; `X5(2)`; `X5(5)` open
(nstar-scale §5); the window-oracle obstruction (wspanobstr Theorem 5.1);
letter-permutation invariance of `K` (coverage Lemma 3.2); the promise exclusion
of the near-collision family (middle-band-certified Theorem 3.3, Lemma 5.2).

**Computed exact (finite).** The companion verifier, `387` checks: exhaustive
agreement of the closed forms with the definition at small `L` and `h`; the
count collapse; relabelling; the defect sweep and its `tL` operation count;
injectivity on a small word set; the shift-ratio identity and `c(Y)`;
`sum_d D_d = 319746` at the pair; `TV`/`chi^2` formulas against enumeration at
`L = 4,5,6`; the exact `L = 400` quantities and the constant `C = 4538.85... < 4539`;
semantic mutations.

**Open.** An `O(L)`-per-read exact evaluator for a general truth (the
correlation barrier, Theorem 4.3); `(P-complete)`/`(P-sound)` on any home class
covering `R2_open`; `(SUP')`; `X8'`; `O2`; milestone 2. Also open: `C_506`
membership of the `t >= 2` defect class; an absolute-`u` separation constant
without `X5(5)`.

**Not claimed.** No `O2` closure; no P-complete + P-sound + certificate +
`O(nL)` package; no general lower bound for `O(nL)` algorithms; no `C_506`
membership beyond the audited `H_A`; no upgrade of any gap-map leaf.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_o2_qeval.py` runs `387` exact checks
(standard library only; exact integers and `Fraction`s; no floating point in
any assertion; the total check count is pinned in the script, so a change of
content fails the pin):

- **Block A.** The A-family closed form against the definition, exhaustively
  over all reads at `(L,h) = (2,3), (3,5), (4,6), (5,6)`, and one `L = 100`
  instance.
- **Block B.** Count collapse at `L = 4`, `h = 6`: equal `(n_A,n_C)` implies
  equal `q`; different counts differ; rearrangement invariance.
- **Block C.** Relabelling `X^{h-1}Z` exhaustively at two instances.
- **Block D.** The grouped defect sweep against the definition and the exact
  operation count `sum_x |D(x)| = tL`, for `t = 2, 3` instances.
- **Block E.** Channel injectivity on a set of `L = 3` words: `q` equality iff
  spectrum equality; the kernel eigenvalues.
- **Block F.** The shift-ratio identity and the exact non-unit count `h c(Y)`.
- **Block G.** The exact profile cost `sum_d D_d = 319746` at the pair, the
  pinned `h(L+1) = 481200`, `max LCP = 398`, distinct `L`-windows, and the
  recomputed `M_{L-1}` equality.
- **Block H.** `TV` and `chi^2` formulas against enumeration at `L = 4,5,6`;
  the exact `L = 400` quantities (`E|U|`, `TV`, `chi^2`, `M`, `C = 4538.85... < 4539`,
  the uniform constant in `(1.2,1.3) x 10^8`).
- **Block I.** Semantic mutations over all reads.
- **Block J.** The cost-model identity of the closed form.

## 9. Gap map

No NOTE line and no gap-map entry is added or upgraded: the `O2`/`E13` leaf
stays `OPEN` in [m2-gap-map-506.md](m2-gap-map-506.md), and the entry's existing
NOTE/STATUS/AUDIT fields are unchanged. This note is unaudited and proposes no
label change.

## Ledger

- **Question.** After the merged `o2-coverage` audit, deliver option (1) for
  `O2` (`X8'` on `R2_open`, exactly `epsilon = 1/20`): an `O(L)`-amortized
  exact or certified bounded-precision evaluator for the cyclic product-sum
  `q_g(Y)` on a named `R2_open` subclass together with a separation/coverage
  lemma at budget `C N*` (Definition P/V), or the sharpest honest boundary:
  exactly which part of the amortization or the separation fails, with an
  explicit constant.

- **Result.** (Positive) Theorem 3.2: on the audited family `H_A = {A^{h-1}C}
  subset C_506 cap R2_open`, `q_g(Y) = (1/h)(19/20)^{n_A}(1/60)^{L-n_A}
  [(h-L)+n_A/57+57n_C+n_G+n_T]` exactly, `O(L)` per read and `O(1)`
  preprocessing, hence `O(nL)` for `n` reads. Theorem 3.4 extends it to
  constant period with `t` defects at exactly `tL` inner operations. (Boundary)
  Lemma 2.4: the exact per-read landscape is `O(hL)` naive / `O(h log h)`
  NTT; Lemma 4.1: the shift ratio has exactly `c(Y)` non-unit middle factors,
  worst case `L-1`; Theorem 4.2: the profile route costs exactly
  `sum_d D_d = 319746` of `h(L+1) = 481200` at the pair; Theorem 4.3: the `O(L)`
  evaluator for the pair is OPEN (the correlation barrier). (Separation)
  Theorem 2.2/5.1: `q_g = q_S` iff the spectra agree, so on `C_506` iff
  `[g] = [S]`; the true LLR is separating on all of `C_506` (answers the
  coverage note's open injectivity question). Theorem 5.2: exact A-family
  law, `TV` and `chi^2`. Theorem 5.3: two-point separation at `C N*` with
  `C = 4538.85...` at the pinned instance and `C <= 1.23 x 10^8` uniformly; an
  absolute `C` would follow from the open `X5(5)`. Coverage `(P-sound)` at
  `C N*`: OPEN, no branch.

- **Epistemic class.** Positive evaluator theorem on a named audited subclass
  (proved here); boundary/obstruction statements (proved here or OPEN as
  labelled); exact two-point separation (proved here); full separation (proved
  here from the audited channel definition). Imported audited: the pair and
  its membership, the profile equality, the homopolymer family, `TV`, the
  branch necessary condition, `(Upoly)`, `X5(2)`, the window-oracle
  obstruction. Exact finite: the verifier (`387` checks). No `O2` closure, no
  coverage branch, no general lower bound.

- **Assumptions.** Scope lock
  ([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)); exactly
  `epsilon = 1/20`; `L >= 400` for the `R2_open` statements; `h > L`;
  Definitions V and P; `u >= 3`; the word-RAM model of the scope lock for
  every cost statement; pairwise tests for Theorem 5.3.

- **Evidence.** `docs/research/x10-o2-qeval-506.md`;
  `docs/research/verify_506_x10_o2_qeval.py` (`387` exact checks, about `12` s,
  `26` MB peak); the imported audited notes cited in Section 1.

- **Failed approaches / ruled out (this class).** `O(L)`-per-read exact
  evaluation by rolling products (Lemma 4.1: `c(Y)` factors per shift, worst
  case `L-1`); the profile/trie route at the pair (Theta(hL): `319746` of `481200` nodes,
  Theorem 4.2);
  the `k <= L-1` overlap class (audited eval note, candidate-index blind);
  span-`<= L-1` symmetric members (audited llrsuper collapse). Not retried: the
  sub-read interface, the exact-window hard-hit kind, the information route.

- **Recommended next packet.** Either (a) an `O(L)`-per-read exact or
  certified-bounded-precision evaluator for a **general** truth at the pair,
  which needs a new idea beyond convolution (or a certified bounded-precision
  scheme with error below the pair's TV `49/22500`), or (b) a uniform-in-`h'`
  analysis of the A-line likelihood process to turn the pairwise bounds of
  Theorem 5.3 into `(P-complete)` on `H_A`, plus a coverage argument for
  `(P-sound)`. Do not upgrade `O2` without the full `(P-complete)` +
  `(P-sound)` + certificate + `O(nL)` package.

- **Branch/commit.** `research/506-s50-o2qeval-20261223`, based on
  `origin/optimal-noisy`; the packet commit contains this note and its
  verifier only.

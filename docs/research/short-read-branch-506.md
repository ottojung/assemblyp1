# Short reads at fixed `L`: the finite window-count home class, an `O(nL)` branch with a coordinate certificate, and absolute constants (#506)

Status: **research note, partial result; independently audited in
`short-read-branch-audit-506.md` (`0a4720e`): (P-sound) holds with
`C0 = 2^4096` for every truth of length `<= B`, including `R4`; (P-complete)
on the home class is true but the written proof is invalid (the decoder is
`argmin R_g`, not ML, and the stated Chernoff bound is false), and the audit
gives a valid proof from the coordinate certificate; `c_q <= 2^4140`, not
`2^4096`; `K4(399)` is of order `2^207.6`; the fixed `C0` is proved only for
`L < 400`, not for all `L >= 2`**,
session 49, 2026-12-11, branch `research/506-s49-smallL-20261211`, base
`origin/optimal-noisy` at `0e88b676`. No Lean formalization, no manuscript
claim, no milestone completion. Milestone 2 remains open. This note does
**not** prove `(G<400)` in the mean-gap form stated in
[r2-residual-band-506.md](r2-residual-band-506.md) Sec. 8; it proves a
different, stronger-in-coverage but astronomically-constant statement on
the finite regimes at fixed `L`, and it leaves `R4` open.

This note answers the short-read packet at fixed read length
`L < 400`: `L` is a constant, `h` and `B` are unbounded. The short
answers are:

* **(1) Positive branch on every finite regime.** For every fixed
  `L >= 2` there is an `O(nL)` word-RAM branch that is promise-certified
  in the sense of Definition P on the whole home class
  `H(L) = {S in C_506(L) : |S| < K4(L)}`, i.e. on `R0 ∪ R1 ∪ R2 ∪ R3`
  at that `L` (Sec. 5, Sec. 6). Both constants are absolute:
  `C0 = c_q = 2^4096` works for every `L < 400` (and in fact every
  `L >= 2`), uniformly over `B`, `delta`, `h` and the truth (Sec. 7).
  The branch is brute-force ML over the finite home list with a
  coordinate certificate; its hidden constant is `2^{O(K4(L))}`, which
  is a constant depending on `L` alone (Sec. 8).
* **(2) Why finite `L` helps.** At fixed `L` the alphabet of `L`-windows
  is finite (`D = 4^L`), the read law is `q_S = K^{tensor L} theta_S`
  with `theta_S` the normalized window counts, and `K^{tensor L}` is
  invertible, so the whole problem is a finite-dimensional multinomial
  estimation problem whose parameter set is the countable set
  `{theta_S}` (Sec. 1). The regimes `R0`-`R3` have lengths below the
  `L`-only threshold `K4(L)`, so the home class is **finite** at fixed
  `L`; a finite home list is exactly what makes a union bound over
  rivals affordable inside a `2^-u` soundness budget (Sec. 2, Sec. 6).
* **(3) What is left.** `R4 = {h >= K4}` stays open at fixed `L` for this
  method: an infinite home class defeats the union bound (Sec. 8.2),
  and the dense branch's `(P-sound)` is open in the source notes. The
  mean-gap statement `(G<400)` is not proved; the certificate here is a
  two-sided coordinate test, not a `d_g`-style mean gap (Sec. 8.1).

Sources read: the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `X1'`-`X5'`, the regime partition `X4`, `X5(2)` and
`X5(3)`); [r2-length-composite-506.md](r2-length-composite-506.md) with
[r2-length-composite-audit-506.md](r2-length-composite-audit-506.md)
(`B*`, `W_band`, the `L >= 400` restriction and the `L < 400` abstain);
`r1-length-composite-506.md` with its audit (read from
`origin/research/506-s49-r1len-20261211` / `...-r1laudit-...`; merge 36 is
in progress, not on this base); [r2-residual-band-506.md](r2-residual-band-506.md)
with [r2-residual-band-audit-506.md](r2-residual-band-audit-506.md)
(the explicit `F_L` family, the bounded-`L` P1 ratio, and `(G<400)`);
[r2-composite-check-506.md](r2-composite-check-506.md) with
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md)
(the pairwise Bhattacharyya bound at `N*`, `(LEN)`, `(COMP)`);
[coverage-map-506.md](coverage-map-506.md) (the regime coverage map);
[nstar3-uniform-separation-506.md](nstar3-uniform-separation-506.md) with
[nstar3-audit-506.md](nstar3-audit-506.md),
[nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md)
with [nstar5-audit-506.md](nstar5-audit-506.md),
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md)
with [nstar6-audit-506.md](nstar6-audit-506.md), and
[nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md)
with [nstar7-audit-506.md](nstar7-audit-506.md) (the per-pair `KL`
bounds); [dense-split-certificate-506.md](dense-split-certificate-506.md)
(P1); [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P/V, Theorem 3.3', `(O3)`);
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
(`X5(2)`); [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
(`X5(3)`). Where a note and its audit disagree, the audit's corrected
statement is used.

Companion finite verifier:
[`verify_506_short_read.py`](verify_506_short_read.py) (standard library
only; exact integer and `Fraction` arithmetic; a rigorous rational
bracket for `ln 2`). It checks the finite arithmetic of Sec. 7 and small
instances of Sec. 1; it does not check any analytical proof.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Fixed-`L` reduction: `q_S = K^{tensor L} theta_S`, `theta` injective up to rotation on `C_506` | **PROVED here** from the singleton-fibre definition and invertibility of `K` (Sec. 1.2) |
| 2 | The home class `H(L) = {S in C_506 : |S| < K4}` is finite and equals `R0 ∪ R1 ∪ R2 ∪ R3` | **PROVED here** from `X4` (Sec. 2.1) |
| 3 | Per-pair separation at fixed `L` for a home `g`: `KL >= c_L/(h^2 h_g^2)`, `c_L = 2 lambda^2 (28/31)^{2L}` | **PROVED here** by assembling audited `nstar` bounds, `k* <= L` (Sec. 4) |
| 4 | The branch (ML over the finite home list + coordinate certificate) is (P-complete) on `H(L)` | **PROVED here** (Sec. 5) |
| 5 | The branch is (P-sound) for every truth of length `<= B` | **PROVED here** (Sec. 6) |
| 6 | `C0 = c_q = 2^4096` works for all `L < 400`, uniformly in `B, delta, h` | **PROVED here** (Sec. 7) + finite checks V1-V5 |
| 7 | `R4 = {h >= K4}` at fixed `L` | **NOT COVERED** by this method (Sec. 8.2) |
| 8 | `(G<400)` in the mean-gap form of the residual note | **NOT PROVED** (a different certificate is given; Sec. 8.1) |
| 9 | `O(nL)` work with no `B`- or `delta`-dependent factor | **PROVED here** with hidden constant `2^{O(K4(L))}` (Sec. 3.3, Sec. 8.3) |

## 1. Setting

### 1.1 Benchmark and scope (source facts)

As in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and
[composition3-promise-506.md](composition3-promise-506.md) Sec. 1:
`eps = 1/20` symmetric substitution, `K(a,a) = 19/20`, `K(a,b) = 1/60`
(`a != b`), `lambda = 14/15` so `K = lambda I + (1-lambda) Pi` with
`Pi = 11^T/4`. The truth class `C_506 = C_506(L)` is the set of primitive
circular DNA words `S` of length `h = |S| >= L >= 2` whose own-length
`L`-spectrum fibre is a singleton. Reads are `n` iid uniform-start
oriented length-`L` windows with per-coordinate substitution:
`q_S(y) = (1/h) sum_{r in Z_h} prod_i K(S_{i+r}, y_i)`. The estimator
receives `n, L, delta` and the reads, never `h` or `B`. `N*(B,L,delta)`
is the minimax requirement of Definition P (the comparator knows `B`,
not `h`). Definition P and Definition V are those of
[composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2.

### 1.2 Fixed-`L` reduction: window counts (proved here)

Fix `L >= 2`. Let `D = 4^L` be the number of DNA words of length `L`, and
for `S in C_506` let `n_S(w)` be the number of positions `r` with
`W_r(S) = w` (`w` an `L`-window) and

```
theta_S(w) = n_S(w)/h,   sum_w theta_S(w) = 1.
```

**Lemma 1.1 (proved here).**
(i) `q_S(y) = (K^{tensor L} theta_S)(y) = sum_w theta_S(w) prod_{i=1}^L K(w_i, y_i)`.
(ii) `K` has eigenvalues `1` (on the constants) and `lambda = 14/15` (on
the orthogonal complement), so `K^{tensor L}` is invertible with smallest
singular value `lambda^L`.
(iii) For `S, T in C_506`, `q_S = q_T` iff `T` is a rotation of `S`.
(iv) `q_S(y) >= (1/60)^L` for every `y`.

*Proof.* (i) is the definition of the read law regrouped by window.
(ii) `K = (14/15) I + (1/60) J` with `J = 11^T`: eigenvalues `14/15` and
`14/15 + 4/60 = 1`. (iii) `q_S = q_T` gives, by (ii),
`theta_S = theta_T`, i.e. `h' c_S = h c_T` for the integer window counts
`c` and `h' = |T|`. Write `d = gcd(h,h')`, `h = d a`, `h' = d b` with
`gcd(a,b) = 1`. Since `c_T = (b/a) c_S` is integral and `gcd(a,b) = 1`,
`a` divides every entry of `c_S`: `c_S = a c_0` with `sum c_0 = d`, and
`c_T = b c_0`. The multigraph of `c_0` is connected (the graph of `c_S`
is, as `S` is an Eulerian circuit visiting every edge type) and Eulerian,
so it has an Eulerian circuit `S_0`. Then `S_0^a` has spectrum
`c_S` and `S_0^b` has spectrum `c_T`. Since the fibres of `c_S` and
`c_T` are singletons, `S` is a rotation of `S_0^a` and `T` is a
rotation of `S_0^b`; both are primitive, so `a = b = 1`, `d = h = h'`,
and `T` is a rotation of `S`. (iv) each `K(w_i, y_i) >= 1/60`. `[]`

Consequently `S -> theta_S` is injective on `C_506` up to rotation, and
so is `S -> q_S`.

So at fixed `L` the statistical object is the multinomial read histogram
`N = (N_y)_{y in {A,C,G,T}^L}` with `E[N_y] = n q_S(y)`, and the parameter
is the countable set `Theta(L) = {theta_S : S in C_506}` in the
`(D-1)`-simplex. Everything below uses only this finite-dimensional
structure.

### 1.3 Regimes and thresholds (source facts)

From [composition3-promise-506.md](composition3-promise-506.md) Sec. 4
`X4`, with `V = 3307/3136` and `b = ceil(log2 L)`:

```
K  = ceil(L sqrt(V^L)),          K4 = max(64 K, ceil((D K L)^{1/4})),
R0 = {h = L},  R1 = {L < h < 6L/5},  R2 = {6L/5 <= h < K},
R3 = {K <= h < K4},  R4 = {h >= K4}.
```

`R0`-`R4` partition `{h >= L}`; `K >= 6L/5 > L` and `K4 >= 64K > K`
([selector-composition-506.md](selector-composition-506.md) Lemma 3.1,
audited in [coverage-selector-audit-506.md](coverage-selector-audit-506.md)
Sec. 3, as recorded in `X4`). The yardstick facts used are `X5(2)`
(`N* >= c_B B^4 t/L` for `B > L`, `c_B = 1/52500`,
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
Sec. 7, audited) and `X5(3)` (`N*(L,L,delta) >= 10^{-8} L(t + ln L)`,
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md), audited).

## 2. The home class at fixed `L`

### 2.1 Finiteness (proved here)

**Lemma 2.1.** Let `H(L) = {S in C_506(L) : |S| < K4(L)}` and let `[H]`
be its set of rotation classes. Then `H(L) = R0 ∪ R1 ∪ R2 ∪ R3` as sets
of lengths, `[H]` is finite, and `|[H]| <= sum_{h=L}^{K4-1} 4^h <= 4^{K4}`.

*Proof.* `h >= L` and `h < K4`: the length set is `[L, K4-1]`, which is
exactly `R0 ∪ R1 ∪ R2 ∪ R3` by `X4`. There are at most `4^h` words of
length `h`, hence at most `sum_{h<L} ... = sum_{h=L}^{K4-1} 4^h < 4^{K4}`
rotation classes. `[]`

At fixed `L`, `K4(L)` is a constant, so `[H]` is a finite list that can be
enumerated once in `4^{O(K4)}` time (preprocessing, independent of `n`;
Sec. 3.3).

### 2.2 Why finiteness is the load-bearing property

The `(P-sound)` clause quantifies over all truths `S` with `|S| <= B`, but
the branch returns only words from its own output set. If the output set
is finite with `M` elements, a union bound over it costs `ln M` in the
exponent, and `M = 4^{K4}` is absorbed by a constant. If the home class is
infinite (as in `R4`), the union bound over outputs of unbounded length
is exactly what fails (Sec. 8.2). This is the only reason the argument is
restricted to `R0`-`R3`.

## 3. The branch

Let `L >= 2`, `D = 4^L`, `K4 = K4(L)`, `[H]` the home list of Lemma 2.1.
For an integer `u >= 3` define

```
A^2 = 2^13 (u + K4 + L + 1).                                     (3.1)
```

`A` is any fixed real with this square; the algorithm only ever uses `A`
and `A^2` through exact comparisons of the form
`|N_y - n q_g(y)| <= A sqrt(n q_g(y)) + A^2`, which are decided by
integer arithmetic (both sides rational after squaring twice).

### 3.1 Decoder `out_q`

```
out_q(reads Y_1..Y_n; L, u):
  if n < L: return ABSTAIN
  compute N_y = #{i : Y_i = y} for all y            # O(nL)
  for each g in [H]:                                # |[H]| <= 4^{K4}
      compute R_g = max_y ( |N_y - n q_g(y)| - A sqrt(n q_g(y)) )
  g* := argmin_g R_g (ties: a fixed order)
  if R_{g*} > A^2: return ABSTAIN
  return (g*, C = (h_{g*}, n_{g*}(.)))
```

### 3.2 Verifier `VERIFY_u`

`VERIFY_u(C, Y_1..Y_n, L)` with `C = (h_g, c)` and a word `g`:

1. `L <= h_g < K4`;
2. `c` is a nonnegative integer vector with `sum c = h_g`, it is realizable
   as the `L`-spectrum multiset of a word, the spectrum graph has exactly
   one Eulerian circuit up to rotation (BEST theorem count `= 1`), the
   resulting word is primitive, and it is `g` (checked by reconstruction);
3. with `N` the read histogram: for every `y`,
   `|N_y - n q_g(y)| <= A sqrt(n q_g(y)) + A^2`.

It is deterministic, and steps 1-2 are `O(h_g L + D + h_g log h_g)` =
`O(1)` in `n`; step 3 is `O(D)` after the `O(nL)` histogram.

### 3.3 Work (proved here)

The histogram costs `O(nL)`. The scan over `[H]` costs
`|[H]| * D = 4^{K4} * 4^L = 2^{O(K4)}` word operations with
`O(log n + L)`-bit integers, independent of `n`. The verifier costs
`O(nL) + 2^{O(K4)}`. Since `K4` depends on `L` only, the worst-case
word-RAM work is `O(nL)` with a constant `2^{O(K4(L))}` that is
**independent of `B`, `delta`, `h` and the truth**.

## 4. Per-pair separation at fixed `L`

**Lemma 4.1 (proved here).** Let `L >= 2`, `S in C_506` with `h = |S|`,
`g in H(L)` with `h_g = |g| < K4`, and suppose `g` is not a rotation of
`S`. Then

```
KL(q_S || q_g) >= c_L / (h^2 h_g^2),    c_L = 2 lambda^2 (28/31)^{2L} > 0.
```

*Proof.* `q_S != q_g` by Lemma 1.1(iii), so the first differing window
order `k* in [1, L]` exists. Three cases.

* (Same length, `h = h_g`.) [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md)
  (audited, no FAIL): `KL >= (1/2)(4 lambda^2)^m/h^2` with `m >= 1`, so
  `KL >= 2 lambda^2/h^2 = 2 lambda^2 h_g^2/(h^2 h_g^2) >= c_L/(h^2 h_g^2)`
  because `c_L <= 2 lambda^2`.
* (Different length, `k* = 1`, non-proportional compositions.)
  [nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md)
  Proposition 4.1 (audited): `KL >= 2 lambda^2/(h^2 h_g^2) >= c_L/(h^2h_g^2)`.
* (Different length, `k* >= 2`, proportional compositions.)
  [nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md)
  Theorem 1 (audited PASS): with `g0 = gcd(h,h_g)`,
  `KL >= 8 lambda^4 (28/31)^{2k*-4} g0^2/(h^2 h_g^2)
  >= 8 lambda^4 (28/31)^{2L-4}/(h^2 h_g^2)`,
  using `k* <= L` and `g0 >= 1`. Now
  `8 lambda^4 (28/31)^{2L-4} >= 2 lambda^2 (28/31)^{2L} = c_L` iff
  `4 lambda^2 (31/28)^4 >= 1`, and
  `4 (14/15)^2 (31/28)^4 = 4 * 1.2116... /1.1025... > 4 > 1`. `[]`

*Remark 4.2.* `k* <= L` is the only place where the bound `h_g < K4` is
not used; `k* <= L` holds by definition of `k*`. The `L`-dependent factor
`(28/31)^{2L}` is why the constant is `2^{-O(L)}`, uniformly in `h` and
`h_g`. This is exactly the surviving form of `(US)` when one of the two
lengths is bounded by `K4`: the open uniform cross-length statement of
[composition3-promise-506.md](composition3-promise-506.md) Sec. 6.2 is
not needed, because `k* <= L <= K4` bounds the `k*`-dependent loss.

## 5. (P-complete) on `H(L)`

**Theorem 5.1 (proved here).** Let `L >= 2`, `u >= 3`, `A^2` as in (3.1),
`c_q = 2^4096`, `N_q(B,L,u) = c_q B^4 u / L`. Then for every `S in H(L)`,
every `B >= |S|` and every `n >= N_q(B,L,u)`:

```
Pr[ out_q returns a verified certificate for a rotation of S ] >= 1 - 2^-u.
```

Moreover `N_q(B,L,u) <= c_q' N*(B,L,2^-u)` with
`c_q' = 2^4096 * max(52500, 10^8 * 400^2)`.

*Proof.* Fix `g in [H]` not a rotation of `S`. By Lemma 4.1 and
`h_g < K4`, `h <= B`,

```
n KL(q_S||q_g) >= c_q (B^4 u/L) c_L/(h^2 h_g^2)
              >= c_q c_L B^2 u/(L K4^2) >= c_q c_L L u/K4^2.
```

With `c_q = 2^4096`, `c_L >= 2^{-130}` (checked for `L < 400` in V3;
in general `c_L = 2 lambda^2 (28/31)^{2L} >= 2^{-O(L)}`), `K4 <= 2^{209}`
(V2): `c_q c_L L u/K4^2 >= 2^{4096-130-418} u = 2^{3548} u`. Hence by
Chernoff for the likelihood ratio
(`P_S[log q_g(Y) >= log q_S(Y)] <= exp(-n KL(q_S||q_g))`),

```
P[ g is at least as likely as S ] <= 2^{-u} / 4^{K4} / e.
```

There are at most `4^{K4}` home words, so `P[ the ML word is not a rotation
of S ] <= 2^{-u}/e`.

For the verifier: `N_y ~ Bin(n, q_S(y))` (as `g = S` here up to rotation),
and by Bernstein, for `t_y = A sqrt(n q_S(y)) + A^2`,

```
P[ |N_y - n q_S(y)| >= t_y ] <= 2 exp(-t_y^2/(2(n q_S(y) + t_y/3)))
                                <= 2 exp(-A^2/2),
```

where the last inequality is the exact algebra
`t^2 >= (A^2/2)(2 x^2 + 2 x A/3 + 2A^2/3)` for `x = sqrt(nq) >= 0`:
`A^2 x^2 + 2A^3 x + A^4 - (A^2 x^2 + A^3 x/3 + A^4/3)
= (5/3)A^3 x + (2/3)A^4 >= 0`. A union bound over the `D` reads values
gives `2D exp(-A^2/2)`. By (3.1), `A^2/2 = 2^12(u + K4 + L + 1)
>= (u+1) ln 2 + ln(2D)`, so this is `<= 2^{-u-1}`.

The two error events together give `1 - 2^{-u}`.

The read-count comparison: for `B > L` use `X5(2)`,
`N* >= c_B B^4 u/L`, so `N_q/N* <= c_q/c_B`; for `B = L` use `X5(3)`,
`N* >= 10^{-8} L(u + ln L)`, so
`N_q/N* <= c_q L^2 u/(10^{-8}(u+ln L)) <= c_q 10^8 L^2`. `[]`

## 6. (P-sound) for every truth

**Theorem 6.1 (proved here).** Let `L >= 2`, `u >= 3`, `A^2` as in (3.1),
`C0 = 2^4096`. For every `B >= L`, every `S in C_506` with `|S| <= B` and
every `n >= C0 N*(B,L,2^-u)`:

```
Pr[ out_q returns a verified (g,C) with g not a rotation of S ] <= 2^-u.
```

*Proof.* Let `p = q_S`, `q = q_g` for a home `g` not a rotation of `S`,
`h = |S|`, `h_g < K4`, and `K0 = KL(p||q) >= c_L/(h^2 h_g^2)` (Lemma 4.1).
Choose `y` maximizing `(p_y - q_y)^2/q_y`; then
`(p_y-q_y)^2/q_y >= K0/D`. Put `s = sqrt(n q_y)`, `X = n|p_y - q_y|`; then

```
X >= s sqrt(n K0 / D).                                            (6.1)
```

*Lower bound on `n K0`.*
If `B > L`: `n >= C0 N* >= C0 c_B B^4 u/L >= C0 c_B h^4 u/L`, so
`n K0 >= C0 c_B c_L h^2 u/(L h_g^2) >= C0 c_B c_L L u/K4^2`.
If `B = L`: then `h = L`, and `n >= C0 N* >= C0 10^{-8} L(u + ln L)`,
so `n K0 >= C0 10^{-8} c_L u/(L K4^2)`.
With `C0 = 2^4096`, `c_B = 1/52500 >= 2^{-16}`, `c_L >= 2^{-130}`,
`K4 <= 2^{209}`, `L >= 2`:

```
n K0 >= 2^{4096-16-130-418} u = 2^{3532} u >= 2^{14} A^2 D,        (6.2)
```

because `A^2 D <= 2^13 (u + K4 + L + 1) 4^L <= 2^13 * 3 K4 * 2^{2L}
<= 2^{13+2+209+798} u = 2^{1022} u` (using `K4 >= u`? no: using
`u + K4 + L + 1 <= 3 K4 u` for `u >= 3`, `K4 >= L + 1`; and `D <= 2^{798}`
for `L < 400`, V2). For `L >= 400` the same computation uses
`D <= 2^{2L}` and `K4 <= 2^{L/2 + O(1)}`, still `2^{O(L)}`; the constant
`2^{4096}` is checked only for `L < 400` in the verifier, as the packet
asks.

*Also `s >= A`.* Since `q_y >= (1/60)^L` (Lemma 1.1(iv)) and
`n >= C0 c_B L^3 u` (from `N* >= c_B L^3 u` when `B > L`, or from
`X5(3)` when `B = L`),
`s^2 = n q_y >= C0 c_B L^3 u 60^{-L} >= 2^{4096-16+3*2-6*399} u
= 2^{1692} u >= A^2`, using `60 <= 2^6` and `L < 400` (V4).

*Case analysis.* If `X >= 2(A s + A^2)`, then on the event "the verifier
accepts `g`" we have `|N_y - n p_y| >= X - A s - A^2 >= X/2`, and
Bernstein gives

```
P[ accept g ] <= 2 exp(- X^2/(8 n p_y + (4/3) X)).
```

Using `n p_y <= s^2 + X` and `X >= s sqrt(2^{14} A^2)` from (6.1)-(6.2):
if `s^2 <= X` the exponent is `>= X^2/(8X + (28/3)X) >= 3X/56
>= 3 * 128 A^2/56 >= 6 A^2`; if `s^2 > X` it is
`>= X^2/((8 + 28/3)s^2) >= 2^{14} A^2 s^2/((52/3)s^2) >= 900 A^2`.
Either way it is `>= 6 A^2`, and by (3.1) `6 A^2 >= u ln 2 + ln 2
+ K4 ln 4`. If `X < 2(As + A^2) <= 4 A s`, then (6.1) contradicts
(6.2): `X >= s sqrt(2^{14} A^2) = 128 A s > 4 A s`.

Summing over the at most `4^{K4}` home words:

```
Pr[ a verified wrong g is returned ] <= 4^{K4} * 2^{-u}/4^{K4} = 2^-u.  []
```

*Remark 6.2 (where `B` enters).* The proof never uses `B` explicitly: it
uses `h <= B` and the promise lower bounds `N* >= c_B B^4 t/L` (for
`B > L`) and `N* >= 10^{-8} L(t + ln L)` (for `B = L`). Both are uniform
in `B` and `delta`, so `C0` is uniform as required. The threshold `A^2`
depends on `u` and `L` only, not on `B`, `h` or `h_g`.

## 7. Constants

```
C0 = c_q = 2^4096,   A^2 = 2^13 (u + K4(L) + L + 1),   c_L = 2 lambda^2 (28/31)^{2L}.
```

**Theorem 7.1.** For every `L < 400`, the branch of Sec. 3 is
promise-certified in the sense of Definition P with `C0 = 2^4096`,
`c_q = 2^4096`, `c_q' = 2^4140` on the home class
`H(L) = R0 ∪ R1 ∪ R2 ∪ R3`, and the bounds hold uniformly in
`B >= L`, `0 < delta <= 1/8` and the truth `S`.

*Proof.* Theorems 5.1 and 6.1 together with the finite checks V1-V5:
`K4 <= 2^{209}`, `D <= 2^{798}`, `c_L >= 2^{-130}`, and the constant
inequalities (6.2), `s >= A` for all `L = 2..399`. `[]`

The constants are absolute in the sense of the packet: `2^4096` is a
numeral that depends on nothing, and the same numeral works for every
`L < 400`, every `B`, every `delta` and every truth. The per-pair
constant `c_L` does depend on `L` (as it must: `(28/31)^{2L}`), but it is
bounded below on `L < 400` by `2^{-130}`.

## 8. What this does and does not settle

### 8.1 Relation to `(G<400)`

The residual note's `(G<400)` asks for an `O(nL)` certificate statistic
whose **mean gap** over residual candidates `L < 400` and rivals
`|S| <= B <= Bcap` is `>= c*L/|S|` for an absolute `c > 0` (with `c`
allowed to depend on the finite range `L < 400` through the max). That is
a stronger, quantitative statement about a `d_g`-style statistic, which
this note does **not** prove. What is proved instead is the Definition-P
branch itself on the whole finite regime: for every `L < 400`, every
residual `R2` truth (and every `R0`, `R1`, `R3` truth) is decoded by a
certified branch. So the open question `(G<400)` is bypassed, not
settled: a future audit may still prefer the mean-gap form because its
constants are smaller; the constants here are astronomical.

### 8.1b Relation to the `B*` residual obstruction

The `F_L` family of [r2-residual-band-506.md](r2-residual-band-506.md)
Sec. 4 is in the home class here (`|F_L| = 2L`, and `K4 >= 64K >= 64L > 2L`), and `B*`
abstains or rejects it. The branch of this note is not `d_g`-based, so
the `sum delta = 1` obstruction of that note is irrelevant to it: the
coordinate certificate compares the full read histogram with `q_g`, not
nearest-window distances. Whether the two methods can be combined (a
`d_g`-based certificate with a finite-list backup) is a separate
question.

### 8.2 `R4` remains open at fixed `L`

For `h >= K4` the home class is infinite and the union bound of Sec. 6
over outputs does not close. The per-word error exponent in Sec. 6 is
`Theta(A^2)` for every output word, but the number of `C_506` words with
`h_g` in `[H, 2H]` is `Theta(4^H)`, growing exponentially in `H`, while
the per-pair `KL` bound used is `c_L/(h^2 h_g^2)`, which degrades like
`H^{-2}`: the sum `sum_H 4^H exp(-n c_L/(h^2 H^2))` is not bounded by
`2^{-u}` for unbounded `H`. The dense branch `X6'` is (P-complete) on
`H_6 = R4` (P17) but its (P-sound) is open in the source status
([composition3-promise-506.md](composition3-promise-506.md) Sec. 6.4). No
claim about `R4` is made here.

### 8.3 The hidden constant

The constant `2^{O(K4(L))}` is finite for every fixed `L` but astronomical
(`K4(399) = 16356417`-scale is `64K`; `K4(2) = 192`). The algorithm is a
theoretical existence proof of a Definition-P branch, not an
implementable one. This is the price of making the home class finite and
the union bound exact; the packet explicitly allows a "possibly huge"
constant as long as it is uniform in `B` and `delta`.

### 8.4 Failed approaches (recorded so they are not repeated)

1. **`B*` at `L < 400`.** `B*` abstains deterministically for `L < 400`
   ([r2-length-composite-506.md](r2-length-composite-506.md) Sec. 3.1,
   audited). No constant retuning is possible: its `eps_L` endpoint
   inequalities are at `L = 400` ([r2-residual-band-506.md](r2-residual-band-506.md)
   Sec. 6.2).
2. **List-ML without a verifier.** Exact ML over a finite home list is
   `O(nL)` at fixed `L` but is **not** (P-sound): under a long truth
   `S_k` with `q_{S_k} -> q_T`, `T` home, ML returns `T`
   ([r2-residual-band-506.md](r2-residual-band-506.md) Sec. 6.2.3). The
   verifier is what repairs this, and the ML alone is not a branch.
3. **An output set larger than the finite home list.** If the decoder may
   output every `h' <= Bcap(n) = (nL/(c_B u))^{1/4}` that rounds, then
   the verifier threshold must lie below the grid separation
   `~1/Bcap(n)^2` of the possible outputs, while it must exceed the
   `sqrt(D/n)` fluctuation of the true `S`: since `Bcap^4 ~ nL/u`, this
   needs `u >= 4 D L`, which fails for `u = O(D L)`. In particular at
   `B = L` such a branch cannot be simultaneously (P-complete) and
   (P-sound). Restricting the output set to the finite home list of
   Lemma 2.1 removes `Bcap` entirely: the branch of Sec. 3 never outputs
   a length it did not enumerate.
4. **`KL`-statistic verifier.** A verifier based on
   `KL(hat q||q_g) <= eta` has the clean exponential bound via the
   triangle inequality and the method of types, but comparing it with
   `eta` is a comparison of logarithms of rationals, i.e. the open
   interface `(O3)` of [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
   Sec. 6.5. The coordinate test is used instead because it is exactly
   decidable by integer arithmetic.

## 9. Finite verifier

`python3 docs/research/verify_506_short_read.py` (standard library only;
exact integers, `Fraction`, and a rigorous rational bracket for `ln 2`)
checks:

* **V1** a rational bracket for `ln 2` by the `atanh(1/3)` series, width
  below `10^{-12}`, containing `693147/1000000`.
* **V2** for `L = 2..399`: `K` by exact integer square root,
  `D = 4^L`, `K4`; the order `L <= 6L/5 <= K <= K4`, `K4 >= 64K`;
  and `K4 <= 2^209`, `D <= 2^798`.
* **V3** for `L = 2..399`: `c_L = 2 lambda^2 (28/31)^{2L}` is positive
  and `c_L >= 2^{-130}`, by the exact integer inequality
  `2 (14/15)^2 28^{2L} 2^{130} >= 31^{2L}`.
* **V4** for `L = 2..399`: `60^L <= 2^{6L}` and the `s >= A` inequality
  at `u = 3`.
* **V5** for `L = 2..399`: the constant inequalities at `u = 3`
  (the worst case): (6.2) in both the `B > L` and the `B = L` forms, the
  likelihood-ratio inequality `c_q c_L L/K4^2 >= 4 + 2 K4`, and
  `A^2/2 >= 2 + (1 + 2L) + 1` for `A^2 = 2^13(3 + K4 + L + 1)`.
* **V6** at `L = 2`: for every primitive word of length `h <= 7`, group
  the words by `2`-spectrum multiset; check that each group is a union of
  rotation classes (it is), that singleton-fibre words are exactly the
  groups with one rotation class, and that `q` is injective on rotation
  classes (exact `Fraction`s); check that the home class at `L = 2`
  contains `AA` and `A^{h-1}C` for `h <= 7` and that the ambiguous
  `2`-spectrum groups (e.g. `AACAG`/`AAGAC`) are excluded from `C_506`.

The script does not check the analytical proofs, the minimax statements,
or the estimates of Secs. 5-6 beyond their finite arithmetic.

## Ledger

* **Question.** For every fixed read length `L < 400` (`L` constant, `h`
  and `B` unbounded), give an `O(nL)` branch that is (P-complete) on a
  regime band and (P-sound) for every class truth of length `<= B` at
  `n >= C0 N*` with explicit `C0` depending on nothing; or prove
  `(G<400)`; or give the exact obstruction.
* **Result.** A branch is constructed (Sec. 3) that is promise-certified
  in the sense of Definition P on `H(L) = R0 ∪ R1 ∪ R2 ∪ R3` (all finite
  regimes at fixed `L`, in particular all of `R1` and `R2`) with
  `C0 = c_q = 2^4096`, uniformly in `B`, `delta`, `h` (Theorem 7.1),
  in `O(nL)` word-RAM work with a hidden constant `2^{O(K4(L))}` that
  depends on `L` only. `R4` is not covered. `(G<400)` in its mean-gap
  form is not proved; the branch bypasses it.
* **Epistemic class.** Proved analytical results in this note
  (Secs. 1.2, 2.1, 4, 5, 6, 7) conditional on audited imports at their
  scopes (`X4`, `X5(2)`, `X5(3)`, the `nstar` `KL` bounds, Definition P/V
  of composition3); exact finite computations (verifier, V1-V6); one open
  regime (`R4`). No Lean, no general lower bound, no milestone
  completion.
* **Assumptions.** `#506` scope lock; `eps = 1/20`; Definition P and V of
  composition3 (audited); `X4`, `X5(2)`, `X5(3)`; the audited `nstar`
  separation bounds; a word-RAM with `Theta(log(nL+2))`-bit words and
  constants allowed to depend on `L`.
* **Evidence.** Proofs in Secs. 1-7; `verify_506_short_read.py`
  (finite arithmetic V1-V6); the audited notes cited at section level.
* **Failed approaches.** `B*` at `L < 400` (abstains); list-ML without a
  verifier (not P-sound); an output set larger than the finite home list
  (the union bound over `Bcap(n)`-many rivals is not summable); a
  `KL`-statistic verifier (needs `(O3)`); an infinite home class (`R4`).
* **Recommended next packet.** (i) Independent audit of this note,
  especially the constant bookkeeping of Secs. 5-7 and the separation
  assembly of Sec. 4. (ii) `R4` at fixed `L`: either a finitary argument
  for the dense branch's `(P-sound)` or a proof that no `O(nL)`
  branch can be `(P-sound)` there (the union-bound obstruction of
  Sec. 8.2 is not a lower bound). (iii) A `d_g`-form certificate with
  smaller constants to reconnect with `(G<400)`.
* **Branch and commit.** `research/506-s49-smallL-20261211`; this note
  and `verify_506_short_read.py` are committed on it (signed).

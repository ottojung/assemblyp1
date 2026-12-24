# Uniform-in-`L` contests for cross-length near-twins: the two-point floor settles every low-gain pair, and a shift-aggregated contest settles every pair with bounded background spread and a separating set that does not span nearly the whole read (#506, exactly `epsilon = 1/20`)

Status: **research note; independently audited (PASS with repairs R-UN-1..R-UN-10, see [uniform-near-twin-contest-506-review.md](uniform-near-twin-contest-506-review.md)); repairs applied; not Lean-checked.** Session 51, 2026-12-24, written against `origin/optimal-noisy` at `cfbc9ea` (read-only clone). It works on the leftover case of [cross-length-near-twin-506.md](cross-length-near-twin-506.md) (Corollary M, Question Q\*). No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]; [proved] means proved in this note from the cited audited lemmas.

## Plain-words summary

The open case was a true genome with a near-twin (another allowed genome of a different length whose reads look almost the same), with reads too long for the lookup table and with not quite enough reads for the "few chosen letter positions" contest. That contest is cheap but uses only a small part of the information in each read: for the known hard pairs, the whole read is about `L` times more informative than the few positions. This note makes two moves, both of which work for every read length.

1. **A free extra budget.** The promise is "a fixed multiple of the best possible number of reads". The best possible number is, for every pair of allowed genomes, at least a constant divided by how different their reads are (a standard two-hypothesis bound, already proved and audited in the repository). So if the whole read is not enormously more informative than the few chosen positions (less than about `7 x 10^12` times more), the promised reads already suffice for the cheap contest. Only pairs where the whole read is enormously more informative remain.
2. **Use every shift of the chosen positions.** The chosen positions can be slid along the read; each slide gives another look at the same signal. The new contest adds up a fixed score over the slides (every `m`-th slide, so the cost stays one pass over the read) and compares with a threshold computed exactly from the two candidate genomes. The danger noted before (overlapping slides could make the total too noisy) is handled exactly: the noise splits into a part from sequencing errors, which is always small, and a part from where on the genome the read came from, which this note calls the background spread. When the spread, multiplied by how much shorter the chosen stretch of positions is than the read, is at most about ten million, the contest is decided correctly with the promised reads, for every read length. The two near-twin families known so far (the one-`C` pair and the de Bruijn family of the previous note) pass this test for every read length, once the score is chosen well (the obvious score fails for the de Bruijn family; a simple alternative score works).

What stays open: a near-twin pair where the whole read is at least about `7 x 10^12` times more informative than the chosen positions **and** every candidate score has a huge background spread (or the chosen positions span almost the whole read). Such pairs need reads longer than about `5.5 x 10^8` letters; none is known, and none of the known families is one.

## 1. Setting and definitions

As in [cross-length-near-twin-506.md](cross-length-near-twin-506.md) §1 and [tournament-bgl-506.md](tournament-bgl-506.md) §1: `B > L` known; truths in `C_B` (members of `C_506(L)` of length between `L` and `B`); `t = log2(1/delta) >= 3`; `k <= 16` branches; `lambda = 14/15`; `K = lambda I + (1 - lambda) Pi` the channel; promise `n >= C N*` with `N* >= c_B B^4 t/L` (`X5(2)`), `c_B = ln 2/(684 v5)`, `C c_B = 5.716 x 10^9` at `C = 3 x 10^14`; near-twin: `D_B(q_S, q_g) < kappa L/B^3`, `kappa = 18.08/(C c_B)` (`3.163 x 10^-9`). For words `S, g` of lengths `h, h'`, `D = p_S - p_g`, `lcm = lcm(h, h')`; `J` is an inclusion-minimal separating set (Lemma J), `m = |J|`, `d = max J - min J`, `N = L - d` (the number of shifts `s` with `J + s` inside the read).

* **Gain.** `Gamma(S, g) = D_B(q_S, q_g) lcm^2`. Lemma S gives `Gamma >= 98/225`; Lemma J gives `D_B((q_S)_J, (q_g)_J) >= (98/225)/lcm^2`, so `Gamma/(98/225)` bounds how much more the whole read can carry than the certified marginal.
* **Pure-top functions.** `f : Sigma^m -> Z` is pure-top if every one-coordinate sum vanishes: `sum_{a} f(v_1..v_{j-1}, a, v_{j+1}..v_m) = 0` for every `j` and every other coordinates. By inclusion-minimality and Lemma J(1), `f_* := lcm D_J` is integral (entries of `D_J` are multiples of `1/lcm`) and pure-top. Product contrasts `f_{v,w} = (e_{v_1} - e_{w_1}) (x) ... (x) (e_{v_m} - e_{w_m})` with `v_j != w_j` are pure-top with values in `{-1, 0, 1}`.
* **Aggregated statistic.** `Sel = {s_0, s_0 + m, s_0 + 2m, ...}` (every `m`-th allowed shift), `nu = |Sel| = ceil(N/m) >= N/m`, and `F(Y) = sum_{s in Sel} f(Y_{J+s})`. Its *mean function* is `W(X) = sum_{s in Sel} f(X_{J+s})` on noiseless windows `X`, and `c = min(m, ceil((d+1)/m))` bounds the number of selected shifts whose positions contain a given read coordinate.
* **Spread.** For `T in {S, g}` and `Phi = sum_v f(v)^2`: `beta_T(f) = Var_{X ~ p_T}(W(X)) / (nu Phi)` and `beta = max(beta_S, beta_g)`. Always `0 <= beta <= nu` (since `|W| <= nu ||f||_inf <= nu sqrt(Phi)`); `beta = O(1)` is the "mixing background" case.

## 2. The two-point floor (Theorem G)

**Lemma LC (imported).** [proved, audited elsewhere] For `S, g in C_B` with `q_S != q_g`: `N*(B, L, delta) >= ln(1/(1 - (1-2 delta)^2)) / (2 D_B(q_S, q_g)) >= (t - 2) ln 2 / (2 D_B(q_S, q_g))`. This is Lemma 2.1 of [full-read-bl-guard2-506.md](full-read-bl-guard2-506.md) (audited, import (I5) of [full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md)) applied to the test "the minimax estimator outputs a rotation of `S`", which has error at most `delta` under both truths since both lie in the class over which `N*` is a supremum; the second form uses `1 - (1 - 2 delta)^2 <= 4 delta`. It holds at the infimum `N*` because it holds at every admissible `n`.

**Theorem G (low-gain pairs need no extra structure).** [proved] Let `n >= C N*(B, L, delta)`, `n_2 >= (n - 1)/2`, `S, g in C_B` not rotations of each other, `J` any inclusion-minimal separating set, and

```
Gamma(S, g) = D_B(q_S, q_g) lcm(|S|, |g|)^2 <= G0 := 0.0111 C      (3.33 x 10^12 at C = 3 x 10^14).
```

Then the one-marginal contest of `TOUR4_B` on `J` (rounded log-likelihoods, Lemma R) fails under truth `S` with probability at most `exp(1/2 - n_2 (98/225)/lcm^2) <= delta/(4k)`, for every `L`, `B`, `delta`.

*Proof.* The failure bound `exp(1/2 - n_2 D_{B,J})` with `D_{B,J} >= (98/225)/lcm^2` is Theorem M(1)'s proof. It is at most `delta/(4k)` iff `n_2 >= (225/98) lcm^2 (ln(4k/delta) + 1/2)`, and `ln(4k/delta) <= t ln 2 + ln 64`. By Lemma LC, `n_2 >= C (t - 2) ln 2 lcm^2/(4 Gamma) - 1/2`. So it suffices that `Gamma <= C (t - 2) ln 2 / (4 ((225/98)(t ln 2 + ln 64 + 1/2) + 1/(2 lcm^2)))`; for every `lcm >= 2` the right side is increasing in `t` (a ratio `(t - 2)/(a t + b)` with `a, b > 0`), so its minimum is at `t = 3`, where it is `0.011111 C` at `lcm = 2` and `0.011161 C` for `lcm >= 3`, in both cases at least `G0` (verifier [D], rational arithmetic on a grid of `t` and `lcm`; `lcm = 2` occurs, e.g. `AC`/`AG` at `L = 2`; repair R-UN-3). ∎

So the marginal contest is enough, uniformly in `L`, unless the whole read carries at least `G0 (225/98) ~ 7.7 x 10^12` times the marginal's certified information. Combined with the near-twin condition: [proved] an uncertified near-twin pair has `G0/lcm^2 < D_B < kappa L/B^3`, so `lcm > B^{3/2} sqrt(G0/(kappa L))` and `B L > G0/kappa = 1.05 x 10^21` (at `C = 3 x 10^14`; repair R-UN-1).

## 3. A shift-aggregated contest

**Lemma 3.1 (means).** [proved] For pure-top `f` and any truth `T`: `E[f(Y_{J+s}) | X] = lambda^m f(X_{J+s})`, hence `E[F | X] = lambda^m W(X)`, `E_T F = nu lambda^m <f, (p_T)_J>` and `E_S F - E_g F = nu lambda^m <f, D_J>`.

*Proof.* Given `X`, the read letters at `J + s` are `K^{(x)m}` applied to `X_{J+s}`, and `K^{(x)m} f = lambda^m f` for pure-top `f` (each factor `K = lambda I + (1-lambda) Pi` acts as `lambda` on a coordinate with zero sum; `K` is symmetric). The law of `X_{J+s}` under a uniform cyclic window start is the law of `X_J` (shift the start by `s`). ∎

**Lemma 3.2 (variance).** [proved] `Var_T(F) = lambda^{2m} Var_{p_T}(W) + E_T Var(F | X)` and `E_T Var(F | X) <= c m nu E_T[f(Y_J)^2] <= m^2 nu ||f||_inf^2`. Define the certified variance `sigma_T^2 = lambda^{2m} Var_{p_T}(W) + c m nu E_T[f(Y_J)^2]`.

*Proof.* Total variance and Lemma 3.1. Given `X` the read coordinates are independent; by Efron–Stein `Var(F|X) <= sum_i E[Var_i F | X]`, where `Var_i` is over coordinate `i` alone. Only the `c_i <= c` selected terms whose positions contain `i` depend on it, so `Var_i F <= c_i sum_{s : i in J+s} E_i[f(Y_{J+s})^2]` (Cauchy–Schwarz, then `Var <= second moment`). Summing over `i` counts each term once per position of `J + s`, that is `m` times: `sum_i E Var_i F <= c m sum_{s in Sel} E[f(Y_{J+s})^2 | X]`; average over `X` and use Lemma 3.1's shift invariance. ∎

The background part `lambda^{2m} Var(W)` is where the earlier note's "variance can grow like `s^2`" lives: `Var(W) = sum_{|j| < nu} (nu - |j|) gamma(jm)` with `gamma` the cyclic autocovariance of `a_u = f(T_{u+J})` along the word. The sequencing-noise part is always `O(nu)`.

**Lemma 3.3 (certified two-sided contest).** [proved] Fix, for the unordered pair, an integer pure-top `f` with `<f, D_J> > 0` (orient by the pair's fixed order) and the exact threshold `tau = (E_S F + E_g F)/2 = nu lambda^m <f, (p_S)_J + (p_g)_J>/2`. Declare `S` the winner iff `sum_{r <= n_2} F(Y_r) > n_2 tau`, `g` iff `< n_2 tau` (a tie: neither). Let `Delta = nu lambda^m <f, D_J>`, `R = nu (max f - min f)` and

```
e(f) = min_{T in {S, g}}  Delta^2 / (8 sigma_T^2 + (4/3) R Delta).
```

Then under either truth the contest fails with probability at most `exp(-n_2 e(f))`. Every quantity in `e(f)` and `tau` is a rational number computed exactly from the two words in `O((h + h') m + m 4^m)` operations (`O((h + h') m)` for a product contrast), and one read costs `O(nu m + L) = O(L)` (one gather of `m` letters per selected shift).

*Proof.* Under truth `S` the reads are i.i.d.; `X_r = E_S F - F(Y_r)` has mean 0, variance at most `sigma_S^2` (Lemma 3.2) and `X_r <= R`. Failure means `sum X_r >= n_2 Delta/2`; Bernstein's inequality gives `exp(-n_2 (Delta/2)^2 / (2 sigma_S^2 + R Delta/3))`. Symmetrically under `g`. Computation: `<f, (p_T)_J>` and `W` along the word from the `h` window patterns; `Var(W)` by sums over the residue classes of the shifts; `E_T f(Y_J)^2 = <f^2, (q_T)_J>` from the exact table of `TOUR4_B` step 2 (for a product contrast, `E[f^2 | x] = prod_j (K(v_j|x_j) + K(w_j|x_j))`). Integers involved are below `poly(B) n`, which fit in `O(1)` words under Guard M (`nL >= B^4`). ∎

The verifier ([B], [C]) checks Lemmas 3.1–3.3 exactly on 37 class pairs (`L = 3, 4`, all reads enumerated, `m` up to 2, `N` from 1 to 4), including the exact failure probability of the contest for `n_2 <= 10` against `exp(-n_2 e)` (7020 comparisons; largest ratio `0.877`).

**Theorem A (lower bound for `f_* = lcm D_J`).** [proved] For every pair with `D != 0` and every inclusion-minimal `J`,

```
e(f_*) >= nu lambda^{2m} Phi / ( lcm^2 ( 8 (lambda^{2m} beta + m^2) + (8/3) nu lambda^m ||D_J||_2 ) ).
```

If moreover `D_B(q_S, q_g) < kappa' L/H^3` with `H = max(|S|, |g|) >= L` and `kappa' <= 1` (for instance `g` a near-twin of `S`, `kappa' = kappa`), then

```
e(f_*) >= c_A N / ((1 + beta) lcm^2),       c_A = min_{m >= 1} (2 lambda^2)^m / (8 m (1 + m^2)) = 0.015434...
```

(minimum at `m = 5`).

*Proof.* `<f_*, D_J> = Phi/lcm`, so `Delta = nu lambda^m Phi/lcm`; `sigma_T^2 <= nu Phi (lambda^{2m} beta + m^2)` by Lemma 3.2 and `E f_*^2 <= ||f_*||_inf^2 <= Phi` (integer entries); `R Delta <= 2 nu sqrt(Phi) Delta`; divide through by `nu Phi`; `sqrt(Phi)/lcm = ||D_J||_2`. For the second form: `lambda^m ||D_J||_2 <= lambda^m ||D_J||_1 = 2 TV((q_S)_J, (q_g)_J) <= 2 TV(q_S, q_g) <= 2 sqrt(2 D_B)` (collapse, data processing, Le Cam), so the last denominator term is at most `(16/3) L sqrt(2 kappa' L/H^3) <= (16/3) sqrt(2 kappa')`, which is `<= 8` for `kappa' <= 1` and `<= 4.25 x 10^-4` for `kappa' = kappa`. With `Phi >= 2^m` (Lemma J(1)), `lambda^{2m} Phi >= (2 lambda^2)^m`, `nu >= N/m` and `beta + m^2 + 1 <= (1 + beta)(1 + m^2)`. The minimum defining `c_A` is attained at `m = 5`, and the terms increase for `m >= 6` (consecutive ratio at least `2 lambda^2 x 222/350 > 1`; verifier [D]). ∎

The factor `(2 lambda^2)^m` grows exponentially, so it absorbs the `m^2` of Efron–Stein and the `1/m` lost by using only every `m`-th shift: that is why no bound on `m` is needed (unlike Theorem 4 of [nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md), which also needs disjoint translates and a bounded diameter).

**Corollary A (uniform-in-`L` certification).** [proved] Let `g` be a near-twin of `S` in `C_B`, `n >= C N*`. The contest of Lemma 3.3 with `f_*` fails with probability at most `delta/(4k)` under either truth if

```
(B^4 form)        (1 + beta) (L/N) (lcm/B^2)^2 <= Q_B := 2.1 x 10^7,            or
(two-point form)  (1 + beta) Gamma(S, g) / N   <= Q_LC := 4.2 x 10^-4 C  (1.26 x 10^11).
```

Both thresholds are absolute (they grow linearly with `C`) and involve no `L`, `B` or `delta`.

*Proof.* Need `n_2 e >= ln(4k/delta)`, which is at most `t ln 2 + ln 64 <= 2.07945 t` (repair R-UN-2; `2.0794` fails at `t = 3`). B^4 form: `n_2 >= (C c_B B^4 t/L - 1)/2` and Theorem A; the exact constant is `C c_B c_A/(2 x 2.07945) = 2.12 x 10^7`, and the `-1/2` costs at most `c_A N/(2 lcm^2) <= 0.004`. Two-point form: `n_2 >= C (t-2) ln 2/(4 D_B) - 1/2` (Lemma LC); worst at `t = 3`; exact constant `0.000429 C`. Rational checks in verifier [D]. ∎

**Corollary US-spread (a weakened (US) at the `lcm` scale).** [proved] For any circular words `S, g` of lengths `h, h' >= L` with `p_S != p_g`, `H = max(h, h')`, and any inclusion-minimal `J`,

```
D_B(q_S, q_g) >= min( L/H^3 ,  c_A N / (2 (1 + beta) lcm(h, h')^2) ).
```

*Proof.* If `D_B < L/H^3`, Theorem A (second form, `kappa' = 1`) gives a test whose two errors sum to at most `2 exp(-n e)` for every `n`, while Lemma LC's proof gives a sum of at least `(1/2) exp(-2 n D_B)`; letting `n -> infinity`, `e <= 2 D_B`. ∎

So the `lcm`-scale conclusion `D_B >= c N/((1 + beta) lcm^2)` holds for every pair with `D_B < L/H^3`, in particular for every near-twin (repair R-UN-6); for such pairs with `N >= L/c'` and `beta = O(1)` this is (US) at the scale `L/lcm^2`, and hence nstar8's (US) at its `B^4` scale. For the one-`C` pair this recovers (US) with an explicit constant; for the pairs of Theorem P (where `lcm D_J = e_T - e_A`) the spread of `f_*` is not bounded (§5), but a product contrast is (Proposition F).

## 4. The tournament `TOUR5_B` and what it leaves

**Algorithm `TOUR5_B`** (`B > L`; Guard M with `K_M` raised by an absolute amount to pay the per-pair work below).

0. As `TOUR2_B` step 0: branches on the first half, membership by Lemma M, one representative per rotation class, candidate set `G`.
1. *Cheap phase:* as `TOUR2_B` step 1 (first `floor(n_2/B)` second-half reads, `delta'' = delta/(8ek)`, "strongly beats"). If some candidate strongly beats all others, output it.
2. *Fast phase* (replaces the exact phase): `P` = candidates nobody strongly beats. For every unordered pair of `P`, in a fixed order: compute `J` (Lemma J) and the *menu*: the one-marginal contest of `TOUR4_B` on `J`, with failure bound `exp(1/2 - n_2 (98/225)/lcm^2)`, and the aggregated contests of Lemma 3.3 for `f_*` and for the product contrasts `f_{v, v + sigma}`, `v in supp D_J`, `sigma in {1, 2, 3}` (letters shifted cyclically in `ACGT`, coordinatewise), each with failure bound `exp(-n_2 e(f))`. Pick the item with the smallest bound (an exact comparison of rationals). Run the picked contests over all `n_2` second-half reads. Output the unique member of `P` that beats every other member of `P`, else `A^L`.

Call a near-twin `g` of `S` **resolved** if some menu item of the pair `{S, g}` has bound at most `delta/(4k)`.

**Theorem 5.** [proved] Let `C` be as in Theorem TOUR2 (raised guard constant), `n >= C N*(B, L, delta)`, `B > L`.

1. *Worst-case time:* `O(k^2 nL)` word operations plus the branch calls, for every input.
2. *Correctness:* for every truth `S in C_B` whose near-twins in `C_B` are all resolved, `TOUR5_B` outputs a rotation of `S` with probability at least `1 - delta`.
3. *Sufficient conditions for resolved:* `g` is resolved if (a) `Gamma(S, g) <= G0` (Theorem G), or (b) `n_2 (98/225)/lcm^2 >= ln(4k/delta) + 1/2` (Theorem M; under the promise automatic when `L lcm^2/B^4 <= 5.5 x 10^8`), or (c) `f_*` satisfies Corollary A, or (d) any menu contrast has `e(f) >= ln(4k/delta)/n_2`. In particular: every truth when `L <= 5.5 x 10^8`; and the one-`C` pairs and the pairs of Theorem P for every `L` (Proposition F).

*Proof.* (1) Guard, branches, membership and the cheap phase as in Theorem TOUR2(3). Per pair: Lemma J's greedy pass `O(L^2 B)`, the tables `O(m 4^m) = O(B^2 log B)`, at most `3 |supp D_J| + 2 <= 3(h + h') + 2` menu items (items with `<f, D_J> = 0` are skipped, bound 1; repair R-UN-7) at `O((h + h') m)` each, so `O(k^2 (L^2 B + B^2 log B)) = O(k^2 B^3)`, inside `K_M k B^4 <= nL`. Per read and pair `O(L)` (Lemma 3.3; the marginal costs `O(m)`). (2) Condition on the first half; let `E` (`S in G`, probability `>= 1 - delta/2`), E2 (no candidate strongly beats `S`, failure `<= (k-1)/(8k) delta`) and E4' (`S` strongly beats every candidate that is not a near-twin, failure `<= (k-1) delta'' <= delta/(8e)`) be as in Theorem TOUR2. For each fixed near-twin `g in G` the picked item depends only on the pair, so `S` loses its fast contest with probability at most `delta/(4k)` when `g` is resolved; over the at most `k - 1` near-twins, `delta/4`. On all these events: a cheap-phase output is `S` (E2); otherwise `S in P` (E2), `P \ {S}` consists of near-twins (E4'), and `S` beats each, so it is the unique all-beater (antisymmetric decisions). Total failure `<= delta (1/2 + 15/128 + 15/(128 e) + 15/64) < 0.91 delta` at `k = 16` (verifier [D]). (3) (a) Theorem G with the smallest-bound rule; (b) the marginal's own bound; its automatic range is Theorem M(2)'s computation with `ln(4k/delta) + 1/2 <= 2.2462 t` (verifier [D]); (c) Corollary A; (d) definition. ∎

**Proposition F (the known near-twin families are resolved for every `L`).** [proved; exact certificates on small instances in verifier [E]]

* One-`C` pair `S = A^{h-1}C`, `g = A^h C` (`h >= L + 1`): `J` is a singleton, `f_* = e_C - e_A`, `W = 2 #C - L` with `Var = 4 (L/h)(1 - L/h) <= 4`, `E f_*(Y)^2 <= 1`, so `sigma^2 <= L + 4`, `Delta = 2 L lambda/lcm`, `R = 2L`, and `e(f_*) >= 4 lambda^2 L^2 / (lcm^2 (8L + 32 + (16/3) lambda L^2/lcm)) >= 0.12 L/lcm^2`.
* Theorem P pair `S_k, S_{k+1}` (de Bruijn background `u`, one `T`): `J` is a singleton, `f_* = e_T - e_{u_1}`, and the menu contains `f = e_T - e_G` (`sigma = 3`), with `<f, D_J> = 1/lcm`, `W = #T in {0, 1}`, `Var(W) <= 1/4`, `E f(Y)^2 <= 1/(kp) + 1/30 < 0.3`, so `sigma^2 <= 0.41 L`, `R = 2L`, `lcm = k(k+1)p >= 6L`, and `e(f) >= lambda^2 L/(3.7 lcm^2) >= 0.235 L/lcm^2`.

Under the promise `n_2 >= (C c_B B^4 t/L - 1)/2` and `lcm <= B^2`, so `n_2 e >= 0.06 C c_B t - 1 > 3 x 10^8 t`, far above `ln(4k/delta) <= 2.08 t`. ∎

*Scope* (repair R-UN-8): Proposition F resolves these **pairs**. Theorem 5(2) for a truth in one of these families also needs its other near-twins resolved, and the full set of near-twins of such a truth is not known. The non-adjacent family pairs `S_k`/`S_{k+j}` and `A^{h-1}C`/`A^{h+j-1}C` are resolved by the same scores [judgement, auditor's sketch: `<f, D_J> >= 1/lcm` since `gcd(k, k+j)` divides `j`; small exact instances give `e lcm^2/L >= 0.240`].

**The residual class.** [proved] A truth `S` can fail Theorem 5(2) only if it has a near-twin `g in C_B` with all of:

* (R1) `Gamma(S, g) > G0 = 3.3 x 10^12` (so `B L > 1.05 x 10^21`, `lcm > B^{3/2} sqrt(G0/(kappa L))`);
* (R2) `L lcm^2/B^4 > 5.5 x 10^8`, hence `L > 5.5 x 10^8`;
* (R3) every aggregated menu item fails its certificate; for `f_*` this implies `(1 + beta(f_*)) (L/N) (lcm/B^2)^2 > 2.1 x 10^7` and `(1 + beta(f_*)) Gamma/N > 1.26 x 10^11` (Corollary A), hence `(1 + beta(f_*)) L/N > 2.1 x 10^7`: either the separating set spans nearly the whole read (`N` below `L/10^7` when the spread is `O(1)`), or the spread is huge (if `N >= L/2`, then `beta(f_*) > 10^7`, which needs `nu > 10^7` selected shifts, since `beta <= nu`), and every product contrast of the menu fails too.

**Combined dispatch** (repair R-UN-5): if Guard T holds run `TOUR3_B` (Theorem T of near-twin-narrow), else run `TOUR5_B`; `C` is the larger of the two theorems' constants. For the combined method a failing truth additionally has Guard T failing. This replaces the leftover of Corollary M; Lemma CAP and Question Q\* are needed only for this residual. Whether the residual is empty is **open**.

## 5. What fails, and why (question (c))

* **The obvious score `f_* = lcm D_J` has unbounded spread on a real near-twin family.** [numerical] For Theorem P with the standard (FKM, lexicographically least) de Bruijn word and `L = p/4`, `beta(f_*)` (with `W = #T - #A` in the window) is `0.17, 0.37, 1.06, 3.25, 10.3, 33.8` at `r = 6, 8, ..., 16` (verifier [F]): roughly `0.03 L/r`, because the letter balance of a de Bruijn word drifts over long stretches. [judgement, repair R-UN-9] So at `L ~ 10^9` (where Theorem P supplies near-twins in the open regime, with `L << p`) `f_*` alone would likely give up most of the factor `L`; the table is at `L = p/4`, and a scan at `r = 14` supports the direction (`beta(f_*)` = 0.15, 0.47, 1.60, 4.95 at `L` = 16, 64, 256, 1024, and `0` at `L = p`). The contrast `e_T - e_G` ignores the drifting letters and has `beta < 1/(2kp)`. Lesson: the score must be chosen per pair; a fixed formula is not enough. The menu does this for every family known.
* **Aggregation over shifts cannot help when every separating marginal spans the whole read.** [proved for the listed pairs, exhaustive search] There are cross-length class pairs whose `(L-1)`-window laws agree, for example `AAAC` / `AAAACAAC` and `ACCC` / `ACCACCCC` at `L = 4`, `AAC` / `AAACAC` at `L = 3` (16 pairs over `{A, C}` up to lengths 9–10; verifier [G]). For them every separating `J` contains the first and last read positions, so `N = 1` and [judgement] any shift-aggregated marginal has exponent `O(1/lcm^2)` (Corollary US-spread gives nothing beyond Lemma S). In all 16, `lcm <= 2 max(|S|, |g|)` (length quotients `a : b` equal to `1 : 2`, `1 : 3` or `2 : 3`, the last for example `AAACAC` / `AAAACACAC` at `L = 3`), so Lemma S gives `D_B >= (98/225)/(4 B^2) > kappa L/B^3`: they are not near-twins. The bound `lcm <= 2 max` is an artefact of the search range: the audit's extension to length 12 finds 60 such pairs with quotients up to `3 : 4`, e.g. `AAAACACAC` / `AAAAACACACAC` at `L = 3` with `lcm = 36 = 3 max` (repair R-UN-9); still far from a near-twin, but the quotients do grow. [judgement] A near-twin of this kind would need both length quotients `a, b` (with `h = g0 a`, `h' = g0 b`, `g0 = gcd(h, h')`) large and the `(L-1)`-spectra proportional (`c_S = a d`, `c_g = b d`); nothing rules it out, and it is the most natural candidate for a non-empty residual. If one exists with `Gamma > G0`, its extra information must come from where in the genome the read sits (a "wide" marginal on `O(log B)` positions that locates the read), not from repetition along the read; that is the computational Question Q\*, not a shift-aggregation question.
* **No counterexample to the needed inequality was found.** [judgement] Near-twins must hide their differing windows behind high-multiplicity background windows within small Hamming distance (otherwise each differing window contributes about `h/lcm^2 >= 1/B^3`, far above `kappa L/B^3`). Periodic backgrounds of period `p <= sqrt(N)` have `Var(W) = O(p^2 ||f||^2)` and so bounded spread; long periods (`p >= L`, as in Theorem P) can have drifting letter balance, which defect-only contrasts avoid. A residual pair would need its difference to sit only in background patterns whose counts drift over more than `10^7` shifts while staying masked. A structure theorem of the "background plus localized defects" kind ([cross-length-near-twin-506.md](cross-length-near-twin-506.md) §5, next packet (a)) would likely close it via a defect-only contrast.

## 6. Verifier

[verify_506_uniform_near_twin_contest.py](verify_506_uniform_near_twin_contest.py) (standard library, `python3 -I`, about 25 s) prints `OK: 11932 checks passed`:

* **[A]** collapse `K^{(x)m} f = lambda^m f` in `Fraction` arithmetic for random pure-top `f` and product contrasts (`m <= 3`); `lcm D_J` integral and pure-top, `Phi >= max(2^m, ||f||_inf^2)` for every pair of [B].
* **[B]** on 37 class pairs (`L = 3, 4`, lengths up to 9, cross-length, including two with `N = 1`) and up to 10 menu functions each, with all `4^L` reads enumerated exactly: the mean formula, `E[F|X] = lambda^m W(X)` window by window, the exact variance decomposition, the Efron–Stein bound with `c m nu`, `Var <= sigma^2`, and Theorem A's first bound for `f_*` (smallest ratio of the certified exponent to the bound: `1.479`).
* **[C]** exact failure probabilities of the threshold contest (ties count as failures) for `n_2 = 1..10` under both truths against `exp(-n_2 e)`: 7020 comparisons, largest ratio `0.877`.
* **[D]** `c_A` (minimum at `m = 5`, monotone tail), the range term, `G0`, `Q_B`, `Q_LC`, the `5.5 x 10^8` threshold of (R2), the error budget of Theorem 5, the two `t`-linear bounds, and the Le Cam inequality `sum min(P^n, Q^n) >= BC^{2n}/2` on random laws.
* **[E]** one-`C` pairs (`L = 2..6`, eight lengths each) and Theorem P pairs (`r = 1..3`, every `r + 1 <= L <= p`, `k = 2, 3`): class membership, singleton greedy `J`, the stated `f_*`, the contrast `e_T - e_G`, and the certified two-sided exponents `>= 0.12 L/lcm^2` and `>= 0.235 L/lcm^2`, computed exactly as the algorithm does.
* **[F]** the spread table of §5, with `beta` the maximum over both truths (repair R-UN-10).
* **[G]** the exhaustive search for cross-length pairs with equal `(L-1)`-window laws (over `{A, C}`, `L = 3` up to length 9, `L = 4` up to length 10); the greedy `J` is `{1, L}` and `lcm <= 2 max(|S|, |g|)` for all 16.

Built-in mutation checks: halving the Bernstein bound is violated (273 times), and doubling Theorem A's bound would be violated (smallest ratio `1.479 < 2`). Hand mutations: replacing `c m nu` by `nu/2` in the Efron–Stein check fails 19 checks; replacing `lambda^{2m}` by `lambda^m` in the variance identity fails 649.

The overlapping-shift case of the Efron–Stein step (`c >= 2` with `nu >= 2`) is not exercised by [B]; it is covered exactly by the audit checker [verify_506_uniform_near_twin_contest_audit.py](verify_506_uniform_near_twin_contest_audit.py) part [V] (repair R-UN-10). Not covered: Theorem 5's error budget beyond the arithmetic, the cost accounting, Proposition F for large parameters (only the formulas and small exact instances), and Corollary US-spread's limit argument.

## Ledger

**Question:** for cross-length near-twins with `L > L1` and too few reads for the one-marginal certificate, is there a uniform-in-`L` contest (aggregating the separating marginal over shifts, with the dependence between overlapping shifts controlled), or a weakened (US) that suffices, or an explicit obstruction?

**Result:** (1) **Theorem G:** by the audited two-point bound, the promise gives `n D_B(q_S, q_g) >= C (t-2) ln 2/2` for every pair, so the existing one-marginal contest is already correct for every pair with gain `Gamma = D_B lcm^2 <= 0.0111 C`, uniformly in `L`. (2) **Lemmas 3.1–3.3, Theorem A, Corollary A:** the shift-aggregated pure-interaction contest (every `m`-th shift, exact threshold, Bernstein) has a two-sided exponent at least `c_A N/((1 + beta) lcm^2)`, `c_A = 0.0154`, for near-twins; the variance splits exactly into sequencing noise (always `O(nu)`) and the background spread `beta` of the score along the genome; with the promise this certifies every pair with `(1 + beta)(L/N)(lcm/B^2)^2 <= 2.1 x 10^7`, uniformly in `L`, at `O(L)` per read. As a by-product, (US) at the `lcm` scale holds under bounded spread (Corollary US-spread). (3) **Theorem 5 (`TOUR5_B`):** the cheap phase plus a per-pair menu (marginal, `f_*`, product contrasts) is worst-case `O(nL)` and correct for every truth outside an explicit residual class (R1)–(R3), which needs `L > 5.5 x 10^8`, gain above `3.3 x 10^12`, and either a separating set spanning nearly the whole read or a spread above `10^7` for every menu score. The one-`C` and Theorem P near-twin families are resolved for every `L` (Proposition F). (4) **Obstructions:** the fixed score `lcm D_J` has spread growing like `0.03 L/r` on Theorem P with the standard de Bruijn word (numerical), so the score must be chosen per pair; class pairs exist whose every separating marginal spans the read (`N = 1`), where shift aggregation gives nothing (exhaustive, but these are not near-twins). Whether the residual is empty is open.

**Epistemic class:** proved in this note (Theorem G, Lemmas 3.1–3.3, Theorem A, Corollaries A and US-spread, Theorem 5, the residual conditions, Proposition F), from audited Lemma 2.1 of full-read-bl-guard2 (I5), Lemmas J, M, R, S, Theorems M and TOUR2, Lemmas 1–2 of nstar6, `X5(2)`, Bernstein's inequality and the Efron–Stein inequality; the spread growth in §5 is numerical; the structural remarks of §5 are judgement. Independently audited (PASS with repairs R-UN-1..10; audit checker `OK: 13711`). Not Lean-checked.

**Evidence:** the proofs above; the verifier (11932 checks, exact `Fraction` arithmetic for all identities and certificates, exact enumeration of contest failure probabilities) with its built-in and hand mutation checks.

**Failed approaches:** a fixed score (`lcm D_J`) summed over shifts (unbounded spread on Theorem P, §5); using all overlapping shifts with `O(m)` work each (`O(L m)` per read; every `m`-th shift keeps `O(L)` and loses only `1/m`, absorbed by `(2 lambda^2)^m`); bounding the variance without the exact split (the `s^2` growth of the earlier note is exactly the spread term, and cannot be bounded in general since `beta` can be as large as `nu`); shift aggregation for pairs whose separating marginals span the read (`N = 1`).

**Recommended next packet:** (a) done: audited, repairs R-UN-1..10 applied; (b) decide the residual: either a structure lemma for near-twins of the form "background plus localized defects whose patterns never occur in the background" (then a defect-only product contrast has `beta = O(1)` and the residual is empty), or an explicit near-twin with proportional `(L-1)`-spectra and large `a, b` (the `N = 1` mechanism of §5) with gain above `G0`; (c) for such a pair, Question Q\* (expected `O(L)` likelihood via a seed index locating the read) remains the route.

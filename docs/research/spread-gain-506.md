# Spread versus gain for cross-length near-twins with different letter compositions: the target inequality is false without the spread condition, and a drifting near-twin must gain windows at every drift level (#506, exactly `epsilon = 1/20`)

Status: **research note; independently audited (PASS with repairs R-SG-1..R-SG-10, see [spread-gain-506-review.md](spread-gain-506-review.md)); repairs applied; not Lean-checked.** Session 51, 2026-12-24, written against `origin/optimal-noisy` (read-only clone, depth 40) together with the not-yet-merged [near-twin-residual-506.md](near-twin-residual-506.md) and its review (read from the work5 copies). It works on repair R-NR-2 / next packet (b)–(c) of that note: the residual class (R1)–(R3) of Theorem 5 / `TOUR5_B` of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md), first case `gcd(|S|, |g|) = 1`, first differing level `k = 1`. No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]; [proved] means proved here from the cited audited lemmas and standard facts named where used.

## Plain-words summary

The open case is a true genome with a near-twin (an allowed genome of a different length whose reads look almost the same), where the two genomes differ already in how often each letter occurs, and where every cheap contest on the menu fails. The menu's contests for this case all look at one thing per read: a weighted count of its letters. The audit suggested proving that the whole read can never carry much more information than such a count, once one allows for how much the letter balance drifts along the genome (the "spread"). Three findings.

1. **That inequality is false in general.** There is an explicit family of genomes (a long run of `A` with one tight cluster of `m` letters `C`, against the same with one more `A`) that are genuine near-twins, have the required lengths and different letter counts, and where the whole read carries about `54^m / (200 m^2)` times more information than any test that looks only at the letter counts of each read. The reason: a few `C`s at fixed distances stand out to a test that knows the pattern, but are lost in the noise of a plain count. So no proof can rely only on "near-twin plus different letter counts". However, these pairs have almost no drift, and they are already settled by the other, already-proved certificate (the one based on the general lower bound on the number of reads). The inequality is only needed when the drift is huge, and there it remains open.
2. **Drift forces the extra material to be everywhere.** A general fact, true for any two genomes of different lengths: in the longer genome every kind of read is diluted by the length ratio, unless the windows that the longer genome gains produce that kind of read. So for a near-twin, every kind of read that is not extremely rare must be produced, in proportion, by the gained windows. Applied to the letter count, this says: if the letter balance of the genome drifts a lot (as it must in the open case), then the gained windows must have letter balances at every level of the drift, spaced no more than a few times `sqrt(L log B)` apart. Concretely, in the open case the longer genome must gain windows at **at least 70 to 155 distinct letter-balance levels, depending on `B`** (for genome sizes up to `10^100` and `10^20`; repair R-SG-5). In particular, the open case cannot come from adding copies of a short repeat at fewer than about 70 places, which is how every known near-twin of this kind arises.
3. **A better count contest.** Comparing the exact likelihood of the weighted count (instead of only its average) is never worse than half the current contest and is much better when the drift is concentrated on a few levels; it is cheap enough for the simple two-letter scores of the menu (for the main score, whose entries can be large, the cost is open; repair R-SG-7). But by finding 1 it cannot close the open case on its own.

What stays open: a near-twin pair whose letter balance drifts enormously, whose longer genome gains material at at least 70 to 155 distinct drift levels (depending on `B`; repair R-SG-5), all of it hidden from the reads, and for which no letter-count contest is certified. None is known.

## 1. Setting, and the `k = 1` case

As in [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) §1 and [near-twin-residual-506.md](near-twin-residual-506.md) §1: circular words over `{A, C, G, T}`; `C_506(L)`; truths in `C_B`; `lambda = 14/15`; `K = lambda I + (1 - lambda) Pi`; promise `n >= C N*`, `C = 3 x 10^14`; near-twin `D_B(q_S, q_g) < kappa L/B^3`, `kappa = 18.08/(C c_B) in (3.162, 3.164) x 10^-9`; `Gamma = D_B lcm^2`; `g0 = gcd(h, h')`, `a = h/g0`, `b = h'/g0`; `k` the first differing level; `J` Lemma J's greedy set, `m = |J|`, `N = L - k + 1`, `nu = |Sel|`, `c = min(m, ceil((d+1)/m))`; `W`, `beta_T(f) = Var_T(W)/(nu Phi)`, `beta = max(beta_S, beta_g)`, `Phi = ||f||^2`; `e(f)` the certified exponent of Lemma 3.3. `v5 = 45472/855` is the one-coordinate chi-square of the channel. Write `r(y) = K(y|C)/K(y|A)` and, for `y ~ K(.|A)`,

```
M2 = E r^2 = 1 + v5 = 46327/855 = 54.1836...,     M3 = E r^3 = (1/3249 + 185195)/60 = 3086.58...
```

The residual (Theorem R of near-twin-residual): `g0 < sqrt(L/5.5 x 10^8)`, `k <= g0`, and (R3) forces `beta(f_*) > 2.09 x 10^7 g0^2` (from the `B^4` form of Corollary A). When `L < 2.2 x 10^9`, `g0 = 1` and `k = 1`.

**Lemma K1 (the `k = 1` menu is a menu of letter counts).** [proved] Let `k(S, g) = 1`. Then `J = {L}`, `m = 1`, `d = 0`, `N = nu = L`, `c = 1`, `D_J = D_1 := p_S^{(1)} - p_g^{(1)}` (letter frequencies), `f_* = lcm D_1 = b c_S^{(1)} - a c_g^{(1)}` is a non-zero integer vector with zero sum, `W(X) = <f_*, comp(X)>` (`comp` the letter-count vector of a window) and `beta_T = Var_T <f_*, comp X> / (L Phi)`. Every menu item `f` of `TOUR5_B` (`f_*` and `e_v - e_{v+sigma}`) scores a read by `F(Y) = <f, comp(Y)>`, and

```
e(f) <= L lambda^2 <f, D_1>^2 / (8 E_T f(Y_1)^2)     for T in {S, g},
```

where `Y_1` is the read letter at a uniformly random genome position (law `K p_T^{(1)}`).

*Proof.* Lemma GJ with `k = 1`; Lemma DV at level 1 (the same one-line computation on letter counts). In Lemma 3.3, `Delta = L lambda |<f, D_1>|`, `sigma_T^2 >= c m nu E_T f(Y_J)^2 = L E_T f(Y_1)^2` and `8 sigma_T^2 + (4/3) R Delta >= 8 sigma_T^2`. ∎

## 2. The target inequality fails for near-twins with small spread

**Definition (cluster family).** For `m >= 1` let `P_m = {2^j - 1 : 0 <= j < m}` (a Sidon set: all differences distinct; span `s_m = 2^{m-1} - 1`) and, for `h >= 2^{m-1} + L`, let `X_{m,h}` be the circular word of length `h` with `C` at the positions `P_m` and `A` elsewhere (a run of `R = h - 2^{m-1} >= L` letters `A`). The pair is `S = X_{m,h}`, `g = X_{m,h+1}`. Write `n_d = 2^{m-1} + L - 1` (the number of cyclic `L`-windows of `S` that contain a `C`), `a = 1 - n_d/h`, `b = n_d/h`, `w = 1/(h+1)`, `q_A = K^{(x)L} delta_{A^L}`, `Q` the read law of the `n_d` windows with a `C`, `chi = chi^2(Q || q_A)`, `T3 = E_{q_A} (Q/q_A)^3`.

*Notation (repair R-SG-8).* In this section, and wherever the cluster family appears below, `m` is the **cluster size** (the number of `C`s), not Lemma J's `|J|`. For these pairs `k = 1`, so `|J| = 1` by Lemma K1, and the target inequality of near-twin-residual §3 is the one with constant `c_1`: `(1 + beta(f_*)) Gamma <= c_1 C N Phi(f_*)`.

**Proposition C1 (membership and structure).** [proved] Let `L >= 2^{m-1} + 1`.

1. `X_{m,h} in C_506(L)` for every `h >= 2^{m-1} + L`.
2. `c_g = c_S + delta_{A^L}`; hence `q_g = (h q_S + q_A)/(h + 1)` and `q_S = a q_A + b Q`.
3. `gcd(h, h+1) = 1`; `D_1 = m (e_C - e_A)/lcm` with `lcm = h(h+1)`, so `k = 1`, `f_* = m(e_C - e_A)`, `Phi = 2m^2`.
4. `beta(f_*) <= 2 m^2 n_d/(h L)`.

*Proof.* (1) Let `V = (P_m + o) cap [0, L-1)` be the `C`-positions of an `(L-1)`-window. If `|V| >= 2`, a difference of two elements of `V` is `p_j - p_i` for a unique pair (Sidon), so `o` is determined. If `V = {p_j + o}`, then `j in {0, m-1}`: for `0 < j < m - 1` both neighbours are outside, giving `L - 1 < p_{j+1} - p_{j-1} <= s_m < L - 1`. For `j = 0` the visible `C` is at a position `>= L - 2`, for `j = m - 1` at a position `< 2^{m-2} <= L - 2`; the two cases are disjoint and each determines `o`. So every `(L-1)`-window containing a `C` occurs exactly once (the run has length `R >= L`, so no window sees the cluster twice). In the order-`(L-1)` de Bruijn multigraph these windows are vertices of in- and out-degree 1 on a single path from `A^{L-1}` back to `A^{L-1}`, and `A^{L-1}` carries `R - L + 1` loops. An Eulerian circuit traverses the path once and all loops at its one visit to `A^{L-1}`; so the fibre is one rotation class. A window with one occurrence makes `X_{m,h}` primitive. (2) Inserting an `A` into a run of `A`s of length `R >= L - 1` leaves the windows that contain a `C` unchanged and adds one window `A^L`. (3) `c_S^{(1)} = (h - m) e_A + m e_C`, `c_g^{(1)} = c_S^{(1)} + e_A`; `(h+1) c_S^{(1)} - h c_g^{(1)} = m(e_C - e_A)`. (4) `W = m(2 #C - L)`, `Var_T W <= 4m^2 E_T[#C^2] <= 4 m^4 n_d/|T|`, divided by `L Phi = 2 m^2 L`. ∎

**Proposition C2 (gain bounds).** [proved]

1. `chi = n_d^{-2} sum_{x, x'} M2^{|C(x) cap C(x')|} - 1`, where `C(x)` is the set of `C`-positions of the window `x`; and
   `(L - s_m)(M2^m - 1)/n_d^2 <= chi <= (M2^m - 1)/n_d + v5 L m^2/n_d^2`; `T3 <= M3^m`.
2. `D_B(q_S, q_g) <= b^2 chi / (2 a (h+1)^2)`.
3. `Gamma >= n_d^2 chi^2 / (c_w (chi + b T3))`, `c_w = 2(1 + sqrt(1 + w/a))^2`; hence with `theta = b M3^m n_d^2/((L - s_m)(M2^m - 1))`, `Gamma >= (L - s_m)(M2^m - 1)/(c_w (1 + theta))`.

*Proof.* (1) Under `q_A` the read letters are i.i.d. `K(.|A)`, and `Q/q_A(y) = n_d^{-1} sum_x prod_{i in C(x)} r(y_i)`; `E r = 1`, so `E (Q/q_A)^2 = n_d^{-2} sum_{x,x'} M2^{|C(x) cap C(x')|}`. Lower bound: every term is at least 1, and the `L - s_m` windows containing the whole cluster give `M2^m`. Upper bound: for different windows `|C(x) cap C(x')| <= 1` (Sidon), so the off-diagonal excess is `(M2 - 1)` times the number of coincidences, at most `sum_i deg_i^2 <= L m^2`; the diagonal excess is at most `n_d (M2^m - 1)`. `T3` is a sum of products `prod_i M_{k_i}` with `sum_i k_i <= 3m` and `M_k^{1/k}` non-decreasing (`M_1 = 1`, `M2^3 <= M3^2`), so each product is at most `M3^m`. (2) `D_B <= KL(q_g||q_S)/2 <= chi^2(q_g||q_S)/2` (Jensen; `KL <= ln(1 + chi^2)`); `q_g - q_S = w b (q_A - Q)` and `q_S >= a q_A`, so `chi^2(q_g||q_S) <= w^2 b^2 chi/a`. (3) `H^2(q_S, q_g) = (1/2) sum (q_g - q_S)^2/(sqrt q_g + sqrt q_S)^2` with `q_g - q_S = w(q_A - q_S)` and `q_g <= q_S (1 + w/a)`, so `D_B >= H^2 >= w^2 chi^2(q_A||q_S)/c_w`. Hammersley–Chapman–Robbins with the test function `R = Q/q_A`: `E_{q_A} R = 1`, `E_{q_S} R = 1 + b chi`, `Var_{q_S} R = chi + b(T3 - 1 - 3chi) - b^2 chi^2 <= chi + b T3`, so `chi^2(q_A||q_S) >= b^2 chi^2/(chi + b T3)`. Multiply by `lcm^2 w^2 = h^2`. ∎

**Proposition C4 (letter-count tests lose a factor `~ M2^m/(4 v5 m^2)`).** [proved] For any test that looks only at the letter-count vector of each read, possibly through a randomised function of it (every item of the `k = 1` menu, the one-marginal item on `J = {L}` included, the law-of-`F` item of §5, the exact likelihood ratio of the whole count vector), the exponent is at most `2 D_B^comp`, where `D_B^comp` is the Bhattacharyya distance between the laws of the count vector under `S` and `g`, and

```
Gamma^comp := D_B^comp lcm^2 <= n_d^2 v5 m^2 exp(M2 m^2/L) / (2 a L).
```

*Proof.* A test on i.i.d. count vectors has error sum at least `(1/2) BC_comp^{2n}` (Le Cam, as in Lemma LC), so its exponent is at most `2 D_B^comp`. As in C2(2), `D_B^comp <= w^2 b^2 chi^2(comp Q || comp q_A)/(2a)`. The count law of `Q` equals that of `Qbar`, the average of `Q` over permutations of read positions (`q_A` is exchangeable), so by data processing `chi^2(comp Q||comp q_A) <= chi^2(Qbar||q_A) = n_d^{-2} sum_{x,x'} E M2^{|R_x cap R'_{x'}|} - 1` with `R_x`, `R'_{x'}` independent uniform subsets of `[L]` of sizes `|C(x)|, |C(x')| <= m`. With `P(|R cap R'| >= i) <= (j j'/L)^i/i!`, `E M2^{|R cap R'|} - 1 <= (M2 - 1)(jj'/L) e^{M2 jj'/L}`. (Repair R-SG-2.) The one-marginal item on `J = {L}` scores the letter `Y_L`, which is not a function of `comp(Y)`; but under either truth the law of `Y_L` is the law of a uniformly chosen letter of the read (both are `K p_T^{(1)}`), so per read the item has the same law as a randomised function of `comp(Y)` (draw one letter uniformly from the read's letter counts), and data processing still bounds its exponent by `2 D_B^comp`. ∎

**Theorem C3 (no-go for the target).** [proved] For every constant `K` there are near-twin pairs `S, g in C_B` with `gcd = 1` and `k = 1`, both in `C_506(L)`, satisfying (R1) and (R2), with `(1 + beta(f_*)) Gamma/(N Phi) > K`. Explicitly, let `L >= max(2^{m-1} + 1, 2 s_m)`, `B = h + 1` and

```
h >= max( 2 n_d,  (4 M2^m + 2 v5 m^2)/kappa,  100 n_d^3 M3^m / ((L - s_m)(M2^m - 1)),  1000 ).
```

Then `g` is a near-twin of `S` (and conversely); (R2) holds when `L >= 5.6 x 10^8`; (R1) holds when moreover `(L - s_m)(M2^m - 1) > 8.1 G0` (for example `m >= 3`); and

```
(1 + beta) Gamma/(N Phi) >= Gamma/(2 m^2 L) >= (M2^m - 1)/(32.4 m^2)    (1.53 x 10^12 at m = 9),
Gamma / Gamma^comp >= 2 a L (L - s_m)(M2^m - 1) / (c_w (1 + theta) n_d^2 v5 m^2 e^{M2 m^2/L})  ->  (M2^m - 1)/(4 v5 m^2).
```

*Proof.* Near-twin: by C2(1)–(2), `D_B <= (n_d(M2^m - 1) + v5 L m^2)/(2 a h^2 (h+1)^2)`; with `a >= 1/2`, `n_d <= 2L` and `h + 1 <= 2h` this is below `kappa L/(h+1)^3` once `h >= (4 M2^m + 2 v5 m^2)/kappa`. Both words lie in `C_B` with different lengths. (R2): `L lcm^2/B^4 = L (h/(h+1))^2 > 5.54 x 10^8` for `L >= 5.6 x 10^8`. (R1): `Gamma >= (L - s_m)(M2^m - 1)/(8.01 x 1.01)` by C2(3). The ratio: C1(3)–(4), C2(3) with `theta <= 0.01`, `c_w <= 2(2 + 1/h)^2 <= 8.01`, `(L - s_m)/L >= 1/2`. The last line is C2(3) over C4. ∎

**Instance.** [proved, exact rational arithmetic in verifier [E]] `L = 10^9`, `h = 10^50`, `B = h + 1`: for `m = 9, 10, 12` the pair is a near-twin, (R1) and (R2) hold, and `(1 + beta)Gamma/(N Phi) >= 3.1 x 10^12, 1.36 x 10^14, 2.77 x 10^17`; for `m = 10, 12` additionally `C e(f) lcm^2/(4 Gamma) < 1` for every menu item (Lemma K1 with `max_f <f, e_C - e_A>^2/E_A f(Y)^2 = 30`), so Lemma LC alone certifies no menu item and Theorem G fails; and `Gamma/Gamma^comp >= 1.0 x 10^13, 2.09 x 10^16`. (Repair R-SG-3: these are rounded down from the exact bounds `3.106 x 10^12`, `1.363 x 10^14`, `2.7793 x 10^17`, `1.025 x 10^13`, `2.090 x 10^16`, and verifier [E] asserts them as lower bounds; the earlier `1.4 x 10^14`, `2.8 x 10^17`, `2.1 x 10^16` were rounded up. The review's suggested `2.78 x 10^17` is also slightly above the exact bound, so `2.77 x 10^17` is written.)

**These pairs are not in the residual.** [proved] `beta(f_*) <= 2 m^2 n_d/(hL)` is tiny, so Corollary A's `B^4` form, `(1 + beta)(L/N)(lcm/B^2)^2 = (1 + beta)(h/(h+1))^2 <= 2.1 x 10^7`, certifies `f_*`. So the cluster pairs are resolved by `TOUR5_B` (through `X5(2)`'s lower bound on `N*`), but **not** through the two-point route that the target inequality was meant to supply.

*Consequences.* [proved] (i) No inequality `(1 + beta)Gamma <= c N Phi` with an absolute `c` holds for all near-twins with different letter compositions; a proof of R-NR-2's target must use `beta(f_*) > 2.09 x 10^7 g0^2` (or another residual condition) essentially. (ii) No letter-count contest, with any score and any rule, is within an absolute factor of the full read on all such near-twins. [judgement] The mechanism (masked clustered defects: a few letters at fixed relative positions, invisible to a count and visible to a pattern-matched score) is not tied to small spread; if a residual pair exists, it may well carry such defects, and then no `k = 1` menu item would be certified.

[numerical] At `L = 9`, `h ~ 10^12` (exact laws over the `3^9` letter types, verifier [D]): `Gamma = 59.8, 3.07 x 10^3, 1.21 x 10^5, 2.26 x 10^6` for `m = 1..4`, against a best menu exponent `e lcm^2 = 29.4, 118, 265, 470` (excess `2.0, 26, 457, 4797`). Chi-squares at `L = 12, 24, 48` (verifier [I]; the count-law values in floating point, repair R-SG-9) show the full-read `chi` growing like `M2^m` while the count-law chi-square stays small (`L = 48`: `1.1, 59.6, 2761, 1.17 x 10^5` against `1.1, 6.6, 34.0, 177`).

## 3. The dilution lemma (any two genomes of different lengths)

**Lemma DL.** [proved] Let `S, g` be circular words with `|S| = h < h' = |g|`, `Delta h = h' - h`, and let `E+ = (c_g - c_S)_+` be the multiset of windows **gained** by the longer word. For a set `A` of reads write `K E+(A) = sum_x E+(x) Pr(Y in A | x)`. Then for every `A`:

1. `q_g(A) <= (h/h') q_S(A) + K E+(A)/h'`;
2. `q_S(A) <= max( 2 K E+(A)/Delta h ,  32 h'^2 D_B(q_S, q_g)/Delta h^2 )`.

For a near-twin (`h' <= B`): `q_S(A) <= 2 K E+(A)/Delta h + 32 kappa L/(Delta h^2 B)`.

*Proof.* (1) `c_g = c_S + E+ - E-` with `E- >= 0`, and `K c_S(A) = h q_S(A)`. (2) Coarsening to `{A, A^c}` can only increase the Bhattacharyya coefficient, so `(sqrt(q_S(A)) - sqrt(q_g(A)))^2 <= 2 H^2 <= 2 D_B`. Let `x = q_S(A)`. If `x >= 2 K E+(A)/Delta h`, then by (1) `q_g(A) <= x (1 - Delta h/(2h'))`, so `sqrt x - sqrt(q_g(A)) >= sqrt x · Delta h/(4h')` and `x <= 32 h'^2 D_B/Delta h^2`. ∎

In words: lengthening a genome dilutes every kind of read by `h/h'`, except reads that the gained windows produce; for a near-twin, the gained windows must produce at least `Delta h/2` times the probability of every kind of read that is not rarer than about `32 kappa L/B`. The lemma needs no class membership, no `gcd` condition and no structure.

## 4. Drift needs gained windows at every level

**Lemma PC (paths with bounded steps).** [proved] Let `(W_u)_{u in Z_n}` be real with `|W_{u+1} - W_u| <= D` cyclically, `Z` finite non-empty, `delta > 0`, and let `I_1, I_2, ...` be the components of `[min W, max W]` minus the union of the open intervals `(z - delta, z + delta)`, `z in Z`. Then `#{u : dist(W_u, Z) >= delta} >= 2 sum_c (|I_c|/D - 1)_+`.

*Proof.* Split the cycle into the arc from a minimum to a maximum and the arc back. On the first arc, for `I_c = [alpha, beta']`, let `j` be the first index with `W_j >= beta'` and `i` the last index before `j` with `W_i <= alpha`; the `j - i - 1 >= (beta' - alpha)/D - 1` indices strictly between have values in `I_c`. Likewise on the second arc. The counted sets are disjoint across arcs and components. ∎

**Theorem DN (dilution net).** [proved] Let `S, g` be circular words with `h = |S| < h' = |g|` and `D_B = D_B(q_S, q_g)`. Let `f` be an integer pure-top function on a set `J` of `m` read positions, `Sel` every `m`-th allowed shift, `F`, `W` as in Lemma 3.3, `D = max f - min f`, and `Z = {W(x) : x gained}`. Put `eta = 1/(4 h h')`,

```
delta = (2 c D / lambda^m) sqrt(L ln(8 h h')/2),      M = (1 - eta)^{-1} ( max(1/2, 32 h h'^2 D_B/Delta h^2) + 1/(4h) ).
```

For `T in {S, g}` and every orbit `O` of `u -> u + m` on `Z_{|T|}`, every component of `[min_O W(T_u), max_O W(T_u)]` minus `Z + (-delta, delta)` has length at most `D(1 + M/2)`. If `m = 1`, or `gcd(m, |T|) = 1`, there is one orbit and

```
|Z| >= ( 2 sqrt(beta_T nu Phi) - D(1 + M/2) ) / ( 2 delta + D(1 + M/2) ).
```

*Proof.* Given a window `X`, the read letters are independent and each changes `F` by at most `c D`, so (McDiarmid) `Pr(|F - lambda^m W(X)| >= t | X) <= 2 exp(-2t^2/(L c^2 D^2)) = eta` at `t = cD sqrt(L ln(8hh')/2)`; `E[F|X] = lambda^m W(X)` is Lemma 3.1. Let `A = {y : |F(y) - lambda^m z| > t for all z in Z}`. A gained window lands in `A` with probability at most `eta`, so `K E+(A) <= eta h'` and Lemma DL(2) gives `q_S(A) <= max(1/(2h), 32 h'^2 D_B/Delta h^2)`; Lemma DL(1) gives `q_g(A) <= (h/h') q_S(A) + eta`. A window `T_u` with `dist(W(T_u), Z) >= delta = 2t/lambda^m` lands in `A` with probability at least `1 - eta`. So at most `M` windows of `T` are at distance `>= delta` from `Z`. Shifting a window by `m` changes `W` by at most `D` (one selected term enters, one leaves), so Lemma PC on each orbit gives the component bound. With one orbit the range is at least `2 sqrt(Var_T W)` (Popoviciu), the union of the `|Z|` tubes has length at most `2 delta |Z|`, and there are at most `|Z| + 1` components. ∎

**Corollary DN1 (the `k = 1` residual).** [proved] Let `g` be a near-twin of `S` in the residual with `k = 1` (every residual pair when `L < 2.2 x 10^9`). Then the longer of the two words gains windows with at least

```
|Z| >= ( sqrt(2.09 x 10^7 L) - (1 + M/2) ) / ( (2/lambda) sqrt(2 L ln(8 h h')) + 1 + M/2 ),    M <= 1.0001 max(1/2, 32 kappa L) + 1/h
```

distinct letter-balance levels `<f_*, comp x>`, spread over the whole range of `<f_*, comp X>` along each genome with gaps of at most `2 delta + D(1 + M/2)`. Numerically (`beta = 2.09 x 10^7`; [numerical], a log grid of 2001 values of `L` in verifier [E]): `|Z| >= 155, 127, 70` for `h, h' <= B = 10^20, 10^30, 10^100` and `L <= 2.2 x 10^9`, and `|Z| >= 152, 125, 69` for all `L` in `[5.5 x 10^8, 10^14]`; the bound stays non-trivial up to `L ~ 10^21`. (Repair R-SG-9: the audit checker's [K] confirms these counts with a rigorous bracket, 40000 log-spaced points with the worst ends paired: `|Z| >= 155.4 / 127.4 / 70.1` for `L <= 2.2 x 10^9` and `>= 152.8 / 125.6 / 69.6` on `[5.5 x 10^8, 10^14]`.)

*Proof.* Theorem DN with `m = c = 1`, `nu = L`, `f = f_*`, `D <= 2||f_*||_inf <= 2 sqrt(Phi)`, `beta = max(beta_S, beta_g) > 2.09 x 10^7` (Theorem R(3)), `Delta h >= 1`, `h, h' <= B` and `D_B < kappa L/B^3`. ∎

For general `k <= g0` (`m <= k`, `c <= m`, `nu >= N/m`) the same computation gives `|Z| >= (sqrt(beta_T nu) - u)/((2c/lambda^m) sqrt(2 L ln(8hh')) + u)`, `u = 1 + M/2`, whenever `gcd(m, |T|) = 1` for the genome `T` carrying the spread; up to the additive `u` terms this is about `lambda^m sqrt(beta/m)/(2c sqrt(2 ln(8hh')))`, and with `beta > 2.09 x 10^7 g0^2` and `c <= m <= g0` about `lambda^m 4572/(2 sqrt(2 m ln(8hh')))`. [proved; the coprimality gives a single orbit]

**Corollary DN2 (seamless tandem insertions).** [proved] Suppose `g` arises from `S` by inserting `a_i >= 1` copies of a primitive unit `u_i` (length `P_i`) into a stretch `u_i^{r_i}` with `r_i P_i >= L - 1`, at `r` disjoint sites. Then `c_g = c_S + sum_i a_i c_{U_i}` (`c_{U_i}` the `P_i` cyclic `L`-windows of `u_i`), the gained windows of site `i` have `W`-levels in an interval of length at most `min(P_i - 1, L) D` (for `m = 1`), and for a `k = 1` residual pair

```
r >= ( sqrt(2.09 x 10^7 L) - (1 + M/2) ) / ( (2/lambda) sqrt(2 L ln(8hh')) + min(P_max - 1, L) + 1 + M/2 ).
```

So with units of length `P_max <= sqrt(L)` a residual pair needs at least about 70–150 insertion sites; a single site needs a unit longer than about `4500 sqrt(L)` letters (a long repeat unit whose own letter balance drifts).

*Proof.* Window identity: windows starting in the rest of the word, or within `L - 1` of the end of the stretch, are the same for every number of copies; the starts deep inside the stretch are phase windows of `u_i^infinity`, `a_i P_i` more of them, `a_i` per phase (verifier [G]). The level interval: `W` of the phase-`j` window is `floor(L/P_i) sum_u f + ` a sum over fewer than `P_i` (and at most `L`) letters. Then cover the range as in Theorem DN with one interval of length `2 delta + V_i` per site. ∎

[judgement; repair R-SG-10] This covers every known source of `gcd = 1` near-twins (the one-`C` pairs and the cluster family of §2 are single-site insertions of the unit `A`; for them `beta` is tiny, consistent with DN2).

## 5. A law-of-`F` contest for the menu

For a `k = 1` score `f`, the law of `F = <f, comp Y>` under `T` is the explicit mixture over the windows of `T` of convolutions of `|x|_a` copies of the law of `f(K(.|a))`, `a in Sigma`.

**Proposition LF.** [proved]

1. The likelihood-ratio contest on `F` (`S` beats `g` iff `sum_r ln(P_S^F(F_r)/P_g^F(F_r)) > 0`, log-ratios rounded as in Lemma R) fails with probability at most `e^{1/2} exp(-n_2 D_B(P_S^F, P_g^F))` under either truth.
2. `D_B(P_S^F, P_g^F) >= e(f)/2`: the item never loses more than a factor 2 in exponent against Lemma 3.3's contest with the same `f`.

*Proof.* (1) Bhattacharyya–Chernoff on the i.i.d. values `F_r`, with the rounding slack `e^{1/2}` as in Theorem M's proof. (2) Lemma 3.3's contest is a test on `F` alone with both errors at most `exp(-n e(f))` for every `n`; Le Cam on the laws of `F` gives an error sum of at least `(1/2) BC_F^{2n}`; let `n -> infinity`. ∎

[judgement] Cost: per pair, `O(h L^2 D)` operations for the two laws (one convolution per window composition) plus rounding as in Lemma R, inside Guard M's `K_M k B^4 <= nL` for product contrasts (`D = 2`); per read `O(L)` plus a table lookup. For `f_*` with large entries the cost is open (repair R-SG-7). [numerical] On the cluster family at `L = 9`, for `f = e_C - e_A` (repair R-SG-7), `D_B^F lcm^2 = 49.6, 669, 9352, 5.67 x 10^4` for `m = 1..4`, far above the linear exponents (29.4 to 470), because at `L = 9` a read has few noise `C`s; Proposition C4 shows this advantage disappears for long reads (`Gamma^comp = O(m^2 L)`). Verifier [H]: `e(f) <= 2 D_B^F` on 257 (pair, score) cases, largest ratio `e/(2 D_B^F) = 0.219`.

So the item helps against drift concentrated on a few levels (where a linear score sees only the mean shift and the full count law sees the weights) but not against masked clustered defects. [judgement] The natural further item for the latter is a **defect-pattern score**: the aggregated product likelihood ratio `prod_{j in J'} r(Y_{j+s})` over a position set `J'` beyond Lemma J's `J`. On the cluster family with `J' = P_m` its signal-to-noise ratio is of the order of the full `Gamma` (both `~ L M2^m/lcm^2`); Lemma 3.3 applies to it with exact tables. Choosing `J'` per pair in `poly(B)` time is the open algorithmic question (it is a form of Question Q\*).

## 6. What is open

[judgement] Whether the residual is empty. A `k = 1` residual pair must have (Theorem R) coprime-like lengths and `beta(f_*) > 2.09 x 10^7`, (Corollary DN1) gained windows at at least 70 to 155 distinct letter-balance levels, depending on `B`, spread along the whole drift (repair R-SG-5), and (Lemma DL, applied to richer read statistics) gained windows that produce, in proportion, every kind of read of the shorter genome; and (Lemmas MH and DV with `g0 = 1`; repair R-SG-6) every window carries a non-zero `D`. The most plausible candidate is a "staircase": many tandem regions at slowly drifting compositions, joined by transitions hidden from the reads, with one extra unit in each of at least about 70 regions (Corollary DN2; repair R-SG-5). If one exists and also carries masked clustered defects (§2), then the target inequality fails for it and no `k = 1` menu item, nor the law-of-`F` item, is certified; defect-pattern scores would be needed. No such pair is known, and it is not clear that the transitions can be hidden while the lengths stay coprime and the words stay in `C_506(L)`.

## 7. Verifier

[verify_506_spread_gain.py](verify_506_spread_gain.py) (standard library, `python3 -I`, about 1 s) prints `OK: 12501 checks passed` (12481 before repair R-SG-9):

* **[A]** brute-force fibres over `{A, C}` for 84 cluster words (`m <= 3`, `L <= 6`, `h <= 13`) and a negative control; the uniqueness of `C`-containing `(L-1)`-windows (Lemma C1's condition) and the window identity `c_g = c_S + delta_{A^L}`, `f_*`, `Phi = 2m^2` on 264 cases with `m <= 8`.
* **[B]** exact `Fraction` read laws on four tiny members: the mixture identity, `chi` by the offset formula against the direct sum, `T3 <= M3^m`, `M2 = 1 + v5`, `M2^3 <= M3^2`.
* **[C]** with `h` analytic (law of the read's letter types under `q_A`, `L = 7, 9`, `m <= 4`, `h` up to `10^12`): `chi` against the exact value and its two closed-form bounds; `D_B` against C2(2); `H^2`, `chi^2(q_A||q_S)` and `Gamma` against C2(3) and its closed form; the spread bound C1(4).
* **[D]** Lemma K1's ceiling and the constant `3.267 L m^2/((1 - m/h) lcm^2)` against the exact certified exponents of Lemma 3.3 for every menu item (42 items); the excess table of §2.
* **[E]** Theorem C3's instance in exact rationals with a rigorous `kappa` bracket: near-twin, (R1), (R2), the `B^4` form, the failure of the Lemma LC route, the ratios, `Gamma/Gamma^comp`; Theorem C3's hypotheses on `L` and `h` and the instance's rounded values as lower bounds (repairs R-SG-3, R-SG-9); Corollary DN1's level counts on a log grid of `L` in floating point (not rigorous; the audit checker's [K] gives a rigorous bracket, repair R-SG-9).
* **[F]** Lemma DL(1), the two-point Hellinger step and DL(2) on 2156 (pair, event) cases (cluster pairs, tandem insertions and random pairs; random events, threshold events of `F`, and the far-from-`Z` events of Theorem DN); Lemma PC on 3000 random bounded-step cycles.
* **[G]** the tandem window identity `c_g = c_S + a c_U` and `c_S >= floor((rP - L + 1)/P) c_U` on 600 random insertions.
* **[H]** Proposition LF(2) on 257 (pair, score) cases.
* **[I]** Proposition C4's chain `chi^2(count laws) <= chi^2(Qbar||q_A) <= v5 m^2 e^{M2 m^2/L}/L` at `L = 12, 24, 48` (`chi^2(Qbar||q_A)` by exact hypergeometric sums; the count-law chi-squares in floating point, repair R-SG-9).

`python3 -I verify_506_spread_gain.py --mutate` replaces four claims by false variants (window identity with `2 delta_{A^L}`; `Gamma` lower bound times 20; Lemma DL without its `D_B` term; `e(f) <= D_B^F/4`) and fails 998 checks (264, 28, 626, 80 by section), exit status 1. Not covered: Theorem DN and Corollaries DN1–DN2 beyond their ingredients (DL, PC, the window identity) and the stated arithmetic (the audit checker [verify_506_spread_gain_audit.py](verify_506_spread_gain_audit.py) checks Theorem DN's chain in its [N] and multi-site DN2 in its [T]; repair R-SG-9); McDiarmid and Le Cam are standard; Proposition LF's cost.

## Ledger

**Question:** for residual near-twins of `TOUR5_B` with `gcd = 1` and `k = 1` (different letter compositions), prove `(1 + beta(f_*)) Gamma <= c_m N Phi(f_*)` (R-NR-2), or enlarge the menu so that some certificate succeeds; then extend to general `k`, `m`.

**Result:** (1) **The target is false without the spread condition** (Theorem C3): the cluster family `A^{h - m}` with `C` at `{2^j - 1}` against the same with one more `A` consists of members of `C_506(L)` that are near-twins with `gcd = 1`, `k = 1`, (R1) and (R2), with `(1 + beta)Gamma/(N Phi) >= (M2^m - 1)/(32.4 m^2)` (`M2 = 54.18`) and every letter-count test losing a factor `~ M2^m/(4 v5 m^2)` (Proposition C4); at the instance `L = 10^9`, `h = 10^50`, Lemma LC alone certifies no menu item for `m = 10, 12`. They are resolved by Corollary A's `B^4` form (`beta ~ 0`), so they are not residual; but any proof of the target must use `beta > 2.09 x 10^7 g0^2`. (2) **Dilution lemma** (any two words of different lengths): `q_S(A) <= 2 K E+(A)/Delta h + 32 h'^2 D_B/Delta h^2` for every read event `A`. (3) **Dilution net** (Theorem DN, Corollaries DN1–DN2): in the `k = 1` residual the gained windows have at least 70–155 distinct letter-balance levels, depending on `B`, covering the whole drift (for `B <= 10^100` to `10^20`; repair R-SG-5), so the pair cannot come from short-repeat insertions at fewer than about 70 sites, nor from one insertion of a unit shorter than `4500 sqrt(L)`; an analogue holds for general `k` when the spread-carrying length is coprime to `m`. (4) **Law-of-`F` item** (Proposition LF): exact likelihood ratio of the aggregated score, never worse than half Lemma 3.3's exponent; it does not help against masked clustered defects. (5) The audit corrects `c_m` of near-twin-residual §3 to `lambda^{2m}/(288 m (1 + m^2))` (repair R-SG-1; the printed denominator `399.3 m (1 + m^2)` was twice the sharp one). Whether the residual is empty remains **open**.

**Epistemic class:** [proved]: Lemma K1, Propositions C1, C2, C4, Theorem C3 and its instance, Lemmas DL and PC, Theorem DN, Corollaries DN1–DN2 (formulas), Proposition LF(1)–(2). [numerical]: the excess tables (`L = 9`), chi-square tables (`L <= 48`), and DN1's level counts over a range of `L` (grid; confirmed by the audit's rigorous bracket). [judgement]: the cost of the law-of-`F` item, the defect-pattern score, the staircase candidate, the remark that masked clustered defects may occur in residual pairs, failed approach (d), the coverage remark after DN2. Independently audited (PASS with repairs R-SG-1..R-SG-10; audit checker `OK: 146245`). Not Lean-checked.

**Evidence:** the proofs above; the verifier (12501 checks; `--mutate` fails 998, exit 1); the audit checker [verify_506_spread_gain_audit.py](verify_506_spread_gain_audit.py) (`OK: 146245 independent audit checks passed`; `--mutate` fails 159, exit 1).

**Failed approaches:** (a) an upper bound on `Gamma` by the variance of window compositions (chi-square of mixtures of product laws): false, by Theorem C3 (clustered defects); (b) a single-site incompatibility "seamless insertion forces small spread": true but subsumed by Theorem DN, and it does not exclude long drifting repeat units; (c) contradicting near-twin-ness by integrality of the level counts `h' N_S(I) - h N_g(I)` alone: the integers can all be small (the matching is possible in principle), so structure beyond integrality is needed; (d) [judgement; repair R-SG-4] three-region "collinear" models where weights change but the composition does not: sharp region junctions are count-1 windows with a non-cancelling `D`; Lemma DL suggests that this is incompatible with near-twin-ness only for junction windows whose reads are far from every gained window's reads, which is not proved here. The incompatibility as first stated is false: the cluster family of §2 has count-1 windows with a non-cancelling `D` and is a near-twin family.

**Recommended next packet:** (a) done: audited (PASS), repairs R-SG-1..R-SG-10 applied; (b) apply Lemma DL to pattern-count statistics (not only letter counts) to show that a residual pair's gained windows must be read-close to every window of the shorter word, and combine with Lemmas MH and DV (`g0 = 1`: `D != 0` on every window; repair R-SG-6) and class membership to rule out hidden transitions, or construct a staircase pair; (c) enlarge the menu with defect-pattern scores (product likelihood ratios on small position sets beyond Lemma J's `J`) and the law-of-`F` item, and prove a certificate for the cluster family via the two-point route as a test case; (d) state Theorem DN for general `m` without the coprimality condition (several orbits).

# Defect-pattern scores for cross-length near-twins: the masked-cluster family is certified through the two-point route, the two-point route is never blocked by information, and the general statement reduces to cheap local certificates (#506, exactly `epsilon = 1/20`)

Status: **research note; independently audited (PASS with repairs R-DP-1..R-DP-10, see [defect-pattern-contest-506-review.md](defect-pattern-contest-506-review.md)); repairs applied; not Lean-checked.** Session 52, 2026-12-24, written against `origin/optimal-noisy` at `9852620` (read-only clone, depth 40). It works on next packet (b)–(c) of [spread-gain-506.md](spread-gain-506.md) and its review ([spread-gain-506-review.md](spread-gain-506-review.md)): enlarge the `TOUR5_B` menu of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) by defect-pattern scores, certify the cluster no-go family through the two-point route (Lemma LC), and try the general statement. No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]; [proved] means proved here from the cited audited lemmas and standard facts named where used.

## Plain-words summary

The open case is a true genome with a near-twin: another allowed genome of a different length whose reads look almost the same. The contest between the two must be decided correctly with the promised number of reads, while spending only about one pass over each read. The previous note found a family of near-twins (a long run of `A` with one tight cluster of `C`s) where every contest that only counts letters loses an enormous factor, because a few `C`s at fixed distances are drowned in the random `C`s produced by sequencing errors. This note adds a new kind of contest and proves four things.

1. **Information is never the obstacle.** It was already known that the exact likelihood contest uses all the information but costs time proportional to the genome length for each read. This note adds that a simple bounded score (the difference of the two read probabilities divided by their sum) keeps at least about one fifth of it, in a form that can be cut into pieces (point 4). With the promise, either would decide every near-twin; the only trouble is speed.
2. **A pattern score fixes the cluster family.** The new score slides the known pattern of the cluster along the read and, at each position, multiplies a weight for each pattern letter: 57 if the read shows `C` there, 1 if it shows `G` or `T`, and 0 if it shows `A` (so a slide stops at the first `A`, which makes the scan cheap). For the cluster family this score keeps at least a quarter of the best possible information (on small exact cases, about all of it: `99%` with three `C`s and reads of 9 letters, against about `0.4–0.5%` for linear count contrasts and at most about `21%` for any count test at these sizes; asymptotically every count test loses the factor of Proposition C4; repair R-DP-5). So these pairs are now settled by the same general argument (the two-point bound) that settles every pair whose whole read is not enormously more informative than the menu, not only by the separate argument that happened to work for them. The cost is about two passes over the read on average, with a hard cap of (cluster size + 1) passes that is almost never reached.
3. **The same works for every "one background" pair.** Whenever the longer genome differs from the shorter one only by extra copies of one background piece (more `A`s in a run of `A`s, or more copies of one repeated unit), the contest of any score is certified as soon as the score is correlated with the likelihood ratio of "defect windows" against the background, and the background dominates its noise. The pattern score is the natural such score.
4. **The general question becomes a local one.** Scores that look at disjoint kinds of reads (for example, reads in different letter-balance bands, which is cheap to compute) add up their information exactly. So to settle every near-twin it would be enough to give, for each band of reads, a cheap score that captures a fixed share of that band's information.

What stays open: the pairs left open before (huge drift of the letter balance, gained material at at least 70 to 155 balance levels) are exactly pairs with many backgrounds at many levels. For them a cheap local score would have to know, inside each band, which repeated unit the read comes from and at which offset. No such pair is known, and none is ruled out. The new contest is not shown to remove any pair from the previously described open class; for the cluster family it provably does not (those pairs were already settled by the other route) (repair R-DP-7). It removes the reason why the two-point route failed on the known hard mechanism.

## 1. Setting and notation

As in [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) §1 and [spread-gain-506.md](spread-gain-506.md) §1: circular words over `{A, C, G, T}`; `C_506(L)`; truths in `C_B`, `B > L`; `lambda = 14/15`, `K = lambda I + (1 - lambda) Pi` (a letter is read correctly with probability `57/60`, as each other letter with probability `1/60`); `q_T` the read law of `T`, `p_T = c_T/|T|` its window law; promise `n >= C N*`, `C = 3 x 10^14`, `n_2 >= (n - 1)/2` reads in the second half; `t = log2(1/delta) >= 3`, `k <= 16` branches; near-twin `D_B(q_S, q_g) < kappa L/B^3`, `kappa in (3.162, 3.164) x 10^-9`; `H^2 = (1/2) sum (sqrt q_S - sqrt q_g)^2`, `D_B = -ln(1 - H^2)`. For a near-twin `H^2 <= D_B < kappa L/B^3 < 10^-3`.

Cluster family (spread-gain §2): `P_m = {2^j - 1 : 0 <= j < m}` (Sidon), `s_m = 2^{m-1} - 1`, `S = X_{m,h}` (`C` at `P_m`, `A` elsewhere, length `h`), `g = X_{m,h+1}`, `n_d = s_m + L` windows containing a `C`, `a = 1 - n_d/h`, `b = n_d/h`, `w = 1/(h + 1)`, `q_S = a q_A + b Q`, `q_g = q_S + w (q_A - q_S)`, `chi = chi^2(Q || q_A)`, `M2 = 46327/855 = 54.1836...`, `v5 = M2 - 1`. Throughout `m` is the **cluster size** (repair R-SG-8 of spread-gain).

Zero-`A` weights (background letter `A`, defect letter `C`): `w(C) = 57`, `w(G) = w(T) = 1`, `w(A) = 0`; equivalently `w = r 1{y != A}` with `r(y) = K(y|C)/K(y|A)`. Their moments [proved, exact arithmetic]:

```
mu  = E[w | A]   = 59/60,        Mt  = E[w | C] = E[w^2 | A] = 3251/60 = 54.1833...,
Mt3 = E[w^2 | C] = 185195/60 = 3086.58...,      Mt/M2 = 1 - 15/2779620 = 1 - 5.3964 x 10^-6.
```

## 2. Information is never the obstacle

**Lemma B (Bernstein contest for any bounded score).** [proved; Lemma 3.3's proof] Let `psi` be any real function of a read with `max psi - min psi <= R`, oriented so that `Delta = E_S psi - E_g psi > 0`, and with `E_S psi`, `E_g psi` known exactly. The contest "`S` wins iff `sum_{r <= n_2} psi(Y_r) > n_2 (E_S psi + E_g psi)/2`" (a tie counts as a failure) fails under either truth with probability at most `exp(-n_2 e(psi))`,

```
e(psi) = min_{T in {S, g}} Delta^2 / (8 sigma_T^2 + (4/3) R Delta),        any sigma_T^2 >= Var_T psi.
```

*Proof.* Lemma 3.3 of the uniform note uses pure-top-ness only to compute the means; Bernstein's inequality is applied to `E_S psi - psi(Y_r) <= R` under `S` and to `psi(Y_r) - E_g psi <= R` under `g`. ∎

**Lemma TP (the two-point certificate threshold).** [proved] Under the promise, a contest with `e(psi) >= rho D_B(q_S, q_g)` and `D_B <= 10^-3` fails with probability at most `delta/(4k)` (for every `t >= 3`, `k <= 16`) as soon as

```
rho >= rho_LC := 36.01 / C        (1.2003 x 10^-13 at C = 3 x 10^14).
```

*Proof.* Lemma LC gives `N* >= (t - 2) ln 2/(2 D_B)`, so `n_2 >= C (t - 2) ln 2/(4 D_B) - 1/2`. Every valid contest has `e <= 2 D_B` (Le Cam, as in Corollary US-spread), so `n_2 e >= rho C (t - 2) ln 2/4 - 0.001`; this is at least `ln(4k/delta) <= t ln 2 + ln 64` when `rho >= 4 (t ln 2 + ln 64 + 0.001)/(C (t - 2) ln 2)`, a decreasing function of `t` whose value at `t = 3` is `36.006/C` (verifier [D], rational arithmetic for `3 <= t < 400`, and monotone). ∎

So a menu item is certified through the two-point route whenever its exponent is at least `1.2 x 10^-13` times the Bhattacharyya distance of the full read laws: any **absolute** constant fraction of `D_B`, if it is at least that, suffices.

**Theorem IT (the triangular score).** [proved] For any two read laws with `H^2 <= 10^-3`, the score `u(y) = (q_S(y) - q_g(y))/(q_S(y) + q_g(y))` has, in Lemma B with `R = 2` and `sigma_T^2 = E_T u^2`,

```
e(u) >= (3/32) Delta_tri >= (3/16) H^2 >= (3/16)(1 - H^2) D_B >= 0.1873 D_B,      Delta_tri = sum (q_S - q_g)^2/(q_S + q_g).
```

*Proof.* `Delta = sum u (q_S - q_g) = Delta_tri`; `E_T u^2 <= sum u^2 (q_S + q_g) = Delta_tri`; `|u| < 1`. So `e >= Delta_tri^2/(8 Delta_tri + (8/3) Delta_tri)`. Next `(q_S - q_g)^2/(q_S + q_g) = (sqrt q_S - sqrt q_g)^2 (sqrt q_S + sqrt q_g)^2/(q_S + q_g) >= (sqrt q_S - sqrt q_g)^2`, so `Delta_tri >= 2 H^2`; and `D_B <= H^2/(1 - H^2)`. ∎

As a statement about information this is not new [proved, known]: the exact likelihood-ratio contest (the exact phase of `TOUR2_B`, rounded as in Lemma R) fails with probability at most `e^{1/2} exp(-n_2 D_B)`, needs no means, and so is certified through Lemma TP for every near-twin; its per-read cost `O((|S| + |g|) L)` is Question Q\* of [cross-length-near-twin-506.md](cross-length-near-twin-506.md). So **the residual of `TOUR5_B` is a purely computational question**: find, per pair, a score computable in `O(L)` (expected, with Lemma CAP) that keeps at least `36.01/C` of `D_B` (Lemma TP) (repair R-DP-10). A Bernstein-type item also needs its exact means computable per pair (a per-pair question); the exact likelihood contest needs neither means nor a fraction, which is why the residual is a per-read cost question (Q\*). What Theorem IT adds is that a *bounded linear* score keeps a fixed fraction: that is the form Lemma ADD (§6) can cut into cells. (Lemma B's threshold needs `E_T psi` exactly; for `u` itself that is a sum over all reads, so Theorem IT is used only as the one-cell case of Lemma ADD, not as a menu item.)

**Lemma DIL (dilution identity).** [proved] Let `|S| = h < h' = |g|`, `Delta h = h' - h`, `c_g = c_S + E+ - E-` (Lemma DL), `G = (E+ - E-)/Delta h` (a signed window measure of total mass 1) and `eps = Delta h/h'`. Then

```
q_g = (1 - eps) q_S + eps K G,      (eps^2/4) sum (q_S - KG)^2/(q_S + q_g)  <=  H^2  <=  (eps^2/2) sum (q_S - KG)^2/q_S,
```

and the optimal score of Theorem IT is `u = eps (q_S - KG)/(q_S + q_g)`.

*Proof.* `h' q_g = K c_g = h q_S + Delta h K G`. `q_S - q_g = eps (q_S - KG)`; then `q_S <= (sqrt q_S + sqrt q_g)^2 <= 2 (q_S + q_g)`. ∎

So for a near-twin the **gained material reads like the whole genome**: `sum (q_S - KG)^2/(q_S + q_g) <= 4 H^2/eps^2 < 4.01 kappa L h'^2/(B^3 Delta h^2) <= 4.01 kappa L/(B Delta h^2)`, and a certified cheap score must correlate (in `L^2(q_S + q_g)`) with `(q_S - KG)/(q_S + q_g)`.

## 3. Defect-pattern scores

**Definition (pattern score).** A pattern is a finite set `P` of read offsets with `0 = min P` and `d_P = max P <= L - 1`, with a weight function `phi(v) = prod_{j in P} phi_j(v_j) >= 0` (product form). The set of full shifts is `Sh = {s : 0 <= s <= L - 1 - d_P}`, `N_P = |Sh| = L - d_P`. The score is

```
F(y) = sum_{s in Sh} prod_{j in P} phi_j(y_{s+j}).
```

The **zero-background** pattern score for a background letter `a` and defect letters `v_j != a` uses `phi_j(y) = r_j(y) 1{y != a}`, `r_j(y) = K(y|v_j)/K(y|a)` (so `phi_j = 57` at `v_j`, `1` at the two other non-`a` letters, `0` at `a`). Lemma 3.3's aggregated marginal is of the same kind (a function of the letters at `J + s`, summed over shifts), with `P = J`, a pure-top `f` and every `m`-th shift; here `P` is any set (beyond Lemma J's `J`), `phi` is a product but need not be pure-top, and all full shifts are used.

**Lemma P1 (means).** [proved] For a window `x`, `E[F | x] = sum_{s in Sh} prod_{j in P} (K phi_j)(x_{s+j})`, where `(K phi_j)(c) = sum_y K(y|c) phi_j(y)`. Under truth `T`, `E_T F = N_P E_{(q_T)_P} phi` (the aggregated `P`-marginal), and `E_S F - E_g F = sum_x (p_S(x) - p_g(x)) E[F | x]`, a rational computable from the two words in `O((|S| + |g|) N_P |P|)` operations.

*Proof.* Given `x` the read letters are independent with laws `K(.|x_i)`; each product term is a product of independent factors. Shift invariance of a uniform cyclic start gives the marginal form, as in Lemma 3.1. ∎

**Lemma P2 (second moments).** [proved] `E[F^2 | x] = sum_{s, s' in Sh} prod_i E[ prod_{j : s+j = i} phi_j(Y_i) prod_{j' : s'+j' = i} phi_{j'}(Y_i) | x_i ]`, the product over the read positions `i` covered by `s + P` or `s' + P`. Hence `Var_T F = E_T F^2 - (E_T F)^2` is a rational computable in `O((|S| + |g|) N_P^2 |P|)` operations, `O(B L^2 log B) <= O(B^3 log B)` for `|P| <= log2(2B)`, inside Guard M's `K_M k B^4 <= nL` after raising `K_M` by an absolute amount.

*Proof.* Expand the square; independence of the read letters given `x`. ∎

The verifier [A] checks Lemmas P1–P2 against brute-force enumeration of all reads in exact arithmetic on 120 random (window, pattern, weight) cases and 40 small words.

**Lemma P3 (cost).** [proved] Evaluate each shift's product left to right over `P` and stop at the first factor `0`. Per read the cost is at most `N_P |P| + L` operations; for a zero-background score its expectation under `T` is

```
L + sum_x p_T(x) sum_{s in Sh} sum_{i=1}^{|P|} prod_{j < i in P} Pr(Y_{s+j} != a | x),
```

a rational computable per pair. For the cluster family (background `A`, `P = P_m`) the inner sum is at most `(20/19) N_P` for the background window and at most `(20/19) N_P + m + 3.1 m^2` for each `C`-window, so the expected cost is at most `L + (20/19) N_P + (n_d/h)(m + 3.1 m^2) <= 2.1 L + 2.1 m^2` (with `n_d/h <= 1/2`; and `m <= log2(2L)`). (Repair R-DP-1: this bound alone does not give the menu's gate `<= 3L`, e.g. `m = 6`, `L = 62 = 2 s_6`: `2.1·62 + 75.6 = 205.8 > 186`; under (H) the sharper bound of Corollary CF1 does.)

*Proof.* A factor is `0` exactly when the read shows `a`, so the `i`-th factor is evaluated iff the first `i - 1` read letters are not `a`. Background window: each factor is non-zero with probability `1/20`, so the sum is at most `sum_i 20^{-(i-1)} <= 20/19` per shift. A `C`-window: only one shift has two or more pattern positions on `C`s (Sidon), costing at most `m`; at most `m^2` shifts have exactly one, each costing at most `1 + 20/19`; the rest cost at most `20/19` (verifier [B]). ∎

With Lemma CAP of the cross-length note (abort, output `A^L`, if the total exceeds `2 n_2 tau` with `tau` the larger of the two computed expectations; deterministic cap `T_max <= L (|P| + 1)`), the work is `O(n_2 L)` in every run, and the abort costs probability at most `exp(-n_2 tau/(3 T_max)) <= exp(-n_2/(3 (log2(2B) + 1)))`, which under the promise (`n_2 >= (C c_B B^4 t/L - 1)/2`, `C c_B = 5.7 x 10^9`) is far below `delta/(16 k^2)` [proved, the same arithmetic as Lemma CAP's remark]. (Repair R-DP-2.) Under truth `S` the fast phase also runs contests between two near-twins `g1, g2` of `S`, where `tau` comes from `g1` and `g2`, not from `S`; there `E_S T <= tau + T_max TV(q_S, q_{g1}) <= tau (1 + (log2(2B) + 1) sqrt(2 kappa)/B) <= (1 + 9.6 x 10^-5) tau`, and Chernoff at `theta = ln 2` gives `exp(-(2 ln 2 - 1 - 10^-4) n_2 tau/T_max) <= exp(-n_2 tau/(3 T_max))`, so the same bound holds. There are at most `k^2/2` pairs, each below `delta/(16 k^2)`, so the aborts cost at most `delta/32` in total.

**Menu item DP (for `TOUR5_B`).** For an unordered pair `{S, g}` with `|S| < |g|`: if `c_g - c_S = Delta delta_{a^L}` for a letter `a` and an integer `Delta >= 1` (checked in `O((|S| + |g|) L log)` by sorting the windows), let `u` be the shortest cyclic factor of `S` containing every non-`a` letter, `P` the offsets of its non-`a` letters and `v` those letters. If `d_P <= L/2`, `|P| <= log2(2B)` and the computed expected cost is at most `3L`, add the contest of Lemma B on the zero-background pattern score `(a, P, v)` with exact means (Lemma P1), exact variances (Lemma P2), `R = N_P 57^{|P|}`, run with the abort of Lemma P3. Adding items never hurts Theorem 5 of the uniform note: the fast phase picks the item with the smallest exact bound, every item's bound is valid, and the aborts add at most `delta/16` to its failure budget (`0.8947 delta + delta/16 < 0.96 delta`; repair R-DP-2, the abort analysed under the truth also for pairs of two near-twins, see Lemma P3's paragraph), with worst-case time `O(k^2 nL)` [proved]. [judgement] For other pairs, the natural candidates are patterns read off the windows of `S` that are far (in Hamming distance) from every gained window; §6 explains why a general rule needs more than one fixed-letter pattern.

## 4. The cluster family through the two-point route

Let `F` be the zero-`A` pattern score of the cluster: `P = P_m`, `phi_j = w` for every `j`, `N' = N_P = L - s_m`. Write

```
Br(m) = Mt3^m + m^2 Mt^{m-1} Mt3 + 110.08 m (m-1) Mt^m (Mt^m + m^2 Mt) + (Mt^m + m^2 Mt)^2.
```

**Theorem CF.** [proved] Let `m >= 1`, `L >= max(2, 2 s_m)` and

```
(H)      h >= max( 2 n_d,  1000,  40 x 57^m,  40 Br(m)/Mt^m ).
```

Then `D_B(q_S, q_g) <= 10^-3` and the contest of Lemma B on `F` (exact means; `sigma_T^2 = Var_T F`; `R = N' 57^m`) has

```
e(F) >= 0.25 (1 - 15/2779620)^m D_B(q_S, q_g)   >=  0.25 (1 - 5.4 x 10^-6)^m D_B.
```

Moreover `Br(m)/Mt^m <= 115 m^2 57^m` for every `m >= 1`, so `h >= max(2 n_d, 1000, 4600 m^2 57^m)` implies (H).

*Proof.* *Signal.* `q_S - q_g = w (q_S - q_A)` and `q_S - q_A = b (Q - q_A)`, so `Delta = E_S F - E_g F = (w/h) sum_{x : C-window} (E[F|x] - N' mu^m)` (`b/n_d = 1/h`). By Lemma P1 each term is a sum over shifts of `mu^{m - k} Mt^k - mu^m >= 0`, `k = |(s + P) cap C(x)|`. For each `s in Sh` the full-cluster window whose `C`s sit at `s + P` gives `Mt^m - mu^m`. So `Delta >= (w/h) N' (Mt^m - mu^m)`.

*Variance.* Put `c = N' mu^m = E_A F`. Both laws are mixtures `alpha_T q_A + (1 - alpha_T) Q` with `alpha_T >= a`, so `Var_T F <= E_T (F - c)^2 <= V_A + b E_Q (F - c)^2`, `V_A = Var_A F`. Under `A^L` the products are independent unless two shifts share a position, and two distinct translates of the Sidon set `P` share at most one; a shared position contributes `mu^{2m-2}(Mt - mu^2) <= Mt`, and each shift has at most `m(m-1)` such partners, so `V_A <= N' (Mt^m + m (m-1) Mt)`. For a `C`-window `x`: at most one shift (the aligned one) has `k >= 2` and at most `m |C(x)| <= m^2` have `k = 1`; so `E[F|x] - c <= Mt^m + m^2 Mt`, `sum_s E[Pi_s^2 | x] <= N' Mt^m + m^2 Mt^{m-1} Mt3 + Mt3^m`, and for two shifts sharing position `i`, `Cov = E Pi_s E Pi_{s'} (E[w^2|x_i]/E[w|x_i]^2 - 1) <= 55.04 E Pi_s E Pi_{s'}` (the ratio is `56.036` at `A` and `1.0514` at `C`). Summing (pairs of two non-special shifts: at most `N' m(m-1)` with products at most `1`; pairs with a special shift: at most `2 (Mt^m + m^2 Mt) m (m-1) Mt^m`),

```
sigma_T^2 <= N' Mt^m Xi,     Xi = 1 + m(m-1) Mt^{1-m} + b (1 + 55.04 m(m-1) Mt^{-m}) + rho',    rho' = b Br(m)/(N' Mt^m).
```

With `L >= 2 s_m`, `n_d/N' <= 3`, so (H) gives `rho' <= 3/40 = 0.075`; `m(m-1) Mt^{1-m} <= 0.037`, `55.04 m(m-1) Mt^{-m} <= 0.0375`, `b <= 1/2`, so `Xi <= 1.112 + 1.0375 b`.

*Range.* `Delta <= (w/h) n_d (Mt^m + m^2 Mt)`, so `(4/3) R Delta <= 8 N' Mt^m x 57^m n_d/(3 h^2) <= 8 N' Mt^m/240` by `h >= 40 x 57^m` and `h >= 2 n_d`.

*Distance.* `q_g >= (1 - w) q_S`, so `(sqrt q_S + sqrt q_g)^2 >= (1 + sqrt(1 - w))^2 q_S >= 3.998 q_S` (`w <= 1/1001`), and `q_S >= a q_A`; hence `H^2 <= w^2 b^2 chi/(7.996 a)`. By spread-gain C2(1) (offset formula; two different windows share at most one `C` position, and the number of ordered sharing pairs is `sum_i deg_i (deg_i - 1) <= L m (m-1)`), `b^2 chi <= (sum_x M2^{|C(x)|} + v5 L m(m-1))/h^2`. The `C`-windows are `N'` full ones, `2^{j-1}` with `m - j` `C`s (`1 <= j <= m-1`) and `2^j` with `j + 1` `C`s (`0 <= j <= m-2`), so `sum_x M2^{|C(x)|} <= M2^m (N' + 1/(M2 - 2) + 2^{m-1}/(2 M2 - 1)) <= M2^m (1.009314 N' + 0.0285)` using `2^{m-1} <= N' + 1`; and `v5 L m(m-1) <= 2 v5 m (m-1) N'` with `2 v5 m(m-1)/M2^m <= 0.0725`. So `b^2 chi <= kappa_m N' M2^m/h^2` with `kappa_m <= 1.12`. In particular `H^2 <= 1.12 N' M2^m/(3.998 h^4) < 10^-3`, so `D_B <= H^2/(1 - H^2) <= 1.001 H^2`.

*Ratio.* By Lemma B with the lower bound on `Delta` (the exponent increases with `Delta`),

```
e/D_B >= 7.996 a (1 - H^2) (1 - (mu/Mt)^m)^2 (Mt/M2)^m / ((8 Xi + 1/30) kappa_m).
```

The factor `a/(8 Xi + 1/30)` decreases in `b`, so the worst case is `b = 1/2`; with `(1 - mu/Mt)^2 = (3192/3251)^2 >= 0.964` this gives at least `0.25 (Mt/M2)^m` (verifier [D], exact rationals).

*The bracket.* Divided by `m^2 57^m`, the five terms of `Br(m)/Mt^m` are at most `1`, `Mt3/(57 Mt) < 1`, `110.08 Mt/57`, `110.08 x 2 Mt/57^2` (largest at `m = 2`) and `4 Mt/57` (using `(1 + m^2 Mt^{1-m})^2 <= 4`); their sum is below `115` (verifier [D], and exactly for `m <= 300`). ∎

**Corollary CF1 (certified through Lemma LC).** [proved] Under the promise, if `m <= 5.2 x 10^6`, (H) holds, `L >= 2^{m-1} + 1` and `B >= h + 1` (so that `S, g in C_B` by Proposition C1 of spread-gain, as Lemma LC needs; repair R-DP-3), the menu item DP of the cluster pair fails with probability at most `delta/(4k)`: `0.25 (1 - 5.4 x 10^-6)^m >= 36.01/C` (Lemma TP; verifier [D]). The item is on the menu (repair R-DP-1): under (H), `h >= 40 x 57^m` and `n_d <= 1.5 L`, so `b <= 1.5 L/(40 x 57^m)` and Lemma P3's expected cost is at most `L + (20/19) N' + 1.5 L (m + 3.1 m^2)/(40 x 57^m) <= 2.06 L <= 3L` for every `m` (the last term is largest at `m = 1`, where it is below `0.0027 L`). (The review writes the last term with `4600 m^2 57^m`, which is the sufficient form of (H) used in Corollary CF2; (H) itself guarantees only `40 x 57^m`, which still gives `2.06 L`.)

**Corollary CF2 (the no-go family of spread-gain).** [proved] Every pair of Theorem C3 of [spread-gain-506.md](spread-gain-506.md) with `L >= max(2 s_m, 36)` and `m <= 5.2 x 10^6` satisfies (H), so the item DP is certified through the two-point route. In particular at the instance `L = 10^9`, `h = 10^50`, `m = 9, 10, 12` (for `m = 10, 12` Lemma LC certified no `k = 1` menu item, spread-gain, Instance; repair R-DP-6), the DP item is certified with `n_2 e(F) > 10^{12} ln(4k/delta)` at `t = 3`.

*Proof.* Theorem C3 assumes `h >= 2 n_d`, `h >= 1000` and `h >= 100 n_d^3 M3^m/((L - s_m)(M2^m - 1))`, with `M3 = E r^3 >= Mt3`. The last is at least `100 L^2 (M3/M2)^m`, which is at least `4600 m^2 57^m >= 40 Br(m)/Mt^m` and at least `40 x 57^m` once `L^2 >= 46 m^2 (57 M2/M3)^m`, `57 M2/M3 in (1.000610, 1.000611)`. This holds for `L >= max(2^m - 2, 36)`: checked exactly for `m <= 60` and in floating point with a margin for `m <= 10^4`, and beyond because `m ln 2 - ln(6.8 m) - (m/2) ln(1.000611)` increases (verifier [D]). The instance: (H) and `L >= 2 s_m` hold by exact arithmetic, and `0.25 (1 - 5.4 x 10^-6)^12 C ln 2/(4 (9 ln 2 + 0.001)) > 10^{12}`. ∎

[numerical] On exact read laws (verifier [C]: `m = 1, 2, 3`, every `L` with `2 s_m <= L <= 9`, three values of `h` from the (H) threshold to `10^15`; 60 instances, read types over `{A, C, G or T}` enumerated), the actual ratio `e(F)/D_B` lies in `[0.967, 1.000]` (repair R-DP-5): the constant `0.25` is loose by about 4, and the zero-`A` truncation loses nothing visible. The best of three linear count contrasts (verifier [F], `h = 10^12`) has `e/D_B = 0.904, 0.0715, 0.00429, 0.00403` at `(m, L) = (1, 8), (2, 8), (3, 8), (3, 9)`, against `1.000, 0.995, 0.988, 0.990` for `F` (Proposition C4 of spread-gain explains the collapse for counts). (Repair R-DP-5: these are not the best count test. The plain `C` count gives `0.00474` and `0.00446` at `(3, 8)` and `(3, 9)`, about the best linear count; a non-linear count test, the triangular score of the count vector, is certified at `0.077` and `0.064`; Le Cam bounds every count test by `2 D_B^comp`, which is `0.2571` and `0.2141` of `D_B` there; audit checker [L].)

[proved] The hypotheses `h >= 40 x 57^m` and `h >= 40 Br(m)/Mt^m` are used only for the range term and for `rho'`. [judgement; repair R-DP-4, which corrects a [proved] claim that something like them is needed for this linear score] They are a proof artefact: on exact read laws, from `h = 2 n_d` up to `10^4`, far below `57^3 = 185193`, the score keeps `e/D_B >= 0.188` at `(m, L) = (2, 4), (3, 6), (3, 8)` (audit checker [L]), because Bernstein's variance term absorbs the rare large aligned reads and the range term stays small while `h >= 2 n_d`. Heuristically the loss below (H) is a "peakedness" factor of about `(Mt^2/Mt3)^m = 0.951^m` times a constant, not a collapse; this is unproved. Cluster pairs outside (H) are in any case resolved, by Corollary A's `B^4` form (spread-gain: their spread is tiny). [judgement, not worked out] For near-twin members (H) can fail only narrowly: if `h < 57^m`, the reads of full-cluster windows that show `C` at every pattern position (probability `0.95^m` each) are recognised almost surely, and each window class of `N'` such windows alone contributes about `N' 0.95^m/(8 h^3)` to `H^2`, which (with `N' >= L/2`) exceeds `kappa L/h^3` unless `0.95^m < 16 kappa` (about `5 x 10^-8`), i.e. `m > 327`; so for `m <= 327` near-twin-ness forces `h >~ 57^m`, and (H) asks for the extra factor `4600 m^2`. A saturating score (a thresholded hit count, whose exact laws are Poisson-binomial sums, computable per pair) is a natural two-point item for the remaining range, though a linear item probably still passes Lemma TP below (H) for `m` up to several hundred (unproved; repair R-DP-4).

## 5. One-background pairs

**Lemma HR (two-part pairs).** [proved] Suppose there are a law `Bk` on reads ("background"), a law `Q`, `alpha in (0, 1]` and `eps in (0, 10^-3]` with

```
q_S = alpha Bk + (1 - alpha) Q,        q_g = (1 - eps) q_S + eps Bk.
```

Let `R = Q/Bk`, `chi = Var_Bk R`. For any score `psi` with exact means and range `R_psi`, put `V = Var_Bk psi`, `eta = (1 - alpha) E_Bk[R (psi - E_Bk psi)^2]/V`, `rr = (4/3) R_psi Delta/V` and `corr = Cov_Bk(psi, R)/sqrt(V chi)`. Then, with `sigma_T^2 = (1 + eta) V` in Lemma B,

```
e(psi) >= 7.99 (1 - H^2) alpha corr^2 / (8 (1 + eta) + rr)  x  D_B(q_S, q_g).
```

*Proof.* `q_S - q_g = eps (1 - alpha)(Q - Bk)`, so `Delta = eps (1 - alpha) Cov_Bk(psi, R)`. Both laws are `alpha_T Bk + (1 - alpha_T) Q` with `alpha_T >= alpha`, so `Var_T psi <= E_T (psi - E_Bk psi)^2 <= V + (1 - alpha) E_Q (psi - E_Bk psi)^2 = (1 + eta) V`. So `e >= eps^2 (1 - alpha)^2 chi corr^2/(8 (1 + eta) + rr)`. On the other side `q_g >= (1 - eps) q_S` and `q_S >= alpha Bk` give `H^2 <= eps^2 (1 - alpha)^2 chi/(2 (1 + sqrt(1 - eps))^2 alpha)`, `(1 + sqrt(1 - eps))^2 >= 3.998`, and `D_B <= H^2/(1 - H^2)`. ∎

Theorem CF is the case `Bk = q_A`, `psi = F`, proved there directly (verifier [C] also checks Lemma HR's two steps with `psi = F` on all 60 instances). Two classes are two-part [proved]. (Repair R-DP-8: each class needs Lemma HR's `eps <= 10^-3`, and the bound is proportional to `alpha`; for a homopolymer gain whose shorter word has no `a^L` window, `alpha = 0` and Lemma HR says nothing, and likewise for a tandem insertion with `floor((r_1 P_1 - L + 1)/P_1) = 0`.)

* **Homopolymer gains:** `c_g = c_S + Delta delta_{a^L}`. Then `Bk = q_a = K^{(x)L} delta_{a^L}`, `eps = Delta/|g|`, `alpha = c_S(a^L)/|S|`, `Q` the law of the other windows; `R(y) = sum_x pi(x) prod_{i : x_i != a} r_{x_i}(y_i)`, and the zero-background pattern score of the item DP is its truncation at the first read `a` (one pattern when the non-`a` letters of `S` span at most `L/2`).
* **Single-site tandem insertions** (spread-gain Corollary DN2 with `r = 1`): `c_g = c_S + a_1 c_U` for a primitive unit `U` of length `P_1`, and `c_S >= floor((r_1 P_1 - L + 1)/P_1) c_U` (spread-gain [G]). Then `Bk = q_U` (the read law of the `P_1` phases of `U^infinity`), `eps = a_1 P_1/|g|`, `alpha = floor((r_1 P_1 - L + 1)/P_1) P_1/|S|`. The matching score is phase-aware: `R(y)` compares the defect windows with the background window **at the read's phase**, so its evaluation needs the phase of the read (for a unit whose `(log P_1)`-factors are distinct, a seed lookup; [judgement] expected `O(L)`).

[proved] Within the range of spread-gain Corollaries DN1–DN2 (`k = 1`, `B <= 10^{100}`, `5.5 x 10^8 <= L <= 10^{14}`): a homopolymer gain is never in the residual (all its gained windows equal `a^L`, one letter-balance level, while DN1 needs at least 69); a single-site tandem insertion is in it only if its unit is longer than about `4500 sqrt(L)` letters (DN2). So on one-background pairs the two-point route now works through a structural criterion (Lemma HR), but the new item is not shown to shrink the residual; for the cluster family it provably does not (repair R-DP-7: outside the cluster family it is shown only that homopolymer gains, and tandem insertions with a unit of at most about `4500 sqrt(L)`, are outside the `k = 1` residual within DN1's range). For long-unit tandem insertions the phase-aware score's cost is the open part.

## 6. The general statement

**Lemma ADD (disjoint scores add).** [proved] Let the reads be partitioned into cells `c`, and for each cell let `psi_c` be supported on `c` with `|psi_c| <= 1`, oriented with `Delta_c = E_S psi_c - E_g psi_c >= 0`, and `V_c = max_T E_T psi_c^2 > 0`. With `theta_c = min(Delta_c/V_c, 1)` the score `psi = sum_c theta_c psi_c` has, in Lemma B with `R = 2` and `sigma_T^2 = E_T psi^2`,

```
e(psi) >= (3/32) sum_c min(Delta_c^2/V_c, Delta_c).
```

*Proof.* Disjoint supports: `|psi| <= 1`, `E_T psi^2 = sum theta_c^2 E_T psi_c^2 <= sum theta_c^2 V_c <= sum theta_c Delta_c = Delta_psi`. Then `e >= Delta_psi^2/(8 Delta_psi + (8/3) Delta_psi)`. ∎

Since `H^2 = sum_c H_c^2` (the sum defining `H^2` splits over cells), Lemma ADD turns the general statement into a **local** one [proved]: if a family of cells, computable from a read in `O(L)` operations, and per-cell scores computable in `O(L)` (expected) satisfy `min(Delta_c^2/V_c, Delta_c) >= gamma H_c^2` on cells carrying at least half of `H^2`, then `e(psi) >= (3 gamma/64) H^2` and, with Lemma TP, the pair is certified whenever `3 gamma/64 >= 36.1/C`. Theorem IT is the case of one cell with `psi = u` and `gamma = 2`. The means `E_T psi_c` must be exactly computable per pair; for cells defined by the read's letter-balance level `<f_*, comp y>` they are sums over windows of convolution-type terms (as in Proposition LF of spread-gain; cost per pair `O(B L^2 D)` for the bands, times the pattern factors; [judgement] inside Guard M for product contrasts and `|P| = O(log B)`).

**Conjecture DP (precise form of the general statement).** [judgement] There is an absolute `gamma > 0` such that for every near-twin pair in `C_B` there are: cells given by the read's letter-balance band and by the phase of a seed in it, and in each cell a zero-background (or phase-aware) pattern score read off the windows of `S` that are not matched by gained windows, with `min(Delta_c^2/V_c, Delta_c) >= gamma H_c^2` on cells carrying half of `H^2`, all computable per pair in `poly(B)` and per read in expected `O(L)`. With Lemmas ADD, TP and CAP this would empty the residual of `TOUR5_B`.

Why the general statement is not proved here, and what a counterexample would need [judgement]:

* **Residual pairs are many-background pairs.** By Theorem R, Corollary DN1 and Lemma DIL, a `k = 1` residual pair has gained material at at least 70 to 155 letter-balance levels spread over the whole drift, and `KG` must read like all of `S`. Lemma HR handles one background; with several, `q_S` is a mixture `sum_i alpha_i Bk_i + (rest)`, and the windows between regions (transitions at intermediate levels) are neither background nor isolated defects of one background.
* **Bands do not separate neighbouring backgrounds.** Corollary DN1 bounds the gaps between gained levels from above (at most `2 delta + D(1 + M/2)`, `delta ~ sqrt(L ln B)`), not from below; levels may be packed, so a band of width `~ sqrt(L ln B)` (what the read's balance can resolve) may contain many backgrounds, and a per-band score would have to test each: cost `(number of backgrounds per band) x L`.
* **Fixed-letter patterns are not enough on periodic backgrounds.** On a background with several letters, a fixed-letter pattern is hit by background reads whenever the background letters at `s + P` agree with the pattern, so its noise floor is set by the background's letter frequencies rather than by the channel's `1/60`; on a de Bruijn-type background (each letter at a quarter of the phases) each pattern letter contributes about `0.95^2/0.25 = 3.6` to the signal-to-noise ratio instead of `0.95^2 x 60 = 54.2`, so the score keeps about `(3.6/54.2)^m` of the cluster's `chi`. A certified score must be phase-aware (compare with the background window at the read's own phase), which needs locating the read inside the unit: Question Q\* again, now only for the unit, not for the whole genome.
* **A counterexample to Conjecture DP** would be a near-twin pair whose `H^2` is spread over more than `poly` many cells in which the defect windows are masked by different backgrounds, so that no `O(L)` rule finds the right local pattern. Such a pair would also need to keep both words in `C_506(L)`, whose structure (Lemma A of [nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md): every branching vertex has exactly two out-types, one of multiplicity 1) forbids many independent excursions from one background vertex. No such pair is known.

## 7. What is open

[judgement] (i) Conjecture DP, equivalently a uniform per-cell certificate for many-background near-twins; the staircase candidate of spread-gain §6 is the test case. (ii) A saturating two-point item for cluster pairs outside (H) (for near-twin members only by the factor `4600 m^2` above `57^m`, or with `m > 327`; those pairs are resolved by the `B^4` route anyway), or a proof that the linear item already suffices there, as exact small cases suggest (repair R-DP-4). (iii) A rule for choosing patterns per pair beyond homopolymer gains in `poly(B)` time (the candidate: for each window of `S` far from every gained window, its difference pattern against the nearest gained window; the number of such windows is what Lemma DL bounds). (iv) Whether the residual is empty; this note narrows *the obstruction* (masked clustered defects no longer block the two-point route on one-background pairs), not the residual set: the new item is not shown to shrink the residual; for the cluster family it provably does not (repair R-DP-7).

## 8. Verifier

[verify_506_defect_pattern_contest.py](verify_506_defect_pattern_contest.py) (standard library, `python3 -I`, about 2 s) prints `OK: 15697 checks passed`:

* **[A]** Lemmas P1–P2: the window formulas for `E[F | x]` and `E[F^2 | x]` against enumeration of all `4^L` reads in exact `Fraction` arithmetic (120 random windows, position sets and weights, `L <= 4`); `E_T F = N_P E_{(q_T)_P} phi` on 40 small words; the identities `E[w|A] = 59/60`, `E[w|C] = E[w^2|A] = 3251/60`, `E[w^2|C] = 185195/60`.
* **[B]** Lemma P3: the expected scan cost formula against enumeration (60 cases); the cluster bound per window for `m <= 6`.
* **[C]** Theorem CF and Lemma HR on 60 cluster instances (exact read-type enumeration, floating point with large margins): `Delta` lower bound, variance bound, `rho' <= 0.075`, range ratio `<= 1/240`, the offset bound on `chi`, the coincidence count, `H^2 <= w^2 b^2 chi/(7.996 a)`, `kappa_m <= 1.12`, Lemma HR's variance step and inequality, and `e >= 0.25 (1 - 5.4 x 10^-6)^m D_B`.
* **[D]** exact rationals: `Mt/M2`, the constant `0.25` at `b = 1/2`, the `Xi` and `kappa_m` terms, the covariance ratios, `Br(m) <= 115 m^2 57^m` (`m <= 300`) and the termwise bound, the two-point threshold `36.01/C` (`3 <= t < 400`), the range `m <= 5.2 x 10^6`, Corollary CF2's implication (exact for `m <= 60`, floating point for `m <= 10^4` at the minimal `L = 2^m - 2`, repair R-DP-9, monotone beyond), the instance.
* **[E]** Theorem IT (proof's exponent with `E_T u^2` and `R = 2`; also `E_T u^2 <= Delta_tri`, `Delta_tri >= 2 H^2`) and Lemma ADD (signal identity and bound) on 400 random pairs of laws (`Fraction` moments), and Theorem IT on cluster read laws.
* **[F]** the comparison table of §4 (numerical; the best of three linear count contrasts, repair R-DP-9).

`python3 -I verify_506_defect_pattern_contest.py --mutate` replaces five claims by false stronger variants (Theorem CF with `1.5` for `0.25`; Theorem IT with `1` for `3/16`; Lemma P2's background second moment with `M2` for `E[w^2|A]`; Lemma ADD with `3/8` for `3/32`; `Br(m) <= 50 m^2 57^m`) and fails (60, 406, 1, 400, 13 checks), exit status 1. Not covered: Theorem CF for `m >= 4` except through the exact constants and bounds of [D]; the cost accounting of the item DP inside `TOUR5_B` beyond Lemma P3; Lemma HR's two classes beyond the cluster case. Also not covered by this verifier, but covered by the audit checker [verify_506_defect_pattern_contest_audit.py](verify_506_defect_pattern_contest_audit.py) (`OK: 41868 audit checks passed`): the menu gate `<= 3L`, Lemma DIL, Lemma B against exact failure probabilities, and Lemma HR on general two-part laws (repair R-DP-9).

## Ledger

**Question:** enlarge the `TOUR5_B` menu by defect-pattern scores (product likelihood-ratio scores on position sets beyond Lemma J's `J`, chosen per pair) and prove certificates: (1) certify the cluster no-go family of spread-gain through the two-point route (Lemma LC), exponent within an absolute constant of `D_B`, at `O(L)` (expected) per read and per-pair work within Guard M; (2) a general statement for every near-twin; (3) otherwise an obstruction or a narrowing.

**Result:** (1) **Done** (Theorem CF, Corollaries CF1–CF2): the zero-`A` pattern score on the cluster's Sidon set has `e >= 0.25 (1 - 5.4 x 10^-6)^m D_B` under (H) (`h >= 4600 m^2 57^m`, `h >= 2 n_d`), so it is certified through Lemma LC for `m <= 5.2 x 10^6`, including every member of Theorem C3's family with `L >= max(2 s_m, 36)` and its instance where no `k = 1` item was; expected per-read cost `<= 2.06 L` under (H), so the item passes the menu's gate `<= 3L` (repair R-DP-1), cap `L (m + 1)` with Lemma CAP, abort within Theorem 5's budget (total failure `< 0.96 delta`, repair R-DP-2); per-pair work `O(B L^2 log B)`. Small exact cases give `e/D_B` in `[0.967, 1.000]` against about `0.004–0.005` for linear count contrasts at `m = 3` (any count test at most about `0.21–0.26`; repair R-DP-5). (2) **Partial:** the two-point route is never blocked by information (known for the exact likelihood contest; Theorem IT: the bounded triangular score gets `>= 0.187 D_B` for every pair), so the residual is purely computational; for every two-part pair (homopolymer gains, single-site tandem insertions) a score is certified if it correlates with the background likelihood ratio and the background dominates its variance (Lemma HR, a sufficient criterion); disjoint-cell scores add (Lemma ADD), which reduces the general statement to cheap local certificates (Conjecture DP). The general statement is **open**. (3) **Narrowing of the obstruction, not of the residual set:** the masked-cluster mechanism no longer blocks the two-point route; the new item is not shown to shrink the residual, and for the cluster family it provably does not (repair R-DP-7); residual pairs must be many-background pairs (as before), where (judgement) fixed-letter patterns lose about `(3.6/54.2)^m` and phase-aware scores need locating reads within units.

**Epistemic class:** [proved]: Lemmas B, TP, DIL, P1–P3, HR, ADD, Theorem IT, Theorem CF, Corollaries CF1–CF2, the menu item's soundness and cost, the statement that homopolymer gains are outside DN1's residual range; single-site tandem insertions only when the unit is at most about `4500 sqrt L` (repair R-DP-7). [numerical]: the ratio tables of §4 (exact enumeration, floating point). [judgement]: Conjecture DP, the cost of band cells, the fixed-letter loss estimate, the saturating item, the remark that (H) is a proof artefact and the `0.951^m` loss estimate below (H) (repair R-DP-4), the pattern-choice rule, the counterexample requirements. Independently audited (PASS with repairs R-DP-1..R-DP-10; audit checker `OK: 41868`). Not Lean-checked.

**Evidence:** the proofs above; the verifier (`OK: 15697 checks passed`; `--mutate` fails, exit 1); the audit [defect-pattern-contest-506-review.md](defect-pattern-contest-506-review.md) and its checker (`OK: 41868 audit checks passed`; `--mutate` fails 1003 checks, exit 1).

**Failed approaches:** (a) the full product likelihood ratio `prod r` over the pattern with all shifts: exact, but its cost is `N_P |P|` per read with no early stop (the `A`-factor is `1/57`, not `0`); truncating at the first `A` loses only `(1 - 5.4 x 10^-6)^m`. (b) every `m`-th shift (as in Lemma 3.3): `O(L)` worst case but loses a factor `m` in the exponent (only one aligned read in `m` is seen, while the background noise per selected shift is unchanged), and nothing like Lemma 3.3's `(2 lambda^2)^m` absorbs it in a comparison with `D_B`. (c) the hit-count score (weight 1 at `C`, 0 elsewhere): loses `(1 - 6.2 x 10^-4)^m` in the background regime and `0.95^m` in the saturated regime. (d) a linear score in the saturated regime `h < 57^m`: not proved here, since the range term of Lemma B is too large; [judgement; repair R-DP-4] this is a gap of the proof, not of the score: on exact small cases the linear score keeps `>= 0.188 D_B` far below (H) (see §4). (e) the upper bound `D_B <= chi^2(q_g || q_S)/2` of spread-gain C2(2): loses a factor 4 against `(sqrt q_S + sqrt q_g)^2 >= 3.998 q_S`.

**Recommended next packet:** (a) done: audited (PASS), repairs R-DP-1..R-DP-10 applied; (b) the many-background case: a local Lemma HR on letter-balance bands with phase-aware patterns, tested first on an explicit staircase-type pair (or a proof that staircases cannot be near-twins in `C_506(L)`); (c) a per-pair pattern-choice rule beyond homopolymer gains with `poly(B)` work; (d) optionally a saturating two-point item for cluster pairs outside (H).

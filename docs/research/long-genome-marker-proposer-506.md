# Long-genome marker relay: one raw-complete `O(nL)` proposer for every truth longer than a read in which every read-length stretch holds a short once-occurring pattern, from the band through `R2` into `R3` (#506, exactly `epsilon = 1/20`)

Status: research note; independently audited (PASS with repairs R-LM-1..R-LM-8, see [long-genome-marker-proposer-506-review.md](long-genome-marker-proposer-506-review.md)); repairs applied; not Lean-checked. 2026-12-24, written and audited against `origin/optimal-noisy` at `cb7f6336` (read-only clone, depth 80); repaired at `1b7720a2`, after the merges of the seed-relay and `LWSEP` notes. It uses the merged and audited [list-completeness-map-506.md](list-completeness-map-506.md) (the map), [almost-constant-proposer-506.md](almost-constant-proposer-506.md) (the marker-relay note, for Lemma S), [near-repeat-bootstrap-506.md](near-repeat-bootstrap-506.md) and [near-power-proposer-506.md](near-power-proposer-506.md). It also uses the merged and audited [gradual-near-repeat-506.md](gradual-near-repeat-506.md) (the seed-relay note: `SEEDR`, Theorem SR, band `L < h < 2L`) and [long-genome-separated-proposer-506.md](long-genome-separated-proposer-506.md) (the `LWSEP` note: Theorem LW, `h > L`, `dmin >= tau_LW`), which together set the merged fast family to `k = 42`. Nothing here depends on their correctness except where a row of theirs is compared with the new one. The note proves one new raw-complete `O(nL)` proposer, `LMARK` (Theorem LM), with its class `H_LM(L)` defined by a property of `S` alone, and four supporting statements (Lemmas KR1, TS, TL and Proposition SC). It answers the five questions of the packet (§4–§6), gives explicit members outside every existing row at `2L <= h < K` and in `R3`, and explicit obstruction witnesses. No leaf label is changed, no merged note is edited, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]. [proved] means proved here, or composed here from cited results at their stated scope. Links are relative to `docs/research/`.

## Plain-words summary

The question is how to rebuild a true genome that is at least twice as long as a read, when two read-length stretches of it may be almost identical (a near-repeat), so that sorting reads by how alike they are fails. The seed-relay note solved this for genomes shorter than two reads with **landmarks**: short runs of letters that occur only once in the genome. Reads that start with an error-free copy of a landmark are easy to find; a signed score, averaged over reads, counts how often any short pattern occurs; and a landmark spells the next read length of genome after it without placing any read. Then the method hops from landmark to landmark until the first landmark comes round again, which also gives the genome length.

For long genomes there were four worries. All four go away, and one new limit appears.

1. **Landmark length.** A run of letters is unique in a long genome only if it has at least about `log_4 h` letters, and the cost of the count test grows like `1.11^k` for a landmark of `k` letters. In the band that capped `k` at about `9.6 ln L`. But the read budget grows like `h^4/L` (the yardstick has to tell apart genomes whose lengths differ by one), while the test costs only about `h^3 * 1.11^k`. So the affordable length grows with the genome too: `k = log_{5/4} h`, about `4.5 ln h`, is cheap at every genome length. No split seeds or windowed uniqueness are needed for cost.
2. **Reads at the landmark.** Each position is, on average, the start of at least `8 c c_B L^2 u` reads at `h >= 2L`, and in fact of `c c_B h^3 u/L`. The method needs only about `rho^k h log h` per landmark, which is far less.
3. **Many hops.** The number of hops grows like `4h/L`. All hops share one sample of reads, and one union bound over every pattern of the true genome (a few times `h k L` patterns) makes every hop right at once. That costs only a logarithm in the sample size.
4. **The genome length.** The first landmark reappears exactly one genome length later, so the length comes out exactly. The method never needs to guess the length beforehand: it chooses its precision from the number of reads, as fine as the reads allow, and the yardstick guarantees that this is fine enough for the true genome.

One more change widens the class. Instead of landmarks of one fixed length in a fixed stretch of `0.8 L` positions, the method takes the farthest landmark of any length up to `k` that it can already read. So the condition becomes: **after every position, within one read length, some pattern of at most `k_S = min(log_{5/4} h, L/2)` letters occurs exactly once in the genome and ends inside that read length.** This is the short-pattern version of the standard condition (W1) that all `(L-1)`-letter stretches are different.

What is proved:

* `LMARK` is raw-complete in worst-case `O(nL)` time with read constant `10^10` (in units of the yardstick `N*`), for every read length `L >= 400` and every genome longer than a read that meets the condition above. There is no upper limit on the genome length in the theorem.
* The class contains the seed-relay note's class, and the seed-relay note's own counterexample `E4` (a 900-letter exact repeat at read length 1000). At `h >= 2L` it contains near-repeats that no earlier proposer lists: a planted exact repeat of 900 letters, a 2000-letter copy with five scattered changes, a "counter" genome that is a near square, and a near-constant genome with coded defects. In `R3` it contains a 23-million-letter counter genome at read length 400 that none of the map's `R3` rows lists. At least half of all genomes of each length are members up to about `2^{L/2}`, which is almost the top of `R3`.

What stays open:

* Genomes with an exact repeat of `L - 1` or more letters. Some of them are valid truths (exactly one repeated `(L-1)`-letter stretch gives a unique genome), but no read sees both ends of the repeat, so a one-way relay cannot cross it.
* Genomes with an `L`-letter stretch in which every short pattern occurs elsewhere, although no `(L-1)`-letter stretch repeats, such as a mosaic of overlapping copied pieces. Two-block ("split") landmarks would handle some of these.
* So the remaining part at `h >= 2L` is: genomes whose read-length stretches are close (below the `LWSEP` cut-off) and that have a stretch without a short unique pattern. `LWSEP` plus `LMARK` do not cover all local near-repeats.

## 0. Conventions

As in the map §0 and the seed-relay note §0.

* `L >= 2` is the read length. A truth `S` is a circular word of length `h = |S| > L` over `{A, C, G, T}`. `W_x` (`x in Z_h`) are its cyclic length-`L` windows, `d_s(x) = Hamming(W_x, W_{x+s})`, `dmin(S) = min_{s != 0, x} d_s(x)`. `u >= 3` is the confidence exponent and `g = ceil(u/2)`.
* Channel: `K(a|a) = 19/20`, `K(b|a) = 1/60`. `c_B >= 1/52500` is the `X5(2)` constant ([composition3-promise-506.md](composition3-promise-506.md) §X5).
* Raw completeness (B1)–(B4) is as in the map §0 ([tournament-composition-506.md](tournament-composition-506.md) §1, repair R-TC-8; [length-ordered-tournament-506.md](length-ordered-tournament-506.md) §6).
* **Inverse channel** (marker-relay note §0 and Lemma S, audited). `M(w, y) = 59/56` if `y = w`, else `-1/56`; `rho = 3307/3136`; `R = 59/56 < rho`. A pattern `P` is a set of pairs (column, letter) with columns in `[0, L)`; `X_P(Y) = prod_{(c, w) in P} M(w, Y[c])`. For a contiguous pattern `w_0 ... w_{j-1}` at columns `0..j-1`, `X_P(Y) = (-1)^mm 59^{j - mm}/56^j`, with `mm` the number of mismatches between `P` and `Y[0, j)`.
* `c(P)` is the number of `x in Z_h` with `S[x + c] = w` for every `(c, w) in P` (cyclic occurrences).
* **Lemma S.** [proved, imported; re-checked by verifier [A]] For a uniformly placed noisy read, `E X_P = c(P)/h`; given the start `s`, `E[X_P | s] = 1[P occurs at s]` and `E[X_P^2 | s] <= rho^{|P|}`; `|X_P| <= R^{|P|}`.
* `klog(x)` is the largest integer `k >= 0` with `5^k <= 4^k x`, that is `floor(log_{5/4} x)`. `q = 20/19`. `ln x < 0.6932 bitlen(x)` for every integer `x >= 1`.
* `tau_LW(L, h)` and `tier(L)` are the thresholds of the `LWSEP` note §2 and of `H_gamma3` ([long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) §1.4). `K = K(L)` and `K4 = K4(L)` are the edges of `R3` (map §0). At `L = 1000`: `tier = 289`, `K = 338119681065086`. At `L = 400`: `tier = 127`, `K = 16356417` (verifier [E], [F]).

## 1. The class

**Definition (reach condition).** For `L >= 400` and a circular word `S` with `h = |S| > L`, put

```
k_S(h) = min( klog(h), floor(L/2) ).
```

`S` satisfies **(KR)** if for every `x in Z_h` there are integers `t` and `j` with `1 <= j <= k_S(h)`, `t >= 1` and `t + j <= L` such that the pattern `S[x + t, x + t + j)` (indices mod `h`) occurs exactly once in `S`.

`H_LM(L)` is the set of such words. For `L < 400` it is empty (`SHORT` covers those lengths). (KR) is a property of `S` and `L` alone.

In words: after every position, within one read length, a short pattern starts that is unique in the whole genome and ends inside that read length. Two simpler sufficient conditions:

* (K\*): every cyclic arc of `L - k_S(h)` consecutive positions contains the start of a `k_S(h)`-mer that occurs once. [proved: take `j = k_S`]
* All `k_S(h)`-mers of `S` are distinct. [proved: then every position is such a start]

The seed-relay note's condition (K) (arcs of about `0.80 L`, `k = klog(L)`) implies (KR) in the band; see Proposition CT (§5.1).

**Lemma KR1 ((KR) gives (W1) and membership).** [proved; verifier [D], brute force on all binary words with `h <= 10`, every `L < h` and every cap `k <= L - 1`] If `S` satisfies (KR) with any cap `k <= L - 1` in place of `k_S`, then the cyclic `(L-1)`-windows of `S` are pairwise distinct (W1). Hence `H_LM(L) ⊆ C_506(L)`.

*Proof.* Suppose the `(L-1)`-windows at `x != x'` coincide. Apply (KR) at `x - 1`: there are `y >= x` and `j` with `y + j - 1 <= x + L - 2` and `S[y, y + j)` unique. That pattern lies inside the `(L-1)`-window at `x`, so it also occurs at `y - x + x' != y`, a contradiction. (W1) gives a singleton own-length spectrum fibre and primitivity at every `h >= L` (map Theorem WS, membership step, which does not use `h < 2L`; `LWSEP` note, Theorem LW, membership) [proved, imported]. ∎

(W1) itself is (KR) with the cap `L - 1` in place of `k_S`: take `y = x + 1`, `j = L - 1`. So `H_LM` asks for (W1) with unique patterns of logarithmic length.

## 2. The algorithm `LMARK`

**Parameters at scale `H`** (`H = 2^j L`, `j >= 1`), computed from `L` and `H` in exact integer arithmetic:

* `k = k(H) = min(klog(H), floor(L/2))` (so `k >= 1` and `L - k >= L/2`);
* `eps = 1/(8H)`, `eps_E = 1/(4H)`;
* `N_c = ceil(7.6252 * 2L * q^k)`;
* `B(r, e, X) = ceil((2 rho^r + 2(R^r + 1) e/3) e^{-2} * 0.6932 bitlen(X))`;
* `m_T = B(k, eps, 4096 N_c)`, `m_R = B(k, eps, 4096 H k)`, `m_E = B(k + 1, eps_E, 16384 H k L)`;
* `J = 2 ceil((H + k - L)/(L - k))` (relay cap);
* `N_blk = N_c + m_T + m_R + m_E` reads per block;
* `W_blk = k N_c + k N_c m_T + 2 k J L m_R + (J + 1) m_E (k + 2L) + (k + 1)^2 N_c + (k + 1)^3 J L + 8 (k + 2)^2 L (J + 1) + (k + 1)(H + 3L) + (H + 2L)^2`, a bound on the elementary steps of one block.

**Algorithm `LMARK`** (inputs `n`, `L`, `u`, reads; no `B`, no `h`, no constant `c` or `c_B`).

0. *Guard and scale.* If `L < 400` or `u < 3`, output `A^L`. For `j = 1, 2, ...`: stop if `2^{3j} L^3 > nL`; otherwise compute the parameters at `H_j = 2^j L` and call the scale *affordable* if `g N_blk <= n` and `g W_blk <= nL` (saturating products). Let `H` be the largest affordable `H_j`. If none, output `A^L`.
1. *Blocks.* For `b = 1..g`, block `b` is the next `N_blk` reads, split into four consecutive sub-blocks: candidates (`N_c`), count test (`m_T`), relay sample (`m_R`), reveal sample (`m_E`). On each block:
   * (a) *Candidates.* `v_i` = the first `k` letters of candidate read `i`.
   * (b) *Count test.* `z_i` = the mean of `X_{v_i}` (columns `0..k-1`) over the count-test reads. `A = {i : z_i > 2 eps}`. If `A` is empty, the block outputs ⊥. Let `z_min = min_{i in A} z_i`, `i*` the least `i in A` with `z_i <= z_min + 2 eps`, `v = v_{i*}`, `z* = z_{i*}`.
   * (c) *First reveal.* `V[o] = v[o]` for `o < k`. For `k <= o <= L - 1` and each letter `b`, estimate `c(v ∪ {(o, b)})/h` by the mean of `X_v(Y[0, k)) M(b, Y[o])` over the reveal sample, and set `V[o]` to the letter of largest estimate (ties by `A < C < G < T`). Set `hi = L - 1`, `y_0 = 0`.
   * (d) *Relays*, for `i = 0, 1, 2, ...`:
     * *Reappearance.* For each new `o >= 1` with `o + k - 1 <= hi`, test `V[o, o + k) = v`. At the first such `o`, put `h^ = o`. If `L < h^ <= H`, the block word is the least rotation of `V[0, h^)`; otherwise ⊥. Stop.
     * If `i = J` or `hi > H + 2L`, output ⊥.
     * *Relay test* (relay sample). For `y = hi, hi - 1, ..., y_i + 1` and, at each `y`, for `j = 1, ..., min(k, hi - y + 1)`: `z_{y,j}` = the mean of `X_{V[y, y + j)}` (columns `0..j-1`). The pair is *usable* if `|z_{y,j} - z*| <= 2 eps`. Take the first `y` (the largest) that has a usable `j`, and the least such `j`. If none, output ⊥.
     * *Relay reveal* (reveal sample). For `hi < o <= y + L - 1` and each letter `b`, estimate `c(V[y, y + j) ∪ {(o - y, b)})/h` as in (c) and set `V[o]` to the letter of largest estimate. Set `hi = y + L - 1`, `y_{i+1} = y`.
2. *Vote.* Boyer–Moore majority of the `g` block words. If it occurs more than `g/2` times and is not ⊥, output it; otherwise output `A^L`.

The relay and reveal samples are the **same** reads for every relay of a block. Every estimate is a combination of integer counters indexed by the mismatch number `mm` (and, in the reveals, by column and read letter) with rational coefficients `(-1)^mm 59^{j - mm}/56^j`, compared exactly with `2 eps`, `z_min + 2 eps` and `z* ± 2 eps`.

## 3. Theorem LM

**Proposition SC (the scale is large enough).** [proved] Let `L >= 400`, `h > L`, `B >= h` and `n >= c_LM N*(B, L, 2^-u)` with `c_LM = 10^10`. Let `H_0` be the least `2^j L >= h` with `j >= 1`. Then `H_0` is affordable, and so `H >= H_0 >= h`.

*Proof.* By `X5(1)` and `X5(2)`, `n >= c_LM c_B h^4 u/L >= c_LM h^4 u/(52500 L)`, and `g <= 2u/3`. So affordability of `H_0` follows from `c_LM >= Need(L, j) := (2/3) 52500 max(N_blk, ceil(W_blk/L)) L/h_min^4`, where `h_min = L + 1` for `j = 1` and `2^{j-1} L + 1` for `j >= 2` (every term increases with `H`, so the worst `h` of scale `j` is the least). The pre-check `2^{3j} L^3 <= nL` does not bind, since `W_blk >= H^3` (verifier [B]). The affordability test is monotone in `j` (all parameters are nondecreasing in `H`; verifier [B]), so the largest affordable scale is at least `H_0`. It remains to bound `Need`.

* *Exact range.* For every `(L, j)` with `400 <= L <= 20000` and `j <= 3` (this includes every scale `H < 6400`), `Need` is computed in exact rationals. The maximum is `9.6027 x 10^9`, at `L = 404`, `j = 1` (where `k` steps from 29 to 30) [proved; verifier [C]].
* *Majorant for `H >= 6400`.* There `k >= 39` and `H >= max(6400, (5/4)^k)` (since `(5/4)^{klog(H)} <= H`), `L <= H/2`, `L >= 2k`. Use `h_min > H/2`, `N_blk L <= W_blk` (verifier [B]), `n_c := 7.6252 H q^k + 1 >= N_c`, `bitlen(X) <= log2 X + 1`, `J L <= 4(H + k) + 2L <= 6H`, `(J + 1)(k + 2L) <= 16.25 H`, `H + 2L <= 2H` and `H + 3L <= 5H/2`. This gives `Need <= Phi(k, H) := 560000 (W_maj + H/2)/H^4`, where `W_maj` is `W_blk` with `N_c, m_T, m_R, m_E, J L` replaced by those bounds (written out in verifier [C], function `majorant`). For fixed `k`, every term of `Phi` has the form `a H^{-e} (log2 H + d)` or `a H^{-e}` with `a, d >= 0`, `e >= 1`, so `Phi(k, ·)` decreases for `H >= 3`. Hence `Need <= G(k) := Phi(k, max(6400, (5/4)^k))`. Exactly: `G(39) = 5.163 x 10^9`, `G(40) = 5.003 x 10^9`, and `G` decreases on `40 <= k <= 400` [proved; verifier [C]]. For `k > 400`, at `H = (5/4)^k` (with `log2 H <= 0.321929 k`) every term of `G(k)` is `P(k) theta^k`, where `P` is a polynomial of degree at most 3 with nonnegative coefficients, possibly times one factor `log2_up(k) + c` with `c >= 13` (whose ratio from `k` to `k + 1` is below `1.001`), and `theta <= q rho/(5/4) < 0.8881`. Since `(401/400)^4 * 1.001 * 0.8881 < 1`, every term, and so `G`, decreases for `k >= 400` [proved; verifier [C]].

So `Need <= 9.61 x 10^9 < 10^10` for every `L >= 400` and every scale. ∎

**Lemma TS (two-step relay).** [proved; verifier [D] checks it on every oracle run] On every run (the relay statistics are fixed per pattern, and `V` is never overwritten), the relay starts satisfy `y_{i+2} > y_i + L - k`.

*Proof.* `y_{i+2}` was found with some `j' <= k` and `y_{i+2} + j' - 1 <= hi_{i+1}`. If `y_{i+2} + j' - 1 <= hi_i = y_i + L - 1`, then `(y_{i+2}, j')` was already usable at relay `i + 1` (the counts do not depend on the relay), and `y_{i+2} > y_{i+1}`, against the choice of the largest `y`. So `y_{i+2} > y_i + L - j' >= y_i + L - k`. ∎

**Theorem LM.** [proved; constants: verifier [B], [C]] `LMARK` satisfies (B1) and (B3): it receives only `n`, `L`, `u` and the reads, and it runs in worst-case `O(nL + L)` word-RAM work on every input. For every `L >= 400`, every `S in H_LM(L)` (any `h = |S| > L`), every integer `u >= 3`, and every `n` such that `H_0` (Proposition SC) is affordable, it outputs a rotation of `S` with probability at least `1 - 2^{-u}`. Under the promise `n >= c_LM N*(B, L, 2^-u)`, `B >= |S|`, `H_0` is affordable. So `LMARK` is raw-complete on `H_LM(L)` with `c_LM = 10^10`.

*Proof.* Fix `S in H_LM(L)`, `h = |S|`, and one block. By Proposition SC (or the hypothesis), `H >= h`, so `1/h >= 1/H = 8 eps = 2 eps_E`. Write `k = k(H)` and `k_S = k_S(h)`. Since `klog` is nondecreasing, `k >= k_S`; a pattern that occurs once stays unique when it is extended, so every start of a unique `k_S`-pattern is the start of a unique `k`-mer. The four sub-blocks are disjoint, so condition on everything before each one.

*Events.* Each fails with probability at most `2^-11`:

* (G_c) *Some candidate is an error-free copy of a unique `k`-mer.* By (KR), every arc `(x, x + L - 1]` holds a start of a unique `k_S`-pattern, hence of a unique `k`-mer. Disjoint arcs give at least `floor(h/(L - 1)) >= h/(2L)` such starts. So each candidate succeeds with probability at least `(19/20)^k/(2L)`, and all `N_c` fail with probability at most `exp(-7.6252) < 2^-11` (`7.6252 > 11 ln 2`).
* (G_T) *Every count-test mean is within `eps` of `c(v_i)/h`.* Given the candidates, the summands are iid with variance at most `rho^k` and `|X - E X| <= R^k + 1` (Lemma S). Bernstein's inequality with `m_T = B(k, eps, 4096 N_c)` gives failure at most `2/(4096 N_c)` per candidate, `2^-11` in all.
* (G_R) *For every one of the at most `h k <= H k` patterns `S[x, x + j)` (`x in Z_h`, `1 <= j <= k`), the relay-sample mean is within `eps` of `c/h`.* Bernstein with `m_R = B(k, eps, 4096 H k)` and a union bound over this fixed set, which depends on `S` only.
* (G_E) *For every one of the at most `4 h k L` patterns `S[x, x + j) ∪ {(o, b)}` (`1 <= j <= k`, `j <= o <= L - 1`, `b` a letter), the reveal-sample mean is within `eps_E` of `c/h`.* Bernstein with `r = k + 1` and `m_E = B(k + 1, eps_E, 16384 H k L)`.

The relays choose their queries adaptively from these same samples, so no per-query bound is used. (G_R) and (G_E) are events about the fixed set of all patterns of `S` (and their one-point extensions), defined before the samples are drawn. On `G_c ∩ G_T ∩ G_E`, `V` agrees with `S` by induction, so every pattern that a relay or a reveal queries lies in that set.

The block fails with probability at most `4 * 2^-11 = 2^-9` (verifier [B]).

*Decisions on the good events.* [proved; verifier [B] exactly for every `h <= H` at five values of `H`; each margin is a multiple of `1/H`]

* Count 0 gives `z <= eps < 2 eps`; count at least 1 gives `z >= 1/h - eps >= 7 eps > 2 eps`. So `A` is the set of candidates that are true `k`-mers of `S`.
* By (G_c), some candidate in `A` has count 1, so `z_min <= 1/h + eps`. Count at least 2 gives `z >= 2/h - eps > 1/h + 3 eps`. So `z_{i*} <= z_min + 2 eps` forces `c(v) = 1`: `v` occurs only at some `x_v`, and `|z* - 1/h| <= eps`.
* *Reveal.* If `P` occurs only at `x`, then `c(P ∪ {(o, b)}) = 1[S[x + o] = b]`. The estimate is at least `1/h - eps_E >= 3/(4H)` for the true letter and at most `eps_E = 1/(4H)` for the others. So the first reveal gives `V[o] = S[x_v + o]` for `o <= L - 1`.
* *Relay test.* By induction `V[o] = S[x_v + o mod h]` on `[0, hi]`, so each tested `V[y, y + j)` is the true pattern `S[x_v + y, x_v + y + j)`, whose count is at least 1, and (G_R) applies to it. Count 1 gives `|z - z*| <= 2 eps`; count at least 2 gives `z - z* >= 1/h - 2 eps > 2 eps`. So usable means unique. (KR) at `x_v + y_i` gives a unique pattern of length `j <= k_S <= k` starting in `(y_i, y_i + L - 1]` and ending at most at `y_i + L - 1 = hi`, so a usable pair exists. The relay reveal is correct as above, by (G_E).
* *Length.* `v` occurs only at `x_v`, so `V[o, o + k) = v` iff `h | o`. No false reappearance is possible, and the first one is at `o = h`, found as soon as `hi >= h + k - 1`. By Lemma TS, after `2r` relays `y_{2r} > r(L - k)`, so `hi >= h + k - 1` after at most `2 ceil((h + k - L)/(L - k)) <= J` relays, with `hi <= h + k + L - 2 <= H + 2L`. So `h^ = h`, `L < h <= H`, and the block word is `canon(S)`.

*Amplification.* Blocks are independent. The vote fails only if at least `g/2` blocks fail, with probability at most `2^g (2^-9)^{g/2} = 2^{-3.5 g} <= 2^{-1.75 u} <= 2^{-u}` (also checked against the exact binomial tails for `u <= 60`, verifier [B]).

*Work (B3).* The scale search runs at most `log2(n) + 1` scales; the pre-check `2^{3j} L^3 <= nL` keeps `H <= (nL)^{1/3}`, so `k <= klog(H) = O(log(nL))` and every parameter is a number of `O(log(nL))` words, computed in `O(log^2(nL))` word operations; this is `O(nL + L)` in total. A block: candidates `k N_c`; count test `k N_c m_T` (one mismatch count per candidate and read); relay tests at most `L` positions per relay (`y` runs from `hi` down to `y_i + 1`, and `hi - y_i = L - 1`), each costing `2k` per relay read for all lengths `j <= k` at once (prefix mismatch counts and counter updates), so `2 k J L m_R`; reveals `(J + 1) m_E (k + 2L)`; exact arithmetic `(k + 1)^2 N_c + (k + 1)^3 J L + 8 (k + 2)^2 L (J + 1)` word operations (Horner sums of `O(k)`-word numbers; `k = O(log(nL))`); reappearance checks `(k + 1)(H + 3L)` (the spelled sequence ends before `H + 3L`, and each offset costs at most `k + 1` comparisons); least rotation `(H + 2L)^2`. That is `W_blk`, and `g W_blk <= nL` by affordability. The vote costs `O(g H) = O(nL)`. Every loop is bounded by the parameters (`V` has fewer than `H + 3L` entries; relays at most `J`), on every input, including inputs that violate the promise. For `L < 400`, `u < 3` or no affordable scale, the work is `O(L)` plus the search.

*Read budget.* Proposition SC. ∎

**Remark (wrong proposals of non-members).** [judgement] Theorem LM says nothing about non-members: on a truth outside `H_LM` a block may spell a wrong word. The tournament tolerates this, since no branch needs to be sound (map §1.2).

## 4. The five questions of the packet

### 4.1 Seed length against genome length (item (i))

**Proposition SL.** [proved, except where marked]

1. *Uniqueness needs `k` of order `log_4(h/L)`.* If `S` satisfies (KR) with cap `k`, the unique patterns found from `floor(h/(L-1))` disjoint arcs are distinct strings of length at most `k`, so `floor(h/(L - 1)) <= (4^{k+1} - 1)/3`, that is `k > log_4(3(h/(L - 1) - 1)) - 1`. For random-word membership the scale is `log_4 h`: a position fails to start a unique `k`-mer with probability at most `(h - 1) 4^{-k}`.
2. *The cost does not cap `k` below the uniqueness scale.* `LMARK`'s choice `k(H) = klog(H)` (about `4.48 ln H`, which is `6.2 log_4 H`) gives an absolute read constant at every `h > L` (Proposition SC). Its two dominant costs are `k N_c m_T`, at most about `1.36 x 10^3 k L H^2 (q rho)^k (log2 L + 0.075 k + 17)`, and `2 k J L m_R`, at most about `710 k H^3 rho^k (log2 H + log2 k + 13)` (leading terms; the `R^k` and `+1` parts of the sample sizes are of lower order; the exact `W_blk` is bounded in verifier [C]). The budget is `nL >= c c_B u h^4`. With `(q rho)^{klog(H)} <= H^{0.468}` and `rho^{klog(H)} <= H^{0.238}`, both costs are `o(h^4)`.
3. [judgement, from the same two cost terms] The largest `k` for which this design keeps an absolute constant is about `min(9.58 (2 ln h - ln L), 18.8 ln h)` up to lower-order terms. At `h` near `L` this is the seed-relay note's `9.6 ln L` (its §7 item 2). That cap was a band effect: the band budget is `L^3`, while at `h >= 2L` it is `h^4/L`.
4. So **there is no limit on `h/L` from the seed length**. Split or gapped seeds, or `k`-mers unique only inside a fixed `L`-window, are not needed to decouple `k` from `h`. A pattern unique inside one window but not in `S` is useless as an anchor anyway: the count statistic has mean `c(P)/h` over all of `S` (Lemma S), and the reveal is a letter vote only when `c(P) = 1`.
5. *The real limit is geometric.* `k <= floor(L/2)`, so the relay can always read a whole pattern and still advance `L - k >= L/2` per two relays. With this cap, at least half of all words of length `h` lie in `H_LM(L)` for every `L < h <= h_typ(L) := 2^{floor(L/2)} sqrt(L)/2` [proved: if (KR) fails, (K\*) fails, so at least `L - k_S >= L/2` positions are not unique-`k_S` starts; by Markov the probability is at most `2 h^2 4^{-k_S}/L <= 1/2`]. In `log2`: `K = 2^{24.0}`, `h_typ = 2^{203.3}`, `K4 = 2^{208.2}` at `L = 400`, and `2^{48.3}`, `2^{504.0}`, `2^{514.6}` at `L = 1000` [numerical; verifier [I]]. So typical members fill `R3` except a top factor of about `2^5` and `2^{10.6}`. The class is empty for `h > (L - 1)((4^{k_S + 1} - 1)/3 + 1)` (item 1), which lies in `R4` (`2^{409.1}` at `L = 400`) [proved arithmetic; verifier [I]].

### 4.2 Coverage and reads at a marker (item (ii))

**Proposition CV.** [proved, from `X5(1)`, `X5(2)` and the read law] Under the promise at `B >= h > L`, `n >= c c_B h^4 u/L`, and the number of reads starting at any given position is `Bin(n, 1/h)` with mean at least `c c_B h^3 u/L`. At `h >= 2L` this is at least `8 c c_B L^2 u`, and it grows like `h^3/L`, not like `L^2`.

What `LMARK` uses per marker is about `m_E/h` reveal reads starting there, of which a fraction `(19/20)^k` is error-free on the anchor. At `L = 1000` [numerical; verifier [I]]:

| `h` | `k` | `N_c` | `m_T` | `m_R` | `m_E` | `m_E/h` | error-free at the marker |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2000 | 34 | 87233 | `6.26 x 10^10` | `6.26 x 10^10` | `2.33 x 10^10` | `1.17 x 10^7` | `2.0 x 10^6` |
| 5000 | 40 | 118669 | `1.38 x 10^12` | `1.47 x 10^12` | `5.38 x 10^11` | `1.08 x 10^8` | `1.4 x 10^7` |
| `10^5` | 52 | 219611 | `6.90 x 10^14` | `8.05 x 10^14` | `2.85 x 10^14` | `2.85 x 10^9` | `2.0 x 10^8` |

The need per marker grows like `rho^k h log h` (count precision `1/(8H)` with `H < 2h`), the supply like `h^3/L`. So coverage never binds at any `h/L` [proved, Proposition SC]. The large sample sizes come from the worst-case variance bound `rho^k`; for most truths the variance is near `rho^k/h` (verifier [H] runs with samples 25 to 150 times smaller than Bernstein's).

### 4.3 Relays (item (iii))

[proved, Theorem LM and Lemma TS] At most `2 ceil((h + k - L)/(L - k)) <= 4h/L + 2` relays are made. They all share one relay sample and one reveal sample. The events (G_R) and (G_E) are uniform over every pattern of `S` that a relay can query (`h k` anchors and `4 h k L` extensions), so all relays are right at once with probability at least `1 - 2^-10`. The cost of this uniformity is the factor `bitlen(4096 H k)` or `bitlen(16384 H k L)` in the sample size, that is a logarithm, in place of `ln(h/L)` per relay. Fresh samples per relay would cost a factor `h/L` in reads and are not needed. Time: `2 k J L m_R + (J + 1) m_E (k + 2L) = O(k H m_R + H m_E)`, within `W_blk`.

### 4.4 The length (item (iv))

[proved, Theorem LM] The first anchor `v` occurs once, so its first reappearance in the spelled sequence is at offset exactly `h`, and nothing earlier can match. This needs only `H >= h`, which Proposition SC gives from the yardstick, and the relay cap `J`. No count has to resolve `h`: as a by-product, `z*` estimates `1/h` within `1/(8H)`.

Why the scale is read off `n` here although the `LWSEP` note rejected that: there the class threshold `tau` grew with `log H`, so a scale taken from `n` would have made the class depend on `n`. Here the class does not depend on `H` at all. The count decisions are exact integers at every `H >= h`, and uniqueness is monotone in the pattern length, so a larger `k(H) >= k_S(h)` loses no member [proved]. The relay test tries every length up to `k`, which is what keeps the reach condition at `k_S(h)` rather than at `k(H)`.

### 4.5 Do `LWSEP` and `LMARK` cover `R2-gray`? (item (v))

No. [proved, from the witnesses of §6] At `L = 1000` there are truths in `C_506(L)` with `2L <= h < K`, `dmin < min(tau_LW, tier)` and a gray profile (`d_s` runs from 1 to above 700 along one shift), which lie outside `H_LM` and outside every other row: `O1` (an exact repeat of `L - 1` letters) and `O2` (a mosaic of overlapping copied pieces plus a 900-letter repeat; it has (W1)).

## 5. What the class contains

### 5.1 General members and containments

* [proved] Every word with all `k_S(h)`-mers distinct; for random words, all but a fraction `h^2 4^{-k_S}/2 <= 2 h^{-4.21}` while `k_S = klog(h)` (`k + 1 > log_{5/4} h`, so `4^{k+1} > h^{ln 4/ln(5/4)} = h^{6.2126}`); and the typical range of §4.1 item 5.
* **Proposition CT (band containment).** [proved; verifier [I], `400 <= L <= 10^5`] The seed-relay note's class `H_SR(L)` is contained in `H_LM(L)`. *Proof.* `SEEDR`'s (K) gives, after every `x`, a start `y in [x + 1, x + ell_SR]` of a unique `k_SR`-mer, `k_SR = klog(L) <= k_S(h)`, `k_SR <= L/2`. It ends at `y + k_SR - 1 <= x + ell_SR + k_SR - 1 <= x + L - 1`, since `ell_SR = L - k_SR + 1 - Delta` with `Delta >= 1`. ∎ So `LMARK` supersedes `SEEDR` on the band.
* [proved; verifier [E]] The seed-relay note's (W1) counterexample `E4` (`h = 1900`, a 900-letter exact repeat, rebuilt from that note's construction with `random.Random(506)`) lies in `H_LM(1000)`: its longest run of non-unique 30-mers is 875 (`>= ell_SR = 842`, so outside `H_SR`), and of non-unique `k_S = 33`-mers 872, below `L - k_S = 967`.
* [proved] An exact repeat `S[a, a + r) = S[b, b + r)` with `r <= L - 2` does not break (KR) when the `k_S`-mers starting at `a - 1`, `b - 1`, `a + r - k_S + 1` and `b + r - k_S + 1` occur once (for example, when both flanks differ and the rest of the word has no other repeat of length `k_S`). The non-unique starts inside each copy then form a run of `r - k_S + 1`, and consecutive unique starts are at most `r - k_S + 2 <= L - k_S` apart, which is (K\*). That is the same limit `r <= L - 2` as (W1).
* [proved] (KR) does not depend on window distances, so it holds for near powers and near-constant words with any spectrum, as long as unique short patterns recur within each read length.
* [judgement] `H_LM` and `H_LW` are not comparable: random words lie in both; near-repeats with `dmin < tau_LW` lie only in `H_LM`; a mosaic stretch with large `dmin` would lie only in `H_LW` (not computed).

### 5.2 Explicit members outside every existing row, `2L <= h < K`

[numerical: exact computations on four specific words, verifier [E]; outside-row facts proved from them] `L = 1000`, `tier = 289`, `K = 3.38 x 10^14`. "Close pair" is one explicit window pair `(W_x, W_y)` whose distance bounds `dmin` from above.

| Word | Construction | `h` | `k_S` | longest non-unique `k_S` run | close pair `d` | `tau_LW(L, h)` | relays (one oracle run, seed-dependent) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `M1` | uniform word (`random.Random(5061)`), `S[2500, 3400) := S[0, 900)` | 5000 | 38 | 863 | 74 (`W_0`, `W_2500`) | 223 | 5 |
| `M2` | uniform word (`Random(5062)`), `S[3000, 5000) := S[0, 2000)`, then 5 letters changed at `3200 + 400t` | 6000 | 38 | 362 | 2 (`W_0`, `W_3000`) | 223 | 7 |
| `M3` | counter word `C_10`: blocks `GG code(i)`, `code(i)` = `i` in 10 binary digits over `{A, C}`, `i = 0..1023` | 12288 | 42 | 0 | 84 (`W_0`, `W_6144`) | 230 | 12 |
| `M4` | `A^300 c_t` for the first 13 four-letter words `c_t` over `{C, G, T}` | 3952 | 37 | 269 | 4 (`W_0`, `W_304`) | 216 | 4 |

All four have (W1) and (KR), `2L <= h < K`, `L >= 400`, more than one non-majority letter, and a window pair closer than `min(tau_LW, tier, 2L/5 - 1)`. So they lie outside `W_band`, `H_gamma3`, `D1`, `H_LW` and `SHORT`. Every other row lives at `h < 2L` (`WSEP`, `SEEDR`, `MR`, `NPOW`, the markers; `TWIN` is retired at `cb7f6336`), at `h = L`, or at `h >= K`. So all four lie outside every existing row [proved, from the computed facts]. Shapes:

* `M1`: a local exact repeat; `d_{2500}` takes every integer in `[73, 745]` (verifier [E]), so it is gray.
* `M2`: a local near-repeat with sparse mismatches; `d_{3000}` takes every integer in `[2, 755]` (verifier [E]). This is the `R2-gray` shape of the `LWSEP` note, Proposition GB.
* `M3`: a near square: `code(i)` and `code(i + 512)` differ only in their top bit, so `d_{6144}(x) in {83, 84}` for every `x`. This is the `R2-gap` case `p = 2` that the `LWSEP` note recommends as the next packet; `M3` has distinct `(L-1)`-windows and a one-letter defect every 12 positions.
* `M4`: near-constant (`98.7%` `A`); `D1 = {a^{h-1} c}` is the only earlier row for near-constant truths at `h >= 2L`.

Every member also passes the exact-oracle run of `LMARK` at the theorem's own `k(H)`, `eps`, `eps_E`, with every estimate moved adversarially inside its proved tolerance (verifier [D], [E]).

### 5.3 A member in `R3` outside every `R3` row

**Proposition R3M.** [proved; arithmetic checked by verifier [F]] Let `L = 400` and `S = C_20`, the counter word of the blocks `GG code(i)`, `code(i)` = `i` in 20 binary digits over `{A, C}`, `i = 0, ..., 2^20 - 1`; `h = 22 * 2^20 = 23068672`.

1. `S in H_LM(400)`: `G` occurs only in the separators, so `GG` occurs exactly once per block, and each full block `GG code(i)` occurs once. Every 43 consecutive letters contain a full block, so every pattern of length 43 is unique. `k_S(h) = 75 >= 43`, and (KR) holds with `y = x + 1`, `j = 43`.
2. `K(400) = 16356417 <= h < 64 K <= K4(400)`, so `S in R3`; and `h^4 < L 4^L`, so `S` fails (D) of [x7-q3-506.md](x7-q3-506.md) §2: `S in Res400`, outside `H7^Q` for every `Q` and outside the monotone lap ([monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)). The arms of [x7-residual-506.md](x7-residual-506.md), [x7-tail-506.md](x7-tail-506.md) and [x7-multi-506.md](x7-multi-506.md) run only when `4^L <= n/4` at the given `n`, which is not a property of `S`; as rows of the map they need (D) [judgement on how the map counts those arms].
3. `d(W_0, W_{h/2}) = 19 < min(tau_LW(400, h), tier(400)) = min(200, 127)`, since `code(i)` and `code(i + 2^19)` differ in one letter per block. So `S` is outside `H_LW`, `H_gamma3` and `W_band`. `h < K4`, so it is not an `R4` row, and `L >= 400`, so not `SHORT`.

So `LMARK` lists explicit `R3` truths of `Res400` that no existing row lists. A scaled copy, `C_8` at `L = 400` (`h = 2560`), passes the exact-oracle run (verifier [F]).

## 6. What is left, and precise obstructions

**Corollary LM-1 (remainder at `h >= 2L`).** [proved, set algebra on the map's rows, the `LWSEP` note's Corollary LW-1 and Theorem LM] At `L >= 400`, an unlisted truth `S` with `2L <= h < K` has `dmin(S) < min(tau_LW(L, h), tier(L))`, is not `a^{h-1} c`, and fails (KR): some position `x` is followed, within one read length, by no unique pattern of length at most `k_S(h)` that ends inside that read length. In the band, the same holds with the band rows in place of `LWSEP` (Theorem LM; by Proposition CT, `SEEDR` adds no truth).

**Proposition OB (obstructions).**

1. *Branching truths.* [proved] `H_LM ⊆ (W1)` (Lemma KR1), while `C_506(L)` contains truths without (W1). **Lemma TL (two loops).** [proved; verifier [D] by brute force on all binary words with `h <= 12`] If exactly one `(L-1)`-window of a primitive `S` is repeated, and it occurs exactly twice, then the own-length spectrum fibre of `S` is a singleton. *Proof.* The de Bruijn multigraph of the `L`-mers has one vertex of in- and out-degree 2 and all others of degree 1, so it is two cycles through that vertex. Its Eulerian circuits traverse the two cycles in either order, and both orders spell rotations of one cyclic word. ∎ The brute force also finds primitive words with two repeated `(L-1)`-windows whose fibre is not a singleton (964 of them), so the hypothesis matters. *Witness `O1`* [numerical facts, verifier [G]]: `L = 1000`, a uniform word of length 5000 (`Random(5071)`) with `S[2500, 3499) := S[0, 999)` and the flanks made to differ. Exactly one `(L-1)`-window is repeated, twice, so `O1 in C_506(L)` by Lemma TL; `d(W_0, W_2500) = 1`; `d_{2500}` runs from 1 to 743. It lies outside every row.
2. *One-way relays cannot cross a repeat of `L - 1` letters.* [proved] In `O1`, the left flank of a copy (position `2499`) and its right flank (`3499`) are `L + 1` positions apart, so no read, and no pattern of span at most `L`, contains both. Every pattern that contains the right flank's letter and lies within one read starts inside the repeat or after it. A relay that only reveals from unique anchors therefore has, inside the copy, only anchors of count 2. The truth is still determined (Lemma TL), but by the global arrangement, not by any local unique pattern. [judgement] A branch for such truths needs a de Bruijn branch-resolution step, not a better seed.
3. *(W1) without short unique patterns.* [numerical facts, verifier [G]] *Witness `O2`*: `L = 1000`, a uniform word of length 7000 (`Random(5072)`), `Z = S[0, 1200)`, with `Z[0, 600)`, `Z[300, 900)`, `Z[600, 1200)` copied to `1500`, `2500`, `3500`, and `S[4500, 5400)` copied to `5800`. It has (W1), so `O2 in C_506(L)`. Every pattern of at most 300 letters inside `Z` lies in one copied piece, so (KR) fails at `x = 0`; the longest run of non-unique `k_S = 39`-mers is 1164 `>= L - k_S`. `d(W_4450, W_5750) = 81 < tau_LW = 223`, and `d_{1300}` runs from 72 to 764. It lies outside every row.
4. *Emptiness.* [proved] §4.1 item 5: the class is empty beyond `(L - 1)((4^{k_S+1} - 1)/3 + 1)`, which is in `R4`, where `G*` already lists every truth.

## 7. How this changes the map

* **New row** of the map's §2.1 table:

| Regime of the truth | Listed by (raw-complete, fast) | `c_q` | Source (audit state) |
| --- | --- | --- | --- |
| `h > L`, `L >= 400`, (KR): after every position, within one read, a once-occurring pattern of at most `k_S(h) = min(floor(log_{5/4} h), floor(L/2))` letters that ends inside that read (any distance spectrum; band, `R2`, `R3`, `R4`) | **`LMARK` (new)** | `10^10` | **Theorem LM** (this note, audited) |

* **Band (`L < h < 2L`).** `H_SR ⊆ H_LM` (Proposition CT), and `E4` is now listed. `SEEDR` and Proposition CT are both audited, so `SEEDR` can be retired in favour of `LMARK`; this note does not retire it, and both stay counted. The band's unlisted truths fail (KR) as well as the band rows [proved, set algebra].
* **`R2` at `h >= 2L`.** The open row becomes Corollary LM-1. Within it, the `LWSEP` note's split changes as follows [proved for the listed shapes; judgement on the description]:
  * `R2-gap` (near powers, near-constant): listed when the defects are dense and locally distinct (`M3`, a near square; `M4`, near-constant). Still open when unique short patterns are further apart than a read, for example near powers with sparse defects or near-constant words whose defect contexts repeat.
  * `R2-gray` (local near-repeats): listed when mismatch-free stretches are at most about `L - 2` long (`M1`, `M2`). Still open for exact repeats of `L - 1` letters or more (`O1`) and for mosaics (`O2`).
* **`R3`.** `H_LM ∩ R3` is non-empty, contains half of all words up to `h_typ(L)` (§4.1), and contains explicit `Res400` truths outside every `R3` row (Proposition R3M). So `LMARK` closes part of the map's open `R3` row (`Res400`). Whether `H_LM ∩ R3` meets the `not (D)` part substantially beyond counter-like and random-like words is [judgement].
* **Family size.** At `1b7720a2` the merged fast family is `k = 42` (the near-power note's `40`, plus `SEEDR` and `LWSEP`, both merged and audited; `LWSEP` note §6). `LMARK` adds one: `k = 42 + 1 = 43`. With `LMARK` replacing `SEEDR` it would be `42`; Proposition CT is audited, so that replacement is allowed, but this note keeps both counted, `k = 43`. Both are within Proposition LC-K's `k <= 128`, with `R(43) = 71.7996 + 6 log2(43/16) <= 80.36` [proved, by the map's formula]. `c_LM = 10^10` is far below `SHORT`'s `2^4140`, so `C = max(18 max_q c_q + 1, C_LO(k))` is unchanged [proved].
* **Fast contests (FC).** [proved, imported: map §2.6] Listed truths of size at most `(1 - 10^-6)(1 - 1/C) C/R(k)` are resolved by the cheap phase, and all of them when `L <= 2.9 x 10^9`. So, by Corollary LIST-END, the length-blind `O(nL)` target holds on `H_LM` in those ranges.

## 8. Verifier

[verify_506_long_genome_marker_proposer.py](verify_506_long_genome_marker_proposer.py) (standard library, `python3 -I`) prints `OK: 62612 checks passed (10 blocks) ...` in about 15–20 s. `--mutate` replaces one claim in each block by a false variant; every block then fails, it prints `MUTATION: 10/10 blocks caught` and exits 1. Blocks:

* **[A]** `K M = I`; the second moments `rho` and `59/3136`; `R < rho`; `E[X_P | s] = 1[P occurs at s]`, `E[X_P^2 | s] <= rho^{|P|}` and `E X_P = c(P)/h` by full noise enumeration for contiguous prefix patterns, with and without one extra point, on random small words; the closed form of `X` and `|X| <= R^r`.
* **[B]** The decision margins exactly for every `h <= H` at `H in {20, 40, 800, 1600, 6400}`; `7.6252 > 11 ln 2`; the block failure `2^-9`; the vote bound and exact binomial tails for `3 <= u <= 60`; monotonicity of `N_blk`, `W_blk` and `k` in the scale; `k <= L/2`; `N_blk L <= W_blk`; `W_blk >= H^3`; `J` against the relay count; `klog` values.
* **[C]** `c_LM = 10^10`: `Need(L, j)` exactly for every `(L, j)` with `400 <= L <= 20000` and `j <= 3` (this includes every scale `H < 6400`; maximum `9.6027 x 10^9` at `(404, 1)`); the majorant region (`k >= 39`, `H >= max(6400, (5/4)^k)`), the majorant dominating the exact value at sample points, `G(k)` exactly for `39 <= k <= 400` (at most `5.163 x 10^9`, decreasing from `k = 40`), and the tail ratio.
* **[D]** Lemma KR1 by brute force (18294 (word, `L`, cap) triples with (KR)); Lemma TL by brute force (5738 words with one `(L-1)`-window repeated twice; 964 primitive words with two repeated windows and a larger fibre); 248 exact-oracle runs of `LMARK` on random members (half with a planted exact repeat of at most `L - 2` letters) at `L in {12, 16, 24, 40, 60}`, at the least scale and at a scale four times larger, with estimates moved to `±eps` or randomly inside the tolerance and kept fixed per (pattern, sample), as with one shared sample: every run returns `canon(S)`, satisfies Lemma TS and the relay count, and stays within `W_blk` by a work counter (relay positions, reveal rounds and letters, reappearance comparisons, rotation length); one run on a member longer than the scale (`L = 48`, `h = 576`, `H = 96`) is refused at the relay cap with reappearance work `4263`, above `(k + 1)(H + 2L) = 4032` and within `(k + 1)(H + 3L) = 5040`.
* **[E]** `M1`–`M4` and `E4` at `L = 1000`: (W1), (KR), the close pairs, `tau_LW`, `tier`, `K`, `D1`, the oracle runs with their work counters, the gray profiles of `M1`, `M2` (exactly `[2, 755]`) and `M3`, `E4`'s markerless runs.
* **[F]** Proposition R3M: the counter word `C_20` built in full (23 MB), the separator facts, `k_S = 75`, `K(400)`, `64K > h`, `h^4 < L 4^L`, the close pair 19, `tau_LW(400, h) = 200`; the oracle run on `C_8`.
* **[G]** `O1` and `O2`: the repeated-window counts, primitivity, (W1), the (KR) violations (for `O2` at `x = 0`), the close pairs, the gray profiles.
* **[H]** [numerical] `LMARK` with real noisy reads at `L = 10` (`h = 20` at `H = 20`; `h = 27` with a planted 6-letter repeat at `H = 40`), with the theorem's thresholds and decision rules but reduced samples (`N_c = 60`, `4 x 10^4` or `1.2 x 10^5` reads per sample). Both runs return `canon(S)`; in a separate check, 24 of 24 runs over 12 seeds did. This checks the code path and the exact arithmetic, not the constants.
* **[I]** Proposition CT for `400 <= L <= 10^5`; `4^{k+1} > h^{6.21}`; the `R3` numbers of §4.1 item 5 at `L = 400, 1000, 4000`; the read-start table of §4.2.
* **[L]** Every relative link of this note resolves in `docs/research/`.

Not checked: the imported results (`X5`, Lemma S's derivation beyond the enumeration, (W1) ⇒ `C_506`, Bernstein's inequality itself, the map's rows and LO-CP), and a full `LMARK` block with real reads at the theorem's sample sizes (about `3.4 x 10^12` reads at `L = 1000`, `h = 5000`).

## Audit

Independent audit: [long-genome-marker-proposer-506-review.md](long-genome-marker-proposer-506-review.md), verdict **PASS with repairs R-LM-1..R-LM-8** (all low; Theorem LM correct as stated, with `c_LM = 10^10`, block failure `2^-9` and worst-case `O(nL)` work on every input; Proposition SC, the shared-sample events (G_R) and (G_E), Lemma TS, Lemmas KR1 and TL, Proposition CT, Proposition R3M and every number given for `M1`–`M4`, `E4`, `O1`, `O2` and `C_20` correct), audit checker [verify_506_long_genome_marker_proposer_audit.py](verify_506_long_genome_marker_proposer_audit.py). The review was written against `cb7f6336`, where the seed-relay and `LWSEP` notes were audited but not merged. Both have since been merged ([gradual-near-repeat-506.md](gradual-near-repeat-506.md) and [long-genome-separated-proposer-506.md](long-genome-separated-proposer-506.md), at `1b7720a2`), which makes the merged fast family `42` before this note. The family count is restated on that basis (§7); the review's own text is kept as written. All repairs are applied above:

* **R-LM-1 (low; work bound).** `W_blk`'s reappearance term is `(k + 1)(H + 3L)` (§2; §3, *Work (B3)*), and Proposition SC's majorant uses `H + 3L <= 5H/2`. The printed constants do not change at the digits shown. Verifier `params` and `majorant` use the repaired term.
* **R-LM-2 (low; Proposition SL item 2).** The two dominant costs are stated with the review's bounds: `1.36 x 10^3 k L H^2 (q rho)^k (log2 L + 0.075 k + 17)` and `710 k H^3 rho^k (log2 H + log2 k + 13)`, leading terms, with the exact `W_blk` bounded in verifier [C].
* **R-LM-3 (low).** The plain-words summary and Ledger result 3 say "on average": reads per start are `Bin(n, 1/h)`, whose mean is the bound.
* **R-LM-4 (low).** (KR) is stated in the explicit-offset form `y = x + t`, `t >= 1`, `t + j <= L` (§1).
* **R-LM-5 (low).** After (G_E), two sentences say why adaptively chosen relay queries are covered by the fixed-set events; Lemma TS holds on every run, not only on the good event.
* **R-LM-6 (low).** The exact-repeat bullet of §5.1 names its hypothesis on the four flanking `k_S`-mers; the last sentence of Proposition OB item 2 is [judgement]; §5.2 records that `TWIN` is retired at `cb7f6336`; Corollary LM-1 cites Theorem LM for the band and Proposition CT only for `SEEDR` adding no truth; the §5.2 relay column is marked as one seed-dependent oracle run.
* **R-LM-7 (low).** §5.1 gives the one-line proof `4^{k+1} > h^{ln 4/ln(5/4)} = h^{6.2126}`; verifier [I] tests the exponent `6.21`.
* **R-LM-8 (low; verifier).** [C]'s empty loop is dropped and §3 and §8 describe the exact range as `400 <= L <= 20000`, `j <= 3`; [D]'s dead mutant line is dropped; the oracle keeps one fixed estimate per (pattern, sample), as with a real shared sample; a work counter is checked against `W_blk` on every oracle run, and [D] runs a member longer than the scale (`L = 48`, `h = 576`, `H = 96`), which is refused at the relay cap after reappearance work above `(k + 1)(H + 2L)` but within `(k + 1)(H + 3L)`; [E] checks `M2`'s profile as exactly `[2, 755]`; [G] checks `O2`'s violation at `x = 0`. With the fixed estimates the oracle draws its perturbations in a different order, so [D] now makes 248 runs (was 246); the relay counts of §5.2 are unchanged.

**Provenance.** `SEEDR` and `LWSEP` are merged and audited on `optimal-noisy` (at `1b7720a2`), and the merged family is `k = 42`. `LMARK` adds one branch: `43`. Proposition CT, which shows `H_SR ⊆ H_LM`, is audited (review §2), so `SEEDR` can be retired, which would make the family `42`. This note does not retire it: both are counted, `k = 43` (§7).

Audit checker: one change, recorded here. It implemented the note's original `W_blk` term `(k + 1)(H + 2L)` in its parameter function and its own majorant, and its [C] check for R-LM-1 added `(k + 1) L` to that. It now uses the repaired term `(k + 1)(H + 3L)` (and `H + 3L <= 5H/2` in its majorant), and the [C] check compares the repaired maximum with the original term (relative change below `10^-9`, still `9.6027 x 10^9` at `(404, 1)`). Block [E] also checks the reappearance work against `(k + 1)(H + 3L)`, on every run and on its long input. It prints `OK: 119154 checks passed` (one check more than the review's `119153`), and `--mutate` is caught by all 9 blocks. Its other blocks check mathematics that the repairs leave unchanged, so no other check changes.

## Ledger

**Question.** Extend the marker/relay idea of the seed-relay note to `h >= 2L`, up to and into `R3`, with a class defined by a property of `S` alone. Settle: (i) whether the `k`-mer length needed for uniqueness in long genomes fits under the test-cost cap; (ii) what per-window coverage means for reads at a marker; (iii) relay count, per-relay failure and time; (iv) the length from the marker's reappearance; (v) whether `LWSEP` plus this covers `R2-gray`. Give exact constants, failure probabilities, `O(nL)` time, read count in units of `N*`, explicit members outside every row, and obstructions.

**Result.**

1. **Theorem LM.** `LMARK` is raw-complete in worst-case `O(nL)` on `H_LM(L)` (condition (KR)), for every `h > L` and `L >= 400`, with `c_LM = 10^10`, block failure `2^-9` and total failure `2^{-3.5 ceil(u/2)} <= 2^-u`. It takes its precision from `n` (the largest affordable scale `H`); `H >= h` follows from `X5(2)` (Proposition SC).
2. (i) The cost cap is not binding at any `h/L`: the budget grows like `h^4/L`, and `k = log_{5/4} H` costs `O(h^{3.47} polylog)`. The band cap `9.6 ln L` was a band effect. The limit is geometric (`k <= L/2`): half of all words are members up to `h_typ(L) = 2^{L/2} sqrt(L)/2`, inside `R3`, and the class is empty in `R4` (Proposition SL).
3. (ii) The mean number of reads per start is at least `c c_B h^3 u/L`; the method needs about `rho^k h log h` per marker (Proposition CV).
4. (iii) At most `4h/L + 2` relays, all on one shared sample with one uniform event; the cost is a logarithm.
5. (iv) The length is exact from the reappearance once `H >= h`.
6. (v) No: `O1` and `O2` are explicit truths outside `H_LW ∪ H_LM` and every other row.
7. Members outside every existing row: `M1`–`M4` at `2L <= h < K`, the `R3` counter word `C_20` (Proposition R3M); `H_SR ⊆ H_LM` and `E4 in H_LM` in the band.
8. Map: one new row, family `42` to `43` (`42` if `LMARK` replaces `SEEDR`; both kept here), the `R2`-open row becomes Corollary LM-1, part of `Res400` listed.

**Epistemic class.**

* [proved]: Lemmas KR1, TS, TL; Proposition SC (exact range and majorant checked by the verifier); Theorem LM with its constants; Proposition SL items 1, 2, 4, 5; Proposition CV; §4.3, §4.4; Proposition CT; the general-member statements of §5.1 except the last; Proposition R3M items 1 and 3 and the `(D)` part of item 2; Corollary LM-1; Proposition OB items 1, 2 and 4; the family count and the imported FC ranges.
* [numerical]: the facts about `M1`–`M4`, `E4`, `O1`, `O2` (exact computations on specific words), the parameter and read-start tables, the `R3` numbers, the oracle and real-noise runs.
* [judgement]: Proposition SL item 3 (the approximate cap); how the map counts the `R3` arms; non-comparability of `H_LM` and `H_LW`; the description of what stays open; the next steps.

Independently audited (PASS with repairs R-LM-1..R-LM-8, §Audit). Not Lean-checked.

**Evidence.** The proofs above; the verifier (`OK`, 10 blocks; `--mutate` fails all 10); the audit [long-genome-marker-proposer-506-review.md](long-genome-marker-proposer-506-review.md) and its checker [verify_506_long_genome_marker_proposer_audit.py](verify_506_long_genome_marker_proposer_audit.py); the cited merged notes (the map, the marker-relay note with its review [almost-constant-proposer-506-review.md](almost-constant-proposer-506-review.md), [composition3-promise-506.md](composition3-promise-506.md), [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) for `X5(2)`, [x7-q3-506.md](x7-q3-506.md) for `Res400`, [middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md) for `W_band`, [dense-long-read-sound-506.md](dense-long-read-sound-506.md) for `R4`, [short-read-shared-verify-506.md](short-read-shared-verify-506.md) for `SHORT`); the merged and audited seed-relay and `LWSEP` notes ([gradual-near-repeat-506.md](gradual-near-repeat-506.md), [long-genome-separated-proposer-506.md](long-genome-separated-proposer-506.md)) for the rows compared.

**Failed approaches.**

* *`k` fixed by `L` (`k = klog(L)`).* Fine for cost, but random words stop being members once `h^2 4^{-k}` is large, that is near `h = L^{3.1}`; far below `K`.
* *A scale loop `H = 2L, 4L, ...` that accepts at the first scale where blocks agree* (as in `LWSEP`). At a scale below `h`, counts are not resolved, non-unique anchors pass the count test, and their reveals are consensus words. No lower-scale safety lemma was found. Replaced by the largest affordable scale, which needs no lower-scale safety and is allowed because the class does not depend on `H`.
* *Relays with one pattern length `k(H)` in a fixed arc of `0.8 L`* (as in `SEEDR`). Since `k(H)` grows with `n`, the class would depend on `n`. Trying every length up to `k` and taking the farthest usable anchor fixes this and widens the class to (KR).
* *Fresh samples per relay.* Correct but `h/L` times more reads; one shared sample with a union over all patterns of `S` suffices.
* *Split or gapped seeds to decouple `k` from `h`.* Not needed for cost (§4.1). They would help with mosaics such as `O2` (a two-block pattern of span 300 to 600 straddles the pieces), at an advance of `L - span` per relay; not done here.
* *Uniqueness inside a fixed window.* Useless as an anchor: counts average over all of `S`.

**Recommended next packet.**

1. *(Done.)* The independent audit of Theorem LM (Proposition SC, the shared-sample events (G_R), (G_E), Lemma TS), with an independent checker: PASS with repairs R-LM-1..R-LM-8 (§Audit).
2. **Branch resolution for exact repeats of `L - 1` letters or more** (`O1`). Truths with one repeated `(L-1)`-window twice are in `C_506` (Lemma TL). Target: relay to both copies' left flanks, reveal both right flanks from the counts of `(repeat suffix, flank)` patterns, and use the forced cyclic arrangement. This is the de Bruijn branching that the benchmark permits.
3. **Two-block markers** for mosaics (`O2`): a fixed small set of spans `s <= L/2`, the same exact count test and reveal, advance `L - s`. Target class: every read-length stretch contains a unique pattern with at most two blocks of `k_S/2` letters each.
4. The family edit (`42` to `43`) in the map's §3.6 count, and the decision whether to retire `SEEDR` (allowed, since Proposition CT is audited; that would make the family `42`).

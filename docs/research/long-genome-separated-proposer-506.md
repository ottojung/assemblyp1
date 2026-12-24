# Length-adaptive window-separated proposer for genomes at least twice the read length: `R2_open` at `h >= 2L` shrinks to the near-repeat truths (#506, exactly `epsilon = 1/20`)

Status: research note; independently audited (PASS with repairs R-LW-1..R-LW-6, see [long-genome-separated-proposer-506-review.md](long-genome-separated-proposer-506-review.md)); repairs applied; not Lean-checked. 2026-12-24, written against `origin/optimal-noisy` at `71f71469` and re-checked at `cb7f6336` (read-only clone, depth 80); repaired at `8c6bc8ad`, after the merge of the seed-relay note. It uses the merged and audited [list-completeness-map-506.md](list-completeness-map-506.md) (the map), [near-repeat-bootstrap-506.md](near-repeat-bootstrap-506.md) (the bootstrap note) and [almost-constant-proposer-506.md](almost-constant-proposer-506.md) (the marker-relay note). It also uses the merged and audited [near-power-proposer-506.md](near-power-proposer-506.md) (the near-power note; band and `h = L` only), which retires `TWIN`, sepgen and `TWIN0` and sets the fast family to `k = 40`, and the merged and audited [gradual-near-repeat-506.md](gradual-near-repeat-506.md) (the seed-relay note; band only), which adds `SEEDR` and sets the fast family to `k = 41`. It takes the map's open row "`R2`, outside the rows above: for `h >= 2L`, no square-root-scale generator" and the map's §2.4 suggestion "a length-adaptive stopping rule is the natural extension". It proves one new raw-complete `O(nL)` proposer, `LWSEP` (Theorem LW), a remainder statement (Corollary LW-1), the gap structure at every length (Proposition ST-L) and a gray-band lemma (Proposition GB). No leaf label is changed, no merged note is edited, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]. [proved] means proved here, or composed here from cited results at their stated scope. Links are relative to `docs/research/`.

## Plain-words summary

The question is about true genomes that are at least twice as long as a read. For those, the map had a proposer only when every two read-length stretches of the genome differ in a large share of their letters: about 26% to 40% of the read length, depending on the read length. For the near-full band (genome shorter than two reads) a sharper proposer exists: it only needs the stretches to differ in about `sqrt(L log L)` letters, which is about 20% at read length 1000 and about 6% at read length 10,000. It could not be used for longer genomes, because it had to know an upper limit on the genome length in advance.

Three facts settle this.

1. **Reads are plentiful, not scarce.** The brief worried that only about `h log h / L` reads might be available, which would leave most stretches without a single read starting there. That figure is right for one fixed genome, but the yardstick is a worst case over all genomes up to the given length. That worst case includes pairs of genomes whose lengths differ by one, and those need about `h^4 / L` reads. So every stretch of a long genome is read, on average, at least a constant times `L^2` times. The real limits are time and how far apart the stretches are, not coverage.
2. **The length can be found by trying sizes.** The new method tries genome-length limits `2L, 4L, 8L, ...` in turn. At each limit it uses only a small random sample of reads, enough for that limit, and runs the old sorting step: compare each read with a few "seed" reads, group reads that look alike, clean each group by a letter-by-letter vote, and chain the cleaned stretches by their overlaps. If the limit is too small, the run refuses: either there are more groups than the limit allows, or the chain does not close. It never returns a wrong genome, except with tiny probability. The first limit that is large enough returns the genome. The work grows by a factor of four from one limit to the next, so the total work is at most 4/3 times the last try, and that is within the time budget.
3. **The price is a slowly growing cut-off.** At limit `H` the sorting has to be right for about `(H log H)^2` read pairs, so the cut-off grows like `sqrt(L log h)`. For read length 1000 it is 207 letters near `h = 2L`, 216 up to `h = 4L`, 265 at `h = 1000 L`, and 382 at the top of the middle band (`h` about `10^14`).

What is proved:

* `LWSEP` is a raw-complete `O(nL)` proposer, with read constant `1.6 x 10^6` (`6.5 x 10^4` at `L >= 400`), for every genome longer than a read whose read-length stretches pairwise differ in at least `tau_LW(L, h)` letters. The cut-off depends only on `L` and the genome length `h`, so the class is a property of the genome alone.
* It adds genomes that no merged proposer lists. Two explicit examples at read length 1000 (lengths 2500 and 5000) have closest stretches 246 and 245 letters apart, between the new cut-off (216 and 223) and the old one (289). One of them has a local approximate repeat, not a repeating structure of the whole genome.
* The new cut-off is below the old one, so new members can exist, at `h = 2L` for `L = 451` and every `L >= 457`, and at `h > 2L` for `L = 494, 495, 496` and every `L >= 501` (checked to `L = 4000`). At read length 1000 the cut-off stays below the old one up to `h` of about `3 x 10^7`, and at read length 10,000 up to about `10^102`; the top of the middle band is about `10^119` there. New members are exhibited only at read length 1000 (two words, below).

What stays open at `h >= 2L`:

* genomes in which two read-length stretches differ in fewer letters than the new cut-off (or than the old one, where that is smaller): a near-repeat of read length;
* among them, the near-repeats that extend all around the genome (near squares and other near powers) look closest to closure. The bootstrap note's method should carry over, but one safety step of the length search is not yet proved for it;
* local near-repeats, such as one approximate copy of a stretch elsewhere in the genome. Their stretch distances pass through every value between "near" and "far" (Proposition GB), so no fixed cut-off can sort them cleanly.

## 0. Conventions

As in the map §0 and the bootstrap note §0. `L >= 2` is the read length. A truth `S in C_506(L)` has length `h = |S| >= L`. `W_x` (`x in Z_h`) are its cyclic length-`L` windows, `d_s(x) = Hamming(W_x, W_{x+s})` and `dmin(S) = min_{s != 0, x} d_s(x)`. `u >= 3` is the confidence exponent, `t = u`. Channel: `K(a|a) = 19/20`, `K(b|a) = 1/60`, `lambda = 14/15`, `p0 = 29/300`, `q1 = 871/900 = p0 + lambda^2`, `sigma2 = 7859/90000 = p0(1 - p0) >= q1(1 - q1)`. `c_B >= 1/52500` is the `X5(2)` constant ([composition3-promise-506.md](composition3-promise-506.md) §X5). Raw completeness (B1)–(B4) is as in the map §0 ([tournament-composition-506.md](tournament-composition-506.md) §1, repair R-TC-8; [length-ordered-tournament-506.md](length-ordered-tournament-506.md) §6). `tier(L)` is the `H_gamma3` threshold of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) §1.4: `8L/25 - 1` for `400 <= L < 1000`, `29L/100 - 1` for `1000 <= L < 4000`, `13L/50 - 1` for `L >= 4000`. `K = ceil(L sqrt(V^L))`, `V = 3307/3136`, is the top of `R2` ([m2-gap-map-506.md](m2-gap-map-506.md)).

## 1. What `R2_open` is at `h >= 2L` (item 1)

### 1.1 Exact definition

`R2 = {S in C_506(L) : 6L/5 <= |S| < K}` and `R2_open = R2 \ (W_band ∪ H_gamma3)` at `L >= 400` ([r2-open-506.md](r2-open-506.md) §0; [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) §1.4). Here `W_band` requires `dmin >= 2L/5 - 1` ([middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md) Definition 1.2) and `H_gamma3` requires `dmin >= tier(L)`. Since `tier(L) <= 2L/5 - 1`, `W_band ∪ H_gamma3 = {dmin >= tier(L)}` inside `R2` [proved, set algebra].

The map's later rows that reach `R2` are `WSEP` (Theorem WS, `h < 2L`), `NPOW`, `SEEDR` and `MR_0..2` (band `L < h < 2L`; `TWIN` is retired by the near-power note), the markers (`h < 4L/3`), and `ONEDEF` (`D1 = {a^{h-1} c}`, every `h > L`). So, at `L >= 400` [proved, reading the map table §2.1 and the four later notes' home classes]:

```
R2_open ∩ {h >= 2L}  =  { S in C_506(L) : 2L <= |S| < K, dmin(S) < tier(L) }  \  D1(L).
```

That is the whole open row at `h >= 2L`: a near-repeat at the linear scale `tier(L)`, which is `0.26 L` to `0.32 L`. The map's §2.4 note "nothing at square-root scale for `h >= 2L`" refers to this row.

### 1.2 Read budget and per-window coverage (item (i))

**Proposition COV.** [proved, from `X5(1)`, `X5(2)` and the read law] Let `h > L`, `B >= h` and `n >= c N*(B, L, 2^-u)`.

* (a) `n >= c c_B h^4 u/L`. Each window `W_x` gets `Bin(n, 1/h)` reads, with mean at least `c c_B h^3 u/L`. At `h >= 2L` this is at least `8 c c_B L^2 u`.
* (b) For every `H <= 2h` and every `m >= 1`, the ratio of the budget to the sample `g m H^2` used by one scale of `LWSEP` (below) is at least `(3/2) c c_B h^4/(4 m h^2 L) = (3/8) c c_B h^2/(m L)`. It grows like `h^2/(L log h)`.

*Proof.* (a) is `X5(2)` at `B` with `X5(1)` (the bootstrap note's Lemma R(a), at every `h > L`). (b) is (a) with `g <= 2u/3` for `u >= 3`. ∎

So the brief's worry does not arise [proved]. The coupon-collector count `h ln h/L` is a lower bound on the reads needed for **one** truth. The yardstick `N*(B, L, delta)` is a minimax over all truths of length at most `B`. It includes the adjacent-length pairs of `X5(2)` ([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7), so it is at least `c_B B^4 t/L`. If the yardstick were per-truth at the coupon scale, exact-start clustering would see `(ln h)/L < 1` reads per window. Every window-clustering method, this one included, would then fail outright, and only offset-overlap assembly could work. That hypothetical is not the benchmark [judgement]. Under the benchmark:

* coverage is never the obstruction at `h >= 2L`;
* time is not either, because a scale needs only `O(h log h)` reads (Proposition COV(b));
* the only limit is the separation scale of the pair test.

### 1.3 The target subclass

The smallest natural open subclass is the one the brief suggests. It takes the truths with `h >= 2L` whose windows are pairwise distinct at the square-root scale but not at `tier(L)`. The cut-off has to be a function of `L` and `|S|` alone, and Theorem LW below fixes it as `tau_LW(L, h)`:

```
H_LW(L) = { S in C_506(L) : |S| > L,  dmin(S) >= tau_LW(L, |S|) }.
```

Its new part in `R2_open` is `{2L <= h < K, tau_LW(L, h) <= dmin < tier(L)}`.

## 2. Theorem LW: a length-adaptive window-separated proposer

**Parameters at scale `j >= 1`.** These are computed from `L` and `j` alone, in exact integers:

* `H_j = 2^j L` and `X_j = 2^11 j (j + 1) H_j L`.
* `m_j = 6 bitlen(X_j)`, `M_j = H_j m_j` and `s_j = ceil(m_j/2)`.
* `Z_j = 2^9 j (j + 1) M_j^2` and `ell_j = ceil(7 bitlen(Z_j)/10)`.
* `Delta_j` = the least integer `D >= 1` with `D^2 >= 2 ell_j (sigma2 L + D/3)`.
* `theta_j = p0 L + Delta_j`, tested as `300 Hamming <= 29 L + 300 Delta_j`.
* `tau_j(L) = ceil(450 Delta_j/196) = ceil(2 Delta_j/lambda^2)`.
* `g = ceil(u/2)` and `beta_j = 2^-10/(j(j + 1))`.

For `h > L`, put `j*(h) = min{j >= 1 : 2^j L >= h}` and `tau_LW(L, h) = tau_{j*(h)}(L)`.

[proved; verifier [A]] Facts about the parameters:

* `ln x < 0.6932 bitlen(x)`, since `ln 2 < 0.6932`. Hence `ell_j >= ln Z_j`, `0.2025 m_j >= ln X_j` and `m_j/8 >= ln X_j`.
* `m_j`, `ell_j`, `Delta_j` and `tau_j` are nondecreasing in `j`. The condition defining `Delta` is monotone in `ell`, and `X_j`, `Z_j` increase.
* `M_{j+1} H_{j+1} >= 4 M_j H_j`.
* `lambda^2 tau_j >= 2 Delta_j`.
* `Delta_j <= 2 ell_j + L`.

[numerical, verifier [A] and [H]] Values of `tau_j(L)`. A truth of length `h` uses `j = j*(h)`: `j = 1` for `h <= 2L`, `j = 2` for `2L < h <= 4L`, and so on.

| `L` | `j = 1` | `j = 2` | `j = 3` | `j = 5` | `j = 10` | `j*(K)`: `tau` at `K` | `tier(L)` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 494 | 150 | 157 | 164 | 173 | 193 | 19: 228 | 157.08 |
| 1000 | 207 | 216 | 223 | 232 | 265 | 39: 382 | 289 |
| 2000 | 283 | 297 | 306 | 322 | 356 | 77: 659 | 579 |
| 4000 | 400 | 418 | 428 | 444 | 492 | 154: 1210 | 1039 |
| `10^4` | 632 | 657 | 673 | 696 | 763 | 383: 2827 | 2599 |

At `j = 1` the cut-off is slightly above the map's `tau_W` (207 against 200 at `L = 1000`), because the error budget must be summable over scales. So `LWSEP` does not replace `WSEP` in the band.

**Algorithm `LWSEP`** (inputs `n`, `L`, `u`, reads; no `B`, no `h`).

0. *Guard.* If `u < 3` or `n < g M_1 H_1` (saturating products), output `A^L`.
1. *Scale loop.* For `j = 1, 2, ...`, as long as `g M_j H_j <= n`:
   * For each block `b = 1..g`, the block is the reads `(b-1) M_j + 1 .. b M_j`. The same reads are reused at every scale.
     * (a) *Leader pass at `theta_j`, cap `H_j`.* For each read `R` in order, compute `Hamming(R, sigma)` for every seed `sigma`. If some seed has `Hamming <= theta_j`, assign `R` to the least seed of minimal distance. Otherwise `R` becomes a new seed, but if `H_j` seeds already exist, the block outputs ⊥.
     * (b) *Size check.* If some cluster has fewer than `s_j` reads, the block outputs ⊥.
     * (c) *Plurality.* Each cluster yields the per-position plurality of its reads (ties by `A < C < G < T`).
     * (d) *Assembly*, as in `WSEP` step (c). Let `r` be the number of words. If `r <= L` or two words coincide, output ⊥. Each word `w` needs exactly one word `w'` with `w'[0..L-2] = w[1..L-1]`. If every word has one and the successor map is one cycle of length `r`, the block word is the first letters along the cycle, in canonical (least) rotation. Otherwise output ⊥.
   * *Vote.* If some non-⊥ value occurs in more than `g/2` of the `g` blocks, output it and stop.
2. If no scale accepted, output `A^L`.

**Theorem LW.** [proved] `LWSEP` satisfies (B1) and (B3). It receives only `n`, `L`, `u` and the reads, and it runs in worst-case `O(nL)` word-RAM work on every input. Let `L >= 2` and let `S` be a circular word with `h = |S| > L` and `dmin(S) >= tau_LW(L, h)`. Then:

* `S in C_506(L)`;
* for every integer `u >= 3` and every `n >= g M_{j*(h)} H_{j*(h)}`, `LWSEP` outputs a rotation of `S` with probability at least `1 - 2^-u`.

So `LWSEP` is raw-complete on `H_LW(L)` with `c_LW = 1.6 x 10^6` for every `L >= 2`, and `6.5 x 10^4` for every `L >= 400`.

*Proof.* **Membership.** `tau_j >= 2`, so `dmin >= 2`. The argument is the membership step of the map's Theorem WS, which never uses `h < 2L`:

* two equal `(L-1)`-windows would be prefixes of two windows at Hamming distance at most 1, so the `(L-1)`-windows are pairwise distinct;
* the de Bruijn graph on `(L-1)`-windows is therefore one simple cycle of length `h`, whose only Eulerian circuit spells `S`, so the fibre is a singleton;
* a period `p < h` would give `W_x = W_{x+p}`, so `S` is primitive.

Verifier [E] checks these statements by brute force on all binary words with `h <= 9`, all ternary words with `h <= 7` and all DNA words with `h <= 6`.

**Per-block events at scale `j`.** Fix a scale `j <= j*(h)`. Then `tau_j <= tau_{j*} <= dmin(S)` by monotonicity. Condition on the start positions of the block's `M_j` reads, and let `G_x` be the number of the block's reads that start at `x`. The noise is independent across reads and positions.

* (E1_j) *Every pair of the block's reads is on the correct side of `theta_j`.*
  * Two reads of one window differ in a sum of `L` independent Bernoulli(`p0`).
  * Two reads of windows at distance `d >= dmin >= tau_j` differ in a sum of `L - d` Bernoulli(`p0`) and `d` Bernoulli(`q1`). Its mean is `p0 L + lambda^2 d >= theta_j + Delta_j`.

  The per-position variances are at most `sigma2`. Bernstein's inequality bounds each wrong side by `exp(-Delta_j^2/(2(sigma2 L + Delta_j/3))) <= e^{-ell_j} <= 1/Z_j`. Over fewer than `M_j^2/2` pairs, `P(not E1_j) < M_j^2/(2 Z_j) = beta_j`.
* (E3'_j) *Every window with `G_x >= s_j` has a correct plurality at every position.* The plurality of `G` reads errs at a position only if the true letter appears at most `G/2` times. By Hoeffding this has probability at most `e^{-0.405 G} <= e^{-0.2025 m_j}`. At most `M_j/s_j <= 2 H_j` windows have `G_x >= s_j`. So `P(not E3'_j) <= 2 H_j L e^{-0.2025 m_j} <= 2 H_j L/X_j = beta_j`.
* (E2_j) *If `h <= H_j`: every window has `G_x >= s_j`.* Each `G_x` is `Bin(M_j, 1/h)` with mean `mu = M_j/h >= m_j`. By the multiplicative Chernoff bound, `P(G_x < mu/2) <= e^{-mu/8} <= e^{-m_j/8}`, and `G_x >= mu/2` gives `G_x >= s_j`. Over `h <= H_j` windows, `P(not E2_j) <= H_j e^{-m_j/8} <= H_j/X_j <= beta_j`.

**Lemma LW-B (what a block can output).** [proved] On `E1_j ∩ E3'_j`, the block outputs ⊥ or `canon(S)`, and it outputs `canon(S)` only if `h <= H_j`. On `E1_j ∩ E3'_j ∩ E2_j` with `h <= H_j`, it outputs `canon(S)`.

*Proof.* On `E1_j`:

* the first read of a window is farther than `theta_j` from every seed, since all seeds belong to other windows;
* every later read of that window is within `theta_j` of its own window's seed and of no other seed.

So while the cap is not hit, there is exactly one seed per window present, and the clusters are exactly the window groups. If more than `H_j` windows are present, the cap is hit and the block outputs ⊥. Otherwise:

* The size check passes only if every present window has `G_x >= s_j`. Then, by `E3'_j`, the words are exactly the windows present.
* They are pairwise distinct, since `dmin >= 2`.
* The only window of `S` whose `(L-1)`-prefix is `W_x[1..L-1]` is `W_{x+1}`, because the `(L-1)`-windows are distinct. So `W_x` has a successor among the words if and only if `x + 1` is present.
* If every word has a successor, the present set is closed under `x -> x + 1`, so it is all of `Z_h`. Then `r = h`, the successor map is the `h`-cycle, and the spelled word is a rotation of `S`.
* `r = h` with the cap not hit needs `h <= H_j`.

With `E2_j` and `h <= H_j`, all `h` windows are present with `G_x >= s_j`. At most `h <= H_j` seeds are made, `r = h > L`, and the block outputs `canon(S)`. ∎

**Error.** The blocks of one scale use disjoint reads, so they are independent. Call a block *bad* at scale `j` if `E1_j ∩ E3'_j` fails; that has probability at most `2 beta_j = 2^-9/(j(j+1))`.

* *Wrong acceptance.* By Lemma LW-B, a wrong value is accepted at scale `j` only if more than `g/2` blocks are bad. That has probability at most `2^g (2 beta_j)^{g/2}`.
* *Failure at `j* = j*(h)`.* Some scale at or before `j*` accepts, unless at least `g/2` blocks fail `E1 ∩ E2 ∩ E3'` at `j*`. That has probability at most `2^g (3 beta_{j*})^{g/2}`.
* *The scale `j*` is reached.* By hypothesis `g M_{j*} H_{j*} <= n`, and the loop condition is monotone in `j`.

Since `g >= 2`, `sum_j (j(j+1))^{-g/2} <= sum_j 1/(j(j+1)) = 1`. So

```
P(error) <= 2^g 2^{-9g/2} + 2^g (3 * 2^-11)^{g/2} <= 2^{-3.5 g} + 2^{-3.70 g} <= 2^{-u},
```

using `7g >= 2u + 2` and `3^g <= 2^{9g - 2u - 2}` for every `u >= 3` (verifier [B], exact for `3 <= u <= 400`, and both hold for all larger `u` since `g >= u/2`). The bound `P(#bad >= g/2) <= 2^g p^{g/2}` is checked against exact binomial tails in verifier [B].

**Work (item (iii)).** At scale `j`:

* each block's leader pass makes at most `M_j H_j` read–seed comparisons of `L` letters;
* the pluralities cost `O(M_j L)`;
* duplicates and successors cost `O(H_j^2 L)`, by comparing word pairs;
* the canonical rotation costs `O(H_j^2)`;
* the vote compares `g` words of length at most `H_j`.

That is `O(g M_j H_j L)` in all, since `H_j <= M_j`. A scale runs only if `g M_j H_j <= n`, and consecutive values grow by at least 4, so the sum over all scales run is at most `(4/3) n` comparisons of length `L`, which is `O(nL)`. There are at most `log4 n + 1` scales. Each scale's parameters cost `O(log(ell_j + L))` exact operations on numbers below `2^9 j^2 n^3` (the binary search for `Delta_j` uses the upper end `2 ell_j + L`), and indices fit in `O(1)` words. No all-pairs read comparison is made: each read is compared only with at most `H_j` seeds, and only `g M_j <= n/H_j` reads are used at scale `j`. The bound holds on every input, including inputs that violate the promise, because the guard, the loop condition, the cap and the assembly checks are unconditional.

**Read budget.** Under the promise at any `B >= h > L`, Proposition COV(a) gives `n >= c c_B h^4 u/L`. The requirement `n >= g M_{j*} H_{j*} = g m_{j*} H_{j*}^2` follows when `c >= (2/3) m_{j*} H_{j*}^2 L/(c_B h^4)`. That holds with `c_B >= 1/52500` when `c >= F(L, h) := 35000 m_{j*} H_{j*}^2 L/h^4`. For fixed `j`, `F` is largest at the least `h` with `j*(h) = j`: `h = L + 1` at `j = 1`, and `2^{j-1} L + 1` at `j >= 2`.

The maximum of `F` over `L >= 2` is `1.548 x 10^6`, at `L = 4`, `j = 1`. Over `L >= 400` it is `6.45 x 10^4`, at `L = 400`, `j = 1`. Verifier [C] checks this exhaustively for `L <= 2 x 10^5` and `j <= 4`, and for `j <= 199` at sample `L`. Beyond that it uses the envelopes:

* at `j = 1`, `F <= 840000(14 + 2 log2 L)/L`;
* at `j >= 2`, `F <= 3.36 x 10^6 (14 + j + 2 log2(j + 1) + 2 log2 L)/(4^j L)`.

Both are decreasing and below 300 at `L = 2 x 10^5`. For `j >= 5` the second envelope holds at every `L >= 2`: it is decreasing in `j` and in `L`, and is at most `4.3 x 10^4` at `(L, j) = (2, 5)` and below 400 for `L >= 400`. ∎

**Remark (wrong proposals of non-members).** [judgement] Lemma LW-B is a statement about members only. Outside `H_LW` a block may in principle spell a wrong word, which the tournament tolerates: soundness against rivals is Markov, and no branch needs to be sound (map §1.2). In the verifier's trials on a near square at `L = 200` with three defects (`dmin = 2`), `LWSEP` refused at scales 1 and 2 [numerical, verifier [F]].

## 3. The class (item (ii))

**Property of `S` alone.** [proved] `tau_LW(L, h)` depends only on `L` and `h = |S|`, so membership in `H_LW(L)` is a property of `S`. The class contains every word with `h > L` and `dmin >= tau_LW(L, h)`, and every such word is in `C_506(L)` (Theorem LW).

**Emptiness.** [proved, averaging; verifier [E], [H]] `sum_{x != y} Hamming(W_x, W_y) = L (h^2 - sum_a c_a^2) <= 3 L h^2/4`, where the `c_a` are the letter counts. So `dmin <= 3Lh/(4(h - 1))`, and `H_LW(L) ∩ {|S| = h}` is empty when `tau_LW(L, h) > 3Lh/(4(h - 1))`. The first empty scale is `j = 49` at `L = 400` and `j = 162` at `L = 1000` (`h` above `2^161 L`). The averaging bound does not empty the class before `K` (`j*(K) = 16` at `L = 400`, `39` at `L = 1000`).

**Containments.** [proved]

* `H_LW(L) ∩ {L < h < 2L} ⊆ H_WS(L)`, because `tau_1(L) >= tau_W(L)` for every `L >= 2`. *Proof:* `M_1 = 2L * 6 bitlen(2^13 L^2)` and the map's `M = 2L * 7 bitlen(384 L^2)` satisfy `M_1/M >= 6/7 > sqrt(192/1024)`. So `Z_1 = 1024 M_1^2 >= 192 M^2`, hence `ell_1 >= ell_W`, and since the condition defining `Delta` is monotone in `ell`, `Delta_1 >= Delta_W` and `tau_1 >= tau_W`. Verifier [A] also checks the inequality exhaustively for `L <= 20000`. So the new content is at `h >= 2L`.
* Every row of the map that lists truths with `h >= 2L` in `R2` is one of `W_band`, `H_gamma3` and `D1`. So `H_LW(L) ∩ {2L <= h < K}` adds exactly `{tau_LW(L, h) <= dmin < tier(L)}`, minus `D1`. That set is non-empty only where `tau_LW(L, h) < tier(L)`.
* `D1 ∩ H_LW = ∅`, since `a^{h-1} c` has `dmin = 0` for `h >= L + 2`, and `dmin <= 1` at `h = L + 1`.

**Where the new class adds members.** [numerical, verifier [H]]

* At `h = 2L` (scale 1), `tau_1(L) < tier(L)` holds at `L = 451` and for every `457 <= L <= 4000`, and fails for `400 <= L <= 450` and `452 <= L <= 456` [numerical, exact].
* For `h > 2L` (scale 2), `tau_2(L) < tier(L)` holds at `L = 494, 495, 496` and for every `501 <= L <= 4000`, and fails for `400 <= L <= 493` and `497 <= L <= 500`. Where it fails, `tau_j >= tau_2 >= tier(L)` at every `j >= 2`, so `LWSEP` adds nothing at `h > 2L` there.
* A non-empty window `[tau_LW(L, h), tier(L))` is necessary for new members, not sufficient. At `L = 451` and `L = 494` it holds the single integer 143 (resp. 157). Existence is shown here only by the two explicit words at `L = 1000` [judgement elsewhere].
* The last scale with `tau_j < tier(L)`, and the corresponding top length, are:

| `L` | last scale | top length |
| --- | --- | --- |
| 494 | `j = 2` | `h <= 4L` |
| 1000 | `j = 15` | `h <= 2^15 L ≈ 3.3 x 10^7` |
| 2000 | `j = 55` | `h <= 2^55 L ≈ 7.2 x 10^19` |
| 4000 | `j = 112` | `h <= 2^112 L ≈ 2.1 x 10^37` |
| `10^4` | `j = 327` | `h <= 2^327 L ≈ 10^102`; `K ≈ 10^119` |

* At the top of `R2`, `tau_LW(L, K)/L` tends to about `0.267`, which is above `13/50`. So near `h = K` the new class stays inside `H_gamma3` at every `L`, and the gain is at `2L <= h <= 2^{jmax(L)} L`. A sharper tail bound (the exact Chernoff exponent in place of Bernstein's) would move this limit down; that is not done here [judgement].

**Explicit members outside every merged row.** [numerical, exact `dmin` by verifier [G]; outside-row facts proved from `dmin` and `h`] Both words are at `L = 1000`, built with CPython `random.Random(506)`. "Mutated at rate `r`" means each letter is changed, with probability `r`, to a uniform other letter. Letters are coded `0..3`. Each uniform letter is `randrange(4)`. A mutation pass draws, for each letter in order, `random() < r`, and if true `choice` of the three other letters in increasing order. The near square draws `V` and then mutates a copy of `V`. The planted word draws all 5000 letters of `R`, then mutates `R[0, 1500)` and writes it to `R[2500, 4000)`. Both use one generator per word, seeded 506 (verifier [G], `near_square_word` and `planted_word`).

* *Near square, `h = 2500`.* Take `V` uniform of length 1250 and let `V'` be `V` mutated at rate `0.27`; the word is `V V'`. Then `dmin = 246`, between `tau_LW(1000, 2500) = 216` and `tier = 289`.
* *Planted local repeat, `h = 5000`.* Take `R` uniform of length 5000 and copy `R[0, 1500)`, mutated at rate `0.27`, into `R[2500, 4000)`. Then `dmin = 245`, between `tau_LW(1000, 5000) = 223` and `289`. Along `s = 2500`, `d_s` takes every value from 245 to at least 700 (it reaches 744). So this word has no gap at all, and the gap classes of the bootstrap and near-power notes could not hold it even in the band.

Both have `2L <= h < K(1000)` and are not of the form `a^{h-1} c`, so they lie outside `W_band`, `H_gamma3` and `D1`. The markers, `WSEP`, `MR`, `NPOW` and `SEEDR` live at `h < 2L`, `NPOW0` at `h = L`, and the `R3` rows at `h >= K`. So both words lie outside every merged row.

## 4. What is left at `h >= 2L`

**Corollary LW-1 (remainder).** [proved, §1.1 and Theorem LW] At `L >= 400`, an unlisted truth `S` with `2L <= h < K` has `dmin(S) < min(tau_LW(L, h), tier(L))` and `S notin D1`. So some `W_x` and `W_{x+s}` agree except in fewer than `min(tau_LW, tier)` places: an approximate repeat of read length, with mismatches below the square-root scale `tau_LW(L, h) = Theta(sqrt(L ln h))` or below the linear scale `tier(L)`, whichever is smaller.

**Lemma C** of the bootstrap note (`|d_s(x + 1) - d_s(x)| <= 1`) holds at every `h >= L` (verifier [E]).

**Proposition ST-L (gap structure at every length).** [proved; the proof of the bootstrap note's Proposition ST(1), (2), (4) uses `h < 2L` only in its bound on `D(S, q)`] Let `h > L`, `kappa >= 1`, `w >= 1`, and suppose no window pair has distance in `[kappa, kappa + w)`. Let `N = {s != 0 : min_x d_s(x) < kappa}`.

1. Every `s in N` has `max_x d_s(x) < kappa`.
2. If `w >= kappa`, then `N ∪ {0} = q Z_h` for some `q | h`, and `D(S, q) <= ceil(h/L)(kappa - 1)`.
3. If every window has at most one other window at distance `< kappa`, then `N ⊆ {h/2}`.

*Proof.* (1) and (3) are the bootstrap note's ST(1) and ST(4), whose proofs use only Lemma C. For (2), closure under addition is the triangle inequality with (1). For the bound, cover `Z_h` by `ceil(h/L)` windows `W_{x_i}`: then `D(S, q) <= sum_i d_q(x_i)`. ∎

**Proposition GB (gray band).** [proved; verifier [E] by brute force] For every `h > L` and every shift `s`, `d_s` takes every integer value between `min_x d_s(x)` and `max_x d_s(x)`.

*Proof.* By Lemma C, the values along the cycle `x = 0, 1, ..., h - 1, 0` move by at most 1 per step, so every intermediate integer is attained. ∎

**The split of the remainder.** [proved: ST-L and GB, for the two named sub-cases; the cases are not exhaustive] Let `S` be in the remainder of Corollary LW-1, with a near shift `s`: `min_x d_s(x) < kappa := min(tau_LW, tier)`. Fix `w >= kappa`.

* *(R2-gap)* No window pair has distance in `[kappa, kappa + w)`. Then, by ST-L(1)–(2), every near shift is near everywhere, the near shifts form a subgroup `q Z_h`, and `S` is a near `p`-th power at period `q` (`p = h/q`) with `D(S, q) <= ceil(h/L)(kappa - 1)`, possibly near-constant (`q = 1`). Under the one-partner condition, `N ⊆ {h/2}` (ST-L(3)).
* *(no gap)* Some window pair has distance in `[kappa, kappa + w)`. A sub-case is *(R2-gray)*: some near shift has `max_x d_s(x) >= kappa + w`. Then `d_s` passes through every value of `[kappa, kappa + w)` (GB). Every local approximate repeat whose flanks are at distance at least `kappa + w` is of this kind. In such a truth, any fixed cut-off has window pairs at the cut-off itself. Truths with no gap and no such crossing (for example a near power with an extra shift at distance in `[kappa, kappa + w)`) are in neither sub-case. An instance of the general split with `kappa = 3` is `AAACACCCAC` (`L = 5`, `h = 10`, `dmin = 2`): the near shifts `2, 4, 6, 8` are at distance 2 everywhere, and the shifts `1, 3, 7, 9` at distance 3 (audit checker [I]).

At `h >= 2L` the gray case is the generic one. A near-repeat that covers the whole circle is a strong condition, while one approximate copy of a stretch is enough to put a truth in `R2-gray` [judgement]. The planted witness of §3 shows that `LWSEP` already lists gray truths, as long as their gray band starts at `tau_LW` or above.

## 5. Obstructions and alternatives (item (v); task 3)

1. **Coverage: none.** [proved, Proposition COV] At `h >= 2L` each window is read at least `8 c c_B L^2 u` times in expectation. `LWSEP` uses only `m_{j*} = O(log h)` reads per window per block. The approach does not fail for coverage at any `h/L`.
2. **Time: none.** [proved, Theorem LW] Work is `O(g m H^2 L)` per scale against a budget `nL >= c c_B u h^4`. The slack factor `(3/8) c c_B h^2/(m L)` grows with `h`.
3. **Separation: the only limit.** [proved for this algorithm; judgement for pair tests in general]
   * `LWSEP`'s pair test needs `lambda^2 d >= 2 Delta_j`, with `Delta_j ~ sqrt(2 sigma2 L ell_j)` and `ell_j ~ ln(M_j^2)`. So `tau_LW(L, h) = Theta(sqrt(L ln h) + ln h)`, which is `Theta(sqrt(L ln h))` wherever the class is non-empty (there `ln h = O(L)`). It exceeds `tier(L)` beyond `2^{jmax(L)} L` and `3L/4` beyond the emptiness scale (§3).
   * For any test that compares two noisy reads, the noise has standard deviation about `sqrt(2 sigma2 L)` and the test must hold over about `(h log h)^2` pairs. That forces `d >= c sqrt(L ln h)` (map §3.5) [judgement].
   * For one read against clean references, the bootstrap note's Lemma A gives error at least `(1/2) 15^{-d}`, so `d >= c ln(#reads)` is the floor for any per-read classification. The gap between the two scales is the "bootstrap from noisy to clean" problem.
4. **Long-seed overlap graphs.** [judgement] Exact `k`-mer seeds with `k ~ log_4(hL)` index which seeds a read should be compared with, and could replace the `H_j` comparisons per read. But time is not binding here, and the decision after seeding is still a noisy-pair comparison with the same separation need. Seeds also do not see `d < k`-scale differences inside a near-repeat. Offset overlaps, rather than identical windows, would matter only at per-window coverage below 1, which the yardstick excludes (item 1).
5. **Consensus after greedy chaining.** [judgement] Chaining reads by overlap before consensus merges the two copies of an approximate repeat exactly where `d_s` is small, because a greedy chain cannot tell which copy it is in. In `R2-gray`, consensus over a merged chain is wrong on the differing columns in proportion to the merge. This is the same gray-band obstruction (Proposition GB), seen from the assembly side.
6. **Pattern counts (the marker-relay route).** [proved arithmetic; route judgement]
   * The `MR` count stage estimates `occ(P)/h` for `k`-point patterns `P` of span below `L`. Integer resolution needs standard deviation below `1/(2h)`. For a deconvolved `k`-point count this needs on the order of `4 h^2 lambda^{-2k}` read positions, which a subsample of `n' ~ 4 h^2 lambda^{-2k}/L` reads provides.
   * With `n >= c c_B u h^4/L`, a relay of `ceil(h/L) + 1` anchors over a fixed subsample costs `O((h/L) n' L) = O(h^3 lambda^{-2k}/L)`. That is `O(nL)` whenever `lambda^{-2k} <= c' c_B u h L`, so time again does not bind.
   * The obstruction is combinatorial. Near-constant truths with two or more defect gaps of length at least `L` have the same `L`-spectrum as a gap-permuted word, so they are not in `C_506` beyond the symmetric cases. And a relay needs a unique anchor in every read-length stretch.
   * This is the natural route for the near-constant part of `R2-gap` at `h >= 2L`. `ONEDEF` (`D1`) is its only proved member there.

## 6. How this changes the map

* **New row** of §2.1: "`h > L`, `dmin(S) >= tau_LW(L, |S|)`", listed by `LWSEP` (Theorem LW, this note), with `c_q = 1.6 x 10^6` (`6.5 x 10^4` at `L >= 400`). The class can add members at `h >= 2L` exactly where `tau_LW(L, h) < tier(L)` (§3; at `h = 2L` from `L = 457` on, at `h > 2L` from `L = 501` on, with the isolated values `451` and `494..496`), and does add them at `L = 1000` (two explicit words); below `2L` the row is inside `WSEP`'s.
* **The `R2` open row** becomes, for `h >= 2L` and `L >= 400`: `{dmin < min(tau_LW(L, h), tier(L))} \ D1`, which is Corollary LW-1. It replaces "no square-root-scale generator". For `h < 2L` the map's text (`{dmin < tau_W}`, minus the band rows) is unchanged.
* **§2.4** "Theorem WS's method does not extend directly ... A length-adaptive stopping rule is the natural extension. It is not done here": done here (Theorem LW). The map's diagnosis was right. A fixed ceiling `H` fails because `n` only guarantees `h^4/L`. The adaptive rule needs only the summable budget `beta_j`, and the class threshold is set by `h`, not by `n`.
* **`R3`**: `H_LW` also lists `R3` truths with `dmin >= tau_LW(L, h)` (Theorem LW has no upper limit on `h`). Whether that reaches into `Res400` ([x7-q3-506.md](x7-q3-506.md) §6.1) is not checked [judgement].
* **Family size.** One branch is added to the merged fast family of the near-power and seed-relay notes (`k = 41`: the near-power note's `40` with `NPOW` in place of `TWIN`, plus `SEEDR`; seed-relay note §8 item 3): `k = 41 + 1 = 42 <= 128`, so Proposition LC-K of the map applies, with `R(42) = 71.7996 + 6 log2(42/16) <= 80.2` [proved, by the map's formula]. `c_LW` is far below `SHORT`'s `2^4140`, so `C` is unchanged [proved].
* **Fast contests.** Listed `LWSEP` truths of size at most `(1 - 10^-6)(1 - 1/C) C/R(42)` are resolved by the cheap phase, and so are all of them when `L <= 2.9 x 10^9` (map §2.6, imported) [proved, imported].
* **Tree.** Under `LC-O2 (R2)`, add `dmin >= tau_LW(L, h), h > L (Theorem LW) [PROVED, audited]`.

## 7. Verifier

[verify_506_long_genome_separated_proposer.py](verify_506_long_genome_separated_proposer.py) (standard library, `python3 -I`) prints `OK: 882628 checks passed (...)` in about 15–25 s (about `8 x 10^5` of the checks are the exhaustive `(L, j)` read-constant comparisons of [C], counted in bulk), with `tau_LW(1000, 2500) = 216` in its last line. `--mutate` perturbs one constant or decision in each of the 9 blocks, so all 9 fail and it exits 1. Its blocks:

* **[A]** The scale parameters in exact integers, for `L` in a sample from 2 to `10^6` and `j < 120` (`j < 40` above `10^4`):
  * minimality of `Delta_j` and its upper end `2 ell_j + L`;
  * monotonicity of `m_j`, `ell_j`, `Delta_j` and `tau_j` in `j`, and the work ratio `>= 4`;
  * the cross margin `lambda^2 tau_j >= 2 Delta_j`, and the `bitlen` inequalities with `ln 2 < 0.6932` (series with a tail bound);
  * the `tau` table, and `tau_1 >= tau_W`, both at the map's table points and exhaustively for `2 <= L <= 20000`.
* **[B]** The budget, exactly for `3 <= u <= 400`: `7g >= 2u + 2` and `3^g <= 2^{9g - 2u - 2}`. Also the telescoping sum, and the subset bound `P(#bad >= g/2) <= 2^g p^{g/2}` against exact binomial tails for `g < 30`.
* **[C]** `c_LW`: exhaustive for `2 <= L <= 2 x 10^5` and `j <= 4` in integer arithmetic; the sample `L` for `j <= 199`; the envelopes; the maximisers `(L, j) = (4, 1)` and `(400, 1)` with values `1.548 x 10^6` and `6.45 x 10^4`.
* **[D]** Exact tails against the Bernstein bound `e^{-ell}` for the same-window and cross pairs (at `d = tau_j`), at `L = 60, 120, 200` and `j = 1, 2`. Also the channel identities, Hoeffding for the plurality (`J < 160`) and multiplicative Chernoff spot checks.
* **[E]** Brute force on all binary words with `h <= 9`, ternary with `h <= 7` and DNA with `h <= 6`, every `L < h`:
  * `dmin >= 2` implies distinct `(L-1)`-windows and primitivity;
  * successor closure on every subset of windows (`h <= 7`); the mutation weakens the closure assertion to `|P| = h - 1`, which fails;
  * on random words: the averaging identity, `dmin <= 3Lh/(4(h-1))`, Lemma C, and Proposition GB.
* **[F]** A pipeline simulation of `LWSEP` at the theorem's own `theta_j`, `tau_j` and caps `H_j` at `L = 200`, with reduced coverage (10 reads per window per scale, size floor 5) in place of `m_j` [numerical]:
  * two random members with `h = 401 > H_1`: scale 1 refuses and scale 2 returns `canon(S)`;
  * a member with `h = 300` is accepted at scale 1;
  * a near-square non-member is refused at scales 1 and 2;
  * one block at scale 1 (`theta_1`, cap `H_1 = 400`) on a member with `h = 401`, with start positions chosen by the test: an arc of 400 windows with 6 reads each is refused by the chain test (the cap is not hit, the size check passes, and the window before the gap has no successor); the same arc with one window read only once is refused by the size check.
* **[G]** The two members of §3 with exact `dmin` (246, 245), `h < K(1000)`, the class and outside-row conditions, and the gray profile of the planted word along `s = 2500`.
* **[H]** The least `L` with a non-empty threshold window (451 at `h = 2L`, 494 at `h > 2L`), and every `L` in `[400, 4000]` where it is empty (`400..450`, `452..456` at scale 1; `400..493`, `497..500` at scale 2); `j*(K)`, `tau_LW(L, K)` and `jmax` at `L = 1000, 2000, 4000, 10^4`; the emptiness scales 49 and 162; the limit `0.267`; and `tau_LW(20000, K) > tier(20000)`.
* **[L]** Every relative link of this note resolves in `docs/research/`, when the clone is at `repo/` next to the script or when the script sits in `docs/research/`.

Not checked by the verifier:

* `LWSEP` at full coverage `m_j`: about `3 x 10^5` reads per block at `L = 400`, beyond a standard-library run;
* the imported `X5(2)` and the merged rows of the map;
* refusal at a too-small cap through the size check or the chain test at the theorem's full block sizes `m_j` (the verifier's [F] uses reduced coverage with chosen start positions; the audit checker's [E] runs an arc of `H_1` windows covering a planted copy at `L = 200`, which is refused by the chain test).

## Audit

Independent audit: [long-genome-separated-proposer-506-review.md](long-genome-separated-proposer-506-review.md), verdict **PASS with repairs R-LW-1..R-LW-6** (Theorem LW correct as stated, including Lemma LW-B, the safe refusal at too-small caps; Proposition COV, the containments, the regime numbers, the explicit members, Propositions ST-L and GB and Corollary LW-1 correct), audit checker [verify_506_long_genome_separated_proposer_audit.py](verify_506_long_genome_separated_proposer_audit.py). The review was written against `cb7f6336`, where the near-power note is merged and the family is `40`. The seed-relay note has since been merged, which adds `SEEDR` and makes the family `41` before this note. The count of R-LW-1 is restated on that basis (`42`, not the review's `41`); the review's own text is kept as written. All repairs are applied above:

* **R-LW-1 (moderate; stale against the near-power merge).** The status line records the re-check at `cb7f6336` and cites the near-power and seed-relay notes as merged. §1.1 lists `NPOW` and `SEEDR` among the band rows and records that `TWIN` is retired; §3 places `NPOW` and `SEEDR` at `h < 2L` and `NPOW0` at `h = L`. The family is `k = 41 + 1 = 42 <= 128` (§6, Ledger result 5), with `R(42) = 71.7996 + 6 log2(42/16) <= 80.2`. The failed-approach bullet and the next packet name `NPOW` as the live branch for `TWIN`'s per-cluster analysis. The conclusion of §1.1 does not change.
* **R-LW-2 (moderate; new members).** The threshold window is not monotone in `L`: at scale 1 it is non-empty at `L = 451` and for every `457 <= L <= 4000`, at scale 2 at `L = 494..496` and for every `501 <= L <= 4000`. A non-empty window is necessary for new members, not sufficient, and existence is shown only by the two words at `L = 1000`. The plain-words summary, §3, §6, Ledger result 3, the epistemic class and §7 [H] say so; "the class reaches beyond `K`" now reads "the averaging bound does not empty the class before `K`". Verifier [H] checks every `L` in `[400, 4000]`.
* **R-LW-3 (low; the split).** §4 fixes `w >= kappa` and labels the two sub-cases as not exhaustive: gap truths (ST-L) and no-gap truths, of which `R2-gray` (GB) is a sub-case; the audit's word `AAACACCCAC` is in neither. Ledger result 4 is reworded.
* **R-LW-4 (low; witness reconstruction).** §3 gives the letter coding `0..3`, the generator call order (`randrange(4)` per letter; per letter `random() < r`, then `choice` of the other three in increasing order), and the order of draws for both words.
* **R-LW-5 (low; verifier).** §7 gives the runtime and says that about `8 x 10^5` checks of [C] are counted in bulk. Verifier [F] now runs one block at scale 1 at `theta_1` and cap `H_1` on a member with `h = 401` and chosen start positions: an arc of 400 windows is refused by the chain test, and the same arc with one window read once is refused by the size check. [E]'s mutation weakens the closure assertion to `|P| = h - 1`; the dead mutation line in [A] is removed. "Not checked by the verifier" names refusal at full block sizes.
* **R-LW-6 (low; exposition).** The read-budget paragraph says that the `j >= 2` envelope covers `j >= 5` at every `L >= 2` (at most `4.3 x 10^4`, at `(2, 5)`). §5 item 3 gives `tau_LW = Theta(sqrt(L ln h) + ln h)`, which is `Theta(sqrt(L ln h))` on the non-empty range. Plain-words item 1 says "on average".

Audit checker: one change, recorded here. Its block [J] tested finding R-LW-1 by reading the near-power note and the map from a clone next to the checker and by checking that the note was still stale (`k = 41 + 1 = 42` against a merged family of 40, and the old status-line sentence that did not link the near-power note). It now reads `docs/research/` (its own folder once merged, with the clone path as a fallback), also reads the seed-relay note and checks that it sets the family to `41`, and checks the repaired note: `k = 41 + 1 = 42`, the re-check at `cb7f6336`, and the near-power and seed-relay notes cited as merged. The `R(41)` and `R(42)` arithmetic and the map-row checks are kept. Its other blocks check mathematics that the repairs leave unchanged, so no other check changes.

## Ledger

**Question.** At `h >= 2L`, what exactly is the open part `R2_open` of the map? What is the smallest natural open subclass nearest to closure, and can a raw-complete `O(nL)` proposer be built for it, with `N*`, coverage, class, time, error and obstructions explicit?

**Result.**

1. `R2_open ∩ {h >= 2L} = {2L <= h < K, dmin < tier(L)} \ D1` at `L >= 400` (§1.1). By `X5(2)`, the yardstick is at least `c_B h^4 u/L`, so every window gets at least `8 c c_B L^2 u` reads in expectation (Proposition COV). Coverage and time never bind at `h >= 2L`.
2. **Theorem LW.** `LWSEP` tries length limits `H_j = 2^j L` with a summable error budget `beta_j = 2^-10/(j(j+1))`. It refuses safely below the true length (Lemma LW-B) and is raw-complete in worst-case `O(nL)` on `H_LW(L) = {|S| > L, dmin >= tau_LW(L, |S|)}`. The threshold is `tau_LW = Theta(sqrt(L ln h))`, the read constant is `c_LW = 1.6 x 10^6` (`6.5 x 10^4` at `L >= 400`), and the error is at most `2^{-3.5g} + 2^{-3.70g} <= 2^-u`.
3. The threshold window for new members outside every merged row is non-empty at the `L` listed in §3, up to `h = 2^{jmax(L)} L` (`jmax = 15, 55, 112, 327` at `L = 1000, 2000, 4000, 10^4`). There are two explicit words at `L = 1000`, one of them a gap-free local repeat.
4. **Remainder** (Corollary LW-1): `dmin < min(tau_LW(L, h), tier(L))`. **Proposition ST-L**: the gap structure holds at every length. **Proposition GB**: every local near-repeat has a full gray band. They sort the remainder into gap truths (near powers, near-constant) and no-gap truths, which include `R2-gray` (local repeats).
5. Map changes (§6). The fast family is `k = 42` (`41` after the near-power and seed-relay notes, plus `LWSEP`).

**Epistemic class.**

* [proved]: Proposition COV; Theorem LW (membership, Lemma LW-B, error, work, read constant); `tau_1 >= tau_W`; the emptiness bound; the set algebra of §1.1 and Corollary LW-1; Propositions ST-L and GB; the family count and the imported contest ranges; the time arithmetic of §5 item 6.
* [numerical]: the threshold tables; the threshold statements (the `L` where the window `[tau_LW, tier)` is non-empty, the least such `L`, `jmax`); the emptiness scales, the limit `0.267`, the exact `dmin` of the two witnesses, and the reduced-coverage simulations.
* [judgement]: the general pair-test scale (§5 item 3), seeds and chaining (items 4–5), the pattern-count route, the genericity of `R2-gray`, the hypothetical per-truth yardstick, the effect of a sharper tail bound, and whether `H_LW` reaches `Res400`.

Independently audited (PASS with repairs R-LW-1..R-LW-6, §Audit). Not Lean-checked.

**Evidence.** The proofs above; the verifier (`OK`, blocks A–H and L; `--mutate` fails all 9 blocks); the audit [long-genome-separated-proposer-506-review.md](long-genome-separated-proposer-506-review.md) and its checker [verify_506_long_genome_separated_proposer_audit.py](verify_506_long_genome_separated_proposer_audit.py); the merged map, bootstrap, marker-relay, near-power and seed-relay notes for every imported row.

**Failed approaches.**

* *A fixed ceiling `H` on `h` for the whole of `R2`* (map §2.4). It needs `n >= g m K^2`, which the promise gives only at `h` near `K`.
* *A ceiling read off `n`*, `H = (nL/(c c_B u))^{1/4}`. The threshold then grows with `log n`, which is unbounded, so the class would depend on `n`.
* *A geometric budget `beta_j = 4^{-j}/128`*. It is summable, but it adds `j ln 4` to `ell_j`, about doubling the `j`-dependence of the threshold; `1/(j(j+1))` costs only `2 ln j`.
* *Running the scale loop without the size check.* At scales below the true length, small clusters give noisy pluralities. Lemma LW-B then fails: a spelled cycle of wrong words is not excluded by any simple bound.
* *Carrying `TWIN`'s (now `NPOW`'s, near-power note §2) twin-class phasing through the same scale loop.* At scales below the true length, twin clusters can have unbalanced shares, and the phasing lemma (shares in `[1/4, 3/4]`) is unavailable, so the lower-scale safety (Lemma LW-B) is not proved for it. Not closed here.

**Recommended next packet.** The near squares at `h >= 2L` with a gap (`R2-gap`, `p = 2`): truths `S = U U'` with `h >= 2L`, every twin pair at distance `< 2 tau_LW(L, h)`, every other pair at distance `>= 3 tau_LW(L, h)`, and distinct `(L-1)`-windows. This is the subclass closest to closure. `TWIN`'s (now `NPOW`'s, near-power note §2) per-cluster analysis (column split, pooled co-occurrence links; bootstrap note §3, (E1)–(E4)) carries over verbatim at scale `j*`. What is missing is safety at scales `j < j*`. Two candidate repairs, both [judgement]:

* a refusal rule for clusters whose variable columns are not balanced, with a proof that such a cluster never yields a word other than a true window;
* estimating `h` first, for example from the number of seeds at a cap-free scale, so that only one scale runs.

In parallel:

* the `R2-gray` local repeats below `tau_LW`. Nearest-seed assignment with over-seeding and deduplication of identical plurality words should tolerate cross-window contamination down to distances of order `sqrt(L)` without the log [judgement]. Seed creation at merged windows is the open step;
* an independent audit of Theorem LW.

# Seed–relay proposer for the gray continuum in the near-full band `L < h < 2L`: anchoring on unique `k`-mers of logarithmic length, and why pooled greedy extension cannot close (W1) (#506, exactly `epsilon = 1/20`)

Status: research note; independently audited (PASS with repairs R-GR-1..R-GR-7, see [gradual-near-repeat-506-review.md](gradual-near-repeat-506-review.md)); repairs applied; not Lean-checked. 2026-12-24, written against `origin/optimal-noisy` at `71f71469` (read-only clone, depth 80), audited and repaired against `cb7f6336`. It uses the merged [list-completeness-map-506.md](list-completeness-map-506.md) (the map), the merged [near-repeat-bootstrap-506.md](near-repeat-bootstrap-506.md) (the bootstrap note) and [almost-constant-proposer-506.md](almost-constant-proposer-506.md) (the almost-constant note), and the merged, audited [near-power-proposer-506.md](near-power-proposer-506.md) (the near-power note; review [near-power-proposer-506-review.md](near-power-proposer-506-review.md)); rechecked against `cb7f6336`. It takes the open target that all three notes leave: band truths whose window distances have no gap, or a near relation that is not transitive (the "gray continuum"). It proves one new raw-complete `O(nL)` proposer, `SEEDR` (Theorem SR), one exact obstruction for pooled greedy extension (Proposition GP), and records a numerical obstruction for data-chosen thresholds (Proposition AT). No leaf label is changed, no merged note is edited, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]. [proved] means proved here, or composed here from cited results at their stated scope. Links are relative to `docs/research/`.

## Plain-words summary

The open case is a true genome a little longer than a read (between one and two read lengths) in which read-length stretches are similar to each other by every amount: some pairs differ in 60 letters, some in 100, some in 500, with no clear break. Every earlier method in this band first sorts reads into groups by comparing reads with each other at a fixed cut-off. Without a clear break, some pair of stretches always sits right at the cut-off, and its reads are grouped at random.

The new method never sorts reads. It looks for a **landmark** instead: a short run of `k` consecutive letters that occurs only once in the genome. Here `k` is about `4.5 ln L` (30 letters for reads of 1000 letters). Three facts make this work.

1. **Candidates are cheap.** The first `k` letters of a read are an error-free copy of the genome's letters there about one time in `(20/19)^k`, which is a small power of `L`. So among the candidate reads of a block (about 71,000 at `L = 1000`), some read starts with an error-free copy of a landmark, except with probability below `2^-11`.
2. **Counting does not need placing.** For any short pattern of letters, there is a per-read score whose average is exactly "how many times the pattern occurs in the genome, divided by the genome length" (the inverse-channel score of the almost-constant note). With enough reads, the count becomes an exact whole number. A candidate with count 1 is a landmark.
3. **A landmark spells its neighbourhood.** For each later position and each letter, count "landmark, then this letter at this distance". The count is 1 for the true letter and 0 for the others. This spells a whole read length of genome after the landmark, without placing a single read.

Then the method hops: it takes a new landmark near the far end of what it already knows, spells the next stretch, and so on, at most 8 times. When the first landmark shows up again, the distance travelled is the genome length.

What is proved:

* `SEEDR` is raw-complete in worst-case `O(nL)` time, with read constant `1.6 x 10^9`, on every band genome in which every stretch of `ell(L)` consecutive positions (at least `0.80 L`) contains the start of a `k(L)`-letter run that occurs only once.
* That class does not depend on the window distances at all. It contains every band genome with no repeated `k(L)`-letter run (so all but a fraction `8 L^{-4.2}` of random genomes), and explicit gray genomes outside every earlier row: a slowly mutating tandem repeat (a near 150th power, with a non-transitive chain of near stretches) and a tandem whose mutation rate grows along the genome (every distance from 65 to 864 occurs, and single shifts sweep across both earlier cut-offs).

Does a greedy "extend letter by letter from overlaps" method handle every band genome whose `(L-1)`-letter stretches are all different (condition (W1))? **No, if it pools reads.** Proposition GP gives an explicit (W1) genome, `A...A C A...A G`, on which every rule of the form "weight each read by how well it matches the known context, then take the weighted majority of the next letter" picks the wrong letter once reads are 1627 letters or longer. Numerically, at 1000 letters every Hamming cut-off except exact match already fails (exact match accepts a read with probability only `5.6 x 10^-23`). The cure is signed scores (point 2), which is what `SEEDR` uses. And `SEEDR` itself does not close (W1): a genome with one exact repeat of 900 letters plus spacers (reads of 1000) is (W1) and lies outside every row, `SEEDR` included.

What stays open:

* band genomes in which some stretch of `ell(L)` positions has no unique `k(L)`-letter run: long exact repeats (from about `0.87 L` up to `L - 2` letters), long low-complexity stretches, and almost-constant genomes whose sparse defects repeat their local context;
* finding sparse landmarks (letters at chosen gaps rather than consecutive ones) in `O(nL)` time. Small exhaustive searches suggest sparse landmarks of 2 or 3 points always exist when consecutive ones need about `L/2` letters, but how to find them fast is open.

## 0. Conventions

As in the map §0 and the bootstrap note §0.

* `L >= 2`; a truth `S` is a circular word of length `h = |S|`; `W_x` (`x in Z_h`) are its cyclic length-`L` windows; `d_s(x) = Hamming(W_x, W_{x+s})`; `dmin(S) = min_{s != 0, x} d_s(x)`; `u >= 3` is the confidence exponent; `g = ceil(u/2)`.
* Channel: `K(a|a) = 19/20`, `K(b|a) = 1/60`, `lambda = 14/15`, `p0 = 29/300`, `q1 = 871/900`.
* Raw completeness (B1)–(B4) is as in the map §0. `c_B >= 1/52500` is the `X5(2)` constant ([composition3-promise-506.md](composition3-promise-506.md) §X5).
* (W1): the cyclic `(L-1)`-windows of `S` are pairwise distinct. (W1) gives a singleton own-length spectrum fibre and primitivity, so a band word with (W1) lies in `C_506(L)` (map Theorem WS, membership step; near-power note §2) [proved, imported].
* `tau_W(L)` is the Theorem WS threshold (map §3.1), `tau_N(L)` the Theorem NS threshold (bootstrap note §3). At `L = 1000`: `tau_W = 200`, `tau_N = 214` (verifier [E]).
* **Inverse channel** (almost-constant note §0 and Lemma S, audited). `M(w, y) = 59/56` if `y = w` and `-1/56` otherwise; `rho = 3307/3136`; `R = 59/56`. For a pattern `Q` with letters `w_i` at read columns `c_i` (`i < r`), `X_Q(Y) = prod_i M(w_i, Y[c_i])`.
* **`k`-mers and markers.** The `k`-mer at `x` is `S[x, x+k)`, read cyclically. It is a **marker** if it occurs at exactly one `x in Z_h`; then `x` is a *marker start*.
* `ln x < 0.6932 bitlen(x)` for every integer `x >= 1` [proved: `x < 2^{bitlen(x)}`, `ln 2 < 0.6932`].

**Lemma S (exact statistics).** [proved; almost-constant note Lemma S, re-checked by verifier [A]] For a uniformly placed noisy read, `E X_Q = c(Q)/h`, where `c(Q)` counts the cyclic occurrences of `Q` (letters `w_i` at relative offsets `c_i - c_0`). Given the start `s`, `E[X_Q | s] = 1[Q occurs at s]` and `E[X_Q^2 | s] <= rho^r`. Also `|X_Q| <= R^r`.

**Lemma LR (likelihood-ratio floor).** [proved; verifier [A]] If two windows differ in exactly `d` of a set of columns, then for every read `y` of those columns, `P_{W'}(y) >= 57^{-d} P_W(y)`. Hence `E_{W'} f >= 57^{-d} E_W f` for every `f >= 0`. *Proof.* On a differing column, `K(y|b)/K(y|a) >= (1/60)/(19/20) = 1/57`; the other columns cancel. ∎

## 1. How many reads there are (item (i))

**Lemma R (read budget).** [proved, imported: `X5(1)`, `X5(2)`; bootstrap note Lemma R(a)] Let `L < h < 2L` and `n >= c N*(B, L, 2^-u)` for some `B >= h`. Then `n >= c c_B h^4 u/L > c c_B L^3 u`, and each window gets `Bin(n, 1/h)` reads, of mean above `c c_B L^2 u`.

So in the band, coverage is never the obstruction: every window is read about `c c_B L^2 u` times, and every read covers more than half of the circle. A per-position consensus is very accurate once the reads that are pooled are the right ones. The whole difficulty is which reads to pool (§2). `SEEDR` uses `N_blk(L)` reads per block, about `1.15 x 10^11 = 115 L^3` at `L = 1000`. The read count alone would need only `c >= 7.93 x 10^6`; the binding term is the work (verifier [C]).

## 2. The three routes of the packet, evaluated

### 2.1 (a) Data-chosen thresholds

A leader pass at threshold `theta` makes clusters that are unions of window classes only if no window pair has its read-distance mean `p0 L + lambda^2 d` near `theta`. By Lemma C of the bootstrap note, `d_s(·)` moves in steps of at most 1, so on a gray truth every integer between `min_x d_s(x)` and `max_x d_s(x)` is attained [proved, imported]. So a threshold chosen from data, by any rule, still meets a pair at its own scale.

**Proposition AT (no threshold works on a gray truth).** [numerical; verifier [G], exact convolution in floating point] Take the explicit truth `E3` of §5.2 (`L = 1000`, `h = 1500`; its distances fill every integer of `[65, 864]`). For every integer threshold `theta`, some window pair is misclassified with probability at least `1.146 x 10^-3` (scanned for `0 <= theta < 400`; for larger `theta` the join probability at distance 65 only grows): either two reads of the same window are split, or two reads of windows at distance 65 are joined. The best `theta` is `126`. For every `theta` inside the gray interval `[p0 L + lambda^2 65, p0 L + lambda^2 864]` (every integer checked), some attained distance gives a join probability between `0.44` and `0.56` (both outcomes at least `0.4463` for every integer `theta`). A block of Theorem WS needs every pair right with probability `1 - 1/(192 M^2)`, about `1 - 3 x 10^-14` at `L = 1000`.

So (a) handles gapped truths only, which `WSEP` and `NPOW` (whose class contains the retired `TWIN`'s) already cover at their scales. It adds nothing to the gray continuum [judgement].

### 2.2 (c) Greedy extension by pooled reads

"Start from a read, and extend letter by letter, deciding each next letter by the reads that match the known context" is a pooling rule. Its weakness is exact, and it holds on a (W1) truth.

**Proposition GP (pooled extension takes a wrong branch).** [proved; verifier [F]] Let `L >= 3` and `S_GP(L) = A^{L-2} C A^{L-2} G`, of length `h = 2L - 2`.

1. `S_GP(L)` is in the band and has (W1), so it lies in `C_506(L)`.
2. Let `x_0` be the read start whose last column is the `C`, and `w` the first `L - 1` letters of `W_{x_0}` (the left context of the `C`). Exactly `2L - 4` windows have a context at Hamming distance exactly 2 from `w` and the letter `A` in their last column. `x_0` is the only window whose last letter is `C`; every other window ends in `A` or `G`.
3. Let `f : Sigma^{L-1} -> [0, inf)` be any read weighting computed from the first `L - 1` columns, chosen independently of the reads it is applied to (a Hamming cut-off against `w`, an exact-match test, a likelihood weight against a provisional reference, a soft-EM weight). Let `V_b` be the sum of `f(Y[0, L-1))` over the reads whose last column shows `b`. Then

   `E V_A - E V_C >= (14/15)(n/h) alpha ((2L - 4)/3249 - 1)`, with `alpha = E[f | the read comes from x_0]`.

   So for `L >= 1627` and every `f` with `alpha > 0`, the expected weighted vote prefers `A`, the wrong letter. If `0 <= f <= 1`, then `Pr[V_C >= V_A] <= exp(-n mu^2/2)` with `mu = (E V_A - E V_C)/n`, by Hoeffding.
4. The same holds for the right context of `C` and for both contexts of `G` (the word is symmetric under reversal followed by `C <-> G` and a rotation).
5. *(Every context length.)* [proved; verifier [F] and audit checker [F]] The same holds for a weighting `f` of the first `j` columns that votes on column `j`, for every `1 <= j <= L - 1`. Let `x_j` be the read whose column `j` is the `C`. Its context is `A^j` when `j <= L - 2`. The `2(L - 2 - j)` windows with `A^{j+1}` as their first `j + 1` letters have the same context, so they are at Hamming 0. For `j = L - 2`, the `2L - 4` windows with one defect in their first `L - 2` columns and `A` in column `L - 2` are at Hamming 1. By Lemma LR the expected vote prefers `A` whenever the windows with `A` in column `j` have `sum 57^{-d} > 1`. That holds for every `j <= L - 3` with `L >= 4`, for `j = L - 2` with `L >= 31`, and for `j = L - 1` with `L >= 1627`.

*Proof.* (1) The runs of `A` have length `L - 2`, so every `(L-1)`-window contains `C` or `G`, and the positions of `C` and `G` inside it fix its start. `L < 2L - 2 < 2L` for `L >= 3`. (2) Exact count, verifier [F] for `L in {6, 9, 20, 57, 300, 1000, 1627}` and both sides; structurally, the competitors are the `L - 2` windows whose context contains `G` at offset `L - 2 - e` instead of `0` (`e = 0..L-3`), and the `L - 2` windows after `C` whose context contains `C` in place of `G`. (3) Given the start, the context columns and the last column are independent, so `E[f(Y) 1[Y_{L-1} = b]] = (1/h) sum_x E_x[f] K(b | S[x + L - 1])`. Windows ending in `G` contribute `K(A|G) - K(C|G) = 0`, windows ending in `A` contribute `(14/15) E_x f >= 0`, and `x_0` contributes `-(14/15) alpha`. By Lemma LR with `d = 2`, each of the `2L - 4` competitors has `E_x f >= alpha/3249`. And `2L - 4 > 3249` iff `L >= 1627`. (4) By the symmetry and the same count. ∎

[numerical, verifier [F]] At `L = 1000` (below the general bound), every Hamming cut-off test `f = 1[Hamming(Y[0, L-1), w) <= theta]` with `theta >= 1` already votes wrong in expectation; only `theta = 0` (exact match, accepted with probability `5.6 x 10^-23`) does not.

**Consequence for (c).** A greedy run around the circle must decide `C` or `G` from one side's context unless its starting window contains both, and only 2 of the `h` windows do. So pooled greedy extension fails on `S_GP(L)` for `L >= 1627`, from all but a fraction `2/h` of starts, whatever its nonnegative weighting and context length (items 3 and 5) [proved]. `S_GP(L)` is listed anyway, by the almost-constant note's `MR_j` (its letter `C` occurs once, class C1; it also has exactly two defects, class C2) [proved, imported]. The failure is the method's, and the reason is Lemma LR: nonnegative weights cannot cancel the many near-twins. The signed two-point count `c((0, G), (L-1, C)) = 1` decides the step at once. Signed counts anchored on a unique pattern are route (b), and that is what `SEEDR` does.

### 2.3 (b) Anchored pattern counts

Lemma S makes every short pattern count exact with `O(h^2 rho^r log)` reads, without placing any read. The obstruction is the anchor: a pattern that occurs exactly once. The almost-constant note finds anchors among one- and two-point patterns of non-majority letters. In general truths short sparse patterns are not unique (each 2-point pattern occurs about `h/16` times in a random word). Consecutive `k`-mers with `k = Theta(log L)` are unique in most words, and, unlike sparse patterns, they can be **read off the reads themselves**: a read's first `k` letters are an error-free copy with probability `(19/20)^k`. That is the design of `SEEDR`.

## 3. The algorithm `SEEDR` (item (iii))

**Parameters**, computed from `L` and `u` with exact integer arithmetic:

* `k = k(L)`, the largest `k >= 1` with `5^k <= 4^k L` (so `k = floor(log_{5/4} L)`: 26 at `L = 400`, 30 at `10^3`, 34 at `2000`, 61 at `10^6`);
* `J = 8` relay rounds; `Delta = ceil((L + k - 1)/8)`; `ell = ell(L) = L - k + 1 - Delta` (321, 842, 1712, 874932 at the same `L`; `ell/L >= 0.8024` for every `L >= 400`, least at `L = 415`);
* `eps = 1/(8L)`, `eps_E = 1/(4L)`;
* `N_c = ceil(7.6252 * 2L (20/19)^k)`;
* for `r >= 1`, `e > 0` and an integer `X >= 1`, `B(r, e, X) = ceil((2 rho^r + 2(R^r + 1) e/3) e^{-2} * 0.6932 bitlen(X))`;
* `m_T = B(k, eps, 4096 N_c)`, `m_E = B(k + 1, eps_E, 32768 L)`, `m_R = B(k, eps, 4096 L)`;
* `N_blk = N_c + m_T + (J + 1) m_E + J m_R` reads per block;
* `W_blk = k N_c + k N_c m_T + (J + 1) m_E (2k + 8L) + J k ell m_R`, a bound on the block's elementary steps.

**Algorithm `SEEDR`** (inputs `n`, `L`, `u`, reads; no `B`, no `h`).

0. *Guard.* If `L < 400`, `u < 3` or `n < g max(N_blk, ceil(W_blk/L))` (saturating products), output `A^L`.
1. *Blocks.* For `j = 1..g`, block `j` is the next `N_blk` reads, split into consecutive fresh sub-blocks in the order used below. On each block:
   * (a) *Candidates.* `v_i` = the first `k` letters of read `i`, for the `N_c` reads of the first sub-block.
   * (b) *Count test* (`m_T` reads). For each `i`, `z_i` = the mean over the sub-block of `X_{v_i}`, placed at columns `0..k-1`. Let `A = {i : z_i > 1/(4L)}`. If `A` is empty, the block outputs ⊥. Let `z_min = min_{i in A} z_i`, let `i*` be the least `i in A` with `z_i <= z_min + 2 eps`, `v = v_{i*}` and `z* = z_{i*}`.
   * (c) *Reveal* (`m_E` reads). Work in offsets relative to the occurrence of `v`. Put `V[o] = v[o]` for `o < k`. For `k <= o <= L - 1` and each letter `b`, estimate `c(v ∪ {(o, b)})/h` by the mean of `X_v(Y[0, k)) M(b, Y[o])`, and set `V[o]` to the letter of largest estimate (ties by `A < C < G < T`). Set `hi = L - 1`.
   * (d) *Relays and length*, for rounds `t = 0, 1, ..., J`:
     * *Reappearance.* If some `o in [1, hi - k + 1]` has `V[o, o + k) = v`, let `h^` be the least one. If `L < h^ < 2L`, the block word is `V[0, h^)` in canonical (least) rotation; otherwise ⊥. Stop.
     * If `t = J`, output ⊥.
     * *Relay test* (`m_R` fresh reads). For each `y in [hi - k + 2 - ell, hi - k + 1]`, let `z_y` be the mean of `X_{V[y, y+k)}` at columns `0..k-1`. `y` is *usable* if `|z_y - z*| <= 2 eps`. If none is usable, output ⊥. Let `y` be the largest usable one.
     * *Relay reveal* (`m_E` fresh reads). For `hi + 1 <= o <= y + L - 1` and each letter `b`, estimate the count of `V[y, y+k) ∪ {(o - y, b)}` as in (c), and set `V[o]` to the letter of largest estimate. Set `hi = y + L - 1`.
2. *Vote.* Take the Boyer–Moore majority of the `g` block words. If it occurs more than `g/2` times and is not ⊥, output it; otherwise output `A^L`.

**Exact arithmetic.** `X_v(Y)` depends only on the number `mm` of mismatches between `v` and `Y[0, k)`: `X_v = (-1)^{mm} 59^{k - mm}/56^k`. So every estimate is a combination of integer counters, indexed by `mm` (and by column and letter in the reveals), with `O(k)`-word rational coefficients. Counters fit in one word. The combinations and the comparisons with `1/(4L)`, `z_min + 2 eps` and `z* ± 2 eps` cost `O(k^2)` word operations each, `O(N_c k^2 + J k^2 L)` per block, below `W_blk`.

## 4. Theorem SR

**Home class.** For `L >= 400`, `H_SR(L)` is the set of circular words `S` with `L < |S| < 2L` such that

* (K) every cyclic arc of `ell(L)` consecutive positions of `S` contains a marker start for `k = k(L)`.

For `L < 400`, `H_SR(L)` is empty (`SHORT` covers those lengths). (K) is a property of `S` and `L` alone.

**Lemma K1.** [proved; verifier [D], brute force on binary words with `h <= 12`, every `k` and every `ell <= L - k`] If `ell <= L - k` and (K) holds at `(k, ell)`, then `S` has (W1). So `H_SR(L) ⊆ C_506(L)`.

*Proof.* If the `(L-1)`-windows at `x != y` coincide, then the `k`-mers at `x + i` and `y + i` coincide for `0 <= i <= L - 1 - k`. That is an arc of `L - k >= ell` consecutive starts, none of them a marker start. ∎ The mutated verifier finds counterexamples at `ell = L - k + 1`.

**Theorem SR.** [proved; constants: verifier [B], [C]] `SEEDR` satisfies (B1) and (B3): it runs in worst-case `O(nL)` word-RAM work on every input. For every `L >= 2`, every `S in H_SR(L)`, every integer `u >= 3` and every `n >= g max(N_blk, ceil(W_blk/L))`, it outputs a rotation of `S` with probability at least `1 - 2^-u`. Under the promise, `n >= c_SR N*(B, L, 2^-u)` with `B >= |S|` implies the guard, with `c_SR = 1.6 x 10^9`. So `SEEDR` is raw-complete on `H_SR(L)` with `c_SR = 1.6 x 10^9`.

*Proof.* Fix `L >= 400`, `S in H_SR(L)`, `h = |S|`, and one block. Sub-blocks use disjoint reads; condition on everything before each sub-block when bounding its event. Each of the following events fails with probability at most `2^-11`.

* (G_c) *Some candidate is an error-free copy of a marker.* A candidate comes from a uniform start and is error-free on its `k` columns with probability `(19/20)^k`. (K) gives at least one marker start, so each candidate is such a copy with probability at least `(19/20)^k/h > (19/20)^k/(2L)`. All `N_c` miss with probability at most `exp(-N_c (19/20)^k/(2L)) <= exp(-7.6252) < 2^-11`, since `7.6252 > 11 ln 2`.
* (G_T) *Every count-test estimate is within `eps` of `c(v_i)/h`.* Given the candidates, the `X_{v_i}` are iid with `|X - E X| <= R^k + 1` and variance at most `rho^k` (Lemma S). Bernstein's inequality gives each failure at most `2 exp(-m_T eps^2/(2 rho^k + 2(R^k + 1) eps/3)) <= 2/(4096 N_c)`, because `0.6932 bitlen(4096 N_c) >= ln(4096 N_c)`. The union over `N_c` candidates is at most `2^-11`.
* (G_E) *Every reveal estimate is within `eps_E` of its mean* (one event for the first reveal, one for each relay reveal: `J + 1` events). The statistic has `k + 1` points; at most `4L <= 8L` queries; Bernstein as above with `B(k + 1, eps_E, 32768 L)`.
* (G_R) *Every relay-test estimate is within `eps` of its mean* (`J` events). At most `ell <= L` queries; `B(k, eps, 4096 L)`.

The block fails with probability at most `(3 + 2J) 2^-11 = 19/2048 < 1/64` (verifier [B]).

*Decisions on the good events.* [proved; verifier [B], exact for every `h` of the band at `L = 400..520` and at `L in {1000, 4000, 10^6}`; each inequality reduces to `h < 2L` or `h > L`] Write `c = c(v_i)`.

* Count 0 gives `z <= eps = 1/(8L) < 1/(4L)`; count 1 gives `z >= 1/h - eps > 3/(8L) > 1/(4L)`. So `A` is the set of true `k`-mers among the candidates.
* By (G_c) some candidate in `A` has count 1, so `z_min <= 1/h + eps`. Count `>= 2` gives `z >= 2/h - eps > 1/h + 3 eps` (that is `4 eps < 1/h`, i.e. `h < 2L`). So `z_{i*} <= z_min + 2 eps <= 1/h + 3 eps` forces `c(v) = 1`: `v` is a marker, with occurrence `x_v`, and `|z* - 1/h| <= eps`.
* *Reveal.* `v` occurs once, so `c(v ∪ {(o, b)}) = 1[S[x_v + o] = b]`. Its estimate is `>= 1/h - eps_E > eps_E` for the true letter and `<= eps_E` for the others (`1/h > 1/(2L)`). So `V[o] = S[x_v + o]` for `0 <= o <= L - 1`. By induction, `V[o] = S[x_v + o mod h]` for every revealed `o`.
* *Relay test.* `V[y, y+k)` is a true `k`-mer, so its count is at least 1. Count 1 gives `|z_y - z*| <= 2 eps`; count `>= 2` gives `z_y - z* >= 1/h - 2 eps > 2 eps`. So the usable `y` are exactly the marker starts in the arc `[hi - k + 2 - ell, hi - k + 1]`. That arc consists of `ell` consecutive positions and lies inside the known part (`hi - k + 2 - ell >= Delta >= 1`), so by (K) it contains one. The relay reveal is correct as in the first reveal. The new `hi` is at least `hi + L - k + 1 - ell = hi + Delta`.
* *Length.* `v` occurs only at `x_v`, so `V[o, o + k) = v` iff `o ≡ 0 (mod h)`. The first reappearance at `o >= 1` is at `o = h`, and it is found once `hi >= h + k - 1`. Before that no false reappearance is possible. Starting from `hi = L - 1`, the target is at most `2L + k - 2` (since `h <= 2L - 1`), and `J Delta = 8 ceil((L + k - 1)/8) >= L + k - 1`. So `h^ = h` within the `J` rounds, and the block word is `canon(S)`.

*Amplification.* Blocks are independent. The vote fails only if at least `g/2` blocks fail, which has probability at most `2^g (19/2048)^{g/2} <= 2^g (1/64)^{g/2} = 4^{-g} <= 2^-u` (verifier [B], also the exact binomial tails for `u <= 60`).

*Work (B3).* On every input the loops are bounded by the parameters: candidates `N_c`, sub-block sizes, `J`, offsets `< L`, relay arcs of `ell` starts, and `V` has fewer than `L + J L` entries. Per block, the candidate extraction costs `k N_c`; the count test `k N_c m_T` (one mismatch count per candidate and read); each reveal `O(k + L)` per read; each relay test `k ell m_R`; together at most `W_blk` elementary steps, plus `O(N_c k^2 + J k^2 L)` exact-arithmetic word operations (§3) and `O(L^2)` for the reappearance checks and the canonical rotation. The vote costs `O(gL)`; the parameters `O(k^2) = O(log^2 L)`. Under the guard `g W_blk <= nL + gL` and `g N_blk <= n`, so the total is `O(nL)`; for `L < 400` or a failed guard it is `O(L)` plus reading the parameters. Indices fit in `O(1)` words of `O(log(nL + 2))` bits; the output has length below `2L`.

*Read budget.* Under the promise at `B >= h > L`, Lemma R gives `n >= c c_B h^4 u/L > c c_B L^3 u`. With `g/u <= 2/3` for `u >= 3`, the guard holds whenever `c >= (2/3) max(N_blk, ceil(W_blk/L))/(c_B L^3)`. [proved; verifier [C]] The right side is at most `1.5265 x 10^9` for every `L >= 400`. For `400 <= L <= 20000` this is checked exhaustively with exact rationals: the largest value is `1.52646 x 10^9`, at `L = 414`, where `k` steps to 27. For `L > 20000`, a majorant replaces `k` by `ln L/ln(5/4)`, `ceil(x)` by `x + 1`, `bitlen(x)` by `log2 x + 1` and `ell` by `L`. Every piece of `N_blk` and `W_blk` then increases with `L`. On `[2 x 10^4, 10^30]` it is bounded interval by interval: on each `[a, 1.01 a]`, the numerator pieces are evaluated at `1.01 a` and the powers of `L` in the denominators at `a`. The largest such bound is `4.04 x 10^8`. For `L >= 10^30` the need is at most `(2/3) 52500 sum_i c_i (ln L)^{p_i} L^{e_i}`, with seven explicit terms, `p_i <= 2` and every `e_i <= a + b - 1 < -0.53`, where `a = ln(20/19)/ln(5/4)` and `b = ln rho/ln(5/4)`. Each term decreases once `ln L > 2/0.532`, and their sum at `10^30` is below `10^-3`. The work term dominates: the read term alone needs at most `7.93 x 10^6`. ∎

**The failure probability, exactly** (item (iv)). Per block: `19/2048`, split as `2^-11` for each of the candidate miss, the count test, the first reveal, and the `J = 8` relay tests and `8` relay reveals. Overall: at most `4^{-g} <= 2^-u`, with `g = ceil(u/2)`.

## 5. What the home class contains (item (ii))

### 5.1 General members

* [proved] Every band word with `L >= 400` whose cyclic `k(L)`-mers are pairwise distinct lies in `H_SR(L)`: every position is a marker start.
* [proved] For a uniformly random word of length `h` with `L < h < 2L` and `L >= 400`, two given cyclic `k`-mers coincide with probability `4^{-k}` (also when they overlap, since equality then means a `(k+s)`-letter string has period `s`). So the word fails the previous item with probability at most `C(h, 2) 4^{-k} < 2L^2 4^{-k} <= 8 L^{-4.21}`, using `4^k > L^{6.21}/4`.
* [proved] (K) does not depend on the window distances. It holds for near powers with any number of copies, any defect density and any distance spectrum, as long as unique `k`-mers recur within every `ell(L)` positions. The near-power note's class needs `p <= 16` copies, a gap and transitivity (it contains the class of the retired `TWIN`, which needed a near square at its scale); `WSEP` needs `dmin >= tau_W`.
* [judgement] `H_SR` neither contains nor is contained in `H_WS`, `H_NS`, `H_NP` or `H_MR` in general. No containment is claimed.

### 5.2 Explicit members outside every row

[numerical, verifier [E]: exact computation over all window pairs] At `L = 1000` (`k = 30`, `ell = 842`, `tau_W = 200`, `2 tau_N = 428`, `3 tau_N = 642`). The tandem builder: `U` is a uniform word of length `q`; copy after copy is appended, and after each copy `rate(c)` positions of `U` are changed to a uniform other letter (CPython `random.Random(506)`). Then a deterministic edit makes the two largest letter counts equal (verifier `tie_fix`).

| Word | Construction | `h` | (K) (longest markerless run) | `dmin` | Distances attained | Shape |
| --- | --- | --- | --- | --- | --- | --- |
| `E1` | tandem, `q = 10`, one mutation per copy | 1500 | yes (0) | 102 | 102..866, with gaps | near 150th power; chain: `d_10 in [102, 117]`, `d_20 in [189, 211]`, so at cut-off 150, `W_x ~ W_{x+10} ~ W_{x+20}` but `W_x` is far from `W_{x+20}` |
| `E3` | tandem, `q = 25`, one mutation per copy for 40 copies, then four | 1500 | yes (13) | 65 | **every integer of `[65, 864]`** | no gap; `d_50` sweeps `[106, 214]` across `tau_W`, `d_150` sweeps `[258, 450]` across `2 tau_N` |

Both have (W1), `h >= 4L/3` and `h >= 6L/5` (so `R2`). Given these facts they lie outside every row of the map's §2.1 table and of the later notes [proved, from the computed facts]:

* `dmin < tau_W`: outside `H_WS`; `dmin < 13L/50 - 1 = 259`: outside `W_band`, `H_gamma3` and `W_R1`;
* a window pair at distance in `[428, 642)`: (G) fails, so outside `H_NP` (`NPOW`) and hence outside the retired `H_NS` (`TWIN`);
* the two largest letter counts tie: (H1) fails, so outside `H_MR` (`MR_0..2`);
* all four letters occur: not `a^{h-1} c` (`ONEDEF`);
* `3h >= 4L`: outside the gap-elimination marker band; `h < 9962`: the separated length certificate's class (A) is empty there, and `h < 9.6 x 10^5`: the bounded-ambiguity length certificates' classes are empty (map §2.1 notes);
* `L >= 400`: not `SHORT`; `h < K`: not an `R3` or `R4` row.

These are the packet's three examples: a slowly mutating tandem-like structure (`E1`), overlapping near-repeats at every multiple of the period (both), and a non-transitive chain (`E1`), plus a spectrum with no gap at all (`E3`).

## 6. Does greedy extension with high coverage handle every (W1) band truth?

The packet asked whether option (c) closes `R1` for every band truth with (W1). The answer has three parts.

1. **Pooled (c): refuted.** [proved, Proposition GP] For `L >= 1627`, the (W1) truth `S_GP(L)` defeats every read-pooling extension rule with nonnegative weights. The obstruction is Lemma LR: `2L - 4` near-twin contexts at Hamming 2 each keep at least `57^{-2}` of the true context's weight. No coverage helps: the expected vote is wrong.
2. **Signed (c) = anchored counts.** Replacing pooling by signed inverse-channel counts anchored on a marker is exactly route (b) and Theorem SR. What it needs is a marker that can be found. (W1) always gives one, since every `(L-1)`-window is unique [proved]. But that marker has `L - 1` points, and a pattern of `r` points costs `rho^r` in variance (Lemma S), which is exponential in `L`.
3. **`SEEDR` does not close (W1).** [numerical, verifier [E]] `E4 = R X R Y` with `R` uniform of length 900, spacers `X`, `Y` of lengths 40 and 60 (seed 506; the letter counts tied by edits inside `X` and `Y` only), `h = 1900`, `L = 1000`. It has (W1), its longest markerless run is 875 `>= ell = 842` (so (K) fails), `dmin = 61`, every integer of `[61, 801]` occurs as a distance, and `d_940` sweeps `[61, 747]`. By the same list as §5.2, it lies outside every row. So the (W1) part of the band is not closed by this note.

Where the remaining gap sits. [numerical, verifier [I], exhaustive over binary (W1) band words with `4 <= L <= 7`, `h <= 13`, up to rotation] The least number of points of a unique pattern (any offsets inside one window) is at most `2, 2, 3, 3` for `L = 4, 5, 6, 7`, while the least length of a unique consecutive run reaches `2, 3, 3, 4` (on almost-constant words, for example `AAAACAAC` at `L = 7`). [judgement] This suggests that (W1) truths have small *sparse* markers even when consecutive ones are long, so the missing piece is a fast search for sparse markers, not more reads. Whether every (W1) band truth has an `O(log L)`-point marker is open, and so is finding one in `O(nL)` time.

## 7. Obstructions (item (v))

1. **Contiguous seeds.** [proved] (K) fails whenever an exact repeat of length at least `ell(L) + k(L) - 1` occurs (the starts inside it are not markers), for example `E4`; and on almost-constant truths whose sparse defects repeat their local `k`-contexts. Two seeds per read (first and last `k/2` columns, "split seeds") would anchor across exact repeats up to `L - k`, at the same candidate cost. The split marker then reveals only its own window, so relays across the repeat need the almost-constant note's "usable pattern" rule. Not done [judgement].
2. **Seed length.** [proved arithmetic] The count test costs `N_c m_T k ~ (20/19 · rho)^k L^3 log L` per block, and `(20/19) rho = 1.1100`. The budget is `c c_B L^4`. So `k` can grow at most like `ln L/ln 1.11 = 9.6 ln L` with an absolute constant. The note takes `k = log_{5/4} L` (`4.48 ln L`); larger `k` up to that limit gives a larger class at a larger constant.
3. **Length from a single marker.** [proved arithmetic] With `h <= 2L - k`, one marker already reveals the whole circle (offsets `k - L .. L - 1`), but its length is not determined. Placement averaging of the marker (almost-constant note Lemma V) needs about `k rho^k L^3` reads, which is not `O(c_B L^3)` for `k = Theta(log L)`. Hence the relays and the reappearance rule.
4. **Pooling.** [proved] Proposition GP: no nonnegative read weighting can follow a context through a family of `57^d` near-twins at Hamming `d`.
5. **Thresholds.** [numerical] Proposition AT.

## 8. How this changes the map

New row for the map's §2.1 table:

| Regime of the truth | Listed by (raw-complete, fast) | `c_q` | Source (audit state) |
| --- | --- | --- | --- |
| `L < h < 2L`, `L >= 400`, (K): every arc of `ell(L) >= 0.80 L` positions contains the start of a `k(L)`-mer that occurs once, `k(L) = floor(log_{5/4} L)` (`R1` and the bottom of `R2`; any distance spectrum) | **`SEEDR` (new)** | `1.6 x 10^9` | **Theorem SR** (this note, audited, PASS with repairs R-GR-1..R-GR-7) |

Changes:

1. **Band open part (`h < 2L`, `L >= 400`).** [proved, set algebra on the rows] An unlisted band truth now has `dmin < tau_W`, fails (K), and lies outside `H_NP` (which contains `H_NS`), `H_MR`, `D1` and the marker class. Failing (K) means some arc of `ell(L)` consecutive positions in which every `k(L)`-mer recurs elsewhere. In particular every band truth with no repeated `k(L)`-mer is listed, and so are the packet's gray examples `E1` and `E3`. What is left is repeat-rich: exact repeats of length about `0.87 L` to `L - 2` (`E4`), long low-complexity stretches, and almost-constant truths outside `H_MR` [judgement on the description].
2. **Gray continuum.** The near-power note's §8.4 and the bootstrap note's §5.3 list "no gap" and "non-transitive" truths as open. Those with (K) are now listed, whatever their spectrum [proved]. Proposition AT and Proposition GP record why thresholds and pooling cannot be the route [numerical; proved].
3. **Family size.** The merged fast family has `k = 40`: the map's 35, `MR_0..2` and `ONEDEF0`, with `NPOW` and `NPOW0` in place of `TWIN`, sepgen and `TWIN0` (near-power note §10 item 1). `SEEDR` adds one, which gives `k = 41 <= 128`, inside Proposition LC-K (map §3.6) [proved arithmetic]. `c_SR = 1.6 x 10^9` is far below the table's largest `c_q`, so `C = max(18 max_q c_q + 1, C_LO(k))` does not change.
4. **Fast contests (FC).** [proved, imported: map §2.6, LO-CP at family size `k <= 128`] Every truth of `H_SR` is resolved when `|S| <= 2.49 x 10^13`, and at every `|S|` when `L <= 2.9 x 10^9`. So, by Corollary LIST-END, the length-blind `O(nL)` target holds on `H_SR` in those ranges.
5. **`R0`.** Not touched. The `h = L` analogue would need a marker among `O(u + ln L)` reads per rotation (Lemma R(b) of the bootstrap note), and a `k`-mer candidate is error-free only with probability `L^{-0.23}`: the candidate count alone exceeds the `h = L` budget [judgement].

## 9. Verifier

[verify_506_gradual_near_repeat.py](verify_506_gradual_near_repeat.py) (standard library, `python3 -I`) prints `OK: 4266822 checks passed (10 blocks; ...)` in about 45 s. The audit checker prints `OK: 1159906 checks passed (...)` in about 30 s, and its `--mutate` is caught by all 9 blocks. `--mutate` replaces one claim per block by a false variant; it prints `MUTATION: 10/10 blocks caught` and exits 1 (2 if a block misses). Blocks:

* **[A]** The inverse-channel identities; `rho = 3307/3136` and `59/3136`; `E[X_Q | s] = 1[Q occurs at s]` and `E[X_Q^2 | s] <= rho^r` by full enumeration of the noise for `k`-mers plus one extension point (forward and backward placements) on random small words; the likelihood-ratio floor `1/57`.
* **[B]** `k(L)`, `ell(L)`, `8 Delta >= L + k - 1`, `1 <= ell <= L - k`, the relay arc inside the known part, `5k <= L`, exhaustively for `400 <= L <= 10^6`; the least `ell/L`; the decision margins exactly for every `h` of the band at `L = 400..520` and at three larger `L`; `7.6252 >= 11 ln 2`; the Bernstein sizes; the block failure `19/2048`; the vote bound and exact binomial tails.
* **[C]** `c_SR = 1.6 x 10^9`: exact rationals for `400 <= L <= 20000` (largest need `1.5265 x 10^9` at `L = 414`; the read term alone `7.93 x 10^6`), an interval majorant on `[2 x 10^4, 10^30]`, and an analytic tail beyond.
* **[D]** Lemma K1 by brute force; the exact-oracle block (every estimate equal to its mean, and again with every estimate perturbed uniformly inside its proved tolerance) returns `canon(S)` from every marker start on random words with (K), some of them planted tandems; the count-one selection and relay tests under perturbations inside `±eps`.
* **[E]** `tau_W(1000) = 200`, `tau_N(1000) = 214`, `k(1000) = 30`, `ell(1000) = 842`; for `E1`, `E3`, `E4` every fact of §5.2 and §6 item 3, each asserted: the (K) status and longest markerless runs `0, 13, 875`, `dmin` and the maxima `866, 864, 801`, the gaps, `E1`'s chain `d_10 in [102, 117]`, `d_20 in [189, 211]`, `E3`'s sweeps `d_50 in [106, 214]`, `d_150 in [258, 450]`, and `E4`'s `d_940` range `[61, 747]`.
* **[F]** Proposition GP: (W1) at `L <= 1000` and at `1627`, the `2L - 4` competitors on both sides, the first `L` with `2L - 4 > 3249`, (K) failing for `S_GP(1627)`, the Hamming-cut-off votes at `L = 1000` [numerical], and item 5 at every context length `j` for `L in {6, 31, 57, 300, 1627}` and both defects: the `2(L - 2 - j)` windows at Hamming 0, the `2L - 4` at Hamming 1 for `j = L - 2`, and `sum 57^{-d} > 1` in exact rationals where item 5 says so.
* **[G]** Proposition AT on `E3` [numerical]: the best-threshold error in `[1.146, 1.1465) x 10^-3`, and both outcomes at least `0.4463` at every integer `theta` of the gray interval.
* **[H]** [numerical] Two runs of `SEEDR` with real noisy reads at `L = 20`, `h = 23, 27`, `k = 4`, with reduced sub-blocks (`N_c = 300`, `m_T = m_R = m_E = 5 x 10^4`), not the theorem's sizes (`N_blk` is about `1.15 x 10^11` at `L = 1000`). Both return `canon(S)`. This checks the code path and the decision rules, not the constants.
* **[I]** The census of §6 [numerical].
* **[J]** Every relative link of this note resolves in `docs/research/`.

Not checked: the imported theorems (`X5`, Lemma S's derivation, the membership step for (W1), Corollary 1 of the near-twin note behind FC, LO-CP), Bernstein's and Hoeffding's inequalities themselves, and a full block at the theorem's sizes (infeasible: about `1.15 x 10^11` reads at `L = 1000`).

## Audit

Independent audit: [gradual-near-repeat-506-review.md](gradual-near-repeat-506-review.md), verdict **PASS with repairs R-GR-1..R-GR-7** (Theorem SR correct as stated, with its constants; Lemma K1, the class-size bound, Lemma LR, Propositions GP and AT and the explicit members correct; no finding changes a claim's truth), audit checker [verify_506_gradual_near_repeat_audit.py](verify_506_gradual_near_repeat_audit.py). The review was written against `cb7f6336`, where the near-power note is merged, and so is this repair. All repairs are applied above:

* **R-GR-1 (moderate; `c_SR` beyond `L = 20000`).** The floating-point grid to `10^18` is replaced by a complete argument (§4, *Read budget*): exact rationals on `[400, 20000]`, an interval majorant on `[2 x 10^4, 10^30]` (numerator pieces at the right end of each `[a, 1.01 a]`, powers of `L` in the denominators at its left end; largest bound `4.04 x 10^8`), and an analytic tail of seven decreasing terms beyond `10^30` (sum below `10^-3`). Verifier [C] checks all three; §9 [C] is reworded.
* **R-GR-2 (low).** The read-budget condition uses the guard's `ceil(W_blk/L)`, in §4 and in verifier [C]. The maximum is unchanged (`1.52646 x 10^9` at `L = 414`).
* **R-GR-3 (low; family count).** The merged fast family is `k = 40` (near-power note §10 item 1: `NPOW` and `NPOW0` in place of `TWIN`, sepgen and `TWIN0`, the five BRA generators kept). `SEEDR` makes `k = 41 <= 128` (§8 item 3, Ledger result 7, next packet item 4).
* **R-GR-4 (low; provenance).** The status line cites the near-power note as merged and audited, rechecked against `cb7f6336`. §2.1, §5.1, §5.2 and §8 item 1 treat `TWIN` as retired, its class inside `H_NP`. Verifier [J] resolves every link in `docs/research/` only; the side-folder paths are removed.
* **R-GR-5 (low; plain words).** A block has about 71,000 candidate reads at `L = 1000`, and the proof needs an error-free copy of some landmark, except with probability below `2^-11`. At 1000 letters every Hamming cut-off except exact match fails.
* **R-GR-6 (low; scope of Proposition GP).** Item 5 extends the obstruction to a weighting of the first `j` columns for every context length `1 <= j <= L - 1` (from `L >= 4` for `j <= L - 3`, `L >= 31` for `j = L - 2`, `L >= 1627` for `j = L - 1`); the consequence for (c) cites items 3 and 5. Verifier [F] checks item 5 in exact rationals.
* **R-GR-7 (low; verifier coverage).** Verifier [E] asserts every quoted number of §5.2 and §6 item 3 (markerless runs `0, 13, 875`, maxima `866, 864, 801`, `E1`'s chain, `E3`'s sweeps, `E4`'s `d_940` range). [G] pins the best-threshold error to `[1.146, 1.1465) x 10^-3` at `theta = 126` and checks every integer `theta` of the gray interval (both outcomes at least `0.4463`); §2.1 says so. [F] has the context-length check of R-GR-6. §9 describes the blocks accordingly.

Audit checker: one change, recorded here. Its block [I] tested findings R-GR-3, R-GR-4 and R-GR-5 by reading the near-power note from a clone next to the checker (`repo/docs/research/`). It now looks in its own folder first, which is `docs/research/` once merged, and the clone path is kept as a fallback. It also checks that the repaired note states the family as `k = 41`, cites the near-power note as merged, and quotes about 71,000 candidates at `L = 1000`. Its other blocks check mathematics that the repairs leave unchanged, so no other check changes.

## Ledger

**Question.** The packet asked for a raw-complete `O(nL)` proposer for an explicit sub-class of band truths `L < h < 2L` whose window distances have no gap or a non-transitive near relation (the gray continuum), with `N*` and coverage, the class as a property of `S` with members outside every row, word-RAM time, exact failure constants and obstructions. It asked to evaluate (a) adaptive thresholds, (b) pattern counts or seed consensus, (c) greedy iterative extension, and whether (c) handles every (W1) band truth.

**Result.**

1. Coverage in the band is about `c c_B L^2 u` reads per window (Lemma R); the difficulty is which reads to pool.
2. **(a)** fails on gray truths: Proposition AT [numerical].
3. **(c)** with pooling fails on a (W1) truth for `L >= 1627`, for every nonnegative read weighting: Proposition GP [proved]; numerically every Hamming cut-off fails at `L = 1000`.
4. **(b)**, in the form of **Theorem SR**: `SEEDR` (unique `k`-mer seeds read off the reads, exact signed counts, a forward reveal, at most 8 relays, length from the seed's reappearance) is raw-complete in worst-case `O(nL)` on `H_SR(L)` (condition (K)), with `c_SR = 1.6 x 10^9` and block failure `19/2048`.
5. `H_SR(L)` contains every band word with no repeated `k(L)`-mer (all but `8 L^{-4.21}` of random words) and the explicit gray members `E1` (chain, near 150th power) and `E3` (no gap), outside every row.
6. (W1) is not closed: `E4` is a (W1) band truth outside every row including `H_SR` [numerical].
7. Map: one new row, family 41, FC resolved in the imported ranges.

**Epistemic class.**

* [proved]: Lemmas LR and K1, Theorem SR with its constants (exhaustive and majorant checks in the verifier), the general-member statements of §5.1 except the last, Proposition GP and its consequence for (c), the arithmetic obstructions of §7 items 2–4, the map changes 1 (set algebra), 2, 3 and 4 (imported).
* [numerical]: the facts about `E1`, `E3`, `E4` (exact computations on three specific words), Proposition AT, the Hamming-cut-off votes at `L = 1000`, the simulations, the census.
* [judgement]: that (a) adds nothing to the gray continuum; non-containment with other classes; the description of the remaining open part; the split-seed extension; the `h = L` remark; the reading of the census.

Independently audited (PASS with repairs R-GR-1..R-GR-7, §Audit); not Lean-checked.

**Evidence.** The proofs above; the cited notes (the map, the bootstrap note, the almost-constant note with its review [almost-constant-proposer-506-review.md](almost-constant-proposer-506-review.md), the near-power note with its review, [composition3-promise-506.md](composition3-promise-506.md), [gap-elimination-markers-506.md](gap-elimination-markers-506.md)); the audit [gradual-near-repeat-506-review.md](gradual-near-repeat-506-review.md) and its checker [verify_506_gradual_near_repeat_audit.py](verify_506_gradual_near_repeat_audit.py); the verifier (10 blocks, `10/10` mutations caught).

**Failed approaches.**

* *Adaptive thresholds* (packet (a)). Every threshold meets a gray pair (Lemma C of the bootstrap note); numerically the best fixed threshold on `E3` errs with probability `1.1 x 10^-3` per pair (Proposition AT).
* *Pooled greedy extension* (packet (c)). Refuted by Proposition GP. A soft or data-chosen weight is still nonnegative, so it does not help.
* *Read-length consensus after alignment to a provisional reference* (packet (b), second form). Alignment of one read to a reference is a single-read decision between near-twin offsets, so Lemma A of the bootstrap note and Lemma LR apply. Misaligned reads are a constant fraction at Hamming-1 near-twins.
* *One marker, then placement averaging for the length.* Costs `k rho^k L^3` reads (§7 item 3); replaced by relays and reappearance.
* *Length from the letter composition of a candidate period.* Two periods `p != h` can give the same composition (for example `p - h` letters of balanced composition), and separating them needs precision `1/(4L^2)`, that is about `L^4` reads. Not used.
* *Candidate testing at the full union confidence `2^-u/N_c`.* The cost would grow like `u^2`; block-wise amplification at constant confidence keeps it linear in `u`.

**Recommended next packet.**

1. An independent audit of Theorem SR, Proposition GP and Lemma K1, with an independent verifier.
2. **Split seeds and sparse markers in the band.** Anchor on the first and last `k/2` columns of each read (same candidate cost), and relay across exact repeats with the almost-constant note's usable-pattern rule. Target: every (W1) band truth whose markerless arcs come from at most one exact repeat, such as `E4`.
3. A fast search for sparse markers of `O(log L)` points with bounded span, or a proof that some (W1) band truth needs `omega(log L)` points for every marker (the census of §6 suggests not).
4. The family edit (`k = 41`) in the map's §3.6 count.

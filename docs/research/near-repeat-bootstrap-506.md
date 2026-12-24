# Near-repeat bootstrap: twin-class phasing lists the near-square truths at `L < h < 2L` and at `h = L`, and a structure theorem for what is left (#506, exactly `epsilon = 1/20`)

Status: research note; independently audited (PASS with repairs R-NB-1..R-NB-11, see [near-repeat-bootstrap-506-review.md](near-repeat-bootstrap-506-review.md)); repairs applied; not Lean-checked. 2026-12-24, written against `origin/optimal-noisy` at `6c9c1931` (read-only clone, depth 80) and the then-unaudited list-completeness map; repaired against `origin/optimal-noisy` at `ce7488c9`, where the map [list-completeness-map-506.md](list-completeness-map-506.md) (the map) is merged, audited with repairs R-LC-1..R-LC-12. It takes the map's recommended next packet, the near-repeat bootstrap. It proves two new raw-complete `O(nL)` generators (Theorems NS and NS0), a structure theorem for window near-repeats (Proposition ST), and three exact obstruction statements (Lemma A, Proposition HOM, Proposition GZ). No leaf label is changed, no merged note is edited, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]. [proved] means proved here, or composed here from cited results at their stated scope. Links are relative to `docs/research/`.

## Plain-words summary

The open part of the near-full band (true genome a little longer than a read, up to twice as long) is genomes that contain two almost identical read-length stretches. Reads from two such stretches look alike, so the existing method, which sorts reads into groups by comparing reads with each other, cannot keep them apart.

Three facts shape the answer.

1. **Reads are not scarce there.** When the genome is longer than a read, the yardstick already guarantees at least a constant times `L^3` reads, so every stretch of the genome is read about `L^2` times. The difficulty is purely one of sorting reads, not of having enough of them.
2. **Sorting one read at a time is impossible, but it is not needed.** Two stretches can differ in a single letter. A single noisy read then cannot be placed: the best guess is wrong about one time in 30. But every read in this band covers more than half the genome, so it covers all the places where twin stretches differ. Pooling many reads settles which letters go together, even when single reads cannot.
3. **Near-repeats come in only a few shapes when there is a clean gap.** If the distances between stretches show a clear gap, at least as wide as the "close" range itself, the close pairs must come from a repeating pattern of the whole genome: the genome is close to a square `UU`, a cube `UUU`, or a higher power, or it is almost a single repeated letter. Without such a gap, closeness changes gradually along the genome, and any fixed "close or far" cut-off splits some pair at random.

The new method handles the most common shape, the near-square: a genome `U U'` where the two halves differ in a few letters. It works in three steps:

* sort reads into groups at a coarse level, so each group holds the reads of one stretch together with its twin;
* in each group, find the columns where the two twins disagree, which shows up as two letters each at about half frequency;
* pair up the letters across those columns by counting which combinations appear together in reads.

That gives every stretch exactly, and chaining the stretches spells the genome. The same idea works when the genome is exactly read-length (Theorem NS0). There it improves an older audited method for near-squares by a factor of about 23 in how far apart the other shifts must be.

What stays open in this band:

* near-cubes and higher near-powers at the fine scale;
* near-constant genomes. Here two different genomes give reads with exactly the same one-column and two-column letter frequencies (an explicit pair is given). That pooled pair statistics cannot list such genomes is expected but not proved here; statistics over three columns of a read separate the pair, and a later, unaudited note rebuilds both words from such a count;
* gradual near-repeats with no gap. Here every fixed cut-off fails on some pair, which an exact computation shows: one pair is joined with probability 0.493.

## 0. Conventions

As in the map §0: `L >= 2`; a truth `S` has length `h = |S| >= L`; `W_x` (`x in Z_h`) are its cyclic length-`L` windows; `d_s(x) = Hamming(W_x, W_{x+s})`; `dmin(S) = min_{s != 0, x} d_s(x)`; `D(S, s) = Hamming(S, rot_s S)`; `u >= 3` is the confidence exponent. Channel: `K(a|a) = 19/20`, `K(b|a) = 1/60`, `lambda = 14/15`, `p0 = 29/300`, `q1 = 871/900 = p0 + lambda^2`, `sigma2 = 7859/90000 = p0(1 - p0) >= q1(1 - q1)`. Raw completeness (B1)–(B4) is as in the map §0 ([tournament-composition-506.md](tournament-composition-506.md) §1 with repair R-TC-8; [length-ordered-tournament-506.md](length-ordered-tournament-506.md) §6). `tau_W(L)` is the Theorem WS threshold of the map §3.1, and `tau_0(L)`, `tau_*(L)` are those of [sepgen-506.md](sepgen-506.md) §1. `c_B >= 1/52500` is the `X5(2)` constant ([composition3-promise-506.md](composition3-promise-506.md) §X5).

A **near square** is a circular word of even length `h` with `S = U U'`, `|U| = |U'| = h/2`, `U != U'`. Its defect set is `E = {i in Z_{h/2} : U[i] != U'[i]}`, and `m_E = |E| >= 1`. Then `1[S_i != S_{i+h/2}] = 1[i mod h/2 in E]` for every `i`.

## 1. How many reads there are (item (i))

**Lemma R (read budget).** [proved, from `X5(2)`, `X5(3)` and the read law]

* (a) Let `L < h` and `n >= c N*(B, L, 2^-u)` for some `B >= h`. Then `n >= c c_B h^4 u/L`, and each window `W_x` gets `Bin(n, 1/h)` reads, of mean at least `c c_B h^3 u/L > c c_B L^2 u`.
* (b) Let `h = L`. Then `10^-8 L(u + ln L) <= N*(L, L, 2^-u) <= 15000 L(u + ln L)`, so a branch held to `n >= c N*` can count only on about `c 10^-8 (u + ln L)` reads per rotation.
* (c) If `L <= h < 2L`, every position of `S` lies in a uniformly placed read with probability `L/h > 1/2`. For a near square, every read covers every residue modulo `h/2`, since `L > h/2`. So every read covers every defect of `E`, at one copy or both.

*Proof.* (a) is `X5(2)` with monotonicity in `B` (`X5(1)`). (b) is `X5(3)`. (c): a window covers `L` of the `h` positions, and `L >= h/2 + 1 > h/2` consecutive positions meet every residue class modulo `h/2`. ∎

**What Lemma LC adds.** Lemma LC ([uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) §2, as used in Lemma 2(c) of the LO note) gives `N*(|S|) >= (u - 2) ln 2/(2 D_B(S, g))` for every rival `g in C_{|S|}` that is not a rotation of `S`. A generator only needs lower bounds on `N*`, since a larger `N*` only gives it more reads. So LC can only help, and nothing below needs it. For orientation:

* At `|S| > L`, same-length rivals are never near-twins at scale `|S|` (Corollary 1 of [near-twin-narrow-506.md](near-twin-narrow-506.md), as used in the proof of LO-F(2)) [proved, imported].
* At `|S| = L`, the nearest same-length rival of a near square with `m_E >= 2` is the word with one defect pair swapped between the halves. Every read covers that pair, so `D_B` is of order 1 and LC gives only `N* = Omega(u)`, far below `X5(3)` [judgement].

The operative bounds are therefore `X5(2)` in the band and `X5(3)` at `h = L`.

**Consequence.** In the band `L < h < 2L`, rarity of reads that straddle the distinguishing positions is **never** the obstruction. Lemma R(a) gives `Omega(L^2 u)` reads per window, and Lemma R(c) puts every distinguishing position in more than half of them. At `h = L` every read straddles every position, and there are `Theta(u + ln L)` reads per rotation. The `(v)`-type escape ("the truth is a near-twin that the contests settle, so a list of near-twins suffices") does not arise in this note's classes. Their truths have no same-length near-twins at `|S| > L`, and the contests already resolve every listed truth of size at most `(1 - 10^-6)(1 - 1/C) C/89.8`, which is at least `2.49 x 10^13` at `C >= C_LO(128)` (map, Proposition LO-CP at family size `k <= 128` through Proposition LC-K, §3.6; the family here has `k = 37`, see §6 item 5) [proved, imported; LC-K is the map's repair R-LC-1, independently audited in [lc-k-family-size-506-review.md](lc-k-family-size-506-review.md)].

## 2. Why near-repeats make windows ambiguous, and what resolves it (item (ii))

**Lemma A (one read cannot be placed).** [proved] Let `W != W'` be words of length `L` differing in exactly `d` columns. Every test that, given one read from `W` or from `W'` with prior `1/2` each, guesses which, errs with probability at least `(1/2) 15^-d`. At `d = 1` the best error is exactly `1/30`.

*Proof.* The Bayes error is `(1/2) sum_y min(P_W(y), P_{W'}(y))`. The read law is a product over columns, and on the `L - d` common columns the two laws agree. On each differing column `sum_y min(K(y|a), K(y|b)) = 4/60 = 1/15`, since every letter has probability `1/60` under at least one of the two laws. Also `min(prod p_i, prod q_i) >= prod min(p_i, q_i)`. At `d = 1` the minimum-error test guesses `a` on `y = a`, `b` on `y = b`, and is indifferent otherwise. It errs with probability `1/60 + (1/2)(2/60) = 1/30`. ∎

So classifying every read of a block correctly needs `d` of order `log_15(#reads)`, the `tau_*` scale. Comparing two noisy reads needs `d` of order `tau_W` (map §3.5). A near square can have twin windows with `d = 1`. Classifying reads against clean references at the `tau_*` scale, the packet's suggestion, is therefore not available in general. The bootstrap below does not classify single reads at all.

**What resolves it: pooled co-occurrence.** In a group made of the reads of two twin windows `W_x`, `W_{x+h/2}`, take two columns `j0`, `j` where the twins differ, with letters `(a0, a)` in one twin and `(b0, b)` in the other. A read contributes `+1` if it shows `(a0, a)` or `(b0, b)` at `(j0, j)`, and `-1` if it shows `(a0, b)` or `(b0, a)`. Its mean is `lambda^2 = 196/225` for reads of **either** twin [proved, verifier [A], exact enumeration]. The sum over `N` reads therefore has the right sign except with probability `exp(-lambda^4 N/2)`, by Hoeffding. Single reads are unreliable, but the pooled sign is not, and every read takes part because it covers both columns (Lemma R(c)).

**Lemma C (step-one continuity).** [proved] For every shift `s` and every `x`, `|d_s(x + 1) - d_s(x)| <= 1`. Passing from `x` to `x + 1` drops the comparison at position `x` and adds the one at `x + L`. (Verifier [E].)

**Proposition ST (gap structure).** [proved] Let `L < h < 2L`, `kappa >= 1`, `w >= 1`. Suppose no window pair of `S` has `Hamming(W_x, W_y)` in `[kappa, kappa + w)`. Put `N = {s != 0 : min_x d_s(x) < kappa}`, the near shifts.

1. Every `s in N` is near everywhere: `max_x d_s(x) < kappa`.
2. If `w >= kappa`, then `N ∪ {0}` is a subgroup `q Z_h` of `Z_h` (`q | h`). So `S` is a near `p`-th power, `p = h/q`, with `D(S, q) <= 2(kappa - 1)`.
3. If in addition some `s in N` has `gcd(s, h) = 1`, then `N = Z_h \ {0}`. Let `f` be the number of positions not carrying the majority letter. Then `f < 4 kappa`, and `f < 2 kappa` when the majority letter fills at least half of `S`: `S` is near-constant.
4. (Without `w >= kappa`.) If every window has at most one other window at distance `< kappa`, then `N ⊆ {h/2}`. So either `dmin >= kappa + w`, or `h` is even, `S = U U'` with `D(S, h/2) <= 2(kappa - 1)`, and the only near pairs are `{W_x, W_{x+h/2}}`. `S` is a near square (`U != U'`) whenever its windows are pairwise distinct, as under (W0).

*Proof.* (1) By Lemma C, `d_s(·)` moves in steps of at most 1 around the cycle `Z_h`. It cannot cross the empty band `[kappa, kappa + w)` of width at least 1. (2) For `s, s' in N`, the triangle inequality and (1) give `d_{s+s'}(x) <= d_s(x) + d_{s'}(x + s) < 2 kappa <= kappa + w`, so `d_{s+s'}(x) < kappa` by the gap. Hence `s + s' in N ∪ {0}`. A subset of a finite group closed under addition is a subgroup. Two windows `[x, x+L)` and `[x+L, x+2L)` cover `Z_h` (`2L > h`), so `D(S, q) <= d_q(x) + d_q(x + L)`. (3) `s` generates `Z_h`. By (1) and the two-window cover, `D(S, s') <= 2(kappa - 1)` for all `s' != 0`. Summing, `h^2 - sum_a c_a^2 <= 2(kappa - 1)(h - 1) < 2 kappa h`, where `c_a` are the letter counts. Also `h^2 - sum_a c_a^2 >= 2 c_max (h - c_max) = 2 f (h - f)`. So `f(h - f) < kappa h`. If `f <= h/2`, then `f < 2 kappa`. Otherwise `c_max >= h/4` gives `f(h - f) >= 3h^2/16`, so `h < 16 kappa/3` and `f <= 3h/4 < 4 kappa`. (4) If `s in N`, then by (1) `W_{x+s}` and `W_{x-s}` are both within `kappa` of `W_x` (`d_{-s}(x) = d_s(x - s)`). Uniqueness of the near partner forces `x + s = x - s`, that is `2s = 0`, `s = h/2`. ∎

The verifier checks (1)–(4) by brute force on every binary word with `h <= 9`, every ternary word with `h <= 6`, every `L` with `L < h < 2L`, and every `kappa` (7925 gap cases, block [E]).

**Corollary ST-1 (the coprime case).** [proved, from ST(1)–(3)] The packet's suggested start was "one near period `s` with `gcd(s, h) = 1`". It splits in two:

* With a gap of width at least `kappa`, the truth is near-constant (fewer than `4 kappa` non-majority letters; ST(3), which has content only when `4 kappa < h`). A narrower gap, such as `H_NS`'s `[2 tau_N, 3 tau_N)`, does not give this (§5.1). Such truths are a sparse-defect family. All their windows are mutually close, so every column of a read has the same letter law and the positions are carried only by multi-column correlations (§5.2).
* Without a gap, `d_s` sweeps continuously through the gray band, and no fixed cut-off separates near from far (§5.3).

Neither case is reached by "a clean reference from a well-separated part plus classification". The **near square** (`s = h/2`, `gcd(s, h) = h/2`) is the case where a clean bootstrap exists, and it is the first one done here.

## 3. Theorem NS: twin-class phasing for `L < h < 2L`

**Parameters**, computed from `L` and `u` alone in exact integers:

* `H = 2L`, `m = 51 bitlen(4608 L^2)`, `M = H m`, `g = ceil(u/2)`;
* `ell = ceil(7 bitlen(192 M^2)/10)`, which is at least `ln(192 M^2)`;
* `Delta` = the least integer `D >= 1` with `D^2 >= 2 ell (sigma2 L + D/3)`;
* `tau_N(L) = ceil(450 Delta/196) = ceil(2 Delta/lambda^2)`.

[numerical, verifier [B]] Values:

| `L` | 400 | 1000 | 2000 | `10^4` | `10^6` |
| --- | --- | --- | --- | --- | --- |
| `tau_N(L)` | 145 | 214 | 297 | 657 | 6959 |
| `tau_W(L)` (map) | 131 | 200 | — | 623 | 6615 |

[proved: `m > m1` gives `ell_N >= ell_W`, the condition defining `Delta` is monotone in `ell`, so `Delta_N >= Delta_W` and `tau_N >= tau_W`; verifier [B] checks it to `L = 4000` and on a grid] `tau_N(L) >= tau_W(L)`. The least `L` with `3 tau_N(L) <= L` is `L = 456`.

**Home class.** `H_NS(L)` is the set of circular words `S` with `L < |S| < 2L` and:

* (W0) the windows are pairwise distinct;
* (G) no window pair has Hamming distance in `[2 tau_N(L), 3 tau_N(L))`;
* (P) every window has at most one other window at distance `< 2 tau_N(L)`.

By Proposition ST(4) with `kappa = 2 tau_N`, `w = tau_N`, `H_NS(L)` is the union of `{dmin >= 3 tau_N}` and the near squares whose twin distances satisfy `max_x d_{h/2}(x) < 2 tau_N` and whose non-twin pairs are all at distance `>= 3 tau_N` [proved]. A near square with `m_E < tau_N` has `m_E <= d_{h/2}(x) <= 2 m_E < 2 tau_N` [proved: a window covers every residue once and the extra `L - h/2` positions at most once more]. Every such `S` has a non-twin pair (`h >= 3`, so `x, x + 1` is not a twin pair), and no pair is at distance above `L`. So `H_NS(L)` is empty for `L < 456` [proved].

**Algorithm `TWIN`** (inputs `n`, `L`, `u`, reads; no `B`, no `h`).

0. *Guard.* If `u < 3` or `n < g M H` (saturating products), output `A^L`.
1. *Blocks.* For `j = 1..g`, block `j` is the reads `(j-1)M + 1 .. jM`. On each block:
   * (a) *Coarse leader pass.* Keep a list of seeds, at most `H`. For each read `R` in order, compute `Hamming(R, sigma)` for every seed `sigma`. Call `R` *joinable* to `sigma` if `900 Hamming(R, sigma) <= 87 L + 1960 tau_N`, that is `Hamming <= theta_N := p0 L + (5/2) lambda^2 tau_N`. If some seed is joinable, assign `R` to the least seed of minimal distance. Otherwise `R` becomes a new seed. If `H` seeds already exist, the block outputs ⊥.
   * (b) *Column split.* In each cluster (`N` reads), count the letters of every column `c in [0, L)`.
     * If the top count is at least `5N/6`, column `c` is a *consensus column* with that letter.
     * Otherwise it is a *variable column* with letter pair `{alpha_c < beta_c}`, the two most frequent letters (ties by `A < C < G < T`).

     Let `V` be the set of variable columns. If `V` is empty, the cluster yields one word, its consensus.
   * (c) *Phasing.* Otherwise let `j0 = min V` with pair `(alpha0, beta0)`. For each other `c in V`, compute `X_c = sum_reads ( 1[(y_{j0}, y_c) in {(alpha0, alpha_c), (beta0, beta_c)}] - 1[(y_{j0}, y_c) in {(alpha0, beta_c), (beta0, alpha_c)}] )`. Link `alpha_c` to `alpha0` if `X_c > 0`, and to `beta0` otherwise. The cluster yields two words: the consensus letters with `alpha0` at `j0` and the letters linked to `alpha0` on `V`, and the consensus letters with `beta0` and the complementary letters.
   * (d) *Assembly* (as `WSEP` step (c)). Let `r` be the number of words. If `r <= L` or two words coincide, output ⊥. Otherwise each word `w` needs a unique word `w'` with `w'[0..L-2] = w[1..L-1]`. If every word has one and the successor map is one cycle of length `r`, the block word is the first letters along the cycle, in canonical rotation. Otherwise output ⊥.
2. *Vote.* Take the Boyer–Moore majority of the `g` block words. If it occurs more than `g/2` times and is not ⊥, output it; otherwise output `A^L`.

**Theorem NS.** [proved] `TWIN` satisfies (B1) and (B3): it runs in worst-case `O(nL)` word-RAM work on every input. For every `L >= 2` and every `S in H_NS(L)`:

* `S in C_506(L)`;
* for every integer `u >= 3` and every `n >= g M H`, `TWIN` outputs a rotation of `S` with probability at least `1 - 2^-u`.

So `TWIN` is raw-complete on `H_NS(L)` with `c_NS = 5 x 10^5` for every `L` (about `2.4 x 10^5` at `L = 1000`).

*Proof.*

**Membership.** `S` is primitive by (W0). Its `(L-1)`-windows are pairwise distinct, by cases:

* For a twin pair `x`, `x + h/2`: `h` is even and `h < 2L`, so `h <= 2L - 2` and `L - 1 >= h/2`. An arc of `L - 1` positions meets every residue modulo `h/2`, so it meets a defect of `E` (`E != ∅` by (W0)).
* For any other pair: the `(L-1)`-windows are prefixes of `L`-windows at distance `>= 3 tau_N >= 2`.

So the de Bruijn graph on `(L-1)`-windows is one simple cycle, and the fibre is a singleton (map Theorem WS, membership step). Verifier [F] checks the twin case exhaustively for binary `U`, `|U| <= 6`, and every admissible `L`.

**One block.** Condition on the start positions of the block's `M` reads. The noise is independent across reads and positions. By ST(4), the only near pairs are twins `{x, x + h/2}`. Call `{x}` or `{x, x + h/2}` the *class* of `x`.

* (E1) *Every pair of reads is on the correct side of `theta_N`.* Two reads of windows at distance `d` have Hamming distance a sum of `L` independent Bernoullis: `L - d` with mean `p0` and `d` with mean `q1`. The variance is at most `sigma2 L`.
  * Same class: `d < 2 tau_N`, so `theta_N - mean > lambda^2 tau_N/2 >= Delta`.
  * Different classes: `d >= 3 tau_N`, so `mean - theta_N >= lambda^2 tau_N/2 >= Delta`.

  Bernstein's inequality bounds each wrong side by `exp(-Delta^2/(2(sigma2 L + Delta/3))) <= e^{-ell} <= 1/(192 M^2)`. Over fewer than `M^2/2` pairs the total is at most `1/384`. On (E1) the leader pass makes exactly one seed per class present, and each cluster is exactly the block's reads from one class. The first read of a class is beyond `theta_N` from every other seed, and every later read of the class is within `theta_N` of its own seed only. There are at most `h < H` classes, so the cap is never reached.
* (E2) *Every window gets between `mu/2` and `3mu/2` reads*, where `mu = M/h > m`. By multiplicative Chernoff with `eta = 1/2`, the tails are at most `e^{-mu/8}` and `e^{-mu/10}`. The union over `h < 2L` windows is at most `4L e^{-m/10} <= 1/384`, because `m/10 >= ln(1536 L)`. On (E2), a twin cluster has `N >= mu > m` reads, and the share `w` of either twin lies in `[1/4, 3/4]`. A single-window cluster has `N >= mu/2 > m/2`.
* (E3) *Every column is classified correctly, with the right letters.* These are Hoeffding bounds for sums of independent Bernoullis, with means computed exactly (verifier [A]):
  * A consensus column with letter `a` has count of `a` of mean `(19/20) N`. It falls below `5N/6` with probability at most `exp(-2(7/60)^2 N) = exp(-(49/1800) N)`.
  * In a variable column, `count(alpha)` and `count(beta)` have means between `N/4` and `(43/60) N`. The value `5N/6` is the midpoint of `43/60` and `57/60`, so either count reaches `5N/6` with probability at most `exp(-(49/1800) N)`. Either count falls to `N/8` or below with probability at most `exp(-N/32)`. Each of the two other letters, of mean `N/60`, reaches `N/8` with probability at most `exp(-2(13/120)^2 N) = exp(-(169/7200) N)`.

  So the columns, their letters and their pairs are right, except with probability at most `6 h L exp(-(49/3600) m) <= 12 L^2 exp(-(49/3600) m) <= 1/384`. Here `(49/3600) m` covers single-window clusters at `N > m/2`, and `(169/7200) N >= (49/3600) m` covers twin clusters at `N > m`. The last step holds because `m >= (3600/49) ln(4608 L^2)`, using `ln x < 0.6932 bitlen(x)`.
* (E4) *Every link is right.* The summand of `X_c` is in `{-1, 0, 1}`, independent across reads, with mean `+lambda^2` (right link) or `-lambda^2` (wrong link) for reads of either twin. This is §2, verifier [A]. Hoeffding gives a wrong sign with probability at most `exp(-lambda^4 N/2) <= exp(-0.3794 m)`. Over at most `(h/2)(L - 1) < L^2` links the total is at most `1/384`, because `0.3794 m >= ln(384 L^2)`.

On (E1)–(E4) the words are exactly `{W_x : x in Z_h}`. A single cluster gives its window. A twin cluster gives its two windows, whichever is called first, because `W_x` and `W_{x+h/2}` differ exactly on `V` and the links reproduce their letters. There are `h > L` distinct words, each with the unique successor `W_{x+1}` (distinct `(L-1)`-windows), and the successor map is the `h`-cycle. So the block outputs `canon(S)`. The block fails with probability at most `4/384 = 1/96 < 1/64`.

**Amplification.** The blocks use disjoint reads and are independent. The vote fails only if at least `g/2` blocks fail, which has probability at most `2^g (1/96)^{g/2} <= 4^-g <= 2^-u`. Verifier [B] checks this, including floating-point binomial tails for `u < 60` (exact rationals to `u = 160` in the audit checker).

**Work and item (iii).** No all-pairs comparison is made.

* The block uses only `g M <= n/H` reads. Each is compared with at most `H` seeds, so the leader passes cost at most `g M H L <= nL` under the guard.
* Column counts cost `O(N L)` per cluster, `O(g M L)` in all. Each link costs `O(N)`, so a cluster's links cost `O(N |V|) <= O(N L)`.
* Assembly compares at most `2H` words pairwise, `O(g H^2 L) <= O(g M H L)`.
* The parameters cost `O(log(nL))` exact operations. Indices and counters fit in `O(1)` words of `O(log(nL + 2))` bits, and the output has length at most `2H = 4L`.

The bound holds on every input, including inputs that violate the promise, because the guard, the seed cap and the assembly checks are unconditional.

**Read budget.** Under the promise at any `B >= h > L`, Lemma R(a) gives `n >= c c_B L^3 u`. The guard `n >= g M H = ceil(u/2) m 4 L^2` follows when `c >= (8/3) m/(c_B L)`, using `ceil(u/2)/u <= 2/3`. On `L >= 456`, where the class can be non-empty, the right-hand side is largest at `L = 456`, where it is `4.70 x 10^5`. Verifier [C] checks this exhaustively to `L = 2 x 10^5`, and beyond that by `m <= 51(2 log2 L + 15)`, and `(2 log2 L + 15)/L` decreases. ∎

**Members outside every merged row.** [numerical, verifier [G]] Take `L = 1000` and the words `near_square(h/2, 3, 506)` of the verifier (CPython `random.Random(506)`: `U` uniform over `ACGT`, then 3 positions of `U` sampled and each changed to a uniform other letter).

* `h = 1400`: twin distances in `[3, 6]`, non-twin distances at least `689 >= 3 tau_N(1000) = 642`.
* `h = 1100`: twin distances in `[4, 6]`, non-twin distances at least `691`.

Both have `dmin <= 6 < tau_W(1000) = 200`, so they lie outside `H_WS`, `W_R1`, `W_band` and `H_gamma3` [proved for these words, from `dmin`]. `h = 1400` has `3h >= 4L`, so it lies outside the band of the gap-elimination markers ([gap-elimination-markers-506.md](gap-elimination-markers-506.md) §1). It is not of the form `a^{h-1} c`, so it is outside `D1`. It is in `R2`. For `h = 1100` (`R1`), membership in the marker class is not checked: random words of that length plausibly have a unique 3-point marker [judgement]. Near squares in `R1` are listed by the audited bounded-ambiguity length certificate ([bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) §1, `Q = 2`, `H0 = {0, h/2}`) only when `D_s >= 2(h - L) + 36 a_h` for `s notin H0`. By the averaging bound `min D_s <= 3h^2/(4(h - 2))`, that class is empty for every `h < 2.585 x 10^6` [proved: averaging and an exhaustive check, verifier [D]; the first `h` not excluded is `2585086`]. For every `Q <= 6` the class is empty below `9.6 x 10^5` (map review R-LC-7).

## 4. Theorem NS0: the `h = L` analogue

**Home class.** For even `L >= 32`, `H_NS0(L)` is the set of words `S` of length `L` with `S` primitive and `D(S, s) >= tau_0(L)` for every `s notin {0, L/2}`. It contains every even-length truth of the sepgen class `{D(S) >= tau_0}`, and every near square whose other shifts are `tau_0`-separated, with any `D(S, L/2) >= 1`. `H_NS0(L) ⊆ C_506(L)`, because at `h = L` the fibre condition is automatic and `S` is primitive [proved]. For odd `L` or `L < 32` the class is empty by definition. Sepgen's per-comparison and per-group bounds are proved for `L >= 31`; below that sepgen relies on vacuity (`tau_0 > 3L^2/(4(L-1))`). With `L/2` excluded, the averaging bound is `3L^2/(4(L-2))`, which no longer makes the class empty at `L = 30` (verifier [D]). So the class is defined from the first even `L >= 31`, which is 32. Lengths below 400 are covered by `SHORT` anyway.

**Algorithm `TWIN0`** (inputs `n`, `L`, `u`, reads). Parameters are those of [sepgen-506.md](sepgen-506.md) §4.2 with `t := u`: `b = ceil(log2 L)`, `m = 32 b`, `g = ceil(4u/b)`.

0. *Guard.* If `L` is odd, `L < 32`, `u < 3` or `m g L > n`, output `A^L`.
1. *Groups.* Split the first `m g` reads into `g` groups of `m`. In each group:
   * (a) *Alignment* (sepgen §4.2). The first read is the anchor. Every other read is rotated to a minimiser of the cyclic Hamming distance to the anchor, smallest offset on ties. The anchor counts as aligned at offset 0.
   * (b) *Folded pairs.* For `j in [0, L/2)`, take the plurality, over the `m` aligned reads `z`, of the unordered pair `{z_j, z_{j+L/2}}`, with ties broken lexicographically. Call it `P_j`. Let `E = {j : P_j = {alpha_j < beta_j}, alpha_j != beta_j}`. If `E` is empty, the group outputs ⊥.
   * (c) *Folded orientation.* Let `e0 = min E` with pair `(alpha0, beta0)`. For `e in E \ {e0}` with pair `(alpha, beta)`, sum `Y = sigma - kappa` over the aligned reads, where:
     * `sigma` counts, among the two column pairs `(z_{e0}, z_e)` and `(z_{e0+L/2}, z_{e+L/2})`, those in `{(alpha0, alpha), (beta0, beta)}`;
     * `kappa` counts those in `{(alpha0, beta), (beta0, alpha)}`.

     Link `alpha` to `alpha0` iff the sum is positive.
   * (d) *Word.* For `j notin E`, put the letter of `P_j` at `j` and at `j + L/2`. Put `alpha0` at `e0` and `beta0` at `e0 + L/2`. At each `e in E`, put the linked letter at `e` and the other at `e + L/2`. Output the canonical rotation.
2. *Vote* as in sepgen: the majority of the `g` group words if it occurs more than `g/2` times and is not ⊥; otherwise `A^L`.

**Theorem NS0.** [proved, composed with the audited sepgen Theorem 4.1 proof] `TWIN0` satisfies (B1) and (B3), in worst-case `O(g m L^2) <= O(nL)` work. For every even `L >= 32`, every `S in H_NS0(L)`, every `u >= 3` and every `n >= m g L`, it outputs a rotation of `S` with probability at least `1 - 2^-u`. It is raw-complete on `H_NS0(L)` with `c_NS0 = 10^11`.

*Proof.*

**Alignment.** Fix a group, let the anchor be a noisy copy of `R_A = rot_a S`, and let read `y` be a noisy copy of `rot_b S`. The correct offset `r*` makes `rot_{r*} y` a noisy copy of `R_A`. For an offset `r = r* + s` with `s notin {0, L/2}`, the score compares positions of `R_A` and `rot_s R_A`, at distance `D(S, s) >= tau_0`.

Sepgen's per-comparison bound applies verbatim to these offsets. Let `T = p0 L + lambda^2 tau_0/2`. Then `Pr[Sc(r*) >= T] + sum_{s notin {0, L/2}} Pr[Sc(r* + s) <= T] <= exp(-E_c) + L exp(-E_w) <= 1/(1000 L)`. The bound is from sepgen §4.3 (audited), rechecked here for even `L = 32..2000` and on a grid to `10^12`, verifier [D] [numerical beyond `L = 2000`, inherited from sepgen §4.3 and its review R-SEPG-4; the audit checker adds every even `L <= 20000` and a dense grid to `10^15`]. A wrong offset with larger `D` is stochastically larger, by coupling `p0 <= q1` position by position. So on the alignment event, every chosen offset lies in `{r*, r* + L/2}`, and every aligned read is `rot_{r*} y` or `rot_{L/2} rot_{r*} y`. The union over the `m - 1` comparisons is at most `m/(1000 L)`.

**Swap invariance.** The folded pair counts and the orientation sums are unchanged when any aligned read `z` is replaced by `rot_{L/2} z`. Column `j` swaps its two letters, and the two terms of `sigma` and of `kappa` swap. This is checked exhaustively over all `4^4` quadruples, verifier [A]. So on the alignment event the statistics equal those of the true-frame reads `rot_{r*} y`, which are iid noisy copies of `R_A`. The failure probability is at most `Pr[alignment fails]` plus `Pr[a true-frame statistic is wrong]`, a union bound with no conditioning.

**Folded pairs.** For each `j < L/2` the correct unordered pair has probability at least `(19/20)^2`. Every other unordered pair has probability at most `19/600`. So the gap is at least `209/240` (exact, verifier [A]). Hoeffding for a `{-1, 0, 1}` summand gives a wrong plurality against a given rival pair with probability at most `exp(-(209/240)^2 m/2) <= exp(-0.3791 m)`. There are 9 rivals per column and `L/2` columns.

**Orientation.** The summand `sigma - kappa` lies in `[-2, 2]` with mean `±2 lambda^2` (exact, verifier [A]). A wrong sign has probability at most `exp(-2(2 lambda^2 m)^2/(16 m)) = exp(-lambda^4 m/2) <= exp(-0.3791 m)`, over fewer than `L/2` links.

**Per group.** With `m = 32 b` and `2^b >= L`, `exp(-0.3791 m) <= L^{-17.5}`, so these terms add at most `5 L^{-16.5} <= L^{-11}`. On all events the group word is `R_A` or `rot_{L/2} R_A`, so its canonical rotation is `canon(S)`. So `p_group <= 32 b/(1000 L) + L^{-11} <= 1/(16 sqrt L)`, sepgen's bound for `L >= 31`.

**Amplification and budget** as in sepgen: `2^g p_group^{g/2} <= 2^-u`; `m g <= 320(u + ln L)`. By `X5(3)` and monotonicity, `n >= 10^11 N*(B, L, 2^-u) >= 10^3 L(u + ln L) >= m g L`.

**Work.** As in sepgen, `O(g m L^2)` alignment work, plus `O(g m L)` for folded counts and `O(g m L)` for orientation. Under the guard this is `O(nL)` on every input. ∎

**Relation to the audited bounded-rotation-ambiguity generator.** [proved arithmetic, verifier [D]] [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) §1 with `Q = 2` lists the same near squares when every other shift has `D(S, s) >= 5a`, with `a = ceil(sqrt(34 L b))` (`C_Q = 237568`, `A_Q = 34`). It needs `(C_Q + 1) L (u + b)` reads. Two comparisons with Theorem NS0:

* `tau_0(L) < 5a` at every `L >= 32` [proved: exhaustive for even `L <= 10^6`, verifier [D] and audit checker [D]; beyond, `tau_0 <= sqrt(L ln(4L+4)/0.4355) + 2 + ln(8L)/1.255 <= 2 sqrt(L ln L) < 5 sqrt(34 L log2 L) <= 5a`], with ratio about 23 asymptotically. So the `Q = 2` BRA class lies inside `H_NS0(L)` at every even `L >= 32`.
* The averaging bound makes the `Q = 2` class empty for every `L < 22666`, while `H_NS0(L)` has members already at `L = 64` (verifier [H]).

So Theorem NS0 is a constant-factor refinement of that audited branch, with a non-vacuous range and `c = 10^11` in place of about `7 x 10^13` (`(C_Q + 1)(u + b)/(10^-8 (u + ln L))` with `C_Q + 1 = 237569` and `u + b <= 3(u + ln L)`). It also extends sepgen to the even-length half-turn ambiguity. Folding ([near-periodic-literal-506.md](near-periodic-literal-506.md) §4) covers the case `m_E = 1` at `L >= 2000`. [judgement] For the head-to-head route, NS0's practical gain is its range: the BRA row was absent from the map's `R0` rows as audited (§6 item 1).

## 5. What stays open, and the obstructions (item (v))

### 5.1 Near powers with `p >= 3` at the fine scale

By ST(2), if the window distances have a gap `[kappa, 2 kappa)` (width at least `kappa`), the near shifts form a subgroup `q Z_h`, so the truth is a near `p`-th power with `p = h/q`: a near square (`p = 2`, not in `H_NS` when the gap is not at `TWIN`'s scale), a higher near power (`3 <= p < h`), or, when some near shift is coprime to `h`, near-constant (`p = h`; ST(3), meaningful when `4 kappa < h`). `H_NS`'s gap `[2 tau_N, 3 tau_N)` is only `kappa/2` wide, so a truth that fails only (P) need not be of any of these kinds (audit checker [E]: `AAACCAACCC`, `L = 9`, `kappa = 5`).

At coarse scales, near powers with `p <= 6` are listed:

* at `h = L` by bounded-rotation ambiguity with `Q <= 6` (threshold `5a`);
* in `R1` by the bounded-ambiguity certificate, empty below the sizes computed above.

At the `tau_N` / `tau_0` scale, `p = 2` is done here. [judgement] For `3 <= p <= 6` the natural extension of `TWIN0` replaces the folded pair by the **necklace** of the `p`-tuple `(z_j, z_{j+L/p}, ..., z_{j+(p-1)L/p})`, which is invariant under the `L/p`-rotation, and orients pairs of columns by the joint necklace. In the band, it replaces the 2-component column split by a `p`-component split with the necklace link. The correct necklace has probability `(19/20)^p`, so the Hoeffding exponents degrade like `(19/20)^{2p}`, which is harmless for bounded `p`. Not done.

### 5.2 Near-constant truths: pooled pair statistics have identical expectations on a homometric pair

**Proposition HOM (homometric pair).** [proved, exact, verifier [I]] Let `h = 40`, `L = 30`. Define `S1 = A^40` with `C` at `{0, 1, 4, 10, 12, 17}` and `S2 = A^40` with `C` at `{0, 1, 8, 11, 13, 17}`. Then:

* both are in `C_506(30)`: primitive, with pairwise distinct 29-windows;
* every two of their windows are within Hamming distance 12, so all shifts are near (Corollary ST-1);
* they are not rotations of each other;
* their gapped 2-point spectra `#{x : (S[x], S[x+g]) = (a, b)}` agree at every gap `g`;
* consequently the read laws of `S1` and `S2` have identical one-column and two-column marginals at every pair of read columns (exact `Fraction` check over all `g < L`).

The 3-point count of `CCC` at gaps `(1, 4)`, inside one read, separates them.

The construction uses a classical homometric pair of point sets (equal difference multisets, not translates). So no statistic whose expectation depends on the read law only through its one- and two-column marginals can separate `S1` from `S2` in expectation. This covers the column split and the co-occurrence link of `TWIN`, taken as population statistics [proved]. [judgement] We expect that no method using the reads only through empirical one- and two-column counts can list near-constant truths at confidence `1 - 2^-u`. Those counts' joint law does depend on three-column marginals, but only through their fluctuations. This is not proved here. Three-column statistics are the natural tool. (A later note, `almost-constant-proposer-506.md`, unaudited and not merged when this note was repaired, reports that both words of this pair are rebuilt exactly by an anchored three-point count; this note does not rely on it.)

**Lemma GS (gapped-spectrum statistics).** [proved: identity imported from [gap-elimination-markers-506.md](gap-elimination-markers-506.md) §3, second moment here, verifier [A]] For a labelled pattern on `k` read columns `J` with letters `w`, `X = prod_{j in J} M(w_j, Y_j)` with `M(a, y) = 59/56` if `a = y` and `-1/56` otherwise. It has `E X = c_J(w)/h`, where `c_J(w)` is the number of cyclic occurrences, and `E X^2 <= (3307/3136)^k`.

[judgement] With `Omega(L^2 u)` reads per window (Lemma R(a)), such counts are exactly recoverable for `k` up to a constant times `ln L`. This is the tool for near-constant truths, and possibly for the continuum case. It is not used in a proof here.

### 5.3 The no-gap continuum

**Proposition GZ (gray pairs exist and are coin flips for a fixed cut-off).**

* [proved, Lemma C] If for some shift `s`, `min_x d_s(x) <= d <= max_x d_s(x)`, then some `x` has `d_s(x) = d` exactly.
* [numerical, verifier [J]] At `L = 1000` take the Theorem WS cut-off `theta = p0 L + Delta` (`Delta = 87`). Two reads of a window pair at distance `d = round(Delta/lambda^2) = 100` are joined with probability `0.493`, by exact convolution of `Bin(900, p0)` and `Bin(100, q1)`.

[judgement] So for every truth whose window distances along some shift pass through the gray band of a fixed cut-off (an approximate repeat of read length over an arc rather than the whole circle), `WSEP`, `TWIN` and every fixed-threshold read clustering produce clusters that are not unions of window classes. This is an obstruction for the method, not the problem:

* the reads are abundant (Lemma R);
* the truth has no same-length near-twin at `|S| > L`;
* the contests resolve it at every size up to `(1 - 10^-6)(1 - 1/C) C/89.8`, at least `2.49 x 10^13` at `C >= C_LO(128)` (map, LO-CP at family size `k <= 128` through LC-K; see §6 item 5).

What is missing is a proposer. A list of near-twins cannot replace it: the truth's near-twins are unknown to the proposer and, at the same length, do not exist.

## 6. How this changes the list-completeness map

New rows for the map's §2.1 table:

| Regime of the truth | Listed by (raw-complete, fast) | `c_q` | Source (audit state) |
| --- | --- | --- | --- |
| `L < h < 2L`, (W0) + (G) + (P) at `tau_N`: `dmin >= 3 tau_N`, or a near square with twin distances `< 2 tau_N` and non-twin `>= 3 tau_N` (`R1` and the bottom of `R2`) | **`TWIN` (new)** | `5 x 10^5` | **Theorem NS** (this note, audited, PASS with repairs R-NB-1..R-NB-11) |
| `R0`, even `L >= 32`, `S` primitive, `D(S, s) >= tau_0` for `s notin {0, L/2}` | **`TWIN0` (new)** | `10^11` | **Theorem NS0** (this note, audited, PASS with repairs R-NB-1..R-NB-11) |
| `R0`, bounded rotation ambiguity `Q <= 6`, `D(S, s) >= 5a` off a subgroup of order `<= Q` | bounded-rotation-ambiguity generator | about `7 x 10^13` at `Q = 2` | [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) §1 (independent review recorded there) — missing from the map as audited; added to the map's §2.1 table in its repair, after this note found the gap |

Corrections and refinements:

1. **Inconsistency in the map (now repaired there).** The map as audited omitted from its `R0` rows the full-length bounded-rotation-ambiguity generator, which lists near `p`-th powers with `p <= 6` whose other shifts are `5a`-separated, and its `R0` open row "`D(S) < tau_0`, outside the rows above" did not subtract that class. The merged map adds the row (map §2.1, and its family count of §3.6). The class is empty below `L = 22666` (for `Q = 2`; the `Q = 1` part is already inside sepgen's row, since `5a >= tau_0`) (verifier [D]), so this changes nothing at moderate `L`.
2. **`R0` open part.** At `L >= 400` and even `L`, the unlisted length-`L` truths now lie in `NP0(L)` minus the near squares with `tau_0`-separated other shifts [proved, Theorem NS0]. The open part keeps the near squares with a second close shift, all near `p`-th powers with `p >= 3` below the BRA scale, the Sidon-type and other `tau_*`-separated truths of sepgen packet (a), and every odd-`L` truth of `NP0`.
3. **`R1` and `R2` with `h < 2L`, open part.** At `L >= 400`, an unlisted truth has `dmin < tau_W` and is not in `H_NS` [proved]. So some window pair has distance in `[2 tau_N, 3 tau_N)`, or some window has two partners closer than `2 tau_N` [proved, Proposition ST(4)]. [judgement] When the window distances have a gap of width at least `kappa` at some scale `kappa`, Proposition ST(2)–(3) sorts such truths into near squares (the non-twin pairs come within `3 tau_N`), near `p`-th powers with `3 <= p < h` (§5.1) and near-constant truths (§5.2). Truths with no such gap are the continuum of §5.3.
4. **Item (v) of the packet.** In the band, reads straddling the distinguishing positions are never rare (Lemma R(c)), and the truths are never same-length near-twins. The open families are blocked by the clustering step, not by statistics [proved for the two premises; judgement for "blocked"].
5. **Family size.** The map counts `k = 35` fast branches (map §3.6: 30 schedule-free branches, including the bounded-rotation-ambiguity generator for `Q = 2, ..., 6`, plus one extended `R3` branch `out_7^{(Q7)}` with its four arms, counted as five, at any fixed `Q7`; the map's LC-K audit, repair R-LK-1, replaced the earlier per-`Q` count `125`, because `H7^Q` is nondecreasing in `Q`). Adding `TWIN` and `TWIN0` gives `k = 37 <= 128`. So Proposition LC-K (map §3.6) applies: Theorem LO-F, Proposition LO-CP and Corollaries BL-τ0 and LIST-END hold at family size 37 for every `C >= C_LO(37)` (`6.475 x 10^14` at `K_M = 10^9`), and the LO-CP range is `(1 - 10^-6)(1 - 1/C) C/R(37)` with `R(37) <= 89.8`, at least `2.49 x 10^13` at `C >= C_LO(128)` [proved, imported; LC-K is the map's repair R-LC-1, independently audited in [lc-k-family-size-506-review.md](lc-k-family-size-506-review.md), PASS with repairs R-LK-1..R-LK-6]. The family's constant `C = max(18 max_q c_q + 1, C_LO(k))` does not change, since `c_NS = 5 x 10^5` and `c_NS0 = 10^11` are far below the table's largest `c_q`. This leaves room for 91 more branches. A family of more than 128 branches would need LC-K extended: its budget stays at most `1` up to `k = 210` (map §3.6, step 1), but the cheap-phase requirement `a_c(k)`, `C_LO(k)` and `R(k)` are derived and checked only for `k <= 128` [open]. The count still over-counts the `R3` arms (five for one branch).
6. **Fast contests.** Theorem NS's truths at `|S| > L` are resolved for `|S| <= (1 - 10^-6)(1 - 1/C) C/89.8`, at least `2.49 x 10^13` at `C >= C_LO(128)` (map, LO-CP at family size `k <= 128` through LC-K; see item 5). Theorem NS0's truths are resolved when `L` is in that range (LO-CP), and at every `L` when `tau_*`-separated, which a near square with `D(S, L/2) >= tau_*` is (SEP\*, LO-F(3)(c) at family size `k <= 128`, map §3.6 step 4) [proved, imported]. A near square at `h = L` with `D(S, L/2) < tau_*(L)` and `L` beyond that range stays in FC's open part.

## 7. Verifier

[verify_506_near_repeat_bootstrap.py](verify_506_near_repeat_bootstrap.py) (standard library, `python3 -I`) prints `OK: 294023 checks passed (...)` in about 8 s. `--mutate` makes each of the 11 blocks fail; it exits 1 only if all 11 blocks catch their mutation (`11/11`), and 2 otherwise. Its blocks:

* **[A]** Lemma A: the exact Bayes error by enumeration for `d = 1, 2, 3` (every letter pair at `d <= 2`), `>= (1/2) 15^-d`, exactly `1/30` at `d = 1`. Exact channel constants; the inverse channel and its second moment `3307/3136`; the fixed-frame link mean `lambda^2` and the folded link mean `2 lambda^2` (full enumeration); swap invariance over all `4^4` quadruples; the folded-pair gap `209/240`; the column means `43/60`, `1/4`, `1/60`, the Hoeffding exponents `49/1800` and `169/7200`, and `lambda^4/2 >= 0.3794` exactly.
* **[B]** `Delta_N` (Bernstein condition and minimality), `tau_N`, `ell_N >= ln(192 M^2)`, the margin `lambda^2 tau_N/2 >= Delta_N`, the integer form of `theta_N`, `tau_N >= tau_W`, the first `L` with `3 tau_N <= L` (456), `m` against all four union bounds, the block budget and the amplification (with exact binomial tails), and the `tau_N` table.
* **[C]** `c_NS = 5 x 10^5` (largest requirement `4.697 x 10^5`, at `L = 456`), exhaustive to `2 x 10^5`, then on a grid with the monotone bound.
* **[D]** Sepgen's `p_cmp <= 1/(1000 L)` on even `L = 32..2000` and on a grid to `10^12` (floating point, as in sepgen's own verifier); the extra union terms; `p_group <= 1/(16 sqrt L)`; non-vacuity at `L = 30`; the BRA constants, `tau_0 < 5a` on every even `L <= 10^6`, the first non-empty BRA length pinned to `L = 22666` (`Q = 2`), and the length certificate's (`Q = 2`) first `h` not excluded by the verifier's `isqrt + 1` form, pinned to `2585134` (with exact ceilings it is `2585086`, audit checker [D]).
* **[E]** Lemma C and Proposition ST(1)–(4) by brute force (7925 gap cases). Its mutation weakens ST(4)'s conclusion to "no near shift".
* **[F]** Distinct `(L-1)`-windows for near squares (exhaustive, binary `U`, `|U| <= 6`), and `L - 1 >= h/2` for even `h < 2L`.
* **[G]** The two explicit members at `L = 1000`.
* **[H]** [numerical] `TWIN` on near squares at `L = 96`, `h = 120` (4 runs), and `TWIN0` at `L = 64` (8 runs). Every run returns `canon(S)`. `TWIN` uses a threshold read off the word, because `H_NS(96)` is empty; this checks the code path, not the constants.
* **[I]** Proposition HOM, exactly.
* **[J]** Proposition GZ's join probability, pinned to `|p - 0.493| < 5 x 10^-4`.
* **[K]** Every relative link of this note resolves in `docs/research/`. Its mutation removes a linked note (`sepgen-506.md`) from the root.

Not checked: the imported audited theorems (sepgen §4.3's tail formulas beyond the recheck; `X5`; near-twin-narrow Corollary 1; LO-CP and LC-K), the Hoeffding/Bernstein inequalities themselves, and `TWIN` at its own threshold `theta_N` on a member (see the audit checker [H]). Lemma A is checked only for `d <= 3` ([A]) and Proposition ST only in the small cases of [E].

The audit checker [verify_506_near_repeat_bootstrap_audit.py](verify_506_near_repeat_bootstrap_audit.py) (standard library, no shared code, `python3 -I`) prints `OK: 874170 checks passed (...)` in about 27 s; `--mutate` prints `11/11` and exits 1 (3 if a block misses).

## Audit

Independent audit: [near-repeat-bootstrap-506-review.md](near-repeat-bootstrap-506-review.md), verdict **PASS with repairs R-NB-1..R-NB-11** (Theorems NS and NS0 correct at their stated scope; Lemmas A and C, Proposition ST(1)–(3), the explicit members, the emptiness below `L = 456`, Proposition HOM's exact marginal identities and Proposition GZ correct), audit checker [verify_506_near_repeat_bootstrap_audit.py](verify_506_near_repeat_bootstrap_audit.py). All repairs are applied:

* **R-NB-1 (moderate; family size).** The review's text was written against the map as audited, where LO-F and LO-CP were proved only for `k <= 16`. The merged map's repair R-LC-1 (Proposition LC-K, map §3.6) extends LO-F, LO-CP, BL-τ0 and LIST-END to `k <= 128` at `C >= C_LO(k)`, and its family count, which already includes the bounded-rotation-ambiguity generator, is `k = 125`. So §6 item 5 now counts `k = 127 <= 128` (since corrected to `k = 37` after the map's LC-K audit, repair R-LK-1), cites LC-K (an unaudited repair of the map, covered by its verifier), and says what a family above 128 would need. §1 "Consequence", §5.3 and §6 item 6 replace `4.178 x 10^12` by the `k <= 128` range `(1 - 10^-6)(1 - 1/C) C/89.8`, at least `2.49 x 10^13` at `C >= C_LO(128)`.
* **R-NB-2 (moderate).** §5.1's first sentence and §6 item 3 are the review's: ST(2)–(3) are used only under a gap of width at least `kappa`, the `p = 2` case is included, and the counterexample `AAACCAACCC` (`L = 9`, `kappa = 5`) shows that `H_NS`'s narrower gap gives no subgroup; the sorting into kinds is [judgement]. The plain-words item 3, Corollary ST-1's first bullet (with `4 kappa < h`) and the Ledger's item 3 say the same.
* **R-NB-3 (moderate).** Proposition HOM keeps its exact part. The paragraph after it is the review's: equal one- and two-column marginals defeat such statistics in expectation [proved]; that they defeat every method using the empirical counts is [judgement]. It also mentions, without relying on it, that a later unaudited note rebuilds both words by an anchored three-point count. The §5.2 heading, the plain-words summary, the Ledger and the epistemic class follow.
* **R-NB-4 (low).** ST(4) concludes `S = U U'` with `D(S, h/2) <= 2(kappa - 1)`, a near square when the windows are distinct, as under (W0).
* **R-NB-5 (low).** `tau_0 < 5a` at every `L >= 32` (exhaustive to `10^6`, now in the verifier [D] too, and the analytic chain beyond), so the `Q = 2` BRA class lies inside `H_NS0`; §6 item 1 adds the `Q = 1` remark.
* **R-NB-6 (low).** The `TWIN0` row states that `S` is primitive.
* **R-NB-7 (low).** §4 gives the real reason the class starts at `L = 32` (sepgen's bounds are proved for `L >= 31`).
* **R-NB-8 (low).** `tau_N >= tau_W` is proved by monotonicity; the read-budget envelope is `51(2 log2 L + 15)`; the alignment bound beyond `L = 2000` is labelled numerical; the binomial tails are called floating point; the certificate's empty range is [proved] with first `h = 2585086`, plus the `Q <= 6` remark.
* **R-NB-9 (low).** `TWIN`'s output length is at most `2H = 4L`.
* **R-NB-10 (low).** The explicit members are defined by the verifier's `near_square(h/2, 3, 506)` under CPython `random.Random(506)`.
* **R-NB-11 (low; verifier).** `--mutate` exits 1 only at `11/11` (2 otherwise); [E] and [K] have semantic mutations (ST(4) with conclusion "no near shift"; a linked note removed from the root); [A] checks Lemma A exactly for `d <= 3` and `lambda^4/2 >= 0.3794` exactly; [D] pins `22666` and `2585134`; [J] pins `0.493` to `5 x 10^-4`; §7 lists `TWIN` at its own threshold as not checked here.

Also updated at repair time: the map is merged, so its link is relative and resolves; the §6 table and item 1 record that the map's repair added the bounded-rotation-ambiguity row. The audit checker's block [K] was changed accordingly: it looked for the map in a sibling working folder and its mutation tested that this note was not yet merged, which fails once it is. It now resolves every link in `docs/research/` and its mutation removes a linked note. No other audit check tests anything the repairs changed. Its count moved from `874166` to `874169` (one check that the note links `sepgen-506.md`, and two links of this note to its own review and audit checker). After the map's LC-K audit, §1 and §6 item 5 cite [lc-k-family-size-506-review.md](lc-k-family-size-506-review.md) and the family count `k = 37` (R-LK-1); that adds one link, so the verifier prints `294023` and the audit checker `874170`.

## Ledger

**Question.** The packet asked for a raw-complete `O(nL)` proposer for near-full truths with an `L`-window near-repeat (`L < h < 2L`, `dmin < tau_W`), starting from one near period `s` with `gcd(s, h) = 1`, and for the `h = L` analogue. It asked for this through a clean-reference bootstrap and `tau_*`-scale classification, with explicit read count, time and failure constants. Where the bootstrap fails, it asked for the obstruction.

**Result.**

1. Reads are abundant in the band. Lemma R gives `Omega(L^2 u)` reads per window and puts every position in more than half the reads. At `h = L` there are `Theta(u + ln L)` reads per rotation. Same-length near-twins do not arise.
2. Single reads of twin windows cannot be placed when the twins differ in few columns (Lemma A: error at least `15^{-d}/2`, exactly `1/30` at `d = 1`). Pooled column co-occurrence resolves the pairing because every read straddles every distinguishing column.
3. Structure. A gap in the window distances at least as wide as the close range forces the near shifts to form a subgroup, so the truth is a near power. A coprime near period with such a gap forces a near-constant word. Conditions (G)+(P) leave only the half turn, and with (W0) the truth is a near square (Proposition ST). `H_NS`'s own gap is narrower, so ST(2)–(3) do not apply to its complement.
4. **Theorem NS.** `TWIN` is raw-complete in `O(nL)` on `H_NS(L)` (near squares with gap, plus `dmin >= 3 tau_N`) for `L < h < 2L`, with `c = 5 x 10^5`. There are explicit members at `L = 1000` outside every merged row (`h = 1400`).
5. **Theorem NS0.** `TWIN0` is raw-complete in `O(nL)` at `h = L` on even `L >= 32`, for truths whose shifts other than `L/2` are `tau_0`-separated, with `c = 10^11`. It refines the audited `Q = 2` bounded-rotation-ambiguity branch, which is empty below `L = 22666`, by a factor of about 23 in the threshold.
6. Obstructions:
   * homometric near-constant pairs have identical one- and two-column read marginals (Proposition HOM); that this defeats every method using only those counts is [judgement];
   * gray pairs defeat every fixed-threshold read clustering in the no-gap continuum (Proposition GZ);
   * near powers with `p >= 3` at the fine scale are not done.
7. One map inconsistency: the bounded-rotation-ambiguity rows were missing at `R0` in the map as audited; the merged map now has them.

**Epistemic class.**

* [proved]: Lemmas R, A, C; Proposition ST and Corollary ST-1; Theorems NS and NS0 (NS0 composed with the audited sepgen per-comparison bound, numerical beyond `L = 2000`); Proposition HOM's exact marginal identities; the second-moment part of Lemma GS; the membership statements; `tau_N >= tau_W`; `tau_0 < 5a` for `L >= 32`; the empty range `h < 2585086` of the `Q = 2` length certificate; the map refinements of §6 item 2, the first two sentences of item 3, and item 5's count (with LC-K imported).
* [numerical]: the `tau_N` table, the explicit members, the simulations, the gray-zone probability, sepgen's per-comparison bound beyond `L = 2000`, and the BRA empty range (by the averaging bound and a scan).
* [judgement]: the `D_B` order at `h = L`, the `p >= 3` necklace extension, the use of Lemma GS, that pair counts cannot list near-constant truths (§5.2), the blocking claim of §5.3, the sorting of §6 item 3 into kinds, the marker membership of the `R1` witness, and "practical gain" in §4.

Independently audited ([near-repeat-bootstrap-506-review.md](near-repeat-bootstrap-506-review.md), PASS with repairs R-NB-1..R-NB-11, applied; see Audit). Not Lean-checked.

**Evidence.** The proofs above; [sepgen-506.md](sepgen-506.md), [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md), [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md), [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md), [gap-elimination-markers-506.md](gap-elimination-markers-506.md), [near-twin-narrow-506.md](near-twin-narrow-506.md), [composition3-promise-506.md](composition3-promise-506.md) and the map; the verifier (`294023` checks, `11/11` mutations) and the audit checker (`874170` checks, `11/11` mutations).

**Failed approaches.**

* *Clean reference from an isolated window, then extension.* Comparing a read with one clean reference still carries noise from all `L` columns, so it needs separation of order `sqrt(L log L)`. A comparison on the distinguishing columns alone needs every competitor's clean form, which is circular.
* *Per-read `tau_*` classification.* Not available below `tau_*` (Lemma A); a near square can have `d = 1`.
* *A single near period with `gcd(s, h) = 1` as the first case.* Under a gap it collapses to near-constant words; without one it is the continuum (Corollary ST-1).
* *Plain plurality after alignment at `h = L` on near squares* [judgement]. The per-read frame choice depends on the anchor's noise on the variable columns, which makes the plurality's correctness depend on an anchor event of constant probability. The folded, swap-invariant statistics remove that dependence.
* *Pair statistics for near-constant truths* (Proposition HOM: equal one- and two-column marginals; that they fail as empirical counts is judgement).

**Recommended next packet.** Near-constant truths in the band (`p = h` of Proposition ST): a raw-complete `O(nL)` proposer from three-column gapped counts (Lemma GS). Recover the defect set from the one- and two-point counts up to homometry, then resolve the homometric ambiguity by 3-point counts inside one read. This also bears on sepgen packet (a)'s sparse Sidon-defect family at `h = L`. In parallel:

* the `p`-component necklace version of `TWIN` and `TWIN0` for `3 <= p <= 6`;
* the map edits of §6.

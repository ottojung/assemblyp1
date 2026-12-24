# Full-length marker proposer: one raw-complete `O(nL)` proposer at `h = L` for every genome with a far, once-occurring stretch of logarithmic length (`FMARK`, Theorem FM), and why single reads cannot be placed on sparse near-constant genomes (Proposition OB) (#506, exactly `epsilon = 1/20`)

Status: research note; independently audited (PASS with repairs R-FM-1..R-FM-7, see [full-length-marker-proposer-506-review.md](full-length-marker-proposer-506-review.md)); repairs applied; not Lean-checked. 2026-12-24, written against `origin/optimal-noisy` at `8e35858` (read-only clone, depth 80), audited against `100b4e4`, and re-read against `0ca670fe`, at which [periodic-run-counts-506.md](periodic-run-counts-506.md) and [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) and their audits are merged. It uses the merged and audited [list-completeness-map-506.md](list-completeness-map-506.md) (the map), [sepgen-506.md](sepgen-506.md), [near-power-proposer-506.md](near-power-proposer-506.md) (`NPOW0`, Proposition COP; audited, PASS with repairs R-NP-1..R-NP-6), [almost-constant-proposer-506.md](almost-constant-proposer-506.md) (`ONEDEF0`, Lemma S, Proposition CB0; audited, PASS with repairs R-AC-1..R-AC-11), [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md), [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) (the 9-mer anchor class `A_dag`), [long-genome-marker-proposer-506.md](long-genome-marker-proposer-506.md) (`LMARK`; audited, PASS with repairs R-LM-1..R-LM-8), [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md) (`XREP`, `XREP′`; audited, PASS with repairs R-XR-1..R-XR-7), [periodic-run-counts-506.md](periodic-run-counts-506.md) (`XREP-R`; audited, PASS with repairs R-PR-1..R-PR-5) and [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (`XREP-RMs`, `XREP-RMm`, the merged family count; audited, PASS with repairs R-MD-1..R-MD-5). It proves one new raw-complete `O(nL)` proposer at `h = L`, `FMARK` (Theorem FM), with a home class `H_FM(L)` defined by a property of `S` alone, one concentration lemma (Lemma C), two window identities (Lemma W, Lemma Z), a density statement (Proposition D), explicit members outside every existing `h = L` row (Proposition OUT), and two obstruction statements (Propositions PA and OB). No leaf label is changed, no merged note is edited, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]. [proved] means proved here, or composed here from cited results at their stated scope. Links are relative to `docs/research/`.

## Plain-words summary

When the genome is exactly one read long, every read is a full copy of the genome, rotated by an unknown amount and with about one letter in twenty wrong. Once a read's rotation is known it can simply vote, letter by letter, and a few thousand votes per position spell the genome. So everything hinges on finding each read's rotation cheaply.

The new method uses a **landmark**: a stretch of `k` letters, `k` about `4.5 ln L` (`k = 26` at `L = 400`, `k = 55` at `L = 262147`), that occurs only once in the genome and that is "far" from every other stretch of the genome, in a precise weighted sense: a noisy copy of another stretch must almost never look exactly like the landmark. Every read contains the landmark (the read covers the whole genome). In about `(19/20)^k` of the reads (26% at `L = 400`, `L^-0.23` in general) the landmark is copied without error. Such a read is found by a plain text search for the landmark, and the position of the hit gives its rotation exactly. Reads with zero or several hits are thrown away. The kept reads vote.

The landmark itself is not known in advance. It is found from the reads:

* **Candidates.** Every stretch of every read in a small batch (32 reads at `L = 400`) is a candidate. With high probability one of them is an error-free copy of the true landmark.
* **Exact-copy count.** For each candidate `v`, count how often `v` appears exactly in a test batch of reads. The expected count is proportional to `Phi(v) = c(v) + W(v)`: the number `c(v)` of true occurrences of `v`, plus a "false-copy weight" `W(v)` from noisy copies of nearby stretches. A good landmark has `Phi` close to 1. Candidates with `Phi` far from 1 are dropped.
* **One-off count.** The exact-copy count cannot tell a true landmark from a "phantom": a stretch that occurs nowhere but sits one letter away from about 57 copies of some heavily repeated stretch (this happens in nearly periodic genomes). The second test counts the test-batch stretches that differ from `v` in exactly one letter. A simple exact identity (Lemma W) shows that `19 x (one-off count) - k x (exact count)` estimates `1120 D1(v)`, where `D1(v)` is another false-copy weight. A phantom has `D1 >= Phi >= 1/2`, a true landmark of the class has `D1 <= 1/32`. The `k` noisy copies of the landmark itself, which flood the one-off count, cancel exactly in this combination.

What is proved:

* `FMARK` is raw-complete in worst-case `O(nL)` time with read constant `1.25 x 10^12`, for every `L >= 400` and every length-`L` genome that has a landmark: a stretch `a` of `k = klog(L)` letters, occurring once, with `D1(a) = sum over other stretches w of d(w, a) 57^{-d(w, a)} <= 1/32` (`d` = number of differing letters).
* The class contains almost every genome (all but a fraction `1.5 x 10^-11` of all words at every `L >= 400`), and, more to the point, nearly periodic genomes with a "rough patch": a near-constant genome `A...A` with two clusters of about 15 defects each, or two different random clusters, at a prime length above `4^9`. Such words have near shifts that generate every shift (the hard case of Proposition COP), are not separated enough for the separated generator, are not 16-mer rigid, and lie outside every existing `h = L` row.
* A full simulation at `L = 400` with the theorem's own sample sizes (two blocks of 120913 reads) recovers a random genome, a two-cluster genome and a "stress" genome. In the stress genome, 134 and 245 candidates (one block each) passed the first test and were removed by the second before a true landmark was reached.

What is not covered, and why:

* Near-constant genomes whose defects are spread out (fewer than `d_FM(L)` defects in every stretch of `k` letters, where `d_FM(L)`, the least `d` with `16 L d <= 57^d`, is about `log_57(16 L d)`: fewer than 3 at `L = 400`, fewer than 5 at `L = 262147`; Lemma 1.2, for words with at most `L/(2k)` defects) have no landmark: the long runs of `A` produce false exact copies faster than true ones.
* For such genomes with few defects in total, single reads can rarely be placed: by an information argument (Proposition OB), even someone who knows the genome exactly places a read correctly with probability at most `(3.7736 f + 0.6932)/ln L` when there are `f` defects. So any proposer for them must work without placing reads one by one, and the only placement-free route known costs `O(nL log L)` (counting letter pairs at every gap).
* Counting patterns with all placements averaged inside each read (direction (b) of the packet) is affordable in reads but not in work: revealing every column from one pattern costs order `L^2` per read. Keeping only exact matches of the pattern brings the work down to `O(L)` per read, and that is exactly the method above (Proposition PA).

## 0. Conventions

As in the map §0.

* `L >= 2` is the read length and `S` a circular word of length `h = L` over `{A, C, G, T}`. A read is `Y_x = K(S_{x + R})`, `x in Z_L`, with `R` uniform on `Z_L` and the channel `K(a|a) = 19/20`, `K(b|a) = 1/60` applied independently at each position. So every cyclic `k`-window of a read is a noisy copy of a cyclic `k`-window of `S`.
* `klog(x)` is the largest integer `k >= 0` with `5^k <= 4^k x` (as in the `LMARK` note), and **`k = klog(L)`** throughout. `k = 26` at `L = 400` and `k <= L/3` for every `L >= 400` [proved: `klog(L) <= 4.49 ln L`].
* `pT = (19/20)^k`, the probability that a noisy copy of a `k`-window is error-free. `(20/19)^k <= L^{0.22987}`, since `ln(20/19)/ln(5/4) < 0.229869`.
* `w_y = S[y, y + k)` (indices mod `L`), `y in Z_L`. For a `k`-mer `v`: `d_y(v) = Hamming(w_y, v)`, `c(v) = #{y : d_y(v) = 0}`,

  ```
  Phi(v) = sum_y 57^{-d_y(v)},   W(v) = Phi(v) - c(v),   D1(v) = sum_y d_y(v) 57^{-d_y(v)}.
  ```

* `u >= 3` is the confidence exponent and `g = ceil(u/2)`. `ln x < 0.6932 bitlen(x)` for every integer `x >= 1`.
* `X5(3)` ([composition3-promise-506.md](composition3-promise-506.md) §X5, audited): `10^-8 L(u + ln L) <= N*(L, L, 2^-u) <= 15000 L(u + ln L)`. So the read budget at `h = L` is `Theta(L(u + ln L))` reads, and the work budget `Theta(L^2(u + ln L))`.
* Raw completeness (B1)–(B4) is as in the map §0. At `h = L`, `C_506(L)` is the set of primitive words of length `L`.

## 1. The class

**Definition FM.** For `L >= 400`, `H_FM(L)` is the set of words `S` of length `L` for which some `x0 in Z_L` has

* `w_{x0}` occurs once among the cyclic `k`-windows (`c(w_{x0}) = 1`), and
* `D1(x0) := sum_{y != x0} d_y(w_{x0}) 57^{-d_y(w_{x0})} <= 1/32`.

Such `a = w_{x0}` is an **anchor**, and the least such `x0` is *the* class anchor. For `L < 400` the class is empty (`SHORT` covers those lengths). Membership is a property of `S` and `L` alone, decidable in `O(L^2 k)` steps.

**Lemma 1.1.** [proved; verifier [A], brute force on all binary words with `h <= 11`]

* (a) `H_FM(L) ⊆ C_506(L)`: a word with a once-occurring window is primitive (a period `p < L` would repeat that window at `x0 + p`).
* (b) If `S[x0, x0 + j)` occurs once for some `j <= k`, then extending it to length `k` does not increase `D1`, because every distance `d_y` can only grow and `d 57^{-d}` decreases for `d >= 1`. So "an anchor of length at most `k`" defines the same class.
* (c) For an anchor, `Phi(a) = 1 + W(a) <= 1 + D1(a) <= 33/32`.

**Proposition D (density).** [proved; verifier [I]] For every `L >= 400`, a uniformly random word of length `L` lies in `H_FM(L)` with probability at least `1 - 1.46 x 10^-11`.

*Proof.* Take `x0 = 0`. For a fixed `y != 0`, the `k` comparisons `S[y + i]` against `S[i]` form a forest (each step introduces a fresh letter, and `k < L/2` rules out a cycle), so `d_y ~ Bin(k, 3/4)`. Then `E[d_y 57^{-d_y}] = (3k/228)(60/228)^{k - 1}` and `P(d_y = 0) = 4^{-k}`. Markov's inequality gives `P(D1 > 1/32 or w_0 repeats) <= 32 (L - 1)(3k/228)(60/228)^{k-1} + (L - 1) 4^{-k}`. This is at most `1.46 x 10^-11` on `400 <= L < 5000` (exact rationals, maximum `1.4533 x 10^-11` at `L = 413`, the last length with `klog(L) = 26`), and beyond `5000` it is below `10^-16` and decreasing, since `(60/228)^{klog(L)} <= (228/60) L^{-5.98}`. ∎

So `H_FM` contains the generic words. That part is already listed by sepgen for large `L` [judgement]. What matters is the near-periodic part, §6.

**Proposition NE (every length).** [proved; verifier [F]] For every `L >= 400`, `S_L = A^{L - k} U_k`, with `U_k = CGCG...` alternating of length `k`, lies in `H_FM(L)`.

*Proof.* Take the anchor `U_k`. A window starting `s` places after it (`0 < s < k`) is `U_k[s, k) A^s`. For even `s` it differs from `U_k` exactly in the `s` letters of `A^s`. For odd `s` it differs in all `k` places. The same holds to the left. Windows inside the `A`-run are `A^k`, at distance `k`. So `D1 = 2 sum_{even s < k} s 57^{-s} + (at most L + 2k) k 57^{-k} <= 4 x 57^-2/(1 - 57^-2)^2 + L k 57^{-k} < 0.0013 + 10^-25`, using `57^{klog(L)} >= L^{18}` up to a factor 57. ∎

**Lemma 1.2 (near-constant words need a cluster).** [proved; verifier [G]] Let `S` be `a^L` changed at `f <= L/(2k)` positions. If an anchor window `a` of `S` contains `d` changed positions, then at least `L - fk >= L/2` windows equal `a^k`, each at distance `d` from `a`. So `S in H_FM(L)` forces `(L/2) d 57^{-d} <= 1/32`, that is, the anchor holds at least `d_FM(L)` defects, where `d_FM(L)` is the least `d` with `16 L d <= 57^d`. `d_FM = 3` at `L = 400`, `5` at `L = 262147` and `10^6`, `9` at `10^12`, `19` at `10^30`.

## 2. Window statistics

**Lemma W.** [proved; verifier [A], full noise enumeration for `k <= 4`] Let `w` be a `k`-window at distance `d` from a `k`-mer `v`, and let `w~` be its noisy copy. Then

```
P(w~ = v)                 = pT 57^{-d},
P(Hamming(w~, v) = 1)     = pT 57^{-d} ((k - d)/19 + 59 d).
```

*Proof.* At the `k - d` agreeing positions, `w~` keeps `v`'s letter with probability `19/20` and leaves it with probability `1/20`. At the `d` disagreeing positions it hits `v`'s letter with probability `1/60` and misses it with probability `59/60`. Exactly one mismatch is either one lost agreeing position, `(k - d)(1/20)(19/20)^{k-d-1}(1/60)^d`, or one missed disagreeing position, `d (59/60)(1/60)^{d-1}(19/20)^{k-d}`. Divide by `pT 57^{-d} = (19/20)^{k-d}(1/60)^d`. ∎

**Corollary W.** [proved] Over the `L` cyclic windows of one read, the expected number of exact copies of `v` is `pT Phi(v)`. The expected number of windows at distance exactly 1 from `v` is `pT((k/19) Phi(v) + (1120/19) D1(v))`, because `sum_y 57^{-d_y}(59 d_y - d_y/19) = (1120/19) D1`.

**Lemma Z.** [proved] If `c(v) = 0`, then every `d_y >= 1`, so `D1(v) >= Phi(v)`.

So the combination `19 N1 - k N` of the one-off count `N1` and the exact count `N` has mean `1120 D1(v)` times the normaliser. The `(k/19)Phi` term, which comes mostly from noisy copies of `v`'s own occurrence, cancels exactly. A true anchor of the class has `D1 <= 1/32`, a phantom (`c = 0`) has `D1 >= Phi`.

## 3. Lemma C: counts over a class of disjoint placements

Fix `m` reads and the placement set `P = [0, kB)` with `B = floor(L/k)`. For `0 <= rho < k` the **class** `rho` is the set of placements `rho + jk`, `0 <= j < B`. Its `B` windows are pairwise disjoint in every read, since `Bk <= L`. For a set `A` of `k`-mers, let `X_rho(A)` be the number of (read, placement in class `rho`) pairs whose window lies in `A`. Put `p_z = P(w_z~ in A)`, `mu = sum_z p_z` and `nu = m B/L`.

**Lemma C.** [proved; verifier [B], exact enumeration on small words, grid checks of the inequalities]

* (i) For every real `theta`, `E exp(theta X_rho) <= exp(Lambda(theta))`, where `Lambda(theta) = nu (e^{mu(e^theta - 1)} - 1)` is the log-moment generating function of a compound Poisson variable (a Poisson(`nu`) number of Poisson(`mu`) parts).
* (ii) `Lambda(theta) - theta nu mu` is nondecreasing in `mu` for every `theta`. `Lambda(theta)` is nondecreasing in `mu` for `theta >= 0` and nonincreasing for `theta <= 0`.
* (iii) The following closed forms hold.
  * (U) If `mu <= mu'` and `0 < eps <= 1`: `P(X_rho >= (1 + eps) nu mu') <= exp(-nu mu' eps^2/(2(1 + eps + 2 mu')))`.
  * (L') If `mu >= mu'` and `0 < eps < 1`: `P(X_rho <= (1 - eps) nu mu') <= exp(-nu mu' eps^2/(2(1 + mu')))`.
  * (Abs) If `mu <= mu*` and `t > 0`: `P(|X_rho - nu mu| >= t) <= 2 exp(-min(t^2/(2 nu V(mu*)), t/8))`, with `V(mu) = mu e^{1/4} + mu^2 e^{1/2 + mu e^{1/4}/4}`; each one-sided tail obeys the bound without the factor 2.

*Proof.* (i) Given the rotation `R` of one read, the `B` windows of class `rho` sit at the distinct, disjoint positions `z_j = R + rho + jk`. Their noise is independent, so `E[e^{theta X} | R] = prod_j (1 + p_{z_j}(e^theta - 1)) <= exp(g(R)(e^theta - 1))`, with `g(R) = sum_j p_{z_j} in [0, mu]`. Since `exp(g x)` is convex in `g`, on `[0, mu]` it lies below the chord: `e^{g x} <= 1 + (g/mu)(e^{mu x} - 1)`. As `E g(R) = B mu/L`, one read gives `E e^{theta X} <= 1 + (B/L)(e^{mu(e^theta - 1)} - 1) <= exp((B/L)(e^{mu(e^theta-1)} - 1))`. The reads are independent; multiply.

(ii) With `x = e^theta - 1`, the `mu`-derivative of `e^{mu x} - 1 - theta mu` is `x e^{mu x} - theta`. For `theta >= 0`: `x >= theta` and `e^{mu x} >= 1`. For `theta < 0`: `x e^{mu x} >= x >= theta`, since `x in (-1, 0)` and `e^{mu x} <= 1`. The other two claims are the sign of `x e^{mu x}`.

(iii) (U): Markov at `theta >= 0`, with `x = e^theta - 1` and `theta >= x - x^2/2`. For `mu' x <= 1`, `e^{mu' x} - 1 <= mu' x + mu'^2 x^2`. By (ii) it suffices to bound at `mu'`. The exponent is at least `nu mu'[eps x - x^2((1 + eps)/2 + mu')]`. Take `x = eps/(1 + eps + 2 mu')`, so `mu' x < 1/2`.

(L'): Markov at `theta = ln(1 - w)` with `w = eps/(1 + mu') <= eps`. Use `ln(1 - w) >= -w - w^2/(2(1 - w))` and `e^{-y} <= 1 - y + y^2/2`. Then `(1 - eps)/(1 - w) <= 1` gives the exponent `nu mu'[eps w - w^2 (1 + mu')/2] = nu mu' eps^2/(2(1 + mu'))`. The level is fixed and `mu >= mu'`, so (ii) applies.

(Abs): for `|theta| <= 1/4`, `e^{mu x} - 1 - theta mu <= theta^2 V(mu)/2`, using `e^y - 1 - y <= y^2 e^{|y|}/2`, `|x| <= |theta| e^{|theta|}` and `e^theta - 1 - theta <= theta^2 e^{|theta|}/2`. The bound at `mu*` holds by (ii). Take `theta = ±min(1/4, t/(nu V))`. ∎

The class split costs a factor `k` in the effective number of reads (`nu ~ m/k`). It is paid below [judgement: a sharper dependence bound would cut the read constant, not the theorem].

## 4. The algorithm `FMARK`

**Parameters**, computed from `L` in exact integer arithmetic:

* `k = klog(L)`, `B = floor(L/k)`, `pT = 19^k/20^k`;
* `N_c = ceil(8.32 x 20^k/19^k)` candidate reads per block;
* `Y = 2^12 (2 k N_c L + 3k)`, `ell = 0.6932 bitlen(Y)`, `Gamma(k) = 52 + ceil(k^2/2000)`;
* `m_T = ceil(Gamma(k) ell L/(B pT))` test reads and `m_V = ceil(33 x 0.6932 bitlen(3L 2^11)/pT)` vote reads;
* `N_blk = N_c + m_T + m_V`;
* `W_blk = k(m_T k B + 4) + N_c L (3k + 1) 2k (bitlen(m_T k B) + 1) + m_V(3L + 3k) + 10L + L^2`, which bounds the elementary steps of one block up to a factor 3 (the formula omits copying the test windows, the second sweep of each radix pass and the construction of the `3k` neighbour words of each slot; these add at most `2 k m_T k B + 3 k^2 N_c L + N_c L <= 2 W_blk`);
* `norm = m_T k B pT/L`.

At `L = 400`: `k = 26`, `N_c = 32`, `m_T = 118971`, `m_V = 1910`, `N_blk = 120913`, `W_blk = 2.63 x 10^9` (verifier [E]).

**Algorithm `FMARK`** (inputs `n`, `L`, `u`, reads; no `B`, no `h`).

0. *Guard.* If `L < 400` or `u < 3`, or `g N_blk > n`, or `g W_blk > nL` (saturating products), output `A^L`.
1. *Blocks.* For `b = 1..g`, block `b` is the next `N_blk` reads, split into candidate, test and vote sub-blocks. On each block:
   * (a) *Candidates.* The **slots** are the `N_c L` cyclic `k`-windows of the candidate reads, in read order and then position order.
   * (b) *Test counts.* Collect the windows of the test reads at placements `[0, kB)` and sort them by LSD radix sort (`k` passes). For a slot `v`, `N(v)` is the number of collected windows equal to `v`, by two binary searches. `N1(v)` is the sum of `N(v')` over the `3k` words `v'` at distance 1 from `v`.
   * (c) *Selection.* Go through the slots in order and stop at the first `v` with **test A** `(3/4) norm <= N(v) <= (13/10) norm` and **test B** `19 N1(v) - k N(v) <= 280 norm` (each compared with a precomputed integer threshold). If none passes, the block outputs ⊥.
   * (d) *Votes.* For each vote read `Y`, find all occurrences of `v` among the `L` cyclic windows (KMP on `Y Y[0, k-1)`). If there is exactly one, at position `p`, then for every column `o in [k, L)` add one vote for the letter `Y[p + o]` at column `o`.
   * (e) *Block word.* The block word is `v` followed by the per-column pluralities at columns `k..L-1` (ties `A < C < G < T`), in canonical (least) rotation.
2. *Vote over blocks.* Take the Boyer–Moore majority of the `g` block words. If it occurs more than `g/2` times and is not ⊥, output it; otherwise output `A^L`.

The algorithm reads only the first `g N_blk` reads. Its decisions are exact integer comparisons.

## 5. Theorem FM

**Theorem FM.** [proved; constants: verifier [C], [D], [E]] `FMARK` satisfies (B1) and (B3): it receives only `n`, `L`, `u` and the reads, and it runs in worst-case `O(nL + L)` word-RAM work on every input. For every `L >= 400`, every `S in H_FM(L)`, every integer `u >= 3` and every `n >= c_FM N*(L, L, 2^-u)` with **`c_FM = 1.25 x 10^12`**, it outputs a rotation of `S` with probability at least `1 - 2^-u`. So `FMARK` is raw-complete on `H_FM(L)` (at `h = L`).

*Proof.* Fix `S in H_FM(L)` with class anchor `a = w_{x0}`, and one block. The sub-blocks are disjoint, so condition on each one in turn.

**(G_c) The anchor is a slot.** Each candidate read contains the noisy copy of `w_{x0}` among its cyclic windows, and that copy is exact with probability `pT`, independently across reads. So `P(no slot equals a) <= (1 - pT)^{N_c} <= e^{-8.32} < 2^-12`.

**(G_T) Test events.** Condition on the slots. Write `u_T = nu pT` with `nu = m_T B/L`, so that `norm = k u_T` and `u_T >= Gamma(k) ell`. For a slot `v`, the class counts `N_rho(v)` and `N1_rho(v)` satisfy Lemma C with `mu = pT Phi(v)` and `mu = pT((k/19)Phi(v) + (1120/19) D1(v))` (Corollary W, restricted to one class). The events, for every class `rho`, are:

| Event | Applies to | Claim | Lemma C form, parameters |
| --- | --- | --- | --- |
| E1 | slots with `Phi(v) <= 1/2` | `N_rho < (3/4) u_T` | (U), `mu' = pT/2`, `eps = 1/2` |
| E2 | slots with `Phi(v) >= 8/5` | `N_rho > (13/10) u_T` | (L'), `mu' = (8/5) pT`, `eps = 3/16` |
| E6 | slots with `c(v) = 0`, `1/2 < Phi(v) < 8/5` | `N1_rho >= (1 - eps4) nu pT (k + 1120) Phi(v)/19` | (L'), `mu' = pT(k + 1120)Phi(v)/19 <= mu` (Lemma Z), `eps4 = 140/(k + 1120)` |
| E7 | the same slots | `N_rho <= (Phi(v) + 140/k) u_T` | (Abs), `mu* = (8/5) pT` |
| E3 | the anchor | `N_rho <= (13/10) u_T` | (U), `mu' = (33/32) pT`, `eps = 43/165` |
| E4 | the anchor | `N_rho >= (Phi(a) - e_a) u_T`, `e_a = min(1/4, 70/k)` | (L') at `mu = Phi(a) pT`, `eps = e_a/Phi(a)` |
| E5 | the anchor | `N1_rho <= E N1_rho + 4 u_T` | (Abs), `mu* = pT(33k + 1120)/608` |

Each event fails with probability at most `exp(-u_T/gamma_i(k))`, where `gamma_i(k)` is `pT` divided by the exponent per unit `nu` that the form gives:

```
gamma_1 = 16(3/2 + pT),               gamma_2 = (2560/72)(1 + 8 pT/5),
gamma_3 = 2(1 + eps3 + (33/16) pT)/((33/32) eps3^2),   eps3 = 43/165,
gamma_4 = 2 (33/32)(1 + 33 pT/32)/e_a^2,
gamma_5 = max(V(mu5*)/(8 pT), 2),     gamma_6 = 76 (1 + mu6)(k + 1120)/19600,
gamma_7 = max(2 V(mu7*)/(e_0^2 pT), 8/e_0),   e_0 = 140/k,
```

with `mu5* = pT(33k + 1120)/608`, `mu6 = pT(k + 1120)/38` and `mu7* = (8/5) pT`. (For E6 the exponent `nu mu' eps4^2/(2(1 + mu'))` increases with `mu'`, so the worst case is `Phi = 1/2`.)

[proved; verifier [C]] `Gamma(k) >= gamma_i(k)` for every `i` and every `k >= 26`. For `26 <= k <= 3000` this is checked in outward-rounded rational arithmetic, with rigorous upper bounds for `e^x`; each `gamma_i` increases with `pT`, so an upper bound on `pT` suffices. The largest ratio is `gamma_3/Gamma = 51.52/53 = 0.972` at `k = 26`. For `k > 3000`: `pT < 10^-66` and `k^2 pT < 10^-59`. Then `gamma_1, gamma_2, gamma_3 <= 52`, `gamma_4 <= k^2/2375`, `gamma_5 <= 0.0088 k + 2`, `gamma_6 <= 0.00776(k + 1120)` and `gamma_7 <= max(k^2/4757, 0.0572 k)`, and all of them are at most `Gamma(k)`.

So each event fails with probability at most `e^{-ell} <= 1/Y`. There are at most `k(2 N_c L + 3) = Y/2^12` events: each slot meets at most two, and the anchor three, per class. So `P(not G_T) <= 2^-12`.

**Lemma SEL.** [proved; verifier [D], with an oracle run of the rule at worst-case estimates] On `G_c ∩ G_T`:

* (i) the anchor `a` passes both tests;
* (ii) every slot that passes both tests has `c(v) = 1` and `W(v) < 3/5`.

So the selected `v` exists and is a once-occurring window of `S` with false-copy weight below `3/5`.

*Proof.* Sum the class bounds over the `k` classes.

(ii) If `Phi(v) <= 1/2`, E1 gives `N < (3/4) norm`. If `Phi(v) >= 8/5`, E2 gives `N > (13/10) norm`. Either way test A fails. So `1/2 < Phi(v) < 8/5`, hence `c(v) <= 1`. If `c(v) = 0`, then E6 and E7 give

```
19 N1 - k N >= norm[(1 - eps4)(k + 1120) Phi - k(Phi + 140/k)] = norm[980 Phi - 140] > 350 norm > 280 norm,
```

so test B fails. Hence `c(v) = 1` and `W(v) = Phi(v) - 1 < 3/5`.

(i) E3 and E4 give `(3/4) norm <= (Phi(a) - e_a) norm <= N(a) <= (13/10) norm`. By Corollary W, `E N1 = norm((k/19)Phi(a) + (1120/19)D1(a))`. With E5,

```
19 N1 - k N <= norm[k Phi(a) + 1120 D1(a) + 76 - k Phi(a) + k e_a] <= norm[35 + 76 + 70] = 181 norm <= 280 norm. ∎
```

**(G_V) Votes.** Condition on the selected `v`, which occurs only at `x_v` and has `W(v) < 3/5`. For one vote read let `T` be the event that the copy of `w_{x_v}` is exact (`P(T) = pT`), and `F` the event that some other cyclic window equals `v` (`P(F) <= pT W(v)` by Lemma W). Fix a column `o in [k, L)` and a wrong letter `b`, and let `Z = 1[vote for S_{x_v + o}] - 1[vote for b]`.

* A correct vote contains `T ∩ {position o clean} \ F`. Position `o` lies outside the anchor window, so its noise is independent of `T`. Hence `P(Z = 1) >= pT(19/20) - P(T ∩ F)`.
* A vote for `b` needs `F \ T`, or `T \ F` with noise `b` at `o`. Hence `P(Z = -1) <= P(F \ T) + pT/60`.

So `E Z >= pT(14/15) - P(F) >= pT(14/15 - 3/5) = pT/3`, and `Var Z <= P(T ∪ F) <= (8/5) pT`. Bernstein's inequality, with `|Z - E Z| <= 2`, gives `P(sum Z <= 0) <= exp(-m_V pT/32.8)`, because `9(2 x 8/5 + (4/3)(1/3)) = 32.8`. By the choice of `m_V`, this is at most `1/(3L 2^11)` per (column, letter) pair. With `3(L - k)` pairs, `P(not G_V) <= 2^-11`. On `G_V` every plurality is right, so the block word is `canon(S)`.

**Block and amplification.** A block fails with probability at most `2^-12 + 2^-12 + 2^-11 = 2^-10`. The blocks use disjoint reads, so they are independent. The final vote fails only if at least `g/2` blocks fail, which has probability at most `2^g 2^{-5g} <= 2^{-2u} <= 2^-u`. Verifier [D] also checks the exact binomial tails for `u <= 200`.

**Work (B3).** The guard keeps `g W_blk <= nL` and `g N_blk <= n`. In one block:

* radix sort: `k(m_T k B + 4)`;
* lookups: `N_c L (3k + 1)` binary searches of `<= bitlen(m_T kB) + 1` steps, each comparing `<= k` letters, twice;
* KMP and votes: `<= 3L + 3k` per vote read;
* counters, pluralities and output: `10 L`;
* canonical rotation, done naively: `L^2`.

Up to the omitted terms named in §4, that is `W_blk`, and the block's steps are at most `3 W_blk`. The thresholds `ceil((3/4) norm)`, `floor((13/10) norm)` and `floor(280 norm)` are rationals with `O(k)`-bit parts, computed once in `O(log^2 L)` word operations. The final vote costs `O(gL)`. Every loop is bounded by the parameters on every input, including inputs that violate the promise. Below the guard the work is `O(L)` plus `O(log^2(nL))` for the parameters.

**Reads (Proposition RB).** [proved; verifier [E]] Under `n >= c_FM N*(L, L, 2^-u)`, `X5(3)` gives `n >= c_FM 10^-8 L u`. Since `g/u <= 2/3`, the guard passes once `c_FM >= Need(L) := (2/3) 10^8 max(N_blk/L, W_blk/L^2)`.

* For `400 <= L <= 2 x 10^5`, `Need(L)` is computed exactly. Its maximum is `1.2070 x 10^12`, at `L = 414`.
* For `L >= 2 x 10^5`, substitute `k <= log_{5/4} L`, `(20/19)^k <= L^{0.229869}`, `L/B <= 1.001 k`, `N_c <= 8.32 L^{0.229869} + 1`, `bitlen(Y) <= 13 + log2 17 + log2 k + 1.229869 log2 L`, `Gamma <= 53 + k^2/2000`, and `m_T <= L^2` (so `bitlen(m_T kB) + 1 <= 3 log2 L + 2`). Every term of the resulting majorant `M(L)` is a constant or `a (ln L)^j (ln ln L)^i L^{-q}` with `a >= 0`, `i <= 1`, `j <= 6` and `q >= 0.77`, and such a term decreases once `q ln L > j + 1`, which holds for `L >= 2 x 10^5` (`ln L > 12.2`). `M(2 x 10^5) = 7.42 x 10^10` (verifier [E]; it also checks that `M` dominates `Need` at sampled points and decreases on a grid to `10^40`).

So `c_FM = 1.25 x 10^12` suffices. ∎

**Remark (non-members).** [judgement] On a truth outside `H_FM`, a block may select a phantom or output ⊥. The tournament tolerates wrong proposals (map §1.2).

**Remark (relation to `A_dag`).** [judgement] `A_dag` ([full-read-bl-anchor-506.md](full-read-bl-anchor-506.md)) is the fixed-`k = 9` version of the same alignment idea. It finds its anchor in the full inverse 9-mer spectrum, which needs `4^9` counters, and it is empty for `L > 4^9`. `FMARK` lets the anchor length grow with `L`. It finds the anchor among read windows with two exact counts instead of a spectrum, and it certifies "occurs once" through test B. Neither class is shown to contain the other: `A_dag`'s weight `sum 60^{-d} <= 1/20` does not imply `D1 <= 1/32` after extension.

## 6. Explicit members outside every existing `h = L` row

**Proposition OUT.** [proved, exact computation; verifier [F]] Let `L = 262147`, which is prime and greater than `4^9`, so `k = 55`. With seed 506, form the following two words, with `x1 = (L - 120)/2 - 1000` rounded down and `x2 = L - 120 - x1`, so `x1 != x2` and both are at least 20:

* `S_1 = A^{x1} U_1 A^{x2} U_2`, with `U_1`, `U_2` random `A`-free words of length 60;
* `S_2 = A^{x1} V_1 A^{x2} V_2`, with `V_1`, `V_2` length-60 clusters that each carry 15 non-`A` letters at random places. This is a near-constant word with `f = 30` defects.

Both lie in `H_FM(L)`, with the anchor at the start of the first cluster (`D1 = 6.3 x 10^-52` and `1.8 x 10^-20`). Both lie outside every fast `h = L` row of the map and of the later notes:

* **sepgen, `BRA`, `NPOW0`.** `D(S) = 80` and `47` (exactly, from the difference histogram of the non-`A` positions; `D(S, 1) = 84` and `49`), both far below `tau_0(L) = 2901`. So the words are not `tau_0`-separated. Since `L` is prime, every nonzero shift is coprime to `L`, and Proposition COP of the near-power note puts the words outside `H_NP0(L)`. `BRA` needs `D(S, s) >= 5 a_Q >= tau_0` outside a subgroup of order at most 6, and `Z_L` has only the trivial one.
* **`H_R1` (`out12`).** The vertex `A^8` of the 9-mer graph has two non-loop out-edges, counted with multiplicity, so `R1mult` fails.
* **`H_V`.** The condition (H) fails: `W_1(S)` is at least the number of `x` whose `ceil(ln L) + 1` letters are all `A`, which is more than `L/10`.
* **`{k* <= 15}` (`out_inv16`).** `A^15` repeats.
* **`E_16` (`out_eu16`) and the 9-mer-rigid row.** `A^{x2} U_1 A^{x1} U_2` (resp. with `V`) has the same 16-mer spectrum and is not a rotation. So the words are not 16-mer rigid, and `E_9 ⊆ E_16` covers the 9-mer row.
* **Folding row.** `L` is prime, so the only divisor with `2q <= L` is `q = 1`, whose folding class is the one-defect words `a^{L-1} c`. `S_1` and `S_2` have 120 and 30 letters other than `A`, so they are not in it.
* **`ONEDEF0`, `H_ACAG^bal`.** By shape.
* **`A_dag`.** Empty for `L > 4^9` (pigeonhole).

`SUPERLIN` pieces are `O(nL log L)` and not in the fast family. So these are new fast-listed truths: near-constant words with `f >= 2` defects, and two-run-like words with near shifts generating `Z_L`. They are exactly the two open kinds the packet named.

## 7. The three directions, COP and `f >= 2`

### 7.1 Direction (a), markers

Answered by `FMARK`. The marker is a contiguous `k`-window. Its "far letters" are revealed by aligning reads at exact marker hits (direction (c)), not by count queries. Contiguity is what makes discovery cheap: exact window counts for all slots cost one sort. Gapped markers (spread defects) would need the same certificate for patterns that a sort cannot index [judgement].

### 7.2 Direction (b), placement-averaged counts

**Proposition PA.** [proved arithmetic, with Lemma S of the almost-constant note]

* (1) For an `r`-point pattern `P`, the placement-averaged statistic `Z_P = sum_y X_P(Y at y)` (inverse-channel product, Lemma S) has mean `c(P)` exactly. Its per-read variance is at most `(r^2 - r + 1) sum_y E X_P(y)^2 <= (r^2 - r + 1) rho^r sum_y (0.017841...)^{d_y}` (Cauchy–Schwarz over the placements that share a column, as in the almost-constant note's Lemma V). Here `d_y` is the number of points at which placement `y` disagrees with `P`, and `0.017841... = (3540/188160)/rho` is the second-moment factor per disagreeing point. Its variance bound is a factor `L/(r^2 - r + 1)` below that of one fixed placement rescaled to the same mean. It is of order `rho^r` only when `sum_y (0.017841...)^{d_y} = O(1)`; on a near-constant word, a pattern holding `j` defects has `d_y = j` at almost every placement, and the sum is about `L (0.017841...)^j`. So the packet's estimate "fails by a factor `L rho^r`" belongs to the single-placement statistic (Proposition CB0). For a fixed pattern, `O(L(u + ln L))` reads suffice (the almost-constant note, repair R-AC-2). For growing `r` the per-read range `L R^r` enters Bernstein's bound, and a growing-`r` count route is not claimed here.
* (2) The work is the obstacle. Revealing column `o` from a marker `P` uses the pattern `P ∪ {(o, b)}`. With placement averaging, every one of the `L` placements of `P` in a read has a nonzero inverse-channel weight `X_P(y)`, so updating all `L` columns costs `L` per placement, `L^2` per read and `Theta(nL^2)` in all.
* (3) Keeping only placements where `X_P` is at its maximum, that is, where the read matches `P` exactly, makes the weight zero elsewhere. It costs `O(L)` per hit and `O(rL)` per read for the scan. It introduces a bias: a false exact hit occurs at rate `pT W(P)` (Lemma W). That is direction (c), with bias controlled by test A. The phantom problem appears only when the marker is found from data; test B controls it.

### 7.3 Direction (c), per-read detection, and the obstruction

`FMARK` is direction (c) for markers of `r = k = klog(L)` points, with exact-match detection. Its false-match rate is `pT W(v) < (3/5) pT` against a true-match rate `pT` (Lemma W), with a union over all `L` placements built in (`W` sums over every other window). Threshold (mismatch-tolerant) detection is not needed.

**Proposition OB (single reads cannot be placed on sparse near-constant words).** [proved; verifier [G]] Let `S` be `a^L` changed at `f` positions to letters other than `a`, and let `R` be a read's rotation. For every estimator `R^ = R^(Y, Z)` that uses the read `Y` and side information `Z` independent of `(R, Y)` (for example `Z = S` itself, or any other reads), and every list `Lambda(Y, Z)` of at most `s` rotations,

```
P(R^ = R) <= (f (14/15) ln 57 + ln 2)/ln L,      P(R in Lambda) <= (f (14/15) ln 57 + ln 2)/ln(L/s).
```

*Proof.* `I(R; Y, Z) = I(R; Y)`, which is at most `E_R D(P_{Y|R} || Q)` for every `Q`. Take `Q` = the law of a noisy `a^L`. Positions are independent, and only the `f` changed positions contribute, each `D(K(·|c) || K(·|a)) = (19/20 - 1/60) ln 57 = (14/15) ln 57 = 3.7735...`. So `I(R; Y) <= 3.7736 f`. Fano's inequality for lists: with `E = 1[R in Lambda]`, `ln L - I = H(R | Y, Z) <= ln 2 + P(E) ln s + (1 - P(E)) ln L`. ∎

The same argument with `Q` the phase mixture of a `p`-periodic background (`p | L`) gives `P(R^ = R) <= (ln p + 3.7736 f' + ln 2)/ln L`, with `f'` the number of positions where `S` is off its periodic approximation [proved, same proof; `D(P || Q) <= D(P || P_phase) + ln p`].

So even an oracle that knows `S` places at most half of the reads exactly when `3.7736 f + 0.6932 <= (1/2) ln L`. That is `f <= f_place(L)`: `f_place = 1` at `L = 10^6`, `3` at `10^12`, `8` at `10^30`, `30` at `10^100`. For comparison, Lemma 1.2 asks for `d_FM(L)` defects inside one window: `5, 9, 19, 59` at the same lengths. [numerical, verifier [G]] A Monte Carlo of the maximum-likelihood placement at `L = 4000` gives success `1/80` for `f = 1` (bound `0.539`) and `47/80` for `f = 2` (bound `0.994`, not binding).

[judgement] Consequences.

* For near-constant words with `f <= f_place(L)`, no proposer can rely on placing a constant fraction of single reads, even after it has learnt `S`. It must use placement-free statistics. The known placement-free route counts letter pairs at all `L` gaps and costs `O(nL log L)` by FFT ([linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) Proposition C and §5). The packet's "2-point markers" (two defects at a unique gap) are markers in this sense: their false-hit weight is about `L/57^2`, far above 1, which is why they need pair voting.
* With read selection (keeping a fraction `q` of the reads), the list bound divides by `q`. So the obstruction stays proved only for rules that keep a constant fraction. `FMARK` keeps about `pT = L^-0.23` of its vote reads, and it works only because its anchor has `d_FM(L) > f_place(L)` defects.

### 7.4 COP: near shifts that generate `Z_L`

[proved, Proposition OUT and Theorem FM] A near shift coprime to `L` is no obstacle when a far once-occurring `k`-window exists. Alignment by the anchor does not care which shifts are near. [judgement] What stays open in the COP family is the part without such a window: words in which every `k`-window repeats or has `D1 > 1/32`. Examples are near-constant words with spread defects, and near powers `V^q` with defects that are isolated at the `k`-scale. For these, Proposition OB says single reads cannot be placed as soon as the defects are few.

### 7.5 Near-constant words with `f >= 2`

[proved] Listed by `FMARK` when some `k`-window carries enough defects in a far configuration. Proposition OUT gives `f = 30` with 15 per cluster at `L = 262147`. Lemma 1.2 shows that at least `d_FM(L)` defects in one window are necessary. [proved] Proposition OB obstructs per-read placement for `f <= f_place(L)`. [judgement] Open: `f > f_place(L)` with fewer than `d_FM(L)` defects in every window. Between the two thresholds, single reads can in principle be placed, but no short contiguous marker exists. Gapped markers with a sound discovery step would be the next tool. Their discovery is a sparse correlation problem across reads.

### 7.6 Odd-length near squares

[judgement] A near square at odd `L` (two near copies of lengths `(L - 1)/2` and `(L + 1)/2`, or a near shift by about `L/2`) is listed by `FMARK` whenever one copy carries a `k`-window that is far from all others: for example, a cluster of differences between the two copies, with at least `d_FM(L)` of them inside one `k`-window. Odd near squares whose differences are spread out are not covered.

## 8. How this changes the map

1. **New row** (§2.1 of the map):

   | Regime | Listed by | `c_q` | Source | Open |
   | --- | --- | --- | --- | --- |
   | `R0`, `L >= 400`, `H_FM(L)`: some `klog(L)`-window occurs once with `D1 <= 1/32` | **`FMARK` (new)** | `1.25 x 10^12` | **Theorem FM** (this note; audited, PASS with repairs R-FM-1..R-FM-7, [full-length-marker-proposer-506-review.md](full-length-marker-proposer-506-review.md)) | — |

   It enters the family constant as `18 c_FM + 1 = 2.25 x 10^13`, far below `SHORT`'s `18 x 2^4140`, so `C` does not change [proved].
2. **Family size.** The merged fast family at `0ca670fe` has `k = 45` branches ([medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §8: `XREP-RMs` and `XREP-RMm` replace `XREP-R` of [periodic-run-counts-506.md](periodic-run-counts-506.md), which replaced `XREP′` of [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md)). With `FMARK` it is `45 + 1 = 46 <= 128`, so Proposition LC-K applies; `R(46) = 71.7996 + 6 log2(46/16) = 80.941 <= 89.8` [proved arithmetic, by the map's formula; verifier [I]]. (The unaudited note counted `44 + 1 = 45`, against the family before those two notes were merged.)
3. **`R0` open part.** At `L >= 400` the unlisted length-`L` truths lie in `NP0(L)` minus `H_NP0(L)` minus `H_FM(L)` minus the rigid, folding and `x10` rows [proved, set algebra]. In words: near-periodic words in which every `klog(L)`-window either repeats or has false-copy weight `D1 > 1/32`. This includes:
   * near-constant words with spread defects (fewer than `d_FM(L)` in every window, Lemma 1.2);
   * COP words without a rough patch;
   * near powers beyond `P0(L)` whose copies differ only at isolated places.

   Proposition OB shows that per-read placement fails on the sparsest of these.
4. **Packets (c) and (d) of the almost-constant note §Ledger.** (c), a placement-averaged count route: answered by Proposition PA. It is affordable in reads, costs `L^2` per read untruncated, and becomes `FMARK` when truncated. (d), `f >= 2` below `tau_0`: the clustered part is closed by `FMARK`. For the spread part with `f <= f_place(L)`, Proposition OB proves that any route must avoid per-read placement.

## 9. Fast contests (FC)

[proved, imported from the map §2.6, Proposition LO-CP at family size `k <= 128`] Every `H_FM` truth is resolved when `L <= 2.49 x 10^13` (more at the family's actual `C >= 18 x 2^4140 + 1`), and at every `L` when it is `tau_*`-separated (SEP\*). Proposition OUT's members have `D(S) = 80` and `47 >= tau_*(262147) = 23`, so they are `tau_*`-separated and resolved [proved; verifier [F]]. [judgement] The `FMARK` class does not imply `tau_*`-separation in general (an anchor says nothing about distant near shifts), so for `L > 2.49 x 10^13` the contest for non-`tau_*`-separated members stays in FC's open part, as for every `R0` row.

## 10. Verifier

[verify_506_full_length_marker_proposer.py](verify_506_full_length_marker_proposer.py) (standard library, `python3 -I`) prints `OK: ...`. It runs in about 3 minutes with the full-size simulation (116236 checks), or under a minute with `--quick` (116227 checks), which skips block [H]'s simulation. `--mutate` replaces one claim per block with a false variant; every block then fails, it prints `MUTATION: 10/10 blocks caught` and exits 1. This holds without and with `--quick`; with `--quick`, block [H]'s mutation falls on its read-budget claim (the simulated `n` covers the `g N_blk` reads the algorithm uses), since the simulation is skipped. Its blocks:

* **[A]** Lemma W by full noise enumeration (`k <= 4`); the identity of Corollary W and Lemma Z on random words; Lemma 1.1 (a), (b) by brute force on binary words of length up to 11.
* **[B]** Lemma C(i) by exact enumeration of the class moment generating function on small words; disjointness of the class windows; the elementary inequalities of (U), (L'), (Abs) on grids; the closed forms against the optimised Chernoff exponents; monotonicity (ii).
* **[C]** `Gamma(k) >= gamma_i(k)` for `26 <= k <= 3000` in outward-rounded rationals with rigorous `exp` bounds, and the tail constants for `k > 3000`, including `gamma_5 <= 0.0088 k + 2` at `pT <= 10^-66`.
* **[D]** The margins `181 <= 280 < 350`, the vote gap `1/3`, the Bernstein constant `32.8 <= 33`, `e^-8.32 < 2^-12`, the block budget, exact binomial amplification for `u <= 200`. An oracle run of the selection rule at worst-case estimates inside every event's tolerance, on eight stress and cluster words at `L = 400`, with all one-error variants of windows repeated three or more times as extra phantom candidates. 1861 phantoms pass test A in the worst case, none passes test B, and the anchor always passes.
* **[E]** `Need(L)` exactly for `400 <= L <= 2 x 10^5` (maximum `1.2070 x 10^12` at `L = 414`) and the majorant beyond, with the decay condition `q ln L > j + 1` (`j <= 6`, `q >= 0.77`) at `2 x 10^5`.
* **[F]** Proposition OUT at `L = 262147` and Proposition NE.
* **[G]** The divergence `(14/15) ln 57`, the `f_place` and `d_FM` tables, and the Monte Carlo of maximum-likelihood placement at `L = 4000`.
* **[H]** `FMARK` end to end at `L = 400`, `u = 3`, with the theorem's own sample sizes: two blocks of 120913 generated reads, `n` set to the promise-sized value (only the first `g N_blk` reads are used). It runs on three members: random, two-cluster, and a stress word with a period-6 background (about 61 copies, so one-error variants of periodic windows have `Phi` near 1). All three are recovered, and the selected slot of every block passes test B; in the stress word 134 and 245 slots passed test A and failed test B before the selected slot of each block (the verifier prints these counts, `[134, 245]`). [numerical] Python dictionaries stand in for radix sort and binary search; the work bound is the note's, not the script's.
* **[I]** The family count `46` and `R(46)`; random words at `L = 400`; Proposition D (bound `1.46 x 10^-11`, maximum at `L = 413`, exact values below `10^-16` on a grid beyond `5000` and a decreasing majorant).
* **[L]** Every relative link of this note resolves in the note's own folder (`docs/research/`).

## Audit

Independent audit: [full-length-marker-proposer-506-review.md](full-length-marker-proposer-506-review.md), verdict **PASS with repairs R-FM-1..R-FM-7 (all low)**. Theorem FM is correct as stated: `FMARK` is raw-complete on `H_FM(L)` for every `L >= 400` at `c_FM = 1.25 x 10^12`, with block failure `2^-10`, total failure `2^-u` and worst-case `O(nL + L)` work on every input. No finding changes the truth of a theorem, a lemma or a membership claim. Lemmas 1.1, 1.2, W, Z, C, SEL and Propositions D, NE, OUT, PA (2), (3), OB and RB hold; the read budget at `h = L` is `o(L)` reads per block, and the binding term is the work guard. Audit checker [verify_506_full_length_marker_proposer_audit.py](verify_506_full_length_marker_proposer_audit.py) (blocks [A]–[I]). The review was written against `100b4e4`; this note was re-read against `0ca670fe`. All repairs are applied above:

* **R-FM-1 (Proposition D).** The maximum of the density bound on `[400, 5000)` is `1.4533 x 10^-11` at `L = 413`, the last length with `klog(L) = 26`, not at `L = 400`; beyond `5000` the bound is below `10^-16` and decreasing. Verifier [I] checks `<= 1.46 x 10^-11`, records the arg-max `413`, and its comment reads `(60/228)`.
* **R-FM-2 (Proposition OUT, folding row).** The reason is now `q = 1`: its folding class is the one-defect words, and the members have 120 and 30 non-`A` letters.
* **R-FM-3 (summary).** The "no landmark" threshold is Lemma 1.2's `d_FM(L)`, not `log_57(32 L k)`.
* **R-FM-4 (Proposition PA (1)).** The averaged variance bound is a factor `L/(r^2 - r + 1)` below the single-placement one at the same mean; it is of order `rho^r` only when `sum_y (0.017841...)^{d_y} = O(1)`, which fails on near-constant words.
* **R-FM-5 (work).** `W_blk` omits three costs (copying the test windows, the second sweep of each radix pass, the `3k` neighbour words of each slot). The block's steps are at most `3 W_blk`, so the work is `O(nL)` with constant 3, and the Ledger says "work at most `3 nL`". The guard, `c_FM` and Proposition RB are unchanged.
* **R-FM-6 (Proposition OB).** The summary says single reads can "rarely" be placed, and §7.3 says no proposer can rely on placing "a constant fraction" of single reads.
* **R-FM-7 (verifier and a count).** [H] now counts only the slots that passed test A and failed test B, so it prints `[134, 245]`, the counts in §10 and the summary; [H]'s mutation now replaces a claim (it requires the stress word's selected slot to fail test B), and with `--quick` it falls on [H]'s read-budget claim, so `--mutate` is caught by 10 of 10 blocks with and without `--quick` (the review's suggested wording kept `--quick` at 9 of 10); [I] as in R-FM-1; [E] tests `7/0.77 <= ln(2 x 10^5)`; [C] tests `gamma_5 <= 0.0088 k + 2` at `pT <= 10^-66` (at `k = 3000` and larger). [L] resolves links in the note's own folder.

Family count (§8): the merged family at `0ca670fe` has `45` branches, so with `FMARK` it has `46`, `R(46) = 80.941 <= 89.8`. The unaudited note's `45` predated the merges of `periodic-run-counts-506.md` and `medium-and-dominant-runs-506.md`.

Provenance: the near-power, almost-constant, `XREP`, periodic-run and medium-and-dominant notes are merged and audited, and the Status line says so for each.

Verifier: prints `OK: 116236 checks passed (10 blocks)` (was 116205), `116227` with `--quick`; `--mutate` is caught by all 10 blocks, with and without `--quick`. Block [H] draws each read's error count with a copy of Python 3.12's `random.binomialvariate`, so the verifier also runs under Python 3.11 with the same random stream and the same printed values.

Audit checker: it reads no text of this note. Two of its checks tested the claims that were repaired, and they now test the repaired claims: [I] checks `R(46)` (was `R(45)`), and the summary's threshold check now tests that `d_FM(400) = 3`, `d_FM(262147) = 5` and `log_57(16 L d_FM) <= d_FM < log_57(16 L d_FM) + 1` (it keeps the fact that the old formula differs at `L = 400`). [F] also checks that both members have at least 2 defects (R-FM-2), and the density check's label names R-FM-1. It prints `OK: 47123 checks passed (9 blocks; ...)` (was 47118), and `--mutate` is caught by all 9 blocks.

## Ledger

**Question.** At `h = L`, find the most general `O(nL)` proposer that can be proved. Which of the packet's directions (a) marker reveal, (b) placement-averaged counts and (c) per-read marker detection works? What class does it cover, with what constants, failure probability and worst-case time? What obstructions remain, especially for near shifts generating a large group (COP) and near-constant truths with `f >= 2`?

**Result.**

* Theorem FM [proved]: `FMARK` is raw-complete `O(nL)` at `h = L` on `H_FM(L)` (some `klog(L)`-window occurs once with `D1 <= 1/32`), with `c_FM = 1.25 x 10^12`, failure `2^-u` and work at most `3 nL`. The method is (a)+(c): exact-match alignment at a contiguous marker found among read windows, certified by an exact count (test A) and by the one-off combination `19 N1 - k N` (test B, Lemma W), in which the marker's own noisy copies cancel.
* Lemma C [proved]: class-split compound-Poisson concentration.
* Proposition D [proved]: density at least `1 - 1.46 x 10^-11`.
* Proposition NE [proved]: nonempty at every `L >= 400`.
* Proposition OUT [proved, exact computation]: members outside every fast `h = L` row (COP-type, near-constant with `f = 30`, not 16-mer rigid).
* Proposition PA [proved arithmetic]: (b) is affordable in reads but costs `L^2` per read; truncated, it is (c).
* Proposition OB [proved]: Fano placement bound `(3.7736 f + 0.6932)/ln L`.
* Lemma 1.2 [proved]: an anchor of a near-constant member carries at least `d_FM(L)` defects.

**Epistemic class.** Proved here; independently audited, PASS with repairs R-FM-1..R-FM-7 (see Audit). Exact rational checks for the event constants (`k <= 3000`, analytic tail), the read constant (`L <= 2 x 10^5`, majorant beyond) and the explicit members. One full-size simulation at `L = 400` [numerical]. `X5(3)`, Proposition COP and Lemma S imported at their audited scopes.

**Evidence.** This note; [verify_506_full_length_marker_proposer.py](verify_506_full_length_marker_proposer.py); the review [full-length-marker-proposer-506-review.md](full-length-marker-proposer-506-review.md) and the audit checker [verify_506_full_length_marker_proposer_audit.py](verify_506_full_length_marker_proposer_audit.py); the cited notes: the map, [sepgen-506.md](sepgen-506.md), [near-power-proposer-506.md](near-power-proposer-506.md), [almost-constant-proposer-506.md](almost-constant-proposer-506.md), [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md), [x10-decoder-506.md](x10-decoder-506.md), [x10-decoder-half-506.md](x10-decoder-half-506.md), [x10-t16-506.md](x10-t16-506.md), [full-read-blocks-506.md](full-read-blocks-506.md), [near-periodic-literal-506.md](near-periodic-literal-506.md), [bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md), [composition3-promise-506.md](composition3-promise-506.md).

**Failed approaches.**

* (b) untruncated: `L^2` work per read.
* The truncated one-mismatch inverse estimator `c^1(v)`: its exact-occurrence term `(1121/1120)^{k-1}(1121 - k)/1120` turns negative at `k >= 1121`, so it cannot be uniform in `L`.
* A test based only on the maximum neighbour count: it cannot exclude anchors with a window at distance 1.
* The plain neighbour sum `N1/N`: it needs relative precision `~19 x 58.95/k` because of the own-copy term. Hence the combination `19 N1 - k N`.
* Anchor-Hamming with a noisy reference (sepgen's `tau_0` barrier) for COP words.
* Pair-count gap voting in `O(nL)`: Proposition C of the decoder note, still `O(nL log L)`.

**Recommended next packet.**

* (1) Audit Theorem FM. Points to examine: Lemma C(i) (the convexity step and the class split), the event table and `Gamma`, Lemma SEL(ii) (phantoms), and the majorant of Proposition RB. [Done: audited, PASS with repairs R-FM-1..R-FM-7, [full-length-marker-proposer-506-review.md](full-length-marker-proposer-506-review.md); the family count is `46` after the merge.]
* (2) Near-constant words with `f_place(L) < f` and fewer than `d_FM(L)` defects in every `k`-window: a gapped-marker proposer whose discovery uses `O(1)` placement-averaged pair statistics per read on a subsample. Pairs at gaps `<= k` are cheap, so a split anchor of two contiguous half-markers is the natural first case.
* (3) Sharpen Lemma C. Separating the anchor's own occurrence removes the factor `k`; this lowers `c_FM` but does not change the class.
* (4) Is `D1 <= 1/32` the right certificate? An anchor with `W < 3/5` already aligns. The gap between that and `D1 <= 1/32` costs only near-twins of the anchor at distance 1–2.

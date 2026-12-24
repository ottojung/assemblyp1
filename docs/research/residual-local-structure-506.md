# Local structure of residual near-twins: class membership bounds no local quantity below the read length, near-twin-ness puts a gained window within `1.2 ln B` letters of almost every window, and a residual pair needs `10^5`–`10^6` distinct gained balance levels; whether residual pairs are cheap for the block-filter likelihood stays open (#506, exactly `epsilon = 1/20`)

Status: research note; independently audited (PASS with repairs R-RLS-1..R-RLS-10, see [residual-local-structure-506-review.md](residual-local-structure-506-review.md)); repairs applied; not Lean-checked. 2026-12-24, written against `origin/optimal-noisy` at `1e2cdbd` (read-only clone, depth 40). It works on next packet (d) of [fast-pair-likelihood-506.md](fast-pair-likelihood-506.md) and of its review ([fast-pair-likelihood-506-review.md](fast-pair-likelihood-506-review.md), recommended packet 2), and on next packet (b) of [spread-gain-506.md](spread-gain-506.md) ("show that a residual pair's gained windows must be read-close to every window of the shorter word"). The aim was a structure statement for the residual near-twins of `TOUR5_B` ([uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md), (R1)–(R3); [near-twin-residual-506.md](near-twin-residual-506.md), Theorem R) that bounds their local mass and block collisions, so that Corollary M-ELL would resolve them. No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]; [proved] means proved here from the cited audited lemmas and standard facts named where used.

## Plain-words summary

The open case is a contest between the true genome and a near-twin: another allowed genome, of a different length, whose reads look almost the same. The fast likelihood method of the previous note (ELL) settles such a contest quickly whenever both genomes are "cheap" for it. A genome is cheap when, around a typical read, there are few distinct genome pieces (read-length windows) close to the read's true source, and few far pieces that share long exact stretches with the read. The question here was whether the genomes left open (the "residual") are always cheap. Findings:

1. **Being an allowed genome says nothing about short repeats.** Allowed genomes are those that the reads determine uniquely, which by the BEST theorem restricts repeats of length one less than the read. It restricts nothing shorter. Any genome whose pieces of that length are all different is allowed, whatever its shorter repeats look like. An explicit allowed family ("marker genomes": long runs of `A` separated by short distinct code words) has **every** piece within about `4 log2 B` letters of every other, and shares exact blocks of the filter's length with a constant fraction of all pieces. For it, ELL costs at least the number of pieces, not a few read lengths, for every choice of its parameters. So no bound on local mass or block collisions can come from membership alone.
2. **Near-twin-ness gives a sharp net.** For any two genomes of different lengths whose read laws are close, every piece of either genome, except fewer than about `2 x 10^-7 L` of them in each genome, lies within about `1.2 ln B` letters of a piece that the longer genome **gains** (repair R-RLS-6). This is the read-closeness that the spread-gain note asked for. Its scale (`1.2 ln B` letters) is of the same order (`Theta(log B)`) as the localization scale of ELL, and it is far finer than the earlier `sqrt(L ln B)` scale. A milder version needs no exception at all: every piece of each genome lies within about `0.8 ln B` letters of a piece of the other.
3. **The open case needs a very large number of gained levels.** Combined with the huge drift of the letter balance that the residual must have, the net gives: the longer genome gains pieces at least at about `1.9 x 10^5` to `9.3 x 10^5` **distinct letter-balance levels**, for genome size limits from `10^100` down to `10^20` and read lengths up to `2 x 10^21` (beyond about `2 x 10^21` the bound says nothing; repair R-RLS-1). The earlier bound was 70 to 155. The count grows with the read length like `sqrt(L)/ln B` up to about `L = 5 x 10^20`. With repeat units of at most 100 letters, a residual pair needs more than `1.6 x 10^5` insertion sites; with units of up to 1000 letters the count can fall below `10^5` (repair R-RLS-3). If all gained pieces lie in one ball of radius about `1500 sqrt(L)` letters and the read length is at most `10^13` (for example, extra copies of one letter, as in every known near-twin family, when also `ln B <= 1255 sqrt(L) - 2`), the pair is already settled by the letter-count contest (repair R-RLS-4).
4. **The obstruction.** There is an explicit family of genuine near-twin pairs (a long run of `A` with a sparse spread-out pattern of `C`s, against the same with one more `A`). Both words are allowed, and the two lengths share no factor. The two letter compositions differ, the gain is above the threshold of the cheap contest, and the size condition of the open case holds. Yet ELL costs about `0.09 L^2` operations per read, for every parameter choice: it is nowhere near cheap. The pattern contest DP is not on the menu for it either. It is settled only because its letter balance does not drift, so the letter-count contest works. So every proof that residual pairs are cheap must use the failure of the letter-count contest, that is, the drift condition (R3) (repair R-RLS-8). Nothing else known about the residual is enough.

What stays open: whether a near-twin pair can combine the huge drift (gains at `10^5` or more balance levels) with locally dense regions like those of the obstruction family. Such a pair would be a "staircase of dense blocks". If none exists, the residual is ELL-cheap; if one exists, ELL alone does not settle it. No such pair is known, and none is ruled out.

## 1. Setting and notation

As in [fast-pair-likelihood-506.md](fast-pair-likelihood-506.md) §1 and [spread-gain-506.md](spread-gain-506.md) §1:

* **Words and reads.** Circular words over `{A, C, G, T}`; `C_506(L)` the primitive words whose cyclic `L`-spectrum fibre is one rotation class; truths in `C_B`, `B > L`. `K(y | x) = 60^{-L} 57^{L - d(x, y)}`, with `d` the Hamming distance. `q_T` is the read law of `T`, `c_T` the window counts, `p_T = c_T/|T|`, `X_T` the distinct `L`-windows and `W_T = |X_T|`.
* **The channel constant.** `beta = (1 + sqrt 57)/30 = 0.284994...`, with `sum_y sqrt(K(y|x) K(y|z)) = beta^{d(x, z)}` (Lemma LOC(1) there), and `ln(1/beta) = 1.255285...` (repair R-RLS-5; printed `1.255286...` before).
* **Promise and near-twins.** Promise `n >= C N*`, `C = 3 x 10^14`. A near-twin pair has `D_B(q_S, q_g) < kappa L/B^3`, `kappa in (3.162, 3.164) x 10^-9`. Also `Gamma = D_B lcm^2`, `G0 = 0.0111 C`, and `g0 = gcd(|S|, |g|)`.
* **The longer word's changes.** For words `S, g` of lengths `h < h'`, `Delta h = h' - h`. `E+ = (c_g - c_S)_+` and `E- = (c_g - c_S)_-` are the windows **gained** and **lost** by the longer word. `N = supp E+` is the set of distinct gained windows, and `|E+|` its total count (so `|N| <= |E+| <= h'`).
* **The `k = 1` menu score** (Lemma K1 of spread-gain). `f_* = lcm D_1` and `W(x) = <f_*, comp x>`. `D = max f_* - min f_* <= 2 sqrt(Phi)`, `Phi = ||f_*||^2`. `beta_T = Var_T W/(L Phi)`, `beta(f_*) = max(beta_S, beta_g)`.
* **ELL and cheapness.** ELL, its parameters `(l, e, R_cl)`, `R_cert = s(e + 1) - 1`, `Delta_T`, `ops_T(y)`, the certificate `tau_T^T` and "ELL-cheap" (`tau_T^T <= c_g L` at some grid point, `c_g = 20`) are as in fast-pair-likelihood §4–§5.
* **Residual facts used.** For `L < 2.2 x 10^9` every residual pair has `g0 = 1` and `k = 1` (Theorem R), `beta(f_*) > 2.09 x 10^7` (Theorem R(3)), and `L > 5.5 x 10^8`.

**Local mass** of a window `x` at radius `r`: the number of distinct windows within Hamming distance `r` of `x`. **Block collisions** of `x` at block `b`: the distinct windows `z` with `d(z_b, x_b) <= e` (exact when `e = 0`). Theorem ELL charges `L` (or `mu(cl)`) per cluster that a read's blocks hit. So a source with large local mass at radius `Theta(log B)`, or with many block collisions, makes `tau` large (fast-pair-likelihood §7, obstacles (a) and (b)).

`omega_L(w) = max_j Pr[j < Bin(L, 1/20) <= j + w]` (the largest probability of a window of `w` consecutive values).

## 2. What class membership says about repeats

**Lemma U (distinct `(L-1)`-windows suffice).** [proved] If a circular word `S` of length `h >= L` has `h` pairwise distinct cyclic `(L-1)`-windows, then `S in C_506(L)`.

*Proof.* Distinct windows make `S` primitive. In the order-`(L-1)` de Bruijn multigraph of `S`, every vertex (an occurring `(L-1)`-mer) occurs once in `S`. So it is the head of exactly one edge occurrence and the tail of exactly one. The graph is therefore a disjoint union of simple cycles with all multiplicities 1. It is connected (it carries an Eulerian circuit), so it is one cycle, and it has one Eulerian circuit up to rotation. Words with the cyclic `L`-spectrum of `S` are exactly the Eulerian circuits read as words (Lemma A of [nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md)). ∎

**Lemma A1 (what BEST does bound).** [proved] Let `S in C_506(L)`. Then each `(L-1)`-mer is the prefix of at most two distinct `L`-windows of `S`, and the suffix of at most two. When there are two, one of them occurs exactly once. Consequently, a window `x` shares its `(L-1)`-prefix (or suffix) with at most one other distinct window.

*Proof.* This is Lemma A(2) of nstar8, read on edge types: a branching vertex has exactly two out-types, with multiplicities `(1, m - 1)`, and likewise in-types. ∎

So the unique-fibre property constrains exact repeats of length `L - 1` only. The block filter of ELL uses blocks of length `l <= log_4(B^3)` (or `<= 2 log2 B + log2 L` in the widened grid), which is below `L - 1` whenever `B < 2^{2(L-1)/3}` (respectively `B^2 L < 2^{L-1}`); the residual conditions alone do not bound `B` in terms of `L`, so this comparison is a condition, not a fact about every residual pair (repair R-RLS-7). The next family shows that, below length `L - 1`, members can be as dense as any word.

**Proposition MK (marker members: maximal local mass and collisions).** [proved] Let `t >= 1` and `L >= 2t + 5`. Put `M = L - 2t - 4` and `P = M + t + 2 = L - t - 2`. Let `c_1, ..., c_r` be the `r = 2^t` words of `{C, G}^t`, and let

```
S = MK(t, L) = prod_{i=1}^{r} A^M T c_i T,        h = |S| = r P.
```

1. `S in C_506(L)`, and `W_S = h`.
2. Every `L`-window has at most `2(t + 2)` letters other than `A`. Hence `d(x, z) <= 4(t + 2) <= 4 log2(h/P) + 8` for **all** pairs of windows: the local mass of every window at radius `4(t + 2)` is `W_S`.
3. For a block length `l <= M`, every block position `b` and every window `x` with `x_b = A^l`, at least `h (M - l + 1)/P` distinct windows `z` have `z_b = A^l` (exact block collisions, a fraction `1 - (l + t + 1)/P` of all windows).
4. For every ELL parameter choice, `E_S ops_S(Y) >= (1 - omega_L(8(t + 2))) W_S`. Here `omega_L(w) <= w e^{1/(12L)}/sqrt(2 pi (19L/400 - 1))` for `L >= 22`. So `S` is not ELL-cheap as soon as `(1 - omega_L(8t + 16)) 2^t (L - t - 2) > 20 L`: for example for `t = 6` and `L >= 32,000`, and for every `5 <= t <= 300` when `L >= 5.5 x 10^8` (there `omega_L(8 x 302) < 0.19`).

*Proof.* (1) The letter `T` occurs only at the two ends of the markers `T c_i T`. Between markers lies `A^M`, `M >= 1`. So the occurrences of `T{C,G}^t T` are exactly the markers. An `(L-1)`-window has length `L - 1 = P + t + 1` and so contains a complete marker. Its first complete marker's index `i` and offset determine its start, so all cyclic `(L-1)`-windows are distinct; apply Lemma U. Distinct `(L-1)`-windows also make the `L`-windows distinct, so `W_S = h`.

(2) A factor of length `L = P + (t + 2)` meets the non-`A` letters of at most one full period (`t + 2` letters) and at most `t + 2` more. Two windows can differ only where one of them has a non-`A` letter. Also `t = log2(h/P)`.

(3) The window starting at `s` has `z_b = A^l` iff positions `s + bl, ..., s + bl + l - 1` lie inside one run `A^M`. For each run there are `M - l + 1` such starts, and there are `r = h/P` runs.

(4) Let `x` be the source and `y` the read, and put `w = 4(t + 2)`.
* If `d(x, y) <= R_cert - w`, every window `z` has `d(z, y) <= R_cert`. By Lemma PH its cluster is listed, so every cluster is in `F`, and `sum_{cl in F} mu(cl) >= W_S`. Otherwise the query falls back, at cost `W_S L`.
* If `d(x, y) > R_cert + w`, every window has `d(z, y) > R_cert`, so `d_min + Delta_T > R_cert` and the query falls back.

So `ops >= W_S` unless `d(x, y) = Bin(L, 1/20)` lies in the window `(R_cert - w, R_cert + w]`, which has probability at most `omega_L(2w)`.

For the bound on `omega`: `omega_L(w) <= w max_k Pr[Bin = k]`. By Robbins' form of Stirling's formula, for `1 <= k <= L - 1`, `Pr[Bin = k] <= e^{1/(12L)} sqrt(L/(2 pi k (L - k)))`. At the mode, `k(L - k)/L >= L p q - 1`, with `p = 1/20`, `q = 19/20`. ∎

[numerical] Verifier [C] confirms on `MK(t, L)` for `(t, L) = (2, 40), (2, 120), (3, 60), (3, 160), (4, 100)`:
* distinct `(L-1)`-windows, and BEST membership on five smaller instances, with a brute-force fibre for `MK(1, 7)`;
* the distance and collision bounds; the largest pairwise distance found is 12 for `t = 2` and 15 for `t = 3`, against the bounds 16 and 20;
* `ops >= W` on every channel or planted read outside the window, at three grid points each, on an implementation of Theorem ELL.

[judgement] The radius in (2) is comparable to the localization scale `rho = ceil(5.58 ln B + 5.78)` of Lemma LOC. A typical read gives a window at distance `d` from its source a relative weight of about `57^{-0.93 d}`, far above the tolerance `eta = (49/225) B^{-4}` for `d` well below `4 log_57 B / 0.93`. So for marker members the exact likelihood genuinely depends on many windows that are close in this sense.

**Answer to items (1) and (2) of the packet, from membership alone.** [proved, negative] By Lemma U, `C_506(L)` contains every word of length at least `L` whose `(L-1)`-windows are distinct (repair R-RLS-7: the length condition of Lemma U). Proposition MK shows that members can have the largest possible local mass (all `W` windows within `O(log B)` letters) and the largest possible block collisions (a constant fraction of all windows per block). With them, ELL costs at least `W` per read. Lemma A1 is the only local constraint that BEST provides, and it concerns repeats of length `L - 1`.

## 3. The gained-window net

The next lemma is the read-closeness statement asked for in spread-gain's next packet (b). It holds for any two circular words of different lengths, and it uses only Lemma DL of spread-gain.

**Lemma NET (gained-window net).** [proved] Let `S, g` be circular words with `L <= h = |S| < h' = |g|`, and let `N`, `|E+|` and `Delta h` be as in §1. Put

```
D* = ( ln 2 + (1/2) ln(8 h |N| |E+| / Delta h) ) / ln(1/beta)      ( <= 1.19495 ln B + 1.38047  when h' <= B ).
```

1. *(Set form.)* For every `D >= D*`, the windows of `S` at Hamming distance `>= D` from every gained window have total count

   ```
   c_S({x : d(x, N) >= D})  <=  64 h h'^2 D_B(q_S, q_g) / Delta h^2.
   ```

   So do the windows of `g` outside `N`: a window of `g` that is not gained has `c_g(x) <= c_S(x)`.
2. *(Heavy windows.)* A window `x` of `S` with `c_S(x) > 64 h h'^2 D_B/Delta h^2` has `d(x, N) < D*(x) := (ln 2 + (1/2) ln(8 h |N| |E+|/(Delta h c_S(x))))/ln(1/beta)`.
3. *(Mutual net.)* For `{U, V} = {S, g}` and every `D >= D1*(U, V) := (ln 2 + (1/2) ln(16 |U| W_V))/ln(1/beta)`, the windows of `U` at distance `>= D` from every window of `V` have total count at most `9.572 |U| D_B`.

For a near-twin pair with `h' <= B`, the bound in (1) is below `theta := 64 kappa L/Delta h^2 < 2.03 x 10^-7 L/Delta h^2`, and the bound in (3) is below `9.572 kappa L/B^2 < 1`. So in a near-twin pair:
* all windows of each word except fewer than `theta` in that word (counted with multiplicity; so fewer than `2 theta` in the two words together, repair R-RLS-6) lie within `D_0 - 1` letters of a gained window, where `D_0 = ceil(D*) <= 1.19495 ln B + 2.38047`;
* **every** window of each word lies within `D1* <= 0.7967 ln B + 1.66` letters of a window of the other (repair R-RLS-5: `1/ln(1/beta) = 0.796631...`, so the printed `0.7966 ln B + 1.66` failed for `B > 10^48` or so).

*Proof.* (1) Let `X` be the set of windows of `S` at distance `>= D` from `N`, with `c_X = sum_{x in X} c_S(x) > 0`. Put:
* `mu_X = sum_{x in X} (c_S(x)/c_X) K(. | x)` (a probability law on reads);
* `nu = sum_{z in N} E+(z) K(. | z)` (so that `nu(A) = K E+(A)` in Lemma DL);
* `tau = Delta h c_X/(8h)`, and `A = {y : nu(y) <= tau mu_X(y)}`.

Then `K E+(A) = nu(A) <= tau mu_X(A) <= tau`.

By Markov's inequality on `sqrt(nu/mu_X)`, and then `sqrt(sum a_i) <= sum sqrt(a_i)` twice:

```
mu_X(A^c) <= tau^{-1/2} sum_y sqrt(nu(y) mu_X(y)) <= tau^{-1/2} sum_{z, x} sqrt(E+(z) c_S(x)/c_X) beta^{d(x, z)}
          <= tau^{-1/2} beta^D sqrt(|N| |E+|) sqrt(|X|),
```

using Cauchy–Schwarz on both sums. Since `|X| <= c_X`, the right side is at most `beta^D sqrt(8 h |N| |E+|/Delta h)`, which is at most `1/2` for `D >= D*`. Hence `q_S(A) >= (c_X/h) mu_X(A) >= c_X/(2h) > c_X/(4h) = 2 tau/Delta h >= 2 K E+(A)/Delta h`.

Lemma DL(2) of spread-gain states `q_S(A) <= max(2 K E+(A)/Delta h, 32 h'^2 D_B/Delta h^2)`. So the maximum must be the second term, and `c_X/(2h) <= 32 h'^2 D_B/Delta h^2`.

For `g`: a window `x` of `g` outside `N` has `c_g(x) <= c_S(x)`, so the far windows of `g` count at most `c_S(X)`.

(2) Take `X = {x}`. The same chain with `|X| = 1` gives the radius `D*(x)`.

(3) Let `X` be the windows of `U` at distance `>= D` from every window of `V`, with total count `c_X > 0`. Put:
* `nu_V = sum_{x in X_V} c_V(x) K(. | x)` (so `q_V = nu_V/|V|`);
* `mu_X` as before;
* `tau' = c_X |V|/(16 |U|)`, and `A = {y : nu_V(y) <= tau' mu_X(y)}`.

Then `q_V(A) <= tau'/|V| = c_X/(16|U|)`. Also `mu_X(A^c) <= tau'^{-1/2} beta^D sqrt(W_V |V| |X|) <= 1/2` for `D >= D1*` (as `|X| <= c_X`). So `q_U(A) >= c_X/(2|U|) >= 8 q_V(A)`.

Coarsening to `{A, A^c}`: `(sqrt(q_U(A)) - sqrt(q_V(A)))^2 <= 2 H^2 <= 2 D_B`. The left side is at least `(1 - 8^{-1/2})^2 q_U(A) >= 0.41789 c_X/(2|U|)`. This gives `c_X <= 9.572 |U| D_B`.

The near-twin forms: `h h'^2 <= B^3`, `|U| <= B`, `kappa L < B` and `B >= 2`. ∎

[numerical] Verifier [E] checks every inequality of the proofs of (1) and (3), and the radius of (2) on every heavy window (repair R-RLS-10), exactly on 377 (pair, `D`) cases:
* the bound on `K E+(A)`, the Markov step, `q_S(A) >= (c_X/h) mu_X(A)` and Lemma DL(2), using Fractions for the read laws and 60-digit Decimal for `D_B`;
* the pairs: random words with random insertions or duplications, unrelated random pairs, and homopolymer pairs with runs of up to `2 x 10^7`, all at `L = 4, 5, 6`.

The count bound holds in all 43 cases with `D >= D*` (largest `c_X/bound` 0.046), and in all 18 cases of part (3) (largest 0.020). Without the radius condition the bound is false: on homopolymer pairs `A^R u` against `A^{R+1} u`, the windows at distance 1–3 from `A^L` exceed the bound by factors up to `4.7 x 10^4` when `R = 2 x 10^7` (there `D* = 8.1`). So the radius is a real feature: **hidden windows at distance `d` from the gained ones need a genome of length about `57^{0.93 d}`** [judgement, from the same data]. The ratio of `D*` to `ln h/ln M2` (`M2 = 54.18`) tends to `ln M2/(2 ln(1/beta)) = 1.590` as `h` grows; at the largest tested runs (`h` about `2 x 10^7`) it is about `1.9`, and there the last violating distance is 3, against `D* = 8.1` [numerical; repair R-RLS-9: the earlier "within a factor of about 1.6" was the limit, not the observed ratio].

Lemma NET also settles the question left open in failed approach (d) of spread-gain [proved, part (1)]. Junction windows of a "collinear" or staircase construction whose reads are far from every gained window are incompatible with near-twin-ness, except fewer than `theta` of them. Part (1) measures "far" in Hamming distance, at radius `D_0 = O(log B)`.

## 4. Consequences for the residual

**Corollary NET-DN (gained balance levels; improves Corollary DN1).** [proved] Let `g` be a near-twin of `S`, `k(S, g) = 1`, `f = f_*` and `T in {S, g}`. Let `Z = {W(z) : z in N}` be the levels of the gained windows, where `N` is gained by the longer word. Then

```
|Z| >= ( 2 sqrt(beta_T L Phi) - D (1 + theta/2) ) / ( 2 D D_0 + D )  >=  ( sqrt(beta_T L) - 1 - theta/2 ) / ( 2 D_0 + 1 ).
```

For a `k = 1` residual pair (`beta(f_*) > 2.09 x 10^7`, `Delta h >= 1`, `h, h' <= B`), take `T` with the larger spread. The following hold for every `L` with `5.5 x 10^8 <= L <= min(B, 2 x 10^21)` [proved arithmetic, verifier [A]; repair R-RLS-1: the range was stated as all `L` up to `B`, which is false for `B = 10^30, 10^100`, see below]:

| `B` | `D_0 <=` | `|Z| >=` at `L = 5.5 x 10^8` | at `L = 2.2 x 10^9` | at `L = 10^14` | earlier (DN1) |
|---|---|---|---|---|---|
| `10^20` | 57 | 932,301 | 1,864,602 | `3.97 x 10^8` | 155 |
| `10^30` | 84 | 634,405 | 1,268,812 | `2.70 x 10^8` | 127 |
| `10^100` | 277 | 193,179 | 386,359 | `8.23 x 10^7` (repair R-RLS-2) | 70 |

Times `2 D_0 + 1`, the bound is `sqrt(2.09 x 10^7 L) - 1 - 32 kappa L`, a concave function of `sqrt(L)`: it increases up to about `L = 5 x 10^20`, decreases after, and is negative from about `L = 2.04 x 10^21` on. So on `[5.5 x 10^8, 2 x 10^21]` its minimum is at an endpoint, and both endpoints give at least the first column (repair R-RLS-1). For `L` above about `2 x 10^21` (possible only when `B > 2 x 10^21`) the corollary gives nothing, as Corollary DN1 already noted for its own bound. (Repair R-RLS-2: the `10^14` entry for `B = 10^100` is `8.2354 x 10^7`; the printed `8.24 x 10^7` was rounded up.)

*Proof.* Windows `x` of `T` within distance `D_0 - 1` of some `z in N` have `|W(x) - W(z)| <= D (D_0 - 1) < delta := D D_0`, since one letter change moves `W` by at most `D`. By Lemma NET(1), fewer than `theta` window starts of `T` (with multiplicity) are farther. So fewer than `theta` starts `u` have `dist(W(T_u), Z) >= delta`.

Lemma PC of spread-gain (one orbit, since `m = 1`; consecutive starts change `W` by at most `D`) then bounds the components of `[min W, max W] \ (Z + (-delta, delta))`: their excess lengths `sum_c (|I_c| - D)_+` total at most `D theta/2`, and there are at most `|Z| + 1` of them. So

```
range <= 2 delta |Z| + (|Z| + 1) D + D theta/2.
```

Also `range >= 2 sqrt(Var_T W) = 2 sqrt(beta_T L Phi)` (Popoviciu). The second form uses `D <= 2 sqrt(Phi)`. The table uses `theta < 64 x 3.164 x 10^-9 L` and `D_0 = ceil(1.19495 ln B + 1.38047)`. ∎

*General `k`.* [proved, the same argument] For `k <= g0`, let `f` be pure-top on `J` (`m = |J|`), with `Sel` every `m`-th shift, `nu = |Sel|`, and `c` as in Theorem DN. One letter changes `W` by at most `c D`. If `gcd(m, |T|) = 1`, then `|Z| >= (sqrt(beta_T nu) - 1 - theta/2)/(2 c D_0 + 1)`. With `beta > 2.09 x 10^7 g0^2`, `nu >= (L - k + 1)/m` and `c <= m <= g0`, this is about `4572 sqrt(L/g0)/(2 D_0)` levels.

**Corollary NET-DN2 (seamless tandem insertions; improves Corollary DN2).** [proved] Suppose that, in the setting of DN2, `g` arises from `S` by inserting copies of primitive units `u_i` (lengths `P_i`) seamlessly at `r` sites, and the pair is a `k = 1` residual pair. Then

```
r  >=  ( sqrt(2.09 x 10^7 L) - 1 - theta/2 ) / ( min(P_max - 1, L) + 2 D_0 + 1 ).
```

For example, at `L = 10^9` and `B = 10^20`: units of length at most `1000` need more than `1.29 x 10^5` sites (DN2: about 150; repair R-RLS-3: the exact bound is `129,773.9`, and the printed `1.3 x 10^5` was rounded up). Units of length at most `100` need more than `1.6 x 10^5` sites for every `B <= 10^100` and `5.5 x 10^8 <= L <= min(B, 2 x 10^21)`; units of length up to `1000` need only more than about `6.8 x 10^4` (`B = 10^100`) to `9.6 x 10^4` (`B = 10^20`) sites at `L = 5.5 x 10^8` [proved arithmetic, verifier [A]]. One site needs a unit longer than about `1.4 x 10^8 = 4572 sqrt(L)` letters, as DN2 already found.

*Proof.* The gained windows of site `i` have levels in an interval of length at most `min(P_i - 1, L) D` (DN2). Cover `Z + (-delta, delta)` by `r` intervals of length at most `min(P_max - 1, L) D + 2 delta`, and finish as in NET-DN. ∎

**Corollary NET-BG (clustered gains are settled by the letter-count contest).** [proved] Let `g` be a near-twin of `S` in `C_B` with `k = 1`. Suppose all gained windows lie within Hamming distance `r` of one window `x_0`. Then, for `T in {S, g}`,

```
beta_T  <=  4 ( (r + D_0 - 1)^2 + eps_T L^2 ) / L,        eps_T < theta/|T| <= 64 kappa/Delta h^2 .
```

If `max_T` of the right side is at most `2.1 x 10^7 - 1`, the pair is **resolved** by `f_*` (Corollary A of the uniform note, `B^4` form, with `N = L` and `lcm <= B^2`). In particular, for `L <= 10^13` and `r + D_0 <= 1500 sqrt(L)`, the pair is resolved. For `L <= 10^13` this covers every homopolymer gain `c_g - c_S = Delta delta_{a^L}` (`r = 0`) with `ln B <= 1255 sqrt(L) - 2` (repair R-RLS-4: both conditions are needed; above `L` of about `2 x 10^13` the term `256 kappa L` alone can exceed the threshold).

*Proof.* By Lemma NET(1), all but a fraction `eps_T` of the window mass of `T` lies within `r + D_0 - 1` of `x_0`. Then `Var_T W <= E_T (W - W(x_0))^2 <= D^2 ((r + D_0 - 1)^2 + eps_T L^2)` and `D^2 <= 4 Phi`. The numbers: `4 (1500^2 L)/L = 9 x 10^6`, and `4 x 64 kappa L <= 8.1 x 10^6` for `L <= 10^13`. ∎

**Theorem RS (structure of a `k = 1` residual pair).** [proved] Let `g` be a near-twin of the truth `S` in the residual class of `TOUR5_B` with `k = 1` (every residual pair when `L < 2.2 x 10^9`). Let `N` be the gained windows of the longer word. Besides Theorem R:

1. All windows of each word except fewer than `theta < 2.03 x 10^-7 L/Delta h^2` in that word (repair R-RLS-6) lie within `D_0 - 1 <= 1.195 ln B + 1.39` letters of `N`. Every window of each word lies within `0.80 ln B + 1.66` letters of a window of the other.
2. For `L <= 2 x 10^21`, `N` has at least the table's number of distinct `f_*`-levels (repair R-RLS-1), spread over the whole range of `W` along the genome, with gaps at most `2 D D_0 + D (1 + theta/2)`.
3. `N` lies in no Hamming ball of radius `r` with `4 (r + D_0)^2/L + 256 kappa L^2/(Delta h^2 min(h, h')) <= 2.1 x 10^7 - 1`. For `L <= 10^13`: in no ball of radius `1500 sqrt(L) - D_0`.
4. If the gain is a seamless tandem insertion, it has at least the number of sites of NET-DN2.

*Proof.* Lemma NET, Corollaries NET-DN, NET-DN2 and NET-BG (for 3: otherwise NET-BG resolves the pair, contradicting (R3)). ∎

## 5. The obstruction inside near-twins: sparse homopolymer pairs

The marker members of §2 are not near-twins of anything known. The next family is a near-twin family with everything the residual needs except the drift. On it, ELL costs a quadratic number of operations per read.

**Definition (sparse homopolymer pair).** For `L >= 13` put:
* `G = ceil(L/4)` and `n = floor((L - 1)/2) - G`;
* gaps `g_i = G + i - 1` for `i = 1..n` (distinct, with `2 max g_i <= L - 3`);
* `p_0 = 0`, `p_i = p_{i-1} + g_i`;
* `w = C (A^{g_1 - 1} C) ... (A^{g_n - 1} C)`, of length `p_n + 1`.

For `R >= L` let `S = A^R w` and `g = A^{R+1} w` (circular), with `h = R + p_n + 1` and `B = h + 1`. Put `n_d = p_n + L`, `a = 1 - n_d/h`, `b = n_d/h`, `q_A = K^{(x)L} delta_{A^L}`, `Q` the read law of the `n_d` windows containing a `C`, and `chi = chi^2(Q || q_A)`. As in spread-gain, `M2 = 46327/855`, `M3 = 3086.58...`.

**Proposition SH.** [proved]

1. *Structure.*
   * `S, g in C_506(L)` and `gcd(h, h + 1) = 1`.
   * `c_g = c_S + delta_{A^L}` (a homopolymer gain, `N = {A^L}`), and `k(S, g) = 1`.
   * The `n_d >= (L - 7)(3L - 11)/32 + L >= 3L^2/32` windows containing a `C` are distinct, each with count 1. Each has at most 4 letters `C`, so it lies within distance 4 of `A^L`.
   * The non-`A` letters span `p_n + 1 > L/2`, so the item DP of [defect-pattern-contest-506.md](defect-pattern-contest-506.md) is not on the menu.
2. *Near-twin, (R1), (R2).* Let `h >= h_SH := max(2 n_d^2 M2^4/(kappa L), n_d^2 M3^4/(M2 - 1), 100 n_d)`. Then:
   * `D_B(q_S, q_g) < kappa L/B^3`: the pair is a near-twin pair in `C_B`;
   * `Gamma >= (M2 - 1) n_d/(2 c_w) >= 3.307 n_d`, with `c_w = 2 (1 + sqrt(1 + w/a))^2 <= 8.04`; this exceeds `G0` for `L >= 3.4 x 10^6`;
   * `L lcm^2/B^4 = L h^2/(h + 1)^2`, which exceeds `5.5 x 10^8` when `L > 5.5 x 10^8 (1 + 1/h)^2`.
3. *Not ELL-cheap.* For every ELL parameter choice, `E_S ops_S(Y) >= (1 - n_d/h)(1 - omega_L(8)) n_d`. For `h >= h_SH` this exceeds `20 L` once `L >= 580`, so `tau_S^S > 20 L` there. For `L >= 5.5 x 10^8` (`omega_L(8) < 6.3 x 10^-4`) it is at least `0.989 n_d >= 0.092 L^2`.
4. *Resolved by letter counts.* `beta_T <= 2 n_d c_max^2/(|T| L) <= 32 n_d/(h L) < 10^-8`. So Corollary A (`B^4` form) certifies `f_*`. The pair is resolved and **not** in the residual.

*Proof.* (1) **Membership.** An `(L-1)`-window with at least two `C`s shows a consecutive pair at some distinct gap `g_i`, which fixes its position. An `(L-1)`-window inside the defect span contains at least two `C`s, because `L - 1 >= 2 max g_i + 2`. A window with exactly one `C` overlaps the run. Either the `C` is `p_0`, at a window offset `> L - 2 - g_1`, or it is `p_n`, at an offset `< g_n`. These offset ranges are disjoint, since `g_1 + g_n <= L - 3`. No `(L-1)`-window sees both ends across the run (`R >= L`). So every `(L-1)`-window containing a `C` occurs once. The order-`(L-1)` graph is then a single simple path from `A^{L-1}` back to `A^{L-1}`, plus `R - L + 1 >= 1` loops at `A^{L-1}`. Its Eulerian circuits differ only in where the path sits among the loops, which is one rotation class, as in Proposition C1 of spread-gain. The same holds for `g`. A count-1 window makes both words primitive.

**The gain.** Inserting an `A` into a run of length at least `L - 1` adds one window `A^L` and changes no other window (C1(2)). So `c_g^{(1)} = c_S^{(1)} + e_A`, and `f_* = (h + 1) c_S^{(1)} - h c_g^{(1)} = m_C (e_C - e_A)`, where `m_C = n + 1`. Hence `k = 1`.

**Counting the defect windows.** The starts `R - L + 1, ..., R + p_n` give `n_d` windows containing a `C`, each with count 1. Gaps of at least `G >= L/4` allow at most `1 + (L - 1)/G < 5` letters `C` per window. Finally, `n >= (L - 7)/4` and `p_n = n G + n(n - 1)/2 >= (L - 7)(3L - 11)/32`.

(2) **The upper bound on `D_B`.** Spread-gain C2(2) uses only `q_g = q_S + w(q_A - q_S)` and `q_S >= a q_A`, both of which hold here. It gives `D_B <= b^2 chi/(2 a (h + 1)^2)`. Also `chi = n_d^{-2} sum_{x, x'} (M2^{|C(x) cap C(x')|} - 1) <= M2^4 - 1`, because the windows are over `{A, C}` and `r = K(.|C)/K(.|A)` has `E r = 1` and `E r^2 = M2` per position. With `a >= 1/2`, this gives `D_B < n_d^2 M2^4/(h^2 (h + 1)^2) <= kappa L/(h + 1)^3` for `h >= 2 n_d^2 M2^4/(kappa L)`.

**The lower bound on `Gamma`.** By C2(3) (the same two facts and the Hammersley–Chapman–Robbins bound), `Gamma >= n_d^2 chi^2/(c_w (chi + b T3))`, with `T3 <= M3^{c_max} <= M3^4`. The diagonal terms give `chi >= (M2 - 1)/n_d`. The condition on `h` gives `b T3 <= n_d M3^4/h <= (M2 - 1)/n_d`. So `Gamma >= n_d^2 chi_0/(2 c_w)`, where `chi_0 = (M2 - 1)/n_d`.

(3) Same argument as Proposition MK(4), with the source `A^L` (probability `a`), `w = 4`, and the defect windows at distance at most 4 from `A^L`. When all defect windows are found, `ops >= n_d`; on fallback, `ops >= W L >= n_d`. Bound `omega_L(8)` as before.

(4) `W = m_C (2 #C - L)`, so `Var_T W <= 4 m_C^2 E_T[#C^2] <= 4 m_C^2 (n_d/|T|) 16`, and `Phi = 2 m_C^2`. With `h >= 2 n_d^2 M2^4/(kappa L)` this gives `beta_T < 16 kappa/(n_d M2^4)`. Then `(1 + beta)(L/N)(lcm/B^2)^2 < 1 + beta < 2.1 x 10^7`. ∎

[numerical] Verifier [D] checks:
* the construction for nine values of `L` from 13 to 101 (repair R-RLS-10), and BEST membership of both words for `L <= 28` and three run lengths;
* `c_g - c_S = delta_{A^L}`, `n_d`, its lower bound, at most 4 `C`s per window, the DP gate and `gcd = 1`;
* on compressed read space (`{A, C, other}`, all reads) at `L = 9, 10`, for `h` from `10^4` to beyond `h_SH`: `chi`, `T3`, the bound on `D_B`, the bound on `Gamma`, near-twin-ness at the threshold, and the spread bound;
* `ops >= n_d` on an implementation of Theorem ELL at `L = 40, 60`, with three grid points each.

(At `L = 9, 10`, `Gamma >= 3.3 n_d` is checked against the exact `Gamma`; (R1) itself needs `L >= 3.4 x 10^6`.)

**What the family shows.** [proved] SH pairs satisfy:
* every condition of Theorem R(1)–(2) (`g0 = 1`, `k = 1 <= g0`; the length bounds of R(1) once `L > 5.5 x 10^8 (1 + 1/h)^2`, repair R-RLS-8);
* Lemma DV's condition (all `L`-windows but `A^L` have `D != 0`);
* membership, near-twin-ness, (R1) (for `L >= 3.4 x 10^6`) and (R2) (for `L > 5.5 x 10^8 (1 + 1/h)^2`) (repair R-RLS-8);
* Theorem RS(1) (with `N = {A^L}`: every window within distance 4).

Their local mass at radius 4 around the dominant source is `n_d ~ 3L^2/32`, and ELL costs `Theta(L^2)` per read for every parameter choice. They fail exactly the drift conditions: Theorem R(3) (`beta >= 2.09 x 10^7`) and Theorem RS(2)–(3). Hence:

> Any proof that residual pairs are ELL-cheap must use (R3), the failure of the letter-count menu items, whose content for `k = 1` is the drift (spread) condition `beta(f_*) > 2.09 x 10^7` of Theorem R(3) (repair R-RLS-8). Membership, near-twin-ness, the gain threshold, the size condition, coprime lengths and the first-difference level together do not bound local mass or block collisions.

The same family shows that a non-ELL-cheap near-twin need not be on the DP menu: its pattern span exceeds `L/2`. In this family it is the letter-count contest that settles it, through NET-BG with `r = 0`.

## 6. What this means for packet (d), and what is open

**Status of the requested statement.** [proved obstruction plus partial structure]
* The hoped-for bound "residual pairs have small local mass and few block collisions" cannot be derived from membership in `C_506(L)` (Proposition MK). It cannot be derived from the non-drift residual conditions either (Proposition SH).
* What is proved is the drift-side structure of Theorem RS. A `k = 1` residual pair has every window within `1.2 ln B` letters of its gained windows (all but `theta`). Those gained windows occupy at least `1.9 x 10^5` to `9.3 x 10^5` distinct balance levels (for `10^100 >= B >= 10^20` and `L <= 2 x 10^21`, repair R-RLS-1), and for `L <= 10^13` they lie in no ball of radius `1500 sqrt(L) - D_0`.
* The alternative "a non-ELL-cheap residual pair is resolved by another item" is proved for one-ball gains (NET-BG: letter counts). It is not proved in general.

**Open question, sharpened.** [open] Does a near-twin pair in `C_B` exist whose gains are spread over `>= 10^5` balance levels (Theorem RS(2)–(3)) and whose shorter word has, for a non-negligible share of read sources, either of the following?
* Local mass `>> L/log B` at radius `Theta(log B)`, as the SH background has.
* Many clusters at Hamming distance between `Theta(log B)` and about `L/2` that share blocks with the source, as diverged repeat arrays have (fast-pair-likelihood §7(b)).

[judgement] The natural candidate is a staircase whose regions are SH-like: each region is a periodic background at its own composition with sparse defects, and each gains one background unit. Theorem RS(4) forces more than `1.6 x 10^5` regions when units have at most 100 letters (repair R-RLS-3), and Lemma NET(1) forces every junction window within `1.2 ln B` letters of a gained window. Two things are unclear: whether that many hidden junctions are compatible with near-twin-ness, and whether the regions can keep `D_B < kappa L/B^3` while each costs `Theta(L^2)`. Within one region, the exact weight of its defect windows can be summed by a pattern product, like the item DP, with zero-background weights truncated at the background letter. So a menu item that combines ELL on locally sparse regions with pattern sums on dense ones (Lemma ADD cells) is the natural remedy if such pairs exist.

**Not attempted / not covered.** [judgement] No lower bound for summation orders other than explicit window sums is claimed for MK or SH. Their likelihoods may be computable quickly by other means (for SH, by a correlation of the read's `r`-profile with the defect pattern). The claims are about ELL's certificate, not about Question Q\* in general.

## 7. Verifier

[verify_506_residual_local_structure.py](verify_506_residual_local_structure.py) (standard library, `python3 -I`, about 20 s) prints `OK: 16928 checks passed`:

* **[A]** Constants:
  * `beta` and `ln(1/beta)`, and the coefficients `1.19495`, `1.38047` of `D*`;
  * Robbins' bound on the binomial mode probability, against the pmf in floating point (`lgamma`) for five values of `L` from 60 to 20000 (repair R-RLS-10; the audit checker compares exact `Fraction` pmfs and windows for `L` from 22 to 1000);
  * `omega_L(8) < 6.3 x 10^-4` at `5.5 x 10^8`;
  * the NET-DN table, all three columns (with a check that the ceilings are not borderline), its value at the upper end `L = min(B, 2 x 10^21)` of its range, and its vacuity at `L = 10^22` (repair R-RLS-1; the earlier grid check reached only `10^13.9`);
  * the coefficients `0.7967`, `1.66` of `D1*` (repair R-RLS-5), the NET-DN2 example and the short-unit site counts (repair R-RLS-3);
  * the SH constants `c_w <= 8.04`, the `Gamma` coefficient `3.307` and the (R1) threshold, and `M2`, `M3`.
  * the thresholds quoted in MK(4) and SH(3) (`L >= 32,000` for `t = 6`; `L >= 580` for SH; `omega` at `t = 300`), on grids up to `10^9`.
* **[B]** Lemma U and Lemma A1 on every word over `AC` (length `<= 12`), `ACG` (`<= 7`) and `ACGT` (`<= 6`), for every `L` from 2 to 6, with brute-force fibres (grouping all words by cyclic `L`-spectrum).
* **[C]** Proposition MK (see §2).
* **[D]** Proposition SH (see §5).
* **[E]** Lemma NET (1)–(3) (see §3).
* **[F]** The deterministic chain of NET-DN (the Lipschitz step, then Lemma PC and Popoviciu, with the actual far count), and NET-BG's spread bound, on the `k = 1` pairs of [E] in both words.

`python3 -I verify_506_residual_local_structure.py --mutate` replaces five claims by false stronger variants and fails (`FAILED: 3653 of 17244`), exit status 1. The variants:

| mutated claim | false variant | failed checks |
|---|---|---|
| Lemma A1 | 1 in place of 2 | 3493 in [B] |
| MK distances | `2(t + 2)` in place of `4(t + 2)` | 5 in [C] |
| SH | at most 3 `C` per window | 15 in [D] |
| Lemma NET | for every `D >= 1`, dropping `D >= D*` | 35 in [E] |
| NET-DN's Lipschitz step | without the factor `D` | 105 in [F] |

Not covered by the verifier:
* Theorem RS beyond its ingredients;
* the asymptotic forms of MK(4) and SH(3), which are checked through the per-read deterministic claims and the `omega` bound;
* SH(2) for large `L`, which is covered only through the exact constants and the `L = 9, 10` instances;
* the judgement remarks.

## Ledger

**Question:** Packet (d) of fast-pair-likelihood: a structure statement for the residual near-twins of `TOUR5_B` that bounds their local mass at scale `Theta(log B)` and their block collisions, using membership in `C_506(L)` (unique Eulerian circuit), near-twin-ness, Lemmas DL/DIL and Theorem DN. The aim is to show every residual pair ELL-cheap; or that non-cheap pairs are resolved by DP, letter counts or Corollary A; or to give an explicit obstruction.

**Result:**
* **(1) Membership bounds nothing below length `L - 1`.** Any word with distinct `(L-1)`-windows is a member (Lemma U). BEST constrains only exact `(L-1)`-repeats (Lemma A1). The marker members `MK(t, L)` have all windows within `4(t + 2) = O(log B)` letters, exact block collisions with a constant fraction of all windows, and ELL cost `>= (1 - o(1)) W` per read for every parameter choice (Proposition MK).
* **(2) Gained-window net** (Lemma NET, any two words of different lengths). The windows farther than `D* <= 1.195 ln B + 1.38` letters from every gained window have total count `<= 64 h h'^2 D_B/Delta h^2`, which is `< 2.03 x 10^-7 L` for near-twins (in each word; repair R-RLS-6). Each word's windows are all within `0.80 ln B + 1.66` of the other's. This answers spread-gain's next packet (b), at the localization scale instead of `sqrt(L log B)`.
* **(3) Residual structure** (Corollaries NET-DN, NET-DN2, NET-BG, Theorem RS).
  * A `k = 1` residual pair's gains occupy at least `1.93 x 10^5` (`B = 10^100`) to `9.32 x 10^5` (`B = 10^20`) distinct balance levels for `5.5 x 10^8 <= L <= 2 x 10^21`, against 70–155 before, growing like `sqrt(L)/ln B` up to about `L = 5 x 10^20` (repair R-RLS-1).
  * Seamless insertions of units of at most 100 letters need more than `1.6 x 10^5` sites (`B <= 10^100`; repair R-RLS-3).
  * Gains inside one Hamming ball of radius `1500 sqrt(L) - D_0` (`L <= 10^13`) are resolved by `f_*` (Corollary A), which includes every homopolymer gain with `ln B <= 1255 sqrt(L) - 2` (repair R-RLS-4).
* **(4) Obstruction inside near-twins** (Proposition SH).
  * Sparse homopolymer pairs are members, near-twins, with `gcd = 1`, `k = 1`, (R1) and (R2), every window within distance 4 of the one gained window, and `Theta(L^2)` ELL cost per read for every parameter choice; they are outside the DP gate.
  * They are resolved only because their spread is tiny. So a proof that the residual is ELL-cheap must use the spread condition.
* ELL-cheapness of residual pairs is **open**, now reduced to whether huge drift (`>= 10^5` gained levels, Theorem RS) is compatible with locally dense regions ("staircase of dense blocks").

**Epistemic class:**
* [proved]: Lemmas U, A1 and NET (1)–(3), Proposition MK (1)–(4), Corollaries NET-DN (with the general-`k` remark), NET-DN2 and NET-BG, Theorem RS, Proposition SH (1)–(4), the binomial window bound (Robbins), and the table's arithmetic.
* [numerical]: the verifier's exhaustive and exact checks; the observed tightness of `D*` (ratio to `ln h/ln M2` about 1.9 at the tested sizes, limit 1.59; repair R-RLS-9) and of the MK distance bound.
* [judgement]: the remark that hidden windows at distance `d` need length about `57^{0.93 d}`, the staircase-of-dense-blocks candidate, the remedy by mixed ELL / pattern-sum cells, and the remark that MK and SH may be fast by methods other than explicit window sums.
* Independently audited (PASS with repairs R-RLS-1..R-RLS-10, [residual-local-structure-506-review.md](residual-local-structure-506-review.md); audit checker [verify_506_residual_local_structure_audit.py](verify_506_residual_local_structure_audit.py) `OK: 202557 audit checks passed`). Not Lean-checked.

**Evidence:** the proofs above; [verify_506_residual_local_structure.py](verify_506_residual_local_structure.py):
* `OK: 16928 checks passed`, about 20 s;
* `--mutate` gives `FAILED: 3653 of 17244`, exit 1;
* the audit checker [verify_506_residual_local_structure_audit.py](verify_506_residual_local_structure_audit.py): `OK: 202557 audit checks passed` (about 17 s), `--mutate` exits 1;
* exact checks: NET on 377 (pair, `D`) cases with Fractions and 60-digit `D_B`; Lemma U and Lemma A1 by brute-force fibres; BEST memberships; SH laws on compressed read space; an implementation of Theorem ELL for the per-read cost claims.

**Failed approaches:**
* (a) Deriving block-collision bounds from the unique Eulerian circuit. BEST sees only `(L-1)`-repeats, and Lemma U makes every word with distinct `(L-1)`-windows a member, so repeats of length up to `L - 2` are unconstrained (Proposition MK).
* (b) Bounding local mass by near-twin-ness. Near-twin-ness concentrates windows near the gained ones (Lemma NET) rather than spreading them; the SH family has local mass `Theta(L^2)` at radius 4 around its single gained window.
* (c) Using Lemma DL with Hamming-ball read sets, as Theorem DN does with linear scores. This gives radius `sqrt(L ln B)`. Likelihood-ratio read sets (`nu <= tau mu_X`) give `O(ln B)`, with the factor `sqrt|X|` absorbed by `|X| <= c_X`.
* (d) A group form of Lemma NET with union bounds over the far windows. That loses a factor `|X|`, which only the Cauchy–Schwarz form avoids.
* (e) Showing that non-ELL-cheap pairs are on the DP menu. False: SH pairs violate the DP span gate.

**Recommended next packet:**
* (a) Done: audited (PASS with repairs R-RLS-1..R-RLS-10), repairs applied.
* (b) Decide the staircase-of-dense-blocks question. Either construct a near-twin pair in `C_B` with gains at many balance levels, using Lemma NET(1) as the design constraint for its junctions, or prove that `>= 10^5` hidden junctions within `1.2 ln B` of gained windows are incompatible with near-twin-ness for coprime lengths.
* (c) If such pairs may exist, a mixed menu item: ELL on reads from locally sparse regions and exact pattern sums (zero-background weights, as DP) on reads from dense SH-like regions, combined via Lemma ADD cells or a mixed exactness lemma. A per-word certificate would charge each region its own cost.
* (d) Fast-pair-likelihood packet (b) (centre-to-centre difference lists plus triangle-inequality rejection, which caps a colliding cluster's cost at `O(d(c_1, c_2))` and rejects clusters farther than `2 d(c_1, y) + Delta_T` in `O(1)` from a pairwise distance table). It does not help against SH-type local mass, which needs (c).

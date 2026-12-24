# The near-twin residual of `TOUR5_B`: it needs coprime-like lengths, a short first difference and a huge spread; the "equal `(L-1)`-window law" mechanism can never reach it (#506, exactly `epsilon = 1/20`)

Status: **research note; independently audited (PASS with repairs R-NR-1..R-NR-8, see [near-twin-residual-506-review.md](near-twin-residual-506-review.md)); repairs applied; not Lean-checked.** Session 51, 2026-12-24, written against `origin/optimal-noisy` at `e51912e` (read-only clone), with [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) and its review (sha256 `4d0bbdda…a5d` and `570fbb6d…c4c`; now on the branch with the same hashes, repair R-NR-8). It works on the residual class (R1)–(R3) of Theorem 5 / `TOUR5_B` of that note. No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]; [proved] means proved in this note from the cited audited lemmas and standard facts named where used.

## Plain-words summary

The previous note left one case open: a true genome with a near-twin (an allowed genome of a different length whose reads look almost the same) where every cheap contest on the menu fails. This note asks what such a pair must look like, and finds that it must be very special.

1. **The two lengths must share almost no common factor.** The "few chosen positions" contest already works unless the least common multiple of the two lengths is close to the product of the lengths. Concretely, the greatest common divisor of the two lengths must be below `sqrt(L / 5.5 x 10^8)`, which is below 2 unless reads are longer than about `2 x 10^9` letters. Equivalently, both lengths are more than `sqrt(5.5 x 10^8 L)` times their common divisor.
2. **Then the two genomes already differ in short stretches.** A simple counting fact about circular words (each length up to the word length adds at least one new distinct piece) shows: if the two genomes have the same statistics for all stretches of `j` letters, then the common divisor of the lengths is at least `j + 1`. So in the open case the genomes already differ in stretches no longer than that tiny common divisor. The chosen positions then sit inside a short stretch, so they can be slid along nearly the whole read. One of the two ways out left open before ("the chosen positions span almost the whole read") is therefore impossible; only a **huge background spread** remains: above about `2 x 10^7` for the main score (proved), and, by an audit sketch not proved here, also for the alternative scores when reads are shorter than about `2.2 x 10^9` letters (repair R-NR-1).
3. **The suggested construction cannot work.** The natural candidate (two genomes with the same statistics on all stretches one letter shorter than the read, but long length ratios) always has a common divisor of lengths at least `L`, so it is always settled by the cheap contest. This note gives an explicit family of exactly that kind, `A^a (A^{L-2} C)^a` against `A^{a+1} (A^{L-2} C)^{a+1}`, for every read length: they are near-twins once `a` is above about `2.5 x 10^13`, both length quotients `a` and `a+1` are unbounded, and yet their gain is at most `8.1 x 10^4` (at most `1.85 x 10^5` times the certified minimum), far below the threshold (repair R-NR-5). So "equal statistics up to `L - 1`" is not a source of hard pairs.
4. **Known families.** All de Bruijn background pairs of the earlier note (any two members, not only neighbours) and all one-`C` pairs (lengths at least `L + 1`) are now proved settled as pairs, which removes the non-adjacent-pairs part of repair R-UN-8 of the previous audit; Theorem 5(2) for truths in these families still needs all their near-twins resolved (§5; repair R-NR-6).

What stays open: a near-twin pair whose lengths have a tiny common divisor, whose window statistics differ already at a short stretch length, and whose main score drifts enormously along the genome (spread above `2.1 x 10^7` times the squared common divisor), with every other menu score failing too. No such pair is known; a rough two-region model (judgement only, corrected in the audit) suggests there is none at all, because the main score's exact certificate already succeeds in that model for every read length.

## 1. Setting and notation

As in [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) §1 and [cross-length-near-twin-506.md](cross-length-near-twin-506.md) §1: circular words over `{A, C, G, T}`; `C_506(L)` the primitive words whose cyclic `L`-spectrum fibre is one rotation class; truths in `C_B`; `lambda = 14/15`; promise `n >= C N*`, `C = 3 x 10^14`, `C c_B = 5.716 x 10^9`; near-twin `D_B(q_S, q_g) < kappa L/B^3`, `kappa = 3.163 x 10^-9`. For words `S, g` of lengths `h, h'` write

* `g0 = gcd(h, h')`, `a = h/g0`, `b = h'/g0` (so `gcd(a, b) = 1`), `lcm = lcm(h, h') = a b g0`;
* `c_w^{(n)}(x)` the number of cyclic starts of `w` whose `n`-window is `x`, and `p_w^{(n)} = c_w^{(n)}/|w|` (the *level-`n` law*; `p_w = p_w^{(L)}`);
* `P_w(n)` the number of distinct cyclic `n`-windows of `w` (factor complexity of `w^infinity`);
* `k = k(S, g)` the **first differing level**: the least `n` with `p_S^{(n)} != p_g^{(n)}` (it exists and is at most `L` when `p_S != p_g`, which Lemma D of [near-twin-narrow-506.md](near-twin-narrow-506.md) gives for members).

The residual class of Theorem 5 (with the combined dispatch): a truth `S` fails only if it has a near-twin `g in C_B` with (R1) `Gamma = D_B lcm^2 > G0 = 0.0111 C`, (R2) `L lcm^2/B^4 > 5.54 x 10^8` (the negation of Theorem 5(3)(b); we use the rounded `5.5 x 10^8`), (R3) every menu item fails its certificate.

## 2. Three structure lemmas

**Lemma GCD (R2 forces a tiny common divisor).** [proved] For any two words of lengths `h, h' <= B`, `L lcm^2/B^4 <= L/g0^2`. Hence (R2) implies

```
g0 < sqrt(L / 5.5 x 10^8),     a, b >= L/g0 > sqrt(5.5 x 10^8 L) > 5.5 x 10^8.
```

*Proof.* `lcm = h h'/g0 <= B^2/g0`. For the quotients, `h, h' >= L`. ∎

**Lemma MH (complexity of primitive circular words).** [proved; this is the Morse–Hedlund argument] If `w` is primitive of length `h >= 2`, then `P_w(n) >= min(n + 1, h)` for every `n >= 0`.

*Proof.* `P_w` is non-decreasing (each `n`-window extends to an `(n+1)`-window). Suppose `P_w(n + 1) = P_w(n) = p` for some `n`. Then every `n`-factor of the bi-infinite periodic word `w^infinity` has exactly one right extension, so the `n`-factor at position `i` determines all letters from `i` on. Among the `p + 1` positions `i, ..., i + p` two carry the same `n`-factor, at distance `j <= p`; so `w^infinity` agrees with its shift by `j` from some point on, hence everywhere (it is periodic), and `j` is a period of `w^infinity`. The periods of a bi-infinite periodic word are the multiples of its least period, which is `h` because `w` is primitive; so `p >= j >= h`. Thus `P_w` increases strictly while it is below `h`, and `P_w(0) = 1`, `P_w(1) >= 2` (a primitive word of length `>= 2` uses two letters). ∎

**Lemma K (the first difference is no longer than the common divisor).** [proved] Let `S, g` be primitive circular words of lengths `h, h' >= L` with `p_S != p_g`. Then `k(S, g) <= g0`. More precisely, if `p_S^{(j)} = p_g^{(j)}` for some `1 <= j < min(h, h')`, then `g0 >= j + 1`.

*Proof.* Let `p_S^{(j)} = p_g^{(j)}`. Both count vectors are positive multiples of one primitive integer vector `d` (same support, proportional): `c_S^{(j)} = a' d`, `c_g^{(j)} = b' d`. Summing, `h = a' |d|` and `h' = b' |d|` with `|d| = sum_x d(x)`, so `|d|` divides `g0`. Since `d(x) >= 1` on the `P_S(j)` windows of `S`, Lemma MH gives `|d| >= P_S(j) >= min(j + 1, h) = j + 1`. Apply it with `j = k - 1` (for `k >= 2`; `k = 1 <= g0` is trivial). ∎

The verifier checks Lemma MH on every primitive necklace over `AC` up to length 14, `ACG` up to 8, `ACGT` up to 6, and Lemma K on all 102373 pairs of primitive necklaces over `AC` up to length 11 and `ACG` up to 6 whose laws differ at some level up to the shorter length; the bound is attained (`k = g0 >= 2`) in 411 of them, for example `AAAC`/`AAAACAAC` at `k = 4` ([A], [B]).

**Lemma GJ (where Lemma J's greedy set lies).** [proved] For any pair with `p_S != p_g` (both lengths `>= L`), the greedy pass of Lemma J (drop positions `1, ..., L` in turn while the rest still separates) returns `J subseteq {L - k + 1, ..., L}` containing both `L - k + 1` and `L`. So `d = max J - min J = k - 1` and the number of allowed shifts is `N = L - k + 1`.

*Proof.* While positions `1..i-1` have been dropped, the current set is `{i..L}`, a contiguous stretch; dropping `i` leaves `{i+1..L}`, whose marginal is the level-`(L - i)` law (uniform cyclic start), so position `i` is dropped iff `L - i >= k`, that is iff `i <= L - k`. At `i = L - k + 1` the rest `{L-k+2..L}` has level `k - 1`, whose laws agree, so `L - k + 1` is kept, and every later step only removes positions from `{L-k+2..L}`. If `L` were removed, `J` would lie in the contiguous stretch `{L-k+1..L-1}` of length `k - 1`, whose marginal is a marginal of the level-`(k-1)` law, so `D_J = 0`, a contradiction. ∎

Checked on 55355 (pair, `L`) cases over `AC` up to length 9 and `ACG` up to 5 ([C]).

**Lemma DV (where the two laws differ).** [proved] `lcm D(x) = b c_S(x) - a c_g(x)` for every `L`-window `x`. Hence `D(x) != 0` whenever `a` does not divide `c_S(x)` (and whenever `b` does not divide `c_g(x)`), and at most `g0` distinct windows of `S` have a positive count divisible by `a`.

*Proof.* `lcm/h = b`, `lcm/h' = a`; modulo `a` the entry is `b c_S(x)` and `gcd(a, b) = 1`. Counts divisible by `a` and positive are at least `a`, and they sum to at most `h = a g0`. ∎

Checked on the same 55355 cases ([D]).

## 3. The residual, narrowed

**Theorem R.** [proved] Let `g` be a near-twin of the truth `S` lying in the residual class (R1)–(R3) of Theorem 5 of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md). Then:

1. *Lengths:* `g0 = gcd(|S|, |g|) < sqrt(L/5.5 x 10^8)` and both length quotients `a, b` exceed `sqrt(5.5 x 10^8 L) > 5.5 x 10^8`. In particular `g0 = 1` whenever `L < 2.2 x 10^9`.
2. *Short first difference:* the first differing level satisfies `k <= g0 < sqrt(L/5.5 x 10^8)`. Equivalently, the two genomes have **different** level-`g0` laws.
3. *Wide shifts:* the menu's separating set `J` has diameter `k - 1` and `N = L - k + 1 > L (1 - 2 x 10^-9)`. So the alternative "the separating set spans nearly the whole read" of (R3) never occurs; (R3) for `f_* = lcm D_J` instead forces

   ```
   beta(f_*) > 2.1 x 10^7 g0^2 (1 - 2 x 10^-9) - 1   (>= 2.09 x 10^7),
   ```

   and every product contrast of the menu fails its own certificate as well.
4. *Spread-out difference:* all but at most `g0` of the distinct `L`-windows of `S` (and of `g`) carry a non-zero `D`; the windows of `S` where `D = 0` all have counts that are positive multiples of `a > 5.5 x 10^8`.
5. *Low short-range complexity (if `k >= 2`):* `S` and `g` have at most `g0` distinct `(k-1)`-windows, and every `(k-1)`-window count of `S` (of `g`) is a multiple of `|S|/|d| >= a` (of `|g|/|d| >= b`), with `|d|` as in Lemma K.

*Proof.* (1) Lemma GCD. (2) Lemma K, with `S, g in C_B` primitive and `p_S != p_g` (Lemma D). (3) Lemma GJ; `k - 1 < sqrt(L/5.5 x 10^8)` and `L > 5.5 x 10^8` give `(k-1)/L < 1/sqrt(5.5 x 10^8 L) < 2 x 10^-9`. Corollary A (`B^4` form) of the previous note certifies `f_*` when `(1 + beta)(L/N)(lcm/B^2)^2 <= 2.1 x 10^7`; with `lcm/B^2 <= 1/g0` its failure forces the displayed bound. (4) Lemma DV and `P_S(L) >= min(L + 1, h)` (Lemma MH). (5) Lemma K's proof: `c_S^{(k-1)} = a' d` with `a' = |S|/|d|` and `|d| <= g0`. ∎

So the residual question is now a pure **spread** question about pairs with coprime-like lengths whose difference appears at a stretch length at most `g0` (for reads below `2.2 x 10^9`: at the level of single letters, since `g0 = 1` forces `k = 1`, i.e. different letter compositions).

[judgement, corrected per repair R-NR-2] *Is there a residual pair in a two-region model?* In a two-region model (the genome consists of two long stretches of different letter composition, the near-twin changing their proportions), the score's spread is about `beta ~ L rho (1 - rho) |Delta c|^2`, where `rho` is the share of the smaller region, and the gain is about `Gamma ~ lcm^2 (rho - rho')^2 / (8 rho (1 - rho))`. The original version of this paragraph compared these against the bare minimum `Phi = 2^m` used by (R1) and `Q_B`; but Theorem A's first form keeps `Phi = ||lcm D_J||^2`, and `TOUR5_B` computes `e(f_*)` exactly. Keeping `Phi`, the model gives `(1 + beta) Gamma ~ Phi L / 8`, and with Lemma LC the `f_*` certificate succeeds whenever `(1 + beta) Gamma / (N Phi) <= c_m C`, `c_m = lambda^{2m}/(288 m (1 + m^2))` (`4.5 x 10^11` at `m = 1`, `4.0 x 10^9` at `m = 5`, at `C = 3 x 10^14`) (formula corrected per repair R-SG-1 of [spread-gain-506-review.md](spread-gain-506-review.md): the earlier printed denominator 399.3 m (1 + m^2) was twice the sharp one). So in this model there is no residual pair for any `L`. The inequality "gain times spread `<= c L`" with gain measured against the bare minimum is likely false for two-region pairs with large `Phi`; the right target is `(1 + beta(f_*)) Gamma <= c_m N Phi(f_*)`, which is weaker and suffices for every `L`. This is a heuristic for one model, not a theorem.

## 4. The equal-`(L-1)`-law mechanism (route 2): an explicit near-twin family that is not in the residual

**Corollary N1.** [proved] If `p_S^{(L-1)} = p_g^{(L-1)}` (the case `N = 1` of §5 of the previous note, with any length quotients), then `g0 >= L`, so `L lcm^2/B^4 <= 1/L` and (R2) fails: the one-marginal contest of Theorem M is certified under the promise for every `L` (Theorem 5(3)(b)). More generally (R2) fails whenever the two laws agree at some level `j >= sqrt(L/5.5 x 10^8)`.

*Proof.* Lemma K with `j = L - 1`, then Lemma GCD; the general form likewise. ∎

So no pair with proportional `(L-1)`-spectra, however large `a` and `b`, is in the residual; route (2) as posed cannot produce a residual member. The quotients do grow without bound in such pairs, as the following family shows; [H] of the verifier also reproduces the 60 pairs of the review's length-12 search at `L = 3, 4` (70 with `L = 5`), all with `g0 >= L` and greedy `J = {1, L}`, quotients `1:2, 1:3, 1:4, 2:3, 3:4`.

**Proposition E (a near-twin family with equal `(L-1)`-window laws).** [proved] For `L >= 3` and `a >= 1` let `S_a = A^a (A^{L-2} C)^a`, of length `aL`. Then:

1. `S_a in C_506(L)`, and its `(L-1)`-spectrum is `a` times the indicator of `L` windows (`A^{L-1}` and the `L - 1` rotations of `A^{L-2}C`); so `S_a`, `S_{a'}` have equal `(L-1)`-window laws for all `a, a'`, and `gcd(aL, a'L) >= L`.
2. For `b = a + 1`: `lcm = a b L` and `lcm D = -(e_A - e_C) (x) e_{A^{L-2}} (x) (e_A - e_C)` (entries `-1` at `A^L` and `C A^{L-2} C`, `+1` at `A^{L-1} C` and `C A^{L-1}`); the first differing level is `L`, `J = {1, L}`, `N = 1`.
3. `Gamma(S_a, S_{a+1}) = D_B lcm^2 <= U := lambda^4 Sigma/2 = 80612.2...` for every `L >= 3`, `a >= 1`, where `Sigma = 212463.2...` is the exact rational of the proof. In particular `Gamma < G0` (Theorem G resolves the pair) for every `L`.
4. With `B = (a + 1) L`, `S_{a+1}` is a near-twin of `S_a` (and conversely) as soon as `U (a + 1) < kappa a^2`, which holds for every `a >= a0 = 25486781130667` (about `2.5 x 10^13`, exact with a rigorous lower bound on `kappa`).

*Proof.* (1) The window counts: `A^L` has `a - 1`, `A^{L-1}C` and `C A^{L-1}` one each, `A^j C A^{L-1-j}` (`1 <= j <= L-2`) `a` each, `C A^{L-2} C` `a - 1` (the `C`s are `L - 1` apart and the one long run of `A`s has length `a + L - 2`). In the order-`(L-1)` graph write `v_j = A^j C A^{L-2-j}`: the edges are a loop at `A^{L-1}` (multiplicity `a - 1`), the cycle `v_{L-2} -> v_{L-3} -> ... -> v_0 -> v_{L-2}` (multiplicities `a`, except `v_0 -> v_{L-2}` with `a - 1`), and two edges of multiplicity 1, `A^{L-1} -> v_{L-2}` and `v_0 -> A^{L-1}`. Rotate any Eulerian circuit to start with the unique edge `A^{L-1} -> v_{L-2}`. The circuit must end at `A^{L-1}`, which it can leave only by its loop; so after it takes `v_0 -> A^{L-1}` it can only finish the loops and stop, and that edge must come after every cycle edge. Between, the only choice point is `v_0`, where the cycle must be repeated until its edges are used up. So the circuit is unique: the fibre is one rotation class. The unique window `A^{L-1}C` makes `S_a` primitive. The `(L-1)`-counts are `a` each by the same counting. (2) `b c_{S_a} - a c_{S_b}` from the counts. (3) Write `s = e_A - e_C` and `mu = K^{(x)(L-2)} e_{A^{L-2}}`. Since `K s = lambda s`, `q_{S_a} - q_{S_b} = -(lambda^2/lcm) s (x) mu (x) s`, which vanishes unless `y_1, y_L in {A, C}`. Lower-bound `q_{S_b}(y)` by two groups of windows of `S_b`: the four windows with middle `A^{L-2}` (weights `b - 1, 1, 1, b - 1` over `bL`), giving `(mu(y_mid)/L) Q(y_1, y_L)/b`; and the `L - 2` windows with one `C` in the middle (weight `1/L` each), whose kernel is `K(y_1|A) K(y_L|A) mu(y_mid) r_j(y)` with `r_j = K(y_{j+1}|C)/K(y_{j+1}|A) >= 1/57`, giving `(mu(y_mid)/L) K(y_1|A) K(y_L|A) (L - 2)/57`. So `q_{S_b}(y) >= (mu(y_mid)/L) beta(y_1, y_L)` with an explicit bracket, and, since `sum mu = 1`,

   ```
   chi^2(q_{S_a} || q_{S_b}) <= (lambda^4 / lcm^2) sum_{y_1, y_L in {A,C}} L / beta(y_1, y_L).
   ```

   For `b >= 2` each bracket is at least `alpha + beta (L - 2)` with `(alpha, beta)` equal to `((19/20)^2/2, (19/20)^2/57)` at `AA`, `((19/20)(1/60), (19/20)(1/60)/57)` at `AC` and `CA`, and `((19/20)^2/2, (1/60)^2/57)` at `CC`; `L/(alpha + beta(L-2))` is monotone in `L`, so it is at most `max(3/(alpha + beta), 1/beta)` for `L >= 3`. The four maxima sum to `Sigma`. Finally `D_B <= KL/2 <= chi^2/2` (as in Theorem P(3) of [cross-length-near-twin-506.md](cross-length-near-twin-506.md)). For `a = 1` (`b = 2`) the same bound holds. (4) `D_B <= U/lcm^2 = U/(a^2 b^2 L^2)` and `kappa L/B^3 = kappa/(b^3 L^2)`. ∎

[numerical] The true gain is far below `U` for small `L`: exact read laws give `Gamma = 2.47, 4.84, 10.1` at `L = 3`, `a = 2, 8, 32`, and `4.64, 9.10, 18.6` at `L = 6` ([F]). The bound is uniform in `L` because, for long reads, a read from the junction windows is masked by the many windows with one `C` in the middle; the slow growth in `a` at small `L` is the regime before that masking sets in. [numerical, audit; repair R-NR-3] `U` is valid but loose by about 57x: the exact structural `chi^2 lcm^2/2` grows with `L` and levels off near `1.41 x 10^3` (72 at `L = 3`, 563 at `L = 1000`, 1392 at `L = 10^5`, 1412 at `L = 10^6`), and `Gamma <= 281` on the audited grid `L <= 3000`. (In Proposition E's proof `beta` denotes a bracket constant, not the background spread of the previous note.)

So route (2) gives exactly the requested kind of pair (equal `(L-1)`-window laws, both quotients unbounded, a genuine near-twin, `N = 1`, every shift-aggregated contest useless) for **every** read length, and it is harmless twice over: its gain is bounded by an absolute constant, and its lengths share the factor `L`.

## 5. Consequences for the known families (scope repair R-UN-8 of the previous audit)

**Corollary F'.** [proved]

* *Theorem P pairs, any two members.* `S_k`, `S_{k+j}` have lengths `kp`, `(k+j)p` with `p = 2^r >= L`, so `g0 >= p >= L` and (R2) fails (Corollary N1's computation): every such pair is resolved by Theorem 5(3)(b), for every `L`, adjacent or not.
* *One-`C` pairs, any two lengths.* For `S = A^{h-1}C`, `g = A^{h'-1}C` with `L + 1 <= h < h'`, the first differing level is 1, `J` is a singleton, and the menu's `f_* = ((h'-h)/g0)(e_C - e_A)` (a multiple of `e_C - e_A`; the exponent `e(f)` is scale-invariant) has `<e_C - e_A, D_J> = 2(h' - h)/(h h') >= 2/lcm`, `Var(W) <= 1` (`#C` in a window is 0 or 1), `E f(Y)^2 <= 1`, `R = 2L` and `lcm >= h' >= L + 2`, so `e >= 4 lambda^2 L^2/(lcm^2 (8L + 8 + (16/3) lambda L)) >= 0.205 L/lcm^2`; under the promise `n_2 e >= 0.1 C c_B t - 1 >> 2.08 t`. So all one-`C` pairs are resolved for every `L`.

*Proof.* As stated; the one-`C` exponent is Lemma 3.3 with `nu = L`, `m = c = 1`, using that `Delta^2/(x + y Delta)` increases in `Delta`; `lcm <= B^2` gives the promise step as in Proposition F. ∎

This replaces the auditor's sketch (judgement) for the non-adjacent pairs by a proof. Theorem 5(2) for a truth in these families still needs all of its near-twins resolved, and the full set of near-twins of such a truth is not known (only that each lies outside or inside the residual according to Theorem R).

*Remark (repair R-NR-4).* More generally, any two Theorem P words, with any de Bruijn background `u` and any orders `r, r'` with `2^r, 2^{r'} >= L`, have `g0 >= min(p, p') >= L`, so every such pair fails (R2) and is resolved by Theorem 5(3)(b). [proved, same argument]

## 6. Verifier

[verify_506_near_twin_residual.py](verify_506_near_twin_residual.py) (standard library, `python3 -I`, about 6 s) prints `OK: 672300 checks passed`:

* **[A]** Lemma MH on all primitive necklaces over `AC` (length `<= 14`), `ACG` (`<= 8`), `ACGT` (`<= 6`), every level up to the length.
* **[B]** Lemma K on 102373 pairs (411 tight with `k = g0 >= 2`).
* **[C]** Lemma GJ: the greedy `J` has minimum `L - k + 1` and maximum `L` on 55355 (pair, `L`) cases.
* **[D]** Lemma DV on the same cases (both sides), and the count of `a`-aligned windows at most `g0`.
* **[E]** Proposition E(1)–(2) for `3 <= L <= 8`, `1 <= a <= 12`: membership by the BEST criterion (integer Bareiss determinant), brute-force fibres on six small instances, the `(L-1)`-spectrum, `lcm D`, `g0 = L`, `L lcm^2/B^4 <= 1/L`, `k = L`, `J = {1, L}`.
* **[F]** Proposition E(3): the brackets' lower bounds and the sup over `L` in exact arithmetic; the exact `chi^2` (all `4^L` reads, `Fraction`) against the bound on six instances; `D_B <= chi^2/2` and `Gamma <= U` in floating point on twelve instances (the table of §4).
* **[G]** `U < G0`, `U < 81000`, the near-twin threshold `a0` with a rigorous lower bound on `kappa`, the one-`C` constant `0.205` of Corollary F', and Theorem R's arithmetic (`L/N < 1 + 2 x 10^-9`, quotients `> 5.5 x 10^8`).
* **[H]** all cross-length class pairs over `AC` up to length 12 with equal `(L-1)`-laws and different `L`-laws at `L = 3, 4, 5` (70 pairs): `g0 >= L`, greedy `J = {1, L}`; the family's pairs appear among them.

Mutation checks: `python3 -I verify_506_near_twin_residual.py --mutate` asserts the false strengthening `k <= g0 - 1` of Lemma K and fails 61231 checks (first `AC`/`AAC`; repair R-NR-7), exit status 1. [G]'s residual arithmetic is a sanity check only (repair R-NR-7). Built in: the bound `aligned <= g0 - 1` fails on 14318 cases, the claim "`J` lies in the last `k - 1` positions" fails on every case, a `chi^2` bound 50 times smaller fails, and a mis-stated spectrum `(a+1) 1` is detected. Not covered: Theorem R's use of Corollary A and Theorem 5 (imported, audited), Corollary F' beyond the arithmetic, and Proposition E(3)–(4) for large `L` and `a` except through the exact constant.

## Ledger

**Question:** decide or narrow the residual class (R1)–(R3) of `TOUR5_B` (cross-length near-twins with gain above `G0`, `L lcm^2/B^4 > 5.5 x 10^8`, and every menu score failing): (1) a structure lemma giving a defect-only contrast with bounded spread, or (2) an explicit `N = 1` near-twin (equal `(L-1)`-window laws, large length quotients) with gain above `G0`.

**Result:** (a) **Lemma GCD + Lemma K (Theorem R):** (R2) forces `gcd(|S|, |g|) < sqrt(L/5.5 x 10^8)`, and any two primitive circular words whose window laws agree at level `j` have `gcd` of lengths at least `j + 1` (Morse–Hedlund), so a residual pair's laws already differ at a level `k <= gcd < sqrt(L/5.5 x 10^8)`; Lemma J's greedy set then lies in the last `k` positions, `N > L(1 - 2 x 10^-9)`, and the residual reduces to spread: `beta(f_*) > 2.09 x 10^7 gcd^2` and every product contrast failing. Also: both length quotients exceed `5.5 x 10^8`, `D != 0` on all but `gcd` of the distinct windows (Lemma DV). (b) **Route (2) is closed:** equal `(L-1)`-laws force `gcd >= L`, so such pairs never satisfy (R2) (Corollary N1); the explicit family `A^a (A^{L-2}C)^a` vs `A^{a+1}(A^{L-2}C)^{a+1}` (Proposition E) is in `C_506(L)` for every `L >= 3`, a near-twin for `a >= 2.55 x 10^13`, with unbounded quotients and `N = 1`, but its gain is at most `8.07 x 10^4 < G0` for every `L`. (c) All Theorem P pairs and all one-`C` pairs (non-adjacent included) are resolved for every `L` (Corollary F'). Whether the residual is empty is **open**; it is now: near-twins with tiny common length divisor, short first difference, spread `beta(f_*) > 2.09 x 10^7 gcd^2` for the main score, and every other menu score failing (for product contrasts a matching spread bound is an audit sketch at `gcd = 1` only; repair R-NR-1).

**Epistemic class:** proved in this note (Lemmas GCD, MH, K, GJ, DV, Theorem R, Corollaries N1 and F', Proposition E) from the audited Lemmas D, J, S, Corollary A and Theorem 5 of the cited notes, the BEST-free Eulerian argument of Theorem P, and the Morse–Hedlund argument (proved inline); the gain table is numerical; the two-region estimate of §3 is judgement. Independently audited (PASS with repairs R-NR-1..8; audit checker `OK: 6286745`). Not Lean-checked.

**Evidence:** the proofs above; the verifier (672300 checks: exhaustive small-word checks of Lemmas MH, K, GJ, DV; exact `Fraction` chi-square for Proposition E; rational constants) with its `--mutate` mode and built-in mutations.

**Failed approaches:** looking for residual members among equal-`(L-1)`-law pairs (impossible by Lemma K; the explicit family has bounded gain); a crude chi-square bound for Proposition E using only the four junction-type windows (gives `Gamma <= O(bL)` and cannot prove near-twin-ness; the one-`C`-middle windows are needed for masking); a "background plus defects with `D = 0` background" structure in the residual (Lemma DV: there the background with `D = 0` has at most `gcd` distinct windows, so a defect-only contrast must come from mass, not from the support of `D`).

**Recommended next packet:** (a) done: audited, repairs R-NR-1..8 applied. (b) Close the spread case: either prove, for pairs with `gcd < sqrt(L/5.5 x 10^8)` and first difference at level `k <= gcd`, the `Phi`-kept inequality `(1 + beta(f_*)) Gamma <= c_m N Phi(f_*)` (§3, corrected), or enlarge the menu with scores that remove background drift: the marginal contest with its exact `D_B((q_S)_J, (q_g)_J)` instead of the floor `(98/225)/lcm^2` (raises Theorem G's threshold to the true gain over the best marginal), threshold or stratified functions of the aggregated count (bounded variance by construction; per-pair precomputation `O(B L^2) <= O(B^3)` fits Guard M), and control variates built from level-`(k-1)` patterns, whose means agree under both truths. (c) For `L < 2.2 x 10^9` the residual has `gcd = 1` and `k = 1` (different letter compositions): a first concrete target is to show that single-letter contrasts with spread above `2.1 x 10^7` are incompatible with near-twin-ness, or to build a two-region near-twin that is not.

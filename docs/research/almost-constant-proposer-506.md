# Marker–relay proposer for almost-constant truths in the near-full band `L < h < 2L`, and what blocks `h = L` (#506, exactly `epsilon = 1/20`)

Status: research note; independently audited (PASS with repairs R-AC-1..R-AC-11, see [almost-constant-proposer-506-review.md](almost-constant-proposer-506-review.md)); repairs applied; not Lean-checked. 2026-12-24, written against `origin/optimal-noisy` at `6c9c1931` (read-only clone, depth 80), [list-completeness-map-506.md](list-completeness-map-506.md) (the map; audited, merged, with its LC-K audit [lc-k-family-size-506-review.md](lc-k-family-size-506-review.md)) and [near-repeat-bootstrap-506.md](near-repeat-bootstrap-506.md) (the bootstrap note; audited, merged). It takes the bootstrap note's recommended next packet: near-constant truths in the band (`p = h` of its Proposition ST). It proves one new raw-complete `O(nL)` family of three branches, `MR_0`, `MR_1`, `MR_2` (Theorem MR), a small `h = L` branch `ONEDEF0` (Proposition D1-0), and a budget obstruction for the count route at `h = L` (Proposition CB0). No leaf label is changed, no merged note is edited, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]. [proved] means proved here, or composed here from cited results at their stated scope. Links are relative to `docs/research/`.

## Plain-words summary

The target is a true genome that is almost one letter repeated, say `AAAA...A` with a few other letters (the "defects") placed here and there. It is a little longer than a read: between one and two read lengths.

Three things make this case special.

1. **Single reads cannot be placed.** Every read is mostly `A`. About one letter in twenty is wrong, so a read of length 1000 shows about 50 false non-`A` letters. Next to them sit only the few true defects that fall inside it. So nobody can tell, from one read, where on the genome it came from.
2. **Counting pairs is not enough.** The bootstrap note gives two genomes of length 40 whose reads have exactly the same statistics for every single column and every pair of columns. A simpler example: any genome and its mirror image (read backwards) look the same to every pair count when all defects are the same letter.
3. **There are very many reads.** When the genome is longer than a read, the yardstick already guarantees more than `L^3` reads (times a constant). So every pattern can be counted very precisely.

The new method uses the third point to beat the first two. It never places a read. It counts patterns instead.

* **Count patterns, not reads.** A "pattern" is a few letters at fixed distances, for example "`C`, then `C` one place later". Each read contributes one number for each pattern, read off fixed columns. That number averages exactly to (number of places the pattern occurs in the genome) / (genome length). With enough reads the counts become exact integers.
* **Find a landmark.** Look for a pattern that occurs exactly once in the genome: a defect letter that occurs once, or a pair or a few defects at a distance that occurs once. Call it the anchor.
* **Read the genome off the landmark.** For each position near the anchor and each letter, count "anchor plus this letter at this distance". The count is 1 if the genome has that letter there and 0 otherwise. This spells out the genome around the anchor, one position at a time, without placing any single read. Counting three or more points at once is what separates the look-alike genomes of point 2.
* **Relay, then close.** When the genome is close to twice the read length, some positions are too far from the anchor to be counted with it. Then other landmarks in the part already known take over (relays). Two last checks finish the job. If the known part already holds all the defects, the rest is all `A`. Otherwise a small system of equations from the pair counts fixes the last few positions.
* **The genome length.** The length is found from how often the anchor is seen: once per genome length.

What is proved:

* the method is raw-complete in `O(nL)` time on an explicit class of genomes, with read constant `5 x 10^10`;
* that class contains every genome with a defect letter that occurs exactly once, and every primitive genome with exactly two defects;
* both look-alike genomes of the bootstrap note are in the class, and each is rebuilt exactly.

Computer checks: every genome with at most three defects is in the class, checked exhaustively for read lengths 6 to 12 with one defect letter and for read length 8 with two defect letters. All 87 sparse random tests at read lengths 40 and 100 are in the class; the 8 dense ones closed from every marker sampled (4 each).

What stays open:

* some genomes with four or more defects that come in mirror pairs. The smallest seen have length 13 at read length 7, and the same shape (defects at `0, d, 2d, 4d`) gives such genomes at every read length checked, up to 24;
* the very dense end of the almost-constant range, where only the 3- to 6-point landmarks can work. That works in the random tests, but it is not proved to exist in general;
* the case where the genome is exactly one read long. There, only `O(L log L)` reads are guaranteed. That pays for counting a few patterns averaged over their positions in each read, but not for the one-position-per-read counts of all pairs used here. A genome with a single defect is easy there (Proposition D1-0). Two or more defects below the existing separation scale stay open.

## 0. Conventions

As in the map §0 and the bootstrap note §0:

* `L >= 2`; a truth `S` is a circular word of length `h = |S|`; `u >= 3` is the confidence exponent.
* Channel: `K(a|a) = 19/20`, `K(b|a) = 1/60`, `lambda = 14/15`.
* Raw completeness (B1)–(B4) is as in the map §0 ([tournament-composition-506.md](tournament-composition-506.md) §1 with repair R-TC-8; [length-ordered-tournament-506.md](length-ordered-tournament-506.md) §6).
* `c_B >= 1/52500` is the `X5(2)` constant ([composition3-promise-506.md](composition3-promise-506.md) §X5).

New notation:

* **Majority letter, defects.** `a` is the letter with the strictly largest count, if there is one. A *defect* is a position whose letter is not `a`. Let `P` be the set of defect positions and `f = |P|`. The truth is *almost constant* in the sense of the bootstrap note's ST(3) when `f < 4 kappa` (`kappa = 2 tau_N(L)` there). Nothing below needs that bound; it is used only to describe regimes.
* **Patterns.** A *pattern* is a list `Q = ((d_1, w_1), ..., (d_r, w_r))` of `r` distinct column offsets `0 = d_1 < ... < d_r <= L - 1` with letters. Its *span* is `d_r`. Its *count* `c(Q) = #{x in Z_h : S[x + d_i] = w_i for all i}` counts cyclic occurrences. A pattern with `c(Q) = 1` is a *marker*.
* **Fitting a window.** A set `T` of residues mod `h` *fits a window* if some window of `L` consecutive positions contains it. This holds iff its largest cyclic gap is at least `h - L + 1`. Any two residues fit, because `h < 2L` [proved]. `reach(T)` is the set of residues `e` such that `T ∪ {e}` fits.
* **Inverse channel.** `M(w, y) = 59/56` if `y = w` and `-1/56` otherwise. For a read `Y`, `X_Q(Y) = prod_i M(w_i, Y[d_i])`, so one placement (columns `d_i`) per read.
* **Constants.** `rho = 3307/3136`, `R_r = (59/56)^r`, `s_max = floor(9L/10)`.

## 1. Reads and exact pattern statistics (items (i) and (ii))

**Lemma R (read budget).** [proved, from `X5(1)`, `X5(2)`] Let `L < h < 2L` and `n >= c N*(B, L, 2^-u)` for some `B >= h`. Then `n >= c c_B h^4 u/L > c c_B L^3 u`. The scale `h^4/L` is attained: two one-`C` circles of adjacent lengths need `(ln 2/(684 v_5)) B^4 t/L` reads ([gap-elimination-markers-506.md](gap-elimination-markers-506.md) §6, session-46 review). So no proposer can rely on more than a constant times `h^4 u/L` reads.

For almost-constant truths no better yardstick is needed. `N*` is a supremum over the whole class, and a proposer is held to `c N*` only. Item (i) therefore reduces to Lemma R [judgement: a per-truth bound on `N*` would only add reads].

**Lemma S (exact statistics).** [proved; verifier [A]]

* (a) `sum_y K(y|x) M(w, y) = [w = x]`.
* (b) `sum_y K(y|x) M(w, y)^2 = rho = 3307/3136` if `w = x`, and `59/3136` otherwise.
* (c) For a uniformly placed noisy read, `E X_Q = c(Q)/h`. Given the start `s`, `E[X_Q^2 | s] = rho^{m} (59/3136)^{r - m} <= rho^r`, where `m` is the number of matching columns. Also `|X_Q| <= R_r`.

*Proof.* (a), (b) are four-term sums. (c): given the start, the `r` columns are independent, so (a) gives `E[X_Q | s] = 1[Q occurs at s]`. Average over the `h` starts. ∎

So a non-majority letter at a defect is seen as itself with probability `19/20` and as each other letter with probability `1/60`. A majority position shows each non-majority letter with probability `1/60`. The inverse channel removes this bias exactly, column by column. The price is a variance factor at most `rho^r <= 1.376` for `r <= 6` patterns.

**Lemma V (placement averages).** [proved; verifier [B], exact enumeration on small words]

* (a) Let `Q` be a marker with `r` points and span `d`, `q = L - d`, and `Z = (1/q) sum_{j < q} X_{Q + j}`, where `Q + j` shifts all offsets by `j`. Then `E Z = 1/h` and `Var Z <= ((r^2 - r + 1) rho^r + 1/h)/q`.
* (b) Let `b` be a letter with count `f_b`, and `Z = (1/L) sum_{j < L} M(b, Y_j)`. Then `E Z = f_b/h` and `Var Z <= (rho + f_b^2/h)/L`.

*Proof.* (a) Given the start, two summands share a column only if their shift difference lies in `{d_i - d_k}`, a set of at most `r^2 - r + 1` values. Covariances are at most `rho^r` by Cauchy–Schwarz and Lemma S(c). So `Var(Z | s) <= (r^2 - r + 1) rho^r / q`. The conditional mean is `(1/q) #{j < q : Q occurs at s + j}`, which is in `{0, 1/q}` because the `q < h` positions are distinct and `Q` occurs once. Its second moment is `(1/q^2)(q/h)`. (b) The columns are independent given the start, which gives `rho/L`. The conditional mean is `cnt/L`, where `cnt` is the number of `b`s in the window, and `E cnt^2 <= f_b E cnt = L f_b^2/h`. ∎

**Lemma E (elimination with shared blocks).** [proved; it is §2 of [gap-elimination-markers-506.md](gap-elimination-markers-506.md), re-derived here] Take `K` arms, each with an unbiased statistic in `[-R, R]` from one read. Take a test that accepts exactly the good arms whenever the estimate is within `eps` of the mean, and suppose at least one good arm exists. Run rounds `i = 0, 1, ...` while at least 2 arms are active. Round `i` uses a fresh block of `m_i = ceil(2R^2/eps^2)(t + i + 8)` reads. Keep the passing arms, cut to the first `ceil(k/2)` of them in a fixed order. Then all good arms are lost with probability at most `6 * 2^{-t-7}`. The work is `sum_i ceil(K/2^i) m_i` statistic evaluations.

*Proof.* Hoeffding gives each fixed arm a wrong verdict with probability `p_i <= 2 e^{-(t+i+8)} <= 2^{-t-i-7}`. Fix the first good active arm. It fails with probability at most `p_i`. By Markov, at least `ceil(k/2)` bad arms pass with probability at most `2 p_i`. Outside both events a good arm is kept, even after cutting. Summing `3 p_i` over the rounds gives the bound. ∎

**What this gives in the band.** [proved arithmetic; verifier [D]] One placement per read costs `O(r)` per pattern. A block of `Theta(L^2 (u + log L))` reads therefore gives *exact* counts, with `h` known, for any fixed family of `O(L)` patterns, at `O(L)` work per read. The budget of Lemma R pays for a constant number of such blocks and for the certification of §3. **No pair of letters inside a read is ever enumerated**, which is item (iii).

## 2. The route checked first: placing reads (and why it is not used)

* [proved: Lemma A; its consequence for placement is judgement] **Single reads.** Two windows of an almost-constant truth differ in at most `2 f_W` columns, where `f_W` is the number of defects they contain. By Lemma A of the bootstrap note, every test that places one read between two windows that differ in `d` columns errs with probability at least `15^{-d}/2`. So some window pair cannot be told apart by any single read, with the needed reliability, whenever the windows of the truth differ in fewer than about `log_15(#reads)` columns. That covers every truth with `2f < log_15(#reads)`, hence the regimes `|P| = 1, 2` and "small".
* [proved, Lemma S] **Noise is the bulk.** A read shows about `(L - f_W)/20` noise letters that are not `a`. That is far above `f_W` unless `f_W > L/20`.
* [judgement] **Larger `f`.** For `f` of order `sqrt(L log L)`, placing reads by coincidence of non-`a` letters is possible statistically for rotation-separated defect sets. But it costs about `(L/20)^2` pair operations per read, and it fails on structured defect sets, such as near arithmetic progressions.
* **What replaces it.** A marker is a *statistical* alignment: its unique occurrence fixes a frame for all reads at once, without ever deciding where any single read lies.

The regimes, as the packet asked:

* `|P| = 1` [proved, C1]: a one-point marker, the defect letter. Its reach is everything.
* `|P| = 2` [proved, C2]: a one- or two-point marker.
* Small `|P|` [numerical, §5]: two-point markers. Relays and LIN handle the far side.
* `|P|` up to `4 kappa` (dense) [judgement, with the census of §5]: pairs stop being unique once `f^2` exceeds about `9h`. Three- to six-point *local* markers of short span take over (family `F`, §3).

## 3. The algorithm `MR_j` (item (iii))

Three branches `MR_0, MR_1, MR_2`. Branch `j` serves the sub-band

`band_j = {h : H_j < h <= (4/3) H_j} ∩ (L, 2L)`, where `H_j = (4/3)^j L`.

The three sub-bands cover `(L, 2L)`, since `(4/3)^3 > 2` [proved; verifier [C]].

The sub-band is needed for one test. The count-one test separates `1/h` from `2/h` only when `h` is known within a factor `4/3`. Without that, `1/h` at `h` near `L` overlaps `2/h` at `h` near `2L`.

Parameters (all computable from `L`, `u`, `j`):

* `eps_j = 1/(16 H_j)`, `delta_j = 1/(5 H_j^2)`, `H = 2L`, `beta = (u + 4) ln 2`, `J = 4`.
* Stage A: `K_A = 16L - 12` arms; `m_A = ceil(2 R_2^2 eps_j^{-2} (beta + ln(2 K_A)))`.
* Elimination family `F`: all patterns with `3 <= r <= 6` points, span at most `s_r`, and not all letters equal to `a`.
  * `s_3 = s_max`;
  * for `r >= 4`, `s_r` is the largest `s <= s_max` with `4^r C(s, r-1) <= 64 C(s_max, 2)`. At `L = 10^6`, `(s_4, s_5, s_6) = (8470, 884, 239)` [numerical, verifier [D]];
  * `|F| <= 4 * 64 C(s_max, 2)`.
* Elimination blocks: `m_i = ceil(2 R_6^2 eps_j^{-2})(u + i + 8)` for `i < ceil(log2 |F|)`.
* Certification: `g_C = ceil((u + 4)/2)` groups of `m_C = ceil(64 V delta_j^{-2})` reads each, with `V = max((31 rho^6 + 1/3)/(L - s_max), (rho + 16/3)/L)`.
* Close-out blocks: `2J + 1` blocks.
  * `E`-blocks: `m_E = ceil(2 R_7^2 (3H)^2 (beta + ln(6 H (2J+1))))`;
  * `T`-blocks: `m_T = ceil(2 R_3^2 (3H)^2 (beta + ln(2 H (2J+1))))`.
* Total: `N_j(L, u) = m_A + sum_i m_i + g_C m_C + (J+1) m_E + J m_T`. Logarithms are replaced by rational upper bounds, such as `ln x <= 0.6932 bitlen(x)`; this only enlarges the blocks.

Every block uses fresh reads. Every count query takes one placement per read. Its columns are fixed by translating the pattern's residues so that the largest cyclic gap comes last (fitting is checked first).

**Steps.**

0. **Guard.** If `n < N_j(L, u)`, output `A^L`.
1. **Stage A (one block).** Estimate:
   * `z_b` = mean of `M(b, Y_0)` for the 4 letters;
   * `z_{g,b,c}` = mean of `M(b, Y_0) M(c, Y_g)` for `1 <= g <= L - 1` and all 16 letter pairs.

   Let `a = argmax z_b`. An arm passes the **count-one test** `T_j` if `11/(16 H_j) <= z <= 5/(4 H_j)`.
2. **Stage B (anchor).** Order the passing one- and two-point arms that have at least one letter other than `a`:
   * one-point arms before two-point arms;
   * then fewer `a` letters first;
   * then smaller `g`;
   * then the letters, in the order `A < C < G < T`.

   Let `Q_0` be the first. For each `b != a` set `f^_b = round(z_b/z_{Q_0})`, and let `SMALL = {b != a : 1 <= f^_b <= 4}`. Let `Q_1` be the first passing arm with:
   * span at most `s_max` (*marker certification*), or
   * `SMALL` nonempty (*letter certification* with `b* = min SMALL`). If both apply, use marker certification.

   If no such arm exists, run Lemma E on `F` with the test `T_j` and let `Q_1` be the arm it returns (marker certification); if it returns none, output `A^L`.
3. **Stage C (length).** For each of the `g_C` groups:
   * marker certification: `Z = (1/q) sum_{j < q} X_{Q_1 + j}` with `q = L - span(Q_1)`; the group's value is `round(1/Zbar)`;
   * letter certification: `Z = (1/L) sum_j M(b*, Y_j)`; the group's value is `round(f^_{b*}/Zbar)`.

   `h^` is a value that more than `g_C/2` groups agree on. If there is none, or `h^` is not in `band_j`, output `A^L`.
4. **Stage D (exact counts).** Set `f_b = round(h^ z_b)` for `b != a`, `f_a = h^ - sum_{b != a} f_b`, and `N(g, b, c) = round(h^ z_{g,b,c})`.
5. **Stage E (reveal).** Work in positions relative to the occurrence of `Q_1`. On one `E`-block, for every `e in reach(Q_1)` outside `Q_1` and every `b != a`, query `c(Q_1 ∪ {(e, b)})`. Set the letter at `e` to `b` if exactly one `b` gives 1, and to `a` otherwise.
6. **Stage F (relays, at most `J` rounds).** Let `A` be the known set and `U` the rest. Stop if `U` is empty. Also stop when *count closure* holds: for every `b != a`, the number of `b`s in `A` equals `f_b`; then set `U` to `a`. Otherwise:
   * (i) *Candidates*, all in the known part:
     * one-point patterns `b`, when all `f_b` copies of `b` are in `A`;
     * two-point patterns (a defect `p in A`, any `q in A`, with their letters);
     * three-point patterns made of three consecutive defects of `A` that fit a window.

     Their counts come from Stage D for one and two points, and from one `T`-block for triples.
   * (ii) A candidate `R` is *usable* if `c(R)` equals the number of its occurrences that lie entirely inside `A`.
   * (iii) For each `e in U` in increasing order, take the first usable `R` and occurrence `x` such that `R + x` together with `e` fits a window, and every other occurrence lands at a known position when shifted by `e - x`. Query `c(R ∪ {(e - x, b)})` for `b != a` on one `E`-block, and subtract the known landings. The letter at `e` is the `b` whose remainder is 1, and `a` if there is none.
   * (iv) If no `e` was revealed, leave the loop.
7. **Stage G (close).** If positions remain unknown and count closure fails, run **LIN** (below). If it fails, output `A^L`. Otherwise output the word of length `h^`.

**LIN** (deterministic; no reads).

* Unknowns: `z_{u,b} in {0, 1}` for `u in U` and each letter `b != a` with missing count `m_b = f_b - #b(A) > 0`.
* Equations:
  * `sum_u z_{u,b} = m_b`;
  * for every `g in G` and every pair of non-`a` letters `(b, c)`: `N(g, b, c)` minus the known pairs equals the number of crossing pairs. These are the `u in U` with `S[u - g] = b` known, counted with `z_{u,c}`, plus the `u in U` with `S[u + g] = c` known, counted with `z_{u,b}`.
* `G = [1, L-1]` if `sum m_b <= 1`, and `G = {g : (U + g) ∩ U = ∅}` otherwise. So no pair with both ends in `U` is ever needed [proved].
* Solution:
  * fix variables by *zero forcing* (a row with zero right side forces its variables to 0) and *one forcing* (a right side equal to the sum of the row's coefficients forces all its variables to 1), until nothing changes;
  * solve the rest by Gauss–Jordan modulo `p = 2^61 - 1`, requiring full rank;
  * accept only a 0/1 solution, with at most one letter per position, that satisfies every equation exactly over the integers.

**The exact procedure.** Run the same steps with every estimate replaced by the exact count and `h^ = h`. For Lemma E, use "every marker of `F`" in place of "the arm it returns". This defines a deterministic, polynomial-time procedure `CLOSE(S, Q)` and the anchor rule `B(S)`.

## 4. Theorem MR

**Home class.** `H_MR(L)` is the set of circular words `S` with `L < |S| < 2L` such that:

* (H1) `S` has a letter `a` of strictly largest count (§0);
* (H2) the exact anchor rule `B(S)` gives `Q_1`, and `CLOSE(S, Q_1)` returns `S` (as a rotation); or `B(S)` gives nothing, `F` contains at least one marker of `S`, and `CLOSE(S, Q)` returns `S` for **every** marker `Q in F`.

`H_MR,j(L) = H_MR(L) ∩ {|S| in band_j}`.

**Theorem MR.** [proved; constants: verifier [C], [D]] For `j = 0, 1, 2`, the branch `MR_j` satisfies (B1) and (B3): it runs in worst-case `O(nL)` word-RAM work on every input. For every `L >= 2`, `S in H_MR,j(L)`, `u >= 3` and `n >= N_j(L, u)`, it outputs a rotation of `S` with probability at least `1 - 2^{-u-2}`. Also `N_j(L, u) <= c_MR c_B H_j^4 u/L` with `c_MR = 5 x 10^10` for every `L >= 2` and `u >= 3`. So `MR_j` is raw-complete on `H_MR,j(L)` with `c_q = 5 x 10^10`. The three branches together list `H_MR(L)`.

*Proof.* Four good events, each failing with probability at most `2^{-u-4}`.

* (G_A) *Stage A.* All `K_A` Stage-A estimates are within `eps_j` of their means.
  * Each statistic lies in `[-R_2, R_2]`. Hoeffding and a union bound over the `K_A` arms give failure at most `2 K_A exp(-m_A eps_j^2/(2 R_2^2)) <= 2^{-u-4}`.
  * On (G_A) and for `h in band_j` [proved: after multiplying by `H_j` each inequality involves only `H_j/h in [3/4, 1)`, so it is scale-free; verifier [C] checks them exactly for every `h` of every sub-band at `L = 2..119` and `L in {199, 200, 333, 400}`]:
    * the test `T_j` passes exactly the arms of count 1. Count-1 arms satisfy `1/h ± eps_j ⊂ [11/(16 H_j), 5/(4 H_j)]`, count `>= 2` arms have `2/h - eps_j > 5/(4 H_j)`, and count-0 arms have `eps_j < 11/(16 H_j)`;
    * `a` is the true majority letter, because the gap of at least `1/h` exceeds `2 eps_j`;
    * `h eps_j <= 1/12`. So the ratio `z_b/z_{Q_0}` rounds to `f_b` whenever `f_b <= 4`, and to at least 5 otherwise. `SMALL` is therefore exact.
  * So Stage B makes the exact rule's choice.
* (G_B) *Elimination.* When it runs, it keeps a marker of `F`. Lemma E applies with `R = R_6`, `t = u`: failure at most `6 * 2^{-u-7} < 2^{-u-4}`.
* (G_C) *Certification.*
  * By Lemma V and `q >= L - s_max >= L/10`, each group's `Zbar` is within `delta_j` of its mean except with probability at most `Var/(m_C delta_j^2) <= 1/64` (Chebyshev).
  * Within `delta_j`, the rounding is exact. With mean `f/h` (`f = 1` for a marker, `f = f_{b*} <= 4` known for a letter), `|f/Zbar - h| <= h^2 delta_j/(f - h delta_j) < 1/2`, because `delta_j(2h^2 + h) < 1` on `band_j`.
  * Fewer than `g_C/2` groups fail except with probability at most `2^{g_C} (1/64)^{g_C/2} = 2^{-2 g_C} <= 2^{-u-4}`.
  * So `h^ = h`. Then `h eps_j <= 1/12 < 1/2` makes every Stage D count exact.
* (G_E) *Close-out.* Every query answered on an `E`- or `T`-block is within `1/(3H) < 1/(2h)` of its mean, so `round(h z)` is the exact count.
  * Each block's query set is fixed before the block is drawn. An `E`-block has at most `3H` queries of at most 7 points; a `T`-block has at most `H` triples.
  * Hoeffding with `R_7` (respectively `R_3`) and a union bound over the queries and the `2J + 1` blocks gives at most `2^{-u-4}`.

**Correctness on the good events.** On (G_A)–(G_E), every decision of `MR_j` equals the exact procedure's.

* *Reveal.* `Q_1` is a marker, so `Q_1 ∪ {(e, b)}` occurs at most once, at the occurrence of `Q_1`. Its count is `1[S[e] = b]`.
* *Relays.* A usable `R` has all its occurrences inside `A`. The extension count is the sum of the letter indicators at the landing positions, and all of them except `e` are known.
* *Count closure* is exact.
* *LIN.* Its equations hold for `S`, because no counted pair has both ends in `U` (choice of `G`). Zero and one forcing are valid deductions for 0/1 unknowns with nonnegative coefficients. Full rank modulo `p` makes the 0/1 solution unique among integer vectors, and the exact check confirms it.

The choice of `Q_1` (rule B, or any marker of `F`) is covered by (H2). So the output is a rotation of `S`. The failure probability is at most `4 * 2^{-u-4} = 2^{-u-2}`.

**Read budget.** [proved; verifier [D]]

* *Small `L`.* Exhaustively for `L = 2..20000` and `j = 0, 1, 2` at `u = 3`, `N_j(L, u) L/(c_B H_j^4 u) <= 4.8524 x 10^10`. The maximum is at `L = 10`, `j = 0`. For `u > 3` no term, divided by `u`, exceeds its value at `u = 3`. The blocks `m_A`, `m_E` and `m_T` have the form `ceil(alpha u + gamma)` with `gamma >= 3`, and `ceil(alpha u + gamma)/u <= alpha + (gamma + 1)/u <= alpha + gamma/3` for `u >= 4`. The elimination blocks are multiples of `u + i + 8`. And `ceil((u+4)/2)/u <= 4/3`, with equality only at `u = 3` [proved; audit checker [D] checks it term by term].
* *Every `L > 20000`, every `u >= 3`.* The certification term is `ceil((u+4)/2) m_C` with `m_C <= 64 * 25 * 10 (31 rho^6 + 1/3) H_j^4/L + 1`, using `L - s_max >= L/10` and `V <= 10 (31 rho^6 + 1/3)/L`. Since `ceil((u+4)/2)/u <= 4/3`, its ratio is below `4.8119 x 10^10`. Every other term, divided by `c_B H_j^4 u/L`, is bounded by an explicit majorant of the form `A (ln L + B)^2/L`, using `H_j >= L`, `(u + k)/u <= 1 + k/3` and `log2 |F| + 1 <= 2 log2 L + 9`. The majorants decrease on `L >= 20000` and sum to less than `2.5 x 10^6` at `L = 20000`. So the total stays below `5 x 10^10`.

Since `h > H_j`, Lemma R gives `n >= c_MR N* >= c_MR c_B h^4 u/L > N_j(L, u)`. The certification term dominates: about `9.2 x 10^5 H_j^4 u/L` reads at `u = 3`.

**Work (B3).** [proved; ratio: verifier [D]]

* Statistic evaluations:
  * Stage A: `2 K_A` per read;
  * elimination: `sum_i ceil(|F|/2^i) m_i * 6`;
  * certification: `<= 6L` per read;
  * close-out: `<= 7 * 3H` per read.

  The total is at most `12 N_j L` for every `L >= 2` and `u >= 3` [numerical: largest found `11.703`, at `L = 143`, `u = 4`; exhaustive for `L <= 20000`, `u = 3..8`, a grid to `10^15` for `u <= 200` (audit checker [W]), and the leading term `6 + 0.8661 max_u (2u + 18)/ceil((u+4)/2) = 11.634` as `L -> infinity`].
* The deterministic parts cost `O(L^4)` word operations on every input:
  * relay candidates and their occurrences: at most `h^2` candidates and `O(f^2 h^2)` landing checks per round;
  * LIN: `O(L)` unknowns and equations, solved modulo `p`;
  * the occurrence tests.
* Each relay round makes at most `h^3 + h^2` landing checks per unknown position, so the deterministic parts cost at most `K L^4 + O(L^3)` word operations for an absolute `K` (a direct count gives `K <= 70`). Under the guard, `n >= N_j >= g_C m_C >= 5 x 10^5 L^3` for every `L >= 2`, so they cost at most `1.4 x 10^-4 nL`. This is `O(nL)`, not `o(nL)`, at the minimal budget.
* Every loop is bounded by `L`, `H` or `|F|` on every input, including inputs outside the promise. The guard and the sub-band check on `h^` are unconditional. Indices and counters fit in `O(1)` words. ∎

## 5. What the home class contains (items (v) and the regimes)

**Proposition H (the home class lies in the promise class).** [proved] `H_MR(L) ⊆ C_506(L)`.

*Proof.* If `S = v^k` with `k >= 2`, every count is a multiple of `k`, so there is no marker and (H2) fails. So `S` is primitive.

Let `S'` have the same multiset of `L`-windows. Then `|S'| = |S|` and all pattern counts agree, since patterns fit inside `L` columns. Run the exact procedure on `S'`.

* Every decision depends only on counts, `h`, and letters already revealed. It makes the same choices as for `S`.
* Each inference is valid for `S'` too: a marker of `S` is a marker of `S'`, and each revealed letter is the letter of `S'` at that relative position.
* LIN's solution is unique and the true filling of `S'` satisfies its equations.

So `S'` equals the output, which is a rotation of `S`. The fibre is a singleton. ∎

**Proposition C1 (a singleton defect letter).** [proved; verifier [F]] If `S` has a letter `a` of strictly largest count (§0), `L < |S| < 2L`, and some letter `b != a` occurs exactly once, then `S in H_MR(L)`, with no relay round.

*Proof.* One-point arms come first in rule B. The first count-one letter has span 0 and so gets marker certification. Its reach is `Z_h`, because two points always fit. Stage E reveals every position. ∎

In particular every `a^{h-1} c` with `L < h < 2L` is in `H_MR` [proved]. Within the band, `MR` therefore subsumes `ONEDEF` (map Proposition D1), which remains needed for `h >= 2L`.

**Proposition C2 (two defects).** [proved; verifier [F], all letters at `L = 4..12` and binary at `L = 20`] Every primitive `S` with `f = 2`, `5 <= |S|` and `L < |S| < 2L` is in `H_MR(L)`.

*Proof.* If the two defect letters differ, apply C1. Otherwise both are `b`, at cyclic distance `delta` with `1 <= delta < h/2`; `delta != h/2` because `S` is primitive.

* No one-point arm has count 1.
* The two-point defect arms `(b at 0, b at g)` have count `[g = delta] + [g = h - delta]`. The first count-one arm in the order is `g = delta`, and `SMALL ∋ b` because `f_b = 2`.
* So `Q_1 = (b, b at delta)`. It gets marker certification if `delta <= s_max`, and letter certification otherwise.

  The letter case does occur. It gives one binary word at `L = 20`, `h = 39`, `delta = 19 > 18 = s_max`, and, with three possible defect letters, three words each at `L = 11`, `h = 21`, `delta = 10` and at `L = 12`, `h = 23`, `delta = 11`: seven in all, verifier [F].
* After Stage E both `b`s are known and count closure fills the rest with `a`. ∎

**Proposition C3 and the exhaustive census.** [numerical; verifier [E]]

* Exhaustive, over all rotation classes with `2f < h`:
  * binary defects, `L = 6..10`, `f <= 4`;
  * binary defects, `L = 11, 12`, `f <= 3`;
  * two defect letters, `L = 8`, `f <= 3`.

  These are 5172 members of `C_506(L)`.
* Every member with `f <= 3` is in `H_MR(L)`.
* No non-member is in `H_MR(L)`, in agreement with Proposition H.
* Of the binary `f = 4` members (`L = 6..10`), six are outside `H_MR`. They form three mirror pairs:
  * `L = 7`, `h = 13`: `aaaaBaBaBaaaB` and its mirror;
  * `L = 8`, `h = 14`: `aaaaaBaBaBaaaB` and its mirror;
  * `L = 10`, `h = 19`: `aaaaaaBaaBaaBaaaaaB` and its mirror.

  Each is an arithmetic run of three `B`s plus one far `B`.
* Relay rounds are rarely needed. Of the 5166 members in the class, 4888 close in Stage E, by count closure or by LIN with no relay round, 249 start one relay round, and 29 start two. A round is counted when it starts, including a last round that finds nothing and passes to LIN.

**Why mirror pairs.** [proved] For a word whose defects all carry one letter, `N_g(b, b)` of the mirror word `x -> S[-x]` equals that of `S`. So every mirror pair is homometric for pair counts, like the pair of Proposition HOM. LIN uses only pair counts and cannot split them. Anchored counts with three or more points (Stage E, relays) can, but only where the needed points fit one window together with a usable anchor. In the six residual words, the runs end with no usable relay reaching the far defect and LIN rank-deficient [numerical, from the runs].

**The homometric pair of Proposition HOM.** [proved, exact; verifier [G]] Take `L = 30`, `h = 40`, `S1 = A^40` with `C` at `{0,1,4,10,12,17}`, and `S2` with `C` at `{0,1,8,11,13,17}`.

* Both are in `C_506(30)` and in `H_MR(30)`.
* Both anchor on the pair `(C at 0, C at 1)`, whose reach is everything.
* The anchored three-point count `(C at 0, C at 1, C at 4)` is 1 for `S1` and 0 for `S2`.
* Each word is rebuilt exactly.

So, answering item (v): both members are in the promise class, and each is listed by its own branch run with no ambiguity. Each `MR_j` outputs one word, so the list grows by three candidates. There is no homometric list to resolve, because the count of a pattern containing a marker is never homometric. (`L = 30 < 400` is also covered by `SHORT`; the pair matters as a mechanism.)

**Random census.** [numerical; verifier [I], seeds fixed] All 87 sparse members drawn are in `H_MR`. For the 8 dense members, closure succeeded from 4 sampled markers of `F` each. A dense word has thousands of markers in `F` (audit checker [M] counts 2894 for one), so their membership is not established:

* `L = 40`, binary, `f in {2, 3, 4, 6, 8, 12}`, 12 words each;
* `L = 100`, `f in {10, 20, 40, 60}`, 4 each;
* `L = 100`, `h >= 185`, `f in {5, 15}`, 4 each.

At `f = 40, 60` (`f^2 > 9h`) no two-point anchor exists, and the 3- to 6-point family `F` was used. There (H2) was checked on 4 random markers per word, not on all of them. In earlier exploratory runs one `f = 40`, `h = 198` word failed closure from some `F` marker [numerical]. Dense words are therefore not uniformly in the class.

**The dense top of the almost-constant range.** [judgement] At `L = 10^6`, `f` near `8 tau_N = 55672` and `h = 1.5 x 10^6`, the defect density is about `0.037`.

* A fixed two-point defect pattern occurs about `f^2/h`, roughly 2000, times, so pairs are never markers.
* Triples occur about `f^3/h^2`, roughly 77, times, so triples are rarely markers.
* Five-point patterns inside the span `s_5 = 884` occur about `h (f/h)^5`, roughly 0.1, times. Patterns that occur are mostly markers, and a span of 884 holds about 33 defects. So `F` should contain markers. Whether closure succeeds from every one of them is not proved.

## 6. The `h = L` analogue

**Proposition D1-0 (`ONEDEF0`).** [proved; constants: verifier [J]] At `h = L >= 3`:

* **Algorithm.** Let `m0 = ceil(2(19L/400 + L lambda/6)(2/lambda)^2 (u + 3) ln 2)`. If `n < m0`, output `A^L`. Otherwise count the letters `T_x` over the first `m0` reads. Let `a = argmax T_x`, and let `c` be the argmax of `T_x` over `x != a`. Output `a^{L-1} c`.
* **Claim.** `ONEDEF0` is raw-complete on `{a^{L-1} c : a != c}` with `c_q = 10^9`.

*Proof.* Every read is a noisy rotation. So, per read:

* `E T_a - E T_c = (L - 2) lambda >= lambda`;
* `E T_c - E T_b = lambda` for `b notin {a, c}`;
* `Var T_x <= 19L/400`, and `0 <= T_x <= L`.

By Bernstein, all four means are within `lambda/2` except with probability at most `8 * 2^{-u-3} = 2^{-u}`. The work is `O(m0 L)`. Under the promise, `n >= c N* >= c * 10^{-8} L(u + ln L)` (`X5(3)`), and `m0 <= 1.96 x 10^8 * 10^{-8} L(u + ln L)` for every `L >= 3` and `u >= 3`: `m0 <= k0 L(u + 3) + 1` with `k0 = 2(19/400 + 14/90)(15/7)^2 ln 2 < 1.292`, and `(u + 3)/(u + ln L) <= 6/(3 + ln 3)`, so `m0/(10^-8 L(u + ln L)) <= 1.974 x 10^8` (audit checker [I]). The grid maximum is `1.952 x 10^8` [verifier [J]], so `c = 10^9` suffices. The output is in `C_506(L)`: it is primitive, and at `h = L` the fibre is automatic. ∎

**Proposition CB0 (the one-placement count route at `h = L`).** [proved arithmetic; verifier [J]]

* At `h = L`, raw completeness guarantees only `n >= c * 10^{-8} L(u + ln L)` reads (`X5(3)`).
* A single Stage-A block at count precision needs `m_A >= 437 L^2 (u + ln L)` reads (`437 < 2 R_2^2 * 256 ln 2`). This exceeds `c * 10^{-8} L(u + ln L)` as soon as `L > c/(4.37 x 10^{10})` (for example, already at `L = 10^6` when `c = c_MR`).
* It even exceeds `c N*` against the `X5(3)` *upper* bound `N* <= 15000 L(u + ln L)` once `L > 1.0 x 10^12` (`c = 5 x 10^10`, `u = 3`).

So the one-placement Stage A of §3 cannot be paid at `h = L` with a fixed constant [proved arithmetic]. This is not an obstruction to counting patterns at `h = L`. Averaging a pattern over its `L - span` placements in a read divides its variance by about `L` (Lemma V): for `a^{L-1} c`, `Z = (1/L) sum_j M(c, Y_j)` has mean `1/L` and variance at most `rho/L`, so `O(L(u + ln L))` reads give its count exactly. The obstacle is work: averaging all `Theta(L)` pair arms over their placements costs order `L^2` per read. Whether a count route with `O(1)` placement-averaged patterns per read works at `h = L` is open [judgement].

**What is open at `h = L`.** [judgement]

* Almost-constant length-`L` truths with `D(S) >= tau_0` are listed by sepgen ([sepgen-506.md](sepgen-506.md), audited), and `a^{L-1} c` by `ONEDEF0`.
* What is left are those with `f >= 2` and some `D(S, s) < tau_0`.
  * A per-read method must place the defects of a read against the noise. Pair voting over the non-`a` letters of each read costs about `L^2/800` per read.
  * Statistically it needs about `L ln L/1458` reads for two defects, which is within `N*`. Its work, about `L^3 ln L/(5.2 x 10^6)`, exceeds the guaranteed `nL >= c * 10^{-8} L^2 (u + ln L)` once `L` is above about `c/20`.
  * A linear-time per-read sketch of the defect geometry would be needed. None is known here.

## 7. How this changes the list-completeness map

New rows for the map's §2.1 table:

| Regime of the truth | Listed by (raw-complete, fast) | `c_q` | Source (audit state) |
| --- | --- | --- | --- |
| `L < h < 2L`, `S in H_MR(L)`: contains every word with a singleton non-majority letter (C1), every primitive `f = 2` word (C2), the homometric pair, and [numerical] every member with `f <= 3` in the exhaustive census (one defect letter at `L = 6..12`, two at `L = 8`) | **`MR_0`, `MR_1`, `MR_2` (new)**, one per sub-band | `5 x 10^10` | **Theorem MR** (this note, audited) |
| `R0`, `S = a^{L-1} c` | **`ONEDEF0` (new)** | `10^9` | **Proposition D1-0** (this note, audited) |

Refinements:

1. **`R1` and `R2` with `h < 2L`, near-constant part.** [proved] `MR` lists every truth of `H_MR(L)`. In particular (C1, C2) it lists every in-band truth with a non-majority letter that occurs once, and every primitive two-defect truth. Below `4L/3`, all primitive truths with at most three defects were already listed by gap-elimination markers, so the new proved coverage is C1 and C2 at `4L/3 <= h < 2L`. [numerical] Every member with three defects is in `H_MR` in the census and in the audit's extension (one defect letter to `L = 22`, two to `L = 13`). Known remainder:
   * members with four defects at `{0, d, 2d, 4d}`, and their mirrors, outside `H_MR` at every `L` from 10 to 24 and at `L = 7, 8` (audit checker [H] and its exploration), all with `h >= 4L/3`;
   * dense words for which some marker of `F` fails closure (§5);
   * possibly words with no marker in `F`.

   Most of the bootstrap note's near-constant kind (up to `8 tau_N` defects) therefore stays open.
2. **`D1` inside the band.** `{a^{h-1} c : L < h < 2L} ⊆ H_MR` (C1). `ONEDEF` is still needed for `h >= 2L`.
3. **Gap-elimination markers.** `MR` extends the marker mechanism of [gap-elimination-markers-506.md](gap-elimination-markers-506.md) from `3h < 4L` to the whole band. It adds sub-band tests, letter certification, local markers up to 6 points, relays, count closure and LIN. Its class is not a superset of the marker class: for non-almost-constant words, a two-point anchor with partial reach can fail closure where a 3-point marker with full reach would have worked [judgement]. Keep both rows.
4. **Proposition HOM** is an obstruction for pair statistics only. Its two words are listed exactly [proved].
5. **Family size.** This note adds four branches (`MR_0`, `MR_1`, `MR_2`, `ONEDEF0`). The merged map's family, as corrected by its LC-K audit (repair R-LK-1, [lc-k-family-size-506-review.md](lc-k-family-size-506-review.md)), has `k = 35` fast branches for every fixed `R3` design value `Q7`: one extended branch `out_7^{(Q7)}` with its four arms covers every `Q <= Q7`, because `H7^Q` is nondecreasing in `Q` (map §3.6). With `TWIN` and `TWIN0` of the bootstrap note it is `37`, and with the four new branches `k = 41 <= 128` [proved, by the map's count]. So Proposition LC-K applies at `k = 41`, and the `R3` schedule `Q7 = 19` stays unchanged.
6. **Fast contests.** In-band truths with `|S| <= (1 - 10^-6)(1 - 1/C) C/R(41)` are resolved by the cheap phase (map, Proposition LO-CP) [proved, imported] at a family size `k <= 128`, here `k = 41` (item 5). The range grows with `C` and is at least `2.49 x 10^13` at `C >= C_LO(128)` (`4.178 x 10^12` was the `k <= 16` value). Larger in-band almost-constant truths stay under FC, unchanged.
7. **`R0`.** `ONEDEF0` closes the single-defect length-`L` truths. Proposition CB0 records why the band method's one-placement Stage A does not transfer [proved arithmetic]; placement averaging is not excluded [judgement].

## 8. Verifier

[verify_506_almost_constant_proposer.py](verify_506_almost_constant_proposer.py) (standard library, `python3 -I`) prints `OK: 439063 checks passed (...)` in about 45 s. `--mutate` makes each of its 11 blocks fail and exits 1 (3 if some block misses its mutation); every mutation replaces a claim by a false variant. Its blocks:

* **[A]** Lemma S exactly; `E X_Q = c(Q)/h` by enumerating starts and noise (216 patterns on small words); the elimination exponent inequality.
* **[B]** Lemma V by exact enumeration of every start and every noise pattern (31 cases at `L = 4`). The worst ratio of the exact variance to the bound is 0.071.
* **[C]** The count-one test, ratio rounding (`f_b <= 4` exact, `f_b >= 5` never rounds to 4 or less), reciprocal rounding and sub-band cover, on every `h` of every sub-band for `L = 2..119` and `L in {199, 200, 333, 400}`. Also the elimination, vote and stage budgets.
* **[D]** `c_MR = 5 x 10^10` (need `4.8524 x 10^10`): exhaustive `L = 2..20000`, a grid to `10^12`, `u = 3..80`, and the closed-form bound with decreasing majorants for every `L >= 20000`; work at most `12 nL`, for `u = 3..80`, with the leading-term bound; the family caps.
* **[E]** The exact procedure on the exhaustive census of §5 (binary `L = 6..10` with `f <= 4` and `L = 11, 12` with `f <= 3`, two letters at `L = 8` with `f <= 3`: 5172 members; `f <= 3` all in the class; no non-member in the class).
* **[F]** Propositions C1 and C2 (all letters at `L = 4..12`, binary at `L = 20`), including the letter-certified words: three at `L = 11`, three at `L = 12`, one at `L = 20`.
* **[G]** Proposition HOM's pair: equal pair spectra, both in the class, separated by an anchored three-point count, rebuilt as different words.
* **[H]** [numerical] Full simulations of `MR_j` on noisy reads at `L = 8` (four words across all three sub-bands, two runs each, 8/8 correct). Block sizes are scaled far below `N_j`, so this checks the code path, not the constants. The elimination stage runs at `L = 9` on a word with no two-point anchor (2/2 return a marker).
* **[I]** [numerical] The random census of §5: 87/87 sparse members in the class, no failure allowed; the 8 dense members close from every sampled marker (4 each), reported separately.
* **[J]** `ONEDEF0`'s constant (need `1.952 x 10^8`) and Proposition CB0's thresholds.
* **[K]** Every relative link of this note resolves in `docs/research/` (no sibling working folders; the mutation removes a linked note).

Not checked: the imported results (`X5`, the session-46 lower bound, sepgen, LO-CP), and Hoeffding, Bernstein and Chebyshev themselves. Theorem MR's work bound is checked as arithmetic on the stated block sizes, not by timing.

## Audit

Independent audit: [almost-constant-proposer-506-review.md](almost-constant-proposer-506-review.md), verdict **PASS with repairs R-AC-1..R-AC-11** (Theorem MR correct on `H_MR(L)`, with its failure budget, the scale-free sub-band tests, exact counts, `c_MR = 5 x 10^10`, worst-case `O(nL)` work, Proposition H and LIN's certification; Propositions C1, HOM-resolution and D1-0 correct; C2 correct for primitive words; the census reproduced exactly), audit checker [verify_506_almost_constant_proposer_audit.py](verify_506_almost_constant_proposer_audit.py). All repairs are applied above:

* **R-AC-1 (moderate; family size).** The review was written against the map's per-`Q` count `125`, which with this note's four branches and the bootstrap note's two gave `131 > 128`. The map's LC-K audit has since corrected that count (repair R-LK-1 of [lc-k-family-size-506-review.md](lc-k-family-size-506-review.md)): one extended `R3` branch at any fixed `Q7` covers every `Q <= Q7`, so the map has `k = 35`. Refinement 5 counts `35 + 2 + 4 = 41 <= 128` and cites the corrected map; `Q7` is not lowered. Refinement 6 states LO-CP at `k = 41`, and the Status line names the map as audited and merged.
* **R-AC-2 (moderate).** Proposition CB0's conclusion is restricted to the one-placement Stage A; placement averaging (Lemma V(b)) gives `O(L(u + ln L))` reads for a fixed pattern at `h = L`, and the real obstacle is the all-pairs work. The plain-words summary, the Ledger and refinement 7 say so.
* **R-AC-3 (moderate).** Refinement 1 states the coverage honestly: proved C1 and primitive C2 (new only at `4L/3 <= h < 2L`, since gap-elimination markers list every primitive `f <= 3` word below `4L/3`), `f = 3` numerical, and the `{0, d, 2d, 4d}` four-defect misses at every `L` from 10 to 24 (and `7, 8`), all with `h >= 4L/3`. The plain-words summary, the Ledger and the next packet follow.
* **R-AC-4 (low).** The work bound is `12 N_j L` (largest found `11.703` at `L = 143`, `u = 4`; leading term `11.634`), and the deterministic part is `K L^4 + O(L^3)` with `N_j >= 5 x 10^5 L^3`, so at most `1.4 x 10^-4 nL`.
* **R-AC-5 (low).** Proposition C2 assumes primitivity (`aabaab` is a counterexample otherwise), and so do the summary, the table row and the Ledger.
* **R-AC-6 (low).** The letter-certified words are counted per `L` (one at `L = 20`, three each at `L = 11` and `L = 12`).
* **R-AC-7 (low).** The random census separates the 87 sparse members (in the class) from the 8 dense ones (closed from 4 sampled markers; membership not established).
* **R-AC-8 (low).** The `u`-monotonicity of the read budget and `ONEDEF0`'s constant (`1.974 x 10^8`) are proved for every `L` and `u`.
* **R-AC-9 (low).** Lemma A's consequence for placement, and the claim about empirical pair counts, are [judgement]; only exact pair counts are proved to agree on mirror images.
* **R-AC-10 (low).** (H1) and C1 use the plurality letter of §0; Stage B fixes the letter order `A < C < G < T`, prefers marker certification when both apply, and outputs `A^L` when Lemma E returns no arm.
* **R-AC-11 (low).** Verifier: [D] checks `work <= 12` for `u = 3..8` at every `L <= 20000` and `u = 3..80` on the grid, with the leading-term bound; [I] allows no failure and reports the dense words separately; the mutations of [F], [G], [H], [I], [J] and [K] perturb a stated claim (the letter-certified counts, the separating count `(4, 1, 0)`, the simulated truth, the sparse count `87`, the threshold `1.0 x 10^12`, a linked note removed) instead of inverting a check or testing a missing file; `--mutate` exits 3 if a block misses its mutation; the three docstrings are corrected; [K] no longer reads the sibling folders `w12` and `w13`.

Audit checker: one change, recorded here. Its block [K] tested finding R-AC-1 against the map's per-`Q` count (`125 + 6 = 131 > 128`). After the map's LC-K audit it checks the corrected count `35 + 2 + 4 = 41 <= 128` (its mutation asserts the superseded `> 128`) and keeps the superseded arithmetic (`131 > 128`, and `126` at `Q7 = 18`) as plain arithmetic. No other audit check tests a claim that the repairs changed: its other blocks check the arithmetic behind the findings (for example that `11.3` fails at `u = 4`), which stays true, and it reads no repository file. It prints `OK: 56888 checks passed`, and `--mutate` fails all 14 blocks (`14/14`, exit 1).

## Ledger

**Question.** The packet asked for a raw-complete `O(nL)` proposer for almost-constant truths in `L < h < 2L` (`|P| < 4 kappa` non-majority letters), and for the `h = L` analogue. It asked for the gapped spectrum and its turnpike-like inversion, with explicit `N*`, noise means and variances, `O(nL)` accounting, exact failure constants, list size and homometric handling. It also asked for the per-position-consensus route to be checked first.

**Result.**

1. In the band, pooled pattern counts are exact at affordable cost. One placement per read and one inverse-channel product per pattern give `E X_Q = c(Q)/h` exactly, with `Var <= rho^r`. Lemma R pays for blocks of `Theta(L^2 log L)` reads.
2. **Theorem MR.** Three branches `MR_j` (one per sub-band `(4/3)^j L < h <= (4/3)^{j+1} L`) are raw-complete in worst-case `O(nL)` on the explicit class `H_MR(L)`, with `c = 5 x 10^10` and failure at most `2^{-u-2}`. Their stages:
   * count-one anchor (two-point by a union bound, 3- to 6-point local markers by shared-block elimination);
   * length by placement averages or by a known letter count;
   * reveal by anchored extension counts;
   * differential relays;
   * count closure;
   * an exact linear step on pair counts.
3. `H_MR(L) ⊆ C_506(L)` (Proposition H). `H_MR` contains every word with a singleton non-majority letter (C1, hence every `a^{h-1} c` of the band) and every primitive two-defect word (C2).
4. Numerically: every member with at most 3 defects at `L <= 12`, every sparse random member tested at `L = 40, 100`, and both words of Proposition HOM, each rebuilt exactly. The smallest known misses are three mirror pairs with 4 defects; the same `{0, d, 2d, 4d}` shape misses at every `L = 13..24` (audit).
5. Homometry: the exact pair counts of mirror images agree (proved), so LIN cannot split them. Anchored counts with three or more points split them wherever they fit a window. There is no homometric list: each branch outputs one word.
6. Per-read placement is not the right first step (Lemma A of the bootstrap note). The marker replaces it as a statistical alignment.
7. At `h = L`: `ONEDEF0` lists `a^{L-1} c` (`c = 10^9`). The one-placement count route of §3 cannot be paid with a fixed constant (Proposition CB0); a placement-averaged route is not excluded. Almost-constant length-`L` truths with `f >= 2` below `tau_0` stay open.

**Epistemic class.**

* [proved]: Lemmas R, S, V, E; Lemma A's bound in §2; Theorem MR (correctness, failure bound, `O(nL)` work, the read constant: exhaustive computation to `L = 20000` and a closed-form bound beyond); Propositions H, C1, C2 (primitive words), HOM-resolution, D1-0, and CB0's arithmetic bullets; the mirror-homometry fact for exact pair counts; the family count of refinement 5; the proved parts of refinements 1, 2, 4 and 7.
* [numerical]: Proposition C3 and the census; the random census (dense membership not established); the simulations; the family caps; the work constant `12`; the `{0, d, 2d, 4d}` misses.
* [judgement]: the consequence of Lemma A for placing single reads (§2); the regime discussion of §2 for large `f`; the dense-range heuristics; refinement 3 (non-inclusion of the marker class); the open `h = L` assessment, including whether a placement-averaged count route works there; that empirical pair counts cannot split mirror images.

Independently audited ([almost-constant-proposer-506-review.md](almost-constant-proposer-506-review.md), PASS with repairs R-AC-1..R-AC-11, applied). Not Lean-checked.

**Evidence.** The proofs above; [gap-elimination-markers-506.md](gap-elimination-markers-506.md) (elimination lemma, session-46 review; the adjacent one-`C` lower bound); [composition3-promise-506.md](composition3-promise-506.md) §X5 (from [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) and [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)); [tournament-composition-506.md](tournament-composition-506.md) (raw completeness, membership by BEST); [sepgen-506.md](sepgen-506.md); the map; the bootstrap note (Lemma A, Proposition ST, Proposition HOM); the verifier (439063 checks, 11/11 mutations); the audit checker (56888 checks, 14/14 mutations).

**Failed approaches.**

* *Pair statistics alone.* Proposition HOM, and mirror images in general. Their exact pair counts agree (proved), so no rule that is a function of exact pair counts, such as LIN, can split them. That empirical pair counts cannot is [judgement] (bootstrap review R-NB-3).
* *Relays without LIN.* Even with differential relays, 13 binary `f = 3` members at `L = 10` fail when LIN is switched off [numerical, exploratory]. LIN without zero and one forcing still missed 9 of them, because the reflection about the anchor leaves the plain linear system rank-deficient [numerical, exploratory].
* *Relays through count-one patterns only.* Too few relays exist. Differential relays (all occurrences known) are needed [numerical, exploratory].
* *Anchors with majority letters first.* An anchor order that tried patterns containing `a` first picked one-defect anchors such as `(b at 0, a at d)`. Without LIN, it left 15 binary `f = 2` members at `L = 10` unresolved; ordering by fewer majority letters fixed them [numerical, exploratory].
* *One band for the whole range.* The count-one test cannot separate `1/h` from `2/h` across `(L, 2L)`. Three sub-bands fix it.
* *Certification only through markers of span at most `9L/10`.* This misses nearly antipodal two-defect words; letter certification fixes it.
* *A union bound over all 3-point arms.* It costs a `log L` factor in work beyond `O(nL)`; Lemma E's shared blocks avoid it.
* *Per-read placement* (§2).

**Recommended next packet.**

* (a) **Mirror-pair residual.** Add anchored three-point counts across the far side to LIN, as quadratic constraints solved with the known part. Prove `f <= 3` membership for every `L`, or find a counterexample. Characterise the 4-defect mirror families, starting with `{0, d, 2d, 4d}`, which misses at every `L` checked.
* (b) **Dense range.** Prove that generic almost-constant sets of density up to `8 tau_N/h` have a marker in `F` from which closure succeeds. Alternatively, replace "every marker of `F`" in (H2) by a deterministic selection among many markers, at the cost of one more elimination layer.
* (c) A placement-averaged count route at `h = L` with `O(1)` patterns per read (Proposition CB0).
* (d) `h = L`, `f >= 2` below `tau_0`: a linear-time per-read sketch of defect positions, or a proof that pair-voting cost is necessary for the methods considered.
* (e) The map edits of §7 (the family count `k = 41` is already within LC-K).

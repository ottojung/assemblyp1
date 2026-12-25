# Spread near-constant words at `h = L`: a placement-free anchored-triple proposer (`SNC-N`), its multiplier extension to near shifts coprime to `L` (`SNC-COP`), and the exact all-lag obstruction (#506, exactly `epsilon = 1/20`)

> **Handover status (2026-12-25, repaired 2026-12-25):** saved by the coordinator Claude when the owner paused Claude work. NOT merged into optimal-noisy. Audit state: independent audit produced R-SNC-1..R-SNC-8 (PASS with repairs); those repairs are applied in this revision, but the resulting note is still unaudited as merged and not merged. What is proved / checked / unchecked: the note claims two placement-free proposers at `h = L` (Theorems SNC and COP, worst-case `O(nL)`), raw-complete only up to a length cap set by the correlation routine, plus Lemmas RC, VB, BIS, MULT and Propositions COP-RUNS, LOGTRADE, QS; the uniform `O(nL)` question for every `L` stays open; the repaired note/verifiers pass locally, but no independent post-repair audit has been recorded. It cites the unmerged map v2 (`list-completeness-map-v2-506.md`, branch `research/list-completeness-map-v2-506`, unaudited/unmerged in this worktree) by file name only for context; map-v2-only family/witness claims are marked below. Next step for the Antonina coordinator: independent post-repair audit, then merge only after a PASS.

Status: research note; audit repairs R-SNC-1..R-SNC-8 applied; still unaudited/unmerged; not Lean-checked. 2026-12-24, written against `origin/optimal-noisy` at `9b85b6eb` (read-only clone, depth 120), at which [full-length-marker-proposer-506.md](full-length-marker-proposer-506.md) (`FMARK`, audited) is merged. It uses the unmerged and unaudited consolidated map, cited by file name only: `list-completeness-map-v2-506.md` (map v2, unaudited/unmerged in this worktree). It also uses [almost-constant-proposer-506.md](almost-constant-proposer-506.md) (Lemma S, Proposition CB0), [near-power-proposer-506.md](near-power-proposer-506.md) (`NPOW0`, Proposition COP), [sepgen-506.md](sepgen-506.md) (`tau_0`), [composition3-promise-506.md](composition3-promise-506.md) (`X5`), [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) §5 (the all-lag pair step) and [full-read-bl-pairlist-506.md](full-read-bl-pairlist-506.md) (pair classes). It proves two placement-free proposers at `h = L` (Theorems SNC and COP). Both are worst-case `O(nL)` on every input. They are raw-complete only on their home classes intersected with a length cap `lambda(L) <= Lambda`, where `lambda` is the cost factor of the correlation routine used. It also proves an exact reconstruction lemma (Lemma RC), a variance lemma (Lemma VB), a uniqueness lemma for the remaining words at prime `L` (Lemma BIS), an exact reduction of every near shift coprime to `L` to few-run words (Lemma MULT, Proposition COP-RUNS), a general trade of a log factor against the read constant (Proposition LOGTRADE), and an identity for translation-invariant chi-quadratic read statistics (Proposition QS). No leaf label is changed, no merged note is edited, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical], [judgement] or [imported: source]. [proved] means proved here, or composed here from cited results at their stated scope. Links are relative to `docs/research/`.

## Plain-words summary

**The setting.** The genome is exactly one read long, so every read is the whole genome, turned by an unknown amount, with about one letter in twenty wrong. The hard genomes here are "near-constant": one letter almost everywhere (say `A`), with a few changed letters ("defects") spread far apart. An earlier note (Proposition OB of `FMARK`) proved that single reads of such genomes cannot be placed: when there are few defects, even someone who knows the genome cannot tell how a read is turned. So the method must not place reads one by one. It must use counts that do not depend on how each read is turned.

**What such counts can see.** Take one read and mark every letter that is not `A`. About one letter in twenty is marked by noise, and the true defects are marked too. Now count, for each distance `d`, the pairs of marked letters `d` apart. Turning the read does not change these counts. On average over the noise (after a fixed correction), the count at distance `d` is exactly the number of pairs of true defects at distance `d`. Averaged over about `L ln L` reads it can be read off exactly at every distance. That is within the budget: the best possible method needs about that many reads anyway.

**From distances to the genome.** Distances alone are not enough, because a set of defects and its mirror image always have the same distances. The fix is a three-point count. Suppose some distance `d0` occurs between exactly one pair of defects (a "unique difference"; for two defects at odd length this always holds). Count the triples "marked at `j`, marked at `j + d0`, letter `b` at `j + d`". Only the one special pair contributes. So for each `d` this count is 1 exactly when the defect pair's partner position `d` steps on carries `b`. It reads out the whole genome, position by position, relative to that pair. No guessing and no search are needed, and the method works for any number of defects up to one-eighth of the length (Lemma RC, Theorem SNC). The genome `SPREAD2` (two `C`s far apart in a run of `A`s, length 262,147) is covered.

**The catch: work.** Computing the distance counts of one read at all `L` distances is a convolution. The known fast way is the FFT, which costs about `L log L` steps per read, not `L`. So the method costs `n L log L`, slightly more than the allowed `n L`. Can we use only one read in `log L` for the FFT? Only if the read budget is a factor `log L` larger than needed. It is not, in general: the guaranteed number of reads is only a constant times `L ln L`, and the counts need about that many reads. The method is therefore linear only up to a length that grows with the constant. With the constant the family already has (about `2^4140`, set by the short-read proposer), this length is astronomically large: `L <= 2^4105` with plain pair counting, and `log2 L <= 2^4105` with an FFT. This is the same kind of size condition that the contests already have (map v2 §4). The uniform question, for every `L`, stays open.

**Why this is the real obstacle.** For the chi-quadratic class used here (any translation-invariant weighted sum of products of the defect-indicator features `chi_j = sum_{b != a} M(b, Y_j)` over a read, with no placement) the total signal-to-noise is exactly `672.6/L` over all distances (Proposition QS). The same proof template gives a different (larger or smaller) constant for other translation-invariant quadratic forms; for example the fixed-letter form `sum_{j!=j'} K(j'-j) M(C,Y_j)M(C,Y_{j'})` has total SNR `19668992/(3481 L) ≈ 5650.7/L` on a two-`C` defect word [proved: verifier [K], audit [F]]. Finding where the defects are therefore needs about `L` chi-quadratic counts per read, which is one full convolution. An `O(L)`-step convolution per read would close the problem for every `L`. None is known, and the earlier decoder note records the same conditional obstruction.

**Beyond near-constant words.** A genome that nearly repeats after a shift `g` with no common factor with `L` becomes, after reordering positions as `0, g, 2g, ...`, a genome with few runs (Proposition COP-RUNS). Reordering the positions of every read in the same way gives exactly reads of that few-run genome (Lemma MULT). This covers odd-length near squares and every near shift coprime to `L`. The same anchored-triple method, applied to run boundaries instead of defects, then rebuilds the genome (Theorem COP), with the same length cap.

**What is not covered.**

* Near-constant words with no unique difference (rare; an example is the set of squares modulo 11). At prime `L` they are still determined by three-point counts (Lemma BIS), but no fast way to invert those counts is proved.
* Every length beyond the cap. The uniform `O(nL)` question is open.
* Near-periodic words whose period divides `L`. A route is sketched (§8.3), not proved.

## 0. Conventions

As in map v2 §0 and the `FMARK` note §0.

* `L >= 2` is the read length, `S` a cyclic word of length `h = L` over `{A, C, G, T}`, `P_L` the primitive words (`C_506(L) = P_L` at `h = L`). A read is `Y_j = K(S_{R + j})`, `j in Z_L`, with `R` uniform and the channel `K(b|b) = 19/20`, `K(c|b) = 1/60` applied independently at each position.
* `u >= 3` is the confidence exponent, `b = ceil(log2 L)`. Raw completeness (B1)–(B4) is as in map v2 §0.
* `X5(3)` [imported: composition3-promise-506.md §X5, audited]: `10^-8 L(u + ln L) <= N*(L, L, 2^-u) <= 15000 L(u + ln L)`. So a branch held to `n >= c N*` can count on `n >= c 10^-8 L(u + ln L)` reads and `nL` work, and on no more.
* Inverse channel (Lemma S of the almost-constant note) [imported]: `M(w, y) = 59/56` if `y = w`, else `-1/56`. `E[M(w, Y) | true letter x] = [w = x]`, `E[M^2] = rho = 3307/3136` if `w = x`, else `59/3136`.
* `D(S, s) = #{x : S_x != S_{x+s}}`. `mu_g` is multiplication by `g` on `Z_L`, and `S o mu_g` is the word `y -> S(g y)`. `Z_L^*` is the set of units.
* For a set `P ⊆ Z_L`, `c_P(d) = #{x in P : x + d in P}`. `P` has a **unique difference (UD)** if `c_P(d0) = 1` for some `d0 != 0`. The least such `d0` lies in `[1, L/2]`, since `c_P(d) = c_P(-d)`.
* `AC` is a routine that returns the exact cyclic cross-correlation `(x ⋆ y)(d) = sum_j x_j y_{j+d}`, `d in Z_L`, of two 0/1 vectors of length `L`, in at most `kappa L lambda(L)` word operations. Two instances: **(I) direct**, `lambda(L) = L` (sum over pairs of nonzero entries), [proved]; **(FFT)**, `lambda(L) = b`, an exact `O(L log L)` convolution. (FFT) is an assumption, the same exact-convolution import that [subsampled-exact-contest-506.md](subsampled-exact-contest-506.md) and [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) §5.2 use; its word-RAM details are not written out here [judgement: standard].

## 1. The classes

**Definition N.** For `L >= 400`, `H_N(L)` is the set of words `S` of length `L` for which some letter `a` has defect set `P = {x : S_x != a}` with `2 <= f = |P| <= L/8`, and `P` has UD.

**Definition T.** For `L >= 400`, `H_T(L)` is the set of words `W` of length `L` whose transition set `T(W) = {y : W_y != W_{y+1}}` has `2 <= r = |T| <= L/8` and has UD.

**Definition COP.** For `L >= 400` and `S in P_L`, let `D_u(S) = min_{s in Z_L^*} D(S, s)` and let `g*(S)` be the least unit attaining it. `H_COP(L)` is the set of `S in P_L` with `2 <= D_u(S) <= L/8` and `S o mu_{g*(S)} in H_T(L)`.

All three are properties of `S` alone, decidable in `O(L^2)` steps.

**Lemma 1.1.** [proved; verifier [G]]

* (a) If `P = P_a(S)` has UD then `S` is primitive. The same holds for `T(W)`. So `H_N(L), H_T(L), H_COP(L) ⊆ P_L = C_506(L)`.
* (b) UD holds in each of these cases: `f = 2` with `P = {x, x + d}`, `2d != 0` (for example every two-defect word at odd `L`); `P` inside an open half circle (some cyclic gap between consecutive points exceeds `L/2`); `P` a Sidon set (all `f(f - 1)` ordered differences distinct).

*Proof.* (a) If `S = rot_p S` with `p | L`, `p < L`, then `P + p = P`. The pairs `(x, x + d0)` with both ends in `P` are permuted freely by `x -> x + p`, in orbits of size `L/p >= 2`, so no `c_P(d0)` equals 1. The same argument applies to `T`. (b) Two points: `c_P(d) = 1 + [x + 2d = x]`. Half circle: rotate so that `P ⊆ {0, ..., M}` with `0, M in P` and `2M < L`. A pair `(x, y)` with `y - x ≡ M (mod L)` and `0 <= x, y <= M` has `y - x in {M, M - L}`. Since `M - L < -M`, only `y - x = M` works, which forces `(x, y) = (0, M)`. Sidon: every count is 0 or 1. ∎

Verifier [G] checks (a) on 44,882 (word, letter) cases (binary words to `L = 14`, ternary to `L = 9`), and the half-circle case on all 2,844 subsets with `L <= 14`. UD can fail for aperiodic sets: `{0, 1, 2, 3}` at `L = 6`, and the quadratic residues mod 11, an `(11, 5, 2)` difference set with every difference occurring twice [proved: verifier [G]].

## 2. Exact statistics

### 2.1 Feature estimators

[proved; verifier [A]] With `z_j = [Y_j != a]`, `t_j = [Y_j != Y_{j+1}]`, `e_j(s) = [Y_j = Y_{j+s}]` and `y^b_j = [Y_j = b]`:

| Estimator | Formula | Mean given the true letters | Second moments | Range |
| --- | --- | --- | --- | --- |
| `chi_j = sum_{b != a} M(b, Y_j)` | `(60 z_j - 3)/56` | `[S_{R+j} != a]` | `s0 = 171/3136` (no defect), `s1 = 3195/3136` (defect) | `57/56` |
| `chiT_j = 1 - sum_b M(b, Y_j) M(b, Y_{j+1})` | `(3600 t_j - 348)/3136` | `[S_{R+j} != S_{R+j+1}]` | `t0 = 70731/614656`, `t1 = 639915/614656` | `813/784` |
| `tau3_j = sum_{b != b', b' != b''} M(b, Y_j) M(b', Y_{j+1}) M(b'', Y_{j+2})` | 5 values, by the equality pattern of the window | `[two transitions at j, j+1]` | `57607497/963780608` (none), max `1042053561/963780608` | `11799/10976` |
| `sum_b M(b, Y_j) M(b, Y_{j+s})` | `(3600 e_j(s) - 116)/3136` | `[S_{R+j} = S_{R+j+s}]` | max `685387/614656` | `871/784` |

Each estimator is an affine function of 0/1 indicators of the read. So every all-lag sum of products below is a fixed combination of 0/1 cross-correlations, which `AC` computes exactly in integers.

### 2.2 Lemma U (unbiased and free of the rotation)

**Lemma U.** [proved; verifier [B], exact enumeration of all noise patterns for every rotation at `L = 6`, 868 statistics] Let `X(Y) = sum_{j in Z_L} prod_i phi_i(Y_{j + U_i})`, where `phi_i` are estimators from §2.1 whose position windows `j + U_i` are pairwise disjoint. Then `E[X | R] = sum_x prod_i [feature_i at x + offset_i]` for every rotation `R`. In particular, for every `R`:

* (N1) `E[sum_j chi_j chi_{j+d} | R] = c_P(d)` for `d != 0`, and `E[sum_j chi_j | R] = f`;
* (N2) `E[sum_j chi_j chi_{j+d0} M(b, Y_{j+d}) | R] = #{x in P : x + d0 in P, S_{x+d} = b}` for `d notin {0, d0}`, and `E[sum_j M(b, Y_j) M(b', Y_{j+d0}) | R] = #{x : S_x = b, S_{x+d0} = b'}`;
* (T1) `E[sum_j chiT_j chiT_{j+d} | R] = c_T(d)` for `d notin {0, ±1}`, and `E[sum_j tau3_j | R] = c_T(1)`;
* (T2) the same anchored and labelled counts as (N2) with `chiT` and `tau3` for `chi`, for third offsets `d` outside the anchor windows `{0, 1, d0, d0 + 1}` (or `{0, 1, 2}` when `d0 = 1`);
* (A0) `E[sum_j sum_b M(b, Y_j) M(b, Y_{j+s}) | R] = L - D(S, s)` for `s != 0`.

*Proof.* Given `R`, the read letters are independent across positions with true letters `S_{R+j}`. Disjoint windows give independent factors, so the conditional mean of a product is the product of the means, which are the feature indicators of §2.1. Summing over `j` and substituting `x = R + j` gives a cyclic count that does not depend on `R`. ∎

Because the conditional mean is the same for every `R`, the unconditional variance equals `E_R Var(X | R)`. This is where placement averaging pays: no read is ever placed.

### 2.3 Lemma VB (variance)

**Lemma VB.** [proved; verifier [C], exact variances on the same 868 statistics] For `X` as in Lemma U, let `U = ∪_i U_i` (the positions one summand reads). Let `e(x)` be the conditional second moment of the summand whose window sits at `x`, `e_bg` its largest value over windows that meet no feature, `e_max` its overall largest value, and `t` the number of windows that meet a feature. Then

```
Var(X) <= |U - U| (L e_bg + t e_max),      |U - U| <= |U|^2 - |U| + 1.
```

*Proof.* Given `R`, summands `j` and `k` are independent unless `k - j in U - U`. For each `delta in U - U`, Cauchy–Schwarz gives `|sum_j Cov(X_j, X_{j+delta})| <= sum_j Var X_j`, and `Var X_j <= e(R + j)`. Average over `R`, using Lemma U for `Var_R E[X | R] = 0`. ∎

### 2.4 Lemma B (one batch)

**Lemma B.** [proved; verifier [D]] Take `Q <= 2^{b + s}` statistics, each a sum as in Lemma U with integer mean, with `Var <= alpha L` and `|X - EX| <= beta L` per read. Average each over the same `m >= gamma L (u + b + s + 3)` independent reads and round to the nearest integer. If `gamma >= 4 ln 2 K` with `K = 2 alpha + beta/3`, every rounded value equals its mean except with probability at most `2^{-u-2}`.

*Proof.* Bernstein's inequality at deviation `1/2` gives failure at most `2 exp(-m/(4(2 alpha + beta/3) L)) <= 2 * 2^{-(u + b + s + 3)}` per statistic. The union over `Q <= 2^{b+s}` statistics gives at most `2^{-u-2}`. ∎

[proved; verifier [D], exact rationals] The batch constants, with `f, r <= L/8` (so `t <= 2f`, `3f` or `2r`, at most `L/4` or `3L/8`), are:

| Batch | Statistics | `|U - U|` | `K` | `gamma` | `s` |
| --- | --- | --- | --- | --- | --- |
| `B1` (N) | (N1) at all `d != 0`; `sum chi` | 3; 1 | 1.9618 | 6 | 1 |
| `B2` (N) | (N2) anchored triples at all `d`; 9 labelled pairs at `d0` | 7; 3 | 6.1112 | 17 | 2 |
| `B0` (COP) | (A0) at all `s != 0` | 3 | 7.3941 | 21 | 0 |
| `B1` (T) | (T1) pairs; `tau3` at lag 1; `sum chiT` | 13; 5; 3 | 7.7896 | 22 | 1 |
| `B2` (T) | (T2) anchored triples for 4 letters; at most 144 labelled 4-windows (36 labelled 3-windows if `d0 = 1`) | 21; 13 | 32.5626 | 91 | 3 |

## 3. Reconstruction

**Lemma RC (anchored triple reconstruction).** [proved; verifier [E] on 60,290 (word, letter) cases (all binary words to `L = 14`, ternary to `L = 9`, quaternary to `L = 7`) and [F] on 17,100 words]

* (N) Let `P = P_a(S)` have UD, `d0` the least `d` with `c_P(d) = 1`, and `p0` the unique `x in P` with `x + d0 in P`. Then for every `d notin {0, d0}` and `b != a`, `#{x in P : x + d0 in P, S_{x+d} = b} = [S_{p0 + d} = b]`. For `b, b' != a`, `#{x : S_x = b, S_{x+d0} = b'} = [S_{p0} = b][S_{p0+d0} = b']`. So these `3(L - 2) + 9` integers, together with `a`, spell `rot_{p0} S`.
* (T) Let `T = T(W)` have UD, `d0` and `t0` as above. Then the anchored counts `#{x in T : x + d0 in T, W_{x+d} = b}` equal `[W_{t0 + d} = b]` off the anchor windows. The labelled window counts (`(b0, b1)` a transition at `x`, `(b2, b3)` at `x + d0`, or the 3-window when `d0 = 1`) are 1 exactly for the letters of `W` at the anchor windows. So these integers spell `rot_{t0} W`.

*Proof.* UD says that `(p0, p0 + d0)` is the only pair of features at distance `d0`. So every count that requires features at `x` and `x + d0` has only the summand `x = p0` (resp. `t0`). In (N) the letters at `p0` and `p0 + d0` are not `a`. So the labelled pair counts over `b, b' != a` see only that pair. ∎

Only the pair statistics are needed to find `d0`; once `d0` is known, the genome is read off in `O(L)` steps. No list, no search and no pair-class lister (`(H-List)` of [full-read-bl-pairlist-506.md](full-read-bl-pairlist-506.md)) is needed.

**Pair data alone is not enough.** [proved; verifier [H]] `c_P` is the same for `P` and its mirror `-P`, which is a rotation of `P` only in special cases. At `L = 11` there are 682 sets with `3 <= |P| <= 5` whose mirror is not a rotation. So a third point is necessary. The pair-class lister of [full-read-bl-pairlist-506.md](full-read-bl-pairlist-506.md) uses all 16 labelled pair counts, and at count 2 it proves that the pair class is a singleton when `L/gcd` is odd [imported: that note, Theorem 4.2(ii), audited with repairs]. `SPREAD2` is such a word. Lemma RC instead needs UD and is uniform in `f`.

**Lemma BIS (the remaining words at prime `L`).** [proved; verifier [H]] Let `S, S'` have the same background letter `a`. Suppose that for every triple of defect letters `(b0, b1, b2)` and all `(d1, d2)` they have the same colored 3-deck `#{x : S_x = b0, S_{x+d1} = b1, S_{x+d2} = b2}`. Suppose also that some defect letter `c` of `S` has a position set `P_c` whose DFT `F_c(omega) = sum_{x in P_c} zeta^{-omega x}` never vanishes. Then `S'` is a rotation of `S`.

*Proof.* The 2D DFT of a colored 3-deck is `F_{b1}(omega1) F_{b2}(omega2) conj(F_{b0}(omega1 + omega2))`. From `(c, c, c)` at `(0, 0)` and at `(omega, 0)`, `|P'_c| = |P_c|` and `|G_c| = |F_c| != 0`. Put `v = G_c/F_c`, so `|v| = 1` and `v(0) = 1`. From `(c, c, c)`, `v(omega1) v(omega2) = v(omega1 + omega2)`, so `v` is a character `omega -> zeta^{-omega t}`, and `P'_c = P_c + t`. For any other defect letter `b`, the triple `(b, c, b)` at `omega2 = 0` gives `F_c |P_b| conj(F_b) = G_c |P'_b| conj(G_b)`, with `|P'_b| = |P_b|` from `(b, b, b)`. Hence `G_b = v F_b` and `P'_b = P_b + t`. ∎

**Lemma NZ.** [proved for (a), (b); (c) imported; verifier [H]]

* (a) At prime `L`, every nonempty proper `P ⊆ Z_L` has a DFT that never vanishes: `sum_{x in P} X^x` has degree below `L`, and divisibility by the irreducible `1 + X + ... + X^{L-1}` would force `P in {∅, Z_L}`.
* (b) A singleton never vanishes.
* (c) If `1 <= |P| < spf(L)` (the smallest prime factor of `L`), the DFT never vanishes [imported: Lam and Leung, "On vanishing sums of roots of unity", J. Algebra 224 (2000): weights of vanishing sums of `m`-th roots of unity lie in `N p_1 + ... + N p_k`]. Verifier [H] checks it exactly, by cyclotomic division, on all 16,287 such sets with composite `L <= 30` and `|P| <= 4`. It also checks that a coset of the order-`spf` subgroup vanishes, so the bound is sharp.

So at prime `L`, every near-constant word, with or without UD, is determined by its colored 3-deck [proved, Lemmas BIS and NZ(a)]. At composite `L`, 3-decks are not complete: `{0, 1, 2, 4, 5, 9}` and `{0, 1, 2, 5, 9, 10}` at `L = 12`, and `{0, 1, 2, 3, 5, 6, 11}` and `{0, 1, 2, 3, 6, 11, 12}` at `L = 14`, have equal 3-decks and are not rotations of each other. At prime `L <= 13`, every 3-deck class is a single rotation class [proved: verifier [H], all subsets]. The full colored 3-deck determines the rotation class of every ternary word at `L = 7` [proved: verifier [H]].

[judgement] Lemma BIS is a uniqueness statement only. Inverting a 3-deck needs, after the pair step, the counts on `D x D` with `D = {d : c_P(d) >= 1}`, then a search over subsets of `D`. That costs `|D|^2 <= f^4` statistics per read and `binom(|D|, f - 1) 3^f` candidates. Both are constants for bounded `f` and unbounded otherwise.

## 4. The algorithms

**`SNC-N`** (input `n`, `L`, `u`, the reads; design value `Lambda`; routine `AC`).

0. If `L < 400`, output `A^L`. Put `m1 = ceil(6 L (u + b + 4))` and `m2 = ceil(17 L (u + b + 5))`. If `n < m1 + m2` or `n < lambda(L)(m1 + 6 m2)`, output `A^L`.
1. (`B1`, reads `1..m1`.) Let `a` be the letter with the largest pooled count. For each read, put `z_j = [Y_j != a]`, compute `N(d) = (z ⋆ z)(d)` by `AC`, and accumulate `sum N(d)` and `sum Z`, where `Z = sum_j z_j`. Put `c^(d) = round((3600 sum N(d) - 360 sum Z + 9 L m1)/(3136 m1))` for `d != 0`.
2. If no `d` has `c^(d) = 1`, output `A^L`. Otherwise `d0` is the least such `d`.
3. (`B2`, the next `m2` reads.) For each read and each `b != a`, compute `(w ⋆ y^b)` and `(z ⋆ y^b)` by `AC`, with `w_j = z_j z_{j+d0}` (6 calls), and the 9 sums `sum_j y^b_j y^{b'}_{j+d0}` directly. The anchored triple is
   `G_b(d) = (216000 (w ⋆ y^b)(d) - 3600 sum w - 10800 (z ⋆ y^b)(d) - 10800 (z ⋆ y^b)(d - d0) + 360 Z + 540 Y_b - 9L)/56^3`,
   with `Y_b = sum_j y^b_j`. The labelled pair is `H_{bb'} = (3600 sum_j y^b_j y^{b'}_{j+d0} - 60 Y_b - 60 Y_{b'} + L)/3136`. Round the batch means to `g^_b(d)` and `h^_{bb'}`.
4. Output `W` with `W_0 W_{d0} = b b'` for the first pair with `h^_{bb'} = 1` (`a a` if none), and, for `d notin {0, d0}`, `W_d =` the first `b != a` with `g^_b(d) = 1`, else `a`.

When `|D|` is small, step 3 can instead evaluate `G_b(d)` only for `d in D` by direct `O(L)` sums, so its cost per read is `O(|D| L)` and needs no `AC` [proved: under `E1`, `P - p0 ⊆ D ∪ {0}`].

**`SNC-COP`** (same input; design value `Lambda`).

0. If `L < 400`, output `A^L`. Put `m0 = ceil(21 L (u + b + 3))`, `m1 = ceil(22 L (u + b + 4))` and `m2 = ceil(91 L (u + b + 6))`. If `n < m0 + m1 + m2` or `n < lambda(L)(4 m0 + m1 + 20 m2)`, output `A^L`.
1. (`B0`.) For each read, compute `sum_b (y^b ⋆ y^b)(s)` by 4 `AC` calls. Round to `D^(s) = L - round(mean (3600 sum_b (y^b ⋆ y^b)(s) - 116 L)/3136)` for `s != 0`. Put `D^_u = min` over units and `g^ =` the least unit attaining it. If `D^_u notin [2, L/8]`, output `A^L`.
2. Permute every later read by `mu_g^`: `Y'_j = Y_{g^ j}`.
3. Run steps 1–4 of the type-T analogue on the permuted reads (batches `B1`, `B2` of the T rows of §2.4, with `t_j` for `z_j`, `tau3` at lag 1, at most 20 `AC` calls per `B2` read, and 4 letters in place of 3). This gives `W^`. Output `S^(x) = W^(g^^{-1} x)`.

## 5. Theorems

**Theorem SNC.** [proved; constants: verifier [D]]

* (time) `SNC-N` satisfies (B1) and (B3). On every input it uses at most `kappa n L + O(nL + L)` word operations, with `O(log(nL))`-bit integers.
* (completeness) Fix `Lambda >= 1` and put `c_N(Lambda) = 2.1 x 10^10 Lambda`. For every `L >= 400` with `lambda(L) <= Lambda`, every `S in H_N(L)`, every `u >= 3` and every `n >= c_N(Lambda) N*(L, L, 2^-u)`, it outputs a rotation of `S` with probability at least `1 - 3 * 2^{-u-2}`. So `SNC-N` is raw-complete on `H_N(L) ∩ {lambda(L) <= Lambda}` with read constant `c_N(Lambda)`.

*Proof.* *Time.* Step 0 is `O(1)`, and an early exit writes `L` letters. Past the guard, `B1` costs `m1 (kappa L lambda(L) + O(L))` and `B2` costs `m2 (6 kappa L lambda(L) + O(L))`. Steps 2 and 4 cost `O(L)`. The guard gives `lambda(L)(m1 + 6 m2) <= n` and `m1 + m2 <= n`. Every accumulator is an integer of absolute value at most `2^{18} n L`, so `O(log(nL))` bits.

*Completeness.* (i) Guard. By `X5(3)`, `n >= c_N 10^-8 L(u + ln L)`. Verifier [D] bounds `(m1 + 6 m2)/(L(u + ln L)) <= 209.74` for all `u >= 3`, `L >= 400` (exhaustive for `L = 400..65536`, plus `L = 2^k + 1`, `k <= 63`, plus the analytic tail `b <= (100/69) ln L + 1`; safe ceiling, R-SNC-3). So `lambda(L) <= Lambda` makes the guard pass. (ii) Background. Per read, `E[#a] >= (7/8)(19/20) L` and `E[#y] <= (1/8)(19/20) L + L/60` for `y != a`. Hoeffding's inequality gives a wrong `a` with probability at most `3 e^{-0.2421 m1} < 2^{-u-2}`. (iii) `E1`: every `c^(d)` is right. By Lemma U(N1) the per-read statistic `(3600 N(d) - 360 Z + 9L)/3136 = sum_j chi_j chi_{j+d}` has mean `c_P(d)`. Lemma VB and Lemma B at the `B1` row (`Q = L - 1 <= 2^{b+1}`) bound the failure by `2^{-u-2}`. This bound is for the statistic with the true `a`, which is what is computed on the event of (ii). (iv) `E2`: every `g^`, `h^` is right. `B2` is independent of `B1`, and on `E1` the anchor `d0` is the true least UD lag. By Lemma U(N2), Lemma VB and Lemma B at the `B2` row (`Q = 3(L - 2) + 9 <= 2^{b+2}`), the failure is at most `2^{-u-2}`. (v) On all three events, Lemma RC(N) makes the output `rot_{p0} S`. ∎

**Theorem COP.** [proved; constants: verifier [D]] `SNC-COP` satisfies (B1) and (B3), with at most `kappa n L + O(nL + L)` work on every input. For `c_COP(Lambda) = 3.93 x 10^11 Lambda`, it is raw-complete on `H_COP(L) ∩ {lambda(L) <= Lambda}`: for every `L >= 400` with `lambda(L) <= Lambda`, `S in H_COP(L)`, `u >= 3` and `n >= c_COP(Lambda) N*(L, L, 2^-u)`, it outputs a rotation of `S` with probability at least `1 - 3 * 2^{-u-2}`.

*Proof.* Time as for Theorem SNC, with `4 m0 + m1 + 20 m2 <= 3928.24 L(u + ln L)` [verifier [D], safe ceiling, R-SNC-3]. The unit test and inverse `g^^{-1}` cost `O(L log L)`, which is absorbed since the guard forces `n >= L b`. `E0`: by Lemma U(A0), Lemma VB and Lemma B at the `B0` row, every `D^(s)` equals `D(S, s)` except with probability `2^{-u-2}`. Then `g^ = g*(S)`. By Lemma MULT (§8.1), the permuted later reads are independent reads of `W* = S o mu_{g*}`, which lies in `H_T(L)`. `E1`, `E2` follow as in Theorem SNC at the T rows, and Lemma RC(T) gives `W^ = rot_c W*`. Then `S^(x) = W*(g*^{-1} x + c) = S(x + g* c)`, a rotation of `S`. ∎

**Corollary SNC-I/F.** [proved for (I); conditional on (FFT) for (F)]

* (I) With direct `AC`, `SNC-N` is raw-complete on `H_N(L) ∩ {L <= Lambda}`, and `SNC-COP` on `H_COP(L) ∩ {L <= Lambda}`. Choosing `c_q = 2^4140`, the read constant of `SHORT`, leaves the family constant `C = max(18 max c_q + 1, C_LO(k))` unchanged at the current family scale [imported: map v2 §1.3, unaudited/unmerged in this worktree; the `C_LO(k)=1.75e13*k` / LC-K `k<=128` formula is also in merged v1 map]. It gives `Lambda = floor(2^4140/(2.1 x 10^10)) >= 2^4105` for `SNC-N` and `floor(2^4140/(3.93 x 10^11)) >= 2^4101` for `SNC-COP`.
* (F) With an FFT `AC`, the same holds with `log2 L <= 2^4105` (resp. `2^4101`) in place of `L <= 2^4105`.

**Proposition LOGTRADE.** [proved] Let a branch run in at most `kappa' n L lambda(L)` work whenever `n >= m(L, u)`, use only its first `m(L, u)` reads, and be correct on a class `H` when `n >= m(L, u)`, with `m(L, u) <= c' N*(L, L, 2^-u)`. Then the guarded branch "if `n < lambda(L) m(L, u)` output `A^L`, else run" is worst-case `O(nL)` on every input. It is raw-complete on `H ∩ {lambda(L) <= Lambda}` with read constant `c' Lambda`.

*Proof.* Past the guard the work is at most `kappa' L lambda(L) m <= kappa' n L`. At `n >= c' Lambda N*` and `lambda(L) <= Lambda`, `n >= lambda(L) c' N* >= lambda(L) m`, so the guard passes. ∎

[judgement] LOGTRADE is a size condition, not a closure. It turns every `O(nL polylog L)` proposer into a fast one below a constant length, as LO-CP does for the contests (map v2 §4). It removes nothing from the uniform open set. It applies verbatim to the `O(nL log L)` pair decoders (`SING`, `C2odd`, `C3neq`) once their separation cost `T_sep` is written out [imported: full-read-bl-pairlist-506.md, audit item on Theorem 5.2: the runtime claims omit `T_sep`].

## 6. Item (i): reads, work and why subsampling fails

**Reads.** [proved, Lemma B] The B1 stage needs `m1 = 6 L (u + b + 4) <= 11.04 L (u + ln L)` reads, and the total `B1+B2` read count is `m1 + m2 <= 44.16 L (u + ln L)` (safe ceilings, R-SNC-3/R-SNC-4; [verifier [D]]), that is `Theta(N*)` by `X5(3)`. The constant is generous: at `L = 401`, the misrounded lags with `m` stage-1 reads were 296, 174, 152, 116 and 0 for `m = 1, 2, 4, 8, 64`, against `m1 = 38496` [numerical: verifier [L]]. The precision needed is `1/2` on a count that is a sum over `L` positions, that is `1/(2L)` on the per-position average, as the packet says. The per-read null variance is `L s0^2 = 0.002973 L` (Lemma VB with the exact `s0`), so about `8 s0^2 L ln L` reads are the central-limit scale [judgement: CLT reading; Bernstein's range term costs the rest].

**Work.** [proved arithmetic] At `n` near `c N*`, `nL` is about `c 10^-8 L^2 (u + ln L)`. The pair stage needs `Theta(L(u + ln L))` reads, each with an all-lag correlation. With FFT this is `Theta(L^2 (u + ln L) log L)`, more than `nL` by the factor `log L`. Subsampling by `log L` (FFT on `n/b` reads) keeps `m1` reads only if `n >= b m1`, that is `c >= 6 x 10^8 b (u + b + 4)/(u + ln L)`. Since `(u + b + 4)/(u + ln L) <= 2.1` on `u >= 3`, `L >= 400` (safe ceiling; [verifier [D]]), this holds when `b <= c/(1.26 x 10^9)`, and it fails as `L -> infinity` for every fixed `c`. So the read budget allows subsampling only up to the same length-cap scale / under the same cap condition as Corollary SNC (R-SNC-5), and not uniformly.

**Proposition QS (translation-invariant chi-quadratic statistics are weak).** [proved; verifier [K], audit [F]] Let `Q_K(Y) = sum_{j != j'} K(j' - j) chi_j chi_{j'}` for any kernel `K`, and `K^s(d) = K(d) + K(-d)`. On the null word `a^L`, `E Q_K = 0` and `Var Q_K = (L s0^2/2) sum_{d != 0} K^s(d)^2`. On a two-defect word with defects at distance `d0`, `E Q_K = K^s(d0)`. Hence

```
sum_{d0 != 0} SNR_K(d0) = sum_{d0 != 0} K^s(d0)^2 / Var_null Q_K = 2/(L s0^2) = 19668992/(29241 L) = 672.65.../L.
```

*Proof.* The `chi_j` are independent with mean 0 and variance `s0` on `a^L`. Distinct unordered pairs are uncorrelated, and each unordered pair `{j, j + d}` appears twice in `sum_j sum_{d != 0}`. ∎

*Scope/counterexample (R-SNC-2).* [proved: audit [F]] This identity is for the chi-quadratic class `Q_K` (products of the background-vs-defect indicators `chi_j`). It is **not** a universal bound over every translation-invariant quadratic form. For the fixed-letter translation-invariant quadratic statistic `Q^C_K(Y) = sum_{j != j'} K(j'-j) M(C,Y_j) M(C,Y_{j'})` on a two-`C` defect word, the same calculation gives null variance `(L * QOFF^2 / 2) sum_d K^s(d)^2` and the same shift `K^s(d0)`, hence total SNR `2/(L * QOFF^2) = 19668992/(3481 L) ≈ 5650.7/L`, which is larger. The consequence below is therefore stated for chi-quadratic (and more generally for quadratic forms whose null per-position variance is at least `s0^2`); other translation-invariant quadratic forms need their own null-variance bound.

[judgement] Consequence (chi-quadratic class). One such statistic per read spreads a total squared signal-to-noise of `672.65/L` over the `L - 1` candidate lags. Deciding every lag with error `1/L` needs per-lag signal-to-noise of order `ln L` summed over reads. A method with `q` chi-quadratic statistics per read on `m = Theta(L(u + ln L))` reads therefore needs `q = Omega(L/c)`. That is `L` independent kernels, which costs `Theta(L^2)` per read if each is evaluated separately, or one all-lag correlation (`AC`). So an `O(nL)` proposer through this chi-quadratic pair-statistic route needs an `O(L)` all-lag correlation per read. That is the open word-RAM convolution question; [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) §5.2 records the same conditional obstruction, and this is not a lower bound. Batching does not help: correlating a sum of `B` reads with random signs adds `B^2` cross terms of the same size, so its SNR equals one read's [proved arithmetic, same variance count].

**Relation to Proposition OB.** [proved, imported] Proposition OB bounds single-read placement by `(3.7736 f + 0.6932)/ln L`. Lemma U never places a read, so OB does not apply. The two results together say that for sparse near-constant words the only route is aggregate, and that the aggregate route is a convolution.

## 7. Item (iii): is `f` bounded?

[proved] No bound beyond `f <= L/8` is needed by Theorem SNC. The batch sizes and the read constant do not depend on `f`: the `f`-terms of Lemma VB are absorbed by `f <= L/8` in `K`. The work per `B2` read is 6 `AC` calls whatever `f` is. So `SPREAD`-type words with `f` up to the bound `1450` of map v2 Proposition SPREAD (`f <= L/8 = 32768` at `L = 262147`) are covered whenever they have UD. Random gap sequences with gaps at least `klog(L) = 55` at `L = 262147` had UD in 20/20, 20/20, 20/20 trials for `f = 3, 10, 100` and 3/3 trials for `f = 1450` [numerical: verifier [J]]. [judgement] The 3-deck route of Lemma BIS for words without UD is polynomial in `f` per read and exponential in `f` for the search, so it is acceptable only for a fixed `f <= F`; `N*` does not grow with `f`, so a growing `f` cannot be paid for.

## 8. Item (iv): beyond near-constant words

### 8.1 Near shifts coprime to `L` are few-run words in disguise

**Lemma MULT.** [proved; verifier [I], exact read laws at `L = 5`] For `g in Z_L^*`, the permuted read `Y'_j = Y_{g j}` of `S` has exactly the law of a read of `W = S o mu_g`.

*Proof.* `Y'_j = K(S_{R + g j}) = K(W(g^{-1} R + j))`. Here `g^{-1} R` is uniform and the noise stays independent across positions. ∎

**Proposition COP-RUNS.** [proved; verifier [I], 63,972 (word, `g`) cases] For every `g != 0`, put `e = gcd(g, L)` and `W_i(y) = S(i + g y)` for `0 <= i < e`, `y in Z_{L/e}`. Then `D(S, g)` equals the total number of breaks `W_i(y) != W_i(y + 1)` over the `e` coset words. In particular, for a unit `g`, `D(S, g) = D(S o mu_g, 1)`: a near shift coprime to `L` with `D(S, g) = r` makes `S o mu_g` a word with `r` runs.

*Proof.* `x = i + g y` runs over `Z_L` exactly once as `(i, y)` runs over `[0, e) x Z_{L/e}`, and `S_x != S_{x+g}` is `W_i(y) != W_i(y + 1)`. ∎

So the COP family of [near-power-proposer-506.md](near-power-proposer-506.md) (a near shift `g` with `gcd(g, L) = 1` and `D(S, g) < tau_0(L)`) is exactly the set of multiplier images of words with fewer than `tau_0(L)` runs [proved]. Examples:

* `SPREAD2` with `g = 131000` becomes `C C A^{L-2}`, a two-run word [proved: verifier [J]].
* An odd near square (near shift `(L-1)/2 = -2^{-1}`) is `W o mu_{-2}` for a few-run `W` [proved].

The near-power note's judgement that rotation-invariant statistics "need about `L^2` reads" (its §8.3) concerns single-placement counts. With placement averaging, the all-lag counts need `O(L(u + ln L))` reads (Lemma B). The cost is work, not reads [proved, Lemma B; consistent with the `FMARK` note's Proposition PA].

[judgement] A remark on `SPREAD2`: once `g* = 131000` is known, the 9-mer decoder lists `C C A^{L-2}` in `O(nL)` (map v2 Proposition TR covers two-run words). The whole difficulty is finding `g*`, which is again an all-lag problem: `D(S, s) = 4 - 2[s = ±x1]`, a gap of 2 among `L - 1` lags.

### 8.2 The few-run and COP classes

`H_COP(L)` contains `SPREAD2` (`W* = C C A^{L-2}`, `T = {L - 1, 1}`, `c_T(2) = 1`). It also contains the odd near square `S = W o mu_{-2}` with `W = A^150 C^60 A^120 C^71` at `L = 401`. That word has `D(S, 200) = 4 < tau_0(401) = 90` and `g*(S) = 200`. `S o mu_200` is `W` or its mirror, which has UD on transitions. `S` has no once-occurring `klog(401)`-window [proved: verifier [J]]. So this `S` lies outside `H_NP0` [imported: Proposition COP] and outside `H_FM` [proved: Definition FM needs a once-occurring window]. Its status in the remaining `h = L` rows is [judgement], as for `SPREAD2` in map v2. The four-run word `W` itself has every `klog`-window at least twice [proved: verifier [J]]. It is not 9-mer rigid [proved: with all runs at least 9, `A^x C^w A^z C^y` has the same cyclic 9-mer spectrum, and it is not a rotation of `A^x C^y A^z C^w` when `x != z` and `y != w`]. Its status in the other `h = L` rows is open in the same sense [judgement].

### 8.3 Near-periodic words with period dividing `L` (`p | L`)

[judgement, sketch] Write `S ≈ V^{L/p}` with `V` primitive. Then:

1. Each read can be aligned modulo `p` in `O(L)`: take the per-residue majority letter and match it against the rotations of one reference `V^` by string search. This is not single-read placement: only `R mod p` is found, which needs `ln p` nats, and the periodic background supplies them (Proposition OB's periodic variant bounds only the full placement).
2. After alignment, `chi_j = sum_{b != V^_{j mod p}} M(b, Y_j)` is the defect indicator relative to the periodic background, and Lemmas U, VB and RC apply with translations restricted to `p Z_L`. The residue of `p0` is read from anchored one-point counts.

What is not proved is the conditional bias. The phase estimate is a function of the same read, so `chi` is unbiased only on the event that the phase is right. The bias is at most `L` times the misalignment probability, and it must stay below `1/(4L)`. That asks for `L/p >= C ln L` copies and at most `L/(Cp)` defects per residue class. Writing this out is the recommended next packet (b). The obstruction of §6 is the same: all-lag correlations per read.

### 8.4 Long runs: where single-read placement is possible again

[judgement] Proposition OB is driven by single-letter defects (about 3.77 nats each). A few-run word whose runs are all longer than `C log L`, with run lengths that are not close to a cyclic shift of themselves, has transitions that a sliding-window test finds in each read in `O(L)`, up to `O(1)` jitter. Its rotation then follows by matching run lengths, and the reads vote. This would give an `O(nL)` proposer for the long-run part of `H_COP` without any length cap, through Lemma MULT, if `g*` can be found cheaply. For long runs the gaps between `D(W, 1)` and `D(W, s)` at other units are of order the run length, so far fewer stage-0 reads suffice [judgement].

## 9. Members, and the change to the map

**Members.** [proved unless marked]

| Word | `L` | In | Outside |
| --- | --- | --- | --- |
| `SPREAD2` = `C A^{130999} C A^{131146}` | 262147 | `H_N` (`f = 2`, UD at 131000); `H_COP` (`W* = C C A^{L-2}`) | outside every fast `h = L` row per map-v2 Proposition SPREAD [imported: map v2, unaudited/unmerged in this worktree; R-SNC-1; except `H_ACAG^bal`, judgement]; in `C2odd`, not fast [imported] |
| Proposition SPREAD's family with UD (`f = 2`; half circle; Sidon; generic gaps [numerical]) | prime `> 4^9` | `H_N` | the same rows per map-v2 Proposition SPREAD [imported: map v2, unaudited/unmerged in this worktree; R-SNC-1] |
| near-constant words with fewer than `d_FM(L)` defects in every `klog(L)`-window, UD, `f <= L/8` | `>= 400` | `H_N` | `H_FM` [imported: Lemma 1.2 of the `FMARK` note] |
| `W o mu_{-2}`, `W = A^150 C^60 A^120 C^71` (odd near square) | 401 | `H_COP` | `H_NP0` (COP), `H_FM` |
| `a^{L-1} c` | any | not `H_N` (`f = 1`) | listed by `ONEDEF0` |
| quadratic residues mod 11 as defects | 11 | not `H_N` (no UD) | (`L < 400`, `SHORT`) |

**The map change** (to be applied to map v2 when/if it is merged; no merged note is edited here; R-SNC-1: map-v2-only claims below are unaudited/unmerged-in-worktree).

1. **Two new rows** at `h = L`, `L >= 400`. `SNC-N`: class `H_N(L) ∩ {L <= 2^4105}`, `c_q = 2^4140`, `O(nL)`, (I) direct, [proved]. `SNC-COP`: class `H_COP(L) ∩ {L <= 2^4101}`, `c_q = 2^4140`, `O(nL)`, [proved]. With (FFT) the caps become `log2 L <= 2^4105` and `log2 L <= 2^4101`. The family constant `C` is unchanged by adding these rows (the read constants are below the existing `2^4140` scale) [proved arithmetic]. The resulting family count `k=48` (`41` in the minimal family) is a map-v2-only claim (unaudited/unmerged in this worktree; R-SNC-1). What the merged v1 map already supports is the formula `C_LO(k)=1.75e13*k` and LC-K for `k<=128` [imported: list-completeness-map-506.md, merged/audited], hence `C_LO(48)=8.4 x 10^14` is arithmetic-only and `k <= 128` would keep Proposition LC-K if that family count is confirmed.
2. **`U(a) ∩ R0`** loses `H_N ∩ {L <= 2^4105}` and `H_COP ∩ {L <= 2^4101}` [proved, set algebra]. In particular `SPREAD2` is listed below the cap. The statement "every member of Proposition SPREAD's family with UD at `L <= 2^4105` is listed" is a map-v2-only row-membership claim (Proposition SPREAD / SPREAD row are unaudited/unmerged in this worktree; R-SNC-1) except for the `SPREAD2`/UD cases checked here. Uniformly, `U(a) ∩ R0` still contains those families above the cap, and the near-constant words without UD at every length [proved, set algebra]. So `U(a)` is still nonempty as a uniform statement, and milestone 2 is still open.
3. **Witness table of map v2 §3.2** (map-v2-only, unaudited/unmerged in this worktree; R-SNC-1): `SPREAD2` moves from "open" to "listed below `2^4105` by `SNC-N`; open beyond". The COP near powers and the odd near squares with UD on the transitions of `S o mu_{g*}` move the same way under `SNC-COP`.
4. **Next steps of map v2 §6, item 1** (map-v2-only context; R-SNC-1): replace "Wanted: an `O(nL)` statistic ..." by "Proved below the length cap (Theorems SNC, COP). Uniformly, it needs an `O(L)` all-lag correlation per read (Proposition QS); the rest of the pipeline (Lemma RC) is `O(L)` per read".
5. **Stale line** (context only): the near-power note §8.3's "need about `L^2` reads" should read "need `O(L(u + ln L))` reads with placement averaging, and an all-lag correlation per read in work".

[judgement] The honest weight of item 1: the caps are far beyond any physical size and beyond the contest residual `U(b)` (`2^4137.8`) only under (FFT). Under (I) the cap `2^4105` lies below `U(b)`'s start, so between `2^4105` and `2^4137.8` these words are resolved by the contests but not listed. The new rows should be counted the way LO-CP is counted: as a constant-size statement, not as progress on the uniform obligation.

## 10. Verifier

`verify_506_spread_near_constant_proposer.py` (standard library; `python3 -I`; about one minute). It prints `OK: ...` lines and exits 0. With `--mutate` it sets the `B1` constant `gamma` to 1 and anchors on a lag with count 2; checks [D] and [E] then fail and it exits 1.

* **[A]** exact moments, ranges and affine identities of `chi`, `chiT`, `tau3`, the agreement estimator, and `M` (§2.1).
* **[B]**, **[C]** Lemma U and Lemma VB: exact conditional means and variances, for several rotations, by enumerating all `4^6` noise patterns, on 868 statistics of types N, T and A0.
* **[D]** the batch constants `K`, `gamma` and `s` of §2.4, the quantity counts `Q <= 2^{b+s}`, the read and `AC`-call ratios (safe ceilings 44.16 and 209.74 for N; 263.96 and 3928.24 for COP; R-SNC-3 exhaustive `L=400..65536` + `2^k+1` + analytic tail), and `c_N = 2.1 x 10^10`, `c_COP = 3.93 x 10^11` per unit of `Lambda`.
* **[E]**, **[F]** Lemma RC(N) and RC(T) by brute force from exact statistics.
* **[G]** Lemma 1.1; aperiodic sets without UD.
* **[H]** 3-decks at prime `L <= 13` (complete) and composite `L in {8, 9, 10, 12, 14}` (collisions at 12, 14); Lemma NZ by exact cyclotomic division; the colored lemma at `L = 7`; mirror pairs.
* **[I]** Lemma MULT (exact read laws); Proposition COP-RUNS.
* **[J]** members: primality and `klog` of 262147, `SPREAD2` in `H_N` and `H_COP`, random `SPREAD`-type sets (UD), the four-run word and the odd near square at `L = 401`, `tau_0(401) = 90`.
* **[K]** Proposition QS: exact null variance and mean shift for random kernels at `L = 5`.
* **[L]** a full simulation of `SNC-N` at `L = 401` and `u = 3` with the theorem's batch sizes (`m1 = 38496`, `m2 = 115889`), for `f = 2` (`{0, 200}`) and `f = 3` (three letters). Both recover a rotation. Also the undersampled stage-1 counts and the pooled background letter at `f = L/8` [numerical].

## Ledger

**Question.** At `h = L`, for near-constant words with spread defects (and the other near-periodic words whose near shifts generate a large group), is there a placement-free `O(nL)` proposer with exact constants, failure probability and worst-case time? The packet's items: (i) read cost of all-lag pair counts and whether subsampling is affordable; (ii) reconstruction from the difference multiset, homometric sets, triple correlations; (iii) whether `f` must be bounded; (iv) generalization to near-periodic words.

**Result.**

* Theorem SNC [proved]: `SNC-N` is worst-case `O(nL)` on every input and raw-complete on `H_N(L) ∩ {lambda(L) <= Lambda}` (some letter's defect set, `2 <= f <= L/8`, has a unique difference) with `c_N = 2.1 x 10^10 Lambda` and failure `3 * 2^{-u-2}`. With direct correlation the cap is `L <= Lambda`; with (FFT) it is `log2 L <= Lambda`. At `c_q = 2^4140` (no change to `C`), `Lambda >= 2^4105`.
* Theorem COP [proved]: `SNC-COP` does the same on `H_COP(L)` (the best unit near shift turns `S` into a few-run word with a unique transition difference) with `c_COP = 3.93 x 10^11 Lambda`.
* Lemma RC [proved]: with a unique difference, the anchored three-point counts spell the genome in `O(L)`, uniformly in `f`.
* Lemma BIS with Lemma NZ [proved]: at prime `L`, the colored 3-deck determines every near-constant word; at composite `L` 3-decks collide (`L = 12, 14`).
* Lemma MULT and Proposition COP-RUNS [proved]: every near shift coprime to `L` is exactly a few-run word under a multiplier, and permuted reads are exactly its reads.
* Proposition LOGTRADE [proved]: a log factor trades against the read constant on a length cap, uniformly for any branch.
* Proposition QS [proved]: every translation-invariant quadratic read statistic carries total SNR `672.65/L` over all lags.
* Lemma 1.1 [proved]: UD implies primitive; UD holds for two defects (`2d != 0`), half-circle sets and Sidon sets.

**Epistemic class.** Proved here, unaudited; exact rational checks for every constant; brute-force checks of the combinatorial lemmas on small `L`; one full-threshold simulation at `L = 401` [numerical]. (FFT) is an assumption [judgement: standard]. Lemma NZ(c) is imported from the literature (Lam–Leung) and checked only on small `L`. `X5(3)`, Lemma S, Propositions OB, COP and SPREAD, and Lemma 1.2 of `FMARK` are imported at their audited (or, for map v2, unaudited) scopes.

**Evidence.** This note; `verify_506_spread_near_constant_proposer.py`; [full-length-marker-proposer-506.md](full-length-marker-proposer-506.md); [almost-constant-proposer-506.md](almost-constant-proposer-506.md); [near-power-proposer-506.md](near-power-proposer-506.md); [sepgen-506.md](sepgen-506.md); [composition3-promise-506.md](composition3-promise-506.md); [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md); [full-read-bl-pairlist-506.md](full-read-bl-pairlist-506.md); [subsampled-exact-contest-506.md](subsampled-exact-contest-506.md); `list-completeness-map-v2-506.md`.

**Failed approaches.**

* Subsampling the FFT by `log L` with a fixed constant: the pair stage needs `Theta(L(u + ln L))` reads, so the budget fails as `L -> infinity` (§6).
* Block-binning the read (block length `beta`) and FFT at length `L/beta`: the noise variance per coarse lag grows by `beta`, which costs `beta` times the reads [proved arithmetic: `(L/beta)` block pairs of variance `beta^2 s0^2`].
* Folding modulo `q` (aliasing): the same factor `L/q` in variance.
* Interval (prefix-sum) group testing over lags: one interval of `ell` lags costs `O(L)` but has variance `ell` times larger, so it needs `ell` times the reads.
* Batching reads with random signs before correlating: the SNR equals one read's.
* Consecutive-gap statistics of the non-background letters: the true pair at distance `>= klog L` is almost never consecutive (`(19/20)^d`).
* Pair data alone: mirror-blind (`P` versus `-P`); 682 non-rotation mirror pairs at `L = 11`.
* The full 3-deck at composite `L`: incomplete (collisions at `L = 12, 14`).

**Recommended next packet.**

* (a) Audit Theorems SNC and COP, with attention to Lemma VB's touch counts for type T, the `d0 = 1` anchor (`tau3`), the guard arithmetic, and the claim that Lemma RC needs only the pair stage to be all-lag.
* (b) Near-periodic `p | L` (§8.3): write the mod-`p` alignment with its conditional-bias bound, and extend Theorem SNC to defects relative to `V^{L/p}`.
* (c) Long-run few-run words (§8.4): a per-read transition-placement proposer, through Lemma MULT, with no length cap. This is the one part of the COP family where Proposition OB does not bite.
* (d) Uniform `O(nL)`: either an `O(L)` all-lag correlation for the specific sparse-plus-noise vectors that occur (one marked letter in twenty), or a proof that every method below the convolution cost needs `omega(N*)` reads. Proposition QS is the starting point for the latter.
* (e) Non-UD near-constant words at prime `L`: a polynomial inversion of the 3-deck restricted to `D x D` (Lemma BIS gives uniqueness).

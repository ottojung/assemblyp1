# Full (P-sound) settled for the two abstaining X9' long-read branches: both refuted (#506 milestone 2, `L >= 400`)

Status: **research note, independently audited** in `x9-certified-length-frontier-audit-506.md` (`59f4e60`): both refutations pass with display repairs. Thm 2.2: `S` is in `C_506` with probability >= 1/2 (the non-counterpart union bound should be stated as `2^-49963`, not `< 1`); the random construction gives a fixed word, which is enough because (P-sound) is universal over truths; wrong-verified probability is `0.916875 > 9/10`. Thm 3.3: the displayed C-offset table omits a `u - 300` term for `u >= 300`; the conclusion is unaffected. Neither X9' branch is to be scheduled. Earlier status: **research note, new counterexamples proved here conditional on the audited imports named below; not independently audited.** Session 49, 2026-12-12, branch `research/506-s49-x9fin2-20261212`, based on `origin/research/506-s49-x9fin-20261212` at `95ed4052` (which is based on `origin/optimal-noisy` at `55a9e05`). It continues [x9-certified-length-frontier-506.md](x9-certified-length-frontier-506.md), which left full (P-sound) open for both `out_sep^{abst,L}` and `out_gap^abst`, with the exact remaining events stated there. Exactly `epsilon = 1/20` symmetric substitution; no other noise rate. No Lean; no manuscript change. Milestone 2 is **not** claimed.

Controlling plan and scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner directive 2026-12-08; issue #506; milestone 2: exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Companion finite check: [`verify_506_x9_certified_length_frontier2.py`](verify_506_x9_certified_length_frontier2.py) (standard library only; exact integers and `Fraction`s; no floating point in any assertion; no randomness). It checks the finite numerals, exponent bounds and the small-analogue pattern enumeration; it does not check the analytical steps.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `out_sep^{abst,L}` full (P-sound) | **REFUTED here** (Sec. 2): a probabilistic `XX'` construction at `L = 100000`, `h = 220000` in `C_506` with exactly one close counterpart start per anchor, in-band wrong certificate `hhat = 110000 in [L+1, 6L/5)`, and deterministic generator completion, wrong-verified with probability `> 9/10` at `u = 3` for every finite constant. This also refutes the structural alternative: two close starts do **not** force `h <= 2L`. |
| 2 | `out_gap^abst` full (P-sound) | **REFUTED here** (Sec. 3): an explicit sparse word at `L = 400`, `h = 800` in `C_506`; **every** count-2 pattern (the only test-passing count at `h = 2L`) has identical length-`L` occurrence windows (positive multiplicity margin at every offset), discovery selects a count-2 marker, certification returns `H = L`, and recovery emits a wrong verified word with probability `>= 903/1024 > 1/8` at `u = 3` for every finite constant. |
| 3 | Composition (`U_aud'''`, final constant) | **UNCHANGED** (Sec. 4): neither branch is proved (P-sound) — both are refuted — so neither is scheduled, and `U_aud'''`, `C = 2^4149` are as in [x9-word-soundness-506.md](x9-word-soundness-506.md) Theorem 6.1. The conditional restatement of packet item 3 does not trigger. |
| 4 | Milestone 2 / Lean / manuscript | **NOT CLAIMED / NOT DONE / NOT CHANGED** |

Reading note: the refutations defeat the two named repaired branches. They are not impossibility proofs for other branches or selectors, and no lower bound is claimed. (P-complete) on the home classes `H_sep` / `H_gap` ([x9-branch-repair-506.md](x9-branch-repair-506.md) Propositions 3.1, 4.1) is untouched: both new truths lie outside the home classes.

## 1. Setting and imports (source facts)

The branches are those of [x9-certified-length-frontier-506.md](x9-certified-length-frontier-506.md) Secs. 2-3, built on the AB inventory of [x9-branch-repair-506.md](x9-branch-repair-506.md) Sec. 1.2 (every fallback path abstains; per-group marks for fallback lengths; strict Boyer-Moore majorities), emitting `(g, (0,g,spectrum(g),()))` under tag 0 of the shared `VERIFY_u` ([shared-verify-composition-506.md](shared-verify-composition-506.md) Sec. 2; Definition P/V in [composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2). `out_sep^{abst,L}` additionally abstains if the certified length is `L`. Home-class constants are unchanged: `N_sep = 2^21 L^3 u`, `c_sep = 2^21*52500`; `N_gap = 2^30 L^3 u`, `c_gap = 2^30*52500`.

For fixed `(B,L)` the class `C_506(B)` is finite, so `N*(B,L,2^-u)` is a finite integer ([x9-word-soundness-506.md](x9-word-soundness-506.md) Sec. 1.2). A (P-sound) refutation therefore has the form: one truth `S in C_506` at one `L >= 400`, and for every finite `C_0` an explicit finite `n_min` such that for every `n >= max(C_0 N*(B,L,2^-3), n_min)` (with `B = |S|`) the wrong-verified probability at `u = 3` exceeds `1/8`.

Channel constants: `epsilon = 1/20`, `lambda = 14/15`, `p0 = epsilon(1+lambda) = 29/300`. The corrected far-shift threshold of [x9-certified-length-frontier-506.md](x9-certified-length-frontier-506.md) Sec. 1 is, with `b = ceil(log2 L)` and `a = ceil(sqrt(16Lb))`,

```
theta_c = (2 + lambda) a / lambda^2 + L/10.
```

## 2. Separated branch: refutation at `h = 2.2L`

### 2.1 The construction

Fix `L = 100000`, `hhat = 110000`, `h = 2*hhat = 220000`; then `hhat in (L, 6L/5)`, `b = 17`, `a = 5216` (verifier block A). Let `X = (X_x)_{x in Z_hhat}` be iid uniform letters, and for each `x` independently either keep `Y_x = X_x` (probability `749/750`) or redraw `Y_x = Z_x` uniform independent (probability `1/750`). Put `S = X Y` as a circular word of length `h`. Per coordinate `Pr[Y_x != X_x] = (1/750)(3/4) = 1/1000` and `Pr[Y_x = X_x] = 999/1000`; each `Y_x` is uniform and the triples `(X_x, E_x, Z_x)` are independent across `x`.

Write `d_s(a0) = Hamming(W_{a0}, W_{a0+s})` for the clean length-`L` windows of `S`.

**Lemma 2.1 (properties; proved here).** With probability at least `1/2` over `(X,E,Z)`, the word `S` satisfies:

1. all `h` length-`(L-1)` windows are distinct; hence `S` is primitive and `S in C_506`;
2. for every anchor `a0`, the counterpart distance satisfies `d_hhat(a0) <= 300`;
3. for every anchor `a0` and every shift `s notin {0, hhat}`, `d_s(a0) >= theta_c + L/10`.

*Proof.* (3) Fix `a0, s` with `s mod hhat != 0`. Each of the `L` aligned letter pairs compares positions whose coordinates mod `hhat` differ, hence two independent uniform letters (each letter is a function of a distinct coordinate triple); so `E d_s = 3L/4`. As a function of the `3*hhat` independent variables, `d_s` has bounded differences: changing `X_x` moves at most the two positions `x, x+hhat`, each in at most two aligned pairs, so `c <= 4`; changing `E_x` or `Z_x` moves only position `x+hhat`, so `c <= 2`. Hence `sum c_i^2 <= (16+4+4) hhat = 24 hhat`, and McDiarmid with `t = 3L/4 - theta_c - L/10 > 0` gives failure `<= exp(-2t^2/(24 hhat)) <= exp(-200)` (verifier block A) per pair; the union over `< h^2 < 2^36` pairs is `< 2^-160`.

(2) The counterpart distance at `a0` is the defect count over `L` distinct coordinates (the window meets each coordinate mod `hhat` at most once since `L < hhat`): `Bin(L, 1/1000)`, mean `mu = 100`. Multiplicative Chernoff at `300 = 3 mu` gives `<= exp(-100)` per anchor; union over `h` anchors `< 1/4` (verifier block A).

(1) Length-`(L-1)` windows at starts `u != v`. If `v - u = hhat (mod h)` (counterpart pair), equality needs `Y_x = X_x` at `L-1` distinct coordinates: probability `(999/1000)^(L-1) <= 2^-99` (verifier block A: `(1000/999)^1000 >= 2`), union over `hhat` pairs `< 2^-80`. Otherwise let `delta0 = (v-u) mod hhat != 0`. Equality imposes `L-1` letter equalities between coordinate pairs `{c(u+t), c(v+t)}` with distinct coordinates in each pair. Greedily select pairs with pairwise disjoint coordinate pairs: each selected pair meets at most 4 pairs (each coordinate occurs in at most one left and one right window position), so at least `(L-1)/4` pairs are selected; their equality events are independent with probability `1/4` each, giving `<= 4^{-(L-1)/4}` per start pair, union `< h^2 4^{-(L-1)/4} < 1` (verifier block A). Total failure `< 1/2`, so such an `S` exists.

Distinct `(L-1)`-mers make the spectrum graph a simple directed cycle (one outgoing and one incoming edge per vertex), whose only Euler circuits up to rotation spell `S`: the own-length fibre is a singleton. A nontrivial period would repeat an `(L-1)`-window, so `S` is primitive. `[]`

Note the contrast with the one-defect words probed in [x9-certified-length-frontier-506.md](x9-certified-length-frontier-506.md) Sec. 2.2: a *constant* defect rate `1/1000` destroys every exact window repeat (probability `(999/1000)^L`), while the counterpart Hamming distance `~ L/1000` stays far below `theta_c ~ 0.276 L` at `L = 100000`.

### 2.2 The length stage certifies `hhat`

Run the separated length stage of [separated-length-certificate-506.md](separated-length-certificate-506.md) Secs. 2-3 at exponent `t = 3`: `g = 5` groups of `m = 2^18 L^3` reads, success test `Hamming(R,Y) <= p0 L + 2a` against a fresh anchor `R` with latent start `a0`. Conditional on the good-anchor event `|Hamming(R,W_s) - (epsilon L + lambda d_s(a0))| < a` for all `s` (failure `<= 2h exp(-2a^2/L) <= 1/64`; verifier block A), a fresh read from start `s` has mean score within `lambda a` of `p0 L + lambda^2 d_s(a0)`, because `E[Hamming(R,Y)|R,s] = epsilon L + lambda Hamming(R,W_s)` and `epsilon(1+lambda) = p0`.

On the Lemma 2.1 event the margins are (verifier block A, all Hoeffding exponents `> 500`): self start `margin >= (2-lambda)a`; counterpart start `margin >= (2-lambda)a - lambda^2 * 300 > 0`; far starts `margin >= lambda^2(theta_c + L/10) - lambda a - 2a > 0`. Hence every close success probability is `>= 1 - e^{-500}` and every far one `<= e^{-500}`, so the one-read success probability `p` satisfies `|p - 2/h| <= 3 * 2^-500` (the two close starts are `a0` and `a0+hhat`).

Conditional on a good anchor, Chebyshev at deviation `p/(4h)` fails with probability `<= 16h^3/m < 1/1000` (verifier block A, using `p >= 1/h`). On the intersection event (per-group failure `<= 1/64 + 1/1000`), the exact endpoint check of verifier block B gives `|1/z - hhat| < 1/2`, so the group outputs exactly `hhat = 110000 in [L+1, 6L/5)`, a genuine (non-fallback) in-band value. The union bound over the five groups puts all five outputs at `hhat` with probability `>= 1 - 5(1/64 + 1/1000) > 9/10`; Boyer-Moore then selects `hhat`. The `L`-abstention rule does not fire (`hhat > L`).

### 2.3 The generator completes

On the independent second half, the near-full generator of [separated-alignment-506.md](separated-alignment-506.md) Sec. 2 runs at proposed length `hhat` and confidence exponent `5`: `b_hhat = 17`, `m_gen = 96*17 = 1632`, `g_h = ceil(5/17) = 1` (verifier block A). Take `n_min` to be 4 times the maximum of the explicit guard products of the two stages at `(L,3,hhat)` (length guard `(m+1)g`; generator read/work guards `(m_gen+1) g_h hhat` and `97 hhat (7 + b_hhat)`), so both half-block guards pass. For every read tuple the generator then completes on its main path: every placement comparison is defined (overlap of two length-`L` arcs on the `hhat`-circle is at least `2L - hhat = 90000 > 0`), a minimizer placement exists, the consensus letter at each position is defined (the source defines `A` at an uncovered position; this is part of the main-path definition, not one of the S4/S5 fallback rows of the AB inventory), and Boyer-Moore over the single group ends with counter `1`. No fallback path is taken, so the AB wrap emits `(g, (0,g,spectrum(g),()))` with `|g| = hhat != h`: tag-0 verified and wrong.

**Theorem 2.2 (proved here).** Let `S` be a word supplied by Lemma 2.1 (`L = 100000`, `h = 220000`, `B >= h`). For every finite `C_0` and every `n >= max(C_0 N*(B,L,2^-3), n_min)`, `out_sep^{abst,L}` returns a tag-0 verified word that is not a rotation of `S` with probability `> 9/10 > 1/8` at `u = 3`. Hence `out_sep^{abst,L}` does not satisfy full (P-sound) for any finite constant.

*What this defeats.* Exactly (P-sound) of `out_sep^{abst,L}`, and the structural claim that two close starts force `h <= 2L` (here every anchor has its counterpart close at distance `<= 300 <= theta_c`, yet `h = 2.2L`). It does not defeat (P-complete) on `H_sep` (the truth has `h >= 6L/5`, outside the home band), linear time, or any other branch. Any repair must suppress wrong in-band certificates with `m_a = 2` at `h > 2L`, not only at `hhat = L`.

## 3. Gap-marker branch: refutation at `L = 400`, `h = 2L`

### 3.1 The word and its fibre

Let `L = 400`, `a = 300`, `h = 800`, and let `S` be the length-800 word with `C` at positions `0, 300, 600` and `A` elsewhere (circular consecutive-`C` gaps `300, 300, 200`).

**Lemma 3.1 (`S in C_506`; proved here).** `S` is primitive with singleton own-length `400`-spectrum fibre. Its length-400 windows have `C`-count `1` or `2` (400 windows each); the 2-`C` windows have `C`-distance `300` (200 windows) or `200` (200 windows).

*Proof.* A-runs have lengths `299, 299, 199 < 400`, so no window has 0 `C`s. Three `C`s span two consecutive gaps, at least `200+300 = 500 > 400`, so no window has 3 `C`s. For a gap of length `delta < 400`, exactly `400 - delta` windows contain that adjacent pair (and no third, by the previous sentence), giving the stated counts (`2*(400-300) = 200`, `1*(400-200) = 200`; verifier block C).

Let `T` be any length-800 word with the same window multiset. Summing `C`-counts over all windows counts each position exactly 400 times, so `#C(T) = 3`. For each `delta < 400`, the number of windows with exactly two `C`s at distance `delta` equals `m_delta (400 - delta)`, where `m_delta` is the number of `T`-gaps equal to `delta` (each such adjacent pair lies in exactly `400-delta` windows, none containing a third `C` since the spectrum has no 3-`C` window; conversely every 2-`C` window exhibits a consecutive pair). Spectrum equality gives the same counts as `S`, hence `m_300 = 2`, `m_200 = 1`, `m_delta = 0` otherwise. The gaps `< 400` already sum to `300+300+200 = 800 = h`, so `T` has no gap `>= 400` and its circular gap sequence is a rotation of `(300,300,200)`: `T` is a rotation of `S`. Primitivity: a period shift would preserve the `C`-set `{0,300,600}`; the shift must lie in `{0,300,600}`, and shifts `300, 600` move `600` (resp. `300`) to `100`, not a `C`. `[]`

### 3.2 Every count-2 pattern has identical occurrence windows

Patterns are those of [gap-elimination-markers-506.md](gap-elimination-markers-506.md) Sec. 3: `r <= 3` offsets `0 = d_1 < ... < d_r <= floor(9L/10) = 360` with letters; `c(P)` is the occurrence count in `S`.

**Lemma 3.2 (classification; proved here).** If `c(P) = 2` then the two length-400 windows at the occurrences of `P` are identical words. Consequently at every offset `x in Z_400` some letter has multiplicity `k = 2`, and `2kL - cH = 800 >= cH/8` at `H = L`: the positive-margin criterion of [x9-certified-length-frontier-506.md](x9-certified-length-frontier-506.md) Lemma 3.1 holds at every offset.

*Proof.* If `P` has no `C` letter it is all-`A` (a `G`/`T` letter gives count 0): occurrences are starts avoiding the `C`-set at all `r` offsets, at least `800 - 3r >= 791 > 2`. So `P` has a `C` at some offset `u <= 360`, and occurrences lie in `T_u = {-u, a-u, 2a-u} (mod 800)`. The `C`-offsets inside the length-400 window at `c_i - u` (for `c_i in {0,a,2a}`) are the values `(c_j - c_i + u) mod 800` below 400: for `c_i = 0`: `{u} cup {u+300 if u<100} cup {u-200 if u>=200}`; for `c_i = a`: `{u} cup {u+300 if u<100}`; for `c_i = 2a`: `{u} cup {u+200 if u<200}`. Hence the first two windows are equal when `u < 200`, and the last two are equal when `u >= 200` (all other letters `A`). Since pattern offsets are `< 400`, occurrence at a start depends only on its window, so the equal pair has equal occurrence status. Count 2 within the 3 candidates therefore forces exactly the equal pair, whose windows are identical. The exhaustive small analogue (`L = 20`) is in verifier block D. `[]`

### 3.3 Discovery, certification, recovery

*Discovery.* At `h = 2L` a count-`c` pattern has mean `c/800`. Against the test interval `[11/(16L), 5/(4L)]` with tolerance `u_tol = 1/(16L)`, the count-2 mean `1/L` passes with margin `> u_tol` at both ends, and every `c != 2` fails with margin `> u_tol` (`c=1`: mean `8/(16L)`; `c=3`: mean `24/(16L)`; verifier block C). The fixed-gap halving lemma of [gap-elimination-markers-506.md](gap-elimination-markers-506.md) Sec. 2 with good arms `= count-2` arms (nonempty: the pattern `C` at offsets `0, 300` has count 2) therefore selects a count-2 pattern except with probability `<= 3 * sum_j 2^{-(3+j+7)} <= 1/128` at exponent `3` (verifier block C). (Count-1 patterns do exist in `S` but fail the test at `h = 2L`; the lemma is applied to the test-passing set, which is the correct off-premise form.)

*Certification.* For the selected count-2 pattern of span `d <= 360`, `q = L - d >= 40`, the placement statistic of source Sec. 4 has mean `c/h = 1/L`. Conditional on the latent start its mean is `(#{occurrences in the placement interval})/q in {0, 1/q, 2/q}`, of variance `<= 2/(qL)`; the coordinate-overlap covariance term is `<= 9R^2/q` (`R = 8`, source argument unchanged), so `Var <= 577/q <= 5860/L`. Groups of `m = 2^14 * 5860 * L^3` reads give Chebyshev failure `1/64` at tolerance `1/(16L^2)` (verifier block C); on the good event `|1/z - L| < 1/2`, so each of the `7` groups returns the genuine in-band value `L` (no fallback mark), and Boyer-Moore majority selects `H = L` except with probability `<= 7/64`.

*Recovery.* At `H = L` every translation is admissible. For offset `x` and letter `a`, the translated statistic (any fixed admissible translation `tau`) has mean `k_{x,a}/h` where `k_{x,a}` counts occurrences whose extended-window letter at `x` is `a`: a clean match forces `s + tau` to be an occurrence of `P`, and by Lemma 3.2 both occurrences have the same letter `W*[x]` at `x`, so the means are `1/L` (correct letter) and `0` (others). With the source recovery block `m_rec = 482344960000` reads, Hoeffding at tolerance `1/(16L)` bounds each of the `<= 1600` queries by `2^-22`; union `< 1/1024` (verifier block C). On that event exactly one estimate exceeds `1/(2L)` at every offset, recovery completes on its main path, and emits the length-400 word `W*`.

The three stages use disjoint reserved blocks; conditioning successively, the wrong-emission probability is at least `1 - (1/128 + 7/64 + 1/1024) = 903/1024 > 1/8`, provided the reserved total fits `n`. Let `n_min` be that total at `(L,u) = (400,3)` (verifier block C computes it exactly; `< 10^17`).

**Theorem 3.3 (proved here).** For every finite `C_0` and every `n >= max(C_0 N*(B,L,2^-3), n_min)` with `B = 800`, `out_gap^abst` returns a tag-0 verified word that is not a rotation of `S` with probability `>= 903/1024 > 1/8` at `u = 3`. Hence `out_gap^abst` does not satisfy full (P-sound) for any finite constant.

*What this defeats.* Exactly (P-sound) of `out_gap^abst`. The mechanism is the overlapping identical-window pair of Lemma 3.2 — the case [x9-certified-length-frontier-506.md](x9-certified-length-frontier-506.md) Corollary 3.3 left open — realized here with *no* count-2 pattern escaping it. It does not defeat (P-complete) on `H_gap` (`h = 2L` is outside the premise band `3h < 4L`), linear time, or any other branch.

## 4. Composition

Nothing changes. Both branches now have full (P-sound) **refuted**, so neither is promise-certified and neither is scheduled. Packet item 3 (restate a branch as P-sound and P-complete if its P-sound is proved) does not trigger for either branch. The composition remains that of [x9-word-soundness-506.md](x9-word-soundness-506.md) Theorem 6.1:

```
U_aud''' = {L < 400} union R4 union W_R1 union H_gamma3
           union W_band union H7^2,
C = 2^4149   (unchanged).
```

The `(P-complete)` halves on `H_sep` / `H_gap` and their constants (`c_sep`, `c_gap`) are untouched and remain unscheduled; Definition P requires both halves for scheduling. The verifier re-checks `125 c_sep, 125 c_gap < 2^4148` (block E).

## 5. Finite verifier

`python3 docs/research/verify_506_x9_certified_length_frontier2.py` (exact integers and `Fraction`s; runs in under a second) checks:

* **A** Separated constants: `b = 17`, `a = 5216` exact ceil-sqrt; band arithmetic; `theta_c` and the McDiarmid exponent `> 200` at `sum c_i^2 <= 24 hhat`; the three success margins with Hoeffding exponents `> 500`; anchor bound `2a^2/L >= 544` and failure `< 1/64`; Chernoff numbers `mu = 100`, exponent `100`; `(1000/999)^1000 >= 2` hence counterpart `(L-1)`-mer bound `2^-99`; greedy bound `|T| >= (L-1)/4`; Chebyshev `16h^3/m < 1/1000`; generator constants `m_gen = 1632`, `g_h = 1`; explicit `n_min` bound.
* **B** Separated rounding: with `|p - 2/h| <= 3*2^-500`, the exact reciprocal endpoints satisfy `|1/z - hhat| < 1/2`.
* **C** Gap constants at `L = 400`: gap arithmetic and window distance counts; `K = 4141444`, `J = 22`; discovery margins for `c = 0..6`; halving failure `<= 1/128`; certification Chebyshev `= 1/64` and reciprocal bound; recovery `m_rec = 482344960000` and union `< 1/1024`; total probability `903/1024`; exact reserved-block total `n_min`.
* **D** Gap analogue at `L = 20` (exhaustive): primitive; window `C`-counts; distance counts `{15:10, 10:10}` and the reconstruction equations; **every** count-2 pattern (among all 10084 arms) has identical occurrence windows, including the target pattern `C` at offsets `(0,15)`.
* **E** Composition: `125 c_sep < 2^4148`, `125 c_gap < 2^4148`, `k+1 <= 16`, `C = 2^4149`.

## Ledger

* **Question.** (1) For `out_sep^{abst,L}`: either a truth in `C_506` with `h >= 2L+1` receiving an in-band wrong certificate and a main-path generator completion with probability `> 1/8` for every finite constant, or a structural proof that two close starts force `h <= 2L`. (2) For `out_gap^abst`: either a selected marker with positive multiplicity margin yielding a guaranteed wrong emission, or a proof that off its premise discovery selects only count-one markers or abstains. (3) Restate the composition only if it changes.
* **Result.** (1) **Refuted** (Theorem 2.2): probabilistic `XX'` construction at `L = 100000`, `h = 220000`, defect rate `1/1000`; Lemma 2.1 gives `C_506` membership (distinct `(L-1)`-mers), exactly one close counterpart per anchor (`<= 300 << theta_c`), all other shifts far (`>= theta_c + L/10`); the length stage certifies `hhat = 110000 in [L+1, 6L/5)` and the generator completes deterministically; wrong-verified probability `> 9/10` at `u = 3` for every finite `C_0`. The structural alternative is false. (2) **Refuted** (Theorem 3.3): explicit word at `L = 400`, `h = 800`, `C` at `0,300,600`; Lemma 3.1 gives `C_506` by gap reconstruction; Lemma 3.2 classifies count-2 patterns (all have identical occurrence windows, positive margin `2kL - cH = 800` at every offset); discovery/certification/recovery emit a wrong verified word with probability `>= 903/1024`. (3) Composition unchanged: `U_aud'''`, `C = 2^4149`; neither branch scheduled. No milestone completion, no lower bound, no Lean, no manuscript change.
* **Epistemic class.** New analytical constructions and lemmas (Lemma 2.1, Theorem 2.2, Lemmas 3.1-3.2, Theorem 3.3) conditional on audited imports at their scopes; exact finite arithmetic and one exhaustive small-analogue enumeration (companion script). Not an audit, not a Lean result.
* **Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; single-strand oriented uniform-start common-length reads; `N*` comparator knows `B` not `h`; `u >= 3`; Definition P with Definition V; the AB inventory and branch definitions of [x9-branch-repair-506.md](x9-branch-repair-506.md) and [x9-certified-length-frontier-506.md](x9-certified-length-frontier-506.md); standard Hoeffding/Chebyshev/McDiarmid/multiplicative-Chernoff inequalities as used in the audited source notes.
* **Evidence.** Proofs in Secs. 2-4; audited imports of Sec. 1; `verify_506_x9_certified_length_frontier2.py` (143 exact checks).
* **Failed approaches.** The structural claim "two close starts force `h <= 2L`" (false: Lemma 2.1's word has `h = 2.2L` with a close counterpart at every anchor). One-defect `XX'` words for the separated branch (exact window repeats destroy singleton-fibre uniqueness, as probed in the predecessor note; fixed by a constant defect rate `1/1000`). For the gap branch: relying on a single designated count-2 pattern (discovery could select another) — replaced by the classification Lemma 3.2 covering every count-2 pattern; and treating the (disjoint) identical-window impossibility of the predecessor note as covering overlapping pairs — the present word uses overlapping identical windows at separation `300 < 400`.
* **Recommended next packet.** (i) Independent audit of this note, especially Lemma 2.1's union bounds and McDiarmid differences, Lemma 3.2's window-offset table, and the adapted halving/certification steps. (ii) Any repaired separated branch must handle `m_a = 2` in-band aliasing at `h > 2L` (not only `hhat = L`); any repaired gap branch must distinguish identical-window count-2 aliasing at `h = cH`. (iii) The composition residuals (`X7'` general, `X8'` band, `X9'` general, `X10'`, `L < 400`) are unchanged and remain the open obligations.
* **Branch and commit.** `research/506-s49-x9fin2-20261212`, based on `origin/research/506-s49-x9fin-20261212` at `95ed4052`; this note and its verifier are committed on the branch (signed).

# Independent audit: long-genome-separated-proposer-506.md (length-adaptive window-separated proposer `LWSEP` for `h >= 2L` (Theorem LW), Lemma LW-B, Proposition COV, Corollary LW-1, Propositions ST-L and GB; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `long-genome-separated-proposer-506.md` (sha256 `d8f9f563e79203703baaacf8871cd2a9d44dcdb9fb5f44e2ab8df6d3bdf0fb2f`) and `verify_506_long_genome_separated_proposer.py` (sha256 `9b91fdcb5ec5c63b96d30da01cc25431bd555e48b95d19b72e9103363bb96a4a`), intended for `docs/research/`. They were read against a read-only clone of `origin/optimal-noisy` at `cb7f6336` (depth 80). At that commit the map, the near-repeat bootstrap note, the almost-constant (marker-relay) note and the near-power note (`NPOW`, `NPOW0`; `TWIN`, sepgen and `TWIN0` retired; fast family `k = 40`) are all merged. The originals were copied, not edited.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; `n` iid uniform-start oriented reads of length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B, L, delta)`; worst-case word-RAM `O(nL)`).
**Audit checker:** `verify_506_long_genome_separated_proposer_audit.py` (standard library, no shared code). It prints `OK: 22286 checks passed (audit blocks A-J)` in about 33 s. `--mutate` makes all 10 blocks fail and exits 1.
**Target verifier rerun:** `OK: 882614 checks passed (blocks A-H, L; tau_LW(1000, 2500) = 216, c_LW <= 1.6e6 (6.5e4 at L >= 400), 15 links)`, exit 0, in about 17 s here (the note says 12 s). `--mutate` fails all 9 blocks and exits 1.

## 0. Verdict

**PASS with repairs R-LW-1..R-LW-6.** Theorem LW is correct as stated. Its key step is Lemma LW-B: at a cap that is too small, a block refuses safely. That step holds.

* **Safety at too-small caps (Lemma LW-B).** On `E1_j ∩ E3'_j` a block outputs ⊥ or `canon(S)`. This holds at every scale `j <= j*(h)`, whatever the number of windows present. Both events are bounded without using `h <= H_j`. `E1_j` is a union over fewer than `M_j^2/2` read pairs, and `tau_j <= tau_{j*} <= dmin`. `E3'_j` is a union over at most `M_j/s_j <= 2H_j` heavy windows. The size check makes `E3'_j` enough: every cluster that survives has at least `s_j` reads, so its plurality is covered. The chain cannot close early on a near-repeat. On these events the words are exact true windows, and the `(L-1)`-windows are distinct (`dmin >= 2`). So a word has a successor only if the next window is present, and a successor-closed set of windows is all of `Z_h`. The audit checked this on every subset of windows of every small word with `dmin >= 2` (140294 cases). It also checked co-singletons and arcs of random planted near-repeats at `L = 30`. Finally it ran the block at the theorem's own `theta_1` on two members at `L = 200`, `h = 500` with `dmin = 118, 125 >= tau_2 = 108`. An arc of `H_1 = 400` windows that covers the planted copy is refused by the chain test, not by the cap. All windows at cap `H_1` are refused by the cap. All windows at cap `H_2` give `canon(S)`.
* **Error, time, read count.** The budget is `2^{-3.5g} + 2^{-3.70g} <= 2^{-u}`, exact for `3 <= u <= 1000`. The work is at most `(4/3) n` read–seed comparisons over all scales run. The loop stops by its own condition, and the default output `A^L` is an ordinary proposal for the tournament. `c_LW = 1.6 x 10^6` (`6.5 x 10^4` at `L >= 400`) is right.

No finding is major. Two are moderate:

* The note predates the merge of the near-power note. The family count `k = 42` is stale, and `TWIN` is cited as a live branch (R-LW-1).
* "New members exist from `L = 451` / `494`" is false as an "every `L` from then on" statement: the window closes again at `L = 452..456` and `497..500`. Outside the two witnesses, existence is not proved anywhere; the note only shows that the threshold window is non-empty (R-LW-2).

Four are low:

* the R2-gap / R2-gray split is labelled [proved] but does not cover every case (R-LW-3);
* the witness construction cannot be reproduced from the note's words alone (R-LW-4);
* the verifier's coverage and check count (R-LW-5);
* small exposition points: the `j >= 5` read-constant envelope, the `Theta(sqrt(L ln h))` form, and "in expectation" (R-LW-6).

No leaf label changes, and milestone 2 is not claimed.

## 1. Findings

### R-LW-1 (moderate): stale against `cb7f6336`: the near-power note is merged, `TWIN` is retired, and the family count is 41, not 42

*Location:* Status line; §1.1 paragraph "The map's later rows that reach `R2` ..."; §3 "Explicit members", last paragraph; §6 "Family size" and "Fast contests"; Ledger, Result 5; "Failed approaches", last bullet; "Recommended next packet".

*Problem.* The note was written against `71f71469`. At `cb7f6336` the near-power note is merged and audited (R-NP-1..6). It retires `TWIN`, sepgen and `TWIN0`, adds `NPOW` and `NPOW0`, and sets the fast family to `k = 41 + 2 - 3 = 40` (near-power note §10 item 1). Adding `LWSEP` gives `k = 41`, not `42`. `R(41) = 71.7996 + 6 log2(41/16) = 79.95`. §1.1 still lists `TWIN` among the rows that reach `R2`, and does not list `NPOW`. The conclusion of §1.1 does not change, because `NPOW` lives at `L < h < 2L` and `NPOW0` at `h = L` (audit [J] reads the map's four `R2`/every-`h` rows and the `WSEP` and marker ranges). The recommended next packet builds on `TWIN`'s per-cluster analysis, but that branch is now retired in favour of `NPOW`.

*Required fix.*

1. In the Status line, replace "written against `origin/optimal-noisy` at `71f71469` (read-only clone, depth 80)" by "written against `origin/optimal-noisy` at `71f71469` and re-checked at `cb7f6336` (read-only clone, depth 80)". Replace "The unmerged near-power note of the same series (band and `h = L` only) is mentioned by name and not linked." by "It also uses the merged and audited [near-power-proposer-506.md](near-power-proposer-506.md) (the near-power note; band and `h = L` only), which retires `TWIN`, sepgen and `TWIN0` and sets the fast family to `k = 40`."
2. In §1.1, replace "`WSEP` (Theorem WS, `h < 2L`), `TWIN` and `MR_0..2` (band `L < h < 2L`)" by "`WSEP` (Theorem WS, `h < 2L`), `NPOW` and `MR_0..2` (band `L < h < 2L`; `TWIN` is retired by the near-power note)". Replace "the two later notes' home classes" by "the three later notes' home classes".
3. In §3, replace "The markers, `WSEP`, `TWIN`, `MR` and the near-power branches live at `h < 2L`" by "The markers, `WSEP`, `MR` and `NPOW` live at `h < 2L`, and `NPOW0` at `h = L`".
4. In §6, replace the "Family size" bullet's first sentence by "One branch is added to the merged fast family of the near-power note: `k = 40 + 1 = 41 <= 128`, so Proposition LC-K of the map applies, with `R(41) = 71.7996 + 6 log2(41/16) <= 79.95` [proved, by the map's formula]." In "Fast contests", replace `R(42)` by `R(41)`. In Ledger Result 5, replace "The fast family is `k = 42`." by "The fast family is `k = 41`."
5. In "Failed approaches", last bullet, and in "Recommended next packet", replace "`TWIN`'s" by "`TWIN`'s (now `NPOW`'s, near-power note §2)".

### R-LW-2 (moderate): "new members exist from `L = 451` / `494`" is not monotone in `L`, and existence is not shown

*Location:* plain-words summary, bullet "New members beyond the old classes exist ..."; §3 "Where the new class adds members" (first two bullets) and "Emptiness" (last sentence); §6 "New row"; Ledger, Result 3; §7 item [H].

*Problem.*

* *The window is not monotone in `L`.* `tau_1(L) < tier(L)` first holds at `L = 451` (`143 < 143.32`). It fails again at `L = 452..456` (for example `tau_1(452) = 145 > 143.64`), and holds for every `457 <= L <= 4000`. The same happens for `tau_2`: it first holds at `L = 494` (`157 < 157.08`), fails at `L = 497..500`, and holds for every `501 <= L <= 4000` (audit [H], exact). So §6's "New members exist at `h >= 2L` for `L >= 451` (`h = 2L`) and `L >= 494` (`h > 2L`)" is false at those nine values. The phrase "first opens at" in §3 is correct, but the summary and Ledger readings ("from read length 451") suggest "for every `L` from then on".
* *A non-empty window is not existence.* At `L = 451` the window `[tau_1, tier)` holds only the integer 143. At `L = 494` it holds only 157. Whether a truth of length `2L` (or in `(2L, 4L]`) has exactly that `dmin` is not shown. The same applies to "they exist up to `h` of about `3 x 10^7`" at `L = 1000`, to the `10^102` figure at `L = 10^4`, and to Ledger Result 3. Only the two explicit `L = 1000` words (at `j = 2, 3`) are shown to be members. "The class reaches beyond `K`" likewise says only that the averaging bound does not empty the class before `K`.

*Required fix.*

1. In the plain-words summary, replace the bullet by: "* The new cut-off is below the old one, so new members can exist, at `h = 2L` for `L = 451` and every `L >= 457`, and at `h > 2L` for `L = 494, 495, 496` and every `L >= 501` (checked to `L = 4000`). At read length 1000 the cut-off stays below the old one up to `h` of about `3 x 10^7`, and at read length 10,000 up to about `10^102`; the top of the middle band is about `10^119` there. New members are exhibited only at read length 1000 (two words, below)."
2. In §3, replace the first two bullets of "Where the new class adds members" by: "* At `h = 2L` (scale 1), `tau_1(L) < tier(L)` holds at `L = 451` and for every `457 <= L <= 4000`, and fails for `400 <= L <= 450` and `452 <= L <= 456` [numerical, exact]. * For `h > 2L` (scale 2), `tau_2(L) < tier(L)` holds at `L = 494, 495, 496` and for every `501 <= L <= 4000`, and fails for `400 <= L <= 493` and `497 <= L <= 500`. Where it fails, `tau_j >= tau_2 >= tier(L)` at every `j >= 2`, so `LWSEP` adds nothing at `h > 2L` there. * A non-empty window `[tau_LW(L, h), tier(L))` is necessary for new members, not sufficient. At `L = 451` and `L = 494` it holds the single integer 143 (resp. 157). Existence is shown here only by the two explicit words at `L = 1000` [judgement elsewhere]."
3. In §3 "Emptiness", replace "The class reaches beyond `K`" by "The averaging bound does not empty the class before `K`".
4. In §6 "New row", replace "New members exist at `h >= 2L` for `L >= 451` (`h = 2L`) and `L >= 494` (`h > 2L`)" by "The class can add members at `h >= 2L` exactly where `tau_LW(L, h) < tier(L)` (§3; at `h = 2L` from `L = 457` on, at `h > 2L` from `L = 501` on, with the isolated values `451` and `494..496`), and does add them at `L = 1000` (two explicit words)".
5. In Ledger Result 3, replace "New members outside every merged row exist from `L = 451` (`h = 2L`) and `L = 494` (`h > 2L`), up to `h = 2^{jmax(L)} L`" by "The threshold window for new members outside every merged row is non-empty at the `L` listed in §3, up to `h = 2^{jmax(L)} L`". In §7 [H], replace "The least `L` with new members" by "The least `L` with a non-empty threshold window".
6. Move "the least `L`" and "`jmax`" in the Epistemic class from [numerical] statements of existence to [numerical] statements about thresholds.

### R-LW-3 (low): the R2-gap / R2-gray split is labelled [proved] but leaves out some truths

*Location:* §4 "The split of the remainder" and Ledger, Result 4.

*Problem.* The width `w` is never fixed. ST-L(2) needs a clean gap of width `w >= kappa` over *all* window pairs. R2-gray asks only that some *near* shift reach `kappa + w`. A truth can fail both:

* every near shift stays below `kappa`, but some other shift has a window pair in `[kappa, 2 kappa)`; or
* some near shift tops out inside `[kappa, kappa + w)`.

Example (audit [I]): `S = AAACACCCAC` (binary over `{A, C}`), `h = 10 = 2L`, `L = 5`, `dmin = 2`, `kappa = 3`. The near shifts `{2, 4, 6, 8}` are at 2 everywhere. The shifts `1, 3, 7, 9` are at 3, inside `[kappa, 2 kappa)`. So there is no clean gap of width `kappa` (ST-L(2) does not apply), and no near shift reaches `kappa + w` for any `w >= 1`. So "These split the remainder into `R2-gap` ... and `R2-gray`" is not a partition. Proposition GB itself and ST-L(1)–(3) are correct: audit [I] checks them by brute force at `h >= 2L`.

*Required fix.* In §4, replace the label "[proved: ST-L and GB]" and the two bullets by: "[proved: ST-L and GB, for the two named sub-cases; the cases are not exhaustive] Fix `w >= kappa`. * *(R2-gap)* No window pair has distance in `[kappa, kappa + w)`. Then, by ST-L(1)–(2), every near shift is near everywhere, the near shifts form a subgroup `q Z_h`, and `S` is a near `p`-th power at period `q` (`p = h/q`) with `D(S, q) <= ceil(h/L)(kappa - 1)`, possibly near-constant (`q = 1`). Under the one-partner condition, `N ⊆ {h/2}` (ST-L(3)). * *(no gap)* Some window pair has distance in `[kappa, kappa + w)`. A sub-case is *(R2-gray)*: some near shift has `max_x d_s(x) >= kappa + w`. Then `d_s` passes through every value of `[kappa, kappa + w)` (GB). Every local approximate repeat whose flanks are at distance at least `kappa + w` is of this kind. Truths with no gap and no such crossing (for example a near power with an extra shift at distance in `[kappa, kappa + w)`) are in neither sub-case." In Ledger Result 4, replace "These split the remainder into `R2-gap` (near powers, near-constant) and `R2-gray` (local repeats)." by "They sort the remainder into gap truths (near powers, near-constant) and no-gap truths, which include `R2-gray` (local repeats)."

### R-LW-4 (low): the explicit members cannot be rebuilt from the note's description

*Location:* §3 "Explicit members outside every merged row".

*Problem.* "Built with CPython `random.Random(506)`" does not fix the words. They also depend on the letter coding (`0..3`), on the order of the generator calls (`randrange(4)` per letter, then for each letter `random() < r` followed by `choice` of the other three), and on the planted word drawing its 5000 base letters before the mutation. The audit rebuilt both words with the verifier's call order and confirmed `dmin = 246` and `245`, with the `s = 2500` profile covering every value from 245 to 744 (audit [G], with an independent sliding-window profile).

*Required fix.* After "to a uniform other letter.", add: "Letters are coded `0..3`. Each uniform letter is `randrange(4)`. A mutation pass draws, for each letter in order, `random() < r`, and if true `choice` of the three other letters in increasing order. The near square draws `V` and then mutates a copy of `V`. The planted word draws all 5000 letters of `R`, then mutates `R[0, 1500)` and writes it to `R[2500, 4000)`. Both use one generator per word, seeded 506 (verifier [G], `near_square_word` and `planted_word`)."

### R-LW-5 (low): verifier coverage and count

*Location:* §7 and the verifier.

*Problem.*

* About `8 x 10^5` of the `882614` checks are a bulk increment in [C] (`CHECKS[0] += 4 * 199999`), not counted `chk` calls. The comparisons are made, so the number is not false. But it is not comparable with the other blocks.
* [F] never exercises refusal through the size check or the chain test. At `h = 401 > H_1 = 400` with 10 reads per window, every window is present, so scale 1 refuses by the cap. The chain's no-early-closure property, the focus of Lemma LW-B, is tested only combinatorially in [E] (`h <= 7`).
* [E]'s mutation (`cnt < 0`) and [A]'s (`if MUT: Ls = Ls`, dead code, plus one table entry) do not test a semantic claim.
* The runtime is about 17 s here.

*Required fix.* In §7, replace "prints `OK: 882614 checks passed (...)` in about 12 s" by "prints `OK: 882614 checks passed (...)` in about 12–20 s (about `8 x 10^5` of the checks are the exhaustive `(L, j)` read-constant comparisons of [C], counted in bulk)". Add to "Not checked by the verifier": "* refusal at a too-small cap through the size check or the chain test at the theorem's `theta_j` (the audit checker's [E] runs an arc of `H_1` windows covering a planted copy at `L = 200`, which is refused by the chain test)". Optionally, change the [E] mutation to weaken the closure assertion, for example to `len(P) == h - 1`.

### R-LW-6 (low): exposition of the read-constant envelope, the threshold's growth and coverage

*Location:* Theorem LW proof, "Read budget"; §5 item 3, first bullet; plain-words summary item 1.

*Problem.*

* The read-budget paragraph covers `j <= 4` exhaustively and `j <= 199` at sample `L`. Its envelopes are stated only as "below 300 at `L = 2 x 10^5`", which covers `L > 2 x 10^5`. It does not say what covers `j >= 5` at the other `L <= 2 x 10^5`. The `j >= 2` envelope does cover that range (it is at most `4.3 x 10^4` at `L = 2`, `j = 5`, and decreasing in both `j` and `L`; audit [C]), so the claim holds, but the text should say so.
* `tau_LW(L, h) = Theta(sqrt(L ln h))` needs `ln h = O(L)`. In general `Delta_j = Theta(sqrt(L ell_j) + ell_j)`. On the non-empty range (`tau <= 3L/4`) the two forms agree.
* Plain words item 1 says "every stretch of a long genome is read at least `L^2` times". It is the expected count, `8 c c_B L^2 u`.

*Required fix.*

1. After "Both are decreasing and below 300 at `L = 2 x 10^5`.", add: "For `j >= 5` the second envelope holds at every `L >= 2`: it is decreasing in `j` and in `L`, and is at most `4.3 x 10^4` at `(L, j) = (2, 5)` and below 400 for `L >= 400`."
2. In §5 item 3, replace "So `tau_LW(L, h) = Theta(sqrt(L ln h))`." by "So `tau_LW(L, h) = Theta(sqrt(L ln h) + ln h)`, which is `Theta(sqrt(L ln h))` wherever the class is non-empty (there `ln h = O(L)`)."
3. In plain words item 1, replace "So every stretch of a long genome is read at least `L^2` times (a constant times that)." by "So every stretch of a long genome is read, on average, at least a constant times `L^2` times."

## 2. What holds

**Constants (exact).** `p0 = 29/300`, `q1 = 871/900 = p0 + lambda^2`, and `sigma2 = p0(1 - p0) >= q1(1 - q1)`. `ln 2 < 0.6932` (exponential series lower bound in rationals). `Delta_j` was recomputed by the quadratic formula, not by a search, and is minimal. The bound `Delta_j <= 2 ell_j + L` holds. The `tau` table of §2 is right in all 25 entries. The `j*(K)` column (`19: 228`, `39: 382`, `77: 659`, `154: 1210`, `383: 2827`) is right, and so are `j*(K) = 16` at `L = 400` and the tier column. `m_j`, `ell_j`, `Delta_j` and `tau_j` are monotone in `j`, and `M_{j+1} H_{j+1} >= 4 M_j H_j`. These were checked for `j < 160` at eleven `L` from 2 to `10^6`. The budget identities hold exactly: `M_j^2/(2 Z_j) = 2 H_j L/X_j = beta_j` and `H_j/X_j <= beta_j`. The logarithm facts `ell_j >= ln Z_j` and `min(0.2025 m_j, m_j/8) >= ln X_j` hold (audit [A]).

**Proposition COV.** Correct. (a) is `X5(2)` at `B >= h` (composition3 §X5, item 2: `N* >= c_B B^4 t/L` for `B > L`, `t = u`). The per-window mean is `n/h >= c c_B h^3 u/L >= 8 c c_B L^2 u` at `h >= 2L`. (b) follows from `g <= 2u/3` for `u >= 3` (audit [B]).

**§1.1, `R2_open` at `h >= 2L`.** Correct. In the map's §2.1, the only rows that list `R2` truths at `h >= 2L` are `W_band` (`dmin >= 2L/5 - 1`), `H_gamma3` (`dmin >= tier(L)`, defined inside `R2`) and `ONEDEF` (`D1`). The markers stop at `4L/3`. `WSEP`, `MR_0..2` and `NPOW` stop below `2L`, and `NPOW0` is at `h = L`. With `tier(L) <= 2L/5 - 1`, this gives `{2L <= h < K, dmin < tier(L)} \ D1` (up to the stale `TWIN` reference of R-LW-1). `D1 ∩ H_LW` is empty (`dmin(a^{h-1}c) <= 1`).

**Theorem LW.**

* *Membership.* With `dmin >= 2`, the `(L-1)`-windows are distinct, so the fibre is a singleton and `S` is primitive.
* *`E1_j`.* Bernstein one-sided bounds with increments bounded by 1 and variance at most `sigma2 L`. The margin `lambda^2 tau_j >= 2 Delta_j` puts the cross-pair mean at least `theta_j + Delta_j`. The union is over fewer than `M_j^2/2` pairs. Exact tails at `L = 80, 150`, `j = 1, 2, 3` are below `1/Z_j` (audit [D]).
* *`E3'_j`.* Hoeffding `e^{-0.405 G}` (exact for `G < 220`), applied to at most `2 H_j` heavy windows, independent of `h`.
* *`E2_j`.* Chernoff `e^{-mu/8}` with `mu >= m_j`. It is used only at `j*`, where `h <= H_{j*}`.
* *Lemma LW-B.* Correct, as in §0. The safety argument never uses `h <= H_j`, so it holds at every too-small cap.
* *Error.* Wrong acceptance needs more than `g/2` bad blocks at some `j <= j*`. Failure needs at least `g/2` failed blocks at `j*`. Scales above `j*` run only after such a failure, so they need no separate bound. The subset bound `P(#bad >= g/2) <= 2^g p^{g/2}` holds against exact tails for odd and even `g <= 40`. The total `<= 2^-u` is exact, in squared form, for `3 <= u <= 1000`; for larger `u` it follows from `g >= u/2` (audit [B]).
* *Work.* A scale runs only if `g M_j H_j <= n`, and consecutive costs grow by at least 4. So the comparisons over all scales run total at most `(4/3) n`, each of `L` letters. The largest scale satisfies `4^{j-1} g M_1 H_1 <= n`, so `j <= log4 n + 1`. The audit checked this over `L in {2, 400, 1000, 10^4}`, `u in {3, 4, 9, 40}` and `n` up to `10^39` (audit [F]). If no scale accepts, the output is `A^L`. That is a legitimate wrong proposal: (B1) and (B3) hold, and the tournament needs no soundness from a branch (map §1.2). The bound is unconditional.
* *Read constant.* `F(L, j) = 35000 m_j H_j^2 L/h_min^4` is at most `1.6 x 10^6` and `6.5 x 10^4` (`L >= 400`). This is exhaustive for `j <= 4` and `L <= 2 x 10^5`. The maxima are `1.548 x 10^6` at `(4, 1)` and `6.45 x 10^4` at `(400, 1)`. The envelopes cover the rest (see R-LW-6). Larger scales are never needed for a member, because its scale `j*` is reached under the guard.

**Containments.** `tau_1 >= tau_W` holds for every `2 <= L <= 20000`, exhaustively, with `tau_W` recomputed from the map's definition; the map's table values 131, 200, 389, 623 and 6615 are reproduced. The `ell` comparison in the proof (`M_1/M >= 6/7`, `Z_1 = 1024 M_1^2 >= 192 M^2`) is right. So `H_LW ∩ {L < h < 2L} ⊆ H_WS`.

**Regime numbers.** These hold: `jmax = 2, 15, 55, 112, 327` at `L = 494, 1000, 2000, 4000, 10^4`; the emptiness scales 49 (`L = 400`) and 162 (`L = 1000`); and the limit `0.2671 > 13/50`. At the top of `R2`, `tau_LW(L, K) > tier(L)` at `L = 4000, 10^4, 3 x 10^4, 10^5, ..., 10^8`, with the ratio decreasing towards `0.267` (a scratch run with `j*(K)` from logarithms; not in the checker). The least-`L` values are right as "first opens", subject to R-LW-2.

**Explicit members.** `dmin = 246` (`h = 2500`, at shift 1250) and `dmin = 245` (`h = 5000`, at shift 2500) were recomputed exactly. Both satisfy `2L <= h < K(1000)`, `tau_LW = 216` (resp. 223) `<= dmin < 289 = tier < 399`, and neither has the form `a^{h-1}c`. So both lie outside every merged row.

**Propositions ST-L and GB, Lemma C, Corollary LW-1.** ST-L(1)–(3) hold: the subgroup, `q | h`, `D(S, q) <= ceil(h/L)(kappa - 1)` and `N ⊆ {h/2}`. So do Lemma C and GB. The audit checked them by brute force at `h >= 2L` (binary `h <= 11`, ternary `h <= 8`, every `kappa` and `w` with an empty band). The claim that the bootstrap proof uses `h < 2L` only in the two-window cover is right for its (1), (2) and (4). Corollary LW-1 follows from §1.1 and Theorem LW.

**Verifier.** It tests what §7 says, with the gaps of R-LW-5. Its [F] simulation is at the theorem's `theta_j` and caps, but at reduced coverage and `g = 1`, as stated.

## 3. Memory and process notes

Nothing in user memory bore on the mathematics. No push, PR, comment or post was made. The clone at `/home/user/audit19/repo` was used read-only. The originals in `/home/user/w17` were not edited; the copies are in `/home/user/audit19`. Scratch scripts are in `/home/user/audit19/scratch` and are not deliverables.

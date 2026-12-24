# Independent audit: gradual-near-repeat-506.md (seed–relay proposer `SEEDR` for the gray continuum in `L < h < 2L` (Theorem SR), Lemmas S, LR, R and K1, Propositions GP and AT, explicit members `E1`, `E3`, `E4`; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `gradual-near-repeat-506.md` (sha256 `fab7b348a8c11a53c0d0060c5121c9032fb5410e241b7b5dc446b8ae9c2f5777`) and `verify_506_gradual_near_repeat.py` (sha256 `bc9a200c37666928de0c82a80175e074cd2bf931f11ae5761d3160c052fe7651`), intended for `docs/research/`. They were read against a read-only clone of `origin/optimal-noisy` at `cb7f6336` (depth 80), where the map, the near-repeat bootstrap note, the almost-constant note and the near-power note (`NPOW`, `NPOW0`; `TWIN`, sepgen and `TWIN0` retired; fast family `k = 40`) are merged and audited. The originals were copied, not edited.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; `n` iid uniform-start oriented reads of length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B, L, delta)`; worst-case word-RAM `O(nL)`).
**Audit checker:** `verify_506_gradual_near_repeat_audit.py` (standard library, no shared code; the only shared input is the `random.Random(506)` construction of `E1`, `E3`, `E4`, re-implemented and pinned by sha256). It prints `OK: 1159902 checks passed (...)` in about 30 s. `--mutate` is caught by all 9 blocks (`MUTATION: 9/9 blocks caught`) and exits 1; it exits 2 if any block misses its mutation, and never prints `OK`.
**Target verifier rerun:** copied next to the clone (`<dir>/repo/docs/research` is one of its search paths); `OK: 4261383 checks passed (10 blocks; ...)` in 20 s, exit 0, every printed value as in the note. `--mutate` prints `MUTATION: 10/10 blocks caught (ABCDEFGHIJ)` and exits 1. Block [J] now resolves the near-power links inside the clone, since that note is merged.

## 0. Verdict

**PASS with repairs R-GR-1..R-GR-7.** Theorem SR is correct as stated, with its constants. No finding is major and none changes a claim's truth.

* **Theorem SR (`SEEDR`).** Every step checks. Lemma S gives exact unbiased counts with variance at most `rho^r`; the count test separates counts 0, 1 and `>= 2` without `h`, because each margin reduces to `h < 2L` or `h > L`; the reveal reads letters off a marker without aligning a single read; (K) puts a marker in every relay arc, and each relay advances by at least `Delta`, so `8` relays reach the reappearance at `o = h`; the 19 events of `2^-11` give `19/2048`; the vote gives `4^-g <= 2^-u`; the work is at most `g W_blk <= nL` under the guard; and the guard is implied by `n >= c_SR N*` with `c_SR = 1.6 x 10^9`, largest need `1.52646 x 10^9` at `L = 414`. The audit re-derived every constant in exact integers, ran the block with exact means and worst-sign perturbations inside the proved tolerances (240 runs on 40 words, candidates mixing markers, repeated `k`-mers and absent strings), and ran one real-noise block.
* **Lemma K1, the class-size bound, Lemma LR, Proposition GP, Proposition AT and the explicit members** are correct. Every number quoted for `E1`, `E3` and `E4` was reproduced exactly by an independent prefix-sum distance profile, and each word is outside every row of the merged map, as claimed.

One finding is moderate: the proof that `c_SR` suffices for `L > 20000` is a floating-point grid check that stops at `10^18` and says nothing between grid points (R-GR-1). The claim is true; the audit checker supplies a complete argument. The other six are low: a dropped ceiling, the family count, stale provenance after the near-power merge, two plain-words inaccuracies, the scope of Proposition GP's consequence, and verifier coverage. No leaf label changes, and milestone 2 is not claimed.

## 1. Findings

### R-GR-1 (moderate): the `c_SR` bound for `L > 20000` is not proved

*Location:* §4, proof of Theorem SR, paragraph *Read budget* ("for `L > 20000` by a majorant ... checked to decrease along a geometric grid (ratio `1.01`) from `2 x 10^4` to `10^18`"); §9 bullet [C]; verifier `block_C`.

*Problem.* The majorant is a valid termwise upper bound, but the argument that it stays below `1.6 x 10^9` has two gaps. (1) Evaluating a function on a geometric grid and checking that consecutive values decrease says nothing about the values between grid points. (2) Nothing is checked beyond `L = 10^18`, yet the theorem claims `c_SR` for every `L >= 400`. The words "polylogarithm times `L^{a+b-1}`" point to the fix but do not give one: the polylogarithmic factor needs explicit constants and a point beyond which it is decreasing. The claim is true, with a large margin. The need is `3.64 x 10^8` at `L = 20000`, and the majorant's largest value on `[2 x 10^4, 10^30]` is `4.04 x 10^8`.

*Required fix.* Replace the sentence of §4 that begins "The right side is at most `1.5265 x 10^9` for every `L >= 400`" through "...starting below the target." by:

"[proved; verifier [C]] The right side is at most `1.5265 x 10^9` for every `L >= 400`. For `400 <= L <= 20000` this is checked exhaustively with exact rationals: the largest value is `1.52646 x 10^9`, at `L = 414`, where `k` steps to 27. For `L > 20000`, a majorant replaces `k` by `ln L/ln(5/4)`, `ceil(x)` by `x + 1`, `bitlen(x)` by `log2 x + 1` and `ell` by `L`. Every piece of `N_blk` and `W_blk` then increases with `L`. On `[2 x 10^4, 10^30]` it is bounded interval by interval: on each `[a, 1.01 a]`, the numerator pieces are evaluated at `1.01 a` and the powers of `L` in the denominators at `a`. The largest such bound is `4.04 x 10^8`. For `L >= 10^30` the need is at most `(2/3) 52500 sum_i c_i (ln L)^{p_i} L^{e_i}`, with seven explicit terms, `p_i <= 2` and every `e_i <= a + b - 1 < -0.53`, where `a = ln(20/19)/ln(5/4)` and `b = ln rho/ln(5/4)`. Each term decreases once `ln L > 2/0.532`, and their sum at `10^30` is below `10^-3`."

In §9 replace the [C] bullet by: "**[C]** `c_SR = 1.6 x 10^9`: exact rationals for `400 <= L <= 20000` (largest need `1.5265 x 10^9` at `L = 414`; the read term alone `7.93 x 10^6`), an interval majorant on `[2 x 10^4, 10^30]`, and an analytic tail beyond." In the verifier, replace the grid loop of `block_C` with the interval and tail checks (audit checker [C] gives them).

### R-GR-2 (low): the read-budget inequality drops the ceiling of the guard

*Location:* §4, *Read budget*: "the guard holds whenever `c >= (2/3) max(N_blk, W_blk/L)/(c_B L^3)`"; verifier `block_C`.

*Problem.* The guard (§3 step 0) is `n >= g max(N_blk, ceil(W_blk/L))`. With `W_blk/L` in place of `ceil(W_blk/L)`, the sufficient condition is short by up to `(2/3)/(c_B L^3) < 10^-3`. That is numerically irrelevant (the audit checker computes the maximum with the ceiling, and it is still `1.52646 x 10^9` at `L = 414`), but the condition as written is not the guard.

*Required fix.* Replace "`c >= (2/3) max(N_blk, W_blk/L)/(c_B L^3)`" by "`c >= (2/3) max(N_blk, ceil(W_blk/L))/(c_B L^3)`". In `block_C`, use `-(-p["W"] // L)` in place of `F(p["W"], L)`.

### R-GR-3 (low): the family count is stale after the near-power merge

*Location:* §8 item 3; Ledger, Result item 7; Recommended next packet item 4.

*Problem.* §8 item 3 says that the merged map counts `k = 41`, that `SEEDR` makes it 42, and that "with the near-power note's replacement of 8 branches by 2, it would be 36". The near-power note is now merged, and it took the other option: it added `NPOW` and `NPOW0`, retired `TWIN`, sepgen and `TWIN0`, and kept the five BRA generators, which gives `41 + 2 - 3 = 40` (its §10 item 1 and repair R-NP-2). Retiring 8 for 2 (giving 35) is the option it rejected. With `SEEDR` the family has `k = 41`, not 42 or 36.

*Required fix.* Replace §8 item 3 by:

"3. **Family size.** The merged fast family has `k = 40`: the map's 35, `MR_0..2` and `ONEDEF0`, with `NPOW` and `NPOW0` in place of `TWIN`, sepgen and `TWIN0` (near-power note §10 item 1). `SEEDR` adds one, which gives `k = 41 <= 128`, inside Proposition LC-K (map §3.6) [proved arithmetic]. `c_SR = 1.6 x 10^9` is far below the table's largest `c_q`, so `C = max(18 max_q c_q + 1, C_LO(k))` does not change."

In the Ledger, Result item 7, replace "family 42" by "family 41". In Recommended next packet item 4, replace "(`k = 42`, or 36 with the near-power note's replacement)" by "(`k = 41`)".

### R-GR-4 (low): stale provenance and links

*Location:* status line; §2.1 last paragraph; §8 item 1; §9 bullet [J]; verifier `block_J` (`side` dictionary).

*Problem.* The note describes the near-power note as "unmerged, audited ... whose links resolve once it is merged". It is merged at `cb7f6336`, and its merge retired `TWIN`. §8 item 1 still says "`H_NS`, `H_NP` (if merged)", §2.1 credits `TWIN` as a live branch, and the verifier still looks for the near-power files in `/home/user/w15` and `/home/user/audit17`.

*Required fix.*

1. In the status line, replace "and the unmerged, audited [near-power-proposer-506.md](near-power-proposer-506.md) (the near-power note; review [near-power-proposer-506-review.md](near-power-proposer-506-review.md)), whose links resolve once it is merged next to this note." by "and the merged, audited [near-power-proposer-506.md](near-power-proposer-506.md) (the near-power note; review [near-power-proposer-506-review.md](near-power-proposer-506-review.md)); rechecked against `cb7f6336`."
2. In §2.1, replace "which `WSEP`, `TWIN` and `NPOW` already cover at their scales" by "which `WSEP` and `NPOW` (whose class contains the retired `TWIN`'s) already cover at their scales".
3. In §8 item 1, replace "lies outside `H_NS`, `H_NP` (if merged), `H_MR`" by "lies outside `H_NP` (which contains `H_NS`), `H_MR`".
4. In §9, replace the [J] bullet by "**[J]** Every relative link of this note resolves in `docs/research/`." In `block_J`, delete the `side` dictionary and its use.

### R-GR-5 (low): two plain-words statements are inaccurate

*Location:* Plain-words summary, item 1 ("So among a few hundred thousand reads, some read starts with an exact copy of any given landmark."); the paragraph after "What is proved" ("Numerically, every Hamming cut-off already fails at 1000 letters.").

*Problem.* (1) A block takes `N_c = 71,052` candidate reads at `L = 1000`, not a few hundred thousand. The proof needs an error-free copy of *some* marker, not of every given one. (2) The exact-match test (`theta = 0`) does not vote wrong at `L = 1000`, as §2.2 itself says.

*Required fix.* (1) Replace the sentence by "So among the candidate reads of a block (about 71,000 at `L = 1000`), some read starts with an error-free copy of a landmark, except with probability below `2^-11`." (2) Replace the sentence by "Numerically, at 1000 letters every Hamming cut-off except exact match already fails (exact match accepts a read with probability only `5.6 x 10^-23`)."

### R-GR-6 (low): Proposition GP's consequence is wider than item 3 proves

*Location:* §2.2, "Consequence for (c)" ("So pooled greedy extension fails on `S_GP(L)` for `L >= 1627`, from all but a fraction `2/h` of starts, whatever its acceptance rule [proved]"); §6 item 1.

*Problem.* Item 3 is proved for a weighting of the first `L - 1` columns that votes on column `L - 1`, that is, for a full-length context. A greedy rule may instead use reads that overlap the known part by `j < L - 1` columns. The conclusion still holds, and with a much smaller threshold, but that case is not proved in the note. The audit checker computes `sum_x 57^{-d_x}` over every window with `A` in the voted column, for every `j` at `L = 6, 31, 57, 300, 1627`. For `j <= L - 3` there are `2(L - 2 - j) >= 2` windows with exactly the read's context `A^j`. For `j = L - 2` there are `2L - 4` windows at Hamming 1. For `j = L - 1` there are `2L - 4` windows at Hamming 2, as in the note. The sum exceeds 1 at every `j <= L - 2` once `L >= 31`, and at every `j` once `L >= 1627`, where its least value is `3250/3249`, at `j = L - 1`.

*Required fix.* After item 4 of Proposition GP, insert:

"5. *(Every context length.)* [proved; audit checker [F]] The same holds for a weighting `f` of the first `j` columns that votes on column `j`, for every `1 <= j <= L - 1`. Let `x_j` be the read whose column `j` is the `C`. Its context is `A^j` when `j <= L - 2`. The `2(L - 2 - j)` windows with `A^{j+1}` as their first `j + 1` letters have the same context, so they are at Hamming 0. For `j = L - 2`, the `2L - 4` windows with one defect in their first `L - 2` columns and `A` in column `L - 2` are at Hamming 1. By Lemma LR the expected vote prefers `A` whenever the windows with `A` in column `j` have `sum 57^{-d} > 1`. That holds for every `j <= L - 3` with `L >= 4`, for `j = L - 2` with `L >= 31`, and for `j = L - 1` with `L >= 1627`."

In "Consequence for (c)", replace "whatever its acceptance rule [proved]" by "whatever its nonnegative weighting and context length (items 3 and 5) [proved]".

### R-GR-7 (low): verifier coverage

*Location:* §9 (bullets [C], [E], [G], [J]); §2.1 Proposition AT ("every fourth integer checked", "both outcomes at least `0.446` on the checked grid"); verifier blocks `block_C`, `block_E`, `block_G`, `block_J`.

*Problem.*

1. §9 says [E] checks "every fact of §5.2 and §6 item 3", but `block_E` asserts only the (K) status, `dmin`, gap-freeness and inequalities. It prints, but does not assert, the markerless runs `0, 13, 875`, the maxima `866, 864, 801`, the endpoints of `E1`'s chain (`d_10 in [102, 117]`, `d_20 in [189, 211]`), `E3`'s sweeps (`[106, 214]`, `[258, 450]`) and `E4`'s `d_940` range `[61, 747]`. A wrong value there would pass, mutated or not. All of them are correct (audit checker [E], exact).
2. `block_G` accepts the best-threshold error within 2%. The note states "at least `1.146 x 10^-3`". The value is `1.146414 x 10^-3`, so the claim holds, but the check would not catch an error in the fourth digit. The gray-interval check runs on every fourth integer, while every integer holds, with both outcomes at least `0.44633`.
3. [C]: see R-GR-1. [J]: see R-GR-4.

*Required fix.* In `block_E`, assert `run == (0, 13, 875)[i]`, `dmax == (866, 864, 801)[i]`, `mm[10] == (102, 117)`, `mm[20] == (189, 211)`, `mm[50] == (106, 214)`, `mm[150] == (258, 450)` and `mm[940] == (61, 747)`. In `block_G`, assert `1.146e-3 <= best[0] < 1.1465e-3` and loop over every integer `theta`. In §2.1, replace "(every fourth integer checked)" by "(every integer checked)" and "(both outcomes at least `0.446` on the checked grid)" by "(both outcomes at least `0.4463` for every integer `theta`)". In `block_F`, add the context-length check of R-GR-6.

## 2. What holds

The task's nine focus points, answered in order.

1. **Lemma S, unbiasedness and variance; cost per block.** `M = (60/56) I - (1/56) J` is the exact inverse of `K`. Given the start `s`, the columns are independent, so `E[X_Q | s] = 1[Q at s]` and `E[X_Q^2 | s] = prod_i (3307 or 59)/3136 <= rho^r`, with `|X_Q| <= R^r` (audit [A], full enumeration for arbitrary non-contiguous point sets up to 4 points). With `k = floor(log_{5/4} L)`, `rho^k <= L^{0.2378}`, `(20/19)^k <= L^{0.2299}`, and `((20/19) rho)^k <= L^{0.4677}`. The count test costs `k N_c m_T`, about `L^{3.47}` times polylogarithmic factors per block (`2.7 x 10^16` at `L = 1000`: `N_c = 71052`, `m_T = 12654122591`), against `nL >= c c_B L^4 u`. The ratio decays like `L^{-0.53}`. The time is linear because the guard demands `n >= g ceil(W_blk/L)`. That is about 250 times the reads the block actually uses (`N_blk = 1.153 x 10^11` at `L = 1000`), and `c_SR` pays for it. The read budget is enough: the read term alone needs only `7.93 x 10^6`. *Remark (not a finding):* `rho^k` is a worst-case variance. For a marker in a typical word, `E X^2` is about `rho^k/h` plus near-match terms of relative size `(59/3307)^d`, so the constants are conservative.
2. **Testing without `h`.** No division by `h` occurs. The means are `c/h` with `L < h < 2L`. Count 0 lies below `eps = 1/(8L)`, count 1 above `3/(8L)`, so the fixed cut-off `1/(4L)` separates them. Among the survivors, the least estimate is at most `1/h + eps`, because some candidate has count 1 (`G_c`). Count `>= 2` gives at least `2/h - eps > 1/h + 3 eps`, which is exactly `h < 2L`. So "least `i` within `2 eps` of the minimum" picks a count-1 candidate. The relay test compares against `z*` in the same way. Each margin is monotone in `h`; the audit checked it at both ends of the band for `L = 400..10^5`, and checked that it fails at `h = 2L` exactly.
3. **Reveal and relays: no alignment.** No read is aligned or matched. Every read of the reveal sub-block contributes `X_v(Y[0,k)) M(b, Y[o])`, whose conditional mean is `1[the read starts at x_v and S[x_v + o] = b]`. The reads that start exactly at the marker number `Bin(m_E, 1/h)`: `1.4–2.9 x 10^6` at `L = 1000` (`m_E = 2876027758`). They all count, error-free or not, and the signed weights of the other reads cancel in mean. The per-letter error is a Bernstein deviation: the standard deviation is at most `sqrt(rho^{31}/m_E) = 4.2 x 10^-5`, against `eps_E = 2.5 x 10^-4`, so each `(o, b)` fails with probability at most `2/(32768 L)` and each reveal with probability at most `2^-12`. The true letter's mean `1/h > 2 eps_E` makes the arg-max exact.
4. **Time guard within `c_SR N*`.** `X5(2)` (audited, `c_B = 1/52500`) gives `N*(|S|, L, 2^-u) >= c_B h^4 u/L > c_B L^3 u`, and `g <= 2u/3` for `u >= 3`. The exact maximum of `(2/3) max(N_blk, ceil(W_blk/L))/(c_B L^3)` on `[400, 20000]` is `1.52646 x 10^9`, at `L = 414`. Beyond 20000 it is below `4.04 x 10^8` (R-GR-1). So `c_SR = 1.6 x 10^9` holds.
5. **Eight relays and (K).** The arc `[hi - k + 2 - ell, hi - k + 1]` consists of `ell` consecutive known offsets, starting at least `Delta >= 1`. Its `k`-mers are true `k`-mers of `S` at `ell` consecutive cyclic positions (`ell < h`), so (K) puts a marker start in it. The largest usable `y` gives a new `hi >= hi + Delta`, and `8 Delta >= L + k - 1` (exhaustive to `10^6`; the ceiling makes it immediate). So `hi >= h + k - 1` by round 8, where the first reappearance is at `o = h` and no earlier one is possible.
6. **Exact constants.** `k(L)`, `ell(L)`, `Delta` and the table (26/321, 30/842, 34/1712, 61/874932); `ell/L >= 0.80241`, least at `L = 415`, exhaustive to `10^6`, with an analytic tail; `7.6252 > 11 ln 2`; the Bernstein sizes and their unions (`2^-11` each, `2^-12` per reveal); 19 events and `19/2048 < 1/64`; the exact vote tails for `u <= 80`; `4^-g <= 2^-u`. All reproduced in exact integers (audit [B], [C]).
7. **Membership.** `E1`, `E3` and `E4` were rebuilt and pinned by sha256. Every quoted number was reproduced exactly: `h = 1500, 1500, 1900`; longest markerless runs `0, 13, 875` (so (K) holds, holds, fails at `ell = 842`); `dmin = 102, 65, 61`; maxima `866, 864, 801`; gaps in `E1`'s spectrum, none in `E3`'s and `E4`'s; `E1`'s chain `[102, 117]`, `[189, 211]`; `E3`'s sweeps `[106, 214]` across `tau_W = 200` and `[258, 450]` across `2 tau_N = 428`; `E4`'s `d_940` range `[61, 747]`. All three have (W1), a window pair in `[428, 642)` (so (G) fails, giving outside `H_NP` and hence outside the retired `H_NS`), the two largest letter counts tied (so (H1) fails, giving outside `H_MR`), all four letters (not `ONEDEF`), `dmin < tau_W` (outside `WSEP`), `dmin < 13L/50 - 1 <= 29L/100 - 1` (outside every `H_gamma3` tier) and `dmin < 2L/5 - 1` (outside `W_band`), `h >= 4L/3` (outside the marker band), `6L/5 <= h < K` (no `R1`, `R3` or `R4` row), and `L >= 400` (not `SHORT`). `tau_W(1000) = 200` and `tau_N(1000) = 214` were recomputed from the map's and the bootstrap note's integer definitions. `E4` contains an exact repeat of length `900 >= ell + k - 1 = 871`, so it fails (K) by §7 item 1, as the note says.
8. **Proposition GP.** A brute-force full-Hamming count for `L = 3..40, 300, 1627`, both sides, finds exactly `2L - 4` windows ending in `A`, all at context distance 2, one window ending in `C`, and none ending in `A` at another distance. The margin identity `E V_A - E V_C = (14/15)(n/h)(sum_{x ends in A} E_x f - alpha)` and the floor `E_x f >= alpha/3249` hold exactly for random nonnegative `f` at `L = 4, 5`. The first `L` with `2L - 4 > 3249` is 1627. At `L = 1000`, in exact integer arithmetic, `theta = 0` votes right and every `theta >= 1` votes wrong. The reversal and `C <-> G` symmetries of item 4 hold (as a cyclic word, `S_GP` is its own reversal). `S_GP` is in `H_MR` by C1. The extension to every context length is R-GR-6.
9. **The verifier.** It runs with paths adjusted, and every mutation is caught. Its blocks do test what §9 says, except where R-GR-7 records missing assertions, R-GR-1 the non-rigorous grid, and R-GR-4 the stale side paths. Its oracle (block [D]) starts from each marker start rather than from the selection stage, and its noise run (block [H]) uses reduced sizes. The audit checker's [D] covers the whole block with exact means, worst-sign perturbations at `0.999999` of each tolerance, and mixed candidate pools.

Also correct:

* **Lemma K1** ((K) at `ell <= L - k` implies (W1)): brute force on every binary word with `h <= 12` and every ternary word with `h <= 8` (48,465 cases), and sharp, with 780 counterexamples at `ell = L - k + 1`. `ell(L) <= L - k`, so `H_SR ⊆ C_506` by the imported membership step.
* **Class size:** `C(h, 2) 4^{-k} < 2L^2 4^{-k} <= 8 L^{-4.21}`, using `4^k > L^{6.2126}/4`; overlapping `k`-mers also coincide with probability `4^{-k}`, since `h > 2k`.
* **Lemma R**, as imported (`X5(1)`, `X5(2)`, bootstrap Lemma R(a)).
* **Proposition AT** [numerical]: the best threshold is `theta = 126`, with error `1.146414 x 10^-3`. Every integer `theta` in the gray interval has an attained distance with join probability in `[0.44, 0.56]`, and both outcomes are at least `0.44633`.
* **The census of §6** (`L = 4..7`) is reproduced exactly, including `AAAACAAC` needing a 4-mer.
* **§7 items 1–3** and **§8 items 1, 2, 4** are correct, given the R-GR-3 and R-GR-4 wording.
* **Labels.** The [proved], [numerical] and [judgement] labels are used correctly, with R-GR-6 for the consequence of Proposition GP.

## 3. Memory and process notes

* The audit used Python 3 `-I` with the standard library only, worked only under the audit folder with a read-only depth-80 clone at `cb7f6336`, and made no pushes, PRs, comments or posts.
* The target verifier's block [J] searches `<script dir>/repo/docs/research`. Running a copy next to the clone needs no other path change once the near-power note is merged.
* For a later merge: the family count becomes 41 (R-GR-3), and the map's open band part gains the row of §8 with source "Theorem SR (audited, PASS with repairs R-GR-1..7)".

# Independent audit: near-repeat-bootstrap-506.md (twin-class phasing `TWIN` at `L < h < 2L`, `TWIN0` at `h = L`, Proposition ST, Lemma A, Propositions HOM and GZ; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `near-repeat-bootstrap-506.md` (sha256 `1cdca184e3f25b88776ffd2e7867d8d3ff7f8111f0eed9ec1f019cf7b1c37757`) and `verify_506_near_repeat_bootstrap.py` (sha256 `236844087ff90b03d7719b2292528d1ca88719eba6d7e386e3f506a050e98e5d`), intended for `docs/research/`. They were read against a read-only clone of `origin/optimal-noisy` at `6c9c193` (depth 80), the unaudited map `list-completeness-map-506.md` (sha256 `6d47e031…`) and its review `list-completeness-map-506-review.md` (repairs R-LC-1..12). The originals were copied, not edited.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; `n` iid uniform-start oriented reads of length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B, L, delta)` uniformly; worst-case word-RAM `O(nL)`).
**Audit checker:** `verify_506_near_repeat_bootstrap_audit.py` (standard library, no shared code). It prints `OK: 874166 checks passed` in about 24 s. `--mutate` is caught by all 11 blocks (`11/11`) and exits 1; it exits 3 if any block misses its mutation.
**Target verifier rerun:** `OK: 296332 checks passed` in 6.6 s, with every figure quoted in the note (456, `4.697e5`, 7925 gap cases, 22666, 2585134, witnesses `((3, 6), 689)` and `((4, 6), 691)`, sims 4/4 and 8/8, `(1, 4)`, `0.493`, 14 links). `--mutate` prints `11/11` and exits 1. It exits 1 whatever it catches (R-NB-11).

## 0. Verdict

**PASS with repairs R-NB-1..R-NB-11.** The two new generators are correct at their stated scope.

* **Theorem NS (`TWIN`).** Every step checks: the threshold and its error bound; the coarse clusters, which are exactly the twin classes; the column split; the co-occurrence link; the chaining; the read count; and the worst-case `O(nL)` work. The audit ran `TWIN`'s leader pass at the theorem's own threshold `theta_N` on the note's `h = 1400` member at `L = 1000`. It returned exactly the 700 twin classes. Steps (b)–(d) then returned `canon(S)` (audit [H]).
* **Theorem NS0 (`TWIN0`).** It composes correctly with sepgen's per-comparison bound. The swap-invariance argument removes the half-turn frame ambiguity without any conditioning.
* **Small results.** Lemma A, Lemma C and Proposition ST(1)–(3) are correct. So are the explicit members, the emptiness below `L = 456`, the empty ranges of the bounded-ambiguity classes, Proposition HOM's exact marginal identities and Proposition GZ's `0.493`.

No finding is major. Three are moderate:

* The note's fast-contest claims use the family size and the `4.178 x 10^12` range, which are proved only for `k <= 16` (R-NB-1, inherited from the map's R-LC-1).
* §5.1 and §6 item 3 apply Proposition ST(2)–(3) to the complement of `H_NS`, but `H_NS`'s gap is narrower than those parts need (R-NB-2).
* Proposition HOM's step from equal marginals to "cannot list" is not proved (R-NB-3).

The other eight are low: statements, labels, a comparison checked only where it is vacuous, and verifier coverage. No leaf label changes, and milestone 2 is not claimed.

## 1. Findings

### R-NB-1 (moderate): the family-size and fast-contest claims use results proved only for `k <= 16`

*Location:* §6 item 5 ("LC-K (map §1.1) allows any absolute `k <= 128`"); §6 item 6; §1 "Consequence" ("the contests already resolve every listed truth of size at most `4.178 x 10^12`"); §5.3, third bullet.

*Problem.* The map's review (R-LC-1) records two facts:

* LC-K extends only the polynomial-time Theorem LO-P to `k <= 128`.
* Theorem LO-F, Proposition LO-CP and the range `4.178 x 10^12` are proved only for `k <= 16`.

The map's family already has at least 25 fast branches, and this note adds 2. So "allows any absolute `k <= 128`" is true for LO-P only. Every "resolved for `|S| <= 4.178 x 10^12` (LO-CP)" in this note is unproved for the family it is used for.

*Required fix.*

1. Replace §6 item 5 by: "5. **Family size.** Adding `TWIN` and `TWIN0` adds 2 branches, so the family has at least 27. LC-K extends only the polynomial-time Theorem LO-P, to `k <= 128`. Theorem LO-F, Proposition LO-CP and the range `4.178 x 10^12` are proved only for `k <= 16` (map review R-LC-1). At `k <= 32` the LO-CP range becomes `C/77.8`. LO-F at `k > 16` needs its budget and cheap requirement re-derived, or `C` enlarged [open]."
2. In §6 item 6, §1 "Consequence" and §5.3, replace each "(LO-CP)" or "(map, LO-CP)" by "(map, LO-CP, proved for families of at most 16 branches; see item 5)".

### R-NB-2 (moderate): §5.1 and §6 item 3 use Proposition ST(2)–(3) outside their hypothesis

*Location:* §5.1, first sentence; §6 item 3 (the four kinds, labelled [proved]); plain-words summary, item 3; Corollary ST-1, first bullet.

*Problem.*

* ST(2) and ST(3) need a gap of width `w >= kappa`: the proof uses `2 kappa <= kappa + w`. `H_NS`'s condition (G) is the gap `[2 tau_N, 3 tau_N)`, so `kappa = 2 tau_N` and `w = tau_N = kappa/2`. For a truth that satisfies (G) and fails only (P), nothing in ST makes its near shifts a subgroup. So nothing makes it a near power or near-constant. Audit [E] has an example of this: `S = AAACCAACCC`, `L = 9`, `kappa = 5`. The gap is `[5, 7)`, of width 2, and the windows are pairwise distinct. The near shifts are `{1, 4, 5, 6, 9}`, which is not a subgroup (`1 + 1 = 2` is not near).
* §5.1 says that under a gap of width at least `kappa` "every remaining near-repeat truth in the band is a near `p`-th power (`3 <= p < h`) or near-constant". That omits `p = 2`. A near square can have a wide gap at some other `kappa` and still have a non-twin pair in `[2 tau_N, 3 tau_N)`. Such a truth is not in `H_NS`, so it remains.
* In §6 item 3 the list is a valid cover only because its first bullet is a catch-all. Bullets 2–4 are special cases of it. Bullets 2 and 3 are not consequences of ST at `TWIN`'s gap.
* ST(3)'s bound `f < 4 kappa` says nothing once `4 kappa >= h`. So "near-constant" there has content only for `kappa` well below `h/4`.

*Required fix.*

1. Replace the first sentence of §5.1 by: "By ST(2), if the window distances have a gap `[kappa, 2 kappa)` (width at least `kappa`), the near shifts form a subgroup `q Z_h`, so the truth is a near `p`-th power with `p = h/q`: a near square (`p = 2`, not in `H_NS` when the gap is not at `TWIN`'s scale), a higher near power (`3 <= p < h`), or, when some near shift is coprime to `h`, near-constant (`p = h`; ST(3), meaningful when `4 kappa < h`). `H_NS`'s gap `[2 tau_N, 3 tau_N)` is only `kappa/2` wide, so a truth that fails only (P) need not be of any of these kinds (audit checker [E]: `AAACCAACCC`, `L = 9`, `kappa = 5`)."
2. Replace §6 item 3 by: "3. **`R1` and `R2` with `h < 2L`, open part.** At `L >= 400`, an unlisted truth has `dmin < tau_W` and is not in `H_NS` [proved]. So some window pair has distance in `[2 tau_N, 3 tau_N)`, or some window has two partners closer than `2 tau_N` [proved, Proposition ST(4)]. [judgement] When the window distances have a gap of width at least `kappa` at some scale `kappa`, Proposition ST(2)–(3) sorts such truths into near squares (the non-twin pairs come within `3 tau_N`), near `p`-th powers with `3 <= p < h` (§5.1) and near-constant truths (§5.2). Truths with no such gap are the continuum of §5.3."
3. In the plain-words summary, item 3, replace "If the distances between stretches show a clear gap between "close" and "far"," by "If the distances between stretches show a clear gap, at least as wide as the "close" range itself,".

### R-NB-3 (moderate): Proposition HOM's "cannot list" does not follow from equal marginals

*Location:* §5.2, Proposition HOM (label "[proved, exact]") and the paragraph after it ("So any method that uses the reads only through one- and two-column frequencies … cannot list near-constant truths. Three-column statistics are needed."); Ledger, Result item 6, first bullet.

*Problem.* What is proved exactly is a fact about the two read laws: they have identical one-column and two-column marginals. Audit [I] confirms it for every gap below `L` and all 16 letter pairs. But a method that uses the empirical one- and two-column counts sees the joint law of the whole count vector. That law depends on the read law beyond its two-column marginals. For example, the per-read covariance of the indicators "`CC` at columns `(0, 1)`" and "`CC` at columns `(1, 4)`" involves `Pr[CCC at (0, 1, 4)]`. That probability differs between `S1` and `S2` by `0.0203` (audit [I]). So the count vectors have different laws. The step to "cannot list" needs an argument that this difference cannot be exploited at confidence `1 - 2^-u`, and none is given. It is plausible, because the difference is a fluctuation effect, but it is not proved. `TWIN` itself also clusters on whole-read Hamming distances, which use all columns.

*Required fix.* Replace the paragraph after the bullets by: "The construction uses a classical homometric pair of point sets (equal difference multisets, not translates). So no statistic whose expectation depends on the read law only through its one- and two-column marginals can separate `S1` from `S2` in expectation. This covers the column split and the co-occurrence link of `TWIN`, taken as population statistics [proved]. [judgement] We expect that no method using the reads only through empirical one- and two-column counts can list near-constant truths at confidence `1 - 2^-u`. Those counts' joint law does depend on three-column marginals, but only through their fluctuations. This is not proved here. Three-column statistics are the natural tool." In the Ledger, replace "homometric near-constant pairs defeat any one- and two-column statistic (Proposition HOM)" by "homometric near-constant pairs have identical one- and two-column read marginals (Proposition HOM); that this defeats every method using only those counts is [judgement]".

### R-NB-4 (low): ST(4)'s conclusion "S is a near square" needs `U != U'`

*Location:* Proposition ST(4); Ledger, Result item 3.

*Problem.* ST(4) does not assume (W0). An exact square `S = UU` can meet its hypotheses, and then `S` is not a near square by §0's definition, which requires `U != U'`. Audit [E] has an example: `S = ACGTACGT`, `L = 5`, `kappa = 1`, with gap `[1, 2)`, condition (P), and `U = U'`. In `H_NS`, (W0) excludes this, so Theorem NS is unaffected.

*Required fix.* In ST(4) replace "or `h` is even, `S` is a near square, and the only near pairs are `{W_x, W_{x+h/2}}`" by "or `h` is even, `S = U U'` with `D(S, h/2) <= 2(kappa - 1)`, and the only near pairs are `{W_x, W_{x+h/2}}`. `S` is a near square (`U != U'`) whenever its windows are pairwise distinct, as under (W0)".

### R-NB-5 (low): the comparison with bounded rotation ambiguity is checked only where that class is empty

*Location:* §4, "Relation to the audited bounded-rotation-ambiguity generator", first bullet ("`tau_0(L) < 5a` at every even `L <= 5000`"); §6 item 1.

*Problem.* The refinement claim needs every `Q = 2` BRA truth to lie in `H_NS0`, that is `tau_0(L) <= 5a` at every even `L` where the BRA class is non-empty. That means `L >= 22666`. The verifier checks `L <= 5000` only, which lies inside the empty range. The inequality is true with a wide margin. Audit [D] checks every even `L` with `32 <= L <= 10^6` and gives an analytic chain beyond. But the stated evidence does not reach the case that matters. Separately, §6 item 1's "empty below `L = 22666`" is the `Q = 2` figure. The `Q = 1` part of BRA is non-empty from about `L = 16300`, but it lies inside sepgen's row because `5a >= tau_0`.

*Required fix.*

1. Replace the first bullet by: "`tau_0(L) < 5a` at every `L >= 32` [proved: exhaustive for even `L <= 10^6`, audit checker [D]; beyond, `tau_0 <= sqrt(L ln(4L+4)/0.4355) + 2 + ln(8L)/1.255 <= 2 sqrt(L ln L) < 5 sqrt(34 L log2 L) <= 5a`], with ratio about 23 asymptotically. So the `Q = 2` BRA class lies inside `H_NS0(L)` at every even `L >= 32`."
2. In §6 item 1 add after "empty below `L = 22666`": "(for `Q = 2`; the `Q = 1` part is already inside sepgen's row, since `5a >= tau_0`)".

### R-NB-6 (low): the `TWIN0` table row omits primitivity

*Location:* §6, new-rows table, second row ("`R0`, even `L >= 32`, `D(S, s) >= tau_0` for `s notin {0, L/2}`").

*Problem.* An exact square `S = UU` can satisfy the row's condition, since `D(S, L/2) = 0` is allowed by it. The home class of §4 requires `S` primitive, but the row does not say so.

*Required fix.* Replace the row's regime cell by "`R0`, even `L >= 32`, `S` primitive, `D(S, s) >= tau_0` for `s notin {0, L/2}`".

### R-NB-7 (low): the reason given for starting `H_NS0` at `L = 32` is a non-sequitur

*Location:* §4, home class, last sentence ("At `L = 30` the averaging bound `3L^2/(4(L - 2))` does not exclude members, which is why the class starts at 32").

*Problem.* That members are not excluded at `L = 30` is a reason the class could not be empty there. It is not a reason to drop `L = 30`. The real reason is different. Sepgen proves its per-comparison and per-group bounds only for `L >= 31` and handles `L <= 30` by vacuity. With `L/2` excluded, vacuity fails at `L = 30`, so the composition has no bound to use there.

*Required fix.* Replace the sentence by: "Sepgen's per-comparison and per-group bounds are proved for `L >= 31`; below that sepgen relies on vacuity (`tau_0 > 3L^2/(4(L-1))`). With `L/2` excluded, the averaging bound is `3L^2/(4(L-2))`, which no longer makes the class empty at `L = 30` (verifier [D]). So the class is defined from the first even `L >= 31`, which is 32. Lengths below 400 are covered by `SHORT` anyway."

### R-NB-8 (low): labels that rest on grids, and an envelope that is not monotone

*Location:* §3 ("[proved, verifier [B]: exhaustive for `L <= 4000`, then on a grid to `10^15`] `tau_N(L) >= tau_W(L)`"); §3 Read budget ("the bound `m <= 51(2 bitlen(L) + 14)`, under which `m/L` decreases"); §4 Alignment ("rechecked here for even `L = 32..2000` and on a grid to `10^12`"); §3 Amplification ("exact binomial tails"); §3 ("that class is empty for every `h < 2.585 x 10^6` [numerical, verifier [D]]").

*Problem.*

* `tau_N >= tau_W` holds for every `L`, by a one-line monotonicity argument, but the note proves it by a grid.
* `51(2 bitlen(L) + 14)/L` is a sawtooth, the same issue as map R-LC-9. The conclusion holds: the exact values are checked to `2 x 10^5`, and the envelope `51(2 log2 L + 15)/L` decreases.
* The per-comparison bound beyond `L = 2000` rests on a sparse floating-point grid. That is inherited from sepgen, whose review (R-SEPG-4) records the same. Audit [D] adds every even `L` up to `20000` and a ratio-1.07 geometric grid to `10^15`, with worst `L p_cmp = 2.62 x 10^-4`. This is still numerical.
* The target verifier's "exact" binomial tails are in floating point. Audit [B] does them in rationals for `u <= 160`.
* The certificate's empty range is proved by the averaging bound plus a finite check. It is not numerical. With exact ceilings, the first `h` not excluded is `2585086` (audit [D]). The verifier's `isqrt + 1` gives `2585134`. Both exceed `2.585 x 10^6`.

*Required fix.*

1. Replace that label by "[proved: `m > m1` gives `ell_N >= ell_W`, the condition defining `Delta` is monotone in `ell`, so `Delta_N >= Delta_W` and `tau_N >= tau_W`; verifier [B] checks it to `L = 4000` and on a grid]".
2. Replace "by the bound `m <= 51(2 bitlen(L) + 14)`, under which `m/L` decreases" by "by `m <= 51(2 log2 L + 15)`, and `(2 log2 L + 15)/L` decreases".
3. In §4 Alignment, append: "[numerical beyond `L = 2000`, inherited from sepgen §4.3 and its review R-SEPG-4; the audit checker adds every even `L <= 20000` and a dense grid to `10^15`]".
4. Replace "including exact binomial tails for `u < 60`" by "including floating-point binomial tails for `u < 60` (exact rationals to `u = 160` in the audit checker)".
5. Replace "[numerical, verifier [D]]" after "`h < 2.585 x 10^6`" by "[proved: averaging and an exhaustive check, verifier [D]; the first `h` not excluded is `2585086`]". Add: "For every `Q <= 6` the class is empty below `9.6 x 10^5` (map review R-LC-7)".

### R-NB-9 (low): `TWIN`'s output can be twice as long as stated

*Location:* §3, Work, last bullet ("the output has length at most `H`").

*Problem.* Each cluster yields up to two words. On an adversarial input every cluster can have a variable column, so `r` can be as large as `2H`, and the block word then has length `r`. This is still `O(L)`, so (B3) is unaffected.

*Required fix.* Replace "and the output has length at most `H`" by "and the output has length at most `2H = 4L`".

### R-NB-10 (low): the explicit members are defined only by code

*Location:* §3, "Members outside every merged row" ("a seeded random `U` of length `h/2` (seed 506), and `U'` equal to `U` with 3 letters changed").

*Problem.* The words are fixed by the verifier's `near_square(h // 2, 3, 506)` under CPython's `random.Random`. The note does not say this, so another implementation of "seed 506" gives other words. The audit reproduced the words from that definition and confirmed every stated distance with an independent prefix-sum profile: twin `(3, 6)` and `(4, 6)`, non-twin `689` and `691`, `m_E = 3`, `D(S, h/2) = 6`.

*Required fix.* Replace that phrase by "the words `near_square(h/2, 3, 506)` of the verifier (CPython `random.Random(506)`: `U` uniform over `ACGT`, then 3 positions of `U` sampled and each changed to a uniform other letter)".

### R-NB-11 (low): verifier coverage

*Location:* `verify_506_near_repeat_bootstrap.py`; §7.

*Problem.*

* `--mutate` exits 1 whatever it catches, so the exit code does not show that every block failed.
* The mutations of [E] (`ok(b, False, ...)`) and [K] (a missing file) are placeholders. They do not show that the ST checks or the link checks can fail. The audit's [E] mutation weakens ST(4), and it is caught.
* Lemma A is checked nowhere, although §7 says "Lemma A and Proposition ST are checked only in the small cases of [E]". The audit's [A] computes the exact Bayes error for `d = 1, 2, 3`, including `1/30` at `d = 1`.
* [D] asserts only `>= 20000` and `>= 2 x 10^6` for the claimed `22666` and `2.585 x 10^6`. [J] accepts any value in `[0.3, 0.7]` for the claimed `0.493`. [A] checks `lambda^4/2 > 0.379`, while §3 uses `0.3794`.
* [H] runs `TWIN` with a word-specific threshold, as the note says. Audit [H] runs the leader pass at `theta_N` on the `h = 1400` member and gets the 700 twin classes exactly. With 100 reads per window, steps (b)–(d) give `canon(S)`. An oversized threshold merges classes.

*Required fix.*

1. Exit 1 under `--mutate` only if all 11 blocks are caught, and exit 2 otherwise.
2. Replace the [E] and [K] placeholders by semantic mutations, for example ST(4) with conclusion `N = ∅`, and a link that the note does contain removed from the root.
3. Add a Lemma A check (exact Bayes error by enumeration) to [A], or change §7 to say that Lemma A is not checked.
4. Pin [D] to `22666` and to the bisection value, pin [J] to `|p - 0.493| < 5 x 10^-4`, and check `lambda^4/2 >= 0.3794` exactly.
5. Add to §7's list of what is not checked: "`TWIN` at its own threshold on a member (see the audit checker [H])".

## 2. What holds

**Lemma R.** Correct. (a) is `X5(2)` (`N* >= c_B B^4 t/L` for `B > L`, `c_B = 1/52500`, audited; composition3 §X5) with `B >= h`. (b) is `X5(3)`. (c) holds because `L >= h/2 + 1` consecutive positions meet every residue modulo `h/2`.

**Lemma A.** Correct. The Bayes error is `(1/2) sum min`. On each differing column the per-column overlap is `4/60 = 1/15`, and `min(prod p, prod q) >= prod min(p, q)`. Equality holds at `d = 1`, which gives `1/30`. Audit [A] computes the error exactly by enumeration for `d = 1, 2, 3`.

**Lemma C and Proposition ST(1)–(3).** Correct.

* ST(1) is the discrete intermediate value property of a ±1-step walk around `Z_h`.
* For ST(2), the triangle inequality gives `d_{s+s'}(x) < 2 kappa <= kappa + w`, so the near shifts are closed under addition. The two-window cover gives `D(S, q) <= 2(kappa - 1)`.
* For ST(3), the counting identity `sum_{s != 0} D(S, s) = h^2 - sum c_a^2 >= 2 c_max f` gives `f < 2 kappa` when `c_max >= h/2`. When `c_max < h/2`, `c_max >= h/4` gives `h < 16 kappa/3` and `f < 4 kappa`.
* ST(4) is correct up to R-NB-4.

Audit [E] rechecks all of this on 28886 gap cases: binary `h <= 10`, ternary `h <= 7`, and quaternary `h <= 6` with all four letters. It checks `q | h` and `D(S, q) <= 2(kappa - 1)` explicitly.

**`H_NS` and its emptiness.** The two descriptions of `H_NS` agree in both directions. Since every window pair has distance at most `L`, a non-twin pair at distance `>= 3 tau_N` exists only if `3 tau_N <= L`. That first happens at `L = 456`, and the scan from `L = 2` shows that it fails at every smaller `L` (audit [B], exact integers). The `tau_N` and `tau_W` tables match.

**Theorem NS (`TWIN`).**

* *Membership.* For a twin pair, `h` even and `h < 2L` give `L - 1 >= h/2`, so the `(L-1)`-arc meets a defect. Non-twin pairs have `L`-distance `>= 3 tau_N >= 2`. So the `(L-1)`-windows are distinct and the fibre is a singleton. Audit [F] enumerates the full own-length `L`-spectrum fibres of every binary near square with `h <= 12` whose non-twin pairs are at distance `>= 2`: 14652 cases, all singletons and primitive. It also shows that `L - 1 >= h/2` is needed.
* *(E1).* Same-class reads have mean distance `p0 L + lambda^2 d` with `d < 2 tau_N`, and different-class reads with `d >= 3 tau_N`. `theta_N = p0 L + (5/2) lambda^2 tau_N` is at least `lambda^2 tau_N/2 >= Delta` from both. Bernstein, with variance at most `sigma2 L` (`q1(1 - q1) < sigma2`), range 1 and `ell >= ln(192 M^2)`, gives `1/384` over fewer than `M^2/2` pairs. On (E1) the seeds are one per class, and the clusters are exactly the classes.
* *(E2).* Chernoff with `eta = 1/2` gives exponents `1/8` and `1/10`, and `mu = M/h > m`. A twin cluster has `N > m` and twin shares in `[1/4, 3/4]`.
* *(E3).* The means `19/20`, `[1/4, 43/60]` and `1/60` give the exponents `49/1800`, `1/32` and `169/7200`. The worst case is `49/3600` at `N > m/2`. There are at most `6 h L` events.
* *(E4).* For every letter configuration the link summand has mean `+lambda^2` (right link) or `-lambda^2`, for reads of either twin (audit [A], all 144 configurations). Hoeffding gives `exp(-lambda^4 N/2)`, and `lambda^4/2 = 0.379417 >= 0.3794` (exact).
* *The four union bounds.* All four hold at every `L`, by the coefficient `51/ln 2 >= 3600/49` (audit [B], with a rational bound on `ln 2`). The block budget is `4/384 = 1/96 < 1/64`. The vote tails are `<= 2^-u` in exact rationals for `u <= 160`.
* *Chaining and wrap.* `h > L` distinct words, unique successors, one `h`-cycle. Reads are cyclic windows, so reads across the origin need no special case. This holds from `h = L + 2`, the first even length in the band, up to `h = 2L - 2`. For odd `h` there are no twin clusters.
* *The theorem's own threshold.* The audit ran the leader pass at `900 Ham <= 87 L + 1960 tau_N` on the `h = 1400` member (19600 reads) and got exactly the 700 twin classes. With 100 reads per window, steps (b)–(d) give `canon(S)` (audit [H]).

**Work for `TWIN` and `TWIN0`.**

* `TWIN` uses only `g M <= n/H` reads, each compared with at most `H` seeds, so the leader passes cost `g M H L <= nL`. Columns and links cost `O(g M L)`. Assembly over at most `2H` words costs `O(g H^2 L) <= O(g M H L)`.
* `TWIN0`'s alignment costs `O(g m L^2)`. Its guard `m g L <= n` makes that at most `O(nL)`. The folded counts and the orientation sums are `O(g m L)`.

**Read budgets.** `c_NS = 5 x 10^5`: the largest need is `4.697 x 10^5`, at `L = 456`, in exact rationals over `456 <= L <= 2 x 10^5`, with a decreasing envelope beyond (audit [C]). It is about `2.36 x 10^5` at `L = 1000`. The steps `ceil(u/2)/u <= 2/3` for `u >= 3` and, for `TWIN0`, `m g <= 128u + 32b <= 320(u + ln L)` with `10^11 x 10^-8 = 1000 >= 320` hold. Both budgets are in units of `N*(|S|, L, 2^-u)`, through `X5(2)` and `X5(3)`.

**Theorem NS0 (`TWIN0`).**

* *Alignment.* With `T` at `D = tau_0` and coupling `p0 <= q1`, every offset outside `{r*, r* + L/2}` scores above `T` on the alignment event. So every aligned read is the true-frame read or its half turn.
* *Swap invariance.* Folded pairs and `sigma - kappa` are invariant (audit [A], all 256 quadruples, every letter configuration). On the alignment event the statistics are therefore those of iid true-frame copies of `R_A`, and the union bound needs no conditioning.
* *Statistics.* The folded-pair gap is `209/240` (minimum over all 16 letter pairs). The folded mean is `±2 lambda^2` with range `[-2, 2]`.
* *Per group and amplification.* `exp(-0.3791 x 32 b) <= L^-17.5`, `5 L^-16.5 <= L^-11`, `p_group <= 1/(16 sqrt L)` and `2^g p^{g/2} <= 2^-u` all hold. A group outputs `R_A` or `rot_{L/2} R_A`, and both canonicalise to `canon(S)`.
* *Non-empty.* Audit [H] ran six groups of `m = 32 b` reads at `L = 64` on near squares with 2 defects and other shifts `>= tau_0(64) = 34`. All six recovered `canon(S)`.

**The comparison with BRA at `Q = 2`.** It holds, with R-NB-5's evidence. `C_Q = 237568`, `A_Q = 34`, and the first even `L` not excluded is `22666`, with exact ceilings. The factor `23` and the `7 x 10^13` reconstruction are right.

**Explicit members.**

* At `L = 1000`, `h = 1400`: twin distances `[3, 6]`, non-twin `>= 689 >= 642`. The word has (W0), (G) and (P). It lies in `R2` and outside the marker band (`3h >= 4L`). It is not `a^{h-1} c`. With `dmin = 3 < 200`, it is outside `H_WS`, `W_R1`, `W_band` and `H_gamma3`. It is outside both length certificates, whose band is `5h < 6L`. So it is outside every merged row.
* At `h = 1100`: twin distances `[4, 6]`, non-twin `>= 691`, in `R1`. `D(S) <= D(S, h/2) = 6` puts it outside the separated length certificate's class (A). The bounded-ambiguity class is empty at this length. Only its marker membership is unchecked, as the note says.

**Proposition HOM, exact part.**

* Every 2-point gapped spectrum agrees, for all 40 gaps.
* The exact one- and two-column read marginals agree, for every gap below `L` and all 16 letter pairs. By uniform starts, this covers every pair of read columns.
* The words are not rotations or reflections of each other. Both are primitive, with distinct 29-windows, so both are in `C_506(30)`. All window pairs are within 12.
* `CCC` at `(0, 1, 4)` separates them.

**Proposition GZ.** The exact rational join probability is `0.493193` (`Bin(900, 29/300) + Bin(100, 871/900) <= 183`, `Delta_W(1000) = 87`, `d = 100`). The first part is Lemma C.

**Lemma GS.** The second moments are `3307/3136` (same letter) and `59/3136` (different letter), and `E M(a, Y) = 1[a = c]` (audit [A]).

**Corrections to the map.** These hold, apart from item 3 (R-NB-2) and items 5–6 (R-NB-1):

* Item 1: the BRA row really is absent from the map's `R0` rows.
* Item 2: correct as set algebra.
* Item 4: correct with its labels.

**Links.** All 14 relative links resolve: 13 in the clone, and the map in the sibling folder (audit [K]).

## 3. Memory and process notes

Nothing in user memory bore on the mathematics. No push, PR, comment or post was made. The clone at `/home/user/audit14/repo` was used read-only. The originals in `/home/user/w13` were not edited.

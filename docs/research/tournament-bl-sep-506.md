# Fast tournament contests at `B = L`: every contest is cheap unless both candidates are near-periodic and close (#506, exactly `epsilon = 1/20`)

Status: **research note, proved here (elementary), not audited, not Lean-checked.** Session 51, 2026-12-23, branch `research/506-s51-toursep-20261223`, based on `origin/optimal-noisy` at `18d4dd72`. It works on the speed question (a) of [tournament-composition-506.md](tournament-composition-506.md) §4.4 at the slice `B = L` (`h = L`). No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Plain-words summary

The head-to-head contests of the tournament note are slow because judging them exactly takes time proportional to reads times genome length. This note shows that, when the genome is exactly one read long, almost every contest can be judged quickly and from very few reads: one simple per-read vote (which candidate does this read match better, after trying every rotation) is right more than half the time, unless both candidates look almost the same after some shift of themselves and also almost the same as each other. A majority over a few dozen times log(1/delta) reads then decides the contest. So the tournament only stays slow for contests between two "almost repeating" candidates that are close to each other. When the true genome is not almost repeating, the whole tournament runs in straight-line time.

## 1. Setting and notation

`h = L >= 2`. For a circular word `w` of length `L` and `s in Z_L`, `rot_s w` is `w` shifted by `s`. Every read is `Y = rot_phi(S)` with each base substituted independently with probability `1/20` (to each other base with probability `1/60`), `phi` uniform. For words `x, y` of length `L`, `mm(x, y)` is the number of positions where they differ.

* *Self-distance* `D_w(s) = mm(w, rot_s w)`; `w` is *`tau`-separated* if `D_w(s) >= tau` for every `s != 0`.
* *Rotation distance* `d(g, g') = min_rho mm(g', rot_rho g)`; `d >= 1` iff `g'` is not a rotation of `g`.
* *Per-read vote* between candidates `g` and `g'`: `vote(Y) = g` if `min_theta mm(Y, rot_theta g) <= min_theta mm(Y, rot_theta g')`, else `g'`. It costs `O(L^2)` word operations (all rotations, both words).

Constants: `a = 0.9333...` is `19/20 - 1/60`; `f = 2 sqrt(19/1200) + 1/30 = 0.28499...`; `ln(1/f) >= 1.255`; `d_1(L) = ceil( sqrt( L ln(4L+4) / 0.4355 ) )`; `tau_0(L) = d_1(L) + ceil( ln(8L) / 1.255 )`.

## 2. The per-read vote

**Lemma V1 (far pairs).** [proved] If `d(g, g') >= d_1(L)`, then `Pr_g[vote(Y) != g] <= 1/4` and `Pr_{g'}[vote(Y) != g'] <= 1/4`.

*Proof.* Under `g`, `mm(Y, rot_phi g)` is a sum of `L` independent indicators of mean `1/20`, so by Hoeffding `Pr[min_theta mm(Y, rot_theta g) > L/20 + x] <= exp(-2x^2/L)`. For each `theta`, `mm(Y, rot_theta g')` is a sum of `L` independent indicators: at the `e_theta = mm(rot_theta g', rot_phi g) >= d` positions where the words differ the indicator has mean `59/60`, elsewhere `1/20`; its mean is at least `L/20 + a d`. By Hoeffding and a union bound over the `L` rotations, `Pr[min_theta mm(Y, rot_theta g') < L/20 + a d - y] <= L exp(-2y^2/L)`. With `x = y = a d / 2`, the vote errs with probability at most `(L+1) exp(-a^2 d^2 / (2L)) <= (L+1) exp(-0.4355 d^2/L) <= 1/4` because `a^2/2 >= 0.4355` and `d >= d_1`. The same argument with the roles swapped bounds the error under `g'`. ∎

**Lemma V2 (one separated word, close pair).** [proved] Let `1 <= d = d(g, g')` and suppose `g` is `tau`-separated with `tau - d >= ln(8L)/1.255`. Then each of the two vote errors is at most `f + 1/8 < 0.41`.

*Proof.* Under `g`, let `rho` attain `d`, so the rotation `theta*` of `g'` that is aligned with the read's frame has `e_{theta*} = d`. For any rotation `theta` of `g'`, `mm(Y, rot_theta g') - mm(Y, rot_phi g) = sum_{j in E_theta} X_j`, where `E_theta` is the set of `e_theta` positions where `rot_theta g'` and `rot_phi g` differ, and the `X_j` are independent with `Pr[X_j = 1] = 19/20` (the read keeps `g`'s base), `Pr[X_j = -1] = 1/60` (the read shows `g'`'s base), `Pr[X_j = 0] = 1/30`. By Chernoff with `lambda = (1/2) ln 57`, `Pr[sum X_j <= 0] <= f^{e_theta}`. For `theta != theta*`, the triangle inequality gives `e_theta >= D_g(theta - theta*) - d >= tau - d`. The vote errs only if some `theta` has `sum <= 0`, so the error is at most `f^d + L f^{tau - d} <= f + 1/8`. Under `g'`, the read is `rot_phi g'` plus noise; the aligned rotation of `g` differs at `d` positions and every other rotation `theta` of `g` differs at `e'_theta >= D_g(theta - theta') - d >= tau - d` positions, so the same bound holds (only `g`'s separation is used). ∎

**Corollary V (the SEP condition).** [proved] Call a pair `(g, g')` of non-rotations **SEP** if `d(g, g') >= d_1(L)`, or one of the two words is `tau_0(L)`-separated. For a SEP pair each vote error is below `0.41` under both hypotheses. (If `d < d_1` and the separated word has `tau >= tau_0`, then `tau - d >= ln(8L)/1.255`, so Lemma V2 applies; otherwise Lemma V1 does.)

## 3. Cheap contests

**Lemma C (majority vote).** [proved] For a SEP pair and `m` independent reads, the majority of the `m` votes (ties to `g`) is wrong with probability at most `exp(-2 (0.09)^2 m) = exp(-0.0162 m)` under each hypothesis. With `m_1 = ceil( ln(4k/delta) / 0.0162 )` it is at most `delta/(4k)`.

*Proof.* Each vote is correct with probability at least `0.59`, independently; Hoeffding on the number of correct votes. ∎

**Theorem SEP-TOUR (`B = L`).** [proved] Run `TOUR_L` of [tournament-composition-506.md](tournament-composition-506.md) §3 with this contest rule: a SEP pair (checked offline from the two candidates in `O(L^2)` time) is decided by Lemma C on `m_1` fresh second-half reads; a non-SEP pair is decided by the exact likelihood sign of the tournament note. Evaluate each candidate's SEP contests first and drop a candidate at its first loss; run a non-SEP contest only between two candidates that have both won all their SEP contests. Then:

1. *Correctness* is that of Theorem TC: at `n >= C N*(L,L,delta)` the output is a rotation of `S` with probability at least `1 - delta`, for every `S in C_L`. (A SEP contest that involves `S` is lost by `S` with probability at most `delta/(4k)` by Lemma C, the same bound Lemma 1 gives; non-SEP contests are unchanged.)
2. *Speed.* If `S` is `tau_0(L)`-separated, then with probability at least `1 - delta`, no non-SEP contest is run and the tournament costs `O(k^2 m_1 L^2) = O(k^2 (t + ln k) L^2)` word operations. Since `N*(L,L,delta) >= c_= L (t + ln L)` (`X5(3)`, PROVED-AUDITED, E07), this is `O(nL)` at `n >= C N*` for an absolute `C` (`k` fixed).

*Proof of 2.* On the event that every contest involving `S` is won by `S` (probability at least `1 - delta/2`, as in Theorem TC's proof), every other candidate `g` loses its contest against `S`, which is SEP because `S` is separated, and is dropped before any non-SEP contest; `S` itself has only SEP contests. ∎

At `B = L` the fast-membership question (b) of the tournament note is empty: the fibre condition is automatic at `h = L` and primitivity is `O(L)`.

## 4. What this leaves open

[open] *Fast near-periodic contests at `B = L`:* a test for pairs `(g, g')` with **neither** word `tau_0(L)`-separated **and** `d(g, g') < d_1(L)`, in `O(nL)` worst case, with the two-sided guarantee pinned in [tournament-composition-506.md](tournament-composition-506.md) §4.4. Together with raw completeness on all of `C_L`, this would make the `B = L` slice of the `B`-known target worst-case `O(nL)` without any `(P-sound)` obligation. Both words are then near-periodic (some shift moves each by fewer than `tau_0 = O(sqrt(L ln L))` positions) and they are within `O(sqrt(L ln L))` of each other up to rotation; this is the regime the merged near-periodic notes already study ([near-periodic-remainder-506.md](near-periodic-remainder-506.md) and its predecessors).

[judgement] For `tau_0`-separated truths at `B = L`, the separated-rotation generator of [separated-alignment-506.md](separated-alignment-506.md) §1 is a natural raw-complete branch; checking that its separation threshold and read count fit `tau_0(L)` and `N*` is a separate step and is not claimed here.

## 5. Finite verifier

[verify_506_tournament_bl_sep.py](verify_506_tournament_bl_sep.py) (standard library only) checks the constants (`a`, `a^2/2 >= 0.4355`, `f` bracketed by rationals, `ln(1/f) >= 1.255`, the `0.41` and `0.59` margins, `2 (0.09)^2 = 0.0162`), the Chernoff step exactly for `e <= 40` (the exact law of `sum X_j` against `f^e`), the threshold inequalities behind `d_1` and `tau_0` for `L = 2..10^6` on a grid, and on all words with `L <= 8` that `D_w`, `d(g, g')` and the SEP test are computed as defined and that Lemma V2's triangle inequality `e_theta >= D_g(theta - theta*) - d` holds for every pair and rotation.

## Ledger

**Question:** Can the pairwise contests of the tournament composition be judged in `O(nL)` at `B = L`?

**Result:** Yes for every SEP pair (rotation distance at least `d_1(L) = O(sqrt(L ln L))`, or one word `tau_0(L)`-separated): a majority of `O(t + ln k)` per-read minimum-distance votes decides it, `O((t + ln k) L^2)` work. With an elimination order, the whole `B = L` tournament is `O(nL)` whenever the truth is `tau_0`-separated, and correct for every truth. The open remainder is contests between two near-periodic, mutually close candidates.

**Epistemic class:** proved (Lemmas V1, V2, C, Theorem SEP-TOUR); judgement in §4 about the separated generator. Not audited.

**Assumptions:** the scope lock; `h = L`; Theorem TC and its repairs; `X5(3)` for the `O(nL)` comparison.

**Evidence:** proofs above; the finite verifier.

**Failed approaches:** a single read's exact likelihood ratio at `O(L)` cost was not attempted; the vote replaces it by a coarser statistic that keeps a constant per-read margin on SEP pairs.

**Recommended next packet:** an independent audit; then the near-periodic close-pair contest of §4, starting from a periodic background with a few defects, where the per-read likelihood splits into a background part depending only on the rotation modulo the period and a defect part.

# Fast tournament contests at `B = L`: every contest is cheap unless both candidates are near-periodic and close (#506, exactly `epsilon = 1/20`)

Status: **research note, proved here (elementary); independently audited, PASS with repairs R-TS-1..R-TS-7 ([tournament-bl-sep-506-review.md](tournament-bl-sep-506-review.md), audit checker [verify_506_tournament_bl_sep_audit.py](verify_506_tournament_bl_sep_audit.py)), repairs applied in place; not Lean-checked.** Session 51, 2026-12-23, branch `research/506-s51-toursep-20261223`, based on `origin/optimal-noisy` at `18d4dd72`. It works on the speed question (a) of [tournament-composition-506.md](tournament-composition-506.md) §4.4 at the slice `B = L` (`h = L`). No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Plain-words summary

The head-to-head contests of the tournament note are slow because judging them exactly takes time proportional to reads times genome length. This note shows that, when the genome is exactly one read long, almost every contest can be judged quickly and from very few reads: one simple per-read vote (which candidate does this read match better, after trying every rotation) is right more than half the time, unless both candidates look almost the same after some shift of themselves and also almost the same as each other. A majority over a few dozen times log(1/delta) reads then decides the contest. So the tournament only stays slow for contests between two "almost repeating" candidates that are close to each other. When the true genome is not almost repeating, the whole tournament runs in straight-line time with probability at least `1 - delta`, once there are enough reads (a constant times the best possible number).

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

**Corollary V (the SEP condition).** [proved] Call a pair `(g, g')` of non-rotations **SEP** if `d(g, g') >= d_1(L)`, or one of the two words is `tau_0(L)`-separated. For a SEP pair each vote error is below `0.41` under both hypotheses. (If `d < d_1` and the separated word has `tau >= tau_0`, then `tau - d >= ln(8L)/1.255`, so Lemma V2 applies; otherwise Lemma V1 does. Lemma V2 is stated with `g` as the separated word, but its two bounds control `Pr[sum <= 0]` and so do not depend on the tie rule; renaming the two words is therefore legitimate, and either word's separation suffices. The other triangle inequality `e_theta >= D_{g'}(.) - d` also holds, under either hypothesis. Repair R-TS-5.)

## 3. Cheap contests

**Lemma C (majority vote).** [proved] For a SEP pair and `m` independent reads, the majority of the `m` votes (ties to `g`) is wrong with probability at most `exp(-2 (0.09)^2 m) = exp(-0.0162 m)` under each hypothesis. With `m_1 = ceil( ln(4k/delta) / 0.0162 )` it is at most `delta/(4k)`.

*Proof.* Each vote is correct with probability at least `0.59`, independently; Hoeffding on the number of correct votes. ∎

**Algorithm `SEPTOUR_L`** (repairs R-TS-1, R-TS-2, R-TS-4). Inputs and first half as in `TOUR_L` of [tournament-composition-506.md](tournament-composition-506.md) §3 (with `B = L`, `k <= 16` branches, `t = log2(1/delta)`); write `n_2` for the number of second-half reads and `G` for the set of candidates (after the class filter).

0. *Guard.* If `n < 2 m_1 L`, output `A^L`.
1. *SEP phase.* For each unordered pair `{g, g'}` of `G` that is SEP (checked from the two candidates alone in `O(L^2)` time), play **one** contest in a fixed orientation: the majority of the votes on the **first `m_1` reads of the second half** (the same `m_1` reads for every SEP contest). A candidate *survives* if it wins every SEP contest it plays.
2. *Non-SEP phase.* For each unordered pair of survivors that is not SEP, decide the contest by the exact likelihood sign of `TOUR_B` on **all `n_2`** second-half reads.
3. *Output.* The survivor that wins all its non-SEP contests against other survivors, if there is exactly one; otherwise `A^L`.

(Keeping `TOUR_L`'s literal step 4, "a candidate that won against every other candidate", together with elimination can miss the truth. Take `k = 3`: `(S, g)` is non-SEP, `h` beats `g` in their SEP contest, and `S` beats `h` in theirs. Then `g` is dropped, the contest `S`–`g` is never run, and `S` has no recorded win over `g`. Step 3 above only compares survivors.)

**Theorem SEP-TOUR (`B = L`).** [proved] Add the term `2.6 x 10^10 N*(L,L,delta)` to the maximum in Theorem TC's threshold (it does not change the merged constant `C < 3 x 10^14`, which is dominated by `9 c_q N*` with `c_q <= 1.4 x 10^13`). Then for `SEPTOUR_L`:

1. *Correctness* is that of Theorem TC: at `n >= C N*(L,L,delta)` the output is a rotation of `S` with probability at least `1 - delta`, for every `S in C_L`.
2. *Speed.* If `S` is `tau_0(L)`-separated, then with probability at least `1 - delta` and at `n >= C N*`, no non-SEP contest is run and the tournament costs `O(k^2 m_1 L^2) = O(k^2 (t + ln k) L^2)` word operations, which is `O(nL)`.
3. *Worst case of the SEP phase.* For every `n >= 1`, steps 0 and 1 cost `O(k^2 nL)` word operations. (Step 2 can still cost polynomial time on a bad event or when `S` is not separated.)

*Read bookkeeping.* For `k <= 16` and `t >= 3`, `m_1 = ceil((ln(4k) + t ln 2)/0.0162) <= 129 t`. With `X5(3)` (PROVED-AUDITED, E07), `N*(L,L,delta) >= 10^-8 L (t + ln L)`, so `2.6 x 10^10 N* >= 260 L (t + ln L) >= 2 m_1 L`. Hence at Theorem TC's threshold the guard of step 0 never fires, and `n_2 >= m_1`, so step 1 has its reads; Lemma 1's requirement `n_2 >= N*(L, L, delta'')` for step 2 is unchanged from Theorem TC. If one prefers disjoint reads per SEP contest, multiply the added term by `k(k-1)/2 <= 120`; the conclusion is the same.

*Proof of 1.* Fix the first half; then `G` and which pairs are SEP are fixed. Let `E` be the first-half event of Theorem TC (some branch outputs a rotation of `S`, so `S in G`), of probability at least `1 - delta/2`. Under truth `S`, each SEP contest `(S, g)` is lost with probability at most `delta/(4k)` (Lemma C), which is no larger than the `2 delta'' = delta/(2k)` that Lemma 1 gives for an exact contest (repair R-TS-3); each non-SEP contest `(S, g)`, if run, is lost with probability at most `delta/(2k)` (Lemma 1, on `n_2 >= N*(L,L,delta'')` reads). These are fixed events once the first half is fixed, so no independence between contests is needed: the union over the at most `k - 1` contests involving `S` gives probability at least `1 - delta/2` that `S` wins every contest it could play. On that event and on `E`, `S` survives step 1, wins every non-SEP contest against other survivors, and every other survivor `g` loses its non-SEP contest against `S` (if `(S, g)` were SEP, `g` would not have survived). So `S` is the unique survivor that wins all its non-SEP contests, and step 3 outputs it. Total probability at least `1 - delta`. (The tournament logic is checked exhaustively for `k <= 4` in the audit checker, part [F].) ∎

*Proof of 2.* On the same event (and `E`, probability at least `1 - delta`), every other candidate `g` plays a contest against `S`, which is SEP because `S` is separated, and loses it; so `S` is the only survivor and step 2 runs nothing. Step 1 checks at most `k(k-1)/2` pairs at `O(L^2)` each and plays each SEP contest on `m_1` reads at `O(L^2)` per vote. Since `m_1 = O(t)` for `k <= 16`, and `t L <= 10^8 N*(L,L,delta)` by `X5(3)`, the cost `O(k^2 m_1 L^2) = O(t L^2) = O(L N*) = O(nL)` at `n >= C N*` (the `ln L` term of `X5(3)` is not needed; `C` absorbs the `10^8`). ∎

*Proof of 3.* Step 0 is `O(1)`. If step 1 runs, `n >= 2 m_1 L`, so its cost `O(k^2 L^2 + k^2 m_1 L^2) = O(k^2 m_1 L^2) <= O(k^2 nL)`. ∎

*Remark (small `L`).* For `L <= 30` no `tau_0(L)`-separated word exists (averaging gives `min_{s != 0} D_w(s) <= (L^2 - L^2/4)/(L - 1)`, which is below `tau_0(L)` there; audit checker part [D]), so item 2 is vacuous there; it is not needed there either, because at bounded `L` the factor `L^2 / L` is a constant. Likewise `d_1(L) <= L` first holds at `L = 9`, so Lemma V1 is vacuous (but true) for `L <= 8`.

At `B = L` the fast-membership question (b) of the tournament note is empty: the fibre condition is automatic at `h = L` and primitivity is `O(L)`.

## 4. What this leaves open

[open] *Fast near-periodic contests at `B = L`:* a test for pairs `(g, g')` with **neither** word `tau_0(L)`-separated **and** `d(g, g') < d_1(L)`, in `O(nL)` worst case, with the two-sided guarantee pinned in [tournament-composition-506.md](tournament-composition-506.md) §4.4. Together with raw completeness on all of `C_L` (with each branch worst-case `O(nL)`), the guard of step 0, and a near-periodic test that is itself worst-case `O(nL)` per pair, this would make the `B = L` slice of the `B`-known target worst-case `O(nL)` without any `(P-sound)` obligation (repair R-TS-6). Both words are then near-periodic (each word differs from some non-trivial shift of itself in fewer than `tau_0 = O(sqrt(L ln L))` positions) and they are within `O(sqrt(L ln L))` of each other up to rotation; this is the regime the merged near-periodic notes already study ([near-periodic-remainder-506.md](near-periodic-remainder-506.md) and its predecessors).

[judgement] For `tau_0`-separated truths at `B = L`, the separated-rotation generator of [separated-alignment-506.md](separated-alignment-506.md) §1 is a natural raw-complete branch; checking that its separation threshold and read count fit `tau_0(L)` and `N*` is a separate step and is not claimed here.

## 5. Finite verifier

[verify_506_tournament_bl_sep.py](verify_506_tournament_bl_sep.py) (standard library only) checks the constants (`a`, `a^2/2 >= 0.4355`, `f` bracketed by rationals, `ln(1/f) >= 1.255`, the `0.41` and `0.59` margins, `2 (0.09)^2 = 0.0162`), the Chernoff step exactly for `e <= 40` (the exact law of `sum X_j` against `f^e`), the threshold inequalities behind `d_1` and `tau_0` for `L = 2..10^6` on a grid (in floating point; since `d_1` is defined by that inequality, this mostly checks rounding), and, for `L = 2..6` (all pairs of rotation classes for `L <= 4`, every 7th class at `L = 5, 6`), that `d(g, g') >= 1` for non-rotations and that Lemma V2's triangle inequality `e_theta >= D_g(theta - theta*) - d` holds for every pair and rotation. It implements no SEP test and checks no vote error and no Lemma C bound (repair R-TS-7). Those are checked by the independent audit checker [verify_506_tournament_bl_sep_audit.py](verify_506_tournament_bl_sep_audit.py): exact per-read vote errors (integer weights) for 8424 ordered pairs at `L <= 6` against the intermediate bounds of the proofs of V1 and V2, the exact law of the difference sum, Lemma C against the exact binomial tail for `m <= 400`, the read bookkeeping of `SEPTOUR_L`, the tournament logic exhaustively for `k <= 4`, and a seeded Monte Carlo at `L = 64`.

## Ledger

**Question:** Can the pairwise contests of the tournament composition be judged in `O(nL)` at `B = L`?

**Result:** Yes for every SEP pair (rotation distance at least `d_1(L) = O(sqrt(L ln L))`, or one word `tau_0(L)`-separated): a majority of `O(t + ln k)` per-read minimum-distance votes decides it, `O((t + ln k) L^2)` work. The tournament `SEPTOUR_L` (one SEP contest per pair on shared reads, survivors only in the exact phase, a small-`n` guard, and an added `2.6 x 10^10 N*` term that leaves `C < 3 x 10^14` unchanged) is correct for every truth, its SEP phase is worst-case `O(nL)`, and with probability at least `1 - delta` at `n >= C N*` the whole tournament is `O(nL)` whenever the truth is `tau_0`-separated. The open remainder is contests between two near-periodic, mutually close candidates.

**Epistemic class:** proved (Lemmas V1, V2, C, Theorem SEP-TOUR); judgement in §4 about the separated generator. Independently audited: PASS with repairs R-TS-1..R-TS-7, applied in place ([tournament-bl-sep-506-review.md](tournament-bl-sep-506-review.md)).

**Assumptions:** the scope lock; `h = L`; Theorem TC and its repairs; `X5(3)` for the `O(nL)` comparison.

**Evidence:** proofs above; the finite verifier; the independent audit and its checker.

**Failed approaches:** a single read's exact likelihood ratio at `O(L)` cost was not attempted; the vote replaces it by a coarser statistic that keeps a constant per-read margin on SEP pairs.

**Recommended next packet:** the near-periodic close-pair contest of §4, starting from a periodic background with a few defects, where the per-read likelihood splits into a background part depending only on the rotation modulo the period and a defect part.

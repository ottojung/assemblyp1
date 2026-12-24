# Fast tournament contests at `B = L` for every truth that is not log-near-periodic (#506, exactly `epsilon = 1/20`)

Status: **research note, proved here (elementary); independently audited, PASS with repairs R-LS-1..R-LS-8 ([tournament-bl-logsep-506-review.md](tournament-bl-logsep-506-review.md), audit checker [verify_506_tournament_bl_logsep_audit.py](verify_506_tournament_bl_logsep_audit.py)), repairs applied in place; not Lean-checked.** Session 51, 2026-12-24, branch `research/506-s51-logsep-20261224`, based on `origin/optimal-noisy` at `c64a3b38`. It strengthens [tournament-bl-sep-506.md](tournament-bl-sep-506.md) (audited, repairs R-TS-1..7 applied): the separation needed for a fast tournament drops from `tau_0(L) = Theta(sqrt(L ln L))` to `tau_*(L) = Theta(ln L)`. No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Plain-words summary

The earlier note showed that the per-read vote decides a head-to-head contest quickly unless the two candidates are fairly close and both look almost the same after a shift of themselves. Its "fairly close" meant within about the square root of the length. This note shows that the vote's error is controlled by one number that can be computed from the two candidates alone, and that this number is small unless the candidates are within a few times log of the length of each other **and** both repeat themselves after some shift with only a few times log of the length exceptions. So, with probability at least `1 - delta` once there are enough reads, the tournament is fast for every true genome except those that almost exactly repeat; such genomes are a vanishing fraction of all genomes.

## 1. Setting

As in [tournament-bl-sep-506.md](tournament-bl-sep-506.md) §1: `h = L >= 2`, reads `Y = rot_phi(S)` plus independent substitutions with probability `1/20` (`1/60` to each other base), `mm` the Hamming distance, `D_w(s) = mm(w, rot_s w)`, `d(g, g') = min_rho mm(g', rot_rho g)`, the per-read vote `vote(Y) = g` iff `min_theta mm(Y, rot_theta g) <= min_theta mm(Y, rot_theta g')`, and `f = (sqrt 57 + 1)/30 = 0.28499...`, `ln(1/f) >= 1.255`.

For two words `g, g'` define the **profile** `e_theta = mm(rot_theta g', g)` (`theta in Z_L`) and

`beta(g, g') = sum_{theta in Z_L} f^{e_theta}`.

Since `mm(rot_theta g', g) = mm(rot_{-theta} g, g')`, the multiset of the `e_theta` is the same for `(g, g')` and `(g', g)`, so `beta` is symmetric and invariant under rotating either word. `min_theta e_theta = d(g, g')`. All `e_theta` are computed in `O(L^2)` word operations.

Constants: `d_0(L) = ceil( ln(8L) / 1.255 )` and `tau_*(L) = ceil( (ln(2.5 L) + ln(8.7 L)) / 1.255 )`. For example `tau_*(64) = 10`, `tau_*(10^6) = 25`, while `tau_0(64) = 34`, `tau_0(10^6) = 5922`.

## 2. The vote error is at most `beta`

**Lemma V3.** [proved] If `g'` is not a rotation of `g`, then `Pr_g[vote(Y) != g] <= beta(g, g')` and `Pr_{g'}[vote(Y) != g'] <= beta(g, g')`. In particular every vote error is at most `L f^{d(g, g')}`, which is at most `1/8` when `d(g, g') >= d_0(L)`.

*Proof.* Under `g`, write `Y` for the read with frame `phi`. If the vote errs, `min_theta mm(Y, rot_theta g') < min mm(Y, rot g) <= mm(Y, rot_phi g)`, so some `theta` has `Delta_theta = mm(Y, rot_theta g') - mm(Y, rot_phi g) <= 0`. Positions where `rot_theta g'` and `rot_phi g` agree contribute 0 to `Delta_theta`. At each of the `e'_theta = mm(rot_theta g', rot_phi g)` positions where they differ, the contribution is `X_j = [Y_j != g'-base] - [Y_j != g-base]`, which is `+1` with probability `19/20`, `-1` with probability `1/60` and `0` with probability `1/30`, independently over positions. With `lambda = (1/2) ln 57`, `E exp(-lambda X_j) = f`, so by Markov `Pr[Delta_theta <= 0] <= f^{e'_theta}`. The multiset `{e'_theta}` is the profile of `(g, g')` (rotate by `phi`), so the union bound gives `beta`. Under `g'` the vote errs only if some rotation `theta` of `g` has `mm(Y, rot_theta g) <= mm(Y, rot_phi g')` (non-strict, which the same bound covers); the multiset of these distances is again the profile. Finally `beta <= L f^d`, and `L f^d <= 1/8` iff `d ln(1/f) >= ln(8L)`. ∎

This contains Lemma V1 of the earlier note (with the far threshold `d_1 = Theta(sqrt(L ln L))` replaced by `d_0 = Theta(ln L)`) and Lemma V2 (which bounds the same sum using the separation of one word).

**Definition (SEP\*).** A pair of non-rotations is SEP\* if a computed value `beta^` with `|beta^ - beta(g, g')| <= 0.005` satisfies `beta^ <= 0.405`. `beta^` is computed by one fixed deterministic procedure from the sorted profile (so it is the same in either orientation and depends on the two candidates alone): compute `f` and the table `f^0, ..., f^L` in fixed point with `p >= 2 log2 L + 10` bits; each term then has absolute error at most `L 2^-p`, so the sum has error at most `L^2 2^-p <= 0.001`. This fits the `Theta(log(nL))`-bit word-RAM in `O(1)` words per number, at `O(L)` cost for the table and `O(L^2)` per pair for the profile (repair R-LS-3). So SEP\* implies `beta <= 0.41`, and not SEP\* implies `beta > 0.40`. The test costs `O(L^2)` per pair.

**Corollary.** [proved] For a SEP\* pair every vote error is at most `0.41` under both hypotheses, i.e. each vote is correct with probability at least `0.59`, which is the only hypothesis the proof of Lemma C of the earlier note uses (repair R-LS-2). So Lemma C applies unchanged: a majority of `m_1 = ceil( ln(4k/delta) / 0.0162 )` votes errs with probability at most `delta/(4k)`.

## 3. Which pairs are not SEP\*

**Lemma S.** [proved] If `g'` is not a rotation of `g` and `beta(g, g') > 0.40`, then

1. `d(g, g') < ln(L/0.40) / 1.255`, and
2. both `g` and `g'` have a non-zero shift `s` with `D(s) < tau_*(L)`.

*Proof.* (1) `0.40 < beta <= L f^d`, so `d ln(1/f) < ln(L/0.40)`. (2) Fix `theta*` with `e_{theta*} = d`. Since `d >= 1`, `f^d <= f < 0.285`, so `sum_{theta != theta*} f^{e_theta} > 0.40 - 0.285 = 0.115`; one of these `L - 1` terms exceeds `0.115/(L - 1)`, so some `theta != theta*` has `e_theta ln(1/f) < ln((L-1)/0.115)`. By the triangle inequality, `D_{g'}(theta - theta*) = mm(rot_theta g', rot_{theta*} g') <= e_theta + e_{theta*} < (ln((L-1)/0.115) + ln(L/0.40)) / 1.255 <= tau_*(L)`, and `theta - theta* != 0`. For `g`, apply the same argument to the profile of `(g', g)`, which is the same multiset. ∎

(The hypothesis that `g'` is not a rotation of `g` is needed: `w = AACGCTG` is `tau_*(7) = 6`-separated, yet `beta(w, w) >= 1`. Repair R-LS-1. In the tournament it always holds, since `G` keeps one representative per rotation class.)

Call a word **`tau`-separated** if `D_w(s) >= tau` for every `s != 0`. By Lemma S, every pair of non-rotations that contains a `tau_*(L)`-separated word is SEP\*.

*Remark (SEP is contained in SEP\*).* [proved] Every SEP pair of the earlier note has `beta <= 0.40`: if `d >= d_1(L)` then `d >= d_0(L)` and `beta <= 1/8`; if one word is `tau_0(L)`-separated, then `tau_0(L) >= tau_*(L)` and Lemma S applies. (`d_0 <= d_1` and `tau_* <= tau_0` are checked by the audit checker on a grid up to about `10^6`; beyond, `d_1 >= sqrt L` dominates `tau_* = O(ln L)`.) So `SEPTOUR*_L` never runs more exact contests than `SEPTOUR_L` (repair R-LS-8).

## 4. The tournament

**Algorithm `SEPTOUR*_L`.** `SEPTOUR_L` of [tournament-bl-sep-506.md](tournament-bl-sep-506.md) §3 (guard `n < 2 m_1 L`, one oriented vote contest per SEP pair on the first `m_1` second-half reads, exact likelihood contests among survivors only for the other pairs, output the unique survivor that wins all of them, otherwise `A^L`), with SEP replaced by SEP\*.

**Theorem SEP\*-TOUR.** [proved] With Theorem TC's threshold plus the term `2.6 x 10^10 N*(L,L,delta)` of [tournament-bl-sep-506.md](tournament-bl-sep-506.md) (so `C < 3 x 10^14`, unchanged):

1. *Correctness:* at `n >= C N*(L,L,delta)` the output is a rotation of `S` with probability at least `1 - delta`, for every `S in C_L`.
2. *Speed:* if `S` is `tau_*(L)`-separated, then with probability at least `1 - delta` at `n >= C N*`, no exact contest is run and the cost is `O(k^2 m_1 L^2) = O(nL)`.
3. *Worst case of the vote phase:* for every `n >= 1`, the guard, the SEP\* checks and the vote contests cost `O(k^2 nL)`.

*Proof.* The proof of Theorem SEP-TOUR uses only these facts about the SEP class: it is decided from the two candidates alone (so it is fixed once the first half is fixed), each SEP contest is a majority of `m_1` votes with per-vote error below `0.41`, and (for item 2) every pair containing the truth is SEP. The first two hold for SEP\* by its definition and the Corollary, and the third holds by Lemma S when `S` is `tau_*(L)`-separated. The read bookkeeping (`m_1 <= 129 t`, `2 m_1 L <= 2.6 x 10^10 N*` via `X5(3)`) and the costs are unchanged; the SEP\* test costs `O(L^2)` per pair like the SEP test. The class representative of `S` in `G` is a rotation of `S`, and self-distance and `beta` are rotation-invariant, so it is `tau_*`-separated too. ∎

Item 2 is not vacuous from `L = 7`, the smallest `L` at which a `tau_*(L)`-separated word over `{A, C, G, T}` exists (audit checker, exhaustive); under the earlier note's `tau_0` it was vacuous for `L <= 30`.

*Remark (who is left).* By Lemma S, a contest between the truth and another candidate can be slow only if the truth `S` has a non-zero shift `s` with `D_S(s) < tau_*(L) = O(ln L)`: `S` agrees with a non-trivial rotation of itself except at `O(ln L)` positions. [judgement] For a uniformly random word each `D_S(s)` concentrates near `3L/4`, so such truths are a vanishing fraction; no probabilistic claim is used anywhere in this note.

## 5. What this leaves open

[open] *Exact contests between two log-near-periodic, log-close words at `B = L`:* pairs with `beta > 0.40`, which by Lemma S (necessary conditions only; repair R-LS-5) have rotation distance below `ln(L/0.40)/1.255` and both words agreeing with a non-trivial rotation of themselves except at fewer than `tau_*(L)` positions. A worst-case `O(nL)` contest for them, with the two-sided guarantee of [tournament-composition-506.md](tournament-composition-506.md) §4.4, plus raw completeness on `C_L`, would make the `B = L` slice of the `B`-known target worst-case `O(nL)`.

[remark] For such a word `w` with near-period `s` (`D = D_w(s) < tau_*`, `q = gcd(s, L)`), all `L` mismatch counts `mm(Y, rot_phi w)` of one read can be computed in `O(L (1 + D) + qL)` word operations: `mm(Y, rot_{phi+s} w) - mm(Y, rot_phi w)` depends only on the `D` positions where `w` and `rot_s w` differ, so one starting value per coset of the subgroup generated by `s` (`q` of them, `O(L)` each) suffices; when `w` is `q`-periodic outside `O(D)` positions the starting values cost only `O(L + q^2 + qD)` via per-residue letter counts of `Y`. That is `O(L ln L)` per read only when `q = O(ln L)` (or `q = O(sqrt(L ln L))` with the per-residue route, under its condition), and `Theta(L^2)` for near-squares (`s = q = L/2`), no better than brute force (repair R-LS-6). Even in the good case it does not beat the `O(L log L)` FFT route recorded in [composition3-promise-506.md](composition3-promise-506.md) §7 (`X10'`) unless `D` is bounded. So the remaining case is not closed here.

## 6. Finite verifier

[verify_506_tournament_bl_logsep.py](verify_506_tournament_bl_logsep.py) (standard library only):

* **[A]** the constants exactly: `f` bracketed by rationals, `f < 0.285`, `0.40 - f > 0.115`, `ln(1/f) >= 1.255` (Taylor upper bound on `e^1.255`), and the Lemma C margin.
* **[B]** the Chernoff step exactly for `e <= 60`.
* **[C]** Lemma V3 exactly: the per-read vote error (integer weights) is at most `beta` (computed with the rational lower bracket of `f`) under both hypotheses, for every ordered pair of rotation classes at `L = 3, 4` and a fixed sample at `L = 5` (6942 ordered pairs), and the profile is symmetric.
* **[D]** Lemma S: for every pair with `beta > 0.40` (computed with the upper bracket of `f`), conclusions 1 and 2, exhaustively over rotation-class pairs at `L = 3..5`, a fixed sample at `L = 6`, and seeded families at `L = 16..80` (periodic backgrounds with defects, squares with defects, random words, each with close mutants); 645 non-SEP\* pairs are exercised. [D] is a sanity check, not sharp (replacing `tau_*` by `tau_* - 1` passes it); the bound rests on the analytic step and [E] (repair R-LS-7).
* **[E]** the formulas for `d_0` and `tau_*` against the real bounds, `L = 2..10^6` on a grid.
* **[F]** Lemma C against the exact binomial tail, `m <= 300`.
* **[G]** a seeded Monte Carlo at `L = 64` with a truth whose separation `24` lies in `[tau_* = 10, tau_0 = 34)` (a mutated square), so the earlier note does not cover it: `beta <= 0.40` (hence SEP\*) for each close candidate, and the observed vote errors (2000 reads per hypothesis) lie within a 5-standard-deviation binomial band of `beta`.

The independent audit checker [verify_506_tournament_bl_logsep_audit.py](verify_506_tournament_bl_logsep_audit.py) adds: exact vote errors against `beta` for 9474 ordered pairs at `L = 2..6`; Lemma S exhaustively over all 268914 rotation-class pairs at `L = 2..6`, on adversarial families to `L = 64` and by hill-climbing to `L = 32`; the formula comparisons `d_0 <= d_1`, `tau_* <= tau_0`; the smallest `L` with a `tau_*`-separated word; Lemma C for `m <= 500`; the tournament rule for `k <= 4`; the §5 coset walk against brute force; and a Monte Carlo at `L = 96, 128`.

Mutation checks: replacing `tau_*` by `3` makes [D] fail; dividing `beta` by 3 in [C] makes 741 checks fail.

## Ledger

**Question:** At `B = L`, for which truths can every tournament contest involving the truth be decided by the cheap per-read vote?

**Result:** For every truth that is `tau_*(L)`-separated, `tau_*(L) = ceil((ln(2.5L) + ln(8.7L))/1.255) = Theta(ln L)`. The vote error of any pair is at most the computable `beta(g, g') = sum_theta f^{mm(rot_theta g', g)}` (Lemma V3), and `beta > 0.40` forces both words to be `O(ln L)`-near-periodic and `O(ln L)`-close (Lemma S). So `SEPTOUR*_L` keeps Theorem TC's guarantee for every truth, its vote phase is worst-case `O(nL)`, and with probability at least `1 - delta` at `n >= C N*` the whole tournament is `O(nL)` for every `tau_*`-separated truth (previously `tau_0 = Theta(sqrt(L ln L))`).

**Epistemic class:** proved (Lemmas V3, S, Theorem SEP\*-TOUR); judgement in the §4 remark only. Independently audited: PASS with repairs R-LS-1..R-LS-8, applied in place ([tournament-bl-logsep-506-review.md](tournament-bl-logsep-506-review.md)).

**Assumptions:** the scope lock; `h = L`; Theorem TC and its repairs; [tournament-bl-sep-506.md](tournament-bl-sep-506.md) with repairs R-TS-1..7 (algorithm, read bookkeeping, `X5(3)`); word-RAM with `O(log n)`-bit words for the `beta` test.

**Evidence:** proofs above; the finite verifier; the independent audit and its checker.

**Failed approaches:** computing the exact per-read likelihood faster for near-periodic words (§5 remark) gives `O(L ln L)` per read, no better than FFT.

**Recommended next packet:** the exact contest for two log-near-periodic, log-close words (§5), hardest for near-squares; and checking that the separated generator of [separated-alignment-506.md](separated-alignment-506.md) §1 is raw-complete at threshold `tau_*(L)`.

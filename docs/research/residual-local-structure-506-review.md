# Review of residual-local-structure-506.md (#506, exactly `epsilon = 1/20`)

Status: **independent audit; PASS with repairs R-RLS-1..R-RLS-10.** Four repairs correct real but minor errors (an overstated range, two numbers rounded the wrong way, and one constant that is slightly too small); none touches a proof, and no [proved] statement fails once its range is stated correctly. 2026-12-24. Audited files, before repairs: [residual-local-structure-506.md](residual-local-structure-506.md) sha256 `cba19e918b7e33f54d625d81a6c4a5a94942107475eb8d7562b420599f9b959f` and [verify_506_residual_local_structure.py](verify_506_residual_local_structure.py) sha256 `71ca950f30dba29390349cefcc0c84e5d4bcee2948a47d2e0012e7898122b21a`. Context: `origin/optimal-noisy` at `1e2cdbd` (read-only clone, depth 40). Audit checker: [verify_506_residual_local_structure_audit.py](verify_506_residual_local_structure_audit.py) sha256 `b481358d5e30b10d8a9131c1df8985406d4abf66c347931e3d23ee1cbdbe5a1d`, `OK: 202557 audit checks passed`. All repairs were applied in the merged version of the note and its verifier.

## Method

* Every proof re-derived by hand against the cited audited statements:
  * Theorem ELL, Lemma PH, the certificate `tau_T^U` (an upper bound on the expected cost, Theorem ELL(3)), ELL-cheapness and Corollary M-ELL (fast-pair-likelihood and its review);
  * the item DP and its gate `d_P <= L/2` (defect-pattern-contest);
  * Lemma K1, Propositions C1–C2, Lemma DL, Lemma PC, Theorem DN, Corollaries DN1–DN2 (spread-gain and its review);
  * Theorem R (near-twin-residual), Corollary A (`B^4` form), `G0`, (R1)–(R3) (uniform-near-twin-contest);
  * the near-twin threshold `kappa` (tournament-bgl), Lemma A of nstar8.
* The note's verifier was run: `OK: 16923 checks passed` (17.6 s). `--mutate`: `FAILED: 3653 of 17239` ([B] 3493, [C] 5, [D] 15, [E] 35, [F] 105), exit 1. These match §7.
* An independent checker was written from the note's statements, with no shared code. Its sections:
  * **[K]** constants in `Fraction` and 60-digit `Decimal` arithmetic (square roots rounded down as rationals): `beta`, `ln(1/beta)`, the `D*`, `D1*` and `9.572` constants, `theta`, all three columns of the NET-DN table as lower bounds, its range in `L`, the NET-DN2 site counts, NET-BG's numbers, the SH constants;
  * **[ROB]** the window bound `omega_L(w)` against exact `Fraction` binomial laws (`L = 22..259`, 400, 701, 1000; `w = 1, 4, 8, 16`), and the MK and SH cost thresholds;
  * **[U]** Lemmas U and A1 by brute-force fibres (all words over `AC` up to length 12, `ACG` up to 8, `ACGT` up to 6, `L = 2..7`);
  * **[MK]** fibres of six marker members by enumerating all words letter by letter with the given spectrum (no BEST determinant), distances, non-`A` counts, block collisions, and the per-read cost bound on an independent implementation of Theorem ELL;
  * **[SH]** the construction for every `L = 13..160`, fibres by enumeration for `L <= 19`, the gain, `n_d`, `f_*`, the spread `beta_T` exactly, `chi` and `T3` exactly (integer read weights) against the closed formula, `H^2` in 60-digit `Decimal` at `h >= h_SH` (near-twin, `Gamma >= 3.307 n_d`), and `ops >= n_d`;
  * **[NET]** Lemma NET (1), (2), (3) on exact integer read laws over all `4^L` reads (`L = 3, 4, 5`; tandem duplications, random insertions, unrelated pairs, homopolymer pairs with runs up to `5 x 10^7`), `D_B` in 60-digit `Decimal`;
  * **[DN]** NET-DN's range bound with the actual far count, Popoviciu, NET-BG's spread bound, and NET-DN2's window identity and per-site level interval on multi-site seamless insertions.

## Item verdicts

### 1. Lemma U, Lemma A1: PASS (one wording repair, R-RLS-7)

* **Lemma U.** Correct. Distinct `(L-1)`-windows force primitivity; every vertex of the order-`(L-1)` graph has in- and out-multiplicity 1, so the graph is one simple cycle with one Eulerian circuit up to rotation. The hypothesis `h >= L` is used; the later sentence "`C_506(L)` contains every word whose `(L-1)`-windows are distinct" drops it (R-RLS-7).
* **Lemma A1.** Correct: Lemma A(2) of nstar8 read on edge types.
* **Checks.** Brute-force fibres confirm both on every word of [U] (12,858 failures under the mutation "1 in place of 2").

### 2. Proposition MK: PASS

* **(1)** An `(L-1)`-window has length `P + t + 1` and contains exactly one complete marker start in its first `P` positions; markers are the only occurrences of `T{C,G}^t T` and the codes are distinct, so the window is located. Lemma U applies (`h = 2^t P >= L`).
* **(2)** Any `P` consecutive letters contain exactly `t + 2` non-`A` letters, so a window has at most `2(t + 2)`; two windows differ only where one has a non-`A` letter. The bound `4(t + 2)` holds. It is not tight: the checker finds exactly `3(t + 2)` as the largest distance for `t = 1..4` (9, 12, 15, 18), and the note reports 12 and 15.
* **(3)** Correct count.
* **(4)** Correct. The two cases rest on Lemma PH and on the fallback rule (Q3); the expected cost is at most `tau_S^S` by Theorem ELL(3), so `E ops > 20 L` rules out cheapness at every grid point. Robbins' bound is right: the mode `k*` satisfies `k*(L - k*)/L >= Lpq - 1` for `L >= 10`, `k* >= 1` for `L >= 19`, and the `L >= 22` condition only makes the square root real. [ROB] confirms it exactly. The thresholds (`t = 6`, `L >= 32,000`; `5 <= t <= 300` at `L >= 5.5 x 10^8`, `omega_L(2416) < 0.19`) hold, and the left sides increase in `L`.

### 3. Lemma NET: PASS with repairs R-RLS-5, R-RLS-6, R-RLS-9, R-RLS-10

* **(1) Set form.** The proof is correct. `K E+(A) = nu(A) <= tau mu_X(A) <= tau`. The Markov step on `sqrt(nu/mu_X)`, then `sqrt(sum) <= sum sqrt`, the Bhattacharyya identity per pair and two Cauchy–Schwarz steps give `mu_X(A^c) <= tau^{-1/2} beta^D sqrt(|N||E+||X|)`, and `|X| <= c_X` cancels `c_X` in `tau`. Then `q_S(A) >= c_X/(2h) > 2 K E+(A)/Delta h`, so Lemma DL(2)'s maximum is its second term. The transfer to `g` is right: a far window of `g` is not gained, so `c_g(x) <= c_S(x)`. `D* <= 1.19495 ln B + 1.38047` uses `|N| <= |E+| <= h'`, `Delta h >= 1`, `h < h' <= B`; the coefficients are upper bounds ([K]: `1.194947`, `1.380457`).
* **(2) Heavy windows.** Correct (the same chain with `X = {x}`). The note's verifier did not check it although §3 said "every inequality of the three proofs" (R-RLS-10, now added). [NET] checks it on every heavy window.
* **(3) Mutual net.** Correct; `4/(1 - 8^{-1/2})^2 = 9.5718`. **Real error (R-RLS-5):** `D1* <= 0.7966 ln B + 1.66` is false for large `B`, because `1/ln(1/beta) = 0.796631...`; at `B = 10^100` the true bound is `185.088` against the printed `185.084`. `0.7967 ln B + 1.66` is valid (the `0.80 ln B + 1.66` of Theorem RS was already valid). Also `ln(1/beta) = 1.2552854...`, printed `1.255286...` in §1.
* **Near-twin forms.** `64 h h'^2 D_B/Delta h^2 < 64 kappa L/Delta h^2 < 2.03 x 10^-7 L/Delta h^2` is right. The exception count is per word: fewer than `theta` windows of `S` and fewer than `theta` of `g`. The text "all windows of both words except fewer than `theta`" and the plain summary's "of them in all" read as a joint count (R-RLS-6). Also the net's scale `1.2 ln B` is of the same order as ELL's localization scale `rho = ceil(5.58 ln B + 5.78)`, not the same (R-RLS-6).
* **Exact tests.** 108 pairs in [NET]: the count bound of (1) holds in every case with `D >= D*` (largest ratio 0.028), (3) in every case with `D >= D1*` (largest 0.015). The homopolymer violations below the radius are confirmed (largest violating distance 3 at runs of `5 x 10^7`, `D* = 8.44`).
* **R-RLS-9 ([numerical] remark).** "`D*` is within a factor of about `1.6` of `ln h/ln M2`": the ratio tends to `ln M2/(2 ln(1/beta)) = 1.590` as `h` grows, but at the tested sizes it is about 1.9 (note's `h = 2 x 10^7`: 1.92; checker's `5 x 10^7`: 1.90). The remark is reworded as the limit plus the observed value.

### 4. Corollary NET-DN: PASS with repairs R-RLS-1, R-RLS-2

* **The chain.** Correct. Windows within `D_0 - 1` of `N` have levels within `D (D_0 - 1) < delta`; fewer than `theta` starts are farther; Lemma PC bounds the excess lengths by `D theta/2`; there are at most `|Z| + 1` components; Popoviciu gives `range >= 2 sqrt(beta_T L Phi)`; `D <= 2 sqrt(Phi)`. [DN] confirms the range bound with the actual far count on every `k = 1` pair.
* **General `k`.** Correct, with the single orbit from `gcd(m, |T|) = 1`; the approximate `4572 sqrt(L/g0)/(2 D_0)` follows.
* **Real error (R-RLS-1): the range in `L`.** The table is said to hold "for every `L >= 5.5 x 10^8` up to `B`", with the justification "the bound increases with `L` up to about `5 x 10^20`, so its minimum over the residual range is at `L = 5.5 x 10^8`". Times `2 D_0 + 1` the bound is `sqrt(2.09 x 10^7 L) - 1 - 32 kappa L`. It peaks near `5 x 10^20` and is **negative** from about `2.04 x 10^21`. For `B = 10^30` and `10^100`, `L` can exceed that (`L < B`, and the residual conditions put no upper bound on `L`). At `L = 10^22` the bound is `-3.3 x 10^12` and `-1.0 x 10^12` ([K]). The verifier's "monotone up to `B`" check stopped at `10^13.9` and so missed this. The table does hold for `5.5 x 10^8 <= L <= min(B, 2 x 10^21)`: the bound is concave in `sqrt(L)`, so its minimum on that interval is at an endpoint, and at `2 x 10^21` it is still above every first-column value ([K]). The same range must be added to Theorem RS(2), §6, the plain summary and the Ledger. Spread-gain's DN1 had stated its own limit ("non-trivial up to `L ~ 10^21`"); this note dropped it.
* **Real error (R-RLS-2): one entry rounded up.** At `L = 10^14`, `B = 10^100` the bound is `8.2354 x 10^7`, but the table printed `8.24 x 10^7`, a false lower bound. Repaired to `8.23 x 10^7`. All other entries are valid lower bounds ([K], rigorous): `932,301.57`, `1,864,602.19`, `3.9745 x 10^8`; `634,406.40`, `1,268,812.14`, `2.7045 x 10^8`; `193,179.61`, `386,359.01`. The ceilings `D_0 = 57, 84, 277` are not borderline (`D* = 56.41, 83.92, 276.53`).

### 5. Corollary NET-DN2: PASS with repair R-RLS-3

* **The argument.** Correct: cover the tubes by `r` intervals of length `min(P_max - 1, L) D + 2 delta`. [DN] checks the window identity and the per-site interval on random multi-site insertions.
* **Real error (R-RLS-3): the example.** At `L = 10^9`, `B = 10^20` and units of at most 1000 letters, the bound is `129,773.9`. "More than `1.3 x 10^5` sites" was therefore rounded up; it should be `1.29 x 10^5`.
* **Overclaim (R-RLS-3).** The plain summary ("with short repeat units ... more than `10^5` insertion sites"), the §6 judgement ("more than `10^5` regions when units are short") and the Ledger ("short-unit insertions need more than `10^5` sites") are not true for every reading of "short". With units of up to 1000 letters at `L = 5.5 x 10^8`, the bound is only `96,243` (`B = 10^20`), `91,793` (`B = 10^30`) and `68,993` (`B = 10^100`). With units of at most 100 letters it exceeds `1.6 x 10^5` for every `B <= 10^100` over the whole valid range. The statements are made precise in those terms. "One site needs a unit longer than about `1.4 x 10^8`" is right (`sqrt(2.09 x 10^7) = 4571.6`; "about `4572 sqrt(L)`" is fine as an approximation).

### 6. Corollary NET-BG: PASS with repair R-RLS-4

* **The proof.** Correct. Far windows contribute at most `D^2 L^2` each, so `Var_T W <= D^2((r + D_0 - 1)^2 + eps_T L^2)`. Here `eps_T < theta/|T| <= 64 kappa/Delta h^2` uses `|T| >= L`. Corollary A's `B^4` form then applies with `N = L` and `lcm <= B^2`. The numbers are right: `9 x 10^6 + 8.1 x 10^6 <= 2.1 x 10^7 - 1`.
* **Scope (R-RLS-4).** The sentence "This covers every homopolymer gain ... unless `ln B > 1255 sqrt(L) - 2`" follows the `L <= 10^13` clause but reads as unconditional in `L`. At `L = 2 x 10^13` the term `256 kappa L` alone gives `1.62 x 10^7`, and with the `9 x 10^6` term the total exceeds `2.1 x 10^7`. The Ledger's "which includes every homopolymer gain" also drops the `ln B` condition, and the plain summary drops both. Both conditions are now stated everywhere. The `1255` constant is right: `1.19495 x 1255 <= 1500` and `2 x 1.19495 >= 2.38047`.

### 7. Theorem RS: PASS (ranges per R-RLS-1, R-RLS-6)

* Theorem RS correctly collects NET, NET-DN, NET-DN2 and NET-BG. Part (3) follows because NET-BG's resolution contradicts (R3).
* Part (1)'s exception count is per word (R-RLS-6).
* Part (2) needs `L <= 2 x 10^21` (R-RLS-1).

### 8. Proposition SH: PASS (scope wording R-RLS-8)

* **(1) Structure.**
  * *Membership.* The argument holds:
    * distinct gaps locate any `(L-1)`-window with two `C`s;
    * an interior `C` cannot be alone in a window (`g_i + g_{i+1} - 1 < L - 1`);
    * the two one-`C` offset ranges are disjoint (`g_1 + g_n <= L - 3`);
    * the graph is a single path plus loops at `A^{L-1}`, so there is one circuit class.
  * *The other parts.* All correct:
    * the gain is `delta_{A^L}`;
    * `f_* = m_C (e_C - e_A)`, so `k = 1`;
    * the `n_d` count and both of its lower bounds (with `n >= (L - 7)/4`; the bound is monotone in `n`);
    * at most 4 `C`s per window;
    * the DP gate fails, since `d_P = p_n >= 2G + 1 > L/2` once `n >= 2`, true for `L >= 13`.
  * *Checks.* [SH] confirms them for every `L = 13..160`. The fibres are found by enumeration for `L <= 19`.
* **(2) Near-twin, (R1), (R2).**
  * *Bounds.* C2(2)–(3) use only `q_g = q_S + w(q_A - q_S)` with `w = 1/(h + 1)` and `q_S >= a q_A`, both true here. The closed form `chi = n_d^{-2} sum (M2^{|C(x) cap C(x')|} - 1)` is confirmed exactly at `L = 9, 10`. So are `chi >= (M2 - 1)/n_d`, `chi <= M2^4 - 1` and `T3 <= M3^4`.
  * *Constants and thresholds.* `h >= h_SH` gives near-twin-ness, and `b T3 <= chi` gives `Gamma >= n_d (M2 - 1)/(2 c_w) >= 3.307 n_d`. The constant `c_w <= 8.04` uses `a >= 0.99`. (R1) holds for `L >= 3.4 x 10^6` against the true `G0 = 3.3 x 10^12` and against `0.0111 C`.
  * *Exact computation.* At `h >= h_SH` (`L = 9, 10`) the exact `H^2` gives near-twin-ness and `Gamma/n_d = 197` and `211`, far above 3.3. The definition asks `L >= 13`, but the construction is valid at 9 and 10 (`n = 1`).
* **(3) Not ELL-cheap.**
  * *The argument.* It is the same as MK(4), and the source `A^L` has probability exactly `a`.
  * *The numbers.* `580` and `0.989 n_d >= 0.092 L^2` check out; the first is checked for every `L` from 580 to 3999 and holds beyond by monotonicity.
  * *Checks.* `ops >= n_d` holds on the independent filter.
* **(4) Resolved by letter counts.** Correct: `beta_T <= 32 n_d/(|T| L)` (exact `beta_T` in [SH]), and `(1 + beta)(h/(h+1))^2 < 2.1 x 10^7`.
* **"What the family shows" (R-RLS-8).**
  * *Length ranges.* Theorem R(1)'s length bounds and (R2) need `L > 5.5 x 10^8 (1 + 1/h)^2`, and (R1) needs `L >= 3.4 x 10^6`. The list now says so.
  * *The obstruction's conclusion.* The logic is valid: SH pairs satisfy every listed non-drift condition and are not ELL-cheap. Strictly, what SH lacks is (R3), the failure of the menu's letter-count items (`f_*` is certified for SH; the proportional contrast `e_C - e_A` has the same spread). Its `k = 1` content is the drift `beta(f_*) > 2.09 x 10^7`. So "must use the drift condition" is right in substance and is now worded as "must use (R3), whose `k = 1` content is the drift condition".

### 9. Remaining remarks: PASS with repair R-RLS-7

* **§2 judgement.** "Blocks of length `l <= log_4(B^3)` ... far below `L - 1` in the residual" is a condition, not a fact. The residual conditions do not bound `B` in terms of `L`, and `l < L - 1` holds iff `B < 2^{2(L-1)/3}` (in the widened grid, iff `B^2 L < 2^{L-1}`). Restated as a condition (R-RLS-7). It is not used by any proof.
* **Labels.**
  * *[judgement] items.* The `57^{0.93 d}` remark, the staircase candidate and the remedy are correctly labelled.
  * *The open question.* It is fairly stated.
  * *Milestone 2.* Nothing claims it.

### 10. Verifier: PASS with repair R-RLS-10

* **Fidelity.** The note's verifier implements the claims faithfully: BEST membership, an ELL operation counter equivalent to (Q1)–(Q4), exact `Fraction` read laws for NET, and 60-digit `D_B`.
* **Wording and gaps (R-RLS-10).**
  * [A]'s Robbins check uses `lgamma` floating point at five values of `L`, not "the exact pmf"; [ROB] does the exact version.
  * [D] covers nine values of `L` from 13 to 101, not every `L` from 13 to 101.
  * [E] did not check NET(2); the check is now added.
  * The [A] range check is fixed under R-RLS-1, and new checks cover R-RLS-2, -3 and -5.
* **Counts after repairs.** `OK: 16928 checks passed`; `--mutate` `FAILED: 3653 of 17244`, exit 1.

## Repairs

* **R-RLS-1 (real error: range).** NET-DN's table holds for `5.5 x 10^8 <= L <= min(B, 2 x 10^21)`, not for all `L` up to `B`: the bound is concave in `sqrt(L)` and vacuous from about `2.04 x 10^21`. Restate the range and the endpoint argument; add the range to Theorem RS(2), §6, the plain summary and the Ledger; the verifier checks the upper end and the vacuity at `10^22` instead of a grid that stopped at `10^13.9`.
* **R-RLS-2 (real error: rounding).** Table entry `(L = 10^14, B = 10^100)`: `8.23 x 10^7` (exact `8.2354 x 10^7`), not `8.24 x 10^7`.
* **R-RLS-3 (real error: rounding and overclaim).** NET-DN2's example: more than `1.29 x 10^5` sites (exact `129,773.9`), not `1.3 x 10^5`. "Short units need more than `10^5` sites" becomes "units of at most 100 letters need more than `1.6 x 10^5` sites (`B <= 10^100`)", with the counts for units of up to 1000 letters (`6.8 x 10^4` to `9.6 x 10^4` at `L = 5.5 x 10^8`). This applies in the plain summary, NET-DN2, §6 and the Ledger.
* **R-RLS-4 (scope).** NET-BG's homopolymer statement needs both `L <= 10^13` and `ln B <= 1255 sqrt(L) - 2`. Applies in NET-BG, the plain summary and the Ledger.
* **R-RLS-5 (real error: constant).** `D1* <= 0.7967 ln B + 1.66` (the printed `0.7966` fails for `B` above about `10^48`); `ln(1/beta) = 1.255285...`.
* **R-RLS-6 (precision).** NET's exception count is per word (fewer than `theta` in each word, `2 theta` jointly), in the near-twin form, Theorem RS(1), the plain summary and the Ledger. The net's scale is of the same order as ELL's localization scale, not equal to it.
* **R-RLS-7 (precision).** §2: the block-length comparison with `L - 1` holds iff `B < 2^{2(L-1)/3}` (widened grid: `B^2 L < 2^{L-1}`), so it is stated as a condition. Lemma U's corollary keeps `h >= L`.
* **R-RLS-8 (precision).** SH's list of residual conditions gets the `L` ranges of R(1), (R1) and (R2). The obstruction says "must use (R3), whose `k = 1` content is the drift condition".
* **R-RLS-9 ([numerical] wording).** `D*` against `ln h/ln M2`: about 1.9 at the tested sizes, limit 1.590; not "within about 1.6". Applies in §3 and the Epistemic class.
* **R-RLS-10 (verifier).** Add the NET(2) check; correct the descriptions of [A] (floating-point pmf) and [D] (nine values of `L`); update the counts.

## Overall verdict

**PASS with repairs R-RLS-1..R-RLS-10.** The following are correct:

* Lemmas U and A1, and Proposition MK (1)–(4): membership gives no local bound below length `L - 1`, and marker members cost at least `(1 - omega) W` per read for every ELL parameter choice;
* Lemma NET (1)–(3), the gained-window net at radius `1.195 ln B + O(1)`, proved by the likelihood-ratio read sets, which avoid the `sqrt(L ln B)` loss;
* Corollaries NET-DN (also for general `k`), NET-DN2 and NET-BG, and Theorem RS, within the stated ranges;
* Proposition SH (1)–(4): an explicit near-twin family that satisfies every residual condition except (R3) and on which ELL costs `Theta(L^2)` per read.

The real errors are these:

* NET-DN's range in `L` was overstated, and the bound is vacuous beyond about `2 x 10^21` (R-RLS-1).
* Two printed numbers were rounded the wrong way for a lower bound (R-RLS-2, R-RLS-3).
* The site count for "short units" was overclaimed (R-RLS-3).
* One coefficient was slightly too small (R-RLS-5).

All are repaired. No claim had to be dropped. The residual's emptiness, ELL-cheapness of residual pairs and milestone 2 remain open.

## Ledger

**Question.** Are the claims of residual-local-structure-506.md correct? These are:
* Lemma U, Lemma A1, Proposition MK;
* Lemma NET (set form, heavy windows, mutual net) and its near-twin constants;
* Corollaries NET-DN (table, general `k`), NET-DN2, NET-BG, Theorem RS;
* Proposition SH (membership, near-twin-ness, `gcd 1`, `k = 1`, (R1) from `L >= 3.4 x 10^6`, (R2), `n_d >= 3L^2/32`, ELL cost `>= 0.092 L^2`, DP not on the menu, resolved only through the absence of drift);
* the labels.

Are the verifier's checks real?

**Result.** PASS with repairs R-RLS-1..R-RLS-10. Every proof is correct. Four real errors were found and repaired, none in a proof:
* NET-DN's table holds only for `L <= min(B, 2 x 10^21)`;
* `8.24 x 10^7` should be `8.23 x 10^7`;
* `1.3 x 10^5` should be `1.29 x 10^5`, and "short units need `> 10^5` sites" holds for units of at most 100 letters;
* `0.7966 ln B` should be `0.7967 ln B`.

The rest are precision repairs. The SH obstruction stands: a proof that residual pairs are ELL-cheap must use (R3), the drift.

**Epistemic class.**
* Audit of proofs, re-derived by hand.
* Exact finite checks: brute-force fibres and fibres found by enumeration; integer read laws over all `4^L` reads; exact `chi` and `T3`; exact binomial laws.
* Rigorous constants: `Fraction` and 60-digit `Decimal`.
* Numerical: the `D*` tightness ratio.

**Evidence.**
* The note's verifier, before repairs: `OK: 16923`; `--mutate` `FAILED: 3653 of 17239`, exit 1. After repairs: `OK: 16928`; `--mutate` `FAILED: 3653 of 17244`, exit 1.
* The audit checker [verify_506_residual_local_structure_audit.py](verify_506_residual_local_structure_audit.py) (sha256 `b481358d5e30b10d8a9131c1df8985406d4abf66c347931e3d23ee1cbdbe5a1d`): `OK: 202557 audit checks passed` (about 16 s).
  * `--mutate`: `FAILED: 13611 of 202645`, exit 1. The mutations are Lemma A1 with 1 for 2; MK distance `3(t+2) - 1`; SH at most 3 `C`; NET(1) with `64/50` for 64; NET-DN's Lipschitz step without `D`; `8.24 x 10^7` taken as a lower bound.
  * Values found: NET ratios 0.028 for (1) and 0.015 for (3); MK largest distance `3(t+2)`; SH `Gamma/n_d = 197, 211`; NET-DN at `(10^14, 10^100)` `8.2354 x 10^7`; NET-DN negative at `L = 10^22`.

**Failed approaches (audit).**
* A mutation of MK's distance bound to `3(t+2)`: it is not false on any tested instance (the largest distance equals `3(t+2)`), so the mutation uses `3(t+2) - 1`.
* A mutation of NET(1) with the constant divided by 10: the exact ratios stay below 0.03, so it passed; the mutation uses `64/50`.
* Taking `D_B = -ln(1 - H^2)` in 60-digit `Decimal` at `h >= h_SH`: `H^2` is about `10^-64`, so the logarithm rounds to 0. The checker uses `H^2 <= D_B <= H^2 + H^4` with a cancellation-free form of `H^2`.

**Recommended next packet.**
1. Done: repairs R-RLS-1..R-RLS-10 applied in the merged note and verifier.
2. The note's packet (b): decide the "staircase of dense blocks" question. Either construct a near-twin pair with gains at `>= 10^5` balance levels and SH-like dense regions, using NET(1) as the junction constraint, or prove that such junctions are incompatible with near-twin-ness at coprime lengths.
3. The note's packet (c): a mixed menu item (ELL on locally sparse reads, pattern sums on dense regions, Lemma ADD cells) with a per-region certificate, tested first on SH pairs.

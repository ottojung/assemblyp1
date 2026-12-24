# Review: defect-pattern scores for cross-length near-twins (#506, exactly `epsilon = 1/20`)

Status: independent audit of [defect-pattern-contest-506.md](defect-pattern-contest-506.md) (sha256 `8b140b7299089ea22afc9cc71fc03c1872a647e6f36f65faad73ff83e271b8ef` before repairs) and [verify_506_defect_pattern_contest.py](verify_506_defect_pattern_contest.py) (sha256 `7b2a86aaad64b19ee34b19931876937918da7a6034ee09afd4e867cce36523a7` before repairs), against a read-only clone of `origin/optimal-noisy` at `9852620`. Audit checker: [verify_506_defect_pattern_contest_audit.py](verify_506_defect_pattern_contest_audit.py) (standard library, `python3 -I`, about 40 s, sha256 `673901f34db8ba82c497b8578132b2d8f70fe899c125c970566771f9edf09914`). It prints `OK: 41868 audit checks passed`. With `--mutate` it fails 1003 checks in 11 groups and exits 1. Not Lean-checked. No leaf label is changed and milestone 2 is not claimed. **Overall verdict: PASS with repairs R-DP-1..R-DP-10.** The main results hold: Theorem CF, Corollaries CF1–CF2, Theorem IT, and Lemmas B, TP, DIL, P1–P3, HR and ADD. There is one real error. A remark labelled [proved] in §4 says that hypotheses like (H) are needed for a linear score, and exact computation contradicts it (R-DP-4). Two numerical descriptions are also overstated: the "best letter count" and the "every letter count" share (R-DP-5). Neither affects a theorem. All repairs were applied in the merged version of the note and its verifier.

## Method

* I read the note in full, its verifier in full, and the cited parts of the following notes: [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) (Lemma LC, Theorem G, Lemmas 3.1–3.3, Theorem A, Corollaries A and US-spread, `TOUR5_B`, Theorem 5 and its budget, residual R1–R3); [spread-gain-506.md](spread-gain-506.md) and its review (cluster family, Propositions C1, C2 and C4, Theorem C3 and its Instance, "these pairs are not in the residual", Lemma DL, Theorem DN, Corollaries DN1–DN2); [cross-length-near-twin-506.md](cross-length-near-twin-506.md) (Lemma J, Lemma CAP, Question Q\*); and [tournament-bgl-506.md](tournament-bgl-506.md) (Guard M, `K_M`, TOUR2).
* I re-derived every step of Theorem CF by hand: signal, both variance pieces, the Sidon coincidence counts, covariance ratios, range, the distance bound, the window census behind `kappa_m`, the ratio and the bracket. I did the same for the proofs of Lemmas B, TP, DIL, HR and ADD and Theorem IT, and for the cost and abort accounting inside `TOUR5_B`.
* I ran the note's verifier (`OK: 15697 checks passed`, about 2 s). `--mutate` fails 880 checks (60 + 406 + 1 + 400 + 13, exactly as claimed) and exits 1.
* I wrote an independent checker that shares no code with the note's verifier. Its parts:
  * [K] all constants in `Fraction` arithmetic: the Theorem CF constant on a grid of `b in (0, 1/2]`, the Lemma TP threshold with a rigorous `ln 2` bracket, the `m` range with a rigorous log bracket, Theorem 5's budget with the abort share, and Lemma CAP for pairs of two near-twins.
  * [X] Corollary CF2 at the correct minimal `L`: exact for `m <= 120`, Decimal for `m <= 20000`; also the Instance.
  * [L] exact cluster read laws in integer arithmetic, with `H^2` and `D_B` in 80-digit Decimal. It covers Theorem CF on the note's 60 instances, the menu cost gate, Theorem IT, letter-count tests (three linear contrasts, the plain `C` count, the triangular score of the count vector, and Le Cam's bound `2 D_B^comp` for every count test), and the linear score below (H).
  * [P] Lemmas P1–P3 by enumeration of all `4^L` reads.
  * [B] Lemma B against exact failure probabilities of the threshold contest (ties count as failures), `n_2 = 1..8`.
  * [I] Theorem IT on random pairs, including adversarial ones.
  * [D] Lemma ADD.
  * [H] Lemma HR on random two-part laws.
  * [W] Lemma DIL on random word pairs of different lengths, with exact read laws.

## Item verdicts

1. **Menu item DP and Theorem CF: PASS. Corollary CF1: PASS with repairs R-DP-1 and R-DP-3. Corollary CF2: PASS with repairs R-DP-6 and R-DP-9. Data-independence, smallest-bound rule and `delta` budget: PASS with repair R-DP-2.**
   * Signal. The aligned shift of each of the `N'` full windows gives `Delta >= (w/h) N'(Mt^m - mu^m)`; exact check in [L].
   * Variance, `V_A`. Two distinct translates of a Sidon set share at most one position, and each shift has `m(m-1)` partners. Each covariance is `mu^{2m-2}(Mt - mu^2) <= Mt`.
   * Variance, `C`-windows. At most one shift has two or more pattern positions on `C`s, and at most `m^2` have exactly one. The covariance excess is `E[w^2|x]/E[w|x]^2 - 1`, equal to `55.036` at `A` and `0.0514` at `C`, so at most `55.04`. Pairs with a special shift add at most `110.08 m(m-1) Mt^m (Mt^m + m^2 Mt)`. These pieces sum to `N' Mt^m + 55.04 N' m(m-1) + Br(m)`.
   * Range. `1 + m^2 Mt^{1-m} <= 2`.
   * Distance. Proposition C2(1)'s offset formula gives `H^2 <= w^2 b^2 chi/(7.996 a)`. The window census (`N'` full windows, `2^{j-1}` windows with `m - j` `C`s, `2^j` with `j + 1`) gives `kappa_m <= 1.1103 <= 1.12`.
   * Ratio. Exact `0.26284` at the worst case `b = 1/2`. The bracket: exact ratio `<= 115 m^2 57^m` for `m <= 400`, termwise bounds `1 + 0.9993 + 104.64 + 3.67 + 3.80 < 115`, and the tails decrease.
   * Lemma TP. The threshold is `36.005/C` at `t = 3` and decreases in `t`. The `m` range is fine: the largest admissible `m` is about `5.256 x 10^6`.
   * Corollary CF2. The implication C3 ⇒ (H) holds with a large margin at the correct `L`. The Instance margin is `2.08 x 10^12`.
   * The DP item depends only on the two words, its bound `exp(-n_2 e)` is valid, and it therefore fits Theorem 5's smallest-bound rule. Two gaps remain: the cost gate (R-DP-1), and the abort analysis for pairs whose two members are both near-twins of the truth (R-DP-2).
2. **Lemma P3 and Lemma CAP cost: PASS with repairs R-DP-1 and R-DP-2.**
   * Lemma P3's formula and the per-window cluster bound check by enumeration ([P], `m <= 7`). One `C` at pattern position 1 costs at most `1 + (59/60)(20/19) = 2.035` per shift, within the stated `1 + 20/19`.
   * The cap is `N_P|P| + L <= L(m + 1)`.
   * The abort costs at most `delta/(16 k^2)` per pair. Over at most `k^2/2` pairs that is at most `delta/32`, and `0.8947 delta + delta/16 = 0.9572 delta < delta`, which is the budget once R-DP-2 is applied.
   * Per-pair work `O(B L^2 log B)` sits inside Guard M. This inherits the existing caveat that raising `K_M` must keep `C <= 3 x 10^14` (`K_M <= 10^9`; tournament-bgl, repairs R-BG-4/5). That caveat is not new here.
3. **Theorem IT: PASS. "Information is never the obstacle": PASS, with a wording repair (R-DP-10).**
   * The Bernstein algebra holds: `Delta = Delta_tri`, `E_T u^2 <= Delta_tri`, `e >= (3/32) Delta_tri`, `Delta_tri >= 2H^2` from `(sqrt a + sqrt b)^2 >= a + b`, and `D_B <= H^2/(1 - H^2)`. In [I] the smallest observed ratio is well above `0.1873`.
   * `e` is the minimum over the two truths of the Lemma B exponent with `sigma_T^2 = E_T u^2` and `R = 2`. That is correct.
   * Evaluating `u` on a read needs `q_S(y)` and `q_g(y)`, which is Question Q\* itself (`O((|S| + |g|) L)`). Its exact means are sums over all `4^L` reads. So `u` is not a cheap menu item, and the note says so.
   * The claim that the residual is purely a per-read cost question rests on the exact likelihood contest (failure `e^{1/2} exp(-n_2 D_B)`, no means needed). That contest is certified for every near-twin by Lemma LC, as the note says. Theorem IT adds only the bounded, cuttable form.
4. **Lemmas DIL, HR and ADD: PASS. Lemma HR's classes: PASS with repair R-DP-8. Its corollaries: PASS within the stated range, with repair R-DP-7 for the Ledger. Conjecture DP: correctly labelled [judgement].**
   * DIL: the identity and the `H^2` sandwich are checked exactly ([W]).
   * HR: `Delta = eps(1 - alpha) Cov_Bk(psi, R)`, the variance step `alpha_T >= alpha`, and `(1 + sqrt(1 - eps))^2 >= 3.998` all hold ([H]).
   * Homopolymer gains always have `k = 1` (the frequency of `a` changes unless `S = a^h`) and one gained level. So within DN1's range (`B <= 10^100`, `5.5 x 10^8 <= L <= 10^14`) they are not residual.
   * DN2 with `r = 1` needs a unit longer than about `(4572 - 65) sqrt L`, so the "about `4500 sqrt L`" figure checks.
   * ADD: the `theta_c` choice gives `E psi^2 <= Delta_psi`, and with it `e >= (3/32) sum min(.)` ([D]).
5. **Consistency with "does not shrink the residual": PASS with repair R-DP-7.** For the cluster family it is proved: spread-gain shows the pairs are resolved by the `B^4` form of Corollary A, for every `B >= h + 1`, since `lcm = h(h + 1) <= B^2` and `N = L`. For general DP-certified pairs, namely homopolymer gains outside DN1's range, the note does not prove it. The sentence should claim only what is shown.
6. **Exact small-case numbers: PASS with repair R-DP-5.**
   * There are 60 instances. Exactly: `m = 1`: 8 values of `L`; `m = 2`: 8; `m = 3`: 4; times three `h` each.
   * The exact range of `e/D_B` is `[0.9674, 1.0000]`. The stated `[0.967, 1.05]` contains it, but the upper end is never reached.
   * The letter-count values `0.904, 0.0715, 0.00429, 0.00403` reproduce exactly, but they are the best of three hand-picked linear contrasts. They are not the best count test.
7. **Labels and overclaims: PASS with repairs R-DP-4, R-DP-5, R-DP-7 and R-DP-10.** Milestone 2 is not claimed, the residual is not claimed empty, and Conjecture DP and the remarks in §6 are [judgement]. The one mislabelled claim is R-DP-4.
8. **Verifier: PASS with repair R-DP-9.**
   * [A] and [B] are exact and meaningful. [C] runs in floating point with large margins and checks every intermediate bound. [D] is exact. Each of the five mutations fails its target.
   * Defects: [D]'s floating check for Corollary CF2 overstates the minimal `L` by a factor 2 (harmless). The docstring says `kappa_m <= 1.19` while the code checks `1.12`. [F] calls three contrasts "best".
   * Not covered by the note's verifier, but covered by the audit checker: the cost gate, Lemma DIL, Lemma B against exact failure probabilities, and Lemma HR on general two-part laws.

## Repairs

* **R-DP-1 (Lemma P3, the menu gate, Corollaries CF1–CF2).** The DP item enters the menu only if its computed expected cost is at most `3L`.
  * The stated bound `2.1 L + 2.1 m^2` does not imply this. For example, at `m = 6`, `L = 62 = 2 s_6`: `2.1·62 + 75.6 = 205.8 > 186`.
  * Under (H), `b = n_d/h <= 1.5 L/(4600 m^2 57^m)`, so the expected cost is at most `L + (20/19) N' + 1.5 L (m + 3.1 m^2)/(4600 m^2 57^m) <= 2.06 L <= 3L` for every `m`.
  * Add this sentence to Corollary CF1, so that CF1–CF2 certify an item that is actually on the menu. It is checked exactly on the 60 instances and analytically for every `m` ([L], [P]).
* **R-DP-2 (Lemma CAP inside `TOUR5_B`).**
  * Under truth `S`, the fast phase also runs contests between two near-twins `g1, g2` of `S`, where the DP item's `tau` comes from `g1` and `g2`, not from `S`.
  * Add: `E_S T <= tau + T_max TV(q_S, q_{g1}) <= tau (1 + (log2(2B) + 1) sqrt(2 kappa)/B) <= (1 + 9.6 x 10^-5) tau`. Chernoff at `theta = ln 2` then gives `exp(-(2 ln 2 - 1 - 10^-4) n_2 tau/T_max) <= exp(-n_2 tau/(3 T_max))`.
  * Add: at most `k^2/2` pairs, each below `delta/(16 k^2)`, so at most `delta/32` in total. The total failure is `0.8947 delta + delta/16 < 0.96 delta` ([K]).
* **R-DP-3 (Corollary CF1).** Lemma LC needs `S, g in C_B`. Theorem CF's `L >= max(2, 2 s_m)` admits `m = 2`, `L = 2`, where Proposition C1 does not apply. Add the hypotheses "`L >= 2^{m-1} + 1` and `B >= h + 1`" (Proposition C1).
* **R-DP-4 (§4 remark on (H); real error).** The sentence "[proved] … something like them is needed for this **linear** score: when `h < 57^m` a single aligned read gives `F ~ 57^m`, which outweighs the background spread" comes with no proof. Exact laws contradict it: from `h = 2 n_d` up to `10^4`, far below `57^3 = 185193`, the score keeps `e/D_B >= 0.188` at `(m, L) = (2, 4), (3, 6), (3, 8)` ([L]). The reason is that Bernstein's variance term absorbs the rare large aligned reads; the range term stays small while `h >= 2 n_d`.
  * Relabel the sentence [judgement] and rewrite it. (H) is a proof artefact. Heuristically, the loss below (H) is a "peakedness" factor of about `(Mt^2/Mt3)^m = 0.951^m` times a constant, not a collapse.
  * Correspondingly, soften §7(ii) and failed approach (d). A linear item probably still passes Lemma TP below (H) for `m` up to several hundred. This is unproved.
* **R-DP-5 (§4 numerics and plain-words point 2).**
  * Write the range as `[0.967, 1.000]`.
  * The values `0.904 … 0.00403` are for the best of three linear contrasts. The plain `C` count gives `0.00474` at `(3, 8)` and `0.00446` at `(3, 9)`, about the best linear count. A non-linear count test, the triangular score of the count vector, is certified at `0.077` and `0.064`. Le Cam bounds every count test at `0.257` and `0.214` ([L]).
  * Replace "a vanishing share for every letter count (for example `0.4%` against `99%`…)" with "about `0.4–0.5%` for linear count contrasts and at most about `21%` for any count test at these sizes, against `99%`; asymptotically every count test loses the factor of Proposition C4".
* **R-DP-6 (Corollary CF2, Instance).** Spread-gain's Instance shows "Lemma LC certified no `k = 1` menu item" for `m = 10, 12` only. Say so, rather than attributing it to `m = 9, 10, 12`.
* **R-DP-7 (summary, §5, §7(iv), Ledger; residual consistency).** "The pairs that the new item certifies were already resolved through Corollary A" is proved for the cluster family. For homopolymer gains it is shown only that they are outside the `k = 1` residual within DN1's range (`B <= 10^100`, `5.5 x 10^8 <= L <= 10^14`). Replace it with "the new item is not shown to shrink the residual; for the cluster family it provably does not".
  * In the Ledger's epistemic class, "one-background pairs are outside DN1's residual range" should read: "homopolymer gains are; single-site tandem insertions only when the unit is at most about `4500 sqrt L`".
* **R-DP-8 (Lemma HR's two classes).** State that each class needs Lemma HR's `eps <= 10^-3`, and that the bound is proportional to `alpha`. For a homopolymer gain whose shorter word has no `a^L` window, `alpha = 0` and Lemma HR says nothing. Likewise for a tandem insertion with `floor((r_1 P_1 - L + 1)/P_1) = 0`.
* **R-DP-9 (verifier).**
  * In [D], the floating check for `m <= 10^4` uses `ln(2^{m+1} - 4) = ln(2·(2^m - 2))`, which is twice the minimal `L`. Use `ln(2^m - 2)`. The inequality still holds with a huge margin: audit [X] checks it at the correct `L` up to `m = 20000`, and [D]'s exact part for `m <= 60` was already correct.
  * Change the docstring's `kappa_m <= 1.19` to `1.12`.
  * Rename [F]'s "best letter count" to "best of three linear contrasts".
  * List as not covered (covered by the audit checker): the gate `<= 3L`, Lemma DIL, Lemma B against exact failure probabilities, and Lemma HR on general laws.
* **R-DP-10 (§2 wording).** "Keeps a fixed fraction of `D_B`" should read "keeps at least `36.01/C` of `D_B` (Lemma TP)". Note also that a Bernstein-type item needs its exact means computable per pair (a per-pair question). The exact-likelihood contest needs neither means nor a fraction, which is why "the residual is a per-read cost question (Q\*)" is correct.

## Overall verdict

**PASS with repairs R-DP-1..R-DP-10.**

* Theorem CF is proved: the zero-`A` pattern score keeps `e >= 0.25 (Mt/M2)^m D_B` under (H), and exact small cases show `0.967–1.000`. With R-DP-1 and R-DP-3, every Theorem C3 cluster pair with `L >= max(2 s_m, 36)` is certified through the two-point route at expected per-read cost `<= 2.06 L` and a hard cap of `L(m + 1)`. With R-DP-2, the abort fits Theorem 5's budget.
* Theorem IT, Lemma ADD and Lemma HR are correct and are a genuine reduction of the general question to local certificates. The general statement (Conjecture DP) is open, as the note says.
* One real error: a [proved]-labelled remark that (H)-type hypotheses are needed for the linear score is contradicted by exact computation (R-DP-4).
* The "best/every letter count" description is overstated (R-DP-5).
* Milestone 2 is not reached and the residual is not shown empty.

## Ledger

**Question:** Do the note's claims hold? These are: the defect-pattern menu item DP and its certificate for the cluster family through the two-point route (Theorem CF, Corollaries CF1–CF2), the cost and abort accounting inside `TOUR5_B`, Theorem IT ("information is never the obstacle"), Lemmas DIL, HR and ADD, the consistency with the residual, and the small-case numbers.

**Result:**
* Theorem CF, Lemmas B, TP, P1–P3, DIL, HR and ADD, and Theorem IT: correct as proved.
* Corollaries CF1–CF2 are correct once two things are added: the cost gate `<= 3L` holds under (H) (R-DP-1), and class membership is stated (R-DP-3).
* Theorem 5's budget holds once the abort is analysed under the truth for pairs of two near-twins (R-DP-2): excess factor `<= 1 + 9.6 x 10^-5`; total failure below `0.96 delta`.
* The §4 [proved] remark on (H) is false as a necessity claim. The linear score keeps `>= 0.188 D_B` far below (H) on exact small cases (R-DP-4).
* The letter-count comparison uses three linear contrasts. A non-linear count test reaches `0.064–0.077` at `m = 3`, and Le Cam bounds every count test at `0.21–0.26` (R-DP-5).
* The claim that the residual is not shrunk is proved only for the cluster family (R-DP-7).

**Epistemic class:**
* The re-derivations of all [proved] steps: proof checking.
* Constants, thresholds, the budget, the Corollary CF2 implication for `m <= 120` and the Instance: exact rational arithmetic, with rigorous brackets on `ln 2`.
* Small-case ratios: exact read laws, with 80-digit Decimal for `H^2` and `D_B` (numerical, rigorous to that precision).
* The `0.951^m` loss estimate below (H): judgement.

**Evidence:**
* The note's verifier: `OK: 15697`; `--mutate` 880 failures, exit 1.
* The audit checker `verify_506_defect_pattern_contest_audit.py` (sha256 `673901f34db8ba82c497b8578132b2d8f70fe899c125c970566771f9edf09914`): `OK: 41868 audit checks passed`.
* `--mutate` fails 1003 checks in 11 groups and exits 1: the Bernstein bound halved, the ADD constant `3/8`, the HR constant `8.5`, the IT constant `1`, `Br <= 60 m^2 57^m`, the CF constant `0.27` and `1.5`, the TP threshold `35.99/C`, a perturbed P2 second moment, and the DIL lower bound tripled.
* Exact values: CF ratios `[0.9674, 1.0000]` over 60 instances; at `(3, 9)` the three linear counts reach `0.00403`, the `C` count `0.00446`, the triangular count score `0.0642`, any count test at most `0.214`; below (H) the smallest ratio is `0.188`; the CAP excess is `9.51 x 10^-5`; the Instance margin is `2.083 x 10^12`.

**Failed approaches:**
* I looked for a counterexample to Theorem CF's constant among the 60 instances and found none (minimum `0.9674`).
* I tried to falsify the Lemma B tail bound on tiny cluster laws by exact enumeration and found no violation.
* A first audit scan reported the best linear count as about `0.04`. That was a bug in the scan (the ratio was taken against the count-law `D_B`). Corrected, it gives `0.0045`, and only the corrected value is used.

**Recommended next packet:**
* (a) Apply R-DP-1..R-DP-10, chiefly the R-DP-2 sentence in the menu item and the R-DP-4 relabel.
* (b) Prove or refute a uniform constant for the linear zero-background score below (H): the conjectured `c (Mt^2/Mt3)^m` with `c` absolute. That would let §7(ii) drop the saturating item for `m` up to several hundred.
* (c) Continue with the note's (b)–(c): a local Lemma HR on letter-balance bands with phase-aware patterns, tested on an explicit staircase-type pair, and a `poly(B)` pattern-choice rule beyond homopolymer gains.

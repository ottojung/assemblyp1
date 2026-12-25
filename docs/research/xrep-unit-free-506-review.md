# Independent audit: §4A of long-exact-repeat-proposer-506.md (repair-time additions: Lemma FR, Proposition SC-U, Theorem XR′ with the unit-free proposer `XREP′`, Corollary XR′-M; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** §4A of `docs/research/long-exact-repeat-proposer-506.md` (sha256 `25feafe6bee137d54f686bcb884ff8c93e7342a3d4b9e9d291d3044a845342dc`) and its verifier `docs/research/verify_506_long_exact_repeat_proposer.py` (sha256 `54a639295e7f8153d3294f3b505540f491156812a1da642b8c119e006c179b89`), read in a read-only clone of `origin/optimal-noisy` at `8e35858c` (depth 80). Lemma UNIT and the rest of the note were audited before (review `long-exact-repeat-proposer-506-review.md`, PASS with repairs R-XR-1..R-XR-7). This audit covers what was added at repair and not checked independently: Lemma FR, Proposition SC-U, Theorem XR′ as written out, and Corollary XR′-M.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`; primitive circular truths with a singleton own-length `L`-spectrum fibre, unknown length `h >= L >= 2`; `n` iid uniform-start oriented reads of length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B, L, delta)`; worst-case word-RAM `O(nL)`).
**Audit checker:** `verify_506_periodic_run_counts_audit.py` (standard library, `python3 -I`, no code shared with either target verifier; it covers this target and the periodic-run note). Blocks [T1F], [T1U], [T1C] are this target's. Full run: `OK: 50 checks passed (10 blocks ...)` in about 3 minutes (each brute-force sweep counts as one check). `--mutate` replaces one claim in every block by a false variant and is caught by all 10 blocks (`MUTATION: 10/10 blocks caught`, exit 1).
**Target verifier rerun:** copied next to the note and its audit checker; `OK: 11906 checks passed (13 blocks)` in about 95 s, exit 0. Its printed values agree with this audit: `K_exact` `33042793078.09` at `(404, 1, 30)`, `K_major` `8.5047 x 10^9`, tail `6.19 x 10^-8` with largest decay base `0.89247`, 16656 Lemma UNIT members, 288 words with gcd `> 1`, 65948 Lemma FR reconstructions. `--mutate`: `MUTATION: 13/13 blocks caught`, exit 1.

## 0. Verdict

**PASS with repairs R-XU-1 (moderate) and R-XU-2 (low).** Every theorem of §4A is correct as stated:

* Lemma FR is correct.
* Theorem XR′ is correct: `XREP′` is raw-complete in worst-case `O(nL)` on `H_XR′(L)` with `c_XR′ = 4 x 10^10`, block failure `2^-9` and one output word.
* Proposition SC-U holds with the exact maximum `3.3043 x 10^10` at `(404, 1)`.
* Corollary XR′-M holds with the stated constant `4 x 10^10 ((4M(M - 1) + 2)/50)^2`.

What is wrong is the explanation that follows the corollary ("Why the growth is `M^4` and not `M^2`"). It states, labelled [proved for the method], that the Farey step needs relative precision of about `1/(4M^2)`, so that sample sizes grow like `M^4`. That is false. A sharper but equally elementary bound on the same rounding needs only additive precision `1/((4M + 2)h)` per frequency, and this is necessary up to a constant 3 (R-XU-1). So the method itself grows like `M^2`. The stated constant is still a valid upper bound; it is only loose, by a factor of about `M^2/4` in the main sample sizes.

Here are the points I was asked to try hardest to break, and how each one came out:

* **Farey uniqueness with relative error at most `1/50`.**
  * Two different members of `F_M = {a/b : 1 <= a <= b <= M}` differ by at least `1/(b b') >= 1/(M(M - 1))` (by at least `1/M` when `b = b'`).
  * The proof's estimate is `|x^_e/x^_{e_0} - r_e| = r_e |d_e - d_0|/(1 + d_0) <= 2 delta/(1 - delta)`, with `|d_e| <= eps′ h/c(e) <= delta = 1/D_M`. This identity is exact. At `delta = 1/D_M` the bound is `2/(4M(M - 1) + 1) < 1/(2M(M - 1))`.
  * Checked: the gaps and margins for `2 <= M <= 12`, and 22308 full reconstructions. These cover every gcd-1 count vector over `[1, M]` in every order: length up to 4 for `M <= 4`, up to 3 for `M = 5`. Each is tried at two values of `h`, with every sign pattern in `{-1, 0, +1}` (lengths up to 3) or `{-1, +1}` (length 4). This uses the note's own rounding rule: nearest integer per denominator, clamped to `[1, b]`, ties to the smaller fraction (checker [T1F]).
* **The largest arrow estimate is a safe denominator.** An arrow of the largest count `c_max` has estimate at least `c_max/h - eps′`. An arrow of smaller count has estimate at most `(c_max - 1)/h + eps′`. Since `1/h > 2 eps′`, the first is larger, so `c(e_0) = c_max`. Every ratio then lies in `(0, 1]` and is rounded inside `F_M`. Lowest terms and lcm/gcd scaling then return the primitive integer vector proportional to the counts. By Lemma UNIT, that vector is the count vector.
* **The presence threshold `2 eps′`.**
  * A present arrow has `t >= 1/h - eps′ >= (D_M - 1) eps′ > 2 eps′`. An absent arrow has `t <= eps′`.
  * The minimiser window `min r_F + 2 eps′` separates count `c(F)` from `c(F) + 1`, because `1/h >= 1/H > 4 eps′`.
  * The count test works with `eps_T = 1/(8H)`: kept `k`-mers have `z > 2 eps_T`, and the selected one has `c(v)/h <= c_min/h + 4 eps_T < (c_min + 1)/h`.
  * Checked exactly for every `h <= H` with `H in {40, 400, 1600}` and `D in {50, 82, 226}` (checker [T1U]).
* **Why a least-count `k`-mer certifies its window at offset 0.**
  * Every `k`-mer lies in some `(L - 1)`-window (`k <= L - 1`). Each window's least `k`-mer count is its own count (Lemma XR1(3)). So `c_min` is both the least `k`-mer count and the least window count.
  * For an occurrence `y` of the selected `v`, `c_min <= c(F_y) <= c(v) = c_min`. The occurrences of `F_y` map injectively, at offset 0, to those of `v`.
  * So every occurrence of `v` starts an occurrence of `F_y` (Lemma XR1(1)), and the columns `k..L-2` of the first reveal read `F_y` exactly. Column `L - 1` is rightly not read.
  * Brute force: 9398 cases (binary primitive words with `h <= 11`, every `L` and every `k <= L - 1` with (KRμ) at cap `k`). In all of them a least-count `k`-mer starts one single `(L-1)`-window, and `c_min` equals the least window count. In 4563 cases without (KRμ) the property fails, so the hypothesis is used (checker [T1U]).
* **The sample scaling with `M`.**
  * The step `x_D <= (D/50)^2 x_50` is right for `D >= 50`. In the Bernstein form, the `e^-2` term scales like `D^2` and the `e^-1` term like `D`.
  * So is `m(D) <= (1 + 10^-9)(D/50)^2 m(50)`, since `m_R, m_E >= 10^9` already at `L = 400`, `j = 1`.
  * So is the rounding term's factor `M/4 <= (D_M/50)^2`: `2 D_M >= 25M` holds for `M >= 4`, with equality at `M = 4` in `8M^2 - 33M + 4 >= 0`.
  * Checked for `M = 5, 6, 8, 12` at six exact-range points: `Need′_M <= (1 + 10^-9)(D_M/50)^2 Need′_4 < c(M)`. My own majorant (scanned on `42 <= k <= 60`) and the term-expanded tail also stay below `c(M)` for each of these `M`. The corollary's proof does not need these: it is the analytic scaling from `M = 4`.
  * `c(5) = 1.07584 x 10^11` and `c(8) = 8.17216 x 10^11` (checker [T1C]).
* **The time bound.**
  * The rounding handles at most `4H` arrows (four letters per vertex, at most `H` vertices). It tries `M` denominators per arrow, then takes one lcm and one gcd of numbers below `lcm(1..M) M`. That is `O(M H)` exact operations of `O((k + 2)^2)` words each, inside the term `16 M (k + 2)^2 (4H + 1)`.
  * The cap check `m_e <= M` and the length check `h^ <= H` come before Hierholzer, so every loop is bounded on every input.
  * With the term, the exact maximum is `33042793078.09` at `(404, 1, 30)`. Without it, the maximum is `33042792802.46`, a relative change of `8.3 x 10^-9`.
  * My own majorant on `42 <= k <= 400` peaks at `8.2957 x 10^9` at `k = 42`. That is between the audit's `8.30 x 10^9` and the note's `8.505 x 10^9`, as it should be (all three are valid majorants of different tightness).
  * For the tail `k > 400` I expanded the majorant into monomials `c k^i u^j theta^k` with `u = log2 H <= 0.3219281 k`. Every monomial has `j <= 1` and power of `H` at most 3. The largest `theta (401/400)^{i+j}` is `0.89247`, and the sum at `k = 400` is `6.19 x 10^-8`.
  * `Need′ < 4 x 10^10` at every `L >= 400` and every scale (checker [T1C]).

## 1. Findings

### R-XU-1 (moderate): the rounding needs precision of about `1/(4M)`, not `1/(4M^2)`; the "`M^4`" explanation is false

*Location:* §4A, the paragraph "*Why the growth is `M^4` and not `M^2`.*" after Corollary XR′-M. It contains the claim "this Farey step needs relative precision about `1/(4M^2)`, hence sample sizes of order `M^4`. Only this step depends on `M` [proved for the method; ...]". Also plain-words item 5 ("at a read constant that grows like the fourth power of the limit") and §7, bullet "More than `M = 4` copies".

*Problem.* Lemma FR's proof bounds every relative error by `delta = eps′ h`, the error of a count-1 arrow. That is too coarse where it matters:

* A ratio `r_e = c(e)/c_max = a/b` in lowest terms has `c_max >= b`.
* With `x^_e = (c(e) + s_e)/h`, `|s_e| <= delta`, the error is `|x^_e/x^_{e_0} - r_e| <= delta (c_max + c(e))/(c_max (c_max - delta)) <= 2 delta/(b - delta)`.
* The nearest other member of `F_M` is at least `1/(bM)` away.
* So the rounding is exact as soon as `2 delta/(b - delta) < 1/(2bM)`, that is `delta < b/(4bM + 1)`. The worst case is `b = 1`, which gives `delta < 1/(4M + 1)`.

So **`D_M = 4M + 2` suffices** in place of `4M(M - 1) + 2`. It is also necessary up to 3 for this rounding rule: two arrows of count 1 with errors `-delta` and `+delta` give the ratio `(1 - delta)/(1 + delta)`. That ratio rounds to `(M - 1)/M` once `delta > 1/(4M - 1)`.

Checked in [T1F]:

* every pair `1 <= c(e) <= c_max <= M` with `2 <= M <= 12`, at three values of `delta <= 1/(4M + 2)` and every extreme sign. The smallest analytic margin is `1.3 x 10^-4`;
* 8620 full reconstructions at `M = 4` with `D = 18` (every gcd-1 vector of length up to 4 over `[1, 4]`, two values of `h`, every extreme sign pattern);
* the failure at `delta = 1/(4M - 1)` for every `2 <= M <= 12`;
* that `XREP′` with `D = 18` rebuilds the three `U`-free words of §4A in all 30 oracle runs ([T2E]).

The rest of the proof of Theorem XR′ needs only `D > 4` (the margins `1/h > 4 eps′` and `(D - 1) eps′ > 2 eps′`). So the method's cost grows like `M^2`, not `M^4`, and the paragraph's [proved] label is attached to a false statement. For example, at `M = 4` the sample sizes `m_R`, `m_E` could be `(50/18)^2 = 7.7` times smaller, and the exact `Need′` at `(404, 1)` with `D = 18` is `1.178 x 10^10`, against `3.304 x 10^10` [numerical, checker]. Theorem XR′ and Corollary XR′-M stay true; their constants are valid upper bounds.

*Required fix.*

* Replace the paragraph "*Why the growth is `M^4` and not `M^2`.* ..." up to "A cap that grows with `h` is therefore not covered at a fixed read constant." with this text:

  "*How the constant grows with `M`.* [proved; audit R-XU-1] The constant `c_XR′(M)` above grows like `M^4` because Lemma FR bounds every relative error by that of a count-1 arrow. This is not what the method needs. A ratio `c(e)/c_max = a/b` in lowest terms has `c_max >= b`, so its error is at most `2 delta/(b - delta)` with `delta = eps′ h`, while its nearest other member of `F_M` is at least `1/(bM)` away. So the rounding is exact as soon as `delta < 1/(4M + 1)`, and `D_M = 4M + 2` suffices in Lemma FR, in Theorem XR′ (whose other margins need only `D > 4`) and in Corollary XR′-M. Two count-1 arrows with errors `-delta`, `+delta` show that `D > 4M - 1` is needed for this rounding. With `D_M = 4M + 2` the main sample sizes grow like `M^2`. The constants stated above are kept; they are valid but loose by the factor `((4M(M - 1) + 2)/(4M + 2))^2`, about `M^2/4` for large `M` (7.7 at `M = 4`). [judgement] No cheaper unit-free length test is known: testing every candidate length `h' <= H` for integrality of `h' x^_e` needs precision about `1/(hH)` per frequency, which costs `H^4` instead of `H^2` samples. A cap that grows with `h` is therefore not covered at a fixed read constant."
* Plain-words item 5: replace "at a read constant that grows like the fourth power of the limit (Corollary XR′-M)" with "at a read constant bounded by a fourth power of the limit (Corollary XR′-M); a sharper count of the same rounding shows that the square suffices (audit of §4A, R-XU-1)".
* §7, bullet "More than `M = 4` copies": after "about `2.56 x 10^8 M^4` (Corollary XR′-M, §4A)", insert "; the method needs only `D_M = 4M + 2`, so growth like `M^2` (audit R-XU-1)".
* Optional, not required for this PASS: restate Lemma FR with `D_M = 4M + 2` and recompute `c_XR′` (my exact-range maximum at `D = 18` is `1.178 x 10^10`). This would need its own majorant and an audit. Note also that `XREP-R` (the periodic-run note) calibrates its condition (R4) to `eps′ h <= 1/50`, so a change of `D` must be carried there.

### R-XU-2 (low): audit status and provenance

*Location:* status line ("Lemma UNIT, Theorem XR′ ... and Corollary XR′-M added at repair, from the audit's own proof (§4A)"); the Audit section's sentence "Corollary XR′-M is new at repair and not independently audited"; Ledger, Epistemic class, last paragraph; Recommended next packet item 1, bracket.

*Problem.* With this audit, §4A has been independently checked.

*Required fix.*

* In the status line, after "(§4A)", insert "; §4A independently audited (PASS with repairs R-XU-1, R-XU-2, see [xrep-unit-free-506-review.md](xrep-unit-free-506-review.md))".
* In the Audit section and in the Epistemic class, replace "Corollary XR′-M is new at repair and not independently audited" with "Lemma FR, Proposition SC-U, Theorem XR′ and Corollary XR′-M were audited after the merge (review of §4A, PASS with repairs R-XU-1, R-XU-2)".
* In Recommended next packet item 1, replace "Open: an audit of the repair-time write-up of Theorem XR′ and of Corollary XR′-M, and the decision whether `XREP′` replaces `LMARK`." with "Done for the repair-time write-up (review of §4A). Open: the decision whether `XREP′` replaces `LMARK`."
* Add the review and its checker to the Evidence list.

## 2. What holds

* **Lemma FR** [proved, as stated]. The proof is correct line by line:
  * `1/h > 2 eps′` gives `c(e_0) = c_max`;
  * `|d_e| <= eps′ h/c(e) <= delta`;
  * the exact error identity `r_e |d_e - d_0|/(1 + d_0)`;
  * the bound `2 delta/(1 - delta) = 2/(4M(M - 1) + 1) < 1/(2M(M - 1))`;
  * the Farey gap `1/(b b')`.

  The rounding as specified in `XREP′` (e) finds the nearest member: per denominator, the nearest integer is at distance `b |rho^ - r| < 1/2` for the true denominator. Lowest terms plus lcm/gcd scaling give the primitive vector. Under Lemma UNIT that vector is the count vector. Verified on 22308 reconstructions ([T1F]).
* **Lemma UNIT** (audited before) re-checked by independent brute-force fibres:
  * binary `h <= 11` and ternary `h <= 7`, every `L`: 5143 members, all with gcd 1;
  * every one of the 60 primitive words with gcd `> 1` has a non-primitive member of its own-length fibre (the `S'^g` witness);
  * `ACACAGAG`, `ACACGCGC`, `AGAGCGCG` and `ababbabb` are in `C_506(3)` without a count-1 2-window ([T1U]).
* **Theorem XR′** [proved, as stated]:
  * Count test, first reveal (offset-0 certificate, columns `k..L-2`), exploration with raw estimates, counts by Lemma FR, circuit: all as in §0.
  * The events (G_c′), (G_T), (G_R), (G_E) are about fixed pattern sets of `S` (at most `h` `k`-mers; at most `4hL` patterns `k`-mer plus one column `o in [k, L - 1]`). The adaptive queries all lie in them on the good event, by the induction. Each event fails with probability at most `2^-11`, so the block fails with probability at most `2^-9`, and the vote gives `2^-u`.
  * `(G_c′)`: a read starts at one of the `c_min` occurrences, error-free on `k` letters, with probability at least `1/(H q^k)`, and `exp(-7.6252) < 2^-11`.
  * Worst-case work: the per-vertex costs of `XREP` and the rounding term; caps on vertices, counts and length before Hierholzer.
* **Proposition SC-U** [proved]:
  * exact range: `33042793078.09` at `(404, 1, 30)`, below `4 x 10^10`;
  * `N′ L <= W′` and `W′ >= H^3` on the whole range;
  * majorant region: Need `<= 560000 W/H^4` (with `h_min = H/2 + 1` at every scale), `W` increasing in `L <= H/2` and `k <= klog H`. Each monomial is `a H^{-e} (log2 H + d)` with `e >= 1`, decreasing in `H`; `G′(42)` is the maximum on `42 <= k <= 400`; the tail is proved by the term expansion above ([T1C]).
* **Corollary XR′-M** [proved, as stated; constant loose by R-XU-1]: the scaling argument, `m_R, m_E >= 10^9`, `M/4 <= (D_M/50)^2`, the values of `c(5)`, `c(8)` and `2.56 x 10^8 M^4`. The class needs no bound on `c_min`, and only Lemma FR and the cap check depend on `M`.
* **Verifier.** Its [K] and [M] blocks test what §9 says. Its Corollary XR′-M check samples every seventh `L` of the exact range and three majorant points, which is enough as a sanity check because the proof is the analytic scaling from `M = 4`. It reads no text, so it does not test the "`M^4`" paragraph.

## 3. Memory and process notes

* Lemma FR's bound loses a factor `c_max` because it measures every arrow's relative error against a count-1 arrow. The same coarse step appears in the periodic-run note (it imports `eps′ = 1/(50H)` and calibrates (R4) to it).
* Both target verifiers need their neighbours to pass the link block. The XREP verifier needs `verify_506_long_exact_repeat_proposer_audit.py` next to it, and fails `[L]` when only the `.md` files are copied.

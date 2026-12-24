# Independent audit: periodic-run-counts-506.md (long periodic stretches: Lemma PC, the winding picture of Lemmas ST, FL, GI, MK, SC, MONO, the proposer `XREP-R` with Theorem RR, Propositions SC'', CONT, HI, members `M1`–`M3`, witnesses `MED`, `HIGH-P`, `DOM`; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `periodic-run-counts-506.md` (sha256 `4a72a3e1d64417dde8278266b91ea171e927e94efef23277e59912006f404084`) and `verify_506_periodic_run_counts.py` (sha256 `61fb0039e03ac021da0fbf09e8eb4dd168b6ce85a350ff3dd0c89eb299e70b30`), intended for `docs/research/`. The note was written against `2a1659d9`. I read it against a read-only clone of `origin/optimal-noisy` at `8e35858c` (depth 80). At that commit the long-exact-repeat note, with its §4A (Lemma UNIT, Lemma FR, Theorem XR′ for `XREP′`), is merged.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`; primitive circular truths with a singleton own-length `L`-spectrum fibre, unknown length `h >= L >= 2`; `n` iid uniform-start oriented reads of length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B, L, delta)`; worst-case word-RAM `O(nL)`).
**Audit checker:** `verify_506_periodic_run_counts_audit.py` (standard library, `python3 -I`, no code shared with the target verifier). The only shared inputs are the seeded constructions of the explicit words: Python's `random.Random(seed)`, one `rng.choice("ACGT")` per letter, taken from the target verifier because the note does not spell out the draw order (R-PR-5). Blocks [T2A]–[T2G] are this target's. It also covers the §4A audit ([T1F], [T1U], [T1C]). Full run: `OK: 50 checks passed (10 blocks ...)` in about 3 minutes (each brute-force sweep counts as one check). `--mutate` is caught by all 10 blocks (`MUTATION: 10/10 blocks caught`, exit 1).
**Target verifier rerun:**
* Copied alone, it fails only `[L]` ("note present"): it looks for the note next to itself.
* Copied next to the note, with a `repo` link to the clone: `OK: 49 checks passed (8 blocks: A B C D E F G L)` in 2 min 27 s, exit 0. Its printed values agree with this audit: 413339 PC cases, Lemma SC worst error `0.47989`, exact `Need` `5.33806 x 10^10` at `(404, 1, 30)`, majorant `1.25198 x 10^10`, the `M1`–`M3` rows, `MED` refused at the flow test, `DOM` `Omega = 105.38`.
* `--mutate`: `MUTATION: 8/8 blocks caught`, exit 1.

## 0. Verdict

**PASS with repairs R-PR-1 (moderate) and R-PR-2..R-PR-5 (low).** The mathematics is correct:

* Lemma PC holds, including its necessity part (3) and the per-letter form of (4).
* The flow picture is exact: Lemmas ST, FL, GI.
* The start pattern is never a run pattern (Lemma MK).
* Lemma SC's error chain holds with the exact constant `24/50`, and the dominance condition (R4) is a property of `S` alone.
* Every class clause is monotone in `k` (Lemma MONO).
* `H_XR′ ⊆ H_RR` with equality on `J = 0`.

Theorem RR holds as stated for correctness and constants: on `H_RR(L)` every block returns `canon(S)` except with probability `2^-9`, `c_RR = 6 x 10^10` (exact maximum `5.338 x 10^10` at `(404, 1)`), and there is one output word. Proposition HI holds.

The one moderate finding is in the worst-case time claim (B3) as the algorithm is written. A non-run child of a run vertex has no parent array to inherit. Read literally, it costs `L - k` relay estimates, and on adversarial inputs this exceeds `W_blk` by a factor that grows with `L`. The fix is local: memoise each class's phase `k`-mer estimates. It changes no constant (R-PR-1).

Here are the points I was asked to try hardest to break, and how each one came out:

1. **Lemma SC's error chain.**
   * The chain itself:
     * `Z^ - D′/h = gamma` with `|gamma| <= P eps′`, because each `g^_j` sums `|K_j| <= p_j` relay errors.
     * `h^ = h/(1 + gamma h/D′)`.
     * `p_j (w^_j - w_j) = (G_j/h)(h^ - h) + (g^_j - G_j/h) h^`.
     * So `|w^_j - w_j| <= (Omega + 1) eps′ h/(1 - theta)` with `theta <= x = P/(50 D′)`.
     * With `Omega <= 23 - 25x`, this is at most `(24 - 25x)/(50(1 - x))`, which decreases in `x` (derivative `-1/(50(1 - x)^2)`) from `24/50 < 1/2`.
   * The constant is tight. Over 11738 (instance, sign pattern) pairs at `H = h`, with one class put on the boundary `Omega + P/(2D′) = 23` in each instance, the largest error is `0.4799997` ([T2C]).
   * The condition is also sharp. With one class of period 1, all phase `k`-mer estimates at `+eps′`, and `delta = eps′ h`, the solve gives exactly `w^ - w = delta h/(D′ - delta) > (Omega + 1) delta`. At `H = h` this passes `1/2` once `Omega >= 24` ([T2C]: errors 0.62, 1.22, 2.12 at `Omega = 30, 60, 105`).
   * (R4) is a property of `S` alone. Its quantities are evaluated at `k_S(h)`:
     * `G_j(k)` is the number of positions whose `k`-mer is a factor of `P_j^∞`, which shrinks as `k` grows.
     * So `D′` grows, `Omega` shrinks, and `P` does not depend on `k`. Lemma MONO carries (R4) to the algorithm's `k >= k_S`.
2. **Lemma GI and (R6).**
   * Disjointness of the `K_j`: a common `k`-mer would put two long matches of different classes on `>= k >= k_S` common positions (GAP extends both to length `>= lambda`), against (R6).
   * GI(1) counts every position once through its own prefix, so duplicate phase `k`-mers (`|K_j| < p_j`) do no harm.
   * GI(2), GI(3) follow from Lemma FL. A cycle arrow of another class with prefix in `K_j` is excluded by (R6).
   * Brute force: 2196 cases (binary primitive words, `h <= 11`, both thresholds, two caps, GAP and (R6) holding), plus 272 planted four-letter words. All of GI(1), GI(3) and disjointness hold ([T2B]).
3. **Lemma MK: the count test starts at a non-run pattern.**
   * At `tau = p_R(L)`, `lambda - k >= 2 p_R >= 2 p_j`. So every phase `k`-mer has count `N_phi >= T_j floor((lambda - k)/p_j) >= 2 T_j`, since `a(phi, psi) >= floor((lambda - k)/p)` for every `psi`.
   * The entering window `b F_phi[0, lambda - 1)` at the start of a long match occurs, is non-run (ST(2)), and has count `<= T_j`. So `c* <= T_j < N_phi`.
   * A non-phase `k`-mer starts only non-run windows, and (R1) with Lemma XR1(3) gives one of count `c*`.
   * The count test's selection argument needs no bound on `c_min`. The first reveal then reads a non-run window by the offset-0 argument of Theorem XR′.
   * Checked on 135 planted words at the low threshold that satisfy (R1), GAP and (R6) ([T2B]), and on every oracle run ([T2E], [T2F]).
4. **The vertex cap `2H`.**
   * On the good event the discovered strings are true windows (at most `h` distinct) and phase windows. Those of count 0 number at most `P`.
   * ST(4)'s proof takes **one** long match per class. These are of distinct classes, so (R6) applies to every pair; overlaps of same-class matches are never needed.
   * Three arcs through one position put two of them on `>= ceil(L/2) >= k_S` common positions on one side, so `sum_j r_j <= 2h` and `P <= sum_j r_j/2 <= h`.
   * So at most `2h <= 2H` vertices: `M3` discovers 12097 of `2h = 24004`, and no small member exceeds `2h` ([T2E], [T2F]).
5. **Windows that straddle a run boundary.** They are non-run windows (ST(2)), so (R1) covers them, and (R1) on non-run windows is exactly what the proof uses. Run windows never need a certificate, because their arrows are either breaking arrows (read by Lemma PC(4)) or cycle arrows (read by the winding). (R1) is a real hypothesis there, not a consequence. The note's own boundary-window remark gives the failing shape: two long stretches of one class with equal left context over `k_S` letters. `M1`–`M3` satisfy it at every non-run window ([T2F]).
6. **Union bounds over adaptive queries.**
   * Every query of `XREP-R` lies in the fixed sets of `XREP′`'s events on the good event:
     * relay estimates are of `k`-mers of discovered true windows or of phase `k`-mers, and phase `k`-mers occur in `S` (ST(3));
     * reveal estimates are `k`-mer plus one column `o in [k, L - 1]`; a breaking pattern has `o = k`;
     * the class sums `g^_j` use only relay estimates of phase `k`-mers.
   * This includes phase windows of count 0, whose breaking patterns have count 0 by PC(4).
   * The union sizes are unchanged (`h` and `4hL`), so the block failure stays `2^-9`.
7. **Worst-case time.** Correct for the parameters, but the algorithm text leaves one cost unbounded (R-PR-1). With the per-class memo, the relay estimates number at most `(L - k) + V` and the reveal passes at most `V + 1`. My oracle meets these counters on every member and non-member run ([T2E]). The constants omit `XREP′`'s rounding term (R-PR-2), at a relative change of `1.0 x 10^-8`.
8. **Members and refusals.**
   * `M1`, `M2`, `M3` are in `H_RR(1000)`, checked with my own code: `C_506` by the compacted BEST count, all of (R1)–(R6), and (KRμ) fails. Every table value is reproduced: `h`, `k_S`, classes `(p, long stretches, G)`, `D′`, `Omega`, largest run-window count, and the oracle vertex counts 4998, 5800, 12097.
   * My independent oracle returns `canon(S)` on each at adversarial winding estimates. The winding error on `M3` is `0.232`.
   * `MED` is in `C_506(1000)` with GAP failing, so it is outside the class. My oracle refuses it at the flow test in all four modes tried.
   * `HIGH-P` fails (R1) at `p_R` and has no class there; it is in `H_RR+(1000)` with (R7).
   * `DOM` is in `C_506` with GAP holding, and (R4) fails (`Omega = 105.38`). So the class excludes it, and the wrong word my oracle returns there at adversarial estimates is allowed.
9. **The verifier** tests what §10 says, with the gaps listed in R-PR-5.

## 1. Findings

### R-PR-1 (moderate): the relay array of a run vertex's child is not specified, and the literal algorithm is not `O(nL)` on every input

*Location:* §4, step 1(d), bullets "Non-run `F`" and "Run `F`"; §5, Theorem RR proof, paragraph *Work*.

*Problem.*
* A non-run vertex's relay array is computed "as in `XREP′`": a child inherits `(a_F[1..], relay mean of its last k-mer)`, so it costs one new relay estimate.
* A child `F[1, lambda) b` of a **run** vertex has no stored parent array, since a run vertex keeps none in the text. So it needs `L - k` fresh relay estimates.
* A run vertex records up to three breaking arrows. On an arbitrary input, the breaking estimates are means over the input's reveal reads, so all three can exceed `2 eps′`.
* So the number of such children is bounded only by the vertex cap. The relay work then reaches order `V (L - k) k m_R`, while `W_blk` charges `(L + V + 1) k m_R`.
* Concrete control flow ([T2E], `adversarial_work`): each non-run vertex walks one letter toward the next period class (`p = p_R(L)`), and each run vertex records its three breaking arrows. At `L = 400`, `H = 800` the literal relay passes are 221552, against a budget of `L + V + 1 = 2001` (110 times). At `L = 1000`, `H = 2000` they are 1446177 against 5001 (289 times). The factor grows like `L`.
* With a per-class memo (each phase `k`-mer estimated once, one per phase window), the same run needs 1970 and 4965 relay estimates, within the budget.
* The *Work* sentence "the phase `k`-mer relay estimates are among the per-vertex ones (one per phase window)" states this intent, but step (d) does not implement it. On members the literal cost is also above budget, but only by a factor `1.08` in my runs.
* Correctness and the constants are unaffected.

*Required fix.*
* §4, step 1(d), bullet "Run `F`": after "If the class `P` is new, discover all phase windows `F_{P, phi'}`.", insert "and compute once the relay estimates `r(kappa)` of the distinct phase `k`-mers `kappa in K_j` (one per phase window), kept for the class; the relay array of a phase window `F_{P, phi}` is `(r(kappa_{phi}), ..., r(kappa_{phi + lambda - k}))`, read from them."
* At the end of the same bullet, after "and discover `F[1, lambda) b`", insert "with the array `(a_F[1..], relay mean of its last k-mer)`, as for every child in `XREP′`".
* §5, *Work*: replace "the phase `k`-mer relay estimates are among the per-vertex ones (one per phase window)" with "the phase `k`-mer relay estimates are computed once per class, one per phase window, and every child, also of a run vertex, inherits its array and costs one new relay estimate. Without this memo a child of a run vertex would cost `L - k` relay estimates, and the number of such children is bounded only by the vertex cap, which `W_blk` does not cover (audit R-PR-1)".
* Verifier [E]: build the relay array as the algorithm does (inherit; memo per class) and count relay estimates against `(L - k) + V`.

### R-PR-2 (low): Proposition SC'': the tail is not proved, and `W_blk` omits `XREP′`'s rounding term

*Location:* §5, Proposition SC''; verifier [D].

*Problem.*
* "beyond `k = 400` every term is `P(k) theta^k` with `theta <= (4/5) q rho < 0.8881` and the sum is below 1" is not derived in the note. Verifier [D] checks `majorant <= 560000 C k^2 theta^k` at five sample values of `k` only. The claim is true. My term expansion of the `XREP-R` majorant at `H = (5/4)^k`, `u = log2 H <= 0.3219281 k` gives:
  * every monomial is `c k^i u^j theta^k` with `j <= 1` and power of `H` at most 3;
  * every `theta (401/400)^{i+j} <= 0.89247`, so each term decreases for `k >= 400`;
  * the sum at `k = 400` is `6.19 x 10^-8` ([T2D]).
* Since the merge, `XREP′`'s `W′_blk` contains the rounding term `16 M (k + 2)^2 (4H + 1)`. `XREP-R`, which rounds up to `4V = 8H` arrows, omits it.
  * With the term `16 M (k + 2)^2 (4V + 1)`, the exact maximum is `5.33806039 x 10^10` at `(404, 1, 30)`, against `5.33806034 x 10^10` without it (relative change `1.0 x 10^-8`). `c_RR = 6 x 10^10` stands.
  * The "factor 1.62" is `5.33806/3.30428 = 1.6155` against `XREP′`'s merged value with its term.
* "`N_blk L <= W_blk` ... on the exact range": the termwise argument of Proposition SC' gives this at every scale, and the majorant region needs it.

*Required fix.*
* In `W_blk` (§4, Parameters), append "`+ 16 M (k + 2)^2 (4V + 1)`".
* In Proposition SC'', replace "the maximum is `5.338 x 10^10` at `L = 404`, `j = 1`, `k = 30`" with "the maximum is `5.33806 x 10^10` at `L = 404`, `j = 1`, `k = 30`".
* Replace "and beyond `k = 400` every term is `P(k) theta^k` with `theta <= (4/5) q rho < 0.8881` and the sum is below 1" with "and beyond `k = 400` the majorant at `H = (5/4)^k`, expanded into monomials `c k^i (log2 H)^j theta^k` (`j <= 1`, power of `H` at most 3, `theta = q^a rho^b R^c (4/5)^{4-e}`, `log2 H <= 0.3219281 k`), has `theta (401/400)^{i+j} <= 0.8925` for every monomial, so every term decreases for `k >= 400`, and the sum at `k = 400` is `6.2 x 10^-8`".
* Replace "`N_blk L <= W_blk` and `W_blk >= H^3` on the exact range" with "`N_blk L <= W_blk` termwise at every scale and `W_blk >= H^3`".
* Replace "a factor `1.62` above `XREP′`'s" with "a factor `1.6155` above `XREP′`'s (with its rounding term)".
* Verifier [D]: check the tail by the expansion instead of sampling, and include the term.

### R-PR-3 (low): provenance against `8e35858c`

*Location:* status line ("which are being merged now; the two links resolve once they are"); §0, the `XREP′` bullet ("[proved, imported: audit Theorem UNIT-XR]") and the Lemma UNIT bullet ("audit §3"); Proposition CONT proof ("the audit's Theorem UNIT-XR"); Theorem RR proof ("audit Theorem UNIT-XR", "audit §3.3 item 3", "The audit's §3.2 rounding (`delta = eps′ h <= 1/50 < 1/49`)"); Ledger, Epistemic class; §10 [L].

*Problem.* At `8e35858c` the unit-free proposer is merged as **Theorem XR′** in §4A of [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md), with Lemma UNIT and Lemma FR. §4A is independently audited ([xrep-unit-free-506-review.md](xrep-unit-free-506-review.md)). Lemma FR's condition is `eps′ h <= 1/D_4 = 1/50`.

*Required fix.*
* Status line: replace "and its audit ... (PASS with repairs R-XR-1..R-XR-7; Lemma UNIT and the unit-free variant `XREP'`, Theorem UNIT-XR), which are being merged now; the two links resolve once they are." with "and its audit [long-exact-repeat-proposer-506-review.md](long-exact-repeat-proposer-506-review.md) (PASS with repairs R-XR-1..R-XR-7), merged at `8e35858c` with §4A (Lemma UNIT, Lemma FR, Theorem XR′ for the unit-free proposer `XREP′`, Corollary XR′-M), which is audited in [xrep-unit-free-506-review.md](xrep-unit-free-506-review.md)."
* Replace "written against `origin/optimal-noisy` at `2a1659d9`" with "written against `2a1659d9` and re-read against `8e35858c`".
* Replace every "audit Theorem UNIT-XR" and "the audit's Theorem UNIT-XR" with "`XREP` note Theorem XR′". Replace "[proved, imported: audit §3]" with "[proved, imported: `XREP` note Lemma UNIT]".
* Replace "(audit §3.3 item 3)" with "(`XREP` note Theorem XR′, first reveal)".
* Replace "The audit's §3.2 rounding (`delta = eps′ h <= 1/50 < 1/49`) returns these counts exactly." with "Lemma FR of the `XREP` note (`eps′ h <= 1/50 = 1/D_4`) returns these counts exactly."
* §10 [L]: resolve links in the note's own folder first.

### R-PR-4 (low): three labels and one wording

*Location:* §8, bullets "Medium stretches next to a long one" and "Almost entirely periodic genomes"; §3, Lemma MONO.

*Problem and required fix.*
* *`MED`.* "and `XREP-R` refuses (⊥ at the flow test, not a wrong word)" is shown only in exact mode (verifier [G]). It is not a consequence of Lemma PC(3) alone: a false breaking arrow is recorded and its head explored before the flow test. Replace it with "and in exact-oracle runs `XREP-R` refuses (⊥ at the flow test, not a wrong word) [numerical: verifier [G] in exact mode; the audit's oracle in four modes]". This refusal is not needed, because `MED` is not a member.
* *Sharpness of Lemma SC.* "[proved: Lemma SC is sharp up to constants; ...]" needs its one-line argument. After "and `XREP-R` returns a wrong word (which the tournament tolerates, map §1.2)", insert "Sharpness: with one class of period 1, every phase `k`-mer estimate at `+eps′` and `delta = eps′ h`, the solve gives exactly `w^ - w = delta h/(D′ - delta) > (Omega + 1) delta`; at `H = h` (`delta = 1/50`) this exceeds `1/2` once `Omega >= 24`, so the constant 23 of (R4) cannot be raised by more than 1 for this solve."
* *Lemma MONO.* Replace "because `G_j` is the number of positions whose `k`-mer is `P_j`-periodic" with "because `G_j` is the number of positions `x` whose `k`-mer `S[x, x + k)` is a factor of `P_j^∞` (lies in `K_j`), a set that shrinks as `k` grows". For `p_j > k` "`P_j`-periodic" says nothing.

### R-PR-5 (low): verifier coverage and reproducibility

*Location:* §10 and §7; verifier blocks [B], [D], [E], [G], [L].

*Problem.*
* [E]: the non-member check "vertex count within the cap" is vacuous, because the oracle's `insert` refuses to grow past `2H`. Its members check only the vertex count. No relay or reveal counter is checked. The oracle recomputes every relay array from scratch, which hides R-PR-1.
* [D]: the tail is sampled at five points (R-PR-2). The `XREP′` comparison uses `W` without the merged rounding term.
* [B]: no case with `|K_j| < p_j` occurs (its `dup_phase_kmers` is 0, and so is the audit's planted count). Lemma GI's handling of duplicates is checked only by the proof.
* [G]: `MED` runs in exact mode only.
* [L]: it needs the note and a `repo` folder next to the verifier.
* §7: "`Random(seed)` is Python's `random.Random(seed)` drawing letters uniformly from `ACGT`" does not fix the draw order. For example, `M3` draws 9950 letters, then words of 150 letters from the same generator until one is primitive.

*Required fix.*
* [E]: count distinct relay estimates (at most `(L - k) + V`), reveal passes (at most `V + 1`) and arrows (at most `4V`) on members and non-members, with arrays inherited as in R-PR-1.
* [D]: as in R-PR-2.
* [B]: plant one class with a repeated phase `k`-mer under GAP, or record that none was found.
* [G]: run `MED` in the perturbation modes too.
* §7: add "one `rng.choice("ACGT")` per letter, in the order: the base word, then (for `M3`) words of 150 letters from the same generator until one is primitive, then the insertions as listed".

## 2. What holds

* **Lemma PC** [proved].
  * (1) the position forms;
  * (2) the formula with the closed form of `a(phi, psi)`, under GAP;
  * (3) without GAP the right side exceeds `c(F_phi)`, at `phi = psi - k` for the end phase `psi` of a medium match, in all 18626 such cases;
  * (4) per letter `c(kappa_{psi - k} b) = c(F_{psi - lambda} b)` and their sum `T_psi`, starts mirrored.

  Checked on 30835 cases (binary primitive words, `h <= 10`, five periods, every `L` and `k`), 12209 of them under GAP and 2783 with a long match. `k′ = k` suffices; no period search is needed ([T2A]).
* **§1.3** [proved arithmetic]. The direct route converts the large count `N_phi` with a unit of relative error about `eps′ h`. It is off by about 12 at `M1`'s numbers: `N = 964` at `H = 8000`, so `964/80 = 12`.
* **Lemma ST** [proved]:
  * (1) cycle arrows are exactly the `L`-windows with a period at most `tau` (Fine–Wilf needs `p + p′ <= lambda`, true for both thresholds);
  * (2) breaking and entering arrows have non-run heads and tails;
  * (3) every phase `k`-mer occurs (`p + k - 1 <= lambda`);
  * (4) `P <= h` under (R6).

  Brute force on 5562 (word, `L`, threshold) cases with 3132 classes ([T2B]).
* **Lemmas FL, GI, MK, SC, MONO** [proved] (points 1–3 above).
* **Proposition CONT** [proved]. A run window at `p_R` lies in a maximal `p`-periodic stretch with `2p + k_S <= lambda`, so Proposition RUN applies. RUN's proof uses only the two break letters, so it holds also for a stretch that wraps around the circle. Hence `H_XR′ ⊆ H_RR`, and on `J = 0` the clauses (R1), (R2) are (KRμ) and the cap.
* **Theorem RR** [proved for correctness, constants and failure; worst-case time after R-PR-1].
  * The start, the exploration by induction (non-run vertices as in Theorem XR′; phase windows by PC(4)), the counts (R2, R5, Lemma FR), the windings (FL, GI, SC under (R4)), and the circuit (`C_506`).
  * My independent oracle returns `canon(S)` in all 588 runs on 42 small members of seven shapes, in seven modes including two adversarial winding modes, at two scales ([T2E]):
    * homopolymer runs, periods 2 and 3;
    * run windows far above `M`;
    * a period at `p_R(L)`;
    * a run plus period-3 stretch;
    * a run next to an exact repeat;
    * no run (the `XREP′` path).
  * In all 12 adversarial runs on members at the dominance boundary (`Omega + 1/(2D′) <= 23` tight; winding errors up to 0.415). A `C_506` genome with `Omega = 55.8` is misread in the adversarial mode, as Lemma SC's sharpness predicts.
* **Proposition SC''** [proved after R-PR-2]:
  * exact `Need` maximum `5.33806 x 10^10` at `(404, 1, 30)`;
  * `N L <= W`, `W >= H^3`;
  * my own majorant `1.2514 x 10^10` at `k = 42` (the note's `1.252 x 10^10`);
  * the term-expanded tail ([T2D]).
* **Proposition HI** [proved]. Only Lemma MK uses `tau <= p_R`. (R7) gives phase `k`-mer counts above `c*` at every `k <= floor(L/2)`, because a phase `k`-mer's count is at least that of the phase `floor(L/2)`-mer it begins. The other steps need only `p <= floor((L - 1)/2)`. `HIGH-P` checks it ([T2G]).
* **Members `M1`–`M3`** [numerical, reproduced]: every row of the §7 table, and the outside-row facts (two `L`-windows coincide, so `dmin = 0`; (KRμ) fails; `2L <= h`; primitive).
* **Obstructions.**
  * `MED`: in `C_506`, GAP fails; the end pattern counts 2 stretch ends against 1 true breaking arrow.
  * `HIGH-P` as stated.
  * `DOM`: in `C_506`, GAP holds, only (R4) fails, `Omega = 105.38`; misread at adversarial estimates; excluded by the class.

## 3. Memory and process notes

* (R4) is calibrated to `eps′ h <= 1/50`. If `XREP′` adopts the sharper rounding denominator of the §4A audit (R-XU-1, `D_4 = 18`), then (R4) must be recomputed: the bound becomes `(Omega + 1)/(18(1 - x))`, which allows `Omega` only up to about 8.
* The worst-case-time argument has to be read against the algorithm text, not the oracle. The oracle computes what the algorithm needs, not what it costs.

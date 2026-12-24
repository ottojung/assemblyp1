# Review of fast-pair-likelihood-506.md (#506, exactly `epsilon = 1/20`)

Status: **independent audit; PASS with repairs R-FPL-1..R-FPL-10. No mathematical error was found in any [proved] claim.** 2026-12-24. Audited files, before repairs: [fast-pair-likelihood-506.md](fast-pair-likelihood-506.md) sha256 `23876fc63dfedaccc9039e18c44d733520f92de58ef8c29b302eed9adfbb04b2` and [verify_506_fast_pair_likelihood.py](verify_506_fast_pair_likelihood.py) sha256 `3ec6121054909cf3f203adafeae8a7ee4d1ae78412731c19013f3f73da076be3`. Context: `origin/optimal-noisy` at `9790d78` (read-only clone, depth 40). Audit checker: [verify_506_fast_pair_likelihood_audit.py](verify_506_fast_pair_likelihood_audit.py) sha256 `32699336d120778c8a1d3d26844985ca591c7f656612fed10c3db9ff9f85e2d3` (standard library, `python3 -I`, about 31 s, `OK: 2095280 audit checks passed`; `--mutate` exits 1; `--grid` about 34 s, numerical). The originals were copied to a fresh directory and not modified. All repairs were applied in the merged version of the note and its verifier.

## Method

* Every proof re-derived by hand against the cited audited statements: Lemma S and its review (near-twin-narrow), Lemma LC, Theorem 5 / `TOUR5_B` and its `0.8947 delta` budget (uniform-near-twin-contest and review), Lemma CAP and Question Q\* (cross-length-near-twin), Lemma TP, Theorem IT, Lemma DIL, item DP and the abort accounting of repair R-DP-2 (defect-pattern-contest and review), Lemma R, Guard M and the word-RAM conventions (tournament-bgl), the cluster family `X_{m,h}` (spread-gain).
* The note's verifier was run: `OK: 81030 checks passed` (7.4 s). `--mutate`: `FAILED: 2929 of 81053`, with 2482 in [C], 260 in [D], 171 in [E] and 16 in [G], exit 1. These counts match §8. `--scale` (3 min 17 s) reproduces the §6 table to the printed digits.
* An independent checker was written from the note's statements, with no shared code. Its filter uses 2-bit packed words, a dictionary built by enumerating radius-`e` neighbourhoods, and distances updated along difference lists. Its sections:
  * **[K]** constants in `Fraction` and 60-digit `Decimal` arithmetic;
  * **[B]** `P_{l,e}` by brute force, by DP and in closed form;
  * **[PH]** completeness of the filter on random, tandem, one-`C`, cluster, de Bruijn and binary words (`L = 24, 40, 64`), with channel reads, uniform reads and planted worst-case reads at distance exactly `R_cert`, plus tightness at `s(e+1)`;
  * **[EQ]** the sandwich `q/(1+eta) <= q~ <= q` in exact integers over **all** `4^L` reads (307,200 queries), and the cap;
  * **[EXP]** the **exact** expected operation count, summed over all `4^L` reads with exact integer weights, against the exact `Fraction` certificate `tau_T^U` for both truths, and the TV step of Corollary M-ELL;
  * **[MC]** 3000-read Monte Carlo at `L = 16`;
  * **[EX]** exact multinomial failure probabilities, with both likelihoods approximated adversarially, adversarial rounding and exact ties;
  * **[RC]** exact checks of the bracket, of the special case at `M = 8` (adversarial bad mass `D/500`, `eta = D/2`) and of failure probabilities;
  * **[LOC]** Lemma LOC exactly over all reads, and Corollary AN with the minimizer anchor;
  * **[SC]**, **[F1]**, **[CL]** exact certificates and exact expected costs;
  * **[CR]** an explicit negative-drift example for the cell restriction.

## Item verdicts

### 1. Lemma EX, Corollary EX: PASS

* **The proof.** The proof is correct. Read by read, `l^_S - l^_g >= ln(q_S/q_g) - ln(1+eta) - 1/(2n_2)`. Here both candidates are approximated: `q~_S >= q_S/(1+eta)` and `q~_g <= q_g`, and only these two one-sided facts are used. So failure implies `Lambda <= n_2 ln(1+eta) + 1/2`. Bhattacharyya–Chernoff at `1/2` then gives the bound.
* **Ties.** "`S` wins iff sum > 0" puts ties in the failure event. The Chernoff step bounds `Pr[Lambda <= a]`, so ties are covered. Truth `g` is symmetric, and the decisions are antisymmetric because there is one fixed `l^_T(y)` per `(T, y)`, as in Lemma R.
* **Why `D_lb <= D_B`.** Lemma S of near-twin-narrow applies to **any two members of `C_506(L)` that are not rotations of each other, of equal or different lengths**. Its proof uses only `D != 0` and entries that are multiples of `1/lcm`, and its audit checked 23,818 cross-length pairs. Candidates in `TOUR5_B` pass the membership test (Lemma M) and are one per rotation class. So `D_B >= (98/225)/lcm^2 = D_lb` for every pair that a contest is run on. Also `lcm <= |S||g| <= B^2` (and `lcm = h <= B` for equal lengths), so `eta = (49/225)B^{-4} <= D_lb/2` ([K]).
* **Corollary EX's arithmetic.** It checks out ([K], `3 <= t <= 20000`; both slopes grow linearly in `t`).
* **Exact tests.** Failure / bound reaches at most 0.80 over 250 random laws and `n_2 <= 6` ([EX]). Exact ties at `eta = 0` are within the bound.

### 2. Lemma RC: PASS

* **The bracket.** It was re-derived term by term:
  * lower clipping only lowers `e^{-psi/2}`;
  * the clipped-from-above reads with `q_g < e^{-M} q_S` have `q_S`-mass at most `2H^2/(1 - e^{-M/2})^2`;
  * the bad set contributes `e^{M/2} q_S(Bad_S)`.
* **The special case.** The `M = 8` arithmetic holds: `0.0383 + 54.6/500 <= 0.1475`, and `D/4 + D^2/8 <= 0.1025` at `D = 0.2` ([K], rigorous Taylor brackets of `e^{±4}`).
* **Exact tests.** `E e^{-psi/2}` stays below the bracket on 800 random laws (largest ratio 0.9998, so the bracket is nearly tight). The special case holds on every qualifying law (`0 < D <= 0.2`; more than 500 of 3000 random draws) with adversarial bad mass. Exact failure probabilities stay within `e^{1/4}·bracket^{n_2}`.
* **The conditions.** Using `eta <= D_B/2` and bad mass `<= D_B/500` through `D_lb` is valid for the same reason as in item 1.

### 3. Lemma LOC, Corollary AN: PASS, one judgement remark reworded (R-FPL-5)

* **The proofs.** (1)–(3) are correct: `beta = (1+sqrt 57)/30` exactly ([K]), Markov's inequality on the square root, and Cauchy–Schwarz. Exact over all reads, the largest prob/bound is 0.29 (the note's verifier gives 0.41).
* **The radius.** `rho = ceil(5.58 ln B + 5.78)` is valid for every `B >= 2`, because `5.58 ln(1/beta) = 7.0044 >= 7` and `6.78 ln(1/beta) = 8.5107 >= 8.5011`. This is checked in `Decimal` for `B = 2..399` and for `B = 2^9..2^393`.
* **The read-by-read cut.** It is valid, and so is the minimizer argument of Corollary AN. Exact tests: `q~ <= q`, the bound on `eps_a`, and bad mass `<= eps_a +` the LOC term.
* **R-FPL-5.** Note that `rho` is a **sufficient** radius coming from a square-root Markov bound. A typical read needs only the windows within about `ln(1/eta)/(0.933 ln 57) ≈ 1.06 ln B` of the source. So the judgement "must touch every window within distance about `rho`" overstates; it should read "within `Theta(log B)`".

### 4. Theorem ELL: PASS with repairs R-FPL-6, R-FPL-7

* **(1) Exactness.** Lemma PH puts every window within `R_cert` in a listed cluster. Every window not summed then has `d >= d_min + Delta_T + 1`. Its weight is `<= 57^{-(Delta_T+1)}` times the anchor's, and `(|T| - c_a)/c_a < |T|`. Confirmed exactly over all reads ([EQ]; also at tolerances `1/10` and `1/3`, where most queries are not fallbacks). Completeness is confirmed on planted reads at distance exactly `s(e+1)-1`. Planted reads at `s(e+1)` are missed 567 times, so the radius is tight ([PH]). `57^{Delta_T} <= 4.6 B^5` holds in exact integers.
* **(2) Contest.** As item 1. `eta = (49/225)B^{-4} <= (49/225)/lcm^2 = D_lb/2` for all pairs, since `lcm <= B^2`.
* **(3) Cost.**
  * *The cap.* `2L + 4WL + W <= 7WL` holds because `3WL - 2L - W >= 2W - 2 >= 0`. The cap holds on every query of [PH], [EQ] and [EXP].
  * *Distinct windows.* Yes, `W_T <= |T| <= B`, so the per-read cap is `O(BL)`, not `O(L)`. Worst-case `O(nL)` comes only from the abort. Per pair the work is at most `2 n_2 mu_pair + T_max` with `T_max <= 14BL`, and `BL <= nL/B^3` under Guard M.
  * *The certificate.* The union bounds over patterns and blocks, the fallback event (implies `d(z, Y) > R_cert - Delta_T` for every `z`) and the law `Bin(l-j, 1/20) + Bin(j, 59/60)` are all correct. The tail is increasing in the distance ([B]), so the nearest window gives the minimum.
  * *Exact check.* **[EXP] computes the exact expectation** for random, one-`C`, cluster (`m = 3`), tandem, de Bruijn and binary pairs (`L = 6, 7`). It covers 5 parameter sets, 2 tolerances and both truths. The largest exact `E ops / tau` is 1.0000, reached by equality only on deterministic one-cluster cases.
* **(4) Preprocessing.** The accounting is correct: `s W^2` pattern pairs, `O(W^2 L)` block distances, `O(L^3)` binomial tables, and Hagerup–Miltersen–Pagh within the gate. **R-FPL-6:** spell out the fixed-point details:
  * a table of `57^{-j}`, `j <= L`, with `O(log(nL))` bits;
  * dropped terms below `2^{-b}` (relative error at most `W 2^{-b}`);
  * a certificate rounded upward, with tails computed as sums of upward-rounded pmf entries, never as `1 -` CDF;
  * keys occupy `O(1/c0)` words (as R-NT-2). Key bits are `2l + log2 s <= 3 log2 B + log2 L`; the note's `6 log2 B` is a safe overestimate.

### 5. Corollary M-ELL: PASS with repair R-FPL-1

* **Cost under the true genome's reads.** It is controlled. `ops_g` lies in `[0, 7 W_g L]`, so `E_S ops_g <= E_g ops_g + 7 W_g L TV(q_S, q_g)`. Also `TV <= sqrt(1 - BC^2) <= sqrt(2 D_B) < sqrt(2 kappa L/B^3)`, and `W_g <= B`, `L < B`. So the excess is `<= 7 sqrt(2 kappa) L <= 5.6 x 10^-4 L` ([K]; the TV step is checked exactly in [EXP]). Pairs of two near-twins of `S` give twice that. Both are absorbed because `mu_pair = 2(tau_1 + tau_2) >= tau_1 + tau_2 + 4L`.
* **Abort.** Lemma CAP with `T_max <= 14BL` and `mu_pair >= 4L` gives the exponent `(2 ln 2 - 1)(4/14) >= 0.11`. Also `n_2/B > 10^9 t` (`C c_B > 5.715 x 10^9`, `B > L`). So each pair aborts with probability below `delta/(16k^2)`.
* **Budget.** There is one contest, and so at most one abort, per pair. The aborts of all items together therefore cost at most `delta/32`, and `0.8947 delta + delta/16 < 0.96 delta`, which is consistent with R-DP-2.
* **Correctness.** The choice depends only on the pair, so Theorem 5(2)'s argument applies, with "resolved" extended to "both words ELL-cheap".
* **Time.** Per-word preprocessing is `O(k B^3 log^4 B)` (bounded by an absolute constant times `k B^4`).
* **R-FPL-1 (arithmetic slip).** `mu_pair <= 4 c_g L`, so the abort threshold is `2 n_2 mu_pair <= 8 c_g n_2 L`, not `4 c_g n_2 L`. The `O(k^2 nL)` conclusion is unaffected.

### 6. Propositions SC, F1, CL and the cell-restriction remark: PASS; wording repairs R-FPL-8, R-FPL-9

* **SC.** The proof is correct: monotonicity, the union bound, `sum_cl |cl|(1 + L + mu) <= 2W^2(L+1)`, and the "in particular" algebra. It is checked against the exact certificate on 48 instances, including tandem words.
* **F1.** The structure (`W = L+1`, one cluster centred at `A^L`, `mu = 2L + 1`) and the bound are checked for both truths. **R-FPL-9:** to make "one-`C` words are ELL-cheap" a proved statement and not only a bound, name a grid point. `l = 1, e = 1, R_cl = 1` gives `R_cert = 2L - 1`, a fallback tail of 0 once `L >= Delta_T + 1`, `tau <= 6L + 1`, and a gate value `4L(L+1) <= B^3`.
* **CL.** The proof is correct. `P_m = {2^j - 1}` is Sidon, which is checked for `m <= 13`; a found full window costs at least `m`, and the costs are disjoint. The exact expected cost exceeds the bound on 20 instances (`m = 2, 3`; several clusterings).
* **Cell restriction.** The identity is correct, and [CR] gives an explicit pair with negative drift: `q_S = (1/10, 1/2, 2/5)`, `q_g = (3/10, 3/10, 2/5)`, `A = {first read}`, where `E_S psi < 0`. So the naive restricted contest fails. **R-FPL-8:** "a correct cell-restricted contest needs the cell masses" is a judgement; mark it so.

### 7. Numerical table and Monte Carlo: PASS with repairs R-FPL-2, R-FPL-7

* **Reproduction.** The table reproduces exactly (`--scale`). The audit checker's own implementation reproduces two rows: random `h = 300` at `l = 14` gives 2.437, and de Bruijn at `l = 16` gives 12.887.
* **R-FPL-2 (table outside the menu grid).** At `B = h`, **every** row uses a block length above the grid cap `l <= log_4(B^3)` of §5. For example `h = 300` allows `l <= 12` but the row uses 14, and `h = 384` allows 12 but the row uses 16. The dictionary gate does hold for all rows. Within the cap (`--grid`):

  | word | in-grid best `tau/L` | `(l, e, R_cl)` | note's value |
  |---|---|---|---|
  | random, `h = 300` | 2.49 | (12, 2, 0) | 2.44 |
  | random, `h = 1000` | 2.36 | (14, 3, 0) | 2.17 |
  | one-`C` | 4.18 | (11, 2, 1) | 4.14 |
  | cluster | 8.33 | (11, 2, 5) | 8.29 |
  | binary de Bruijn | **19.62** | (12, 2, 2) | 12.89 |

  The judgement block length `l ~ 1.5 log2 W + 0.75 log2 s` also exceeds the cap when `W ≈ B`. Either widen `Gamma`, or report the in-grid values.

  The cap serves only the key size, and the gate already bounds the work. Allowing `l <= min(L, 2 log2 B + log2 L)` keeps keys in `O(1/c0)` words and `|Gamma| = O(log^2 B log L)`, and leaves Corollary M-ELL unchanged.
* **R-FPL-7 (verifier [F] is weak).** The Monte Carlo uses 200 reads with a margin of 4 standard errors, which cannot detect a certificate error of about 10%. The fallback cost `WL` makes the spread heavy. In 8 of 57 printed rows the MC mean exceeds `tau`; in one (random `h = 60`) it does so by `2.07 L` (21.59 against 19.52). The audit's exact enumeration [EXP] settles the point: the certificate is a valid bound. The long Monte Carlo [MC] (3000 reads, `L = 16`) is consistent, with means within 0.03 L above `tau` against a standard error of 0.2 L. The note's verifier also never builds the dictionary (P4): its lists are found by brute force. [EQ] and [EXP] cover the dictionary. §8 should say both things.

### 8. Labels and overclaims: PASS with repairs R-FPL-3, R-FPL-4, R-FPL-10

* **What is not claimed.** Milestone 2 is not claimed and no leaf label is changed. The note never says "broad class". The ledger says Q\* is open in general.
* **R-FPL-3.** §5's "Question Q\* is answered positively … for every pair of ELL-cheap words" is a true conditional, but it should say what is proved:
  * the only near-twin family *proved* ELL-cheap is one-`C`, which Proposition F already resolves;
  * random-word cheapness is numerical, and on words that are not members of `C_506(L)`;
  * no residual pair is known to be ELL-cheap.

  So the residual is not shown to shrink.
* **R-FPL-4.** §7's "ELL-cheapness fails **exactly** when (a) or (b)" is an unproved characterisation, since Proposition SC is only sufficient. Mark it [judgement].
* **R-FPL-10.** The plain-words summary's "half of the best possible exponent" is inaccurate. `D_B` is the Bhattacharyya exponent of the exact contest; the Chernoff information is at least `D_B`. Say "half (three quarters) of the exponent `D_B` of the exact likelihood contest". Optionally, the status line could attribute "only obstacle" to the remark after Theorem IT (repair R-DP-10) rather than to Lemma DIL.

### 9. Verifier and audit checker: PASS (see R-FPL-7)

* **The note's verifier.** Its checks are meaningful: exact `Fraction` enumeration in [B] and [C], exact integers in [E]. Its mutations bite, with the stated counts.
* **The audit checker.** It prints `OK: 2095280 audit checks passed`. Under `--mutate` it reports `FAILED: 1902 of 2099660` and exits 1:
  * [PH] radius `s(e+1)`: 501;
  * [EXP] certificate with max instead of the sum and no fallback term: 193;
  * [EX] Lemma EX without `e^{1/4}` and `(1+eta)^{n_2/2}`: 741;
  * [RC] Lemma RC without `sqrt(1+eta)` and with `e^{M/2} -> 1`: 359;
  * [F1] Proposition F1 with `3L` for `4L`: 108.

## Repairs

* **R-FPL-1.** Corollary M-ELL: abort threshold `2 n_2 mu_pair <= 8 c_g n_2 L`, not `4 c_g n_2 L`.
* **R-FPL-2.** §6 table: the block lengths exceed `l <= log_4(B^3)` at `B = h`. Either widen `Gamma` (for example `l <= min(L, 2 log2 B + log2 L)`; keys stay `O(1/c0)` words) or report the in-grid values. In-grid, the de Bruijn row is 19.6, not 12.9.
* **R-FPL-3.** §5 and the ledger: state that the answer to Q\* is conditional on ELL-cheapness, that it is proved for no residual pair, and that one-`C` is the only proved cheap family.
* **R-FPL-4.** §7: "fails exactly when" becomes a [judgement]; Proposition SC is sufficient only.
* **R-FPL-5.** The remark after Lemma LOC: `rho` is sufficient, not necessary. Typical reads need radius about `1.06 ln B`. Write "`Theta(log B)`".
* **R-FPL-6.** Theorem ELL(4) and (Q4): spell out the fixed-point table, truncation and directed rounding of the certificate (tails as sums of pmf entries); keys use `O(1/c0)` words with `3 log2 B + log2 L` bits.
* **R-FPL-7.** §8: [F]'s 200-read Monte Carlo cannot certify the formula (8 of 57 rows have mean above `tau`). The exact check is in the audit checker [EXP]. The dictionary construction is untested by the note's verifier; it is covered by the audit's [EQ] and [EXP].
* **R-FPL-8.** §7 cell restriction: the identity and the negative-drift example are proved; "needs the cell masses" is a judgement.
* **R-FPL-9.** Proposition F1: name the grid point (`l = 1, e = 1, R_cl = 1`; `tau <= 6L + 1`; gate `4L(L+1) <= B^3`; tail 0 once `L >= Delta_T + 1`) so that one-`C` ELL-cheapness is proved.
* **R-FPL-10.** Plain-words summary: "half of the best possible exponent" becomes "half (three quarters) of `D_B`, the exponent of the exact likelihood contest"; optional citation precision in the status line.

## Overall verdict

**PASS with repairs R-FPL-1..R-FPL-10.** The following are correct:

* Lemmas EX, RC, LOC and PH, and Corollaries EX and AN;
* Theorem ELL (exactness for every read, the deterministic cap, the expected-cost certificate, confirmed by exact enumeration);
* Corollary M-ELL (TV control of the cost under the truth's reads, the abort within the `0.96 delta` budget, worst-case `O(k^2 nL)`);
* Propositions SC, F1 and CL, and the cell-restriction identity.

Lemma S does give `D_B >= D_lb` for every candidate pair of any lengths, so the single tolerance `eta = (49/225)B^{-4}` serves every pair.

The real defects are these. There is one arithmetic slip, harmless (R-FPL-1). The §6 table uses block lengths outside the note's own grid; in-grid the de Bruijn certificate rises from 12.9 to 19.6 (R-FPL-2). The verifier's Monte Carlo cost check is too weak to support the formula on its own (R-FPL-7). And some statements are over-strong (R-FPL-3, -4, -5, -8, -10).

The new menu item resolves near-twin pairs whose two words are ELL-cheap, but no residual pair is shown to be ELL-cheap. Question Q\* and milestone 2 remain open.

## Ledger

**Question.** Are the claims of fast-pair-likelihood-506.md correct? These are:
* the accuracy lemmas EX/RC;
* localization (LOC/AN);
* the block-filter likelihood (Theorem ELL: exactness, cap, certificate, preprocessing);
* the menu item (Corollary M-ELL: cost under the truth, abort, budget);
* Propositions SC, F1 and CL, and the cell-restriction remark;
* the table.

Are the verifier's checks real?

**Result.** PASS with repairs R-FPL-1..10. No error was found in any [proved] claim. The table's parameters lie outside the §5 grid (in-grid values: random 2.36–2.49, one-`C` 4.18, cluster 8.33, de Bruijn 19.62). The verifier's [F] is statistically weak; the certificate is now confirmed by exact enumeration. Q\* is open in general, and no residual pair is shown to be ELL-cheap.

**Epistemic class.**
* Audit of proofs, re-derived by hand.
* Exact finite checks: integer read laws over all `4^L` reads; `Fraction` certificates and exact expected costs; multinomial failure probabilities.
* Rigorous constants: `Fraction` and 60-digit `Decimal`, with Taylor brackets.
* Numerical: [MC], `--grid`, `--scale`.
* Judgement: R-FPL-2's suggested grid, R-FPL-5's typical radius.

**Evidence.**
* The note's verifier: `OK: 81030`; `--mutate` 2929 failures, exit 1; `--scale` reproduced.
* The audit checker [verify_506_fast_pair_likelihood_audit.py](verify_506_fast_pair_likelihood_audit.py) (sha256 `32699336d120778c8a1d3d26844985ca591c7f656612fed10c3db9ff9f85e2d3`): `OK: 2095280 audit checks passed`.
  * [EXP]: max exact `E ops/tau = 1.0000`.
  * [EX]: max failure/bound 0.80.
  * [RC]: bracket ratio 0.9998.
  * [LOC]: 0.29.
  * [PH]: 567 misses at `s(e+1)`, none within `R_cert`.
  * `--mutate`: 1902 failures in five sections, exit 1.
  * `--grid`: the in-grid table.

**Failed approaches (audit).**
* Validating the certificate by Monte Carlo at `L = 16`: the fallback cost makes the spread too heavy (standard error about 0.2 L), so exact enumeration at `L = 6, 7` was used instead.
* A mutation of Proposition CL's lower bound: the bound is loose by a factor of 7–30 at toy sizes, so no meaningful stronger variant failed, and that mutation was dropped.
* A mutation of Lemma EX dropping only the `(1+eta)` factor: the `e^{1/4}` slack absorbed it, so the mutation drops both.

**Recommended next packet.**
1. Apply R-FPL-1..10 in place. For R-FPL-2, widen `Gamma` and rerun `--scale` within the grid.
2. Work on the note's next steps (b) and (d): cheap rejection of colliding clusters by centre-to-centre difference lists, and a structure statement for residual near-twins bounding their local mass and block collisions. Without (d), no residual pair is known to benefit from ELL.
3. Prove or refute ELL-cheapness for the spread-gain staircase built from random units, with an explicit member of `C_506(L)`.

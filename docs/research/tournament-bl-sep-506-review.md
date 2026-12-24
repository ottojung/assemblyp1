# Independent audit: tournament-bl-sep-506.md (fast contests at `B = L`, #506 milestone 2, exactly `epsilon = 1/20`)

**Date:** 2026-12-23
**Audit target:** [tournament-bl-sep-506.md](tournament-bl-sep-506.md) and [verify_506_tournament_bl_sep.py](verify_506_tournament_bl_sep.py) at `dc676cbf` (branch `research/506-s51-toursep-20261223`).
**Context read:** [tournament-composition-506.md](tournament-composition-506.md) (Theorem TC, Lemma 1, `TOUR_B`, after repairs R-TC-1..8), [tournament-composition-506-review.md](tournament-composition-506-review.md), [m2-plugin-506.md](m2-plugin-506.md) (Lemmas 1–2), `X5(3)` as recorded in [composition3-promise-506.md](composition3-promise-506.md) §X5 and [b-gt-l-map-506.md](b-gt-l-map-506.md) (`10^-8 L(t + ln L) <= N*(L,L,delta) <= 15000 L(t + ln L)`, `t = log2(1/delta)`, PROVED-AUDITED, E07).
**Model:** `h = L`. Each read is `rot_phi(S)` with `phi` uniform, and each base is substituted independently with probability `1/20` (`1/60` to each other base).
**Auditor:** a fresh, independent session with no shared working state; it read the repository from a clean clone and wrote the checker [verify_506_tournament_bl_sep_audit.py](verify_506_tournament_bl_sep_audit.py) with no shared code. Committed by the coordinating session. The repairs below were applied in place to the target note after this review.

## Method

I re-derived every inequality from the model rather than from the note's wording:

- the means and the two Hoeffding steps of V1, the union bound and the tie conventions in both directions;
- the decomposition of the mismatch difference in V2, and its moment-generating function in `Q(sqrt 57)`;
- the choice of `lambda` and the triangle inequality, in both orientations;
- the exact numerical margins (`f + 1/8 < 0.41` is equivalent to `57 < 7.55^2`);
- the Hoeffding step of Lemma C.

I then tried to break Theorem SEP-TOUR. I checked the output rule under elimination; the read allocation and the read count `m_1` against Theorem TC's threshold; the union bound; whether the speed claim is worst-case or holds only with high probability; the `O(nL)` bookkeeping through `X5(3)`; and whether the hypotheses can hold at all for small `L`.

I re-ran the note's verifier and read its code against §5. I wrote an independent standard-library script. It computes the exact per-read vote error, with integer weights, for every pair of rotation classes at `L = 3, 4` and a fixed sample at `L = 5, 6`: 8424 ordered pairs. It compares these errors with the intermediate bounds of the V1 and V2 proofs, which hold without the threshold hypotheses. It also runs a seeded Monte Carlo at `L = 64`, where those hypotheses do hold. A mutation test showed the checks can fail: shrinking `f` by a factor of 3 in the V2 bound produced 7298 failures.

## Item verdicts

### 1. Lemma V1 (far pairs): PASS

- **Truth `g`.** `mm(Y, rot_phi g)` is a sum of `L` independent indicators of mean `1/20`, and `min_theta mm(Y, rot_theta g) <= mm(Y, rot_phi g)`. So `Pr[min > L/20 + x] <= exp(-2x^2/L)`.
- **Mean for rotations of `g'`.** At a position where `rot_theta g'` and `rot_phi g` differ, the read mismatches `g'` unless it shows `g'`'s base (probability `1/60`), so the mismatch probability is `59/60`; elsewhere it is `1/20`. The mean is `L/20 + a e_theta >= L/20 + a d`, `a = 14/15`. The lower-tail Hoeffding bound and the union over the `L` rotations are correct.
- **Ties.** Under `g` the vote errs only if `min_g > min_g'`, inside `{min_g > c} ∪ {min_g' < c}` with `c = L/20 + ad/2`. Under `g'` it errs iff `min_g <= min_g'`, inside `{min_g' >= c} ∪ {min_g <= c}`. The Hoeffding bounds are non-strict, so both tie conventions are covered; `d(g, g') = d(g', g)`, so swapping roles is legitimate.
- **Constants.** `a^2/2 = 98/225 = 0.43555... >= 0.4355`.
- **Threshold.** `(L+1) exp(-0.4355 d^2/L) <= 1/4` iff `d^2 >= L ln(4L+4)/0.4355`, exactly the definition of `d_1(L)`.
- **Remark.** `d_1(L) <= L` first holds at `L = 9`, so V1 is vacuous but true for `L <= 8`.
- **Exact check.** The exact vote errors never exceed `(L+1) exp(-a^2 d^2/(2L))`; the bound is below 1 for 322 of the pairs.

### 2. Lemma V2 (one separated word, close pair): PASS with repair R-TS-5 (wording only)

- **Decomposition.** Under `g`, `mm(Y, rot_theta g') - mm(Y, rot_phi g) = sum over E_theta of X_j`, with `X_j = +1` w.p. `19/20`, `-1` w.p. `1/60`, `0` w.p. `1/30`, independent across positions. Checked exactly against the `e_theta`-fold convolution for `L <= 4`.
- **Chernoff step.** `E[exp(-lambda X)] = (sqrt57 + 1)/30 = f` at `e^{2 lambda} = 57`, the optimal choice; `Pr[sum <= 0] <= f^{e_theta}`. Checked exactly for `e <= 60` with a rational lower bound for `f`.
- **Reduction to one rotation of `g`.** Comparing only with `rot_phi g` enlarges the error event, so bounding `Pr[exists theta : sum <= 0]` is valid and covers ties either way.
- **Triangle inequality.** `e_theta >= D_g(theta - theta*) - d >= tau - d` for `theta != theta*`, also when several `theta` attain `d`.
- **Union bound.** `f^d + (L-1) f^{tau - d} <= f + 1/8`, using `d >= 1`, `ln(1/f) = 1.25528... >= 1.255` (checked with a Taylor upper bound on `e^1.255`) and `tau - d >= ln(8L)/1.255`.
- **Final bound.** `f + 1/8 < 0.41` iff `57 < 57.0025`: true, margin about `5.5 x 10^-6`.
- **Truth `g'`.** The same argument gives `e'_theta >= D_g(theta - theta') - d`; only `g`'s separation is used. The other triangle inequality `e >= D_{g'} - d` also holds, so either word's separation works under either hypothesis.
- **Exact check.** The exact vote errors never exceed `sum_theta f^{e_theta}`, which is below 1 on 8398 of the 8424 pairs.
- **R-TS-5.** Corollary V applies V2 when *either* word is separated; the note should say in one sentence why renaming is legitimate.

### 3. Corollary V and Lemma C: PASS with repair R-TS-3 (wording only)

- **Corollary V.** If `d < d_1` and `tau >= tau_0`, then `tau - d >= tau_0 - d_1 + 1 > ceil(ln(8L)/1.255)`, so V2 applies; otherwise V1 gives `1/4 < 0.41`.
- **Lemma C.** Votes are functions of single independent reads, correct with probability at least `0.59`; Hoeffding gives `exp(-2 (0.09)^2 m)`. Checked exactly against `Pr[Bin(m, 59/100) <= m/2]` for `m <= 400`.
- **R-TS-3.** Item 1 calls `delta/(4k)` "the same bound Lemma 1 gives"; Lemma 1 gives `2 delta'' = delta/(2k)`. The union bound still holds; it should read "no larger than".

### 4. Theorem SEP-TOUR: PASS with repairs R-TS-1, R-TS-2, R-TS-3, R-TS-4

What is correct:

- The SEP status of a pair depends only on the first half of the reads.
- Under truth `S`, each contest `(S, g)` is lost with probability at most `delta/(4k)` if SEP (Lemma C) and at most `delta/(2k)` if not (Lemma 1, exact sign). These are fixed events once the first half is fixed, so the union over the `k - 1` pairs involving `S` gives at least `1 - delta/2` with no independence needed.
- If `S` is `tau_0`-separated, every contest against `S` is SEP and lost by the other candidate on the good event, so only `S` survives the SEP phase and no non-SEP contest runs.
- The SEP check costs `O(L^2)` per pair and each vote `O(L^2)` per read.
- The use of `X5(3)` is right in substance: `m_1 = O(t)` for `k <= 16`, `t >= 3`, so `k^2 m_1 L^2 = O(t L^2) = O(L N*) = O(nL)` at `n >= C N*`; the `ln L` term is not needed, and `C` must absorb the `10^8`.

What is missing or overstated:

- **R-TS-1 (output rule).** Keeping `TOUR_L`'s step 4 together with elimination can miss the truth. Example, `k = 3`: `(S, g)` non-SEP; `(g, h)` SEP and `h` beats `g`; `(S, h)` SEP and `S` beats `h`. Then `g` is dropped, `S`–`g` is never run, and `S` has no recorded win over `g`. Repair: one oriented SEP contest per unordered pair; survivors are the candidates that win every SEP contest they play; exact non-SEP contests among survivors only; output the survivor that wins all of them, otherwise `A^L`. The checker verifies this rule exhaustively for `k <= 4`.
- **R-TS-2 (which reads, and how many).** Say that all SEP contests reuse the first `m_1` reads of the second half, and that non-SEP contests use all `n_2` second-half reads (Lemma 1 needs `n_2 >= N*(B, L, delta'')`). Theorem TC's threshold does not guarantee `n_2 >= m_1`: its tournament term `729 N*` can be about `7 x 10^-6 L(t + ln L)`, and nothing bounds the `c_q` from below. Repair: add `2.6 x 10^10 N*(L, L, delta)` to the maximum, justified by `m_1 <= 129 t` (`k <= 16`, `t >= 3`) and `N* >= 10^-8 L(t + ln L)`. Multiply by `k(k-1)/2 <= 120` for disjoint reads. `C < 3 x 10^14` is unchanged, since `9 c_q N*` with `c_q <= 1.4 x 10^13` dominates.
- **R-TS-3 (proof of item 2).** The good event must include the first-half event `E` (some branch outputs a rotation of `S`, so `S in G`) to get `1 - delta`.
- **R-TS-4 (speed is a high-probability claim; small-`n` guard).** Item 2 holds with probability at least `1 - delta` and at `n >= C N*`, not in the worst case. The summary and Ledger must say so. Add the guard "if `n < 2 m_1 L`, output `A^L`": correctness is kept under R-TS-2's term since `2 m_1 L <= 258 t L <= 2.6 x 10^10 N*`, and the SEP phase becomes worst-case `O(k^2 nL)`. For `L <= 30` no `tau_0`-separated word exists (averaging bound), so item 2 is vacuous there, and not needed at bounded `L`.

### 5. Section 4 (open remainder, overclaims): PASS with repair R-TS-6

- No leaf label is changed, milestone 2 is not claimed, the note is labelled "not audited", and the generator remark is marked [judgement].
- The open remainder is stated correctly: the complement of SEP is exactly "neither word `tau_0`-separated **and** `d < d_1`".
- **R-TS-6.** Reword "some shift moves each by fewer than `tau_0` positions" as "each word differs from some non-trivial shift of itself in fewer than `tau_0` positions". The claimed worst-case `O(nL)` `B = L` slice also needs the R-TS-4 guard and a near-periodic test that is worst-case `O(nL)` per pair, with R-TC-6's two-sided guarantee.
- The Monte Carlo row for a periodic non-SEP pair (votes still about 92% correct) shows that SEP is a limitation of the proof, not shown necessary for the vote. Informational only.

### 6. Verifier: PASS with repair R-TS-7

- `python3 -I docs/research/verify_506_tournament_bl_sep.py` prints `OK: 196747 checks passed`.
- `[A]` real checks (`ln(1/f) >= 1.255` in floating point, margin `2.8 x 10^-4`); `[B]` exact, non-vacuous Chernoff check for `e <= 40`; `[C]` thresholds in floating point (mostly a rounding check, since `d_1` is defined by the inequality); `[D]` the triangle inequality, true by construction but a genuine orientation check.
- **R-TS-7.** §5 says `[D]` covers "all words with `L <= 8`"; the code covers `L = 2..6`, all pairs only for `L <= 4`, every 7th class at `L = 5, 6`. §5 says the SEP test is "computed as defined"; no SEP test is implemented. `d(g, g')` is used only to check `d >= 1`. No vote error or Lemma C is tested. Fix the description or add the checks; the audit checker supplies them.
- **Independent checker.** `python3 -I verify_506_tournament_bl_sep_audit.py` prints `OK: 83563 audit checks passed (8424 exact vote pairs; V1 bound < 1 on 322, V2 bound < 1 on 8398; d_1 <= L first at L=9; tau_0-separated words possible only from L=31)`.
- **Monte Carlo** at `L = 64`, 3000 reads per hypothesis, seed `20261223` (`d_1 = 29`, `tau_0 = 34`, truth a random `tau_0`-separated word). Error rate under `g`, then under `g'`:

  | Pair | Under `g` | Under `g'` |
  |---|---|---|
  | close, `d = 1` | 0.0180 | 0.0493 |
  | close, `d = 4` | 0.0000 | 0.0027 |
  | close, `d = 12` | 0.0000 | 0.0000 |
  | far, `d = 37` | 0.0000 | 0.0000 |
  | non-SEP periodic pair (separations 4 and 2, `d = 1`), informational | 0.0213 | 0.0840 |

  At `d = 1` the exact values are `1/60` and `1/20`. Rows are checked against `0.41 + 0.1` and `0.25 + 0.1`; a false alarm has probability below `10^-26`.

## Repairs

- **R-TS-1 (output rule).** One oriented SEP contest per unordered pair; survivors win all their SEP contests; exact non-SEP contests among survivors only; output the survivor that wins all of them, otherwise `A^L`. Cite the `k = 3` example.
- **R-TS-2 (read allocation and read count).** SEP contests reuse the first `m_1` second-half reads; non-SEP contests use all `n_2`. Add `2.6 x 10^10 N*(L, L, delta)` to Theorem TC's maximum (via `m_1 <= 129 t` and `X5(3)`); times `k(k-1)/2` for disjoint reads. `C < 3 x 10^14` unchanged.
- **R-TS-3 (wording).** "`delta/(4k)`, no larger than Lemma 1's `delta/(2k)`"; intersect with `E` in the proof of item 2.
- **R-TS-4 (speed scope).** "With probability at least `1 - delta`, at `n >= C N*`" in item 2, the summary and the Ledger; guard "if `n < 2 m_1 L`, output `A^L`"; item 2 vacuous for `L <= 30`.
- **R-TS-5 (Corollary V).** V2's bounds do not depend on the tie rule (and `e >= D_{g'} - d` also holds), so either word's separation suffices.
- **R-TS-6 (§4).** Reword the near-periodic description; add the guard and the per-pair worst-case cost to the conditions for a worst-case `O(nL)` slice.
- **R-TS-7 (§5).** Correct the verifier description, or extend the verifier.

## Overall verdict

**PASS with repairs R-TS-1..R-TS-7.**

- Lemmas V1, V2 and C and Corollary V are correct as stated, with both tie conventions and the exact constants. The `0.41` margin is real but only about `5.5 x 10^-6` wide.
- Theorem SEP-TOUR is correct after R-TS-1 and R-TS-2. As written, its output rule combined with elimination can fail to output the truth, and `m_1` is not covered by Theorem TC's literal threshold. Both are fixed with tools already in the record; `C < 3 x 10^14` is unchanged.
- The speed claim holds only with high probability, and only at `n >= C N*` (R-TS-4).
- Section 4 overclaims nothing.

## Ledger

**Question.** At `B = L` and exactly `epsilon = 1/20`, does the per-read rotation-minimum vote decide every SEP contest with a constant margin? Does the elimination-order tournament keep Theorem TC's guarantee for every truth, and run in `O(nL)` when the truth is `tau_0`-separated?

**Result.** Vote margin: yes (every vote error below 0.41 on SEP pairs; a majority of `m_1` votes errs with probability at most `delta/(4k)`). Guarantee for every truth: yes after R-TS-1 and R-TS-2. `O(nL)` for separated truths: yes with probability at least `1 - delta` at `n >= C N*`, and worst-case for the SEP phase with the R-TS-4 guard. Open: contests between two near-periodic words that are close to each other.

**Epistemic class.** Audit of a research note. The mathematics is re-derived; nothing is Lean-checked. Finite checks are exact (rational and integer weights), apart from floating-point threshold checks with stated margins and a seeded Monte Carlo at `L = 64`. `X5(3)` and Theorem TC are imported at their audited scopes.

**Evidence.** The re-derivations in items 1–5; the target verifier (`OK: 196747`); the independent checker (`OK: 83563`); a mutation test (shrinking `f` by 3 gives 7298 failures).

**Failed approaches** (attempts to break the note that did not succeed): breaking V1's tie handling; making V2 depend on `g'`'s separation or the tie rule; finding `theta != theta*` violating `e_theta >= tau - d`; pushing `f + 1/8` over `0.41`; finding dependence between contests that breaks the union bound. Keeping `TOUR_L`'s literal step 4 under elimination was refuted (R-TS-1).

**Recommended next packet.** (1) Apply R-TS-1..R-TS-7 in the note (done in place). (2) The near-periodic close-pair contest of §4, under the guarantee R-TC-6 pins down. (3) Check that the separated generator of [separated-alignment-506.md](separated-alignment-506.md) §1 is raw-complete at threshold `tau_0(L)` and read count `O(N*)`.

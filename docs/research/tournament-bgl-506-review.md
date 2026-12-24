# Independent audit: tournament-bgl-506.md (the tournament for `B > L`, #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `tournament-bgl-506.md` and `verify_506_tournament_bgl.py` before repairs (local, not pushed).
**Context read:** [tournament-composition-506.md](tournament-composition-506.md) (Theorem TC, Lemmas 1–2, `TOUR_B`, §4.4) and its review; [m2-plugin-506.md](m2-plugin-506.md) Lemma 2; [composition3-promise-506.md](composition3-promise-506.md) §X5; [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7; [full-read-length-guard-506.md](full-read-length-guard-506.md) Lemma 2.1; [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) Theorem (for the §4 judgement).
**Auditor:** a fresh, independent session from a clean read-only clone; the checker [verify_506_tournament_bgl_audit.py](verify_506_tournament_bgl_audit.py) shares no code with the note's verifier. Committed by the coordinating session, which applied the repairs in place afterwards.

## Method

Every inequality in §§2–4 was re-derived by hand. The note's verifier was run (`OK: 86134 checks`) and its §6 counts reproduced (18432 cases with 2024 non-singleton; 1755 tournament cases; 18 words in [D]). Mutation probes of the note's verifier: `need = 1` makes [B] fail 1284 times; the Chernoff bound divided by 1.3 makes [D] fail 13 times; the Markov bound divided by 1.3 makes [D] fail 14 times; but replacing `P` by `G`, deleting the cheap phase, or changing the tie-break all still pass [E].

The independent checker (standard library, `python3 -I`, about 23 s) has parts:
* **[M]** every primitive word of length up to 8 and every `2 <= L <= h` (75552 cases, 9962 not singleton-fibre): an exact integer (Bareiss) BEST count checked against `sum over the fibre of prod m_x!/sigma(w)` for all words, an own CRT test with the note's stopping rule, and `0 <= Delta < 4^h h!`, all against brute-force fibres; it also shows that non-primitive words need the primitivity step;
* **[P]** the exact product of the primes up to `X` against `4^h h!` for `h <= 1200`; the `X` and prime-count bounds for every `h <= 20000`; Rosser–Schoenfeld (3.16) and (3.6) at their worst points up to `2 x 10^6`; the floor-sum identity;
* **[L]** an `L = 3` tiny model with a different word set: `E e^{Lambda(g,S)} = 1`, `E e^{-Lambda/2} = BC^m`, the Markov and Chernoff tails for `m <= 3`, `D_B <= KL/2`, and the §7 one-`C` KL bound for `L = 2, 3`, `B <= 9`;
* **[R]** Lemma R's rounding against a 60-digit reference: `Lambda^` within 1 of `Lambda` and exactly antisymmetric;
* **[T]** an own implementation of the `TOUR2_B` output rule on 60000 random instances with real-valued `Lambda` and `+-1` rounding errors (antisymmetric and not), checking the phase that returns the answer;
* **[K]** the constants on a fine real grid of `t`.

Mutations of the checker are caught (`need = 1`: 7278 failures; Chernoff divided by 1.3: 1; coarser rounding: 3; cheap phase deleted: 13690). Output: `OK: 1367447 independent audit checks passed`.

## Item verdicts

### 1. Lemma M: PASS with repair R-BG-1

* The bound `0 <= Delta < 4^h h!` is right (`ec <= |fibre| prod m_x! <= 4^h h!`, `prod m_x! >= 1`), and `Delta = 0` iff the fibre is one rotation class, for primitive `g`.
* The stopping rule is right: the prime product is at least `2^{need}` and `4^h h! <= 2^{2h + h ceil(log2 h)} < 2^{need}`; the CRT step is correct. `(h-1).bit_length() = ceil(log2 h)` for `h >= 2`.
* The Rosser–Schoenfeld citations are accurate ((3.16) `theta(x) > x(1 - 1/ln x)` for `x >= 41`; (3.6) `pi(x) < 1.25506 x/ln x` for `x > 1`); they give `sum floor(log2 p) >= 0.38 x` for `x >= 41`, so `X = O(h log h)`; numerically the largest `X/(h log2 h + 2h)` for `h <= 20000` is 2.98. Cost `O(h^4)` is correct.
* **R-BG-1.** The word-size sentence assumed at least `log2(nL)` bits per word; the model gives `c0 log2(nL+2)`. Under the guard `X^2 <= poly(nL)`, so residues use `O(1/c0)` words and `K_M` depends on `c0`. Evaluate the guard by bit-length comparison.

### 2. Lemma R: PASS with repairs R-BG-2, R-BG-3

* The error budget is right: per read the error in `ln q_g` is at most `3/(8m)` for `L >= 2`, the log-ratio error at most `3/(4m)`, total at most 1; `O(1)` words suffice since `m <= n` and `|g| <= B <= (nL)^{1/4}` under the guard.
* **R-BG-2 (real gap).** A logarithm to `b = Theta(log(nL))` bits is not a word-RAM primitive; charging `O(1)` per logarithm is unjustified, and for `n >= 2^{Theta(BL)}` the extra `O(k m' log(nL))` is not `O(nL)`. Repair: precompute a table of `ln(1 + a 2^{-s})`, `a < 2^s`, `s = ceil((1/2) log2(nL))` (`o(nL)` entries, `O(b)` each), then `O(b/s) = O(1)` range-reduction steps plus `O(1)` series terms per logarithm.
* **R-BG-3.** State that `Lambda^(g,g') := sum_r (l^_g(Y_r) - l^_{g'}(Y_r))` with a deterministic `l^`, which makes it exactly antisymmetric (alternatively uniqueness of a strong winner follows from `eta > 1`).

### 3. The likelihood facts and their uses: PASS with repairs R-BG-4, R-BG-5

* Markov (`E_S e^{Lambda(g,S)} = 1`) and Bhattacharyya–Chernoff (`E_S e^{-Lambda(S,g)/2} = BC^m`) are exact.
* E2: `(k-1) e delta'' <= delta/8`. E3: Lemma 1 with `delta''' = delta/(8k) <= 1/64`, total `<= delta/4`; `delta''' >= delta/2^7`, seven halvings legal. `n_2 >= n/2` (the note's `n/2 - 1` is lossy but harmless). The data-dependent set `P` does not affect correctness (E3 is about every member of the fixed `G`). Budget: item 1 uses `7 delta/8`; item 2 needs only `E` and E4.
* E4: `1.5 eta + 0.5 <= 4.52 t` holds for real `t >= 3`, `k <= 16` (worst case 12.40 <= 13.56 at `t = 3`, `k = 16`). The `m'` step needs `(C c_B/2) B^3 t/L >= 2`, and the left side is at least 108. `kappa = 18.08/(C c_B)` gives `m' D >= 4.52 t`; `kappa = 3.16 x 10^-9` at `C = 3 x 10^14`.
* **R-BG-4 (false sentence).** "both are dominated by the first-half term" is false at `K_M = 10^9`: the guard constant `16 K_M/(3 c_B) = 2.80 x 10^14` exceeds the first-half term `2.52 x 10^14`. The conclusion `C < 3 x 10^14` (for `K_M <= 10^9`) still holds; domination holds only for `K_M <= 9.0 x 10^8`; `K_M` is unquantified.
* **R-BG-5.** Write "`3^7` in place of `3^{2 + ceil(log2 k)} = 3^6` inside TC's maximum" (the note mixed normalizations) and use `n_2 >= n/2`.

### 4. `TOUR2_B` and Theorem TOUR2: PASS with repairs R-BG-2, R-BG-3, R-BG-6

* Item 1 holds on `E ∩ E2 ∩ E3`; item 2 on `E ∩ E4`; item 3's cost `O(k m' B L + k^2 m') = O(k^2 nL)` holds after R-BG-2, plus `O(k^2 B)` for one representative per rotation class and the branch calls.
* Worst-case claims are scoped correctly; the exact phase stays polynomial.
* **R-BG-6.** Summary wording: "rounded (`+-1`) likelihood", and "settles every contest involving the truth unless the truth has a near-twin".

### 5. Section 4: example PASS; judgement PASS with repairs R-BG-7, R-BG-9

* `A^{B-2}C` and `A^{B-1}C` are primitive with singleton fibres; `D_B <= KL/2` by monotonicity of Rényi divergences; the quoted §7 bound is correct (actual `D_B B^4/L` lies in `[1.32, 2.24]` for small `B`, against a bound of about 1516). By the bound the pair is a provable near-twin only for `B >= 4.79 x 10^11` at `C = 3 x 10^14` (actual `D_B` suggests about `B > 6 x 10^8`); this constant should be stated.
* **R-BG-7 (overclaim).** "within a factor `B` of the hardest pairs of the whole class" is not established (the hardest pairs are unknown; `X5(5)`/(US) open); the factor is about `kappa B/1516` relative to the `X5(2)` pair. Also `O(1/B^{3/2})` should be `O(sqrt(L)/B^{3/2})`.
* **R-BG-9 (optional upgrade).** From nstar6's Theorem ingredients (collapse lemma, support lemma, valid for any `h >= L`) and the Bhattacharyya step of length-guard Lemma 2.1, `D_B >= (98/225)/h^2 >= (98/225)/B^2` for same-length competitors, so they are never near-twins; record it after checking nstar6's hypotheses for `h > 2L`.

### 6. Overclaims: PASS with repairs R-BG-6, R-BG-7

Milestone 2 not claimed, no labels changed. Fix the summary wording (R-BG-6, R-BG-7); Lemma R becomes "proved after R-BG-2".

### 7. Verifier: PASS with repair R-BG-8

* Counts and claimed mutations reproduce; [B] and [D] are not vacuous.
* **R-BG-8.** [E] proves nothing beyond E2 ∧ E3 (deleting phase 1, replacing `P` by `G`, or changing the tie-break still pass), and its E4 branch only checks uniqueness; make [E] return the phase and test that phase 1 returns the truth on E4. [C] is sampled (`h < 2000`, then every 97th) while §6 says all `h`; run all `h` or say "sampled". Align [A]'s `m'` check with the text. Lemma R, §4 and `K_M` are not checked by the note's verifier.

## Repairs

* **R-BG-1.** Lemma M word size: `c0 log2(nL+2)`-bit words, residues in `O(1/c0)` words, `K_M` depends on `c0`; guard by bit lengths.
* **R-BG-2.** Lemma R: table-based logarithms with `o(nL)` preprocessing and `O(1)` steps per logarithm; restate the cost.
* **R-BG-3.** Define `Lambda^` as a difference of deterministic per-read values (exact antisymmetry).
* **R-BG-4.** Delete "both are dominated"; state the guard term `2.80 x 10^14` at `K_M = 10^9`, `C < 3 x 10^14` still; `K_M` unquantified.
* **R-BG-5.** `3^7` in place of `3^6` inside TC's maximum; `n_2 >= n/2`.
* **R-BG-6.** Summary wording.
* **R-BG-7.** §4 judgement and summary: no "factor `B` of the hardest pairs"; explicit `B >= 4.8 x 10^11`; `O(sqrt(L)/B^{3/2})`.
* **R-BG-8.** Verifier [E], [C], [A].
* **R-BG-9 (optional).** Same-length competitors are never near-twins (after checking nstar6 for `h > 2L`).
* **R-BG-10.** Labels: Lemma R and Theorem TOUR2 items 2–3 "proved after R-BG-2"; note that `K_M` is unquantified.

## Overall verdict

**PASS with repairs R-BG-1..R-BG-10.** Lemma M, the probability argument of Theorem TOUR2 (items 1–2), the `delta` budget, `kappa` and the near-twin example are correct. One sentence about constants is false (R-BG-4), but the conclusion `C < 3 x 10^14` survives. Lemma R's `O(1)`-per-logarithm cost is a real gap, repairable with table-based logarithms (R-BG-2). The "factor `B` of the hardest pairs" phrase is an overclaim (R-BG-7). Verifier part [E] did not test what §6 said (R-BG-8).

## Ledger

**Question.** Are Lemma M, Lemma R, Theorem TOUR2 and §4 of tournament-bgl-506.md correct as stated, and are the verifier's checks real?

**Result.** PASS with repairs. Membership is `O(k B^4) <= nL` under the promise and the guard. The cheap/exact tournament is correct for every truth and runs in `O(nL)` with probability at least `1 - delta` for truths without a near-twin, after R-BG-2. Same-length pairs are very likely never near-twins (R-BG-9).

**Epistemic class.** Audit of proofs (re-derived by hand); exact finite checks (membership up to length 8, tiny-model likelihood facts); numeric checks (prime estimates up to `2 x 10^6`, constants on real grids); randomized checks (output rule, rounding); judgement (R-BG-9 transfer, size of the near-twin threshold).

**Evidence.** The re-derivations above; the note's verifier with counts and mutations; the independent checker (`OK: 1367447`).

**Failed approaches** (attacks that did not succeed): a counterexample to the CRT test or the `Delta` bound up to length 8; a `delta`-budget or `eta`-threshold failure for real `t >= 3`, `k <= 16`; an output-rule failure with non-antisymmetric rounding at `eta > 1`. Capping `m'` to fix the logarithm cost fails when `t >> 2^{BL}`; the table is needed.

**Recommended next packet.** (1) Apply R-BG-1..R-BG-8 (done in place) and check R-BG-9's transfer for `h > 2L`. (2) Cross-length near-twins: pairs of lengths `h != h'`, both at most `B`, with `D_B < kappa L/B^3`; the exact contest for them in `O(nL)`; whether the bounded-defect families of `X5(2)` are the only near-twins.

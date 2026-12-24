# Independent audit: medium-and-dominant-runs-506.md (the two-block existence test, Lemma TB; head flow, Lemma HF; Lemmas GI′, MK′ under (R6+); the length meter, Lemma LM with Proposition LM-cost; the two-branch proposer `XREP-RM` with Theorem RM, Propositions SC-RM, CONT′, DOM-COV, HI′; members `MED`, `MED3`, `DOM`, `DOM2`, `DOM4`; witnesses `SHADOW`, `SAMECTX`, `BAL`, `TWO`; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `medium-and-dominant-runs-506.md` (sha256 `95d6a425487e45bf63fbc3c26684c0cd5ff37f569a76de69de50f4746d5714a1`) and `verify_506_medium_and_dominant_runs.py` (sha256 `a6e59ecc2dff9e6242537d20a59f04c719716c4664a47f3f9db6e4af270933ac`), intended for `docs/research/`. The note was written against `8e35858c`. I read it against a read-only clone of `origin/optimal-noisy` at `100b4e4` (depth 80), which contains `8e35858c`. `periodic-run-counts-506.md` (`XREP-R`) is not yet in `docs/research/` there. I used the working copy `/home/user/w20/periodic-run-counts-506.md` and its audit `periodic-run-counts-506-review.md` (PASS with repairs R-PR-1..R-PR-5).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`; primitive circular truths with a singleton own-length `L`-spectrum fibre, unknown length `h >= L >= 2`; `n` iid uniform-start oriented reads of length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B, L, delta)`; worst-case word-RAM `O(nL)`).
**Audit checker:** `verify_506_medium_and_dominant_runs_audit.py` (standard library, `python3 -I`, no code shared with the target verifier). The only shared inputs are the seeded constructions of the nine `L = 1000` words: Python's `random.Random(seed)`, one `rng.choice("ACGT")` per letter, in the target verifier's draw order, because the note does not fix the order. Full run: `OK: 41 checks passed (7 blocks: U1 U2 U3 U4 U5 U6 U7)` in 4 min 20 s. `--mutate`: `MUTATION: 7/7 blocks caught`, exit 1. `--quick` runs in about 40 s.
**Target verifier rerun:**
* Copied next to the note, with a `repo` link to the clone: `OK: 60 checks passed (8 blocks: A B C D E F G L)`, exit 0, in about 5 min. Every printed value agrees with this audit: 571,305 TB cases; exact `Need` `5.775005 x 10^10` at `(404, 1, 30)`; ratio `1.08185` to `XREP-R`; `G(42) = 1.4684 x 10^10`; the meter constant `8.2527 x 10^8`; the member rows; `SHADOW` refused at "flow"; `BAL` and `TWO` refused by branch `m` and misread by branch `s`.
* `--mutate`: `MUTATION: 8/8 blocks caught`, exit 1.
* Copied alone, it fails only `[L]` ("note present").

## 0. Verdict

**PASS with repairs R-MD-1 (moderate) and R-MD-2..R-MD-5 (low).**

The mathematics is correct:

* Lemma TB holds exactly, including the "iff", monotonicity in `k`, and GAP ⇒ ISO.
* Lemma HF's real content holds at both thresholds: the head and the other tails of a breaking arrow are non-run windows.
* Lemmas GI′ and MK′ hold without GAP under (R6+).
* Lemma LM's identities, variance bound, both rounding margins and the Bernstein size hold, and the read cost fits in `c_RM N*`.
* Every class clause is a property of `S` and `L` alone. `H_RR ⊆ H_RMs` and `H_XR′ ⊆ H_RMs ∩ H_RMm`.
* The block failure is `10 * 2^-12`, and the vote gives `2^-u`.
* The five members and the four witnesses are exactly as stated.
* Theorem RM holds for correctness, failure probability and the read constant: exact maximum `5.775005 x 10^10 < 6 x 10^10`.

The moderate finding is inherited. `XREP-RM` is defined as `XREP-R` "with these changes". As written in `periodic-run-counts-506.md`, `XREP-R` has the unbounded relay cost that audit R-PR-1 found: a child of a run vertex has no array to inherit. `XREP-RM` records breaking arrows by the two-block test, and on an adversarial input all three tests of every run vertex can pass. So the same cost appears here. The note does not adopt the R-PR-1 memo. The memo must also be keyed by `k`-mer, because otherwise the relay count can reach `(L - k) + 2V`, outside the term it is charged to (R-MD-1).

How each focus point came out:

1. **Lemma TB and the brute force.**
   * *Independent sweep.* Match-length tables, not string search: every primitive binary word with `h <= 12` against every Lyndon `P` with `|P| <= 4`, every primitive ternary word with `h <= 7` against `|P| <= 2`, and 90 planted four-letter words with two or three stretches of one class. Every `3 <= L < h`, `1 <= k <= lambda - 1`, every phase and letter: 614,896 `(S, P, L, k)` cases and 3,256,176 `(phi, b)` pairs, with no mismatch.
   * Checked: `c(B_{phi,b}) - c(F_phi b) = sigma(phi, b)`; "exact for every `(phi, b)`" iff ISO; GAP ⇒ ISO; ISO monotone in `k`.
   * The old `(k+1)`-mer end pattern's excess equals the number of medium ends with that end phase and letter. It overcounts in 472,472 pairs, the two-block pattern only in the 160,485 shadowed ones.
   * There are 137,366 cases with a medium match and ISO, 30,276 of them with a long match too.
   * *A structural fact that the proof implies and the sweep confirms.* A shadowed medium match always has `r < lambda - k`. The `k`-block then lies wholly before the match's start break, so it belongs to a different stretch in the same frame. If `r >= lambda - k`, the block contains the start break letter and disagrees. This is the precise form of the note's "in step with another stretch of its kind exactly `lambda` letters before its end".
2. **Lemma HF: are all other in-arrows of `H` from non-run windows?** Yes.
   * `c(H) = sum_x c(xH)` holds for every string, so the formula itself is a tautology. The content is that every other tail `x P^inf[phi + 1, phi + lambda)` with `x != P[phi]` is non-run (mirror of ST(2)), and that `H` is non-run (ST(2)). I checked both at `tau = p_R(L)` and at `tau+ = floor((L - 1)/2)`: 31,701 `(class, phi, b)` triples, 1,622 of them with other in-arrows present.
   * Consequences:
     * Those arrows are out-arrows of discovered non-run vertices, so they are recorded with `eps′` estimates and counts in `[1, M]` by (R2).
     * The out-arrows of `H` all have the non-run tail `H`.
     * So `c(H)` and the subtrahend are sums of counts that Lemma FR returns exactly.
     * `H` is the head of exactly one breaking arrow: its `P`-periodic prefix of `lambda - 1 >= p` letters fixes the class (Fine–Wilf) and the phase.
   * The gcd argument holds: a common divisor of the non-run-tail counts divides `c(H)`, hence every breaking count, hence every non-cycle count, so (R5) or Lemma UNIT gives gcd 1.
3. **Lemma LM.**
   * *Moments.* The inverse channel is unbiased. The per-letter variances are `171/3136 = rho - 1` (true letter `b`) and `59/3136`. `E Z_b = f_b/h` exactly. `Var Z_b <= (rho - 1)/L′ + V_b` holds by total variance, and I checked it as an exact rational identity under the read law on 740 (word, letter) cases.
   * *Coordinator's scaling check.* The per-read letter share has variance about `1/L` (noise `(rho - 1)/L′`, plus the spatial term, which is at most `f_b^2/(hL)` in route A). The standard error over `n` reads is about `1/sqrt(nL)`.
     * Route A at worst `f_b = 1` needs `n L >~ (18(rho - 1) h^4 + 18 h^3) ln X`.
     * The note's `m_D` bounds this uniformly by `(36 rho H^4/L + 2(R + 1)H^2) * 0.6932 * 14`, which is `368.42 H^4/L` (the note's "about 369").
     * The slack comes from `rho/(rho - 1)` (needed only for route D at `delta = 1`), from `L′ >= (L + 1)/2`, and from `H < 2h`.
     * With `X5(2)`, `N* >= c_B B^4 t/L >= h^4 u/(52500 L)`. The meter adds `(2/3) 52500 * 16 * 4 * 36 rho * 0.6932 * 14 = 8.2527 x 10^8` to `Need`, plus `O(L/H^2)` (at most `6 x 10^4`).
   * *Independence.* The meter sample is a disjoint sub-sample. Its statistic (route, letter, `L′`) is a function of `S`, and on the other events the algorithm computes exactly that one. So the union bound needs no independence. My Monte Carlo check of `Var Z` on a `DOM`-like word agrees with the exact value to 2.3%.
   * *Route D.*
     * `delta_b = p F_b - n_b C` with `F_b`, `C` free of `w`. `S_b` from the non-cycle arrows equals `sum_s d_s^2`, because cycle windows have `d_s = 0`. Both identities were checked against the graph, and invariance under one more winding was checked too.
     * The condition `L′ V_b <= delta_b^2` is what makes `sigma^2 <= rho delta^2/L′`, so `2 sigma^2/e^2 <= 18 rho h^4/L′`. It is equivalent to `h >= h*_b`, and the maximiser `b*` of `delta^2/S_b` inherits it from any letter that has it.
     * The margin `4p/11` is exact at `p = h/4`. It needs `p <= h/4`, which fails at `tau+` (R-MD-2).
4. **Class clauses.**
   * (R1), (R2), (R3M) = ISO at `k_S(h)`, (R4) at `k_S(h)`, (R5), (R6+), (L*) (absent letter; `delta_b`, `V_b` with `L′ = p floor(L/p)`) and `C_506` are all functions of `S` and `L`.
   * Lemma MONO′ holds: `G_j(k)` counts positions whose `k`-mer is a factor of `P_j^inf`, which shrinks with `k`; ISO by TB(2); (R6+) at `k_S` serves every `k >= k_S`.
5. **Worst-case `O(nL)`.**
   * The meter is `4L` per read; the exact sums are `16VL`; the head flow is `O(V)`; the two-block tests are `3V((2k + 1) m_B + (2k + 3)^2)`.
   * The relay arrays, inherited from `XREP-R`, need R-PR-1's memo, keyed by `k`-mer (R-MD-1).
   * With the memo keyed by `k`-mer my oracle meets every counter on every run: fresh relays `<= (L - k) + V`, two-block tests `<= 3V`, reveal passes `<= V + 1`, vertices `<= 2H`.
6. **Union bounds.**
   * `XREP′`'s four events give `2^-9`.
   * (G_B): at most `3P <= 3h` fixed patterns, each failing with probability `2/(24576 H)`, so `<= 2^-12`.
   * (G_D): one statistic with `bitlen(8192) = 14`, so `<= 2^-13 <= 2^-12`.
   * Total `<= 10 * 2^-12`. The vote fails with probability `(40/4096)^{g/2} = 2^{-3.34 g} <= 2^{-1.67 u}`.
   * Adaptivity is handled: two-block tests are made only at true phase windows on the good events, and the meter letter is the one fixed by `S`.
7. **Members and witnesses** (my own analysis, including my own compacted-BEST test, validated against brute-force fibres on 5,743 cases).
   * Every table entry is reproduced: `h`, `k_S`, classes `(p, long, medium)`, `D′`, `Omega` (0.22, 0.25, 105.38, 89.41, 65.67), branch membership, and the reason for lying outside `H_RR`.
   * The largest run-window counts are 3992 (`DOM`) and 991 (`DOM4`). `DOM4`'s `h*_b <= 0.0772`.
   * All five are in `C_506(1000)` and fail (KRμ), with `dmin <= 1`, `2L <= h`, and primitive.
   * My independent oracle rebuilds `G_S` exactly in 13 runs on the five members, in modes `hi`/`lo`/`alt`/`rand`.
   * The witnesses:
     * `SHADOW`: ISO fails with 1 shadowed match; `c(B) = 2` against `c(A^999 C) = 1`; (R1) fails; my oracle refuses at "flow" in `exact`, `hi` and `alt`.
     * `SAMECTX`: ISO holds; (R1) fails at the window starting at 1999.
     * `BAL`: `delta_b = 0` for all `b`; branch `m` refuses; branch `s` returns a wrong word at `hi` and at `lo`.
     * `TWO`: no route; branch `s` returns a wrong word at `lo`.
     * `MED` with `XREP-R`'s end pattern: refused at "flow".
     * `DOM` through branch `s` at `hi`: a wrong word, winding off by 1.28 laps (the note's bound is 1.33).
   * `BAL` and `TWO` satisfy every base clause, so they are genuine obstructions to (R4) and (L*), not to some other clause.
8. **Imports from `periodic-run-counts-506.md`.**
   * Lemmas ST, FL, SC, Proposition CONT and the four events are used at their repaired scope.
   * R-PR-4's corrected (R4) monotonicity wording is already in Lemma MONO′.
   * Not adopted: R-PR-1, the memo (R-MD-1), and R-PR-2, the rounding term and the tail statement (R-MD-3, numerically negligible).
   * The labels "[imported, unaudited]" are now outdated (R-MD-3).
9. **The verifier** tests most of what §9 says. Gaps (R-MD-5):
   * [B]'s HF check is the tautology `c(H) = sum_x c(xH)`, not the non-run property.
   * [E]'s oracle recomputes every relay array from scratch and counts no work, so it cannot see R-MD-1.
   * [D] omits the R-PR-2 term and samples the tail.
   * [G] runs `SHADOW` and the old-pattern `MED` in exact mode only.

## 1. Findings

### R-MD-1 (moderate): `XREP-RM` inherits `XREP-R`'s unrepaired relay accounting, and the memo must be keyed by `k`-mer

*Location:* §3.2, the sentence "It is `XREP-R` (§4 of `periodic-run-counts-506.md`) with these changes." and step (d) *Run vertex*; §4, Theorem RM proof, paragraph *Work*; verifier [E].

*Problem.*
* Step (d) records a breaking arrow and "discover[s] `F[1, lambda) b`" without saying how the child gets its relay array. `XREP-R` §4 as written keeps no array at a run vertex. Audit R-PR-1 showed that this costs `L - k` fresh relay estimates per child of a run vertex. On adversarial inputs there are up to `3V` such children. That is order `V (L - k) k m_R` work, against `(L + V + 1) k m_R` in `W_blk`, a factor that grows like `L`.
* `XREP-RM` makes this easier to trigger. The two-block test passes whenever the sample mean exceeds `1/(2H)`, and on an arbitrary input all three tests at every run vertex can pass. So (B3), "worst-case `O(nL)` on every input", is not proved for the text as written.
* The repair R-PR-1 ("compute once the relay estimates of the distinct phase `k`-mers, kept for the class; ... every child, also of a run vertex, inherits its array and costs one new relay estimate") is not enough if read literally:
  * A phase window that is first discovered as the child of a non-run vertex (the head of an entering arrow) pays one relay estimate as a child.
  * When its class is then processed, the class memo pays `|K_j|` more.
  * So the count is at most `(L - k) + V + P_disc <= (L - k) + 2V`.
  * This is still `O(W_blk)`, but it is not within the relay term that `W_blk` charges. With the term `(L + 2V + 1) k m_R` the exact `Need` at `(404, 1, 30)` would be `7.319 x 10^10 > c_RM` (audit [U4]).
  * If each `k`-mer's relay estimate is computed at most once per block and reused, the count is at most `(L - k) + (non-phase vertices) + sum_j |K_j| <= (L - k) + V`, within `L + V + 1`. The two readings coincide on the members: my oracle's fresh-relay counts, for example 7085 on `MED` and 81 on `DOM4`, are far below the budget.
* Correctness, the events and the read constant are unaffected.

*Required fix.*
* §3.2: after "It is `XREP-R` (§4 of `periodic-run-counts-506.md`) with these changes." insert:
  "`XREP-R` is taken in its audited form (repairs R-PR-1..R-PR-5 of its audit). In particular, relay estimates are memoised by `k`-mer: the relay estimate of a `k`-mer is computed at most once per block and then reused. A phase window takes its relay array `(r(kappa_phi), ..., r(kappa_{phi + lambda - k}))` from the estimates of its class's distinct phase `k`-mers. Every other discovered vertex, also a child of a run vertex, inherits `(a_F[1..], relay mean of its last k-mer)` from its parent."
* §3.2, step (d): replace "and discover `F[1, lambda) b`. No count is estimated." with "and discover `F[1, lambda) b` with the array `(a_F[1..], relay mean of its last k-mer)`. No count is estimated."
* §4, *Work*: replace "`XREP-R`'s accounting, plus:" with:
  "`XREP-R`'s accounting with the memo by `k`-mer, so that a block makes at most `(L - k) + V` relay estimates: `L - k` for the first vertex, at most one for each other non-phase vertex, and at most one for each distinct phase `k`-mer, of which there are at most as many as phase windows. This is within the term `(L + V + 1) k m_R` of `W_blk`. Without the memo, a child of a run vertex costs `L - k` relay estimates, and an adversarial input can have `3V` such children (audit R-MD-1, as R-PR-1 for `XREP-R`). If a phase window could pay both as a child and through its class memo, the count could reach `(L - k) + 2V`, outside that term. Plus:"
* Verifier [E]: build relay arrays as the algorithm does (inheritance plus the `k`-mer memo). On members and non-members, count fresh relay estimates (at most `(L - k) + V`), two-block tests (at most `3V`) and reveal passes (at most `V + 1`).

### R-MD-2 (low): Proposition HI′ uses route D's margin outside its hypothesis

*Location:* §2.2, Lemma LM(4); §4, Proposition HI′ ("Only Lemma MK′ used `tau <= p_R`").

*Problem.* Route D's margin `|h^ - h| <= 4p/11` uses `p <= h/4`, and Theorem RM's proof gets this from `p <= p_R(L) < L/4 < h/4`. At `tau+ = floor((L - 1)/2)` only `p < h/2` holds. For `2p < h < 4p` the bound `4p/11` is false: at `h = 2p + 1` the worst case is `(p/3)/(1 - p/(3h))`, which is about `0.4p` (audit [U3]). So "Only Lemma MK′ used `tau <= p_R`" is not true. The conclusion survives: with `|u| <= p/(3h) < 1/6`, `|h^ - h| <= 2p/5 < p/2`, so `round((h^ - C)/p) = w`.

*Required fix.*
* Lemma LM(4): after "satisfies `|h^ - h| <= 4p/11 < p/2`." insert "If only `p < h/2`, the same computation gives `|u| <= p/(3h) < 1/6` and `|h^ - h| <= 2p/5 < p/2`."
* Proposition HI′: replace "Only Lemma MK′ used `tau <= p_R`, and (R7) replaces it, as in `XREP-R`'s Proposition HI." with "Lemma MK′ used `tau <= p_R`, and (R7) replaces it, as in `XREP-R`'s Proposition HI. Route D used `p <= p_R(L) < h/4` for its margin `4p/11`. At `tau+` only `p <= floor((L - 1)/2) < h/2` holds, and Lemma LM(4) then gives `|h^ - h| <= 2p/5 < p/2`, so `round((h^ - C)/p) = w` still holds. Every other step uses only `p <= floor((L - 1)/2)`: `L′ >= (L + 1)/2`, the mirror of ST(2) in Lemma HF, and ST(3)."

### R-MD-3 (low): constants and provenance against the audited `XREP-R`

*Location:* status line; §0 ("imported, unaudited"); §3.2, `W_blk`; §4, Proposition SC-RM; Theorem RM proof ("[imported, unaudited; they are `XREP′`'s audited events]", "Lemma SC [imported, unaudited]"); §8 table; Ledger, *Epistemic class*.

*Problem.*
* `W_blk(XREP-R)` is taken without R-PR-2's rounding term `16 M (k + 2)^2 (4V + 1)`. With the term, the exact maximum is `5.775005 x 10^10` at `(404, 1, 30)`, a relative change of `9.5 x 10^-9`. `XREP-R`'s value there is `5.33806 x 10^10`, and the ratio is `1.08185`. `c_RM = 6 x 10^10` stands.
* The tail statement repeats `XREP-R`'s sampled form. The `theta` argument proves the decrease. The value at `k = 400` is also needed and is small: the new two-block term is `4.4 x 10^-8` there, and `XREP-R`'s part is `6.2 x 10^-8` (R-PR-2).
* `periodic-run-counts-506.md` is now audited (PASS with repairs R-PR-1..R-PR-5).

*Required fix.*
* §3.2: replace "`W_blk = W_blk(XREP-R) + ...`" with "`W_blk = W_blk(XREP-R) + ...`, where `W_blk(XREP-R)` includes the rounding term `16 M (k + 2)^2 (4V + 1)` (R-PR-2)".
* Proposition SC-RM, exact range: replace "the maximum is `5.775 x 10^10`, at `L = 404`, `j = 1`, `k = 30`. That is `1.082` times `XREP-R`'s `5.338 x 10^10` there." with "the maximum is `5.77500 x 10^10`, at `L = 404`, `j = 1`, `k = 30` (with the rounding term; it changes the value by `9.5 x 10^-9` relative). That is `1.0819` times `XREP-R`'s `5.33806 x 10^10` there."
* Tail: replace "The majorant stays within `1` of the constant meter term at the sampled `k in {401, 450, 600, 1000, 2000, 5000}` [numerical at the samples; the decrease is proved by the `theta` bound]." with "So every non-constant term decreases from `k = 400` on. At `k = 400` their sum is below `2 x 10^-7` (the new two-block term `4.4 x 10^-8`, `XREP-R`'s part `6.2 x 10^-8`). So the majorant is below the meter constant plus `2 x 10^-7` for every `k > 400` [proved]."
* When `periodic-run-counts-506.md` and its audit are merged:
  * replace every "[imported, unaudited]" for its Lemmas ST, FL, SC, Proposition CONT, its parameters and events with "[imported, audited: periodic-run-counts-506-review.md, PASS with repairs R-PR-1..R-PR-5]";
  * link the note instead of citing it by name;
  * update §8's "Source (audit state)" and verifier [L].

### R-MD-4 (low): two statements about which route runs

*Location:* §2.4, Proposition DOM-COV, second bullet; §2.2, Lemma LM(5); §3.2, step (f).

*Problem.*
* A homopolymer class `P` with `J = 1` always leaves an absent letter, because a primitive `S` with `h > L` has a letter other than `P`, and that letter is in no `P_j`. Route A is tried first, so route D never runs for `p = 1`. Lemma LM(5) is true but unused. The bullet "at every `h > L` (Lemma LM(5))" credits the wrong route. The result stands.
* Step (f) says "`... C = H_nc + sum Delta` and `D′` as in `XREP-R`". `XREP-R`'s step (f) also stops unless `D′ > 0` and `Z^ > 0`, and the text leaves open whether branch `m` applies that test. It is harmless on members: a non-run window's certificate is a `k`-mer of count `c*`, which is not a phase `k`-mer (Lemma MK′), so `D′ >= 1`. Route A also needs a stop for `z^ <= 0`, which the text omits.

*Required fix.*
* DOM-COV: replace "at every `h > L` (Lemma LM(5)), because `delta_P = -#(letters other than P) != 0` for a primitive `S`;" with "at every `h > L`, by route A: a primitive `S` with a homopolymer class `P` contains a letter other than `P`, and that letter lies in no `P_j` (Lemma LM(5) shows that route D would also work, but the algorithm never reaches it);".
* Step (f): after "and `D′` as in `XREP-R`." insert "Branch `m` does not apply `XREP-R`'s test '⊥ unless `D′ > 0` and `Z^ > 0`'. On members `D′ >= 1` anyway, by Lemma MK′."
* Route A: after "`h = round(f_b/z^)`" insert "(⊥ if `z^ <= 0`)".

### R-MD-5 (low): verifier coverage

*Location:* §9; verifier blocks [B], [D], [E], [G].

*Problem.*
* [B], HF: the check `c(F_phi b) = c(H) - sum_{x != P[phi]} c(xH)` holds for every string. The `--mutate` variant breaks it trivially. The lemma's content, that the head and the other tails are non-run at both thresholds, is not tested.
* [E]: the oracle builds every relay array from scratch, never inherits, and counts no work, so it cannot detect R-MD-1. This is the same gap as R-PR-5.
* [D]: `W` lacks R-PR-2's rounding term, and the tail is checked at six sampled `k` (R-MD-3).
* [G]: `SHADOW` and `MED` with the old end pattern run in exact mode only. The note's "stops at 'flow' (it does not return a wrong word)" is then a single-mode observation. My oracle confirms it in `exact`, `hi` and `alt`.
* [C]: it tests `h* <= 1` for `p = 1`, which the algorithm never needs (R-MD-4).

*Required fix.*
* [B]: test that `F_phi[1, lambda) b` and every `x F_phi[1, lambda)` with `x != P[phi]` have no period at most `tau`, at both thresholds.
* [E]: as in R-MD-1.
* [D]: add the rounding term and check the tail by the `theta` expansion and the value at `k = 400`.
* [G]: run `SHADOW` and the old-pattern `MED` in `hi`, `lo` and `alt` as well.
* §9: list these changes.

## 2. What holds

* **Lemma TB** [proved].
  * *Statement.* `c(B_{phi,b}) = c(F_phi b) + sigma(phi, b)`, exactness iff ISO, monotone in `k`, GAP ⇒ ISO. The proof is complete: the frame of an occurrence, the maximal match ending at `x + lambda`, the long/medium dichotomy, the converse, injectivity through `x = e - lambda`, and distinct positions since `h > L`.
  * *Pattern size.* When `2k = L` the two blocks share one column of the same frame, so "at most `2k + 1` points" is correct, and `B(2k + 1, ...)` is an upper bound.
  * *Brute force.* 614,896 independent cases (§0, item 1), plus the structural fact that shadowed matches have `r < lambda - k`.
* **Lemma HF** [proved]. The identity, the non-run property of the head and of the other tails at both thresholds, uniqueness of the breaking arrow into `H`, and exactness of all terms on the good events.
* **Lemma GI′** [proved]. Disjointness of the `K_j` under (R6+), `G_j = p_j w_j + sum Delta + R_j`, and `D′ = h - sum G_j = H_nc - sum R_j`, including duplicated phase `k`-mers. Checked on 6,362 class identities, 3,072 with medium matches.
* **Lemma MK′** [proved]. Every phase `k`-mer has count at least `2T′` and above `c*`. Under (R1) the least `k`-mer count is `c*` and is attained only off the phase `k`-mers. Checked on 1,164 cases, 476 of them with (R1) holding.
* **Lemma ST(1), ST(4) under (R6+)** [proved; checked].
* **Lemma LM** [proved].
  * The identities (1)–(5), and the route A identity `f_b = sum_{non-cycle} c(e)[e[0] = b]`.
  * Route D's `delta_b = p F_b - n_b C` and `S_b = sum_s d_s^2` from the graph without `w`.
  * Both margins, route A `< 1/2` for `h >= 2` and route D `4p/11` at `p <= h/4`.
  * The Bernstein size uniformly in `delta, f_b >= 1`; the centred range `<= R`.
* **Proposition LM-cost** [proved]. `m_D` as stated. The meter term in `Need` is `8.2527 x 10^8 + O(L/H^2)`.
* **Proposition SC-RM** [proved after R-MD-3].
  * Exact maximum `5.775005 x 10^10` at `(404, 1, 30)`; `N L <= W` on the exact range; `m_E/m_B = 41.9` there.
  * Majorant region: the new terms are at most `2.163 x 10^9` at `k = 42` and nonincreasing beyond (my own majorant, `42 <= k <= 4000`). With `XREP-R`'s audited `1.2514 x 10^10` the total is `1.468 x 10^10`.
  * Exact `Need` at 11 points of the majorant region is below `1.45 x 10^10`.
* **Theorem RM** [proved for correctness, failure and constants; worst-case time after R-MD-1].
  * Start (Lemma MK′); exploration by induction (Lemma TB under ISO, (G_B) margins `3/(4H)` against `1/(4H)`); counts (Lemma FR on non-run tails, gcd via (R5) or UNIT, Lemma HF); windings (FL, GI′; SC in branch `s`; LM routes A and D in branch `m`); circuit (`C_506`).
  * My independent oracle rebuilds `G_S` exactly in all 1,590 member runs on 96 small members of 11 shapes, in both branches where the word is a member, five modes and two scales:
    * the `XREP-R` shapes: run, period 3, run windows above `M`, no run;
    * medium analogues: `A`, `AC`, and `ACG` with two medium stretches in different phases;
    * dominant analogues: homopolymer, two classes with an absent letter, `ACGT` by route D, `AC` with an absent `G`.
  * Both routes are exercised (A 810, D 60). The largest winding distance is 0.022 in branch `s` and 0.334 in branch `m` (route D's margin is `4/11`).
* **Propositions CONT′, DOM-COV (after R-MD-4), Lemma MONO′** [proved].
* **Proposition HI′** [proved after R-MD-2].
* **Members** [numerical, reproduced] and **obstructions** [numerical, reproduced] as in §0, item 7.
* **§8** [proved arithmetic]. Family size 48, `R(48) = 81.31`.

## 3. Memory and process notes

* The worst-case time claim must be read against the algorithm text and its memo policy, not the oracle. This is the second time (R-PR-1, R-MD-1) that an oracle which recomputes values from scratch has hidden a work gap. The `k`-mer-keyed memo is the form that keeps the relay count within `(L - k) + V`.
* The meter's read cost is dominated by `rho/(rho - 1)` slack at route D's `delta = 1`. A route-A-only bound would be about 19 times smaller. This does not matter for `c_RM`, since the meter is 1.4% of `Need`.

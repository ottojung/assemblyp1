# Independent audit: uniform-near-twin-contest-506.md (#506, exactly `epsilon = 1/20`)

Status: independent audit of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) (sha256 `6afd1f1f…8b89` before repairs) and [verify_506_uniform_near_twin_contest.py](verify_506_uniform_near_twin_contest.py) (sha256 `7dfd1ebb…ec73` before repairs), against `origin/optimal-noisy` at `d17b082` (parent `cfbc9ea`, the commit the note was written against; read-only clone). Audit checker: [verify_506_uniform_near_twin_contest_audit.py](verify_506_uniform_near_twin_contest_audit.py) (standard library, `python3 -I`, about 27 s, sha256 `9ed97a34bd0311d321d3a11a6e4fa0ac180e739ec58b64d2e8a061d9cb9ddbc7`), prints `OK: 13711 checks passed`. Not Lean-checked. **Overall verdict: PASS with repairs R-UN-1..R-UN-10** (all applied to the note and its verifier in the same merge).

## Method

* **Proofs re-derived by hand** against the cited sources: Lemma 2.1 of full-read-bl-guard2 and import (I5) of full-read-bl-wholeread; the definition of `N*` in composition3 §1.2 (an infimum over `n` with an estimator at exactly `n` reads, comparator knows `B`) and `X5(2)`; Lemmas J and CAP, Theorem M, Corollary M, `TOUR4_B` and Q\* of cross-length-near-twin with its review (R-CL-1..9); Lemmas D and S, Theorem T and Guard T of near-twin-narrow; `TOUR2_B`, events E, E2, E3, E4, `delta'' = delta/(8ek)`, `kappa = 18.08/(C c_B)` and Lemma R of tournament-bgl with its review; Theorem TC and Lemma 1 of tournament-composition; Lemmas 1 (support) and 2 (collapse) of nstar6; (US) and Theorem 4 of nstar8.
* **The note's verifier** was run on a copy: `OK: 11932 checks passed`, 24 s. Both hand mutations reproduce (`nu/2` in the Efron–Stein check fails 19 checks; `lambda^m` in the variance identity fails 649). The built-in mutations fire (half Bernstein bound violated 273 times; smallest ratio to Theorem A's bound 1.479).
* **Coverage probe of the note's [B].** Its pairs have `(L, m, N, nu, c)` in {(3,1,3,3,1), (3,2,1,1,2), (3,2,2,1,1), (4,1,4,4,1), (4,2,1,1,2), (4,2,2,1,2), (4,2,3,2,1)}, so it never tests selected shifts that actually overlap (`c >= 2` with `nu >= 2`), which is the crux of the Efron–Stein step.
* **The audit checker** shares no code with the note's verifier:
  * **[K]** every constant in `Fraction` arithmetic with rigorous brackets on `ln 2` and `e`: `c_A`, `G0` (including `lcm = 2`), `G0/kappa`, the 2.0794 slip, `Q_B`, `Q_LC`, the (R2) threshold, the budget of Theorem 5 for every `k <= 16`, `kappa`, the range term, Proposition F's promise step, `1 - (1-2 delta)^2 <= 4 delta`, `1 - sqrt(1-x) >= x/2`;
  * **[V]** Lemmas 3.1–3.2 on arbitrary words, `L = 4..6`, `J` in {0,2}, {0,1,3}, {0,3}, {1,2,4}, {0,4} and others, random integer pure-top `f`, all reads enumerated exactly: `E[F|X] = lambda^m W(X)`, the mean formula, the variance identity, the Efron–Stein bound `c m nu E f^2`, and the direct count of covering shifts at most `c`; five configurations with real overlap; worst `E Var(F|X)/(c m nu E f^2)` = 0.127; the `lambda^m` mutation is caught 22 times;
  * **[P]** 40 class pairs with membership by brute-force fibres (no BEST): ACG at `L = 3`, lengths ≤ 6; AC at `L = 4`, lengths ≤ 9; AC at `L = 5`, lengths ≤ 10. For each: greedy `J` with every proper subset tested for a zero marginal; `lcm D_J` integral and pure-top; `Phi >= 2^m`; Theorem A's first bound (minimum ratio 1.490); exact contest failure probabilities (ties count as failures) for `n_2 <= 8` under both truths against `exp(-n_2 e(f))`: 4464 comparisons, maximum ratio 0.891; the half-bound mutation is violated 314 times;
  * **[G]** the equal-`(L-1)`-window-law search by brute-force fibres, plus an extension to length 12;
  * **[F]** Proposition F with an own prefer-one de Bruijn word: one-`C` pairs at `L = 2..12` (15 lengths each); Theorem P pairs at `r <= 5`, every `L`, `k = 2..4`; the closed-form bounds for `L` up to `10^6`;
  * **[S]** the spread table, with an own FKM de Bruijn construction, under both truths.

## Item verdicts

### 1. Lemma LC and Theorem G: PASS with repairs R-UN-1, R-UN-3

The import is correct. Lemma 2.1 of guard2 and (I5) state: for `q_S != q_T` and any test with both errors at most `delta`, `n >= ln(1/(1-(1-2 delta)^2))/(2 D_B)`, with both truths in the minimax class `|S|, |T| <= B`. The test "the minimax estimator outputs a rotation of `S`" has both errors at most `delta`, since `S` and `g` are both in `C_B`. `N*` is attained (integer-valued and finite by Lemma U; composition3 §1.2 defines it at exactly `n` reads), so the bound holds at `N*` itself. For `delta <= 1/8`, `1 - (1-2 delta)^2 <= 4 delta` gives `(t-2) ln 2`. `q_S != q_g` follows from Lemma D and invertibility of `K^{tensor L}`.

The right `delta` is used: the promise is at `N*(B, L, delta)`; Theorem G needs failure at most `delta/(4k)`, and the proof uses `ln(4k/delta) <= t ln 2 + ln 64` directly. No `N*(delta'')` is involved, and none is needed, because `TOUR5_B` has no exact phase.

The threshold checks out: `n_2 >= (n-1)/2` gives `n_2 >= C(t-2) ln2 lcm^2/(4 Gamma) - 1/2`; the ratio `(t-2)/(a t + b)` increases in `t`; at `t = 3` the threshold is `0.011161 C` for `lcm >= 3` and `0.011111 C` for `lcm = 2`. `lcm = 2` occurs (same length 2 at `L = 2`, e.g. `AC`/`AG`), so the proof's "lcm ≥ 3" is unjustified but harmless (R-UN-3). The consequence holds with a numeric slip: `G0/lcm^2 < D_B < kappa L/B^3` and `lcm < B^2` give `B L > G0/kappa = 1.0528 x 10^21`, not `1.06 x 10^21` (R-UN-1). Same-length pairs (`lcm <= B`) can never be uncertified, consistent with Corollary 1 of near-twin-narrow.

### 2. Lemmas 3.1–3.3 and Theorem A: PASS

* **Lemma 3.1.** `K = lambda I + (1-lambda) Pi` is symmetric with `Pi` uniform, so `K f = lambda f` on any coordinate with zero sum. A uniform cyclic start makes the law of `X_{J+s}` equal to that of `X_J`. Pure-top-ness of `lcm D_J` follows from inclusion-minimality (one-coordinate sums are marginals on `J \ {j}`), and for `m = 1` from total mass zero. Product contrasts are pure-top. Checked exactly in [V].
* **Lemma 3.2 (variance split).** The split is the law of total variance. Efron–Stein is sound: given `X`, read letters are independent; only selected shifts `s` with `i in J + s` depend on coordinate `i`; those lie in `i - J`, an interval of length `d + 1` with spacing `m`, so there are at most `min(m, ceil((d+1)/m))` of them; Cauchy–Schwarz, variance ≤ second moment, each term counted `m` times, shift invariance. Overlapping shifts are handled correctly; [V] confirms this exactly on 5 overlapping configurations, which the note's verifier did not test (R-UN-10).
* **Lemma 3.3 (contest).** `X_r = E_S F - F(Y_r) <= nu (max f - min f) = R` and reads are i.i.d., so one-sided Bernstein gives `exp(-n_2 Delta^2/(8 sigma^2 + (4/3) R Delta))`; ties counted as failures are covered (Bernstein bounds `>=`); the `g` side is symmetric. `tau` and `e(f)` are exact rationals from the two words. `Var(W)` is computable in `O(h)` once the `a_u` are known (sliding along the orbits of `+m` mod `h`). For a product contrast `E[f^2 | x] = prod_j (K(v_j|x_j) + K(w_j|x_j))`. Integers are `poly(B) n` (`15^{2m} <= (2B)^{7.81}`), so `O(1)` words under Guard M. Per read: `nu m <= N + m <= 2L` gathers plus a table lookup for `f_*` (table size `4^m <= 4B^2`), so `O(L)` per read with polynomial tables. `f_* = lcm D_J` is a valid choice.
* **Theorem A.** Rederived: `Delta = nu lambda^m Phi/lcm`, `sigma^2 <= nu Phi (lambda^{2m} beta + m^2)`, `R <= 2 nu sqrt(Phi)`; second form via `nu lambda^m ||D_J||_2 <= 2 nu TV <= 2 L sqrt(2 D_B)`; `(16/3) sqrt(2) <= 8`, `(16/3) sqrt(2 kappa) <= 4.25 x 10^-4`; `Phi >= |supp| >= 2^m`, `nu >= N/m`, `beta + m^2 + 1 <= (1+beta)(1+m^2)`; `c_A = (392/225)^5/1040 = 0.0154343` with minimum at `m = 5` and an increasing tail ratio exceeding 1 from `m = 6`. The `(2 lambda^2)^m` absorption of `m^2` and `1/m` is correct.

### 3. Corollaries A and US-spread: PASS with repairs R-UN-2, R-UN-6

Both forms of Corollary A rederived (exact `Q_B = C c_B c_A/(2(ln 2 + ln64/3)) = 2.121 x 10^7`; exact `Q_LC = 4.287 x 10^-4 C` at `t = 3`, the worst case; the `-1/2` losses are negligible). One intermediate is false: `t ln 2 + ln 64 <= 2.0794 t` fails at `t = 3` (6.23832 > 6.2382); the correct constant is 2.07945 (R-UN-2). The rounded `Q_B = 2.1e7` keeps about 1% slack, so the corollary stands; the note's verifier actually checked 2.0795. Corollary US-spread's limit argument is correct (error sum at least `1 - sqrt(1 - rho^{2n}) >= rho^{2n}/2` and at most `2 e^{-ne}` for every `n`, so `e <= 2 D_B`). Its closing sentence overclaims: because of the `min` with `L/H^3`, the `lcm`-scale conclusion follows only for pairs with `D_B < L/H^3` (in particular all near-twins); (US) at nstar8's `B^4` scale follows whenever `N >= L/c` and `beta = O(1)` (R-UN-6).

### 4. `TOUR5_B` and Theorem 5: PASS with repairs R-UN-5, R-UN-7

* **Data-independent choice.** Every menu bound depends only on the two words, `J`, `n_2` and `k` (the marginal's bound is two-sided since `D_B` and `lcm` are symmetric; `e(f)` is a minimum over both truths), and the pick is an exact comparison of exponents. The fast contest for each fixed pair is an event about all `n_2` second-half reads, union-bounded over the fixed set `G` (as for E3), so the data-dependent `P` does not matter.
* **Correctness.** On E, E2 and E4' (E4 restricted to non-near-twins, using `D_B >= kappa L/B^3`), `P \ {S}` contains only near-twins; resolved near-twins each lose with probability at most `delta/(4k)`; decisions are antisymmetric (one decision per unordered pair).
* **Budget.** `1/2 + 15/128 + 15/(128 e) + 15/64 = 0.8947 delta < 0.91 delta`, below 0.91 for every `k <= 16` (exact).
* **Cost.** Per pair: greedy `J` `O(L^2 B)`; `f_*` table `O(m 4^m) = O(B^2 log B)`; at most `3|supp D_J| + 2 <= 3(h+h') + 2` menu items (the note said `+1`, R-UN-7), each `O((h+h') m)` including `a_u`, `Var(W)` by sliding sums, `E f^2` and `<f, D_J>`. Total `O(k^2 B^2 log B)`, inside the raised `K_M k B^4 <= nL`; per read and pair `O(L)`; worst case `O(k^2 nL)` for every input.
* **Residual class.** Correct as a set of necessary conditions. (R3)'s "this means" should read "implies". "Also Guard T fails (else `TOUR3_B` is used)" refers to a dispatch that `TOUR5_B` does not contain; it must be stated (R-UN-5). The exact (R2) threshold is `5.54 x 10^8`, and `2.2462 t` holds; "every truth when `L <= 5.5 x 10^8`" is correct.

### 5. Proposition F: PASS (scope remark R-UN-8)

* One-`C` pair: `J` singleton, `f_* = e_C - e_A`, `nu = L`, `c = 1`; `Var W = 4(L/h)(1 - L/h) <= 1` (the note's `<= 4` is looser and fine), `E f^2 <= 1`; `lcm >= (L+1)(L+2) > L^2` gives a denominator at most `8L + 37` and `e >= 0.131 L/lcm^2` at `L = 2`, so `>= 0.12 L/lcm^2` for all `L >= 2`.
* Theorem P pair: contrast `e_T - e_G` with `<f, D_J> = 1/lcm`; `E f^2 = P(T) 58/60 + (1 - P(T))/30 <= 1/(kp) + 1/30 <= 0.283`; `sigma^2 <= 0.41 L` for `L >= 2`; `lcm >= 6p >= 6L`; `e >= lambda^2 L/(3.695 lcm^2) = 0.2357 L/lcm^2`.
* Confirmed exactly on 306 instances (worst `e lcm^2/L = 0.2548`) and by closed forms up to `L = 10^6`. Under the promise `n_2 e >= 0.06 C c_B t - 1 > 3 x 10^8 t`, for every `L` for which the families exist.
* Scope: these are pairs. Theorem 5(2) for the truth `S_k` needs every near-twin of `S_k` resolved, and the full set is unknown. The non-adjacent family pairs `S_k`/`S_{k+j}` and `A^{h-1}C`/`A^{h+j-1}C` are resolved by the same scores (auditor sketch: `<f, D_J> >= 1/lcm` since `gcd(k, k+j) | j`); small exact instances give a worst `e lcm^2/L = 0.240` (R-UN-8).

### 6. Route (c) findings: PASS with repair R-UN-9

The 16 pairs are confirmed by brute-force fibres over `{A, C}` (`L = 3` up to length 9, `L = 4` up to length 10): exactly 16 cross-length class pairs with equal `(L-1)`-window laws; their `L`-laws differ, greedy `J = {first, last}`, `lcm <= 2 max`, quotients in {1:2, 1:3, 2:3}. "Every separating `J` contains positions 1 and `L`" is proved (marginals inside `[1, L-1]` or `[2, L]` are determined by the `(L-1)`-law). They are not near-twins (Lemma S). Extended search to length 12: 60 pairs, with quotients including 1:4 and 3:4 (e.g. `AAAACACAC`/`AAAAACACACAC` at `L = 3`, `lcm = 36 = 3 max`), so "`lcm <= 2 max`" is an artefact of the search range; still far from a near-twin, but the quotients grow. The spread table reproduces exactly under both truths (0.166, 0.372, 1.064, 3.249 at `r = 6..12`) and `beta(e_T - e_G) < 1/(2kp)`. The sentence about `L ~ 10^9` extrapolates from `L = p/4` to `L << p`; a scan supports the direction (at `r = 14`, `beta(f_*)` = 0.15, 0.47, 1.60, 4.95 at `L` = 16, 64, 256, 1024; `0` at `L = p`) but it is judgement, not numerical; the `O(1/lcm^2)` remark for `N = 1` is also judgement (R-UN-9).

### 7. Overclaims: PASS with repair R-UN-4

Milestone 2 is not claimed, no leaf label is changed, "worst case" is justified, and "for every `L`" in Proposition F is correct for those pairs. The title ("settles every pair with bounded background spread") also needs `N` comparable to `L`: bounded `beta` with `N = 1` is not settled once `L > 2.1 x 10^7`. The plain summary omits the `L/N` factor.

### 8. Verifier: PASS with repair R-UN-10

Checks are meaningful, counts match, mutations reproduce. Gaps: no overlapping-shift configuration in [B]; [D] checks 2.0795, not the stated 2.0794; [F] computes `beta` under `S` only; Theorem G not checked at `lcm = 2`; Theorem 5's budget and cost only as arithmetic (as the note says).

## Repairs

* **R-UN-1 (numeric).** Theorem G consequence and (R1): `B L > G0/kappa = 1.05 x 10^21`, not `1.06 x 10^21`.
* **R-UN-2 (numeric).** `ln(4k/delta) <= t ln 2 + ln 64 <= 2.07945 t`, not `2.0794 t` (false at `t = 3`); `Q_B`, `Q_LC` survive through the rounding slack.
* **R-UN-3 (proof detail).** Theorem G: `lcm >= 2`, not `lcm >= 3`; the `t = 3` value is then `0.011111 C`, still at least `G0`.
* **R-UN-4 (overclaim).** Title and summary: bounded background spread **and** a separating set that does not span nearly the whole read, i.e. `(1 + beta) L/N` bounded.
* **R-UN-5 (statement).** (R3): "this means" becomes "implies"; define the combined dispatch (Guard T then `TOUR3_B`, else `TOUR5_B`, `C` the larger of Theorem T's and Theorem 5's constants).
* **R-UN-6 (Corollary US-spread conclusion).** The `lcm` scale holds only for pairs with `D_B < L/H^3` (all near-twins); nstar8's `B^4`-scale (US) follows when `N >= L/c` and `beta = O(1)`.
* **R-UN-7 (count).** At most `3|supp D_J| + 2` menu items; items with `<f, D_J> = 0` are skipped (bound 1). Cost unchanged.
* **R-UN-8 (scope).** Proposition F resolves pairs; Theorem 5(2) for truths in these families also needs their other near-twins; non-adjacent family pairs are resolved by the same scores (sketch).
* **R-UN-9 (labels and §5).** Mark the `L ~ 10^9` extrapolation and the `O(1/lcm^2)` remark as [judgement]; note that up to length 12 the quotients reach 3:4 (`lcm = 3 max`).
* **R-UN-10 (verifier).** State that the overlapping-shift case is covered by the audit checker [V], not [B]; align [D]'s constant with the text; compute [F]'s `beta` as a maximum over both truths.

All ten were applied in the merged version of the note and its verifier (verifier still `OK: 11932 checks passed`).

## Overall verdict

**PASS with repairs R-UN-1..R-UN-10.** No mathematical error in any [proved] claim: Theorem G's use of (I5) at `N*(B, L, delta)`; Lemmas 3.1–3.3 including Efron–Stein with overlapping subsampled shifts (confirmed exactly); Theorem A with `c_A = 0.015434` and both forms of Corollary A; Corollary US-spread's limit argument; Theorem 5 (data-independent menu, budget `0.8947 delta`, worst-case `O(k^2 nL)`, correct for every truth whose near-twins are all resolved, hence for every truth when `L <= 5.5 x 10^8`); Proposition F's exponents 0.12 and 0.235 for all `L`. Two stated numbers were wrong but harmless (1.06e21 and 2.0794). The rest is wording, overclaim and scope plus a verifier coverage gap. Whether the residual class is empty remains open.

## Ledger

**Question:** Are Theorem G, the aggregated contest (Lemmas 3.1–3.3, Theorem A, Corollaries A and US-spread), `TOUR5_B`/Theorem 5 with its residual class, Proposition F and the route (c) findings correct as stated?

**Result:** Yes, with repairs R-UN-1..10. No false [proved] claims; the two numeric slips are within slack. The residual class (R1)–(R3) is a correct set of necessary conditions; whether it is empty is open.

**Epistemic class:** Independent audit. Proofs re-derived by hand against the cited audited lemmas. Exact finite checks: brute-force fibres; exact read enumeration for the identities, Efron–Stein and contest failure probabilities; rational constants with rigorous `ln 2` and `e` brackets. Judgement on wording and scope.

**Evidence:** the note's verifier `OK: 11932` with its mutations reproduced (19 and 649 failures); the audit checker `OK: 13711` (sha256 `9ed97a34bd0311d321d3a11a6e4fa0ac180e739ec58b64d2e8a061d9cb9ddbc7`): 5 overlapping-shift configurations, 4464 Bernstein comparisons with maximum ratio 0.891, 16 pairs confirmed (60 with quotients up to 3:4 in the length-12 extension), 306 family instances.

**Failed approaches (audit):** a "doubled exponent" Bernstein mutation never fires (the bound is loose by more than a factor 2 in the exponent), replaced by the half-bound mutation; a first (R2) check subtracted 1 instead of `(49/225)/lcm^2` (too strict), fixed; Efron–Stein with `c` replaced by 1 is not violated on the tested cases (observed ≤ 0.151 of `m nu E f^2`), so `c` is not stress-tested by exact cases.

**Recommended next packet:** (a) apply R-UN-1..10 (done); (b) decide the residual: a "background plus localized defects" structure lemma for cross-length near-twins, giving a defect-only product contrast with `beta = O(1)`, or search for equal-`(L-1)`-law pairs with both length quotients large, which the length-12 extension shows growing; (c) Question Q\* for any such pair.

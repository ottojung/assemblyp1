# Independent audit: cross-length-near-twin-506.md (#506, exactly `epsilon = 1/20`)

Status: independent audit of [cross-length-near-twin-506.md](cross-length-near-twin-506.md) and [verify_506_cross_length_near_twin.py](verify_506_cross_length_near_twin.py) before repairs, against `origin/optimal-noisy` at `079f369` (read-only clone). Audit checker: [verify_506_cross_length_near_twin_audit.py](verify_506_cross_length_near_twin_audit.py) (standard library, `python3 -I`, about 80 s). Auditor: a fresh, independent session; committed by the coordinating session, which applied the repairs in place afterwards. Not Lean-checked.

## Method

* Proofs re-derived by hand against the cited audited lemmas: Lemmas D and S, Corollaries 1–3, Theorem T and Guard T of [near-twin-narrow-506.md](near-twin-narrow-506.md); Lemma M, Lemma R, Guard M, `TOUR2_B`, `kappa` and E2–E4 of [tournament-bgl-506.md](tournament-bgl-506.md); Theorem TC, Lemma 1, `TOUR_B` and the `N*` definition of [tournament-composition-506.md](tournament-composition-506.md); Lemmas 1 (support) and 2 (collapse) of [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md); Lemma 2 of [m2-plugin-506.md](m2-plugin-506.md); [composition3-promise-506.md](composition3-promise-506.md) §1.2 and §X5; [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7.
* The note's verifier was run on a copy (`OK: 9370 checks passed`, about 1 s); its three hand mutations reproduce (12, 105 and 2 failures).
* The independent checker shares no code with the note's verifier:
  * **[P]** Theorem P on all admissible small de Bruijn instances (`r <= 3`, every `r + 1 <= L <= p`, `k = 2, 3`), with its own de Bruijn word (prefer-one rule). Membership two independent ways, neither using BEST: brute-force fibres over multiset permutations up to length 16, and an exhaustive Eulerian-circuit search. Also the exact `+-1/lcm` difference on `2L` windows, chi-square exactly for `L <= 4` and in floats for `L = 5, 6`, `D_B <= KL/2 <= chi^2/2`, and a mutation (with `r = L` membership fails, 4 instances).
  * **[J]** Lemma J on 606 member pairs over `ACGT` (526 cross-length) plus the one-`C` family, membership from brute-force fibres: an own greedy pass with **every** proper subset of `J` having zero marginal; the support bounds; the collapse identity in `Fraction`s; exact `TV >= (2 lambda)^m/(2 lcm)`; `D_B` on `J` `>= (98/225)/lcm^2` and data processing; the integer table transform `K'^{tensor m}` against direct evaluation.
  * **[M]** For tiny pairs, the exact `Pr_S[Lambda_J <= 1]` against `e^{1/2} BC_J^n` for `n <= 6`, and rounding to the grid `1/(2n)`.
  * **[E]** All constants in rational arithmetic, Corollary P's instances and range of `r`, and the error budgets and guard constant behind R-CL-2, R-CL-3, R-CL-5.
* Checker mutations: Lemma J's bound raised 5% gives 32 failures; Theorem P's chi-square bound divided by 25 gives 12. Output: `OK: 6862 checks passed`.

## Item verdicts

### 1. Theorem P: PASS

Membership: since `r <= L - 1`, the `p` cyclic `(L-1)`-windows of `u^infinity` are distinct, so the cycle edges form a simple cycle `Z`. The `L` windows covering the `T` are distinct new edges whose inner vertices contain the `T` and lie off `Z`; every edge touching an inner vertex is a path edge, so each inner vertex has one way in and one way out, and the only `Z` vertex with a second out-edge is the path's start. So every Eulerian circuit is, after rotation, the path followed by the forced cycle traversal (also when `L = p`). Each cycle edge keeps multiplicity `k` or `k - 1 >= 1` because `L <= p`, giving exactly `p + L` distinct windows; primitivity follows from the single `T`. Exhaustive circuit search confirms a single class on every instance (up to length 32), brute-force fibres agree up to length 16. The window-law difference `(delta - rho)/lcm`, `lcm = k(k+1)p`, is confirmed exactly. The chi-square bound follows from `q_{S_{k+1}} >= (k/(k+1)) p^{-1} sum_j K e_{rho_j}`, Cauchy–Schwarz and `1 + chi^2 = prod(1 + chi^2_i)` with each term `v5 = 45472/855`; observed ratio chi-square/bound in `[0.048, 0.065]`. The near-twin condition reduces to `v5 (k+1)^2 p^2 < 2 kappa k^3`, and `k > (9/8)(v5/kappa) p^2` suffices via `(k+1)^2 <= (9/4) k^2`.

### 2. Lemma U: PASS

Maximum likelihood over at most `(4/3) 4^B` classes, Chernoff at threshold 0, and `D_B >= (98/225)/B^4` from Lemma S give `N* <= bound + 1`. The stated range `0 < delta < 1` is wider than `N*`'s domain `delta <= 1/8`; harmless. It is used only as an upper bound on `C N*` to show that Guard T can fail for an allowed `n`; that use is correct.

### 3. Corollary P: bullet 1 PASS; bullet 2 PASS with repair R-CL-1; bullet 3 PASS [numerical] with remark R-CL-8

The numbers check out: `(400, 30)` gives `log10 B = 37.37`, distinct/`L` = `2.68 x 10^6`; `(10^9, 60)` gives `log10 B = 64.46`, distinct/`L` = `1.15 x 10^9`; the near-twin inequality holds with `kappa` bounded below, `B L > 1.377 x 10^8`, and `C N*_U < 4^L (B + 1)` for `t in {3, 10, 100}`. So both pairs lie in the open regime of near-twin-narrow §4. The final sentence (that the second instance lies in the regime this note leaves open) is an overclaim (R-CL-1). Bullet 3's range `r <= (2L - 221)/15` is conservative (it drops the factor `B + 1`; at `L = 1000` Lemma U allows `r` up to 151, against 118) and needs `r >= log2 L`.

### 4. Lemma J: PASS

A proper subset of the final `J` lies in `J_i \ {i}` for a kept step `i`, so its marginal vanishes; Lemma 1 of nstar6 gives `2^{|J|} <= |supp D_J| <= h + h' <= 2B`, so `|J| <= log2(2B)` and `4^m <= 4B^2`. The collapse uses only marginals on subsets of `J`, so inclusion-minimality is enough; entries are multiples of `1/lcm`, so `TV >= (2 lambda)^m/(2 lcm) >= lambda/lcm` (minimum ratio 1.0000, attained); Le Cam gives `D_B >= (98/225)/lcm^2`. Cost `O(L^2 (h + h'))`. On every tested pair the greedy set had the minimum possible size (informational).

### 5. `TOUR4_B` and Theorem M: item 1 PASS; item 2 PASS, conditional on `C`; item 3 PASS with repair R-CL-5

Item 1: the first-half event fails with probability at most `delta/2`; each `g != S` in `G` is a member and not a rotation, so `D != 0`; rounding to `1/(2 n_2)` gives `|Lambda^ - Lambda| <= 1`; Bhattacharyya–Chernoff on the i.i.d. `J`-marginal reads gives `e^{1/2 - n_2 D_{B,J}} <= delta/(2k)` for a certified pair, summing to `< delta/2`; `Lambda^` is exactly antisymmetric. `lcm^2 < B^4` checked exhaustively up to `B = 59`; tiny-case ratio `Pr/bound <= 0.635`. Item 2: `L1 = (49/225) C c_B/2.02 > 6.163 x 10^8` (rigorous); `f(t) = 2.016 t - t ln 2 - ln(2k) - 1/2` increases and `f(3) = 0.00282 > 0` at `k = 16`; the value depends on `C = 3 x 10^14`. Item 3: all costs fit inside `O(k^2 nL)` once the guard passes; only the `k^2` factor in the enlarged guard needs fixing (R-CL-5).

### 6. Corollary M: PASS with repairs R-CL-1 and R-CL-6

The three-way dispatch (`TOUR4_B` when certified, `TOUR3_B` under Guard T, else `TOUR2'_B`) is right and each branch is worst-case `O(nL)`; the leftover case forces `L > L1`. The test with real `t` was unspecified (R-CL-6), and the leftover set may be empty (R-CL-1).

### 7. Remark (per-pair form): FAIL as stated, repaired by R-CL-2

Inside `TOUR2_B` the budget is `E` (`delta/2`) + E2 (`(k-1) delta/(8k)`) + contests; with Theorem M's certificate each certified contest may fail with probability `delta/(2k)`, and if all are certified the total exceeds `delta` for every `k >= 6` (checked exactly). Nothing else depends on the remark.

### 8. Lemma CAP: PASS

On `[0, 1]`, `E e^{theta Z} <= exp(mu (e^theta - 1))`; at `theta = ln 2` the exponent is `(1 - 2 ln 2) n_2 mu`, and `2 ln 2 - 1 > 1/3`.

### 9. §4 reduction to Question Q*: PASS with repairs R-CL-3 and R-CL-4

Sound in structure. Error budget at `k = 16`: `E + E2 + E3 = 0.852 delta`, E4 `0.043 delta`, and the stated abort allowance `delta/8 = 0.125 delta`: total `1.020 > 1` (R-CL-3). Q* allowed deterministic per-read cost `poly(B) L` while the exponent estimate assumed `T_max = O(k B L)` (R-CL-4). Q* is correctly labelled open.

### 10. §5 failed approaches: PASS

`||(K^{tensor j})^{-1}||_{1->1} = (31/28)^j` checked exactly.

### 11. Overclaims: PASS apart from R-CL-1

Milestone 2 not claimed, no labels changed, non-uniformity in `L` stated plainly, "worst case" justified, "for every true genome" correct for `L <= L1`.

### 12. Verifier: PASS with repair R-CL-7

Checks meaningful, counts match, mutations reproduce. Not covered: Theorem M itself, the table transform, rounding, Corollary P bullet 3, the budgets; [E]'s Lemma U enumeration is in floating point.

## Repairs

* **R-CL-1 (overclaim).** The leftover case needs an allowed `n` with `C N* < 9.26 t B^4`; `X5(2)` gives only `C N* >= C c_B B^4 t/L` (0.617 of that threshold at `L = 10^9`) and Lemma U only `C N* <~ 10^15 B^5`, so whether the `(10^9, 60)` pair is ever in the leftover case is undecided. Reword, and add to §4, the summary and the Ledger that the leftover case is non-empty only if `N*` is within a factor of about `L/(6.17 x 10^8)` of the `X5(2)` lower bound.
* **R-CL-2 (error).** Per-pair certificate `n_2 (98/225)/lcm^2 >= ln(4k/delta) + 1/2` (failure `<= delta/(4k)`); then the budget stays at most `delta` for all `k <= 16` (checked).
* **R-CL-3 (budget).** E4 fails with probability at most `(k - 1) delta'' <= delta/(8e)`; require the abort probability at most `delta/16`. Total at `k = 16`: `0.957`.
* **R-CL-4 (Q* cost).** Require deterministic per-read cost `O(BL)`, always reachable by lockstep with the direct evaluation (expected cost at most twice).
* **R-CL-5 (guard constant).** Keep the guard `K_M k B^4` with `K_M` raised by an absolute amount (the new costs `O(k^2 (L^2 B + B^2 log B))` fit inside `O(k B^4)`); a `k^2` guard would need `K_M <= 6.7 x 10^7` at `C = 3 x 10^14`. State that `C = 3 x 10^14`, and so `L1`, depends on the unquantified `K_M`.
* **R-CL-6 (test evaluation).** Use an upper approximation `t^+ in [t, t + 0.004]`, not `ceil(t)` (at `t = 3.01`, `2.02 t < 2.016 x 4`).
* **R-CL-7 (verifier wording).** State the float checks and what the note's verifier does not cover; point to the audit checker.
* **R-CL-8 (bullet 3).** "for every `r` with `log2 L <= r <= (2L - 221)/15` (conservative; the factor `B + 1` is dropped)".
* **R-CL-9 (summary).** Add "and fewer than about `9.3 B^4 t` reads", with R-CL-1's caveat.

## Overall verdict

**PASS with repairs R-CL-1..R-CL-9.** Theorem P, Lemma U, Lemma J, Theorem M with `TOUR4_B` (correct with probability at least `1 - delta` for every truth, worst-case `O(k^2 nL)`, all pairs certified for `L <= L1 = 6.163 x 10^8` at `C = 3 x 10^14`), Corollary M and Lemma CAP are correct. One stated claim was false: the per-pair Remark exceeded the budget for `k >= 6` (fixed by a constant, R-CL-2; nothing depends on it). One overclaim: the `10^9` instance was not shown to be in the leftover case (R-CL-1). The rest is bookkeeping, guard constants and wording.

## Ledger

**Question:** are the note's refutation of "few windows" (Theorem P, Corollary P) and its one-marginal contest (Lemma J, Theorem M, Corollary M) correct, and is the leftover case stated accurately?

**Result:** refutation correct; one-marginal contest correct (worst-case `O(nL)` and correct for every truth whenever `98 n_2 >= 225 x 2.016 t B^4`, automatic for `L <= 6.16 x 10^8` at `C = 3 x 10^14`); leftover case stated correctly as a sufficient condition but possibly empty; per-pair Remark wrong for `k >= 6`, fixed by R-CL-2.

**Epistemic class:** independent audit of proofs (re-derived by hand); exact finite checks (brute-force fibres, exhaustive circuit search, `Fraction` collapse, TV and transform); rational arithmetic for constants; judgement on wording.

**Evidence:** note's verifier `OK: 9370` with mutations reproduced; audit checker `OK: 6862` with its own mutations caught (32 and 12 failures).

**Failed approaches (audit):** a chi-square float check with a 20x margin was too strict (actual ratio up to 0.065) and was replaced by the plain bound; a sharpness check of bullet 3 failed because its range is conservative, replaced by computing the actual largest `r`.

**Recommended next packet:** apply R-CL-1..R-CL-9 (done in place); sharpen the constant of `X5(2)` (`L1` grows linearly in `c_B`); Question Q* for `L > L1`, or an upper bound on `N*` showing the leftover read range is empty.

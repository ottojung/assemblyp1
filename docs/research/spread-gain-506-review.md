# Independent audit: spread-gain-506.md (#506, exactly `epsilon = 1/20`)

Status: independent audit of [spread-gain-506.md](spread-gain-506.md) (sha256 `02059d4abdf5fdf846ae315f3a4c59f857e6be51bf0600b8f5d4b862d4cf4c70` before repairs) and [verify_506_spread_gain.py](verify_506_spread_gain.py) (sha256 `927f6b85b75a0bcf303d88a770f0482d114a22f1149629c54fb70967a46a545a` before repairs), against a read-only clone of `origin/optimal-noisy` at `176abb7`. Audit checker: [verify_506_spread_gain_audit.py](verify_506_spread_gain_audit.py) (standard library, `python3 -I`, about 5 s, sha256 `a3daf4d91827a5d8b8856f0c821bc7977fc83e90f47e55db9b701dc7133f1596`), prints `OK: 146245 independent audit checks passed`; `--mutate` fails 159 checks and exits 1. Not Lean-checked. No leaf label is changed and milestone 2 is not claimed. **Overall verdict: PASS with repairs R-SG-1..R-SG-10.** The one real arithmetic error found is outside the note, in [near-twin-residual-506.md](near-twin-residual-506.md) §3 (R-SG-1). All repairs were applied in the merged versions.

## Method

1. Read the cited material: uniform-near-twin-contest-506 (Lemma LC, Theorem G, Lemmas 3.1–3.3, Theorem A, Corollary A, Theorem 5 / `TOUR5_B` and its menu, R1–R3); near-twin-residual-506 and its review (Lemmas GCD, MH, K, GJ, DV, Theorem R, §3 and its `c_m`); cross-length-near-twin-506 (Lemma J); near-twin-narrow-506 (Lemmas D, S); tournament-bgl-506 (near-twin definition, `kappa`); nstar6 (Lemmas 1–2). Every proof re-derived by hand.
2. The note's verifier: `OK: 12481 checks passed`; `--mutate` prints `FAILED: 998` (264, 28, 626, 80 by section), exit 1.
3. An independent checker (standard library, no shared code; exact `Fraction` arithmetic, 70-digit `Decimal` for square roots and logarithms unless marked):
   * **[K]** all constants with a rigorous `ln 2` bracket for `kappa`; a re-derivation of near-twin-residual §3's `c_m`; Theorem C3's hypotheses and bounds at `L = 10^9`, `h = 10^50`, `m = 9, 10, 12`; Corollary DN1's level counts with a rigorous grid bracket (40000 log-spaced points, worst ends paired).
   * **[F]** brute-force fibres of the cluster family for 54 cases with `m <= 4`; window identity, `n_d`, `f_*`, `gcd`.
   * **[Q]** exact read laws over all `4^L` reads for 7 cluster pairs: mixture identities, `chi` three ways, `T3 <= M3^m`, C2(2) and C2(3) including the Hammersley–Chapman–Robbins step, C1(4).
   * **[M]** Lemma K1's ceiling against exact `e(f)` on 1604 (pair, item) cases; menu maximum ratio 30.
   * **[C]** Proposition C4's chain exactly, including `P(|R cap R'| >= i) <= (jj'/L)^i/i!` and that the law of `Y_L` is the law of a uniform letter of the read.
   * **[D]** Lemma DL(1)–(2) on 467845 (pair, event) cases with `H^2` in place of `D_B` (stronger); all `2^16` events per pair at `L = 2`.
   * **[P]** Lemma PC exhaustively on 113016 small cycles.
   * **[N]** Theorem DN's chain with the exact tail `eta_t` in place of McDiarmid's bound, on 281 cases; McDiarmid itself; the shift-by-`m` step for `m = 2`.
   * **[T]** Corollary DN2 on 400 insertions with 1–3 sites.
   * **[L]** Proposition LF(2) exactly on 251 cases.
   * **[X]** the `L = 9` tables, in floating point.
   * **Mutations:** Lemma DL(2)'s 32 to 1, Lemma PC's factor 2 to 3, the HCR bound without its variance denominator: 159 failures, exit 1.

## Item verdicts

1. **Lemma K1: PASS.** With `k = 1`, Lemma GJ gives `J = {L}`, `m = 1`, `N = nu = L`; Lemma DV gives `f_* = b c_S^{(1)} - a c_g^{(1)}`. In Lemma 3.3, `Delta = L lambda |<f, D_1>|`, `sigma_T^2 >= L E_T f(Y_1)^2`; dropping the range term gives the ceiling. The menu maximum of `<f, e_C - e_A>^2/E_A f^2` is 30 (`e_C - e_G`, `e_C - e_T`), giving `3.267 L m^2/((1 - m/h) lcm^2)`; the `L = 9` best exponents attain it.
2. **The no-go family: PASS with repairs R-SG-2, R-SG-3, R-SG-8.** C1(1) membership: the Sidon and endpoint case analysis and the Eulerian argument are correct; fibres are singletons in all 54 brute-force cases (`L >= 2^{m-1} + 1` is sufficient, not shown necessary). C1(2)–(4): `c_g = c_S + delta_{A^L}`, `gcd = 1`, `lcm D_1 = m(e_C - e_A)`, `k = 1`, `Phi = 2m^2`, `beta(f_*) <= 2 m^2 n_d/(hL)`. C2: all parts correct (offset formula equals the direct chi-square exactly; `|C(x) cap C(x')| <= 1` off the diagonal; `T3 <= M3^m`; Hellinger and HCR steps). C4: correct, but the one-marginal item on `J = {L}` is a randomised function of the letter-count vector, not a function of it; the proof should say so (R-SG-2). C3: correct (near-twin arithmetic; R2 with `(1000/1001)^2 x 5.6 x 10^8 > 5.54 x 10^8`; R1 for `m >= 3`; `(M2^9 - 1)/(32.4 x 81) = 1.53 x 10^12`; limit `(M2^m - 1)/(4 v5 m^2)`). Instance `L = 10^9`, `h = 10^50`: proved bounds `3.106 x 10^12`, `1.363 x 10^14`, `2.779 x 10^17` (`m = 9, 10, 12`) and `Gamma/Gamma^comp >= 1.025 x 10^13`, `2.090 x 10^16` (`m = 10, 12`); the note's `1.4 x 10^14`, `2.8 x 10^17`, `2.1 x 10^16` were rounded up (R-SG-3). Lemma LC certifies no menu item for `m = 10, 12` and correctly not for `m = 9`. Not residual: Corollary A's `B^4` form certifies `f_*`. It refutes the target `(1 + beta(f_*)) Gamma <= c_m N Phi(f_*)` of near-twin-residual §3 under every reading of `c_1`.
3. **Lemma DL: PASS.** (1) from `c_g = c_S + E+ - E-`; (2) from coarsening, `(sqrt x - sqrt y)^2 <= 2 H^2 <= 2 D_B` and `1 - sqrt(1 - u) >= u/2`. The constant 32 is loose (largest observed ratio 1.65).
4. **Theorem DN and Lemma PC: PASS; DN1, DN2: PASS with repairs R-SG-5, R-SG-9, R-SG-10.** McDiarmid step, the DL bounds, far-window counting, the shift-by-`m` step, Lemma PC per orbit, Popoviciu and the component count all check. DN1: rigorous bracket gives `|Z| >= 155.4 / 127.4 / 70.1` for `L <= 2.2 x 10^9` and `>= 152.8 / 125.6 / 69.6` on `[5.5 x 10^8, 10^14]`, for `B = 10^20 / 10^30 / 10^100`; non-trivial up to `L ~ 10^21`. DN2: window identity for several disjoint sites, level interval `min(P_i - 1, L) D`; single-site constant between 4507 and 4543. "Covers every known source of `gcd = 1` near-twins" is a survey statement (R-SG-10).
5. **Proposition LF: PASS with repair R-SG-7.** (1) Chernoff at `theta = 1/2`; (2) Le Cam, exact check on 251 cases (largest ratio 0.168). The `L = 9` table is for `e_C - e_A`; the cost argument covers only product contrasts.
6. **Labels and overclaims: PASS with repairs R-SG-3..R-SG-6, R-SG-10.** Failed approach (d) asserts an unproved incompatibility that the cluster family contradicts as stated (R-SG-4); "well-separated" and "more than about 100" overstate what is proved (R-SG-5); "every window carries a non-zero `D`" needs Lemma MH as well as Lemma DV (R-SG-6).
7. **`c_m` of near-twin-residual-506.md §3: FAIL as written (formula and values disagree by a factor 2).** Theorem A first form with `nu >= N/m` and `8(lambda^{2m} beta + m^2) + 4.25 x 10^-4 <= 8(1 + beta)(1 + m^2)`, Lemma LC and `ln(4k/delta) <= (t + 6) ln 2` (worst at `t = 3`, ratio 1/9) give `(1 + beta) Gamma/(N Phi) <= C lambda^{2m}/(288 m (1 + m^2))`, i.e. `c_m = lambda^{2m}/(288 m (1 + m^2)) = ln 2 · lambda^{2m}/(199.6 m (1 + m^2))`, which gives the stated `4.5 x 10^11` (`m = 1`) and `4.0 x 10^9` (`m = 5`) at `C = 3 x 10^14`. The printed `399.3 = 576 ln 2` is twice the sharp value and gives half the stated values.
8. **Verifier: PASS with repair R-SG-9.** Checks are meaningful and mutations are caught. Gaps: a dead comment in [E] claiming a check of C3's `h` thresholds; DN1 by a non-rigorous grid with `1/h ~ 1e-9`; rounded instance values not asserted; [I] count chi-squares are floating point; Theorem DN's chain and multi-site DN2 not exercised (all covered by the audit checker).

## Repairs

* **R-SG-1 (near-twin-residual §3 and its review's R-NR-2).** Replace `c_m = ln 2 · lambda^{2m}/(399.3 m (1 + m^2))` by `c_m = lambda^{2m}/(288 m (1 + m^2))`; the stated values are then correct.
* **R-SG-2 (C4).** The one-marginal item on `J = {L}` reads a randomised function of `comp(Y)` (law of `Y_L` = law of a uniform read letter); data processing still bounds its exponent by `2 D_B^comp`.
* **R-SG-3 (instance).** Write `3.1 x 10^12`, `1.36 x 10^14`, `2.78 x 10^17` and `Gamma/Gamma^comp >= 1.0 x 10^13`, `2.09 x 10^16`; have the verifier assert them.
* **R-SG-4 (failed approach (d)).** Label [judgement]; restrict to junction windows whose reads are far from every gained window's reads; note the cluster family.
* **R-SG-5 (summary, §6, Ledger).** "Distinct" levels, not "well-separated"; "at least 70–155, depending on `B`" instead of "more than about 100". (With `6 delta`, at least `51.8 / 42.5 / 23.4` levels pairwise at least `2 delta` apart.)
* **R-SG-6 (§6).** "Every window carries a non-zero `D`" cites Lemma MH as well as Lemma DV.
* **R-SG-7 (§5, summary).** The `D_B^F` table is for `f = e_C - e_A`; "cheap enough" only for product contrasts; cost for `f_*` with large entries open.
* **R-SG-8 (notation).** Rename the cluster size (e.g. `r`) to avoid clashing with `|J| = m`; the target's constant is `c_1`.
* **R-SG-9 (verifier).** Remove the dead comment or check C3's thresholds; cite the audit's rigorous DN1 bracket; assert rounded instance values; call [I]'s chi-squares floating point; mention the audit checker's [N] and [T].
* **R-SG-10 (§4 after DN2).** "Covers every known source of `gcd = 1` near-twins" is [judgement].

## Overall verdict

**PASS with repairs R-SG-1..R-SG-10.** Every [proved] claim checks: Lemma K1, Propositions C1, C2, C4, Theorem C3 and its instance (rounded values corrected), Lemmas DL and PC, Theorem DN, Corollaries DN1–DN2 as formulas. The no-go is genuine: the cluster pairs are in `C_506(L)`, near-twins with `gcd = 1`, `k = 1`, R1 and R2, refute the target as posed, and are not residual. The one real error is the factor-2 mismatch in `c_m` of near-twin-residual §3. Whether the residual is empty remains open.

## Ledger

**Question:** Audit spread-gain-506.md (Lemma K1; the no-go family; Lemma DL; Theorem DN, Lemma PC, Corollaries DN1–DN2; Proposition LF; labels) and the `c_m` of near-twin-residual §3.

**Result:** All proved claims hold; the no-go refutes `(1 + beta) Gamma <= c_1 C N Phi` for near-twins with `gcd = 1`, `k = 1`; count-only tests lose a factor of about `M2^m/(4 v5 m^2)`; `c_m` should be `lambda^{2m}/(288 m (1 + m^2))`; three instance bounds were rounded up; failed approach (d) is unproved.

**Epistemic class:** independent audit; proofs re-derived by hand; exact finite checks; rational constants with a rigorous `ln 2` bracket; DN1 grid with rigorous pairing; `L = 9` tables in floating point. Not Lean-checked.

**Evidence:** note's verifier `OK: 12481` (`--mutate` 998 failures); audit checker `OK: 146245` (sha256 `a3daf4d91827a5d8b8856f0c821bc7977fc83e90f47e55db9b701dc7133f1596`; `--mutate` 159 failures).

**Failed approaches:** weakening Lemma DL(2)'s 32 to 2 is not caught on small cases (loose, not wrong); no non-singleton cluster fibre found below `L = 2^{m-1} + 1` in four cases.

**Recommended next packet:** (a) apply R-SG-1..10 (done); (b) pattern-count dilution and defect-pattern scores certifying the cluster family through the two-point route; (c) optionally an analytic proof of the DN1 counts replacing the grid.

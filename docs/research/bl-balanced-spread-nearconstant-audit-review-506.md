# Independent audit/review: bl-balanced-spread-nearconstant-audit-506

Audit target: `docs/research/bl-balanced-spread-nearconstant-audit-506.md`
Target verifier: `docs/research/verify_506_bl_balanced_spread_nearconstant_audit.py`
Independent verifier: `docs/research/verify_506_bl_balanced_spread_nearconstant_review.py`
Branch: `research/506-s51-bl-balanced-spread-nearconstant-review-20261230` (base `origin/optimal-noisy`, `ab3cc3b58`)
Scope lock: #506 milestone 2, exactly `epsilon = 1/20`, whole `n` iid uniform-start oriented reads of common length `L`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown `h >= L >= 2`, branching allowed, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing/output.

This review does **not** claim milestone 2 completion, no general lower bound, and no result outside `epsilon = 1/20`.

## Checks run

- `python3 -I docs/research/verify_506_bl_balanced_spread_nearconstant_audit.py` — PASS (exit 0).
- `python3 -I docs/research/verify_506_bl_balanced_spread_nearconstant_audit.py --mutate` — FAIL as expected (exit 1: mutated `K1N` gamma and mutated RC-N anchor).
- `python3 -I docs/research/verify_506_bl_balanced_spread_nearconstant_review.py` — PASS (exit 0).
- `python3 -I docs/research/verify_506_bl_balanced_spread_nearconstant_review.py --mutate` — FAIL as expected (exit 1).
- `python3 scripts/check-research-docs.py` — PASS.

## Per-item verdicts

1. **Theorem SNC / COP exact statements, home classes, constants, failure, O(nL), Lambda caps — PASS.**
   `H_N(L)` / `H_T(L)` / `H_COP(L)` are scoped to `L >= 400`, `2 <= f,r <= L/8`, UD, and `P_L=C_506(L)` at `h=L` (Lemma 1.1). Theorem SNC states `c_N(Lambda)=2.1 x 10^10 Lambda`, raw-complete on `H_N(L) ∩ {lambda(L) <= Lambda}` with failure at most `3*2^{-u-2}` for `n >= c_N(Lambda) N*(L,L,2^-u)`, and worst-case `kappa n L + O(nL+L)` word operations with `O(log(nL))`-bit integers. Theorem COP states `c_COP(Lambda)=3.93 x 10^11 Lambda`, same failure bound and O(nL) shape on `H_COP(L) ∩ {lambda(L) <= Lambda}`. Corollary SNC-I/F gives direct cap `L <= Lambda` and FFT cap `log2 L <= Lambda` (FFT conditional/standard). With `c_q=2^4140` (SHORT), `Lambda_N=floor(2^4140/(2.1e10)) >= 2^4105` and `Lambda_COP=floor(2^4140/(3.93e11)) >= 2^4101`; the independent verifier confirms both floor inequalities. Guard arithmetic is consistent: `readsN<=44.1546`, `callsN<=209.7340`, `readsCOP<=263.9532`, `callsCOP<=3928.2377` (safe ceilings `44.16/209.74/263.96/3928.24`), giving `c_N,c_COP` unchanged.

2. **Lemma VB touch counts for type T, d0=1 anchor (tau3), guard arithmetic, "only pair stage all-lag" — PASS with repairs applied (R-1,R-2,R-5).**
   Lemma VB's `|U-U|`/touch formulas give the table rows used: B1(T) pairs `|U-U|=13`, tau3 lag-1 `|U-U|=5`, sum chiT `|U-U|=3`; B2(T) anchored chiT-chiT-M `|U-U|<=21`, tau3-M when `d0==1` `|U-U|<=13`, labelled 4-window/3-window `|U-U|<=13` and mean-zero background (no defect touch term needed for the chosen `RHO^4/RHO^3` moments). The `d0==1` anchor is correctly special-cased: busy window `{0,1,2}` and tau3 at lag 1 are used (Lemma U(T1/T2), RC(T), algorithm/notes). The target verifier now checks exact type-T anchored labelled 3-window/4-window means and variances (3730 total B/C cases); this closes the previous coverage gap where the note claimed these windows but the verifier checked only anchored off-window triples.
   "Only the pair stage all-lag" is true in the intended SNC-N sense: B1 must inspect all lags to find `d0` with `c^(d)=1`; after `d0` is known B2 can be evaluated on `D` only by direct `O(L)` sums (the note states this explicitly), so no B2 all-lag pass is required. The review keeps this scoped (SNC-COP B0 is an all-lag stage over `s`; B2 as written uses 6 AC calls but is not logically required to be all-lag once `D` is small).

3. **Lemma RC reconstruction, BIS/NZ, MULT, COP-RUNS, LOGTRADE, QS, Lemma 1.1 — PASS.**
   RC(N)/(T): uniqueness of the UD pair forces anchored triple/labelled-window counts to read out `rot_{p0}S` / `rot_{t0}W`; brute force checks pass (60290 N cases, 17100 T words). BIS/NZ: prime-L DFT nonvanishing argument is standard/cited (Lam-Leung) and the verifier covers small exact cyclotomic cases; composite collisions are reported at `L=12,14` as stated; colored 3-deck completeness is checked at `L=7`. MULT is exact (permutation of uniform start + independent channel). COP-RUNS is the exact coset-break identity. LOGTRADE is the direct guard arithmetic. QS is correctly restricted to the chi-quadratic class and includes the fixed-letter quadratic counterexample (larger SNR), so the consequence is scoped to chi-quadratic/null-variance-at-least-`s0^2` forms; this is not a universal quadratic obstruction.
   Lemma 1.1 UD=>primitive and the half-circle/Sidon/two-defect cases check out; the no-UD aperiodic examples (`{0,1,2,3}` at `L=6`, QR mod 11) are reproduced.

4. **SPREAD2 / concrete witnesses / finite instances — PASS.**
   `L=262147` is prime (`2^18+3`), `klog(L)=55`, `x1=131000`, `P={0,x1}` has UD at distance `131000` and `f=2<=L/8`; hence SPREAD2 is in `H_N(L)`. Under `g*=131000`, image is `{0,1}` so `S o mu_{g*}=C C A^{L-2}` and SPREAD2 is in `H_COP(L)`. The direct/FFT length-cap statement is only the corollary cap (`L<=2^4105` direct, `log2 L<=2^4105` FFT, conditional FFT), not a uniform claim; SPREAD2's own length `262147` is far below the direct cap. The odd near square at `L=401` (`tau0=90`, `D(S,200)=4`, `g*=200`, no once-occurring klog-window) and 4-run word / random SPREAD UD trials / NZ collisions / mirror pairs / simulation are all reproduced by the target verifier.

5. **Verifier correctness, mutation coverage, hidden assumptions, arithmetic slips, overclaims — PASS after repairs (R-1..R-9).**
   The audited verifier was strong but had concrete defects/coverage gaps: `is_prime` could return True for some odd composites because the Miller-Rabin witness loop lacked a final `return False` after exhausting bases; sec_BCD omitted exact labelled type-T 3/4-window mean/variance checks despite the note claiming them; mutation description in the note omitted the RC-anchor mutation; note/table typos (`144 labelled 3-windows` should be `4-windows`, N AC ceiling `263.96` should be `209.74`, statistics count 868). Hidden assumptions remain explicit in the note: FFT is a standard conditional import; Lam-Leung is imported; map-v2-only claims are marked unaudited/unmerged in this worktree; no milestone-2/uniform closure is claimed.

## Repairs applied

- **R-1 (note typo, low):** `B2 (T)` table row corrected from "at most 144 labelled 3-windows..." to "at most 144 labelled 4-windows (36 labelled 3-windows if `d0 = 1`)".
- **R-2 (note arithmetic text, low):** §10 [D] safe-ceiling text corrected from `44.16 and 263.96 for N` to `44.16 and 209.74 for N`; COP remains `263.96 and 3928.24`.
- **R-3 (note mutation text, low):** §10 mutation description now states both mutated choices (K1N gamma and RC-N anchor rule).
- **R-4 (verifier correctness, medium):** restored `return False` in `is_prime` Miller-Rabin composite branch.
- **R-5 (verifier coverage, medium):** added exact labelled type-T 3-window (`d0==1`) and 4-window (`d0!=1`) mean/variance checks in `sec_BCD`; case count is now 3730.
- **R-6 (note coverage count, low):** updated 868 -> 3730 statistic-count mentions.
- **R-7 (note proof hygiene, low):** restored missing proof end markers and the Lemma U proof sentence removed by audit drift.
- **R-8 (note provenance label, low):** restored `[imported]` label on the Lemma S convention line.
- **R-9 (note formatting, low):** marked QS scope/counterexample heading as bold for consistency.

## Residual risks / not audited as closure

- FFT `O(L log L)` exact-convolution word-RAM details remain an imported standard assumption (direct correlation path is proved).
- Lam-Leung (Lemma NZ(c)) remains an imported literature fact; verifier checks small cases only.
- No claim is made that SPREAD2 is inside the direct cap in a practically relevant sense beyond the formal constant calculation; the uniform `O(nL)` question remains open.
- The note remains research-only / not Lean-checked; this review does not promote it to milestone-2 closure.

## Overall

**PASS with repairs (R-1..R-9 applied in this worktree).** No theorem-breaking mathematical error found in Theorems SNC/COP, Lemma VB/RC/BIS/NZ/MULT/COP-RUNS/LOGTRADE/QS/Lemma 1.1 under the stated scope. The main concrete defects were verifier/doc drift: a broken `is_prime` rejection path, missing type-T labelled-window coverage, and small arithmetic/text typos.

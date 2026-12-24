# Independent audit: blcheap-506.md (B=L cheap rounded-likelihood contest, #506 D24(c), exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `docs/research/blcheap-506.md` and `docs/research/verify_506_blcheap.py` at `ac01efef996de38e6545b28521d8c45b9f5c45a6` (`origin/research/506-s51-blcheap-20261224`), audited on `research/506-s51-blcheapaudit-20261224` (merged with `origin/optimal-noisy`).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`, `B = L = h >= 2`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h,B`, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n>=1`).

## Method

Read the target note and verifier from scratch against the cited repaired/audited notes: scope lock; [near-twin-narrow-506.md](near-twin-narrow-506.md) (Lemma S, PASS R-NT-1..R-NT-9); [tournament-bgl-506.md](tournament-bgl-506.md) (Lemma R / TOUR2_B, PASS R-BG-1..R-BG-10); [tournament-composition-506.md](tournament-composition-506.md) / TC §4.4 (PASS R-TC-1..R-TC-8); [nearpercontest-506.md](nearpercontest-506.md) + [nearpercontest-506-review.md](nearpercontest-506-review.md) (R-NPC-1..R-NPC-4); [m2-gap-map-506.md](m2-gap-map-506.md). Re-derived the budget/eta/threshold arithmetic, the Lemma-S crossover, the two-sided Markov/Chernoff/TC form, and the word-RAM cost. Ran the target verifier (default and `--mutate`) and wrote an independent audit verifier [verify_506_blcheap_audit.py](verify_506_blcheap_audit.py) (stdlib only, no code reuse).

## Item-by-item verdicts

### 1. Cheap-phase constants/threshold arithmetic (D_B >= 3e-6 at C=3e14 from X5(4), Lemma R; near-twins need L>380 by Lemma S) and scoped to B=L — **PASS after repair R-BLC-1**

Budget (correct): X5(4)/E07 gives `N*(L,L,delta) >= 10^-8 * L * (t+ln L)`. With `C=3*10^14`, `n >= C*N*` gives `n_2 >= n/2 >= 1.5*10^6 * L * (t+ln L)`, hence `m' = floor(n_2/L) >= 1.5*10^6 * (t+ln L) - 1`. This is exactly the B=L X5(4) specialization (not the B> L X5(2) route).

Eta/threshold (correct): `delta'' = delta/(8*e*k) >= 2^{-t}/(128*e)` (k<=16), so `eta <= t*ln 2 + ln(128*e) <= 5.852030... + 0.693147*t` and `1.5*eta+0.5 <= 9.27805 + 1.03972*t <= 4.14*t` for `t>=3` (endpoint `t=3,k=16`: `1.5*eta+0.5 = 12.397... < 12.42 = 4.14*3`). Therefore `m'*D_B >= 1.5*eta+0.5` is sufficient once `D_B >= D_thr(L,t) = 4.14*t/(1.5*10^6*(t+ln L)-1)`.

Uniform constant (correct, proof repaired): the true claim `D_thr(L,t) < 2.76*10^-6` for all `L>=2,t>=3` holds (cross-multiply: `4.14*t*1.5*10^6 < 4.14*(1.5*10^6*(t+ln L)-1)` iff `0 < 4.14*(1.5*10^6*ln L - 1)`, which holds since `ln L >= ln 2`). The limit as `t->infinity` at fixed `L` is `4.14/1.5*10^6 = 2.76*10^-6` from below. The looser convenient constant `3.0*10^-6` is therefore also sufficient.

**R-BLC-1 (repaired in note).** The proof text dropped `ln L` and obtained `4.14/(1.5*10^6 - 1/3) = 2.7600006...*10^-6`, then incorrectly stated "this is <= 2.76*10^-6 in the exact decimal sense used here" (false as written: 2.7600006e-6 is not <= 2.76e-6). The actual bound is `< 2.76*10^-6`; the dropped-ln-`L` intermediate is only a weaker upper bound. Repaired the proof to use the cross-multiply argument and documented the weaker dropped-ln-`L` bound in the audit verifier.

Lemma S crossover (correct): Lemma S (R-NT-1..R-NT-9) gives `D_B(q_S,q_g) >= lambda^2/(2*L^2) = (98/225)/L^2 >= 0.435555/L^2` for distinct same-length rotation classes in `C_506(L)`, `B=L`. Thus `D_B >= 3.0e-6` is guaranteed when `0.435555/L^2 >= 3.0e-6`, i.e. `L^2 <= 145185`, `L <= 381` (so below 3.0e-6 needs `L >= 382`, i.e. `L>380`). For the sharper uniform constant 2.76e-6: `L <= 397` / needs `L >= 398`. For the exact non-uniform `t=3` threshold: `L=709` satisfies `8.66464e-7 >= 8.65760e-7` and `L=710` fails (`8.64025e-7 < 8.65632e-7`), so the exact `t=3` crossover is `L >= 710` for possible near-twins below `D_thr(L,3)`. All scoped to `B=L`.

### 2. Two-sided TC §4.4 form / cost claim — **PASS with minor clarity repair R-BLC-2**

Two-sided TC form (mathematically correct): `|Lambda^ - Lambda| <= 1` (Lemma R, R-BG-2/3) gives `Lambda^(S,g) <= 0 => Lambda(S,g) <= 1` and `Lambda^(g,S) < 0 => Lambda(g,S) < 1`. The standard min-sum bound gives `Pr_S[Lambda(S,g) <= 1] <= e * sum_y min(P_S^{m'}(y), P_g^{m'}(y))` and symmetrically `Pr_g[Lambda(g,S) <= 1] <= e * sum_y min(P_S^{m'},P_g^{m'})`. Since `phi=0` is `Lambda^(S,g) <= 0` and `phi=1` is `Lambda^(S,g) > 0` iff `Lambda^(g,S) < 0` (a subset of `Lambda(g,S) <= 1`), the TC §4.4 two-sided form follows: `Pr_S[phi=0] + Pr_g[phi=1] <= 2e * sum_y min(P_S^{m'},P_g^{m'})` (`C'=2e`, `C''=1` on the `m'` reads). This matches R-TC-6 / R-NT-4 / Corollary LT-TC of nearpercontest (R-NPC).

**R-BLC-2 (minor, noted).** Proposition 4.2 writes `Pr_g[Lambda^(g,S) <= 0]` for the g-side event but the phi=1 event is the strict `Lambda^(g,S) < 0`; the stated `<=0` bound is still true (larger event, same `Lambda(g,S) <= 1` implication) and the final TC conclusion is unaffected. A clearer phrasing would use `<0` for phi=1 / `<=1` for the real-log event.

Cost (correct): one read-log term is `O(L^2)` word operations by direct `L` rotations times `L` comparisons/arithmetic; `m'` reads give `O(m' * L^2) = O((n_2/L) * L^2) = O(n_2 * L) = O(nL)` per pair. Lemma R gives `O(m'*(|g|+|g'|)*L)=O(m'*L^2)=O(nL)` plus one-time `o(nL)` preprocessing. Over `k-1 <= 15` opponents / `O(k^2)` pairs this is `O(k^2*nL)=O(nL)` (`k<=16` fixed). Word-RAM model is scoped as in the project (`Theta(log(nL+2))` bits).

### 3. Finite computation/verifier pinned/non-vacuous — **PASS**

Target verifier [verify_506_blcheap.py](verify_506_blcheap.py): stdlib only, pinned total `3114` checks, no vacuous-pass structure observed (every check function returns a count and asserts conditions; main asserts the exact total). Default run: `OK: 3114 checks passed; peak_rss=12.9MB`. Mutation mode: `OK: mutations caught (6)` (catches too-tight 2.759e-6 bound, off-by-one crossover L=710 at t=3, wrong budget coefficient 1.4e6, antisymmetry break, dropped +1 in Chernoff exponent, wrong L<=400 / 3.0e-6 claim). The verifier's bound check uses the weaker `2.760001e-6` dropped-ln-`L` form; this is safe but looser than the true `<2.76e-6` claim (R-BLC-1/R-BLC-3).

**R-BLC-3 (verifier weakness, noted).** `check_uniform_threshold` checks `v < 2.760001e-6` rather than the stronger true `v < 2.76e-6`, and its Mutation A frames 2.76e-6 as "real limit" in a way that could obscure the strict `<2.76e-6` property. It does not catch the note's wrong "exact decimal sense" proof step. The independent audit verifier checks the stronger true bound and the dropped-ln-`L` proof gap explicitly.

### 4. Scope/honesty (open near-twin band stated; no leaf/milestone closure; exactly epsilon=1/20; no new axiom/sorry/admit) — **PASS**

The note states status "proved here ...; not independently audited, not Lean-checked", scope lock to [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), exactly `epsilon=1/20`, `B=L=h>=2`, no leaf label change, milestone 2 not claimed. Section 5 states the open B=L near-twin band below `D_thr(L,t)` (large `L`) and the profile/log-evaluation obstruction (not read budget), and explicitly disclaims non-SEP*/close-pair large-D_B claims and O(nL) worst-case closure for large-L near-twins. No axiom/sorry/admit, no Lean change.

### 5. Run target verifier and provide independent audit verifier — **PASS**

Target verifier run (this audit): `python3 -I docs/research/verify_506_blcheap.py` -> `OK: 3114 checks passed; peak_rss=12.9MB`; `python3 -I docs/research/verify_506_blcheap.py --mutate` -> `OK: mutations caught (6)`.

Independent audit verifier (new, stdlib only, no code reuse): [verify_506_blcheap_audit.py](verify_506_blcheap_audit.py). It independently checks X5(4) budget arithmetic, eta endpoint/inequality, the true uniform threshold `D_thr(L,t) < 2.76e-6` by cross-multiply, the dropped-ln-`L` proof gap, 3.0e-6/2.76e-6/exact-`t=3` crossovers, the Lemma-S constant, small exact Markov/Chernoff and two-sided min-sum bounds, antisymmetry, and the O(nL) cost identity. Run: `python3 -I docs/research/verify_506_blcheap_audit.py` -> `OK: 2687 checks passed; peak_rss_mb=10.6`.

## Required checks

- `python3 docs/research/verify_506_blcheap.py`: PASS (`3114` checks, peak 12.9 MB).
- `python3 docs/research/verify_506_blcheap.py --mutate`: PASS (`6` mutations caught).
- `python3 docs/research/verify_506_blcheap_audit.py`: PASS (`2687` checks, peak 10.6 MB).
- `python3 docs/research/verify_506_m2_gap_map.py`: PASS (`OK: 1788 gap-map checks passed`).
- `python3 scripts/check-research-docs.py`: PASS (`research documentation integrity checks passed`).

## Repairs

- **R-BLC-1 (proof arithmetic, applied to note):** repaired Proposition 2.3 proof to prove the true uniform bound `D_thr(L,t) < 2.76e-6` by cross-multiplication (keeping `ln L`), instead of dropping `ln L` and incorrectly claiming the resulting `2.7600006...e-6` is `<= 2.76e-6`.
- **R-BLC-2 (clarity, noted):** Proposition 4.2 g-side event written as `Lambda^(g,S) <= 0` while phi=1 is strict `<0`; bound is harmlessly stronger and conclusion unchanged.
- **R-BLC-3 (verifier weakness, noted):** target verifier checks the weaker dropped-ln-`L` 2.760001e-6 bound and misses the R-BLC-1 proof-text issue; audit verifier checks the stronger true bound.
- **R-BLC-4 (independent audit verifier, added):** added [verify_506_blcheap_audit.py](verify_506_blcheap_audit.py) (stdlib only, no code reuse).

## Scope statement

This audit does not claim milestone 2, does not change any leaf label, and does not claim an O(nL) worst-case contest for the B=L large-L near-twin band. It confirms the B=L cheap rounded-likelihood specialization (budget, threshold, Lemma-S crossover, TC two-sided form, O(nL) cost) after the small R-BLC-1 proof repair.

## Ledger

**Question:** Is blcheap-506.md mathematically correct and honest as a B=L cheap rounded-likelihood contest note (D24(c), exactly epsilon=1/20)?

**Result:** PASS with repairs R-BLC-1..R-BLC-4. The X5(4) budget, eta/threshold arithmetic, Lemma-S crossover (`3.0e-6 => L>=382`; `2.76e-6 => L>=398`; exact `t=3` non-uniform crossover `L>=710`), TC-compatible two-sided rounded-likelihood form, and `O(nL)` cost claim are correct and scoped to `B=L`. The uniform bound `D_thr(L,t) < 2.76e-6` is true; the note's dropped-ln-`L` proof step was repaired (R-BLC-1). The large-L near-twin band remains open and is stated as open.

**Epistemic class:** audited elementary specialization/cost/budget calculation from audited ingredients (X5(4)/E07; Lemma S R-NT-1..9; Lemma R R-BG-1..10; TC R-TC-1..8 / R-NT-4).

**Assumptions:** #506 scope lock; exactly `epsilon=1/20`; `B=L=h>=2`; unknown `h,B`; uniform-start iid substitution reads; word-RAM `Theta(log(nL+2))` bits; cited audited ingredients as listed.

**Evidence:** repaired [blcheap-506.md](blcheap-506.md); [blcheap-506-review.md](blcheap-506-review.md); [verify_506_blcheap.py](verify_506_blcheap.py); [verify_506_blcheap_audit.py](verify_506_blcheap_audit.py); target verifier default+mutate; audit verifier; gap-map and research-doc checks.

**Failed approaches / not claimed:** no B=L large-L near-twin closure; no O(nL) contest for all near-twins; no non-SEP*/close-pair large-D_B claim; no leaf/milestone closure.

**Recommended next packet:** independent audit of this review if needed; then the large-L B=L near-twin/profile-log-evaluation obstruction isolated by nearpercontest-506 §6 (large-gcd near-periodic shifts / profile computation), keeping the TC-compatible rounded-likelihood reduction as the fixed test shape.

Overall for merge into `optimal-noisy`: **PASS with repairs R-BLC-1..R-BLC-4 (applied on this audit branch); B=L large-L near-twin band remains OPEN.**

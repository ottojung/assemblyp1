# Repair record for Theorem S of the shift-mass note (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **repair record for
[x10-shiftmass-506.md](x10-shiftmass-506.md) on branch
`research/506-s50-shiftmassfix-20261215`, based on
`origin/research/506-s50-shiftmassaudit-20261215` (tip `38c5b932`) with
`origin/optimal-noisy` merged in first. Not Lean-checked; this repair has
not been independently audited. O4 stays OPEN.**

Companion exact checker:
[verify_506_x10_shiftmass_repair.py](verify_506_x10_shiftmass_repair.py)
(exact `Fraction` arithmetic; rational log bounds; no floating point in
any decision).

## Audit items answered

The audit is [x10-shiftmass-audit-506.md](x10-shiftmass-audit-506.md).
Its verdicts were: identity PASS, located bound PASS, FKG-free vote
margin PASS, `N_q` PASS, `O(nL)` PASS, `S451` PASS with repairs,
Theorem S interface PASS with repair, and the failure bound
`<= 2^-u` **FAIL** (a proof gap, no counterexample).

| Audit item | What was wrong | Repair in the note | Verifier |
|---|---|---|---|
| Section 4.3, FAIL: Bernstein denominator drops the factor `M = L/h` on `B_m`; with only `Var X <= (L/h) E X` the `m = 1` exponent at `L = 400, u = 3` is exactly `12 < 23.4106...`; the displayed `m = 2` formula falls below target at `L = 1517`; `B_2(L) > 1/4` for `L >= 1677` | The `E3` concentration was not proved, and not uniformly in `L` | New Lemma 4.2a proves the sharper second moment from the definitions: for a word `w` with least partial period `h` (here `h` is a property of `w` alone), `E[X^2] <= (33 - 2h) E X + (E X)^2`, hence `Var X <= (33 - 2h) E X` (condition on the read start; disjoint windows are independent given the start, intersecting windows at distance `< h` have joint probability `0`, the remaining intersecting partners number at most `2(16-h)`). Lemma 4.2b gives `h >= h_min(m)` per class `m` (chain-length subset sums). Bernstein is then applied class by class with `B_eff(m,L) = min(B_m(L), 3/16)` (resp. `3/16` for `m = 1` from `(S3)`), so `B_2(L) > 1/4` is harmless and `B_m(L)` is used only below the cap. Uniformity in `L` is by the cap/finite split of Section 4.2: `K_{m,L} >= Kcap_m(L)` for all `L`, `Kcap_m` increasing to `3 h_min(m)`, thresholds `L1(m) <= 2730`, and exact evaluation of `K_{m,L}` at every integer `L` in `[400, L1(m))`. The union is per class (`N_m` words, budget `2^{-(u+7)}` each, `16` classes totalling `2^{-(u+3)}`). | [B] |
| Section 3 minor gap / Section 4.4: the Hoeffding expectation in (4.4) was used as if `E[G_r - V_r] >= n(R_0 - 1/4)` held unconditionally, while Lemma 2.4 was proved on the chain-passing event | The `(4.4)` expectation was conditional | Lemma 2.4 is restated and proved for the oracle localisation (true `{W_j}` anchor set), unconditionally; the events `E4°`, `E5°` are defined for the oracle votes. On `E1 cap E2 cap E3` the decoder's localisation and votes coincide with the oracle ones, and the failure probability is bounded by the sum of the five unconditional complementary probabilities. No FKG step is used. | [A], [C], [D] |
| Section 4.1: the words "promise-certified" overclaimed Definition P (which also needs `(P-sound)` for every truth) | Interface wording | Retained the audit repair already applied to the audited note: Theorem S claims only `(P-complete)` on `H_SM` at the slice `B = L`; `(P-sound)` for every truth is not proved and `H_SM` membership is not tested by the decoder (the spectrum-side conditions `(S2)`, `(S3)` are promises; only the read-side tests are run). | [F] |
| Section 4.2: `44(3+2/3)` printed as `162.67` | Arithmetic slip (the `N_q` inequality itself was correct) | Retained the corrected value `484/3`; the repair verifier checks `160 <= 484/3` and the slope. | [C] |
| Section 5: minimum `A_dag` weight printed as `0.054671...` | Wrong truncation | Retained `0.054680...` (`51023908327/933120000000`); rechecked exactly. | [E] |
| Section 7: defects in the original verifier (floating-point log decisions; the hit-span toy built wrapping windows of the wrong length; the budget check tested a different sum) | The old verifier could not be reused as evidence for the repaired proof | New repair verifier: every log comparison uses rational series/atanh bounds with explicit remainders; the hit-span toy uses the corrected wrapping window; the budget is checked as `(15/16) 2^-u <= 2^-u`. The old verifier is still in the tree for provenance and is no longer cited as evidence for the concentration steps. | [A]--[F] |

## What did not change

* The definition of `H_SM` (conditions `(S1)`--`(S3)`), the decoder
  `ANCHOR-SM`, `N_q = 32L(u+2)`, the comparison constant
  `C_0 = 4.4 x 10^9`, `L >= 400`, `u >= 3`, and the `<= 2^-u` failure
  bound are all identical to the pre-repair statement. **The repaired
  statement is therefore not weaker than the original: it is the same
  statement, now with a complete proof.** No weakening of `(S3)` and no
  increase of `N_q` was needed.
* `S451` membership was rechecked under the unchanged definition by the
  repair verifier block [E] from the literal word: `R(S451) <= 1/4`,
  competing `c`-word means `<= 0.076537... <= 3/16`, `Phi_16 = 2`,
  `k* = 19`, so `S451 in H_SM` outside `H^(16)` as before.

## What the repaired proof does and does not establish

* It proves Theorem S exactly as stated: `(P-complete)` on `H_SM` at
  `B = L`, with proved failure `<= 2^-u` for every `L >= 400` and
  `u >= 3`, worst-case `O(nL)`, and `N_q <= 4.4 x 10^9 N*(L,L,2^-u)`
  uniformly.
* It does not prove `(P-sound)` for every truth, a slice `(P-complete)`
  beyond `H_SM`, anything for `B > L`, a bound on the `R > 1/4` part of
  `U \ E_16`, or any lower bound. O4 stays **OPEN** as a leaf.
* The finite-range evaluations in verifier block [B] (every integer
  `L` with `400 <= L < L1(m)`) are exact computations forming part of
  the proof of the uniform exponent, combined with the proved
  monotonicity in `L` and `u`; they are not sampling evidence. The toy
  enumerations in block [D] are evidence for the displayed instances
  only.

## Ledger

- **Question.** Repair Theorem S of the shift-mass note so that
  `(P-complete)` on `H_SM` holds with a proved failure bound `<= 2^-u`
  for every `L >= 400`, `u >= 3`, answering the audit FAIL.
- **Result.** Done with the statement unchanged: sharper second moment
  proved from the definitions and the `E3` exponent redone uniformly
  (per-class least periods, `(S3)` cap, cap/finite split at `L1(m)`);
  step (4.4) made unconditional via oracle localisation. `S451`
  rechecked under the unchanged definition. O4 stays OPEN.
- **Epistemic class.** Analytical proof with exact finite verification;
  not Lean-checked; the repair itself is unaudited.
- **Assumptions.** Exactly `eps = 1/20`; slice `B = L`; `L >= 400`;
  `u >= 3`; the audited imports of the note's Section 1.
- **Evidence.** Repaired note Sections 2--5;
  [verify_506_x10_shiftmass_repair.py](verify_506_x10_shiftmass_repair.py)
  blocks [A]--[F].
- **Failed approaches.** The crude bound `Var X <= (L/h) E X` (fails
  `m = 1` with exponent `12`); the capped bound `B <= 3/16` alone
  (insufficient at `L = 400` for most `m >= 2`); weakening `(S3)` or
  raising `N_q` (not needed).
- **Recommended next packet.** Independent audit of this repair; then
  the `R > 1/4` part of `U \ E_16`, the `U \ SING` parts, and full slice
  `(P-sound)`.
- **Branch and commit.** `research/506-s50-shiftmassfix-20261215`,
  based on `origin/research/506-s50-shiftmassaudit-20261215` with
  `origin/optimal-noisy` merged in; signed commits per `AGENTS.md`.

# Independent audit: o8-upper-506.md (O8 / X5(5) proxy packet)

**Date:** 2026-12-23
**Branch:** `research/506-s51-o8upperaudit-20261223`, based on
`origin/research/506-s51-o8upper-20261223` and merged with
`origin/optimal-noisy`
**Audit target:** [o8-upper-506.md](o8-upper-506.md) and
[verify_506_o8_upper.py](verify_506_o8_upper.py) at
`f8f8c0ba6041ccf998b17b6d0c35ca960393e636`
**Scope lock:** exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rate, no general lower bound, no milestone-2 completion.

## Method

I read the scope lock, [m2-gap-map-506.md](m2-gap-map-506.md) §0 and the
O8/E08 entry, [composition3-promise-506.md](composition3-promise-506.md) §1.2
and §X5, [clean-operational-minimax-506.md](clean-operational-minimax-506.md)
("Exact statement", "Operational model"), [m2-plugin-506.md](m2-plugin-506.md)
with [m2-plugin-506-review.md](m2-plugin-506-review.md) (R-M2PL-1..6), the
Lemma Upoly source [psound-wide-506.md](psound-wide-506.md) §4.1 with
[psound-wide-audit-506.md](psound-wide-audit-506.md) (R-W4), and the
`c_B = 1/52500` bookkeeping of [b-gt-l-audit-506.md](b-gt-l-audit-506.md).
I then checked the target note from scratch, looking for counterexamples to
every displayed inequality and for quantifier and confidence-encoding slips
in `B` and `delta`. I wrote an independent exact verifier,
[verify_506_o8_upper_audit.py](verify_506_o8_upper_audit.py) (standard
library only, own certified `ln` enclosures, no shared code, `21894` checks),
which checks the concrete finite claims and the arithmetic of the repairs.
The four repairs R-O8U-1--R-O8U-4 are applied to the target note on this
branch.

## 0. Verdicts

| Item | Verdict |
| --- | --- |
| 1. Explicit piecewise `N~`, junction monotonicity, `B_hat` | **PASS with repair** (R-O8U-1) |
| 2. Constant `912` and Lemma 3 | **PASS with repair** (R-O8U-3) |
| 3. Two-sided proxy statement honest | **PASS with repairs** (R-O8U-2, R-O8U-4) |
| 4. Exactly `epsilon = 1/20`; no axiom/sorry/admit; no milestone claim | **PASS** |
| 5. Verifier pinned and non-vacuous; independent audit verifier | **PASS** |

In the gap map (E08 keeps its `OPEN` label):

> Independent audit `o8upperaudit-20261223` (2026-12-23), [o8-upper-506-review.md](o8-upper-506-review.md) §0. Verdicts (audit verifier [verify_506_o8_upper_audit.py](verify_506_o8_upper_audit.py), `OK: 21894 exact audit checks passed`, no shared code): overall **PASS with repairs** (R-O8U-1--R-O8U-4); O8 remains **OPEN**, E08 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`.

## 1. Piecewise `N~`, the junctions and `B_hat`

**Verdict: PASS with repair R-O8U-1.** `N_mid`'s junction is Lemma 2 and
is correct; `N_low`'s junction is correct; `N_high`'s junction is not, but
its monotonicity is never used. Lemma 3's `B_hat` closed form is correct.

- **`N_mid` junction (Lemma 2).** For `L >= 2` and `s >= 3`,
  `15000 L(s+ln L) <= 912 (L+1)^4 s/L`. Dividing by `15000 L s` gives
  `(1+ln L/s) L^2/(L+1)^4 <= 38/625`, and `f(L) = (1+ln L/3)L^2/(L+1)^4`
  dominates the left side. The split is correct: for `L >= 8`,
  `ln L <= L-1` gives `f(L) <= (L+2)/(3L^2) <= 10/192 < 38/625`
  (`L^2/(L+1)^4 <= 1/L^2`, and `(L+2)/L^2` is decreasing for `L >= 2`);
  for `2 <= L <= 7` the exact values are all below `38/625`, the largest
  being `f(2) = 0.06079254...` with margin `> 7.4 x 10^-6`.
- **`912` is least.** At `L = 2`, `s = 3`,
  `15000*2*(3+ln 2) = 110794.415... > 911*81*3/2 = 110686.5`, while
  `912*81*3/2 = 110808`; and `912` holds everywhere by Lemma 2. Exact.
- **`N_low` junction.** `10^-8 L(s-1+ln L) <= (1/52500)(L+1)^4(s-1)/L`
  holds; the worst point is `L = 2`, `s = 3`, where the right side is about
  `10^5` times the left.
- **`N_high` junction (R-O8U-1).** The note's sentence "the other two jump
  up there" is false for `N_high`: at `L = 2`, `s = 3`,
  `15000*2*(3+ln 2) = 110794.4... > 4*3^4*6 = 1944`, and at `L = 10`,
  `s = 4`, `15000*10*(4+ln 10) = 945387.7... > 4*11^4*15 = 878460`. It does
  hold at `s = 3` for `L >= 15`, and for `L >= 15` its `s`-slope
  `15000L - 4(L+1)^4` is negative, so it holds there for every `s >= 3`;
  but no use of `N_high` monotonicity exists in the note or in the
  composition. Repair: the sentence now claims monotonicity only for
  `N_mid` and `N_low`, with the counterexample recorded.
- **`B_hat` (Lemma 3 items 1-2).** The first branch condition is exactly
  `n >= K' N_mid(L+1,L,s)`; `r4(nL/(K' A_+ s))` is then the largest `B`
  with `K' N_mid(B,L,s) <= n` on `B > L`, and the junction puts `B = L`
  below it. The conservative `hi` test is the safe direction and is
  documented; `B_hat` is not the literal maximum inside the `ln` window,
  but item 2 only needs `B <= B_hat` under Proposition R's hypothesis,
  which is proved. My audit verifier compares the closed form with an
  independent brute-force maximum on a grid (all three cases
  none / `L` / big occur) and checks the agreement outside the window.
  `O(log(nL) + log L) <= O(nL)` for `n >= 1`, `L >= 2`.

## 2. The constant `912` and Lemma 3

**Verdict: PASS with repair R-O8U-3.** The arithmetic of `912` is
correct, and Lemma 3 items 1-2 are correct. Item 3's last conclusion needs
the proxy constant, not an unspecified `X5(5)` constant.

- Every hypothesis feeding `912` was checked: `s >= 3`; `ln L <= L-1`;
  `L^2/(L+1)^4 <= 1/L^2`; monotonicity of `(L+2)/L^2`;
  `10/192 < 38/625`; the certified values of `ln 2..ln 7`.
- **Lemma 3 item 1** (runtime) is correct as an abstract word-RAM count
  (`r4` binary search, `log(nL) <= nL`).
- **Lemma 3 item 2**: under `n >= 3 K K' N*(B,L,delta)`, `N*` is at least
  `10^-8 L(s-1+ln L)` (X5(3) at `B = L`; at `B > L` from `X5(2)` with
  `t >= s-1`), and `45000(s-1+ln L) - 15000(s+hi) = 15000[2s-3+3ln L-hi] >
  0` for `s >= 3` and `hi <= ln L + 1`, so `qual_L` holds. For `B > L`,
  `K' N_mid <= K K' N*(B,L,delta_s) <= 3 K K' N*(B,L,delta) <= n`
  (Theorem 1(c) as repaired, and `m2-plugin` Lemma 2), so the first branch
  fires. Correct.
- **Lemma 3 item 3 (R-O8U-3)**: `n >= K' N_mid(B_hat,L,s)` follows from
  `r4`. But `n >= K' N*(B_hat,L,delta_s)` does **not** follow from `X5(5)`
  with an unspecified constant `C`: it needs `N* <= N_mid` at `B_hat`,
  i.e. `X5(5)` with `C <= 912` (Theorem 1(e)), which is exactly the proxy
  inequality Proposition R assumes. Repaired.

## 3. Honesty of the two-sided proxy

**Verdict: PASS with repairs R-O8U-2 and R-O8U-4.** The note separates
PROVED, IMPORTED-AUDITED, COMPUTED-EXACT, OPEN and JUDGEMENT, says
repeatedly that `X5(5)` is not proved and that O8/E08 keep `OPEN`, and does
not claim a leaf upgrade or a milestone completion. Two statements were
stronger than their proofs.

- **R-O8U-2 (Theorem 1(c)).** The theorem is stated for
  `N*(B,L,delta)`, but the proof uses `X5(3)` and `X5(2)` at
  `N*(B,L,delta_s)`:
  `N*(L,L,delta_s) >= 10^-8 L(s+ln L)` and
  `N*(B,L,delta_s) >= c_B B^4 s/L`. Since `delta_s <= delta`,
  `N*(B,L,delta) <= N*(B,L,delta_s)`, so this proves
  `N_mid <= K N*(B,L,delta_s)`, not `N_mid <= K N*(B,L,delta)`.
  The delta form is true with `3K`: `N*(B,L,delta_s) <= 3 N*(B,L,delta)`
  (`m2-plugin` Lemma 2, independently audited). At `B > L` the `K` form at
  `delta` also follows directly, because `912*(4/3)*52500 = 6.384 x 10^7
  <= K`; the `B = L` case is where the factor `3` is needed, since only
  `N* >= 10^-8 L(t+ln L)` is known there. The repair is not cosmetic: at
  the smallest `N*` compatible with the factor-3 chain,
  `N* = 10^-8 L(s+ln L)/3`, one has `N_mid = 3K N*`, so the `K` claim
  fails and `3K` is exactly tight. All downstream uses (Lemma 3 item 2,
  Proposition R) already contain the factor `3` and are unaffected.
- **R-O8U-4 (Theorem 2).** Theorem 2 is an upper bound on `N*_h` only.
  No matching lower bound for `N*_h` is proved in the note (the audited
  lower bounds are for `N*`, and `N*_h <= N*` goes the wrong way), so
  "the sharp scale is reached" is not established. The heading now says
  "the `B^4/L` upper scale is reached" and the text says explicitly that
  this is an upper bound only.
- Everything else in the proxy discussion is honest: the envelope
  `c_B B^4 t/L <= N* <= 4 B^4 (B+s)` at `B > L` is correct (X5(2) and
  Lemma Upoly, the latter audited PASS with R-W4); the ratio
  `N_high/N_low <= 210000 L(B+s)/(s-1) <= 210000 L B` for `B >= 3`,
  `s >= 3` is correct (`B(s-1) - (B+s) = B(s-2) - s >= 2s-6 >= 0`); the
  equivalence in (e) is exact (`912*(4/3) = 1216`); and the residual is
  correctly identified as cross-length aggregation.

## 4. Exactly `epsilon = 1/20`, no axiom, no milestone claim

**Verdict: PASS.**

- The note is at exactly `epsilon = 1/20`: its channel data are
  `K(a,a) = 19/20`, `lambda = 14/15`, `v5 = 45472/855`; no other noise rate
  or interval is considered, and the scope-lock sentence is present.
- No `axiom`, `sorry` or `admit` is introduced (the only occurrence is the
  sentence saying so); there is no Lean in the note and no Lean file is
  touched.
- No milestone-2 completion: `X5(5)` is `OPEN` in the verdict table, the
  ledger and §6, `O8`/`E08` keep `OPEN`, Proposition R is conditional, and
  no estimator or lower bound is claimed.

## 5. Verifier

**Verdict: PASS.** Rerun:

- `python3 docs/research/verify_506_o8_upper.py` -> `OK: 5013 exact checks passed`
- `python3 docs/research/verify_506_o8_upper.py --mutate` -> `OK: 5023 exact checks passed`
- about `0.15` s and `12` MB peak; the counts are pinned in `main()` and match the note's Evidence line.

Non-vacuity: `[A]` checks the junction with certified `ln` enclosures, the
rational tail, the seven exact small values, the failure at `911` and the
pin `912`; `[C]` checks the `B_hat` closed form against brute force with
all three cases; `[D]` recomputes each semantic mutation and requires it to
fail. `[B]` is mixed: the `N_low <= N_high` inequalities, `912 s <= 1216 t`
and the envelope ratio are real, but `A_EQ == K_MID*C_EQ` followed by
`A_EQ*L*(s+hi) <= K_MID*C_EQ*L*(s+hi)` is a tautology, and the "equivalence"
loop checks exact rational algebra in Python. `[B]` does not test the
`delta`/`delta_s` direction (R-O8U-2) and nothing tests the note's prose
monotonicity claim (R-O8U-1); a verifier is not expected to, and the note's
own labels stay honest, but "`N~ <= K N*`" is only as verified as the
constant identity.

Independent audit verifier:
[verify_506_o8_upper_audit.py](verify_506_o8_upper_audit.py), standard
library only, own certified `ln` enclosures, no shared code,
`OK: 21894 exact audit checks passed`, about `0.3` s and `12` MB peak. It
checks Lemma 2 on a certified grid and by the tail, the exact small
values and quoted decimals, the least-integer pin, all three junctions
(including the `N_high` counterexamples), the proxy algebra and the
`delta`/`delta_s` direction, the `B_hat` closed form against an independent
brute-force maximum, Theorem 2's exponent at `(h,s) = (2,3)`, and the
runtime pins.

## Repairs

- **R-O8U-1 (§2, junction monotonicity):** `N_high` is not monotone at the
  junction (`L = 2, s = 3`: `110794.4 > 1944`; `L = 10, s = 4`:
  `945387.7 > 878460`). The sentence now claims junction monotonicity only
  for `N_mid` (Lemma 2) and `N_low`, and states that `N_high`'s is not used.
- **R-O8U-2 (Theorem 1(c), Lemma 3 item 2, verdict table, ledger):** (c) is
  stated and proved at `delta_s` with `K = 3/2 x 10^12` (which is what
  Proposition R(a) needs), and the `delta` form is recorded with `3K` via
  `m2-plugin` Lemma 2.
- **R-O8U-3 (Lemma 3 item 3):** the conclusion `n >= K' N*(B_hat,L,delta_s)`
  is derived from `N* <= N_mid` at `B_hat` (Theorem 1(e)), equivalently from
  `X5(5)` with `C <= 912`, not from an unspecified `X5(5)` constant.
- **R-O8U-4 (§6.1):** "sharp scale" replaced by the `B^4/L` upper scale,
  and the text now says that Theorem 2 is an upper bound only.

## Overall verdict

**PASS with repairs R-O8U-1--R-O8U-4.** The load-bearing mathematics is
correct: the explicit piecewise `N~` with `912` as the least junction
constant, the two-sided envelope at `B > L`, the equivalence of the proxy
with `X5(5)` up to `4/3`, the `B_hat` closed form, and the known-length
upper bound. The two defects that matter are the `delta`/`delta_s`
direction in Theorem 1(c) and the `X5(5)` constant in Lemma 3 item 3; both
are repaired without weakening any downstream use. `X5(5)` remains
**OPEN**, O8/E08 keep their label, no leaf is upgraded and milestone 2 is
not claimed.

## Checks run

- `python3 docs/research/verify_506_o8_upper.py` -> `OK: 5013 exact checks passed`
- `python3 docs/research/verify_506_o8_upper.py --mutate` -> `OK: 5023 exact checks passed`
- `python3 docs/research/verify_506_o8_upper_audit.py` -> `OK: 21894 exact audit checks passed`
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK` after the E08 `AUDIT-STATUS`
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`

## Ledger

**Question.** Is the O8 / `X5(5)` proxy packet [o8-upper-506.md](o8-upper-506.md) correct - the explicit piecewise `N~` and its junction monotonicity, the constant `912`, Lemma 3 and the `B_hat` computation, and the honesty of the two-sided proxy - at exactly `epsilon = 1/20`, without upgrading O8/E08 or claiming milestone 2?

**Result.** PASS with repairs R-O8U-1--R-O8U-4. Lemma 2 and `912` are correct and least; the envelope and the `4/3` equivalence are correct; `B_hat` is correct. Theorem 1(c) holds at `delta_s` with `K` and at `delta` with `3K`, not `K`; Lemma 3 item 3 needs the proxy constant; `N_high` is not junction-monotone (unused); Theorem 2 is an upper bound only.

**Epistemic class.** Independent audit of a research note, re-derived by hand and by exact arithmetic. No Lean, no estimator, no lower bound, no new minimax statement. The junction constant is computed-exact; `X5(5)` remains open.

**Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; `N*` and `C_506(L)` as in composition3 §1.2; the confidence encoding `s = ceil(log2(1/delta))` of the clean operational model; `c_B = 1/52500`, `c_= = 10^{-8}`, upper `15000` as in the merged `X5` bookkeeping; Lemma Upoly as audited (R-W4).

**Evidence.** The re-derivations in §§1-4; [verify_506_o8_upper_audit.py](verify_506_o8_upper_audit.py) (`OK: 21894 exact audit checks passed`, own code); the target verifier rerun at its pinned counts; the gap map and `check-research-docs.py`.

**Failed approaches.** I tried to break `912` at `L = 2, s = 3` (it is exactly the binding point, `911` fails), to improve the `B = L` lower bound at `delta` from `X5(3)` alone (it only reaches `N* >= 10^-8 L(t+ln L)`; the factor `3` is genuinely needed), to make `N_high` junction-monotone (it fails), and to derive a lower bound for `N*_h` from the audited `N*` bounds (the direction `N*_h <= N*` does not give one).

**Recommended next packet.** The exact residual: a local cross-length packing bound at the scale `1/(h h')^2` (equivalently a cross-length separation at the `(US)` scale that pays `t`, not `t + 2B`). The `O(nL)` known-bound algorithm of Proposition R(b) remains the main M2 target.

**Branch and commit.** `research/506-s51-o8upperaudit-20261223`, based on `origin/research/506-s51-o8upper-20261223` and merged with `origin/optimal-noisy`; the commits are recorded in the branch history.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O8U-1--R-O8U-4.**

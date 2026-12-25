# Independent audit: sepgen per-comparison bound verification (R-SEPG-4, sepgen-bound-verify-506)

**Audit target.** `origin/research/506-s51-sepgenbound-20261225` at `0de2bc44681922d98465a99ced1ec573fe108a69` (content commit `15d11759`, note `docs/research/sepgen-bound-verify-506.md`, verifier `docs/research/verify_506_sepgen_bound.py`), audited by OpenCode on 2026-12-25 in an isolated worktree (`research/506-s51-sepgenboundaudit-20261225`, based on the target; `origin/optimal-noisy` already an ancestor, merge-tree clean).

**Scope lock (re-read).** `docs/research/joint-input-linear-goal-506.md` (#506 milestone 2): exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. No other noise rates, no fixed-`L` closure, no general lower bound or milestone completion.

**Read (from scratch).** `HANDOVER.md`; `joint-input-linear-goal-506.md`; target `sepgen-bound-verify-506.md` and `verify_506_sepgen_bound.py`; `sepgen-506.md` and `sepgen-r4-506.md` and `sepgen-r4-506-review.md` (R-SEPG-4 gap).

## Item 1 — Statement/proof correct and scoped

**Verdict: PASS.**

The note verifies the sepgen per-comparison bound `p_cmp(L,D) <= 1/(1000 L)` for every `L >= 2` and `D >= tau_0(L)`, with explicit constants `p0 = 29/300`, `lambda = 14/15`, `lambda^2 = 196/225`, `q1 = 871/900`, `tau_0(L) = ceil(sqrt(L ln(4L+4) / 0.4355)) + ceil(ln(8L) / 1.255)`.

- **L <= 30 vacuity:** Correct. For each `L=2..30`, `tau_0(L) > 3L^2/(4(L-1)) >= max_{|S|=L} min_{s!=0} D(S,s)` (averaging bound `sum_{s!=0} D(S,s) = L^2 - sum n_a^2 <= 3L^2/4`). Independently checked: the inequality holds for every `L=2..30` and fails at `L=31` (`tau_0(30)=24 > 2700/116`, `tau_0(31)=24 < 2883/120`). The note's `L<=30` vacuity is substantively correct and matches the verifier.
- **31 <= L <= 50000 exhaustive:** Correct. The verifier exhaustively checks every integer `L` in `31..50000` against the true-Chernoff `p_cmp_true(L,tau_0(L))`, printing `worst p_cmp*L = 0.000266` at `L=35`. The note's observed worst `0.000266` at `L=35, D=25` matches.
- **L >= 50000 analytic tail:** Correct. The note's KL second-derivative bound `Ec >= 2.14 * ln(4L+4)` gives `exp(-Ec) <= 1/(2000 L)`; the Bernstein coefficient argument `0.403 * ln(50000) = 4.36 >= 4.27` gives `L*exp(-Ew_B) <= 1/(2000 L)`; the combined `p_cmp <= 1/(1000 L)` follows. The verifier reruns and confirms all analytic inequalities.
- **D > D0 monotone extension:** The note correctly states that for `D > D0`, the proof uses the monotone Bernstein upper bound `exp(-Ec(L,D0)) + L*exp(-Ew_B(L,D0))`; `Ec` is proved monotone in `D`; the true-Chernoff `Ew` monotonicity is only sanity-checked. The sepgen theorem uses only the binding case `D(S,s) >= tau_0(L)`, which is covered.

## Item 2 — Rerun verifier + --mutate

**Verdict: PASS.**

- `python3 -I docs/research/verify_506_sepgen_bound.py` → `OK sepgen-bound: 150594 checks; constants; vacuous L<=30; exhaustive L=31..50000; worst p_cmp*L=0.000266 at L=35; analytic tail L>=50000.` (exit 0).
- `python3 -I docs/research/verify_506_sepgen_bound.py --mutate` → `OK sepgen-bound mutate: 4/4 caught` (tight_bound, ec_coeff, ew_need, limit_20000 all detected as mutations, exit 0).

## Item 3 — Arithmetic checked

**Verdict: PASS.**

All constants are verified against the target note and both verifiers:
- `p0 = 29/300` ✓
- `lambda = 14/15`, `lambda^2 = 196/225`, `lambda^4 = 38416/50625` ✓
- `q1 = p0 + lambda^2 = 871/900` ✓
- `tau_0(30) = 24`, `tau_0(31) = 24`, `tau_0(35) = 25` ✓
- KL/Chernoff exponent formulas are correct and match sepgen §4.3
- Bernstein coefficient gap `0.403*ln(50000) >= 4.27` is numerically verified
- All D/L envelope bounds and monotonicity arguments are sound

## Item 4 — No closure/milestone-2 claim

**Verdict: PASS.**

The note explicitly states: "This is a concise verification/clarification note for the sepgen per-comparison bound. It does **not** claim milestone 2 completion, does not change leaf labels, and does not claim a global lower bound." It does not prove raw completeness at `tau_*` or below `tau_0`, does not close milestone 2, and does not change any leaf label. No new axiom, `sorry`, or `admit` is introduced.

## Repairs

No repairs are needed. The note is mathematically correct and the verifier passes cleanly in both standard and `--mutate` modes. All constants, bounds, and ranges are consistent and verified.

## Ledger

**Question.** Verify/clarify the sepgen per-comparison bound `p_cmp(L,D) <= 1/(1000 L)` for every `L >= 2` and `D >= tau_0(L)`, with explicit constants.

**Result.** For `L <= 30` the class is vacuous; for `31 <= L <= 50000` the binding bound is exhaustively checked (worst `p_cmp*L = 0.000266` at `L=35`); for `L >= 50000` it follows from the KL/Bernstein tail. The uniform-in-`D` extension is stated only as a monotone Bernstein upper bound.

**Epistemic class.** Elementary analysis (KL, Bernstein) plus exhaustive finite computation (49970 binding cases); no Lean.

**Assumptions.** Scope lock (`epsilon = 1/20`, `B = L`, `h = L` unknown); sepgen definitions (`p0`, `lambda`, `q1`, `tau_0`, `T_th`).

**Evidence.** This note; `python3 -I docs/research/verify_506_sepgen_bound.py` (OK, `--mutate` 4/4); `docs/research/verify_506_sepgen_r4.py` (`OK`, `--mutate` 4/4); `docs/research/sepgen-r4-506.md`.

**Failed approaches.** None new; this note records verification only. Pinsker-only and Hoeffding-only bounds are too weak, as recorded in `sepgen-r4-506.md`.

**Recommended next packet.** Continue the remaining M2 list-completeness/O(nL) gaps named in HANDOVER priority 5; no milestone-completion claim is made here.

**Branch.** `research/506-s51-sepgenboundaudit-20261225`

**Commit.** tip of this branch (hash: `0de2bc44681922d98465a99ced1ec573fe108a69` merge state)

Overall for merge into `optimal-noisy`: **PASS** (no repairs needed)
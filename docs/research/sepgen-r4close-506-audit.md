# Independent audit: R-SEPG-4 close note (sepgen-r4close-506.md) and verifier (#506 M2)

**Audit target.** `origin/research/506-s51-m2sepgenclose-20261228` at `eeda929bb7e72b667b6d28e71fb51affdf0e1ecd` (target files `docs/research/sepgen-r4close-506.md` and `docs/research/verify_506_sepgen_r4close.py`), audited on 2026-12-28 in an isolated worktree `research/506-s51-m2sepgencloseaudit-20261228`, based on `origin/optimal-noisy` at `f6e7028782d7e133d8917a5ad988c9b9aa73aa34`. The two target files were brought in by cherry-pick of `eeda929b` (modify/delete conflict resolved by taking the target versions of both files; no stale base merged).

**Scope lock (re-read).** `docs/research/joint-input-linear-goal-506.md` (#506 milestone 2): exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. No other noise rates, no general lower bound, no milestone completion.

**Read first (from `origin/optimal-noisy`).** `joint-input-linear-goal-506.md`; `sepgen-506.md` and `sepgen-506-review.md`; `sepgen-r4-506.md` and `sepgen-r4-506-review.md`; `sepgen-r4fix-506.md` and `sepgen-r4-506-fix-audit.md`; `506-proof-hygiene-sepgen-constants-506.md`; `near-power-proposer-506-review.md` (R-SEPG-4 context); `list-completeness-map-v2-506.md` around NPOW0. No leaf label changed; milestone 2 not claimed.

## Verdicts

### Item 1 — Region I (D0 <= D <= u0 L): PASS

- `D0/L <= 0.7742` for every `L >= 31` (maximum `24/31` at `L = 31`; checked exhaustively for `31 <= L <= 1000` and on a sparse grid to `10^6` in the verifier; `D0/L` is decreasing thereafter). Since `u0 = 0.8639675...`, `D0/L <= u0` holds with margin `>= 0.0898`.
- `Ec(L,D) = L*KL(p0 + lambda^2 D/(2L) || p0)` is strictly increasing in `D` (KL derivative `log((p0+eps)(1-p0)/(p0(1-p0-eps))) > 0`).
- `Ew(L,D) = L*F(D/L)` is nondecreasing on `[0,u0]`: the analytic derivative `F'(u)` (implemented exactly in `Fp_of`) is `>= 0` on `[0,u0]` and `<= 0` on `[u0,1]`; `F'(0) = 0` and `F'` is positive for `0 < u < u0`. Grid-checked at 2001 points in the verifier and independently sampled at `1e-6` spacing.
- Hence both `exp(-Ec)` and `L*exp(-Ew)` are non-increasing in `D` on Region I, so `p_cmp(L,D) <= p_cmp(L,D0)`.

### Item 2 — Region II (u0 L <= D <= L) and L^-3 reduction: PASS

- On Region II, `Ec(L,D) >= Ec(L,u0 L)` and `Ew(L,D) >= Ew(L,L)` (Ew decreases on `[u0,1]`), so `p_cmp(L,D) <= B(L) := exp(-Ec(L,u0 L)) + L*exp(-Ew(L,L))`.
- `Ec(L,u0 L) = c1 L` with `c1 = 0.466988...`; `Ew(L,L) = c2 L` with `c2 = 0.594081...`.
- `c1 L >= 3 ln L + ln 2` for every `L >= 31`: holds at `L = 31` (`14.4766 >= 10.9951`) and the difference has derivative `c1 - 3/L >= c1 - 3/31 = 0.3702 > 0`. Thus `exp(-Ec(L,u0 L)) <= 1/(2 L^3)`.
- `c2 L >= 4 ln L + ln 2` for every `L >= 31`: holds at `L = 31` (`18.4165 >= 14.4291`) with derivative `c2 - 4/L >= c2 - 4/31 = 0.4650 > 0`. Thus `L*exp(-Ew(L,L)) <= 1/(2 L^3)`.
- Therefore `B(L) <= 1/L^3` for every `L >= 31`.
- `B(L) <= p_cmp(L,D0)` holds for `31 <= L <= 50000` by the finite certificate and for `L >= 50000` via Item 3 (`1/L^3 <= exp(-Ec(L,D0)) <= p_cmp(L,D0)`).

### Item 3 — Taylor / D0 envelope for L >= 50000: PASS (no algebraic slip)

- `Ec(L,D0) = L*KL(p0+eps || p0)`, `eps = lambda^2 D0/(2L)`. Since `p0+eps < 1/2`, the Bernoulli KL has decreasing second derivative on `[p0, p0+eps]`, giving `KL(p0+eps||p0) <= eps^2/(2 p0(1-p0))`. Hence `Ec(L,D0) <= C*D0^2/L` with `C = lambda^4/(8 p0(1-p0)) = 1.086256...`.
- `D0^2/L <= ln(4L+4)/0.4355 + 1` holds for every `L >= 50000` (checked exhaustively on `50000..100000` and on a sparse grid to `10^6`); at `L = 50000`, `28.5605 <= 29.0278`.
- Therefore `Ec(L,D0) <= C*(ln(4L+4)/0.4355 + 1) = 2.494274...*ln(4L+4) + 1.0863`. The note's looser form `2.4943 ln L + 5.097` is a valid upper bound of this (since `ln(4L+4)-ln L <= ln 4.1 < 1.411` and `2.4943*1.411 + 1.0863 = 4.608 < 5.097`). At `L = 50000` the bound is `31.024 <= 32.459 = 3 ln L`.
- The threshold `2.4943 ln L + 5.097 <= 3 ln L` reduces to `0.5057 ln L >= 5.097`, i.e. `L >= e^{10.08} ~ 2.39e4`, satisfied for `L >= 50000`. No algebraic slip found.

### Item 4 — Finite certificate: PASS with repairs R-SEPGC-2, R-SEPGC-3

- Rerun: `python3 -I docs/research/verify_506_sepgen_r4close.py` prints `OK sepgen-r4close: 1831607 checks; ...` (exit 0).
- `--mutate` catches 5/5: `max_at_d0`, `b_le_p0`, `binding_tight`, `u0_small`, `vacuity_tight`.
- Additional statement-level mutations tested (12+): halving `c1` or `c2`; `u0_eff = 0.7` or `0.5`; flipping the `F'` sign (`Fp_of <= -1e-9`); multiplying the Taylor constant `C` by 10; halving the `D0^2/L` envelope; changing `tau_0`'s `0.4355` to `4.355`; loosening `D0/L` to `u0+0.1` (not a claim violation, correctly not caught); tightening vacuity to `factor = 2` (caught). All genuine claim violations were caught.
- Non-vacuity: the checks are not tautological. `[A]` compares `p_cmp(L,D)` against `p_cmp(L,D0)` for every `D` in `[D0,L]` (`L = 31..2000`); `[B]` compares `B(L)` against `p_cmp(L,D0)` and `p_cmp(L,D0)` against `1/(1000 L)` (`L = 31..50000`); `[C]` checks the analytic ingredients; `[D]` checks vacuity.
- Exact arithmetic: the analytic ingredients (`c1`, `c2`, `D0/L`, Taylor bound, envelope) use 80-digit `Decimal`. The finite `[A]`/`[B]` use double-precision floats with `1e-15`/`1e-18` tolerances, which is appropriate for a numerical certificate and is labelled `[numerical]`. The small-`L` vacuity is now exact integer arithmetic after repair R-SEPGC-2.

### Item 5 — Vacuity for L <= 30: PASS

- `tau_0(L) > 3 L^2/(4(L-1))` for every `L = 2..30`, verified with exact integer arithmetic (`4*tau_0(L)*(L-1) > 3*factor*L^2`).
- Boundary: `L = 30`: `tau_0(30) = 24 > 2700/116 = 23.2759...`; `L = 31`: `tau_0(31) = 24 < 2883/120 = 24.025`, so `L = 30` is the last vacuous case. The averaging bound `sum_{s!=0} D(S,s) = L^2 - sum_a n_a^2 <= 3 L^2/4` (pigeonhole over four letters) justifies `max min D <= 3 L^2/(4(L-1))`.

### Item 6 — Scope / honesty: PASS with repair R-SEPGC-1

- Scope lock respected: `epsilon = 1/20`, `B = L`, `h = L` only; no other noise rates, no general lower bound, no milestone completion, no leaf-label change, no new axiom/sorry/admit.
- The note is correctly labelled unaudited. `[proved]`/`[numerical]`/`[open]` labels are accurate, except the `[open]` bullet overstated a "fully closed-form proof" while finite support (`31 <= L <= 50000`) remains. Repaired by R-SEPGC-1: the proof is now described as combining proved linear inequalities, finite verification, and the Taylor/`D0` envelope, with no claim of a single closed form free of finite support.
- The analytic tail for `L >= 50000` and the vacuity are correctly labelled `[proved]`.

### Item 7 — Docs integrity, links, merge cleanliness: PASS

- `python3 scripts/check-research-docs.py` prints `research documentation integrity checks passed` (exit 0) after the repairs.
- `python3 docs/research/verify_506_m2_gap_map.py` prints `OK: 1844 gap-map checks passed` (exit 0).
- Only the two target files (`sepgen-r4close-506.md`, `verify_506_sepgen_r4close.py`) were added; the audit note and repairs are the only further changes. No unrelated files. Links in the note resolve (checked by `check-research-docs.py`).
- The cherry-pick conflict (modify/delete on the note) was resolved by taking the target versions of both files; no stale base was merged and `origin/optimal-noisy` was not modified.

## Repairs applied

- **R-SEPGC-1 (2026-12-28).** `docs/research/sepgen-r4close-506.md` §4 `[open]` bullet: replaced the overclaim of a "fully closed-form proof of `B <= p_cmp(D0)` for all `L >= 31`" with an accurate description combining the proved linear inequalities, finite verification for `31 <= L <= 50000`, and the Taylor/`D0` envelope for `L >= 50000`.
- **R-SEPGC-2 (2026-12-28).** `docs/research/verify_506_sepgen_r4close.py` `check_small_L_vacuous`: converted the vacuity comparison from floating point (`t > factor * 3 L^2/(4(L-1))`) to exact integer arithmetic (`4*t*(L-1) > 3*factor*L^2`), including the `L = 30`/`L = 31` boundaries.
- **R-SEPGC-3 (2026-12-28).** `docs/research/verify_506_sepgen_r4close.py` `check_analytic_ingredients`: added monotonicity guards `c1 >= 3/31` and `c2 >= 4/31` (justifying the `c1 L`/`c2 L` inequalities for all `L >= 31`), and extended the `D0/L <= u0` check from a 31..101 sample to an exhaustive `31..1000` scan plus the existing sparse large-`L` points. Check count updated to 1,831,607.

## Ledger

**Question.** Does the R-SEPG-4 close note correctly prove `p_cmp(L,D) <= p_cmp(L,tau_0(L)) <= 1/(1000 L)` for every `L >= 31` and `tau_0(L) <= D <= L` using the true Chernoff exponent, and is its finite certificate sound and non-vacuous?

**Result.** Yes. Region I is handled by monotonicity of `Ec` and `Ew` on `[0,u0]` with `D0/L <= u0`; Region II is bounded by `B(L) <= 1/L^3` via the proved linear inequalities `c1 L >= 3 ln L + ln 2` and `c2 L >= 4 ln L + ln 2`; and `1/L^3 <= exp(-Ec(L,D0))` for `L >= 50000` by the Taylor/`D0` envelope, with finite verification for `31 <= L <= 50000`. Vacuity holds for `L <= 30`. Verifier passes with 1,831,607 checks and 5/5 mutations.

**Epistemic class.** Proved (analytic split + linear inequalities + Taylor/`D0` envelope) with `[numerical]` finite certificates for `31 <= L <= 50000`; no Lean. Unaudited note, now audited by this note.

**Assumptions.** Scope lock `joint-input-linear-goal-506.md`; sepgen definitions (`p0, lambda, q1, tau_0, T_th`); `L >= 2`, `t >= 3`.

**Evidence.** This audit note; `sepgen-r4close-506.md` (repaired); `verify_506_sepgen_r4close.py` (repaired; `OK`, 1,831,607 checks, `--mutate` 5/5); `sepgen-506.md`, `sepgen-r4-506.md`, `sepgen-r4fix-506.md`, `506-proof-hygiene-sepgen-constants-506.md`, `near-power-proposer-506-review.md`, `list-completeness-map-v2-506.md`; `scripts/check-research-docs.py` (passed); `verify_506_m2_gap_map.py` (1844 checks, passed).

**Failed approaches / not-a-proof.** Proving `Ew(L,D)` monotone in `D` (false; maximum near `0.864`). Treating adjacent `p_cmp` monotonicity as global (small local increases occur, but the global maximum stays at `D0`). Claiming a fully analytic proof for all `L >= 31` without finite support.

**Recommended next packet.** Integrate this closure into the sepgen/map status text (separate integration pass), or move to the remaining M2 list-completeness / `O(nL)` gaps named in the map; optionally retire the five BRA rows now that the `B <= p_cmp(D0)` step is audited (map note R-NP-2).

**Branch and commit.** `research/506-s51-m2sepgencloseaudit-20261228`; repairs at `d689d0c6`; audit note added in the following commit.

Overall for merge into optimal-noisy: **PASS with repairs (R-SEPGC-1..R-SEPGC-3)**.

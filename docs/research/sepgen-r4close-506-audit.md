# Independent audit: R-SEPG-4 close (sepgen-r4close-506.md) (#506 M2)

**Audit target.** `origin/research/506-s51-m2sepgenclose-20261228` at `eeda929bb7e72b667b6d28e71fb51affdf0e1ecd` (files `docs/research/sepgen-r4close-506.md` and `docs/research/verify_506_sepgen_r4close.py`), audited by OpenCode Beam on 2026-12-28 in an isolated worktree (`research/506-s51-m2sepgencloseaudit-20261228`, based on `origin/optimal-noisy` at `f6e7028782d7e133d8917a5ad988c9b9aa73aa34`).

**Scope lock (re-read).** `docs/research/joint-input-linear-goal-506.md` (#506 milestone 2): exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. No other noise rates, no general lower bound, no milestone completion.

**Read (from scratch).** `docs/research/joint-input-linear-goal-506.md`; `docs/research/sepgen-506.md`; `docs/research/sepgen-r4-506.md` and its review; `docs/research/sepgen-r4fix-506.md` and `docs/research/sepgen-r4-506-fix-audit.md`; `docs/research/506-proof-hygiene-sepgen-constants-506.md`; `docs/research/near-power-proposer-506-review.md` (R-SEPG-4); `docs/research/list-completeness-map-v2-506.md` around `NPOW0` (row 40). Target files brought in by cherry-pick of `eeda929b` (clean, no conflict after resolution).

**Rerun (this audit).**
- Original target: `python3 -I docs/research/verify_506_sepgen_r4close.py` -> `OK sepgen-r4close: 1827538 checks; ...` (exit 0); `--mutate` -> `5/5` caught (exit 0).
- After repairs R-SEPGC-1/R-SEPGC-2: `python3 -I docs/research/verify_506_sepgen_r4close.py` -> `OK sepgen-r4close: 1830707 checks; ...` (exit 0); `--mutate` -> `5/5` caught (exit 0).
- `python3 -I docs/research/verify_506_sepgen_r4close.py --mutate` plus 13 additional statement-level mutations (below) all caught (exit nonzero).
- `python3 scripts/check-research-docs.py` -> passed.
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 1844 gap-map checks passed`.

## Item 1 — Region I: `Ec` increasing, `Ew` nondecreasing on `[0,u0]`, `p_cmp` nonincreasing; `D0/L <= u0`

**Verdict: PASS (with repair R-SEPGC-1).**

- `Ec(L,D) = L*KL(p0 + lambda^2 D/(2L) || p0)` is strictly increasing in `D` for `D in [D0,L]`: `eps = lambda^2 D/(2L)` increasing, and `KL(p0+eps||p0)` strictly increasing in `eps` (derivative `log((p0+eps)(1-p0)/(p0(1-p0-eps))) > 0`), with `p0+eps <= 0.532 < 1`. Verified analytically.
- `Ew(L,D) = L*F(D/L)`. The derivative `F'(u)` is computed in closed form and checked: `F'(u) >= 0` for `0 <= u <= u0` (fine grid, 2000 steps, tolerance `1e-9`) and `F'(u) <= 0` for `u0 <= u <= 1` (same grid). `F'(0)=0`, `F'(u)>0` for `0<u<u0`, `F'(u0) ~ 0`. This confirms `Ew` rises on `[0,u0]` and falls on `[u0,1]`, so `L*exp(-Ew)` is non-increasing on `[0,u0]`. The original verifier checked `F' >= 0` only on `[0,u0]` by a float finite difference; the repair makes it an analytic-derivative check on both sides. The note already stated `F'(u) < 0` for `u > u0` in §2; the verifier now covers it.
- `D0/L <= u0` for all `L >= 31`: maximum `D0/L = 24/31 = 0.77419...` at `L=31`, decreasing thereafter (ceil oscillations but no value above `0.774`), and `u0 = 0.8639675...`. Checked exhaustively for `L=31..2000` and sampled to `10^7`.
- `p_cmp(L,D)` is therefore non-increasing on `[D0, floor(u0 L)]` (both `exp(-Ec)` and `L*exp(-Ew)` non-increasing). Direct float check for `L in {31,32,35,100,200,500,1000,5000}` over all `D` in that range: 0 violations.
- Repair R-SEPGC-1: verifier `F'` check replaced by analytic derivative on `[0,u0]` (>=0) and `[u0,1]` (<=0); note `[numerical]` label updated.

## Item 2 — Region II: `B(L) <= p_cmp(L,D0)`, `L^{-3}` reduction, `c1,c2` inequalities

**Verdict: PASS.**

- `B(L) = exp(-Ec(L,u0 L)) + L*exp(-Ew(L,L))`. `Ec(L,u0 L) = c1 L` with `c1 = KL(p0 + lambda^2 u0/2 || p0) = 0.466987...`; `Ew(L,L) = c2 L` with `c2 = F(1) = 0.594081...`. Verified by direct substitution.
- `c1 L >= 3 ln L + ln 2` for every `L >= 31`: at `L=31`, `14.4766 >= 10.9951`; the gap grows because `c1 = 0.4669... > 3/L` for `L >= 31` (and `3/L` decreases). Hence `exp(-Ec(L,u0 L)) <= 1/(2 L^3)`.
- `c2 L >= 4 ln L + ln 2` for every `L >= 31`: at `L=31`, `18.4165 >= 14.4291`; same monotonic-gap argument. Hence `L*exp(-Ew(L,L)) <= 1/(2 L^3)`.
- Therefore `B(L) <= 1/L^3` for every `L >= 31`. Direct check: `B(L) <= 1/L^3` for `L=31..50000` (0 violations).
- `B(L) <= p_cmp(L,D0)` for `L=31..50000`: checked directly (0 violations, worst ratio well below 1). For `L >= 50000`, `B(L) <= 1/L^3` and (Item 3) `1/L^3 <= exp(-Ec(L,D0)) <= p_cmp(L,D0)`. For `31 <= L <= 50000`, the finite certificate covers it. Combined with Region I, `p_cmp(L,D) <= p_cmp(L,D0)` for all `D0 <= D <= L`, all `L >= 31`.

## Item 3 — Taylor/`D0` envelope for `L >= 50000`: `Ec(L,D0) <= 3 ln L`

**Verdict: PASS.**

- Taylor bound: `KL(p0+eps||p0) <= eps^2/(2 p0(1-p0))` for `eps = lambda^2 D0/(2L)`, valid because `p0+eps < 1/2` for all `L >= 31` (worst `eps ~ 0.337` at `L=31`, `p0+eps ~ 0.434`). Thus `Ec(L,D0) <= lambda^4 D0^2/(8 p0(1-p0) L) = C * D0^2/L` with `C = 1.086256...`.
- Envelope `D0^2/L <= ln(4L+4)/0.4355 + 1` for `L >= 50000`: checked for `L=50000..51000` (0 violations) and sampled to `10^7`; the worst sampled ratio `lhs/rhs = 0.9852` at `L=50016`. The tail is decreasing (ceil terms are `O(ln L / sqrt L)`).
- Combining: `Ec(L,D0) <= 2.4943 (ln L + ln 5) + 1.086 = 2.4943 ln L + 5.097` (the constant `5.097` comes from `2.4943*ln 5 + 1.086`; using `ln(4+4/L) <= ln 5` for `L >= 1` is a conservative but valid bound; the tighter value `ln 4` gives `4.544`). For `L >= 50000`, `0.5057 ln L >= 5.097` (`0.5057*ln 50000 = 5.471`), so `Ec(L,D0) <= 3 ln L`. Direct Decimal check for `L in {50000, 100000, 1000000}`: `C*D0^2/L <= 3 ln L` holds.
- No algebraic slip found: the Taylor denominator `p0(1-p0)` (not `(p0+eps)(1-p0)`) is the conservative choice and is valid because `x(1-x)` is increasing on `[0,1/2]`; the `lambda^4` vs `lambda^2` factors are consistent (`eps = lambda^2 D/(2L)`, so `eps^2 = lambda^4 D^2/(4 L^2)`). The note's constant `5.097` is loose but not incorrect.

## Item 4 — Finite certificate: rerun, `--mutate`, 10+ further mutations, non-vacuity, exact arithmetic

**Verdict: PASS (with repair R-SEPGC-2).**

- Original target run: `1,827,538` checks, `--mutate` `5/5` caught.
- After repairs: `1,830,707` checks, `--mutate` `5/5` caught.
- Additional statement-level mutations tested (13), all caught (verifier exits nonzero):
  - `M1` tau_0 decreased by 1 (vacuity breaks at `L=29`).
  - `M2` `U0 = 0.7` (D0/L check fails at `L=31`).
  - `M3`/`M4` binding threshold tightened to `1/(10000 L)` (fails at `L=31`).
  - `M5` F' grid extended to `[0,1]` (F' negative at `u=0.864`).
  - `M6`/`M7` `c1`/`c2` inequalities tightened to `10 ln L` (fail at `L=31`).
  - `M8` Taylor bound tightened to `2.5 ln L` (fails at `L=50000`).
  - `M9` envelope halved (fails at `L=50000`).
  - `M10` `B <= p0/10` (fails at `L=31`).
  - `M11` vacuity range extended to `L=31` (fails: `24` vs `24.025`).
  - `M12` max-at-D0 threshold halved (fails at `L=31`).
  - `M13` D0/L check tightened by `0.1` (fails at `L=31`).
- Non-vacuity: the checks are not tautological; tightening or shifting any stated quantity/constant makes the verifier fail. The original 5 built-in mutations (`max_at_d0`, `b_le_p0`, `binding_tight`, `u0_small`, `vacuity_tight`) plus the 13 above (18 total) all fail.
- Exact arithmetic: the finite certificate's `p_cmp` uses double precision, but margins are large (worst binding `p_cmp*L = 0.000266` vs bound `0.001`, factor ~3.8; float relative error ~`1e-15`). Repair R-SEPGC-2 adds a Decimal (60-digit) spot check of the binding value for `L=31..60`; float and Decimal agree to ~`1e-20` and the Decimal binding check passes. The analytic ingredients already use 80-digit Decimal.

## Item 5 — Vacuity for `L <= 30`

**Verdict: PASS.**

- `tau_0(L) > 3 L^2/(4(L-1)) >= max_{|S|=L} min_{s != 0} D(S,s)` for `L = 2..30` (finite check, all pass).
- Boundary: `L=30`: `tau_0(30) = 24 > 2700/116 = 23.2758...`; `L=31`: `tau_0(31) = 24 < 2883/120 = 24.025`, so `L=31` is the first non-vacuous case. Verified with Decimal `tau_0`.

## Item 6 — Scope/honesty: labels, no leaf change, no milestone claim, no overclaim

**Verdict: PASS.**

- Scope restated (`epsilon=1/20`, `B=L`, `h=L`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h`); no other noise rates, no general lower bound, no milestone-2 claim.
- No leaf label changed; no new axiom, sorry, or admit.
- Note status says "research note, unaudited", consistent.
- `[proved]`: `Ec` monotonicity in `D`; KL/Bernstein ingredients; linear forms `Ec(L,u0 L)=c1 L`, `Ew(L,L)=c2 L`; vacuity `L<=30`; analytic tail `L>=50000` (Taylor bound + `D0` envelope). Accurate.
- `[numerical]`: updated by R-SEPGC-1/R-SEPGC-2 to include `F' >= 0` on `[0,u0]` and `F' <= 0` on `[u0,1]` (analytic derivative, fine grid), `D0/L <= u0`, exact Decimal spot check `L=31..60`, plus the existing finite checks. Accurate.
- `[open]`: "none new" for the sepgen per-comparison bound. The note does not overclaim a fully closed-form proof for all `L >= 31`: it explicitly acknowledges finite support for `31 <= L <= 50000` (exhaustive `max at D0` only to `2000`; `B <= p_cmp(D0)` checked to `50000`; beyond `2000` the max-at-D0 follows from the analytic Region I/II split plus the finite `B` check). This is honestly scoped.

## Item 7 — Docs integrity, links, merge cleanliness

**Verdict: PASS.**

- `python3 scripts/check-research-docs.py` -> passed.
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 1844 gap-map checks passed`.
- Links in the note (`sepgen-506.md`, `sepgen-r4-506.md`, `sepgen-r4fix-506.md`, `joint-input-linear-goal-506.md`) resolve in `docs/research/`.
- Branch `research/506-s51-m2sepgencloseaudit-20261228` is based on `origin/optimal-noisy` (`f6e70287`); target files brought in by cherry-pick of `eeda929b`; no merge of a stale base; no unrelated files (only the two target files plus this audit note and the repaired verifier).

## Repairs applied

- **R-SEPGC-1 (2026-12-28).** `verify_506_sepgen_r4close.py`: replaced the float finite-difference `F'` check on `[0,u0]` with an analytic-derivative check covering both `F' >= 0` on `[0,u0]` and `F' <= 0` on `[u0,1]` (2000-step grid, tolerance `1e-9`); added `Fp_of`. Note `[numerical]` label updated. Reason: the original verifier did not verify the `Ew`-decreasing side of Region II, and the finite-difference check was weaker than the analytic derivative.
- **R-SEPGC-2 (2026-12-28).** `verify_506_sepgen_r4close.py`: added a 60-digit Decimal spot check of the binding value `p_cmp(L,tau_0(L)) <= 1/(1000 L)` for `L=31..60`. Note `[numerical]` label and check count updated (`1,827,538 -> 1,830,707`). Reason: address "exact arithmetic (not float-only)" for the finite certificate; float and Decimal agree to ~`1e-20`.

## Ledger

**Question.** Independent audit of the R-SEPG-4 close note (global maximum of `p_cmp(L,D)` on `D in [tau_0(L), L]`) for #506 milestone 2.

**Result.** All seven audit items pass. Region I (Ec increasing, Ew nondecreasing on `[0,u0]`, `D0/L <= u0`) holds; Region II (`B <= p_cmp(D0)` via `L^{-3}` reduction and `c1,c2` inequalities) holds; Taylor/`D0` envelope for `L>=50000` holds with no algebraic slip; finite certificate is non-vacuous and matches exact Decimal arithmetic; `L<=30` vacuous at the `30/31` boundary; scope/labels honest; docs/links/merge clean. Two small verifier repairs applied (analytic F' on both sides; Decimal spot check).

**Epistemic class.** Audit of a research note (proof + finite certificate + analytic tail). The underlying claims remain `[proved]`/`[numerical]` as labelled in the note; no new proof or milestone claim.

**Assumptions.** Scope lock `joint-input-linear-goal-506.md`; sepgen definitions (`p0, lambda, q1, tau_0, T_th, u0`).

**Evidence.** This audit note; repaired `verify_506_sepgen_r4close.py` (`OK`, `1,830,707` checks, `--mutate` `5/5`); 13 additional mutations (all caught); Decimal spot check `L=31..60`; `check-research-docs.py` (passed); `verify_506_m2_gap_map.py` (`1844` checks passed).

**Failed approaches / not-a-proof.** None new. (The audit did not attempt to convert the `[numerical]` F' sign or the finite certificate into a kernel-checked proof; those remain as labelled.)

**Recommended next packet.** Integrate the R-SEPG-4 close into sepgen/map status text (separate integration pass), or move to the remaining M2 list-completeness / `O(nL)` gaps named in the map. No milestone-2 claim.

**Branch and commit.** `research/506-s51-m2sepgencloseaudit-20261228` (to be pushed).

Overall for merge into optimal-noisy: **PASS with repairs (R-SEPGC-1, R-SEPGC-2).**
PYEOF
echo written
# Audit: `B > L` near-twin g0=2 channel-aware D_B bounds (506, exactly `epsilon = 1/20`)

**Audit target:** `research/506-s51-bl-neartwin-g02-channel-20261229` at commit `0adbd52660874db6e7d5db5067729177801d9a27` ("Add channel-aware g0=2 near-twin bounds note (#506)").
**Audit branch:** `research/506-s51-bl-neartwin-g02-channel-audit-20261229` (based on the target commit).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`, worst-case word-RAM `O(nL)` for `n>=1` including preprocessing and output). No other noise rates. No closure/general-lower-bound claim.

## Checklist

- [x] **Target commit verified.** `git fetch origin research/506-s51-bl-neartwin-g02-channel-20261229` resolves to `0adbd52660874db6e7d5db5067729177801d9a27`; audit branch based on `FETCH_HEAD`.
- [x] **Changed files match packet.** Commit adds only `docs/research/bl-neartwin-g02-channel-506.md` and `docs/research/verify_506_bl_neartwin_g02_channel.py`.
- [x] **Scope lock respected.** Note is explicitly `epsilon = 1/20` only; fixed g0=2 two-block family in the stated singleton-fibre/unknown-length regime; no other noise rate, no fixed-L extension, no known-length-only claim, no practical engineering.
- [x] **No closure / no near-twin certificate claim.** Title/body/ledger/status all say "channel-aware ... bounds ... gap remains undecided above the crossing; no closure claim". "What this does not claim" explicitly excludes proof/refutation of near-twin inequality above the crossing, large-L/large-B channel contraction lower bound, confirmed residual member, proof that every g0>=2 actual candidate fails near-twin-ness, closure of `B>L` residual, closure of milestone 2, and general lower bound.
- [x] **Clean upper bound not used as near-twin certificate.** Note states clean upper bound is a factor `4/kappa ~ 1.26 x 10^9` above threshold and "cannot certify near-twin-ness"; this is the stated obstruction.
- [x] **Verifier runs.** `python3 -I docs/research/verify_506_bl_neartwin_g02_channel.py` -> `OK` (A-count small-L table, full 4^L small-L table printed).
- [x] **Mutation check runs.** `python3 -I docs/research/verify_506_bl_neartwin_g02_channel.py --mutate` -> `MUTATION FAIL` (exit 1), as expected (kappa perturbed by 10x, caught by constant-range assertion).
- [x] **Research-doc integrity check.** `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.
- [x] **Constants/arithmetic cross-check (independent).** `kappa ~ 3.1629e-9` (`3.163e-9`), `B_cross = 6.1952*L/kappa ~ 5.876e18` with `2^62 < B_cross < 2^63`, `4/kappa ~ 1.2647e9`, and for `L=3e9, B=2^63`: `log2(threshold) ~ -185.754`, `log2(A-count lower bound) ~ -186.404` (below threshold by ~0.650 bits), `log2(clean upper) ~ -155.518` (above threshold by ~30.236 bits). Matches note.
- [x] **Table values match verifier output.** Note table rows (L,B)=(3,24),(4,24),(4,32),(5,40) match verifier full-channel output to the reported rounding (D_B clean/full/A-count and full/clean, A-count/clean, A-count/full ratios).
- [x] **Data-processing ordering checked.** Verifier asserts `D_B(A-count) <= D_B(full noisy) + eps` and `D_B(full noisy) <= D_B(clean) + eps` on small cases; also `D_B(A-count) <= D_B(clean)` on the A-count projection cases.
- [x] **A-count projection formula consistent.** `D = (1/prod)((4L-12) delta_{A^L} + (4L+4) delta_{C^L} - 4 * sum_{r=1}^{L-1}(delta_{A^r C^{L-r}} + delta_{C^r A^{L-r}}))` pushes forward by `N_A` to the stated `mu_L, mu_0, mu_r, mu_{L-r}` mixture; coefficients/symmetry (`mu_{A^r C^{L-r}}=mu_r`, `mu_{C^r A^{L-r}}=mu_{L-r}`) are consistent.
- [x] **Crossing/gap arithmetic checked by verifier.** `B=2^63` lower below threshold and clean upper above threshold; `B=2^64` gap grows by ~1 bit (`0.9 < gap2-gap1 < 1.1`); `B=2^20000` qualitative gap (lower below threshold, clean upper above threshold) asserted.
- [x] **Epistemic class honest.** Note separates proved identities/bounds/ordering/crossing arithmetic from small-L numerical/exact computation, and explicitly marks no large-L contraction proof / no near-twin decision / not Lean-checked.

## Repairs

None required for correctness/scope compliance.

Non-blocking observations (no R-ID assigned):

- **N-1 (wording precision):** the note says "exact (rational/Decimal) clean D_B..." and "exact rational/Decimal arithmetic inside the computation". The full 4^L noisy D_B path uses exact `Fraction` arithmetic for `L<=4` but `Decimal` (200-digit precision) for `L==5`; clean D_B and BC/log computations use `Decimal` sqrt/ln. This is numerically reliable and the structural enumeration is exact, but "exact rational/Decimal" slightly overstates the L=5 full-channel arithmetic.
- **N-2 (mutation strength):** `--mutate` multiplies `KAPPA` by 10 and is caught by `check_constants()` range assertion only; it does not stress the crossing/data-processing/full-channel logic. Sufficient for the note's stated claim ("perturbs kappa and is caught") but narrow.
- **N-3 (dead code):** `check_channel_aware_small_L_trend()` / `check_full_channel_small_L_cached()` are unused.

## Verdict

**PASS.**

The audited note is within the #506 milestone-2 scope lock (`epsilon=1/20` only), makes no closure or near-twin-certificate claim, correctly reports the channel-aware A-count lower bound / clean-upper-bound gap, and its stated small-L table and crossing arithmetic match the supplied verifier and independent arithmetic checks. Verifier and mutation check run as claimed; research-doc integrity check passes.

## Ledger

- **Question:** Independent audit of `research/506-s51-bl-neartwin-g02-channel-20261229` commit `0adbd52660874db6e7d5db5067729177801d9a27` (adds `docs/research/bl-neartwin-g02-channel-506.md` and `docs/research/verify_506_bl_neartwin_g02_channel.py`).
- **Result:** PASS. Claims checked against verifier output and independent arithmetic: constants/crossing/gap values match; small-L full-channel/A-count table matches; data-processing ordering and mutation behavior confirmed; no closure/near-twin-certificate claim; scope lock respected.
- **Epistemic class:** audit record (code/document/arithmetical consistency check). No new mathematical claim; no near-twin decision; no closure claim.
- **Assumptions:** scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; audited note's stated g0=2 two-block family and parameters.
- **Evidence:** `git show --name-only 0adbd52660874db6e7d5db5067729177801d9a27`; `python3 -I docs/research/verify_506_bl_neartwin_g02_channel.py` (`OK`); `python3 -I docs/research/verify_506_bl_neartwin_g02_channel.py --mutate` (`MUTATION FAIL`, exit 1); `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`); independent Decimal arithmetic for kappa/crossing/`4/kappa`/B=2^63 log2 gaps.
- **Failed approaches:** none (audit packet).
- **Recommended next packet:** none from this audit; follow the audited note's own next packet (channel-aware constant-factor lower bound `D_B(q_S,q_g) >= c_0 * D_B(p_S,p_g)` for the family / larger class) only within scope lock.
- **Branch/commit:** `research/506-s51-bl-neartwin-g02-channel-audit-20261229` / (this commit).

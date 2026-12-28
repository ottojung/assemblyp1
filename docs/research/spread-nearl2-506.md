# Spread near-L exact check: SLV/ALV and Proposition CO constants (#506, milestone 2)

Status: exact checked step; unaudited; not Lean-checked. 2026-12-28, built on
[spread-nearl-506.md](spread-nearl-506.md) (audited). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No new theorem,
no closure claim, no milestone-2 completion claim.

## Question

Make the near-L chi-quadratic moment/variance constants and the coverage
shortfall factor explicit and checkable for small `L`, supporting the
placement-free spread near-periodic route.

## Result

- Lemma SLV: for `L >= 2` and `1 <= d < L`, `Var(X_d)` has the exact pairing
  count `L*s0^2` when `2d != 0 mod L` and `2 L*s0^2` when `2d = 0 mod L`
  (the latter occurs only for even `L` with `d = L/2`); in particular, for odd
  `L`, every nonzero lag has `L*s0^2`.
- Lemma ALV: for a subset `D` of nonzero lags, `Var(sum_{d in D} X_d) =
  L*s0^2*(M + q + 2p)`, where `M=|D|`, `q` is the self-inverse half-lag
  indicator, and `p` counts complementary pairs `{d,-d}`. The bounds
  `M <= M+q+2p <= 2M` hold.
- Proposition CO: coverage shortfall factor and union-bound constants are
  checked numerically for representative `L`.
- Constants: `s0 = 171/3136`.

## Epistemic class

[proved] by direct finite enumeration for the checked ranges. [numerical] for
the representative constants and shortfall factors. No general lower bound or
closure claim is made.

## Repairs (independent audit, 2026-12-28)

- **R-SNL2-1:** Lemma SLV's case split was stated for odd `L` while including the
  impossible `2d = 0 mod L` case. Corrected to the general `L` case split; for
  odd `L` all nonzero lags have `L*s0^2`.
- **R-SNL2-2:** `check_alv_exact` now also exhausts even `L in {6,8,10}`, so the
  self-paired lag `q` and the `2 L*s0^2` diagonal term are exercised.
- **R-SNL2-3:** non-vacuous mutation branches in `verify_506_spread_nearl2.py`
  (odd SLV flip, ALV subset with `p > 0`, wrong constant) plus exact-constant
  checks.

## Evidence

[verify_506_spread_nearl2.py](verify_506_spread_nearl2.py) (standard library,
`python3 -I`; exits 0 on success, `--mutate` exits 1).

Checked ranges: SLV odd `L in {5,7,9,11}` and even half-lags
`L in {6,8,10,12}`; ALV exhaustive subsets for `L in {5,6,7,8,9,10}`;
Proposition CO for `L in {400,401,262147}` with `u = 3`; constants exact;
work comparison at `L = 400`.

## Ledger

Question: make the near-L chi-quadratic moment/variance constants and coverage
shortfall factor explicit and checkable.

Result: exact small-`L` checks pass; constants are explicit; no closure claim.

Epistemic class: [proved] finite checks; [numerical] representative constants.

Assumptions: #506 scope lock; `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths; `h = L`.

Evidence: `verify_506_spread_nearl2.py` (`OK`, `--mutate` fails).

Failed approaches: none recorded.

Recommended next packet: independent audit of this packet, then either extend the
structural near-L route or record the obstruction.

Branch/commit: `research/506-s51-m2spreadnearl2-20261226`.

# `B > L` near-twin g0=2 (L > 2.2e9) two-block family: second Fourier/eigenbasis lower-bound attempt (506, exactly `epsilon = 1/20`)

Status: **small exact research note (second Fourier/eigenbasis attempt: full Walsh spectrum of the g0=2 two-block difference; the endpoint pair mode is the extremal individual mode and no weighted aggregate of pair modes beats it; same `L^2/B^4` scaling, so no uniform constant-factor ratio bound; no closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g02-fourier2-20261229`, based on `origin/optimal-noisy`. It follows [bl-neartwin-g02-fourier-506.md](bl-neartwin-g02-fourier-506.md) and [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise). The g0=2 two-block family as in [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md): `L >= 3`, `B` a positive multiple of 4, `B/2-5 >= L`,
`S = A^p C^q`, `p=B/2+1`, `q=B/2-3`, `h=B-2`;
`g = A^{p'} C^{q'}`, `p'=B/2-1`, `q'=B/2-5`, `h'=B-6`;
`g0=2`, `prod=h*h'=(B-2)(B-6)`.
Clean difference `D = p_S - p_g = (1/prod)((4L-12) delta_{A^L} + (4L+4) delta_{C^L} - 4 sum_{r=1}^{L-1}(delta_{A^r C^{L-r}} + delta_{C^r A^{L-r}}))`.

## 2. Full Walsh spectrum of `D`

For `A=+1, C=-1` (and `G=T=0`), the A/C Walsh coefficient for mask `m subseteq [L]` is `G(m) = prod * m_m(D)`. The first note used the endpoint pair `m={0,L-1}` with `G=16(L-1)`. The full spectrum has a simple structure:

- **Pair modes (weight 2).** For `0 <= i < j < L`,
  `G({i,j}) = 16*(j-i)`. [exact, algebraic; verifier checks L=3..15]
  In particular the endpoint pair `{0,L-1}` is the unique pair mode with maximal separation `L-1`, hence maximal coefficient `16(L-1)`.

- **Even weights `2m`.** The maximal coefficient at weight `2m` is
  `G_max(2m) = 16*(L-m)` (for `1 <= m <= L/2`). [exact; verifier checks]
  Thus weight 2 (`m=1`) gives `16(L-1)`, weight 4 gives `16(L-2)`, etc.

- **Odd weights.** Every odd-weight mode has `|G| = 16` (constant), negligible against the `O(L)` even modes. [exact; verifier checks]

## 3. Eigenvalue dominance

The channel eigenvalue for a mode of weight `k` is `lambda^k` (`lambda=14/15`). The noisy linear functional for a single mode is therefore `lambda^k * G(m)/prod`. Comparing any mode to the endpoint pair:

- Even weight `2m` (`m>=2`): ratio of noisy functionals is
  `lambda^{2m-2} * (L-m)/(L-1) < 1` for all `L>=3`. [checked]
- Odd weights: `16*lambda^k` is dominated by `16*(L-1)*lambda^2` for `L>=3`. [checked]

Hence, among individual Fourier modes, the endpoint pair `{0,L-1}` is the extremal one; no other single mode can improve the constant of the first Fourier bound. [proved dominance inequality]

## 4. Aggregation cannot beat the endpoint mode

A natural second attempt is to aggregate several pair modes. For any subset `T` of pair modes, the averaged test function
`f_T = (1/|T|) sum_{(i,j) in T} chi_{ij}` has `||f_T||_infty <= 1`, and its noisy linear functional is
`lambda^2 * 16 * (average separation in T) / prod`.
Since every separation is at most `L-1`, the average separation is at most `L-1`, with equality only when `T` consists solely of the endpoint pair. The same holds for weighted averages `sum w_d chi_{ij}` normalized by `sum w_d`: the resulting ratio `sum w_d*d / sum w_d` is a weighted average of separations `d in {1,...,L-1}`, hence at most `L-1`. [proved by averaging; verifier checks random subsets and power weightings]

Therefore no aggregate of pair modes improves on the endpoint-mode coefficient `16(L-1)`. The first Fourier bound is optimal within the class of tests built from pair (weight-2) Walsh modes. [exact averaging argument; not a global optimality proof over all sup<=1 functions]

## 5. Consequence: same scaling obstruction

The best Fourier/eigenbasis lower bound obtainable this way remains
`TV(q_S,q_g) >= 8*lambda^2*(L-1)/prod`,
`D_B(q_S,q_g) >= 32*lambda^4*(L-1)^2/prod^2 ~ 24.283*(L-1)^2/prod^2`.
Since `prod ~ B^2` and `D_B(p_S,p_g) ~ 4L/B^3`, the ratio lower bound scales as `~6.071*L/B` and decays to 0 as `B/L -> infinity`. Thus this second Fourier attempt also does **not** yield a uniform constant-factor lower bound `D_B(q_S,q_g) >= c_0 D_B(p_S,p_g)` with `c_0 > kappa/4`, and does not decide the near-twin inequality above the crossing. [same obstruction as the first note]

Numerical checks (verifier) on small cases confirm the endpoint-mode lower bound exceeds the best weighted pair aggregate lower bound, and the `1/B` ratio decay. [finite computation]

## 6. What this does not claim

- No uniform constant-factor lower bound on `D_B(q_S,q_g)/D_B(p_S,p_g)`.
- No proof or refutation of the near-twin inequality for the g0=2 family above the crossing.
- No large-`L`/large-`B` theorem.
- No construction of a confirmed residual member.
- No proof that every g0>=2 actual candidate fails near-twin-ness.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No other noise rate.
- No Lean-checked statement.
- Not a global optimality proof over all `||f||_infty <= 1` tests; only over the Fourier/eigenbasis aggregates examined.

## 7. Verifier

[verify_506_bl_neartwin_g02_fourier2.py](verify_506_bl_neartwin_g02_fourier2.py) (stdlib only, deterministic, `--mutate`). It checks: constants; pair formula `G({i,j})=16*(j-i)`; even-weight extrema; eigenvalue dominance; aggregation bound; numerical comparison; scaling sanity. Mutation (`--mutate`) perturbs the pair coefficient and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g02_fourier2.py` (prints table + `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g02_fourier2.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g02-fourier-506.md](bl-neartwin-g02-fourier-506.md)
- [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md)
- [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)
- [bl-neartwin-g02-chicontract-506.md](bl-neartwin-g02-chicontract-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a second Fourier/eigenbasis lower bound for `D_B(q_S,q_g)/D_B(p_S,p_g)` for the g0=2 two-block family (explicit constant if possible). No closure/near-twin certificate claim.

**Result:** The full Walsh spectrum of the g0=2 difference `D` was computed. Pair modes satisfy `G({i,j})=16*(j-i)`, so the endpoint pair `{0,L-1}` is the unique maximal pair mode (`16(L-1)`). Even-weight extrema are `16*(L-m)` at weight `2m`; odd weights are `O(1)`. After including the channel eigenvalue `lambda^k`, the endpoint pair dominates every other individual mode. Aggregating pair modes cannot beat it: any (weighted) average has coefficient `16 * (average separation) <= 16(L-1)`. Consequently the best Fourier/eigenbasis bound remains the first note's `TV >= 8*lambda^2*(L-1)/prod`, `D_B >= 32*lambda^4*(L-1)^2/prod^2 ~ 24.283*(L-1)^2/prod^2`, with the same `L^2/B^4` scaling and `~6.071*L/B` decaying ratio. No uniform constant-factor ratio bound and no near-twin decision.

**Epistemic class:** exact algebraic identities (pair formula, even/odd weight extrema, eigenvalue dominance, aggregation averaging). Exact finite computation (small cases, scaling sanity). No uniform ratio-constant theorem. No near-twin decision. Not Lean-checked. Not a global optimality proof over all `||f||_infty <= 1` tests.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; g0=2 two-block family parameters as stated.

**Evidence:** [verify_506_bl_neartwin_g02_fourier2.py](verify_506_bl_neartwin_g02_fourier2.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` (to be run).

**Failed approaches / limitations:** The second Fourier attempt (full spectrum + aggregation of pair modes) does not improve the first bound's constant or scaling; the endpoint pair mode is extremal among the examined aggregates. A full-mass / signal-specific bound (not modewise) would be needed for a uniform ratio constant.

**Recommended next packet:** A signal-specific lower bound on `D_B(q_S,q_g)` for this family that uses the mixture/erasure structure rather than a single Walsh mode, aiming for a `c*L/B^3` scale; or prove that channel contraction makes the family a near-twin for `B` above the (improved) crossing.

**Branch:** `research/506-s51-bl-neartwin-g02-fourier2-20261229`
**Commit:** (this commit)
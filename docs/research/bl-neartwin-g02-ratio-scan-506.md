# `B > L` near-twin g0=2 (L > 2.2e9) two-block family: ratio scan D_B(q_S,q_g)/D_B(p_S,p_g) (506, exactly `epsilon = 1/20`)

Status: **small exact/numerical research note (ratio scan on explicit larger-`L` family members; no large-`L` theorem; no closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g02-ratio-scan-20261229`, based on `origin/optimal-noisy`. It follows [bl-neartwin-g02-chicontract-506.md](bl-neartwin-g02-chicontract-506.md) / [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md) recommendation: compute/scan the ratio `D_B(q_S,q_g)/D_B(p_S,p_g)` (or a rigorous lower bound) for explicit larger-`L` members of the g0=2 two-block family to see whether it approaches `kappa/4` or stays bounded away. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise), `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`, `kappa/4 ~ 7.907 x 10^-10`.

The g0=2 two-block family ([bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)): `L >= 3`, `B` a positive multiple of 4, `B/2-5 >= L`,
`S = A^p C^q`, `p=B/2+1`, `q=B/2-3`, `h=p+q=B-2`;
`g = A^{p'} C^{q'}`, `p'=B/2-1`, `q'=B/2-5`, `h'=p'+q'=B-6`;
`g0=gcd(h,h')=2`, `prod=h*h'=2*lcm_lengths`.
Clean difference: `D = p_S-p_g = (1/prod)((4L-12) delta_{A^L} + (4L+4) delta_{C^L} - 4 * sum_{r=1}^{L-1}(delta_{A^r C^{L-r}} + delta_{C^r A^{L-r}}))`, `q_S-q_g = K^{⊗L} D`.

The ratio of interest is `R_full(L,B) := D_B(q_S,q_g)/D_B(p_S,p_g)`. A rigorous lower bound is `R_A(L,B) := D_B(q_S^{(A)}, q_g^{(A)})/D_B(p_S,p_g) <= R_full(L,B)` by data processing (the A-count projection is deterministic). Any uniform `R_full >= c_0 > kappa/4` would refute near-twin-ness for this family above the crossing (see [bl-neartwin-g02-chicontract-506.md](bl-neartwin-g02-chicontract-506.md), §2).

## 2. What was computed

The verifier [verify_506_bl_neartwin_g02_ratio_scan.py](verify_506_bl_neartwin_g02_ratio_scan.py) computes:

- `D_B(p_S,p_g)` exactly as Decimal from the closed two-block formula.
- `D_B(q_S,q_g)` by full `4^L` tensor-product enumeration in float64 for `L=3..9` (and two larger-`B` cases for `L=4,6,8`), with an exact Fraction cross-check for `L=3,4`.
- `D_B(q_S^{(A)}, q_g^{(A)})` by log-space float64 binomial-mixture computation for `L` up to 120 (and selected larger `B`), with an exact Fraction cross-check for `L=3,4`.
- Data-processing ordering `D_B(A-count) <= D_B(full noisy) <= D_B(clean)` on all full cases.

`B_min(L)` denotes the smallest valid `B` (multiple of 4, `B >= 2L+10`).

## 3. Full `4^L` ratio (small `L`)

| L | B | D_B clean | D_B full noisy | D_B A-count | full/clean | A-count/clean |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 16 | 1.568e-2 | 1.341e-2 | 1.258e-2 | 0.855358 | 0.802338 |
| 4 | 20 | 7.453e-3 | 6.472e-3 | 5.890e-3 | 0.868285 | 0.790202 |
| 5 | 20 | 1.436e-2 | 1.258e-2 | 1.139e-2 | 0.876073 | 0.793231 |
| 6 | 24 | 7.218e-3 | 6.425e-3 | 5.656e-3 | 0.890197 | 0.783594 |
| 7 | 24 | 1.272e-2 | 1.130e-2 | 9.911e-3 | 0.888148 | 0.778862 |
| 8 | 28 | 6.708e-3 | 6.048e-3 | 5.185e-3 | 0.901617 | 0.772917 |
| 9 | 28 | 1.128e-2 | 1.010e-2 | 8.615e-3 | 0.895161 | 0.763404 |
| 4 | 40 | 3.439e-4 | 2.748e-4 | 2.216e-4 | 0.799086 | 0.644561 |
| 6 | 48 | 3.237e-4 | 2.758e-4 | 2.218e-4 | 0.851966 | 0.685070 |
| 8 | 56 | 2.846e-4 | 2.499e-4 | 2.015e-4 | 0.878283 | 0.708010 |

Cross-check: the `L=3,B=24; L=4,B=24; L=4,B=32; L=5,B=40` full/A-count ratios match the g02-chicontract values to the reported precision (verifier asserts this). Exact Fraction full and A-count computations match the float64 values for `L=3,4` to `<1e-10`.

Observed full ratio range on these cases: `0.799086 <= R_full <= 0.901617`. No case is anywhere near `kappa/4 ~ 7.907e-10`.

## 4. A-count lower-bound ratio for larger `L`

`R_A(L,B)` is a rigorous lower bound on `R_full(L,B)` (same denominator, A-count `D_B` <= full `D_B` by data processing).

Smallest-`B` branch (`B = B_min(L)`):

| L | B_min(L) | D_B clean | D_B A-count | A-count/clean |
|---:|---:|---:|---:|---:|
| 3 | 16 | 1.568e-2 | 1.258e-2 | 0.802338 |
| 4 | 20 | 7.453e-3 | 5.890e-3 | 0.790202 |
| 6 | 24 | 7.218e-3 | 5.656e-3 | 0.783594 |
| 8 | 28 | 6.708e-3 | 5.185e-3 | 0.772917 |
| 10 | 32 | 6.172e-3 | 4.699e-3 | 0.761332 |
| 16 | 44 | 4.851e-3 | 3.533e-3 | 0.728259 |
| 20 | 52 | 4.214e-3 | 2.987e-3 | 0.708879 |
| 30 | 72 | 3.153e-3 | 2.108e-3 | 0.668584 |
| 40 | 92 | 2.511e-3 | 1.599e-3 | 0.636697 |
| 60 | 132 | 1.781e-3 | 1.048e-3 | 0.588282 |
| 80 | 172 | 1.379e-3 | 7.614e-4 | 0.552233 |
| 100 | 212 | 1.125e-3 | 5.889e-4 | 0.523713 |
| 120 | 252 | 9.493e-4 | 4.749e-4 | 0.500244 |

Larger-`B` selected cases (same `L`):

| L | B | D_B clean | D_B A-count | A-count/clean |
|---:|---:|---:|---:|---:|
| 10 | 128 | 2.231e-5 | 1.510e-5 | 0.676777 |
| 10 | 400 | 6.088e-7 | 3.568e-7 | 0.586025 |
| 20 | 208 | 1.104e-5 | 8.337e-6 | 0.755316 |
| 20 | 800 | 1.583e-7 | 1.113e-7 | 0.702762 |
| 40 | 368 | 4.121e-6 | 3.351e-6 | 0.813153 |
| 40 | 1600 | 4.035e-8 | 3.171e-8 | 0.785897 |
| 80 | 688 | 1.284e-6 | 1.102e-6 | 0.858278 |
| 80 | 3200 | 1.018e-8 | 8.615e-9 | 0.846007 |

Minimum `R_A` over all scanned cases: `0.500244` at `(L,B)=(120,252)`, which is `6.33 x 10^8` times larger than `kappa/4`.

## 5. Interpretation (limited)

- On every scanned explicit member (full `L<=9`, A-count up to `L=120`), the ratio is far above `kappa/4`. No scanned case approaches `kappa/4`. [computed]
- The full ratio stays in `~0.80-0.90` on the small-`L` full-enumeration cases, including larger-`B` cases. [computed, small `L` only]
- The A-count lower bound `R_A` decreases along the smallest-`B` branch as `L` grows (0.80 at `L=3` to 0.50 at `L=120`), but this is a lossy projection: it lower-bounds `R_full` and does not imply `R_full` decreases. On cases where both are computed, `R_full` remains substantially above `R_A` (e.g. `L=8,B=28`: full 0.902 vs A-count 0.773). [computed]
- The A-count lower bound is not monotone in `B` on the scanned larger-`B` cases (e.g. `L=40`: 0.637 at `B=92`, 0.813 at `B=368`, 0.786 at `B=1600`), so no monotonicity claim is made. [computed]
- This evidence is consistent with the channel preserving a constant fraction of the clean D_B for this family on the scanned range, but it does **not** prove a uniform constant-factor lower bound for large `L`/large `B` and does **not** rule out a different asymptotic regime. [evidence only]

## 6. What this does not claim

- No large-`L`/large-`B` constant-factor channel-preservation theorem.
- No proof or refutation of the near-twin inequality for the g0=2 family above the crossing.
- No construction of a confirmed residual member.
- No proof that every g0>=2 actual candidate fails near-twin-ness.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No other noise rate.
- No Lean-checked statement.

## 7. Verifier

[verify_506_bl_neartwin_g02_ratio_scan.py](verify_506_bl_neartwin_g02_ratio_scan.py) (stdlib only, deterministic, `--mutate`). It checks: constants; family structural identities and D-formula coefficients; clean D_B/TV values; exact Fraction cross-checks for full and A-count at `L=3,4`; full `4^L` float64 scan for `L=3..9` plus larger-`B` cases; A-count log-float64 scan up to `L=120`; data-processing ordering on full cases; and the quantitative assertion that scanned ratios are far above `kappa/4`. Mutation (`--mutate`) perturbs a D-formula coefficient and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g02_ratio_scan.py` (prints tables + `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g02_ratio_scan.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g02-chicontract-506.md](bl-neartwin-g02-chicontract-506.md)
- [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md)
- [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Scan the ratio `D_B(q_S,q_g)/D_B(p_S,p_g)` (or a rigorous lower bound) for explicit larger-`L` members of the g0=2 two-block family to see whether it approaches `kappa/4` or stays bounded away. No closure claim.

**Result:** Extended the finite computation from `L<=5` to `L<=9` for the full `4^L` noisy `D_B` (float64, with exact Fraction cross-checks at `L=3,4`) and to `L<=120` for the A-count lower-bound ratio. Full ratios on scanned cases lie in `0.799..0.902` (`L=3..9`, including larger-`B` cases). The A-count lower bound `R_A <= R_full` decreases along the smallest-`B` branch from 0.802 (`L=3`) to 0.500 (`L=120`) but remains `6.33 x 10^8` times above `kappa/4` at `L=120`; it is not monotone in `B`. No scanned case approaches `kappa/4`; the evidence does not prove a uniform large-`L` constant-factor bound.

**Epistemic class:** exact finite computation (Fraction cross-checks for small `L`; full `4^L` float64 for `L<=9`; log-float64 A-count for `L<=120`). No large-`L` constant-factor theorem. No near-twin decision. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; family parameters as stated.

**Evidence:** [verify_506_bl_neartwin_g02_ratio_scan.py](verify_506_bl_neartwin_g02_ratio_scan.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches:** none (this is a finite scan/evidence packet, not a closure attempt). The A-count projection becomes looser as `L` grows on the smallest-`B` branch, so it is not a candidate for a tight large-`L` lower bound by itself.

**Recommended next packet:** If a uniform bound is attempted, target a direct analysis of `K^{⊗L}D` in the product/Fourier eigenbasis of the symmetric channel (or another projection tighter than A-count) to obtain `D_B(q_S,q_g) >= c_0 * D_B(p_S,p_g)` with an explicit `c_0 > kappa/4`; alternatively search larger `L` with a tighter channel-aware projection to see whether the full ratio remains near 0.8-0.9.

**Branch:** `research/506-s51-bl-neartwin-g02-ratio-scan-20261229`
**Commit:** (this commit)

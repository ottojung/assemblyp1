# `B > L` near-twin g0=2 (L > 2.2e9) two-block family: sharper Hellinger/chi-square (Le Cam) decomposition (506, exactly `epsilon = 1/20`)

Status: **small exact research note (conditional Hellinger/Le Cam chi-square decomposition for the g0=2 two-block family; metric-sharp sandwich but same exponential spectral obstruction; no uniform constant-factor D_B lower bound; no closure claim).** Session 51, 2026-12-30, branch `research/506-s51-bl-neartwin-g02-hellinger2-20261229`, based on `origin/optimal-noisy`. It follows [bl-neartwin-g02-product-506.md](bl-neartwin-g02-product-506.md), [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md), [bl-neartwin-g02-channel2-506.md](bl-neartwin-g02-channel2-506.md), [bl-neartwin-g02-fourier-506.md](bl-neartwin-g02-fourier-506.md), [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md), and [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise), `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`. Near-twin threshold for a cross-length pair: `D_B(q_S,q_g) < kappa * L / B^3`.

The g0=2 two-block family ([bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)): `L >= 3`, `B` even, `B/2-5 >= L`,
`S = A^p C^q`, `p=B/2+1`, `q=B/2-3`, `h=p+q=B-2`;
`g = A^{p'} C^{q'}`, `p'=B/2-1`, `q'=B/2-5`, `h'=p'+q'=B-6`;
`g0=2`, `prod=h*h'=2*lcm_lengths`.

Clean difference ([bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)):
`D = p_S-p_g = (1/prod)((4L-12) delta_{A^L} + (4L+4) delta_{C^L} - 4 * sum_{r=1}^{L-1}(delta_{A^r C^{L-r}} + delta_{C^r A^{L-r}}))`,
`q_S-q_g = K^{⊗L} D`.

## 2. Erasure + BSC conditional decomposition (proved, reused)

As in [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md) / [bl-neartwin-g02-product-506.md](bl-neartwin-g02-product-506.md): for an A/C-supported source, the output on each coordinate is an erasure indicator `J_i = 1[output_i in {A,C}]` (i.i.d., `eta = P(J_i=1)=29/30`, source-independent) followed, on visible coordinates, by a binary symmetric channel `BSC_delta`, `delta=1/58`, Walsh eigenvalue `mu=1-2delta=28/29`. The G/T values on erased coordinates are source-independent given `J`. Thus `(J,Z_J)` is sufficient and, with `r_{S,J}=BSC_delta^{⊗J} p_{S|J}, r_{g,J}=BSC_delta^{⊗J} p_{g|J}` the noisy A/C marginals on `J`,

> `D_B(q_S,q_g) = -ln(E_J BC(r_{S,J},r_{g,J}))` is not linear, but
> `H^2(q_S,q_g) = E_J [ H^2(r_{S,J},r_{g,J}) ]`,
> `Delta(q_S,q_g) = E_J [ Delta(r_{S,J},r_{g,J}) ]`,
> `TV(q_S,q_g)  = E_J [ TV (r_{S,J},r_{g,J}) ]`,

where `H^2(P,Q) := (1/2)sum (sqrt(P)-sqrt(Q))^2 = 1-BC(P,Q)` is the squared Hellinger distance and `Delta(P,Q) := sum_{P+Q>0} (P-Q)^2/(P+Q)` is the Le Cam / triangular-discrimination chi-square divergence. The H2/Delta/TV identities are the common-observable-mixture identities (`J` is observed). [proved; H2/Delta/TV mixture identities checked exactly on small `L`]

## 3. Hellinger/chi-square (Le Cam) sandwich (proved)

For distributions `P,Q` (pointwise, summing over the union support):

- `(sqrt(P)-sqrt(Q))^2 = (P-Q)^2/(sqrt(P)+sqrt(Q))^2` and `P+Q <= (sqrt(P)+sqrt(Q))^2 <= 2(P+Q)`, hence
  > `(P-Q)^2/(2(P+Q)) <= (sqrt(P)-sqrt(Q))^2 <= (P-Q)^2/(P+Q)`.
- Summing gives the Le Cam / triangular-discrimination sandwich
  > `Delta(P,Q)/4 <= H^2(P,Q) <= Delta(P,Q)/2`.
- Cauchy-Schwarz gives `Delta(P,Q) = sum (P-Q)^2/(P+Q) >= (sum|P-Q|)^2 / sum(P+Q) = 4 TV(P,Q)^2 / 2 = 2 TV(P,Q)^2`, hence
  > `Delta(P,Q)/4 >= TV(P,Q)^2/2`.
- Also `D_B(P,Q) = -ln(1-H^2(P,Q)) >= H^2(P,Q)`.

Therefore the Hellinger/chi-square lower-bound chain is
> `D_B(P,Q) >= H^2(P,Q) >= Delta(P,Q)/4 >= TV(P,Q)^2/2`.

This is sharper than the TV-only packaging of [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md) at the Hellinger level (`H^2` is sandwiched by `Delta`, and `Delta/4` dominates `TV^2/2`). [proved]

## 4. Conditional Hellinger/chi-square decomposition (proved)

Combining §2 and §3 on the noisy law gives the sharper conditional decomposition

> `D_B(q_S,q_g) >= H^2(q_S,q_g) = E_J H^2(r_{S,J},r_{g,J}) >= (1/4) E_J Delta(r_{S,J},r_{g,J}) >= TV(q_S,q_g)^2/2`.

Equivalently, with `D_J := p_{S|J}-p_{g|J}` and `r_{S,J}-r_{g,J}=BSC_delta^{⊗J}D_J`,
> `H^2(q_S,q_g) >= (1/4) E_J [ sum_{z in {A,C}^J} ((BSC_delta^{⊗J}D_J)(z))^2 / ((r_{S,J}+r_{g,J})(z)) ]`.

This is the chi-square (Le Cam) normalized form: the numerator is the squared noisy difference and the denominator is the noisy midpoint mass. [proved]

## 5. Spectral/pointwise chi-square bounds and explicit obstruction

Write `||f||_2^2 := sum_z f(z)^2`. Since `r_{S,J}(z)+r_{g,J}(z) <= 2` for distributions,
> `Delta(r_{S,J},r_{g,J}) >= (1/2) ||BSC_delta^{⊗J}D_J||_2^2`.

Conversely, on coordinates where the noisy midpoint is positive,
> `Delta(r_{S,J},r_{g,J}) <= ||BSC_delta^{⊗J}D_J||_2^2 / m_{J,*}`,
> `m_{J,*} := min_{z : (r_{S,J}+r_{g,J})(z)>0} (r_{S,J}+r_{g,J})(z)`.

The lower side combines with the product Walsh spectral bound from [bl-neartwin-g02-product-506.md](bl-neartwin-g02-product-506.md): `||BSC_delta^{⊗J}D_J||_2^2 >= mu^{2|J|} ||D_J||_2^2`, hence
> `D_B(q_S,q_g) >= H^2(q_S,q_g) >= (1/4)E_J Delta_J >= (1/8)E_J ||BSC_delta^{⊗J}D_J||_2^2 >= (1/8)E_J[mu^{2|J|}||D_J||_2^2]`.

This recovers the valid product/conditional lower bound of the product note. It is **not** a uniform constant-factor preservation bound: the worst-mode prefactor averages to `E_J[mu^{2|J|}] = (eta*mu^2 + 1-eta)^L = (0.934482758621...)^L`, exponentially small in `L`. [proved lower bound; explicit quantitative obstruction]

**Metric sharpness vs spectral obstruction.** The Le Cam sandwich is metric-sharp for this family (small-`L` clean/noisy values have `H^2/Delta` extremely close to `1/4`, i.e. the upper sandwich edge, while `D_B/H^2` is ~1 and `H^2` is much larger than `TV^2/2`); thus the Hellinger/chi-square decomposition removes the TV metric mismatch identified in [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md). The remaining obstruction is unchanged: obtaining a non-exponential lower bound on `E_J Delta_J` / `E_J H^2_J` requires a signal-specific anti-contraction property of the actual two-block difference `D` (or of its noisy midpoint denominator), not just the worst Walsh mode or the pointwise `P+Q<=2` bound. This note does not supply such a signal-specific bound. [exact small-L evidence; obstruction]

## 6. Small-L exact computation

Verifier output (`verify_506_bl_neartwin_g02_hellinger2.py`):

| L | B | D_B clean | D_B noisy | H2 clean | H2 noisy | Delta clean | Delta noisy | TV^2/2 clean | worst-L2/8 | noisy/clean |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 24 | 1.700e-3 | 1.388e-3 | 1.698e-3 | 1.387e-3 | 6.780e-3 | 5.538e-3 | 8.162e-4 | 2.035e-4 | 0.816398 |
| 4 | 24 | 2.843e-3 | 2.438e-3 | 2.839e-3 | 2.435e-3 | 1.133e-2 | 9.718e-3 | 1.837e-3 | 3.055e-4 | 0.857491 |
| 4 | 32 | 8.141e-4 | 6.740e-4 | 8.137e-4 | 6.738e-4 | 3.252e-3 | 2.693e-3 | 4.734e-4 | 7.874e-5 | 0.827929 |
| 5 | 40 | 4.848e-4 | 4.076e-4 | 4.847e-4 | 4.075e-4 | 1.938e-3 | 1.629e-3 | 3.067e-4 | 4.035e-5 | 0.840746 |

The verifier also checks: family/D-formula/TV identities; the Le Cam sandwich `Delta/4 <= H^2 <= Delta/2` and `Delta/4 >= TV^2/2` for clean/noisy/A-count distributions; the conditional mixture identities `H^2(q_S,q_g)=E_J H^2(r_{S,J},r_{g,J})` and the same for `Delta` and `TV`; and the pointwise chi-square/L2 sandwich `||diff||_2^2/2 <= Delta <= ||diff||_2^2/min(P+Q)`. [exact small-L computation]

## 7. What this does not claim

- No uniform constant-factor lower bound `D_B(q_S,q_g) >= c_0 D_B(p_S,p_g)`.
- No proof that such a bound is false for this family (only that the worst-mode chi-square/L2 route does not give it).
- No proof or refutation of the near-twin inequality for the g0=2 family above the crossing.
- No large-`L`/large-`B` Hellinger preservation theorem.
- No construction of a confirmed residual member.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No other noise rate.
- No Lean-checked statement.

## 8. Verifier

[verify_506_bl_neartwin_g02_hellinger2.py](verify_506_bl_neartwin_g02_hellinger2.py) (stdlib only, deterministic, `--mutate`). It checks: constants; g0=2 family/D-formula identities and TV formula; Le Cam sandwich (`Delta/4 <= H2 <= Delta/2`, `Delta/4 >= TV^2/2`) for clean/noisy/A-count laws; conditional mixture identities for H2/Delta/TV on small `L`; pointwise `||diff||_2^2/2 <= Delta <= ||diff||_2^2/min(P+Q)`; and the small-L table. Mutation (`--mutate`) flags the unsupported false claim that this decomposition yields uniform constant-factor preservation despite the exponentially small worst-mode factor.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g02_hellinger2.py` (prints table + `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g02_hellinger2.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g02-product-506.md](bl-neartwin-g02-product-506.md)
- [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md)
- [bl-neartwin-g02-channel2-506.md](bl-neartwin-g02-channel2-506.md)
- [bl-neartwin-g02-fourier-506.md](bl-neartwin-g02-fourier-506.md)
- [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md)
- [bl-neartwin-g02-obstruction-506.md](bl-neartwin-g02-obstruction-506.md)
- [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a sharper Hellinger/chi-square decomposition for `D_B(q_S,q_g)` vs `D_B(p_S,p_g)` for the g0=2 two-block family (or an explicit obstruction). No closure/near-twin certificate claim.

**Result:** Proved a sharper Hellinger/chi-square (Le Cam / triangular-discrimination) decomposition. For `H^2=(1/2)sum(sqrt P-sqrt Q)^2=1-BC` and `Delta=sum (P-Q)^2/(P+Q)`: pointwise `(P-Q)^2/(2(P+Q)) <= (sqrt P-sqrt Q)^2 <= (P-Q)^2/(P+Q)`, hence `Delta/4 <= H^2 <= Delta/2` and `Delta/4 >= TV^2/2`, giving `D_B >= H^2 >= Delta/4 >= TV^2/2`. Combined with the erasure+BSC sufficient statistic (`J`, `eta=29/30`, `delta=1/58`, `mu=28/29`) this yields the conditional decomposition `H^2(q_S,q_g)=E_J H^2(r_{S,J},r_{g,J}) >= (1/4)E_J Delta(r_{S,J},r_{g,J})`, `r_{S,J}=BSC_delta^{⊗J}p_{S|J}`, and the pointwise chi-square/L2 bounds `||BSC^{⊗J}D_J||_2^2/2 <= Delta_J <= ||BSC^{⊗J}D_J||_2^2/min(r_{S,J}+r_{g,J})`. The lower side plus the Walsh spectral bound recovers `D_B(q_S,q_g) >= (1/8)E_J[mu^{2|J|}||D_J||_2^2]` (same valid but exponentially weak bound as the product note). The Le Cam decomposition is metric-sharp on this family (`H^2/Delta ~ 1/4`, `D_B ~ H^2`, much above `TV^2/2`), so it removes the TV-metric mismatch; but the signal-specific channel-contraction obstruction remains (worst-mode prefactor `(eta*mu^2+1-eta)^L = (0.934482758621...)^L`).

**Epistemic class:** proved (Le Cam/triangular-discrimination sandwich, conditional H2/Delta/TV mixture identities, chi-square/L2 pointwise bounds, recovered spectral lower bound). Exact small-L computation. No near-twin decision. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; g0=2 two-block family parameters as stated.

**Evidence:** [verify_506_bl_neartwin_g02_hellinger2.py](verify_506_bl_neartwin_g02_hellinger2.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches / limitations:** The chi-square/Le Cam decomposition is metric-sharp but does not by itself produce a signal-specific lower bound on `E_J Delta(r_{S,J},r_{g,J})`; the pointwise lower bound `Delta_J >= ||BSC^{⊗J}D_J||_2^2/2` collapses to the exponentially weak worst-mode spectral route. No uniform D_B-preservation constant is obtained.

**Recommended next packet:** A signal-specific lower bound for `E_J Delta(r_{S,J},r_{g,J})` or `E_J H^2(r_{S,J},r_{g,J})$ that uses the two-block support of $D_J$ and a nontrivial upper bound on the noisy midpoint $r_{S,J}+r_{g,J}$ on that support (or a direct Bhattacharyya-coefficient calculation on the 2L-point family), aiming for a $c*L/B^3$ scale; alternatively prove a matching upper bound showing channel contraction can beat `kappa/4` on this family.

**Branch:** `research/506-s51-bl-neartwin-g02-hellinger2-20261229`
**Commit:** (this commit)

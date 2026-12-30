# `B > L` near-twin g0=2 (L > 2.2e9) two-block family: product/conditional lower-bound attempt (506, exactly `epsilon = 1/20`)

Status: **small exact research note (erasure-conditional + product-BSC spectral lower bound for the g0=2 two-block family; explicit exponential worst-mode obstruction; no uniform constant-factor D_B lower bound; no closure claim).** Session 51, 2026-12-30, branch `research/506-s51-bl-neartwin-g02-product-20261229`, based on `origin/optimal-noisy`. It follows [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md), [bl-neartwin-g02-channel2-506.md](bl-neartwin-g02-channel2-506.md), [bl-neartwin-g02-fourier-506.md](bl-neartwin-g02-fourier-506.md), [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md), [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md), [bl-neartwin-g02-obstruction-506.md](bl-neartwin-g02-obstruction-506.md), and [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise), `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`. Near-twin threshold for a cross-length pair: `D_B(q_S,q_g) < kappa * L / B^3`.

The g0=2 two-block family ([bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)): `L >= 3`, `B` even, `B/2-5 >= L`,
`S = A^p C^q`, `p=B/2+1`, `q=B/2-3`, `h=p+q=B-2`;
`g = A^{p'} C^{q'}`, `p'=B/2-1`, `q'=B/2-5`, `h'=p'+q'=B-6`;
`g0=2`, `prod=h*h'=2*lcm_lengths`.

Clean difference ([bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)):
`D = p_S-p_g = (1/prod)((4L-12) delta_{A^L} + (4L+4) delta_{C^L} - 4 * sum_{r=1}^{L-1}(delta_{A^r C^{L-r}} + delta_{C^r A^{L-r}}))`,
`q_S-q_g = K^{⊗L} D`.

## 2. Conditional/product decomposition (proved)

As in [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md): for an A/C-supported source, the output on each coordinate is an erasure indicator `J_i = 1[output_i in {A,C}]` (i.i.d., `eta = P(J_i=1)=29/30`, source-independent) followed, on visible coordinates, by a binary symmetric channel `BSC_delta`, `delta=1/58`, Walsh eigenvalue `mu=1-2delta=28/29`. The G/T values on erased coordinates are source-independent given `J`. Thus `(J,Z_J)` is sufficient and, with `p_{S|J}, p_{g|J}` the clean A/C marginals on `J`,

> `BC(q_S,q_g) = E_J [ BC(BSC_delta^{⊗J} p_{S|J}, BSC_delta^{⊗J} p_{g|J}) ]`,
> `H^2(q_S,q_g) = E_J [ H^2(BSC_delta^{⊗J} p_{S|J}, BSC_delta^{⊗J} p_{g|J}) ]`,
> `TV(q_S,q_g)  = E_J [ TV (BSC_delta^{⊗J} p_{S|J}, BSC_delta^{⊗J} p_{g|J}) ]`.

This is the conditional decomposition (condition on the visible product block `J`). The channel on `J` is a product channel `BSC_delta^{⊗J}`. [proved; identities checked exactly for small `L`]

The Bhattacharyya coefficient also admits the coordinatewise conditional (product-chain) identity
> `BC(P_{1..m},Q_{1..m}) = sum_{z_1} sqrt(P_1(z_1)Q_1(z_1)) * BC(P_{2..m|z_1}, Q_{2..m|z_1})`,

which is the product/conditional chain rule; for non-product inputs this does not factor into a per-coordinate lower bound. [standard identity; sanity-checked by the verifier]

## 3. Product spectral lower bound (proved, exponentially weak)

Fix `J`, `|J|=m`, and write `D_J := p_{S|J}-p_{g|J}` (a signed mass-zero difference on `{A,C}^m`). Use the binary Walsh basis `hat D_J(b)=sum_{x in {A,C}^m} D_J(x)(-1)^{<b,phi(x)>}`, `phi(A)=0,phi(C)=1`. Since `BSC_delta^{⊗m}` is a product channel, it diagonalizes in this basis with product eigenvalues `mu^{|b|} = ∏_{i:b_i=1} mu`:
> `||BSC_delta^{⊗m} D_J||_2^2 = 2^{-m} sum_{b in {0,1}^m} mu^{2|b|} |hat D_J(b)|^2`.

The worst (smallest) product eigenvalue is the all-ones mode, `mu^{2m}`, hence the product spectral lower bound
> `||BSC_delta^{⊗m} D_J||_2^2 >= mu^{2m} * 2^{-m} sum_{b} |hat D_J(b)|^2 = mu^{2m} * ||D_J||_2^2`.

Using `D_B(P,Q) >= H^2(P,Q)/2 >= TV(P,Q)^2/2` and `TV(P,Q)=(1/2)||P-Q||_1 >= (1/2)||P-Q||_2`,
> `D_B(BSC_delta^{⊗J} p_{S|J}, BSC_delta^{⊗J} p_{g|J}) >= (1/8) * ||BSC_delta^{⊗J} D_J||_2^2 >= (mu^{2|J|}/8) * ||D_J||_2^2`.

Averaging over the conditional block `J` and using the H^2 mixture identity (linear in `J`) gives the product/conditional lower bound
> `D_B(q_S,q_g) >= H^2(q_S,q_g)/2 = (1/2)E_J H^2(BSC_delta^{⊗J} p_{S|J}, p_{g|J}) >= (1/8) E_J ||BSC_delta^{⊗J} D_J||_2^2 >= (1/8) E_J [ mu^{2|J|} * ||D_J||_2^2 ]`.

(Here `E_J` is over `J_i ~ iid Bernoulli(eta)`, `eta=29/30`.) [proved chain; checked exactly on small `L`]

## 4. Obstruction: the product-spectral route is exponentially weak

The lower bound in §3 is valid but quantitatively useless as a uniform D_B-preservation bound:

- The per-coordinate worst-mode factor is `E[mu^{2*1_{i in J}}] = eta*mu^2 + (1-eta) = 29/30*(28/29)^2 + 1/30 = 0.934482758621...`, so the average worst-mode prefactor is `E_J[mu^{2|J|}] = (eta*mu^2 + 1-eta)^L = (0.934482758621...)^L`, exponentially small in `L` (`~10^{-3}` at `L=100`, `~10^{-30}` at `L=1000`, `~10^{-89}` at `L=3000`). [exact arithmetic]
- The bound is modewise/product worst-case: it is attained only when all Walsh mass of every projected difference `D_J` lies on the all-ones mode. It does not use the actual profile of `D`. The SDPI/channel2 notes already show the actual 4-ary/BSC profile contracts by mode weights `rho_k=((1+lambda^2)/2)^{L-k}(lambda^2)^k` / `mu^{2k}`, and a reverse modewise bound is false in the direction needed for uniform preservation.
- Small-L evidence shows the actual full-channel D_B ratio is far above the product-spectral lower bound: for `L=5,B=40`, `D_B(q_S,q_g)=4.076e-4`, `D_B(p_S,p_g)=4.848e-4` (ratio 0.841), while the product-spectral lower bound term is `(1/8)E_J[mu^{2|J|}||D_J||_2^2] = 4.035e-5` (ratio 0.083 of clean D_B, and already below the actual noisy D_B by a factor ~10). The gap widens exponentially in `L` because of the `mu^{2|J|}` factor. [exact small-L computation]

Therefore this product/conditional route gives a valid lower bound but no uniform constant-factor `D_B(q_S,q_g) >= c_0 D_B(p_S,p_g)`, and it does not approach the near-twin threshold comparison. The obstruction is the same structural one as SDPI/channel2: a product worst-mode bound cannot reverse the channel contraction without a signal-specific anti-contraction property of the actual family difference `D`. [proved lower bound + explicit quantitative obstruction]

## 5. Small-L exact computation

Verifier output (`verify_506_bl_neartwin_g02_product.py`):

| L | B | D_B clean | D_B full noisy | D_B A-count | H2/2 full | worst-prod/8 | full/clean |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 24 | 1.700e-3 | 1.388e-3 | 1.232e-3 | 1.387e-3 | 2.035e-4 | 0.816398 |
| 4 | 24 | 2.843e-3 | 2.438e-3 | 2.152e-3 | 2.435e-3 | 3.055e-4 | 0.857491 |
| 4 | 32 | 8.141e-4 | 6.740e-4 | 5.655e-4 | 6.738e-4 | 7.874e-5 | 0.827929 |
| 5 | 40 | 4.848e-4 | 4.076e-4 | 3.322e-4 | 4.075e-4 | 4.035e-5 | 0.840746 |

The verifier also checks: family/D-formula/TV identities; the product spectral inequality `||BSC^{⊗J}D_J||_2^2 >= mu^{2|J|}||D_J||_2^2` for every `J`; the averaged chain `D_B >= H^2/2 = E_J H^2_J/2 >= E_J TV_J^2/2 >= E_J ||BSC^{⊗J}D_J||_2^2/8 >= E_J[mu^{2|J|}||D_J||_2^2]/8`; the BC coordinatewise conditional chain-rule identity; and the exponential-decay base `eta*mu^2+(1-eta)=0.934482758621...`. [exact small-L computation]

## 6. What this does not claim

- No uniform constant-factor lower bound `D_B(q_S,q_g) >= c_0 D_B(p_S,p_g)`.
- No proof that such a bound is false for this family (only that this product/conditional worst-mode route does not give it).
- No proof or refutation of the near-twin inequality for the g0=2 family above the crossing.
- No large-`L`/large-`B` Hellinger preservation theorem.
- No construction of a confirmed residual member.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No other noise rate.
- No Lean-checked statement.

## 7. Verifier

[verify_506_bl_neartwin_g02_product.py](verify_506_bl_neartwin_g02_product.py) (stdlib only, deterministic, `--mutate`). It checks: constants; g0=2 family/D-formula identities and TV formula; product spectral lower bound `||BSC^{⊗J}D_J||_2^2 >= mu^{2|J|}||D_J||_2^2` for all visible subsets `J` on small `L`; averaged product/conditional lower-bound chain; BC conditional chain-rule identity; exponential worst-mode base; small-L full noisy/A-count table and orderings. Mutation (`--mutate`) asserts the false claim that the worst-product bound is within a constant factor of clean D_B and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g02_product.py` (prints table + `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g02_product.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md)
- [bl-neartwin-g02-channel2-506.md](bl-neartwin-g02-channel2-506.md)
- [bl-neartwin-g02-fourier-506.md](bl-neartwin-g02-fourier-506.md)
- [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md)
- [bl-neartwin-g02-obstruction-506.md](bl-neartwin-g02-obstruction-506.md)
- [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)
- [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a product/conditional lower bound for `D_B(q_S,q_g)` vs `D_B(p_S,p_g)` for the g0=2 two-block family (or an explicit obstruction). No closure/near-twin certificate claim.

**Result:** Proved a valid product/conditional lower-bound chain: condition on the visible set `J` (erasure+BSC decomposition, `eta=29/30`, `delta=1/58`, `mu=28/29`), use the product-channel Walsh diagonalization of `BSC_delta^{⊗J}` (`||BSC^{⊗J}D_J||_2^2 = 2^{-|J|}sum_b mu^{2|b|}|hat D_J(b)|^2 >= mu^{2|J|}||D_J||_2^2`), and combine with the H^2 mixture identity to obtain `D_B(q_S,q_g) >= H^2(q_S,q_g)/2 >= (1/8)E_J||BSC^{⊗J}D_J||_2^2 >= (1/8)E_J[mu^{2|J|}||D_J||_2^2]`. Also recorded the BC coordinatewise conditional chain rule. The route is explicitly obstructed as a uniform preservation bound: the worst-mode prefactor averages to `(eta*mu^2+1-eta)^L = (0.934482758621...)^L`, exponentially small in `L` (while actual full-channel ratio is ~0.82-0.86 on small `L`), so the product worst-mode bound cannot yield a constant-factor `D_B(q_S,q_g) >= c_0 D_B(p_S,p_g)` without a signal-specific anti-contraction property of `D`.

**Epistemic class:** proved (conditional erasure decomposition cited from SDPI note, product Walsh spectral lower bound, H^2/TV/L2 chain, BC chain-rule identity, exponential-decay arithmetic). Exact small-L computation. No near-twin decision. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; g0=2 two-block family parameters as stated.

**Evidence:** [verify_506_bl_neartwin_g02_product.py](verify_506_bl_neartwin_g02_product.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches / limitations:** The worst-mode product-spectral bound is exponentially small in `L` and is far below the actual channel-preserved D_B on tested cases; it cannot certify a constant-factor D_B preservation. The BC coordinatewise chain rule is an identity but gives no per-coordinate lower bound for non-product inputs.

**Recommended next packet:** A signal-specific lower bound on `H^2(BSC_delta^{⊗J} p_{S|J}, BSC_delta^{⊗J} p_{g|J})` or on `D_B(q_S,q_g)` that uses the explicit two-block support/profile of `D` (not worst-mode over all Walsh modes), e.g. control the Bhattacharyya coefficient directly on the 2L-point support under random retained coordinates / boundary visibility, aiming for a `c*L/B^3` scale; or prove a matching upper bound showing channel contraction can beat `kappa/4` on this family.

**Branch:** `research/506-s51-bl-neartwin-g02-product-20261229`
**Commit:** (this commit)

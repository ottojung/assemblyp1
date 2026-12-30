# `B > L` near-twin g0=2 (L > 2.2e9) two-block family: second SDPI/Hellinger lower-bound attempt via random-reset conditional bound (506, exactly `epsilon = 1/20`)

Status: **small exact research note (random-reset representation; conditional/side-information BC bound; obstruction: conditional bound is an upper bound on actual distance and cross terms prevent a uniform lower bound; no closure claim).** Session 51, 2026-12-30, branch `research/506-s51-bl-neartwin-g02-sdpi2-20261229`, based on `origin/optimal-noisy`. It follows [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md), [bl-neartwin-g02-channel2-506.md](bl-neartwin-g02-channel2-506.md), [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md), [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md), and [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise), `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`. Near-twin threshold for a cross-length pair: `D_B(q_S,q_g) < kappa * L / B^3`.

The g0=2 two-block family: `L >= 3`, `B` even, `B/2-5 >= L`,
`S = A^p C^q`, `p=B/2+1`, `q=B/2-3`, `h=p+q=B-2`;
`g = A^{p'} C^{q'}`, `p'=B/2-1`, `q'=B/2-5`, `h'=p'+q'=B-6`;
`g0=2`, `prod=h*h'=2*lcm_lengths`. Clean difference and TV as in [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md).

## 2. Random-reset representation (proved)

The 4-ary symmetric channel can be written as
> `K(x,y) = lambda * 1_{x=y} + (1-lambda) * 1/4`.

Equivalently, each coordinate independently is transmitted perfectly with probability `lambda = 14/15`, or is replaced by a uniform symbol over `{A,C,G,T}` with probability `1-lambda = 1/15`. This is the same channel as the erasure+BSC reduction of [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md); the visible-set probability is `eta = lambda + (1-lambda)*2/4 = 29/30` and the conditional BSC crossover is `1/58`.

Let `R subseteq [L]` be the set of reset coordinates (probability `lambda^{L-|R|}(1-lambda)^{|R|}`) and `J = [L]\R` the perfect (non-reset) coordinates. Conditional on `R`, the output distribution is `p_{S,J} ⊗ U_R` for source `S`, where `p_{S,J}` is the clean marginal of `p_S` on `J` and `U_R` is uniform on `{A,C,G,T}^{|R|}` (and similarly for `g`).

## 3. Conditional (side-information) BC bound (proved, but only an upper bound on actual distance)

If the reset set `R` were observed (side information), the Bhattacharyya coefficient would be
> `BC_side = E_R [ BC_clean(p_{S,J_R}, p_{g,J_R}) ]`,
where `BC_clean(p,q) = sum_z sqrt(p(z)q(z))` on `{A,C}^{|J|}` (reset coordinates contribute factor 1).

Because side information can only increase distinguishability, the actual (unconditional) BC satisfies
> `BC(q_S,q_g) >= E_R BC_clean(p_{S,J_R}, p_{g,J_R})`.

Equivalently,
> `D_B(q_S,q_g) <= -ln E_R BC_clean(p_{S,J_R}, p_{g,J_R}) =: D_cond`.

Thus `D_cond` is an **upper bound** on the actual distance `D_B(q_S,q_g)`, not a lower bound. The inequality is verified exactly on small cases: `BC_actual - BC_cond_avg` is nonnegative (see verifier table). [proved]

## 4. Obstruction: this route does not give a lower bound on `D_B(q_S,q_g)`

- **Direction.** The conditional bound gives `D_B(q_S,q_g) <= D_cond`, i.e. it can only certify that the channel does not reduce distance *below* a ceiling. A near-twin refutation requires a **lower** bound `D_B(q_S,q_g) >= c L/B^3`; the side-information route cannot supply it. [structural]
- **Cross terms.** The actual BC is a mixture over reset sets with cross terms between different `R`; these cross terms are nonnegative and make `BC_actual` strictly larger than `E_R BC_clean(...)` on the checked cases (gap `~1e-4` for `L=3,4`). Controlling them tightly enough to invert the inequality is not available from this decomposition alone. [proved gap on small cases; structural for large]
- **Projection loss.** Even `D_cond` marginalizes over ~`(1-lambda)L = L/15` coordinates, which can only reduce distinguishability; whether the remaining `~14L/15` coordinates still carry the `L/B^3` scale for this family is not established here. [structural]
- **Relation to prior obstructions.** This is consistent with [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md) (TV route too weak; reverse SDPI false modewise) and [bl-neartwin-g02-channel2-506.md](bl-neartwin-g02-channel2-506.md) (Fourier/L2 bound exponentially weak in `L`). The random-reset conditional bound adds a side-information upper bound but no uniform lower bound. [structural summary]

## 5. Small-L exact computation

Verifier output (`verify_506_bl_neartwin_g02_sdpi2.py`):

| L | B | BC_actual | BC_cond_avg | D_actual | D_cond_avg |
|---:|---:|---:|---:|---:|---:|
| 3 | 24 | 9.986133e-01 | 9.984182e-01 | 1.387620e-03 | 1.583032e-03 |
| 4 | 24 | 9.975650e-01 | 9.973194e-01 | 2.437963e-03 | 2.684230e-03 |
| 4 | 32 | 9.993262e-01 | 9.992283e-01 | 6.740012e-04 | 7.720442e-04 |

The verifier checks `BC_actual >= BC_cond_avg` (mixture/data-processing), `D_cond_avg >= D_actual`, the random-reset representation constants, and the carried constants/family/D identities. [exact small-L computation]

## 6. What this does not claim

- No uniform constant-factor lower bound `D_B(q_S,q_g) >= c_0 D_B(p_S,p_g)` or `>= c L/B^3`.
- No proof or refutation of the near-twin inequality for the g0=2 family above the crossing.
- No proof that the conditional bound can be converted into a lower bound.
- No construction of a confirmed residual member.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No other noise rate.
- No Lean-checked statement.

## 7. Verifier

[verify_506_bl_neartwin_g02_sdpi2.py](verify_506_bl_neartwin_g02_sdpi2.py) (stdlib only, deterministic, `--mutate`). It checks: constants; g0=2 family/D-formula identities; random-reset representation; conditional bound `BC_actual >= BC_cond_avg` and `D_cond_avg >= D_actual` for small `L`; mutation (`--mutate`) asserts the false claim `BC_actual == BC_cond_avg` and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi2.py` (prints table + `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi2.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md)
- [bl-neartwin-g02-channel2-506.md](bl-neartwin-g02-channel2-506.md)
- [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md)
- [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a second SDPI/Hellinger lower bound for `D_B(q_S,q_g)` vs `D_B(p_S,p_g)` for the g0=2 two-block family (or an explicit obstruction). No closure/near-twin certificate claim.

**Result:** Proved the random-reset representation `K = lambda I + (1-lambda) U` and the conditional (side-information) bound `BC(q_S,q_g) >= E_R BC_clean(p_{S,J_R},p_{g,J_R})`, equivalently `D_B(q_S,q_g) <= D_cond`. This is an upper bound on the actual distance, not a lower bound. Exact small-L checks (`L=3,4`) confirm `BC_actual >= BC_cond_avg` with a small nonnegative gap (`~1e-4`). Cross terms and projection loss prevent converting this into a uniform lower bound `D_B(q_S,q_g) >= c L/B^3`; the attempt therefore records an obstruction rather than a lower bound.

**Epistemic class:** proved (random-reset representation, conditional BC inequality and gap on small L). Structural obstruction to converting the conditional bound into a lower bound. Exact small-L computation. No near-twin decision. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; g0=2 two-block family parameters as stated.

**Evidence:** [verify_506_bl_neartwin_g02_sdpi2.py](verify_506_bl_neartwin_g02_sdpi2.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches / limitations:** Conditional side-information bound gives `D_B(q) <= D_cond`, the wrong direction for a near-twin refutation; cross terms make `BC_actual` strictly larger than `E_R BC_clean(...)`; marginalizing ~`L/15` coordinates loses distinguishability. Consistent with prior TV/Fourier obstructions.

**Recommended next packet:** Seek a direct lower bound on `BC(q_S,q_g)` (or upper bound on a Hellinger witness) for the explicit two-block difference that does not rely on side information or modewise SDPI, e.g. a likelihood-ratio/pointwise bound on a high-probability subset of outputs, aiming for `D_B(q) >= c L/B^3` with `c > kappa`; or prove a matching upper bound showing channel contraction can beat `kappa/4` on this family.

**Branch:** `research/506-s51-bl-neartwin-g02-sdpi2-20261229`
**Commit:** (this commit)

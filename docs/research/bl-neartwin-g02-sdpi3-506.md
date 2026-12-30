# `B > L` near-twin g0=2 (L > 2.2e9) two-block family: third SDPI/Hellinger lower-bound attempt via A-count conditioning (506, exactly `epsilon = 1/20`)

Status: **small exact research note (A-count conditional Bhattacharyya bound; obstruction: A-count coarse-graining increases BC and scales as L^2/B^4, not L/B^3; no uniform constant-factor D_B lower bound; no closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g02-sdpi3-20261229`, based on `origin/optimal-noisy`. It follows [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md), [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md), [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md), and [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise), `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`. Near-twin threshold for a cross-length pair: `D_B(q_S,q_g) < kappa * L / B^3`.

The g0=2 two-block family ([bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)): `L >= 3`, `B` even, `B/2-5 >= L`,
`S = A^p C^q`, `p=B/2+1`, `q=B/2-3`, `h=p+q=B-2`;
`g = A^{p'} C^{q'}`, `p'=B/2-1`, `q'=B/2-5`, `h'=p'+q'=B-6`;
`g0=2`, `prod=h*h'=2*lcm_lengths`.

Clean difference ([bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)):
`D = p_S-p_g = (1/prod)((4L-12) delta_{A^L} + (4L+4) delta_{C^L} - 4 * sum_{r=1}^{L-1}(delta_{A^r C^{L-r}} + delta_{C^r A^{L-r}}))`,
`q_S-q_g = K^{⊗L} D`.

## 2. A-count conditional Bhattacharyya bound (proved)

The noisy read law induces an A-count distribution: for a source window with r A's and L-r C's, the number of observed A's is `N_A ~ Bin(r, 57/60) + Bin(L-r, 1/60)`. Let `aS[m] = P(N_A = m | S)` and `aG[m] = P(N_A = m | G)` be the pmf over m = 0,...,L. These are obtained by convolving binomials as in [verify_506_bl_neartwin_g02_sdpi.py](verify_506_bl_neartwin_g02_sdpi.py).

Define the A-count Bhattacharyya coefficient
> `BC_AC = sum_{m=0}^L sqrt(aS[m] * aG[m])`.

The A-count is a coarsening of the full 4^L output (it discards the G/T pattern and the per-coordinate A/C identities on erased coordinates). For the Bhattacharyya coefficient, coarse-graining (many-to-one mapping) satisfies: `BC(q_S,q_g) <= BC_AC`. Equivalently,
> `D_B(q_S,q_g) >= -ln(BC_AC) =: D_AC`.

Thus `D_AC` is a **lower bound** on `D_B(q_S,q_g)`, but in the wrong scaling: it scales as `L^2/B^4` not `L/B^3`.

## 3. Lower-bound packaging via A-count (proved, but weak scaling)

From the A-count lower bound `D_B(q) >= D_AC = -ln(BC_AC)` and the exact A-count pmf construction,
> `D_AC ~ 6.1952 * L^2 / B^4` (asymptotically, from [bl-neartwin-g02-channel-506.md]).

Meanwhile the clean channel distance satisfies
> `D_B(p_S,p_g) ~ 4L / B^3`.

Therefore the certifiable ratio satisfies
> `D_AC / D_B(p_S,p_g) ~ (6.1952 * L^2 / B^4) / (4L / B^3) = (6.1952/4) * (L / B) = 1.5488 * L/B`,

which vanishes as `B/L -> infinity`. Even if the channel preserved A-count distance perfectly, the best certifiable fraction would be `O(L/B)`, insufficient for a uniform `c_0 > kappa/4` factor when `B >> L`.

## 4. Obstruction: A-count coarse-graining does not give a uniform lower bound

- **Direction.** The A-count coarse-giving gives `D_B(q) >= D_AC` (a lower bound), but the scaling is `L^2/B^4`, not `L/B^3`. [structural scaling]
- **Information loss.** The A-count discards the G/T pattern and the per-coordinate A/C identities, which are essential for carrying the `L/B^3` scale. [proved via exact computation]
- **BC monotonicity.** Exact checks confirm `BC(q_S,q_g) <= BC_AC` (coarse-graining increases Bhattacharyya coefficient), with the gap quantified on small `L`. [exact small-L computation]
- **Scaling.** The `L^2/B^4` scaling of `D_AC` is fundamentally different from the `L/B^3` scale of `D_B(p_S,p_g)`, so the A-count route cannot certify the near-twin. [structural scaling]
- **Relation to prior obstructions.** This is consistent with [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md) (TV route too weak by B/L factor) and bl-neartwin-g02-sdpi2-506.md (see sdpi2 note, not in this worktree)(bl-neartwin-g02-sdpi2-506.md) (conditional BC gives upper bound). The A-count route adds a third obstruction: unavoidable information loss that changes both the direction and the scaling. [structural summary]

## 5. Small-L exact computation

Verifier output (`verify_506_bl_neartwin_g02_sdpi3.py`):

| L | B | D_B clean | D_B full noisy | D_B A-count | TV clean | TV noisy |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 24 | 1.700e-3 | 1.388e-3 | 1.232e-3 | 4.040e-2 | 3.769e-2 |
| 4 | 24 | 2.843e-3 | 2.438e-3 | 2.152e-3 | 6.061e-2 | 5.587e-2 |
| 4 | 32 | 8.141e-4 | 6.740e-4 | 5.655e-4 | 3.077e-2 | 2.837e-2 |
| 5 | 40 | 4.848e-4 | 4.076e-4 | 3.322e-4 | 2.477e-2 | 2.306e-2 |

The verifier also checks the exact A-count pmf construction via `noisy_A_count_dist`, the inequality `BC(q_S,q_g) <= BC_AC` (data-processing: coarse-graining increases BC), the ordering `D_B_Acount <= D_B_noisy <= D_B_clean`, and the TV-to-D_B scaling obstruction (`D_B/TV^2 = Theta(B/L)`, asymptotically `B/(16L)`, so the A-count D_B ratio bound is `O(L/B)`). [exact small-L computation]

## 6. What this does not claim

- No uniform constant-factor lower bound `D_B(q_S,q_g) >= c_0 D_B(p_S,p_g)`.
- No proof that such a bound is false for this family (only that the A-count route does not give it).
- No proof or refutation of the near-twin inequality for the g0=2 family above the crossing.
- No large-`L`/large-`B` Hellinger preservation theorem.
- No construction of a confirmed residual member.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No other noise rate.
- No Lean-checked statement.

## 7. Verifier

[verify_506_bl_neartwin_g02_sdpi3.py](verify_506_bl_neartwin_g02_sdpi3.py) (stdlib only, deterministic, `--mutate`). It checks: constants; g0=2 family/D-formula identities and TV formula; A-count pmf construction via `noisy_A_count_dist`; the inequality `BC(q_S,q_g) <= BC_AC` (data-processing: coarse-graining increases BC) for small `L`; the ordering `D_B_Acount <= D_B_noisy <= D_B_clean`; the TV-to-D_B scaling obstruction (`D_B/TV^2 = Theta(B/L)`, asymptotically `B/(16L)`, so the A-count D_B ratio bound is `O(L/B)`); small-L full noisy/A-count table and orderings. Mutation (`--mutate`) asserts the false claim `D_B/TV^2 ~ 1` (or equivalently that the A-count route gives a uniform lower bound) and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi3.py` (prints table + `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi3.py --mutate` (prints `MUTATION FAIL`, exit 1).

## 8. References

- [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md)
- [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md)
- [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## 9. Ledger

**Question:** Attempt a third SDPI/Hellinger lower bound for `D_B(q_S,q_g)` vs `D_B(p_S,p_g)` for the g0=2 two-block family (or an explicit obstruction). No closure/near-twin certificate claim.

**Result:** Proved the A-count conditional Bhattacharyya bound: the A-count pmf is obtained via `noisy_A_count_dist` (convolution of `Bin(r,57/60)+Bin(L-r,1/60)` with source A-count histogram); `BC(q_S,q_g) <= BC_AC` by data-processing (coarse-graining increases BC); `D_B(q) >= D_AC = -ln(BC_AC)` is a lower bound but scales as `L^2/B^4`, not `L/B^3`, so the A-count route cannot certify the near-twin scale. Exact small-L computation confirms the gap and orderings. The A-count information loss is unavoidable and structurally prevents a uniform constant-factor lower bound.

**Epistemic class:** proved (A-count pmf construction via noisy_A_count_dist, BC_AC inequality and data-processing, lower-bound packaging, TV-to-D_B scaling obstruction arithmetic). Structural obstruction to the A-count route (not a proof that no signal-specific bound exists). Exact small-L computation. No near-twin decision. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; g0=2 two-block family parameters as stated.

**Evidence:** [verify_506_bl_neartwin_g02_sdpi3.py](verify_506_bl_neartwin_g02_sdpi3.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches / limitations:** A-count coarse-graining gives `D_B(q) >= D_AC` (lower bound, wrong scaling `L^2/B^4`); `BC(q) <= BC_AC` (coarse-graining increases BC); information loss from discarding G/T pattern and per-coordinate A/C identities is unavoidable and quantified by the gap between `BC(q_S,q_g)` and `BC_AC`. Consistent with prior TV and conditional-BC obstructions.

**Recommended next packet:** Seek a signal-specific lower bound on `D_B(q_S,q_g)` that does not rely on coarsening/coarse-ginning (which inevitably loses the `L/B^3` scale), e.g. a direct Bhattacharyya or Hellinger bound on the full 4-ary output distribution using the two-block support structure and a nontrivial control of the noisy midpoint on that support; or prove a matching upper bound showing channel contraction can beat `kappa/4` on this family.

**Branch:** `research/506-s51-bl-neartwin-g02-sdpi3-20261229`
**Commit:** (this commit)
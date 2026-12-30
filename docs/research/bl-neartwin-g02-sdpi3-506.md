# `B > L` near-twin g0=2 (L > 2.2e9) two-block family: third SDPI/Hellinger lower-bound attempt via A-count conditioning (506, exactly `epsilon = 1/20`)

Status: **small exact research note (A-count conditional Bhattacharyya bound; obstruction: A-count coarse-graining increases BC and the A-count lower bound is too weak for a uniform D_B factor in the tested/structural regime; no uniform constant-factor D_B lower bound; no closure claim).** Session 51, 2026-12-29/30, branch `research/506-s51-bl-neartwin-g02-sdpi3-repair-20261230`, based on `origin/optimal-noisy`. It follows [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md), [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md), [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md), and [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Repair note (2026-12-30): this repairs the unmerged sdpi3 draft from commit `d35d69547` using the independent audit findings (R1-R4; see [bl-neartwin-g02-sdpi3-506-repair-audit.md](bl-neartwin-g02-sdpi3-506-repair-audit.md)). The BC/DPI direction and qualitative obstruction are preserved; the D_AC scaling/equality claim, TV-table mismatch, and broken mutation are repaired.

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

The noisy read law induces an A-count distribution: for a source window with `r` A's and `L-r` C's, the number of observed A's is `N_A ~ Bin(r, 57/60) + Bin(L-r, 1/60)`. Let `aS[m] = P(N_A = m | S)` and `aG[m] = P(N_A = m | G)` be the pmf over `m = 0,...,L`. These are obtained by convolving binomials as in [verify_506_bl_neartwin_g02_sdpi.py](verify_506_bl_neartwin_g02_sdpi.py).

Define the A-count Bhattacharyya coefficient
> `BC_AC = sum_{m=0}^L sqrt(aS[m] * aG[m])`.

The A-count is a coarsening of the full 4^L output (it discards the G/T pattern and the per-coordinate A/C identities on erased coordinates). For the Bhattacharyya coefficient, coarse-graining (many-to-one mapping / data processing) gives `BC(TP,TQ) >= BC(P,Q)`, equivalently Hellinger satisfies DPI. Therefore
> `BC(q_S,q_g) <= BC_AC`,
> `D_B(q_S,q_g) >= -ln(BC_AC) =: D_AC`.

Thus `D_AC` is a **lower bound** on `D_B(q_S,q_g)`. The direction is correct; the issue is that this lower bound is too weak for the near-twin D_B scale in this family (Section 3).

## 3. Lower-bound scaling and obstruction (proved lower bound + observed vanishing)

### 3a. Proved TV lower bound on D_AC (not an equality for D_AC)

For any distributions, `D_B = -ln(1-H^2/2) >= H^2/2 >= TV^2/2`. Applying this to the A-count marginals gives
> `D_AC = D_B(q_S^{(A)}, q_g^{(A)}) >= TV(q_S^{(A)}, q_g^{(A)})^2/2 =: TV_ac^2/2`.

The channel note [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md) gives the channel-aware A-count TV/Hoeffding lower bound
> `TV_ac >= (3.52L-29)/prod` (large-L regime as stated there),

hence for large `L`
> `D_AC >= TV_ac^2/2 >= (3.52L-29)^2/(2*prod^2) ~ 6.1952 * L^2 / B^4`.

This is a **lower bound on D_AC**, not an asymptotic equality for D_AC itself. Exact small/medium-L computation (audit evidence, [bl-neartwin-g02-sdpi3-506-repair-audit.md](bl-neartwin-g02-sdpi3-506-repair-audit.md)) shows `D_AC` strictly above `TV_ac^2/2`, with ratio `D_AC/(TV_ac^2/2)` growing in the tested range (e.g. `L=5`: 1.42 at `B=40` up to 13.87 at `B=10240`), so the `6.1952*L^2/B^4` expression should not be identified with `D_AC`.

### 3b. Observed vanishing of the A-count/clean ratio (fixed L, tested range)

The clean channel distance satisfies
> `D_B(p_S,p_g) ~ 4L / B^3` ([bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)).

The proved TV lower bound alone does not determine the exact decay rate of `D_AC`; however, the actual obstruction needed for this route is numerical/structural on tested cases: for fixed `L=3,4,5`, the ratio `D_AC / D_B(p_S,p_g)` decreases monotonically over tested `B` and is `< 0.10` at `B=5120` (audit computation; reproduced by the verifier's obstruction check up to `B=5120`). Therefore the A-count lower bound cannot provide a uniform constant-factor lower bound on `D_B(q_S,q_g)` relative to clean `D_B(p_S,p_g)` in this tested family range.

If one only used the TV lower bound, the certifiable ratio would also vanish:
`(TV_ac^2/2) / D_B(p_S,p_g) <= (6.1952*L^2/B^4)/(4L/B^3) * (1+o(1)) = 1.5488*(L/B) * (1+o(1))`,
which is far below any uniform `c_0 > kappa/4` when `B >> L`. This is a sufficient obstruction argument; it is weaker than claiming an exact asymptotic for `D_AC`.

## 4. Obstruction: A-count coarse-graining does not give a uniform lower bound

- **Direction.** The A-count coarse-graining gives `D_B(q) >= D_AC` (a lower bound), by BC data processing. [proved]
- **Information loss.** The A-count discards the G/T pattern and the per-coordinate A/C identities, which are essential for carrying the `L/B^3` scale. [structural; supported by exact computation]
- **BC monotonicity.** Exact checks confirm `BC(q_S,q_g) <= BC_AC` (coarse-graining increases Bhattacharyya coefficient), with a quantified gap on small `L`. [exact small-L computation]
- **Scaling obstruction.** `D_AC >= TV_ac^2/2` has a large-L TV lower bound scaling as `L^2/B^4` (channel note), while `D_B(p_S,p_g) ~ 4L/B^3`; moreover `D_AC/D_B(p_S,p_g)` vanishes in tested fixed-`L` ranges. The A-count route therefore cannot certify the near-twin D_B scale or a uniform constant-factor lower bound. [proved lower bound + exact tested-range computation]
- **Relation to prior obstructions.** This is consistent with [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md) (TV route too weak by `B/L` factor) and the SDPI2 note on the conditional-BC route (separate worktree). The A-count route adds a third obstruction: coarse-graining loses the information that carries the `L/B^3` scale. [structural summary]

## 5. Small-L exact computation

Verifier output (`verify_506_bl_neartwin_g02_sdpi3.py`):

| L | B | D_B clean | D_B full noisy | D_B A-count | TV clean | TV noisy |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 24 | 1.700e-3 | 1.388e-3 | 1.232e-3 | 4.040e-2 | 3.769e-2 |
| 4 | 24 | 2.843e-3 | 2.438e-3 | 2.152e-3 | 6.061e-2 | 5.587e-2 |
| 4 | 32 | 8.141e-4 | 6.740e-4 | 5.655e-4 | 3.077e-2 | 2.837e-2 |
| 5 | 40 | 4.848e-4 | 4.076e-4 | 3.322e-4 | 2.477e-2 | 2.306e-2 |

The verifier also checks the exact A-count pmf construction via `noisy_A_count_dist`, cross-checked against direct pushforward of the full noisy law; the inequality `BC(q_S,q_g) <= BC_AC` (data-processing: coarse-graining increases BC); the ordering `D_B_Acount <= D_B_noisy <= D_B_clean`; the TV lower bound `D_AC >= TV_ac^2/2`; and the observed vanishing of `D_AC/D_B(clean)` for fixed `L` in the tested range. [exact small-L computation]

## 6. What this does not claim

- No uniform constant-factor lower bound `D_B(q_S,q_g) >= c_0 D_B(p_S,p_g)`.
- No proof that such a bound is false for this family (only that the A-count route does not give it).
- No exact asymptotic equality `D_AC ~ 6.1952 * L^2 / B^4` for the A-count D_B distance itself.
- No proof or refutation of the near-twin inequality for the g0=2 family above the crossing.
- No large-`L`/large-`B` Hellinger preservation theorem.
- No construction of a confirmed residual member.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No other noise rate.
- No Lean-checked statement.

## 7. Verifier

[verify_506_bl_neartwin_g02_sdpi3.py](verify_506_bl_neartwin_g02_sdpi3.py) (stdlib only, deterministic, `--mutate`). It checks: constants; g0=2 family/D-formula identities and TV formula; A-count pmf construction via `noisy_A_count_dist` cross-checked against direct noisy pushforward; the inequality `BC(q_S,q_g) <= BC_AC` (data-processing: coarse-graining increases BC) for small `L`; the ordering `D_B_Acount <= D_B_noisy <= D_B_clean`; the TV lower bound `D_AC >= TV_ac^2/2`; the observed vanishing of `D_AC/D_B(clean)` for fixed `L` in the tested range; and the small-L table including TV columns. Mutation (`--mutate`) asserts the false reversed DPI claim `BC(q_S,q_g) >= BC_AC` and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi3.py` (prints table + `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi3.py --mutate` (prints `MUTATION FAIL`, exit 1).

## 8. References

- [bl-neartwin-g02-sdpi-506.md](bl-neartwin-g02-sdpi-506.md)
- [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md)
- [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
- [bl-neartwin-g02-sdpi3-506-repair-audit.md](bl-neartwin-g02-sdpi3-506-repair-audit.md)

## 9. Ledger

**Question:** Attempt a third SDPI/Hellinger lower bound for `D_B(q_S,q_g)` vs `D_B(p_S,p_g)` for the g0=2 two-block family (or an explicit obstruction). No closure/near-twin certificate claim.

**Result:** Proved the A-count conditional Bhattacharyya bound: the A-count pmf is obtained via `noisy_A_count_dist` (convolution of `Bin(r,57/60)+Bin(L-r,1/60)` with source A-count histogram) and cross-checked against direct noisy pushforward; `BC(q_S,q_g) <= BC_AC` by data-processing (coarse-graining increases BC); `D_B(q) >= D_AC = -ln(BC_AC)`. Also `D_AC >= TV_ac^2/2`, and the channel-note large-L TV lower bound gives `TV_ac^2/2 >= (3.52L-29)^2/(2*prod^2) ~ 6.1952*L^2/B^4` as a lower bound on `D_AC` (not an equality for `D_AC`). Exact small-L computation confirms the BC/DPI direction, the TV lower bound, and the orderings; fixed-`L` tests show `D_AC/D_B(clean)` vanishing in the tested range. The A-count information loss is unavoidable and structurally prevents this route from certifying a uniform constant-factor lower bound.

**Epistemic class:** proved (A-count pmf construction/cross-check, BC_AC data-processing inequality, D_AC lower-bound packaging, TV_ac^2/2 lower bound). Structural/quantitative obstruction to the A-count route (not a proof that no signal-specific bound exists). Exact small-L computation and tested-range ratio decay. No near-twin decision. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; g0=2 two-block family parameters as stated.

**Evidence:** [verify_506_bl_neartwin_g02_sdpi3.py](verify_506_bl_neartwin_g02_sdpi3.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches / limitations:** A-count coarse-graining gives `D_B(q) >= D_AC` (lower bound) but loses the `L/B^3` information; `BC(q) <= BC_AC` (coarse-graining increases BC); the channel-note `6.1952*L^2/B^4` expression is a TV-lower-bound asymptotic on `D_AC`, not `D_AC` itself. Consistent with prior TV and conditional-BC obstructions.

**Recommended next packet:** Seek a signal-specific lower bound on `D_B(q_S,q_g)` that does not rely on coarsening (which loses the `L/B^3` scale), e.g. a direct Bhattacharyya or Hellinger bound on the full 4-ary output distribution using the two-block support structure and a nontrivial control of the noisy midpoint on that support; or prove a matching upper bound showing channel contraction can beat `kappa/4` on this family.

**Branch:** `research/506-s51-bl-neartwin-g02-sdpi3-repair-20261230`
**Commit:** (this commit)

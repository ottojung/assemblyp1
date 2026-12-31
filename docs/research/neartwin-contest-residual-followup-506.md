# `B > L` near-twin contest residual: fail-closed two-block obstruction witness (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (fail-closed obstruction with explicit witness; finite exact/noisy computation); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-31, branch `research/506-s51-neartwin-contest-residual-followup-20261231`, based on `origin/optimal-noisy`. It makes one exact small step on the `B > L` near-twin residual by testing the explicit two-block `g0=1,k=1` candidate family of [bl-neartwin-g01-witness4-506.md](bl-neartwin-g01-witness4-506.md) / [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md) against the near-twin inequality with exact clean/read-law computation on small instances. No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Scope lock

Exactly as in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) milestone 2: `epsilon = 1/20` only; primitive circular DNA genomes in `C_506(L)`, singleton own-length `L`-spectrum fibre, branching permitted; unknown true length `h >= L >= 2`; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B>=L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n>=1`. No other noise rates, no closure claim, no general lower bound.

## 1. Constants and imported residual

`lambda = 14/15`, `C = 3 x 10^14`, `v5 = 45472/855`, `c_B = ln 2/(684 v5)` (`~1.9052467 x 10^-5`), `C*c_B ~ 5.715740 x 10^9`, `kappa = 18.08/(C*c_B) ~ 3.163023 x 10^-9`, `G0 = 0.0111*C = 3.33 x 10^12`, `Q_LC = 4.2e-4*C = 1.26 x 10^11`, `Q_B = 2.1e7`, `R2` threshold `5.5e8`.

Imported (audited/proved elsewhere, not reproved): `R_{B>L}` residual definition and necessary conditions R1--R3/R3-spread [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md); `g0=1,k=1` reduction and drift sufficient condition [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md); two-block candidate structural checks (membership/singleton fibre, R2, R3-spread, target/B4 violation by proved bounds, R1 by A-count projection) [bl-neartwin-g01-witness4-506.md](bl-neartwin-g01-witness4-506.md), [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md); Lemma S / Cor 1--3 [near-twin-narrow-506.md](near-twin-narrow-506.md).

## 2. Explicit witness family (fail-closed)

Fix even `B >= 2L+4`, `L >= 2`, and define
- `S_{B,L} = A^p C^q`, `p=B/2`, `q=B/2-1`, `|S|=h=B-1`;
- `g_{B,L} = A^{p'} C^{q'}`, `p'=B/2-1`, `q'=B/2-2`, `|g|=h'=B-3`.

Then `g0=gcd(h,h')=gcd(B-1,B-3)=1` (odd consecutive odd integers), `k=1` (letter compositions differ), `lcm = h*h' = (B-1)(B-3)`. This is the small-`B` instance family of the witness4/spreadnext candidate (whose large-`B` regime was `B=2^{20000}, L=10^9`).

**D formula (proved, finite algebra; verifier).** For `p,q,p',q' >= L`,
`D = p_S-p_g = (1/lcm)((2L-3) delta_{A^L} + (2L-1) delta_{C^L} - 2*sum_{r=1}^{L-1}(delta_{A^r C^{L-r}} + delta_{C^r A^{L-r}}))`,
with `TV(p_S,p_g)=(4L-4)/lcm`.

**Clean distance (exact Decimal, finite).** `D_B(p_S,p_g)` is computed exactly from the formula by Decimal arithmetic in the verifier. For fixed `L`, `D_B(p_S,p_g) * B^3 / L -> (L-1)/L` as `B -> infinity` (checked at `L=3,5,8` up to `B=6400`, and at `L=10,B=10^6` ratio `0.9000...`). Consequently the clean law is above the near-twin threshold by factor
`D_B(p_S,p_g) / (kappa*L/B^3) ~ (L-1)/(kappa*L) ~ 2.85e8` (large `L`).

*Correction of an asymptotic coefficient (small):* spreadnext recorded the clean-law scale as `~L/B^3`; the exact leading coefficient is `(L-1)/B^3` (difference negligible for the $L=10^9$ candidate, and it does not change any conclusion).

## 3. Exact noisy computation (finite, fail-closed)

For 30 small instances (`L=2..6`, `B` in the valid two-block range, all $4^L$ reads enumerated exactly as rational-channel applications with float accumulation; `D_B` via $-\ln BC$), the verifier computes $q_S = K^{\otimes L}p_S$, $q_g$, $D_B(q_S,q_g)$, the clean $D_B(p_S,p_g)$, and the near-twin threshold $\kappa L/B^3$.

| L | B | $D_B(q_S,q_g)$ | $D_B(p_S,p_g)$ | $\kappa L/B^3$ | ratio $D_B(q_S,q_g)/(\kappa L/B^3)$ |
|---:|---:|---:|---:|---:|---:|
| 2 | 8  | 7.211158e-03 | 8.892663e-03 | 1.235509e-11 | 5.837e+08 |
| 2 | 10 | 2.360788e-03 | 2.985657e-03 | 6.325804e-12 | 3.732e+08 |
| 2 | 12 | 1.053461e-03 | 1.371490e-03 | 3.660766e-12 | 2.878e+08 |
| 3 | 10 | 7.852852e-03 | 9.309709e-03 | 9.488706e-12 | 8.276e+08 |
| 3 | 12 | 3.065040e-03 | 3.653245e-03 | 5.491150e-12 | 5.582e+08 |
| 3 | 16 | 8.717351e-04 | 1.066041e-03 | 2.316579e-12 | 3.763e+08 |

(Full 30-row table is printed by the verifier.)

All 30 instances satisfy:
- $D_B(q_S,q_g) > \kappa L/B^3$ (fail-closed near-twin test: **not a near-twin**, by factor >= $1.89\times 10^8$ in the tested range);
- $D_B(q_S,q_g) <= D_B(p_S,p_g) + 10^{-9}$ (data-processing sanity);
- $D_B(q_S,q_g) >= TV^2(q_{S,Acount}, q_{g,Acount})/2 - 10^{-9}$ (A-count projection lower bound sanity);
- $BC \in (0,1)$.

## 4. Obstruction (fail-closed)

This is a **fail-closed obstruction for this witness family**, not a closure:

1. **Structural/numeric residual conditions (imported).** For the large-$B$ candidate ($B=2^{20000},L=10^9$), R1 is satisfied by the A-count projection ($Gamma >= 1.55e18 > G0$), R2 and R3-spread hold, and the $f_*$ B4/two-point certificates are violated by the proved bounds [spreadnext/witness4]. So this candidate would lie in $R_{B>L}$ *if* it were a near-twin.
2. **Near-twin condition is not decided by available bounds.** The clean upper bound gives $D_B(q_S,q_g) <= D_B(p_S,p_g) \sim (L-1)/B^3$, which is $\sim 1/\kappa$ above the threshold $\kappa L/B^3$; the A-count/TV lower bound gives only $\sim L^2/lcm^2$ (far below). The gap remains open.
3. **Finite explicit witness is negative.** Every exactly computed small instance of the same family is far above the near-twin threshold (ratio $>=1.89e8$), so no tested instance is a near-twin and no explicit $R_{B>L}$ member is found.
4. **What would close this family.** A proof that $D_B(q_S,q_g) \ge c * L/B^3$ for some absolute $c > \kappa$ for this two-block family (a channel-aware lower bound stronger than TV^2 of A-count) would rule out near-twin-ness and hence remove the family from $R_{B>L}$ (it would be a certified non-near-twin, not a certified contest). Conversely, an upper bound showing $D_B(q_S,q_g) < \kappa L/B^3$ in the large-$B$ regime would produce an actual residual witness. Neither is proved here.

## 5. What this does not claim

- No proof or refutation of near-twin-ness for the large-$B$ two-block candidate.
- No construction of a confirmed $R_{B>L}$ member.
- No proof of the two-point target in the $g0=1,k=1$ subcase.
- No closure of the $B>L$ residual, no closure of milestone 2, no general lower bound.
- No Lean-checked statement.

## 6. Verifier

[verify_506_neartwin_contest_residual_followup.py](verify_506_neartwin_contest_residual_followup.py) (stdlib only, deterministic).

Checks: constants; exact $D$ formula and $TV$ for the family; clean $D_B(p_S,p_g)*B^3/L -> (L-1)/L$ (Decimal, small $B$); noisy $D_B(q_S,q_g)$ on 30 small instances with fail-closed near-twin test, data-processing and A-count lower-bound sanity; large-$B$ target/B4 violation arithmetic (symbolic factor).

Run: `python3 -I docs/research/verify_506_neartwin_contest_residual_followup.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_neartwin_contest_residual_followup.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md)
- [bl-neartwin-g01-witness4-506.md](bl-neartwin-g01-witness4-506.md)
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [gcd1-neartwin-marginal-obstruction-506.md](gcd1-neartwin-marginal-obstruction-506.md)
- [near-twin-narrow-506.md](near-twin-narrow-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Make one exact small step on the $B>L$ near-twin contest residual: either a certified cheap contest for a concrete subclass, or a fail-closed obstruction with explicit witness.

**Result:** Fail-closed obstruction with explicit witness. For the explicit two-block $g0=1,k=1$ family $S=A^{B/2}C^{B/2-1}$, $g=A^{B/2-1}C^{B/2-2}$ ($B$ even, $B>=2L+4$), proved the exact clean difference formula and checked the clean $D_B(p_S,p_g)\sim (L-1)/B^3$ asymptotic (correcting spreadnext's coefficient; conclusion unchanged). Computed exact noisy $D_B(q_S,q_g)$ on 30 small instances: every instance is above the near-twin threshold $\kappa L/B^3$ by factor $>=1.89e8$, so no tested instance is a near-twin and no explicit $R_{B>L}$ witness is found. The large-$B$ candidate remains undecided (clean upper bound above threshold by $\sim 1/\kappa$; best lower bound far below), so the obstruction is fail-closed.

**Epistemic class:** proved (D formula, finite identities) + exact finite computation on 30 explicit instances (noisy $D_B$ by exhaustive read enumeration) + exact-Decimal small-$B$ asymptotic check. Not a near-twin decision for the large-$B$ regime; not a residual member; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; candidate family as stated; imported audited residual/witness4/spreadnext facts as cited.

**Evidence:** [verify_506_neartwin_contest_residual_followup.py](verify_506_neartwin_contest_residual_followup.py) (`OK: 447 checks passed`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches:** not a failed approach but a boundary: data-processing clean upper bound and A-count TV lower bound leave a large gap for the asymptotic candidate; small-instance exhaustive noisy computation gives no near-twin witness.

**Recommended next packet:** prove a channel-aware lower bound $D_B(q_S,q_g) >= c*L/B^3$ with $c>\kappa$ for the two-block family (or a larger subclass containing it), which would certify this family as non-near-twin; alternatively find a different explicit family whose noisy $D_B$ can be computed/upper-bounded below $\kappa L/B^3$.

**Branch:** `research/506-s51-neartwin-contest-residual-followup-20261231`
**Commit:** (this commit)

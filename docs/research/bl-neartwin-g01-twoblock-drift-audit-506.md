# Independent audit: g0=1,k=1 two-block drift boundary witness (#506 M2)

**Branch:** `research/506-s51-bl-neartwin-residual2-audit-20261230` (based on `origin/optimal-noisy`)
**Audited commit:** `e55b8ab56` in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_neartwin_residual2_506` (branch `research/506-s51-bl-neartwin-residual2-20261230`, based on `origin/optimal-noisy`)
**Audited files:**
- `docs/research/bl-neartwin-g01-twoblock-drift-506.md`
- `docs/research/verify_506_bl_neartwin_g01_twoblock_drift.py`

**Audit verifier:** `docs/research/verify_506_bl_neartwin_g01_twoblock_drift_audit.py` (stdlib only, deterministic; `--mutate` exits 1)
**Scope lock:** `docs/research/joint-input-linear-goal-506.md` (#506 M2, exactly `epsilon=1/20`, primitive circular singleton own-length-`L` spectrum fibre truths of unknown `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8`, worst-case word-RAM `O(nL)` for `n>=1`).

**I wrote none of the audited note or verifier.** This is an independent audit. No M2 closure and no general lower bound is claimed.

## Summary

| # | Claim | Verdict |
|---|---|---|
| 1 | Scope/constants/hedging (epsilon=1/20, no closure, C_B/near-twin-ness as hypotheses) | **PASS** |
| 2 | Exact two-block window distribution and drift formula `Drift_{A^pC^q}(L)=2L*p*q/h^2 - 2*(L^2-1)/(3*h)` | **PASS** |
| 3 | Upper bound `Drift_T(L) <= L/2 - 2*(L^2-1)/(3*h) < L/2` | **PASS** |
| 4 | Lower-bound formula in §3 as written in original | **FAIL (repaired in this packet)** |
| 5 | Spreadnext obstruction witness (`Dmax ~ L/2`, B^4 threshold ~`Q_B`, factor ~23.8; condition (c) impossible) | **PASS** |
| 6 | Source verifier runs; `--mutate` exits 1 | **PASS** |

**Overall: PASS with repair applied.** The main obstruction/certificate claim is defensible; the lower-bound typo found by this audit is repaired in this combined packet. The defect did not affect the drift formula, the upper bound, the certificate boundary, or the obstruction witness.

## 1. Scope / constants / hedging

The note states exactly `epsilon=1/20`, `lambda=14/15`, `C=3x10^14`, `Q_B=2.1x10^7`, `Q_LC=4.2x10^-4*C=1.26x10^11`, `G0=0.0111*C=3.33x10^12`, `v5=45472/855`, and `kappa=18.08/(C*c_B) ~ 3.163x10^-9` with `c_B=ln2/(684*v5)`. These match the scope lock / prior notes (confirmed by rational bounds in the audit verifier). The named subclass is explicitly scoped (`A^pC^q`, `gcd(h,h')=1`, g0=1,k=1, different letter compositions => `D_1!=0`), and membership in `C_B` / near-twin-ness is marked as a hypothesis when invoked. The note states "not a near-twin construction", "not a closure", "no M2 closure / no general lower bound" in effect. Hedging is adequate.

## 2. Drift formula (PASS)

For `T=A^pC^q`, `h=p+q`, `p,q>=L`, cyclic `L`-windows split into `p-L+1` all-`A` windows, `q-L+1` all-`C` windows, and the two boundary crossings giving each value `r=1,...,L-1` with multiplicity 2. Total `h`. The mean/variance computation is algebraically correct:

- `E[n_A]=Lp/h`.
- `E[n_A^2]=(L^2(p-L+1)+L(L-1)(2L-1)/3)/h`.
- `Var(n_A)=L^2*p*q/h^2 - L*(L^2-1)/(3*h)`.
- `Drift_T(L)=(1/L)(Var(n_A)+Var(n_C))=(2/L)Var(n_A)=2L*p*q/h^2 - 2*(L^2-1)/(3*h)`.

Independently re-derived and checked by direct cyclic-window enumeration for fixed and random small cases (audit verifier block [B]).

## 3. Bounds (upper PASS, lower FAIL as written)

The upper bound is correct: `p*q <= h^2/4` gives `2L*p*q/h^2 <= L/2`, and the subtracted term `2*(L^2-1)/(3*h) >= 0` for `L>=1`, hence `Drift_T(L) <= L/2 - 2*(L^2-1)/(3*h) < L/2`.

The lower bound written in §3 is **wrong**:
> `4L^2*(1-L/h)/(3h) - 2(L-1)/(3h) <= Drift_T(L)`

Counterexample: `L=3, p=3, q=4, h=7` (extreme, `p=L`). The true drift is `104/147 ≈ 0.7075`, while the note's lower bound evaluates to `116/147 ≈ 0.7891`, which is **greater** than the true value. So the stated inequality is false.

The correct lower bound (from `p*q >= L*(h-L)`, equality at the extreme `p=L` or `q=L`) is
`Drift_T(L) >= 2L^2*(h-L)/h^2 - 2*(L^2-1)/(3*h) = 2L^2*(1-L/h)/h - 2*(L^2-1)/(3*h)`.
For the counterexample this equals `104/147`, exactly the true value.

The source verifier's `check_drift_bounds()` uses the correct lower bound formula and does not test the note's written formula; its comment "between 4L^2/(3h) (extreme) and L/2 (balanced)" is also loose as a stated bound (it is only an asymptotic leading term). The note's "Bounds. [proved]" line should be repaired to the correct lower bound.

This defect does **not** affect the obstruction/certificate claims, which use the exact formula and upper-side asymptotics.

## 4. Obstruction witness (PASS)

For the spreadnext candidate `L=10^9, B=2^{20000}, h=B-1, h'=B-3, p=B/2,q=B/2-1, p'=B/2-1,q'=B/2-2`:
- `gcd(h,h')=1` (both odd, difference 2).
- `Drift_S(L)=L*B*(B-2)/(2*(B-1)^2)-2*(L^2-1)/(3*(B-1)) = L/2 - L/(2*(B-1)^2) - 2*(L^2-1)/(3*(B-1))`, which is in `(L/2-10^{-100}, L/2)`.
- `Drift_g(L)` is the same with `(B-2,B-4,B-3)` and is also in `(L/2-10^{-100}, L/2)`.
- `B^4/lcm^2 = B^4/((B-1)(B-3))^2 in (1,1.001)`, hence `Q_B*B^4/lcm^2 - 1 in (Q_B-1, 1.001*Q_B)` (~2.1x10^7).
- Therefore `1+Dmax ~ 5x10^8 > 2.100021x10^7 >= Q_B*B^4/lcm^2`, so Corollary (a) fails (factor ~23.8). This is exact arithmetic, not floating point.
- Condition (c): `Q_LC*B^3/(kappa*lcm^2) ~ Q_LC/(kappa*B)` is astronomically < 1 because `B=2^{20000}` dwarfs `Q_LC/kappa ~ 3.99x10^19`; the audit verifier bounds it by `<10^{-1000}` using a rigorous rational kappa lower bound. So (c) fails.

The conclusion is correctly scoped as an obstruction to the drift-certificate route on this named subclass, not a near-twin construction and not a refutation of the near-twin inequality.

## 5. Source verifier

Reproduced in the audited worktree:
- `python3 -I docs/research/verify_506_bl_neartwin_g01_twoblock_drift.py` => `OK`.
- `python3 -I docs/research/verify_506_bl_neartwin_g01_twoblock_drift.py --mutate` => `MUTATION FAIL`, exit 1.

The mutation breaks the drift formula (drops the `-2*(L^2-1)/(3*h)` term) and is caught. The verifier does not test the note's written lower-bound formula (it tests the correct one), which is why it missed the §3 typo.

## 6. What this audit does not claim

- No M2 closure.
- No general lower bound.
- No near-twin construction or refutation of the spreadnext near-twin inequality.
- No Lean check.
- No claim that the drift-certificate obstruction extends beyond the named balanced two-block family except where the same arithmetic applies.

## Repair applied (this combined packet)

In `bl-neartwin-g01-twoblock-drift-506.md` §3, the lower bound was repaired to the correct one:
`2L^2*(h-L)/h^2 - 2*(L^2-1)/(3*h) <= Drift_T(L) <= L/2 - 2*(L^2-1)/(3*h) < L/2`
(equality of the lower bound at `p=L` or `q=L`; extreme-regime value `O(L^2/h)`). The loose lower-bound comment in `verify_506_bl_neartwin_g01_twoblock_drift.py` was also fixed. This is a note-level repair; the main obstruction/certificate claim is unaffected.

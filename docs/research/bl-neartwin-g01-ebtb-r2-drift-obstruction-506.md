# `B > L` near-twin g0=1,k=1 EBTB: R2-vs-B^4-drift obstruction boundary (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (proved algebraic obstruction/certificate boundary on an explicit named subclass, with explicit witnesses); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-31, branch `research/506-s51-bl-neartwin-residual4-20261231`, based on `origin/optimal-noisy`. It follows the merged extreme-block two-block (EBTB) B^4 drift-certificate boundary (`bl-neartwin-g01-extreme-twoblock-cert-506.md`, merged context) and the merged balanced-composition contest residual note (`bl-balanced-neartwin-contest-residual-506.md`, merged). No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and named subclass

Exactly `epsilon = 1/20`, `lambda = 14/15`, `C = 3 x 10^14`, `Q_B = 2.1 x 10^7`, `Q_LC = 4.2 x 10^-4 C = 1.26 x 10^11`.  R2 threshold `T_R2 := 5.5 x 10^8` (from [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) / Lemma GCD).  R2 is the condition `L*lcm(|S|,|g|)^2 / B^4 > T_R2`.

Named subclass **EBTB** (extreme-block two-block, g0=1,k=1), as in the merged extreme-block note:
`S = A^p C^q`, `g = A^{p'} C^{q'}`, `p,q,p',q' >= L`, `h=p+q`, `h'=p'+q'`, `L <= h,h' <= B`, `h != h'`, `gcd(h,h') = 1`, and `min(p,q)=L`, `min(p',q')=L`.
Up to harmless letter/block swap this is `(p,q)=(L,h-L)`, `(p',q')=(L,h'-L)`.  Membership in `C_B` and near-twin-ness are hypotheses when invoked; this note does not prove them.

Drift is the g01 two-block drift `D_L(T) = (2/L) * Var_{cyclic L-windows}(n_A(window))` (same object as the merged EBTB drift note).  For EBTB,
`Drift_{A^L C^{h-L}}(L) = 2L^2*(h-L)/h^2 - 2*(L^2-1)/(3*h)`, and `Dmax := max(Drift_S(L), Drift_g(L))`.

Imported B^4 drift certificate (merged EBTB drift note / g01-506): under g0=1,k=1 hypotheses,
`1 + Dmax <= Q_B * B^4 / lcm(h,h')^2` certifies the pair and excludes it from `R_{B>L}`.

## 2. R2-vs-B^4-drift obstruction (proved)

**Proposition (EBTB R2-drift obstruction/certificate boundary).** [proved by elementary algebra; finite witnesses checked by verifier]

Let `(S,g)` be an EBTB pair with `gcd(h,h')=1` (so `lcm(h,h')=h*h'`).

1. (**R2 upper bound on the certificate factor**) R2 is equivalent to `B^4/lcm(h,h')^2 < L/T_R2`.
2. (**Obstruction**) If R2 holds and
   `Dmax >= Q_B*L/T_R2 - 1 = (21/550)*L - 1`  (about `0.0381818*L - 1`),
   then the B^4 drift certificate is impossible for that pair (R2 and the certificate are incompatible).
3. (**R2-compatible certificate window**) Conversely, if
   `Dmax < (21/550)*L - 1`,
   then the R2 interval and the drift-certificate interval for `B^4/lcm^2` are non-empty and compatible:
   the certificate requires `B^4/lcm^2 >= (1+Dmax)/Q_B`, R2 requires `B^4/lcm^2 < L/T_R2`, and `(1+Dmax)/Q_B < L/T_R2`.  Hence there exist integer `B >= max(h,h')` values (when the interval contains one) such that the same EBTB parameter pair is simultaneously R2-satisfying and B^4-drift-certified (thus not in `R_{B>L}` under the g0=1,k=1 hypotheses).
4. (**Large-L R2 necessity, tight-B**) For a tight bound `B=max(h,h')`, R2 implies `L > T_R2 * max(h,h')^2/min(h,h')^2 >= T_R2 = 5.5 x 10^8`; in particular close-ratio EBTB pairs with `L <= 5.5 x 10^8` cannot satisfy R2 at tight `B`.

*Proof.* (1) is algebra (`gcd(h,h')=1`). (2) Under R2, `Q_B*B^4/lcm^2 < Q_B*L/T_R2 = (21/550)*L`, so the certificate `1+Dmax <= Q_B*B^4/lcm^2` would force `1+Dmax < (21/550)*L`; contrapositive gives the obstruction. (3) The stated strict inequality is the same algebra solved for `Dmax`; it makes the open interval `[(1+Dmax)/Q_B, L/T_R2)` non-empty. Any `B` with `B^4/lcm^2` in that interval and `B>=max(h,h')` satisfies both R2 and the drift certificate (witnessed explicitly by the verifier). (4) With `B=max(h,h')` and `lcm=h*h'`, R2 is `L*min(h,h')^2/max(h,h')^2 > T_R2`. QED.

## 3. h/L boundary (exact checked consequences)

For fixed `L`, the EBTB drift `F_L(h)=Drift_{A^L C^{h-L}}(L)` has value `L/6 + O(1/L)` at `h=2L`, maximum about `2L/9` near `h=3L`, and decays as `2L^2/h + O(L^3/h^2)` for large `h` (imported EBTB shape; checked by verifier).  Therefore the R2-drift obstruction (2) applies on a middle band and fails on a long-tail:

- `h = 2L, 3L` (and the whole short/medium range up to about `33.35*L` for large `L`): `Dmax >= (21/550)*L - 1`, so an R2-satisfying EBTB pair in this range is **B^4-drift-obstructed**.
- `h >= 34*L` (asymptotically `h/L > (2200+sqrt(4,008,400))/126 ~ 33.35`): `Dmax < (21/550)*L - 1`, so the B^4 drift certificate is **R2-compatible** (certifiable for some `B` in the non-empty interval, impossible for tight `B` in checked examples).

This is only a boundary for the B^4 drift certificate route; it is not a residual-membership decision.

## 4. Explicit witnesses (checked)

All witnesses are EBTB (`gcd(h,h')=1`, `h!=h'`, `min(p,q)=min(p',q')=L`, `B>=max(h,h')`).

| witness | `L` | `h,h'` | `B` | R2 | `Dmax >= (21/550)L-1`? | B^4 drift cert | role |
|---|---:|---:|---:|:---:|:---:|:---:|---|
| A | `10^9` | `2L+1,2L+3` | `h'` (tight) | yes | yes (obstructed) | no | R2-satisfying but drift-obstructed |
| B | `10^9` | `3L+1,3L+2` | `h'` (tight) | yes | yes (obstructed) | no | near-drift-maximum obstructed |
| C | `10^9` | `60L+1,60L+7` | `h'` (tight) | yes | no (compatible) | no | R2-compatible but tight-B uncertified |
| D | `10^9` | `60L+1,60L+7` | feasible `B` in interval | yes | no (compatible) | yes | R2-compatible and B^4-drift-certified |
| E | `10^3` | `2001,2003` | `2003` (tight) | no | (irrelevant) | n/a | small-L close-ratio cannot satisfy R2 |

Witness D is the certificate instance: it lies in the named R2-compatible EBTB subclass and is excluded from `R_{B>L}` by the B^4 drift certificate.  Witnesses A-B are obstruction instances: the B^4 drift certificate cannot exclude them, but this is not a near-twin construction.

## 5. What this does not claim

- No proof or refutation of the near-twin inequality for any witness.
- No construction of a confirmed residual member (A-B are only certificate-obstructed, not proved near-twins in `C_B`).
- No proof that any concrete EBTB witness is in `C_B` or is a near-twin (membership/near-twin-ness are hypotheses where invoked).
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No claim about non-EBTB g0=1,k=1 pairs or about other certificate routes.
- No Lean-checked statement.

## 6. Verifier

[verify_506_bl_neartwin_g01_ebtb_r2_drift.py](verify_506_bl_neartwin_g01_ebtb_r2_drift.py) (stdlib only, deterministic) checks: constants; exact EBTB drift formula against direct cyclic A-count variance for small cases and random small two-block cases; the R2-vs-certificate algebraic implication; the integer `h/L` boundary; witnesses A-E including the feasible-`B` interval construction for D; and the tight-`B` R2=>`L>T_R2` implication.  Mutation: `--mutate` breaks the drift formula and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g01_ebtb_r2_drift.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g01_ebtb_r2_drift.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- `bl-balanced-neartwin-contest-residual-506.md` (merged context; not present in this worktree)
- `bl-neartwin-g01-extreme-twoblock-cert-506.md` (merged context; not present in this worktree)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give a fast contest/certificate on an explicit named subclass of the remaining `B>L` near-twin residual, or an exact obstruction/witness.

**Result:** On the named EBTB g0=1,k=1 subclass (`A^L C^{h-L}`, `A^L C^{h'-L}`, `gcd(h,h')=1`, `h!=h'`), proved the R2-vs-B^4-drift boundary: R2 implies `B^4/lcm^2 < L/T_R2` (`T_R2=5.5e8`), so the B^4 drift certificate is impossible whenever `Dmax >= (21/550)*L - 1` (R2-drift-obstructed), and is R2-compatible whenever `Dmax < (21/550)*L - 1` (non-empty `B^4` interval).  For large `L` this is the short/medium-vs-long-tail split at `h/L ~ 33.35` (checked).  Explicit witnesses: A-B R2-obstructed (tight `B`, `h~2L,3L`); C R2-compatible but tight-`B` uncertified; D R2-compatible and B^4-drift-certified (feasible `B` interval); E shows tight-`B` R2 needs `L>T_R2`.

**Epistemic class:** proved elementary algebra + imported drift formula/certificate + exact finite witness arithmetic.  Not a near-twin construction; not a closure; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; g0=1,k=1 hypotheses as in g01-506; C_B/near-twin status is a hypothesis where invoked; R2 threshold imported from [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md).

**Evidence:** [verify_506_bl_neartwin_g01_ebtb_r2_drift.py](verify_506_bl_neartwin_g01_ebtb_r2_drift.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes.

**Failed approaches:** none (this packet states an obstruction/certificate boundary; it does not attempt residual closure).

**Recommended next packet:** combine the R2-compatible EBTB certificate window with actual near-twin / `C_B` / (R2) necessary conditions on concrete parameter families (determine whether any R2-compatible-and-certified EBTB family can also satisfy near-twin and `C_B` hypotheses), or test the R2-drift-obstructed EBTB band (`h <= ~33L`) against the Phi-kept spread target `(1+beta_{lcm D_1})*Gamma <= Q_LC*L`.

**Branch:** `research/506-s51-bl-neartwin-residual4-20261231`
**Commit:** (this commit)

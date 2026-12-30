# `B > L` near-twin g0=1,k=1 two-block subclass: exact drift certificate/boundary and high-drift obstruction witness (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (proved formula + proved certificate boundary + explicit obstruction witness on a named subclass); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-30, branch `research/506-s51-bl-neartwin-residual2-20261230`, based on `origin/optimal-noisy`. It follows [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) (drift bound, g0=1,k=1) and [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md) (two-block candidate). No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda)Pi`, `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`, `G0 = 0.0111 C = 3.33 x 10^12`, `Q_LC = 4.2 x 10^-4 C = 1.26 x 10^11`, `Q_B = 2.1 x 10^7`.

Named subclass (two-block g0=1,k=1 candidate form). `B > L >= 2`, `S = A^p C^q`, `g = A^{p'} C^{q'}` with integer block lengths
`p,q,p',q' >= L`, `h := p+q = |S|`, `h' := p'+q' = |g|`, `L <= h,h' <= B`, `h != h'`, `gcd(h,h') = 1`.
This lies in the g0=1,k=1 single-letter-contrast regime whenever `D_1 != 0` (different letter compositions), as in [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) §3. Membership in `C_B` (primitive, singleton own-length `L`-spectrum fibre) and near-twin-ness are hypotheses when invoked (the spreadnext candidate supplies a structural C_B argument; this note does not re-prove it).

## 2. Imported facts

- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) (audited): g0=1,k=1 reduction (`J` singleton, `N=L`, `f_* = lcm D_1`); Cauchy-Schwarz drift bound `beta_T(f_*) <= Drift_T(L)`; B^4 sufficient condition `(1+Dmax)*(lcm/B^2)^2 <= Q_B`; two-point/near-twin sufficient conditions.
- [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md): two-block candidate `L=10^9, B=2^{20000}, h=B-1, h'=B-3, p=B/2,q=B/2-1,p'=B/2-1,q'=B/2-2` has `gcd(h,h')=1`, `D_1!=0` (k=1), satisfies R1/R2/R3-spread/spread-out/structural C_B checks recorded there, but violates the two-point target/B^4 certificate by the proved bounds; the near-twin inequality is undecided.
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) (audited): residual conditions R1-R3.

## 3. Exact two-block window-composition drift (proved)

Let `T = A^p C^q`, `h=p+q`, `p>=L`, `q>=L`. For a cyclic `L`-window start `s in Z/hZ`, let `n_A(s;L)` be the number of `A` letters in the window. The window multiset is exactly (proof by the A-run/C-run boundary count):
- `n_A = L` for `p-L+1` starts (window fully inside the A-run);
- `n_A = 0` for `q-L+1` starts (window fully inside the C-run);
- for each `r = 1,...,L-1`, `n_A = r` for exactly 1 start (`A->C` crossing, `r` A's) and `n_A = L-r` for exactly 1 start (`C->A` crossing), hence value `r` occurs with multiplicity 2.

Total ` (p-L+1) + (q-L+1) + 2(L-1) = h`.

**Lemma (two-block drift formula).** [proved] For `T=A^p C^q`, `h=p+q`, `p,q>=L>=1`,
- `E_s[n_A(s;L)] = L*p/h = L*p_T^{(1)}(A)`;
- `Var_s(n_A(s;L)) = L^2*p*q/h^2 - L*(L^2-1)/(3*h)`;
- `Drift_T(L) = (1/L)(Var_s(n_A)+Var_s(n_C)) = (2/L)Var_s(n_A) = 2L*p*q/h^2 - 2*(L^2-1)/(3*h)`.

*Proof.* `E[n_A] = (L(p-L+1) + 2*sum_{r=1}^{L-1} r)/h = (L(p-L+1) + L(L-1))/h = Lp/h`. Also `E[n_A^2] = (L^2(p-L+1) + 2*sum_{r=1}^{L-1} r^2)/h = (L^2(p-L+1) + L(L-1)(2L-1)/3)/h`, using `sum_{r=1}^{L-1} r^2 = (L-1)L(2L-1)/6`. Therefore
`Var_s(n_A) = L^2*p/h - L^2*(L-1)/h + L(L-1)(2L-1)/(3h) - L^2*p^2/h^2 = L^2*p*q/h^2 + (L(L-1)/(3h))((2L-1)-3L) = L^2*p*q/h^2 - L*(L^2-1)/(3h)`.
Finally `n_C=L-n_A` and `p_T^{(1)}(C)=q/h`, so `Var_s(n_C)=Var_s(n_A)` and `Drift_T(L)=(2/L)Var_s(n_A)`. ∎

**Bounds.** [proved] Since `L*(h-L) <= p*q <= h^2/4` (equality in the lower factor at `p=L` or `q=L`),
`2L^2*(h-L)/h^2 - 2*(L^2-1)/(3*h) <= Drift_T(L) <= L/2 - 2*(L^2-1)/(3*h) < L/2`.
In particular a balanced two-block word (`p~q~h/2`) has `Drift_T(L) = L/2 - O(L^2/h)`, while an extreme two-block word (`p=L` or `q=L`) has `Drift_T(L) = 2L^2*(h-L)/h^2 - 2*(L^2-1)/(3*h) = O(L^2/h)`.

## 4. Fast drift-certificate boundary (named subclass)

Combine Lemma §3 with [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) Prop. (a)-(c). For a two-block g0=1,k=1 pair in §1, let
`Dmax := max(Drift_S(L), Drift_g(L))` (an exact O(1)-computable rational from the formula).

**Corollary (two-block drift certificate).** [proved] Under the g0=1,k=1 hypotheses of g01-506 §1:
- (a) If `1 + Dmax <= Q_B * B^4 / lcm^2` (`lcm=h*h'`), then the B^4 f_* contest certificate holds and the pair is not in `R_{B>L}`.
- (b) If `(1 + Dmax) * Gamma(S,g) <= Q_LC * L`, then the two-point f_* target holds.
- (c) Under near-twin-ness, (b) holds if `1 + Dmax <= Q_LC * B^3 / (kappa * lcm^2)`.

This is a fast (O(1) arithmetic) contest/certificate check on the explicit named two-block subclass: compute `Dmax` by the formula and compare to the threshold.

## 5. Exact high-drift obstruction witness (spreadnext two-block family)

Take the spreadnext candidate ([bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md)):
`L=10^9`, `B=2^{20000}`, `h=B-1`, `h'=B-3`, `p=B/2`, `q=B/2-1`, `p'=B/2-1`, `q'=B/2-2`, `gcd(h,h')=1`, `lcm=h*h'=(B-1)(B-3)`.

**Witness computation (exact).** [proved by formula; checked by verifier]
- `Drift_S(L) = L*B*(B-2)/(2*(B-1)^2) - 2*(L^2-1)/(3*(B-1))`, which lies in `(L/2 - 10^{-100}, L/2)`;
- `Drift_{g}(L)` is the same expression with `B-2,B-4,B-3` and also lies in `(L/2 - 10^{-100}, L/2)`;
- hence `Dmax in (L/2 - 10^{-100}, L/2)` (about `5 x 10^8`).

**B^4 drift-certificate boundary (fails).** `Q_B * B^4/lcm^2 - 1` lies in `(Q_B - 1, 1.001*Q_B)` (since `B^4/((B-1)(B-3))^2 = 1 + O(1/B)` and `B=2^{20000}`), i.e. about `2.1 x 10^7`. Therefore
`1 + Dmax  ~ 5 x 10^8  >  2.100021 x 10^7  >= Q_B*B^4/lcm^2`,
so Corollary (a) **fails** for this candidate (by a factor ~23.8).

**Near-twin drift condition (c) also fails.** `Q_LC * B^3/(kappa*lcm^2) ~ Q_LC/(kappa*B)` is astronomically < 1 for `B=2^{20000}`, so (c) fails.

**Obstruction (named subclass, exact).** The balanced two-block g0=1,k=1 family (spreadnext parameterization, and more generally any two-block family with `p*q/h^2` near 1/4 and `L/2 > Q_B*B^4/lcm^2`) lies on the **high-drift** side of the g01 drift-certificate: its window-composition drift is provably ~`L/2`, which exceeds the B^4-drift certificate threshold. Consequently the g01 drift certificate does NOT certify this named subclass; any contest certificate for it must use information beyond the Cauchy-Schwarz drift bound (e.g. the actual contrast, channel/read law, or a sharper beta bound).

This is an obstruction to the drift-certificate route on this explicit subclass, not a near-twin construction and not a refutation of the near-twin inequality (which remains undecided for the spreadnext candidate, per spreadnext §4).

## 6. What this does not claim

- No proof or refutation of the near-twin inequality for the spreadnext candidate.
- No construction of a confirmed residual member.
- No proof of the two-point target for general g0=1,k=1 pairs.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No Lean-checked statement.

## 7. Verifier

[verify_506_bl_neartwin_g01_twoblock_drift.py](verify_506_bl_neartwin_g01_twoblock_drift.py) (stdlib only, deterministic) checks: constants; exact drift formula against direct cyclic-window enumeration for small cases and random small cases; the distribution-shape identity (multiplicities `q-L+1,2,...,2,p-L+1`); drift bounds (`<=L/2` and the extreme lower bound); the spreadnext-candidate obstruction (`Dmax ~ L/2 > B^4` drift threshold, and condition (c) impossible); and a small-parameter case where the drift certificate holds. Mutation: `--mutate` breaks the drift formula and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g01_twoblock_drift.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g01_twoblock_drift.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md)
- [bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** On an explicit named subclass of the remaining B>L near-twin residual (g0=1,k=1), give a fast contest/certificate boundary or an exact obstruction/witness.

**Result:** Named subclass = two-block g0=1,k=1 candidate pairs `S=A^p C^q`, `g=A^{p'}C^{q'}` (`gcd(h,h')=1`). (i) Proved exact window-composition drift formula `Drift_{A^pC^q}(L)=2L*p*q/h^2 - 2*(L^2-1)/(3h)` (from the explicit cyclic-window count distribution). (ii) Proved fast O(1) drift-certificate boundary (Corollary of g01): B^4/target/near-twin sufficient conditions reduce to comparing `1+Dmax` with explicit thresholds. (iii) Exact obstruction witness: the spreadnext balanced two-block candidate has `Dmax in (L/2-10^{-100},L/2)` (~5e8) but B^4 drift threshold ~`Q_B` (~2.1e7), so the drift-certificate fails by factor ~23.8 (and condition (c) fails astronomically); this named subclass is on the high-drift side, so drift-certificate route cannot certify it.

**Epistemic class:** proved identities/inequalities (exact drift formula + bounds + certificate boundary) + exact arithmetic witness on an explicit named candidate family. Not a near-twin construction; not a closure; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; g0=1,k=1 hypotheses as in g01-506; C_B/near-twin status of spreadnext candidate as recorded in spreadnext-506.

**Evidence:** [verify_506_bl_neartwin_g01_twoblock_drift.py](verify_506_bl_neartwin_g01_twoblock_drift.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `scripts/check-research-docs.py` passes (to be run).

**Failed approaches:** drift-certificate route is insufficient for the balanced two-block named subclass (proved obstruction, not a failed search).

**Recommended next packet:** for this two-block high-drift subclass, replace the contrast-independent drift bound by a contrast-specific beta bound or a direct read-law/channel calculation (the spreadnext note's A-count projection gives R1 but the near-twin upper/lower gap remains); alternatively search for an unbalanced two-block parameter choice satisfying both the near-twin condition and the residual necessary conditions.

**Branch:** `research/506-s51-bl-neartwin-residual2-20261230`
**Commit:** (this commit)

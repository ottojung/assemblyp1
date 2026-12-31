# `B > L` near-twin g0=1,k=1 extreme-block two-block subclass: fast drift certificate boundary (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (proved formula specialization + fast O(1) certificate boundary on an explicit named subclass, with explicit certified and non-certified witnesses); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-31, branch `research/506-s51-bl-neartwin-residual3-20261231`, based on `origin/optimal-noisy`. It follows `bl-neartwin-g01-twoblock-drift-506.md` (merged) (two-block drift formula and balanced-window obstruction) and `bl-balanced-neartwin-contest-residual-506.md` (merged). No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and named subclass

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda)Pi`, `C = 3 x 10^14`, `Q_B = 2.1 x 10^7`, `Q_LC = 4.2 x 10^-4 C = 1.26 x 10^11`.

Named subclass **EBTB** (extreme-block two-block, g0=1,k=1). This is the two-block candidate form of `bl-neartwin-g01-twoblock-drift-506.md` (merged) §1 with one pure run of exact length `L` in each word:
`S = A^p C^q`, `g = A^{p'} C^{q'}`, `p,q,p',q' >= L`, `h=p+q`, `h'=p'+q'`, `L <= h,h' <= B`, `h != h'`, `gcd(h,h') = 1`, and `min(p,q)=L`, `min(p',q')=L`.
(Up to the harmless letter/block swap, this means `(p,q)=(L,h-L)` or `(h-L,L)`, and similarly for `g`.) This lies in the g0=1,k=1 single-letter-contrast regime whenever `D_1 != 0` (different level-1 letter laws), as in [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) §3. Membership in `C_B` and near-twin-ness are hypotheses when invoked; this note does not prove them.

The EBTB subclass is the minimum-drift side of the two-block family: for fixed `h`, the two-block drift is minimized at `p=L` or `q=L` (the opposite of the balanced-window obstruction in bl-neartwin-g01-twoblock-drift-506 §5).

## 2. Imported facts

- `bl-neartwin-g01-twoblock-drift-506.md` (merged) (merged): exact two-block drift formula `Drift_{A^p C^q}(L)=2L*p*q/h^2 - 2*(L^2-1)/(3*h)` for `p,q>=L`; B^4 drift certificate `(1+Dmax)*(lcm/B^2)^2 <= Q_B`; balanced-window obstruction (spreadnext family has `Dmax ~ L/2` and fails B^4 by factor ~23.8).
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md): g0=1,k=1 Cauchy-Schwarz drift bound and B^4 sufficient condition.
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md): residual conditions R1-R3 and the `g0=1,k=1` target formula.

## 3. EBTB drift specialization and bounds (proved)

**Lemma (EBTB drift).** [proved, specialization of drift-note Lemma §3] For an extreme-block word `T=A^L C^{h-L}` (`h>=2L`),
`Drift_T(L) = 2L^2*(h-L)/h^2 - 2*(L^2-1)/(3*h)`.
The same value holds for the block swap `A^{h-L}C^L`.

*Proof.* Substitute `p=L`, `q=h-L` into the drift-note formula. ∎

**Bounds.** [proved]
- For fixed `h`, among two-block words with block lengths `>=L`, `Drift_T(L)` is minimized at the extreme block `p=L` or `q=L` and maximized at the balanced block `p~q~h/2` (since `p*q` is minimized at `p=L` and maximized at `p=h/2`).
- For the extreme block, `0 <= Drift_{A^L C^{h-L}}(L) <= L/2` (equality in the upper bound only at the degenerate `L=1,h=2` endpoint; for `L>=2` the bound is strict). Moreover over `h>=2L` the extreme-block drift attains its maximum near `h=3L` (exact integer maximizer within distance <=2 of `3L` in the checked range, and asymptotically `h ~ 3L`) with value about `2L/9`; it decreases to `0` as `h -> infinity`.
- Contrast (imported): balanced-window two-block words have `Drift_T(L) = L/2 - O(L^2/h)` (drift-note §3/§5).

Thus EBTB is the small-drift extreme of the two-block subclass: drift is `O(L^2/h)` for large `h`, not `~L/2`.

## 4. Fast B^4 drift-certificate boundary on EBTB (proved)

Let `(S,g)` be an EBTB pair as in §1, and let `Dmax := max(Drift_S(L), Drift_g(L))` (exact O(1) rational from Lemma §3).

**Corollary (EBTB B^4 drift certificate).** [proved, direct specialization of drift-note Corollary (a)]
Under the g0=1,k=1 hypotheses of g01-506 §1: if
`1 + Dmax <= Q_B * B^4 / lcm(h,h')^2`,
then the B^4 `f_*` contest certificate holds and the pair is not in `R_{B>L}`.

This is a fast (O(1) arithmetic) contest/certificate on the explicit named EBTB subclass.

**Boundary / witnesses (exact).**
- *Certified EBTB witness:* `L=100`, `S=A^{100}C^{101}` (`h=201`), `g=A^{100}C^{102}` (`h'=202`), `B=202` has `gcd(h,h')=1`, `min(p,q)=min(p',q')=L`, `Dmax = max(Drift_S,Drift_g)` (exact rational, `< L/2`), and `1+Dmax <= Q_B * B^4/lcm^2` holds. (The analogous small witness `L=3,h=6,h'=7,B=7` has `Dmax=104/147` and is also certified.)
- *Non-certified EBTB witness (large `L`, tight `B`):* `L=10^9`, `h=2L+1`, `h'=2L+3`, `B=h'` has `Dmax > L/7` but `Q_B*B^4/lcm^2` is only about `Q_B` (≈2.100000042e7), so the B^4 drift certificate fails by a large factor. The same EBTB shape becomes certified when `B` is very large relative to `lcm(h,h')` (e.g. `B=10^15` in this shape).
- *Contrast (balanced-window obstruction, imported):* the spreadnext balanced two-block family has `Dmax ~ L/2` and fails the B^4 drift certificate by factor ~23.8 (drift-note §5).

The certificate is therefore informative on the small-drift (extreme-block, large-`B`-relative-to-`lcm`) side of the two-block subclass, and uninformative on the high-drift balanced-window side; neither case closes `R_{B>L}`.

## 5. What this does not claim

- No proof or refutation of the near-twin inequality for any EBTB pair.
- No construction of a confirmed residual member.
- No proof that any concrete EBTB witness is in `C_B` or is a near-twin (membership/near-twin-ness are hypotheses where invoked).
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No Lean-checked statement.

## 6. Verifier

[verify_506_bl_neartwin_g01_extreme_twoblock_drift.py](verify_506_bl_neartwin_g01_extreme_twoblock_drift.py) (stdlib only, deterministic) checks: constants; exact drift formula against direct cyclic-window enumeration for small cases (including the L=1 edge case) and the distribution-shape identity; EBTB specialization and fixed-`h` minimizer/maximizer checks; the B^4 certificate on the explicit certified witnesses (`L=3,h=6,h'=7,B=7` and `L=100,h=201,h'=202,B=202`), the large-`L` tight-`B` non-certified witness, the large-`B` certified variant, and the spreadnext balanced-window obstruction consistency. Mutation: `--mutate` breaks the drift formula and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g01_extreme_twoblock_drift.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g01_extreme_twoblock_drift.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- `bl-neartwin-g01-twoblock-drift-506.md` (merged)
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- `bl-balanced-neartwin-contest-residual-506.md` (merged)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give a fast contest/certificate on an explicit named subclass of the remaining `B>L` near-twin residual, or an exact obstruction/witness.

**Result:** Named subclass = extreme-block two-block (EBTB) g0=1,k=1 pairs `S=A^p C^q`, `g=A^{p'}C^{q'}` with `gcd(h,h')=1`, `h!=h'`, and `min(p,q)=min(p',q')=L`. (i) Proved exact EBTB drift specialization `Drift_{A^L C^{h-L}}(L)=2L^2*(h-L)/h^2 - 2*(L^2-1)/(3*h)`, minimized over fixed-`h` two-block words at the extreme block and maximized near `h=3L` (value `~2L/9`, tending to `0` as `h->infinity`), in contrast to the balanced-window `~L/2` obstruction. (ii) Fast O(1) B^4 drift certificate (specialization of drift-note Corollary (a)): `1+Dmax <= Q_B*B^4/lcm(h,h')^2` certifies the pair and excludes it from `R_{B>L}`. (iii) Explicit witnesses: certified (`L=100,h=201,h'=202,B=202`; also `L=3,h=6,h'=7,B=7`), non-certified at tight `B` for large `L` (`L=10^9,h=2L+1,h'=2L+3,B=h'`, threshold ~`Q_B` but `Dmax > L/7`) but certified when `B` is very large relative to `lcm`; balanced-window spreadnext obstruction retained as the contrasting imported witness.

**Epistemic class:** proved identities/inequalities (formula specialization + bounds + certificate boundary) + exact arithmetic witnesses. Not a near-twin construction; not a closure; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; g0=1,k=1 hypotheses as in g01-506; C_B/near-twin status is a hypothesis where invoked.

**Evidence:** [verify_506_bl_neartwin_g01_extreme_twoblock_drift.py](verify_506_bl_neartwin_g01_extreme_twoblock_drift.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes.

**Failed approaches:** none (this packet states a certificate boundary; it does not attempt closure).

**Recommended next packet:** combine the EBTB small-drift certificate with the actual near-twin / `C_B` / (R2) conditions on a concrete parameter family (determine which EBTB pairs can even be near-twin candidates under the residual necessary conditions), or extend the certificate to the full two-block g0=1,k=1 subclass by a sharp condition in `(h,h',B,L)`.

**Branch:** `research/506-s51-bl-neartwin-residual3-20261231`
**Commit:** (this commit)

# Audit: gcd=1 near-twin residual m=1 repair (R1 + rebase) (#506)

**Audit target:** `origin/research/506-s51-m2neartwinblrepair-20261226` at `f670b5b6c7d8a3af27d2cf06d212a6fca437d9fd` ("Repair gcd=1 near-twin residual note (R1, merge-clean base) (#506)").
**Repairs:** original `92927c359acc183170f6401b1c19e0a85e65127f` per prior audit `docs/research/m2neartwinbl-506-audit.md` at `5ee0249c` (R1 required; merge-cleanliness fail).
**Base checked:** `origin/optimal-noisy` tip `e11309c8152b4135549b47555c41014f6d2ebcad` (fetched during this audit). Merge-base(`origin/optimal-noisy`, `f670b5b6`) = `43f383a00c9f7ff3861984357f54ae5973c82e2f` (merge 629), which was `origin/optimal-noisy` tip when the repair was authored; `origin/optimal-noisy` has since advanced by merge 630 (`e11309c8`, O3 variant-column coverage).
**Scope lock:** #506 milestone 2 only; exactly `epsilon=1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`; worst-case word-RAM `O(nL)` for `n>=1`. No other rates, no closure claim, no general lower bound.

## Files audited

- `docs/research/gcd1-near-twin-residual-506.md` (on repair branch; differs from 92927c35 by R1 only)
- `docs/research/verify_506_gcd1_near_twin_residual.py` (on repair branch; identical to 92927c35)

Context read: `docs/research/joint-input-linear-goal-506.md`, prior audit `docs/research/m2neartwinbl-506-audit.md` (5ee0249c), `docs/research/near-twin-residual-506.md`, `docs/research/near-twin-residual-506-review.md`, `docs/research/uniform-near-twin-contest-506.md` (Theorem A proof), `docs/research/uniform-near-twin-contest-506-review.md`, `docs/research/cross-length-near-twin-506.md`, `docs/research/gcd1-neartwin-marginal-obstruction-506.md`, `docs/research/contest-residuals-beyond-506.md`. `HANDOVER.md` does not exist on `origin/optimal-noisy` or the target branch.

## Checks run

- `python3 -I /tmp/opencode/target_verifier.py` (byte-identical to `f670b5b6:docs/research/verify_506_gcd1_near_twin_residual.py`): `OK: 109348 checks passed` (exit 0).
- `python3 -I /tmp/opencode/target_verifier.py --mutate`: `MUTATION FAIL`, exit 1 (mutation detected as documented).
- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.

## R1 fix (required) — PASS

Prior audit R1: Lemma C1 proof text mangled Theorem A's last-term bound as `(16/3)L sqrt(2 kappa) < 0.0135 L <= 0.0017 * 8 * L * (1+beta)(1+1)` (spurious extra `L` factor), while the conclusion was unaffected.

Repair diff (`92927c35..f670b5b6`, note only) replaces that text with:

`(8/3)*nu*lambda^m*||D_J||_2 <= (16/3)*L*sqrt(2*kappa*L/H^3) <= (16/3)*sqrt(2*kappa) < 0.00043, which is absorbed exactly as in Theorem A ...`

This matches Theorem A's proof in `uniform-near-twin-contest-506.md`: last denominator term `(8/3)*nu*lambda^m*||D_J||_2`, with `lambda^m ||D_J||_2 <= 2 sqrt(2 D_B) <= 2 sqrt(2 kappa L/H^3)` and `nu=L`, gives `(16/3)*L*sqrt(2*kappa*L/H^3) = (16/3)*(L/H)^(3/2)*sqrt(2*kappa) <= (16/3)*sqrt(2*kappa) = 0.00042419... < 0.00043` (using `H=max(|S|,|g|) >= L`). The absorption into `8*(lambda^2 beta + 1 + 1) <= 8*(1+beta)(2)` is the same `kappa' <= 1` branch as Theorem A. The following "Concretely:" line is consistent (`(16/3) sqrt(2 kappa)` is the same absorbed bound; the resulting `c_{A,1}` constant is unchanged). The final constant and thresholds are unchanged and verifier-confirmed.

No other note content changed. Verifier unchanged.

## Merge-cleanliness vs current origin/optimal-noisy — FAIL (stale base)

`git diff --name-status origin/optimal-noisy..f670b5b6` reports:

- `A docs/research/gcd1-near-twin-residual-506.md`
- `D docs/research/o3-variant-column-coverage-constraint-506.md`
- `A docs/research/verify_506_gcd1_near_twin_residual.py`
- `D docs/research/verify_506_o3_variant_column_coverage.py`

The two deletions are current-`origin/optimal-noisy` files added by merge 630 (`e11309c8`), which landed after the repair was authored on base `43f383a0`. The repair commit message's "Rebased onto current origin/optimal-noisy..." was accurate against the then-tip (`43f383a0`) but is no longer true against current tip (`e11309c8`). As-is the branch would regress newer optimal-noisy files if merged.

Required repair: rebase/recreate the repair branch onto current `origin/optimal-noisy` (`e11309c8`) so only the two gcd1-near-twin files are added.

## Scope / claim check — PASS

No theorem/closure/lower-bound claim added. Note remains explicitly "small exact research note (narrowing bound); not Lean-checked; no milestone 2 closure claim". Scope lock intact (#506 M2, epsilon=1/20 only). No change to the goal.

## Non-blocking observation

The pre-existing prefix `lambda ||D_J||_2 <= 2 sqrt(2 D_B) <= 2 sqrt(2 kappa L/H^3) <= 2 sqrt(2 kappa) <= 0.00502` (unchanged by R1) is a true but very loose inequality: the actual value is `2*sqrt(2*kappa) = 0.000159...`, not `0.00502`. It does not affect the corrected last-term bound or the constant. Not blocking.

## Verdict

**PASS (R1 fixed; verifier passes; scope/claims intact) / FAIL (merge-cleanliness vs current origin/optimal-noisy).**

Mathematical content of the repair is correct. Before integration, rebase the repair branch onto current `origin/optimal-noisy` (`e11309c8`) so it does not delete `docs/research/o3-variant-column-coverage-constraint-506.md` and `docs/research/verify_506_o3_variant_column_coverage.py`.

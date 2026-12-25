# Independent audit: lemma-pc-periodic-window-counts-506.md (Lemma PC periodic window counts; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-25
**Audit target:** branch `origin/research/506-s51-lemmmapc-20261225` at `07471729` (`docs/research/lemma-pc-periodic-window-counts-506.md`, `docs/research/verify_506_lemma_pc_periodic_window_counts.py`).
**Base:** `origin/optimal-noisy` at `42f2b5a6` (ancestor of the target; no merge needed).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Verdict

**PASS** (no repairs). The note faithfully restates Lemma PC from the audited [periodic-run-counts-506.md](periodic-run-counts-506.md) §1.1 (PASS with repairs R-PR-1..R-PR-5), adds no new claim, no algorithm, and no milestone completion. The five items are stated with the correct hypotheses (`GAP_P(k)` for (2), (4), (5)), the proof idea matches the cited proof, the parameters are explicit, and the verifier reproduces its printed count.

## 1. Statement and proof

- **(1) Positions.** `N_phi = #{x : l_phi(x) >= k}` and `c(F_phi) = #{x : l_phi(x) >= lambda}` are definitional.
- **(2) Count formula.** Under `GAP_P(k)`, `c(F_phi) = N_phi - sum_psi a(phi,psi) T_psi`, with the closed form of `a(phi,psi)`. The closed form was re-checked independently against the brute count for `p in [2,10]`, `lambda in [3,20]`, all `k, phi, psi`: 0 mismatches.
- **(3) Necessity.** Without `GAP_P(k)`, a medium maximal match contributes an extra term for `phi = psi - k`, so the right side strictly exceeds `c(F_phi)` for some `phi`; the verifier found such a `phi` in every non-`GAP` case (18626 such cases in its sweeps).
- **(4)/(5) End and start patterns.** `T_psi = sum_{b != P[psi]} c(kappa_{psi-k} b) = sum_{b != P[psi]} c(F_{psi-lambda} b)`, and the mirror image for starts. Indices and the `k`-mer/`lambda`-window boundaries were checked against the source; they agree.

The note is scoped: it states no milestone 2/3 completion, no reconstruction algorithm, no read/noise/sample-complexity claim, and no repair of `GAP_P(k)` failures.

## 2. Verifier rerun

- `python3 -I docs/research/verify_506_lemma_pc_periodic_window_counts.py` (run from the repository root, 2026-12-25): `OK: 2632436 checks passed (Lemma PC: periodic window counts)`, exit 0.
- `python3 -I docs/research/verify_506_lemma_pc_periodic_window_counts.py --mutate`: `MUTATION: caught`, exit 1.
- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.

The verifier checks all five items by brute force on primitive binary words (`h <= 9`), ternary words (`h <= 6`), 20 planted four-letter draws (17 of which satisfy the primitivity/size guards), and an arithmetic grid; infinite-periodicity cases are excluded, as in the audited source verifier.

## 3. Arithmetic

- `a_closed` vs `a_brute`: 0 mismatches on an independent sweep.
- Printed check count `2632436` matches the verifier's output.
- Verifier's `--mutate` is caught by the formula block (the end-pattern block contains an unused `target` variable, but this does not affect the normal run or the mutation outcome).

## 4. Scope

No closure or milestone-2/3 claim is made. The note is a supporting combinatorics-on-words lemma used by `XREP-R`/`XREP-RM`.

Overall for merge into `optimal-noisy`: **PASS**

# Independent audit: Lemma PC-sum coefficient mass identity note (#506, exactly `epsilon = 1/20`)

**Date:** 2026-12-27
**Audit target:** branch `origin/research/506-s51-m3lemmapc2-20261226` at `59685df7` (`docs/research/lemma-pc-periodic-window-sum-506.md`, `docs/research/verify_506_lemma_pc_periodic_window_sum.py`).
**Base:** `origin/optimal-noisy` at `bea80ec2` (current); target merge-base with optimal-noisy is `b92adf71` (ancestor of current optimal-noisy).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Verdict

**PASS / PASS with repairs: no repairs.**

The target note states and proves the row/column/diagonal/closed-form identities for `a(phi,psi)` and derives the total-mass corollary under `GAP_P(k)` as a small corollary of the audited [Lemma PC](lemma-pc-periodic-window-counts-506.md) (PASS, [lemma-pc-periodic-window-counts-506-review.md](lemma-pc-periodic-window-counts-506-review.md)). The math is correct, the proved-vs-finite-checked distinction is explicit, no new theorem/algorithm/closure/milestone claim is made, and the scope lock is intact. The verifier passes and `--mutate` is caught. The target branch is merge-clean against `origin/optimal-noisy` (two new files only, no conflicts).

## 1. Math check

Definitions match Lemma PC: `a(phi,psi) = #{ d in [k, lambda-1] : d ≡ psi-phi (mod p) }`, with `N_phi`, `c(F_phi)`, `T_psi`, `T_total`, `GAP_P(k)` as in [lemma-pc-periodic-window-counts-506.md](lemma-pc-periodic-window-counts-506.md).

- **(1) Row sum.** Fix `phi`. The map `d -> (phi+d) mod p` assigns each `d in [k,lambda-1]` to a unique `psi`, so `sum_psi a(phi,psi) = |[k,lambda-1]| = lambda-k`. Correct (finite partition).
- **(2) Column sum.** Fix `psi`; the unique preimage is `phi ≡ psi-d (mod p)`. Same count. Correct.
- **(3) Diagonal invariance.** `d ≡ (psi+t)-(phi+t) ≡ psi-phi (mod p)`. Correct.
- **(4) Closed form.** Write `d = k+j`, `0 <= j <= lambda-1-k`, `j ≡ delta := (psi-phi-k) mod p`. Solutions are `delta + m*p`; count is `floor((lambda-1-k-delta)/p)+1` when `delta <= lambda-1-k`, else `0`. Edge cases checked mentally: `k=lambda-1` gives indicator of `delta==0`; `p=1` gives `lambda-k`. Correct.
- **(5) Total-mass corollary under GAP.** Lemma PC(2) gives `N_phi - c(F_phi) = sum_psi a(phi,psi) * T_psi` under `GAP_P(k)`. Summing over `phi` and exchanging finite sums gives `sum_phi (N_phi-c(F_phi)) = sum_psi T_psi * sum_phi a(phi,psi) = (lambda-k) * T_total` by (2). Equivalent rearranged form is algebraic. Correct.

Assumptions for (5) are stated as the same as Lemma PC(2) (`S,P` primitive, `p < h`, `3 <= L <= h`, `1 <= k <= lambda-1`, `GAP_P(k)`), which is sufficient. Items (1)-(4) are stated for `p >= 1` as pure modular-counting identities (no word assumptions needed); this is harmlessly more general than Lemma PC's `p>=2` parameter line and is mathematically correct.

## 2. Epistemic / scope check

- The note labels itself "research note; not independently audited; not Lean-checked" and the ledger separates "(1)-(4) [proved] elementary counting; (5) [proved] corollary of audited Lemma PC(2) under `GAP_P(k)`; finite checks [numerical]". The proved-vs-finite-checked distinction is clear.
- "What this note does not claim" explicitly excludes milestone 2/3 completion, `GAP_P(k)` repair, reads/noise/sample complexity, reconstruction algorithm, and Lean formalization. No new theorem or closure claim. Scope lock is cited and intact (`epsilon = 1/20` only, no other rates, no completion claim).
- The note is a bookkeeping identity supporting Lemma PC, consistent with the controlling plan (supporting lemma allowed only to close a named milestone obligation; this is a small exact corollary, not scope creep).

## 3. Verifier

Run from the target-branch blob (the two target files are not on `origin/optimal-noisy`):

- `python3 -I /tmp/opencode/verify_506_lemma_pc_periodic_window_sum.py` -> `OK: 656586 checks passed (Lemma PC-sum: coefficient mass identity)` (exit 0).
- `python3 -I /tmp/opencode/verify_506_lemma_pc_periodic_window_sum.py --mutate` -> `AssertionError: ('row', 1, 2, 1, 0, 1, 2)` (exit 1), i.e. the wrong off-by-one row sum is caught, as the note states.
- `python3 scripts/check-research-docs.py` (on this audit branch, after adding this audit note) -> `research documentation integrity checks passed`.

The verifier checks (1)-(4) on an arithmetic grid and (1)-(5) by brute force on primitive circular words (binary `h <= 8`, ternary `h <= 6`, planted four-letter cases, and explicit cases), excluding infinite P-matches as in the Lemma PC verifier. It cross-checks `c(F_phi)` by cyclic occurrence count and by match-length count, and checks the equivalent form of (5). The mutation mode targets the row sum. This covers the note's claims.

## 4. Merge cleanliness

`git diff --name-only origin/optimal-noisy...59685df7` lists only the two target files (`docs/research/lemma-pc-periodic-window-sum-506.md`, `docs/research/verify_506_lemma_pc_periodic_window_sum.py`). `git merge-base` is `b92adf71` (ancestor of `origin/optimal-noisy`); `git merge-tree` shows no conflict. Merge-clean.

## 5. Repairs

None.

## Ledger

**Question:** Is the Lemma PC-sum coefficient mass identity note on `origin/research/506-s51-m3lemmapc2-20261226` (`59685df7`) mathematically correct, properly scoped, and merge-clean?

**Result:** PASS. Identities (1)-(4) and corollary (5) under `GAP_P(k)` are correctly stated and proved; verifier passes (656586 checks) and mutation is caught; no scope/closure issues; merge-clean against `origin/optimal-noisy`.

**Epistemic class:** [proved] for (1)-(4) elementary counting and (5) as corollary of audited Lemma PC(2); [numerical] finite verifier checks; this audit is a review note, not a Lean proof and not a milestone claim.

**Assumptions:** For (5), Lemma PC(2) assumptions: `S,P` primitive, `p < h`, `3 <= L <= h`, `1 <= k <= lambda-1`, `GAP_P(k)`. Scope lock as in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

**Evidence:** this audit; target note/verifier at `59685df7`; [lemma-pc-periodic-window-counts-506.md](lemma-pc-periodic-window-counts-506.md) and its PASS review [lemma-pc-periodic-window-counts-506-review.md](lemma-pc-periodic-window-counts-506-review.md); verifier run (`OK: 656586 checks passed`) and `--mutate` (exit 1, row-sum assertion); `python3 scripts/check-research-docs.py` pass.

**Failed approaches:** none.

**Recommended next packet:** proceed per handover priority 7 (Lemma UNIT Euler-circuit half, or Markov + union bound combined into the LO-P theorem statement over finite read spaces); Lemma PC-sum can serve as the mass-side sanity check when combining Lemma PC with LO-P.

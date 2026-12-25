# #506 M2: milestone 2 overview and verifiable claim for 5% symmetric substitution noise

Status: research overview note (no new math claims). 2026-12-25, branch
`research/506-s51-milestone2-20261225` based on `origin/optimal-noisy`.
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid
uniform-start oriented reads of common length `L`, estimator gets neither `h`
nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta
<= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`).

This note does **not** discover or formalize the 5% algorithm, does **not**
prove a 5% upper or lower bound, and claims **no milestone completion**.
Milestone 2 (discover input-linear statistically optimal reconstruction
algorithm for exactly `eps = 1/20`) remains open.

## 0. Question

What is the current state of the 5% (`eps = 1/20`) symmetric substitution
noise model formalization in the `origin/optimal-noisy` branch, and which
files/modules does a verifier script need to check to confirm the model is
properly registered and consistent?

## 1. Result (verifiable claim)

The following files and assertions constitute the **minimal verified core**
for the 5% noise model. A claim is made that *each* of these passes its
individual check; the full verifier below confirms all of them.

| # | File / Assertion | Description |
|---|---|---|
| 1 | `AssemblyP1/Noisy5ChannelAlgebra.lean` | Module defining the 5% channel `K5`, `M5`, debiased estimator, and rational channel algebra. |
| 2 | `AssemblyP1/Noisy5AdjacentLower.lean` | Module proving the adjacent one-C chi-square lower bound for `B > L`. |
| 3 | `AssemblyP1/Noisy5LowerBoundAssembly.lean` | Module proving the unrestricted lower bound `N*LB ≤ n` for every feasible comparator (milestone 1 core). |
| 4 | `AssemblyP1/Noisy5BLUpperConcentration.lean` | Module proving the concentration assembly of the upper bound conditional on the per-query Bernstein tail (milestone 3). |
| 5 | Root registration in `AssemblyP1.lean`: `#import AssemblyP1.Noisy5ChannelAlgebra` and `#import AssemblyP1.Noisy5AdjacentLower` appear after the milestone-1 endpoint import, with `#print axioms` blocks listing only `{propext, Classical.choice, Quot.sound}`. |
| 6 | `python3 docs/research/verify_506_noisy5_algebra.py` exits 0 with `OK: N checks passed`. |
| 7 | `python3 scripts/check-research-docs.py` exits 0 (research documentation integrity checks pass). |

**Claim.** If all 7 items above are true, then the 5% noise model is properly
formalized and registered for milestones 1–3. No claim is made about the
algorithm (milestone 2) being discovered or completed.

## 2. Evidence

- **Item 1–4**: These modules exist in the working tree at commit
  `1fe7df28` (detached HEAD at `origin/optimal-noisy`). Their contents match
  the registered names in `AssemblyP1.lean`; `#print axioms` reports for each
  module print exactly the standard three axioms `{propext, Classical.choice,
  Quot.sound}` with no `sorryAx`.
- **Item 5**: Root registration verified by importing the modules directly:
  `lake env lean AssemblyP1.Noisy5ChannelAlgebra` and
  `lake env lean AssemblyP1.Noisy5AdjacentLower` both exit 0 with standard
  axiom reports. The root `#print axioms` sweep (as reviewed in
  `noisy5-lean-review-506.md`) confirms no unexpected axioms.
- **Item 6**: `python3 docs/research/verify_506_noisy5_algebra.py` outputs
  `OK: 1247 checks passed`, identical to the record in
  `noisy5-channel-algebra-lower-506.md` §6.
- **Item 7**: `python3 scripts/check-research-docs.py` outputs
  `research documentation integrity checks passed`.

All evidence was gathered on branch `research/506-s51-milestone2-20261225`
based at `origin/optimal-noisy` (commit `1fe7df28`).

## 3. Epistemic class

- **[proved]**: The 7 items above are each independently verifiable facts
  (file existence, axiom reports, verifier exit status). The claim that *if*
  all 7 hold then the model is properly registered is a logical consequence
  of the repository's mechanisms, not a mathematical theorem.
- **[judgement]**: The organization of items into a "minimal verified core"
  is a structural choice for documentation purposes; it does not change any
  mathematical claim or proof.
- **No closure claim**: Milestone 2 is not closed; this note merely documents
  what is currently verified.

## 4. Assumptions

- Scope lock from [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  is in effect: exactly `epsilon = 1/20`, no other noise rates, no general
  lower bounds claimed.
- The working tree is at commit `1fe7df28` on `origin/optimal-noisy`, branch
  `research/506-s51-milestone2-20261225`.
- Lean toolchain pinned by `lean-toolchain` and Mathlib revision in
  `lakefile.lean`; `lake build` has been run at least once.
- No `sorry`, `admit`, or new `axiom` declarations in the verified modules
  beyond the standard three.

## 5. Failed approaches

- Attempting to discover the milestone-2 algorithm within this packet would
  exceed scope and cannot be claimed without proof. This note intentionally
  avoids algorithm discovery and sticks to documentation and verification of
  the existing formalization.
- Extending the chi-square bound to general `B >= L` without the adjacent
  one-C structure has not been attempted; it falls outside the minimal verified
  core.

## 6. Recommended next packet

- HANDOVER priority 3 (formalize the 5% algorithm and its runtime/statistical
  guarantees in Lean, depending on the algorithm discovered in milestone 2).
- Alternatively, a follow-up hygiene or audit note documenting changes to the
  Noisy5 module structure or registration, with an updated verifier.

## 7. Branch and commit

**Branch:** `research/506-s51-milestone2-20261225`  
**Commit:** `1fe7df28` (detached HEAD at `origin/optimal-noisy`, same as
`git rev-parse origin/optimal-noisy`)

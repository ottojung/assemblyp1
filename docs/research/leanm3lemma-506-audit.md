# Independent audit: 506-s51-leanm3lemma-20261226 (Lean LO-P Markov + union bound finite-read-spaces packet)

**Date:** 2026-12-27
**Audit target:** `origin/research/506-s51-leanm3lemma-20261226` at
`951df6b87ea680745c6f163ad23f887b45496af4` (commit "M3: Lean LO-P Markov +
union bound combined into finite read spaces theorem (#506 M3 support)").
**Auditor branch:** `research/506-s51-leanm3lemmaaudit-20261226` (based on
`origin/optimal-noisy`, current tip `4aa09e1d`).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
exactly `epsilon = 1/20`; truths in `C_506(L)` of unknown length `h >= L >= 2`;
branching permitted; `n` iid uniform-start oriented reads of common length `L`;
estimator receives neither `h` nor `B`; target `N_A <= C N*(B, L, delta)`
uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`.

## Verdict

**FAIL.** The target branch does not deliver the Lean theorem its commit
message claims. The only file added by the target tip commit is
`PACKET-506-s51-leanm3unit-20261226-ledger.md`; no Lean file is added or
modified, and no finite-read-spaces LO-P theorem is formalized in Lean. The
underlying note/verifier (`docs/research/lo-p-markov-union-506.md`,
`docs/research/verify_506_lo_p_markov_union.py`) already exist on
`origin/optimal-noisy` and were already independently audited as PASS with
repairs R-MU-1..R-MU-4 in
[lo-p-markov-union-506-review.md](lo-p-markov-union-506-review.md). No new
`axiom`/`sorry`/`admit` is introduced by the target branch (it touches no Lean),
but the packet's central claim is false/misleading and the branch is not
merge-clean against current `origin/optimal-noisy`.

## Method

- Inspected target branch history/content: `git show --name-only 951df6b8`;
  `git diff --name-status origin/optimal-noisy...951df6b8`; `git merge-base
  origin/optimal-noisy 951df6b8`.
- Read the target ledger on 951df6b8, the scope lock
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the note
  [lo-p-markov-union-506.md](lo-p-markov-union-506.md), the verifier
  [verify_506_lo_p_markov_union.py](verify_506_lo_p_markov_union.py), and the
  prior audit [lo-p-markov-union-506-review.md](lo-p-markov-union-506-review.md).
- Confirmed the cited Lean endpoints exist on `origin/optimal-noisy`:
  `AssemblyP1.LikelihoodRatioMarkov.lr_markov` / `lr_markov_pi`
  (`AssemblyP1/LikelihoodRatioMarkov.lean`) and
  `AssemblyP1.LengthOrderedErrorBound.error_le_sum`
  (`AssemblyP1/LengthOrderedErrorBound.lean`).
- Reran the verifier: `python3 -I docs/research/verify_506_lo_p_markov_union.py`
  -> `OK: 1673 checks passed` (exit 0); `python3 -I ... --mutate` -> exit 1,
  `FAIL: 281 check(s) failed:` covering all seven blocks `[A]`-`[G]`.
- Ran `python3 scripts/check-research-docs.py` (passes).

## Findings

### F1. Commit claim is false / misleading (FAIL)

Commit 951df6b8 is titled "M3: Lean LO-P Markov + union bound combined into
finite read spaces theorem (#506 M3 support)". Its actual diff adds only
`PACKET-506-s51-leanm3unit-20261226-ledger.md` (26 lines). No `.lean` file is
changed. No finite-read-spaces LO-P theorem is present in Lean on the target
branch beyond the pre-existing generic pieces
`LikelihoodRatioMarkov.lean` (`lr_markov`, `lr_markov_pi`) and
`LengthOrderedErrorBound.lean` (`error_le_sum`), which were already on
`origin/optimal-noisy`. The ledger itself states "The finite instantiation as a
kernel-checked Lean theorem is future work..." which contradicts the commit
title's claim that the theorem was combined/formalized.

### F2. Target branch is not the source of the audited note/verifier (context)

The note and verifier named by the packet are already on `origin/optimal-noisy`
(commits `3b39f7ec`, `91e592c1`) and were audited by
`lo-p-markov-union-506-review.md` (PASS with repairs R-MU-1..R-MU-4). The target
branch 951df6b8 does not modify them. Therefore this packet adds no new
mathematical content over the already-audited optimal-noisy state.

### F3. Not merge-clean vs `origin/optimal-noisy` (FAIL for merge-clean check)

`git merge-base origin/optimal-noisy 951df6b8` is `0ce10c34` (behind current
`origin/optimal-noisy` tip `4aa09e1d`). `git diff --name-status
origin/optimal-noisy...951df6b8` shows only two added ledger files:
`PACKET-506-s51-leanm3unit-20261226-ledger.md` and
`PACKET-506-s51-twoblockscores-20261226-ledger.md`. The branch is stale/diverged
and is not a clean tip on current `origin/optimal-noisy`.

### F4. Note/verifier statements are precise and scoped (PASS, inherited)

The existing `lo-p-markov-union-506.md` distinguishes proved/numerical/future
work: Theorem LO-P finite is marked "[proved] at note level from the cited
audited lemmas"; constant checks are "[numerical]"; kernel-checked finite
instantiation is explicitly future work. It makes no milestone-2/3 completion
claim and no `O(nL)` claim beyond cited Theorem LO-P. The scope lock is stated.
This is consistent with the prior audit.

### F5. Verifier passes; mutate fails (PASS)

`python3 -I docs/research/verify_506_lo_p_markov_union.py`:
`OK: 1673 checks passed` (exit 0).
`python3 -I docs/research/verify_506_lo_p_markov_union.py --mutate`: exit 1,
`FAIL: 281 check(s) failed` with failures in all seven blocks `[A]`-`[G]`
(including deterministic `[A]` case, union-bound `[B]`, constants `[C]`-`[G]`).

### F6. No new Lean axioms/sorry/admit claims (PASS, vacuous)

The target branch touches no Lean source files. The cited Lean endpoints on
`origin/optimal-noisy` (`lr_markov`, `lr_markov_pi`, `error_le_sum`) contain no
`axiom`/`sorry`/`admit` claims inspected by this audit; the packet makes no new
such claim.

### F7. Ledger metadata is non-verifiable (minor)

The target ledger ends with "Branch/commit: `research/506-s51-leanm3unit-20261226` @ `(this commit)`. Signed, pushed to origin, verified via ls-remote." The commit hash is a placeholder and the ledger is self-referential. This is minor compared to F1 but should be repaired if the packet is reworked.

## Required repairs before any integration claim

1. Do not claim a "Lean ... theorem" was combined/formalized unless a Lean file
   actually contains that combined theorem and `lake build`/kernel checks
   support it; retitle/re-scope the commit/ledger to what was actually done.
2. Do not present pre-existing already-audited note/verifier work as the new
   contribution of this packet; cite the existing note/review instead.
3. Rebase/recreate on current `origin/optimal-noisy` if a ledger-only packet is
   still needed, and record the real commit hash.
4. Keep the "kernel-checked finite instantiation" as future work unless and
   until it is actually formalized.

## Evidence

- Target commit: `951df6b87ea680745c6f163ad23f887b45496af4` (name-only: only
  `PACKET-506-s51-leanm3unit-20261226-ledger.md`).
- Merge-base with `origin/optimal-noisy`: `0ce10c34cec056e2505bf1082a6f2a8e5e541f37`.
- `git diff --name-status origin/optimal-noisy...951df6b8`:
  `A PACKET-506-s51-leanm3unit-20261226-ledger.md`,
  `A PACKET-506-s51-twoblockscores-20261226-ledger.md`.
- Verifier: `python3 -I docs/research/verify_506_lo_p_markov_union.py` ->
  `OK: 1673 checks passed`.
- Mutate: `python3 -I docs/research/verify_506_lo_p_markov_union.py --mutate`
  -> exit 1, `FAIL: 281 check(s) failed` (all blocks `[A]`-`[G]`).
- Prior audit: [lo-p-markov-union-506-review.md](lo-p-markov-union-506-review.md)
  (PASS with repairs R-MU-1..R-MU-4).
- `python3 scripts/check-research-docs.py` passes.

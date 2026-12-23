# Independent Lean review of q65: the `3 <= u` re-thread through `RAM40`, `RAM45`-`RAM52` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Independent review of the q65 packet on branch
`origin/research/506-s50-leanq65-20261223` at `deba1986`, audited on this
branch `research/506-s50-leanq65chk-20261223`, which merges
`origin/optimal-noisy` (`8d000a9e`, then `b19e4b6b`; merge commits
`7727136b` and `0ae9bc29`) into that target.  Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).  I did not
write the target; every claim below is checked from the source.

E43 stays **OPEN**.  No milestone completion, `(GUARD)`, Theorem SG/SP or
general lower bound is claimed or reviewed here.  Exactly `epsilon = 1/20`
is in scope; the new links are chain links of the existing 1/20 guard and
introduce no other noise rate.

Audited artifacts: [Noisy5BLGuardVUMChain40.lean](../../AssemblyP1/Noisy5BLGuardVUMChain40.lean),
[Noisy5BLGuardVUMChain45.lean](../../AssemblyP1/Noisy5BLGuardVUMChain45.lean),
[Noisy5BLGuardVUMChain49.lean](../../AssemblyP1/Noisy5BLGuardVUMChain49.lean),
[Noisy5BLGuardVUMChain50.lean](../../AssemblyP1/Noisy5BLGuardVUMChain50.lean),
[Noisy5BLGuardVUMChain51.lean](../../AssemblyP1/Noisy5BLGuardVUMChain51.lean),
[Noisy5BLGuardVUMChain52.lean](../../AssemblyP1/Noisy5BLGuardVUMChain52.lean),
the registration in [AssemblyP1.lean](../../AssemblyP1.lean), the q65 note
[lean-506-guard-q65-506.md](lean-506-guard-q65-506.md), the q65 verifier
[verify_506_guard_q65.py](verify_506_guard_q65.py) and the E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md).  Predecessor context:
[lean-506-guard-q63-506.md](lean-506-guard-q63-506.md),
[lean-506-guard-q63-review-506.md](lean-506-guard-q63-review-506.md)
(R-Q63-1..3), [lean-506-guard-q64-506.md](lean-506-guard-q64-506.md) and
[lean-506-guard-q64-review-506.md](lean-506-guard-q64-review-506.md)
(R-Q64-1..4, merged on `origin/optimal-noisy` at `b19e4b6b` after this
packet's base).

## Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | New modules/registrations/statements/axioms | **PASS** |
| 2 | `3 <= u` re-threading and remaining `6 <= u` site list | **PASS** |
| 3 | Build evidence | **PASS** |
| 4 | Note/gap-map/verifier | **PASS with repairs** (R-Q65-1..4) |
| 5 | Scope/hygiene | **PASS** |

## 1. New modules, registrations, statements, axioms -- PASS

The packet adds six modules and exactly **16** theorems, and nothing else:

* [Noisy5BLGuardVUMChain40.lean](../../AssemblyP1/Noisy5BLGuardVUMChain40.lean) (132 lines):
  `e43_letter_total_runsW_any`, `e43_letter_total_boundW_any`;
* [Noisy5BLGuardVUMChain45.lean](../../AssemblyP1/Noisy5BLGuardVUMChain45.lean) (347 lines):
  `e43_global_runsW_any`;
* [Noisy5BLGuardVUMChain49.lean](../../AssemblyP1/Noisy5BLGuardVUMChain49.lean) (91 lines):
  `e43_global_runsW_small_any`;
* [Noisy5BLGuardVUMChain50.lean](../../AssemblyP1/Noisy5BLGuardVUMChain50.lean) (393 lines):
  `e43_global_runsW1_any`, `e43_global_runsW_small1_any`;
* [Noisy5BLGuardVUMChain51.lean](../../AssemblyP1/Noisy5BLGuardVUMChain51.lean) (114 lines):
  `e43_global_runsW_cond_any`, `e43_global_runsW_of_fit_any`,
  `e43_global_runsW_small97_any`, `e43_global_runsW_gate135_any`;
* [Noisy5BLGuardVUMChain52.lean](../../AssemblyP1/Noisy5BLGuardVUMChain52.lean) (559 lines):
  `lGuard_runs_big_any`, `bigCode_runsW52_any`, `e43_runsW52_any`,
  `e43_global_runsW52_any`, `e43_global_runsW52_of_setup_any`,
  `e43_global_runsW_all_any`.

Registration: the Lean commit `2748b3b8` adds 22 lines to
`AssemblyP1.lean` (the six imports and the sixteen `#print axioms` lines)
and removes none; `git show --numstat` is `22 0 AssemblyP1.lean`.  The
modules define no `def`/`instance`/`structure`/`abbrev`, carry only
`set_option autoImplicit false`, and the import lists are exactly the
pinned ones (each new module imports its original plus the earlier
`_any` links).

**Statements.**  I extracted every declaration from the six modules and
from the six originals and compared them token by token.  Fifteen of the
sixteen new statements are *character-identical* to the original statement
after deleting the single binder `(hu6 : 6 ≤ u)`; the names, every other
hypothesis, the `Runs` code, the cost bound and the output register are
unchanged.  The sixteenth is `lGuard_runs_big_any`: `RAM52`'s
`lGuard_runs_big` had *only* `(hu6 : 6 ≤ u)` and no `hu3`, so the new
statement replaces that binder by `(hu3 : 3 ≤ u)`; since `6 <= u` implies
`3 <= u`, this is a strengthening, not a weakening.  In
`bigCode_runsW52_any` the original already had `hu3`; its `hu6` was used
only for the `lGuard_runs_big` call, and the new proof passes `hu3` there.

**Axioms.**  In the root build below, the printed `#print axioms` lines for
all sixteen theorems report exactly
`[propext, Classical.choice, Quot.sound]`, nothing else.

## 2. The mathematical re-threading and the remaining site list -- PASS

**Proof bodies.**  For each of the sixteen pairs I compared the full proof
body of the `_any` theorem with the original.  The token diff of every one
of them consists only of

* the replacement of the one chain link that consumed `hu6` by its `_any`
  version (`e43_after_pre_runs_any`, `e43_global_runsW_any`,
  `e43_global_runsW1_any`, `e43_global_runsW_cond_any`,
  `e43_global_runsW_of_fit_any`, `smallCode_runsW_any`, `bigCode_runsW52_any`,
  `e43_runsW52_any`, `e43_global_runsW52_of_setup_any`,
  `e43_global_runsW_small97_any`, `bndGuard_runsW_any`, ...), and
* the deletion of the `hu6` variable (or its replacement by `hu3` in
  `lGuard_runs_big_any`, and at the `lGuard_runs_big` call in
  `bigCode_runsW52_any`).

`e43_runsW52_any` additionally drops the wrapper
`set_option maxHeartbeats 1000000 in set_option maxRecDepth 4000 in`; the
proof compiles at the default limits (build below), so this is not a
statement change.

**Consumed links.**  The three predecessor `_any` links used here are the
same kind of re-thread of their originals:
`VUMChain35.e43_after_pre_runs_any` = `RAM35.e43_after_pre_runs` minus
`hu6`, `VUMChain34.smallCode_runsW_any` = `RAM34.smallCode_runsW` minus
`hu6`, and `VUMChain33.bndGuard_runsW_any` = `RAM33.bndGuard_runsW` with
`hu : 6 <= u` replaced by `hu : 3 <= u`.

**No gate-monotonicity misuse.**  The gate is *antitone* in the exponent, so
one may not derive `gate L u n` from a gate at a smaller exponent.  The q65
proofs introduce no gate reasoning at all: the only gate lemmas they use
are `uWordFits_of_gate` and `uStatFits_of_gate`, whose own hypothesis is
exactly `3 <= u` (`AssemblyP1/Noisy5BLGuardRAM.lean`), plus the
pre-existing `gateSmall_at_u34_of_gate`, which has no hypothesis on `u`.
No new step derives a gate fact at a larger exponent from a smaller one.
The one place where `hu6` fed these lemmas is `bigCode_runsW52_any`, and
there `hu3` is exactly what they need.

**Global link check.**  I collected all 63 declarations that still carry a
`6 <= u` binder and searched the comment-stripped proof bodies of the six
new modules for whole-identifier mentions of them: none occurs.  So no new
theorem silently calls an original that still needs `6 <= u`, not only the
per-module links the packet verifier lists.

**Remaining site list.**  The raw census of `6 <= u` over `AssemblyP1/` is
67 textual occurrences in 24 modules (the six new modules have none), which
I reproduced independently.  The six occurrences in `RAM23` (2), `Layout`
(2) and `SampleSize` (2) are the ones I list below; every other occurrence
sits in a declaration that has an `_any` version somewhere:
the four declarations with no `_any` version at all are
`RAM23.gateSmall_facts_at_u34`, `Layout.e43_global_runsW_all_layout`,
`Layout.e43_global_runsW_all_from_sample` and `SampleSize.e43_guardSample`;
`RAM23.vumFits_at_u34_of_gateSmall` is covered only by the non-chain
Capstone diagnostic `vumFits_at_u34_of_gateSmall_any` (q60), and
`SampleSize`'s second occurrence is a proof-local `have hu6`.  So "6 in 3
modules" is a raw occurrence count, which is what the note now says
(R-Q65-4).  E43 stays OPEN: `B > L` feasible-`N` existence and the
sample-size choice are still open, and the originals are not replaced.

## 3. Build evidence -- PASS

Built in this worktree (`/mnt/slow-drive/.../leanq65chk`) with the `.lake`
config copied and `packages` symlinked read-only from the neighbouring
`leanq65` worktree, single-threaded, in the foreground.  Free memory was
checked first: 62 Gi total, 3-9 Gi free, 24-30 Gi available; no build was
OOM-killed or SIGKILLed.  I deleted the six modules' and the root's oleans
first so that the build really recompiles from source.

* `LEAN_NUM_THREADS=1 LAKE_JOBS=1 lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain40`:
  `Build completed successfully (9452 jobs)` (the printed job line reports
  109 s for the module; the first invocation took 20m56s wall because Lake
  recomputed the trace hashes of the shared 9 GB cache).
* `LEAN_NUM_THREADS=1 LAKE_JOBS=1 lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain45 AssemblyP1.Noisy5BLGuardVUMChain49 AssemblyP1.Noisy5BLGuardVUMChain50 AssemblyP1.Noisy5BLGuardVUMChain51 AssemblyP1.Noisy5BLGuardVUMChain52`:
  all five `✔ Built` (3.5 s, 4.9 s, 6.0 s, 4.3 s, 5.9 s),
  `Build completed successfully (9456 jobs)`.
* `LEAN_NUM_THREADS=1 LAKE_JOBS=1 lake build AssemblyP1` (the root, with
  the registration): `Build completed successfully (10127 jobs)` in 2m04s,
  no warning printed, and the sixteen `#print axioms` lines report only
  `[propext, Classical.choice, Quot.sound]`.

## 4. Note, gap map and verifier -- PASS with repairs

The packet verifier [verify_506_guard_q65.py](verify_506_guard_q65.py) runs
`OK: 261 checks, 31 mutations rejected` (0.7 s, standard library only).  It
pins each new statement exactly, the import lists, the absence of
`sorry/admit/axiom/...`, the `6 <= u` census, the E43 single-field schema
and STATUS, the registration lines and the note strings, and its 31
mutations are all rejected.  The gap-map verifier prints
`OK: 1710 gap-map checks passed` and `scripts/check-research-docs.py`
prints `research documentation integrity checks passed`.

The note's claims match the code: the 16 theorems and their costs
(`800008`, `800271`, `803542`, `803843`, `400000`, `800000` times
`n L + 1`), the §1-§6 per-module descriptions, the "5 <= h" style statement
data, the 67/24 census and the six remaining occurrences.  The E43 entry is
`LABEL: OPEN`, its NOTE cites the q65 note §7, its STATUS is the note's
STATUS and says E43 stays OPEN; no milestone, guard, SG/SP or lower-bound
claim is made.

Repairs made on this branch (dated):

* **R-Q65-1 (2026-12-23).** `verify_506_guard_q65.py` pinned the E43
  `AUDIT`/`AUDIT-STATUS` to the q63 review.  After merging
  `origin/optimal-noisy` (`b19e4b6b`) the last merged review is the q64
  review, so the pin was stale and the verifier failed on the merged tree.
  Repaired by pinning `lean-506-guard-q64-review-506.md` and its
  `PASS with repairs R-Q64-1..4, E43 stays OPEN`; the E43 entry keeps the
  q64 AUDIT and the q65 NOTE/STATUS, and stays `LABEL: OPEN`.
* **R-Q65-2 (2026-12-23).** The note called q64 "no review is merged" and
  q63's review "the last merged independent review".  Both are superseded
  by the merge of the q64 review at `b19e4b6b`; the note now records that
  merge instead.
* **R-Q65-3 (2026-12-23).** The note says every q65 statement was
  "compared exactly with" the original module, but
  `verify_506_guard_q65.py` pins the new statements as literals and never
  reads the originals.  The note now says that this comparison is encoded in
  the audit verifier [verify_506_guard_q65_review.py](verify_506_guard_q65_review.py),
  which does parse the originals.
* **R-Q65-4 (2026-12-23).** The STATUS said "the sites without an `_any`
  counterpart are 6 in 3 modules".  One of the six, `RAM23`'s
  `vumFits_at_u34_of_gateSmall`, does have an `_any` version (the non-chain
  Capstone diagnostic), and `SampleSize`'s second occurrence is a `have`.
  Reworded to "the sites not re-threaded to `3 <= u` are 6 in 3 modules",
  with the two qualifications recorded in §7; the count is a raw occurrence
  count and E43 stays OPEN.

No `AUDIT-STATUS` was added to E43: the entry schema has exactly one
`AUDIT`/`AUDIT-STATUS` pair (enforced by the packet verifier), the q64
review is the last merged one, and this review is not merged into
`optimal-noisy`, so replacing the q64 quote would drop an accepted record
while adding a second field would break the schema.

My own audit verifier
[verify_506_guard_q65_review.py](verify_506_guard_q65_review.py) (my own
code, stdlib only, no shared code with the packet verifier) prints
`OK: 1362 checks, 7 mutations rejected` (2.9 s, 22 MB peak RSS): it pins the
statement-vs-original equality, the predecessor links, the global
no-`6 <= u`-link check, the census and uncovered declarations, the
registration, the E43 entry and the note/status text, and rejects its own
mutation suite.

## 5. Scope and hygiene -- PASS

Exactly `epsilon = 1/20` appears in the six module docstrings and the note;
no other noise rate is considered (`delta <= 1/8` is the scope's delta, not
a noise rate).  There is no new `axiom`, `sorry`, `admit`, `native_decide`,
`implemented_by`, `unsafe`, `opaque` or `extern` in the new modules or the
registration, and no manuscript, README or `MainResults` change: the two
q65 commits touch only `AssemblyP1.lean`, the six new modules, the q65
note, the E43 gap-map lines and the q65 verifier.  E43 stays OPEN.

## Ledger

- **Question.** Can the next original `6 <= u` binders of the guard chain
  (`RAM40`, `RAM45`, `RAM49`-`RAM52`) be re-threaded at `3 <= u` without the
  `6 <= u` hypothesis, following the q64 `RAM29`-`RAM37` work, and are the
  resulting theorem, note, gap-map and verifier claims correct?
- **Result.** Yes: 16 `_any` theorems in
  `Noisy5BLGuardVUMChain40/45/49/50/51/52`, each exactly the original
  statement minus the `hu6` binder (or `hu6` replaced by `hu3` for
  `lGuard_runs_big`), all registered, the root `AssemblyP1` builds, and all
  sixteen report only the three standard axioms.  E43 stays OPEN.
  Four documentation repairs (R-Q65-1..4) were needed.
- **Epistemic class.** Kernel-checked Lean theorems for all 16 statements;
  the statement-vs-original equality, the link and census checks and the
  mutation suites are finite verifier evidence, not proofs; the remaining
  site list and the E43 status are research assessments from the source
  census.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 2` and
  `n >= 1` in the guard statements; the originals still carry `6 <= u` and
  are not replaced; the base is `origin/optimal-noisy` (now `b19e4b6b`).
- **Evidence.** The six modules, the registration `2748b3b8`, the note and
  verifier `6b62deda`, the E43 entry,
  [verify_506_guard_q65_review.py](verify_506_guard_q65_review.py), and the
  builds in Section 3.
- **Failed approaches.** None needed on the target's re-threading; the
  standing q61 failure (reproving `VumFits` at a small exponent from the
  exponent-3 bundle by gate monotonicity) is not repeated and is not used
  here.  On this audit, resolving the E43 merge conflict by keeping the q63
  AUDIT was rejected because it would revert the accepted q64 review
  record.
- **Recommended next packet.** Re-thread `Layout` and `SampleSize` at
  `3 <= u` (now that `e43_global_runsW_all_any` exists), then extend
  `e43_guardSampleSize_general` to `delta = 1/8`; or prove the `B > L`
  feasible-`N` existence.
- **Branch and commit.** `research/506-s50-leanq65chk-20261223`, based on
  `origin/research/506-s50-leanq65-20261223` (`deba1986`) and merged with
  `origin/optimal-noisy` (`8d000a9e`, merge `7727136b`; `b19e4b6b`, merge
  `0ae9bc29`); the repairs are `300b8ac3` (R-Q65-1..2) and `f3a715b8`
  (R-Q65-3..4), and this review with its verifier is in the tip commit.
  `git merge-tree --write-tree origin/optimal-noisy HEAD` is clean.

Overall for merge into `optimal-noisy`: **PASS with repairs R-Q65-1..4, E43 stays OPEN**

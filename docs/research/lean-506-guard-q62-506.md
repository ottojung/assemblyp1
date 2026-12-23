# The `3 <= u` re-thread through `RAM18`/`RAM22`/`RAM24` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean modules
`AssemblyP1/Noisy5BLGuardVUMChain18.lean`,
`AssemblyP1/Noisy5BLGuardVUMChain22.lean` and
`AssemblyP1/Noisy5BLGuardVUMChain24.lean`. This packet re-threads `3 <= u`
through the next `RAM18`/`RAM22`/`RAM24` chain links: the four `(S)`-chain
theorems of `RAM18` (`sUMYes_runsW`, `sConj_runsW`, `sUMYes_runs`,
`sConj_runs`) and the `RAM22`/`RAM24` guard links (`sBranch_runs`,
`lGuard_runs`, `sBranch_runsW`, `lGuard_runsW`) are proved at `3 <= u`
without the `6 <= u` hypothesis. The eight theorems are registered in
`AssemblyP1.lean` and the root `AssemblyP1` builds; E43 stays OPEN.**

Session 62, 2026-12-23, branch `research/506-s50-leanq62-20261223`, based on
`origin/optimal-noisy` (`67c9700a`). Exactly `epsilon = 1/20`; no other
noise rate is considered. No milestone completion, `(GUARD)`, Theorem SG/SP
or general lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 3: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output). This note changes no goal and
proves no general lower bound.

Predecessors: the q61 note
[lean-506-guard-q61-506.md](lean-506-guard-q61-506.md) and its review
[lean-506-guard-q61-review-506.md](lean-506-guard-q61-review-506.md) (PASS
with repairs R-Q61-1..3; E43 stays OPEN), which recommended re-threading
`RAM22`/`RAM24` at `3 <= u` (they consume `bndGuard_runs_any` and
`sConj_runs`). The consumed links are in
[Noisy5BLGuardRAM18.lean](../../AssemblyP1/Noisy5BLGuardRAM18.lean),
[Noisy5BLGuardRAM21.lean](../../AssemblyP1/Noisy5BLGuardRAM21.lean),
[Noisy5BLGuardRAM22.lean](../../AssemblyP1/Noisy5BLGuardRAM22.lean) and
[Noisy5BLGuardRAM24.lean](../../AssemblyP1/Noisy5BLGuardRAM24.lean); the
`3 <= u` small-stage and `RAM21` links used are
`Noisy5BLGuardVUM.umSmallStage_runs_any` and
`Noisy5BLGuardVUMChain21.bndGuard_runs_any`.

Companion finite verifier: [verify_506_guard_q62.py](verify_506_guard_q62.py)
(standard library only; no randomness; it parses the declarations of the
three new modules and compares every statement exactly, pins the E43 entry
and the note, and runs a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Re-thread `RAM22`/`RAM24` at `3 <= u` | **Done.** `Noisy5BLGuardVUMChain22` proves `sBranch_runs_any` and `lGuard_runs_any` at `3 <= u` (consuming `sConj_runs_any` and `bndGuard_runs_any`); `Noisy5BLGuardVUMChain24` proves `sBranch_runsW_any` and `lGuard_runsW_any` at `3 <= u` (consuming `sConj_runsW_any` and `bndGuard_runs_any`). |
| (2) Prove the corresponding chain-link theorems at `3 <= u` without `6 <= u` | **Done.** The needed `RAM18` links are also re-threaded: `sUMYes_runsW_any`, `sConj_runsW_any`, `sUMYes_runs_any`, `sConj_runs_any` at `3 <= u` in `Noisy5BLGuardVUMChain18`. |
| (3) Register in AssemblyP1.lean and keep root build green | **Done.** All eight theorems are registered in `AssemblyP1.lean` and `lake build AssemblyP1` succeeds. |
| (4) Exact obstruction / what remains | The original `RAM18`/`RAM22`/`RAM24` theorems still declare `6 <= u` (the `_any` versions are added alongside them). The chain above `RAM24` still declares `6 <= u` at its original binder sites. E43 stays OPEN. |

The eight theorems are registered in `AssemblyP1.lean` (Section 4) and the
root `AssemblyP1` builds. They strengthen the runtime chain; they are not a
new capstone for E43, which stays OPEN.

## 1. The `RAM18` `(S)`-chain links at `3 <= u`

`Noisy5BLGuardRAM18`'s `sUMYes_runsW` takes `(hu6 : 6 <= u)` and uses it
only to call `umSmallStage_runs` (`Noisy5BLGuardRAM11`, binder `6 <= u`).
The `(S)` linear-test side already takes `3 <= u` (`supLinOK_runsW`) and the
gate side is exponent-free. `sUMYes_runsW_any` is the same proof with
`hu : 3 <= u` and `umSmallStage_runs_any` (`Noisy5BLGuardVUM`); `sConj_runsW_any`
is the same proof with `hu : 3 <= u` and `sUMYes_runsW_any`. The strong-gate
wrappers `sUMYes_runs_any`/`sConj_runs_any` use `GateFacts.of_gate`, which
already takes `3 <= u`.

| theorem | cost | statement |
|---|---|---|
| `sUMYes_runsW_any` | `L (974 n + 7222) + 560` | same as `sUMYes_runsW` |
| `sConj_runsW_any` | `L (974 n + 7222) + 669` | same as `sConj_runsW` |
| `sUMYes_runs_any` | `L (974 n + 7222) + 560` | same as `sUMYes_runs` |
| `sConj_runs_any` | `L (974 n + 7222) + 669` | same as `sConj_runs` |

## 2. Re-threading `3 <= u`: `RAM22` and `RAM24`

* `sBranch_runs_any` (`3 <= u`): `sBranch_runs` uses `hu6` only for
  `sConj_runs` at the bumped exponent `u + 34`; the bump/gate/width
  arguments are unchanged. Bound `200000 * (n * L + 1)`.
* `lGuard_runs_any` (`3 <= u`): `lGuard_runs` uses `hu6` only at
  `sBranch_runs_any` and `bndGuard_runs_any`. Bound `400000 * (n * L + 1)`.
* `sBranch_runsW_any` (`3 <= u`): `sBranch_runsW` uses `hu6` for
  `vumFits_at_u34_of_gateSmall` and `sConj_runsW`; the width fit is replaced
  by `vumFits_at_u34_of_gateSmall_any` (`Noisy5BLGuardCapstone`, no `u`
  bound), and the chain call uses `sConj_runsW_any`. Bound
  `200000 * (n * L + 1)`.
* `lGuard_runsW_any` (`3 <= u`): `lGuard_runsW` uses `hu6` only at
  `sBranch_runsW_any` and `bndGuard_runs_any`. Bound `400000 * (n * L + 1)`.

All four keep the original statements, bounds and output bits.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output. After this packet
the `RAM18` `(S)` links and the `RAM22`/`RAM24` guard links are available at
`3 <= u` (as `_any` theorems). The full re-thread is not done: the original
`RAM18`/`RAM22`/`RAM24` theorems and the chain above `RAM24` still declare
`6 <= u` at the sites listed below. `B > L` feasible-`N` existence is not
proved, and `n >= 2^205 sampleSize L delta` is still an algorithm-design
hypothesis.

STATUS: <<E43 stays OPEN. q62 re-threads RAM18/RAM22/RAM24 at 3 <= u: Noisy5BLGuardVUMChain18 proves sUMYes_runsW_any, sConj_runsW_any, sUMYes_runs_any and sConj_runs_any at 3 <= u (same costs L (974 n + 7222) + 560/669), consuming umSmallStage_runs_any; Noisy5BLGuardVUMChain22 proves sBranch_runs_any and lGuard_runs_any at 3 <= u (costs 200000 (n L + 1), 400000 (n L + 1)), consuming sConj_runs_any and bndGuard_runs_any; Noisy5BLGuardVUMChain24 proves sBranch_runsW_any and lGuard_runsW_any at 3 <= u (same costs), consuming sConj_runsW_any, bndGuard_runs_any and vumFits_at_u34_of_gateSmall_any. The eight theorems are registered in AssemblyP1.lean and the root AssemblyP1 builds. Still open: the chain above RAM21 declares 6 <= u at 59 binder sites in 19 modules (RAM18, RAM22, RAM24, RAM25, RAM26, RAM29, RAM31, RAM33, RAM34, RAM35, RAM37, RAM40, RAM45, RAM49, RAM50, RAM51, RAM52, Layout, SampleSize; RAM23's two are width diagnostics at u + 34) in the original theorems (the new _any versions cover RAM18/RAM22/RAM24 but do not replace the originals), the existence of a feasible N for B > L (milestone 2), and the sample-size choice n >= 2^205 sampleSize L delta.>>

## 4. Environment and checks

The `.lake` was copied from
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check` (config
copied, `packages` symlinked read-only, `build` hardlink-copied) so existing
oleans were reused without modifying that directory. Builds are
single-threaded (`LEAN_NUM_THREADS=1 LAKE_JOBS=1`), in the foreground, with
free memory checked before each build.

* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain18`: clean
  (9391 jobs). `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain22`:
  clean (9398 jobs). `lake env lean -DwarningAsError=true` on
  `Noisy5BLGuardVUMChain24` produced no output (clean); `lake build
  AssemblyP1.Noisy5BLGuardVUMChain24` completed (9445 jobs, only the
  pre-existing `Noisy5BLGuardRAM43` unused-variable warning).
* `#print axioms` of all eight new theorems
  (`sUMYes_runsW_any`, `sConj_runsW_any`, `sUMYes_runs_any`,
  `sConj_runs_any`, `sBranch_runs_any`, `lGuard_runs_any`,
  `sBranch_runsW_any`, `lGuard_runsW_any`) reports exactly
  `[propext, Classical.choice, Quot.sound]`.
* `lake build AssemblyP1` (the root, with the registration) completes:
  `Build completed successfully (10113 jobs)`. The registration lines print
  only `[propext, Classical.choice, Quot.sound]`.
* `python3 docs/research/verify_506_guard_q62.py` prints
  `OK: ... checks, ... mutations rejected`;
  `python3 docs/research/verify_506_m2_gap_map.py` prints
  `OK: ... gap-map checks passed` and
  `python3 scripts/check-research-docs.py` prints
  `research documentation integrity checks passed`.

## Ledger

- **Question.** Can `RAM22`/`RAM24` be re-threaded at `3 <= u` (consuming
  `bndGuard_runs_any` and `sConj_runs`) without the `6 <= u` hypothesis?
- **Result.** Yes. `Noisy5BLGuardVUMChain18` re-threads the four `RAM18`
  `(S)`-chain links at `3 <= u` (consuming `umSmallStage_runs_any`);
  `Noisy5BLGuardVUMChain22` re-threads `sBranch_runs`/`lGuard_runs` at
  `3 <= u` (consuming `sConj_runs_any` and `bndGuard_runs_any`);
  `Noisy5BLGuardVUMChain24` re-threads `sBranch_runsW`/`lGuard_runsW` at
  `3 <= u` (consuming `sConj_runsW_any`, `bndGuard_runs_any` and
  `vumFits_at_u34_of_gateSmall_any`). All eight are registered in
  `AssemblyP1.lean` and the root builds. E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean theorems for all eight statements
  (axioms `[propext, Classical.choice, Quot.sound]`); the finite verifier is
  evidence for the statement pins, not a proof; the E43 status and the
  remaining-site list are research assessments from the source.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 2` and
  `n >= 1` throughout the guard statements; the chain above `RAM24` still
  carries `6 <= u` in the original theorems.
- **Evidence.** [Noisy5BLGuardVUMChain18.lean](../../AssemblyP1/Noisy5BLGuardVUMChain18.lean),
  [Noisy5BLGuardVUMChain22.lean](../../AssemblyP1/Noisy5BLGuardVUMChain22.lean),
  [Noisy5BLGuardVUMChain24.lean](../../AssemblyP1/Noisy5BLGuardVUMChain24.lean),
  [verify_506_guard_q62.py](verify_506_guard_q62.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43.
- **Failed approaches.** None needed: the `RAM22`/`RAM24` binders were used
  only to feed `sConj_runs`/`sConj_runsW` and `bndGuard_runs`, and the
  `RAM18` binder only to feed `umSmallStage_runs`; all have `3 <= u` `_any`
  versions (`umSmallStage_runs_any`, `bndGuard_runs_any`) or were re-proved
  here. `vumFits_at_u34_of_gateSmall` needed `6 <= u` but the existing
  `vumFits_at_u34_of_gateSmall_any` (Capstone) removes that dependency.
- **Recommended next packet.** Re-thread `RAM25`/`RAM26` at `3 <= u` (they
  consume `lGuard_runs`/`lGuard_runsW` or the same guard links), then
  `RAM29`-`RAM37`, then `RAM45`-`RAM52`, `Layout` and `SampleSize`, and
  finally extend `e43_guardSampleSize_general` to `delta = 1/8`; or prove
  the `B > L` feasible-`N` existence.
- **Branch and commit.** `research/506-s50-leanq62-20261223`, based on
  `origin/optimal-noisy` (`67c9700a`).

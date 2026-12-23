# The `3 <= u` re-thread through `RAM25`/`RAM26` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean modules
`AssemblyP1/Noisy5BLGuardVUMChain25.lean` and
`AssemblyP1/Noisy5BLGuardVUMChain26.lean`. This packet re-threads the next
`RAM25`/`RAM26` links at `3 <= u`: `bndGuard_runsHigh_any` and
`lGuard_runsWHigh_any` (the scratch-below `(BND)` guard and the `L`-conditional
guard on the `GuardIn20High` bundle) are proved at `3 <= u` without the
`6 <= u` hypothesis, and `bigCode_runs_any` is `bigCode_runs` with the
`6 <= u` binder dropped. The three theorems are registered in
`AssemblyP1.lean` and the root `AssemblyP1` builds; E43 stays OPEN.**

Session 63, 2026-12-23, branch `research/506-s50-leanq63-20261223`, based on
`origin/optimal-noisy` (`b806957d`). Exactly `epsilon = 1/20`; no other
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

Predecessors: the q62 note
[lean-506-guard-q62-506.md](lean-506-guard-q62-506.md) and its review
[lean-506-guard-q62-review-506.md](lean-506-guard-q62-review-506.md) (PASS
with repairs R-Q62-1; E43 stays OPEN), which recommended re-threading
`RAM25`/`RAM26` at `3 <= u`. The consumed links are
`Noisy5BLGuardVUMChain21.tail_runs_any`,
`Noisy5BLGuardVUMChain24.sBranch_runsW_any` and
`Noisy5BLGuardVUMChain24.lGuard_runsW_any`; the originals of the two
re-proved `RAM25` links and of `RAM26`'s `bigCode_runs` live in
[Noisy5BLGuardRAM25.lean](../../AssemblyP1/Noisy5BLGuardRAM25.lean) and
[Noisy5BLGuardRAM26.lean](../../AssemblyP1/Noisy5BLGuardRAM26.lean) (the
consumed links' originals are `tail_runs` in `RAM21` and `sBranch_runsW` /
`lGuard_runsW` in `RAM24`).

Companion finite verifier: [verify_506_guard_q63.py](verify_506_guard_q63.py)
(standard library only; no randomness; it parses the declarations of the two
new modules and compares every statement exactly, pins the E43 entry and the
note, and runs a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Re-thread `RAM25`/`RAM26` at `3 <= u` | **Done.** `Noisy5BLGuardVUMChain25` proves `bndGuard_runsHigh_any` and `lGuard_runsWHigh_any` at `3 <= u` (consuming `tail_runs_any`, `sBranch_runsW_any` and the new `bndGuard_runsHigh_any`); `Noisy5BLGuardVUMChain26` proves `bigCode_runs_any` with the `6 <= u` binder dropped (consuming `lGuard_runsW_any`; the remaining `3 <= u` binder feeds `uWordFits_of_gate` and `uStatFits_of_gate`). |
| (2) Prove the corresponding chain-link theorems at `3 <= u` without `6 <= u` | **Done.** All three theorems carry no `6 <= u` hypothesis; `bigCode_runs_any` keeps only `hu3 : 3 <= u`, which was already the binder of the `(U')` width/statistics fits. |
| (3) Register in AssemblyP1.lean and keep root build green | **Done.** All three theorems are registered in `AssemblyP1.lean` and `lake build AssemblyP1` succeeds. |
| (4) Exact obstruction / what remains | The original `RAM25`/`RAM26` theorems still declare `6 <= u` (the `_any` versions are added alongside them). The remaining original theorems declare `6 <= u` at the sites listed below. E43 stays OPEN. |

The three theorems are registered in `AssemblyP1.lean` (Section 4) and the
root `AssemblyP1` builds. They strengthen the runtime chain; they are not a
new capstone for E43, which stays OPEN.

## 1. Re-threading `3 <= u`: `RAM25`

`Noisy5BLGuardRAM25`'s `bndGuard_runsHigh` takes `(hu : 6 <= u)` and uses it
only to call `tail_runs` (`Noisy5BLGuardRAM21`, binder `6 <= u`).
`bndGuard_runsHigh_any` is the same proof with `hu : 3 <= u` and
`tail_runs_any` (`Noisy5BLGuardVUMChain21`, binder `3 <= u`); the setup
(`bndSetup20_specHigh`), the frame (`bndStage_runs_frame`, whose binder is
already `3 <= u`), the `GuardIn.of_frameHigh` transfer and the `cost_arith`
bound are unchanged.

`lGuard_runsWHigh` takes `(hu6 : 6 <= u)` and uses it only at
`sBranch_runsW` and `bndGuard_runsHigh`. `lGuard_runsWHigh_any` is the same
proof with `hu : 3 <= u`, calling `sBranch_runsW_any`
(`Noisy5BLGuardVUMChain24`) and `bndGuard_runsHigh_any` (above). Both
branches (`L <= 17` through the `(S)` test, `18 <= L` through the `(BND)`
guard) and the output identification are unchanged.

| theorem | cost | statement |
|---|---|---|
| `bndGuard_runsHigh_any` | `7000 * (n * L + 1)` | same as `bndGuard_runsHigh` |
| `lGuard_runsWHigh_any` | `400000 * (n * L + 1)` | same as `lGuard_runsWHigh` |

## 2. Re-threading `3 <= u`: `RAM26`

`Noisy5BLGuardRAM26`'s `bigCode_runs` takes `(hu3 : 3 <= u)` and
`(hu6 : 6 <= u)`. `hu3` feeds only `uWordFits_of_gate` and
`uStatFits_of_gate` (both take `3 <= u`); `hu6` feeds only the
`lGuard_runsW` call. `bigCode_runs_any` is the same proof with the `hu6`
binder dropped: the remaining `hu3 : 3 <= u` feeds the two `(U')` fit lemmas
and, at the call site, `lGuard_runsW_any`
(`Noisy5BLGuardVUMChain24`, binder `3 <= u`). The `(U')` setup and decision
(`uSetup_spec`, `uCode_runs`, `uCode_preserves_zero_one`), the `uOK` branch
(`fail_runs` on `uOK = false`) and the `psiOK`/`allOK` output identification
(`psiOK_big_iff`) are unchanged.

| theorem | cost | statement |
|---|---|---|
| `bigCode_runs_any` | `800000 * (n * L + 1)` | same as `bigCode_runs` with the `6 <= u` binder dropped (the remaining `3 <= u` binder kept) |

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output. After this packet
the `RAM25` scratch-below guard links and the `RAM26` large-`L` branch are
available at `3 <= u` (as `_any` theorems). The full re-thread is not done:
the original `RAM25`/`RAM26` theorems and the remaining chain still declare
`6 <= u` at the sites listed below. `B > L` feasible-`N` existence is not
proved, and `n >= 2^205 sampleSize L delta` is still an algorithm-design
hypothesis.

STATUS: <<E43 stays OPEN. q63 re-threads RAM25/RAM26 at 3 <= u: Noisy5BLGuardVUMChain25 proves bndGuard_runsHigh_any and lGuard_runsWHigh_any at 3 <= u (costs 7000 (n L + 1), 400000 (n L + 1)), consuming tail_runs_any, sBranch_runsW_any and the new bndGuard_runsHigh_any; Noisy5BLGuardVUMChain26 proves bigCode_runs_any with the 6 <= u binder dropped and the remaining 3 <= u binder feeding uWordFits_of_gate, uStatFits_of_gate and lGuard_runsW_any (cost 800000 (n L + 1)). The three theorems are registered in AssemblyP1.lean and the root AssemblyP1 builds. Still open: the original theorems declare 6 <= u at 56 binder sites in 17 modules (RAM18, RAM22, RAM24, RAM29, RAM31, RAM33, RAM34, RAM35, RAM37, RAM40, RAM45, RAM49, RAM50, RAM51, RAM52, Layout, SampleSize; RAM23's two are width diagnostics at u + 34) -- the new _any versions cover RAM18/RAM22/RAM24/RAM25/RAM26 but do not replace the originals -- plus the existence of a feasible N for B > L (milestone 2), and the sample-size choice n >= 2^205 sampleSize L delta.>>

## 4. Environment and checks

The `.lake` was copied from
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check` (config
copied, `packages` symlinked read-only, `build` hardlink-copied) so existing
oleans were reused without modifying that directory; the requested
`/home/lubko/ap1-506/check` does not exist on this machine. Builds are
single-threaded (`LEAN_NUM_THREADS=1 LAKE_JOBS=1`), in the foreground, with
free memory checked before each build.

* Memory before the first build: `62Gi total, 36Gi used, 4.0Gi free,
  26Gi available` (literal free below the 6 GiB line but available memory
  ample; no OOM/SIGKILL occurred).
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain25`: clean
  (`Build completed successfully (9446 jobs)`).
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain26`: clean
  (`Build completed successfully (9446 jobs)`).
* `#print axioms` of all three new theorems (`bndGuard_runsHigh_any`,
  `lGuard_runsWHigh_any`, `bigCode_runs_any`) reports exactly
  `[propext, Classical.choice, Quot.sound]`.
* `lake build AssemblyP1` (the root, with the registration) completes:
  `Build completed successfully (10115 jobs)`. The registration lines print
  only `[propext, Classical.choice, Quot.sound]`.
* `python3 docs/research/verify_506_guard_q63.py` prints
  `OK: 115 checks, 27 mutations rejected`;
  `python3 docs/research/verify_506_m2_gap_map.py` prints
  `OK: 1653 gap-map checks passed` and
  `python3 scripts/check-research-docs.py` prints
  `research documentation integrity checks passed`.

## Ledger

- **Question.** Can `RAM25`/`RAM26` be re-threaded at `3 <= u` (consuming
  `tail_runs_any`, `sBranch_runsW_any` and `lGuard_runsW_any`) without the
  `6 <= u` hypothesis?
- **Result.** Yes. `Noisy5BLGuardVUMChain25` proves
  `bndGuard_runsHigh_any` (consuming `tail_runs_any`) and
  `lGuard_runsWHigh_any` (consuming `sBranch_runsW_any` and
  `bndGuard_runsHigh_any`) at `3 <= u`; `Noisy5BLGuardVUMChain26` proves
  `bigCode_runs_any` with the `6 <= u` binder dropped (consuming
  `lGuard_runsW_any`, the `3 <= u` binder feeding `uWordFits_of_gate` and
  `uStatFits_of_gate`). All three are registered in `AssemblyP1.lean` and
  the root builds. E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean theorems for all three statements
  (axioms `[propext, Classical.choice, Quot.sound]`); the finite verifier is
  evidence for the statement pins, not a proof; the E43 status and the
  remaining-site list are research assessments from the source.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 2` and
  `n >= 1` throughout the guard statements; the remaining original theorems
  still carry `6 <= u`.
- **Evidence.** [Noisy5BLGuardVUMChain25.lean](../../AssemblyP1/Noisy5BLGuardVUMChain25.lean),
  [Noisy5BLGuardVUMChain26.lean](../../AssemblyP1/Noisy5BLGuardVUMChain26.lean),
  [verify_506_guard_q63.py](verify_506_guard_q63.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43.
- **Failed approaches.** None needed here: `RAM25`'s `6 <= u` binder fed
  only `tail_runs` (which has `tail_runs_any` at `3 <= u`),
  `sBranch_runsW` (which has `sBranch_runsW_any`) and
  `bndGuard_runsHigh` (re-proved here at `3 <= u`), and `RAM26`'s `6 <= u`
  binder fed only `lGuard_runsW` (which has `lGuard_runsW_any`). The
  standing recorded failure from q61 remains in force and is not repeated
  as a new attempt: reproving `VumFits` at a small exponent from the
  exponent-3 bundle by gate monotonicity, because the gate is antitone in
  the exponent (`gate L u n` implies `gate L u' n` only for `u' <= u`), see
  [lean-506-guard-q61-506.md](lean-506-guard-q61-506.md) Ledger.
- **Recommended next packet.** Re-thread `RAM29`-`RAM37` at `3 <= u` (the
  next original binders in the chain), then `RAM40`, `RAM45`-`RAM52`,
  `Layout` and `SampleSize`, and finally extend
  `e43_guardSampleSize_general` to `delta = 1/8`; or prove the `B > L`
  feasible-`N` existence.
- **Branch and commit.** `research/506-s50-leanq63-20261223`, based on
  `origin/optimal-noisy` (`b806957d`).

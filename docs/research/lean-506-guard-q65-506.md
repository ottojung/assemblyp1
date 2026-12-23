# The `3 <= u` re-thread through `RAM40` and `RAM45`-`RAM52` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean modules
`AssemblyP1/Noisy5BLGuardVUMChain40.lean`,
`AssemblyP1/Noisy5BLGuardVUMChain45.lean`,
`AssemblyP1/Noisy5BLGuardVUMChain49.lean`,
`AssemblyP1/Noisy5BLGuardVUMChain50.lean`,
`AssemblyP1/Noisy5BLGuardVUMChain51.lean` and
`AssemblyP1/Noisy5BLGuardVUMChain52.lean`. This packet re-threads the next
original `6 <= u` binders of the guard chain at `3 <= u`: the letter-pass
composition of `RAM40`, the global E43 theorem of `RAM45`, the small-`L`
global branch of `RAM49`, the global assembly and small-`L` branch of
`RAM50`, the conditional and width branches of `RAM51`, and the large-`L`
chain, the `SBw` assembly and the unconditional E43 theorems of `RAM52`.
Sixteen theorems are proved at `3 <= u` without the `6 <= u` hypothesis,
registered in `AssemblyP1.lean`, and the root `AssemblyP1` builds; E43 stays
OPEN.**

Session 65, 2026-12-23, branch `research/506-s50-leanq65-20261223`, based on
`origin/optimal-noisy` (`106cbfcc`). Exactly `epsilon = 1/20`; no other
noise rate is considered. No milestone completion, `(GUARD)`, Theorem SG/SP
or general lower bound is claimed.

Environment fact: at the start of this packet the `origin/optimal-noisy`
tip `106cbfcc` did not yet contain the q64 work (its modules
`AssemblyP1/Noisy5BLGuardVUMChain29.lean`..`37.lean` and the q64 note were
absent). The q64 branch `research/506-s50-leanq64-20261223` (`97983275`) was
merged into this packet branch before the q65 work, so the q65 chain rests on
the q64 `_any` links. The q64 note
[lean-506-guard-q64-506.md](lean-506-guard-q64-506.md) was used as guidance
only; every q65 statement was re-derived from the original module and
compared exactly with it (Section 8; R-Q65-3, 2026-12-23:
`verify_506_guard_q65.py` pins the new statements as literals and does not
itself compare them with the originals, so that comparison is encoded in the
audit verifier `verify_506_guard_q65_review.py`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 3: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output). This note changes no goal and
proves no general lower bound.

Predecessors: the q64 note
[lean-506-guard-q64-506.md](lean-506-guard-q64-506.md), which re-threaded
`RAM29`-`RAM37`; the q63 note
[lean-506-guard-q63-506.md](lean-506-guard-q63-506.md) and its review
[lean-506-guard-q63-review-506.md](lean-506-guard-q63-review-506.md) (PASS
with repairs R-Q63-1..3; E43 stays OPEN).  R-Q65-2 (2026-12-23): the q64
review [lean-506-guard-q64-review-506.md](lean-506-guard-q64-review-506.md)
(PASS with repairs R-Q64-1..4; E43 stays OPEN) is merged on
`origin/optimal-noisy` at `b19e4b6b`, after this packet's base; the earlier
sentence calling q63's review "the last merged independent review" and
saying "no review is merged" for q64 is superseded by that merge.
The consumed links in this packet are
`Noisy5BLGuardVUMChain35.e43_after_pre_runs_any`,
`Noisy5BLGuardVUMChain34.smallCode_runsW_any`,
`Noisy5BLGuardVUMChain33.bndGuard_runsW_any`,
`Noisy5BLGuardVUMChain51.e43_global_runsW_small97_any` and this packet's own
earlier `_any` links. The originals live in
[Noisy5BLGuardRAM40.lean](../../AssemblyP1/Noisy5BLGuardRAM40.lean),
[Noisy5BLGuardRAM45.lean](../../AssemblyP1/Noisy5BLGuardRAM45.lean),
[Noisy5BLGuardRAM49.lean](../../AssemblyP1/Noisy5BLGuardRAM49.lean),
[Noisy5BLGuardRAM50.lean](../../AssemblyP1/Noisy5BLGuardRAM50.lean),
[Noisy5BLGuardRAM51.lean](../../AssemblyP1/Noisy5BLGuardRAM51.lean) and
[Noisy5BLGuardRAM52.lean](../../AssemblyP1/Noisy5BLGuardRAM52.lean).

Companion finite verifier: [verify_506_guard_q65.py](verify_506_guard_q65.py)
(standard library only; no randomness; it parses the declarations of the six
new modules and compares every statement exactly, pins the E43 entry, the
note, the census and the source links, and runs a statement-level mutation
suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Re-thread `RAM40` and `RAM45`-`RAM52` at `3 <= u` | **Done.** `RAM40` in Section 1, `RAM45` in Section 2, `RAM49` in Section 3, `RAM50` in Section 4, `RAM51` in Section 5, `RAM52` in Section 6. |
| (2) Prove the chain-link theorems at `3 <= u` without `6 <= u` | **Done.** All 16 new theorems carry no `6 <= u` hypothesis; where a theorem already had `hu3 : 3 <= u` it is kept and the `hu6` binder is dropped. `lGuard_runs_big` had only `hu6`, so its `_any` version takes `hu3 : 3 <= u`. |
| (3) Register in AssemblyP1.lean and keep root build green | **Done.** All 16 theorems are registered and `lake build AssemblyP1` succeeds. |
| (4) Exact obstruction / what remains | The originals still declare `6 <= u` (raw census 67 occurrences in 24 guard modules), and the sites not re-threaded to `3 <= u` are now 6 in 3 modules: `RAM23` 2 (width diagnostics at `u + 34`), `Layout` 2, `SampleSize` 2. E43 stays OPEN. |

The 16 theorems are registered in `AssemblyP1.lean` (Section 7) and the root
`AssemblyP1` builds. They strengthen the runtime chain; they are not a new
capstone for E43, which stays OPEN.

## 1. Re-threading `3 <= u`: `RAM40`

`Noisy5BLGuardRAM40`'s `e43_letter_total_runsW` takes `(hu3 : 3 <= u)` and
`(hu6 : 6 <= u)`; `hu3` feeds `uWordFits_of_gate` (at
`letterAcc_pre_guard_runs`) and `e43_after_pre_runs`, and `hu6` feeds only
`e43_after_pre_runs` (`Noisy5BLGuardRAM35`). `Noisy5BLGuardVUMChain40` proves
`e43_letter_total_runsW_any` with the `hu6` binder dropped, calling
`e43_after_pre_runs_any` (`AssemblyP1/Noisy5BLGuardVUMChain35.lean`); the
letter pass, the genome pass, the `psiOK` output and the constant arithmetic
are unchanged. `e43_letter_total_boundW_any` is the explicit total constant
`C = 800271`, consuming the `_any` runs theorem.

| theorem | cost |
|---|---|
| `e43_letter_total_runsW_any` | `800008 * (n * L + 1)` (guard part; run `1 + (1 + (16 nL + 136 n + 105) + (30 L + 43)) + K`) |
| `e43_letter_total_boundW_any` | `800271 * (n * L + 1)` |

## 2. Re-threading `3 <= u`: `RAM45`

`Noisy5BLGuardRAM45`'s `e43_global_runsW` takes `(hu3 : 3 <= u)` and
`(hu6 : 6 <= u)`; `hu3` feeds `letterAcc_reduced_runs` through
`uWordFits_of_gate`, and `hu6` feeds only `e43_after_pre_runs`.
`Noisy5BLGuardVUMChain45` proves `e43_global_runsW_any` with the `hu6`
binder dropped and the `e43_after_pre_runs_any` call; the preprocessing
prefix `preCode`, the guard, the output and the constant `803542` are
unchanged.

| theorem | cost |
|---|---|
| `e43_global_runsW_any` | `803542 * (n * L + 1)` |

## 3. Re-threading `3 <= u`: `RAM49`

`Noisy5BLGuardRAM49`'s `e43_global_runsW_small` takes `(hu3 : 3 <= u)` and
`(hu6 : 6 <= u)` and passes both to `e43_global_runsW` (`RAM45`).
`Noisy5BLGuardVUMChain49` proves `e43_global_runsW_small_any` with the `hu6`
binder dropped, calling `e43_global_runsW_any` (Section 2); the setup
`setup_runs49`, the `B2` word fit `b2_lt_width` and the constant `803843`
are unchanged.

| theorem | cost |
|---|---|
| `e43_global_runsW_small_any` | `803843 * (n * L + 1)` |

## 4. Re-threading `3 <= u`: `RAM50`

* `e43_global_runsW1_any`: `RAM50`'s copy of the global E43 theorem at
  `3 <= u`; `hu3` feeds `uWordFits_of_gate` and `hu6` fed only
  `e43_after_pre_runs`, now `e43_after_pre_runs_any`.
* `e43_global_runsW_small1_any`: the `L <= 17` branch at `3 <= u`,
  consuming `e43_global_runsW1_any`; the setup and the constant `803843`
  are unchanged.

| theorem | cost |
|---|---|
| `e43_global_runsW1_any` | `803542 * (n * L + 1)` |
| `e43_global_runsW_small1_any` | `803843 * (n * L + 1)` |

## 5. Re-threading `3 <= u`: `RAM51`

* `e43_global_runsW_cond_any`: consumes `e43_global_runsW1_any`
  (Section 4).
* `e43_global_runsW_of_fit_any`: consumes `e43_global_runsW_cond_any`; the
  setup `setup_runs50` and the constant `803843` are unchanged.
* `e43_global_runsW_small97_any`: consumes `e43_global_runsW_of_fit_any` and
  the unchanged `b2_lt_width97`.
* `e43_global_runsW_gate135_any`: consumes `e43_global_runsW_of_fit_any` and
  the unchanged `b2_lt_width_gate135`, whose own binder is already
  `3 <= u`.

| theorem | cost |
|---|---|
| `e43_global_runsW_cond_any` | `803542 * (n * L + 1)` |
| `e43_global_runsW_of_fit_any` | `803843 * (n * L + 1)` |
| `e43_global_runsW_small97_any` | `803843 * (n * L + 1)` |
| `e43_global_runsW_gate135_any` | `803843 * (n * L + 1)` |

## 6. Re-threading `3 <= u`: `RAM52`

* `lGuard_runs_big_any`: for `18 <= L` the `(BND)` path; the only `6 <= u`
  use was `bndGuard_runsW`, now `bndGuard_runsW_any`
  (`Noisy5BLGuardVUMChain33`).  The test `testL17` and the `L`-conditional
  output are unchanged.
* `bigCode_runsW52_any`: consumes `lGuard_runs_big_any`; the remaining
  `3 <= u` binder feeds `uWordFits_of_gate` and `uStatFits_of_gate`.
* `e43_runsW52_any`: consumes `smallCode_runsW_any`
  (`Noisy5BLGuardVUMChain34`) and `bigCode_runsW52_any`.
* `e43_global_runsW52_any`: the global pipeline for `18 <= L`, consuming
  `e43_runsW52_any`; `b2Code_runs_any` is already `6 <= u`-free.
* `e43_global_runsW52_of_setup_any`: consumes `e43_global_runsW52_any`; the
  setup and the constant `803843` are unchanged.
* `e43_global_runsW_all_any`: case `L <= 97` uses
  `e43_global_runsW_small97_any` (Section 5), otherwise
  `e43_global_runsW52_of_setup_any`.

| theorem | cost |
|---|---|
| `lGuard_runs_big_any` | `400000 * (n * L + 1)` |
| `bigCode_runsW52_any` | `800000 * (n * L + 1)` |
| `e43_runsW52_any` | `800008 * (n * L + 1)` |
| `e43_global_runsW52_any` | `803542 * (n * L + 1)` |
| `e43_global_runsW52_of_setup_any` | `803843 * (n * L + 1)` |
| `e43_global_runsW_all_any` | `803843 * (n * L + 1)` |

## 7. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output. After this packet
the chain through `RAM52` is available at `3 <= u` (as `_any` theorems) on
top of the q64 `RAM29`-`RAM37` links. The full re-thread is not done: the
originals still declare `6 <= u` (they are not replaced), and `RAM23`'s two
width diagnostics, `Layout` and `SampleSize` are not re-threaded yet
(`RAM23`'s `vumFits_at_u34_of_gateSmall` has only the non-chain
Capstone diagnostic `Noisy5BLGuardCapstone.vumFits_at_u34_of_gateSmall_any`
from q60, and `SampleSize`'s second occurrence is a proof-local `have`). `B > L` feasible-`N` existence is not proved, and
`n >= 2^205 sampleSize L delta` is still an algorithm-design hypothesis.

STATUS: <<E43 stays OPEN. q65 re-threads RAM40 and RAM45-RAM52 at 3 <= u (following q64's RAM29-RAM37 re-thread): Noisy5BLGuardVUMChain40 proves e43_letter_total_runsW_any and e43_letter_total_boundW_any (costs 800008 (n L + 1), 800271 (n L + 1)), consuming e43_after_pre_runs_any; Noisy5BLGuardVUMChain45 proves e43_global_runsW_any (cost 803542 (n L + 1)); Noisy5BLGuardVUMChain49 proves e43_global_runsW_small_any (cost 803843 (n L + 1)), consuming e43_global_runsW_any; Noisy5BLGuardVUMChain50 proves e43_global_runsW1_any (cost 803542 (n L + 1)) and e43_global_runsW_small1_any (cost 803843 (n L + 1)); Noisy5BLGuardVUMChain51 proves e43_global_runsW_cond_any, e43_global_runsW_of_fit_any, e43_global_runsW_small97_any and e43_global_runsW_gate135_any (costs 803542 (n L + 1), 803843 (n L + 1), 803843 (n L + 1), 803843 (n L + 1)); Noisy5BLGuardVUMChain52 proves lGuard_runs_big_any (cost 400000 (n L + 1)), bigCode_runsW52_any (cost 800000 (n L + 1)), e43_runsW52_any (cost 800008 (n L + 1)), e43_global_runsW52_any (cost 803542 (n L + 1)), e43_global_runsW52_of_setup_any and e43_global_runsW_all_any (costs 803843 (n L + 1), 803843 (n L + 1)). All 16 theorems are registered in AssemblyP1.lean and the root AssemblyP1 builds. Still open: the originals still declare 6 <= u (raw census 67 occurrences in 24 guard modules); the sites not re-threaded to 3 <= u are 6 in 3 modules (RAM23 2 width diagnostics at u + 34, Layout 2, SampleSize 2), plus the existence of a feasible N for B > L (milestone 2), and the sample-size choice n >= 2^205 sampleSize L delta.>>

Site list convention: a raw source census of `6 <= u` occurrences over the
guard modules. It is 67 occurrences in 24 modules (the new modules have
none). Of these, the sites not re-threaded to `3 <= u` are 6 in 3
modules: `RAM23` 2 (width diagnostics at `u + 34`), `Layout` 2,
`SampleSize` 2. The rest sit in originals already covered by `_any` versions
(`RAM11`, `RAM18`, `RAM19`, `RAM21`, `RAM22`, `RAM24`, `RAM25`, `RAM26`,
`RAM29`, `RAM31`, `RAM33`, `RAM34`, `RAM35`, `RAM37`, `RAM40`, `RAM45`,
`RAM49`, `RAM50`, `RAM51`, `RAM52`) or in the non-binder
`Noisy5BLGuardCost` occurrence.
R-Q65-4 (2026-12-23): the 6 is a raw occurrence count, not a count of
declarations with no `_any` theorem at all: 4 of them are declarations with
no `_any` version, `RAM23`'s `vumFits_at_u34_of_gateSmall` is covered only by
the non-chain Capstone diagnostic, and `SampleSize`'s second occurrence is
a `have` inside a proof.

## 8. Environment and checks

The `.lake` was copied from
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check` (config
copied, `packages` symlinked read-only, `build` copied) so existing oleans
were reused without modifying that directory; the requested
`/home/lubko/ap1-506/check` does not exist on this machine. Builds are
single-threaded (`LEAN_NUM_THREADS=1 LAKE_JOBS=1`), in the foreground, with
free memory checked before each build.

* Memory before the builds: `62Gi total, 33-35Gi used, 2-12Gi free,
  26-27Gi available`; no build was OOM-killed or SIGKILLed.
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain40`: clean
  (`Build completed successfully (9452 jobs)`).
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain45`: clean
  (`Build completed successfully (9452 jobs)`).
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain49`: clean
  (`Build completed successfully (9453 jobs)`).
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain50`: clean
  (`Build completed successfully (9452 jobs)`).
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain51`: clean
  (`Build completed successfully (9453 jobs)`).
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain52`: clean
  (`Build completed successfully (9454 jobs)`).
* `#print axioms` of all 16 new theorems in a `lake env lean` check reports
  exactly `[propext, Classical.choice, Quot.sound]`.
* `lake build AssemblyP1` (the root, with the registration) completes:
  `Build completed successfully (10127 jobs)`.
* `python3 docs/research/verify_506_guard_q65.py` prints
  `OK: 261 checks, 31 mutations rejected` (0.7 s wall, `19.6 MB` peak RSS,
  standard library only).
* `python3 docs/research/verify_506_m2_gap_map.py` prints
  `OK: 1702 gap-map checks passed` on the final merged tree (1695 before the
  merge with `origin/optimal-noisy`) and
  `python3 scripts/check-research-docs.py` prints
  `research documentation integrity checks passed`.

## Ledger

- **Question.** Can the next original `6 <= u` binders of the guard chain
  (`RAM40`, `RAM45`, `RAM49`-`RAM52`) be re-threaded at `3 <= u` without the
  `6 <= u` hypothesis, following the q64 `RAM29`-`RAM37` work?
- **Result.** Yes: 16 `_any` theorems in
  `Noisy5BLGuardVUMChain40/45/49/50/51/52`, all registered in
  `AssemblyP1.lean`, with the root build green. E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean theorems for all 16 statements
  (axioms `[propext, Classical.choice, Quot.sound]`); the finite verifier is
  evidence for the statement pins, not a proof; the E43 status and the
  remaining-site list are research assessments from the source census.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 2` and
  `n >= 1` throughout the guard statements; the originals still carry
  `6 <= u` and are not replaced; the q64 branch was merged in because
  `origin/optimal-noisy` did not yet contain it in this worktree.
- **Evidence.** [Noisy5BLGuardVUMChain40.lean](../../AssemblyP1/Noisy5BLGuardVUMChain40.lean),
  [Noisy5BLGuardVUMChain45.lean](../../AssemblyP1/Noisy5BLGuardVUMChain45.lean),
  [Noisy5BLGuardVUMChain49.lean](../../AssemblyP1/Noisy5BLGuardVUMChain49.lean),
  [Noisy5BLGuardVUMChain50.lean](../../AssemblyP1/Noisy5BLGuardVUMChain50.lean),
  [Noisy5BLGuardVUMChain51.lean](../../AssemblyP1/Noisy5BLGuardVUMChain51.lean),
  [Noisy5BLGuardVUMChain52.lean](../../AssemblyP1/Noisy5BLGuardVUMChain52.lean),
  [verify_506_guard_q65.py](verify_506_guard_q65.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43.
- **Failed approaches.** None needed: every `6 <= u` binder in this range fed
  a link that either had an `_any` version already (`e43_after_pre_runs_any`,
  `smallCode_runsW_any`, `bndGuard_runsW_any`, `e43_global_runsW_small97_any`)
  or was re-proved here. The standing recorded failure from q61 remains in
  force and is not repeated as a new attempt: reproving `VumFits` at a small
  exponent from the exponent-3 bundle by gate monotonicity, because the gate
  is antitone in the exponent (`gate L u n` implies `gate L u' n` only for
  `u' <= u`), see [lean-506-guard-q61-506.md](lean-506-guard-q61-506.md)
  Ledger.
- **Recommended next packet.** Re-thread `Layout` and `SampleSize` at
  `3 <= u` (the last original sites outside `RAM23`'s width diagnostics),
  then extend `e43_guardSampleSize_general` to `delta = 1/8`; or prove the
  `B > L` feasible-`N` existence.
- **Branch and commit.** `research/506-s50-leanq65-20261223`, based on
  `origin/optimal-noisy` (`106cbfcc`), with the q64 merge `2d1b542a`, the
  Lean commit `2748b3b8`, the documentation commit `6b62deda` and the final
  merge `25ea9d82` with `origin/optimal-noisy` (`4af8df98`); this follow-up
  records them. `git merge-tree` into `origin/optimal-noisy` is clean.

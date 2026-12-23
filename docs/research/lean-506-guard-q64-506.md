# The `3 <= u` re-thread through `RAM29`-`RAM37` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean modules
`AssemblyP1/Noisy5BLGuardVUMChain29.lean`,
`AssemblyP1/Noisy5BLGuardVUMChain31.lean`,
`AssemblyP1/Noisy5BLGuardVUMChain33.lean`,
`AssemblyP1/Noisy5BLGuardVUMChain34.lean`,
`AssemblyP1/Noisy5BLGuardVUMChain35.lean` and
`AssemblyP1/Noisy5BLGuardVUMChain37.lean`. This packet re-threads the next
original `6 <= u` binders of the guard chain at `3 <= u`: the fixed-`SB`
small-`L` assembly of `RAM29`/`RAM31`, the width-dependent chain of `RAM33`,
the width-dependent assembly and fixed-`SB` wrappers of `RAM34`, the
preprocessing composition of `RAM35` and the total E43 composition of
`RAM37`. Twenty-eight theorems are proved at `3 <= u` without the `6 <= u`
hypothesis (seven in the `RAM29`/`RAM31` commit and twenty-one in the
`RAM33`-`RAM37` commit), registered in `AssemblyP1.lean`, and the root
`AssemblyP1` builds; E43 stays OPEN.**

Session 64, 2026-12-23, branch `research/506-s50-leanq64-20261223`, based on
`origin/optimal-noisy` (`d03e2f5b`). Exactly `epsilon = 1/20`; no other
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

Predecessors: the q63 note
[lean-506-guard-q63-506.md](lean-506-guard-q63-506.md) and its review
[lean-506-guard-q63-review-506.md](lean-506-guard-q63-review-506.md) (PASS
with repairs R-Q63-1..3; E43 stays OPEN), which recommended re-threading
`RAM29`-`RAM37` at `3 <= u`; the q62 note
[lean-506-guard-q62-506.md](lean-506-guard-q62-506.md) and its review
[lean-506-guard-q62-review-506.md](lean-506-guard-q62-review-506.md)
(R-Q62-1). The consumed links in this packet are
`Noisy5BLGuardVUMChain24.sBranch_runsW_any`,
`Noisy5BLGuardVUMChain18.sConj_runsW_any`,
`Noisy5BLGuardCapstone.vumFits_at_u34_of_gateSmall_any`,
`Noisy5BLGuardVUMChain26.bigCode_runs_any` and this packet's own earlier
`_any` links. The originals live in
[Noisy5BLGuardRAM29.lean](../../AssemblyP1/Noisy5BLGuardRAM29.lean),
[Noisy5BLGuardRAM31.lean](../../AssemblyP1/Noisy5BLGuardRAM31.lean),
[Noisy5BLGuardRAM33.lean](../../AssemblyP1/Noisy5BLGuardRAM33.lean),
[Noisy5BLGuardRAM34.lean](../../AssemblyP1/Noisy5BLGuardRAM34.lean),
[Noisy5BLGuardRAM35.lean](../../AssemblyP1/Noisy5BLGuardRAM35.lean) and
[Noisy5BLGuardRAM37.lean](../../AssemblyP1/Noisy5BLGuardRAM37.lean).

Companion finite verifier: [verify_506_guard_q64.py](verify_506_guard_q64.py)
(standard library only; no randomness; it parses the declarations of the six
new modules and compares every statement exactly, pins the E43 entry, the
note and the source census, and runs a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Re-thread `RAM29`-`RAM37` at `3 <= u` | **Done for the chain through `RAM37`.** `RAM29`/`RAM31` in Sections 1-2; `RAM33` in Section 3; `RAM34` in Section 4; `RAM35`/`RAM37` in Section 5. |
| (2) Prove the chain-link theorems at `3 <= u` without `6 <= u` | **Done.** All 28 new theorems carry no `6 <= u` hypothesis; where a theorem already had `hu3 : 3 <= u` it is kept and the `hu6` binder is dropped. |
| (3) Register in AssemblyP1.lean and keep root build green | **Done.** All 28 theorems are registered and `lake build AssemblyP1` succeeds. |
| (4) Exact obstruction / what remains | The originals still declare `6 <= u` (raw census 67 occurrences in 24 guard modules), and the sites without an `_any` counterpart are 22 in 9 modules. E43 stays OPEN. |

The 28 theorems are registered in `AssemblyP1.lean` (Section 6) and the root
`AssemblyP1` builds. They strengthen the runtime chain; they are not a new
capstone for E43, which stays OPEN.

## 1. Re-threading `3 <= u`: `RAM29`

`Noisy5BLGuardRAM29`'s `restore_sBranch_runs` takes `(hu6 : 6 <= u)` and uses
it only at `sBranch_runsW` (`Noisy5BLGuardRAM24`), which has
`sBranch_runsW_any` at `3 <= u` (`Noisy5BLGuardVUMChain24`). The theorem
`uThenS_runs` takes `hu3` and `hu6`; `hu6` feeds only `restore_sBranch_runs`.
`uSPrim_runs`, `vThen_runs`, `gThen_runs` and `smallCode_runs` each consume
the previous link. `Noisy5BLGuardVUMChain29` proves all six at `3 <= u`; the
restore spec, the `SupIn`/`CntMem`/`AccMem` transfers, the `(U')` width and
statistics fits (`uWordFits_of_gate`, `uStatFits_of_gate`, already `3 <= u`),
the `(V)` decision (`vumCode_runs`, already `3 <= u`) and the gate stage are
unchanged.

| theorem | cost |
|---|---|
| `restore_sBranch_runs_any` | `200000 * (n * L + 1) + 14` |
| `uThenS_runs_any` | `200000 * (n * L + 1) + 200` |
| `uSPrim_runs_any` | `200300 * (n * L + 1)` |
| `vThen_runs_any` | `200500 * (n * L + 1)` |
| `gThen_runs_any` | `200600 * (n * L + 1)` |
| `smallCode_runs_any` | `200600 * (n * L + 1)` |

## 2. Re-threading `3 <= u`: `RAM31`

`Noisy5BLGuardRAM31`'s `e43_runs` takes `hu3` and `hu6`; `hu6` feeds only
`smallCode_runs` (`RAM29`) and `bigCode_runs` (`RAM26`), which have
`smallCode_runs_any` (Section 1) and `bigCode_runs_any`
(`Noisy5BLGuardVUMChain26`). `Noisy5BLGuardVUMChain31` proves `e43_runs_any`
with the `hu6` binder dropped; the `L < 18` test, the dispatch and the
constant arithmetic are unchanged.

| theorem | cost |
|---|---|
| `e43_runs_any` | `800008 * (n * L + 1)` |

## 3. Re-threading `3 <= u`: `RAM33`

The width-dependent chain of `Noisy5BLGuardRAM33` at `SBw n L`.

* `afterQ_runsW`: the `6 <= u` binder is inert (the proof never uses it);
  `afterQ_runsW_any` is the identical proof with `(hu : 3 <= u)`.
* `guardMid_runsW`, `tail_runsW`, `bndGuard_runsW`: each `hu` feeds only the
  previous link (`afterQ_runsW`, `guardMid_runsW`, `tail_runsW`); the `(BND)`
  frame `bndStage_runs_frame` already takes `3 <= u`. The `_any` versions
  consume the `_any` links.
* `sBranch_runsW` has two `6 <= u` sites: `vumFits_at_u34_of_gateSmall`
  (now `vumFits_at_u34_of_gateSmall_any`, `Noisy5BLGuardCapstone`) and
  `sConj_runsW` (now `sConj_runsW_any`, `Noisy5BLGuardVUMChain18`). The bump
  `bumpUW`, the `SupIn` transfer and the cost comparison are unchanged.
* `lGuard_runsW`, `bigCode_runsW`: consume the `_any` links; `bigCode_runsW_any`
  keeps `hu3 : 3 <= u` for `uWordFits_of_gate` and `uStatFits_of_gate`.

| theorem | cost |
|---|---|
| `afterQ_runsW_any` | `3400 * (n * L) + 4000` |
| `guardMid_runsW_any` | `4000 * (n * L + 1)` |
| `tail_runsW_any` | `4006 * (n * L + 1)` |
| `bndGuard_runsW_any` | `7000 * (n * L + 1)` |
| `sBranch_runsW_any` | `200000 * (n * L + 1)` |
| `lGuard_runsW_any` | `400000 * (n * L + 1)` |
| `bigCode_runsW_any` | `800000 * (n * L + 1)` |

## 4. Re-threading `3 <= u`: `RAM34`

The width-dependent assembly of `Noisy5BLGuardRAM34`, mirroring Sections
1-2 at `SBw n L`: `restore_sBranch_runsW_any` consumes `sBranch_runsW_any`
(Section 3), then `uThenS_runsW_any`, `uSPrim_runsW_any`, `vThen_runsW_any`,
`gThen_runsW_any`, `smallCode_runsW_any` and `e43_runsW_any` consume the
previous `_any` link (in `e43_runsW_any`: `smallCode_runsW_any` and
`bigCode_runsW_any`). `e43_runsW_at_any` is the inhabitant corollary. The
fixed-`SB` wrappers are re-threaded too: `smallCode_runs_fixed_any` consumes
`smallCode_runs_any` and `e43_runs_fixed_any` consumes `e43_runs_any`.

| theorem | cost |
|---|---|
| `restore_sBranch_runsW_any` | `200000 * (n * L + 1) + 14` |
| `uThenS_runsW_any` | `200000 * (n * L + 1) + 200` |
| `uSPrim_runsW_any` | `200300 * (n * L + 1)` |
| `vThen_runsW_any` | `200500 * (n * L + 1)` |
| `gThen_runsW_any` | `200600 * (n * L + 1)` |
| `smallCode_runsW_any` | `200600 * (n * L + 1)` |
| `e43_runsW_any` | `800008 * (n * L + 1)` |
| `e43_runsW_at_any` | `800008 * (n * L + 1)` |
| `smallCode_runs_fixed_any` | `200600 * (n * L + 1)` |
| `e43_runs_fixed_any` | `800008 * (n * L + 1)` |

## 5. Re-threading `3 <= u`: `RAM35` and `RAM37`

* `e43_after_pre_runs_any` (`Noisy5BLGuardVUMChain35`):
  `e43_after_pre_runs` at `3 <= u`; its only `6 <= u` use was `e43_runsW`,
  now `e43_runsW_any`. The preprocessing prefix stays an arbitrary `Runs`
  parameter and the composition `1 + Kpre + K` is unchanged.
* `e43_total_runsW_any`, `e43_total_boundW_any`,
  `e43_total_runsW_at_any` (`Noisy5BLGuardVUMChain37`): the total
  composition with the proved pass `preCodeW` (`30 L + 43` steps) at
  `3 <= u`, its explicit constant `800045`, and the concrete instance at
  `guardState`, each consuming the previous `_any` link.

| theorem | cost |
|---|---|
| `e43_after_pre_runs_any` | `800008 * (n * L + 1)` (guard part; total `1 + Kpre + K`) |
| `e43_total_runsW_any` | `800008 * (n * L + 1)` (guard part; total `1 + (30 L + 43) + K`) |
| `e43_total_boundW_any` | `800045 * (n * L + 1)` |
| `e43_total_runsW_at_any` | `800045 * (n * L + 1)` |

## 6. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output. After this packet
the whole guard chain `RAM29`-`RAM37` is available at `3 <= u` (as `_any`
theorems), on top of the earlier `RAM11`-`RAM26` links. The full re-thread is
not done: the originals still declare `6 <= u` (they are not replaced), and
the modules `RAM40`, `RAM45`, `RAM49`-`RAM52`, `Layout` and `SampleSize` have
no `_any` counterparts yet. `B > L` feasible-`N` existence is not proved, and
`n >= 2^205 sampleSize L delta` is still an algorithm-design hypothesis.

Site list convention: a raw source census of `6 <= u` occurrences over the
guard modules. It is 67 occurrences in 24 modules (the new modules have
none). Of these, 22 in 9 modules are not covered by a chain `_any` link:
`RAM23` 2 (width diagnostics at `u + 34`; `gateSmall_facts_at_u34` has no
`_any` counterpart and `vumFits_at_u34_of_gateSmall` only the non-chain
diagnostic `vumFits_at_u34_of_gateSmall_any` in `Noisy5BLGuardCapstone`, so
the strict no-`_any`-at-all count is 21), `RAM40` 2, `RAM45` 1, `RAM49` 1,
`RAM50` 2, `RAM51` 4, `RAM52` 6, `Layout` 2, `SampleSize` 2. The remaining 45
sit in originals already covered by `_any` versions (`RAM11`, `RAM18`,
`RAM19`, `RAM21`, `RAM22`, `RAM24`, `RAM25`, `RAM26`, `RAM29`, `RAM31`,
`RAM33`, `RAM34`, `RAM35`, `RAM37`) or in the non-binder
`Noisy5BLGuardCost` occurrence.

STATUS: <<E43 stays OPEN. q64 re-threads RAM29-RAM37 at 3 <= u: Noisy5BLGuardVUMChain29 proves restore_sBranch_runs_any, uThenS_runs_any, uSPrim_runs_any, vThen_runs_any, gThen_runs_any and smallCode_runs_any (costs 200000 (n L + 1) + 14, 200000 (n L + 1) + 200, 200300 (n L + 1), 200500 (n L + 1), 200600 (n L + 1), 200600 (n L + 1)), consuming sBranch_runsW_any; Noisy5BLGuardVUMChain31 proves e43_runs_any (cost 800008 (n L + 1)), consuming smallCode_runs_any and bigCode_runs_any; Noisy5BLGuardVUMChain33 proves afterQ_runsW_any, guardMid_runsW_any, tail_runsW_any, bndGuard_runsW_any, sBranch_runsW_any, lGuard_runsW_any and bigCode_runsW_any (costs 3400 (n L) + 4000, 4000 (n L + 1), 4006 (n L + 1), 7000 (n L + 1), 200000 (n L + 1), 400000 (n L + 1), 800000 (n L + 1)), consuming sConj_runsW_any and vumFits_at_u34_of_gateSmall_any; Noisy5BLGuardVUMChain34 proves the SBw assembly restore_sBranch_runsW_any through e43_runsW_any, e43_runsW_at_any and the fixed-SB wrappers smallCode_runs_fixed_any and e43_runs_fixed_any; Noisy5BLGuardVUMChain35 proves e43_after_pre_runs_any and Noisy5BLGuardVUMChain37 proves e43_total_runsW_any, e43_total_boundW_any and e43_total_runsW_at_any. All 28 theorems are registered in AssemblyP1.lean and the root AssemblyP1 builds. Still open: the originals still declare 6 <= u (raw census 67 occurrences in 24 guard modules); the sites not covered by a chain _any link are 22 in 9 modules (RAM23 2 width diagnostics at u + 34, RAM40 2, RAM45 1, RAM49 1, RAM50 2, RAM51 4, RAM52 6, Layout 2, SampleSize 2), plus the existence of a feasible N for B > L (milestone 2), and the sample-size choice n >= 2^205 sampleSize L delta.>>

## 7. Environment and checks

The `.lake` was copied from
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/check` (config
copied, `packages` symlinked read-only, `build` copied) so existing oleans
were reused without modifying that directory; the requested
`/home/lubko/ap1-506/check` does not exist on this machine. Builds are
single-threaded (`LEAN_NUM_THREADS=1 LAKE_JOBS=1`), in the foreground, with
free memory checked before each build.

* Memory before the builds: `62Gi total, 33-36Gi used, 0-8Gi free,
  25-28Gi available`. The literal `free` figure is held down by the page
  cache; available memory is ample and no build was OOM-killed or
  SIGKILLed.
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain29`: clean
  (`Build completed successfully (9446 jobs)`).
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain31`: clean
  (`Build completed successfully (9448 jobs)`).
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain33`: clean
  (`Build completed successfully (9443 jobs)`).
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain34`: clean
  (`Build completed successfully (9450 jobs)`).
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain35`: clean
  (`Build completed successfully (9451 jobs)`).
* `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain37`: clean
  (`Build completed successfully (9452 jobs)`).
* `#print axioms` of all 28 new theorems in the root build reports exactly
  `[propext, Classical.choice, Quot.sound]`.
* `lake build AssemblyP1` (the root, with the registration) completes:
  `Build completed successfully (10121 jobs)`.
* `python3 docs/research/verify_506_guard_q64.py` prints
  `OK: 288 checks, 27 mutations rejected` (0.63 s wall, `19.9 MB` peak RSS,
  standard library only).
* `python3 docs/research/verify_506_m2_gap_map.py` prints
  `OK: 1671 gap-map checks passed` on the packet base (the count is
  base-relative: `1699` on the audit branch after merging current
  `origin/optimal-noisy`) and
  `python3 scripts/check-research-docs.py` prints
  `research documentation integrity checks passed`.

Audit repairs R-Q64-1..4 (2026-12-23) are recorded in
[lean-506-guard-q64-review-506.md](lean-506-guard-q64-review-506.md).

## Ledger

- **Question.** Can the next original `6 <= u` binders of the guard chain
  (`RAM29`, `RAM31`, `RAM33`, `RAM34`, `RAM35`, `RAM37`) be re-threaded at
  `3 <= u` without the `6 <= u` hypothesis?
- **Result.** Yes, for the whole chain `RAM29`-`RAM37`: 28 `_any` theorems in
  `Noisy5BLGuardVUMChain29/31/33/34/35/37`, all registered in
  `AssemblyP1.lean`, with the root build green. E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean theorems for all 28 statements
  (axioms `[propext, Classical.choice, Quot.sound]`); the finite verifier is
  evidence for the statement pins, not a proof; the E43 status and the
  remaining-site list are research assessments from the source census.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 2` and
  `n >= 1` throughout the guard statements; the originals still carry
  `6 <= u` and are not replaced.
- **Evidence.** [Noisy5BLGuardVUMChain29.lean](../../AssemblyP1/Noisy5BLGuardVUMChain29.lean),
  [Noisy5BLGuardVUMChain31.lean](../../AssemblyP1/Noisy5BLGuardVUMChain31.lean),
  [Noisy5BLGuardVUMChain33.lean](../../AssemblyP1/Noisy5BLGuardVUMChain33.lean),
  [Noisy5BLGuardVUMChain34.lean](../../AssemblyP1/Noisy5BLGuardVUMChain34.lean),
  [Noisy5BLGuardVUMChain35.lean](../../AssemblyP1/Noisy5BLGuardVUMChain35.lean),
  [Noisy5BLGuardVUMChain37.lean](../../AssemblyP1/Noisy5BLGuardVUMChain37.lean),
  [verify_506_guard_q64.py](verify_506_guard_q64.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43.
- **Failed approaches.** None needed: every `6 <= u` binder in this range fed
  a link that either had an `_any` version already (`sBranch_runsW_any`,
  `sConj_runsW_any`, `vumFits_at_u34_of_gateSmall_any`, `bigCode_runs_any`)
  or was re-proved here; `afterQ_runsW`'s binder was inert. The standing
  recorded failure from q61 remains in force and is not repeated as a new
  attempt: reproving `VumFits` at a small exponent from the exponent-3 bundle
  by gate monotonicity, because the gate is antitone in the exponent
  (`gate L u n` implies `gate L u' n` only for `u' <= u`), see
  [lean-506-guard-q61-506.md](lean-506-guard-q61-506.md) Ledger.
- **Recommended next packet.** Re-thread `RAM40` and `RAM45`-`RAM52` at
  `3 <= u`, then `Layout` and `SampleSize`, and finally extend
  `e43_guardSampleSize_general` to `delta = 1/8`; or prove the `B > L`
  feasible-`N` existence.
- **Branch and commit.** `research/506-s50-leanq64-20261223`, based on
  `origin/optimal-noisy` (`d03e2f5b`, merged with `fdf4c27b` in the final
  merge commit `e32b94ed`), with the Lean commits `7b62a256` (RAM29/31) and
  `56d54496` (RAM33-37) and the documentation commit `465f2d1e`.

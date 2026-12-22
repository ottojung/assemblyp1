# The `(V)`/`(UM)` stage at every exponent, and `3 <= u` re-threaded through `RAM19`/`RAM21`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean modules
`AssemblyP1/Noisy5BLGuardVUM.lean`, `AssemblyP1/Noisy5BLGuardVUMChain.lean`
and `AssemblyP1/Noisy5BLGuardVUMChain21.lean`. Goal (1) is done: the
`(V)`/`(UM)` stage of the guard is proved at every exponent, with no
`3 <= u`, and the `(S)` letter-mean stage is proved at `3 <= u`. Goal (2) is
partial: `3 <= u` is re-threaded through the `RAM19` links
(`afterQ_runs`, `guardMid_runs`) and the `RAM21` links (`tail_runs`,
`bndGuard_runs`); the chain above `RAM21` still declares `6 <= u` at the
sites listed in Section 3. The thirteen theorems are registered in `AssemblyP1.lean` and the root
`AssemblyP1` builds; E43 stays OPEN.**

Session 61, 2026-12-22, branch `research/506-s50-leanq61-20261222`, based on
`origin/optimal-noisy` (`6446757f`).  Exactly `epsilon = 1/20`; no other
noise rate is considered.  No milestone completion, `(GUARD)`, Theorem SG/SP
or general lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 3: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).  This note changes no goal and
proves no general lower bound.

Predecessors: the q60 note
[lean-506-guard-q60-506.md](lean-506-guard-q60-506.md) and its review
[lean-506-guard-q60-review-506.md](lean-506-guard-q60-review-506.md) (PASS
with repairs R-Q60-1..3; E43 stays OPEN), which recommended re-proving the
`(V)`/`(UM)` stage at exponents `0,1,2` and then re-threading `3 <= u`
through the operational chain.  The stage lives in
[Noisy5BLGuardRAM2.lean](../../AssemblyP1/Noisy5BLGuardRAM2.lean) and its
first consumer in
[Noisy5BLGuardRAM11.lean](../../AssemblyP1/Noisy5BLGuardRAM11.lean); the
chain links re-threaded here are in
[Noisy5BLGuardRAM19.lean](../../AssemblyP1/Noisy5BLGuardRAM19.lean) and
[Noisy5BLGuardRAM21.lean](../../AssemblyP1/Noisy5BLGuardRAM21.lean).

Companion finite verifier: [verify_506_guard_q61.py](verify_506_guard_q61.py)
(standard library only; no randomness; it parses the declarations of the
three new modules and compares every statement exactly, pins the E43 entry
and the note, and runs a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Re-prove the `(V)`/`(UM)` stage at exponents `0,1,2` (or a version of `vumPre_runs`/`vumLoop_runs` for every exponent) | **Done.** `Noisy5BLGuardVUM` proves `umCode_runs_any`, `vumBody_runs_any`, `vumBody_inv_any`, `vumLoop_runs_any`, `vumPre_runs_any`, `vumCode_runs_any` with no `3 <= u` (Section 1), and `umSmallStage_runs_any` at `3 <= u`. |
| (2) Re-thread `3 <= u` through the operational chain | **Partial.** `Noisy5BLGuardVUMChain` proves `afterQ_runs_any` and `guardMid_runs_any` at `3 <= u`; `Noisy5BLGuardVUMChain21` proves `tail_runs_any` and `bndGuard_runs_any` at `3 <= u` (Section 2). The chain above `RAM21` is not re-threaded (Section 3). |
| (3) Exact obstruction | The `(V)`/`(UM)` obstruction is **removed**. What remains is the number of chain modules still declaring `6 <= u`: 19 modules with 59 binder sites (`RAM18`'s four `(S)`-chain sites included) (Section 3). It is a mechanical-but-large refactor, not a missing lemma. |
| (4) Prepared inputs | The chain's `6 <= u` above `RAM21`; the existence of a feasible `N` for `B > L` (milestone 2); the sample-size choice `n >= 2^205 sampleSize L delta`. E43 stays OPEN. |

The thirteen theorems are registered in `AssemblyP1.lean` (Section 4) and
the root `AssemblyP1` builds.  They strengthen the runtime chain; they are
not a new capstone for E43, which stays OPEN.

## 1. The `(V)`/`(UM)` stage at every exponent

`Noisy5BLGuardRAM2`'s `vumPre_runs`, `vumLoop_runs` and `vumCode_runs`
(and the per-letter theorems `vumBody_runs`, `vumBody_inv`, `umCode_runs`)
carry `hu : 3 <= u`.  Where it actually enters:

* `vumPre_runs` never uses it (it is only a signature binder);
* `vumLoop_runs`/`vumBody_inv`/`vumBody_runs` pass it to `umCode_runs`,
  whose binder is `_hu` (unused);
* `vumCode_runs` passes it to `vumFits_of_gate`, whose only use of it is
  `gate_facts hgate hL hu`.

The gate argument `u + ceilLog2 L + 3` is at least `4` for every `u` when
`L >= 2` (`ceilLog2 L = Nat.clog 2 L >= 1`), which already gives
`n * L >= 2^27` and a 35-bit word.  `gate_facts_any` proves the same seven
width facts as `gate_facts` from `hgate` and `hL` alone, and
`vumFits_of_gate_any` is `vumFits_of_gate`'s proof with `gate_facts_any`
(proof body extracted verbatim, one call replaced).  The six stage theorems
are then `Noisy5BLGuardRAM2`'s proofs copied verbatim with the `hu` binder
dropped and the calls renamed:

| theorem | cost | statement |
|---|---|---|
| `umCode_runs_any` | 41 | same as `umCode_runs` |
| `vumBody_runs_any` | 115 | same as `vumBody_runs` |
| `vumBody_inv_any` | 115 | same as `vumBody_inv` |
| `vumLoop_runs_any` | 465 | same as `vumLoop_runs` |
| `vumPre_runs_any` | 53 | same as `vumPre_runs` |
| `vumCode_runs_any` | 525 | same as `vumCode_runs` |

Finally `umSmallStage_runs_any` is `Noisy5BLGuardRAM11.umSmallStage_runs`
at `3 <= u` instead of `6 <= u`: it runs `vumPre`/`vumLoop` at exponent
`u - 3` (non-negative for `u >= 3`) and uses `umConjOK_sub_three`, which
needs only `3 <= u`.  Cost `519`.

At `u = 0,1,2` this is the stage the `(S)` chain runs at `u_outer - 3`
(`u_outer = 3,4,5`), and at `u_outer = 5` it is the boundary
`delta = 1/8` of the general capstone.

## 2. Re-threading `3 <= u`: `RAM19` and `RAM21`

The `6 <= u` binders above the stage are wider than the mathematics, and the
first two links are re-proved:

* `afterQ_runs_any` (`3 <= u`): `afterQ_runs` uses `hu` only for
  `qCode_runs` (`Noisy5BLGuardRAM6`, binder `3 <= u`) and `afterVum_runs`
  (`Noisy5BLGuardRAM19`, binder `3 <= u`).  Bound `3400 (n L) + 4000`.
* `guardMid_runs_any` (`3 <= u`): `guardMid_runs` uses `hu` only at
  `afterQ_runs_any`.  Bound `4000 (n L + 1)`.
* `tail_runs_any` (`3 <= u`): `tail_runs` uses `hu` only at
  `guardMid_runs_any`.  Bound `4006 (n L + 1)`.
* `bndGuard_runs_any` (`3 <= u`): `bndGuard_runs` uses `hu` at
  `bndStage_runs_frame` (binder already `3 <= u`) and at `tail_runs_any`.
  Bound `7000 (n L + 1)`.

All four keep the original statements, bounds and output bits.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  After this packet
the `(V)`/`(UM)` stage is available at every exponent and four chain links
are at `3 <= u`.  The full re-thread is not done: the chain above `RAM21`
still declares `6 <= u` in the following modules (binder sites, from the
source at this tip):

* `RAM18` (4): `sUMYes_runsW`, `sConj_runsW`, `sUMYes_runs`, `sConj_runs`;
* `RAM22` (2), `RAM24` (2), `RAM25` (2), `RAM26` (1), `RAM29` (6),
  `RAM31` (1), `RAM33` (7), `RAM34` (10), `RAM35` (1), `RAM37` (3),
  `RAM40` (2), `RAM45` (1), `RAM49` (1), `RAM50` (2), `RAM51` (4),
  `RAM52` (6), `Noisy5BLGuardLayout` (2), `Noisy5BLGuardSampleSize` (2);
* `RAM23` (2) is a width diagnostic at exponent `u + 34`, not a chain
  admissibility binder.

`B > L` feasible-`N` existence is not proved (the only `B > L` results are
lower bounds), and `n >= 2^205 sampleSize L delta` is still an
algorithm-design hypothesis.

STATUS: <<E43 stays OPEN. q61 removes the (V)/(UM) 3 <= u obstruction: Noisy5BLGuardVUM proves umCode_runs_any, vumBody_runs_any, vumBody_inv_any, vumLoop_runs_any, vumPre_runs_any and vumCode_runs_any with no 3 <= u (same costs 41/115/115/465/53/525) and umSmallStage_runs_any at 3 <= u (cost 519); Noisy5BLGuardVUMChain re-threads RAM19 (afterQ_runs_any, guardMid_runs_any) and Noisy5BLGuardVUMChain21 re-threads RAM21 (tail_runs_any, bndGuard_runs_any) at 3 <= u. The thirteen theorems are registered in AssemblyP1.lean and the root AssemblyP1 builds. Still open: the chain above RAM21 declares 6 <= u at 59 binder sites in 19 modules (RAM18, RAM22, RAM24, RAM25, RAM26, RAM29, RAM31, RAM33, RAM34, RAM35, RAM37, RAM40, RAM45, RAM49, RAM50, RAM51, RAM52, Layout, SampleSize; RAM23's two are width diagnostics at u + 34), the existence of a feasible N for B > L (milestone 2), and the sample-size choice n >= 2^205 sampleSize L delta.>>

## 4. Environment and checks

The `.lake` was copied from `/home/lubko/ap1-506/check` (config and build;
`packages` symlinked, read-only), which lacked
`Noisy5BLGuardRAM.olean`, so `Noisy5BLGuardRAM` was rebuilt once (178 s),
then `Noisy5BLGuardRAM2`-`RAM21` replayed/rebuilt as needed.  Builds are
single-threaded (`LEAN_NUM_THREADS=1 LAKE_JOBS=1`), in the foreground, with
free memory checked before each one.

* `lake build --wfail AssemblyP1.Noisy5BLGuardVUM`: clean (no warnings,
  9383 jobs).  `lake build --wfail AssemblyP1.Noisy5BLGuardVUMChain` and
  `...VUMChain21`: clean (9391 and 9394 jobs).
* `#print axioms` of all thirteen new theorems
  (`gate_facts_any`, `vumFits_of_gate_any`, the six stage theorems,
  `umSmallStage_runs_any`, `afterQ_runs_any`, `guardMid_runs_any`,
  `tail_runs_any`, `bndGuard_runs_any`) reports exactly
  `[propext, Classical.choice, Quot.sound]`.
* The chain `Noisy5BLGuardRAM22`-`RAM52`, `Layout`, `SampleSize`,
  `Capstone` was then built and `lake build AssemblyP1` (the root, with the
  registration) completes: `Build completed successfully (10110 jobs)`.
  Each of the thirteen registration lines prints only
  `[propext, Classical.choice, Quot.sound]`.
* `python3 docs/research/verify_506_guard_q61.py` prints
  `OK: ... checks, ... mutations rejected`;
  `python3 docs/research/verify_506_m2_gap_map.py` prints
  `OK: ... gap-map checks passed` and
  `python3 scripts/check-research-docs.py` prints
  `research documentation integrity checks passed`.

## Ledger

- **Question.** Can the `6 <= u` admissibility of the E43 runtime chain be
  removed, starting from the `(V)`/`(UM)` stage at exponents `0,1,2`?
- **Result.** The `(V)`/`(UM)` stage is proved at every exponent
  (`Noisy5BLGuardVUM`, nine theorems), the `(S)` letter-mean stage at
  `3 <= u`, and four chain links (`RAM19` `afterQ`/`guardMid`, `RAM21`
  `tail`/`bndGuard`) are re-proved at `3 <= u` in
  `Noisy5BLGuardVUMChain`/`Noisy5BLGuardVUMChain21`; all thirteen are
  registered in `AssemblyP1.lean` and the root builds.  The chain above
  `RAM21` still carries `6 <= u`; E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean theorems for all thirteen
  statements (axioms `[propext, Classical.choice, Quot.sound]`); the finite
  verifier is evidence for the statement pins, not a proof; the E43 status
  and the remaining-site list are research assessments from the source.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 2` and
  `n >= 1` throughout the guard statements; the chain's `6 <= u` above
  `RAM21` is still an input.
- **Evidence.** [Noisy5BLGuardVUM.lean](../../AssemblyP1/Noisy5BLGuardVUM.lean),
  [Noisy5BLGuardVUMChain.lean](../../AssemblyP1/Noisy5BLGuardVUMChain.lean),
  [Noisy5BLGuardVUMChain21.lean](../../AssemblyP1/Noisy5BLGuardVUMChain21.lean),
  [verify_506_guard_q61.py](verify_506_guard_q61.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43.
- **Failed approaches.** Reproving `VumFits` at a small exponent from the
  exponent-3 bundle by gate monotonicity: the gate is antitone in the
  exponent (`gate L u n` implies `gate L u' n` only for `u' <= u`), so there
  is no `gate L 3 n` from `gate L u n` at `u < 3`; `gate_facts_any` is
  needed instead.
- **Recommended next packet.** Re-thread `RAM22`/`RAM24` at `3 <= u`
  (they consume `bndGuard_runs_any` and `sConj_runs`), then the `RAM29`-
  `RAM37` assembly, then `RAM45`-`RAM52`, `Layout` and `SampleSize`, and
  finally extend `e43_guardSampleSize_general` to `delta = 1/8`; or prove
  the `B > L` feasible-`N` existence.
- **Branch and commit.** `research/506-s50-leanq61-20261222`, HEAD at the
  commit containing this note; based on `origin/optimal-noisy`
  (`6446757f`).

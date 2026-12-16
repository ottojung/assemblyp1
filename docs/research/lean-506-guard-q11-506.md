# Operational word-RAM refinement of the guard's `(V)`/`(UM)` stage: decision blocks and loop (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM2.lean`, PROVED-UNAUDITED, partial stage
refinement** (no independent review of this packet yet). Session 50,
2026-12-16, branch `research/506-s50-leanq11-20261216`, based on
`origin/research/506-s50-leanq10-20261215` (tip `a17de8c5`) and merged with
`origin/optimal-noisy`. Exactly `epsilon = 1/20`; no other noise rate is
considered. No milestone completion, `(GUARD)`, Theorem SG/SP, whole-guard
runtime theorem or general lower bound is claimed, and **E43 remains OPEN**
(Section 2).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). This note changes no goal and proves no general lower bound.

Predecessor: [lean-506-guard-q10-506.md](lean-506-guard-q10-506.md)
(the fixed `(V)`/`(UM)` program, the `VumFits` word-fit bundle under the
gate, `readCode_runs` and the arithmetic bit lemmas; its Ledger records
that the `(V)`/`(UM)` decision blocks had no completed `Runs` derivation and
that the fully expanded final bridge exceeded 1.6M heartbeats). The clean
operational model and building blocks are those of
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`),
`AssemblyP1/CleanRAMRegisterFrame.lean` (`preserves`, `run_frame`) and
`AssemblyP1/CleanRAMSparseAccum.lean` (`regVal`, `at_put_same`,
`at_put_other`, `get_of_regVal`).

Companion finite verifier: [verify_506_guard_q11.py](verify_506_guard_q11.py)
(standard library only; exact integer arithmetic; exhaustive small grids;
no randomness).

## 0. Result

This packet completes the `Runs` derivations of the `(V)` and `(UM)`
decision blocks and of the four-letter loop, and repairs the final bridge
by keeping the statistic values as atoms. The prelude and epilogue of
`vumCode` are not yet composed, so the stage as a whole is still partial.

| Packet item | State in this note |
|---|---|
| `CleanRAMMachine.Code` program for `psiOK` or an explicitly named set of stages, with a `Runs` derivation proving the same accept/reject on every input | **PARTIAL**: `vCode_runs` (the `(V)` block, 25 instructions, cost 57, output bit `varOK`), `umCode_runs` (the `(UM)` block, 19 instructions, cost 41, accumulator multiplied by `umOK` and by the `(V)` bit) and `vumLoop_runs` (the four-letter loop, cost 465, both conjunctions) are PROVED. The 26-instruction prelude, the epilogue and the composition `vumCode_runs` are **not** done. |
| Cost bound `cost <= C (nL) + overheads` | **PROVED for the refined blocks**: `57`, `41`, `115` (body) and `465` (loop) are `Runs` costs of the fixed `Code`, independent of `n` and `L`; the whole stage would be `525` by the same instruction-count arithmetic (**not** a `Runs` cost, since the prelude/epilogue derivations are missing). Not a complete stage bound. |
| Word sizes | **PROVED under the gate** (q10): `VumFits` bundles every loop invariant, per-letter intermediate and both squared-comparison cross products below `2 ^ (width n L)`, and `vumFits_of_gate` proves the bundle from `gate L u n = true`, `L >= 2`, `u >= 3`. The new derivations consume `VumFits` as hypotheses. |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only
`[propext, Classical.choice, Quot.sound]`): `vCastBridge`, `vCode_runs`,
`ubit_eq`, `umCastBridge`, `umCode_runs`, `vumBody_runs`, `vumLoop_runs`.
Supporting module-checked (not separately registered) endpoints include
`varDiff_num_eq`, `v_lhs_eq`, `v_rhs_eq`, the segment specs
`vSeg1_runs`-`vSeg4_runs` and `umSeg1_runs`/`umSeg2_runs`,
`umDiff_num_eq`, `um_lhs_eq`, `um_rhs_eq`, `readCode_preserves`,
`umSeg1_preserves`, `umSeg2_preserves`, the invariant `VumInv` with
`vumBody_inv`, `prod_bit_eq`, and `AgreeExcept` with `AgreeExcept.trans`.

## 1. The atom-preserving bridge

The q10 failure was `push_cast; ring` on fully expanded statistic terms.
Here the word-level values are opaque atoms throughout:

* `varDiff_num_eq`: `varDiff.num = P - M` for `P = 3600 n q` and
  `M = 3600 s^2 + n^2 (112 c + 59 L)`, with `q = letterSqSum`, `s = letterSum`,
  `c = readCount`; proved by `push_cast; ring` on the atoms only.
* `v_lhs_eq`: `D^2 * 5n = num^2 * tauVSq.den` from
  `(D : Z) = num.natAbs`, via `int_sq_natAbs`.
* `v_rhs_eq`: `Rv = tauVSq.num * varDiff.den^2` for
  `Rv = 9 L^3 v (3600 n^2)^2`.
* `vCastBridge` assembles the three through `vbit_eq` and concludes
  `le + sq (1 - le) = if varOK then 1 else 0`.
* The `(UM)` analogue: `umDiff_num_eq`, `um_lhs_eq`, `um_rhs_eq`,
  `ubit_eq` (`sq = if umOK then 1 else 0` through `Frac.sqLe`) and
  `umCastBridge`.

## 2. Runtime

What is refined operationally, with exact `Runs` derivations:

* `vSeg1_runs`-`vSeg4_runs` and `vCode_runs`: each segment is specified by
  its written registers, its output values and a frame fact for every
  other register; `vCode` composes them (`11 + 13 + 13 + 17` plus three
  `seq` dispatches) and `vCastBridge` converts the final bit `rT1` to
  `varOK`, at cost `57`.
* `umSeg1_runs`/`umSeg2_runs` and `umCode_runs`: the `(UM)` block
  accumulates the `(V)` bit into `rOKV`, computes `A = 900 s`,
  `B = 840 n c + 15 n L`, `|A-B|^2 nL` and the `(UM)` bit, accumulates it
  into `rOKU`, at cost `41`; `umCastBridge` proves the bit is `umOK`.
* `VumInv`, `vumBody_inv` and `vumLoop_runs`: the invariant (input layout,
  precomputed thresholds, two 0/1 accumulators) is restored through the
  body frame, the four iterations for letters `3,2,1,0` are unrolled and
  `prod_bit_eq` turns the accumulated products into the indicators of
  `vConjOK` and `umConjOK`, at cost `465`; the loop ends with `rA2 = 0`.

E43 stays OPEN: this packet completes the `Runs` derivations of the `(V)` and `(UM)` decision blocks and of the four-letter loop (`vCode_runs` 57, `umCode_runs` 41, `vumLoop_runs` 465), but the 26-instruction prelude, the epilogue and the composition `vumCode_runs` are not done, so no additional named stage of `psiOK` is fully refined and the whole-guard `O(nL)` runtime is not operationally refined.

What remains. The prelude (26 instructions) and the epilogue (2
instructions) of `vumCode`, and their composition with the loop
(`vumCode_runs`; `525` by instruction-count arithmetic, not yet a `Runs`
cost); then primitivity, `(Q)` at `16u+64`, `(BND)`
at `64(nL)+64L^2+64`, `(S)` and the short-circuit assembly of `psiOK`, as
in the q9/q10 notes. The gate test is already covered by the q7/q10
notes.

## Ledger

- **Question.** Does the guard `Psi_U'` of #506 milestone 3 have an
  operational worst-case `O(nL)` word-RAM runtime in the clean cost
  model (E43), and can the `(V)`/`(UM)` comparison stage be refined?
- **Result.** Partial. The `(V)` decision block (`vCode_runs`, cost 57,
  output bit `varOK`), the `(UM)` decision block (`umCode_runs`, cost 41,
  bit `umOK` and the `(V)` accumulation) and the four-letter loop
  (`vumLoop_runs`, cost 465, `vConjOK` and `umConjOK`) are kernel-checked
  `Runs` derivations of the fixed program, via the atom-preserving cast
  bridge. The prelude, the epilogue and `vumCode_runs` are not done, so
  E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for the `Runs` derivations and
  the bridges (`lake build --wfail` clean for the module and for
  `AssemblyP1`; registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`), plus exact finite
  arithmetic in the verifier for instruction counts and the cast/bit
  identities on exhaustive small grids. No independent review yet.
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 2`, `L >= 2`,
  `u >= 3`; `gate L u n = true` for the word fits; the input layout of the
  q10 note (letter-pass accumulator memory at `n*L+4`/`n*L+8`, candidate
  counts at address `cb`, invariant registers prepared, `v = u+2`).
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM2.lean`;
  `AssemblyP1.lean` registration; [verify_506_guard_q11.py](verify_506_guard_q11.py)
  (`OK`); [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py` (`OK`);
  `python3 scripts/check-research-docs.py` (pass).
- **Failed approaches.** (1) `rw [hsq4, pow_two]` rewrites only the first
  occurrence of `D^2`, so the `D*D` versus `D^2` discrepancy persisted;
  the fix is to state the segment spec with the product form the program
  actually computes. (2) A `simpa [w8, w7] using h` chain without
  `Instr.exec, at_put_other` leaves the unfolded `exec` terms; every
  preservation step needs both. (3) `fin_cases a` on a hypothesis
  `ha0 : b a = 0` does not rewrite `ha0` (dependent motive); the working
  proof enumerates `a = 0 | 1 | 2 | 3` first and then rewrites. (4)
  `exact Nat.zero_ne_one hh` closes the wrong goal when the goal is a
  proposition; use `absurd hh Nat.zero_ne_one`. (5) `rw` with a theorem
  whose left side is a beta-redex (`?b 3 * ...`) does not match the
  unfolded `if` expression; bind the function with `let` first.
- **Recommended next packet.** Prove the prelude `block vumPre` and the
  epilogue, compose `vumCode_runs` (`525` by instruction-count arithmetic)
with `VumInv`, then
  primitivity, `(Q)` at `16u+64`, `(BND)` at `64(nL)+64L^2+64` and the
  short-circuit assembly.
- **Branch and commit.** `research/506-s50-leanq11-20261216`, based on
  `origin/research/506-s50-leanq10-20261215` (`a17de8c5`); Lean phase
  commits `28dc31ed` (bridge), `7540743b` (segments), `2a11c51c`
  (`vCode_runs`), `1b02132b` (`(UM)`), `e4c87f2d` (body), `7703cec5`
  (loop); the note and verifier are in commit `ab6ee146`.

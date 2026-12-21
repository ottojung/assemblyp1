# The group body, the group loop and the concrete `(Q)` table builder (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM44.lean`; the group body is assembled
(`qBody_runs`, cost `(16 L + 136) * |qGroup j| + 95`), the loop over all
`GQ u` groups is proved (`qTabLoop_aux`, `qTabLoop_runs`, cost
`(16 L + 136) * n + 96 * GQ u + 1`, producing `QTabMem`), and the concrete
builder is proved (`qTabLoad_runs`, `qTabArith_runs`, `qTabCode_runs`, cost
`(16 L + 136) * n + 96 * GQ u + 55`, and `qTab_pre_bundle_runs` from the
`GuardIn20W` record).  Feeding `B2` from `b2Code_runs` into the bundle and
dropping `hAcc`/`hQTab` is not done, so E43 stays OPEN.**

Session 50, 2026-12-21, branch `research/506-s50-leanq49-20261221`
(based on `origin/optimal-noisy`, `9f16670a` at creation; merged with
`0e052c9a`).  Exactly `epsilon = 1/20`; no other noise rate is considered.
No milestone completion, `(GUARD)`, Theorem SG/SP or general lower bound is
claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q48-506.md](lean-506-guard-q48-506.md) and its
review [lean-506-guard-q48-review-506.md](lean-506-guard-q48-review-506.md)
(PASS; E43 stays OPEN, the `(Q)` group loop not done),
[lean-506-guard-q47-506.md](lean-506-guard-q47-506.md),
[lean-506-guard-q46-506.md](lean-506-guard-q46-506.md) and the earlier
q-notes.  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier: [verify_506_guard_q49.py](verify_506_guard_q49.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations instead of matching substrings and rejects a
statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) The single `qBody_runs` assembly | **Done.**  `qBody_runs`: `qBody = qPreCode; readLoop; qAdv` runs in `(16 L + 136) * |qGroup j| + 95` steps, advances `QInv` by one group, `rG` to `j + 1` and `rGr` down by one, and preserves the read family and the zeroed count table.  The invariant is carried across the setup frame by `QInv_frame`. |
| (2) `qTabLoop_runs` by induction over the groups | **Done.**  `qTabLoop_aux` is the induction over `m` remaining groups with `j + m = GQ u`, cost `(16 L + 136) * (sum of the m cardinalities) + 96 m + 1`; `qTabLoop_runs` specializes it to `j = 0` and uses `sum_qGroup_card` for the total `(16 L + 136) * n + 96 * GQ u + 1` and `QTabMem` via `qTabMem_of_QInv`. |
| (3) The concrete `qTabCode_runs` | **Done.**  `qTabLoad_runs` loads `qbase`, `rb`, `u + 2` and `cbW` from the four cells in `17` steps; `qTabArith_runs` sets the constants and `rGt = rGr = GQ u` in `19` steps; `zero4` zeroes the count table; `qTabCode_runs` composes them with `qTabLoop_runs` in `(16 L + 136) * n + 96 * GQ u + 55` steps, and `qTab_pre_bundle_runs` discharges its hypotheses from `GuardIn20W`. |
| (4) Feed `B2` and drop `hAcc`/`hQTab` | Not done: `B2`, `hAcc` and `hQTab` are still parameters of the input bundle; no structure without them is assembled. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `Noisy5BLGuardRAM44.QInv_frame`, `qBody_runs`,
`qTabLoad_runs`, `qTabArith_runs`, `qTabLoop_aux`, `qTabLoop_runs`,
`qTabCode_runs`, `qTab_pre_bundle_runs`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM44.lean`:

* **The invariant frame.**  `QInv_frame`: if `QInv s qbase u rr j` holds and
  `s` and `t` agree outside a set `P` that avoids every old table address
  `qbase + k`, `k < 9 j`, then `QInv t qbase u rr j`.  This is what lets the
  group setup run without losing the partial table.
* **The group body.**  `qBody_runs` composes `qPreCode_runs` (`87` steps)
  with `qReadAdv_runs` (`(16 L + 136) * |qGroup j| + 7` steps).  The read
  family is transported across the setup frame by
  `readsFlat_of_memEqExcept` and the disjointness `reads_disj_qtab`; the
  registers `rG, rGr, rGt, rQBase, rNine, rBase, rL, rN, rOne` are framed
  by `qPreCode_written_sub`; the invariant is advanced by `QInv_step` with
  the address fact `qtab_out`.  The cost is
  `1 + 87 + ((16 L + 136) * |qGroup j| + 7) = (16 L + 136) * |qGroup j| + 95`.
* **The group loop.**  `qTabLoop = loop rGr qBody` (the body itself
  decrements `rGr` and increments `rG`).  `qTabLoop_aux` is the induction
  on the number `m` of remaining groups, carrying `QInv` at `j`, the read
  family and the zeroed count table; the telescoping identity is
  `Finset.sum_range_succ'`:
  `∑_{i<m+1} |qGroup (j+i)| = |qGroup j| + ∑_{i<m} |qGroup (j+1+i)|`.
  `qTabLoop_runs` is the case `j = 0`, `m = GQ u`: `∑_{j<GQ u} |qGroup j| = n`
  by `sum_qGroup_card` and `Fin.sum_univ_eq_sum_range`, and `QInv (GQ u)`
  is `QTabMem` by `qTabMem_of_QInv`.
* **The concrete builder.**  `qTabLoad` is the four-cell load
  `qbase, rb, u + 2, cbW`; `qTabArith` sets `rOne = 1`, `rTmp = 0`,
  `rNine = 9`, `rG = 0` and `rGt = rGr = 6 (u + 2) + 13 = GQ u`; `zero4`
  zeroes the count table `[cbW, cbW + 4)`; `qTabCode` is the sequence.
  `qTabCode_runs` reports the exact total
  `1 + (1 + 17 + 19) + (1 + 15 + ((16 L + 136) * n + 96 * GQ u + 1)) =
  (16 L + 136) * n + 96 * GQ u + 55`, and `qTab_pre_bundle_runs` applies it
  to the `GuardIn20W` record (the four cells, `rL = L`, `rN = n`, the read
  family).

## 2. What remains, and why

* **The bundle.**  `B2`, `hAcc` and `hQTab` are still fields of
  `GuardIn20W` (`AssemblyP1/Noisy5BLGuardRAM30.lean`), and no structure
  without them is assembled.  `qTab_pre_bundle_runs` now consumes
  `GuardIn20W` for the `(Q)` builder, but the record still carries `hAcc`
  and `hQTab` as fields (and `B2` as a parameter), so no reduced bundle
  exists yet.
* **The global composition.**  The `(Q)` builder zeroes the count table,
  so it must run before the passes that rebuild it
  (`letterAccCode`, `preCodeW`); the composed pipeline with `b2Code` and
  the final E43 theorem with an explicit total constant are not proved.

This is formalization work, not a mathematical obstruction.  Because the
`B2` loop and the `(Q)` table are not yet both fed into the bundle, the E43
theorem of the previous packets still covers the letter-accumulator pass and
the genome pass *given* the `(Q)` table and `B2`, not their preprocessing.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet
proves the group body, the loop over all groups with the `QTabMem` result,
and the concrete table builder with its exact cost, but the bundle still
carries `B2`, `hAcc` and `hQTab` as prepared inputs and the global E43
composition is not assembled, so the milestone item remains open.

STATUS: <<E43 stays OPEN: Noisy5BLGuardRAM44 proves qBody_runs ((16 L + 136) * |qGroup j| + 95), qTabLoop_runs ((16 L + 136) * n + 96 * GQ u + 1, producing QTabMem), qTabCode_runs ((16 L + 136) * n + 96 * GQ u + 55) and qTab_pre_bundle_runs from GuardIn20W, but B2, hAcc and hQTab are still fields of the input bundle, and the E43 theorem including both preprocessings is not proved.>>

## 4. What the verifier checks

[verify_506_guard_q49.py](verify_506_guard_q49.py) parses the source
(comments stripped, whitespace normalised) and checks by exact comparison
of the normalised text:

* the exact whole-statement declarations of every declaration of
  `Noisy5BLGuardRAM44` (binders and type up to the proof), with a
  completeness check that rejects a new unpinned declaration of any form;
* the exact program bodies of `qTabLoad`, `qTabArith`, `qTabLoop` and
  `qTabCode`;
* the exact cost expressions parsed out of the `Runs` statements:
  `(16 * L + 136) * (qGroup n (GQ u) j).card + 95` in `qBody_runs`,
  `(16 * L + 136) * (∑ i ∈ Finset.range m, (qGroup n (GQ u) (j + i)).card) + 96 * m + 1`
  in `qTabLoop_aux`, `(16 * L + 136) * n + 96 * GQ u + 1` in
  `qTabLoop_runs` and `(16 * L + 136) * n + 96 * GQ u + 55` in
  `qTabCode_runs`;
* no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in the module;
* the exact ordered registration list of the `RAM44` lines in
  `AssemblyP1.lean` and the import of the module;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note's Section 3, the `STATUS` quote
  is the one in Section 3 and the label is still `OPEN`;
* the note still marks the unfinished pieces as not done (the result row
  for item (4), the bundle sentence) and its opening status still says E43
  stays OPEN;
* a mutation suite (statement, cost, program, registration, gap-map and
  note mutations) is rejected.

It checks no proof term; those are checked by the build.

## 5. Build and environment

The reference prefix `/home/lubko/ap1-506/check` stops at `Noisy5BLGuardRAM21`
and misses `Noisy5BLGuardCost`.  In this session I copied `.lake/build` and
the config into my own worktree, symlinked the read-only `.lake/packages`,
and built the missing prefix in dependency order, one module per Lake
invocation with `LEAN_NUM_THREADS=1`: `Noisy5BLGuardCost`, then
`Noisy5BLGuardRAM22` to `Noisy5BLGuardRAM43`.  `Noisy5BLGuardRAM44` was then
built and re-elaborated with `-DwarningAsError=true`; every registered
endpoint reports exactly `[propext, Classical.choice, Quot.sound]`.  With
the prefix complete the library root `AssemblyP1.lean` (including the eight
`RAM44` registrations) builds successfully.  A `--wfail` invocation of the
target also reports the pre-existing unused-variable warning of the
replayed `Noisy5BLGuardRAM43`, which is not modified by this packet; the
module itself is warning-free under `-DwarningAsError=true`.

## Ledger

- **Question.** Can the `(Q)` table loop be closed: the group body, the
  loop over all `GQ u` groups with `QTabMem`, and the concrete builder, as
  the next step of dropping the prepared inputs and closing E43?
- **Result.** Yes for the three program levels:
  `qBody_runs` (`(16 L + 136) * |qGroup j| + 95`), `qTabLoop_runs`
  (`(16 L + 136) * n + 96 * GQ u + 1`, `QTabMem`) and `qTabCode_runs`
  (`(16 L + 136) * n + 96 * GQ u + 55`, from explicit cell hypotheses) are
  kernel-checked.  The builder is not yet integrated with `GuardIn20W`,
  `B2` is not fed from `b2Code_runs`, `hAcc`/`hQTab` are not dropped, and
  E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for `Noisy5BLGuardRAM44` (built
  individually against a locally built prefix, warning-free with
  `-DwarningAsError=true`; every registered endpoint reports exactly
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  statement-level check of the parsed declarations in the verifier.  Not
  reviewed in this packet.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).  In the
  assembled statements the concrete layout `LayoutW n L u` and the gate
  facts `GateFacts n L u`; the register and cell preconditions are explicit
  hypotheses of each `Runs` theorem.
- **Evidence.** [Noisy5BLGuardRAM44.lean](../../AssemblyP1/Noisy5BLGuardRAM44.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q49.py](verify_506_guard_q49.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) The first `QInv_step` attempt passed the
  invariant of the pre-setup state to the step of the post-setup frame;
  the fix is `QInv_frame`, which transports `QInv` across a frame avoiding
  the old table words.  (b) The metavariable for the frame predicate `P`
  of `QInv_step` was not inferred from the frame hypothesis (higher-order
  unification does not eta-expand it), so `P` is given explicitly.
  (c) `by decide` cannot synthesize decidability of `preserves r` for a
  list still containing `n`, `L`; preservation facts are therefore taken
  from `ldList_preserves` and from `decide` at the concrete register.
  (d) The build of the prefix was repeatedly interrupted in this
  environment; each retry resumed from the modules already built.
- **Recommended next packet.** Discharge the `qTabCode_runs` hypotheses
  from `GuardIn20W` (a `qTab_pre_guard_runs` that consumes the record),
  then compose `b2Code_runs` before it and `letterAccCode; preCodeW` after
  it, and prove the global E43 theorem with an explicit total constant.
- **Branch and commit.** `research/506-s50-leanq49-20261221`, based on
  `origin/optimal-noisy` (`9f16670a` at creation, merged with `0e052c9a`).

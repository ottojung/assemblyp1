# The `bndBase` cell and the `bT` halving loop (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean modules
`AssemblyP1/Noisy5BLGuardRAM48.lean` and
`AssemblyP1/Noisy5BLGuardRAM49.lean`. They compute the last two prepared high
scratch cells of `GuardIn20W0`: the `bndBase` cell `SBw n L + 8` (with
checkpointed register frames) and the `bT` cell `SBw n L + 11` (with a
`ceilLog2` halving loop). The low input layout, the read family, the genome
copy, the genome region, the count table and the `B2` word fit remain
prepared inputs or assumptions. E43 stays OPEN.**

Session 53, 2026-12-21, branch `research/506-s50-leanq53-20261221` (based on
`origin/optimal-noisy`, `b489e438`, merged with `86c20c2c`).  Exactly
`epsilon = 1/20`; no other noise rate is considered.  No milestone
completion, `(GUARD)`, Theorem SG/SP or general lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q52-506.md](lean-506-guard-q52-506.md) and its
review [lean-506-guard-q52-review-506.md](lean-506-guard-q52-review-506.md)
(PASS with repairs R-Q52-1..6; E43 stays OPEN), and the earlier q-notes.

Companion finite verifier: [verify_506_guard_q53.py](verify_506_guard_q53.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations, the programs and the costs instead of matching
substrings, and rejects a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Compute the `bndBase` cell with checkpointed register frames | **Done.** `val_bndBase` proves that the fourteen-instruction `valCode 8` computes `bndBaseW n L u` into `rV` from the source invariant. The code is split into six chunks (`bndA`..`bndF`); each chunk is proved against an arbitrary state and only the crossed values (`rT`, `rY`, `rW`, `rSB`) are carried. `offsets48` adds cell `8`, `scratch_runs48` writes fifteen high cells, and `setup_runs48` reassembles `GuardIn20W0` from `GuardIn20Pre48`, which no longer prepares cell `8`. |
| (2) Add a `ceilLog2` loop for the `bT` cell | **Done.** `btLoop_runs` proves by strong induction that the halving loop runs `10 * ceilLog2 (x+1) + 1` steps and leaves `rT = k + ceilLog2 (x+1)`; `btCode_runs` proves that the whole `bT` program runs `10 * ceilLog2 (16 L) + 31` steps and stores `bT L u` in `SBw n L + 11`; `setup_runs49` reassembles `GuardIn20W0` from `GuardIn20Pre49`, which prepares neither high cell. |
| (3) Drop `hCnt`/`hGMem` from the bundle | **Not done.** `GuardIn20W0` still extends `GuardInW0`, which carries both, and `GuardIn20Pre49` still has them as fields. See Section 2 for exactly which passes would have to be reproved. |
| (4) Keep the `B2` fit restricted to `L <= 17` | **Done on the `L <= 17` branch.** The fit `2 * 56 ^ (L - 1) < 2 ^ width n L` remains a hypothesis of `e43_global_runsW`; under `L <= 17` it is discharged by `b2_lt_width` (`Noisy5BLGuardRAM15`) and `e43_global_runsW_small` composes the setup with the global guard: from `GuardIn20Pre49` the whole program runs in `K <= 803843 * (n L + 1)` and outputs `psiOK`. No general discharge is attempted. |
| (5) What must remain a prepared input | The low input cells `u` (cell 1), `n` (cell 0), `rb` (cell 3), `gb` (cell 4), the read family, the genome copy, the genome region, the count table, and the `B2` word fit; see Section 2. E43 stays OPEN. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `val_bndBase`, `scratch_runs48`, `setup_runs48`,
`btLoop_runs`, `btCode_runs`, `setup_runs49`, `flat_specs48_length`,
`e43_global_runsW_small`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM48.lean`, in the clean word-RAM of
`AssemblyP1/CleanRAMMachine.lean`:

* **The `bndBase` value code** (`val_bndBase`).  The layout value is
  `bndBaseW n L u = SBw n L + 32 + (n L + 16) + (2 L + 32) + (22 + 9 GQ u)`
  (`Noisy5BLGuardRAM30`), which is the sum
  `SBw n L + n L + 2 L + 102 + 9 GQ u` (`bndBaseW_eq`).  The value code is
  `rT := n L; rK := 2; rY := 2 L; rK := 6; rW := 6 u; rK := 25;
  rW := rW + 25 (= GQ u); rK := 9; rW := 9 GQ u; rV := 102;
  rV := rV + rW; rV := rV + rY; rV := rV + rT; rV := rV + rSB`.
  The fourteen instructions are grouped into six chunks.  Each chunk lemma
  (`bndA_val` ... `bndF_val`) is stated for an arbitrary state and takes
  only the register values it reads; each chunk frame lemma names the
  registers a later chunk needs (`bndC_frame` also carries `rW`, which no
  later chunk reads).  `SBw` is never unfolded, so no step
  reduces `Pw = 2 ^ W`.
* **The extended store phase** (`scratch_runs48`).  `offsets48` is
  `[0,1,2,3,4,5,7,8,9,10,12,13,14,15,16]`; `flat specs48` has `96`
  instructions and runs in `193` steps, writing fifteen high cells of
  `GuardIn20W0` (all except the `B2` cell `6` and the `bT` cell `11`) and
  framing the rest.
* **The reassembly** (`setup_runs48`).  From `GuardIn20Pre48` (the q52 low
  layout without the prepared `bndBase` cell),
  `setupCode = powCode; prepCode; flat specs48` runs in
  `1 + (11 * Nat.log 2 (n L + L + 2) + 36) + (1 + 5 + 193)` steps and
  produces `GuardIn20W0`.

`AssemblyP1/Noisy5BLGuardRAM49.lean`:

* **The halving loop** (`btLoop_runs`).  From `rW = x` and `rT = k`, the loop
  `.loop rW [rK := 2; rW := rW / 2; rY := 1; rT := rT + 1]` runs
  `10 * ceilLog2 (x+1) + 1` steps and leaves `rW = 0` and
  `rT = k + ceilLog2 (x+1)`, preserving the memory and every register
  outside `[rW, rT, rK, rY]`.  The count is proved by strong induction on
  `x`: one iteration costs `9` steps plus the loop dispatch, and
  `ceilLog2 (x+1) = ceilLog2 (x/2+1) + 1` for `x >= 1` (`clog_two_succ`,
  from Mathlib's `Nat.clog_of_one_lt`).  The counter bound
  `k + ceilLog2 (x+1) < 2^w` is carried so the increment cannot overflow.
* **The `bT` program** (`btCode_runs`).  `btSetup` forms `16 L - 1` and
  zeroes `rT`; the loop counts its halvings; `btFinish` forms
  `64 * (u + 4 + ceilLog2 (16 L)) = bT L u` and stores it at
  `SBw n L + 11`.  The whole program runs `10 * ceilLog2 (16 L) + 31`
  steps, preserves `rN`, `rL`, `rU`, `rSB`, and changes no cell other than
  `SBw n L + 11`.  The multiplication `16 * L` is safe because
  `16 L < 2 ^ width n L` (`sixteen_L_lt_width`: `L <= Pw = 2^W` and
  `4 + W < 16 W`).
* **The final reassembly** (`setup_runs49`).  From `GuardIn20Pre49` (no
  prepared high cell at all),
  `setupCode49 = powCode; prepCode; btCode; flat specs48` runs in
  `1 + (11 * Nat.log 2 (n L + L + 2) + 36) +
   (1 + 5 + (1 + (10 * ceilLog2 (16 L) + 31) + 193))` steps and produces
  `GuardIn20W0`.
* **The `L <= 17` branch** (`e43_global_runsW_small`).  `flat_specs48_length`
  is `(flat specs48).length = 96`.  Composing `setup_runs49` with
  `e43_global_runsW` (and discharging its `B2` fit by `b2_lt_width`), the
  program `.seq setupCode49 (globalCode n L)` runs in
  `K <= 803843 * (n L + 1)` from `GuardIn20Pre49` and outputs
  `psiOK hF.hn0 hL2 u g rr` in `outOK`.  The setup cost is bounded by
  `300 * (n L + 1)` (`Nat.log_le_self`, `Nat.clog_le_of_le_pow`,
  `(flat specs48).length = 96`), and the constant is
  `803542 + 300 + 1`.

## 2. What remains, and why

* **`hCnt`, `hGMem`.**  They are still fields of `GuardIn20W0` (through
  `GuardInW0`) and of `GuardIn20Pre49`.  The pipeline rebuilds both, but the
  early passes that consume the bundle are stated over the full bundle:
  `zeroAll_reduced_runs` and `letterAcc_reduced_runs`
  (`Noisy5BLGuardRAM45`) take `GuardIn20W0`, and `guardIn20W_frame_of`
  takes `GMem`/`CntMem` of the final state; `e43_global_runsW` feeds them
  from the input bundle's fields.  Dropping the fields means restating a
  smaller bundle and reproving those four passes against it, not just
  editing a structure.  This packet does not do it.
* **The `B2` word fit.**  It cannot be discharged in general
  (`b2_fit_fails`), not even under the gate (`b2_fit_fails_gated`); only the
  `L <= 17` branch is proved (`b2_lt_width`), and `e43_global_runsW_small`
  uses exactly that branch.  In general it stays a hypothesis of
  `e43_global_runsW`.
* **The gate parameters.**  `GateFacts n L u` and `gate L u n = true` are
  arithmetic inputs, as in the q49 endpoints.

This is formalization work, not a mathematical obstruction.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet
computes the last two prepared high scratch cells of the reduced bundle on
top of q50's global pipeline theorem with `C = 803542`, but the low layout,
the two region memories and the `B2` fit remain prepared, so the milestone
item remains open.

STATUS: <<E43 stays OPEN: Noisy5BLGuardRAM45 proves the reduced bundle GuardIn20W0 (no hAcc/hQTab), b2Code (6L+11), letterAcc_reduced_runs (16(nL)+136n+105), qTabCode_memEqExcept ((16L+136)n+96GQ u+55, with its memory frame), guardIn20W_frame_of and the global e43_global_runsW with C = 803542; Noisy5BLGuardRAM46 adds powCode, computing SBw n L = Pw n L ^ 2 from n and L in 11 * Nat.log 2 (n * L + L + 2) + 36 steps, and proves the B2 word fit is false in general and even for some gate-admissible parameters; Noisy5BLGuardRAM47 adds the store engine cells_runs, the source preparation prep_runs, value codes for fourteen high cells, scratch_runs and setup_runs, which reassembles GuardIn20W0 from the low input layout GuardIn20Pre (registers n,L, low cells u,n,rb,gb, the two prepared high cells 8 and 11, the read family, the genome copy, the genome region and the count table); Noisy5BLGuardRAM48 proves val_bndBase for the bndBase cell 8 by six checkpointed chunks, extends the store engine to fifteen cells (96 instructions, 193 steps) and reassembles GuardIn20W0 from GuardIn20Pre48, which no longer prepares cell 8; Noisy5BLGuardRAM49 proves btLoop_runs (10 * ceilLog2 (x+1) + 1 steps), btCode_runs (10 * ceilLog2 (16 L) + 31 steps, storing bT L u in cell 11 and preserving the source registers) and setup_runs49, which reassembles GuardIn20W0 from GuardIn20Pre49, a layout that prepares neither high cell; Noisy5BLGuardRAM49 also proves flat_specs48_length (96 instructions) and e43_global_runsW_small, which on the L <= 17 branch discharges the B2 fit by b2_lt_width and bounds the composed setup plus global guard by 803843 * (n * L + 1); hCnt and hGMem are still fields of the bundle and the B2 fit remains a hypothesis in general, so E43 is not refined.>>

## 4. What the verifier checks

[verify_506_guard_q53.py](verify_506_guard_q53.py) parses the source
(comments stripped, whitespace normalised) and checks by exact comparison of
the normalised text hashes:

* the exact whole-statement declarations of every declaration of
  `Noisy5BLGuardRAM48` and `Noisy5BLGuardRAM49` (binders and type up to the
  proof for theorems, the whole body for definitions), with a completeness
  check that rejects a new unpinned declaration of any form and a
  duplicate-name check;
* the exact program bodies of `bndA`..`bndF`, `btBody`, `btSetup`, `btLoop`,
  `btFinish`, `btCode`, `offsets48`, `specs48` and `setupCode49`;
* the exact `Runs` cost expressions of `scratch_runs48`
  (`2 * (flat specs48).length + 1`), `btLoop_runs`
  (`10 * Nat.clog 2 (x + 1) + 1`), `btCode_runs`
  (`10 * ceilLog2 (16 * L) + 31`) and `setup_runs49`
  (`1 + (11 * Nat.log 2 (n * L + L + 2) + 36) + (1 + 5 + (1 + (10 * ceilLog2 (16 * L) + 31) + (2 * (flat specs48).length + 1)))`);
* the exact `GuardIn20W0` conclusion of `setup_runs49` and the exact field
  list of `GuardIn20Pre49` (no `hBnd`, no `hBT`);
* no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in either module;
* the exact ordered registration lists of the `RAM48` and `RAM49` lines in
  `AssemblyP1.lean` and the imports of both modules;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note's Section 3, the `STATUS` quote
  is the one in Section 3 and the label is still `OPEN`;
* the note still says E43 stays OPEN and still marks `hCnt`/`hGMem` and the
  `B2` fit as not done;
* a mutation suite (statement, cost, program, registration, gap-map and
  note mutations) is rejected.

It checks no proof term; those are checked by the build.

## 5. Build and environment

The reference prefix `/home/lubko/ap1-506/check` stops at
`Noisy5BLGuardRAM21`.  In this session I copied `.lake/build` and the config
into my own worktree, symlinked the read-only `.lake/packages`, rebuilt the
prefix in dependency order one module per Lake invocation with
`LEAN_NUM_THREADS=1` and `LAKE_JOBS=1` (memory checked before each build),
then built `Noisy5BLGuardRAM48` (10 s) and `Noisy5BLGuardRAM49` (12 s after
the last endpoint).
`#print axioms` on the eight registered endpoints reports only
`[propext, Classical.choice, Quot.sound]`.  The library still has only the
pre-existing unused-variable warning of `Noisy5BLGuardRAM43`; both new
modules are warning-free.  A `lake build --wfail` of the two modules fails
only because Lake replays the pre-existing unused-variable warning of
`Noisy5BLGuardRAM43`, a dependency of both; compiled directly (`lake env
lean`) neither new module emits a warning.

## Ledger

- **Question.** Can the `bndBase` cell be computed with checkpointed
  register frames, can a `ceilLog2` loop compute the `bT` cell, can
  `hCnt`/`hGMem` be dropped from the bundle, and can the `B2` fit be kept
  restricted to `L <= 17`?
- **Result.** Yes for `bndBase` (`val_bndBase`, `scratch_runs48`,
  `setup_runs48`) and for `bT` (`btLoop_runs`, `btCode_runs`,
  `setup_runs49`): both high scratch cells are now computed, and
  `GuardIn20Pre49` prepares neither.  On the `L <= 17` branch the `B2` fit is
  discharged and the whole setup plus global guard is bounded by
  `803843 * (n L + 1)` (`e43_global_runsW_small`).  `hCnt`/`hGMem` are not
  dropped: the four early passes over the full bundle would have to be
  reproved against a smaller one.  E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for `Noisy5BLGuardRAM48` and
  `Noisy5BLGuardRAM49` (built against a locally rebuilt prefix; every
  registered endpoint reports only axioms among
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  statement-level check of the parsed declarations in the verifier.
  Independently reviewed in
  [lean-506-guard-q53-review-506.md](lean-506-guard-q53-review-506.md)
  (PASS with repairs R-Q53-1..7; E43 stays OPEN).
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); in the
  assembled statements `GateFacts n L u` and `2 <= L`; the
  `GuardIn20Pre49` input layout; the `B2` word fit remains an assumption of
  `e43_global_runsW`.
- **Evidence.** [Noisy5BLGuardRAM48.lean](../../AssemblyP1/Noisy5BLGuardRAM48.lean),
  [Noisy5BLGuardRAM49.lean](../../AssemblyP1/Noisy5BLGuardRAM49.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q53.py](verify_506_guard_q53.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) In the first `bndBase` attempt the chunk lemmas
  were stated with `lt_pow_width (by norm_num)` at a generic word width
  `w`; unification with `2 ^ width n L` failed and `norm_num` recursed on
  `2 ^ w`, so the fit hypotheses are now explicit parameters.  (b) Carrying
  register values with `▸` across a `let`-defined state exceeded the
  recursion depth; the fix is to state each step against the exact
  `execBlock` prefix and to use `.trans` with a `show` of the single
  instruction.  (c) `rw [clog_two_succ]` matched the left-hand
  `ceilLog2 ((y+1)/2+1)` instead of `ceilLog2 (y+1+1)`; the lemma is now
  applied with an explicit `x := y + 1` and reversed.  (d) A first prefix
  rebuild was killed (`SIGKILL`) with no olean produced; the retry
  succeeded.
- **Recommended next packet.** Drop `hCnt`/`hGMem` by restating a smaller
  bundle and reproving `zeroAll_reduced_runs`, `letterAcc_reduced_runs`,
  `guardIn20W_frame_of` and `e43_global_runsW` against it (feeding
  `GMem`/`CntMem` at the final state from the pipeline phase that rebuilds
  them), and keep the `B2` fit restricted to `L <= 17`.
- **Branch and commit.** `research/506-s50-leanq53-20261221`, based on
  `origin/optimal-noisy` (`b489e438`), merged with `86c20c2c`; commits
  `ee09dcb9` (bndBase), `bc753627` (bT) and the documentation commit.

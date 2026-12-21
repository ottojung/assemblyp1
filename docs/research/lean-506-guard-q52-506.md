# The scratch-cell store phase (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM47.lean`; it formalizes the store phase that
writes fourteen of the sixteen high scratch cells `SBw n L + k` of
`GuardIn20W0` and reassembles `GuardIn20W0` from a low input layout.  The
`bndBase` cell `SBw n L + 8`, the `bT` cell `SBw n L + 11`, the low input
layout (registers, `u`/`n`/`rb`/`gb` cells, reads, genome copy, genome
region, count table) and the `B2` word fit remain prepared inputs.  E43 stays
OPEN.**

Session 52, 2026-12-21, branch `research/506-s50-leanq52-20261221` (based on
`origin/optimal-noisy`, `3141fb87`).  Exactly `epsilon = 1/20`; no other
noise rate is considered.  No milestone completion, `(GUARD)`, Theorem SG/SP
or general lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q51-506.md](lean-506-guard-q51-506.md) and its
review [lean-506-guard-q51-review-506.md](lean-506-guard-q51-review-506.md)
(PASS with repairs; `powCode` computes `SBw n L = Pw n L ^ 2`, the `B2`
word fit is not a general consequence; E43 stays OPEN), and the earlier
q-notes.

Companion finite verifier: [verify_506_guard_q52.py](verify_506_guard_q52.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations, the programs and the costs instead of matching
substrings, and rejects a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) The scratch-cell store phase | **Mostly done.**  `cells_runs` is a generic store engine over a list of `(offset, code)` specifications; `prep_runs` loads `u` and computes the source registers; `specs` has one entry for each of **fourteen** of the sixteen high cells (`0,1,2,3,4,5,7,9,10,12,13,14,15,16`); `scratch_runs` writes them, preserves the sources and frames the rest of the memory; `setup_runs` runs `setupCode = powCode; prepCode; flat specs` and rebuilds `GuardIn20W0` from the low input layout `GuardIn20Pre`.  The `bndBase` cell `8` and the `bT` cell `11` are **not** computed. |
| (2) Drop `hCnt`/`hGMem` from the bundle | **Not done.**  `GuardIn20Pre` still carries `hGMem` and `hCnt`, and the reduced bundle `GuardIn20W0` still has them as fields.  Removing them needs the early passes (`zeroAll_reduced_runs`, `letterAcc_reduced_runs`, `guardIn20W_frame_of`, `e43_global_runsW`) reproved from a smaller bundle, which this packet does not do. |
| (3) The `B2` word fit | **No general discharge exists.**  It is kept as a hypothesis of `e43_global_runsW`; `b2_fit_fails` and `b2_fit_fails_gated` (`Noisy5BLGuardRAM46`) show that it fails in general and even for some gate-admissible parameters, and `b2_lt_width` (`Noisy5BLGuardRAM15`) proves it only for `L <= 17`. |
| (4) What must remain a prepared input | The `bndBase` cell `SBw n L + 8`, the `bT` cell `SBw n L + 11`, the low input cells `u` (cell 1), `n` (cell 0), `rb` (cell 3), `gb` (cell 4), the read family, the genome copy, the genome region, the count table, and the `B2` word fit; see Section 2.  E43 stays OPEN. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `cells_exec`, `cells_runs`, `prep_runs`, `scratch_runs`,
`setup_runs`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM47.lean`, in the clean word-RAM of
`AssemblyP1/CleanRAMMachine.lean`:

* **The store engine** (`cells_exec`, `cells_runs`).  For a list `specs` of
  `(offset, code)` pairs, if every code computes `rAdr = SBw n L + k` and
  `rV = val k` from a source invariant `Src` (`rN = n`, `rL = L`, `rSB = SBw`,
  `rU = u`), preserves `Src` and stores nothing, then `flat specs` (each code
  followed by one store) writes every `memVal (SBw n L + k) = val k`, keeps
  `Src`, and changes no other cell.  The engine is proved by induction with an
  explicit `done` set of already written cells, so the growing frame is
  handled once; the exact `Runs` cost `2 * (flat specs).length + 1` comes from
  `block_runs`.
* **The preparation block** (`prep_runs`).  From `rN = n`, `rL = L`,
  `rSB = SBw n L` and `memVal 1 = u`, the two instructions
  `[imm rK 1, load rU rK]` run in `5` steps and establish `Src`.
* **The concrete cells** (`cell_spec`).  Each cell code is
  `[imm rK k, add rAdr rSB rK] ++ valCode k`, and `valCode k` computes
  `cellValue n L u k` into `rV` from `Src`; the values are `17`, `gBase`,
  `qBase`, `nL+4`, `nL+8`, `u+2`, `1`, `3481 L`, `59 L`, `3136 n L`,
  `16 (L-1)`, `0`, `1`, `L` for
  `k = 0,1,2,3,4,5,7,9,10,12,13,14,15,16`.  Every intermediate value is below
  `2^width n L` by a field of `LayoutW n L u` (`hqbW`, `hgW`, `hnL4W`,
  `hnL8W`, `hu2W`, `h3481W`, `h59W`, `hbDenW`, `hGBW`, ...), so no
  overflow is possible.
* **The store phase** (`scratch_runs`).  From a state with `Src`,
  `flat specs` (79 instructions) runs in `159` steps, writes the fourteen
  cells, preserves `Src` and frames all other cells.
* **The setup** (`setup_runs`).  `setupCode = powCode; prepCode; flat specs`
  runs in `1 + (11 * Nat.log 2 (n*L+L+2) + 36) + (1 + 5 + 159)` steps and,
  from `GuardIn20Pre` (the low input layout), produces a state satisfying
  `GuardIn20W0` at the concrete layout parameters.  This makes the whole high
  scratch layout - except cells `8` and `11` - a *conclusion* of a program
  rather than a prepared input.

The `GuardIn20Pre` fields are exactly `hN`, `hL` (registers), `hU`, `hMem0`,
`hMemRb`, `hMemGb` (low cells), `hBnd`, `hBT` (the two prepared high cells),
`hReads`, `hGenome`, `hGMem`, `hCnt` (the region data).  Every remaining
arithmetic field of `GuardIn20W0` is derived from `LayoutW n L u`
(`layoutW_facts`) inside `setup_runs`.

## 2. What remains, and why

* **The `bndBase` cell `8`.**  Its value
  `bndBaseW = SBw + nL + 2L + 102 + 9 GQ u` needs long register-frame chains
  (`rT` and `rY` are written early and read late); the first attempts exceeded
  the heartbeat budget, so the cell is prepared in `GuardIn20Pre`.
* **The `bT` cell `11`.**  `bT L u = 64 * (u + 4 + ceilLog2 (16 L))` needs a
  logarithm loop, which no module of this development has yet.
* **`hCnt`, `hGMem`.**  They are still fields of the reduced bundle.  The
  pipeline rebuilds both (`preCodeW`), but the early passes are stated over
  `GuardIn20W0`, so dropping them requires reproving those passes from the
  smaller bundle.
* **The `B2` word fit.**  It cannot be discharged in general
  (`b2_fit_fails`), not even under the gate (`b2_fit_fails_gated`); only the
  `L <= 17` branch is proved (`b2_lt_width`).
* **The gate parameters.**  `GateFacts n L u` and `gate L u n = true` are
  arithmetic inputs, as in the q49 endpoints.

This is formalization work, not a mathematical obstruction.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet adds
the store phase and rebuilds `GuardIn20W0` from the low input layout on top of
q50's global pipeline theorem with `C = 803542`, but two high cells, the low
layout, the two region memories and the `B2` fit remain prepared, so the
milestone item remains open.

STATUS: <<E43 stays OPEN: Noisy5BLGuardRAM45 proves the reduced bundle GuardIn20W0 (no hAcc/hQTab), b2Code (6L+11), letterAcc_reduced_runs (16(nL)+136n+105), qTabCode_memEqExcept ((16L+136)n+96GQ u+55, with its memory frame), guardIn20W_frame_of and the global e43_global_runsW with C = 803542; Noisy5BLGuardRAM46 adds powCode, computing SBw n L = Pw n L ^ 2 from n and L in 11 * Nat.log 2 (n * L + L + 2) + 36 steps, and proves the B2 word fit is false in general and even for some gate-admissible parameters; Noisy5BLGuardRAM47 adds the store engine cells_runs, the source preparation prep_runs, value codes for fourteen high cells (all but the bndBase cell 8 and the bT cell 11), scratch_runs and setup_runs, which reassembles GuardIn20W0 from the low input layout GuardIn20Pre (registers n,L, low cells u,n,rb,gb, the two prepared high cells 8 and 11, the read family, the genome copy, the genome region and the count table); the B2 fit remains a hypothesis and E43 is not refined.>>

## 4. What the verifier checks

[verify_506_guard_q52.py](verify_506_guard_q52.py) parses the source
(comments stripped, whitespace normalised) and checks by exact comparison of
the normalised text:

* the exact whole-statement declarations of every declaration of
  `Noisy5BLGuardRAM47` (binders and type up to the proof for theorems, the
  whole body for definitions), with a completeness check that rejects a new
  unpinned declaration of any form and a duplicate-name check;
* the exact program bodies of `addrCode`, `valCode`, `cellCode`, `offsets`,
  `specs`, `prepCode`, `setupCode` and `flat`;
* the exact `Runs` cost expressions of `prep_runs` (`5`), `scratch_runs`
  (`2 * (flat specs).length + 1`) and `setup_runs`
  (`1 + (11 * Nat.log 2 (n * L + L + 2) + 36) + (1 + 5 + (2 * (flat specs).length + 1))`);
* the exact `GuardIn20W0` conclusion of `setup_runs` and the exact field list
  of `GuardIn20Pre`;
* no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in the module;
* the exact ordered registration list of the `RAM47` lines in
  `AssemblyP1.lean` and the import of the module;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note's Section 3, the `STATUS` quote
  is the one in Section 3 and the label is still `OPEN`;
* the note still marks the remaining prepared inputs as not done and its
  opening status still says E43 stays OPEN;
* a mutation suite (statement, cost, program, registration, gap-map and
  note mutations) is rejected.

It checks no proof term; those are checked by the build.

## 5. Build and environment

The reference prefix `/home/lubko/ap1-506/check` stops at
`Noisy5BLGuardRAM21`.  In this session I copied `.lake/build` and the config
into my own worktree, symlinked the read-only `.lake/packages`, rebuilt the
prefix in dependency order one module per Lake invocation with
`LEAN_NUM_THREADS=1` and `LAKE_JOBS=1`, and then built `Noisy5BLGuardRAM47`
(`21 s`, 9418 jobs).  `#print axioms` on `cells_exec`, `cells_runs`,
`prep_runs`, `scratch_runs` and `setup_runs` reports only
`[propext, Classical.choice, Quot.sound]`.  The module is warning-free; the
library still has only the pre-existing unused-variable warning of
`Noisy5BLGuardRAM43`.

## Ledger

- **Question.** Can the scratch-cell store phase be formalized on top of
  `powCode_runs`, can `hCnt`/`hGMem` be dropped, and can the `B2` word fit be
  discharged?
- **Result.** The store phase is formalized for fourteen of the sixteen high
  cells, and `GuardIn20W0` is reassembled from a low input layout
  (`setup_runs`).  The `bndBase` and `bT` cells, the low layout, the two
  region memories and the `B2` fit stay prepared; `hCnt`/`hGMem` are not
  dropped.  E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for `Noisy5BLGuardRAM47` (built
  against a locally rebuilt prefix; every registered endpoint reports only
  axioms among `[propext, Classical.choice, Quot.sound]`), plus a structural
  and statement-level check of the parsed declarations in the verifier.
  Independently reviewed in
  [lean-506-guard-q52-review-506.md](lean-506-guard-q52-review-506.md).
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); in the
  assembled statements `GateFacts n L u` and `2 <= L`; the `GuardIn20Pre`
  input layout; the `B2` word fit remains an assumption of
  `e43_global_runsW`.
- **Evidence.** [Noisy5BLGuardRAM47.lean](../../AssemblyP1/Noisy5BLGuardRAM47.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q52.py](verify_506_guard_q52.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) A preparation chain with states as
  `execBlock (prepCode.take i)` prefixes made elaboration exhaust its
  recursion depth, and the final `Src` needed long suffix frames.  (b)
  Attempts to prove `bndBase` with `ring`/`omega` over `bndBaseW` unfolded
  `SBw = Pw^2 = 2^(2 W)` and burned millions of `Nat.log` reduction steps;
  keeping `SBw` opaque (`ac_rfl`, explicit constant lemmas) removed that, but
  the register-frame chains still exceeded the heartbeat budget.  (c) The
  first prefix rebuild was killed twice by the harness (no new OOM event);
  the retried modules built.
- **Recommended next packet.** Compute the `bndBase` cell (checkpointing the
  register frames every at most four instructions), add a `ceilLog2` loop for
  the `bT` cell, then drop `hCnt`/`hGMem` from the reduced bundle by
  reproving the early passes from the smaller bundle, and keep the `B2` word
  fit restricted to `L <= 17`.
- **Branch and commit.** `research/506-s50-leanq52-20261221`, based on
  `origin/optimal-noisy` (`3141fb87`); first commit `e44acbaf`.

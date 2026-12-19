# Operational word-RAM refinement of the whole guard assembly, part 14: the small-`L` branch and E43 at `SBw n L` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM34.lean`; the `SBw` port of the guard `Runs`
chain is complete and the E43 runtime theorem is reproved over the inhabited
width-dependent bundle with the explicit constant `C = 800008`**.  Session
50, 2026-12-19, branch `research/506-s50-leanq40-20261219`, based on
`origin/optimal-noisy` (tip `e1d90527`).  Exactly `epsilon = 1/20`; no other
noise rate is considered.  No milestone completion, `(GUARD)`, Theorem SG/SP
or general lower bound is claimed.  **E43 stays OPEN as a milestone item**
because the derived tables are still prepared inputs of the bundle, so the
worst-case `O(nL)` bound including preprocessing is not yet proved
(Section 3).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q39-506.md](lean-506-guard-q39-506.md) (the
first half of the `SBw` port: setup blocks, bundle transfers, mid assembly,
`(BND)` assembly, `(S)` branch, `L`-conditional guard, large-`L` branch) and
its review [lean-506-guard-q39-review-506.md](lean-506-guard-q39-review-506.md)
(PASS with repairs R1-R2; E43 stays OPEN),
[lean-506-guard-q38-506.md](lean-506-guard-q38-506.md) (inhabitation of the
width-dependent bundle), [lean-506-guard-q37-506.md](lean-506-guard-q37-506.md)
(`LayoutW`), [lean-506-guard-q36-506.md](lean-506-guard-q36-506.md) (the
small branch constant `200600`), [lean-506-guard-q35-506.md](lean-506-guard-q35-506.md)
(the `(S)` footprint) and [lean-506-guard-q34-506.md](lean-506-guard-q34-506.md)
(`bigCode_runs`).  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier: [verify_506_guard_q40.py](verify_506_guard_q40.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations instead of matching by substring and rejects a
statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Port the eight `Noisy5BLGuardRAM29` small-`L` stages, assemble `smallCodeW`/`e43CodeW`, reprove `e43_runs` over the inhabited bundle | **DONE.** `restore_specW`, `restore_sBranch_runsW`, `primTail_runsW`, `uThenS_runsW`, `uSPrim_runsW`, `vThen_runsW`, `gThen_runsW`, `smallCode_runsW`, `e43_runsW` and `e43_runsW_at` in `Noisy5BLGuardRAM34`; the old fixed-`SB` statements are kept as wrappers. |
| (2) Build the derived tables inside the guard in `O(nL)` | **NOT DONE.** They remain prepared inputs (Section 3). |
| (3) The exact E43 theorem with an explicit `C` | **DONE for the guard program over the inhabited `SBw` bundle:** `e43_runsW` costs at most `800008 * (nL + 1)` and outputs `psiOK`, and `e43_runsW_at` applies it at `guardState`. The full operational statement including the preprocessing of the tables stays OPEN. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `restore_runsW`, `restore_preserves_oneW`,
`restore_specW`, `sBranchCodeW_writesOnly`, `sBranchW_mem_frame`,
`sBranchW_memVal_of_six`, `sBranchW_GMem`, `restore_sBranch_runsW`,
`primTail_runsW`, `uThenS_runsW`, `uSPrim_runsW`, `vThen_runsW`,
`gThen_runsW`, `smallCode_runsW`, `e43_runsW`, `e43_runsW_at`,
`smallCode_runs_fixed` and `e43_runs_fixed`; the code values `smallCodeW`
and `e43CodeW` are registered with `#print`.

## 1. The ported small-`L` chain

The fixed base is `SB = 2^100`; the width-dependent base is
`SBw n L = Pw n L ^ 2` (`Noisy5BLGuardRAM27`).  Each new definition is the
`Noisy5BLGuardRAM29` definition with `SB` replaced by `SBw n L` and each
proof is the q36 proof replayed against the `SBw` bundle, with
`hLa : LayoutW n L u` supplying the address fits through
`Noisy5BLGuardRAM32.SBw_add_lt_width` (no proof unfolds `Pw = 2^W`):

* `restoreLdW n L = [(0, cellN), (2, cellU), (17, SBw n L + 0)]` and
  `restoreCodeW n L`; `restore_specW` loads the read count, the exponent and
  the count-table base and changes no memory.
* `sBranchCodeW_writesOnly`: the `(S)` branch at `SBw` stores only to the
  cells `1` and `5` (the `bumpUW` store is at `1`, `sConjCode` at `1` and
  `5`), so `sBranchW_mem_frame`, `sBranchW_memVal_of_six` and
  `sBranchW_GMem` preserve every other cell and the genome copy.  The
  `writesOnly` boolean is decided at the kernel level
  (`of_decide_eq_true rfl`), not by `native_decide`.
* `restore_sBranch_runsW`: restore, then `(S)`, at most
  `200000 * (nL + 1) + 14` steps.
* `primTailCodeW` and `primTail_runsW`: at most `64 nL + 80` steps.
* `uThenSCodeW`/`uThenS_runsW` (at most `200000 * (nL + 1) + 200`) and
  `uSPrimCodeW`/`uSPrim_runsW` (at most `200300 * (nL + 1)`).
* `vThenCodeW`/`vThen_runsW` (at most `200500 * (nL + 1)`).
* `gThenCodeW`/`gThen_runsW` and `smallCodeW`/`smallCode_runsW` (at most
  `200600 * (nL + 1)`, output exactly `psiOK`).

All statements are over `GuardIn20W` (which extends `GuardInW`) plus the
unchanged `SupIn`, parameterized by `hLa : LayoutW n L u`.

## 2. E43: the assembled guard at `SBw n L`

`e43CodeW n L = testL17; if L < 18 then smallCodeW n L else bigCodeW n L`.

`e43_runsW` (**E43, exactly, over the width-dependent bundle**): from
`GuardIn20W`, the separate `SupIn` hypothesis, the strong gate at `u` and
the small gate at `u + 34`, one run of `e43CodeW n L` costs at most
`800008 * (n * L + 1)` steps and leaves exactly `psiOK` in `outOK`.  The
constant is the one of the fixed-`SB` statement: the test costs `5`, the
dispatch and the sequence `2`, and the branches cost at most
`200600 * (nL + 1)` and `800000 * (nL + 1)`.

`e43_runsW_at` applies it at the concrete inhabitant: for every
`GateFacts n L u`, `2 <= L`, `L <= 17`, `3 <= u`, `6 <= u` and
`gate L u n = true`, the whole guard started at
`guardState n L u (2 * 56^(L-1)) (rbW) (gbW) cbW (gBaseW) (qBaseW) (bndBaseW)`
(the state that satisfies `GuardIn20W` and `SupIn` by
`Noisy5BLGuardRAM32.exists_guardIn20W_small`) computes `psiOK` in at most
`800008 * (n L + 1)` steps.  The bound `L <= 17` is only the known
word-fits-word bound for the exact `B2 = 2 * 56^(L-1)` of the small branch
(`b2_lt_width`); for a general fitting `B2` the bundle theorem needs no
such restriction.

In the clean word-RAM model of `CleanRAMMachine` this is worst-case
`O(nL)`: `800008 * (nL + 1) <= 1600016 * nL` for `nL >= 1`.  The old
fixed-`SB` statements are untouched in `Noisy5BLGuardRAM29`/`31` and are
also exposed as `smallCode_runs_fixed` and `e43_runs_fixed`.

## 3. What remains prepared

The derived tables are still inputs of the bundle, exactly as in q31-q39:
the flat read region `ReadsFlat`, the genome region `GenomeFlat`, the count
table `CntMem`, the letter accumulators `AccMem`, the `(Q)` table `QTabMem`,
the genome copy `GMem`, the scratch constants at `SBw n L + k` (including
`B2`) and the layout facts `LayoutW`.  They are what makes `GuardIn20W`
inhabited (`guardState`), but they are not built by the guard program, so
the runtime bound covers the guard given prepared inputs, not their
preprocessing.  Packet item (2) (building them in-program in `O(nL)`)
remains open.

## 4. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet
proves the guard's own runtime exactly at the width-dependent bundle
(`e43_runsW`, `C = 800008`) and at its inhabitant (`e43_runsW_at`), which is
packet item (3) for the guard program; the preprocessing of the derived
tables and the output stage are not yet bounded in-program, so the
milestone item stays open.

STATUS: <<E43 stays OPEN as a milestone item: Noisy5BLGuardRAM34 completes the SBw port of the small-L branch (restore, primTail, uThenS, uSPrim, vThen, gThen, smallCode), assembles smallCodeW and e43CodeW, and reproves e43_runs over the inhabited GuardIn20W bundle with C = 800008 (e43_runsW), including the concrete instance e43_runsW_at at guardState. The derived tables (count table, letter accumulators, (Q) table, genome copy and scratch constants) remain prepared inputs of the bundle, so the full operational runtime including preprocessing is not yet bounded and E43 stays OPEN.>>

## 5. What the verifier checks

[verify_506_guard_q40.py](verify_506_guard_q40.py) parses the sources
(comments stripped, whitespace normalised) and checks, with exact integer
arithmetic:

* the exact bodies of the `SBw` definitions `restoreLdW`, `restoreCodeW`,
  `primTailCodeW`, `uThenSCodeW`, `uSPrimCodeW`, `vThenCodeW`, `gThenCodeW`,
  `smallCodeW` and `e43CodeW`, compared whole string, not by substring;
* the exact cost expression parsed out of `K <= <cost>` and the exact
  output tail parsed out of `regVal t outOK = <tail>` for the new `Runs`
  endpoints (`restore_sBranch_runsW`, `primTail_runsW`, `uThenS_runsW`,
  `uSPrim_runsW`, `vThen_runsW`, `gThen_runsW`, `smallCode_runsW`,
  `e43_runsW`, `e43_runsW_at`);
* the exact whole-statement declarations (binders and type, so an added or
  removed hypothesis is caught) of every theorem of the module, and the
  exact bodies of every definition, with a completeness check that rejects a
  new unpinned theorem or definition;
* that every bundled endpoint carries exactly one `hLa : LayoutW n L u` and
  that the module never mentions the fixed `SB` (only `SBw`);
* the exact ordered registration list of the `RAM34` lines in
  `AssemblyP1.lean`;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in the module;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note's Section 4, and the `STATUS`
  quote is the one in Section 4;
* a mutation suite (cost, constant, definition, bundle, hypothesis,
  statement-level, registration, gap-map and note mutations) is rejected.

It checks no proof term; those are checked by `lake build`.

## Ledger

- **Question.** Can the last eight `Runs` stages of the small-`L` branch be
  ported to the inhabited width-dependent bundle `GuardIn20W` at `SBw n L`,
  and can the E43 theorem be reproved there with an explicit constant?
- **Result.** Yes for the guard program: `Noisy5BLGuardRAM34` ports the
  eight `Noisy5BLGuardRAM29` stages, assembles `smallCodeW` and `e43CodeW`,
  proves `e43_runsW` (`C = 800008`, output `psiOK`) over `GuardIn20W` plus
  `SupIn`, and instantiates it at `guardState` (`e43_runsW_at`).  The
  derived tables remain prepared inputs, so E43 stays OPEN for the
  preprocessing-inclusive statement.
- **Epistemic class.** Kernel-checked Lean (`lake build` clean for the
  module and for `AssemblyP1`; every new endpoint reports only subsets of
  `[propext, Classical.choice, Quot.sound]`), plus a structural,
  statement-level and mutation check of the parsed declarations in the
  verifier.  Not independently reviewed.
- **Assumptions.** Exactly `epsilon = 1/20`; `LayoutW n L u` (supplied by
  `layoutW_facts` from `GateFacts n L u` and `2 <= L`), the bundles'
  hypotheses, the explicit gate hypotheses and `hG6`, `hCb1`, `hUw`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM34.lean`, the registrations in
  `AssemblyP1.lean`, [verify_506_guard_q40.py](verify_506_guard_q40.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) Importing only `Noisy5BLGuardRAM33` and
  reusing its footprint lemmas for `(S)`: the `writesOnly` machinery lives
  in `Noisy5BLGuardRAM28`, which is not in q39's import closure, so the
  module imports it explicitly.  (b) `by decide` for
  `writesOnly {1, 5} (sBranchCodeW n L) = true`: the tactic rejects goals
  with free variables (`n L`), so the proof uses the kernel reduction
  `of_decide_eq_true rfl`.  (c) `decide` for `memSafe` of the `SBw` setup
  lists and for `1 ∉ codeDests (sBranchCodeW n L)`: same free-variable
  restriction, same `of_decide_eq_true rfl` workaround.  (d) A first
  single-threaded rebuild of `Noisy5BLGuardRAM33` in the fresh copy was
  SIGKILLed (memory pressure in the shared cgroup); the retry with the
  same settings succeeded.
- **Recommended next packet.** Packet item (2): build the derived tables
  (count table, letter accumulators, `(Q)` table, scratch constants) inside
  the guard program in `O(nL)` and carry `e43_runsW` through them, then
  close E43 including preprocessing and output.
- **Branch and commit.** `research/506-s50-leanq40-20261219`, based on
  `origin/optimal-noisy` (`e1d90527`).  Lean commit: `797841ed`; note,
  verifier and gap-map commit: `18abc74c`.

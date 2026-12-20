# Operational word-RAM refinement of the whole guard assembly, part 19: the register setup, the zeroing composition and the assembled letter pass (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM39.lean`; the register setup and the zeroing
composition are built with `Runs`/spec, the letter pass now carries a memory
frame, and the assembled `letterAccCode` runs and builds the letter
accumulators; the assembly with `preCodeW` into the `GuardIn20W` record, the
`(Q)` table and the `56^(L-1)` loop are not yet done, so E43 stays OPEN**.
Session 50, 2026-12-20, branch `research/506-s50-leanq45-20261220` (based on
`origin/optimal-noisy`, `243be170` at creation, with `108b80c9` merged before
the final push).  Exactly `epsilon = 1/20`; no other noise rate is
considered.  No milestone completion, `(GUARD)`, Theorem SG/SP or general
lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q44-506.md](lean-506-guard-q44-506.md) and its
review [lean-506-guard-q44-review-506.md](lean-506-guard-q44-review-506.md)
(PASS with repairs R1-R3; E43 stays OPEN),
[lean-506-guard-q43-506.md](lean-506-guard-q43-506.md),
[lean-506-guard-q42-506.md](lean-506-guard-q42-506.md) and the earlier
q-notes.  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier: [verify_506_guard_q45.py](verify_506_guard_q45.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations instead of matching by substring and rejects a
statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) The register setup: `ldList` from the bundle cells, with `Runs`/spec | **DONE.**  `letterSetup_runs_of` loads `rCnt`, `rSumBase`, `rSqBase` and `rBase` from `SBw + 0`, `SBw + 3`, `SBw + 4` and `cellRb` in `17` steps without touching memory; `letterSetup_runs` is the bundle form.  `ldList_runs_of` is the generic exact-cost `ldList` runner. |
| (2) The zeroing composition, with `Runs`/spec | **DONE.**  `zeroAll_runs` runs three `zero4` blocks at `cb`, `n L + 4` and `n L + 8` (with a reloaded address register between them) in `73` steps; it zeroes the count table and both accumulator regions, leaves `rAdr = n L + 11`, `rTmp = 0`, `rOne = 1`, and changes nothing outside `[cb, cb+4) ∪ [n L+4, n L+12)`. |
| (3) The assembly with `preCodeW` into `GuardIn20W` | **PARTIAL.**  `letterPassAt_runs_frame` adds the memory frame the assembly needs (the library letter-pass had none), and `letterAcc_runs` assembles the three stages at the concrete layout: `Runs letterAccCode st t (16 (n L) + 136 n + 105)`, the built `AccMem` at `n L + 4`/`n L + 8`, the count table zero, the loop registers and a frame outside `[gBase, gBase+L)` and `[cb, cb+4)`.  The `preCodeW` step rebuilding the `GuardIn20W` record is not proved (Section 2). |
| (4) The `(Q)` table and the `56^(L-1)` loop | Not done; still prepared inputs. |
| (5) Drop the prepared inputs and close E43 | Not done: E43 stays OPEN. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `ldList_runs_of`, `letterSetup_runs_of`,
`letterSetup_runs`, `zeroAll_runs`, `letterPassAt_runs_frame`,
`preserves_zero4`, `preserves_zeroAll_of`, `regVal_zeroAll_of`,
`dataDisj_layout`, `letterAcc_runs`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM39.lean` contains:

* **The generic load block.**  `ldList_runs_of` is `ldList_spec` as a `Runs`
  with the exact cost `4 * xs.length + 1` (since `block` costs
  `2 * length + 1` and `ldList xs` has `2 * xs.length` instructions): it
  loads every listed register from its cell and changes no memory.
* **The register setup.**  `letterSetup n L` is the four-pair
  `ldList` from `SBw + 0`, `SBw + 3`, `SBw + 4` and `cellRb`.
  `letterSetup_runs_of` takes the four cell values as hypotheses and returns
  `rCnt = cb`, `rSumBase = n L + 4`, `rSqBase = n L + 8`, `rBase = rb`,
  unchanged memory, in `17` steps; `letterSetup_runs` discharges the cells
  from the guard bundle `GuardIn20W`.
* **The zeroing composition.**  `zeroAll n L` is the five-block sequence
  `load [rAdr, rTmp, rOne]; zero4; load [rAdr]; zero4; load [rAdr]; zero4`.
  `zeroAll_runs` proves it in `73` steps from the bundle and `cb <= n L`:
  the count table at `cb` and the two accumulator regions are zero, the
  address register ends at `n L + 11`, and the only changed cells are in
  `[cb, cb+4) ∪ [n L+4, n L+12)`.
* **The letter-pass memory frame.**  `letterPassAt_runs_frame` is
  `letterPassAt_runs` with one more conclusion: for every word `x` outside
  the count table and the two accumulator regions (stated at the level of
  the `encode` images of the cells), the final memory equals the initial
  memory.  It is proved by carrying the frame through the same outer-loop
  induction as the q44 pass, composing the per-read frame of
  `outerBody_runs_disj`.
* **The assembled pass.**  `letterAccCode n L` is
  `(zeroAll); (letterSetup; letterPass)`.  `letterAcc_runs`, at the concrete
  layout (`LayoutW n L u`, `UWordFits n L`, `17 <= n L`), proves
  `Runs letterAccCode st t (16 (n L) + 136 n + 105)` with
  `AccMem t (n L + 4) (n L + 8) (letterSum rr) (letterSqSum rr)`, the count
  table zero, `regVal t 0 = n`, `regVal t 1 = L`, and the frame outside
  `[gBase, gBase+L)` and `[cb, cb+4)`.  In the frame, the accumulator region
  is handled by the equality of the built and the assumed `AccMem` values,
  not by the zeroing frame.
* **The layout bundle.**  `dataDisj_layout` is the `DataDisj` record of
  `Noisy5BLGuardRAM37` at the concrete layout.

## 2. What remains, and why

The remaining pieces are:

* **The `preCodeW` assembly into the `GuardIn20W` record.**  After
  `letterAcc_runs`, `preCodeW_runs` refills the genome copy and the count
  table and preserves the built accumulators, and `guardIn20W_frame`
  (`Noisy5BLGuardRAM37`) would rebuild every field of the record.  The
  data-level pieces are all available in this packet; the record assembly
  was attempted in this session and abandoned on elaboration cost: the
  `GuardIn20W` record application and the `omega` side conditions around
  `gBaseW`/`GQ` exceeded a 4000000-heartbeat local budget (one build was
  SIGKILLed).  This is a formalization cost, not a mathematical
  obstruction.
* **The `(Q)` table.**  `QTabMem` is a per-group record over `GQ u` groups
  (`9 GQ u` words); building it needs a loop over the reads with a
  monotonically moving group pointer and the per-read letter counts.  No
  `Runs` theorem for it exists.
* **The scratch constants.**  `3481 L`, `59 L`, `bT L u`, `bDen n L`,
  `GB L`, `0`, `1`, `L` are closed arithmetic, but `B2 = 2 * 56 ^ (L - 1)`
  needs an exponentiation loop with `L - 1` multiplications; there is no
  proved `Runs` for that loop.

Because these are inputs of the bundle, the E43 theorem of this packet
covers the letter-accumulator preprocessing and the guard *given* the `(Q)`
table and the scratch constants, not their preprocessing.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet
builds the register setup and the zeroing of the letter accumulators, and
assembles the letter pass with an exact cost and a memory frame, so one
more preprocessing stage is in-program; the `preCodeW` record assembly,
the `(Q)` table and the scratch constants are still missing, so the
milestone item remains open.

STATUS: <<E43 stays OPEN: Noisy5BLGuardRAM39 proves the register setup letterSetup_runs (17 steps), the zeroing composition zeroAll_runs (73 steps) and the letter-pass frame letterPassAt_runs_frame, and assembles them into letterAcc_runs (Runs letterAccCode st t (16 (n L) + 136 n + 105), building AccMem (letterSum rr) (letterSqSum rr) at n L + 4 and n L + 8 with a frame outside [gBase, gBase+L) and [cb, cb+4)); but the assembly with preCodeW rebuilding GuardIn20W is not proved, and the (Q) table and the scratch constants remain prepared inputs, so the E43 theorem including their preprocessing is not proved.>>

## 4. What the verifier checks

[verify_506_guard_q45.py](verify_506_guard_q45.py) parses the sources
(comments stripped, whitespace normalised) and checks the pinned
declarations by exact comparison of their normalised text:

* the exact whole-statement declarations of every theorem of
  `Noisy5BLGuardRAM39` (binders and type up to the proof) and the exact
  bodies of `letterSetup`, `zeroAll` and `letterAccCode`, with a
  completeness check that rejects a new unpinned declaration of any form;
* the exact cost expressions parsed out of the statements: `17` in
  `letterSetup_runs`, `73` in `zeroAll_runs`,
  `16 * (n * L) + 136 * n + 13` in `letterPassAt_runs_frame` and
  `16 * (n * L) + 136 * n + 105` in `letterAcc_runs`;
* the register names and bases: `rCnt`/`rSumBase`/`rSqBase`/`rBase` with
  `cb`/`n L + 4`/`n L + 8`/`rb` in `letterSetup_runs`, and the three
  zeroing regions in `zeroAll_runs`;
* the `AccMem` conclusion of `letterAcc_runs` at `n L + 4`, `n L + 8` with
  `letterSum rr`, `letterSqSum rr`, and its frame shape;
* no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in the module;
* the exact ordered registration list of the `RAM39` lines in
  `AssemblyP1.lean`;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE`
  and `STATUS` line, the `NOTE` cites this note's Section 3, the `STATUS`
  quote is the one in Section 3 and the label is still `OPEN`;
* the note still marks the unfinished pieces as not done (the result rows
  for items (3)-(5), the `preCodeW` assembly, the `(Q)` table and the
  `56^(L-1)` loop);
* a mutation suite (cost, statement, base, definition, registration,
  gap-map and note mutations) is rejected.

It checks no proof term; those are checked by `lake build`.

## Ledger

- **Question.** Can the register setup and the zeroing of the letter
  accumulators be built in-program from the bundle cells, and can the
  letter pass be assembled with an exact cost and a memory frame, as the
  next steps of dropping them from `GuardIn20W` and closing E43?
- **Result.** Yes for the setup, the zeroing, the frame and the assembled
  pass: `letterSetup_runs` (`17` steps), `zeroAll_runs` (`73` steps),
  `letterPassAt_runs_frame` and `letterAcc_runs`
  (`16 (n L) + 136 n + 105` steps, `AccMem (letterSum rr) (letterSqSum rr)`
  at `n L + 4`/`n L + 8`, frame outside the genome and count regions).  The
  `preCodeW` record assembly, the `(Q)` table and the `56^(L-1)` loop are
  not done, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for the module (`lake build
  --wfail` clean for `AssemblyP1.Noisy5BLGuardRAM39` and for
  `AssemblyP1`; every new endpoint reports only subsets of
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  statement-level check of the parsed declarations in the verifier.  Not
  reviewed in this packet.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); in the
  assembled statements the concrete layout `LayoutW n L u`, `UWordFits
  n L` and `17 <= n L`; `zeroAll_runs` additionally assumes `cb <= n L`.
- **Evidence.** [Noisy5BLGuardRAM39.lean](../../AssemblyP1/Noisy5BLGuardRAM39.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q45.py](verify_506_guard_q45.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) Applying `readsFlat_frame` to the whole frame
  term blew the heartbeat budget; the read-region argument is inlined
  instead.  (b) `omega` on goals containing `gBaseW` together with
  materialised `SBw` facts unfolds them to `GQ`/`Nat.log`/`Nat.pow` and
  explodes; every such side condition of the assembled proof was replaced
  by explicit `Nat` inequality chains over materialised layout facts (the
  three small `unfold ...; omega` steps of `dataDisj_layout`, two of them
  unfolding `gBaseW`, stay: there the layout bundle is an opaque hypothesis,
  so `omega` never sees `SBw`).
  (c) The `preCodeW`/`GuardIn20W` record assembly exceeded a
  `4000000`-heartbeat local budget (one build was SIGKILLed); it is left for
  the next packet.  (d) Building the whole `RAM22`-`RAM38` chain one module
  per Lake invocation was required (a single invocation was killed
  earlier).
- **Recommended next packet.** Finish the `preCodeW` assembly into
  `GuardIn20W` using `letterAcc_runs` and `guardIn20W_frame`, keeping every
  `omega` goal free of `gBaseW`/`GQ`; then the `(Q)` table and the
  `56^(L-1)` exponentiation loop, and finally drop the prepared inputs from
  the bundle to close E43.
- **Branch and commit.** `research/506-s50-leanq45-20261220`, based on
  `origin/optimal-noisy` (`243be170` at creation, `108b80c9` merged before
  the final push).

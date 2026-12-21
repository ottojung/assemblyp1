# Independent review of q49: the group body, the group loop and the concrete `(Q)` table builder (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **review of `AssemblyP1/Noisy5BLGuardRAM44.lean`, its eight
registrations in `AssemblyP1.lean`, the q49 note, the q49 verifier and the
E43 gap-map entry; PASS, no repairs required.**  Session 50, 2026-12-21.
Exactly `epsilon = 1/20`; no other noise rate, no `(GUARD)`, Theorem SG/SP,
general lower bound or milestone completion is claimed.

Reviewed: the packet branch `research/506-s50-leanq49-20261221`, tip
`97788430` (based on `9f16670a`, merged with `0e052c9a` at `ab7a9973`).
`origin/optimal-noisy` (`0e052c9a`) was merged into this review branch; it
is already contained, so the merge is a no-op.  q41-q48 and all earlier
stages were already reviewed and are not re-reviewed; the q48 review
([lean-506-guard-q48-review-506.md](lean-506-guard-q48-review-506.md)) is
cited where q49 consumes its statements (`QInv_step`, `qtab_out`,
`qPreCode_runs`, `qReadAdv_runs`).

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 3: exactly `eps = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).  No goal is changed and no general lower bound
is claimed.

Method: every declaration of `Noisy5BLGuardRAM44` was read against what it
is meant to state; the q-chain prefix was rebuilt in this worktree from the
read-only reference prefix (one Lake invocation per module,
`LEAN_NUM_THREADS=1`), then the module, the root and the full library were
built; the axioms of the eight registered endpoints were printed; the
verifier was rerun and attacked with 17 further mutations; the width
bounds, the gap-map entry and the failed-approach record were checked one
by one.

## Verdicts

| Item | Verdict |
|---|---|
| 1. The new module and registrations | **PASS** |
| 2. The claimed root build | **PASS** (the root and the full library built here) |
| 3. What is proved vs not | **PASS** |
| 4. Hypotheses | **PASS** |
| 5. Width and overflow | **PASS** |
| 6. The note, gap map and verifier | **PASS** |
| 7. The failed-approach record | **PASS** |
| 8. Warning-free under `-DwarningAsError=true` | **PASS** |

## 1. The new module and registrations (item 1: PASS)

**The registered endpoints are the intended ones.**  All eight exist, none
is an axiom or reports `sorryAx`, and each reports exactly
`[propext, Classical.choice, Quot.sound]` (printed in this review session):

| Endpoint | Intended statement | Axioms reported |
|---|---|---|
| `RAM44.QInv_frame` | `QInv` is transported across a memory frame that leaves the old table words untouched | `[propext, Classical.choice, Quot.sound]` |
| `RAM44.qBody_runs` | the group body runs in `(16 L + 136) * \|qGroup j\| + 95` steps, advancing `QInv`, `rG` and `rGr`, preserving the read family and the zeroed count table | `[propext, Classical.choice, Quot.sound]` |
| `RAM44.qTabLoad_runs` | the four bundle cells load into `rQBase, rBase, rU2, rAdr` in `17` steps, memory unchanged | `[propext, Classical.choice, Quot.sound]` |
| `RAM44.qTabArith_runs` | the constants are set and `rGt = rGr = GQ u` in `19` steps, memory unchanged | `[propext, Classical.choice, Quot.sound]` |
| `RAM44.qTabLoop_aux` | the loop over `m` remaining groups costs `(16 L + 136) * sum + 96 m + 1` and ends with `QInv (j + m)`, `rGr = 0` | `[propext, Classical.choice, Quot.sound]` |
| `RAM44.qTabLoop_runs` | from `QInv 0`, `rG = 0`, `rGr = GQ u`: `(16 L + 136) * n + 96 * GQ u + 1` steps and `QTabMem` | `[propext, Classical.choice, Quot.sound]` |
| `RAM44.qTabCode_runs` | the concrete builder from the four cells (and `rL`, `rN`): `(16 L + 136) * n + 96 * GQ u + 55` steps, `QTabMem`, zeroed count table | `[propext, Classical.choice, Quot.sound]` |
| `RAM44.qTab_pre_bundle_runs` | `qTabCode_runs` from the `GuardIn20W` record at the concrete layout | `[propext, Classical.choice, Quot.sound]` |

The module has 13 declarations: the eight registered theorems above plus
the definitions `qTabLoop`, `qTabLoad`, `qTabArith`, `qTabCode` and
`qTabArith_length` (`= 9`).  The verifier pins all 13, not only the
registered eight.  Nothing in the module is an `axiom`, `opaque` or
`implemented_by`, and no `sorry`/`admit`/`native_decide`/`unsafe`/`partial`
occurs (verifier and comment-stripped scan).

**The registrations are exactly the eight lines**, in the order the
verifier pins, and `import AssemblyP1.Noisy5BLGuardRAM44` is in the root
(`AssemblyP1.lean:78`).  The root build of Section 2 exercised every line
and each printed exactly `[propext, Classical.choice, Quot.sound]`.

## 2. The claimed root build (item 2: PASS)

`/home/lubko/ap1-506/check` was read only.  Its `.lake/build` has
`Noisy5BLGuardRAM1`-`RAM21` and no `Noisy5BLGuardCost.olean` (only the
`.trace`/`.hash` files), as the note says.  In this worktree I copied
`.lake/build` and `.lake/config`, symlinked the read-only `.lake/packages`,
and built one module per Lake invocation with `LEAN_NUM_THREADS=1` and
about 12.5 GB available memory, checking `free -m` before every build:

* `AssemblyP1.Noisy5BLGuardCost` (84 s);
* `AssemblyP1.Noisy5BLGuardRAM22` to `Noisy5BLGuardRAM43` in dependency
  order (the q-chain is rebuilt because Lake's traces key on the build
  path, not on the copied artifacts; the longest single module was `RAM23`
  at 83 s);
* `AssemblyP1.Noisy5BLGuardRAM44` (26 s);
* `lake env lean -DwarningAsError=true AssemblyP1/Noisy5BLGuardRAM44.lean`
  exited 0 with no diagnostics (Section 8);
* **the library root** `lake build AssemblyP1` exited 0 (`10095 jobs`,
  22 s), and the full default target `lake build` (every submodule of the
  `globs` target) also exited 0 (`10095 jobs`).

The build was interrupted once by the environment (the session backend
failed and the foreground command was killed) and resumed from the modules
already built; this is exactly failed approach (d) of the note.

## 3. What is proved vs not (item 3: PASS)

The note's result table matches the sources:

* **(1) done.**  `qBody_runs` exists with cost
  `(16 * L + 136) * (qGroup n (GQ u) j).card + 95`; its conclusion carries
  `QInv t (qBaseW n L) u rr (j + 1)`, `regVal t rG = j + 1`,
  `regVal t rGr = GQ u - (j + 1)`, the register frame, `ReadsFlat` and
  `CntMem ... 0`.
* **(2) done.**  `qTabLoop_aux` is the induction on `m` with `j + m = GQ u`
  and cost
  `(16 * L + 136) * (∑ i ∈ Finset.range m, (qGroup n (GQ u) (j + i)).card) + 96 * m + 1`;
  `qTabLoop_runs` is the case `j = 0`, `m = GQ u`, using `sum_qGroup_card`
  (with `GQ_pos u`) for `∑ |qGroup j| = n` and `qTabMem_of_QInv` for
  `QTabMem`.
* **(3) done.**  `qTabLoad_runs` (`17`), `qTabArith_runs` (`19`),
  `qTabCode_runs` (`55` total) and `qTab_pre_bundle_runs` (from
  `GuardIn20W`) all exist and build.
* **(4) not done.**  `B2` is still a parameter of `GuardIn20W`, and
  `hAcc`/`hQTab` are still fields of `GuardInW`
  (`AssemblyP1/Noisy5BLGuardRAM30.lean:83-84`) and hence of `GuardIn20W`;
  no structure without them exists, and `qTabCode_runs` does not consume
  them only because the bundle carries them.

No endpoint is claimed that does not build: every declaration of the
module is in the built root.  **E43 stays OPEN**: the gap-map entry keeps
`LABEL: OPEN` and the `STATUS` says the E43 theorem including both
preprocessings is not proved.  Observation, not a q49 defect: the
docstring of the already reviewed `Noisy5BLGuardRAM43` still says
`qBody_runs`/`qTabLoop_runs`/`qTabCode_runs` "are not done", which is stale
after this packet.

## 4. Hypotheses (item 4: PASS)

* **Explicit.**  Every `Runs` theorem has its preconditions as explicit
  binders: `GateFacts n L u`, `LayoutW n L u`, `2 ≤ L`, the state
  `s : State (width n L)`, the read family `rr`, the group index and
  `j < GQ u`, `ReadsFlat`, the register equations (`rG, rGr, rGt, rQBase,
  rNine, rBase, rL, rN, rOne`), `CntMem ... 0`, and the invariant
  `QInv` (or its zero form).  In `qTabLoad_runs`/`qTabArith_runs` the cell
  and register facts are explicit hypotheses.  None is implicit
  (`autoImplicit` is off) and none restates the conclusion.
* **Not vacuous.**  `GuardIn20W` is inhabited: `exists_guardIn20W`
  (`AssemblyP1/Noisy5BLGuardRAM32.lean:650`) produces it (and `SupIn`) at
  `guardState` for every `GateFacts n L u`, `2 ≤ L`, `B2 < 2^width`,
  `g` and `rr`, and `LayoutW n L u` follows from `layoutW_facts`.  Hence
  `qTab_pre_bundle_runs` applies, and its cell hypotheses
  (`hQBase, hMemRb, hU2, hCb, hL, hN, hReads`) are exactly fields of that
  record.  `QInv s ... 0` is inhabited by `QInv_zero`, and the register
  equations are independent coordinates of a state.
* **Not stronger than needed.**  `2 ≤ L` is the scope's read-length
  regime and is used by the layout bounds; `GateFacts`/`LayoutW` are the
  concrete layout hypotheses of the guard; `j < GQ u` is needed for the
  group to be a valid index.

## 5. Width and overflow (item 5: PASS)

All values live in `Word (width n L) = Fin (2 ^ width n L)`, so the
obligations are on the arithmetic before the coercion.  Under the
hypotheses:

* **The largest intermediate bound is `Pw n L ^ 2 < 2 ^ width n L`.**
  It bounds both the new arithmetic and the largest table value:
  - the only arithmetic newly computed by `RAM44` is
    `GQ u = (u + 2) * 6 + 13` in `qTabArith`; the sub-intermediate
    `(u + 2) * 6` is at most `GQ u`, and `GQ u ≤ Pw n L ^ 2`
    (`GQ_le_pw2`) with `Pw n L ^ 2 < 2 ^ width n L` (`LayoutW.hPw2W`);
  - the table values written by the `qBody` read loop are at most
    `n` (cardinality), `n * L` (letter sums, `sumL_le`) and
    `n * (L * L)` (squared sums, `sqL_le`), and `n * L ≤ Pw`,
    `L ≤ Pw` give `n * L ^ 2 ≤ Pw ^ 2`.
* **Addresses.**  Every table address is below
  `qBaseW n L + 9 * GQ u < 2 ^ width n L` (`LayoutW.hQw`, via
  `qtab_out`, `qsum1_fit`, `qsum5_fit`); the read region is below
  `rbW + n L + L < 2 ^ width n L` (`LayoutW.hRbW`, via
  `qstart_reads_fit`); the count table is below `cbW + 4 ≤ 2 ^ width n L`
  (`LayoutW.hCb4`).
* Constants (`1, 0, 9, 6, 13`) and `cbW = 17`, `cellRb` are trivially in
  range.

## 6. The note, gap map and verifier (item 6: PASS)

**The note** ([lean-506-guard-q49-506.md](lean-506-guard-q49-506.md)).
E43 stays OPEN in the opening status, in Section 3 and in the STATUS line;
the unfinished pieces are labelled not done (row (4), the bundle, the
global composition); the proved costs match the sources exactly
(`95 = 1 + 87 + 7`, `55 = 1 + 1 + 17 + 19 + 1 + 15 + 1`, and the loop
`96 m = 95 m + m` dispatches); nothing is claimed beyond the
kernel-checked statements.  Section 5's environment narrative is
consistent with the final state (the reference prefix is missing
`Noisy5BLGuardCost.olean` and stops at `RAM21`); the exact module list
rebuilt across the session is not independently reconstructible, but every
module it names exists in the final build and the root elaborates.

**The gap map** ([m2-gap-map-506.md](m2-gap-map-506.md) entry E43).
Before this review it had exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
`STATUS` line; the `NOTE` cites the q49 note Section 3, the `STATUS` is
that note's STATUS verbatim and the label is `OPEN`.  This review replaces
the `AUDIT`/`AUDIT-STATUS` (which still cited the q48 review) with this
review's; the `NOTE`/`STATUS` stay the q49 note's, with no duplicate line.
`python3 docs/research/verify_506_m2_gap_map.py` reports
`OK: 1376 gap-map checks passed`.

**The verifier** ([verify_506_guard_q49.py](verify_506_guard_q49.py))
passed as delivered: `OK: 51 checks, 16 mutations rejected`.  It parses
the source with comments stripped and whitespace normalised, and pins
**every** declaration of the module by SHA-256 of its normalised statement
(binders and type up to the proof for theorems, the whole body for
definitions), with a completeness check that rejects an unpinned
declaration of any form and a duplicate-name check.  It pins the four
program bodies, the four exact `Runs` costs, the ordered registration list,
the root import, the E43 `NOTE`/`LABEL`/single-line structure, the
`STATUS` equality with the note, the note's not-done markers and the
forbidden tokens.  Its 16 mutations are real: each is applied to actual
source text (the helper refuses a missing pattern) and each is rejected.

I attacked it with 17 further mutations; **13 were rejected** and 4 were
accepted:

* rejected: ten statement-level changes (`qBody_runs` count-table
  hypothesis, `j < GQ u` relaxed to `j ≤ GQ u`, read-family base, the
  `QInv_frame` old-word bound `k < 9 j` relaxed to `k ≤ 9 j`, the
  `qTabLoop_aux` final `rGr`, a weakened `qTabLoop_runs` table conclusion,
  `qTabLoad_runs` memory conclusion dropped, `qTabArith_runs` `rG`,
  `qTabCode_runs` register hypothesis strengthened, `qTab_pre_bundle_runs`
  length hypothesis strengthened), one program mutation (`qTabLoad` cell
  address), one registration order swap and one duplicate E43 `NOTE` line;
* accepted: changing the module's `import` line, changing the E43
  `AUDIT-STATUS` text, changing a cost written in the note's prose, and
  adding a sentence claiming E43 is CLOSED to the note while keeping the
  STATUS line.  The first is caught by the build (the module would not
  resolve `QInv`), the other three are documentation text outside the
  kernel-checked claims.  Optional tightening, not required by this
  packet: pin the module's import list.

`python3 scripts/check-research-docs.py` passes,
`python3 scripts/check-headlines.py` passes (133 explicit theorem
statements; 52 `MainResults` signatures match) and
`python3 paper/test-proof-links.py` passes (12 tests, `OK`).

## 7. The failed-approach record (item 7: PASS)

Each entry is accurate as far as the sources show:

* **(a) The pre-setup invariant passed to `QInv_step`.**  Consistent: the
  final proof carries `QInv` across the setup frame with `QInv_frame`
  (`Noisy5BLGuardRAM44.lean:109-110`) before applying `QInv_step` to the
  post-read-loop frame (`:115-118`).
* **(b) The implicit frame predicate `P`.**  Consistent: `QInv_step` takes
  `{P : ℕ → Prop}` explicitly (`Noisy5BLGuardRAM43.lean:874`) and
  `qBody_runs` supplies `(P := ...)` explicitly (`:116`).
* **(c) `by decide` on `preserves`.**  Consistent with the final proof:
  `qTabLoad_runs` uses `ldList_preserves` plus per-register `decide`
  (`:315-318`), and the `preserves` side conditions are decided at
  concrete registers (`:458-472`).  The exact failing `decide` cannot be
  reconstructed from the final source, but the described replacement is
  what the source does.
* **(d) The prefix build interrupted.**  Verified in this review session:
  the build was killed once with the backend failure and resumed from the
  modules already built.

## 8. Warning-free under `-DwarningAsError=true` (item 8: PASS)

`lake env lean -DwarningAsError=true AssemblyP1/Noisy5BLGuardRAM44.lean`
exits 0 with no diagnostics, so the module is warning-free under
`-DwarningAsError=true` (the build log of `RAM44` is clean as well).  This
is reproducible from the rebuild of this session, not only from the note.

The pre-existing unused-variable warning is real and belongs to the
already reviewed `Noisy5BLGuardRAM43` (`Noisy5BLGuardRAM43.lean:1007`,
`Variable name 'u' is not explicitly referenced`); q49 does not modify
that module and the warning is not re-emitted when the module is imported.
The note's `--wfail` claim about it was not re-run in this session (that
would require forcing a rebuild of `RAM43`), but its two underlying facts
(`RAM43` warns, `RAM44` does not) are each verified.

## Ledger

- **Question.** Is the q49 packet ready: the group body, the group loop and
  the concrete `(Q)` table builder as kernel-checked Lean, honestly
  documented, with a verifier that actually pins the statements?
- **Result.** Yes.  All eight registered endpoints are kernel-checked with
  exactly `[propext, Classical.choice, Quot.sound]`; the module is
  warning-free under `-DwarningAsError=true`; the library root and the
  full library build; the verifier passes (`51` checks, `16` mutations)
  and rejects `13` of `17` further independent mutations; the gap map has
  `1376` checks; E43 stays OPEN with `B2`, `hAcc` and `hQTab` still
  inputs.
- **Epistemic class.** Independent review of kernel-checked Lean plus a
  statement-level verifier check; the statements were read against the
  intent, the proofs were checked by the kernel, not by this review.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
  register and memory preconditions of each `Runs` theorem;
  `GateFacts`/`LayoutW` for the assembled statements.
- **Evidence.** [Noisy5BLGuardRAM44.lean](../../AssemblyP1/Noisy5BLGuardRAM44.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q49.py](verify_506_guard_q49.py),
  [lean-506-guard-q49-506.md](lean-506-guard-q49-506.md),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) The prefix copy does not save a rebuild:
  Lake's traces key on the build path, so the q-chain had to be rebuilt in
  this worktree, one module per invocation.  (b) The first attempt at the
  prefix build was killed together with the session backend; it resumed
  from the modules already built.  (c) Four extra mutations survive the
  verifier (module import, E43 `AUDIT-STATUS`, a cost in the note's prose,
  a contradictory note sentence); they are documentation-level, and
  pinning the import is the only tightening worth considering.
- **Recommended next packet.** As the note says: a reduced bundle without
  `hAcc`/`hQTab`, then `b2Code`, the `(Q)` builder, `letterAccCode;
  preCodeW` to re-establish `GuardIn20W`, and the global E43 theorem with
  an explicit total constant.
- **Branch and commit.** `research/506-s50-leanq49chk-20261221`, based on
  `origin/research/506-s50-leanq49-20261221` (`97788430`); the review note
  and the E43 `AUDIT`/`AUDIT-STATUS` update are committed on the branch.

## Overall

Overall for merge into `optimal-noisy`: **PASS**.

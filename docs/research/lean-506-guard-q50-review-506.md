# Independent review of q50: the reduced bundle and the global E43 theorem (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **review of `AssemblyP1/Noisy5BLGuardRAM45.lean`, its ten
registrations in `AssemblyP1.lean`, the q50 note, the q50 verifier and the
E43 gap-map entry; PASS, no repairs required.**  Session 50, 2026-12-21.
Exactly `epsilon = 1/20`; no other noise rate, no `(GUARD)`, Theorem SG/SP,
general lower bound or milestone completion is claimed.

Reviewed: the packet branch `research/506-s50-leanq50-20261221`, tip
`65bc37f7` (based on `origin/optimal-noisy` and already merged with it once;
`origin/optimal-noisy` at `ba215760` was merged into this review branch).
q41-q49 and all earlier stages were already reviewed and are not re-reviewed
here; the q49 review
([lean-506-guard-q49-review-506.md](lean-506-guard-q49-review-506.md)) is
cited where q50 consumes its statements (`QInv_step`, `qtab_out`,
`qPreCode_runs`, `qReadAdv_runs`, `qTabCode_runs`, `qTabLoop_aux`).

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 3: exactly `eps = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
No goal is changed and no general lower bound is claimed.

Method: every declaration of `Noisy5BLGuardRAM45` was read against what it is
meant to state; the q-chain prefix was rebuilt in this worktree from the
read-only reference prefix `/home/lubko/ap1-506/check` (one Lake invocation
per module, `LEAN_NUM_THREADS=1`, `LAKE_JOBS=1`); the module and the library
root were built; the axioms of the ten registered endpoints were printed; the
q50 verifier was rerun and attacked with 17 further mutations; the cost
arithmetic, the width bounds, the gap-map entry and the failed-approach
record were checked one by one.

## Verdicts

| Item | Verdict |
|---|---|
| 1. The new module and registrations | **PASS** |
| 2. What is proved vs not | **PASS** |
| 3. The claimed cost/total `C` arithmetic | **PASS** |
| 4. Hypotheses | **PASS** |
| 5. Width and overflow | **PASS** |
| 6. The note, gap map and verifier | **PASS** |
| 7. The failed-approach record | **PASS** |
| 8. The root build | **PASS** (the root and its submodules built here) |

## 1. The new module and registrations (item 1: PASS)

**The registered endpoints are the intended ones.**  All ten exist, none is
an axiom or reports `sorryAx`, and each reports exactly
`[propext, Classical.choice, Quot.sound]` (printed in this review session,
both from a standalone `#print axioms` file and from the root build):

| Endpoint | Intended statement | Axioms reported |
|---|---|---|
| `RAM45.GuardIn20W0` | `GuardIn20W` without `hAcc`/`hQTab` | `[propext, Classical.choice, Quot.sound]` |
| `RAM45.GuardIn20W0.toGuardIn20W` | the reduced bundle plus the two table inputs is the full bundle | `[propext, Classical.choice, Quot.sound]` |
| `RAM45.GuardIn20W0.of_mem_eq_at_two` | transport of the reduced bundle across a write at cell `2` | `[propext, Classical.choice, Quot.sound]` |
| `RAM45.qBody_memEqExcept` | the group body changes nothing outside the `(Q)` table and the count table (value part: `qBody_runs`) | `[propext, Classical.choice, Quot.sound]` |
| `RAM45.qTabLoop_aux_frame` | the group loop changes nothing outside those two regions (value part: `qTabLoop_aux`) | `[propext, Classical.choice, Quot.sound]` |
| `RAM45.qTabCode_memEqExcept` | `qTabCode` builds `QTabMem`, zeroes the count table and has that frame; `rL`, `rN` preserved | `[propext, Classical.choice, Quot.sound]` |
| `RAM45.guardIn20W_frame_of` | reassembly of the full `GuardIn20W` from `GuardIn20W0` and the produced tables | `[propext, Classical.choice, Quot.sound]` |
| `RAM45.zeroAll_reduced_runs` | `zeroAll` from `GuardIn20W0` in `73` steps, zeroed count table and accumulators | `[propext, Classical.choice, Quot.sound]` |
| `RAM45.letterAcc_reduced_runs` | the letter pass from `GuardIn20W0`: `16 (nL) + 136 n + 105` steps, `AccMem (letterSum rr) (letterSqSum rr)` | `[propext, Classical.choice, Quot.sound]` |
| `RAM45.e43_global_runsW` | the whole pipeline runs in `K <= 803542 (nL + 1)` and outputs `psiOK` | `[propext, Classical.choice, Quot.sound]` |

The module has 25 declarations (2 structures, 21 theorems, 2 definitions),
all pinned by the verifier, not only the ten registered ones.  Nothing in
the module is an `axiom`, `opaque` or `implemented_by`, and no
`sorry`/`admit`/`native_decide`/`unsafe`/`partial` occurs (verifier and
comment-stripped scan).

**The registrations are exactly the ten lines**, in the order the verifier
pins, and `import AssemblyP1.Noisy5BLGuardRAM45` is in the root
(`AssemblyP1.lean:79`).  The root build of Section 8 exercised every line
and each printed exactly `[propext, Classical.choice, Quot.sound]`.

## 2. What is proved vs not (item 2: PASS)

The note's result table matches the sources:

* **(1) done for the two fields.**  `GuardInW0` has exactly the fields of
  `GuardInW` except `hAcc`/`hQTab`, and `GuardIn20W0` exactly those of
  `GuardIn20W` except them (compared field by field against
  `AssemblyP1/Noisy5BLGuardRAM30.lean:67-119`).  The conversions go both
  ways.  `hAcc`/`hQTab` are still fields of the *full* bundle
  `GuardIn20W` and explicit hypotheses of `GuardIn20W0.toGuardIn20W`, but
  they are not inputs of `e43_global_runsW`: they are conclusions of
  `letterAcc_reduced_runs` (`AccMem`) and `qTabCode_memEqExcept`
  (`QTabMem`), carried to the end of the preprocessing by the later frames.
* **(2) done.**  The four preprocessing passes exist with the costs of
  Section 3, and `preCode` is their exact composition.
* **(3) done.**  `e43_global_runsW` exists with `K <= 803542 (nL + 1)`.
* **(4) not done.**  `GuardIn20W0` still contains the input layout (scratch
  cells, low cells, registers, read family, genome copy via `hGMem`, count
  table via `hCnt`, arithmetic width facts).  No setup program writes them.
  The `B2` word fit is an explicit hypothesis `hfit`, not derived.
  `GateFacts n L u`, `LayoutW n L u` and `gate L u n = true` are arithmetic
  inputs, as in the q49 endpoints.

No endpoint is claimed that does not build: every declaration of the module
is in the built root.  **E43 stays OPEN**: the gap-map entry keeps
`LABEL: OPEN` and its `STATUS` says the layout and the `B2` fit remain
prepared inputs.  This is the same boundary as q49 with `hAcc`/`hQTab`
removed; the note does not claim milestone completion.

## 3. The claimed cost/total `C` arithmetic (item 3: PASS)

Every instruction count was recounted from the composed `Runs` statements:

* `b2Code`: `6 L + 11` (`Noisy5BLGuardRAM41.lean:186`);
* `zeroAll`: `13 + 15 + 5 + 15 + 5 + 15` plus five `Runs.seq` overheads
  `= 68 + 5 = 73` (three loads `4 * length + 1`, three `zero4` at `15`);
* `letterAcc`: `1 + 73 + (1 + 17 + (16 nL + 136 n + 13)) = 16 nL + 136 n + 105`
  (`letterSetup_runs_of` is `17`, `letterPassAt_runs_frame` is
  `16 nL + 136 n + 13`);
* `qTabCode`: `1 + (1 + 17 + 19) + (1 + 15 + ((16 L + 136) n + 96 GQ u + 1))
  = (16 L + 136) n + 96 GQ u + 55` (`qTabLoad_runs` `17`, `qTabArith_runs`
  `19`, `zero4_runs` `15`, `qTabLoop_aux` `(16 L + 136) n + 96 GQ u + 1`);
* `preCodeW`: `30 L + 43` (`Noisy5BLGuardRAM36.lean:620`);
* `preCode`: three `Runs.seq` overheads plus the four costs
  `= 32 nL + 272 n + 96 GQ u + 36 L + 217`; the `ring` identity in the proof
  is exactly `3 + (6 L + 11) + (16 nL + 136 n + 105) +
  ((16 L + 136) n + 96 GQ u + 55) + (30 L + 43)`;
* the guard: `Kg <= 800008 (nL + 1)` (`e43_after_pre_runs`,
  `Noisy5BLGuardRAM35.lean:227`, whose total is `1 + Kpre + Kg`);
* total: `K = 1 + Kpre + Kg <= 1 + 3533 (nL + 1) + 800008 (nL + 1)
  <= 803542 (nL + 1)` because `nL + 1 >= 1` and `3533 + 800008 = 803541`.

`pre_cost_bound`: with `u <= n`, `GQ u = 6 u + 25 <= 6 n + 25`, so
`32 nL + 272 n + 96 GQ u + 36 L + 217 <= 32 nL + 848 n + 36 L + 2617
<= 916 nL + 2617 <= 3533 nL + 3533` using `n, L <= nL` (for `nL >= 1`).
An independent finite scan for `1 <= n, L <= 399` with `u = n` (the worst
case) found the maximum of the left side minus the right side at `-3533`
(at `n = L = 1`), i.e. the inequality never comes close to failing; the
scan is evidence only, the proof is Lean's `omega`.  The constant `3533` is
deliberately loose (`3533 = 916 + 2617`), and `803542` is exactly
`1 + 3533 + 800008`, so the claimed total is arithmetically exact.

## 4. Hypotheses (item 4: PASS)

* **Explicit.**  Every `Runs` theorem has its preconditions as explicit
  binders: `GateFacts n L u`, `LayoutW n L u`, `2 <= L`, the state, the read
  family, the register equations, the cell equations, `CntMem ... 0`,
  `QInv`, and in `e43_global_runsW` also `hfit`, `hu3`, `hu6`, `hgate` and
  `GuardIn20W0`.  `autoImplicit` is off in the module.  No hypothesis
  restates the conclusion.
* **Not vacuous.**  `GuardIn20W0` is inhabited: `exists_guardIn20W`
  (`Noisy5BLGuardRAM32.lean:650`) produces `GuardIn20W` at `guardState`
  for any `B2 < 2^width`, and `GuardIn20W.toGuardIn20W0` reduces it;
  `exists_guardIn20W_small` does so for `B2 = 2 * 56^(L-1)` when `L <= 17`,
  where `b2_lt_width` also gives `hfit`.  With `gate L u n = true`,
  `L >= 2`, `u >= 6` and large enough `n`, every hypothesis of
  `e43_global_runsW` is simultaneously satisfiable.  `QInv_zero` inhabits
  the loop invariant, and the register/cell hypotheses are independent
  coordinates of a state.
* **Not stronger than needed.**  `2 <= L` is the scope's read-length
  regime; `hu3`/`hu6` are inherited from `e43_runsW` (the guard's own
  parameters); `hfit` is needed by `b2Code_runs` and is honestly kept as a
  hypothesis.  `letterAcc_reduced_runs` fixes `B2 = 2 * 56^(L-1)` although
  the letter pass does not use `B2`; that is a harmless specialisation to
  the value the pipeline has at that point, not an extra assumption on the
  pipeline.

## 5. Width and overflow (item 5: PASS)

All values live in `Word (width n L) = Fin (2 ^ width n L)`, so the
obligations are on the arithmetic before the coercion.  Under the
hypotheses:

* **The largest value the pipeline handles is `B2 = 2 * 56^(L-1)`**, and it
  is bounded only by the explicit `hfit : 2 * 56^(L-1) < 2^width`.  It is
  genuinely large: at `L = 17` it is about `1.87 * 10^28`, larger than
  `Pw n L ^ 2`.  `b2_lt_width` (`Noisy5BLGuardRAM15.lean:256`) proves
  `hfit` for `L <= 17`; for `n = L` a finite computation shows the fit
  first fails at `L = 40`, so `L <= 17` is a sufficient, conservative
  branch.  No general discharge is claimed.
* **The largest arithmetic intermediate newly bounded in this module is
  `u + 34`**, bounded through `Pw`: `u + 34 <= Pw + Pw <= Pw ^ 2 <
  2 ^ width` (`GateFacts.huP`, `h235`, `LayoutW.hPP`, `hPw2W`).  `Pw ^ 2`
  is the largest guard intermediate, as in the q49 review.
* **Addresses.**  `rb + iL + j < 2^width` and `gb + j < 2^width` from
  `GuardIn20W0.hRbW`/`hGbW`; `gBase + 2L < 2^width` from `hGw`;
  `qBase + 9 GQ u < 2^width` from `hQw`; `nL + 12 < 2^width` from `hAccW`;
  `cb + 4 <= 2^width` from `hCb4`; scratch cells `SBw + k` (`k < 32`) from
  `SBw_add_lt_width`; low cells `k < 17` from `lt_pow_width`.
* The `B2` write into cell `2` is the only write of `B2`, and cell `2` is
  outside every bundle region (all are `>= 17`), which is why
  `GuardIn20W0.of_mem_eq_at_two` suffices.

## 6. The note, gap map and verifier (item 6: PASS)

**The note** ([lean-506-guard-q50-506.md](lean-506-guard-q50-506.md)).
E43 stays OPEN in the opening status, in Section 3 and in the `STATUS`
line; the unfinished pieces are labelled not done (row (4), Section 2);
the proved costs match the sources exactly; the `L <= 17` branch is named
as the only proved discharge of `hfit`; nothing is claimed beyond the
kernel-checked statements.  Section 5's environment narrative matches what
was rebuilt here (the reference prefix stops at `RAM21`).

**The gap map** ([m2-gap-map-506.md](m2-gap-map-506.md) entry E43).
Before this review it had exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
`STATUS` line; the `NOTE` cites the q50 note Section 3, the `STATUS` is
that note's `STATUS` verbatim and the label is `OPEN`.  This review
replaces the `AUDIT`/`AUDIT-STATUS` (which cited the q49 review) with this
review's; the `NOTE`/`STATUS` stay the q50 note's reviewed ones, with no
duplicate line.  `python3 docs/research/verify_506_m2_gap_map.py` reports
`OK: 1387 gap-map checks passed`.

**The verifier** ([verify_506_guard_q50.py](verify_506_guard_q50.py))
passed as delivered: `OK: 60 checks, 14 mutations rejected`.  It parses the
source (comments stripped, whitespace normalised) and pins **every** one of
the 25 declarations of the module by SHA-256 of its normalised statement
(binders and type up to the proof for theorems, the whole body for
definitions), with a completeness check that rejects an unpinned
declaration of any form and a duplicate-name check.  It pins the two
program bodies, the three exact `Runs` costs, the `803542` constant, the
ordered registration list, the root import, the E43 `NOTE`/`LABEL`/
single-line structure, the `STATUS` equality with the note, the note's
not-done markers and the forbidden tokens.  Its 14 mutations are real:
each is applied to actual source text (the helper refuses a missing
pattern) and each is rejected.

I attacked it with 17 further mutations; **14 were rejected** and 3 were
accepted:

* rejected: eleven statement-level changes (`qBody_memEqExcept` count-table
  conclusion `0 -> 1`, `j < GQ u -> j <= GQ u`; `qTabLoop_aux_frame` final
  `rGr 0 -> m`, count-table exception dropped; `qTabCode_memEqExcept` `rN`
  preservation dropped; `guardIn20W_frame_of` conclusion `GuardIn20W ->
  GuardInW`; `e43_global_runsW` `hfit -> True`; `of_mem_eq_at_two`
  `x != 2 -> x != 3`; `GuardInW0.hCnt` weakened; `pre_cost_bound` constant
  `3533 -> 3532`; `letterAcc_reduced_runs` squared-sum conclusion
  weakened), one program mutation (`preCode`: `qTabCode`/`preCodeW`
  swapped), one registration swap (`zeroAll`/`letterAcc`) and one gap-map
  structural mutation (`NOTE` line removed);
* accepted: changing the E43 `AUDIT-STATUS` text (documentation, not
  pinned), changing a cost written in the note's prose (`803542 ->
  803541`), and adding a sentence claiming E43 is CLOSED to the note while
  keeping the `STATUS` line.  These are documentation text outside the
  kernel-checked claims; pinning the `AUDIT-STATUS` or the note's prose
  constant would be an optional tightening, not required by this packet.

`python3 scripts/check-research-docs.py` passes,
`python3 scripts/check-headlines.py` passes (133 explicit theorem
statements; 52 `MainResults` signatures) and
`python3 paper/test-proof-links.py` passes (12 tests, `OK`).

## 7. The failed-approach record (item 7: PASS)

Each entry is accurate as far as the sources show:

* **(a) The two-exception composite frame is false.**  Consistent: the
  final composite frames have the `(Q)` table as an explicit exception
  (`qTabCode_memEqExcept`, `guardIn20W_frame_of`, the `hCompFrame` of
  `e43_global_runsW`), because the builder writes the table.
* **(b) `omega`/`nlinarith` on the final arithmetic.**  Consistent with
  the final proof: `pre_cost_bound` isolates the arithmetic in a small
  context, and the total is finished by explicit `Nat.add_le_add` and
  `ring` steps.
* **(c) The first reassembly omitted the table exception and the table
  preservation.**  Consistent: the final reassembly takes the `(Q)`-table
  exception as a frame hypothesis and receives `QTabMem` from the builder;
  the composite frame applies the letter-pass frame at cells outside the
  table.

The exact failing proof states cannot be reconstructed from the final
source, but nothing in the record contradicts it.

## 8. The root build (item 8: PASS)

`/home/lubko/ap1-506/check` was read only.  Its `.lake/build` stops at
`Noisy5BLGuardRAM21` for the q-chain, as the note says.  In this worktree I
copied `.lake/build` and `.lake/config` (about 1 GB), symlinked the
read-only `.lake/packages`, and built one module per Lake invocation with
`LEAN_NUM_THREADS=1` and `LAKE_JOBS=1`, checking memory first:

* `AssemblyP1.Noisy5BLGuardCost` (79 s) and `Noisy5BLGuardRAM22` to
  `Noisy5BLGuardRAM44` in dependency order (all succeeded; an earlier
  `RAM22` attempt was killed by the environment's memory pressure before
  this review branch had built anything, and was retried successfully);
* `AssemblyP1.Noisy5BLGuardRAM45` (42 s);
* `lake env lean AssemblyP1/Noisy5BLGuardRAM45.lean` produces no
  diagnostics, so the module is warning-free;
* **the library root** `lake build AssemblyP1` exited 0 (`10096 jobs`) and
  every registered endpoint reports exactly
  `[propext, Classical.choice, Quot.sound]`.

The only warning seen is the pre-existing unused-variable warning of the
already reviewed `Noisy5BLGuardRAM43` (`Noisy5BLGuardRAM43.lean:1007`);
q50 does not modify that module and `RAM45` itself is warning-free.

## Ledger

- **Question.** Is the q50 packet ready: the reduced bundle without
  `hAcc`/`hQTab`, the `(Q)`/letter/genome preprocessings composed, and the
  global E43 theorem with an explicit total constant, honestly documented,
  with a verifier that actually pins the statements?
- **Result.** Yes.  All ten registered endpoints are kernel-checked with
  exactly `[propext, Classical.choice, Quot.sound]`; the module is
  warning-free; the library root builds (`10096` jobs); the verifier passes
  (`60` checks, `14` mutations) and rejects `14` of `17` further
  independent mutations; the gap map has `1387` checks; E43 stays OPEN with
  the input layout, `hCnt`/`hGMem` and the `B2` word fit still prepared
  inputs and no setup program formalized.
- **Epistemic class.** Independent review of kernel-checked Lean plus a
  statement-level verifier check; the statements were read against the
  intent, the proofs were checked by the kernel, not by this review.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
  register and memory preconditions of each `Runs` theorem;
  `GateFacts`/`LayoutW` for the assembled statements; the `B2` word fit
  `hfit`.
- **Evidence.** [Noisy5BLGuardRAM45.lean](../../AssemblyP1/Noisy5BLGuardRAM45.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q50.py](verify_506_guard_q50.py),
  [lean-506-guard-q50-506.md](lean-506-guard-q50-506.md),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) An early `RAM22` build was killed by the
  shared machine's memory pressure; it was retried in the foreground after
  checking `free -m`.  (b) Three documentation-level mutations survive the
  verifier (E43 `AUDIT-STATUS` text, a cost in the note's prose, a
  contradictory note sentence); they are outside the kernel-checked
  claims.
- **Recommended next packet.** As the note says: formalize the outer setup
  program that writes `GuardIn20W0`'s layout from the raw input, drop
  `hCnt`/`hGMem` from the reduced bundle (both are rebuilt), and discharge
  the `B2` word fit (or restrict to the `L <= 17` branch where
  `b2_lt_width` applies).
- **Branch and commit.** `research/506-s50-leanq50chk-20261221`, based on
  `origin/research/506-s50-leanq50-20261221` (`65bc37f7`), merged with
  `origin/optimal-noisy` (`ba215760`); the review note and the E43
  `AUDIT`/`AUDIT-STATUS` update are committed on the branch.

## Overall

Overall for merge into `optimal-noisy`: **PASS**.

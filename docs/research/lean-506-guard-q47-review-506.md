# Independent review of q47: the `56^(L-1)` loop and the start of the `(Q)` table (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **review of `AssemblyP1/Noisy5BLGuardRAM41.lean`,
`AssemblyP1/Noisy5BLGuardRAM42.lean`, their registrations in
`AssemblyP1.lean`, the q47 note, the q47 verifier and the E43 gap-map
entry; PASS with repairs R1-R3** (documentation and verifier repairs
applied on the review branch
`research/506-s50-leanq47chk-20261220`; no Lean statement changed).
Session 50, 2026-12-20.  Exactly `epsilon = 1/20`; no other noise rate, no
`(GUARD)`, Theorem SG/SP, general lower bound or milestone completion is
claimed.

Reviewed: branch `research/506-s50-leanq47-20261220`, tip `0bbb70be`
(`c20a2c45` the `56^(L-1)` loop, `457ba6d5`/`18d9b104` the `(Q)` read loop
and cardinality block, `0bbb70be` the note, verifier and gap-map entry).
q46 and earlier stages were already reviewed and merged (`leanq46chk`,
PASS with repairs R1-R3, merge 373) and are not re-reviewed here; only the
library statements q47 consumes are checked.  `origin/optimal-noisy` is
`b80718d2`, an ancestor of the packet branch, so the required merge is a
no-op; `git merge-tree --write-tree origin/optimal-noisy HEAD` is clean.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 3: exactly `eps = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).  No goal is changed and no general lower bound
is claimed.

Method: every declaration of the two new modules was read against what it
is meant to state; the imported prefix, both new modules and the library
root were built with the Lean frontend (one module per invocation, see
Section 4); the axioms of every theorem of the two modules were printed;
the verifier was rerun and attacked with 17 further mutations; a
kernel-checked instance file was added for the one new endpoint whose
hypotheses need concrete data; the width bounds and the failed-approach
record were checked one by one.

## Verdicts

| Item | Verdict |
|---|---|
| 1. The new modules and registrations | **PASS** |
| 2. The `(Q)` group loop work | **PASS with repairs R1** |
| 3. The bundle: `hAcc`/`hQTab`, `B2`, E43 OPEN | **PASS** |
| 4. The environment caveat | **PASS** (the root built in this review session) |
| 5. Hypotheses | **PASS** (instance file added) |
| 6. Width and overflow | **PASS** |
| 7. The note, gap map and verifier | **PASS with repairs R2** |
| 8. The failed-approach record | **PASS with repairs R3** |

## 1. The new modules and registrations (item 1: PASS)

**The registered endpoints are the intended ones.**  All 13 of them exist,
and none is an axiom or reports `sorryAx`:

| Endpoint | Intended statement | Axioms reported |
|---|---|---|
| `RAM41.b2Body_runs` | one loop iteration: `rAccB := a * 56`, `rKB := k`, 5 steps, frame outside `[rKB, rAccB]`, memory untouched | `[propext, Classical.choice, Quot.sound]` |
| `RAM41.b2Loop_runs` | countdown loop from `rKB = k`, `rAccB = a`: `6 k + 1` steps, `rKB = 0`, `rAccB = a * 56 ^ k`, other registers framed, memory untouched | `[propext, Classical.choice, Quot.sound]` |
| `RAM41.b2Code_runs` | the whole `B2` program: `6 L + 11` steps, `rAccB = 2 * 56 ^ (L-1)`, that value stored in cell `2`, registers `0`/`1` preserved, memory outside cell `2` unchanged | `[propext, Classical.choice, Quot.sound]` |
| `RAM41.b2Code_runs_small` | the same at the concrete width under `2 <= L <= 17` | `[propext, Classical.choice, Quot.sound]` |
| `RAM42.sum_readGroup` | a sum over a group's consecutive read indices is the `Finset` sum over `qGroup n G j` | `[propext, Classical.choice, Quot.sound]` |
| `RAM42.sumL_groupReads` | `sumL (groupReads rr j) a = groupLetterSum rr (qGroup n (GQ u) j.val) a` | `[propext, Classical.choice, Quot.sound]` |
| `RAM42.sqL_groupReads` | the same for the squared counts | `[propext, Classical.choice, Quot.sound]` |
| `RAM42.sumL_read_fit` | one more read keeps the letter sum in a word | `[propext, Classical.choice, Quot.sound]` |
| `RAM42.sqL_read_fit` | one more read keeps the squared sum in a word | `[propext, Classical.choice, Quot.sound]` |
| `RAM42.readLoop_runs` | the read loop over `full`: `(16 L + 136) * full.length + 1` steps, accumulators `sumL full`/`sqL full`, count table zeroed, frame outside the count/sum/square cells | `[propext, Classical.choice, Quot.sound]` |
| `RAM42.groupReads_length` | `(groupReads rr j).length = qStop - qStart` | `[propext, Quot.sound]` |
| `RAM42.groupReads_get` | the `k`-th group read is `rr (qStart + k)` | `[propext, Quot.sound]` |
| `RAM42.qCardBlock_runs` | `rCard = (qGroup n (GQ u) j).card`, `rTmp = qStart`, `rTmp2 = qStop`, 15 steps | `[propext, Classical.choice, Quot.sound]` |

Every theorem of both modules, not only the
registered ones, was axiom-checked; the unregistered helpers
(`qTabMem_iff`, `mem_of_memVal`, `b2Setup_length`, `b2Body_length`,
`b2Store_length`, `qCardBlock_length`) also report only subsets of
`[propext, Classical.choice, Quot.sound]` (the `_length` theorems report
`[propext]`).

**The statements are the intended ones.**

* `b2Setup`, `b2Body`, `b2Loop`, `b2Store` and `b2Code` are the expected
  programs (`rOne := 1`, `rKB := rL - rOne`, `rC56 := 56`, `rAccB := 2`;
  multiply and decrement; countdown loop; `rAdr := 2`, store; their
  sequence).  `b2Code` computes exactly the `B2 = 2 * 56 ^ (L - 1)` that
  `SupIn.hB2` (cell `2`) and the `GuardCost` denominators use.
* The costs are exact for the `Runs` model of
  [CleanRAMMachine.lean](../../AssemblyP1/CleanRAMMachine.lean) (every
  primitive instruction and every control dispatch is counted): a block of
  `m` instructions costs `2 m + 1` (`block_runs`), so the setup block is
  `9`, one body is `5`, the loop is `6 k + 1` (`k` dispatches plus `k`
  bodies plus the final test), and
  `1 + 9 + (1 + (6 (L - 1) + 1) + 5) = 6 L + 11`.  In `readLoop_runs` each
  read is `1 + (16 L + 135) = 16 L + 136` and the final test is `1`, giving
  `(16 L + 136) * full.length + 1`; `qCardBlock_runs` is `2 * 7 + 1 = 15`.
* `sum_readGroup` is the intended `Finset.sum_bij` along
  `i ↦ i - qStart`; `sumL_groupReads`/`sqL_groupReads` are its two
  instantiations for `readCount` and `readCount ^ 2`.
* `readLoop_runs` concludes: `rI = 0`, `rPtr = start + full.length * L`,
  `AccMem` with exactly `sumL full`/`sqL full`, the count table zeroed,
  `rOne`/`rCnt`/`rSumBase`/`rSqBase`/`rL`/`rN` preserved and memory
  unchanged outside the count, sum and square cells.  That is the intended
  accumulator loop.

**The registrations are exactly the 13 lines.**  `AssemblyP1.lean` imports
both modules and registers 4 `RAM41` and 9 `RAM42` endpoints; no other line
mentions either module.  The root build (Section 4) exercised every one of
them.

One observation, not a defect: `b2Code_runs` preserves only registers `0`
and `1` (`rN` and `rL`) and it clobbers `rOne = 2`, `rKB = 8`, `rAccB = 9`,
`rC56 = 10` and `rAdr = 18`, which the surrounding guard also uses.  The
endpoint is honest about this, and the note says `B2` is not yet fed into
the bundle, so the register discipline of an eventual insertion is future
work.

## 2. The `(Q)` group loop work (item 2: PASS with repairs R1)

**What is proved in the repository.**  Only these `(Q)` pieces are in
`Noisy5BLGuardRAM42`: the group read family (`groupReads`,
`groupReads_length`, `groupReads_get`), the group-sum identity
(`sum_readGroup`, `sumL_groupReads`, `sqL_groupReads`), the word-fit
lemmas (`sumL_read_fit`, `sqL_read_fit`), the read loop
(`readLoop_runs`) and the cardinality block (`qCardBlock_runs`).

**What is not proved.**  The group register setup, the eight-word zeroing,
the cardinality store, the pointer advance (`rG += 1`, `rGptr += 9`,
`rGr -= 1`), the invariant `memVal st (qbase + k) = qOff u rr k` for
`k < 9 j` and the `QTabMem` assembly via `qOff_card`/`qOff_sum`/`qOff_sq`
are **not** in the module.  There is no `qTabLoop_runs` and no group body.
`qOff` and the three assembly lemmas do exist in
`Noisy5BLGuardRAM30`, so the planned assembly is plausible, but nothing of
it is claimed.  The note says exactly this (its result row (1), Section 2
and the STATUS).

**No endpoint is claimed that does not build.**  The root build of
Section 4 checks every registered endpoint, and the two modules contain no
`qTabLoop_runs`.

**R1.**  The module docstring of `Noisy5BLGuardRAM42` claimed a
`qTabLoop_runs` "over all `GQ u` groups, zeroing each group's words,
storing its cardinality and running its read loop, and establishing
`QTabMem` at the end", and that the module "builds that table".  Neither
exists.  The docstring now lists only what is there and says that the group
loop and the `QTabMem` assembly remain for a later packet.  No statement
changed.

## 3. The bundle (item 3: PASS)

The note says exactly the required three things, and they are true in the
sources:

* **`hAcc`/`hQTab` are still inputs.**  Both are fields of `GuardInW`
  (`AssemblyP1/Noisy5BLGuardRAM30.lean:83-84`), hence of `GuardIn20W`; no
  structure without them is assembled anywhere.
* **`B2` is not yet fed from the `56^(L-1)` loop.**  `B2` is a parameter of
  `GuardInW`/`GuardIn20W` and of `SupIn` (`Noisy5BLGuardRAM15.lean:220`),
  where `SupIn.hB2 : memVal st 2 = B2`.  `b2Code_runs` is proved but no
  theorem connects it to the bundle.
* **E43 stays OPEN.**  The gap-map entry keeps `LABEL: OPEN` and its
  STATUS says the E43 theorem including the `(Q)` table preprocessing is
  not proved.

## 4. The environment caveat (item 4: PASS)

The note states the limitation plainly: "the library root `AssemblyP1`
cannot be built in this environment without rebuilding the q39/q40
modules (an earlier attempt to build q40 was killed for memory)", and it
does **not** claim a root build - it says the root registration lines are
not yet exercised by a root build there.  It also says which modules were
built individually.  That is the right way to record it.

**In this review session.**  The shared prefix `/home/lubko/ap1-506/check`
was not usable as-is: its `.lake/build` stops at `Noisy5BLGuardRAM21`
(oleans from 2026-12-15 to 12-18), several of them are stale
(`Noisy5BLGuardRAM5` and `RAM12`-`RAM18` were built before their last
source change), and `Noisy5BLGuardCost`, `RAM39` and `RAM40` are missing.
I did not touch it; I copied `.lake/build` and the config into my worktree,
symlinked its read-only `.lake/packages`, and rebuilt the stale prefix
`RAM5`-`RAM40` (36 modules) plus `Noisy5BLGuardCost` in my own output
directory, one module per Lean invocation, with `LEAN_NUM_THREADS=1` and a
memory guard (13 GB were available; no build in that sequence was killed).
Then `Noisy5BLGuardRAM41`, `Noisy5BLGuardRAM42` and finally the root
`AssemblyP1.lean` built cleanly (exit 0, 1742 output lines, no error, all
`#print axioms` lines only subsets of
`[propext, Classical.choice, Quot.sound]`).

So the packet's OOM record is not contradicted - it was a memory event of
that session - but the inability to build the root is not a property of the
code, and in this session the root did build.  Lake itself was not used for
the modules because its trace cache keys on the absolute source path, so a
copied `.lake/build` is always stale; the Lean frontend was invoked
directly with the same `LEAN_PATH` and `-DautoImplicit=false`.  This is a
build-method difference, not a weaker check: the root file was fully
elaborated.

## 5. Hypotheses (item 5: PASS)

* `b2Code_runs_small` has `hL2 : 2 <= L`, `hL17 : L <= 17`,
  `s : State (width n L)` and `hL : regVal s rL = L`.  They are inhabited
  at `n = 2`, `L = 2` by
  [verify_506_guard_q47_review_instance.lean](verify_506_guard_q47_review_instance.lean):
  a concrete state with `rL` holding `2` (and zero elsewhere), and the
  endpoint applied to it.  The file is kernel-checked.
* `b2Code_runs` needs `1 <= L` for the cost arithmetic
  (`6 (L - 1) + 1` is `6 L - 5` only under `L >= 1`), `56 < 2 ^ w` for the
  immediate `56`, and `2 * 56 ^ (L-1) < 2 ^ w` for the loop fit; all three
  are needed and none is vacuous (`b2Code_runs_small` discharges them at
  the concrete width).
* `b2Loop_runs`'s `hFit : forall i <= k, a * 56 ^ i < 2 ^ w` is exactly the
  family needed by the induction (the product after `i` steps), and it
  holds in the use case.
* `readLoop_runs`'s bounds are the ones the layout supplies:
  `hstartB` mirrors `GuardIn20W.hRbW : rb + n L + L < 2^width` (with
  `full.length <= n`), `hCS`/`hCQ`/`hSQ`/`hdisjRead` are the cell
  disjointness of the count, sum, square and read regions, `hFullN` feeds
  the two fit lemmas, and `hCnt0`/`hAcc0`/`hReads0` are the zeroed table,
  zeroed accumulators and the read list.  They are mutually satisfiable in
  the guard layout and none is trivially true.
* `sumL_read_fit` takes `hLa : LayoutW` (for `Pw + Pw <= Pw^2` and
  `Pw^2 < 2^width`); `sqL_read_fit` does not need it and does not take it -
  the hypotheses are not stronger than needed there.
* Minor observation: `qCardBlock_runs` takes `_hLa : LayoutW n L u` but
  never uses it.  It is harmless (it weakens the statement), and it was
  left unchanged rather than churn a registered statement.

## 6. Width and overflow (item 6: PASS)

Every intermediate stays below the machine width.

* `Noisy5BLGuardRAM41`, `b2Code_runs`: the largest value is the stored
  product `2 * 56 ^ (L - 1)` (the loop's `a * 56 ^ i` are all bounded by
  it under `hFit`).  `rKB = L - 1 < 2 ^ w` because `L = regVal s rL < 2 ^ w`
  already follows from `hL`.
* `Noisy5BLGuardRAM41`, `b2Code_runs_small`: with `L <= 17` the largest
  intermediate is `2 * 56 ^ 16 = 18708476716210578622892736512`, and
  `2 * 56 ^ 16 < 2 ^ 128 <= 2 ^ (width n L)` (`width_ge_128`).
* `Noisy5BLGuardRAM42`, `readLoop_runs`: the letter-sum accumulator plus
  one read is at most `Pw + Pw <= Pw^2`, the squared one at most
  `Pw^2 + Pw^2 <= Pw^3`, and `Pw^3 < 2 ^ width` (`GateFacts` and
  `pw_pow_lt_width`); the addresses are the read end
  `start + full.length * L + L < 2^width` (hypothesis) and the cells
  `cb/sb/qb + 4 <= 2^width`.  The largest intermediate is
  `Pw n L ^ 3 = (2 ^ (W n L)) ^ 3 < 2 ^ (width n L)`.
* `Noisy5BLGuardRAM42`, `qCardBlock_runs`: `j * n` and `(j + 1) * n` are at
  most `Pw^2 * Pw = Pw^3 < 2^width`, and the difference is at most `n`.
  The largest intermediate is `(j + 1) * n <= Pw n L ^ 3`.

## 7. The note, gap map and verifier (item 7: PASS with repairs R2)

**The note.**  E43 stays OPEN everywhere (opening status, Section 3,
STATUS); the unfinished parts are labelled not done (result rows (1), (3),
(4), the group loop and the `QTabMem` assembly in Section 2, the Ledger's
recommended next packet); nothing in it is claimed beyond what is proved.
The environment limitation is recorded as a limitation (Section 4).  I
found no overclaim in the note itself.

**The gap map.**  Entry E43 has exactly one `AUDIT`, `AUDIT-STATUS`,
`NOTE` and `STATUS`; the `NOTE` cites the q47 note Section 3, the `STATUS`
is that note's STATUS and the label is `OPEN`.  This review replaces the
`AUDIT`/`AUDIT-STATUS` (which still cited the q46 review) with the q47
ones; the `NOTE`/`STATUS` stay the q47 note's, with no duplicate line.
`python3 docs/research/verify_506_m2_gap_map.py` checks the status quotes
against their cited sections.

**The verifier.**  `verify_506_guard_q47.py` passed as delivered (66
checks, 33 mutations).  Its checks do parse the declarations instead of
matching substrings, but they were incomplete: of the 21 declarations of
`Noisy5BLGuardRAM42` only 5 had their statement pinned (and 3 of 17 in
`Noisy5BLGuardRAM41`); the rest were checked by name only, and the cost
checks were substring tests (`cost in signature`) rather than exact ones.
I attacked it with 17 further mutations, including statement-level ones:
16 of 17 survived, among them

* `sumL_read_fit` with `<` weakened to `<=` (a registered endpoint!),
* `sqL_read_fit` with the square dropped,
* `groupReads_length` without `qStart` and `groupReads_get` without `k`,
* `QTabMemAt` with the squared-sum offset `+5` changed to `+6`,
* `qTabMem_iff` with `forall` changed to `exists`,
* `mem_of_memVal` with a changed conclusion,
* the body of `groupReads`,
* `qCardBlock_length` and `b2Setup_length` with changed values,
* one of several occurrences of a cost in the note.

**R2.**  Every declaration of both modules is now pinned exactly -
statements (binders and type up to the proof) for every theorem, bodies for
`QTabMemAt` and `groupReads` - and the `Runs` cost is extracted with a
regular expression and compared exactly (no substring test).  The note's
cost tokens are pinned with exact occurrence counts on the
whitespace-normalised note.  The mutation suite grew from 33 to 42 (80
checks) and includes statement mutations for the newly pinned
declarations; the 17-mutation attack now rejects 12.  The 5 survivors are
documented, not silent: one of several occurrences of a cost in the note
(the pin counts exact occurrences of the backticked token), removing an
`import` line, lowering a heartbeat
budget, changing a module docstring and changing the gap-map
`AUDIT-STATUS` (the last is checked by `verify_506_m2_gap_map.py` instead);
the import and the docstring are caught by the build or are prose, not
statements.

## 8. The failed-approach record (item 8: PASS with repairs R3)

* **(a) Heartbeat budget inside the induction.**  Supported by the
  sources: `sumL_read_fit` and `sqL_read_fit` exist as separate lemmas and
  `readLoop_runs` uses them for the per-read fits
  (`hcsB`/`hqsB`), with `set_option maxHeartbeats 1200000` on
  `readLoop_runs`.
* **(b) The 4000000 draft.**  The final sources show `4000000` on
  `sumL_read_fit` and `1200000` on `readLoop_runs`, so the original wording
  ("the final proof stays at 1200000") hid that a 4000000 budget is still
  there.  **R3**: the note now says that the 4000000 draft was the read
  loop, that the final `readLoop_runs` uses 1200000, and that the two
  extracted fit lemmas still carry 4000000.  The OOM kill itself is a
  session record I cannot re-check.
* **(c) `_` for the state of `regVal_execBlock_of_preserves`.**  The final
  sources always pass the state explicitly.  I could not reproduce the
  claimed metavariable failure: both
  `regVal_execBlock_of_preserves [i] _ r (by decide)` and the explicit form
  compile when the expected type fixes the width.  I record the claim as
  plausible but unverified, not as false: it may have depended on the
  original goal's shape.
* **(d) The group-body draft.**  Consistent with the sources: there is no
  group body, no commented-out or half-broken code, and the note says the
  group loop is not done.

## Ledger

- **Question.** Do the `56^(L-1)` loop and the first `(Q)` table pieces of
  q47 build, state what they intend, stay within the word width, and keep
  E43 OPEN without overclaiming?
- **Result.** Yes.  `b2Loop_runs` (`6 k + 1` steps, `a * 56 ^ k`),
  `b2Code_runs` (`6 L + 11` steps, `2 * 56 ^ (L-1)` in cell `2`) and
  `b2Code_runs_small` are kernel-checked; `readLoop_runs`
  (`(16 L + 136) * full.length + 1`) and `qCardBlock_runs` are
  kernel-checked with the group-sum identities; the group loop and the
  `QTabMem` assembly are not done.  E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for both modules (the prefix,
  both modules and the root built in this session; every theorem of both
  modules reports only subsets of
  `[propext, Classical.choice, Quot.sound]`), plus the exact statement
  checks of the verifier, plus the kernel-checked instance file.
  Independent review, not a proof of the remaining E43 parts.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
  register preconditions of each `Runs` theorem; `GateFacts`/`LayoutW` for
  the assembled statements.
- **Evidence.**
  [Noisy5BLGuardRAM41.lean](../../AssemblyP1/Noisy5BLGuardRAM41.lean),
  [Noisy5BLGuardRAM42.lean](../../AssemblyP1/Noisy5BLGuardRAM42.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q47.py](verify_506_guard_q47.py),
  [verify_506_guard_q47_review_instance.lean](verify_506_guard_q47_review_instance.lean),
  [lean-506-guard-q47-506.md](lean-506-guard-q47-506.md),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) Copying `.lake/build` from the shared prefix
  does not save a rebuild: Lake's trace inputs contain the absolute source
  path, so every module was considered stale and a single `lake build`
  had rebuilt 13 modules when it was SIGKILLed; invoking the Lean frontend
  directly
  with an explicit `LEAN_PATH` (my output dir first, a symlink mirror of the
  shared prefix second, the packages last) builds one module at a time.
  (b) The shared prefix itself was stale and incomplete (RAM21 top, stale
  RAM5/RAM12-RAM18, missing `Noisy5BLGuardCost`/`RAM39`/`RAM40`), which had
  to be rebuilt before anything above it could be checked.  (c) A `simp`
  with the structure's equation lemma loops on the review state
  (`reviewState.eq_1`); the instance proves the register value by `rfl` on
  the projection instead.
- **Recommended next packet.** Finish the `(Q)` group loop (register
  setup, eight-word zeroing, cardinality store, pointer advance, the
  invariant `memVal (qbase + k) = qOff u rr k` for `k < 9 j`) and assemble
  `QTabMem` with `qOff_card`/`qOff_sum`/`qOff_sq`; then feed `B2` into the
  bundle and drop `hAcc`/`hQTab`.
- **Branch and commit.** `research/506-s50-leanq47chk-20261220`, based on
  `origin/research/506-s50-leanq47-20261220` (`0bbb70be`) with
  `origin/optimal-noisy` (`b80718d2`) an ancestor; review commits on the
  branch.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (R1 the `Noisy5BLGuardRAM42` module docstring claimed a `qTabLoop_runs` that does not exist; the `(Q)` group loop is not done and the docstring now says so; R2 the q47 verifier pinned most declarations only by name, so changing the statement of `sumL_read_fit`, `sqL_read_fit`, `groupReads_length`, `groupReads_get`, `qTabMem_iff` or `mem_of_memVal`, the body of `groupReads` or `QTabMemAt`, or `qCardBlock_length` survived; every declaration is now pinned exactly, the `Runs` costs are parsed exactly and nine further mutations are rejected (33 -> 42 mutations, 66 -> 80 checks); R3 the failed-approach record said the final proof stays at `1200000` without mentioning that the extracted fit lemmas still carry `4000000`; it now says so). Both new modules and the library root build against a locally rebuilt prefix, and every registered endpoint reports only a subset of `[propext, Classical.choice, Quot.sound]`; the `(Q)` group loop, the `QTabMem` assembly and the `hAcc`/`hQTab`/`B2` integration are not done, so E43 stays OPEN.

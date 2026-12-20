# The `56^(L-1)` exponentiation loop and the start of the `(Q)` table in-program (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean modules
`AssemblyP1/Noisy5BLGuardRAM41.lean` and
`AssemblyP1/Noisy5BLGuardRAM42.lean`; the `56^(L-1)` exponentiation loop is
now proved in-program (`b2Loop_runs`, `b2Code_runs`, `b2Code_runs_small`),
and the `(Q)` table work is begun (the group read family, the group-sum
identity, the read loop and the cardinality block are verified), but the
`(Q)` group loop and the `QTabMem` assembly are not done, so `QTabMem` and
the `hAcc`/`hQTab` fields are still prepared inputs and E43 stays OPEN**.

Session 50, 2026-12-20, branch `research/506-s50-leanq47-20261220` (based on
`origin/optimal-noisy`, `b80718d2` at creation).  Exactly `epsilon = 1/20`;
no other noise rate is considered.  No milestone completion, `(GUARD)`,
Theorem SG/SP or general lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q46-506.md](lean-506-guard-q46-506.md) and its
review [lean-506-guard-q46-review-506.md](lean-506-guard-q46-review-506.md)
(PASS with repairs R1-R3; E43 stays OPEN),
[lean-506-guard-q45-506.md](lean-506-guard-q45-506.md),
[lean-506-guard-q44-506.md](lean-506-guard-q44-506.md) and the earlier
q-notes.  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier: [verify_506_guard_q47.py](verify_506_guard_q47.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations instead of matching by substring and rejects a
statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) The `(Q)` table in-program with `Runs` and `QTabMem` | **Partly done.**  `Noisy5BLGuardRAM42` proves the group read family (`groupReads`), the group-sum identity (`sum_readGroup`, `sumL_groupReads`, `sqL_groupReads`), the word-fit lemmas (`sumL_read_fit`, `sqL_read_fit`), the read loop (`readLoop_runs`, exact cost `(16 L + 136) * full.length + 1`) and the cardinality block (`qCardBlock_runs`).  The group register setup, the per-group zeroing, the group loop and the `QTabMem` assembly are not done. |
| (2) The `56^(L-1)` exponentiation loop with `Runs`/spec | **DONE.**  `Noisy5BLGuardRAM41`: `b2Loop_runs` (the countdown loop, `6 k + 1` steps, `rAccB = a * 56 ^ k`), `b2Code_runs` (the whole `B2` program, `6 L + 11` steps, stores `2 * 56 ^ (L - 1)` in the low cell `2`, preserves registers `0`, `1` and all memory outside cell `2`) and `b2Code_runs_small` (the word fit under `L <= 17`). |
| (3) Drop `hAcc`/`hQTab` and close E43 | Not done: `hAcc` and `hQTab` are still fields of the input bundle, and E43 stays OPEN. |
| (4) What must remain a prepared input | `QTabMem` (the `(Q)` table) and the letter-sum accumulator fields `hAcc`; see Section 2. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `Noisy5BLGuardRAM41.b2Body_runs`, `b2Loop_runs`,
`b2Code_runs`, `b2Code_runs_small`, and
`Noisy5BLGuardRAM42.groupReads_length`, `groupReads_get`, `sum_readGroup`,
`sumL_groupReads`, `sqL_groupReads`, `sumL_read_fit`, `sqL_read_fit`,
`readLoop_runs`, `qCardBlock_runs`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM41.lean` (the `56^(L-1)` loop):

* **The program.**  `b2Setup` loads `1` into `rOne`, computes `rKB = L - 1`,
  loads `56` into `rC56` and `2` into `rAccB`; `b2Body` multiplies `rAccB`
  by `rC56` and decrements `rKB`; `b2Loop = .loop rKB (block b2Body)`;
  `b2Store` writes the result to the low cell `2`;
  `b2Code = b2Setup; b2Loop; b2Store`.
* **The loop.**  `b2Loop_runs`: from `rKB = k`, `rAccB = a`, `rC56 = 56`,
  `rOne = 1` and the word fits `a * 56 ^ i < 2 ^ w` for `i <= k`, the loop
  runs in exactly `6 k + 1` steps, leaves `rKB = 0`, `rAccB = a * 56 ^ k`,
  `rC56 = 56`, `rOne = 1`, every other register unchanged and the memory
  untouched.
* **The whole program.**  `b2Code_runs`: from `rL = L` with `1 <= L`,
  `56 < 2 ^ w` and `2 * 56 ^ (L - 1) < 2 ^ w`, it runs in exactly
  `6 L + 11` steps, leaves `rAccB = 2 * 56 ^ (L - 1)`, stores that value in
  the low cell `2`, preserves registers `0` and `1`, and changes no memory
  outside cell `2`.  `b2Code_runs_small` discharges the word fit at the
  concrete width from `L <= 17`, because `2 * 56 ^ 16 < 2 ^ 128` and
  `128 <= width n L`.

`AssemblyP1/Noisy5BLGuardRAM42.lean` (the `(Q)` table, first part):

* **The group read family.**  `groupReads rr j` is the list of the reads of
  `qGroup n (GQ u) j` in index order; `groupReads_length` and
  `groupReads_get` identify its length `qStop - qStart` and its entries.
* **The group-sum identity.**  `sum_readGroup`: a sum over the consecutive
  read indices of a group is the corresponding `Finset` sum over
  `qGroup n G j` (by `Finset.sum_bij` along `i ↦ i - qStart`).
  `sumL_groupReads` and `sqL_groupReads` read it for the four letter counts
  and their squares: `sumL (groupReads rr j) a = groupLetterSum ...` and
  `sqL ... = groupLetterSqSum ...`.
* **Word fits.**  `sumL_read_fit` and `sqL_read_fit`: one more read keeps
  the letter-sum and squared-sum accumulators inside a word, using
  `Pw + Pw <= Pw ^ 2`, `Pw ^ 2 < 2 ^ width` and `Pw ^ 3 < 2 ^ width`.
* **The read loop.**  `readLoop_runs`: from a `ReadsMem` read list `full`
  starting at `start`, a zeroed count table at `cb`, zeroed accumulators at
  `sb`/`qb`, disjoint bases and the register setup, the loop
  `.loop rI outerBody` runs in exactly `(16 L + 136) * full.length + 1`
  steps, accumulates exactly `sumL full` and `sqL full`, zeroes the count
  table again and changes nothing outside `cb`, `sb`, `qb`.
* **The cardinality block.**  `qCardBlock_runs`: from `rG = j`,
  `rGt = GQ u`, `rN = n`, `rOne = 1`, seven instructions compute
  `rCard = (qGroup n (GQ u) j).card = qStop - qStart` in `15` steps,
  leaving `qStart` in `rTmp` and `qStop` in `rTmp2`.

## 2. What remains, and why

* **The `(Q)` group loop.**  The group body must still combine the
  cardinality block, a register setup (`rSumBase = gptr + 1`,
  `rSqBase = gptr + 5`, `rI = card`, `rAdr = gptr + 1`), the zeroing of the
  eight remaining words, the cardinality store, `readLoop_runs` and the
  pointer advance (`rG += 1`, `rGptr += 9`, `rGr -= 1`), with an invariant
  `memVal st (qbase + k) = qOff u rr k` for `k < 9 j`.  The blocks exist in
  draft but are not yet proved in the repository; only the cardinality
  block is.
* **The `QTabMem` assembly.**  At `j = GQ u` the invariant gives
  `memVal (qbase + k) = qOff u rr k` for every `k < 9 * GQ u`, hence
  `QTabMem` by `qOff_card`, `qOff_sum` and `qOff_sq`.  This is not done.
* **`B2` in the bundle.**  The `56^(L-1)` loop is proved, but `B2` is still
  a parameter of `GuardIn20W` and `SupIn`, so the guard bundle does not yet
  derive it in-program.
* **Dropping `hAcc` and `hQTab`.**  The letter pass overwrites the
  accumulator cells, but the assembly theorem still starts from a
  `GuardIn20W`; no structure without those fields has been assembled.

This is formalization work, not a mathematical obstruction.  Because the
`(Q)` table preprocessing is not yet in-program, the E43 theorem of the
previous packets still covers the letter-accumulator pass and the genome
pass *given* the `(Q)` table, not its preprocessing.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet adds
the `56^(L-1)` exponentiation loop with an exact cost and starts the
in-program `(Q)` table (the group read family, the group-sum identity, the
read loop and the cardinality block, each with an exact cost).  The `(Q)`
group loop and the table assembly are not done, so `QTabMem` is still a
prepared input and the milestone item remains open.

STATUS: <<E43 stays OPEN: Noisy5BLGuardRAM41 proves the 56^(L-1) loop (b2Loop_runs, b2Code_runs in 6 L + 11 steps, b2Code_runs_small) and Noisy5BLGuardRAM42 proves the (Q) group-sum identity (sum_readGroup, sumL_groupReads, sqL_groupReads), the read loop (readLoop_runs, (16 L + 136) * full.length + 1 steps) and the cardinality block (qCardBlock_runs), but the (Q) group loop and the QTabMem assembly are not done, and hAcc and hQTab are still fields of the input bundle, so the E43 theorem including the (Q) table preprocessing is not proved.>>

## 4. What the verifier checks

[verify_506_guard_q47.py](verify_506_guard_q47.py) parses the sources
(comments stripped, whitespace normalised) and checks the pinned
declarations by exact comparison of their normalised text:

* the exact whole-statement declarations of the pinned theorems of
  `Noisy5BLGuardRAM41` and `Noisy5BLGuardRAM42` (binders and type up to the
  proof), with a completeness check that rejects a new unpinned declaration
  of any form;
* the exact programs (`b2Setup`, `b2Body`, `b2Loop`, `b2Store`, `b2Code`,
  `qCardBlock`) as definitions;
* the exact cost expressions parsed out of the statements:
  `6 * k + 1` and `2 * 56 ^ k` in `b2Loop_runs`, `6 * L + 11` in
  `b2Code_runs` and `b2Code_runs_small`, `(16 * L + 136) * full.length + 1`
  in `readLoop_runs`;
* no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in the two modules;
* the exact ordered registration lists of the `RAM41` and `RAM42` lines in
  `AssemblyP1.lean`;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note's Section 3, the `STATUS` quote
  is the one in Section 3 and the label is still `OPEN`;
* the note still marks the unfinished pieces as not done (the result rows
  for items (1), (3) and (4), the `(Q)` group loop and the `QTabMem`
  assembly) and its opening status still says E43 stays OPEN;
* a mutation suite (statement, cost, program, registration, gap-map and
  note mutations) is rejected.

It checks no proof term; those are checked by `lake build`.

## Ledger

- **Question.** Can the `56^(L-1)` exponentiation loop and the `(Q)` table be
  brought in-program with `Runs` and `QTabMem`, as the next steps of
  dropping the prepared inputs and closing E43?
- **Result.** The `56^(L-1)` loop is done: `b2Code_runs` computes and stores
  `2 * 56 ^ (L - 1)` in `6 L + 11` steps.  The `(Q)` table is begun: the
  group read family, the group-sum identity, the read loop
  (`(16 L + 136) * len + 1` steps) and the cardinality block are proved; the
  group loop and the table assembly are not.  E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for the two modules (`lake build
  --wfail` clean for `AssemblyP1.Noisy5BLGuardRAM41` and
  `AssemblyP1.Noisy5BLGuardRAM42`; every new endpoint reports only subsets
  of `[propext, Classical.choice, Quot.sound]`), plus a structural and
  statement-level check of the parsed declarations in the verifier.  Not
  reviewed in this packet.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).  In the
  assembled statements the concrete layout `LayoutW n L u` and the gate
  facts `GateFacts n L u`; the register preconditions are explicit
  hypotheses of each `Runs` theorem.
- **Evidence.** [Noisy5BLGuardRAM41.lean](../../AssemblyP1/Noisy5BLGuardRAM41.lean),
  [Noisy5BLGuardRAM42.lean](../../AssemblyP1/Noisy5BLGuardRAM42.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q47.py](verify_506_guard_q47.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Environment limitation.**  The reference Lean build available here stops
  at `AssemblyP1.Noisy5BLGuardRAM38` (the q38 module), so the library root
  `AssemblyP1` cannot be built in this environment without rebuilding the
  q39/q40 modules (an earlier attempt to build q40 was killed for memory).
  The two new modules import only modules up to that point
  (`Noisy5BLGuardRAM41` imports `Noisy5BLGuardRAM16`;
  `Noisy5BLGuardRAM42` imports `Noisy5BLGuardRAM41`,
  `Noisy5BLGuardRAM38` and `Noisy5BLGuardQ5`) and are built and checked
  individually; the root registration lines are therefore not yet exercised
  by a root build here.
- **Failed approaches.** (a) A first `readLoop_runs` draft re-proved the
  word-fit arithmetic inside the induction and exhausted the heartbeat
  budget; extracting `sumL_read_fit`/`sqL_read_fit` as small lemmas fixed it.
  (b) A draft of the read loop with `set_option maxHeartbeats 4000000` was
  killed for memory, so the final `readLoop_runs` uses `1200000`; the two
  extracted fit lemmas themselves still carry `4000000` (they are short
  proofs, not the induction).  (c) Querying
  `regVal_execBlock_of_preserves` with `_` for the state leaves the width a
  metavariable; the state must be given explicitly.
- **Recommended next packet.** Finish the `(Q)` group loop: prove the group
  register setup, the eight-word zeroing, the cardinality store, the pointer
  advance and the group-loop invariant `memVal (qbase + k) = qOff u rr k`,
  then assemble `QTabMem`; after that, feed `B2` from the `56^(L-1)` loop
  into the bundle and drop `hAcc`/`hQTab`.
- **Branch and commit.** `research/506-s50-leanq47-20261220`, based on
  `origin/optimal-noisy` (`b80718d2` at creation).

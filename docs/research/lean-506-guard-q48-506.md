# The `(Q)` group setup, the table invariant and the one-group read loop (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM43.lean`; the group setup of the `(Q)` table
builder is now proved (`qHalfCode_runs`, `qPreCode_runs`, exact costs `73`
and `87`), the table invariant is defined and its step is proved
(`QInv`, `QInv_step`, `qTabMem_of_QInv`), and the read loop plus pointer
advance of one group is proved (`qReadAdv_runs`, cost
`(16 L + 136) * |qGroup j| + 7`).  The single group-body theorem, the loop
over all groups, the `QTabMem` assembly in the bundle and the dropping of
`hAcc`/`hQTab` are not done, so E43 stays OPEN.**

Session 50, 2026-12-20/21, branch `research/506-s50-leanq48-20261220`
(based on `origin/optimal-noisy`, `3764053c` at creation).  Exactly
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

Predecessors: [lean-506-guard-q47-506.md](lean-506-guard-q47-506.md) and its
review [lean-506-guard-q47-review-506.md](lean-506-guard-q47-review-506.md)
(PASS with repairs R1-R3; E43 stays OPEN, the `(Q)` group loop not done),
[lean-506-guard-q46-506.md](lean-506-guard-q46-506.md) and the earlier
q-notes.  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier: [verify_506_guard_q48.py](verify_506_guard_q48.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations instead of matching substrings and rejects a
statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) The `(Q)` group loop and the `QTabMem` assembly | **Partly done.**  The group setup (`qPreA2_runs`, `qPreB1_runs`, `qStore_runs`, `qPreD_runs`, `qHalfCode_runs` in `73` steps, `qPreCode_runs` in `87` steps), the invariant `QInv` with its step `QInv_step`, the address fact `qtab_out`, the assembly `qTabMem_of_QInv`, and the read loop plus pointer advance of one group (`qReadAdv_runs`, `(16 L + 136) * |qGroup j| + 7` steps) are proved.  The single `qBody_runs` theorem, the loop over all `GQ u` groups (`qTabLoop_runs`) and the concrete `qTabCode_runs` are not done. |
| (2) Feed `B2` from the `56^(L-1)` loop and drop `hAcc`/`hQTab` | Not done: `B2`, `hAcc` and `hQTab` are still parameters of the input bundle. |
| (3) Close E43 | Not done: E43 stays OPEN. |
| (4) What must remain a prepared input | `QTabMem` (the `(Q)` table), the letter-sum accumulator field `hAcc`, and `B2`; see Section 2. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `Noisy5BLGuardRAM43.readsMem_subReads`,
`readsMem_groupReads`, `zero8_runs`, `qPreA2_runs`, `qPreB1_runs`,
`qStore_runs`, `qPreD_runs`, `qHalfCode_runs`, `qPreCode_runs`, `QInv_step`,
`qTabMem_of_QInv`, `qtab_out`, `qReadAdv_runs`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM43.lean`:

* **The group reads.**  `readsMem_subReads`: a suffix of the flat read
  family is a `ReadsMem` at the shifted base `base + i L` (induction on the
  suffix length).  `readsMem_groupReads`: the group reads `groupReads rr j`
  are a `ReadsMem` at `rb + qStart * L`.
* **The eight-word zeroing.**  `zero8 = zero4; rAdr += 1; zero4` zeroes
  `[b, b+8)` in exactly `33` steps, leaves `rAdr = b + 7`, `rOne = 1`,
  `rTmp = 0`, and changes nothing outside `[b, b+8)`.
* **The group setup.**  `qPreA2_runs`: `rPtr = rb + qStart * L`,
  `rI = card`, `rTmp = 0`.  `qPreB1_runs`: `rGptr = qbase + 9 j`.
  `qStore_runs`: the cardinality word and `rAdr = qbase + 9j + 1`.
  `qPreD_runs`: `rCnt = cb`, `rSumBase = qbase + 9j + 1`,
  `rSqBase = qbase + 9j + 5`.
* **The whole setup.**  `qHalfCode_runs`: the table pointer, cardinality
  store, eight-word zeroing and the first four sum words in exactly `73`
  steps, with `AccMem` at the first four words and the memory frame
  `[qbase+9j, qbase+9j+9)`.  `qPreCode_runs`: the same plus the read-loop
  bases in exactly `87` steps.
* **The invariant.**  `QInv s qbase u rr j` is
  `∀ k < 9 j, s.mem (qbase + k) = encode (qOff u rr k)`.
  `QInv_step` advances it by one group from the group-word values;
  `qtab_out` supplies the address fact for the old words;
  `qTabMem_of_QInv` turns `QInv (GQ u)` into `QTabMem` by `qOff_card`,
  `qOff_sum` and `qOff_sq`.
* **The one-group read loop.**  `qReadAdv_runs`: from the group start, the
  zeroed count table, the zeroed sum words, the cardinality word and the
  register setup, the read loop followed by the pointer advance runs in
  `(16 L + 136) * |qGroup j| + 7` steps, leaves the four letter sums and
  the four squared letter sums of the group in the table, keeps the count
  table zeroed, advances `rG` and `rGr`, and preserves the read family.

## 2. What remains, and why

* **The single group body.**  `qBody` is defined
  (`qBody = qPreCode; readLoop; qAdv`) but the composed theorem
  `qBody_runs` is not in the module.  The assembly of the existing pieces
  exceeds the elaboration budget in this environment (a `whnf` timeout,
  not a mathematical gap; see the failed approaches in the Ledger).
* **The group loop.**  `qTabLoop_runs` (an induction over the `GQ u`
  groups carrying `QInv`, with the exact total
  `(16 L + 136) * n + C * GQ u + 1` and the telescoping
  `∑ |qGroup j| = n` from `sum_qGroup_card`) is not proved.
* **The concrete builder.**  `qTabCode_runs` (setup of `rG, rGr, rGt,
  rQBase, rNine, rBase, rOne` and the zeroing of the count table from the
  bundle cells) is not proved.
* **The bundle.**  `B2`, `hAcc` and `hQTab` are still fields of
  `GuardIn20W`; no structure without them has been assembled, and no
  theorem connects `b2Code_runs` to the bundle.

This is formalization work, not a mathematical obstruction.  Because the
`(Q)` table preprocessing is not yet in-program, the E43 theorem of the
previous packets still covers the letter-accumulator pass and the genome
pass *given* the `(Q)` table, not its preprocessing.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet
proves the group setup of the `(Q)` table builder with exact costs, the
table invariant and its step, the `QTabMem` assembly from the invariant,
and the read loop plus pointer advance of one group with an exact cost.
The single group body, the loop over all groups and the concrete builder
are not done, so `QTabMem` is still a prepared input and the milestone
item remains open.

STATUS: <<E43 stays OPEN: Noisy5BLGuardRAM43 proves the (Q) group setup (qHalfCode_runs in 73 steps, qPreCode_runs in 87 steps), the table invariant QInv with its step QInv_step and the assembly qTabMem_of_QInv, and the read loop plus pointer advance of one group (qReadAdv_runs, (16 L + 136) * |qGroup j| + 7 steps), but the single qBody_runs theorem, the loop over all GQ u groups (qTabLoop_runs) and the concrete builder qTabCode_runs are not done, and hAcc, hQTab and B2 are still fields of the input bundle, so the E43 theorem including the (Q) table preprocessing is not proved.>>

## 4. What the verifier checks

[verify_506_guard_q48.py](verify_506_guard_q48.py) parses the source
(comments stripped, whitespace normalised) and checks by exact comparison
of the normalised text:

* the exact whole-statement declarations of every declaration of
  `Noisy5BLGuardRAM43` (binders and type up to the proof), with a
  completeness check that rejects a new unpinned declaration of any form;
* the exact program bodies of `zero8`, `qPreA2`, `qPreB1`, `qStore`,
  `qPreD`, `qAdv`, `qBody`, `qHalfCode`, `qPreCode` and `QInv`;
* the exact cost expressions parsed out of the `Runs` statements:
  `9` in `qPreA2_runs`, `5` in `qPreB1_runs`, `7` in `qStore_runs`,
  `13` in `qPreD_runs`, `33` in `zero8_runs`, `73` in `qHalfCode_runs`,
  `87` in `qPreCode_runs` and
  `(16 * L + 136) * (qGroup n (GQ u) j).card + 7` in `qReadAdv_runs`;
* no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in the module;
* the exact ordered registration list of the `RAM43` lines in
  `AssemblyP1.lean` and the import of the module;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note's Section 3, the `STATUS` quote
  is the one in Section 3 and the label is still `OPEN`;
* the note still marks the unfinished pieces as not done (the result rows
  for items (1), (2), (3) and (4), the single group body, the group loop,
  the concrete builder) and its opening status still says E43 stays OPEN;
* a mutation suite (statement, cost, program, registration, gap-map and
  note mutations) is rejected.

It checks no proof term; those are checked by the build.

## 5. Build and environment

The reference build in `/home/lubko/ap1-506/check` stops at
`Noisy5BLGuardRAM21` and misses `Noisy5BLGuardCost`.  In this session I
copied `.lake/build` and the config into my own worktree, symlinked the
read-only `.lake/packages`, and rebuilt in my output directory, one module
per Lean invocation with `LEAN_NUM_THREADS=1`: the stale
`Noisy5BLGuardRAM5` and `RAM12`-`RAM18`, then `Noisy5BLGuardCost` and
`RAM22`-`RAM42`, then `RAM43`.  The library root `AssemblyP1.lean` (with the
`RAM43` import and the thirteen `#print axioms` registrations) was then
fully elaborated with the Lean frontend against those oleans; every
registered `RAM43` endpoint reports exactly
`[propext, Classical.choice, Quot.sound]`.

## Ledger

- **Question.** Can the `(Q)` table builder's group loop be brought
  in-program with `Runs`, the invariant `QInv` and the `QTabMem` assembly,
  as the next step of dropping the prepared inputs and closing E43?
- **Result.** The group setup is proved with exact costs (`qHalfCode_runs`
  `73`, `qPreCode_runs` `87`); `QInv_step` advances the invariant and
  `qTabMem_of_QInv` assembles `QTabMem` from `QInv (GQ u)`;
  `qReadAdv_runs` proves the read loop and pointer advance of one group in
  `(16 L + 136) * |qGroup j| + 7` steps.  The single group body, the loop
  over all groups and the concrete builder are not done.  E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for `Noisy5BLGuardRAM43`
  (built individually against a locally rebuilt prefix, and the root
  `AssemblyP1.lean` fully elaborated; every registered endpoint reports
  exactly `[propext, Classical.choice, Quot.sound]`), plus a structural and
  statement-level check of the parsed declarations in the verifier.  Not
  reviewed in this packet.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).  In the
  assembled statements the concrete layout `LayoutW n L u` and the gate
  facts `GateFacts n L u`; the register preconditions are explicit
  hypotheses of each `Runs` theorem.
- **Evidence.** [Noisy5BLGuardRAM43.lean](../../AssemblyP1/Noisy5BLGuardRAM43.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q48.py](verify_506_guard_q48.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) The read loop invocation had to be written
  with every argument pre-computed in a named `have` of the exact expected
  type; passing `le_of_lt hLa.hRbW` directly as `base + n * L ≤ 2 ^ w`
  made the elaborator unfold `rbW`, then `SBw`, `Pw = 2 ^ W` and
  `Nat.log` (the diagnostics showed `Nat.rec` reduced over a million
  times), which is the `whnf` timeout.  (b) `hI : regVal s rI = full.length`
  must be given as a proof after `rw [groupReads_length, qGroup_card]`;
  passing `regVal s rI = (qGroup ...).card` directly makes the elaborator
  try to unify the `Finset` cardinality with the list length definitionally.
  (c) The `QInv` invariant is stated at the `State.mem` level, not the
  `memVal` level: extracting the numeric value from a `mem` equality needs
  `encode_exact`, which hit the recursion-depth limit in the large context.
  (d) The single-theorem `qBody_runs` assembly still exceeds the
  elaboration budget (a `whnf` heartbeat timeout at `400000` and `800000`
  heartbeats); it is recorded as not done rather than forced.
- **Recommended next packet.** Split `qBody_runs` further (the read-advance
  theorem `qReadAdv_runs` already exists; what remains is only the
  composition), then prove `qTabLoop_runs` by induction over the `GQ u`
  groups with `∑ |qGroup j| = n`, then the concrete `qTabCode_runs`, then
  feed `B2` from `b2Code_runs` into the bundle and drop `hAcc`/`hQTab`.
- **Branch and commit.** `research/506-s50-leanq48-20261220`, based on
  `origin/optimal-noisy` (`3764053c` at creation).

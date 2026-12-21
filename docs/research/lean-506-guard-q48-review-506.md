# Independent review of q48: the `(Q)` group setup, `QInv` and the one-group read loop (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **review of `AssemblyP1/Noisy5BLGuardRAM43.lean`, its thirteen
registrations in `AssemblyP1.lean`, the q48 note, the q48 verifier and the
E43 gap-map entry; PASS, no repairs required.**  Session 50, 2026-12-21.
Exactly `epsilon = 1/20`; no other noise rate, no `(GUARD)`, Theorem SG/SP,
general lower bound or milestone completion is claimed.

Reviewed: the packet branch `research/506-s50-leanq48chk-20261220`, tip
`7b1f9bb6` (`257b4143`/`4ca8fcbf` the module, `1a3b7569` the note, verifier
and gap-map entry, `7b1f9bb6` the restored `QInv_step`/`qtab_out`).  The
branch was merged with `origin/optimal-noisy` in this review worktree;
the merge commit is `48e073db` (first parent `50bef4ae`, second parent
`5a3706e6`), and the review note is added on top.  q47 and earlier stages
were already reviewed and are not re-reviewed; only the library statements
q48 consumes are used.  The packet note's "`3764053c` at creation" is an
older tip of `optimal-noisy`; the current one is `5a3706e6` and it is
merged.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 3: exactly `eps = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).  No goal is changed and no general lower bound
is claimed.

Method: every declaration of `Noisy5BLGuardRAM43` was read against what it
is meant to state; the missing prefix modules were built in dependency
order (one module per Lake invocation, `LEAN_NUM_THREADS=1`), then the
whole library root `AssemblyP1.lean` was built; the axioms of all 47
theorems of the module were printed; the verifier was rerun and attacked
with 16 further mutations; the width bounds, the gap-map entry and the
failed-approach record were checked one by one.

## Verdicts

| Item | Verdict |
|---|---|
| 1. The new module and registrations | **PASS** |
| 2. The proved pieces | **PASS** |
| 3. The not-done claims | **PASS** |
| 4. Build (root or prefix) | **PASS** (the root built in this review session) |
| 5. Hypotheses explicit and inhabited | **PASS** |
| 6. Width and overflow bound | **PASS** |
| 7. The note, gap map and verifier | **PASS** |
| 8. The failed-approach record | **PASS** |

## 1. The new module and registrations (item 1: PASS)

**The registered endpoints are the intended ones.**  All 13 exist, none is
an axiom or reports `sorryAx`, and each reports only axioms among
`[propext, Classical.choice, Quot.sound]`:

| Endpoint | Intended statement | Axioms reported |
|---|---|---|
| `RAM43.readsMem_subReads` | a suffix of the flat read family is `ReadsMem` at `base + i L` | `[propext, Classical.choice, Quot.sound]` |
| `RAM43.readsMem_groupReads` | `groupReads rr j` is `ReadsMem` at `rb + qStart j * L` | `[propext, Classical.choice, Quot.sound]` |
| `RAM43.zero8_runs` | eight words zeroed in `33` steps, `rAdr = b + 7`, frame outside `[b, b+8)` | `[propext, Classical.choice, Quot.sound]` |
| `RAM43.qPreA2_runs` | `rPtr = rb + qStart * L`, `rI = card`, `rTmp = 0`, `9` steps | `[propext, Classical.choice, Quot.sound]` |
| `RAM43.qPreB1_runs` | `rGptr = qbase + 9 j`, `5` steps | `[propext, Classical.choice, Quot.sound]` |
| `RAM43.qStore_runs` | cardinality word stored, `rAdr = qbase + 9j + 1`, `7` steps | `[propext, Classical.choice, Quot.sound]` |
| `RAM43.qPreD_runs` | `rCnt = cb`, `rSumBase = qbase + 9j + 1`, `rSqBase = qbase + 9j + 5`, `13` steps | `[propext, Classical.choice, Quot.sound]` |
| `RAM43.qHalfCode_runs` | the whole first half of the setup in `73` steps | `[propext, Classical.choice, Quot.sound]` |
| `RAM43.qPreCode_runs` | the complete group setup in `87` steps | `[propext, Classical.choice, Quot.sound]` |
| `RAM43.QInv_step` | the invariant advances by one group | `[propext, Classical.choice, Quot.sound]` |
| `RAM43.qTabMem_of_QInv` | `QInv (GQ u)` assembles `QTabMem` | `[propext, Classical.choice, Quot.sound]` |
| `RAM43.qtab_out` | old table addresses are in a word and outside the group frame | `[propext, Classical.choice, Quot.sound]` |
| `RAM43.qReadAdv_runs` | one group's read loop plus pointer advance, `(16 L + 136) * card + 7` steps | `[propext, Classical.choice, Quot.sound]` |

Beyond the registered ones, **every theorem of the module** was
axiom-checked in this review (`#print axioms` on all 47): every result is a
subset of `[propext, Classical.choice, Quot.sound]` (the `_length` and pure
combinator lemmas report `[propext]` or `[propext, Quot.sound]`); no
`sorryAx`, no `Lean.ofReduceBool` and no other axiom appears.

**The registrations are exactly the 13 lines**, in the order the verifier
pins, and `import AssemblyP1.Noisy5BLGuardRAM43` is the only import of the
module in the root.  The root build of Section 4 exercised every line.

Minor observation, not a defect: the q48 commit message says the verifier
pins 63 declarations, while the delivered verifier pins 65 (47 theorems,
15 definitions, 2 abbreviations, 1 instance); the message is stale by the
two declarations restored in `7b1f9bb6`, the verifier itself is complete.

## 2. The proved pieces (item 2: PASS)

Each claimed piece exists and says what the note claims:

* **`zero8_runs`.**  `zero8 = zero4; rAdr += 1; zero4` and the cost is
  `1 + 15 + (1 + 1 + 15) = 33` for the `Runs` model (`seq` contributes one
  dispatch each).  The conclusion has
  `∀ a < 8, memVal t (b + a) = 0`, `rAdr = b + 7`, `rOne = 1`,
  `rTmp = 0` and `MemEqExcept s t [b, b+8)`.
* **`qHalfCode_runs` in `73` steps.**  The program is
  `qCardBlock; qPreA2; qPreB1; qStore; zero4; rAdr += 1; zero4` with six
  `seq` dispatches: `15 + 9 + 5 + 7 + 15 + 1 + 15 + 6 = 73`.  It leaves the
  table pointer, the cardinality store, the eight zeroed words, the first
  four sum words at `AccMem`, and the frame `[qbase+9j, qbase+9j+9)`.
* **`qPreCode_runs` in `87` steps.**  `qPreCode = qHalfCode; qPreD`, so
  `1 + 73 + 13 = 87`, with the extra read-loop bases `rCnt/rSumBase/rSqBase`
  in the conclusion.
* **`QInv`, `QInv_step`, `qtab_out`, `qTabMem_of_QInv`.**
  `QInv s qbase u rr j` is literally
  `∀ k < 9 j, s.mem (encode w (qbase + k)) = encode w (qOff u rr k)`.
  `QInv_step` splits `k < 9 (j+1)` into the old range (frame plus `hInv`)
  and the nine new words (cardinality, four sums, four squares);
  `qtab_out` supplies the word bound and the frame side condition for
  every old address from `LayoutW.hQw`, `cbW = 17`, `qBaseW = n L + 16`
  and `n L >= 17`; `qTabMem_of_QInv` uses `qOff_card`, `qOff_sum` and
  `qOff_sq` to produce the three `QTabMem` conjuncts.
* **`qReadAdv_runs` cost.**  `qReadAdv = readLoop; qAdv`, so
  `1 + ((16 L + 136) * len + 1) + 5 = (16 L + 136) * len + 7` with
  `len = |qGroup j|`; the code at
  `AssemblyP1/Noisy5BLGuardRAM43.lean:1291` is exactly
  `(16 * L + 136) * (qGroup n (GQ u) j).card + 7`.  The conclusion carries
  the four letter sums, the four squared sums, the zeroed count table,
  `rG = j + 1`, `rGr = GQ u - (j + 1)` and the memory frame over
  `[qbase+9j, qbase+9j+9) ∪ [cb, cb+4)`.

## 3. The not-done claims (item 3: PASS)

All three are true in the sources:

* **`qBody_runs` is not proved.**  `qBody` is defined, and
  `qBody_runs` appears only in the module docstring (lines 28-30), not as a
  declaration.
* **`qTabLoop_runs` and `qTabCode_runs` are not proved.**  Neither name
  occurs in the module outside the docstring, and no theorem loops over all
  `GQ u` groups or builds the concrete table.
* **`B2` is not fed from the `56^(L-1)` loop and `hAcc`/`hQTab` are still
  inputs.**  `B2` is a parameter of `GuardIn20W`;
  `hAcc : AccMem ...` and `hQTab : QTabMem ...` are fields of
  `GuardInW` (`AssemblyP1/Noisy5BLGuardRAM30.lean:83-84`), hence of
  `GuardIn20W`, and no structure without them is assembled.
* **E43 stays OPEN.**  The gap-map entry keeps `LABEL: OPEN` and the E43
  STATUS says the theorem including the `(Q)` table preprocessing is not
  proved.

## 4. Build (item 4: PASS, the root built)

The shared prefix `/home/lubko/ap1-506/check` was not usable as-is: its
`.lake/build` misses `Noisy5BLGuardCost` and has only `RAM20`/`RAM21` of
the `RAM2x` modules (verified by `ls`).  I did not touch it.  In this
worktree I copied `.lake/build` and `.lake/config`, symlinked the read-only
`.lake/packages`, and built the missing modules in dependency order, one
Lake invocation per module with `LEAN_NUM_THREADS=1` and about 12.5 GB
available: `RAM34` … `RAM40`, then `RAM42`, then `RAM43`; every invocation
exited 0.  Then the **whole library root** built:
`lake build AssemblyP1` exited 0 (`10094 jobs`), and all thirteen
`RAM43` `#print axioms` lines in the root output report exactly
`[propext, Classical.choice, Quot.sound]`.

The packet's earlier OOM kill is a session record and is not contradicted
(copying the prefix does not save a rebuild, and a single parallel Lake
build of the whole chain was killed); staged single-module builds avoid it,
and in this review session the root is a verified build, not a caveat.

## 5. Hypotheses (item 5: PASS)

* In `qReadAdv_runs` every precondition is an explicit binder: the layout
  facts (`GateFacts n L u`, `LayoutW n L u`, `2 ≤ L`), the state
  `s : State (width n L)`, the read family `rr`, the group index
  `j`/`j < GQ u`, the read-memory fact `ReadsFlat`, the twelve register
  equations, the zeroed count table and accumulators, the cardinality word
  and the loop counter.  None is implicit and none restates the conclusion.
* **Inhabited.**  `GateFacts n L u` is inhabited by `GateFacts.of_gate`
  from `gate L u n = true`, `2 ≤ L`, `3 ≤ u`, and `LayoutW n L u` then
  follows from `layoutW_facts`; this is exactly the guard's parameter
  regime.  The register and memory preconditions are jointly satisfiable by
  the state the guard uses (the `Word` type is `Fin (2^w)`, and the register
  values are independent coordinates): `qHalfCode_runs` and
  `qPreCode_runs` produce the pointer, cardinality, count-table, sum-base
  and accumulator facts, `qStore_runs` the cardinality word, and the
  remaining register values are the bundle's.  There is no contradictory
  pair and no `h : False`.
* Observation, not a defect: `qReadAdv_runs` is not applied anywhere yet
  (`qBody_runs` is not done), so its hypotheses are not discharged by a
  kernel-checked producer in this packet.  That is the honest conditional
  state of the endpoint, not an overclaim.

## 6. Width and overflow (item 6: PASS)

All values live in `Word (width n L) = Fin (2 ^ width)`, so the proof
obligations are on the arithmetic before the coercion, and all of them are
discharged from `LayoutW`:

* **Read addresses.**  `rbW + qStart * L + |groupReads j| * L + L =
  rbW + qStop * L + L ≤ rbW + n L + L < 2^width`
  (`qstart_reads_fit`, using `qStop ≤ n` and `LayoutW.hRbW`).  This is the
  largest address intermediate.
* **Table cells.**  `qBaseW + 9j + 5 + 4 ≤ 2^width` and
  `qBaseW + 9j + 1 + 4 ≤ 2^width` (`qsum5_fit`, `qsum1_fit`, from
  `LayoutW.hQw`); the count table is below the sum base (`cb_le_qsum`,
  `cb_le_rb`, `qsum_le_rb`), and `qtab_out` bounds every old table address.
* **Accumulators.**  The letter sums are at most
  `Pw + Pw ≤ Pw^2` and the squared sums at most `Pw^2 + Pw^2 ≤ Pw^3`, with
  `Pw^3 < 2^width` (`pw_pow_lt_width`, `W ≥ 35`).  By bit size this is the
  largest intermediate in the whole chain: `Pw^3 = 2^(3 W) < 2^(16 W) =
  2^width`.
* The other witnesses (`n * L + 12 < 2^width`, `cbW + 4 ≤ 2^width`,
  `GB < 2^width`) are `LayoutW` fields or immediate consequences.

## 7. The note, gap map and verifier (item 7: PASS)

**The note.**  E43 stays OPEN in the opening status, in Section 3 and in
the STATUS line; the unfinished parts are labelled not done (result rows
(1)-(4), the single group body, the group loop, the concrete builder, the
bundle); the proved costs match the sources exactly; nothing is claimed
beyond the kernel-checked statements.  Section 5's environment narrative
is consistent with the final state (the reference prefix is indeed missing
`Noisy5BLGuardCost` and stops at `RAM21`); the exact list of modules rebuilt
across the session is not independently reconstructible, but every module
it names exists in the final build and the root elaborates.

**The gap map.**  Entry E43 has exactly one `AUDIT`, `AUDIT-STATUS`,
`NOTE` and `STATUS` line; the `NOTE` cites the q48 note Section 3, the
`STATUS` is that note's STATUS verbatim, and the label is `OPEN`.  This
review replaces the `AUDIT`/`AUDIT-STATUS` (which still cited the q47
review) with the q48 review's; the `NOTE`/`STATUS` stay the q48 note's,
with no duplicate line.  `python3 docs/research/verify_506_m2_gap_map.py`
reports `OK: 1362 gap-map checks passed`.

**The verifier.**  `verify_506_guard_q48.py` passed as delivered:
`OK: 117 checks, 16 mutations rejected`.  It parses the source with comments
stripped and whitespace normalised, pins **every** declaration of the
module by SHA-256 of its normalised statement (65 pins: the signature up to
the proof for theorems, the whole body for definitions), has a completeness
check that rejects an unpinned declaration of any form, pins the 10 program
bodies and the 8 exact `Runs` costs, the ordered registration list, the
import, the E43 entry, the note's not-done markers and the forbidden
tokens, and rejects its 16 mutations (statement, cost, program,
registration, gap-map and note).  I attacked it with 16 further mutations;
15 were rejected:

* the `zero8`, `qPreA2`, `qPreB1`, `qStore` and `qPreD` costs each changed;
* `QInv`'s size bound `9 * j` changed to `9 * j + 1`;
* `qPreCode`'s two components swapped;
* `qBody`'s read loop replaced by another setup;
* `qAdv`'s first `add` changed to `sub`;
* two registration lines swapped;
* a duplicate `STATUS` line added inside E43;
* the note's `## Ledger` heading removed;
* every occurrence of the note's `` `qTabLoop_runs` `` marker removed;
* the root's `import AssemblyP1.Noisy5BLGuardRAM43` removed;
* the `qTabMem_of_QInv` registration removed.

The one survivor was not a real mutation: it removed a single occurrence of
`` `qTabLoop_runs` ``, which occurs three times in the note, so the
verifier's marker check still held; the all-occurrence mutation above is
rejected.  No verifier weakness was found.

## 8. The failed-approach record (item 8: PASS)

The note's four entries match the sources:

* **(a) The pre-computed argument haves.**  `qReadAdv_runs` does compute
  `hstartB`, `hFullN`, `hIeq`, `hCS`, `hCQ`, `hSQ`, `hdisj`, `hsbR`,
  `hqbR` as named `have`s of the exact expected types before invoking
  `readLoop_runs`; the claim that passing `le_of_lt hLa.hRbW` directly
  caused `whnf` unfolding of `rbW`/`SBw`/`Pw`/`Nat.log` is consistent with
  the source shape.  I cannot reproduce the timeout now (the module
  builds), so the diagnostic itself is a session record, plausible but not
  independently re-checked.
* **(b) `hI : regVal s rI = full.length`.**  The source does
  `have hIeq : regVal s rI = (groupReads ...).length := by rw [hI0, hlen,
  qGroup_card hj]` and passes `hIeq`, exactly as recorded.
* **(c) `QInv` at the `State.mem` level.**  Confirmed: `QInv` is stated
  with `s.mem (encode w ...)`, not `memVal`.
* **(d) The `qBody_runs` draft.**  Confirmed: no `qBody_runs`, no
  commented-out or half-broken code, and the note records it as not done
  rather than forcing it.

## Ledger

- **Question.** Do the `(Q)` group setup, the table invariant and the
  one-group read loop of q48 build, state what they intend, stay within
  the word width, and keep E43 OPEN without overclaiming?
- **Result.** Yes.  `zero8_runs` (33), `qHalfCode_runs` (73),
  `qPreCode_runs` (87), `QInv_step`, `qTabMem_of_QInv`, `qtab_out` and
  `qReadAdv_runs` (`(16 L + 136) * |qGroup j| + 7`) are kernel-checked;
  `qBody_runs`, `qTabLoop_runs` and `qTabCode_runs` are not done,
  `hAcc`/`hQTab`/`B2` are still inputs, and E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for `Noisy5BLGuardRAM43` (the
  missing prefix modules and the root `AssemblyP1.lean` built in this
  session; all 47 theorems axiom-checked), plus the exact statement checks
  of the verifier, plus 16 further independent mutations.  Independent
  review; not a proof of the remaining E43 parts.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
  register and memory preconditions of each `Runs` theorem;
  `GateFacts`/`LayoutW` for the assembled statements.
- **Evidence.** [Noisy5BLGuardRAM43.lean](../../AssemblyP1/Noisy5BLGuardRAM43.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q48.py](verify_506_guard_q48.py),
  [lean-506-guard-q48-506.md](lean-506-guard-q48-506.md),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) A single parallel Lake build of the whole
  chain was SIGKILLed for memory in this environment; copying the prefix
  does not save a rebuild (Lake's traces key on the absolute source path),
  so the review built one module per invocation with
  `LEAN_NUM_THREADS=1`.  (b) The first extra-mutation pass removed a single
  occurrence of a note marker that occurs three times, so it was not
  rejected; the all-occurrence mutation is the real test and is rejected.
- **Recommended next packet.** Prove `qBody_runs` by composing
  `qPreCode_runs` and `qReadAdv_runs` (the pieces are already proved;
  only the composition remains), then `qTabLoop_runs` by induction over
  the `GQ u` groups with `∑ |qGroup j| = n`, then `qTabCode_runs`, then
  feed `B2` from `b2Code_runs` into the bundle and drop `hAcc`/`hQTab`.
- **Branch and commit.** `research/506-s50-leanq48chk-20261220`; reviewed
  packet tip `7b1f9bb6`, merged with `origin/optimal-noisy` (`5a3706e6`)
  at `48e073db`; the review note is committed on the branch.

## Overall

Overall for merge into `optimal-noisy`: **PASS**.

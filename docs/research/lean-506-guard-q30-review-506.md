# Independent review of the q30 `(BND)` chain (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Reviewed packet: the q30 part of `research/506-s50-leanq30-20261218`
(tip `e7660848`), i.e. `AssemblyP1/Noisy5BLGuardRAM20.lean`,
`AssemblyP1/Noisy5BLGuardRAM21.lean`, their `#print axioms` registrations in
`AssemblyP1.lean`, [lean-506-guard-q30-506.md](lean-506-guard-q30-506.md),
[verify_506_guard_q30.py](verify_506_guard_q30.py) and the E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md).  The q28 and q29 stages are reviewed
separately and are not re-reviewed here; q29 is only used where q30 calls it.

This review was done on branch `research/506-s50-leanq30chk-20261218`, based
on the q30 branch after merging `origin/optimal-noisy` (already an ancestor
of the q30 tip, so the merge was empty).  Method: read the two modules and
the cited predecessors; rebuild with `lake build --wfail` (both modules and
`AssemblyP1`); re-run the verifier, the gap-map verifier and the
documentation checks; run an independent mutation probe of the verifier;
and kernel-check a new instance file
([verify_506_guard_q30_review_instance.lean](verify_506_guard_q30_review_instance.lean))
for the hypotheses of the new endpoints.

## Verdict

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (documentation and verifier only; no Lean statement changes); all ten packet items pass after the repairs; the count table, letter accumulators, (Q) table and derived scratch constants are prepared inputs that the E43 input model does not allow and remain unbuilt; GuardIn20's layout satisfiability is not proved; E43 stays OPEN.

| Item | Subject | Verdict |
|---|---|---|
| 1 | `Runs.det` | **PASS** |
| 2 | `drvLoop_frame`, `bndStage_runs_frame` | **PASS** |
| 3 | `GuardIn.of_frame`, `GuardIn.of_mem_eq`, `guardLd_spec` | **PASS** |
| 4 | `bndEqTest_runs`, `bndEqTest_val`, `tail_runs`, `bndGuard_runs` | **PASS** |
| 5 | `GuardIn20` and prepared inputs | **PASS with repairs** (R4; layout existence argued, not kernel-checked) |
| 6 | Width and overflow | **PASS** |
| 7 | Hypotheses of the new endpoints | **PASS** (non-vacuity checked by instance; two redundant hypotheses noted) |
| 8 | Build and axioms | **PASS** |
| 9 | Notes and gap map | **PASS with repairs** (R3, R4) |
| 10 | The verifier | **PASS with repairs** (R1, R2) |

Repairs, all documentation or verifier:

* **R1** [verify_506_guard_q30.py](verify_506_guard_q30.py): the cost tree
  modelled `ldList guardLd` as two instructions (`guardLdBlock = 2`, cost 5)
  although `guardLd` has two pairs and `ldFrom` is two instructions per pair,
  so the reload is four instructions and costs 9.  Fixed to 4.  The checked
  upper bound was unaffected (the undercount was exactly 4 at every
  parameter; e.g. `n = 1, L = 2`: 17991 instead of 17995, bound 21000), but
  the note's claim that the tree is the exact `Runs` cost was not true
  before.
* **R2** [verify_506_guard_q30.py](verify_506_guard_q30.py): the exact
  declarations of the three registered endpoints `Runs.det`,
  `GuardIn.of_frame` and `bndEqTest_runs` were not pinned (only eight of the
  eleven registered endpoints were).  Added to `EXPECTED`.
* **R3** [lean-506-guard-q30-506.md](lean-506-guard-q30-506.md) §3: the text
  said "the nine registered endpoints" and then listed eight registered
  endpoints plus `allOK_eq` (which is not registered).  Reworded to the
  eleven registered endpoints plus `allOK_eq`, and the verifier output
  updated from 1712 to 1745 checks (the extra checks are R2's three
  declarations, re-run inside the 25 mutation cases as well).
* **R4** [m2-gap-map-506.md](m2-gap-map-506.md) E43: added the `AUDIT` /
  `AUDIT-STATUS` pair for this review.  The quote records that the prepared
  count table, letter accumulators, (Q) table and derived scratch constants
  are not allowed by the E43 input model, that `GuardIn20`'s layout
  satisfiability is not proved, and that E43 stays OPEN.  The `STATUS` quote
  is unchanged.

No Lean statement or proof needed narrowing: every claim of the q30 note
that I checked is true as stated (see §9), with the two redundant
hypotheses of §7 noted but not harmful.

## 1. `Runs.det` - PASS

Statement (`AssemblyP1/Noisy5BLGuardRAM20.Runs.det`):

```
{w : ℕ} {c : Code} {s t u : State w} {j k : ℕ}
(h1 : Runs c s t j) (h2 : Runs c s u k) : t = u
```

The proof is a genuine induction on `h1 generalizing u k`, case-splitting
`h2` in every case: `skip` and `prim` are `rfl`; `seq` composes the two
induction hypotheses; `yes`/`no` dispose of the impossible branch
constructor with the register condition (`absurd`); `done`/`more` do the
same for the loop condition, and `more` composes the body and rest
hypotheses.  The statement says exactly final-state uniqueness (not cost
uniqueness), which is what the one use needs.

Use: `drvStepFrame` has `hRt : Runs drvBody st t (42 n + 28 L + 65)` from
`drvStep` and the explicit `hRmine : Runs drvBody st (execBlock storeAdv t1)
(42 n + 28 L + 65)` from `preLag_runs` + `storeAdv_runs`; the cost
arithmetic `1 + (42 n + 28 L + 51) + 13 = 42 n + 28 L + 65` matches, the
codes and start states are identical, so `Runs.det hRt hRmine` is applied
correctly to identify the two final states.  This is the only use in q30.

## 2. The driver frame and the framed stage - PASS

`drvLoop_frame` is proved, not assumed.  It runs an auxiliary induction on
`k = GB L - i` (the same coordinate induction as `drvLoop_runs`) with two
frame conjuncts:

* base `k = 0` (`i = GB`): `Runs.done` costs 1 and the frame is the
  hypothesis;
* step: `drvStepFrame` gives `Runs drvBody` in `42 n + 28 L + 65` steps, the
  invariant at `i+1`, and - because it is called with the outer start state
  as `s0` - a frame of the new state against the *outer* start outside the
  prefix `[base, 2(i+1))`; the induction hypothesis then composes it to the
  full table complement, and `Runs.more` charges `1 + body + rest`.  The
  cost `(42 n + 28 L + 66) (GB - i) + 1` follows by `ring`.

`drvStepFrame` itself obtains the write facts of `storeAdv_runs` for the
state produced by `drvStep` through `Runs.det` (§1), and `preLag_runs`
supplies `t1.mem = st.mem`, so the two stored cells are the only changed
ones.  `frame_low`/`frame_high` convert "outside `[base, base + 2B)`" into
the two excluded addresses.

`bndStage_runs_frame` has the same cost formula
`(42 n + 28 L + 114) GB + 25` and the same `(BND)`-bit iff as the q20
`bndStage_runs` (I compared the two statements), plus the frame.  After
`drvLoop_frame` the remaining pieces `bndSetup` and `bndLoop` are
store-free: `bndSetup` is a block of `mov`/`imm`/`bin` and `bndLoop` is
`memSafeCode_bndLoop` (blocks of non-store instructions, decided).  The
proof transports the frame with `Runs.mem_eq`, so the frame is proved for
the whole stage.

Coverage of later reads: the later stages are `guardLd` (reads `cellN = 0`
and `SB + 16`), `bndEqTest` (no memory), and `guardMidCode`.  `GuardIn20`
gives `17 ≤ bndBase` (low scratch), `bndBase + 2 GB ≤ SB` (all `SB + k`,
including `SB + 16`), and disjointness for every region `GuardIn` mentions:
reads `[rb, rb + nL)` (`hBndDisjR`), genome `[gb, gb + L)` (via
`hDisjG`), `GMem` `[gBase, gBase + 2L)`, count table `[cb, cb + 4)`,
accumulators `[nL + 4, nL + 8)` and `[nL + 8, nL + 12)`, `(Q)` table
`[qbase, qbase + 9 GQ u)`.  The accumulator and `(Q)` fields are
interval-valued and are handled by interval disjointness (`nL + 8 ≤
bndBase ∨ table ≤ nL + 4`, `nL + 12 ≤ bndBase ∨ table ≤ nL + 8`,
`qbase + 9 GQ u ≤ bndBase ∨ table ≤ qbase`), not by start-address
disjointness.  `gBase + 2L` also covers the primitivity failure array at
`gBase + L`.  Cost is unchanged.

## 3. The `GuardIn` transfer and the reload - PASS

`GuardIn.of_frame` re-establishes all 19 fields of `GuardIn`: the two
register fields are hypotheses; the eight `memVal` fields at cell 1 and
`SB + 0,1,2,3,4,5,7` use the low/high disjointness; the reads, genome,
`GMem`, count, accumulator (both intervals), and the three `(Q)` words per
group use the corresponding region disjointness with the word bound
supplied for each address (`hRbW`, `hGbW`, `hGw`, `hCb4`, `hAccW`, `hQw`).
The width facts `hCb4`, `hQw`, `hGw` are carried over unchanged.  Sound.

`GuardIn.of_mem_eq` transfers the bundle across an equal memory image and
the two register values, field by field; sound.

`guardLd = [(0, cellN), (1, SB + 16)]` is `ldList`, so it writes only
registers 0 and 1 (and the address scratch 30) and leaves memory untouched
(`guardLd_spec`, from `ldList_spec`).  Those are exactly the two register
inputs `GuardIn` needs (`hN`, `hL`); every other register used by
`guardMidCode` is reloaded by its own setup blocks from memory.  Nothing a
later stage reads is overwritten: `guardLd` is the only register write
between the stage and `guardMidCode`, and it writes only 0 and 1.

## 4. The chain - PASS

`bndEqTest_runs`: `block_runs` and `2 * 2 + 1 = 5`.  `bndEqTest_val`: after
`.imm 7 1` (register 7 gets 1, and `wOK ≠ 7` by `decide`) the `.bin .eq 7
wOK 7` yields `if regVal st wOK = 1 then 1 else 0` by `bin_eq_val`.  Exact.

`tail_runs` is a genuine `Runs` derivation: `Runs.seq hR3 (Runs.yes hne
hR4)` on the true branch and `Runs.seq hR3 (Runs.no hval0 hleaf)` on the
false branch, where `hR3` is the 5-step equality test, `hR4` is
`guardMid_runs` (q29), and `hleaf` is the 3-step `imm outOK 0` block.  Both
branches charge every step: cost `5 + (1 + K4)` or `5 + (1 + 3)`; the bound
`4006 (nL + 1)` is `tail_cost` from `K4 ≤ 4000 (nL + 1)` and `2 ≤ nL`.
Output on every branch: true branch rewrites `hout4'` with `hbnd = true`
(`Bool.and_true`); false branch rewrites `fail_val` with
`midOK && hbnd = false` (`Bool.and_false`).  So the bit is
`midOK && hbnd` in both cases.

`bndGuard_runs` composes `block bndSetup20` (63), `bndStage` (framed,
`K1 ≤ 2944 nL + 25` via `bndStage_cost_le` and `L ≤ n` derived from the
gate), the reload block (9) and the tail (`K2 ≤ 4006 (nL + 1)`).  The cost
of the assembled run is exactly `1 + 63 + (1 + K1 + (1 + 9 + K2))` (one
`seq` step each), which `cost_arith` bounds by `7000 (nL + 1)` with
`omega`; every intermediate cost is named.  All sub-derivations are prior
theorems, no instruction is outside the `CleanRAMMachine` model
(`imm`, `mov`, `load`, `store`, `bin`), and there is no oracle and no
cost-free step.

The output is exactly
`gate && qConjOK && vConjOK && umConjOK && primOK && bndConjOK`:
`allOK = midOK && bndConjOK` by definition, `midOK` is the q29 five-way
conjunction, and `allOK_eq` is `rfl` because `&&` associates to the left;
`midOK_eq` similarly.  The code evaluates `(BND)` first and the other five
afterwards, but conjunction is commutative in value, so the six-way
conjunction is the same Boolean on every short-circuit branch.

Remark (not a defect): in `tail_runs` the hypothesis `_hbndOK` is unused;
the theorem is about an arbitrary `hbnd` with `wOK = 1 ↔ hbnd = true`, and
the caller instantiates `hbnd := bndConjOK`.  No unsoundness, but the
hypothesis could be dropped.

## 5. `GuardIn20` and prepared inputs - PASS with repairs

Prepared rather than computed (all of `GuardIn20`, which extends
`GuardIn`):

* the input encoding: the flat read region and the genome region (allowed by
  E43);
* the count table (`CntMem`), the letter accumulators (`AccMem`, both sum
  and square sums) and the `(Q)` table (`QTabMem`) - inherited from
  `GuardIn`;
* the low scratch values `n` (cell 0), `rb` (cell 3), `gb` (cell 4), `u`
  (cell 1) and the high scratch values `L` (`SB + 16`), `bndBase`
  (`SB + 8`), `3481 L` (`SB + 9`), `59 L` (`SB + 10`), `bT L u`
  (`SB + 11`), `bDen n L` (`SB + 12`), `GB L` (`SB + 13`), `0` (`SB + 14`)
  and `1` (`SB + 15`).

The q30 note §1.4 says explicitly that E43 allows the input encoding of
reads and genome but does not allow the count table, the letter
accumulators, the `(Q)` table or the derived scratch values, and that this
packet builds none of them.  The gap map now says the same in the
`AUDIT-STATUS` quote (R4).  That is the correct epistemic status: these are
not computed inside the guard.

Layout: the bundle is satisfiable in the intended range.  A concrete choice
(for `L < 2^95`, so that the table fits under `SB = 2^100`) is

```
bndBase = max 17 (nL + 12)      (or 17 when nL + 12 > 2^100)
T       = bndBase + 2 GB L
rb = T,  gb = T + nL,  cb = gb + L,  qbase = cb + 4,  gBase = qbase + 9 GQ u
```

with `hAcc4Out`/`hAcc8Out` by the first disjunct (or by the second when
`bndBase = 17 ≤ nL + 4`, which needs `nL ≥ 45` and holds in the branch
`nL + 12 > 2^100`), and all regions pairwise disjoint so that the memory
predicates can be assigned consistently.  The word bounds are routine but
not cheap to kernel-check, so I did not prove this in Lean and found no
counterexample in that range; the note's ledger already says
"GuardIn20's satisfiability is not proved", which is accurate.  Note the
exact cutoff: `hLow` (`17 ≤ bndBase`) and `hSB` (`bndBase + 2 GB ≤ 2^100`)
together force `2 GB L ≤ 2^100 - 17`, i.e. `L ≲ 2^95`; for larger `L` the
bundle is unsatisfiable and the endpoint is vacuous.  This is inherited
from the fixed `SB = 2^100` scratch layout, not introduced by q30, and the
conditional statement remains true; it should stay visible when the exact
E43 statement is written.

## 6. Width and overflow - PASS

Every arithmetic value is kept below `2 ^ width n L`:

* from the gate: `Pw n L ≥ 14000` and `nL < Pw`, hence the largest one,
  `14000 n L < Pw * Pw = 2 ^ (2 W n L) ≤ 2 ^ width n L` (`width = 16 W`);
  also `3481 n L ≤ 14000 n L`, `3136 n L ≤ 14000 n L`, `59 L < Pw²`,
  `3481 L < Pw²`, `2 L < Pw²`, `L < Pw`, `256 ≤ Pw`;
* the address bounds are hypotheses, not derived: `base + 2 GB < 2^width`,
  `rb + nL + L < 2^width`, `gb + L ≤ 2^width`, `nL + 12 < 2^width`,
  `qbase + 9 GQ u < 2^width`, `gBase + 2 L < 2^width`;
* `bX ≤ 6962 n L` and `lagCount ≤ L` are bounded by the same gate facts.

Largest intermediate value: `14000 n L` (`DrvFits.hBig`), with
`14000 n L < 2 ^ width n L`.

## 7. Hypotheses of the new endpoints - PASS

`bndGuard_runs` takes `hn`, `hL0`, `hL2`, `hu : 6 ≤ u`, `hgate`, `hin` and
`hbin`.  All are used except `hin`, which is redundant because
`GuardIn20` extends `GuardIn` (`hbin.toGuardIn` would do); not vacuous.
`tail_runs` takes `_hbndOK`, which is unused, and `hiff`, which is used.
Neither redundancy makes a statement false.

Non-vacuity is checked by
[verify_506_guard_q30_review_instance.lean](verify_506_guard_q30_review_instance.lean):
at `(n, L, u) = (200000000, 2, 6)`, `base = 17`, `rb = 49`,
`gb = 400000049`, all-zero reads/genome and constant-zero memory, it
inhabits every hypothesis of `drvLoop_frame` and of
`bndStage_runs_frame` (the gate is exactly saturated:
`10^7 * 2 * (6 + 1 + 3) = 200000000 = n`) and concludes both theorems, plus
`bndEqTest_runs` and `bndEqTest_val`.  It is not imported by the library and
is checked with `lake env lean`; it reports only
`[propext, Classical.choice, Quot.sound]`.  No `xiSum`, `lagCount`,
`bndConjOK`, `BTabMem`, large `Finset.card` or `List.ofFn` is evaluated.

## 8. Build and axioms - PASS

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM20`: success.
* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM21`: success.
* `lake build --wfail AssemblyP1`: success (10072 jobs).
* The eleven new registrations in `AssemblyP1.lean` each print
  `[propext, Classical.choice, Quot.sound]`: `Runs.det`, `bndSetup20_spec`,
  `drvLoop_frame`, `bndStage_runs_frame`, `GuardIn.of_frame`,
  `GuardIn.of_mem_eq`, `bndEqTest_runs`, `bndEqTest_val`, `guardLd_spec`,
  `tail_runs`, `bndGuard_runs`.
* No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in either module (the verifier's
  forbidden-token check on the comment-stripped source).
* `python3 scripts/check-headlines.py`: pass (133 headlines, all linked).
  `python3 paper/test-proof-links.py`: 12 tests OK.

## 9. The notes and the gap map - PASS with repairs

* E43 remains `LABEL: OPEN`, and the `STATUS` quote begins "E43 stays
  OPEN".
* The `(S)` chain, the `L`-conditional structure of `psiOK`, `(U')`, the
  derived tables and the exact E43 theorem are labelled not done: §0 table
  rows (2)/(3), §1.4, §2 ("What is not proved") and the `STATUS` quote; the
  gap map `STATUS` repeats the same list.
* Nothing I checked is claimed beyond what is proved: the runtime table
  (`63`, `(42 n + 28 L + 114) GB + 25 ≤ 2944 nL + 25`, `9`, `5`, tail,
  `7000 (nL + 1)`), the eleven axiom registrations, the output
  `allOK = midOK && bndConjOK`, and the driver/store-free claims all match
  the code and the build.
* Inaccuracy repaired (R3): the "nine registered endpoints" sentence.  The
  gap map now carries this review's `AUDIT-STATUS` (R4).

## 10. The verifier - PASS with repairs

Re-run after the repairs: `OK (1745 checks, 25 mutations rejected)`.

The checks are exact, not substring: pair lists are parsed to
`(register, cell)` tuples and compared to the expected list; `Code`
definitions are parsed into a small syntax tree and compared as full
normalised text; theorem declarations are extracted up to the top-level
`:=` (with bracket depth tracking, so the binders' colons do not truncate
them) and compared verbatim after whitespace normalisation; the cost is
evaluated from the parsed tree; registrations are matched by the full
ordered regex list.  The built-in mutation suite covers instruction, code,
statement, cost, registration and forbidden-token changes.

Independent probe: I applied 23 further mutations not in the built-in
suite (instruction opcode and operands, setup pair target and source,
reload register, final move, branch condition register, failure leaf,
stage replacement, reload removal, four statement-level bounds and outputs,
a hypothesis weakening, a frame-region change, an iff flip, a reload
hypothesis, a memory-equality hypothesis, registration rename/drop/duplicate
and a `sorry`).  All 23 were rejected, each by the corresponding check.

Defects found and repaired: the reload undercount (R1) and the three
unpinned registered statements (R2).  One residual weakness, accepted:
a mutation that makes a parser raise is also counted as "rejected"; this is
conservative (it cannot accept a wrong program) but it does not distinguish
a rejected statement from an unparseable one.  The script checks no proof
term; that is `lake build`'s job.

## Ledger

- **Question.** Is the q30 packet - the driver frame, the framed `(BND)`
  stage, the `GuardIn` transfer, the reload, the `(BND)` bit test and the
  assembled `(BND)` chain - correct, non-vacuous, honestly documented and
  non-vacuously verified, with E43 still open?
- **Result.** Yes after four documentation/verifier repairs (R1-R4).  Every
  Lean statement reviewed is true as stated; the only defects were the
  verifier's reload-cost undercount, three unpinned registered statements,
  one inaccurate sentence and the missing `AUDIT-STATUS`.
- **Epistemic class.** Independent review of kernel-checked Lean plus
  structural/verifier checks; the layout-existence argument for `GuardIn20`
  is mathematical, not kernel-checked.
- **Assumptions.** Exactly `epsilon = 1/20`; `n ≥ 1`, `2 ≤ L`, `u`
  per endpoint (`3 ≤ u` for the stage, `6 ≤ u` for the guard);
  `gate L u n = true`; word width `width n L`; the `GuardIn`/`GuardIn20`
  input bundle.
- **Evidence.** `lake build --wfail` for both modules and `AssemblyP1`;
  the eleven axiom prints; `OK (1745 checks, 25 mutations rejected)`;
  23/23 independent mutations rejected; the kernel-checked instance file;
  `python3 docs/research/verify_506_m2_gap_map.py` and
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** None in the review itself; the q30 note's own
  failed approaches (assembly order, generic word width, heartbeats,
  interval disjointness, missing determinism lemma) are consistent with
  what the final code does.
- **Recommended next packet.** The `(S)` chain inside the `L ≤ 17` branch,
  then the `L`-conditional guard code, then `(U')`, then the derived tables
  and the exact E43 statement - as the q30 note recommends.
- **Branch and commit.** Review branch
  `research/506-s50-leanq30chk-20261218`, based on the q30 branch tip
  `e7660848`.

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (documentation and verifier only; no Lean statement changes); all ten packet items pass after the repairs; the count table, letter accumulators, (Q) table and derived scratch constants are prepared inputs that the E43 input model does not allow and remain unbuilt; GuardIn20's layout satisfiability is not proved; E43 stays OPEN.

# Independent review of q45: the register setup, the zeroing and the assembled letter pass (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **review of `AssemblyP1/Noisy5BLGuardRAM39.lean`, its ten
registrations in `AssemblyP1.lean`, the q45 note, the q45 verifier and the
E43 gap-map entry; PASS with repairs R1-R4** (documentation and verifier
repairs applied on the review branch
`research/506-s50-leanq45chk-20261220`; no Lean statement changed).
Session 50, 2026-12-20.  Exactly `epsilon = 1/20`; no other noise rate, no
`(GUARD)`, Theorem SG/SP, general lower bound or milestone completion is
claimed.

Reviewed: branch `research/506-s50-leanq45-20261220`, tip `0b00d432`
(`e9c47d97` the assembled letter pass, `7015c2a4` the merge of
`origin/optimal-noisy` at `108b80c9`, `0b00d432` the register setup, the
zeroing, the note, the verifier, the registrations and the E43 entry).  q44
and earlier stages were already reviewed and merged (`leanq44chk`, PASS with
repairs R1-R3, merge 362) and are not re-reviewed here; only the library
statements q45 consumes are checked.  The review branch is based on the
packet branch and merged `origin/optimal-noisy` (`18b789ba`) cleanly;
`git merge-tree --write-tree origin/optimal-noisy HEAD` is clean.

Method: every declaration of the new module was read against its library
predecessor (exact token diff of the normalised signatures), the missing
`RAM16`/`RAM22`-`RAM38` chain and the whole library were rebuilt with
`--wfail` in a copy of `.lake/build` and `.lake/config` from
`/home/lubko/ap1-506/check` with its read-only `.lake/packages` symlinked
(one module per Lake invocation), the registered endpoints' axioms were read
from the build, the verifier was rerun and attacked with 19 further
mutations, a kernel-checked instance file was added for the hypotheses, and
the width bounds and the failed-approach record were checked one by one.

## Verdicts

| Item | Verdict |
|---|---|
| 1. `Noisy5BLGuardRAM39.lean` and its ten registrations | **PASS with repairs R3** (docstring only) |
| 2. `letterAcc_runs` and the remaining `guardIn20W_frame` composition | **PASS** |
| 3. The done/not-done inventory, E43 OPEN, no unbuilt endpoint claimed | **PASS** |
| 4. Hypotheses not stronger than needed and not vacuous | **PASS** (instance file added) |
| 5. Width and overflow | **PASS** |
| 6. Build and axioms | **PASS** |
| 7. The note, gap map and verifier | **PASS with repairs R1, R4** |
| 8. The failed-approach record | **PASS with repair R2** |

## 1. The module and its ten registrations (item 1: PASS with repairs R3)

**The ten endpoints are the intended ones.**  Each was checked against the
statement it is meant to be:

| Endpoint | Intended statement | Axioms reported |
|---|---|---|
| `ldList_runs_of` | `ldList_spec` as a `Runs`: `block (ldList xs)` runs in `K = 4 * xs.length + 1` steps, loads each listed register from its cell, memory unchanged | `[propext, Classical.choice, Quot.sound]` |
| `letterSetup_runs_of` | four-pair `ldList` in `17` steps: `rCnt = cb`, `rSumBase = n L + 4`, `rSqBase = n L + 8`, `rBase = rb`, memory unchanged | `[propext, Classical.choice, Quot.sound]` |
| `letterSetup_runs` | the same discharged from `GuardIn20W` | `[propext, Classical.choice, Quot.sound]` |
| `zeroAll_runs` | three `zero4` blocks with a reloaded address register in `73` steps: count table, both accumulators zero, `rAdr = n L + 11`, `rTmp = 0`, `rOne = 1`, frame | `[propext, Classical.choice, Quot.sound]` |
| `letterPassAt_runs_frame` | `letterPassAt_runs` plus a memory frame | `[propext, Classical.choice, Quot.sound]` |
| `preserves_zero4` | `r ≠ rAdr → preserves r (block zero4)` | `[propext]` |
| `preserves_zeroAll_of` | `r ∉ {rLdTmp, rAdr, rTmp, rOne} → preserves r (zeroAll n L)` | `[propext, Quot.sound]` |
| `regVal_zeroAll_of` | a `Runs (zeroAll n L) st t 73` keeps every such register | `[propext, Classical.choice, Quot.sound]` |
| `dataDisj_layout` | the `DataDisj` record at `cbW`, `gBaseW`, `qBaseW`, `rbW`, `gbW` | `[propext, Classical.choice, Quot.sound]` |
| `letterAcc_runs` | the assembled pass (Section 2) | `[propext, Classical.choice, Quot.sound]` |

Every endpoint reports only a subset of
`[propext, Classical.choice, Quot.sound]`; none reports `sorryAx` and none
is an axiom.  The registrations are the exact ordered block at
`AssemblyP1.lean` lines 2365-2374 and the import is at line 73.

**The statements are what they say.**  `rN = 0` and `rL = 1`
(`Noisy5BLGuardRAM`/`Noisy5BLGuardRAM14`), so `letterAcc_runs`'s
`regVal t 0 = n` and `regVal t 1 = L` are `regVal t rN = n` and
`regVal t rL = L`.  `letterSetup_runs_of` reads `SBw + 0`, `SBw + 3`, `SBw + 4`
and `cellRb`, which are exactly `GuardIn20W.hCb`, `hNL4`, `hNL8` and
`hMemRb`; the four destination registers are exactly the bases
`letterPassAt_runs_frame` consumes.  `zeroAll` zeroes `[cb, cb+4)`,
`[n L+4, n L+8)` and `[n L+8, n L+12)`, which is the count table and the two
accumulator regions, and its frame excludes exactly those intervals.

**The costs are exact.**  `Runs` counts every primitive step and every
control dispatch, and the machine is deterministic, so a `Runs` derivation
has the unique cost of the execution.  The components add up:
`ldList` of `k` pairs has `2 k` instructions, so a block costs `4 k + 1`
(`13` for the three-pair block, `5` for a one-pair block, `17` for the four
pairs of `letterSetup`); `zero4` is `7` instructions, `15` steps; `zeroAll`
is `13 + 15 + 5 + 15 + 5 + 15` plus five sequencing dispatches `= 73`;
`letterAccCode` is `1 + 73 + (1 + 17 + (16 (n L) + 136 n + 13))`
`= 16 (n L) + 136 n + 105`.

**`letterPassAt_runs_frame` is exactly `letterPassAt_runs` plus the frame.**
A token diff of the two normalised signatures shows a single inserted
conjunct `∀ x : Word w, (∀ b : DNA, x ≠ encode w (cb + b.val)) → ... →
t.mem x = s.mem x`; no binder, hypothesis or conclusion changed.  The frame
is the intended one: memory outside the three four-cell regions
`cb`, `sb`, `qb` is untouched.

**Repair R3.**  The `letterAcc_runs` docstring summarised the frame as
"changes nothing outside `[cb, cb+4) ∪ [n L+4, n L+12)`".  That is a true
net-effect statement, but it is not the frame the theorem proves: the
theorem's frame is outside `[gBase, gBase+L) ∪ [cb, cb+4)`, and the
accumulator cells `[n L+4, n L+12)` are explicitly unchanged (they end
equal to the assumed `AccMem` values, proved by `haccEq`).  The docstring now
states the proved frame and the accumulator equality separately.  No Lean
declaration changed.

## 2. `letterAcc_runs` and what remains (item 2: PASS)

**`letterAccCode n L` is `(zeroAll); (letterSetup; letterPass)`**
(`.seq (zeroAll n L) (.seq (block (letterSetup n L)) letterPass)`).  The
order is the one that works: the zeroing writes `[cb, cb+4)` and
`[n L+4, n L+12)` and needs no bases; the setup then loads the bases from
the bundle cells, whose values the zeroing frame proves unchanged; the pass
then accumulates into the zeroed regions.

**The `Runs` and spec are correct.**  `letterAcc_runs` takes
`LayoutW n L u`, `UWordFits n L`, `17 ≤ n L` and `GuardIn20W` at the
concrete bases, and concludes `Runs letterAccCode st t
(16 (n L) + 136 n + 105)` with `AccMem t (n L + 4) (n L + 8)
(letterSum rr) (letterSqSum rr)`, the count table zero at `cbW`, `rN = n`,
`rL = L` and the frame outside the genome region `[gBaseW, gBaseW+L)` and
the count table `[cbW, cbW+4)`.  That is exactly the state the remaining
assembly needs, and the cost is the exact sum of the three stages
(Section 1).

**What remains is exactly the `preCodeW` assembly into `GuardIn20W`, and it
is labelled not done.**  The note's row (3) says **PARTIAL**, Section 2 says
"the `preCodeW` step rebuilding the `GuardIn20W` record is not proved", and
no such theorem exists in the module.  The remaining composition is
precisely:

* apply `preCodeW_runs` (`Noisy5BLGuardRAM36`) to the final state of
  `letterAcc_runs`: its premises `hLa`, `hL0`, `h17`, `hCbNL`, `hCbGBase`,
  `hGBaseGb`, `hGenLt`, `hAccGBase`, `hLreg`, `hCbCell`, `hGBaseCell`,
  `hGbCell`, `hGenome`, `hAcc` are all available - `hLreg` is
  `regVal t 1 = L`, `hAcc` is the `AccMem` conclusion, `hGenome` and the
  three cells are preserved by the frame (they lie outside both excluded
  regions), and the layout facts are `LayoutW`/`DataDisj` - and it returns
  `GMem`, `CntMem` (with the read counts), `GenomeFlat`, the preserved
  accumulators and a `PassFrame` outside `gBase` and `cb`;
* then `guardIn20W_frame` (`Noisy5BLGuardRAM37`) with `DataDisj`, that
  `PassFrame`, `GMem`, `CntMem`, `regVal 0` and `regVal 1` rebuilds every
  field of `GuardIn20W`.

So there is no visible data-level obstacle; the recorded obstacle is
elaboration cost (Section 8).  Nothing in the note or the module claims this
composition is done.

## 3. The done/not-done inventory (item 3: PASS)

* The `(Q)` table and the `56^(L-1)` loop remain: row (4) is "Not done;
  still prepared inputs", Section 2 says `QTabMem` has no `Runs` theorem and
  `B2 = 2 * 56 ^ (L - 1)` needs an exponentiation loop with no proved
  `Runs`.
* E43 is OPEN: the gap-map entry keeps `LABEL: OPEN`, its `STATUS` says
  `E43 stays OPEN`, the note's Section 3 says so, and row (5) is "Not done:
  E43 stays OPEN".
* No endpoint is claimed that does not build.  The ten names of the note's
  "New registered endpoints" list are exactly the ten registered theorems,
  and every one is present and builds.  This is the check that failed in
  q44 (the RAM38 docstring claimed `letterAccCode`/`letterAcc_runs` before
  they existed): here the RAM39 module docstring claims only the setup and
  the zeroing and says the `preCodeW` assembly, the `(Q)` table and the
  `56^(L-1)` loop are not done, and the note claims nothing beyond the
  built declarations (after R1, Section 7).

## 4. Hypotheses (item 4: PASS, instance file added)

**Not vacuous (kernel-checked).**
[docs/research/verify_506_guard_q45_review_instance.lean](verify_506_guard_q45_review_instance.lean)
contains two instances:

* `letterPassAt_runs_frame` at genuinely small values (`w = 8`, `n = 2`,
  `L = 2`, `rb = 100`, `cb = 17`, `sb = 30`, `qb = 40`, two length-two reads
  of letter `1`, memory `1` on `[100, 104)` and `0` elsewhere): every
  hypothesis is inhabited and the theorem's full conclusion, including the
  frame, is the stated type.  All evaluations are tiny (two reads, small
  numerals; no `Finset` card and no `List.ofFn`).
* `letterAcc_runs` at the smallest values the gate admits (`L = 2`,
  `u = 6`, `n = 200000000`, since `gate 2 6 n` is
  `10 ^ 7 * 2 * (6 + 1 + 3) ≤ n`): `LayoutW`, `UWordFits`, `17 ≤ n L` and
  `GuardIn20W` at `guardState` are inhabited jointly (via `layoutW_facts`,
  `uWordFits_of_gate` and `guardIn20W_at`), and the endpoint applies.  The
  `Runs` conclusion is only type-checked, never evaluated; the only
  computation is the gate.

`lake env lean` on the file exits 0.

**Not stronger than needed.**  Each hypothesis of `letterAcc_runs` is
consumed: `LayoutW` supplies `hLW`, `hnL12_SB`, `hg_SB`, `hrbSB`, `hSB17`
and `hAccW` (and `DataDisj` via `hgbSB`, `hrbSB`, `hg_SB`); `UWordFits`
supplies `h4w`, `hfitS`, `hfitQ`, `hfit2`, `hw1`; `17 ≤ n L` is used exactly
to get `cbW = 17 ≤ n L` (through `DataDisj.hCbNL`); `GuardIn20W` is the
standard bundle, of which this endpoint consumes `hCb`, `hNL4`, `hNL8`,
`hMemRb`, `hZero`, `hOnev`, `hCb4`, `hRbW`, `hReads`, `hAcc`, `hN`, `hL`,
`hAccW`.  `17 ≤ n L` is not derivable from `LayoutW` and `UWordFits` (they
do not force `n L ≥ 17`), so it is a necessary separate hypothesis, and it
is exactly the gate condition (`nL_ge`).  `zeroAll_runs`'s `cb ≤ n L` is
likewise the concrete `DataDisj.hCbNL`.  No hypothesis needed narrowing and
none is vacuous.

## 5. Width and overflow (item 5: PASS)

Every intermediate value is below `2 ^ width n L` under the hypotheses of
`letterAcc_runs`:

| Value | Bound | Hypothesis |
|---|---|---|
| read address, pointer, read-region end | `≤ rbW + n L + L = gbW + L` | `GuardIn20W.hRbW` (strict) |
| count cell `cbW + a` | `≤ 20` | `LayoutW.hCb4` (`cbW + 4 ≤ 2^width`) |
| accumulator cells `n L + 4 + a`, `n L + 8 + a` | `≤ n L + 11` | `LayoutW.hAccW` (`n L + 12 < 2^width`) |
| scratch cells `SBw + k`, `k ≤ 15` | `< SBw + 32 ≤ bndBaseW` | `LayoutW.hSB` |
| `(Q)` table end | `qBaseW + 9 GQ u ≤ SBw` | `LayoutW.hq_SB` |
| genome end | `gBaseW + L ≤ SBw` | `LayoutW.hg_SB` |
| register `n` | `n ≤ Pw n L < 2^width` | `UWordFits.hnP`, `hlt` |
| register `L`, a letter count | `L ≤ Pw n L < 2^width` | `UWordFits.hLP`, `hlt` |
| letter-sum word `Σ counts` | `≤ n L` | `UWordFits.hfitS` (`n L + L`) |
| square-sum word `Σ counts^2` | `≤ n L^2` | `UWordFits.hfitQ` (`n (L L) + L L`) |
| one count squared | `≤ L^2` | `UWordFits.hfit2` |

**The largest intermediate value is the read-region end
`rbW n L u + n L + L = gbW n L u + L`**, bounded strictly by
`GuardIn20W.hRbW : rb + n L + L < 2 ^ width n L`.  **The largest stored
data word is a square-sum accumulator entry, `≤ n L^2`**, bounded by
`UWordFits.hfitQ`.  The address bound is the numerically larger one:
`n L^2 ≤ Pw^2 = SBw < SBw + 32 ≤ rbW`, so `n L^2 < rbW + n L + L`.  The
`B2 = 2 * 56 ^ (L - 1)` argument of `GuardIn20W` is not read, written or
bounded by `letterAcc_runs` (it is a parameter the proof never uses); in the
assembled guard it needs `L ≤ 17` (`b2_lt_width`).  The step counts are
`Nat` values in the proposition, not machine words, so they raise no width
question.

## 6. Build and axioms (item 6: PASS)

The copied build contained `RAM1`-`RAM21` (minus `RAM16`) and no
`RAM22`-`RAM39`; `RAM16` and `RAM22`-`RAM38` were rebuilt one module per
Lake invocation, then the new module and the library:

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM39`:
  `Build completed successfully (9410 jobs).`
* `lake build --wfail AssemblyP1` (whole library):
  `Build completed successfully (10090 jobs).`
  No warning, so no `sorry`/`admit` warning and no declaration warning.
* Every one of the ten registrations reports only a subset of
  `[propext, Classical.choice, Quot.sound]` (`preserves_zero4` only
  `[propext]`, `preserves_zeroAll_of` `[propext, Quot.sound]`); no
  `sorryAx`.
* No `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` occurs in the module
  (the only textual occurrences are in the docstring's negative sentence).
* `python3 docs/research/verify_506_m2_gap_map.py`:
  `OK: 1342 gap-map checks passed`.
* `python3 scripts/check-research-docs.py`: passed.
* `python3 paper/test-proof-links.py`: `Ran 12 tests ... OK`.
* `python3 scripts/check-headlines.py`: 133 explicit headline statements,
  52 MainResults signatures, all linked.

## 7. The note, gap map and verifier (item 7: PASS with repairs R1, R4)

**The note and the gap map.**  E43 stays OPEN in the note, in the entry's
`LABEL` and in its `STATUS`; the parts not done are labelled not done
(Section 3), and no claim goes beyond the proved statements.  The entry has
exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and `STATUS` line (this review
replaces the stale q44 `AUDIT`/`AUDIT-STATUS`; the `NOTE`/`STATUS` stay
q45's, which this review verified).

**Repair R1.**  The note's Section 1 said `letterAccCode n L` is
`(letterSetup); (zeroAll; letterPass)`; the definition is
`(zeroAll); (letterSetup; letterPass)` (Section 2).  The note now states the
definition's order.

**The verifier is exact where it matters.**  `verify_506_guard_q45.py`
strips comments, normalises whitespace, and pins all ten theorem
declarations verbatim (binders and type up to the proof), the bodies of
`letterSetup`, `zeroAll` and `letterAccCode`, the ordered registration
block, the E43 entry shape, the note's not-done markers and the
`STATUS` identity.  A completeness scan over every declaration keyword
(with attributes, modifiers and indentation) rejects any new declaration.
The `WHOLE` comparison is exact, so no statement-level mutation can survive
even if a secondary assertion were weaker.

**Repair R4 (verifier).**  Three weaknesses were found by mutation and
repaired:

* the E43 `NOTE` check was a substring test (`"lean-506-guard-q45-506.md"`
  and `"§3"`), so a `.bak` suffix on the note name in the citation
  survived; it is now an exact comparison with the expected citation;
* the note's quoted costs and opening status were not pinned: changing
  ``in `73` steps`` to ``in `72` steps``, ``in `17` steps`` to ``in `16`
  steps``, the ledger's `16 (n L) + 136 n + 105`, the Section 4
  `16 * (n * L) + 136 * n + 13`, or the opening ``so E43 stays OPEN`` to
  "E43 is closed" all survived.  The verifier now pins the note's cost
  inventory (three `` `17` steps ``, three `` `73` steps ``, four
  `136 n + 105`, one `136 * n + 13`) and the opening sentence;
* seven mutations are added to the suite (the five note mutations above,
  the `.bak` NOTE, and a removed import), so it grows from 34 to 41 and the
  printed count from 70 to 75.

The repaired verifier prints `OK: 75 checks, 41 mutations rejected`.

**Further mutation attack.**  Beyond the 41 the repaired verifier rejects,
19 further mutations were tried: statement-level ones (weakened `rL`
conclusion, weakened `hdisjC`, swapped `AccMem` statistics in the pass,
letter-pass cost `+14`, swapped `zeroAll` cells, reordered `letterAccCode`),
unpinned-declaration ones (attributed theorem, indented lemma, attribute,
macro), registration ones (extra `RAM38` registration), gap-map ones
(`AUDIT-STATUS` content, `.bak` NOTE), note ones (three cost changes, opening
status), and a `set_option maxHeartbeats 0` insertion.  16 were killed, among
them every statement-level one.  The 3 survivors do not change a claim:
`AUDIT-STATUS` content is review prose (and the gap-map verifier requires it
to match the review's section verbatim), the extra `RAM38` registration is
outside this verifier's scope (the q44 verifier pins that list), and the
heartbeat option changes no statement (the kernel check is unaffected).

## 8. The failed-approach record (item 8: PASS with repair R2)

Checked against the sources:

* **(a) `readsFlat_frame` on the whole frame term (heartbeat blowup;
  inlined instead).**  `readsFlat_frame` is imported and opened in RAM39 but
  never applied; the read-region argument is indeed inlined: `hReads1`
  proves `ReadsFlat` pointwise from the zeroing frame (`h1fr`) and the
  bounds, and the per-read frame in the outer induction goes through
  `ReadsMem_frame_disj`.  Consistent with the record.
* **(b) `omega` on `gBaseW`/`GQ` goals.**  The final `letterAcc_runs` proof
  materialises the layout facts (`hnL12`, `hgSB`, `hrbSB`, `hSB17`) and uses
  `omega` only on goals without `SBw`/`Pw`.  Repair R2: the record said
  "every such side condition was replaced", but `dataDisj_layout` still has
  three small `unfold ...; omega` steps (two unfold `gBaseW`); there the
  `LayoutW` bundle is an opaque hypothesis, so `omega` never sees
  `Nat.log`/`Nat.pow`.  The note now says this.
* **(c) the `preCodeW`/`GuardIn20W` record application (4M-heartbeat
  budget, SIGKILL).**  No artifact remains (the assembly is not attempted in
  the module).  The retained q45 build logs show repeated heartbeat
  timeouts during development at 200000, 1000000 and 2000000 heartbeats,
  and the final `letterAcc_runs` carries `maxHeartbeats 1000000`, so the
  record is consistent in kind; the exact 4000000 budget and the SIGKILL
  cannot be independently confirmed from the retained sources.
* **(d) the `RAM22`-`RAM38` chain in one Lake invocation.**  Independently
  reproduced in this review: a single `lake build` over the missing chain
  was SIGKILLed twice (the session cgroup is 14 GiB with no swap), while one
  module per invocation built every module.  Accurate.

## Repairs

* **R1.** `docs/research/lean-506-guard-q45-506.md`: the Section 1
  description of `letterAccCode` now gives the stage order of the definition
  (`(zeroAll); (letterSetup; letterPass)`).
* **R2.** `docs/research/lean-506-guard-q45-506.md`: the failed-approach
  record for `omega` is qualified (three `unfold ...; omega` steps remain in
  `dataDisj_layout`, where the layout bundle is opaque).
* **R3.** `AssemblyP1/Noisy5BLGuardRAM39.lean`: the `letterAcc_runs`
  docstring now states the proved frame (`[gBase, gBase+L) ∪ [cb, cb+4)`)
  and the accumulator equality, instead of a different net-effect summary.
  No Lean declaration changed.
* **R4.** `docs/research/verify_506_guard_q45.py`: exact E43 `NOTE`
  citation, pinned note cost inventory and opening status, seven more
  mutations (34 to 41; 70 to 75 checks).

## Ledger

- **Question.** Is the q45 packet - the register setup, the zeroing
  composition, the letter-pass frame and the assembled `letterAcc_runs`, its
  ten registrations, the q45 note, the exact verifier and the E43 entry -
  correct, exact about what is and is not done, and free of overclaims?
- **Result.** Yes, after R1-R4: the ten endpoints are the intended
  statements and axiom-clean, the costs `17`, `73`, `16 (n L) + 136 n + 13`
  and `16 (n L) + 136 n + 105` are exact, the hypotheses are inhabited at
  small and at gate-minimal values, every intermediate value is below
  `2^width`, and E43 stays OPEN with the `preCodeW` assembly, the `(Q)`
  table and the `56^(L-1)` loop labelled not done.
- **Epistemic class.** Kernel-checked Lean (module and full library
  `--wfail` build, axiom audit), an exact finite verifier with a mutation
  attack, a kernel-checked non-vacuity instance, plus an independent
  structural review.  No proof of the open milestone item.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); in the
  assembled statements `LayoutW n L u`, `UWordFits n L` and `17 ≤ n L`
  (plus `cb ≤ n L` in `zeroAll_runs`).
- **Evidence.** [Noisy5BLGuardRAM39.lean](../../AssemblyP1/Noisy5BLGuardRAM39.lean),
  the `RAM39` registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [lean-506-guard-q45-506.md](lean-506-guard-q45-506.md),
  [verify_506_guard_q45.py](verify_506_guard_q45.py),
  [verify_506_guard_q45_review_instance.lean](verify_506_guard_q45_review_instance.lean),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`,
  `python3 paper/test-proof-links.py`, `python3 scripts/check-headlines.py`.
- **Failed approaches.** Not a failed proof; the review found (a) the note's
  stage-order description (R1), (b) the broad `omega` wording (R2), (c) the
  docstring's frame summary (R3), and (d) the verifier's substring `NOTE`
  check and unpinned note costs (R4).  In the extra mutation attack the
  survivors were only review prose, an out-of-scope registration and a
  heartbeat option.
- **Recommended next packet.** Finish the `preCodeW` assembly into
  `GuardIn20W` using `letterAcc_runs`, `preCodeW_runs` and
  `guardIn20W_frame`, keeping every `omega` goal free of `gBaseW`/`GQ`;
  then the `(Q)` table and the `56^(L-1)` exponentiation loop, and finally
  drop the prepared inputs from the bundle to close E43.
- **Branch and commit.** `research/506-s50-leanq45chk-20261220`, based on
  `research/506-s50-leanq45-20261220` (`0b00d432`) with `origin/optimal-noisy`
  (`18b789ba`) merged; the review commit is on that branch.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (R1 the q45 note's Section 1 described `letterAccCode` as `(letterSetup); (zeroAll; letterPass)`; the definition is `(zeroAll); (letterSetup; letterPass)` and the note now says so; R2 the failed-approach record's "every such side condition" is qualified: three small `unfold ...; omega` steps remain in `dataDisj_layout`; R3 the `letterAcc_runs` docstring summarised the frame as "nothing outside [cb, cb+4) ∪ [n L+4, n L+12)" while the proved frame is outside [gBase, gBase+L) ∪ [cb, cb+4) with the accumulator cells equal to their assumed values; R4 the q45 verifier's NOTE citation is now exact, the note's quoted cost inventory and opening status are pinned, and seven mutations are added (34 to 41; 70 to 75 checks)). The ten endpoints are axiom-clean, the assembled cost 16 (n L) + 136 n + 105 is exact, the hypotheses are inhabited at small and at gate-minimal values, every intermediate value is below 2^width, and E43 stays OPEN with the preCodeW assembly, the (Q) table and the 56^(L-1) loop labelled not done.

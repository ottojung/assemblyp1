# Independent review of q42: the real genome pass and count table (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R4** (R1 and R2 documentation in the q42 note,
R3 the q42 verifier, R4 the E43 gap-map audit fields; no Lean statement
changed, so the reviewed module was not rebuilt).  Session 50, 2026-12-20,
reviewer branch `research/506-s50-leanq42chk-20261220`, based on
`origin/research/506-s50-leanq42-20261220` (tip `7ef80e83`, containing the
signed commit `52af9c30`) after merging `origin/optimal-noisy`.  Exactly
`epsilon = 1/20`; no other noise rate is considered.  No milestone
completion, `(GUARD)`, Theorem SG/SP or general lower bound is claimed, and
E43 stays OPEN.

Reviewed: `AssemblyP1/Noisy5BLGuardRAM36.lean`, its new `#print axioms`
registrations in `AssemblyP1.lean`, `docs/research/lean-506-guard-q42-506.md`,
`docs/research/verify_506_guard_q42.py` and the updated E43 entry of
`docs/research/m2-gap-map-506.md`.  q41 and earlier stages are treated as
reviewed and merged; they are re-checked only where q42 depends on them.

## Verdicts

| Packet item | Verdict |
|---|---|
| 1. `preCodeW n L` is real code built from the setup, the countdown copy loop, the pointer reload and `innerCode`; it really copies the genome and builds the count table | **PASS** (Section 1) |
| 2. `preSetupW_runs`: 35 steps, zeroes the count table, memory effect | **PASS** (Section 2) |
| 3. `CopyInv` invariant and `preCopy_step`: inductive, exactly 13 steps per letter | **PASS** (Section 3) |
| 4. `copyLoop_runs`: `14 (L - k) + 1` | **PASS** (Section 4) |
| 5. `preCodeW_runs`: `30 L + 43` recomputed from the pieces; GMem/CntMem conclusions; explicit two-interval frame | **PASS** (Section 5) |
| 6. Count table reuses the proved `innerCode_runs` (`16 L + 1`) with the same statement and hypotheses | **PASS** (Section 6) |
| 7. What remains: accumulators, `(Q)` table, scratch constants are prepared inputs; `GuardIn20W` is not assembled; no explicit total `C`; E43 OPEN | **PASS** (Section 7) |
| 8. Build and axioms: `lake build --wfail` clean for the module and `AssemblyP1`; axiom subsets; no `sorry`/`admit`/new axiom; proof-link, headline, docs and gap-map checks pass | **PASS** (Section 8) |
| 9. The verifier: exact parsing, not substring matching, and non-vacuous under further mutations | **PASS with repairs R3** (Section 9) |
| 10. The E43 gap-map update: accurate, unaudited label, no label upgrade | **PASS with repairs R4** (Section 10) |

## 1. The pass is real code (item 1: PASS)

`preCodeW n L` is a `CleanRAMMachine.Code` term, not a placeholder:

```
preCodeW n L = .seq (block (preSetupW n L))
  (.seq (.loop rK (block preCopyBodyW))
    (.seq (block [.mov rPtr rBase]) AssemblyP1.Noisy5BLGuardRAM.innerCode))
```

* `preSetupW n L = ldList [(rCnt, SBw n L + 0), (rPtr, SBw n L + 1),
  (rBase, cellGb)] ++ preTailW`: `ldList` is the library `imm`/`load` pair
  list (`Noisy5BLGuardRAM19`), `preTailW` is 11 concrete instructions.
* `preCopyBodyW` is 6 concrete instructions: `rAdr := rBase + rJ;
  rA := mem rAdr; rAdr2 := rPtr + rJ; mem rAdr2 := rA; rJ := rJ + 1;
  rK := rK - 1`.
* the loop register `rK = 21` is decremented by the body, so the loop
  terminates by `Runs.done` at `rK = 0`; `rK` is not used by `innerCode`
  (which uses `rJ = 3`, `rPtr = 4`, `rCnt = 6`, `rTmp = 7`, `rA = 8`,
  `rAdr = 9`, `rOne = 10`).
* the final component is the library counting loop `innerCode`, not a sketch.

Every component has a completed proof (no `sorry`, no `admit`, no `axiom`;
Section 8).  The two tables are really built: `preCodeW_runs` concludes
`GMem t gBase g` and `CntMem t cb (fun a => readCount g a)`, and `GMem` and
`CntMem` are the exact pointwise memory predicates (`Noisy5BLGuardRAM3` and
`Noisy5BLGuardRAM`), with `readCount g a` the number of positions of `g`
equal to `a`.  The copy loop writes `g j` to `gBase + j` for every
`j : Fin L` (`CopyInv.hG` at `k = L`), and the counting loop reads the flat
genome at `gb` and increments `cb + letter` once per position.

One non-blocking observation: `rT = 12` is declared but never used by the
module.  It is harmless, and `innerCode` indeed never touches it.

## 2. The setup (item 2: PASS)

`preSetupW` has length 17 (`ldList` of 3 pairs = 6, `preTailW` = 11).
`block_runs` gives `2 * 17 + 1 = 35` steps, exactly the `35` of
`preSetupW_runs`, and every primitive costs one step in the `Runs` model
(`Runs.prim`).

Memory effect: the three loads leave memory unchanged; the four stores write
`cb, cb+1, cb+2, cb+3` to zero.  The theorem concludes exactly
`(∀ a : DNA, memVal t (cb + a.val) = 0)` and
`OutFrame st.mem t.mem gBase 0 cb 4`.  `OutFrame` (`Noisy5BLGuardRAM35`) is a
genuine two-interval frame: agreement at every `x < 2^w` outside
`[gBase, gBase)` and `[cb, cb+4)`, i.e. outside the count table.  The proof
goes through `update4_zero_other` for the frame and `update4_zero` for the
zero cells, with `hCb4 : cb + 4 ≤ 2^width` keeping the addresses in range.
Registers: `rJ = 0`, `rK = L` (read from `rL = 1`), `rBase = gb`,
`rPtr = gBase`, `rCnt = cb`, `rOne = 1`.  Registers `0` and `1` (the bundle's
`n` and `L`) are not written: `rLdTmp = 30`.

## 3. `CopyInv` and `preCopy_step` (item 3: PASS)

`CopyInv st0 st L gb cb gBase g k` records `k ≤ L`, `rJ = k`, `rK = L - k`,
the base registers, `GenomeFlat st gb g`, the copied prefix
(`memVal st (gBase + j) = (g j).val` for `j.val < k`) and the frame
`st.mem = st0.mem` outside `[gBase, gBase + k)`.

It is inductive.  `copyInv_init` establishes it at `k = 0` (the prefix and
frame conditions are vacuous), and `preCopy_step`, for `k < L`, returns
`CopyInv ... (k + 1)`:

* `rJ` becomes `k + 1` (`bin_add_val`), `rK` becomes `L - (k + 1)`
  (`bin_sub_val`, no underflow since `k < L`);
* `hG` at `j.val < k + 1`: for `j.val = k` it is the store
  (`memVal_store_same`), otherwise the store is at a different cell
  (`memVal_store_other`) and `inv.hG` applies;
* `hFrame` extends by one address: the store at `gBase + k` is the only
  memory write of the body, and `x` outside `[gBase, gBase+k+1)` with
  `x ≠ gBase + k` is outside `[gBase, gBase+k)`.

Step count: `preCopyBodyW` has length 6, so the body block is
`2 * 6 + 1 = 13` steps, exactly the `13` of `preCopy_step`.  (The note said
"21" in two places, a leftover from the abandoned 10-instruction body; see
R1.)

## 4. The copy loop (item 4: PASS)

`copyLoop_runs` proves, by induction on `m = L - k`, that the countdown loop
runs `14 * m + 1` steps: each iteration costs `1` (loop dispatch) `+ 13`
(body) and the final test costs `1`, so `K = 14 (L - k) + 1`.  The base case
`m = 0` is `Runs.done` at `rK = 0` (one step).  The final invariant is at
`k = L` and `rK = 0`.  The arithmetic is exact and the induction hypothesis
is applied at `jj + 1` with `(jj + 1) + m = L`.

## 5. `preCodeW_runs` (item 5: PASS)

The total is recomputed from the pieces, remembering that `Runs.seq` costs
`1 + j + k` (three `.seq` nodes in `preCodeW`):

| Piece | Steps |
|---|---|
| setup block | 35 |
| copy loop from `k = 0` | `14 L + 1` |
| pointer reload block `[.mov rPtr rBase]` | `2 * 1 + 1 = 3` |
| `innerCode` | `16 L + 1` |
| three `.seq` dispatches | 3 |
| **total** | `35 + (14 L + 1) + 3 + (16 L + 1) + 3 = 30 L + 43` |

The naive sum without the dispatches is `30 L + 40`; the extra `3` is
exactly the three sequencing steps, and the proof's `hC` uses
`1 + 35 + (1 + K2 + (1 + 3 + (16 * L + 1))) = 30 * L + 43` with
`K2 = 14 * (L - 0) + 1`.  The claim `K = 30 L + 43` is stated as an equation
of the existential cost, not just as a bound.

Conclusions: `GMem t gBase g` (the copy), `CntMem t cb (readCount g)` (the
count table), `GenomeFlat t gb g` (the source region unchanged),
`AccMem t (nL+4) (nL+8) (letterSum rr) (letterSqSum rr)` (the accumulators
preserved), and the explicit frame

```
∀ x, x < 2^width → ¬(gBase ≤ x ∧ x < gBase + L) →
  ¬(cb ≤ x ∧ x < cb + 4) → memVal t x = memVal st x.
```

The frame is proved by composing the `innerCode` frame (outside the count
table), the copy-loop frame (outside `[gBase, gBase+L)`) and the setup frame
(outside the count table), and uses `cb + 4 ≤ gBase`,
`nL + 12 ≤ gBase` and `cb ≤ nL` to place the accumulator and scratch regions
outside the written intervals.

## 6. Reuse of `innerCode_runs` (item 6: PASS)

`innerCode_runs` is applied with `Y = g`, `start = gb`, `cntBase = cb`,
`sumBase = nL + 4`, `sqBase = nL + 8`.  Every hypothesis is discharged by
the same fact the library theorem requires, with no weakening:

* `hLw` the layout's `L < 2^width`; `hstart` is `hGenLt : gb + L < 2^width`
  (exactly the strict form); `hcnt` is `hCb4 : cb + 4 ≤ 2^width`;
  `hdisj` is `Or.inr hCbGb` (`cb + 4 ≤ gb`);
* `hCS`/`hCQ` from `hCbNL : cb ≤ nL`; `hsum4`/`hsq4` from the layout's
  `hAccW : nL + 12 < 2^width`;
* `hJ = L`, `hPtr = gb`, `hCnt` the zeroed table, `hCntReg = cb`, `hOne = 1`,
  `hRead` is `GenomeFlat s3 gb g`, `hAcc` the preserved accumulators.

The returned statement is exactly the same `Runs innerCode s t (16 L + 1)`
with the same conclusions, so the count table is the library loop, not a
re-proved counting argument.

## 7. What remains (item 7: PASS)

The note says exactly the true state: the letter accumulators, the `(Q)`
table and the scratch constants are still prepared inputs of `GuardIn20W`
(preserved by the pass, not built); the `GuardIn20W` bundle is not assembled
after the pass; and the explicit total `C` theorem covering preprocessing
plus the guard is not proved (Section 2 and the result table's row (2) `NOT
DONE`).  E43 is labelled OPEN and described as OPEN.  `GuardIn20W` has 44
fields (19 from `GuardInW` plus 25 own), matching the note.  The preservation
argument for the other fields is explicitly informal (it is given as the
reason the bundle is not yet assembled), which is honest.

## 8. Build and axioms (item 8: PASS)

* `lake build` of `AssemblyP1.Noisy5BLGuardRAM36`, run as one module per
  invocation with `LEAN_NUM_THREADS=1` (Lake 5 has no `-j` flag, so this
  guarantees one Lean process at a time): **Build completed successfully
  (9407 jobs)**.
* `lake build --wfail` of the whole library `AssemblyP1`: **Build completed
  successfully (10087 jobs)**, no warning line.
* `#print axioms` at `AssemblyP1.lean:2325-2328`: `preSetupW_runs`,
  `preCopy_step`, `copyLoop_runs` and `preCodeW_runs` each report
  `[propext, Classical.choice, Quot.sound]`, a subset of the allowed axioms.
* No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in the comment-stripped module, and
  no fixed `SB` (only `SBw`).
* `python3 paper/test-proof-links.py`: 12 tests, OK.
  `python3 scripts/check-headlines.py`: 133 headline statements and 52
  MainResults signatures, all linked.  `python3
  scripts/check-research-docs.py`: passed.  `python3
  docs/research/verify_506_m2_gap_map.py`: OK.  `python3
  docs/research/verify_506_guard_q42.py`: OK.

## 9. The verifier (item 9: PASS with repairs R3)

Exact parsing, not substring matching: `verify_506_guard_q42.py` strips
comments, normalises whitespace, extracts each declaration (`signature` for
binders and type up to the first depth-0 `:=`, `block` for definitions and
structures) and compares it for **equality** with a golden string.  The
golden set covers all 16 theorems, 4 definitions and the `CopyInv`
structure, plus an explicit completeness condition.  The cost expressions
are parsed out of the `Runs` statements and compared to `13`,
`14 * (L - k) + 1` and `30 * L + 43`.

Rerun on the reviewed sources: initially `OK: 466 checks, 18 mutations
rejected`, after R3 `OK: 625 checks, 23 mutations rejected`.

I ran 24 further mutations beyond the built-in 18 (statement-level,
definition, structure, registration, gap-map, note and declaration-form).
Of these, 8 were initially **not** rejected and exposed real gaps, now
repaired:

* a gap-map `LABEL: OPEN` upgrade to `PROVED-AUDITED` was not rejected by
  the q42 verifier (the m2 gap-map verifier would reject it through the
  label-token rule, but the q42 verifier should stand alone);
* 7 declaration-form evasions were accepted by the completeness check:
  `lemma`, `example`, `abbrev`, `instance`, an indented `theorem`, a
  `private theorem` and a `noncomputable def`, because it only scanned
  `^theorem|^def|^structure` at column 0.

The other 16 were rejected (for example: setup cost 35→34, setup frame
length 4→3, zero conclusion 0→1, copy-step conclusion `k+1`→`k`,
`CopyInv.hK` `L-k`→`L`, loop final invariant `L`→`k`, `GenomeFlat` base
`gb`→`gBase`, `CntMem` base `cb`→`gBase`, hypothesis `nL+12`→`nL+8`,
`hGenLt` `<`→`≤`, `preTailW` constant, loop register `rK`→`rT`, store source
`rA`→`rAdr`, registration form, and a note `STATUS` edit).  One probe
renaming §3 to "3. Status" is not a defect: section 3 still exists, so the
citation still resolves.

R3 fixes the gaps: the completeness scan now covers every declaration
keyword, attributes, modifiers and indentation (and pins `rK`/`rT`), and the
verifier checks `LABEL: OPEN` and the existence of the note's §3.  Five
mutations were added (label upgrade, §3 renumbering, unpinned lemma,
scratch-register change, continuation after a blank line).  The `block`
extractor now stops at the next column-0 line rather than the next blank
line, so a term continued after a blank line is caught.

## 10. The gap-map update (item 10: PASS with repairs R4)

The q42 commit changed only the E43 `NOTE` (now citing the q42 note §3) and
`STATUS` (the note's §3 quote).  `LABEL` stayed `OPEN`; no label was
upgraded.  The text is accurate: two tables are built, the rest are prepared
inputs, the bundle is not assembled and the E43 theorem is not proved.  The
entry still has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and `STATUS`
line.

R4 updates `AUDIT`/`AUDIT-STATUS` to this review (§Overall).  The previous
`AUDIT-STATUS` (q41) said "No derived table is built in-program", which is no
longer true, so it must be replaced rather than kept.  `NOTE`/`STATUS` are
unchanged, since they remain accurate.

## Repairs

* **R1** (note `docs/research/lean-506-guard-q42-506.md`): the
  `preCopy_step` cost is corrected from 21 to 13 in Sections 1 and 4 (the
  theorem is `Runs (block preCopyBodyW) st t 13`; 21 was the cost of the
  abandoned 10-instruction body), and the Section 4 verifier description no
  longer says "exact integer arithmetic" (the verifier compares exact
  normalised declarations).
* **R2** (same note): the ledger's epistemic class now cites this review
  instead of saying "Not yet independently reviewed"; the Section 4 mutation
  list mentions the abbreviation, label and completeness mutations.
* **R3** (`docs/research/verify_506_guard_q42.py`): the completeness scan
  covers all declaration forms and the scratch registers; the E43
  `LABEL: OPEN` and the note's §3 are checked; `block` stops at the next
  top-level line; the docstring says 13; five mutations added.  The verifier
  passes at `OK: 625 checks, 23 mutations rejected`.
* **R4** (`docs/research/m2-gap-map-506.md`, E43): `AUDIT` and
  `AUDIT-STATUS` now cite this review; no line was duplicated and no label
  changed.

No Lean statement was found wrong; nothing was narrowed in the module.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (R1 the q42 note's `preCopy_step` cost is corrected from 21 to 13 and the verifier description from "integer arithmetic" to exact declaration comparison; R2 the note's epistemic class cites this review; R3 the q42 verifier now pins every declaration form (lemma, example, abbrev, instance, indented, private, noncomputable) and the scratch registers `rK`/`rT`, checks the E43 `LABEL: OPEN` and the note's §3, and rejects 5 more mutations; R4 the E43 `AUDIT`/`AUDIT-STATUS` now cite this review).  `preSetupW_runs` (35), `preCopy_step` (13), `copyLoop_runs` (14 (L - k) + 1) and `preCodeW_runs` (30 L + 43) are genuine kernel-checked `Runs`; the letter accumulators, the (Q) table and the scratch constants are still prepared inputs, the GuardIn20W bundle is not assembled after the pass, and E43 stays OPEN.

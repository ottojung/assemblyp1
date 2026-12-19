# Independent review of the q37 packet: the E43 runtime theorem for the assembled guard (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **review note**.  Reviewed branch
`research/506-s50-leanq37-20261219` (tip `ae19ed4d`), re-based as
`research/506-s50-leanq37chk-20261219`; the reviewed files are
`AssemblyP1/Noisy5BLGuardRAM30.lean`, `AssemblyP1/Noisy5BLGuardRAM31.lean`,
their registrations in `AssemblyP1.lean`,
[lean-506-guard-q37-506.md](lean-506-guard-q37-506.md),
[verify_506_guard_q37.py](verify_506_guard_q37.py) and the E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md).  q36 and earlier stages are not
re-reviewed except where q37 depends on them.  Exactly `epsilon = 1/20`; no
other noise rate is considered.  This review proves no new Lean statement:
the modules are checked by `lake build --wfail`, the review's own experiments
are scratch files outside the repository.

## Verdicts

| Item | Verdict |
|---|---|
| 1. the assembled E43 runtime theorem (`e43_runs`) | PASS |
| 2. `GuardInW`/`GuardIn20W` at `SBw n L = Pw^2` | PASS |
| 3. `guardState`, the 21 scratch cells, the regions and the fits | PASS |
| 4. `LayoutW` and `layoutW_facts` | PASS with repairs R2 |
| 5. `exists_guardIn20W` | PASS with repairs R1, R3 |
| 6. Goal (2) derived tables | PASS |
| 7. width and overflow | PASS |
| 8. build and axioms | PASS |
| 9. note, gap map and verifier | PASS with repairs R2-R4 |
| 10. the failed-approach record | PASS |

## 1. The assembled E43 runtime theorem (PASS)

`e43Code = .seq (block testL17) (.branch rLt smallCode bigCode)`, and
`e43_runs` concludes `∃ t K, Runs e43Code st t K ∧ K ≤ 800008 * (n * L + 1) ∧
regVal t outOK = (if psiOK ... then 1 else 0)`.

* Every step is charged.  The proof is `Runs.seq hrun0 (Runs.yes/no ... hrun1)`:
  the sequence rule charges `1`, `testL17_runs` charges `5`
  (`2 * testL17.length + 1`, `testL17.length = 2`), the dispatch charges `1`,
  and the branch charges its own `K`.  The witness is `1 + 5 + (1 + K)`, and
  `K ≤ 800008 * (n L + 1)` follows from `K ≤ 800000 * (n L + 1)` (the larger
  branch) since `7 + 800000 (n L + 1) <= 800008 (n L + 1)` for `n L + 1 >= 1`.
  The statement `C = 800008` is a valid upper bound; it is not claimed tight
  (`800007` would do), and the note does not claim tightness.
* The dispatch is correct.  `testL17_val` gives
  `regVal (execBlock testL17 st) rLt = if regVal st 1 < 18 then 1 else 0`, and
  the register is preserved as `L` (`hbin.hL`).  For `L <= 17` the `yes` rule
  is fed `1 != 0`; for `18 <= L` the `no` rule is fed `0`.
* The output is exactly `psiOK`.  Both branch theorems (`smallCode_runs`,
  `bigCode_runs`) conclude the same `if psiOK ... then 1 else 0` form, and the
  branches are joined on the `L <= 17` / `18 <= L` split that matches
  `psiOK_small_iff` / `psiOK_big_iff` inside them; the assembly never re-interprets
  the output bit.
* All listed hypotheses are present (`gateSmall` at `u + 34`, `B2 = 2 * 56^(L-1)`,
  `1 < cb`, `6 <= gBase`, `u + 34 < 2^width`); `hgateS` is only needed on the
  small branch and is carried on both.

## 2. The width-dependent bundles (PASS)

* `GuardInW` is `GuardIn` field for field (19 fields, same names and order,
  verified against `AssemblyP1/Noisy5BLGuardRAM19.lean`) with `SBw n L + k` in
  place of `SB + k`.
* `GuardIn20W` extends `GuardInW` with the 25 fields of `GuardIn20High`
  (`AssemblyP1/Noisy5BLGuardRAM25.lean`), same names and order, re-based at
  `SBw n L`.  In particular its `hSB : SBw n L + 32 <= bndBase` has the same
  direction as `GuardIn20High.hSB` (scratch region *below* the `(BND)` table),
  which is the corrected layout, not the older `GuardIn20.hSB`
  (`bndBase + 2 GB <= SB`) that q25 showed uninhabitable.  So the bundle really
  extends the field list and is not a silent weakening of it.
* The fixed-`SB` obstruction is resolved by design, not ignored: the q25 clash
  was `SB + 3 = n L + 4` with `SB = 2^100`; here `SBw_ne_acc` (q27) proves
  `SBw n L + 3 != n L + 4`, and the layout keeps the accumulators below the
  scratch (`n L + 12 <= SBw`, `qBaseW + 9 GQ u <= SBw`, `gBaseW + L <= SBw`)
  and the scratch below the table (`SBw + 32 <= bndBase`).
  q27's `ScratchBelowLayoutW` and `exists_scratchBelowLayoutW` already use the
  same direction, so this is the established design.
* No field is stronger than the consumers need: every high cell `SBw + 0..5`,
  `+7..16` is loaded by `gateSetup`/`qSetup`/`vumSetup`/`primSetup`/`bndSetup20`
  (cell `+6` is not a scratch cell of any consumer and is correspondingly not
  in `scratchVal`), the low cells `0..4` are the `SupIn` cells, and the
  disjointness fields are exactly the region conditions used by the memory
  lemmas of §3.

## 3. `guardState`, the scratch cells, the regions and the fits (PASS)

* `scratchVal` has exactly 21 lemmas: `scratchVal_0..4` for the low cells and
  `scratchVal_h0..h5, h7..h16` for the high cells - every `SBw + k`, `k <= 16`,
  except `+6`, which no field of `GuardInW`/`GuardIn20W`/`SupIn` reads.  No
  cell is missing.
* All eight regions of `guardMem` have their value lemma: `guardMem_reads`,
  `guardMem_genome`, `guardMem_cnt`, `guardMem_sum`, `guardMem_sq`,
  `guardMem_q`, `guardMem_g`, `guardMem_scratch`, with the matching value
  functions (`readsVal_read`, `genomeVal_genome`, `cntVal_cnt`, `sumVal_sum`,
  `sqVal_sq`, `qOff_of`/`qOff_card`/`qOff_sum`/`qOff_sq`, `gVal_genome`).
  Each takes exactly the disjointness hypotheses it uses; `guardMem_q`'s
  unused `_h4` is marked as such.
* The address fits `reads_fit`, `genome_fit`, `cnt_fit`, `acc_fit`,
  `acc_fit2`, `qtab_fit`, `gmem_fit` are correct (`omega` from the width
  bound and the index bound).
* Representative sample checked exactly: in a scratch file outside the
  repository, `memVal (guardState ...) (SBw n L + k) = ...` was proved for
  `k = 0,1,2,3,4,5,7` from `guardMem_scratch` and `scratchVal_hk`, and
  `regVal (guardState ...) 0 = n`, `regVal ... 1 = L` from
  `guardState_reg_zero/one`; all compiled against the built `RAM30` olean.

## 4. `LayoutW` and `layoutW_facts` (PASS with repairs R2)

* `LayoutW n L u` has **38** fields (the note said 37 twice; repaired to 38).
  `layoutW_facts` proves every one of them for every `GateFacts n L u` and
  `2 <= L`; since a structure literal must name every field, the clean build
  is the proof that no field is missing.
* Range: all `n, L` with `GateFacts n L u` (which gives `0 < n`, `L <= n`,
  `35 <= W n L`) and `2 <= L`; i.e. `n >= L >= 2`.  `u` is bounded by
  `u <= Pw n L`.
* Non-vacuous: the fields are real inequalities on the layout (`rbW + n L + L`
  below the width, `qBaseW + 9 GQ u <= SBw`, ...), many of them are used in
  §3's sample, and the width fields go through the standalone width lemmas
  rather than through `trivial`.

## 5. `exists_guardIn20W` (PASS with repairs R1, R3)

* The theorem does not exist in `Noisy5BLGuardRAM30.lean`, and the note says
  so plainly (§0 "NOT DONE", §2 "What is missing", Status).  The module
  header, however, claimed the bundle was inhabited and listed
  `exists_guardIn20W` as a deliverable; that was repaired (R1).  The
  fixed-`SB` obstruction is described as resolved "at the level of the
  arithmetic and the definitions", which is what is proved.
* Independent check of the claimed blocker: attempting the record at
  `guardState` in a scratch file, the register fields and the high-scratch
  fields `SBw + 0..5, +7` elaborate without difficulty, and the data-region
  part hits a deterministic `whnf` heartbeat timeout at 1.6M heartbeats -
  consistent with the note's "elaboration budget" explanation
  (`SBw = Pw^2 = (2^W)^2` is unfolded during unification).
* No bundle field is missing: all 44 fields of `GuardIn20W` (and the 9 of
  `SupIn`) have the memory cells and region lemmas they need in the module.
  What is *not* packaged in the module are the value-fit bounds for the
  accumulator cells and the `(Q)` table (`letterSum`/`letterSqSum`/
  `groupLetterSum`/`groupLetterSqSum`/`qGroup.card` below a word); they follow
  from `letterSum_le`, `letterSqSum_le`, `groupLetterSum_le`,
  `groupLetterSqSum_le` and `qGroup_card` in the library.  So this is an
  elaboration limit plus a few glue lemmas, not a mathematical gap in the
  definitions, and the note's wording was made precise (R3).

## 6. Goal (2) derived tables (PASS)

Labelled **NOT DONE** in §0 of the note and documented in §3 as prepared
inputs: the flat read region, the genome region, the count table, the letter
accumulators, the `(Q)` table, the genome copy, the derived scratch constants
and `B2`.  That is exactly the set the `GuardIn20W` fields take as inputs, so
the label matches the Lean.

## 7. Width and overflow (PASS)

Every intermediate stays below the machine width under the hypotheses.  The
largest one is the read-region end (equivalently the genome-region end):

  `rbW n L u + n * L + L = gbW n L u + L <= Pw n L ^ 5 < 2 ^ width n L`

(`rbW_add_le_pw5`, `gbW_add_le_pw5`).  The next largest is the `(BND)` table
end `bndBaseW + 2 GB L <= Pw^4`; the `(Q)` table and genome copy ends are
below `Pw^2`; every scratch cell is below `bndBase < 2^width` since
`SBw + 32 <= bndBase`.  `e43_runs` additionally takes `u + 34 < 2^width`
explicitly (it is not derivable from the other hypotheses).  The cost bound is
a step count in `ℕ`, so it needs no width.

## 8. Build and axioms (PASS)

* `lake build --wfail` is clean for `AssemblyP1.Noisy5BLGuardRAM30` (18 s
  after the R1 repair) and `AssemblyP1.Noisy5BLGuardRAM31` (7.5 s); the whole
  library root `AssemblyP1` builds with 0 warnings (10082 jobs).  Builds were
  run one module at a time with `LEAN_NUM_THREADS=1`; the earlier parallel
  build was OOM-killed on the shared machine, not a Lean failure.
* `#print axioms` for every new endpoint (`readsVal_read`, `mem_guardState`,
  `guardMem_reads`, `guardMem_q`, `guardMem_scratch`, `qOff_card`, `e43_runs`)
  reports exactly `[propext, Classical.choice, Quot.sound]`, and
  `#print Noisy5BLGuardRAM31.e43Code` prints the definition.
* No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in either module.
* `paper/test-proof-links.py`: 12 tests, OK.  `scripts/check-headlines.py`:
  133 explicit theorem statements, 52 MainResults signatures.  `python3
  docs/research/verify_506_m2_gap_map.py`: OK (1195 checks).  `python3
  scripts/check-research-docs.py`: passed.

## 9. Note, gap map and verifier (PASS with repairs R2-R4)

* E43 stays OPEN: the entry keeps `LABEL: OPEN` and the STATUS text says so.
  The exact theorem with explicit `C` is reported as done; the inhabited
  bundle, the ported `SB`-to-`SBw` chain and the derived tables are all
  labelled not done.  Nothing is claimed beyond what is proved, apart from the
  field count and the "all ingredients" sentence, repaired.
* The gap map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line; this review replaced the q36 `AUDIT`/`AUDIT-STATUS` with its
  own (R4), and kept the q37 `NOTE`/`STATUS`.
* The verifier parses declarations and compares whole statements by exact
  string equality after whitespace normalisation (`signature`, `definition`,
  `structure_header`, `structure_fields`); the only substring checks are the
  presence checks (`import ... in main`) and the citation test on the NOTE.
  It is not vacuous: the 17 built-in mutations are rejected, and 16 further
  mutations applied by this review - including six statement-level ones
  (`hu3` weakened, `hUw` off by one, `Runs ... K` changed to `K + 1`, `outOK`
  changed to register `5`, output polarity swapped, `C` raised), a program
  mutation, two bundle-field mutations, a layout mutation, a memory-region
  mutation, a registration reordering and two gap-map mutations - are all
  rejected.  Observation: the reported "373 checks" accumulates checks run
  inside the mutation loop, so it is not the number of distinct properties;
  the property set is the golden checks above.

## 10. The failed-approach record (PASS)

* (c) the self-recursive tactic macro is confirmed by the source: a
  `macro` cannot quote itself, and the module uses `elab "scratch_cell"` with a
  fuel-recursive `go` loop.
* (a) `omega` on goals containing `SBw`/`Pw` and (b) `set`/`generalize` inside
  the main proof are consistent with the module's structure (standalone width
  lemmas with small contexts, the `Pw ^ 1` remark) and with this review's own
  reproduction of a `whnf` timeout at 1.6M heartbeats; (d) the record assembly
  at the concrete state is the same reproduced limit.
* None of these hides an undone goal that is actually reachable: they are
  proof-engineering limits, the inhabitation remains open (not impossible),
  and the note does not claim otherwise.

## Repairs

* **R1** (documentation, `AssemblyP1/Noisy5BLGuardRAM30.lean` header): the
  bundle is no longer described as inhabited; `exists_guardIn20W` is marked
  **NOT DONE**; the fixed-`SB` obstruction is described as resolved at the
  level of the arithmetic and the definitions.
* **R2** (documentation, q37 note): `LayoutW` has 38 fields, not 37 (two
  places).
* **R3** (documentation, q37 note): the "Exact next step" and "Recommended
  next packet" no longer say that finishing `LayoutW` is the blocker (it is
  proved), and the "all field ingredients" sentence now names the value-fit
  bounds that are not packaged in the module and where they come from.
* **R4** (gap map): the E43 `AUDIT`/`AUDIT-STATUS` now cite this review.

No Lean statement was found to be wrong, so none was narrowed.

## Overall

All ten items pass; the repairs R1-R4 are documentation and gap-map updates, none touches a Lean statement or proof. The E43 assembly is the exact runtime statement with an explicit constant over the `GuardIn20` bundle; the width-dependent bundle is a faithful `SBw` re-base of the corrected `GuardIn20High` layout, but it is not inhabited, and the note now says so plainly.

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (all documentation: module header, the q37 note's field count and next-step wording, and the E43 entry's audit citation).

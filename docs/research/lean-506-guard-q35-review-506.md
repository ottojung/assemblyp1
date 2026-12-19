# Independent review of the q35 `(S)` branch footprint (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Reviewed packet: the q35 part of `research/506-s50-leanq35-20261218` (tip
`e368b456`; q35 commits `4a60ccad`, `06064837`, `55341583`, `75481412`),
namely `AssemblyP1/Noisy5BLGuardRAM28.lean`, its `#print axioms`
registrations in `AssemblyP1.lean`,
[lean-506-guard-q35-506.md](lean-506-guard-q35-506.md),
[verify_506_guard_q35.py](verify_506_guard_q35.py) and the E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md).  q34 and earlier stages are not
re-reviewed; they are used only where q35 depends on them (`sBranchCode`,
`sConjCode`, `SB`, `width`, `SupIn`, `CntMem`/`AccMem`/`GMem`/`ReadsFlat`/
`GenomeFlat`, `sConj_runs`).

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 3, exactly `eps = 1/20`).  No other noise rate is
considered, and this review claims no milestone completion, no `(GUARD)`,
no Theorem SG/SP and no general lower bound; E43 stays OPEN.

Method: read the module, the note, the verifier and the cited predecessors
(`CleanRAMMachine`, `CleanRAMArithmetic`, `CleanRAMSparseAccum`, `RAM15`,
`RAM16`, `RAM18`, `RAM19`, `RAM22`); rebuild with `lake build --wfail` for
`RAM28` and the whole `AssemblyP1` library, one module at a time (the copied
check build did not contain `RAM22`-`RAM28`); `#print axioms` every
registered endpoint; kernel-check a new instance file
([verify_506_guard_q35_review_instance.lean](verify_506_guard_q35_review_instance.lean));
re-run the q35 verifier; probe the verifier with 15 further single-edit
mutations beyond its own 30 (all rejected) and exhibit one vacuity mutation
it originally missed (now rejected after R5); check the static store sites
and the minimality of `{1, 5}`; run the gap-map verifier, the research-docs
check, the headline check and the proof-link tests; and check
`git merge-tree` against `origin/optimal-noisy`.

## Verdicts

| Item | Subject | Verdict |
|---|---|---|
| 1 | `sBranch_mem_frame` and the footprint scan | **PASS with repairs** (R1) |
| 2 | Register footprint (`Runs.get_frame`, `sBranch_get_one`, `sBranch_dests_zero`, `sBranch_preserved_regs`) | **PASS with repairs** (R2) |
| 3 | Prepared-memory transfers (`CntMem`, `AccMem`, `GMem`, `ReadsFlat`, `GenomeFlat`) | **PASS** |
| 4 | Hypotheses (`hA` and the address bounds) | **PASS** |
| 5 | Width and overflow | **PASS** |
| 6 | Claims about what is not done | **PASS with repairs** (R3) |
| 7 | Hypotheses of the new endpoints are not vacuous | **PASS** (new instance file, R6) |
| 8 | Build and axioms | **PASS** |
| 9 | Note, gap map and verifier | **PASS with repairs** (R3, R5) |
| 10 | Failed-approach record | **PASS with repairs** (R2) |

## Repairs

* **R1** [lean-506-guard-q35-506.md](lean-506-guard-q35-506.md) §1.3
  [documentation]: it said `scanBlock_frame` assumes that "every `imm`
  literal in `is` fits the word".  The theorem's hypothesis is
  `hA : ∀ v ∈ A, v < 2 ^ w`; a literal only has to fit when it is a tracked
  value in `A` (the proof uses this in the `imm` case).  Reworded to the
  actual hypothesis; the following sentences already explain that this is
  what keeps huge immediates such as `SB` out of the arithmetic.
* **R2** `AssemblyP1/Noisy5BLGuardRAM28.lean` docstrings and note §1.5/§4
  [documentation]: `sBranch_preserved_regs` proves that `1` is the only
  register outside `codeDests sBranchCode`.  It does not prove that no
  other register is preserved on every path, nor that a stash is
  impossible: `codeDests` is a syntactic over-approximation (both branch
  arms are unioned), so a register in it can still survive on some paths.
  The docstrings of `sBranch_dests_zero` and `sBranch_preserved_regs` and
  the note now say that `1` is the only register the uniform analysis
  certifies as preserved, and that a stash would need a per-path case
  analysis.
* **R3** [lean-506-guard-q35-506.md](lean-506-guard-q35-506.md) §0 and §2
  [documentation]: "no `Runs` with output `psiOK` and `L <= 17` exists" read
  as a mathematical impossibility; it is "no such `Runs` is proved here".
  §2's "the module proves no `Runs`" now says that it constructs no new
  `Runs` derivation (the two `Runs` theorems frame an existing one).
* **R4** [lean-506-guard-q35-506.md](lean-506-guard-q35-506.md) header,
  Status and Ledger [documentation]: the base tip `9955bdd8` is the tip at
  the time of writing; `origin/optimal-noisy` has since advanced to
  `9e35e05b`, which the branch merged in `e368b456`.  The "not yet
  independently reviewed" status is replaced by the reference to this
  review.
* **R5** [verify_506_guard_q35.py](verify_506_guard_q35.py) [verifier]: the
  verifier checked the statements of `RAM28` but not their subject:
  redefining `sBranchCode` to `.skip` in `RAM22` left all 74 checks passing
  (confirmed on a copied tree).  It now pins the exact definitions of
  `bumpU` and `sBranchCode` from `RAM22`, with mutations for `.skip` and for
  a moved store.  It reports `OK (78 checks, 32 mutations rejected)`.
* **R6** Added
  [verify_506_guard_q35_review_instance.lean](verify_506_guard_q35_review_instance.lean):
  it inhabits the hypotheses of `scanBlock_frame`, `Runs.mem_frame` and
  `Runs.get_frame` at `w = 8` on the concrete block `imm 3 1; store 3 4`
  and the all-zero state, evaluates `read_index_lt` at `n = 3`, `L = 5`,
  `i = 2`, `j = 4` (`14 < 15`), instantiates `one_five_lt_width` at
  `n = 1`, `L = 2`, proves that dropping either `1` or `5` makes the scan
  fail, enumerates the static store sites as `[1, 5, 5]`, and witnesses
  that `hA` is necessary.  It compiles with `lake env lean` (exit 0) and
  evaluates no large `Finset` cardinality or `List.ofFn`.

## Item-by-item evidence

### 1. `sBranch_mem_frame` and the footprint scan: PASS with repairs (R1)

The scan read from `AssemblyP1/Noisy5BLGuardRAM28.lean` matches the note
§1.2: `store` is accepted only when `kn a = some v` with `v ∈ A`; `branch`
requires both arms and then forgets everything; `loop` scans the body from
the empty environment and forgets everything.  A `block [i]` is
`seq (prim i) skip`, so `seq` threading is what makes an `imm` visible at a
later `store` (the failed-approach record (a), item 10).

`scanBlock_frame` is proved by induction over the instruction list.  The
register invariant is restricted to `A`, and `hA` is used only in the `imm`
case, to turn `k ∈ A` into `encode w k = k`.  In the `store` case the frame
uses `regVal s a = v` and the injectivity of `encode` below `2 ^ w` to show
that the written address differs from every `b < 2 ^ w` outside `A`;
`readBit` changes registers and the tape but not memory.  `Runs.mem_frame`
then inducts over the `Runs` derivation: `seq` composes the frames, a
branch uses the frame of the arm actually taken (both arms having been
scanned), and a loop body, scanned from the empty environment, is re-run at
every iteration with the invariant produced by the previous iteration.  No
step assumes more than the model's semantics (`State.mem` is a function,
`Instr.exec` is the operational step).

`sBranchCode_writesOnly` is `decide` on the concrete code, and
`sBranch_mem_frame` is `Runs.mem_frame` with `A = {1, 5}` and
`hA = one_five_lt_width`.  The named consequences are exactly the three
asked for: `sBranch_memVal_SB16` (`SB + 16 < 2 ^ width n L` by
`SB_add_lt_width` and `SB + 16 ∉ {1, 5}`), `sBranch_memVal_zero`, and
`sBranch_memVal_of_six` (for `a >= 6`, `a ∉ {1, 5}`).

The instance file makes the footprint non-vacuous and exact:
`review_footprint_needs_one`/`review_footprint_needs_five` show that each
of `1` and `5` is really stored to, and `review_store_sites` enumerates the
resolved static store sites as `[1, 5, 5]`, matching the note's
`bumpU`/`sLinSetup`/`accBlock` reading of §1.1.  The description is honest
after R1.

### 2. Register footprint: PASS with repairs (R2)

`instrDests` covers every write of the model (`imm`/`mov`/`bin`/`load` write
`[d]`, `store` writes nothing, `readBit` writes `[d, ok]`), and `codeDests`
unions the two sides of `seq`/`branch` and takes the body of a loop.
`Runs.get_frame` is proved by induction over `Runs`, using
`instr_get_dests` (a `put` at another register) for a primitive, reversing
the composition for `seq`, the taken arm for a branch, and chaining the body
and the rest of the loop.  The statements talk about `t.get r = s.get r`,
which is exactly register lookup in the model.

`sBranch_get_one` (register `1` preserved) and `sBranch_dests_zero`
(register `0` in the destination set) are both `decide`.
`sBranch_preserved_regs` proves
`(List.finRange 32).filter (fun r => !(codeDests sBranchCode).contains r) = [1]`,
i.e. `1` is the only register outside the destination set, over all 32
registers.  That is the precise statement; the prose around it was narrowed
by R2.

### 3. Prepared-memory transfers: PASS

`encode_val` is `Fin.ext` on `encode_exact`; `sBranch_mem_addr` rewrites
`t.mem (encode a)` to `encode (memVal t a)` and back, using the frame at
`a < 2 ^ width n L` with `a ∉ {1, 5}`.  Each transfer is then a per-address
rewrite:

| Transfer | Addresses | Bounds used |
|---|---|---|
| `sBranch_CntMem` | `base + a.val`, `a : DNA` | `h6 : 6 ≤ base + a.val`, `hw : base + a.val < 2 ^ w` |
| `sBranch_AccMem` | `sumBase + a.val`, `sqBase + a.val` | the same, for both bases |
| `sBranch_GMem` | `gBase + j.val`, `j < L` | `h6 : 6 ≤ gBase`, `hw : gBase + L < 2 ^ w` (`j.val < L`) |
| `sBranch_ReadsFlat` | `rb + i.val * L + j.val` | `h6 : 6 ≤ rb`, `hw : rb + n * L < 2 ^ w`, `read_index_lt` |
| `sBranch_GenomeFlat` | `gb + j.val`, `j < L` | `h6 : 6 ≤ gb`, `hw : gb + L < 2 ^ w` |

Every address used is at least `6` (so outside `{1, 5}`) and below
`2 ^ w`: the bounds are exactly the two conditions of the frame at each
read address, and no stronger hypothesis is used.  Each concludes the
predicate it assumes (`CntMem t base c'` etc.), which the verifier also
checks syntactically.  The bounds are satisfiable (`base = gBase = 6`,
`n = 1`, `L = 2`, `rb = gb = 6`, `sumBase = sqBase = 6` at
`w = width 1 2 >= 128`).

### 4. Hypotheses: PASS

`hA : ∀ v ∈ A, v < 2 ^ w` is not vacuous: `one_five_lt_width` proves it for
`A = {1, 5}` at `w = width n L` (instance: `review_one_five_lt_width` at
`n = 1`, `L = 2`).  It is used exactly where the note now says (R1): the
`imm` case, where a tracked value in `A` must equal its encoding.  It cannot
be dropped: `review_hA_necessary` shows that at `w = 1`, `A = {2}`, the scan
tracks `2` in register `3` while `encode 1 2 = 0`, so the register invariant
is false (`regVal = 0 ≠ 2`).  It is a clean sufficient condition, slightly
stronger than strictly necessary (only store addresses matter), but that is
an over-approximation that cannot hide an error, since it is proved for the
concrete `A` used.

The address bounds `h6` and `hw` of the transfers are each used at every
address the conclusion reads and are satisfiable (item 3); `h6` is exactly
what excludes the two cells the frame does not cover, and `hw` is exactly
the frame's word bound.

### 5. Width and overflow: PASS

Every address in the new endpoints is below the machine width:

* `SB + 16 = 2 ^ 100 + 16` is the largest address with a parameter-free
  bound: `SB + 16 < 2 ^ 128 <= 2 ^ width n L` (`SB_add_lt_width` with
  `16 < 32`, `width_ge_128`).
* cell `0` and the two cells `1`, `5` are below `2 ^ width n L`
  (`lt_pow_width`, `one_five_lt_width`).
* every transfer address is hypothesis-bounded by `hw` and so below
  `2 ^ width n L`; in general it may be as large as `2 ^ width n L - 1`,
  larger than `SB + 16` for particular parameters, but never reaches the
  word.
* the scan's immediates include `SB` (`bumpU`) and `34`; `SB < 2 ^ width`
  and only tracked values in `A` are required to fit (item 4).

So the largest constant intermediate is `SB + 16 = 2 ^ 100 + 16`, bounded
by `2 ^ 128 <= 2 ^ width n L`.

### 6. Claims about what is not done: PASS with repairs (R3)

The note says, and the gap map's STATUS repeats: the small-`L` branch is
not assembled (no `Runs` whose output is `psiOK` on `L <= 17` is proved
here - R3), the width-dependent inhabited guard bundle is not constructed
(§0 item 2, §6), the derived tables remain prepared inputs (§0 item 3,
§5), and E43 stays OPEN (§7).  The note claims no milestone completion, no
`(GUARD)` and no general lower bound, and it does not claim the E43
theorem.  Nothing stronger is said.

### 7. Hypotheses of the new endpoints are not vacuous: PASS (R6)

[verify_506_guard_q35_review_instance.lean](verify_506_guard_q35_review_instance.lean)
is new in this review and compiles with `lake env lean` (exit 0):

* `review_scanBlock_frame`: `scanBlock {1} (fun _ => none) [.imm 3 1, .store 3 4]`
  succeeds, the block preserves memory outside `{1}`, and register `3` holds
  `1` afterwards;
* `reviewBlock_writesOnly`, `review_block_mem_frame`,
  `review_block_get_frame`: the same block satisfies `CodeWritesOnly {1}`
  and the conclusions of `Runs.mem_frame`/`Runs.get_frame` for the run
  given by `block_runs`;
* `review_read_index_lt`: `2 * 5 + 4 < 3 * 5`;
* `review_one_five_lt_width`: `one_five_lt_width 1 2`;
* `review_footprint_needs_one`/`review_footprint_needs_five`: the `(S)`
  footprint is minimal;
* `review_store_sites`: the static store sites are `[1, 5, 5]`;
* `review_hA_necessary`: `hA` cannot be removed.

No large `Finset` cardinality or `List.ofFn` is evaluated.

### 8. Build and axioms: PASS

`lake build --wfail` is clean for `AssemblyP1.Noisy5BLGuardRAM28`
(9399 jobs) and for the whole `AssemblyP1` library (10079 jobs, exit 0).
All nineteen registered endpoints were printed: seventeen report
`[propext, Classical.choice, Quot.sound]`, `read_index_lt` reports
`[propext, Quot.sound]` and `sBranch_preserved_regs` reports `[propext]` -
all subsets of `[propext, Classical.choice, Quot.sound]`.  The verifier
finds no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
`extern`, `implemented_by` or `opaque` in `RAM28`, and `--wfail` would
reject a `sorry` warning.  `paper/test-proof-links.py` passes (12 tests) and
`scripts/check-headlines.py` passes (133 headline statements, 52
`MainResults` signatures).

### 9. Note, gap map and verifier: PASS with repairs (R3, R5)

E43 stays OPEN in the note (§7) and in the gap map.  The parts not done are
labelled not done (§6).  The verifier parses whole declarations: `signature`
takes the entire binder-and-type part up to the first depth-0 `:=`, and
definitions are compared as whole normalized bodies - not substrings.  It
reports `OK (74 checks, 30 mutations rejected)` as delivered and
`OK (78 checks, 32 mutations rejected)` after R5.

I applied 15 further single-edit mutations on a copied tree, all rejected:
`{1, 5}` to `{1, 5, 6}` in `sBranch_mem_frame`; `sBranch_mem_addr`'s
hypothesis weakened to `{1}`; `sBranch_memVal_zero` moved to cell `1`;
`sBranch_CntMem`'s conclusion replaced by a constant table; `GMem`'s lower
bound `6` to `5`; `ReadsFlat`'s word bound `<` to `<=`; `GenomeFlat`'s
assumption swapped for `GMem`; `List.finRange 32` to `31`;
`scanBlock`'s `readBit` forgetting only `d`; `codeScan`'s branch checking
only the yes arm; `Runs.get_frame`'s conclusion reversed; a registration
dropped; `sBranch_get_one`'s register changed; `SB + 16` to `SB + 15`;
`scanBlock_frame`'s frame hypothesis weakened to the empty set.  Two of
these needed the exact source line break to apply; both were re-run and
rejected.

The vacuity gap found in the delivered verifier is R5: it did not check the
definition of `sBranchCode`, so `.skip` passed.  After R5 it is rejected.

Residual limitation: the verifier checks no proof term (the kernel build
does), and it pins the top-level subject `sBranchCode` but not the whole
`sConjCode` tree, which the earlier q18/q28 reviews cover.

The gap-map E43 entry now has exactly one `AUDIT` (this review §Overall),
one `AUDIT-STATUS` (the overall verdict below), one `NOTE` (the q35 note
§7) and one `STATUS`; the q34 `AUDIT`/`AUDIT-STATUS` pair is replaced, as
the entry format allows only one of each, and the q34 record remains in its
own review note.

### 10. Failed-approach record: PASS with repairs (R2)

* (a) Scanning each prim separately from the empty environment: accurate.
  A `block [i]` is `seq (prim i) skip`, so a per-prim scan from the empty
  map loses the `imm` before a later `store`; `bumpU` would be rejected.
  The current `codeScan` threads the map through `seq`.
* (b) A Prop-valued `CodeWritesOnly`: accurate as far as the sources show.
  The delivered predicate is `Bool`-valued (`writesOnly A c = true`), and a
  recursive Prop over `Code` has no synthesizable `Decidable` instance for
  `decide`.
* (c) Tracking words `Word w` with `A : Finset (Word w)`: accurate.
  Deciding `encode w 5 ∈ {encode w 1, encode w 5}` needs
  `5 % 2 ^ w = 1 % 2 ^ w`, which does not reduce for symbolic `w`.
* (d) "Stashing decision bits in registers, kernel-checked impossible
  because only register 1 survives": not accurate as stated, repaired by
  R2.  The kernel-checked fact is the destination filter
  `= [1]`; a stash would need a per-path analysis, which is not done.  This
  does not hide a reachable goal: the recommended next step (memory-based
  restore, Section 4 of the note) is stated as the plan, and the small
  branch is explicitly not claimed.

## Checks run

```
LEAN_NUM_THREADS=1 lake build --wfail AssemblyP1.Noisy5BLGuardRAM28  # 9399 jobs, exit 0
LEAN_NUM_THREADS=1 lake build --wfail AssemblyP1                      # 10079 jobs, exit 0
LEAN_NUM_THREADS=1 lake env lean docs/research/verify_506_guard_q35_review_instance.lean  # exit 0
python3 docs/research/verify_506_guard_q35.py        # OK (78 checks, 32 mutations rejected)
python3 docs/research/verify_506_m2_gap_map.py       # OK
python3 scripts/check-research-docs.py               # pass
python3 paper/test-proof-links.py                    # 12 tests, OK
python3 scripts/check-headlines.py                   # 133 statements, 52 MainResults
git merge-tree --write-tree origin/optimal-noisy HEAD # clean tree, exit 0
```

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R6 (R1-R4 are documentation, R5 is a verifier repair and R6 is new review evidence); all ten packet items pass after the repairs; the `(S)` branch is proved to store only to the scratch cells `1` and `5` (three static sites, `[1, 5, 5]`, both cells needed), so it preserves `SB + 16`, cell `0` and every cell `>= 6`; register `1` is the only register outside its destination set and the prepared predicates `CntMem`, `AccMem`, `GMem`, `ReadsFlat`, `GenomeFlat` transfer across it with exactly the address bounds the two-cell footprint needs; the largest constant address is `SB + 16 = 2 ^ 100 + 16 < 2 ^ 128 <= 2 ^ width n L`; the small-`L` branch is still not assembled into one `Runs` outputting `psiOK`, the inhabited guard layout and the derived tables are not done, so E43 stays OPEN.

# Independent Lean review of the `(S)` assembly and the guard-mid short-circuit chain (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R4** (documentation and verifier; no Lean
statement changes) plus one new kernel-checked evidence file,
[verify_506_guard_q29_review_instance.lean](verify_506_guard_q29_review_instance.lean).
Session 50, 2026-12-18, review branch
`research/506-s50-leanq29chk-20261218`, based on
`origin/research/506-s50-leanq29-20261218` (tip `2f5afe73`);
`origin/optimal-noisy` (`71c3311a`) was merged into it first, and
`git merge-tree --write-tree origin/optimal-noisy HEAD` exits 0: the branch
merges cleanly into `origin/optimal-noisy`.  Reviewed packet:
`AssemblyP1/Noisy5BLGuardRAM18.lean` and
`AssemblyP1/Noisy5BLGuardRAM19.lean`, their thirty registrations in
`AssemblyP1.lean` (lines 2136-2165),
[lean-506-guard-q28-506.md](lean-506-guard-q28-506.md),
[lean-506-guard-q29-506.md](lean-506-guard-q29-506.md),
[verify_506_guard_q28.py](verify_506_guard_q28.py),
[verify_506_guard_q29.py](verify_506_guard_q29.py) and the E43 gap-map
entry in [m2-gap-map-506.md](m2-gap-map-506.md).
The q26/q27 stages are not re-reviewed: their review
[lean-506-guard-q27-review-506.md](lean-506-guard-q27-review-506.md) is read
only where q28/q29 depend on it (`supLinOK_runs`, `SupIn`, `SupInv`,
`supLinCode`).
Exactly `epsilon = 1/20`; no other noise rate is considered.  No milestone
completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime theorem or
general lower bound is claimed, and E43 remains OPEN.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This review changes no goal and considers no other noise rate.

Predecessors read first: the q27 review
[lean-506-guard-q27-review-506.md](lean-506-guard-q27-review-506.md), the
q28 note [lean-506-guard-q28-506.md](lean-506-guard-q28-506.md), the q29
note [lean-506-guard-q29-506.md](lean-506-guard-q29-506.md) and the earlier
stage notes they cite.  The clean operational model is
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`); `Runs`
has no oracle constructor and every primitive, `seq` dispatch, branch
dispatch, loop test and empty-tail `skip` is charged.

## Verdicts

| Packet item | Verdict | Evidence |
|---|---|---|
| (1) `sConj_runs` (q28): a genuine `Runs` composition of the short-read tests (the q27 loop and the other `(S)` pieces), the output cell exactly `SconjSmall`, the bound `L(974n+7222)+669` recomputed with every intermediate cost named | **PASS** | Section 1: `sConjCode` is `Runs.seq` of `sStash_runs` (3), `gateSmallCode_runs` (q21), one branch dispatch and, on success, `sUMYes_runs` (restore 17, `umSmallStage_runs` 519, the q27 `supLinOK_runs` `L(974n+7222)+5`, `sOut_runs` 5); the tree recomputes as `K1 + K3 + 561 <= L(974n+7222)+669` with `K1 <= 103`; both failure branches write `outOK = 0` and the success branch reads cell 5, converted to `SconjSmall` by `smallConjOK_iff`. |
| (2) `guardMid_runs` (q29): the short-circuit chain gate, `(Q)`, `(V)`, `(UM)`, primitivity is a genuine `Runs` derivation (no hidden oracle, no cost-free step, no instruction outside the model), the output bit is exactly `gate && qConjOK && vConjOK && umConjOK && primOK` on every branch, and `4000*(nL+1)` is recomputed and `O(nL)` | **PASS** | Section 2: four `Runs.seq` suffixes, each stage preceded by an `ldList` setup whose own `Runs` is `2*length+1`; every branch is a charged `Runs.yes`/`Runs.no`; the cases split on the semantic bits and every terminal leaf is `failCode` (`outOK = 0`) or `succCode` (`outOK = 1`), so the bit is the conjunction in every case; the cost tree is `3410 nL + 4057 <= 4000 (nL + 1)` using `u <= nL` and `L <= nL`. |
| (3) The setup machinery `ldList`, `ldList_spec`, `ldList_preserves` and the scratch layout (the `2^100` region): each stage's register inputs are re-established soundly, nothing a later stage reads is overwritten, the frame claims are proved, not assumed | **PASS** | Section 3: `ldList_spec` is an induction that composes `ldFrom_spec` (value and memory frame) with `ldList_preserves` (registers outside the list and the address scratch); distinctness `(xs.map Prod.fst).Nodup` and `rLdTmp ∉ xs.map Prod.fst` are exactly what the sequential loads need; the four setup lists are reloaded immediately before their stage and the stages' own `_preserves`/`_memSafe` lemmas carry the rest; `SB + k < 2^128 <= 2^width` for `k < 32`. |
| (4) `GuardIn`: exactly which inputs are prepared rather than computed, the notes and gap map say so, each is allowed by the E43 statement or flagged | **PASS with repair R1** | Section 4: prepared are the flat read region, the genome region, the count table, the letter accumulators, the `(Q)` table, the scratch cells `0..4` (`n, u, B2, rb, gb`), the derived scratch constants at `SB` (`cb, gBase, qbase, nL+4, nL+8, u+2, 1`) and the registers `0, 1, 2`; everything else is computed.  The note and the E43 `STATUS` say so.  The note argues these are not allowed by the exact E43 statement, so E43 stays OPEN; the review flags that the `(Q)` table is `O(u) = O(nL)` cells and could plausibly be built as `O(nL)` preprocessing, which would not change the OPEN verdict.  R1 corrects the q28 note's "computes ... the count base" (it is stashed and restored, not computed). |
| (5) Width and overflow: every intermediate below the machine width under the hypotheses; the largest one and its bound stated | **PASS** | Section 5: the largest addresses materialized are `SB + 7 = 2^100 + 7` (and `SB + k < 2^128 <= 2^width` for `k < 32`, `SB_add_lt_width`); the largest table indices are `nL + 8 < 2^width` (`nL_add_eight_lt_width`) and the fits `cb+4`, `qbase+9 GQ u`, `gBase+2L`; every loaded word is below `2^width` by its type, and the stage arithmetic fits are the stage modules' `VumFits`/`QFits` under the gate. |
| (6) Hypotheses of the new endpoints: not stronger than needed, not vacuous; a kernel-checked instance file | **PASS** | Section 6: every hypothesis of `sConj_runs` is used by its proof; [verify_506_guard_q29_review_instance.lean](verify_506_guard_q29_review_instance.lean) builds a concrete state at `(n, L, u) = (220000000, 2, 6)`, proves all seventeen hypotheses (`allHypotheses`) and applies `sConj_runs` (`sConj_conclusion`); both report only `[propext, Classical.choice, Quot.sound]`.  No large `Finset` card and no `List.ofFn` is evaluated. |
| (7) Build and axioms: `lake build --wfail` clean for both modules and for `AssemblyP1`; every new endpoint shows only `propext, Classical.choice, Quot.sound`; no `sorry`, `admit` or new axiom; proof-link and headline checkers pass | **PASS** | Section 7: `Noisy5BLGuardRAM18` 9389 jobs, `Noisy5BLGuardRAM19` 9390 jobs, `AssemblyP1` 10070 jobs, all clean with `--wfail`; the thirty endpoints report subsets of `[propext, Classical.choice, Quot.sound]` (none other); no forbidden token; `paper/test-proof-links.py` 12 tests OK; `scripts/check-headlines.py` 133 statements, 52 MainResults signatures, 98 manuscript results. |
| (8) The notes and gap map: E43 stays OPEN; `(BND)`, `(S)` inside the whole guard, `(U')`, the `L`-conditional structure of `psiOK` and the derived tables labelled not done; nothing claimed beyond what is proved | **PASS with repairs R1-R2** | Section 8: E43 keeps `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; the q29 note marks item (1) PARTIAL and item (3) NOT DONE and lists `(BND)`, `(S)`, `(U')`, the `L`-conditionals and the derived tables as missing; the q28 note marks the whole-guard assembly NOT DONE.  R1 adds the review pointers; R2 adds this review's `AUDIT`/`AUDIT-STATUS` to E43. |
| (9) The verifiers: rerun; exact parsing, not substring matching; not vacuous (at least 10 mutations in total, including statement-level ones) | **PASS with repairs R3-R4** | Section 9: reruns print `OK (3896 checks, 25 mutations rejected)` and `OK (18242 checks, 33 mutations rejected)`; both parse programs, code trees and full declarations exactly.  An independent probe of 10 q28 mutations and 11 q29 mutations (aliases, unregistered statements, `GuardIn` fields, `ldFrom` body, `valsOf`, `SB_add_lt_width`) found 10 and 11 escapes before R3/R4 and 0 after. |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (documentation and verifier; no Lean statement changes); every packet item passes after the repairs, E43 stays OPEN, and the q28/q29 modules, the 30 registrations and the instance file `verify_506_guard_q29_review_instance.lean` build with only `propext, Classical.choice, Quot.sound`.>>

## 1. `sConj_runs` (q28, item 1)

**The composition is genuine.**  `sConjCode = (block sStash).seq
(gateSmallCode.seq (.branch gOK sUMYes (block [.imm outOK 0])))`, and
`sConj_runs` is `Runs.seq hrunS (Runs.seq hrun1 hrunYes)` with
`hrunYes = Runs.yes ... hrun2`, `hrun2 = Runs.seq hrunR (Runs.seq hrun2'
hrunLS)` and `hrunLS = Runs.yes ... (Runs.seq hrunLS' (Runs.seq hrun3
hrunO))`.  Every program is a `Code` built from `Instr`; there is no oracle
and no uncharged test: each dispatch costs `1` and each block costs
`2*length+1`.

**The three stages.**
* `gateSmallCode_runs` (q21, re-read where q28 uses it): from
  `rN = n`, `rL = L`, `rU = u` it runs the gate in `K1 = 10 * clog 2 L + 53`
  and leaves the bit in `gOK`.
* `umSmallStage_runs` (q21): the letter-mean stage `umStageCode` in `519`
  steps, bit in `uOKU`.
* `supLinOK_runs` (q27, not re-reviewed): the entry test and loop in
  `K3 <= L (974 n + 7222) + 5`, leaving cell `5` equal to `smallLinOK` and
  `SupIn` restored.

**The output bit.**  On `gateSmall = false` the branch writes
`outOK = 0`, and `SconjSmall` is false because its first conjunct is
`gateSmall = true` (`hS` in the proof).  On `gateSmall = true` and
`umSmallConjOK = false` the output is `0` and the conjunction is false; on
success it is cell `5`, which is `smallLinOK`; `smallConjOK_iff` converts
`smallConjOK` to `SconjSmall`.  Hence in every case
`regVal t outOK = (if SconjSmall ... then 1 else 0)` - the exact bit, not
one direction only.

**The cost tree, recomputed.**

| Piece | Cost |
|---|---|
| `sStash` | `2*1+1 = 3` |
| gate | `K1 <= 103` (`L <= 17`) |
| `sUMRestore` | `2*8+1 = 17` |
| letter-mean stage | `519` |
| `sLinSetup` | `2*4+1 = 9` |
| `sOut` | `2*2+1 = 5` |
| `sLinBranch` | `1 + 9 + (1 + K3 + 5) = K3 + 16` |
| `sUMBranch` | `1 + max(K3+16, 3) = K3 + 17` |
| `sUMYes` | `1 + 17 + (1 + 519 + K3 + 17) = K3 + 555` |
| gate branch | `1 + max(K3+555, 3) = K3 + 556` |
| `sConjCode` | `1 + 3 + (1 + K1 + K3 + 556) = K1 + K3 + 561` |

With `K1 <= 103` and `K3 <= L (974 n + 7222) + 5` this is
`L (974 n + 7222) + 669`, and the verifier checks that the parsed statement
constant is exactly the worst case for `1 <= L <= 17`, `1 <= n <= 64`.
Since `L <= 17` the bound is `O(nL)`.

## 2. `guardMid_runs` (q29, item 2)

**The chain.**  `guardMidCode = (block gateSetupCode).seq (gateCode.seq
bGate)`; `bGate` branches to `afterQ`, which is `(block qSetupCode).seq
(qCode6.seq bQ)`; `bQ` branches to `afterVum = (block vumSetupCode).seq
(vumCode.seq bV)`; `bV` branches to `bUM = .branch uOKU afterPrim failCode`;
`afterPrim = (block primSetupCode).seq (primCode.seq bPrim)`; `bPrim`
branches to `succCode` or `failCode`.  Each stage is a reviewed `Runs`
endpoint (`gateCode_runs`, `qCode_runs`, `vumCode_runs`, `primCode_runs`)
and each branch is a charged dispatch.

**No cost-free step.**  `ldList` blocks cost `2*length+1` (`block_runs`);
`Runs.yes`/`Runs.no` cost `1 + k`; every suffix theorem is a `Runs.seq`
chain.  The stages are `Code`s of `Instr`s of `CleanRAMMachine`; no
`Runs` constructor is an oracle.

**The output bit on every branch.**  Each suffix theorem splits on the
semantic bit of the stage (`cases hg : gate L u n`, `cases hq : qConjOK hn
u rr`, `cases hv : vConjOK hn (u + 2) g rr`, `cases hu' : umConjOK hn hL0 u
g rr`, `cases hp : primOK g`); in each case the `Runs` runs the `yes` or
`no` branch and the conclusion is `(if ... then 1 else 0)` with the same
conjunction.  Every terminal leaf writes `outOK` (`fail_val` gives `0`,
`succ_val` gives `1`), so no branch can leave a stale bit.  The final bit is
`gate L u n && qConjOK hn u rr && vConjOK hn (u + 2) g rr && umConjOK hn
hL0 u g rr && primOK g`.

**The cost tree, recomputed.**

| Piece | Cost |
|---|---|
| `gateSetup` | `5` |
| gate | `10 * clog 2 L + 49 <= 10 nL + 49` |
| `qSetup` | `5` |
| `(Q)` | `636 u + 2703 <= 3339 nL` (`u <= nL`) |
| `vumSetup` | `21` |
| `(V)`/`(UM)` | `525` |
| `primSetup` | `5` |
| primitivity | `64 nL + 64` |
| one leaf | `3` |
| dispatches and sequences | `8` |
| `afterPrim` | `5 + 1 + (64 nL + 64) + (1 + 3) = 64 nL + 74 <= 64 nL + 200` |
| `afterVum` | `21 + 1 + 525 + (1 + (1 + 64 nL + 74)) <= 64 nL + 800` |
| `afterQ` | `5 + 1 + 3339 nL + (1 + (1 + 64 nL + 800)) <= 3400 nL + 4000` |
| `guardMidCode` | `5 + 1 + (10 nL + 49) + (1 + (1 + 3400 nL + 4000)) = 3410 nL + 4057` |

`3410 nL + 4057 <= 4000 (nL + 1)` because `57 <= 590 nL` for `n >= 1`,
`L >= 2`.  The numeral `4000` is the rounded-up constant, and the verifier
recomputes all four suffix bounds from the parsed code tree.

## 3. The setup machinery and the scratch layout (item 3)

`ldFrom r a = [.imm rLdTmp a, .load r rLdTmp]`; `ldFrom_spec` proves the
loaded value and the memory frame `(execBlock ...).mem = st.mem` from
`a < 2^w` and `memVal st a = v`.  `ldList_spec` is an induction over the
list: at each cons it applies `ldFrom_spec` to the head and the induction
hypothesis to the tail, using `(xs.map Prod.fst).Nodup` to know the head
register is not a later target (otherwise a later load would overwrite the
value just established) and `rLdTmp ∉ xs.map Prod.fst` (otherwise the
address scratch would overwrite a target).  `ldList_preserves` is the
matching frame: any register outside the targets and `rLdTmp` is
preserved.  Both are proved, not assumed, and both are registered.

The four setups are `gateSetup = [(2, 1)]`, `qSetup = [(10, SB+2)]`,
`vumSetup = [(2, SB+5), (10, SB+7), (15, SB+3), (16, SB+4), (17, SB+0)]`,
`primSetup = [(2, SB+1)]`.  Each `_spec` theorem proves the target
registers' final values and the memory equality.  Since each setup runs
immediately before its stage, and each stage's own preservation lemmas
(`gateCode_preserves 0 1 2`, `qCode6_preserves 0 1`,
`vumCode_preserves_one`) are applied to carry `L` (and `n`/`u`) forward,
nothing a later stage reads is overwritten.  The scratch region is
`SB = 2^100`, so `SB + k < 2^128 <= 2^width` for `k < 32`
(`SB_add_lt_width`): the derived cells cannot be confused with the input
region by width, and the region is above the letter accumulators, which can
be as small as `nL + 4`.

The setups themselves only ever execute `imm` and `load`; the values they
load are memory words (hence `< 2^width` by the word type) and the
addresses are `1` or `SB + k`.

## 4. `GuardIn` and the prepared inputs (item 4)

`GuardIn st L n u B2 rb gb cb gBase qbase g rr` bundles:

* **input data:** `ReadsFlat st rb rr` and `GenomeFlat st gb g` (the flat
  encoding of the reads and the candidate genome), and `GMem st gBase g`
  (the candidate at the primitivity base);
* **scratch cells `0..4`:** `n`, `u`, `B2`, `rb`, `gb` in memory, and the
  registers `0 = n`, `1 = L`;
* **derived tables:** `CntMem st cb (readCount g)`, `AccMem st (nL+4)
  (nL+8) (letterSum rr) (letterSqSum rr)` and `QTabMem st qbase n L u rr`;
* **derived scratch constants:** the cells `SB+0 = cb`, `SB+1 = gBase`,
  `SB+2 = qbase`, `SB+3 = nL+4`, `SB+4 = nL+8`, `SB+5 = u+2`, `SB+7 = 1`;
* **width fits:** `cb + 4`, `qbase + 9 * GQ u`, `gBase + 2L`.

Computed by the assembly: every *register* input of every stage (the setup
blocks), including the ones clobbered by previous stages, plus the
short-circuit bits.  Not computed: the tables and the `SB` constants.

The q29 note says this explicitly (Section 1.3 and the `STATUS`), and the
E43 `STATUS` repeats it.  The note's own position is that the tables are
not allowed by the exact E43 statement, so E43 stays OPEN - the
conservative and correct choice.  The review's observation is that the
`(Q)` table is `9 * GQ u = O(u)` words, so building all three tables is
plausibly `O(nL)` preprocessing; that would move E43's boundary but not
its current verdict.

**Repair R1.**  The q28 note's result table said the assembly "computes
... the count base", but the count-table base is stashed from the caller's
`uCntG` and restored (`sStash`/`sUMRestore`), not computed.  The wording is
corrected to "re-establishes ... the count base".

## 5. Width and overflow (item 5)

Every value the new assembly materializes is below `2^width`:

* the largest fixed addresses are `SB + 7 = 2^100 + 7` (loaded by
  `qSetup`); in general `SB + k < 2^128 <= 2^width` for `k < 32`
  (`SB_add_lt_width`), and `2^128 <= 2^width` because `width >= 128`
  (`width_ge_128`);
* the largest table index is `nL + 8`, with
  `nL + 8 < 2^width` (`nL_add_eight_lt_width` from `n >= 1`, `L >= 2`);
* `cb + 4`, `qbase + 9 GQ u` and `gBase + 2L` are fits carried by
  `GuardIn`;
* every word loaded from memory is a `Fin (2^width)` value, so it is
  automatically below `2^width`;
* the stage-local arithmetic (products, thresholds) stays below `2^width`
  by the stage modules' own `VumFits`/`QFits` bundle, which the gate
  supplies (`vumFits_of_gate`, `qFits_of_gate`).

The largest is therefore `SB + 31 < 2^128 <= 2^width` (with `SB + 7` the
largest actually used).

## 6. Hypotheses of the new endpoints (item 6)

Every hypothesis of `sConj_runs` is consumed by its proof: `hn`, `hL0`,
`hL2` by the stages; `hgate`, `hu6`, `h17` by `sUMYes_runs` and
`supLinOK_runs`; `hin` by `SupIn` (and its memory fields by the stage
frames); `hNr`, `hUr` by the restore; `hCntG` by the stash; `hcb4`, `hCnt`,
`hAcc` by the letter-mean stage; `hB2def`, `hGenW`, `hReadW` by the linear
test.  None is redundant, and none can be dropped.

**A concrete instance.**
[verify_506_guard_q29_review_instance.lean](verify_506_guard_q29_review_instance.lean)
builds `(n, L, u) = (220000000, 2, 6)` with `rb = 440000100`,
`gb = 440000060`, `cb = 440000050`, all-zero reads and candidate,
`B2 = 112`, a seventeen-word memory table and a register file
`0 = n, 1 = L, 2 = u, 17 = cb`.  It proves the read counts and letter sums
(`readCount_G`, `letterSum_R`, `letterSqSum_R` via generic `Finset`
lemmas), all seventeen hypotheses (`allHypotheses`) and the conclusion of
`sConj_runs` (`sConj_conclusion`).  Both theorems report only
`[propext, Classical.choice, Quot.sound]`.  `sConj_runs` is chosen over
`guardMid_runs` because `GuardIn` additionally requires the `(Q)` table
over `GQ u` groups, while the `(S)` assembly needs only the count and
letter tables.  No `Finset` card over `Fin n` and no `List.ofFn` is
evaluated.

## 7. Build and axioms (item 7)

`lake build --wfail` (with `LEAN_NUM_THREADS=2`, the copied build cache and
the read-only package symlink; the full `.lake` was not copied):

| Target | Result |
|---|---|
| `AssemblyP1.Noisy5BLGuardRAM18` | built, 9389 jobs, clean |
| `AssemblyP1.Noisy5BLGuardRAM19` | built, 9390 jobs, clean |
| `AssemblyP1` | built, 10070 jobs, clean |

`#print axioms` for all thirty new endpoints reports only subsets of
`[propext, Classical.choice, Quot.sound]` (`gateCode_preserves` and
`qCode6_preserves` use `propext` only; `gateSmall_preserves`,
`gateSmall_memSafe`, `umStage_memSafe`, `umStage_preserves_one`,
`ldList_preserves`, `gateCode_memSafe`, `qCode6_memSafe`,
`vumCode_preserves_one` and `vumCode_memSafe` use `propext, Quot.sound`).
No `sorryAx`, no `admit`, no new axiom: the verifiers reject the forbidden
tokens and the build reports no warnings of unused `sorry`.  Both modules
contain no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
`extern`, `implemented_by` or `opaque` outside doc comments.
`python3 paper/test-proof-links.py`: 12 tests OK.
`python3 scripts/check-headlines.py`: 133 explicit statements, 52
MainResults signatures, 98 manuscript results - all pass.

## 8. The notes and the gap map (item 8)

**E43 stays OPEN.**  The gap map entry keeps `LABEL: OPEN` and a `STATUS`
that begins "E43 stays OPEN" and lists what is missing.  The q29 note's
Section 0 marks item (1) PARTIAL and item (3) NOT DONE; Section 2 marks
`(BND)`, `(S)`, `(U')`, the `L`-conditional structure of `psiOK` and the
derived tables as not done; the q28 note marks the whole-guard assembly
NOT DONE.  No milestone, `(GUARD)`, Theorem SG/SP or whole-guard runtime
theorem is claimed.  The one wording overstatement ("computes ... the count
base") is repair R1; nothing else claims more than is proved.

**Repair R2.**  E43's `AUDIT`/`AUDIT-STATUS` now point at this review
(previously at the q27 review), keeping `NOTE`/`STATUS` on the q29 note
unchanged.

## 9. The verifiers (item 9)

Reruns:

```
python3 docs/research/verify_506_guard_q28.py
OK (3896 checks, 25 mutations rejected)
python3 docs/research/verify_506_guard_q29.py
OK (18242 checks, 33 mutations rejected)
```

Both parse the Lean source (no substring restatement): the exact
instruction/pair lists, the exact right-hand sides of the `Code`
definitions, the exact cost trees with stage costs, and the full
declarations of the registered endpoints compared verbatim after
whitespace normalisation.  They also check the exact ordered registration
list in `AssemblyP1.lean` and scan for forbidden tokens.

**Non-vacuity, independent probes.**  Beyond the shipped mutation suites I
mutated copies of the sources and reran each verifier: for q28, ten
mutations (the three register aliases, `sLinSetup_P`, `sStash_save`,
`nL_lt_width`, the `sLinSetup_mem_at` hypothesis, `gateSmall_preserves`,
`umStage_preserves_one`, `sStash_length`); for q29, eleven mutations (the
`SB`, `rLdTmp` and `outOK` aliases, `GuardIn.hU2` and `GuardIn.hQw`, the
`ldFrom_spec`, `ldList_preserves` and `qSetup_spec` statements, the `ldFrom`
body, `valsOf` and `SB_add_lt_width`).  Before the repairs, 10 (q28) and 11
(q29) escaped; after the repairs, 0 escape.

**Repair R3 (q28).**  Added exact declarations for the three aliases
`gOK`, `outOK`, `rSave`, exact statements for `gateSmall_preserves`,
`gateSmall_memSafe`, `umStage_memSafe`, `umStage_preserves_one`,
`sLinSetup_P`, `sStash_save`, `nL_lt_width`, `sLinSetup_mem_at`, and four
new mutations.

**Repair R4 (q29).**  Added exact statements for the fourteen registered
endpoints that were not pinned (`ldFrom_spec`, `ldList_preserves`,
`qSetup_spec`, `primSetup_spec`, `gateCode_preserves`, `gateCode_memSafe`,
`qCode6_preserves`, `qCode6_memSafe`, `vumCode_preserves_one`,
`vumCode_memSafe`, `fail_runs`, `fail_val`, `succ_runs`, `succ_val`), exact
declarations for the `SB`, `rLdTmp`, `outOK` aliases, the `ldFrom` body,
`valsOf` and `GuardIn`, and five new mutations.

Ledger:

- **Question.** Are the q28 `(S)` assembly and the q29 guard-mid
  short-circuit chain genuine, correctly bounded `Runs` derivations with
  exactly the claimed output bits, with sound setup machinery and honest
  prepared-input documentation, and are their verifiers non-vacuous?
- **Result.** Yes for the Lean content: `sConj_runs` costs at most
  `L (974 n + 7222) + 669` and outputs `SconjSmall`; `guardMid_runs` costs
  at most `4000 (nL + 1)` and outputs the five-way conjunction;
  `ldList_spec`/`ldList_preserves` are proved.  The verifiers were
  repaired (R3-R4) and the instance file added.  E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean plus a structural,
  statement-level and mutation-checked verifier suite; independent review
  of the q28/q29 packet.
- **Assumptions.** Exactly `epsilon = 1/20`; the hypotheses of each
  endpoint; `GuardIn` as stated; `n >= 1`, `2 <= L`, `6 <= u`.
- **Evidence.** This note; `AssemblyP1/Noisy5BLGuardRAM18.lean`,
  `AssemblyP1/Noisy5BLGuardRAM19.lean`, the thirty registrations,
  `verify_506_guard_q28.py`, `verify_506_guard_q29.py`,
  `verify_506_guard_q29_review_instance.lean`,
  `python3 docs/research/verify_506_m2_gap_map.py` (OK),
  `python3 scripts/check-research-docs.py` (OK).
- **Failed approaches.** (a) Storing the semantic table values as pair
  projections `(addr, letterSum ...).2` makes `whnf` unfold `letterSum`
  over `Fin 220000000`; the instance file stores numerals instead.
  (b) `rcases ... with rfl` on a disjunction of equalities to terms over
  `Fin n` triggers the same unfolding; `rcases ... with h` plus `rw [h]`
  avoids it.  (c) `vals[i]?.getD 0` needs `Option.getD` stuck on a
  metavariable; a nested `match` is used instead.
- **Recommended next packet.** Add `(BND)` to the chain with a frame
  lemma for its table region, then the `(S)` chain for `L <= 17`, then the
  `L`-conditional guard code; build the derived tables from the flat input
  to move towards the exact E43 statement.
- **Branch and commit.** `research/506-s50-leanq29chk-20261218`, based on
  `origin/research/506-s50-leanq29-20261218` (`2f5afe73`) with
  `origin/optimal-noisy` (`71c3311a`) merged in.

Overall for merge into `optimal-noisy`: **PASS with repairs**

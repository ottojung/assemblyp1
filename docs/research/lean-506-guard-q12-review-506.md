# Independent Lean review of the prelude, epilogue and composed `(V)`/`(UM)` stage (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R4 (documentation only: R1-R3 in the
packet note and the E43 gap-map `STATUS`, R4 in the note's review
references; no Lean change).** Session 50, 2026-12-16, review branch
`research/506-s50-leanq12chk-20261216`, based on
`origin/research/506-s50-leanq12-20261216` (tip `d40457ef`, which already
merges `origin/optimal-noisy` `3a4db6e0`). Reviewed packet: commits
`45d74ec9`-`0901aeea` of that branch
(`AssemblyP1/Noisy5BLGuardRAM2.lean` §13, its registration in
`AssemblyP1.lean`, `docs/research/lean-506-guard-q12-506.md`,
`docs/research/verify_506_guard_q12.py`, the E43 gap-map entry). Exactly
`epsilon = 1/20`; no other noise rate is considered. No milestone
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
output). This review changes no goal.

## Verdicts

| Packet check | Verdict | Evidence |
|---|---|---|
| (1) Builds with `lake build --wfail` (module and `AssemblyP1`); no `sorry`/`admit`/new axiom; `#print axioms` of every new registered endpoint; proof-link and headline checkers | **PASS** | Section 1: `AssemblyP1.Noisy5BLGuardRAM2` built clean (9373 jobs, 194 s) and `AssemblyP1` built clean (10053 jobs), both `--wfail`, zero `error:`/`warning:` lines, `LEAN_NUM_THREADS=2`, one build at a time; all 12 registered endpoints of the module report `[propext, Classical.choice, Quot.sound]`, including `vumPre_runs`, `vumEpi_runs`, `vumCode_runs`; no forbidden construct in the module or in the q12 diff; `paper/test-proof-links.py`, `scripts/check-headlines.py`, `scripts/check-research-docs.py`, `verify_506_guard_q12.py` and `verify_506_m2_gap_map.py` pass. |
| (2) Statements say what the note claims: real `Runs` of a real `Code` with the stated step count; `vumCode_runs` composes the prelude, loop and epilogue; output bits equal the decisions `psiOK` uses; the precomputed constants match `VumInv`; the hypotheses are satisfiable (instance) | **PASS** | Section 2: `vumPre_runs` is `∃ t, Runs (block vumPre) s t 53 ∧ regVal t rA2 = 4 ∧ regVal t rOKV = 1 ∧ regVal t rOKU = 1 ∧ VumInv L n u t g r cb`; `vumEpi_runs` is `∃ t, Runs (block vumEpi) s t 5 ∧ ...` with the identity on both 0/1 accumulators; `vumCode_runs` is `∃ t, Runs vumCode s t 525 ∧ regVal t rOKV = (if vConjOK hn (u+2) g r then 1 else 0) ∧ regVal t rOKU = (if umConjOK hn hL u g r then 1 else 0) ∧ 525 ≤ 256 * (n * L) + 64`. The counts are the `block_runs`/`Runs.seq` counts (`2k+1` per block, `1` per dispatch), not assumed. A kernel-checked file ([verify_506_guard_q12_review_instance.lean](verify_506_guard_q12_review_instance.lean), not imported by the library) inhabits the hypotheses at `n = 140000000`, `L = 2`, `u = 3`, `cb = 0` and applies all three theorems. |
| (3) Note and gap-map entry: E43 stays OPEN, remaining blocks stated plainly, unproved-block costs labelled instruction-count arithmetic, no milestone claimed, verifier checks something real | **PASS with repairs R1-R4** | Section 3: E43 keeps `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; the note claims no milestone; `verify_506_guard_q12.py` parses the prelude/epilogue from the module, recomputes the costs and simulates the prelude exactly on 64 points. R1: `(U')` was wrongly listed as unrefined in the note (§0 table, §2 `STATUS`) although `guardLetterUOK_runs` refines it since q9; removed, and the gate test (which has no refinement) is listed instead. R2: "The gate test is already covered by the q7/q10 notes" corrected -- the q9/q10 notes say it is not executed. R3: the `16u+64` and `64(nL)+64L^2+64` figures are now labelled accounting charges, not `Runs` costs. R4: the note's "no independent review yet" lines now cite this review. |

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (documentation only, applied on this review branch). `vumPre_runs` (53), `vumEpi_runs` (5) and `vumCode_runs` (525) are genuine `Runs` derivations of the `Code` `vumCode` (prelude, loop, epilogue) with the `vConjOK`/`umConjOK` output bits and `525 <= 256 * (n * L) + 64`; a kernel-checked instance inhabits the hypotheses. E43 stays OPEN: primitivity, `(S)`, `(Q)`, `(BND)`, the gate test and the assembly are still not refined.

## 1. Builds, axioms, forbidden constructs (check 1)

Independent rerun on `billy-dev` (Lean `v4.34.0` from `lean-toolchain`,
`LEAN_NUM_THREADS=2`, at most one build at a time, everything in the
foreground). Per packet instructions the worktree `.lake/build` and
`.lake/config` were copied from `/home/lubko/ap1-506/check` and
`.lake/packages` was symlinked read-only to that source; the source was
not modified and Mathlib was not rebuilt. `/workspace` had 17-18 GB free,
above the 6 GB floor. The copied `.lake` is deleted after the review.

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM2` -- success,
  `Built AssemblyP1.Noisy5BLGuardRAM2 (194s)`, 9373 jobs, zero
  `error:`/`warning:` lines.
* `lake build --wfail AssemblyP1` -- `Build completed successfully
  (10053 jobs)`, zero `error:`/`warning:` lines, zero `sorryAx` in the
  log.

The 12 registered `#print axioms` entries of this module
(`AssemblyP1.lean:1987-1998`) report exactly
`[propext, Classical.choice, Quot.sound]`: `readCode_runs`,
`vumFits_of_gate`, `vCastBridge`, `vCode_runs`, `ubit_eq`,
`umCastBridge`, `umCode_runs`, `vumBody_runs`, `vumLoop_runs`,
`vumPre_runs`, `vumEpi_runs` and `vumCode_runs`. A scan of
`AssemblyP1/Noisy5BLGuardRAM2.lean` and of the q12 diff finds no
`sorry`, `admit`, `axiom`, `unsafe`, `opaque` (only the word in prose),
`partial`, `extern`, `implemented_by` or `native_decide`, and no new
`set_option` in the reviewed section.

Checkers: `paper/test-proof-links.py` (12 tests, `OK`),
`scripts/check-headlines.py` (133 headline statements and 52 MainResults
signatures, pass), `scripts/check-research-docs.py` (pass),
`docs/research/verify_506_guard_q12.py` (`OK: 1229 checks passed
(prelude points: 64)`) and `docs/research/verify_506_m2_gap_map.py`
(`OK: 932 gap-map checks passed` before the E43 `AUDIT` addition,
`OK: 937 gap-map checks passed` after). The review instance file is checked with
`lake env lean docs/research/verify_506_guard_q12_review_instance.lean`
and reports only the three standard axioms for its three theorems.

## 2. Do the statements say what the note claims? (check 2)

**Real programs, real derivations.** `vumCode := .seq (block vumPre)
(.seq vumLoop (block [.bin .eq rOKV rOKV rOne, .bin .eq rOKU rOKU rOne]))`
is a term of the inductive `Code := skip | prim | seq | branch | loop`
(`AssemblyP1/CleanRAMMachine.lean:88`); `Runs` is the inductive operational
relation (`CleanRAMMachine.lean:101`), and the proofs compose
`block_runs` (`Runs (block is) s (execBlock is s) (2*is.length+1)`) with
`Runs.seq`. Nothing is assumed about the step counts:

* `vumPre_runs`: `Runs (block vumPre) s t 53`. `vumPre` has 26
  instructions (`vumPre_length`), so `block_runs` gives `2*26+1 = 53`.
  The theorem ends with `rA2 = 4`, `rOKV = rOKU = 1` and the 16-field
  `VumInv`, i.e. it really establishes the loop invariant at loop entry.
  Its hypotheses are exactly the q10 input layout (`rN`, `rL`, `rV`,
  `rOne`, `rSumBase`, `rSqBase`, `rCntG`, `cb+4` within a word,
  `CntMem`, `AccMem`) plus `n >= 1`, `L >= 2`, `u >= 3` and `VumFits`.
* `vumEpi_runs`: `Runs (block vumEpi) s t 5` (`vumEpi` has 2
  instructions, `2*2+1 = 5`), concluding
  `regVal t rOKV = regVal s rOKV`, `regVal t rOKU = regVal s rOKU`, a
  frame fact for every other register and `t.mem = s.mem`. This is the
  identity on `0/1` accumulators, not a shortcut.
* `vumCode_runs`: `Runs vumCode s t 525` by
  `Runs.seq hPre (Runs.seq hLoop hEpi)`, so
  `525 = 1 + 53 + (1 + 465 + 5)` with `465` from the q11-reviewed
  `vumLoop_runs`. The epilogue block in `vumCode` is definitionally
  `block vumEpi`.

**Output bits.** The conclusion is
`regVal t rOKV = (if vConjOK hn (u+2) g r then 1 else 0)` and
`regVal t rOKU = (if umConjOK hn (by omega : 0 < L) u g r then 1 else 0)`,
which are exactly the `(V)` and `(UM)` conjuncts of `psiOK`
(`Noisy5BLGuardExact.lean:873-879`: `vConjOK hn (u+2) g r` and
`umConjOK hn hL u g r`). `psiOK` is a `Bool` decision, not a `Code`, so
"the code psiOK's stage uses" means the operational program decides the
same bits; that is what the theorem states. The cost bound
`525 <= 256 * (n * L) + 64` is part of the statement, discharged from
`2 <= n*L` (`n >= 1`, `L >= 2`).

**The precomputed constants.** Reading `vumPre` instruction by
instruction gives `r5N = 5n`, `r59L = 59L`, `rNL = nL`,
`rTauV = 9 L^3 (u+2)`, `rDenV = 3600 n^2`, `rDenV2 = (3600 n^2)^2`,
`rRHSv = 9 L^3 (u+2) (3600 n^2)^2`, `rTauUM = 256 (u+3)`,
`rDenUM = 900 n L`, `rDenUM2 = (900 n L)^2`,
`rRHSu = 256 (u+3) (900 n L)^2`, `rOKV = rOKU = 1`, `rA2 = 4`. These are
exactly the `VumInv` fields (`Noisy5BLGuardRAM2.lean:1623-1640`), and the
loop consumes them: `vStep2` adds `r59L`, `vStep4` multiplies by `r5N`
and compares with `rRHSv`, `umStep2` multiplies by `rNL` and compares
with `rRHSu`, and `readStep` reads the two accumulator bases and the
count base. The q-step proofs (`q1`-`q25`) are `Instr.exec` steps at the
exact preceding `preState`, and preservation of `rN`, `rL`, `rV`,
`rOne`, `rSumBase`, `rSqBase`, `rCntG` is carried by `preState_carry`.
The prelude has no memory instruction, so `VumInv`'s memory fields are
the input ones (`mem_execBlock_of_all`).

**Satisfiability.** [verify_506_guard_q12_review_instance.lean](verify_506_guard_q12_review_instance.lean)
takes `n = 140000000`, `L = 2`, `u = 3`, `cb = 0`, constant-zero reads
and candidate, and a state encoding the q10 layout with `rV = 5` and
`rOKV = rOKU = 1`. `gate 2 3 140000000 = true` by `decide`
(`10^7 * 2 * (3 + 1 + 3) = 140000000`), hence `VumFits` by
`vumFits_of_gate`. The file proves, kernel-checked,
`vumPre_instance` (`Runs (block vumPre) s t 53` and
`VumInv 2 140000000 3 t g r 0`), `vumCode_instance` (`Runs vumCode s t
525`, the two bits and `525 <= 256 * (140000000 * 2) + 64`) and
`vumEpi_instance` (`Runs (block vumEpi) s t 5` and both accumulators
unchanged); `#print axioms` reports only
`[propext, Classical.choice, Quot.sound]` for each. This shows the
hypotheses are jointly satisfiable; it is one concrete instance, not a
general theorem beyond `vumCode_runs`.

Minor observation (no repair needed): the first prelude instruction
computes `rN2 = n*n`, but `vStep2` recomputes `n^2` in `rT1`, so `rN2`
is dead after the prelude. The note lists it truthfully among the
writes.

## 3. Note, gap map, accounting, verifier (check 3)

**E43 stays OPEN.** Gap-map entry E43 is `LABEL: OPEN`; its quoted
`STATUS` begins "E43 stays OPEN" and occurs verbatim in note §2. The
note states the remaining stages and claims no milestone; the whole
stage refinement is explicitly partial.

**R1: `(U')` is refined, not remaining.** The note §0 table said "The
other stages of `psiOK` (primitivity, `(S)`, `(Q)`, `(BND)`, `(U')`) and
the assembly are not refined", and §2 `STATUS` said `(U')` is "still not
operationally refined". That is false: the `(U')` stage has a `Runs`
refinement since q9 (`guardLetterUOK_runs`, `AssemblyP1/Noisy5BLGuardRAM.lean:2813`,
output bit `uOK` and cost `<= 256 * (n * L) + 64`). The lists now omit
`(U')` and include the gate test instead, and the gap-map `STATUS`
quote is updated to the same sentence.

**R2: the gate test is not covered.** §2 said "The gate test is already
covered by the q7/q10 notes". The q9 note says the gate test is
currently assumed true and its arithmetic is not executed by the
program, and the q10 note lists it as remaining. The sentence now says
the gate test is not refined.

**R3: charges, not costs.** §2 quoted `(Q)` at `16u+64` and `(BND)` at
`64(nL)+64L^2+64` without saying what they are. As the q9 note states,
these are accounting charges for uncovered stages, not proved `Runs`
costs; §2 now says so explicitly. The `525` of this packet, by contrast,
is a proved `Runs` cost.

**R4: review references.** The note's status block, ledger `Result` and
ledger `Epistemic class` said "no independent review of this packet
yet"; they now cite this review.

**The verifier checks something real.** `verify_506_guard_q12.py`
(standard library, exact integers, no randomness) parses `vumPre` and
`vumEpi` from the module source, checks their lengths (26, 2) and that
every register index is a `Fin 32` register, recomputes the block costs
and `525 = 1 + 53 + (1 + 465 + 5)`, simulates the prelude exactly from
the q10 layout on the 64 points `n <= 4`, `L <= 5`, `u <= 6` (checking
the final `5n`, `59L`, `nL`, `9 L^3 v (3600 n^2)^2`,
`256 (u+3) (900 n L)^2`, `rOKV = rOKU = 1`, `rA2 = 4`, preservation of
the inputs, the write set and that every intermediate fits
`16 * W n L` with `W n L = Nat.log 2 (n*L+L+2) + 8`, the Lean
definition), and checks the epilogue on the four `0/1` pairs. It does
not check proof terms (the build does), `VumFits`, or `VumInv`; its
docstring says so.

Branch: based on `d40457ef` (which contains `origin/optimal-noisy`
`3a4db6e0`); `git merge-tree --write-tree origin/optimal-noisy HEAD` is
clean (tree `f999c6a4`, no conflicts).

## Repairs applied

* R1: `docs/research/lean-506-guard-q12-506.md` §0 table and §2
  `STATUS` -- `(U')` removed from the unrefined lists (it is refined by
  `guardLetterUOK_runs`), the gate test listed instead;
  `docs/research/m2-gap-map-506.md` E43 `STATUS` updated verbatim.
* R2: `docs/research/lean-506-guard-q12-506.md` §2 -- "The gate test is
  already covered by the q7/q10 notes" corrected to "the gate test is
  not refined".
* R3: `docs/research/lean-506-guard-q12-506.md` §2 -- `16u+64` and
  `64(nL)+64L^2+64` labelled accounting charges, not proved `Runs`
  costs.
* R4: `docs/research/lean-506-guard-q12-506.md` status block and ledger
  -- "no independent review yet" replaced by a reference to this review.
* No Lean repair: the module and root needed none. Both were rebuilt
  after the merge (Section 1); no source line changed in this review, so
  the builds above are the evidence for the reviewed tree.

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (documentation only, applied on this review branch). `vumPre_runs` (53), `vumEpi_runs` (5) and `vumCode_runs` (525) are genuine `Runs` derivations of the `Code` `vumCode` (prelude, loop, epilogue) with the `vConjOK`/`umConjOK` output bits and `525 <= 256 * (n * L) + 64`; a kernel-checked instance inhabits the hypotheses. E43 stays OPEN: primitivity, `(S)`, `(Q)`, `(BND)`, the gate test and the assembly are still not refined.

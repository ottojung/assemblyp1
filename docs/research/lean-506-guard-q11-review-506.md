# Independent Lean review of the `(V)`/`(UM)` decision blocks and the four-letter loop (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **PASS with repairs R1-R2 (documentation only: R1 in the packet
note's cost labels, R2 in its commit reference; no Lean change).** Session
50, 2026-12-16, review branch `research/506-s50-leanq11chk-20261216`, based
on `origin/research/506-s50-leanq11-20261216` (tip `b7c622fd`) merged with
`origin/optimal-noisy` (`2cfd6e89`). Reviewed packet: commits `a17de8c5`-`b7c622fd`
of that branch (`AssemblyP1/Noisy5BLGuardRAM2.lean`, its registration in
`AssemblyP1.lean`, `docs/research/lean-506-guard-q11-506.md`,
`docs/research/verify_506_guard_q11.py`, the E43 gap-map entry). Exactly
`epsilon = 1/20`; no other noise rate is considered. No milestone
completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime theorem or
general lower bound is claimed, and E43 remains OPEN.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)`). This review changes no goal.

## Verdicts

| Packet check | Verdict | Evidence |
|---|---|---|
| (1) Builds with `lake build --wfail` (module and `AssemblyP1`); no `sorry`/`admit`/new axiom; `#print axioms` of every new registered endpoint; proof-link and headline checkers | **PASS** | Section 1: `AssemblyP1.Noisy5BLGuardRAM2` built clean (9373 jobs, 96 s) and `AssemblyP1` built clean (10053 jobs), both `--wfail`, zero warning/error lines, `LEAN_NUM_THREADS=2`, one build at a time; all seven registered endpoints report `[propext, Classical.choice, Quot.sound]`; no forbidden construct in the module; `paper/test-proof-links.py`, `scripts/check-headlines.py`, `scripts/check-research-docs.py`, `verify_506_guard_q11.py` and `verify_506_m2_gap_map.py` pass. |
| (2) Statements say what the note claims: real `Runs` of a real `Code` with the stated step count; output bits equal the `varOK`/`umOK`/conjunction decisions `psiOK` uses; `VumInv` not vacuous and the hypotheses satisfiable (instance) | **PASS** | Section 2: `vCode_runs` is `∃ t, Runs vCode s t 57 ∧ regVal t rT1 = (if varOK hn (u+2) g r a then 1 else 0) ∧ ...`; `umCode_runs` is `∃ t, Runs umCode s t 41 ∧ regVal t rOKV = regVal s rOKV * regVal s rT1 ∧ regVal t rOKU = regVal s rOKU * (if umOK ... then 1 else 0) ∧ ...`; `vumLoop_runs` is `∃ t, Runs vumLoop s t 465 ∧ regVal t rOKV = (if vConjOK hn (u+2) g r then 1 else 0) ∧ regVal t rOKU = (if umConjOK ... then 1 else 0) ∧ regVal t rA2 = 0 ∧ ...`. The step counts are the `block_runs` counts (`2k+1` per block, `1` per `seq`/loop dispatch), not assumed. A kernel-checked scratch instance (`n = 140000000`, `L = 2`, `u = 3`, `cb = 0`, constant-zero reads and candidate) inhabits `VumInv` with `rA2 = 4`, `rOKV = rOKU = 1` and applies `vumLoop_runs`; `#print axioms` gives only the three standard axioms. |
| (3) Note and gap-map entry: E43 stays OPEN, missing prelude/epilogue/composition plainly stated, unproved costs labelled instruction-count arithmetic, no milestone claimed, verifier checks something real | **PASS with repairs R1-R2** | Section 3: E43 has `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; the note says the prelude, epilogue and `vumCode_runs` are not done in its status line, Section 0 table, Section 2 and ledger; no milestone is claimed; `verify_506_guard_q11.py` recomputes the instruction counts from the source, the block costs, the 0/1 word identities and the `(V)`/`(UM)` cast decisions on an exhaustive grid, and its formulas mirror the Lean `Frac` definitions. R1: three places still called the unproved whole-stage `525` a "cost"; repaired to instruction-count arithmetic. R2: the ledger said the note and verifier are in "the tip commit", but the tip `b7c622fd` only edits the module docstring; repaired to `ab6ee146`. |

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (documentation only, applied on this review branch). `vCode_runs` (57), `umCode_runs` (41), `vumBody_runs` (115) and `vumLoop_runs` (465) are genuine `Runs` derivations of the fixed q10 program, bridged to the `varOK`/`umOK` bits and to `vConjOK`/`umConjOK`; the `VumInv` hypotheses are satisfiable (kernel-checked instance). The prelude, the epilogue and `vumCode_runs` are still missing, so E43 stays OPEN.

## 1. Builds, axioms, forbidden constructs (check 1)

Independent rerun on `billy-dev` (Lean `v4.34.0`, `LEAN_NUM_THREADS=2`,
one build at a time). Per packet instructions the worktree `.lake/build`
and `.lake/config` were copied from `/home/lubko/ap1-506/check` and
`.lake/packages` was symlinked read-only to that source (the source was
not modified; Mathlib was not rebuilt). Disk had 18-19 GB free, above the
6 GB floor. The copied `.lake` is deleted after the review.

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM2` -- success,
  `Built AssemblyP1.Noisy5BLGuardRAM2 (96s)`, 9373 jobs, zero
  `error:`/`warning:` lines.
* `lake build --wfail AssemblyP1` -- `Build completed successfully
  (10053 jobs)`, zero `error:`/`warning:` lines, zero `sorryAx` in the
  log.

The seven registered `#print axioms` entries (`AssemblyP1.lean:1989-1995`)
report exactly `[propext, Classical.choice, Quot.sound]` for
`vCastBridge`, `vCode_runs`, `ubit_eq`, `umCastBridge`, `umCode_runs`,
`vumBody_runs` and `vumLoop_runs`. A scan of
`AssemblyP1/Noisy5BLGuardRAM2.lean` finds no `sorry`, `admit`, `axiom`,
`unsafe`, `opaque` (only the word in a docstring), `partial`, `extern`,
`implemented_by` or `native_decide`.

Checkers: `paper/test-proof-links.py` (12 tests, `OK`),
`scripts/check-headlines.py` (133 headline statements and 52 MainResults
signatures, pass), `scripts/check-research-docs.py` (pass),
`docs/research/verify_506_guard_q11.py` (`OK: 441720 checks passed
((V)/(UM) grid points: 29440)`) and `docs/research/verify_506_m2_gap_map.py`
(`OK: 919 gap-map checks passed`).

Branch: based on `b7c622fd` and merged with `origin/optimal-noisy`
(`2cfd6e89`) in `53d024cd`; `git merge-tree --write-tree origin/optimal-noisy
HEAD` is clean (tree `7f4dbb1a`, no conflicts).

## 2. Do the statements say what the note claims? (check 2)

**Real programs, real derivations.** `vCode := .seq vSeg1 (.seq vSeg2
(.seq vSeg3 vSeg4))` with `vSegi := block vStepi`, `umCode := .seq umSeg1
umSeg2`, `vumBody := .seq readCode (.seq vCode umCode)` and `vumLoop :=
.loop rA2 vumBody` are terms of the inductive
`Code := skip | prim | seq | branch | loop`
(`AssemblyP1/CleanRAMMachine.lean:88`); `Runs` is the inductive operational
relation (`CleanRAMMachine.lean:101`), and the proofs compose
`block_runs` (`Runs (block is) s (execBlock is s) (2*is.length+1)`) with
`Runs.seq`, `Runs.more` and `Runs.done`. Nothing is assumed about the
number of steps:

* `vCode_runs`: `Runs vCode s t 57`. The four blocks have 5, 6, 6 and 8
  instructions, so their costs are 11, 13, 13, 17 and the three `seq`
  dispatches give `3 + 54 = 57`. The conclusion is exactly
  `regVal t rT1 = (if varOK hn (u + 2) g r a then 1 else 0)`, a frame fact
  for every register outside `{rP, rM, rD, rT1, rT2}` and `t.mem = s.mem`.
  The bit is `le + sq * (1 - le)` (`or_bit`), with
  `le = (P < M) + (P = M)` and `sq = (D^2 5n < Rv) + (D^2 5n = Rv)`;
  `vCastBridge` converts it to `varOK` through `varDiff_num_eq`,
  `v_lhs_eq`, `v_rhs_eq`, `natAbs_sub_add`, `int_sq_natAbs` and `vbit_eq`.
* `umCode_runs`: `Runs umCode s t 41` (blocks of 10 and 9 instructions:
  `1 + 21 + 19`). The conclusion is
  `regVal t rOKV = regVal s rOKV * regVal s rT1` (the `(V)` bit of this
  letter is accumulated) and
  `regVal t rOKU = regVal s rOKU * (if umOK hn hL u g r a then 1 else 0)`,
  plus the frame fact and `t.mem = s.mem`; `umCastBridge` converts the
  `(UM)` bit through `umDiff_num_eq`, `um_lhs_eq`, `um_rhs_eq` and
  `ubit_eq`.
* `vumBody_runs`: `Runs vumBody s t 115 = 1 + 15 + (1 + 57 + 41)`.
* `vumLoop_runs`: `Runs vumLoop s t 465 = 4 * (1 + 115) + 1`, with
  `regVal t rOKV = (if vConjOK hn (u + 2) g r then 1 else 0)`,
  `regVal t rOKU = (if umConjOK hn hL u g r then 1 else 0)`,
  `regVal t rA2 = 0`, `AgreeExcept s t [...]` and `t.mem = s.mem`. The
  four iterations are unrolled for `a = 3, 2, 1, 0`; `VumInv` is restored
  after each; `prod_bit_eq` turns the products of the per-letter bits into
  the conjunction indicators, and `vConjOK`/`umConjOK` are exactly the
  `decide (∀ a, varOK ... a = true)` / `decide (∀ a, umOK ... a = true)`
  used by `psiOK` (`Noisy5BLGuardExact.lean:268,366,873`).

**`VumInv` is not vacuous.** `VumInv` is a 16-field structure: input memory
layout (`CntMem` at `cb`, `AccMem` at `n*L+4`/`n*L+8`), the precomputed
thresholds, `cb + 4` within a word, and two 0/1 accumulators. A Lean file
checked with `lake env lean`
([verify_506_guard_q11_review_instance.lean](verify_506_guard_q11_review_instance.lean),
not imported by the library) kernel-checks an inhabited instance:

* `gate 2 3 140000000 = true` (`by decide`; `10^7 * 2 * (3 + 1 + 3) =
  140000000`), hence `VumFits 140000000 2 3 r g` for constant-zero
  `r : Fin 140000000 → DNARead 2` and `g : DNARead 2` by `vumFits_of_gate`
  (`L = 2`, `u = 3`);
* a state at `width 140000000 2` whose registers are
  `regsOf` (the invariant values, `rA2 = 4`, `rOKV = rOKU = 1`) and whose
  memory is the q10 layout (`cb + a` candidate counts, `n*L+4+a` sums,
  `n*L+8+a` square sums, `a : DNA`), with `cb = 0`;
* the instance satisfies `VumInv 2 140000000 3 s g r 0`,
  `regVal s rA2 = 4`, `regVal s rOKV = 1`, `regVal s rOKU = 1`, so
  `vumLoop_runs` applies and yields an actual `t` with
  `Runs vumLoop s t 465`, both conjunction indicators and `rA2 = 0`.

`#print axioms` of that instance reports only `[propext, Classical.choice,
Quot.sound]`. This is one concrete instance; it shows satisfiability, not
a general theorem beyond what `vumLoop_runs` proves.

## 3. Note, gap map, accounting, verifier (check 3)

**E43 stays OPEN.** Gap-map entry E43 is `LABEL: OPEN`; its quoted
`STATUS` begins "E43 stays OPEN" and occurs verbatim in note §2. The note
states the missing prelude (26 instructions), epilogue (2 instructions)
and composition `vumCode_runs` in its status line, the Section 0 table,
Section 2 ("What remains") and the ledger, and claims no milestone. The
whole-guard `O(nL)` runtime is therefore not refined.

**R1: the unproved whole-stage cost.** The note said "the whole stage
would be `525`" (Section 0), "`vumCode_runs`, cost 525" (Section 2) and
"`vumCode_runs` (cost 525)" (Ledger, next packet). Since no `Runs`
derivation of `vumPre`, of the epilogue or of `vumCode` exists, `525` is
instruction-count arithmetic (`1 + (2*26+1) + (1 + 465 + (2*2+1))`), which
is exactly what the verifier's part [B] recomputes. All three places now
say so explicitly.

**R2: commit reference.** The ledger said "the note and verifier are in
the tip commit"; the tip `b7c622fd` only edits the module docstring. The
note and verifier are in `ab6ee146`; the sentence now says that.

**The verifier checks something real.** `verify_506_guard_q11.py` (standard
library, exact integers, no randomness) parses `vumPre`, `readStep`,
`vStep1`-`vStep4`, `umStep1`, `umStep2` from the module and checks their
lengths (26, 7, 5, 6, 6, 8, 10, 9), recomputes the block costs
(`15, 57, 41, 115, 465, 525`), checks the 0/1 identities `le_bit`,
`bit_or`, `or_bit` on all small inputs, and checks on an exhaustive grid
(`n <= 3`, `L <= 4`, `s <= nL`, `q <= nL^2`, `c <= L`, `v, u <= 4`) that the
word-level `P`, `M`, `D`, `Rv`, `A`, `B`, `Ru` reproduce the signed
numerators and right sides and that the computed bits equal the decisions
`varOK`/`umOK`. Its `var_ok` (`le_zero or sq_le`) and `um_ok` (`sq_le`)
mirror the Lean `Frac.leSqrt = leZero || sqLe` and
`Frac.absLeSqrt = sqLe` (`Noisy5BLGuardExact.lean:86-141,350,366`). It does
not check proof terms (its docstring says so); those are checked by the
build.

Minor observations (no repair needed): the packet note's Status still says
"no independent review of this packet yet", which was true when the
packet was written; E43's `AUDIT` field now points here instead. The
verifier does not check `VumFits`, the invariant or the word-RAM cost of
the prelude/epilogue (no such derivations exist yet).

## Repairs applied

* R1: `docs/research/lean-506-guard-q11-506.md` -- the three statements of
  the unproved whole-stage `525` are labelled instruction-count arithmetic,
  not a `Runs` cost.
* R2: `docs/research/lean-506-guard-q11-506.md` -- "the note and verifier
  are in the tip commit" corrected to commit `ab6ee146`.
* No Lean repair: the module and root needed none. Both were rebuilt after
  the merge (Section 1); no source line changed in this review, so the
  builds above are the evidence for the reviewed tree.

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (documentation only, applied on this review branch). `vCode_runs` (57), `umCode_runs` (41), `vumBody_runs` (115) and `vumLoop_runs` (465) are genuine `Runs` derivations of the fixed q10 program, bridged to the `varOK`/`umOK` bits and to `vConjOK`/`umConjOK`; the `VumInv` hypotheses are satisfiable (kernel-checked instance). The prelude, the epilogue and `vumCode_runs` are still missing, so E43 stays OPEN.

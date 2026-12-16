# Independent Lean review of the `(V)`/`(UM)` stage program and word fits (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **PASS with repairs R1-R4 (documentation only: R1 in the Lean
module docstring, module and root rebuilt after it; R2-R4 in the packet
note).** Session 50, 2026-12-16, review branch
`research/506-s50-leanq10chk-20261216`, based on
`origin/research/506-s50-leanq10-20261215` (tip `a17de8c5`) merged with
`origin/optimal-noisy` (`c37b0c70`). Reviewed packet: commit `a17de8c5`
(`AssemblyP1/Noisy5BLGuardRAM2.lean`, its registration in
`AssemblyP1.lean`, `docs/research/lean-506-guard-q10-506.md`,
`docs/research/verify_506_guard_q10.py`, E43 gap-map entry). Exactly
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
| (1) Builds with `lake build --wfail` (module and `AssemblyP1`); no `sorry`/`admit`/new axiom; `#print axioms` of the registered endpoints; proof-link and headline checkers | **PASS with repairs R1** | Section 1: `AssemblyP1.Noisy5BLGuardRAM2` built clean (9373 jobs, 124 s), then `AssemblyP1` (10053 jobs), both after R1; the two registered endpoints report `[propext, Classical.choice, Quot.sound]`; comment-stripped scan finds no forbidden constructs; `paper/test-proof-links.py`, `scripts/check-headlines.py`, `scripts/check-research-docs.py` pass. R1: the module docstring claimed a `Runs` derivation and a constant cost bound for both stages; repaired to the proved read-block `Runs` plus `VumFits`, then rebuilt. |
| (2) Statements say what the note claims: real `Runs` of a real `Code` with the stated step count; `vumFits_of_gate` covers every needed quantity; bridges connect to the `varOK`/`umOK` used by `psiOK`; hypotheses not vacuous | **PASS with repairs R2-R4** | Section 2: `readCode_runs` is an existential `Runs readCode s t 15` over the inductive operational relation, `readCode = block readStep` with 7 instructions and `2*7+1 = 15` from `block_runs`; the layout hypotheses are satisfiable (kernel-checked scratch instance), as is the gate (`gate 2 3 140000000 = true`); every word fit the segments need is a `VumFits` field or immediately derivable from one. R2: the note called q9-aliased register indices "new"; repaired with the aliasing list and the sequential-composition caveat. R3: the note implied a `(UM)` bridge; repaired to say only `vbit_eq` for `(V)` is included. R4: the note listed `(3600n^2)^2 <= Pw^6` as a bundle field; it is derived from `hRHSv`, and the wording now says so. |
| (3) Note and gap-map entry: E43 stays OPEN, decision blocks plainly said to have no `Runs` derivation, cost formulas labelled instruction-count arithmetic, no milestone claimed, verifier checks something real | **PASS** | Section 3: E43 is `LABEL: OPEN` in the gap map and the note says "stays OPEN" in its status line, Section 0 table, Section 2 and ledger; the cost table explicitly says "instruction-count arithmetic ... not a `Runs` cost"; no milestone is claimed; `verify_506_guard_q10.py` recomputes the cost arithmetic (the instruction counts match the actual lists, checked by `#eval`), the exponent pattern, register disjointness and the trivial `O(nL)` bound. This review updates E43's `AUDIT`/`AUDIT-STATUS` to point here. Minor observations (no repair needed): verifier `[C]` omits the prelude registers `5,6,7,8,11,12,14` (they are in fact distinct), and `[D]` is trivial and only scanned for `nL < 10^6` although its docstring says `nL >= 1`. |

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (documentation only, applied on this review branch; Lean module and root rebuilt after R1). `readCode_runs` is a genuine 15-step `Runs` derivation and `vumFits_of_gate` a genuine word-fit bundle under the gate, with satisfiable hypotheses; no needed word fit is missing. The `(V)` bridge is real but conditional and there is no `(UM)` bridge; the `(V)`/`(UM)` decision blocks have no `Runs` derivation, so E43 stays OPEN.

## 1. Builds, axioms, forbidden constructs (check 1)

Independent rerun on `billy-dev` (Lean `v4.34.0`, `LEAN_NUM_THREADS=2`,
one build at a time). Per packet instructions the worktree `.lake/build`
and `.lake/config` were copied from `/home/lubko/ap1-506/check` and
`.lake/packages` was symlinked read-only to that source (the source was
not modified; Mathlib was not rebuilt). Disk had 18-20 GB free, above the
6 GB floor. The copied `.lake` is deleted after the review.

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM2` -- success,
  `Built AssemblyP1.Noisy5BLGuardRAM2 (124s)`, 9373 jobs, zero
  `error:`/`warning:` lines.
* `lake build --wfail AssemblyP1` -- `Build completed successfully
  (10053 jobs)`, zero `error:`/`warning:` lines, zero `sorryAx` in the
  log.

The two registered `#print axioms` entries
(`AssemblyP1.lean:1987-1988`) report exactly
`[propext, Classical.choice, Quot.sound]` for `readCode_runs` and
`vumFits_of_gate`. I also checked the supporting declarations quoted by
the note (`vbit_eq`, `natAbs_sub_add`, `int_sq_natAbs`, `bit_or`,
`or_bit`, `le_bit`, `vCode_preserves`, `vSeg4_preserves`, `VumFits`):
each reports only `propext`, `Classical.choice` and/or `Quot.sound`,
never `sorryAx`. A scan of `AssemblyP1/Noisy5BLGuardRAM2.lean` finds no
`sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`, `extern`,
`implemented_by` or `native_decide` (one `set_option maxHeartbeats`
raises an elaboration limit only; the kernel check above is the
evidence).

Checkers: `python3 paper/test-proof-links.py` (12 tests, OK),
`python3 scripts/check-headlines.py` (98 manuscript ledger results, 133
headline statements, 52 MainResults signatures, all linked),
`python3 scripts/check-research-docs.py` (pass),
`python3 docs/research/verify_506_m2_gap_map.py` (`OK`),
`python3 docs/research/verify_506_guard_q10.py` (`OK`).

**Repair R1 (applied).** The module docstring (lines 18-24) said that both
stages "produce two 0/1 decision registers equal to the `(V)` and `(UM)`
components of `psiOK`" and that "the program is a fixed
`CleanRAMMachine.Code` with a `Runs` derivation and a constant cost
bound". No `Runs` derivation exists for `vCode` or `umCode` in the
module, so both claims were unproved. The docstring now states that the
program is defined, that only the read block (`readCode_runs`, exactly 15
steps) and the word-fit bundle (`vumFits_of_gate`) are proved, and that
the decision blocks have no completed `Runs` derivation and the stage
cost is only instruction-count arithmetic. No theorem statement or proof
was changed; the module and root were rebuilt clean after the edit (the
builds above are post-repair).

## 2. Do the statements say what the note claims? (check 2)

**A real program and a real derivation.** `readCode := block readStep`
with `readStep` a list of 7 `Instr` (`sub`, `add`, `load`, `add`, `load`,
`add`, `load`), so it is a term of the inductive
`Code := skip | prim | seq | branch | loop`
(`AssemblyP1/CleanRAMMachine.lean:88`). `Runs` is the inductive operational
relation (`CleanRAMMachine.lean:101`), not a definitional alias, and
`block_runs` gives `Runs (block is) s (execBlock is s) (2*is.length+1)`.
`readCode_runs` concludes `∃ t, Runs readCode s t 15 ∧ ...` with
`regVal t rA2 = a.val`, `regVal t rS = sums a`, `regVal t rQ = sqs a`,
`regVal t rC = cnt a`, `regVal t rOne = 1` and `t.mem = s.mem`, from
explicit memory-equation hypotheses. The step count is exactly the
`block_runs` count, `2*7+1 = 15`; nothing is assumed.

**Non-vacuity.** A scratch file (compiled with `lake env lean`, not
committed to the library) kernel-checks:

* `gate 2 3 140000000 = true` (`by decide`); `gate_eq_true_iff` then
  gives `10^7 * 2 * (3 + ceilLog2 2 + 3) = 140000000 <= n`, so
  `vumFits_of_gate` applies at `n = 140000000`, `L = 2`, `u = 3` for any
  `r : Fin n → DNARead L`, `g : DNARead L` (e.g. constant zero reads);
* a state `st : State 35` with registers
  `rA2 = 1`, `rSumBase = 1`, `rSqBase = 2`, `rCntG = 3`, `rOne = 1`
  (all other registers zero) and memory `st.mem (encode 35 1) = encode 35 7`,
  `st.mem (encode 35 2) = encode 35 8`, `st.mem (encode 35 3) = encode 35 9`,
  else zero, satisfies all layout hypotheses of `readCode_runs`
  (`a = 0`, sums `7`, square sums `8`, count `9`), so that theorem is
  inhabited and its conclusion yields an actual `t` with `Runs readCode st t 15`.

**Coverage of `VumFits`.** The bundle has 40 fields. The fields consumed
by the segments are: `hs`/`hq`/`hc` (loads), `hsb4`/`hqb4` (read
addresses), `hnq`/`hP`/`hss`/`hM1`/`hc112`/`hT`/`hn2`/`hM2`/`hM`
(`vSeg1`/`vSeg2`), `hdd`/`hd5`/`hRHSv` (`vSeg4`), `hA`/`h840n`/`h840c`/
`h15n`/`h15nL`/`hB`/`hRHSu`/`hdd4`/`hd2nl` (`umSeg1`/`umSeg2`),
`h5n`/`h59L`/`hNL`/`h9L3v`/`h256u3`/`h900nL`/`hDenUM` (prelude),
`hPle`/`hMle`/`hAle`/`hBle` (side conditions of the `∀ x` fields),
`hW`/`hlt`/`hw1` (basic bounds). Every needed fit is either a field or
follows from one: `(3600n^2)^2 < 2^(width n L)` from `hRHSv` and
`9L^3v >= 1`; `D <= Pw^6` from `hMle` and `hPle`; `2 < 2^(width n L)`
from `hlt 1` and `Pw >= 2`. No needed bound is missing. The bundle does
not name every intermediate as its own field (R4 notes the wording).

**Bridges.** `vbit_eq` concludes
`le + sq*(1-le) = (if varOK hn v g r a then 1 else 0)` for the actual
`varOK` that `psiOK` uses (`psiOK` has the conjunct
`vConjOK hn (u + 2) g r`, and `vConjOK = ∀ a, varOK hn (u+2) ...`; the
stage sets `rV = u+2`). Its hypotheses `hnum`, `hlhs`, `hRv` are exactly
the Frac-level arithmetic identities that a future `Runs` derivation
must establish from the register values; `natAbs_sub_add` and
`int_sq_natAbs` are the lemmas that connect the unsigned difference and
square to the signed `varDiff.num`. So this is a genuine but conditional
decision bridge, not an unconditional `vCode_runs`. There is **no**
`umOK` analogue: the module has `vbit_eq` only, and no `umSeg1`/`umSeg2`
frame lemmas either (only `vSeg1_preserves`-`vSeg4_preserves` and
`vCode_preserves`). R3 repairs the note's wording.

**Finite semantic spot check (finite computation, not a proof).** In the
same scratch style I executed `vSeg1..vSeg4` by `execBlock` at
`n = 2`, `L = 2`, `v = 5` with all-`A` reads and candidate and
`a = A` (`s = 2`, `q = 4`, `c = 2`): the resulting `rT1` is `1`, equal to
`if varOK ... then 1 else 0`. On the same instance the `(UM)` segments
give `rOKU = 1 = if umOK ... then 1 else 0` (and `rOKV = 1`). This is one
concrete instance only; it is evidence that the instruction sequences
wire the arithmetic as claimed, not a theorem.

## 3. Note, gap map, accounting, verifier (check 3)

**E43 stays OPEN.** The note's status line, Section 0 table (`Runs`
derivation "PARTIAL", cost "NOT PROVED for the stage"), Section 2 and
ledger all say the decision blocks are not refined and that no milestone
is completed. Gap-map entry E43 has `LABEL: OPEN` and the quoted
`STATUS` says "E43 stays OPEN". This review replaces E43's
`AUDIT`/`AUDIT-STATUS` (previously the q9 review) with this note while
keeping the label `OPEN` and the q10 `STATUS`.

**The decision blocks are plainly unrefined.** Note Section 0 ("The `(V)`
and `(UM)` decision blocks have no completed `Runs` derivation in this
packet"), Section 2 ("What remains"), the ledger ("no additional named
stage of `psiOK` is fully refined") and the E43 `STATUS` all state it
without hedging.

**Cost formulas are labelled and arithmetically right.** The note calls
them "instruction-count arithmetic about the defined `Code`, not a
`Runs` cost". I re-derived them independently with `Runs.seq` costing
`1 + a + b` and `block` costing `2k+1`: `vSeg1..vSeg4 = 11, 13, 13, 17`,
`vCode = 57`, `umCode = 1 + 21 + 19 = 41`, `vumBody = 1 + 15 + (1 + 57 + 41)
= 115`, `vumLoop = 4*(1+115)+1 = 465` (four iterations, one per letter,
plus the final test), stage `= 1 + 53 + (1 + 465 + 5) = 525`. A Lean
`#eval` of the actual lists gives `26, 7, 5, 6, 6, 8, 10, 9` instructions,
matching the verifier's constants exactly; the loop count of four follows
from `rA2 = 4` and one decrement per `readStep`, which is again
instruction-count reasoning, not a `Runs` derivation.

**Verifier.** `verify_506_guard_q10.py` (stdlib only, exact integers)
checks [A] the block/sequence cost arithmetic against the instruction
counts, [B] the exponent pattern (`k < 16`, max 14) and the two
cross-product exponent conditions `2a+d < 16`, `c+2b < 16`, [C]
pairwise distinctness of 24 simultaneously used registers, [D]
`525 <= 512(nL)+512`. [A]-[C] are real (if hand-transcribed) arithmetic
about the program; [D] is trivial (`525 <= 1024 <= 512 nL + 512` for
`nL >= 1`) and its loop only covers `nL < 10^6` although the docstring
says every `nL >= 1`. [C] omits the prelude registers `5, 6, 7, 8, 11,
12, 14`, which are in fact distinct from each other and from the listed
ones. Neither point is load-bearing: nothing in the note depends on [D],
and the register check is a sanity aid, not a proof. No repair is made to
the verifier.

## Ledger

- **Question.** Independent review of #506 milestone 3 packet
  `research/506-s50-leanq10-20261215` (`a17de8c5`): does the Lean module
  prove what the note claims for the `(V)`/`(UM)` stage, with E43
  correctly left OPEN?
- **Result.** Yes, after documentation repairs R1-R4, for the part that
  is claimed: `vumFits_of_gate` (word fits under the gate) and
  `readCode_runs` (a genuine 15-step `Runs` of the read block) are
  kernel-checked with standard axioms, and the `(V)` bridge `vbit_eq` is
  a real conditional link to the guard's `varOK`. The `(V)`/`(UM)`
  decision blocks are not refined operationally, there is no `(UM)`
  bridge, and E43 stays OPEN. No milestone is claimed.
- **Epistemic class.** Kernel-checked Lean (both `--wfail` builds clean;
  registered and supporting endpoints standard-axioms only;
  scratch non-vacuity and spot-check instances kernel-checked) plus exact
  finite arithmetic for the instruction counts and cost formulas.
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 2`, `L >= 2`,
  `u >= 3`; the gate `gate L u n = true` for the word fits and the word
  width `width n L`; the input layout of the note Section 1 (letter-pass
  accumulator memory, candidate counts at `rCntG`, prepared invariant
  registers, sequential composition with q9 register results dead).
- **Evidence.** This review; note `lean-506-guard-q10-506.md`;
  `verify_506_guard_q10.py` (`OK`); `verify_506_m2_gap_map.py` (`OK`);
  `paper/test-proof-links.py`, `scripts/check-headlines.py` and
  `scripts/check-research-docs.py` pass.
- **Failed approaches.** None for the packet itself. The only
  friction was documentation: the module docstring and the note's
  register/`(UM)`-bridge wording overstated what is proved, which R1-R3
  repair. The `(V)` bridge's fully expanded `push_cast; ring` route was
  already reported by the packet as exceeding the heartbeat limit; this
  review did not attempt it.
- **Recommended next packet.** Finish `vCode_runs` with the segmented
  bridge style of `vbit_eq` (keep `P`, `M`, `D`, `Rv` as local atoms;
  prove the three cast identities separately), then `umCode_runs` and its
  `(UM)` bridge, the four-iteration loop and the epilogue, and only then
  primitivity, `(Q)` at `16u+64`, `(BND)` at the honest charge and
  assembly; E43 is reconsidered only after a single short-circuit
  `psiOK` program exists.
- **Branch and commit.** `research/506-s50-leanq10chk-20261216`, based on
  `origin/research/506-s50-leanq10-20261215` (`a17de8c5`) merged with
  `origin/optimal-noisy` (`c37b0c70`); this review commit on top.

Overall for merge into `optimal-noisy`: **PASS with repairs**

# Operational word-RAM refinement of the guard's `(V)`/`(UM)` stage: program and word fits (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM2.lean`, PROVED-UNAUDITED, partial stage
refinement** (no independent review of this packet yet). Session 50,
2026-12-15/16, branch `research/506-s50-leanq10-20261215`, based on
`origin/optimal-noisy` (tip `abf97336`, which contains the merged ninth
attempt). Exactly `epsilon = 1/20`; no other noise rate is considered.
No milestone completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime
theorem or general lower bound is claimed, and **E43 remains OPEN**
(Section 2).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q9-506.md](lean-506-guard-q9-506.md) (the
letter pass `letterPass` and the `(U')` stage `uCode` refined operationally,
with `guardLetterUOK_runs` at cost `<= 256 * (n * L) + 64` under the gate)
and [lean-506-guard-q9-review-506.md](lean-506-guard-q9-review-506.md)
(PASS with documentation repair R1; recommended next packet: `(V)`/`(UM)`
over the accumulator memory, then primitivity, `(Q)` at `16u+64`, `(BND)`
at the honest charge, then assembly). The clean operational model and
building blocks are those of `AssemblyP1/CleanRAMMachine.lean` (`Code`,
`Runs`, `Instr`, `Bin`), `AssemblyP1/CleanRAMRegisterFrame.lean`
(`preserves`, `run_frame`) and `AssemblyP1/CleanRAMSparseAccum.lean`
(`regVal`, `at_put_same`, `at_put_other`, `get_of_regVal`).

Companion finite verifier: [verify_506_guard_q10.py](verify_506_guard_q10.py)
(standard library only; exact integer arithmetic; no randomness).

## 0. Result

This packet extends the operational refinement towards the `(V)` and
`(UM)` comparisons of `psiOK`. It gives a fixed
`CleanRAMMachine.Code` for that stage and proves the word-size half of
its refinement; the decision blocks themselves are **not** yet refined.

| Packet item | State in this note |
|---|---|
| `CleanRAMMachine.Code` program for `psiOK` or an explicitly named set of stages, with a `Runs` derivation proving the same accept/reject on every input | **PARTIAL**: fixed `Code` defined for the `(V)`/`(UM)` stage (`vumPre`, `readCode`, `vCode = vSeg1..vSeg4`, `umCode = umSeg1/umSeg2`, `vumBody`, `vumLoop`, `vumCode`); a `Runs` derivation is proved only for the shared read block (`readCode_runs`, cost `15`). The `(V)` and `(UM)` decision blocks have no completed `Runs` derivation in this packet. |
| Cost bound `cost <= C (nL) + overheads` | **NOT PROVED for the stage**. The segment costs are fixed constants (`readCode 15`, `vCode 57`, `umCode 41`, `vumBody 115`, `vumLoop 465`, whole stage `525`); this is instruction-count arithmetic about the defined `Code` (verifier [A]), not a `Runs` cost, because the derivations for `vCode`/`umCode` are not complete. |
| Word sizes | **PROVED under the gate**: `VumFits` bundles every loop invariant, every per-letter intermediate product and both squared-comparison cross products below `2 ^ (width n L)`, and `vumFits_of_gate` proves the bundle from `gate L u n = true`, `L >= 2`, `u >= 3`. |
| E43 | **stays OPEN** (Section 2): no additional named stage of `psiOK` is fully refined. |

New kernel-checked endpoints, registered with `#print axioms` in
`AssemblyP1.lean` (each reports only
`[propext, Classical.choice, Quot.sound]`): `readCode_runs`,
`vumFits_of_gate`. Supporting module-checked (not separately registered)
endpoints include `mulP`, `mulPle`, `addP`, `constP`, `imm_val`,
`load_val`, `bin_add_val`, `bin_mul_val`, `bin_sub_val`, `bin_lt_val`,
`bin_eq_val`, `bit_or`, `or_bit`, `le_bit`, `natAbs_sub_add`,
`int_sq_natAbs`, `vbit_eq`, `vCode_preserves` and the segment frame lemmas
`vSeg1_preserves`-`vSeg4_preserves`.

## 1. The program and its input encoding

`AssemblyP1/Noisy5BLGuardRAM2.lean` works over the same
`CleanRAMMachine` (`Reg = Fin 32`, `State w` with registers, a memory
function and a bit tape; every `Instr` and control dispatch costs 1) and
keeps the shared registers of `AssemblyP1/Noisy5BLGuardRAM` with the same
meaning (`rN = 0`, `rL = 1`, `rOne = 10`, `rA2 = 13`, `rSumBase = 15`,
`rSqBase = 16`). The other indices are not new: the register file is
finite, so this stage reuses q9 register indices with different roles
(`rV = 2` = q9 `rI`, `rU = 3` = `rJ`, `rNL = 4` = `rPtr`, `rDenV = 5` =
`rBase`, `rTauV = 6` = `rCnt`, `rDenV2 = 7` = `rTmp`, `rTauUM = 8` = `rA`,
`rAdr2 = 9` = `rAdr`, `rDenUM = 11` = `rTmp2`, `rDenUM2 = 12` = `rOK`,
`rN2 = 14` = `rAdr2`, `rCntG = 17` = `rLHS`, `rOKV = 18` = `rRHS`,
`rOKU = 19` = `rU`; only `20..31` are unused by q9). This is sound only
for a sequential composition in which the q9 register results are dead
(the q9 outputs later stages need are in memory); no whole-guard assembly
exists yet, so that condition is not checked. Registers used here:

* inputs: `rV = 2` (`v = u+2`), `rU = 3` (`u`, reserved but not read by
  this program), `rCntG = 17` (base of the candidate's four letter
  counts);
* outputs: `rOKV = 18` (`(V)` decision), `rOKU = 19` (`(UM)` decision);
* loop invariants: `r5N = 20`, `r59L = 21`, `rRHSv = 22`, `rRHSu = 23`,
  `rNL = 4`, `rN2 = 14`, `rTauV = 6`, `rDenV = 5`, `rDenV2 = 7`,
  `rTauUM = 8`, `rDenUM = 11`, `rDenUM2 = 12`;
* scratch: `rS = 24`, `rQ = 25`, `rC = 26`, `rP = 27`, `rM = 28`,
  `rD = 29`, `rT1 = 30`, `rT2 = 31`, `rAdr2 = 9`.

The program is a composition of fixed blocks (26 + 7 + 25 + 19
instructions):

* `vumPre` (26 instructions) precomputes `5n`, `59L`, `nL`,
  `9 L^3 v`, `(3600 n^2)^2`, the exact right side
  `rRHSv = 9 L^3 v (3600 n^2)^2`, `256 (u+3)`, `(900 n L)^2`,
  `rRHSu = 256 (u+3) (900 n L)^2`, sets `rOKV = rOKU = 1` and `rA2 = 4`;
* `readCode` (7 instructions) decrements `rA2` and loads
  `s = letterSum r a`, `q = letterSqSum r a`, `c = readCount g a` from
  memory bases `rSumBase`, `rSqBase`, `rCntG`;
* `vCode = vSeg1..vSeg4` (25 instructions) computes
  `P = 3600 n q`, `M = 3600 s^2 + n^2 (112 c + 59 L)`, the 0/1 word
  `le = (P < M) + (P = M)`, `D = (P - M) + (M - P) = |P - M|`,
  `D^2 * 5n`, `sq = (D^2 5n < rRHSv) + (D^2 5n = rRHSv)`, and the
  `(V)` bit `le + sq * (1 - le)` in `rT1`;
* `umCode = umSeg1/umSeg2` (19 instructions) accumulates the `(V)` bit
  into `rOKV`, computes `A = 900 s`, `B = 840 n c + 15 n L`,
  `|A - B|`, `|A - B|^2 * nL`, the `(UM)` bit
  `(|A-B|^2 nL < rRHSu) + (|A-B|^2 nL = rRHSu)`, and accumulates it into
  `rOKU`.

Input layout (initial state `s` at word width `width n L`): the q9 layout
of the letter pass (flat reads at `0`, counters at `n*L`, sums at
`n*L+4`, square sums at `n*L+8`) is assumed to be already in place, i.e.
`AccMem s (n*L+4) (n*L+8) (letterSum r) (letterSqSum r)`; the candidate's
counts are at `rCntG` (`CntMem s cb (fun a => readCount g a)`); and the
invariant registers `rV = u+2`, `rU = u`, `rOne = 1`, `rN = n`,
`rL = L`, `r5N = 5n`, `r59L = 59L`, `rRHSv`, `rRHSu`, `rNL = nL`,
`rOKV = rOKU = 1`, `rA2 = 4` are part of the prepared input (the
preprocessing convention already used by the q9 packet for the zeroed
counter and accumulator regions).

The intended exact decisions are the guard's own integer decisions
`varOK`/`umOK` of `AssemblyP1/Noisy5BLGuardExact`:

* `(V)`: `varDiff.num = P - M`, `varDiff.den = 3600 n^2`,
  `tauVSq.num = 9 L^3 v`, `tauVSq.den = 5 n`; `varOK` is
  `leZero || sqLe`, i.e. `num <= 0` or
  `num^2 * 5n <= 9 L^3 v (3600 n^2)^2`;
* `(UM)`: `umDiff.num = A - B`, `umDiff.den = 900 n L`,
  `tauUMSq.num = 256 (u+3)`, `tauUMSq.den = n L`; `umOK` is `sqLe`,
  i.e. `num^2 * nL <= 256 (u+3) (900 n L)^2`.

The arithmetic bridges between the 0/1 words and these decisions are
proved in the module: `natAbs_sub_add` (`((P:Z) - M).natAbs =
(P-M)+(M-P)`), `int_sq_natAbs` (`z^2 = (z.natAbs)^2`), `le_bit`
(`(x<y)+(x=y) = (x<=y)` as 0/1 words), `or_bit` and `bit_or`
(`x + y*(1-x) = (x = 1 or y = 1)` for 0/1 `x,y`), and `vbit_eq`, which
proves `le + sq*(1-le) = (if varOK ... then 1 else 0)` from the Frac-level
identities. Only this `(V)` bridge is included: there is no `(UM)` analogue
(an `umOK` version of the bit lemma) in the module, consistent with the
absence of a `umCode` `Runs` derivation.

## 2. Runtime

Word fits (PROVED). Under the gate (`gate L u n = true`, `L >= 2`,
`u >= 3`), `gate_facts` gives `W n L >= 35` and `n`, `L`, `u`, `n * L`
below `Pw n L = 2 ^ (W n L)`. The `VumFits` bundle records (or makes
immediately derivable), for every
letter `a`, that every intermediate of the program is bounded by a
`Pw` power with exponent at most `14 < 16`: the letter sums `<= Pw`,
square sums `<= Pw^2`, counts `<= Pw`, `P <= Pw^4`, `M <= Pw^6`,
`D <= Pw^6`, `D^2 <= Pw^12`, `D^2 * 5n <= Pw^14`, `A <= Pw^2`,
`B <= Pw^4`, `|A-B|^2 nL <= Pw^9`, `rRHSv <= Pw^12`, `rRHSu <= Pw^7`,
plus the prelude invariants (`9 L^3 v <= Pw^6`, `(3600n^2)^2 <= Pw^6`
(derived from `hRHSv`), `256(u+3) <= Pw^3`, `(900nL)^2 <= Pw^4`,
`5n, 59L, nL <= Pw^2`). Since
`Pw^k < 2 ^ (16 W) = 2 ^ (width n L)` for `k < 16`
(`pw_pow_lt_width`), each multiplication is one word operation; this is
`vumFits_of_gate` (PROVED, kernel-checked).

What is refined operationally. `readCode_runs` proves, for every flat
input with the stated layout, that `readCode` terminates in exactly 15
steps, loads `letterSum r a`, `letterSqSum r a` and `readCount g a` into
`rS`, `rQ`, `rC`, decrements the letter index, and leaves memory and the
constant-one register unchanged. This is the only new `Runs` derivation.

What remains. The decision blocks `vCode` and `umCode` have no completed
`Runs` derivation in this packet, so the `(V)` and `(UM)` bits are not
proved operationally, and the loop unrolling, the final conversion and
the short-circuit assembly of `psiOK` are not implemented at this level
either. The gate test, primitivity, `(BND)`, `(Q)` and `(S)` remain as in
the q9 note.

E43 stays OPEN: this packet adds the fixed `(V)`/`(UM)` program, the proved word-fit bundle `VumFits` under the gate and a `Runs` derivation for its read block (`readCode_runs`, cost 15), but the `(V)` and `(UM)` decision blocks have no completed `Runs` derivation, so no additional named stage of `psiOK` is fully refined and the whole-guard `O(nL)` runtime is not operationally refined.

## Ledger

- **Question.** Does the guard `Psi_U'` of #506 milestone 3 have an
  operational worst-case `O(nL)` word-RAM runtime in the clean cost
  model (E43), and can the `(V)`/`(UM)` comparison stage be refined
  next?
- **Result.** Partial. The fixed `(V)`/`(UM)` program is defined and its
  word-size obligations are PROVED under the gate (`vumFits_of_gate`:
  every intermediate below `2^(width n L)`, worst exponent 14), and the
  shared read block has a `Runs` derivation (`readCode_runs`, cost 15).
  The `(V)` and `(UM)` decision blocks themselves (and the loop and
  assembly) have no completed `Runs` derivation, so no additional named
  stage of `psiOK` is fully refined; E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for the fits, the read block
  and the arithmetic bridges (`lake build --wfail` clean; registered
  endpoints report only `[propext, Classical.choice, Quot.sound]`), plus
  exact finite arithmetic in the verifier for the instruction counts and
  cost formulas. The cost formulas of the unproved blocks are
  instruction-count arithmetic about the defined `Code`, not `Runs`
  costs.
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 2`, `L >= 2`,
  `u >= 3`; the gate `gate L u n = true` for the word fits and the word
  width `width n L`; the input layout of Section 1 (letter-pass
  accumulator memory, candidate counts at `rCntG`, invariant registers
  prepared).
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM2.lean`;
  `AssemblyP1.lean` registration; [verify_506_guard_q10.py](verify_506_guard_q10.py)
  (`OK`); [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py` (`OK`);
  `python3 scripts/check-research-docs.py` (pass).
- **Failed approaches.** (1) Carrying register values through several
  `let`-bound states at once (`simpa [a4, a3, a2, a1, a0, ...]`): simp
  unfolds only the first `let`, and forcing the full chain by definitional
  equality hits `maxRecDepth`; the working pattern is one step at a time
  (`simpa [a1, Instr.exec, at_put_other]`) or a frame lemma at a segment
  boundary. (2) `by decide` for `preserves r vSeg1`: `Decidable` synthesis
  does not unfold `preserves`, so explicit `*_preserves` lemmas were
  written instead. (3) The final `vCode` bridge (`push_cast; ring` on the
  fully expanded `P`, `M`, `D`, `Rv` terms) exceeded 1.6M heartbeats; the
  segmented bridge with the statistic values kept as atoms is the
  intended repair but its operational part did not complete in this
  session, so it is not included.
- **Recommended next packet.** Finish `vCode_runs` with the bridge style
  of `vbit_eq` (keep `P`, `M`, `D`, `Rv` as local atoms; prove the three
  cast identities separately), then `umCode_runs`, the four-iteration
  loop and the epilogue, and only then primitivity, `(Q)` at `16u+64`,
  `(BND)` at `64(nL)+64L^2+64` and assembly.
- **Branch and commit.** `research/506-s50-leanq10-20261215`, based on
  `origin/optimal-noisy` (`abf97336`).

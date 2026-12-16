# Operational word-RAM refinement of the guard's `(V)`/`(UM)` stage: prelude, epilogue and composition (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM2.lean`, PROVED-AUDITED for the `(V)`/`(UM)`
stage, partial stage refinement** (independent review:
[lean-506-guard-q12-review-506.md](lean-506-guard-q12-review-506.md);
E43 remains OPEN). Session 50,
2026-12-16, branch `research/506-s50-leanq12-20261216`, based on
`origin/research/506-s50-leanq11chk-20261216` (tip `f586ee38`) and merged
with `origin/optimal-noisy`. Exactly `epsilon = 1/20`; no other noise
rate is considered. No milestone completion, `(GUARD)`, Theorem SG/SP,
whole-guard runtime theorem or general lower bound is claimed, and
**E43 remains OPEN** (Section 2).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q11-506.md](lean-506-guard-q11-506.md) (the
`(V)`/`(UM)` decision blocks and the four-letter loop:
`vCode_runs` 57, `umCode_runs` 41, `vumBody_runs` 115, `vumLoop_runs`
465, with the `VumInv` invariant) and its review
[lean-506-guard-q11-review-506.md](lean-506-guard-q11-review-506.md)
(PASS with documentation repairs R1-R2). The clean operational model and
building blocks are those of `AssemblyP1/CleanRAMMachine.lean` (`Code`,
`Runs`, `Instr`, `Bin`), `AssemblyP1/CleanRAMRegisterFrame.lean`
(`preserves`, `run_frame`) and `AssemblyP1/CleanRAMSparseAccum.lean`
(`regVal`, `at_put_same`, `at_put_other`, `get_of_regVal`).

Companion finite verifier: [verify_506_guard_q12.py](verify_506_guard_q12.py)
(standard library only; exact integer arithmetic; small exhaustive
grids; no randomness).

## 0. Result

This packet closes the three remaining pieces of the `(V)`/`(UM)` stage
of `psiOK`: the 26-instruction prelude, the 2-instruction epilogue and
their composition with the four-letter loop. The stage is now a single
`Runs` derivation of the fixed `Code` at cost `525`, with both output
bits equal to the conjunctions `psiOK` uses.

| Packet item | State in this note |
|---|---|
| `CleanRAMMachine.Code` program for `psiOK` or an explicitly named set of stages, with a `Runs` derivation proving the same accept/reject on every input | **PROVED for the `(V)`/`(UM)` stage**: `vumPre_runs` (prelude, 53 steps, establishes `VumInv` from the q10 input layout), `vumEpi_runs` (epilogue, 5 steps) and `vumCode_runs` (the composition, 525 steps, output bits `vConjOK` at `u+2` and `umConjOK` at `u`). The other stages of `psiOK` (primitivity, `(S)`, `(Q)`, `(BND)`, the gate test) and the assembly are **not** refined; the `(U')` stage was refined earlier (`guardLetterUOK_runs`). |
| Cost bound `cost <= C (nL) + overheads` | **PROVED for the stage under the gate**: `vumCode_runs` gives the exact `Runs` cost `525` and `525 <= 256 * (n * L) + 64` for `n >= 1`, `L >= 2`. This is a constant stage cost, not a whole-guard bound. |
| Word sizes | **PROVED under the gate** (q10): `VumFits` bundles every loop invariant, per-letter intermediate and both squared-comparison cross products below `2 ^ (width n L)`, and `vumFits_of_gate` proves the bundle from `gate L u n = true`, `L >= 2`, `u >= 3`. The prelude derivations also use it for every intermediate product. |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only
`[propext, Classical.choice, Quot.sound]`): `vumPre_runs`, `vumEpi_runs`,
`vumCode_runs`. Supporting module-checked (not separately registered)
endpoints: `vumPre_length`, `preState` with `preState_zero`,
`preState_succ`, `preState_fold`, `preState_carry`,
`execBlock_take_drop`, `preserves_of_all`, `decPreservesInstr`,
`regVal_execBlock_of_preserves`, `memSafe`, `mem_execBlock_of_all`,
`vumEpi`.

## 1. The prelude, the epilogue and the composition

Registers are those of the q10/q11 notes. The prelude `vumPre` reads
`rN = n`, `rL = L`, `rV = u+2` and `rOne = 1`, and writes
`rN2, rT1, r5N, r59L, rNL, rTauV, rDenV, rDenV2, rRHSv, rT2, rTauUM,
rDenUM, rDenUM2, rRHSu, rOKV, rOKU, rA2`; it never touches memory
(`memSafe`/`mem_execBlock_of_all`). `preState s k` is the state after the
first `k` instructions, and `preState_succ` exposes instruction `k` as a
single `Instr.exec` step; every value is computed by
`imm_val`/`bin_mul_val`/`bin_add_val` at the exact preceding state.

* `vumPre_runs`: from a state with the q10 input layout
  (`rN = n`, `rL = L`, `rV = u+2`, `rOne = 1`, `rSumBase = n*L+4`,
  `rSqBase = n*L+8`, `rCntG = cb`, `cb+4` within a word,
  `CntMem s cb (readCount g)`, `AccMem s (n*L+4) (n*L+8) (letterSum r)
  (letterSqSum r)`), the prelude is a `Runs` of `block vumPre` at cost
  `53 = 2*26+1`, ending with `rA2 = 4`, `rOKV = 1`, `rOKU = 1`, and
  `VumInv L n u t g r cb`. The invariant registers are
  `r5N = 5n`, `r59L = 59L`, `rNL = nL`,
  `rRHSv = 9 L^3 (u+2) (3600 n^2)^2`,
  `rRHSu = 256 (u+3) (900 n L)^2`; `rN`, `rL`, `rV`, `rOne`, `rSumBase`,
  `rSqBase`, `rCntG` are preserved (`preState_carry` carries a register
  value across a span of instructions none of which writes it).
* `vumEpi_runs`: the epilogue `[.bin .eq rOKV rOKV rOne,
  .bin .eq rOKU rOKU rOne]` is a `Runs` of cost `5 = 2*2+1` and is the
  identity on both accumulators when they are `0/1` and `rOne = 1`; all
  other registers and memory are framed.
* `vumCode_runs`: under `gate L u n = true`, `L >= 2`, `u >= 3` and the
  same input layout, the whole stage `vumCode` is a `Runs` at cost
  `525 = 1 + 53 + (1 + 465 + 5)` (`seq` dispatch + prelude + `seq`
  dispatch + loop + epilogue), and the final registers satisfy
  `rOKV = (if vConjOK hn (u+2) g r then 1 else 0)` and
  `rOKU = (if umConjOK hn hL u g r then 1 else 0)`. These are exactly the
  `(V)` and `(UM)` conjuncts of `psiOK`
  (`Noisy5BLGuardExact.lean:873-879`), and the cost bound
  `525 <= 256 * (n * L) + 64` holds.

## 2. Runtime

What is refined operationally, with exact `Runs` derivations: the entire
`(V)`/`(UM)` stage of `psiOK` (prelude 53, loop 465, epilogue 5,
composition 525). The stage cost is a constant independent of `n` and
`L`; under the gate it is below `256 * (n * L) + 64`.

E43 stays OPEN: this packet completes the prelude, the epilogue and the
composition `vumCode_runs` (525 steps) of the `(V)`/`(UM)` stage, so that
stage is now fully refined, but primitivity, the `(S)` branch, `(Q)`,
`(BND)`, the gate test and the short-circuit assembly of the whole guard
`psiOK` are still not operationally refined, so the whole-guard `O(nL)`
runtime is not proved.

What remains. Primitivity, `(Q)` at `16u+64`, `(BND)` at
`64(nL)+64L^2+64`, the `(S)` branch, the gate test and the short-circuit
assembly of `psiOK`, as in the q9/q10 notes (the `16u+64` and
`64(nL)+64L^2+64` figures are accounting charges, not proved `Runs`
costs). The `(U')` stage is refined by `guardLetterUOK_runs` (cost
`<= 256 * (n * L) + 64`).

## Ledger

- **Question.** Does the guard `Psi_U'` of #506 milestone 3 have an
  operational worst-case `O(nL)` word-RAM runtime in the clean cost
  model (E43), and can the `(V)`/`(UM)` stage be refined end to end?
- **Result.** Partial, one stage complete. The `(V)`/`(UM)` stage is
  refined end to end: `vumPre_runs` (53) establishes `VumInv` from the
  q10 input layout, `vumLoop_runs` (465) computes both conjunction bits,
  `vumEpi_runs` (5) normalises them, and `vumCode_runs` (525) composes
  them with the output bits `vConjOK`/`umConjOK` that `psiOK` uses. The
  remaining stages of `psiOK` and the assembly are not refined, so E43
  stays OPEN. The q11 review of the loop is unchanged; this packet is
  reviewed in
  [lean-506-guard-q12-review-506.md](lean-506-guard-q12-review-506.md).
- **Epistemic class.** Kernel-checked Lean for all three `Runs`
  derivations (`lake build --wfail` clean for the module and for
  `AssemblyP1`; registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`), plus exact finite
  arithmetic in the verifier (instruction counts, cost arithmetic, an
  exact simulation of the prelude on 64 `(n, L, u)` points and the
  epilogue on the four 0/1 pairs). Independently reviewed in
  [lean-506-guard-q12-review-506.md](lean-506-guard-q12-review-506.md)
  (PASS with repairs R1-R4, documentation only).
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 1`, `L >= 2`,
  `u >= 3`; `gate L u n = true` for the word fits; the q10 input layout
  (letter-pass accumulator memory at `n*L+4`/`n*L+8`, candidate counts at
  address `cb`, sums at `rSumBase`/`rSqBase`, `rV = u+2`, `rOne = 1`,
  `cb+4` within a word).
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM2.lean` §13;
  `AssemblyP1.lean` registration; [verify_506_guard_q12.py](verify_506_guard_q12.py)
  (`OK: 1229 checks passed (prelude points: 64)`);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py` (`OK`);
  `python3 scripts/check-research-docs.py` (pass).
- **Failed approaches.** (1) Using a fact at the wrong state index
  (`q16` at `preState s 17` where `preState s 18` was expected) surfaces
  as an opaque `maximum recursion depth`/`whnf` timeout from the
  unifier, not as a type error; carry the fact explicitly with
  `preState_carry`. (2) `preState_carry s hSumB` does not unify at
  `j = 0` because `preState s ?j` does not reduce to `s` for a
  metavariable `?j`; pass `(j := 0)` explicitly. (3) `simpa
  [at_put_other]` cannot discharge a variable inequality `rr ≠ rOKV`;
  use `at_put_other` explicitly with the hypothesis. (4) `nlinarith`
  fails on products such as `1 <= L * L * (u+2)` from `1 <= L`,
  `1 <= u+2`; chain `Nat.mul_le_mul` instead. (5) `decide` cannot prove
  `∀ i ∈ list, preservesInstr r i` (quantification over the infinite
  `Instr`); check the `Bool` `list.all (fun i => decide ...)` instead.
  (6) The `readBit` memory projection does not reduce by `rfl` without
  `cases s.bits`; and `State.put` must be unfolded for the `mem`
  projection.
- **Recommended next packet.** Primitivity (`primOK`) as a fixed `Code`
  with a `Runs` derivation, then `(Q)` at `16u+64` and `(BND)` at
  `64(nL)+64L^2+64`, then the short-circuit assembly with the gate and
  `(U')` and the whole-guard `O(nL)` cost.
- **Branch and commit.** `research/506-s50-leanq12-20261216`, based on
  `origin/research/506-s50-leanq11chk-20261216` (`f586ee38`); Lean
  commit `45d74ec9` (prelude, epilogue, composition).

# Operational word-RAM refinement of the `(S)` branch, part 7: the short-circuit assembly (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM18.lean`; the `(S)` short-circuit assembly**.
Independently reviewed (PASS with repairs R1-R4) in
[lean-506-guard-q29-review-506.md](lean-506-guard-q29-review-506.md).
Session 50, 2026-12-18, branch
`research/506-s50-leanq28-20261218`, based on
`origin/research/506-s50-leanq27-20261218` (tip `1a4f4d70`).
Exactly `epsilon = 1/20`; no other noise rate is considered.  No milestone
completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime theorem or
general lower bound is claimed, and **E43 remains OPEN** (Section 2).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q27-506.md](lean-506-guard-q27-506.md) (the
loop over the window starts, `supLoop_runs` and `supLinOK_runs`) with
[lean-506-guard-q26-506.md](lean-506-guard-q26-506.md) and
[lean-506-guard-q25-506.md](lean-506-guard-q25-506.md) (the support-as-starts
equivalence, `SupIn`/`SupInv`), [lean-506-guard-q24-506.md](lean-506-guard-q24-506.md)
(the per-read window products), [lean-506-guard-q22-506.md](lean-506-guard-q22-506.md)
(`B_w` and `linCmp_runs`), [lean-506-guard-q21-506.md](lean-506-guard-q21-506.md)
(`gateSmallCode_runs` and `umSmallStage_runs`), and the q25 review
[lean-506-guard-q25-review-506.md](lean-506-guard-q25-review-506.md).  The
clean operational model is that of `AssemblyP1/CleanRAMMachine.lean`
(`Code`, `Runs`, `Instr`, `Code.branch`); the exact decisions
`gateSmall`, `umSmallConjOK`, `smallLinOK` and `SconjSmall` are those of
`AssemblyP1/Noisy5BLGuardQ7.lean` and
`AssemblyP1/Noisy5BLGuardExact.lean`, and the word fits those of
`AssemblyP1/Noisy5BLGuardCost.lean`.

Companion finite verifier:
[verify_506_guard_q28.py](verify_506_guard_q28.py) (standard library only;
exact integer arithmetic; no randomness; it parses the Lean programs and
the cost tree of the assembly and pins the full declarations of the
registered endpoints, and rejects a mutation suite).

## 0. Result

`psiOK`'s `(S)` branch is `SconjSmall = gateSmall ∧ UMsmall ∧
smallLinOK`.  The q21 module refined the first two conjuncts separately and
the q27 module refined the third.  This packet composes the three into one
short-circuit `Runs`.

| Packet item | State in this note |
|---|---|
| (1) The `(S)` assembly: branch on the `gateSmall` bit, then run `UMsmall`, then `supLinCode`, short-circuit, as one `Runs` with output bit `SconjSmall` and explicit `O(nL)` cost; discharge the prepared inputs of `supLinOK_runs` | **DONE.** `sConj_runs`: one `Runs sConjCode` of cost at most `L (974 n + 7222) + 669` leaves `regVal t outOK = (if SconjSmall ... then 1 else 0)`.  The assembly computes the window start `sP = 0`, the accumulator cell `5 = 1`, the two letter-table bases, the constant one and the exponent `u - 1`, and stashes and restores the count base (Section 1.3). |
| (2) Short-circuit assembly of every refined stage (`vum`, `prim`, `gate`, `Q`, `BND`, `S`) into one `Runs` for the whole guard with an explicit `O(nL)` bound | **NOT DONE.** |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`): `gateSmall_preserves`,
`gateSmall_memSafe`, `umStage_memSafe`, `umStage_preserves_one`,
`sUMRestore_spec`, `sLinSetup_SupIn`, `sOut_val`, `sUMYes_runs`,
`sConj_runs`.

## 1. What is established

### 1.1 The assembled program

The assembly is the nested short-circuit program

```
sConjCode = (block sStash).seq
  (gateSmallCode.seq
    (.branch gOK
      ((block sUMRestore).seq
        (umStageCode.seq
          (.branch uOKU
            ((block sLinSetup).seq (supLinCode.seq (block sOut)))
            (block [.imm outOK 0]))))
      (block [.imm outOK 0])))
```

with `gOK = Noisy5BLGuardRAM4.rOK` (the gate bit, register `3`),
`uOKU = Noisy5BLGuardRAM2.rOKU` (the letter-mean bit, register `19`),
`outOK = Noisy5BLGuardRAM.rOK` (the output, register `12`),
`umStageCode = (block vumPre).seq vumLoop` (exactly the code of the q21
`umSmallStage_runs`), and the four small blocks of Section 1.3.

Every terminal branch writes `outOK`: the two failure branches with
`.imm outOK 0`, the success branch by loading the linear-test cell `5`.
The program therefore outputs the conjunction bit in every case, not just
on the accepting path.

### 1.2 The three stage bits

* `gateSmallCode_runs` (q21): from `rN = n`, `rL = L`, `rU = u`, the gate
  stage runs in `K1 = 10 * Nat.clog 2 L + 53` steps and leaves
  `regVal t gOK = (if gateSmall L u n then 1 else 0)`; `K1 <= 103` at
  `L <= 17` (`gateSmallCode_cost_le`).
* `umSmallStage_runs` (q21): from the prepared letter tables and register
  inputs, the letter-mean stage runs in `519` steps and leaves
  `regVal t uOKU = (if umSmallConjOK hn hL0 u g rr then 1 else 0)`.
* `supLinOK_runs` (q27): from `SupIn`, `sP = 0` and cell `5 = 1`, the
  entry test and the loop run in `K3 <= L (974 n + 7222) + 5` steps and
  leave `memVal t 5 = (if smallLinOK hn hL0 hL2 u g rr then 1 else 0)` and
  `SupIn t`.

### 1.3 Re-establishing the prepared inputs

The gate stage clobbers register inputs of the letter-mean stage:
`gateSmallCode` writes `rD = 10 = uOne`, `rCond = 15 = uSumBase`,
`rT = 16 = uSqBase`, `rB1 = 17 = uCntG`, `rB3 = 19 = uOKU = sP`, but it
preserves `0 = uN`, `1 = uL`, `2 = uV = rU` and `7 = rThree`
(`gateSmall_preserves`).  The assembly therefore

1. stashes `uCntG` in register `7` before the gate (`sStash`), because the
   count-table base `cb` is a run-time value and cannot be an immediate;
2. after the gate runs `sUMRestore`, which restores `uCntG` from `7`,
   recomputes `uSumBase = n * L + 4` and `uSqBase = n * L + 8` from
   `uN = n` and `uL = L`, sets `uOne = 1`, and computes `uV = u - 1`
   (`sUMRestore_spec`; the fits are `nL_add_four_lt_width` and
   `nL_add_eight_lt_width`);
3. before the linear test runs `sLinSetup`, which sets `sP = 0` and stores
   `1` into cell `5` (`sLinSetup_P`, `sLinSetup_mem5`), and `sOut`, which
   loads cell `5` into `outOK` (`sOut_val`).

`sLinSetup_SupIn` shows that the setup preserves `SupIn`: it writes the
window register, the constant `2` and address scratch `18`, and changes the
memory only at address `5`, which is disjoint from the flat read and genome
regions (`rb, gb >= 8`) and from the scratch cells `0..4`.

The letter-mean stage stores nothing (`umStage_memSafe`), so it preserves
the whole memory, hence `SupIn`'s memory fields, the count table and the
letter accumulators; it preserves the read-length register `1`
(`umStage_preserves_one`), so `SupIn`'s `hL` is re-established as well.

**Prepared inputs that remain.**  The assembly takes as prepared exactly
the inputs of the enclosing guard's data layout and of the two earlier
stage boundaries: the flat read region (`ReadsFlat`) and genome region
(`GenomeFlat`); the scratch cells `0..4` holding `n`, `u`, `B2`, `rb` and
`gb` with `B2 = 2 * 56^(L-1)`; the register `sL = L`; `regVal st uN = n`,
`regVal st uV = u` and `regVal st uCntG = cb`; the count table
`CntMem st cb` and the letter sums `AccMem st (n*L+4) (n*L+8)`; the width
conditions `hGenW`, `hReadW`, `cb + 4 <= 2^width`; and `VumFits`.
It computes none of them.  In particular the previous packet's prepared
cell `5` and window start are **no longer assumed**: both are written by
the assembly.

### 1.4 The output bit

The two failure branches leave `outOK = 0`, and the success branch leaves
the `smallLinOK` bit.  Since `smallConjOK = gateSmall && umSmallConjOK &&
smallLinOK`, the conjunction bit equals `(if smallConjOK ... then 1 else
0)`, and `smallConjOK_iff` converts it to `(if SconjSmall ... then 1 else
0)`.

## 2. Runtime

What is refined operationally, with exact `Runs` derivations:

| Piece | Cost |
|---|---|
| stash `sStash` (1 instruction) | `3` |
| gate stage | `K1 <= 103` |
| restore `sUMRestore` (8 instructions) | `17` |
| letter-mean stage | `519` |
| setup `sLinSetup` (4 instructions) | `9` |
| linear test | `K3 <= L (974 n + 7222) + 5` |
| output `sOut` (2 instructions) | `5` |
| one failed branch `[.imm outOK 0]` | `3` |
| `sUMYes`, worst case | `555 + K3 <= L (974 n + 7222) + 560` |
| `sConjCode`, worst case | `6 + K1 + (555 + K3) <= L (974 n + 7222) + 669` |

so the assembly is `O(nL)` at `L <= 17` with the explicit constants above.

STATUS: <<E43 stays OPEN: this packet assembles the (S) branch - sConj_runs runs the gate, then (short-circuit) the letter-mean stage, then (short-circuit) the linear loop as one Runs of cost at most L (974 n + 7222) + 669, with output bit SconjSmall, and re-establishes the window start, the accumulator cell 5, the count base, the two letter-table bases, the constant one and the exponent u-1 itself - but the whole-guard assembly of every refined stage, and the whole-guard O(nL) runtime, are not proved. The assembly takes the flat read and genome regions, the scratch constants 0..4, B2, sL, the count table, the letter accumulators and the width conditions as prepared inputs; it computes none of them.>>

## 3. What the verifier checks

[verify_506_guard_q28.py](verify_506_guard_q28.py) parses the module and
checks with exact integer arithmetic:

* the exact instruction lists of `sStash`, `sUMRestore`, `sLinSetup` and
  `sOut` as opcode/operand tuples;
* the exact right-hand sides of the `Code` definitions `umStageCode`,
  `sLinBranch`, `sUMBranch`, `sUMYes` and `sConjCode` (full normalised
  text, not a substring);
* the full declarations (binders and type) of the sixteen theorems
  `nL_add_four_lt_width`, `nL_add_eight_lt_width`, `sUMRestore_spec`,
  `sLinSetup_mem5`, `sLinSetup_SupIn`, `sOut_val`, `sUMYes_runs`,
  `sConj_runs`, `gateSmall_preserves`, `gateSmall_memSafe`,
  `umStage_memSafe`, `umStage_preserves_one`, `sLinSetup_P`, `sStash_save`,
  `nL_lt_width` and `sLinSetup_mem_at`, and of the register aliases `gOK`,
  `outOK` and `rSave`, compared verbatim after whitespace normalisation;
* the cost tree: it parses the code definitions of the assembly and
  evaluates the exact `Runs` cost of `sConjCode` from the stage costs
  (`gateSmallCode = 103`, `umStageCode = 519`,
  `supLinCode = L (974 n + 7222) + 5`), checking that the worst case is
  exactly `L (974 n + 7222) + 669` for every `1 <= L <= 17` and
  `1 <= n <= 64`;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` occurs in the module;
* the exact ordered list of `#print axioms
  AssemblyP1.Noisy5BLGuardRAM18.*` registrations in `AssemblyP1.lean`;
* a mutation suite (instruction, code, statement-level, cost,
  registration and forbidden-token mutations) is rejected.

It checks no proof term; those are checked by `lake build`.

## Ledger

- **Question.** Can the three refined `(S)` conjuncts - `gateSmall`,
  `UMsmall` and `smallLinOK` - be composed into one short-circuit `Runs`
  with an explicit `O(nL)` cost, output bit `SconjSmall`, and the linear
  test's prepared inputs re-established by the assembly itself, thus
  closing packet item (1) of E43?
- **Result.** Yes: `sUMYes_runs` runs the restore block, the letter-mean
  stage and (short-circuited) the linear test with output bit
  `umSmallConjOK && smallLinOK` in at most `L (974 n + 7222) + 560` steps,
  and `sConj_runs` branches on the gate bit and assembles the whole
  `(S)` branch, with output bit `SconjSmall`, in at most
  `L (974 n + 7222) + 669` steps.  The assembly computes the window start,
  the accumulator cell `5`, the two letter-table bases, the constant one
  and the exponent `u - 1`, and stashes and restores the count base.  The whole-guard assembly is
  not done, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  the module and for `AssemblyP1`; the registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`), plus a structural,
  statement-level, cost-tree and mutation check of the parsed programs and
  declarations in the verifier.  No independent review yet.
- **Assumptions.** Exactly `epsilon = 1/20` (the stages are combinatorial
  and do not use the noise rate); `n >= 1`, `2 <= L <= 17`; word width
  `width n L`; `gate L u n = true`; `6 <= u`; the read and genome regions
  are flat and the addresses fit (`rb + n L + L < 2^width`,
  `gb + L <= 2^width`); `B2 = 2 * 56^(L-1)`; the scratch cells `0..4` hold
  `n`, `u`, `B2`, `rb`, `gb`; `sL = L`; `uN = n`, `uV = u`, `uCntG = cb`
  with `cb + 4 <= 2^width`; the count table and letter accumulators at
  `cb` and `nL+4`, `nL+8`; `VumFits n L u rr g`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM18.lean`; the nine
  `#print axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q28.py](verify_506_guard_q28.py) (OK, 3896 checks,
  25 mutations rejected); [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) The gate clobbers the letter-mean register
  inputs `10`, `15`, `16`, `17` and `19`, so running the mean stage right
  after the gate with the caller's registers does not typecheck; the
  count-table base is a run-time value and cannot be restored by an
  immediate, hence the register stash.  (2) The gate's output register is
  `Noisy5BLGuardRAM4.rOK = 3`, not the `(S)` output `12`, and `12` is
  itself clobbered by the gate (`rF`), so every failure branch must write
  the output register explicitly.  (3) `regVal t r` is definitionally
  `(t.get r).val`; `rw` does not unfold it in a target that displays the
  projection, so the branch conditions are stated as `(t.get r).val` facts.
- **Recommended next packet.** The whole-guard short-circuit assembly:
  compose `vum`, `prim`, `gate`, `Q`, `BND` and `S` with `Code.branch`,
  keeping every stage's prepared inputs explicit, and state the E43
  theorem with its total `O(nL)` bound.
- **Branch and commit.** `research/506-s50-leanq28-20261218`, based on
  `origin/research/506-s50-leanq27-20261218` (`1a4f4d70`).  The Lean
  commit carries the module and the registrations; the commit carrying
  this note, the verifier and the E43 update follows at push time.

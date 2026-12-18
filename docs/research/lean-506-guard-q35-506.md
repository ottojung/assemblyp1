# Operational word-RAM refinement of the whole guard assembly, part 9: the `(S)` branch memory footprint (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM28.lean`; the `(S)` branch now has a proved
memory and register footprint**.  Independently reviewed in
[lean-506-guard-q35-review-506.md](lean-506-guard-q35-review-506.md)
(PASS with repairs R1-R6).  Session 50, 2026-12-18, branch
`research/506-s50-leanq35-20261218`, based on `origin/optimal-noisy` (tip
`9955bdd8` at the time of writing; `origin/optimal-noisy` has since advanced
to `9e35e05b`, merged into the branch in `e368b456`).  Exactly `epsilon = 1/20`; no other
noise rate is considered.  No milestone completion, `(GUARD)`, Theorem
SG/SP, whole-guard runtime theorem or general lower bound is claimed, and
**E43 remains OPEN** (Section 7).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: the q34 review
[lean-506-guard-q34-review-506.md](lean-506-guard-q34-review-506.md) (item
10: `sConj_runs` returns no memory footprint) and note
[lean-506-guard-q34-506.md](lean-506-guard-q34-506.md),
[lean-506-guard-q33-506.md](lean-506-guard-q33-506.md),
[lean-506-guard-q32-506.md](lean-506-guard-q32-506.md),
[lean-506-guard-q31-506.md](lean-506-guard-q31-506.md) and
[lean-506-guard-q17-506.md](lean-506-guard-q17-506.md).  The clean
operational model is that of `AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier:
[verify_506_guard_q35.py](verify_506_guard_q35.py) (standard library only;
exact integer arithmetic; no randomness; it parses the declarations rather
than matching by substring, and rejects a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Assemble the small-`L` branch (`L <= 17`) so that it is one `Runs` whose output is exactly `psiOK` | **PARTIAL: the footprint prerequisite is DONE.** `Noisy5BLGuardRAM28.sBranch_mem_frame` proves that the `(S)` branch stores only to the scratch cells `1` and `5`, so it preserves `SB + 16`, cell `0` and every cell `>= 6` (`sBranch_memVal_SB16`, `sBranch_memVal_zero`, `sBranch_memVal_of_six`); `Runs.get_frame` gives the register footprint (`sBranch_get_one`: register `1` is preserved, `sBranch_dests_zero`: register `0` is written); `sBranch_CntMem`, `sBranch_AccMem`, `sBranch_GMem`, `sBranch_ReadsFlat`, `sBranch_GenomeFlat` transfer the prepared memory predicates across it.  The small branch itself is **not** assembled: no `Runs` whose output is `psiOK` on `L <= 17` is proved here. |
| (2) Re-parameterise `GuardIn20` to a width-dependent `SB` and inhabit it | **NOT DONE** (q34 proved the arithmetic core `SBw`, `SBw_ne_acc`, `exists_scratchBelowLayoutW`; the bundle is unchanged and no state is constructed). |
| (3) Build the derived tables inside the guard in `O(nL)` | **NOT DONE.** They remain prepared inputs. |
| (4) The exact E43 theorem with an explicit `C` | **NOT DONE.** E43 remains OPEN (Section 7). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`):
`Noisy5BLGuardRAM28.scanBlock_frame`,
`Noisy5BLGuardRAM28.Runs.mem_frame`,
`Noisy5BLGuardRAM28.sBranchCode_writesOnly`,
`Noisy5BLGuardRAM28.sBranch_mem_frame`,
`Noisy5BLGuardRAM28.sBranch_memVal_SB16`,
`Noisy5BLGuardRAM28.sBranch_memVal_zero`,
`Noisy5BLGuardRAM28.sBranch_memVal_of_six`,
`Noisy5BLGuardRAM28.encode_val`,
`Noisy5BLGuardRAM28.read_index_lt`,
`Noisy5BLGuardRAM28.Runs.get_frame`,
`Noisy5BLGuardRAM28.sBranch_get_one`,
`Noisy5BLGuardRAM28.sBranch_dests_zero`,
`Noisy5BLGuardRAM28.sBranch_preserved_regs`,
`Noisy5BLGuardRAM28.sBranch_mem_addr`,
`Noisy5BLGuardRAM28.sBranch_CntMem`,
`Noisy5BLGuardRAM28.sBranch_AccMem`,
`Noisy5BLGuardRAM28.sBranch_GMem`,
`Noisy5BLGuardRAM28.sBranch_ReadsFlat`,
`Noisy5BLGuardRAM28.sBranch_GenomeFlat`.

## 1. What is established

### 1.1 Why a footprint

The q34 review (item 10, R4) recorded the exact obstruction to ordering the
small branch: `sConj_runs` returns the `(S)` bit but no memory equation, so
no later stage can be run after the `(S)` chain without re-proving the
memory it reads.  The `(S)` subtree stores in exactly three places -
`bumpU` writes the exponent cell `1`, `sLinSetup` writes the accumulator
cell `5`, and `accBlock` (inside the support loop) writes cell `5` again -
so the true footprint is the two-cell set `{1, 5}`.

### 1.2 The scan

`scanBlock A kn is` walks an instruction list carrying `kn : Reg →
Option ℕ`, the registers whose value is a known constant.  An `imm d k`
records `k` at `d`; a `mov d src` copies the record of `src`; every other
register write forgets `d`; `readBit d ok` forgets both.  A `store a _` is
accepted only when `kn a = some v` with `v ∈ A`.
`codeScan A kn c` threads the result through `.seq`, requires both arms of
a `.branch` (then forgets everything, since the arms disagree), and
requires the body of a `.loop` **from the empty environment** (a loop body
may run many times, so it must be safe with no knowledge of the incoming
registers) and forgets everything after it.  `writesOnly A c` is
`(codeScan A (fun _ => none) c).isSome`, and `CodeWritesOnly A c` is
`writesOnly A c = true`.

### 1.3 Soundness

`scanBlock_frame` proves, by induction over the instruction list, that if
`scanBlock A kn is = some kn'`, the registers match `kn` on the values in `A`
(`kn r = some v → v ∈ A → regVal s r = v`) and `hA : ∀ v ∈ A, v < 2 ^ w`,
then `kn'` matches the executed block and every cell outside `A` is
unchanged.  The register
invariant is restricted to the values that matter,
`kn r = some v → v ∈ A → regVal s r = v`, with `hA : ∀ v ∈ A, v < 2 ^ w`:
this is what keeps huge immediates (the scratch address `SB = 2 ^ 100`
appears as an `imm` in `bumpU`) out of the arithmetic - a literal is only
required to fit when it is a store address in `A`, and `{1, 5}` are small.
`Runs.mem_frame` lifts this to `Runs c s t k` for a `Code` satisfying
`CodeWritesOnly`, by induction over the `Runs` derivation (the loop case
re-uses the body footprint at every iteration).

### 1.4 The instantiation

`sBranchCode = bumpU; sConjCode` (with `sConjCode` the short-circuit
`(S)` assembly) satisfies `CodeWritesOnly {1, 5} sBranchCode`, decided by
evaluating the scan on the concrete code.  Consequently
`sBranch_mem_frame`: a run of the `(S)` branch preserves every natural
address `a < 2 ^ width n L` with `a ∉ {1, 5}`.  The named consequences are
`SB + 16` (the length cell, `SB_add_lt_width 16`), `0` (the read-count
cell), and every `a >= 6` (`sBranch_memVal_of_six`).

### 1.5 Registers

`instrDests`/`codeDests` collect the written registers, and
`Runs.get_frame` shows that a register not in `codeDests c` is untouched by
a run of `c`.  For the `(S)` branch, register `1` (the read length) is
preserved (`sBranch_get_one`) while register `0` (the read count) is in the
destination set (`sBranch_dests_zero`), and `sBranch_preserved_regs` proves
that `1` is the *only* register outside `codeDests sBranchCode`: every other
register has a write somewhere in the tree, so the uniform destination
analysis certifies no other register as preserved on every run.

### 1.6 Memory transfers

`encode_val` (`encode w x.val = x` for a word `x`) and `sBranch_mem_addr`
(`t.mem (encode a) = s.mem (encode a)` for `a < 2 ^ width n L`,
`a ∉ {1, 5}`) give the predicate-level transfers across a run of the `(S)`
branch: `CntMem` (`sBranch_CntMem`), `AccMem` (`sBranch_AccMem`), `GMem`
(`sBranch_GMem`), `ReadsFlat` (`sBranch_ReadsFlat`, using
`read_index_lt`) and `GenomeFlat` (`sBranch_GenomeFlat`).  Each takes the
obvious lower bound (`6 <= base`) and word bound on the addresses.

## 2. Runtime

No program is added and no cost changes: the module constructs no new
`Runs` derivation (the two `Runs` theorems frame an existing one) and
introduces no `Code`.  The `decide` proofs evaluate finite scans (hundreds
of instructions) at elaboration time; they are verification cost, not a
runtime claim.

## 3. What the verifier checks

[verify_506_guard_q35.py](verify_506_guard_q35.py) parses the sources and
checks, with exact integer arithmetic:

* the exact declarations (binders and type) of `scanBlock`, `codeScan`,
  `writesOnly`, `CodeWritesOnly`, `scanBlock_frame`, `Runs.mem_frame`,
  `sBranchCode_writesOnly`, `sBranch_mem_frame`,
  `sBranch_memVal_of_six`, `Runs.get_frame` and the transfer lemmas,
  compared after whitespace normalisation - whole statements, not
  substrings;
* that the scan's store rule only accepts a known address in `A`, that the
  branch rule checks both arms, and that the loop rule scans the body from
  the empty environment;
* the exact definitions of the footprint's subject, `bumpU` and
  `sBranchCode`, in `RAM22`, so that a redefined (vacuous) branch is
  rejected;
* that `sBranchCode_writesOnly` names the set `{1, 5}` and the `(S)`
  branch, and that the transfer lemmas all conclude with the same predicate
  they assume;
* the exact ordered list of the `RAM28` `#print axioms` registrations in
  `AssemblyP1.lean`;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in `RAM28`;
* a mutation suite (statement-level, set-level, program and registration
  mutations) is rejected.

It checks no proof term; those are checked by `lake build --wfail`.

## 4. Relation to the small-`L` assembly

On `L <= 17`, `psiOK_small_iff` says `psiOK = gate && primOK && vConjOK
(u+2) && uOK && SconjSmall (u+34)`.  With the footprint, the recommended
order from the q34 note can now be made concrete:

1. run the gate, then `(V)`, then primitivity, then `(U')`, each guarded
   by a nested branch on its bit with a failure leaf clearing `outOK`;
2. run `bumpU; sConjCode` last: the nested branches already ensure the four
   earlier bits, so the final output is exactly the `(S)` bit when every
   branch succeeded;
3. before the `(S)` chain, restore registers `0`, `2` and `17` (the read
   count, the exponent and the count-table base) from the preserved cells
   `0`, `1` and `SB + 0`, and register `1` is preserved throughout
   (`sBranch_get_one`).

The `(S)`-last order is the one the uniform destination analysis supports:
`sBranch_preserved_regs` shows that `1` is the only register outside
`codeDests sBranchCode`, so a stash of four earlier decision bits would need
a per-path case analysis that this analysis does not provide.

The primitivity failure array `[gBase + L, gBase + 2L)` is written after
the `(S)` chain in this order, so it can no longer disturb it; what remains
are the separations from `(U')`'s scratch cells `SB + 3`, `SB + 4`,
`SB + 7` (`gBase + 2L <= SB` suffices) and from cell `5`
(`6 <= gBase + L`).  What is still missing is the nested `Runs` proof with
all hypothesis transfers (the transfers in Section 1.6 are its memory
part, the `GuardIn`/`GuardIn20`/`SupIn` fields are the rest) and the
restore blocks.  This note does not claim that assembly.

## 5. Prepared inputs

As in q31/q33/q34: the branch takes from `GuardIn20` the flat read and
genome regions (allowed by E43), the count table, the letter accumulators,
the `(Q)` table and the derived scratch constants.  It builds none of them,
and `hB2def` (`B2 = 2 * 56 ^ (L - 1)`) is an extra hypothesis, as in q28.

## 6. Layout

Unchanged from q34: the fixed `SB = 2 ^ 100` is still a `GuardIn20` input,
the width-dependent `SBw n L = Pw n L ^ 2` is proven arithmetic
(`SBw_ne_acc`, `exists_scratchBelowLayoutW`) but the bundle is not
re-parameterised and no state is constructed.  The footprint of this note
is independent of the layout direction.

## 7. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model.  This packet proves the `(S)` branch's memory and
register footprint and its memory transfers, which removes the q34 item-10
obstruction to ordering the small branch; it does not assemble the small
branch, does not construct an inhabited guard layout and does not build the
derived tables.  E43 stays OPEN.

STATUS: <<E43 stays OPEN: this packet proves the (S) branch memory footprint (sBranch_mem_frame: it stores only to the scratch cells 1 and 5, so SB+16, cell 0 and every cell >= 6 survive), its register footprint (Runs.get_frame, sBranch_get_one, sBranch_dests_zero) and the memory transfers CntMem/AccMem/GMem/ReadsFlat/GenomeFlat across it, but the small-L branch is not assembled into one Runs outputting psiOK, and the inhabited guard layout and the derived tables are not done, so this is not the E43 theorem.>>

## Status

- **Done.** The `(S)` branch footprint: `sBranchCode_writesOnly` and
  `sBranch_mem_frame` (cells `1` and `5` only), the register footprint
  `Runs.get_frame`, and the memory transfers.  `lake build --wfail` is
  clean for `RAM28` and for `AssemblyP1`; the nineteen registered endpoints
  report only subsets of `[propext, Classical.choice, Quot.sound]`.
- **Not done.** The small-`L` branch assembly (Section 4), the inhabited
  width-dependent guard bundle, the derived tables and the exact E43
  theorem with an explicit `C`.
- **Exact next step.** Finish the small branch in the order of Section 4:
  the restore blocks, then the four nested guarded stages, with the final
  load from cell `5`.

## Ledger

- **Question.** Can the `(S)` chain's memory and register footprint be
  proved in the clean word-RAM model, so that later stages can be run after
  it without re-proving the memory they read?
- **Result.** Yes for the footprint and the transfers: the `(S)` branch
  stores only to cells `1` and `5` (`sBranch_mem_frame`), preserves
  register `1` and writes register `0` (`sBranch_get_one`,
  `sBranch_dests_zero`), with `1` the only preserved register
  (`sBranch_preserved_regs`), and the prepared predicates `CntMem`, `AccMem`,
  `GMem`, `ReadsFlat`, `GenomeFlat` transfer across it.  The small-`L`
  branch itself is not assembled.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  `Noisy5BLGuardRAM28` and for `AssemblyP1`; the nineteen registered
  endpoints report only subsets of
  `[propext, Classical.choice, Quot.sound]`), plus a structural,
  statement-level and mutation check of the parsed declarations in the
  verifier.  Independently reviewed in
  [lean-506-guard-q35-review-506.md](lean-506-guard-q35-review-506.md)
  (PASS with repairs R1-R6).
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 1`, `2 <= L`;
  `hA : ∀ v ∈ A, v < 2 ^ w` for the footprint set (`A = {1, 5}` at
  `w = width n L`), and the stated address bounds for the transfers.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM28.lean`; the nineteen
  `#print axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q35.py](verify_506_guard_q35.py);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) Scanning each `prim` separately from the
  empty environment: a `block` is a `seq` of one-instruction prims, so the
  `imm` before a store is not visible across the prim boundary and even
  `bumpU` was rejected; fixed by threading the known map through `seq`.
  (b) A `Prop`-valued `CodeWritesOnly`: `decide` cannot synthesise
  `Decidable` for the recursive proposition, so the predicate is
  `Bool`-valued.  (c) Tracking known values as words `Word w` with `A :
  Finset (Word w)`: membership `encode w 5 ∈ {encode w 1, encode w 5}`
  does not reduce for symbolic `w`, so the scan tracks `ℕ` values and the
  register invariant is restricted to `A` with `hA`.
- **Recommended next packet.** Finish the small branch in the order of
  Section 4 (restore blocks, four nested guarded stages, final load from
  cell `5`), then re-parameterise the guard bundle to `SBw n L` and
  construct an inhabited state.
- **Branch and commit.** `research/506-s50-leanq35-20261218`, based on
  `origin/optimal-noisy` (`9955bdd8` at the time of writing; the branch
  merged the later `9e35e05b` in `e368b456`).  Lean commits: `4a60ccad`
  (the footprint metatheorem and its `(S)` instantiation) and `06064837`
  (register destinations and the memory transfers).

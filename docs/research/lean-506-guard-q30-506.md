# Operational word-RAM refinement of the whole guard assembly, part 2: the `(BND)` chain (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean modules
`AssemblyP1/Noisy5BLGuardRAM20.lean` and
`AssemblyP1/Noisy5BLGuardRAM21.lean`; the `(BND)` chain of the whole-guard
short-circuit assembly**.  Not yet independently reviewed.  Session 50,
2026-12-18, branch `research/506-s50-leanq30-20261218`, based on
`origin/research/506-s50-leanq29-20261218` (tip `2f5afe73`).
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

Predecessors: [lean-506-guard-q29-506.md](lean-506-guard-q29-506.md) (the
first whole-guard assembly, `guardMid_runs`) with
[lean-506-guard-q28-506.md](lean-506-guard-q28-506.md) (the `(S)`
assembly), [lean-506-guard-q20-506.md](lean-506-guard-q20-506.md) (the
`(BND)` stage, `bndStage_runs`), [lean-506-guard-q16-506.md](lean-506-guard-q16-506.md)
(the `(Q)` stage), [lean-506-guard-q12-506.md](lean-506-guard-q12-506.md)
(the `(V)`/`(UM)` stage), [lean-506-guard-q14-506.md](lean-506-guard-q14-506.md)
(the gate), [lean-506-guard-q13-506.md](lean-506-guard-q13-506.md) (the
primitivity stage) and [lean-506-guard-q9-506.md](lean-506-guard-q9-506.md)
(the letter pass and `(U')`).  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`,
`Code.branch`); the exact decisions are those of
`AssemblyP1/Noisy5BLGuardPsi.lean`, `AssemblyP1/Noisy5BLGuardQ7.lean` and
`AssemblyP1/Noisy5BLGuardExact.lean`, and the word fits those of
`AssemblyP1/Noisy5BLGuardCost.lean`.

Companion finite verifier:
[verify_506_guard_q30.py](verify_506_guard_q30.py) (standard library only;
exact integer arithmetic; no randomness; it parses the module's instruction
lists, the `Code` definitions and the registered declarations, and rejects a
mutation suite).

## 0. Result

The q29 packet chained the gate, `(Q)`, `(V)`, `(UM)` and primitivity into
`guardMid_runs`.  This packet adds the `(BND)` stage to a whole-guard chain:

| Packet item | State in this note |
|---|---|
| (1) Add `(BND)` to the chain with a memory-frame lemma for its driver, then the `(S)` chain for `L <= 17` and the `L`-conditional guard code, giving one `Runs` whose output bit equals `psiOK` with an explicit `O(nL)` polynomial | **PARTIAL.**  The driver frame (`drvLoop_frame`), the framed `(BND)` stage (`bndStage_runs_frame`), the `GuardIn` transfer across the table build (`GuardIn.of_frame`), the reload and the `(BND)` bit test are done, and `bndGuard_runs`: one `Runs bndGuardCode` of cost at most `7000 * (nL + 1)` leaves `allOK = midOK && bndConjOK` in `outOK`.  The `(S)` chain and the `L`-conditional guard code are **NOT** assembled; `allOK` is not `psiOK` (`(S)`, `(U')` and the `L`-conditionals are missing). |
| (2) Build the derived tables inside the guard with their own `O(nL)` cost, or state exactly which remain prepared and why E43 allows them | **PARTIAL.**  The count table, the letter accumulators, the `(Q)` table and the derived scratch constants are still prepared inputs of `GuardIn20`; the E43 statement does **not** allow them, so this remains a gap (Section 1.4). |
| (3) The exact E43 theorem | **NOT DONE.**  E43 remains OPEN (Section 2). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`): `Runs.det`,
`bndSetup20_spec`, `drvLoop_frame`, `bndStage_runs_frame`,
`GuardIn.of_frame`, `GuardIn.of_mem_eq`, `bndEqTest_runs`, `bndEqTest_val`,
`guardLd_spec`, `tail_runs`, `bndGuard_runs`.

## 1. What is established

### 1.1 The `(BND)` stage inputs

`bndStage_runs` (q20) needs fifteen register inputs (`rN = n`, `rL = L`,
`rOne = 1`, `rZero = 0`, `rC0 = 3481 L`, `rL59 = 59 L`, `rBase = base`,
`rRb = rb`, `rGb = gb`, `rAi = bT L u`, `rBi = bDen n L`, `rTwo = u`,
`rS = 0`, `rOut = base`, `rRem = GB L`) plus the layout
`base + 2 GB <= rb`, `rb + nL <= gb`, address fits, `ReadsFlat` and
`GenomeFlat`.  `bndSetup20` loads every one of them from the fixed scratch
layout (`bndLd`, fifteen cells, then `.mov rBi 7` because `rBi = 30` is the
address scratch `rLdTmp`), and `bndSetup20_spec` proves the whole bundle
`BndRegs` and that the memory is untouched.  The derived setup values
(`3481 L`, `59 L`, `bT L u`, `bDen n L`, `GB L`) are loaded from the high
scratch cells `SB + 8 .. SB + 15`; they are prepared, not computed.

### 1.2 The driver writes only its own region

`drvLoop` stores exactly the two table words at `base + 2j` and
`base + 2j + 1` for `j < GB L` (`storeAdv_runs`'s `hOther`).  The new
induction `drvLoop_frame` re-runs the coordinate induction of
`drvLoop_runs` with a frame conjunct: from `DrvInv` at `i` it runs
`(42 n + 28 L + 66) (GB - i) + 1` steps, leaves the full table invariant,
and no cell outside `[base, base + 2 GB)` changes.  The one-coordinate step
`drvStepFrame` uses `Runs.det` (the `Runs` relation is deterministic) to
identify the state of q20's `drvStep` with the explicit `execBlock` chain,
so the write facts of `storeAdv_runs` apply to it.  Composing with the
store-free `bndSetup` and `bndLoop` gives `bndStage_runs_frame`: the same
cost `(42 n + 28 L + 114) GB + 25` and the same `(BND)` bit iff, plus the
frame.

### 1.3 The assembly

```
tailCode = (block bndEqTest).seq
  (.branch 7 guardMidCode (block [.imm outOK 0]))
bndGuardCode = (block bndSetup20).seq
  (bndStage.seq ((block (ldList guardLd)).seq tailCode))
guardLd = [(0, cellN), (1, SB + 16)]
bndEqTest = [.imm 7 1, .bin .eq 7 wOK 7]
```

* `bndEqTest_val`: register `7` becomes `1` exactly when `wOK = 1`, so the
  branch `7` succeeds exactly when `bndConjOK` holds (`bndStage_runs_frame`'s
  iff).
* `guardLd_spec`: the reload re-establishes the two register values `0 = n`
  and `1 = L` that the q29 bundle `GuardIn` needs at its start, without
  touching memory.
* `GuardIn.of_frame` transfers the whole q29 bundle across the table build:
  every region it mentions is outside `[base, base + 2 GB)` (the
  disjointness fields of `GuardIn20`).
* `tail_runs` composes the equality test, the branch and `guardMid_runs`
  (`K <= 4006 (nL + 1)`), and `bndGuard_runs` composes the table build with
  the tail (`K <= 7000 (nL + 1)`) with output `allOK`.

### 1.4 Prepared inputs

`GuardIn20` extends `GuardIn` with the `(BND)` table base and setup values
and the layout facts.  Everything that `GuardIn` already took as prepared
(the flat read and genome regions, the count table, the letter
accumulators, the `(Q)` table and the derived scratch constants) is still
prepared.  The E43 statement allows the input encoding of reads and genome;
it does **not** allow the count table, the letter accumulators, the `(Q)`
table or the derived scratch values, and this packet builds none of them.
The exists-a-layout question is also not settled here: `GuardIn20` is a
hypothesis bundle, and no concrete choice of bases is exhibited.

## 2. Runtime

What is refined operationally, with exact `Runs` derivations:

| Piece | Cost |
|---|---|
| `bndSetup20` (31 instructions) | `63` |
| `(BND)` stage | `(42 n + 28 L + 114) GB + 25 <= 2944 nL + 25` |
| `guardLd` (4 instructions) | `9` |
| `bndEqTest` (2 instructions) | `5` |
| tail branch, worst case | `1 + 5 + (1 + 4000 (nL + 1))` |
| `bndGuardCode`, worst case | `<= 7000 (nL + 1)` |

What is **not** proved: the `(S)` chain is not in this chain, the
`L`-conditional structure of `psiOK` is not encoded, `(U')` is not
assembled, and the derived tables are prepared, not built.  The q29 note's
layout obstruction stands: the letter pass uses counters at `rb + nL` while
`(V)`/`(S)` read accumulators at `nL + 4`/`nL + 8`; this packet sidesteps it
by keeping the letter pass out of the chain.

STATUS: <<E43 stays OPEN: this packet adds (BND) to the whole-guard assembly - drvLoop_frame proves the (BND) driver writes only its table region, bndStage_runs_frame gives the framed (BND) stage, GuardIn.of_frame transfers the q29 input bundle across it, and bndGuard_runs chains the table build, a reload, the (BND) bit test and guardMid_runs into one Runs of cost at most 7000 (nL + 1) with output bit gate && qConjOK && vConjOK && umConjOK && primOK && bndConjOK - but the (S) chain, the L-conditional structure of psiOK and (U') are not assembled, and the derived tables and scratch constants are still prepared inputs; it builds none of them.>>

## 3. What the verifier checks

[verify_506_guard_q30.py](verify_506_guard_q30.py) parses the two modules and
checks with exact integer arithmetic:

* the exact pair lists `bndLd` and `guardLd`, and the exact instruction
  definitions `bndSetup20 = ldList bndLd ++ [.mov rBi 7]` and
  `bndEqTest = [.imm 7 1, .bin .eq 7 wOK 7]`;
* the exact right-hand sides of the `Code` definitions `tailCode` and
  `bndGuardCode` (full normalised text, not a substring);
* the full declarations (binders and type) of the eleven registered
  endpoints `Runs.det`, `bndSetup20_spec`, `drvLoop_frame`,
  `bndStage_runs_frame`, `GuardIn.of_frame`, `GuardIn.of_mem_eq`,
  `bndEqTest_runs`, `bndEqTest_val`, `guardLd_spec`, `tail_runs`,
  `bndGuard_runs`, and of `allOK_eq`, compared verbatim after whitespace
  normalisation;
* the cost tree: it parses `tailCode` and `bndGuardCode` and evaluates the
  exact `Runs` cost from the stage costs (`bndStage <= 2944 nL + 25`,
  `guardMidCode <= 4000 (nL + 1)`), checking the bounds `4006 (nL+1)` and
  `7000 (nL+1)` for `1 <= n <= 32` and `2 <= L <= 17`;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` occurs in either module;
* the exact ordered list of `#print axioms
  AssemblyP1.Noisy5BLGuardRAM2[01].*` registrations in `AssemblyP1.lean`;
* a mutation suite (instruction, code, statement-level, cost, registration
  and forbidden-token mutations) is rejected: `OK (1745 checks, 25
  mutations rejected)`.

It checks no proof term; those are checked by `lake build`.

## Ledger

- **Question.** Can the `(BND)` stage be added to the whole-guard assembly
  of E43 - with a memory-frame lemma showing its driver writes only its own
  region - and the `(S)` chain and the `L`-conditional guard code assembled
  into one `Runs` whose output is `psiOK` at an explicit `O(nL)` cost?
- **Result.** Partly: the driver frame `drvLoop_frame`, the framed stage
  `bndStage_runs_frame`, the `GuardIn` transfer and the reload are proved,
  and `bndGuard_runs` leaves `allOK = midOK && bndConjOK` in `outOK` in at
  most `7000 (nL + 1)` steps.  `(S)`, the `L`-conditionals and `(U')` are
  not assembled, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  both modules and for `AssemblyP1`; the eleven new registered endpoints
  report only `[propext, Classical.choice, Quot.sound]`), plus a
  structural, statement-level, cost-tree and mutation check of the parsed
  programs and declarations in the verifier.  No independent review yet.
- **Assumptions.** Exactly `epsilon = 1/20` (the stages are combinatorial
  and do not use the noise rate); `n >= 1`, `2 <= L`, `6 <= u`;
  `gate L u n = true`; word width `width n L`; the `GuardIn` layout and the
  `GuardIn20` disjointness bundle of Section 1.4.  `GuardIn20`'s
  satisfiability is not proved.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM20.lean`,
  `AssemblyP1/Noisy5BLGuardRAM21.lean`; the eleven `#print axioms`
  registrations in `AssemblyP1.lean`;
  [verify_506_guard_q30.py](verify_506_guard_q30.py) (OK, 1745 checks,
  25 mutations rejected); [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) The first assembly attempt put `(BND)` after
  `guardMidCode`; the primitivity stage stores its failure array and none
  of the stage modules exposes a memory frame for it, so no memory fact can
  be carried across it - `(BND)` is therefore placed first.  (2) A
  `GuardIn` transfer stated at a generic word width `w` cannot elaborate
  against facts stated at `width n L`; the transfer is stated at
  `State (width n L)`.  (3) Calling `guardMid_runs` with a compound state
  expression inside the large assembly context exhausted the heartbeat
  budget (millions of `Nat.rec`/`Nat.log` unfoldings), so the tail was
  split into `tail_runs` with the state as a variable.  (4) The
  interval-valued memory fields (accumulators) need interval disjointness
  (`nL + 8 <= base`), not just the start address.  (5) `Runs` has no
  determinism lemma; `Runs.det` is proved by induction and used to connect
  `drvStep`'s existential state with the explicit `execBlock` chain.
- **Recommended next packet.** The `(S)` chain inside the `L <= 17`
  branch: re-run the gate at `u + 34` to discharge `sConj_runs`'s gate
  hypothesis, then the `L`-conditional code; afterwards the derived tables
  (count table, letter accumulators, `(Q)` table) and `(U')`, and finally
  the exact E43 statement.
- **Branch and commit.** `research/506-s50-leanq30-20261218`, based on
  `origin/research/506-s50-leanq29-20261218` (`2f5afe73`).  Lean commits:
  `688b5394` (setup and driver frame), `665fcfce` (framed stage,
  `GuardIn` transfer, reload, equality test), `890a1a6b` (the `(BND)`
  chain, `bndGuard_runs`) and `eb054e2d` (the endpoint registrations).

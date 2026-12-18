# Operational word-RAM refinement of the whole guard assembly, part 1 (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM19.lean`; the first whole-guard short-circuit
assembly, covering the stages `gate`, `(Q)`, `(V)`, `(UM)` and `prim`**.
Independently reviewed (PASS with repairs R1-R4) in
[lean-506-guard-q29-review-506.md](lean-506-guard-q29-review-506.md).
Session 50, 2026-12-18, branch
`research/506-s50-leanq29-20261218`, based on
`origin/research/506-s50-leanq28-20261218` (tip `ccccd691`).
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

Predecessors: [lean-506-guard-q28-506.md](lean-506-guard-q28-506.md) (the
`(S)` short-circuit assembly, `sConj_runs`) with
[lean-506-guard-q27-506.md](lean-506-guard-q27-506.md) (the loop over the
window starts), [lean-506-guard-q20-506.md](lean-506-guard-q20-506.md)
(the `(BND)` stage, `bndStage_runs`), [lean-506-guard-q16-506.md](lean-506-guard-q16-506.md)
(the composed `(Q)` stage, `qCode_runs`), [lean-506-guard-q12-506.md](lean-506-guard-q12-506.md)
(the `(V)`/`(UM)` stage, `vumCode_runs`), [lean-506-guard-q14-506.md](lean-506-guard-q14-506.md)
(the gate, `gateCode_runs`), [lean-506-guard-q13-506.md](lean-506-guard-q13-506.md)
(the primitivity stage, `primCode_runs`) and [lean-506-guard-q9-506.md](lean-506-guard-q9-506.md)
(the letter pass and `(U')`).  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Code.branch`);
the exact decisions `gate`, `primOK`, `vConjOK`, `umConjOK`, `qConjOK` and
`SconjSmall` are those of `AssemblyP1/Noisy5BLGuardPsi.lean`,
`AssemblyP1/Noisy5BLGuardQ7.lean` and `AssemblyP1/Noisy5BLGuardExact.lean`,
and the word fits those of `AssemblyP1/Noisy5BLGuardCost.lean`.

Companion finite verifier:
[verify_506_guard_q29.py](verify_506_guard_q29.py) (standard library only;
exact integer arithmetic; no randomness; it parses the module's codes,
setups and the registered declarations and rejects a mutation suite).

## 0. Result

`psiOK` is the conjunction of the gate, primitivity, `(V)`, `(UM)`, the
small-`L` test `(S)` for `L <= 17`, the `(BND)`/`(Q)` tests for `18 <= L`
and the `(U')` decision.  The q28 packet assembled the `(S)` branch; this
packet starts the assembly of the *whole guard*: it chains the gate, the
`(Q)` stage, the `(V)`/`(UM)` stage and the primitivity stage into one
short-circuit `Runs` with an explicit cost bound.

| Packet item | State in this note |
|---|---|
| (1) The whole-guard short-circuit assembly of the refined stages (`vum`, `prim`, `gate`, `Q`, `BND`, `S`) into one `Runs` whose output bit equals `psiOK`, with an explicit total `O(nL)` cost | **PARTIAL.** `guardMid_runs`: one `Runs guardMidCode` of cost at most `4000 * (nL + 1)` leaves `outOK` equal to the conjunction bit of the gate, `(Q)`, `(V)`, `(UM)` and primitivity stages.  `(BND)`, `(S)` and `(U')` are **NOT** assembled, and the `L`-conditional structure of `psiOK` is not encoded (Section 2). |
| (2) Discharge the inputs the stages leave prepared as far as E43 requires | **PARTIAL.**  The assembly computes no derived table: it takes the input regions and the derived tables as prepared inputs of `GuardIn` and states exactly which (Section 1.3).  It does compute every *register* input of every stage itself (the setup blocks), including the values clobbered by the preceding stages. |
| (3) The E43 theorem exactly | **NOT DONE.**  E43 remains OPEN (Section 2). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`): `ldFrom_spec`,
`ldList_preserves`, `ldList_spec`, `gateSetup_spec`, `qSetup_spec`,
`vumSetup_spec`, `primSetup_spec`, `gateCode_preserves`,
`gateCode_memSafe`, `qCode6_preserves`, `qCode6_memSafe`,
`vumCode_preserves_one`, `vumCode_memSafe`, `fail_runs`, `fail_val`,
`succ_runs`, `succ_val`, `afterPrim_runs`, `afterVum_runs`,
`afterQ_runs`, `guardMid_runs`.

## 1. What is established

### 1.1 The assembled program

The assembly is the nested short-circuit program

```
guardMidCode = (block gateSetup).seq
  (gateCode.seq
    (.branch gOK
      ((block qSetup).seq
        (qCode6.seq
          (.branch qOK
            ((block vumSetup).seq
              (vumCode.seq
                (.branch vOK
                  (.branch uOKU
                    ((block primSetup).seq
                      (primCode.seq (.branch pOK succCode failCode)))
                    failCode)
                  failCode)))
            failCode)))
      failCode))
```

with `gOK = Noisy5BLGuardRAM4.rOK = 3` (the gate bit),
`qOK = Noisy5BLGuardRAM5.rOK = 3` (the `(Q)` bit),
`vOK = Noisy5BLGuardRAM2.rOKV = 18`, `uOKU = Noisy5BLGuardRAM2.rOKU = 19`
(the `(V)` and `(UM)` bits), `pOK = Noisy5BLGuardRAM3.rOK = 13` (the
primitivity bit), `outOK = Noisy5BLGuardRAM.rOK = 12`, and
`failCode = block [.imm outOK 0]`, `succCode = block [.imm outOK 1]`.
Every terminal branch writes `outOK`.

### 1.2 The generic setup machinery

The stages were refined in separate namespaces with **different register
files** (for example `Noisy5BLGuardRAM2.rV = 2`, `Noisy5BLGuardRAM4.rU = 2`,
`Noisy5BLGuardRAM8.rOne = 2` and `Noisy5BLGuardRAM3.rG = 2` are four
different registers with the same number; `Noisy5BLGuardRAM8.rBi = 30` is
the register used by `(BND)` for `bDen n L`).  Each stage therefore
clobbers registers that the next stage reads.

The assembly re-establishes every stage's register inputs with a setup
block `ldList xs` that loads a list of registers from fixed cells:
`ldFrom r a = [.imm rLdTmp a, .load r rLdTmp]` (`rLdTmp = 12`) and
`ldList` concatenates them.  `ldList_spec` proves, for any list `xs` of
distinct target registers and any value function `v`:

* every `(r, a) in xs` ends with `regVal = v r`;
* the memory is untouched;
* `ldList_preserves`: every register outside `xs` is preserved.

The four setups are `gateSetup = [(2, cellU)]`,
`qSetup = [(10, SB + 2)]`,
`vumSetup = [(2, SB + 5), (10, SB + 7), (15, SB + 3), (16, SB + 4), (17, SB + 0)]`
and `primSetup = [(2, SB + 1)]`, each with its `_spec` theorem.

The derived cell values live in a fixed **high scratch region**
`SB = 2^100`: `SB + 0 = cb`, `+1 = gBase`, `+2 = qbase`, `+3 = nL + 4`,
`+4 = nL + 8`, `+5 = u + 2`, `+7 = 1`.  A high region is used because the
letter accumulators sit at `nL + 4` and `nL + 8`, which can collide with any
low cell for small `nL`; `SB + k < 2^width` for `k < 32`
(`SB_add_lt_width`).

### 1.3 Prepared inputs

`GuardIn st L n u B2 rb gb cb gBase qbase g rr` bundles exactly:

* `regVal st 0 = n`, `regVal st 1 = L`, `memVal st 1 = u`;
* the scratch cells `SB + 0 = cb`, `+1 = gBase`, `+2 = qbase`,
  `+3 = nL + 4`, `+4 = nL + 8`, `+5 = u + 2`, `+7 = 1`;
* `ReadsFlat st rb rr`, `GenomeFlat st gb g`, `GMem st gBase g`;
* `CntMem st cb (readCount g)`,
  `AccMem st (nL + 4) (nL + 8) (letterSum rr) (letterSqSum rr)`,
  `QTabMem st qbase n L u rr`;
* the fits `cb + 4 <= 2^width`, `qbase + 9 GQ u < 2^width`,
  `gBase + 2 L < 2^width`.

The flat read and genome regions are the allowed input encoding.  The
count table, the letter accumulators and the `(Q)` table are **derived
tables** that this packet does not build; by the E43 statement they are not
allowed as prepared inputs, so E43 stays OPEN.  The derived scratch values
at `SB` are likewise prepared, not computed.

### 1.4 The stage derivations

* `afterPrim_runs`: from `rL = L`, cell `SB + 1 = gBase`, `GMem` and the
  address fit, `afterPrim` runs primitivity in `64 nL + 200` steps and
  outputs its bit exactly.
* `afterVum_runs`: from `rN = n`, `rL = L` and the cells, `afterVum` runs
  `vumCode` (525 steps, both `(V)` and `(UM)` bits) and, on success, the
  primitivity suffix; the output is `(V) && (UM) && prim`.
* `afterQ_runs`: from `rN = n`, `rL = L`, `rU = u`, cell `SB + 2 = qbase`
  and `QTabMem`, `afterQ` runs `(Q)` (`636 u + 2703` steps) and, on success,
  the `(V)`/`(UM)`/primitivity suffix; the output is
  `(Q) && (V) && (UM) && prim`.
* `guardMid_runs`: from `GuardIn` and `gate L u n = true` (derived inside
  the gate-success branch), the whole fragment costs at most
  `4000 (nL + 1)` and outputs
  `gate && (Q) && (V) && (UM) && prim`.

## 2. Runtime

What is refined operationally, with exact `Runs` derivations:

| Piece | Cost |
|---|---|
| `gateSetup` (1 load) | `5` |
| gate | `10 * clog 2 L + 49 <= 10 nL + 49` |
| `qSetup` (1 load) | `5` |
| `(Q)` | `636 u + 2703 <= 3339 nL` |
| `vumSetup` (5 loads) | `21` |
| `(V)`/`(UM)` | `525` |
| `primSetup` (1 load) | `5` |
| primitivity | `64 nL + 64` |
| one failure/success leaf | `3` |
| branches/sequences | `8` |
| `guardMidCode`, worst case | `<= 3410 nL + 4057 <= 4000 (nL + 1)` |

using `u <= nL` and `L <= nL` under the gate.

What is **not** proved: the `(BND)` and `(S)` stages are not in this chain;
the `(U')` stage is not assembled; the `L`-conditional structure of
`psiOK` (the `if L <= 17 then (S) else true` and the
`if 18 <= L then (UM) && (BND) && (Q) else true`) is not encoded; and the
derived tables are prepared, not built.  A further obstruction found while
planning the full chain is recorded for the next packet: the stages
disagree about the memory layout (the letter pass puts its counters at
`rb + nL` and `SupIn` requires `rb >= 8`, while `(V)` and `(S)` read the
accumulators at `nL + 4` and `nL + 8` and the count table at `cb`), and
placing a stage after a stage that writes memory needs a memory-frame
lemma that none of the stage modules states.

STATUS: <<E43 stays OPEN: this packet starts the whole-guard assembly - guardMid_runs chains the gate, (Q), (V)/(UM) and primitivity with short-circuit branches into one Runs of cost at most 4000 (nL + 1), with output bit gate && qConjOK && vConjOK && umConjOK && primOK, and re-establishes every stage's register inputs itself - but (BND), (S) and (U') are not assembled, the L-conditional structure of psiOK is not encoded, and the count table, the letter accumulators, the (Q) table and the derived scratch constants are taken as prepared inputs; it builds none of them.>>

## 3. What the verifier checks

[verify_506_guard_q29.py](verify_506_guard_q29.py) parses the module and
checks with exact integer arithmetic:

* the exact instruction lists of the four setups;
* the exact right-hand sides of the `Code` definitions `failCode`,
  `succCode`, `bPrim`, `afterPrim`, `bUM`, `bV`, `afterVum`, `bQ`, `afterQ`,
  `bGate` and `guardMidCode` (full normalised text, not a substring);
* the full declarations (binders and type) of the registered endpoints,
  of the register aliases `SB`, `rLdTmp` and `outOK`, of the `ldFrom` body
  and `valsOf`, and of the `GuardIn` structure,
  compared verbatim after whitespace normalisation;
* the cost tree: it parses the code definitions and evaluates the exact
  `Runs` cost of `guardMidCode` from the stage costs
  (`gate <= 10 nL + 49`, `(Q) <= 3339 nL`, `(V)/(UM) = 525`,
  `prim <= 64 nL + 64`), checking the worst case is at most
  `4000 (nL + 1)` for `1 <= n <= 64` and `2 <= L <= 17`;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` occurs in the module;
* the exact ordered list of `#print axioms
  AssemblyP1.Noisy5BLGuardRAM19.*` registrations in `AssemblyP1.lean`;
* a mutation suite (instruction, code, statement-level, cost, registration
  and forbidden-token mutations) is rejected.

It checks no proof term; those are checked by `lake build`.

## Ledger

- **Question.** Can the refined stages of `psiOK` be chained into one
  short-circuit `Runs` with an explicit `O(nL)` total cost, each stage's
  register inputs re-established by the assembly itself, as the first step
  of the whole-guard assembly of E43?
- **Result.** Partly: `guardMid_runs` chains the gate, `(Q)`, `(V)`,
  `(UM)` and primitivity in at most `4000 (nL + 1)` steps with output bit
  their conjunction, and the generic setup machinery (`ldList` with
  `ldList_spec`) re-establishes every register input.  `(BND)`, `(S)`,
  `(U')`, the `L`-conditionals and the derived tables remain, so E43 stays
  OPEN.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  the module and for `AssemblyP1`; the 21 registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`), plus a structural,
  statement-level, cost-tree and mutation check of the parsed programs and
  declarations in the verifier.  No independent review yet.
- **Assumptions.** Exactly `epsilon = 1/20` (the stages are combinatorial
  and do not use the noise rate); `n >= 1`, `2 <= L`; word width
  `width n L`; `6 <= u`; `gate L u n = true` for the `(Q)`/`(V)`/`(UM)`/`(S)`
  word fits; the `GuardIn` layout of Section 1.3.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM19.lean`; the 21
  `#print axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q29.py](verify_506_guard_q29.py);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) Nested dotted `.branch` terms fail to
  elaborate in a `def` whose expected type is not directly at the
  constructor argument (`Invalid dotted identifier notation`), so each
  branch level is a separately named `Code` definition. (2) A values
  function returning the *cell address* instead of the *cell content*
  silently makes a setup load the wrong value; the value functions
  `gateVals`, `qVals`, `vumVals`, `primVals` return the contents and are
  evaluated by `rfl`. (3) `rLdTmp = 30` collides with `(BND)`'s `rBi`,
  so the address scratch is register `12`. (4) Low scratch cells collide
  with the letter accumulators at `nL + 4` for small `nL`; the scratch
  region is placed at `2^100`. (5) `omega` cannot use `nL >= 2` unless the
  product bound `2 <= n * L` is added explicitly.
- **Recommended next packet.** Add `(BND)` to the chain with a frame lemma
  that its driver writes only the table region `[base, base + 2 GB)`, then
  the `(S)` chain for `L <= 17`, then the `L`-conditional guard code;
  build the derived tables (count table, letter accumulators, `(Q)`
  table) from the flat input to move towards the exact E43 statement.
- **Branch and commit.** `research/506-s50-leanq29-20261218`, based on
  `origin/research/506-s50-leanq28-20261218` (`ccccd691`).

# Operational word-RAM refinement of the whole guard assembly, part 10: the small-`L` branch assembled into one `Runs` outputting `psiOK` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM29.lean`; the small-`L` branch is now a single
`Runs` whose output bit is exactly `psiOK`**.  Independently reviewed in
[lean-506-guard-q36-review-506.md](lean-506-guard-q36-review-506.md)
(PASS with repairs R1-R2, both documentation).  Session 50, 2026-12-19, branch
`research/506-s50-leanq36-20261218`, based on `origin/optimal-noisy` (tip
`592f73fe`).  Exactly `epsilon = 1/20`; no other noise rate is considered.
No milestone completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime
theorem or general lower bound is claimed, and **E43 remains OPEN**
(Section 7).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q35-506.md](lean-506-guard-q35-506.md) (the
`(S)` branch memory and register footprint, on which the restore and the
memory transfers below rely), its review
[lean-506-guard-q35-review-506.md](lean-506-guard-q35-review-506.md),
[lean-506-guard-q34-506.md](lean-506-guard-q34-506.md) (the large-`L`
branch as one `Runs` outputting `psiOK`; `SBw` arithmetic core),
[lean-506-guard-q33-506.md](lean-506-guard-q33-506.md) (`GateFacts`,
`psiOK_small_iff`/`psiOK_big_iff`, `ScratchBelowLayout`, `GuardIn20`),
[lean-506-guard-q32-506.md](lean-506-guard-q32-506.md),
[lean-506-guard-q31-506.md](lean-506-guard-q31-506.md) and
[lean-506-guard-q17-506.md](lean-506-guard-q17-506.md).  The clean
operational model is that of `AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier:
[verify_506_guard_q36.py](verify_506_guard_q36.py) (standard library only;
exact integer arithmetic; no randomness; it parses the declarations rather
than matching by substring, and rejects a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Assemble the small-`L` branch (`L <= 17`) so that it is one `Runs` whose output is exactly `psiOK` | **DONE.** `Noisy5BLGuardRAM29.smallCode_runs`: for `L <= 17`, from `GuardIn20` (hence `GuardIn`), the separate `SupIn` hypothesis and the strong gate at `u`, one run of `smallCode` costs at most `200600 * (nL + 1)` steps and leaves exactly `psiOK` in `outOK`.  The named intermediates are `restore_sBranch_runs` (`200000 * (nL + 1) + 14`), `primTail_runs` (`64 nL + 80`), `uThenS_runs` (`200000 * (nL + 1) + 200`), `uSPrim_runs` (`200300 * (nL + 1)`), `vThen_runs` (`200500 * (nL + 1)`) and `gThen_runs` (`200600 * (nL + 1)`). |
| (2) Re-parameterise `GuardIn20` to a width-dependent `SB` and inhabit it | **NOT DONE.** The q34 arithmetic core `SBw`, `SBw_ne_acc`, `exists_scratchBelowLayoutW` is unchanged; the bundle is still written with the fixed `SB` and no state is constructed. |
| (3) Build the derived tables inside the guard in `O(nL)` | **NOT DONE.** They remain prepared inputs. |
| (4) The exact E43 theorem with an explicit `C` | **NOT DONE.** E43 remains OPEN (Section 7). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`):
`Noisy5BLGuardRAM29.restore_runs`,
`Noisy5BLGuardRAM29.restore_preserves_one`,
`Noisy5BLGuardRAM29.restore_spec`,
`Noisy5BLGuardRAM29.restore_sBranch_runs`,
`Noisy5BLGuardRAM29.primTail_runs`,
`Noisy5BLGuardRAM29.uThenS_runs`,
`Noisy5BLGuardRAM29.uSPrim_runs`,
`Noisy5BLGuardRAM29.vThen_runs`,
`Noisy5BLGuardRAM29.gThen_runs`,
`Noisy5BLGuardRAM29.smallCode_runs`.

## 1. What is established

### 1.1 The restore block

The `(S)` branch writes only the scratch cells `1` and `5` (q35), so before
it starts the cells `0` (read count), `1` (exponent) and `SB + 0`
(count-table base) still hold the values the branch needs.  `restoreLd` is
the three-pair list `[(0, cellN), (2, cellU), (17, SB + 0)]` (`cellN = 0`,
`cellU = 1`) and `restoreCode = block (ldList restoreLd)`.  `restore_runs`
gives the cost `13`; `restore_spec` gives `regVal 0 = n`, `regVal 2 = u`,
`regVal 17 = cb` and an unchanged memory from `memVal 0 = n`,
`memVal 1 = u`, `memVal (SB+0) = cb`; `restore_preserves_one` keeps the
read-length register `1`.

### 1.2 The `(U')`/`(S)`/primitivity tail

`restore_sBranch_runs` composes the restore with `sBranchCode`
(`bumpU; sConjCode`): one run costs at most `200000 * (nL + 1) + 14` and
leaves `SconjSmall (u+34)` in `outOK`.  The transfers are the q35 memory
transfers plus `SupIn.of_mem_eq` at the restored state and the restored
`regVal 0 = n` for `sBranch_runsW`'s read-count hypothesis.

`primTailCode` is the guarded primitivity stage
`if outOK then (primSetup; primCode; if pOK then 1 else 0) else 0`; it
computes `b && primOK` from an output bit `b` in at most `64 nL + 80` steps
(`primTail_runs`), reading the genome copy at `gBase`.

`uThenSCode` is `uSetup; uCode; if (U') then (restore; (S)) else 0`:
`uThenS_runs` costs at most `200000 * (nL + 1) + 200`, leaves
`uOK && SconjSmall (u+34)` in `outOK`, and keeps the read-length register,
the cell `SB + 1` and the genome copy `GMem gBase g` (the last three are the
primitivity inputs).  `uSPrim_runs` appends `primTailCode`: at most
`200300 * (nL + 1)` steps for `uOK && SconjSmall (u+34) && primOK`.

### 1.3 The `(V)` stage

`vThenCode k` is the `(V)`/`(UM)` setup and decision followed, on the `(V)`
bit, by `k = restore; uSPrimCode`, and on failure by the clearing leaf.
`vThen_runs` costs at most `200500 * (nL + 1)` steps and leaves
`vConjOK (u+2) && (uOK && SconjSmall (u+34) && primOK)` in `outOK`.  The
`(UM)` bit computed by the shared `vumCode` is ignored.  After `(V)` the
registers `0`, `2` and `17` are restored from the cells `0`, `1` and
`SB + 0` before `(U')` starts, because `vumCode` may clobber them.

### 1.4 The gate stage and the final conjunction

`gThenCode k` is the gate setup and decision followed, on the gate bit, by
`k = vThenCode (restore; uSPrimCode)`, and on failure by the clearing leaf.
`gThen_runs` costs at most `200600 * (nL + 1)` steps and leaves
`gate && (vConjOK (u+2) && (uOK && SconjSmall (u+34) && primOK))` in
`outOK`.  `smallCode = gThenCode (vThenCode (restoreCode.seq uSPrimCode))`,
and `smallCode_runs` rewrites this conjunction to `psiOK` with
`psiOK_small_iff` (`psiOK = gate && primOK && vConjOK (u+2) && uOK &&
SconjSmall (u+34)` on `L <= 17`) by a case-free reassociation of the five
conjuncts.

### 1.5 The order: primitivity last

The packet's suggested order ran primitivity before `(U')` and `(S)`.  Its
failure array `[gBase + L, gBase + 2L)` is written unconditionally, so with
that order it must be separated from every region the later stages read:
the count table `[cb, cb+4)`, the accumulators `[nL+4, nL+12)`, the read
region `[rb, rb+nL+L)`, the genome region `[gb, gb+L)`, the two cells
`{1, 5}` and the `(U')` cells `SB+3`, `SB+4`, `SB+7` - the two separations
`gBase + 2L <= SB` and `6 <= gBase + L` record only the last two of these.
This note instead runs primitivity **after** the `(S)` chain: the array is
then written last and can disturb nothing, and the only new separation is
`6 <= gBase` (`hG6`), needed so that the genome copy read at `gBase` is
preserved by the `(S)` branch (which preserves every cell `>= 6`).  The
branch is still a single `Runs` with the `(S)` chain last among the
`psiOK`-deciding stages; only the final guarded primitivity stage follows
it.  `hG6` is a genuine layout hypothesis, like `hCb1` (`1 < cb`) and
`hUw` (`u + 34` in the word), which the fixed-`SB` bundle does not provide.

## 2. Runtime

Named intermediates of the small branch:

| Stage | Cost |
|---|---|
| gate setup + gate | `5 + (10 * clog 2 L + 49)` |
| `(V)` setup + `(V)`/`(UM)` decision | `21 + 525` |
| `(U')` setup + decision | `13 + 111` |
| branch on `(U')` | `1` |
| restore | `13` |
| `(S)` chain | at most `200000 * (nL + 1)` |
| primitivity tail, including the branch on the `(S)` bit | at most `64 nL + 80` |
| failure leaves | `4` each |

The `Runs` cost of `smallCode` is at most
`200600 * (nL + 1)`, an explicit `O(nL)` polynomial for `n >= 1`.  This is
a runtime bound of the branch, not the E43 theorem: the preprocessing that
builds the tables is still outside the program.

## 3. What the verifier checks

[verify_506_guard_q36.py](verify_506_guard_q36.py) parses the sources and
checks, with exact integer arithmetic:

* the exact definitions of `restoreLd`, `restoreCode`, `primTailCode`,
  `uThenSCode`, `uSPrimCode`, `vThenCode`, `gThenCode` and `smallCode`;
* the exact declarations (binders and type) of the ten registered
  endpoints, compared whole-statement after whitespace normalisation;
* that the cost bounds are exactly the named polynomials above, that
  `smallCode_runs` assumes `L <= 17` and concludes `psiOK`, and that the
  output bits name `SconjSmall`, `uOK`, `vConjOK` and `primOK`;
* the exact ordered list of the `RAM29` `#print axioms` registrations in
  `AssemblyP1.lean`;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in `RAM29`;
* a mutation suite (statement-level, cost, program and registration
  mutations) is rejected.

It checks no proof term; those are checked by `lake build --wfail`.

## 4. Relation to `psiOK`

`psiOK_small_iff` is the interface: on `L <= 17`,
`psiOK = gate && primOK && vConjOK (u+2) && uOK && SconjSmall (u+34)`.
Every conjunct has a stage: the gate, `(V)`, `(U')`, the `(S)` chain and
primitivity; each stage is guarded by the previous bit, so a failure clears
`outOK` and a success passes the next stage.  At the end `outOK` is `1`
exactly when all five hold, which is `psiOK`.  Together with
`bigCode_runs` (q34) both `L` regimes now have an assembled `Runs` with an
explicit `O(nL)` cost; `smallCode` is a separate assembly of the small-`L`
stages, not the `sBranchCode` arm of `lGuardCode`.

## 5. Prepared inputs

As in q31/q33/q34/q35: the branch takes from `GuardIn20` the flat read and
genome regions (allowed by E43), the count table, the letter accumulators,
the `(Q)` table and the derived scratch constants.  It builds none of them,
and `hB2def` (`B2 = 2 * 56 ^ (L - 1)`) is an extra hypothesis, as in q28.

## 6. Layout

Unchanged from q35: the fixed `SB = 2 ^ 100` is still a `GuardIn20` input,
and the width-dependent `SBw n L = Pw n L ^ 2` is proven arithmetic in
`Noisy5BLGuardRAM27` but the bundle is not re-parameterised and no state is
constructed.  The new branch adds the layout hypotheses `hG6 : 6 <= gBase`,
`hCb1 : 1 < cb` and `hUw : u + 34 < 2 ^ width n L`.

## 7. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model.  This packet assembles the small-`L` branch into a
single `Runs` with an explicit `O(nL)` polynomial, which completes packet
item (1) (the large branch was q34), but it does not construct an inhabited
guard layout and does not build the derived tables.  E43 stays OPEN.

STATUS: <<E43 stays OPEN: this packet assembles the small-L branch of the guard into one Runs whose output bit is exactly psiOK (smallCode_runs, cost at most 200600 (nL + 1)) by composing the restore block, the (U')/(S)/primitivity tail, the (V) stage and the gate stage, but an inhabited GuardIn20 layout and the derived tables are still not done, so this is not the E43 theorem.>>

## Status

- **Done.** Packet item (1): `smallCode_runs` is a single `Runs` of
  `smallCode` with output bit exactly `psiOK` for `L <= 17`, cost at most
  `200600 * (nL + 1)`, from `GuardIn20`.  `lake build --wfail` is clean for
  `RAM29` and for `AssemblyP1`; the ten registered endpoints report only
  subsets of `[propext, Classical.choice, Quot.sound]`.
- **Not done.** The inhabited width-dependent guard bundle (item 2), the
  derived tables (item 3) and the exact E43 theorem (item 4).
- **Exact next step.** Re-parameterise `GuardIn20` to `SBw n L` and inhabit
  it for every admissible `n, L` (the `SBw` arithmetic and the address
  layout are already in `Noisy5BLGuardRAM27`).

## Ledger

- **Question.** Can the small-`L` branch (`L <= 17`) be assembled into one
  `Runs` whose output bit is exactly `psiOK`, with an explicit `O(nL)`
  cost, naming every intermediate?
- **Result.** Yes.  `smallCode_runs`: from `GuardIn20` and the gate at `u`,
  one run of `smallCode` costs at most `200600 * (nL + 1)` and leaves
  `psiOK` in `outOK`.  The intermediates are `restore_sBranch_runs`
  (`200000 (nL+1) + 14`), `primTail_runs` (`64 nL + 80`), `uThenS_runs`
  (`200000 (nL+1) + 200`), `uSPrim_runs` (`200300 (nL+1)`), `vThen_runs`
  (`200500 (nL+1)`) and `gThen_runs` (`200600 (nL+1)`).
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  `Noisy5BLGuardRAM29` and for `AssemblyP1`; the ten registered endpoints
  report only subsets of `[propext, Classical.choice, Quot.sound]`), plus a
  structural, statement-level and mutation check of the parsed declarations
  in the verifier.  Independently reviewed in
  [lean-506-guard-q36-review-506.md](lean-506-guard-q36-review-506.md)
  (PASS with repairs R1-R2, both documentation).
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 1`, `2 <= L <= 17`;
  `GuardIn20` (hence `GuardIn`) and `SupIn` at the initial state; the strong
  gate at `u`; `gateSmall` at `u + 34`; `1 < cb`; `6 <= gBase`;
  `u + 34 < 2 ^ width n L`; `B2 = 2 * 56 ^ (L - 1)`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM29.lean`; the ten
  `#print axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q36.py](verify_506_guard_q36.py);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) Running primitivity before `(U')`/`(S)` as the
  packet suggested: its failure array needs separation from every region
  the later stages read, not only from the cells `{1, 5}` and the `(U')`
  scratch cells; running it last removes all of them and leaves only
  `6 <= gBase`.  (b) Passing the memory predicates at the `(U')` output
  state directly to `sBranch_runsW`: `uCode` preserves memory but the
  predicates are stated on `.mem`, so each has to be transported along the
  memory equation; this is what the named transfers in the proof do.
  (c) Reusing `Runs.get_frame` for register `1` on the composite
  `restore; (S)`: it yields a `Fin` equality, so the value form needs
  `congrArg Fin.val`.
- **Recommended next packet.** Item (2): re-parameterise `GuardIn20` to
  `SBw n L` and construct an inhabited state for every admissible `n, L`.
- **Branch and commit.** `research/506-s50-leanq36-20261218`, based on
  `origin/optimal-noisy` (`592f73fe`).  Lean commit: `a87d0d18`
  (`Noisy5BLGuardRAM29` and its registrations).

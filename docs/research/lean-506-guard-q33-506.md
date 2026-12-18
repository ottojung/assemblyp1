# Operational word-RAM refinement of the whole guard assembly, part 6: the `(S)` chain without the strong gate at `u + 34` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM24.lean`; the `(S)` chain and the
`L`-conditional guard are restated from `gateSmall` at `u + 34`**.  Not yet
independently reviewed.  Session 50, 2026-12-18, branch
`research/506-s50-leanq33-20261218`, based on
`origin/research/506-s50-leanq32-20261218` (tip `e76120a1`).
Exactly `epsilon = 1/20`; no other noise rate is considered.  No milestone
completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime theorem or general
lower bound is claimed, and **E43 remains OPEN** (Section 7).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q32-506.md](lean-506-guard-q32-506.md) (the
width facts and the `VumFits` bundle from `gateSmall` at `u + 34`, and the
record that the restatement was not done because the q15-q17 chain threads
`hgate`) and its predecessors
[lean-506-guard-q31-506.md](lean-506-guard-q31-506.md),
[lean-506-guard-q28-506.md](lean-506-guard-q28-506.md),
[lean-506-guard-q17-506.md](lean-506-guard-q17-506.md),
[lean-506-guard-q16-506.md](lean-506-guard-q16-506.md) and
[lean-506-guard-q15-506.md](lean-506-guard-q15-506.md).  The clean
operational model is that of `AssemblyP1/CleanRAMMachine.lean`; the word fit
is that of `AssemblyP1/CleanRAMArithmetic.lean` and
`AssemblyP1/CleanScoreWidth.lean`.

Companion finite verifier:
[verify_506_guard_q33.py](verify_506_guard_q33.py) (standard library only;
exact integer arithmetic; no randomness; it parses the declarations rather
than matching by substring, and rejects a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Refactor the q15-q17 `(S)` stages onto `gateSmall_facts`/`VumFits`, then restate `sConj_runs`, `sBranch_runs`, `lGuard_runs` without the strong gate | **DONE for the `(S)` chain.** A bundle `GateFacts` (`Noisy5BLGuardCost`) replaces `hgate` in 23 declarations of the `(S)` subtree (`Cost`, `RAM5`, `RAM12`-`RAM18`), each old statement being kept as a wrapper; `RAM24` proves `GateFacts.of_gateSmall` from q32's `gateSmall_facts`, and `sBranch_runsW` / `lGuard_runsW` replace `gate L (u + 34) n` by `gateSmall L (u + 34) n`. |
| (2) Add gate, primitivity and `(V)` at `u` to the small branch and `(U')` to the assembly, so one `Runs` outputs exactly `psiOK`, with an explicit cost polynomial | **PARTIAL (interface only).** `psiOK_small_iff` and `psiOK_big_iff` prove that `psiOK` is exactly the branch output conjoined with the remaining common bits (`psiOK = gate ∧ primOK ∧ vConjOK ∧ uOK ∧ SconjSmall` for `L <= 17`, `psiOK = allOK ∧ uOK` for `18 <= L`); the common stages are not assembled into one `Runs`. Cost unchanged (Section 2). |
| (3) A `GuardIn20` layout with `SB` depending on the word width, satisfied for every admissible `n, L` | **PARTIAL (arithmetic core plus ported `Runs`).** `ScratchBelowLayout` is the address-field part of `GuardIn20` with the scratch region *below* the table (`SB + 32 <= bndBase`), and `exists_scratchBelowLayout` proves it satisfiable for every admissible `n, L`.  `GuardIn20High` is the corresponding bundle and the whole `(BND)`/`L`-conditional chain is re-proved for it (`lGuard_runsWHigh`).  What is missing is an inhabited state for the bundle. |
| (4) Build the derived tables inside the guard program in `O(nL)`, or state which remain prepared | **NOT DONE.** They remain prepared inputs (Section 5). |
| (5) The exact E43 theorem with an explicit `C` | **NOT DONE.** E43 remains OPEN (Section 7). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`):
`Noisy5BLGuardRAM24.GateFacts.of_gateSmall`,
`Noisy5BLGuardRAM24.sBranch_runsW`,
`Noisy5BLGuardRAM24.lGuard_runsW`,
`Noisy5BLGuardRAM24.psiOK_small_iff`,
`Noisy5BLGuardRAM24.psiOK_big_iff`,
`Noisy5BLGuardRAM24.exists_scratchBelowLayout`,
`Noisy5BLGuardRAM25.bndSetup20_specHigh`,
`Noisy5BLGuardRAM25.GuardIn.of_frameHigh`,
`Noisy5BLGuardRAM25.bndGuard_runsHigh`,
`Noisy5BLGuardRAM25.GuardIn20High.of_mem_eq`,
`Noisy5BLGuardRAM25.lGuard_runsWHigh`,
`Noisy5BLGuardRAM25.GuardIn20High.not_of_acc_clash`,
`Noisy5BLGuardRAM25.GuardIn20High.not_inhabited_at`.

## 1. What is established

### 1.1 The `GateFacts` bundle

`GateFacts n L u` (`Noisy5BLGuardCost`) bundles ten facts: the seven facts
of `gate_facts` (word at least 35 bits, `0 < n`, and `n`, `L`, `n L`, `u`,
`2 ^ 35` inside one word `Pw n L`) plus `u <= n`, `L <= n` and
`L * (u + ceilLog2 L + 3) <= n`.  The `(S)` subtree consumes the seven
(through `GateFacts.toTuple`, or `hW`/`h235` directly); the three
arithmetic consequences are derived so that the bundle is closed under the
weak gate's product bound, but no proof in the subtree uses them yet.
`GateFacts.of_gate` derives the bundle from the strong gate `gate L u n`
(so every old endpoint keeps its statement through a wrapper), and
`GateFacts.of_gateSmall` derives it from `gateSmall L u n = true` and
`34 <= u` (q32's `gateSmall_facts` plus the product bound
`10 ^ 6 L (u + ceilLog2 L + 1) <= n`).  At `u + 34` with `6 <= u` the
exponent condition holds.

### 1.2 The chain

Each declaration of the `(S)` subtree that took `hgate : gate L u n` now has
a twin taking `hF : GateFacts n L u`, and the old declaration is re-proved
from the twin by `GateFacts.of_gate`:

* `Noisy5BLGuardCost.smallFit_of_gateFacts` (wrapper `smallFit`);
* `Noisy5BLGuardRAM5.qFits_of_gateFacts` (wrapper `qFits_of_gate`);
* `Noisy5BLGuardRAM12.linCmp_runsW`, `tauNum_fitsW`, `tauNumStage_runsW`;
* `Noisy5BLGuardRAM13.fhFits_of_gateFacts`;
* `Noisy5BLGuardRAM14.mul_L_lt_widthW`, `eTerm_lt_widthW`, `dStage_runsW`,
  `fhatCntDStage_runsW`;
* `Noisy5BLGuardRAM15.supQ24_runsW`;
* `Noisy5BLGuardRAM16.pow35_le_pwW`, `three_mul_add_one_lt_widthW`,
  `mul_L_n_lt_widthW`, `mul_L_n_B2_lt_widthW`, `succ_lt_widthW`,
  `supSuffix_runsW`, `supPrefix_runsW`;
* `Noisy5BLGuardRAM17.supBody_step_runsW`, `supLoop_runsW`,
  `supLinOK_runsW`;
* `Noisy5BLGuardRAM18.sUMYes_runsW`, `sConj_runsW`.

Every one of the 23 old declarations is preserved as a wrapper, so no
earlier verifier or registration changes: 22 verbatim, and `tauNum_fits`
with its two unused binders renamed `_hn`/`_h17` to `hn`/`h17`
(alpha-equivalent, no change of type).  Seven twins drop a hypothesis
(`hL : 2 ≤ L` and/or `hu : 3 ≤ u`) that their proof does not use; dropping
is a strengthening, and no twin adds or retypes a binder (the verifier
checks this).  The six places that used the
strong product bound directly (`RAM6`, `RAM7`, `RAM19`, `RAM21`) are outside
the converted subtree and are untouched; inside it the only such place was
`qCode_runs` (the `(Q)` stage, used only on the large-`L` branch), which is
also untouched.

### 1.3 The branch and the guard

`Noisy5BLGuardRAM24.sBranch_runsW` is `sBranch_runs` with
`hgate34 : gate L (u + 34) n = true` replaced by
`hgateS : gateSmall L (u + 34) n = true`; it calls `sConj_runsW` with
`GateFacts.of_gateSmall` and q32's `vumFits_at_u34_of_gateSmall`.
`lGuard_runsW` is `lGuard_runs` with the same replacement; it keeps
`hgate : gate L u n` for the large-`L` branch (the `(BND)`/`(Q)`/`(V)`/`(UM)`
chain still needs it, and `psiOK` itself has `gate L u n` as its first
conjunct).  The output bits are unchanged: `SconjSmall` at `u + 34` for
`L <= 17`, `allOK` otherwise.

### 1.4 The scratch-below bundle

`Noisy5BLGuardRAM25` defines `GuardIn20High`, which extends `GuardIn` with
exactly `GuardIn20`'s fields except that the scratch/table field is
`SB + 32 <= bndBase` (scratch below the table) instead of
`bndBase + 2 * GB L <= SB`.  The `(BND)` chain and the `L`-conditional guard
are ported to it: `bndSetup20_specHigh` (the setup loads, unchanged),
`GuardIn.of_frameHigh` (the table frame, with the scratch cells now below
the table), `bndGuard_runsHigh`, `GuardIn20High.of_mem_eq` and
`lGuard_runsWHigh`, the last being `lGuard_runsW` with `GuardIn20` replaced
by `GuardIn20High` and the same cost `400000 * (nL + 1)` and output bits.
The address layout of the bundle is the `ScratchBelowLayout` of Section 6.

`RAM25` also repeats `RAM24`'s Sections 3 and 4 (`psiOK_small_iff`,
`psiOK_big_iff`, `ScratchBelowLayout`, `scratchBelowBase` and
`exists_scratchBelowLayout`) under its own namespace.  The repeats are
unused, unregistered and shadowed by the `open` of the `RAM24` versions;
they are not covered by the registered-endpoint checks and should be
removed in a later cleanup.

## 2. Runtime

No program is added: `RAM24` introduces no `Code`, no instruction list and no
`Runs`.  The cost of `lGuard_runsW` is the q31 bound `400000 * (nL + 1)`,
with the same named intermediates: `bumpU` costs `17`, `testL17` costs `5`,
the branch dispatch `1`, the `(S)` branch at most `200000 * (nL + 1)` and
the `(BND)` branch at most `7000 * (nL + 1)`.

## 3. What the verifier checks

[verify_506_guard_q33.py](verify_506_guard_q33.py) parses the sources and
checks, with exact integer arithmetic:

* the exact declarations (binders and type) of the `GateFacts` structure
  fields and of `GateFacts.of_gateSmall`, `sBranch_runsW`, `lGuard_runsW`,
  compared verbatim after whitespace normalisation - not by substring;
* that `sBranch_runsW` and `lGuard_runsW` are exactly the q31 `sBranch_runs`
  and `lGuard_runs` with the single hypothesis
  `gate L (u + 34) n = true` replaced by `gateSmall L (u + 34) n = true`
  (binder lists parsed and compared position by position), and that the
  strong gate at `u + 34` does not occur in them;
* that every converted declaration has its `GateFacts` twin in the module
  and its old-statement wrapper, and that the wrapper's hypothesis is
  `gate`;
* that `RAM24` defines no `Code` and no `Runs` (this packet adds no program
  and no cost; the check is asserted, not silently skipped);
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in `RAM24`;
* the exact ordered list of `#print axioms AssemblyP1.Noisy5BLGuardRAM24.*`
  registrations in `AssemblyP1.lean`;
* a mutation suite (statement-level, binder-level, registration and
  forbidden-token mutations) is rejected.

It checks no proof term; those are checked by `lake build --wfail`.

## 4. Relation to `psiOK`: what is still missing

`psiOK` is `gate L u n && primOK g && vConjOK hn (u + 2) g r` and then the
`L`-conditional part (`smallConjOK` at `u + 34` for `L <= 17`, the
`(UM)`/`(BND)`/`(Q)` conjunction for `18 <= L`) and `uOK r`.  On the small
branch `lGuard_runsW` now yields exactly `SconjSmall` at `u + 34` without
the strong gate there, and `psiOK_small_iff` / `psiOK_big_iff` identify
exactly what is still missing: on the small branch the common gate,
primitivity, `(V)` and `(U')` bits, and on the large branch `uOK`.  It does
not run those stages.  Assembling them into one `Runs` whose output bit is
`psiOK` is packet item (2), not done here.

## 5. Prepared inputs

As in q31: the branch takes from `GuardIn20` the flat read and genome
regions (allowed by E43), the count table, the letter accumulators, the
`(Q)` table and the derived scratch constants.  It builds none of them,
and `hB2def` (`B2 = 2 * 56 ^ (L - 1)`) is an extra hypothesis, as in q28.

## 6. Layout satisfiability and vacuity

With `GB L = 16 (L - 1)` and `SB = 2 ^ 100`, `exists_bndBase` and
`GuardIn20.not_of_SB_lt` show the table-below-scratch fields are
satisfiable exactly on `32 L - 15 <= 2 ^ 100`; for `L > 2 ^ 95` the
`GuardIn20` bundle is unsatisfiable and every endpoint taking it is vacuous.

`ScratchBelowLayout` (`RAM24`) keeps every address field of `GuardIn20`
but flips that one: `SB + 32 <= bndBase` (the scratch region below the
table).  `exists_scratchBelowLayout` proves it for every admissible `n, L`, and
`RAM25` ports the `(BND)`/`L`-conditional chain to the corresponding bundle
`GuardIn20High`.  The witness is
`bndBase = SB + 32 + (nL + 16) + (2L + 32) + (22 + 9 GQ u)`,
`rb = bndBase + 2 GB L`, `gb = rb + nL`, `cb = 17`, `qbase = 21`,
`gBase = 25`; the table then fits because `bndBase + 2 GB L <= Pw^4 <
2 ^ width`.  So the obstruction is the *direction* of the current field,
not the word size.  The bundle `GuardIn20High` and the
`(BND)`/`L`-conditional `Runs` chain are already ported to this direction in
`RAM25` (Section 1.4); what remains for packet item (3) is an inhabited
state for the bundle - and the fixed `SB` is itself an obstruction, as the
next paragraph shows.

The direction is not the whole obstruction.  `SB` is still a fixed
constant, and the scratch cells `SB + k` can collide with the low regions:
`GuardIn20High.not_of_acc_clash` shows that if `SB + 3 = n L + 4` then the
bundle demands both `n L + 4` and `letterSum rr 0` of the same cell, and
`GuardIn20High.not_inhabited_at` instantiates this at `n = 1`,
`L = 2 ^ 100 - 1` and the constant read of letter `1` (where
`letterSum rr 0 = 0`): no `GuardIn20High` bundle is inhabited there, for any
`u` and table bases.  So making `SB` depend on `width n L` (not just
flipping the order) is necessary for packet item (3), as the packet states.

Operational note: the owner asked for every process below 1.5 GB, but a
single-threaded Lean build of this project peaks at about 7 GB resident
(measured with `resource.getrusage`), so the Lean builds were run one at a
time in the foreground and the limit could not be met for them.

## 7. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model.  This packet removes the strong gate at `u + 34` from
the `(S)` chain, `sBranch_runsW` and `lGuard_runsW`, but it does not
assemble `psiOK` from one `Runs`, does not construct a `GuardIn20` layout
and does not build the derived tables.  E43 stays OPEN.

STATUS: <<E43 stays OPEN: this packet removes the strong gate at u + 34 from the (S) chain and restates sBranch_runs and lGuard_runs with gateSmall there (GateFacts.of_gateSmall, sBranch_runsW, lGuard_runsW), but the common gate/primitivity/(V)/(U') stages are not assembled into one Runs outputting psiOK, the GuardIn20 layout and the derived tables remain unfinished, so this is not the E43 theorem.>>

## Status

- **Done.** Packet item (1) for the `(S)` chain: the `GateFacts` bundle
  (`Noisy5BLGuardCost`) replaces `hgate` in 23 `(S)`-subtree declarations,
  all old statements are kept as wrappers, `GateFacts.of_gateSmall` derives
  the bundle from q32's `gateSmall_facts`, and
  `Noisy5BLGuardRAM24.sBranch_runsW` / `lGuard_runsW` restate the branch and
  the `L`-conditional guard with `gateSmall L (u + 34) n` instead of the
  strong gate there.  `lake build --wfail` is clean for `RAM24` and for
  `AssemblyP1`; the six registered `RAM24` endpoints report only
  `[propext, Classical.choice, Quot.sound]`.
- **Partial.** Packet item (2), interface only: `psiOK_small_iff` and
  `psiOK_big_iff` split `psiOK` into the branch bit plus the remaining
  common bits (`gate`, `primOK`, `vConjOK` at `u + 2`, `uOK`), but the
  common stages are not assembled into one `Runs`.
- **Partial, item (3).** The table/scratch order is flipped in
  `ScratchBelowLayout` and proved satisfiable for every admissible `n, L`
  (`exists_scratchBelowLayout`), the bundle `GuardIn20High` and the whole
  `L`-conditional chain are ported to it (`lGuard_runsWHigh`), and
  `GuardIn20High.not_inhabited_at` shows that the fixed `SB` itself must
  become width-dependent (a scratch cell collides with an accumulator at
  `n = 1`, `L = 2 ^ 100 - 1`).
- **Not done.** Item (2)'s one-`Runs` `psiOK` assembly, item (4) (the
  derived tables built inside the guard program), and item (5), the exact
  E43 theorem with an explicit `C`.  E43 stays OPEN.
- **Exact next step.** On the small branch, run the common stages
  (`gateCode`, `primCode`, `vumCode`, the `(U')` comparison) after
  `lGuard_runsW` and prove one `Runs` whose output bit is `psiOK` via
  `psiOK_small_iff` (and `psiOK_big_iff` on the large branch), naming every
  intermediate cost; then rework `SB` to depend on `width n L` and state the
  E43 bound.

## Ledger

- **Question.** Can the `(S)` chain, `sBranch_runs` and `lGuard_runs` be
  restated without the strong gate at `u + 34`, using only the weak gate
  `gateSmall` that `psiOK` actually tests there?
- **Result.** Yes for the chain and the two assembled theorems: 23 `(S)`
  declarations now take a `GateFacts` bundle and keep their old statements
  as wrappers, and `RAM24` proves `GateFacts.of_gateSmall`, `sBranch_runsW`,
  `lGuard_runsW`, `psiOK_small_iff`, `psiOK_big_iff`, the layout
  arithmetic `exists_scratchBelowLayout`, and (in `RAM25`) the
  scratch-below bundle `GuardIn20High` with `lGuard_runsWHigh`, plus the
  clash `GuardIn20High.not_inhabited_at` showing that a width-dependent
  `SB` (not only the flipped direction) is necessary.  The remaining packet
  items (2)-(5), in particular the one-`Runs` `psiOK` assembly, an inhabited
  guard bundle and the exact E43 theorem, are not done.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  `Noisy5BLGuardRAM24` and for `AssemblyP1`; the thirteen registered
  endpoints of `RAM24`/`RAM25` report only
  `[propext, Classical.choice, Quot.sound]`), plus a
  structural, statement-level and mutation check of the parsed declarations
  in the verifier.  No independent review yet.
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 1`, `2 <= L`;
  `gateSmall L (u + 34) n = true` with `6 <= u` (and `gate L u n` for the
  large-`L` branch); word width `width n L`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM24.lean`; the modified chain
  modules `Noisy5BLGuardCost`, `Noisy5BLGuardRAM5`, `Noisy5BLGuardRAM12` to
  `Noisy5BLGuardRAM18`; the three `#print axioms` registrations in
  `AssemblyP1.lean`; [verify_506_guard_q33.py](verify_506_guard_q33.py);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** None new: the q32 note's two failed approaches
  (deriving the strong gate at `u + 34` from `gateSmall`, or reusing
  `sConj_runs` unchanged) are exactly what the `GateFacts` refactor
  bypasses.  Within the chain, dropping `hL : 2 ≤ L` from the generalised
  lemmas broke `omega` steps that need `L >= 1`, so the lemmas keep it.
- **Recommended next packet.** Assemble packet item (2): extend the small
  branch by the common gate, primitivity and `(V)` stages and the `(U')`
  stage of the assembly, prove one `Runs` whose output bit is exactly
  `psiOK` on every branch, and name every intermediate cost; then give a
  `GuardIn20` layout with `SB` depending on `width n L` and the exact E43
  statement.
- **Branch and commit.** `research/506-s50-leanq33-20261218`, based on
  `origin/research/506-s50-leanq32-20261218` (`e76120a1`) with
  `origin/optimal-noisy` merged in.  Lean commits: `010da759` (the
  `GateFacts` refactor, the wrappers and `RAM24`), `7bd7bc88` (note,
  verifier and E43 entry), `da96eaf7` (the `psiOK` interface lemmas),
  `a52dcf43` (the scratch-below layout is satisfiable),
  `ee1003d9` (`GuardIn20High` and the ported `(BND)`/`L`-conditional chain)
  and `7641dd95` (the accumulator/scratch clash at the fixed `SB`);
  `7e43978c` adds the status section and the `origin/optimal-noisy` merge.

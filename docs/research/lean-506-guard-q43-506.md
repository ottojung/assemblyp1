# Operational word-RAM refinement of the whole guard assembly, part 17: the bundle after the pass and the explicit total constant (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM37.lean`; `GuardIn20W` and `SupIn` are
re-established after the proved preprocessing pass and the assembled program
has an explicit total cost constant, while the remaining derived tables are
still prepared inputs and E43 stays OPEN**.  Session 50, 2026-12-20, branch
`research/506-s50-leanq43-20261220`, based on `origin/optimal-noisy` (tip
`04426dd9`).  Exactly `epsilon = 1/20`; no other noise rate is considered.
No milestone completion, `(GUARD)`, Theorem SG/SP or general lower bound is
claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q42-506.md](lean-506-guard-q42-506.md) and its
review [lean-506-guard-q42-review-506.md](lean-506-guard-q42-review-506.md)
(PASS with repairs R1-R4; E43 stays OPEN),
[lean-506-guard-q41-506.md](lean-506-guard-q41-506.md),
[lean-506-guard-q40-506.md](lean-506-guard-q40-506.md),
[lean-506-guard-q39-506.md](lean-506-guard-q39-506.md),
[lean-506-guard-q38-506.md](lean-506-guard-q38-506.md),
[lean-506-guard-q37-506.md](lean-506-guard-q37-506.md),
[lean-506-guard-q36-506.md](lean-506-guard-q36-506.md),
[lean-506-guard-q35-506.md](lean-506-guard-q35-506.md),
[lean-506-guard-q34-506.md](lean-506-guard-q34-506.md),
[lean-506-guard-q33-506.md](lean-506-guard-q33-506.md) and
[lean-506-guard-q32-506.md](lean-506-guard-q32-506.md).  The clean
operational model is that of `AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier: [verify_506_guard_q43.py](verify_506_guard_q43.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations instead of matching by substring and rejects a
statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Build the letter accumulators, the `(Q)` table and the derived scratch constants in-program with `Runs`/spec, and carry `e43_runsW` through them | **PARTIAL.**  The genome copy and the count table are the only derived tables built in-program (q42's `preCodeW_runs`, `30 L + 43` steps); this packet carries that pass through both input bundles (`preCodeW_guard_runs`).  The accumulators, `(Q)` and the scratch constants are still prepared inputs (Section 2). |
| (2) Assemble `GuardIn20W` after `preCodeW` (the memory frame of the pass must preserve the bundle's fields) | **DONE.**  `guardIn20W_frame` rebuilds all 44 fields from the q42 frame, the two built tables and the register frame; `supIn_frame` does the same for `SupIn`; `preCodeW_guard_runs` assembles both after the pass. |
| (3) Prove the exact E43 theorem with an explicit total `C` covering preprocessing and output | **DONE for the assembled program under the bundle precondition.**  `e43_total_runsW`: `Runs (preCodeW; e43CodeW) st t (1 + (30 L + 43) + K)`, `K <= 800008 (nL + 1)`, output `psiOK`; `e43_total_boundW`: the same run with `K <= 800045 (nL + 1)`; `e43_total_runsW_at`: the instance at `guardState`.  The proof is `e43_after_pre_runs` applied to the pass. |
| (4) What must remain a prepared input | The letter accumulators `hAcc`, the `(Q)` table `hQTab` and the scratch constants at `SBw + k` (plus `B2` at cell `2`), Section 2.  E43 stays OPEN as the milestone item. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `preserves_block_append`,
`preserves_preSetupW_zero`, `preserves_preSetupW_one`,
`preserves_innerCode_zero`, `preserves_innerCode_one`,
`preserves_preCodeW_zero`, `preserves_preCodeW_one`,
`regVal_zero_one_of_runs`, `mem_eq_of_memVal_eq`, `frame_below_cb`,
`frame_above_SBw`, `frame_scratch`, `readsFlat_frame`, `genomeFlat_frame`,
`accMem_frame`, `qTabMem_frame`, `DataDisj.cbGBase`, `DataDisj.cbGb`,
`DataDisj.cbRb`, `DataDisj.cbQBase`, `h5_lt_width`, `guardIn20W_frame`,
`supIn_frame`, `preCodeW_guard_runs`, `e43_total_runsW`,
`e43_total_boundW` and `e43_total_runsW_at`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM37.lean` contains:

* **The register frame.** `preserves 0 (preCodeW n L)` and
  `preserves 1 (preCodeW n L)`: the setup loads only into `rCnt`, `rPtr`,
  `rBase`, `rJ`, `rK`, `rOne`, `rTmp`, `rAdr` (and the `ldList` scratch
  `rLdTmp = 30`), the copy body writes `rAdr`, `rA`, `rAdr2`, `rJ`, `rK`, the
  reload writes `rPtr`, and `innerCode` writes the library registers, never
  `0` or `1`.  Each block is checked by the kernel-reducible
  `preserves_block ... (by decide)` over the concrete instruction lists;
  `preserves_block_append` splits `preSetupW = ldList ... ++ preTailW`.
  `regVal_zero_one_of_runs` turns a `Runs` of the pass into equality of the
  register values `0` and `1` (they hold `n` and `L`).
* **The memory frame at region predicates.** `PassFrame st t gBase cb` is the
  q42 frame in the exact shape of `preCodeW_runs`.  `frame_below_cb` and
  `frame_scratch` (via `frame_above_SBw`) discharge it for the low cells
  `0..4` and for the scratch cells `SBw + k`, `k < 32`.  Then
  `readsFlat_frame`, `genomeFlat_frame`, `accMem_frame` and `qTabMem_frame`
  transport the four region predicates of the bundle (`ReadsFlat`,
  `GenomeFlat`, `AccMem`, `QTabMem`) across the frame, at the Word level
  (`mem_eq_of_memVal_eq`).
* **The disjointness bundle.** `DataDisj n L u cb gBase qbase rb gb` collects
  the address facts the frame needs: `5 <= cb`, `cb <= nL`,
  `nL + 4 <= qbase`, `gBase + L <= gb`, `gBase + L <= rb`,
  `nL + 12 <= gBase`, `qbase + 9 GQ u <= gBase` and `gBase + L <= SBw n L`.
  It derives `cb + 4` below `gBase`, `gb`, `rb` and `qbase`.
* **The bundle after the pass.** `guardIn20W_frame` takes
  `GuardIn20W st ...` plus the frame, the built `GMem`/`CntMem` and the
  register equalities, and returns `GuardIn20W t ...` field for field: the
  20 scalar cells (addresses `0`, `1`, `3`, `4` and `SBw + {0..5, 7..16}`),
  the four region predicates, the two built tables, the two register facts
  `hN`/`hL` and the 16 parameter facts (which are unchanged).  `supIn_frame`
  does the same for the 10 fields of `SupIn`.
* **The assembled pass.** `preCodeW_guard_runs`: from `LayoutW n L u`,
  `0 < L`, `17 <= nL`, `GuardIn20W st` and `SupIn st` at the concrete layout
  `(rbW, gbW, cbW, gBaseW, qBaseW, bndBaseW)`, the pass runs in exactly
  `30 L + 43` steps and leaves `GuardIn20W` and `SupIn` true.  The `DataDisj`
  instance is discharged from `LayoutW` (`hg_SB`, `hrbSB`, `hgbSB`,
  `hRbW`, `hGbW`, `hnL12_SB`) plus `cbW = 17` and `qBaseW = nL + 16`.
* **E43 with the pass.** `e43_total_runsW` applies `e43_after_pre_runs` to
  the pass: from `GateFacts n L u`, `2 <= L`, `3 <= u`, `6 <= u`, the gate
  and both bundles at the concrete layout,
  `Runs (preCodeW n L; e43CodeW n L) st t (1 + (30 L + 43) + K)` with
  `K <= 800008 (nL + 1)` and the `psiOK` output.
  `e43_total_boundW` folds the pass cost into the explicit total constant:
  `800045 (nL + 1)` (using `n >= 1`, `L >= 2` and
  `30 L + 44 <= 37 (nL + 1)`).  `e43_total_runsW_at` instantiates both at
  `guardState` through `guardIn20W_at` and `supIn_at`.

## 2. What remains prepared, and why

| Table | Bundle field | State |
|---|---|---|
| flat reads, genome | `hReads`, `hGenome` | raw input (nothing to build) |
| genome copy | `hGMem : GMem st gBase g` | **BUILT** (`preCodeW_runs`) |
| count table | `hCnt : CntMem st cb (readCount g)` | **BUILT** (`preCodeW_runs`) |
| letter accumulators | `hAcc : AccMem st (nL+4) (nL+8) (letterSum rr) (letterSqSum rr)` | not built (only preserved by the frame) |
| `(Q)` table | `hQTab : QTabMem st qbase n L u rr` | not built |
| scratch constants | `hCb hGBase ... hOne hBndBase ... ` and `B2` | not built |

Why these are still prepared inputs:

* **Letter accumulators.**  The library does contain a proved accumulator
  pass, `letterPass_runs` (`AssemblyP1/Noisy5BLGuardRAM.lean`): from
  `ReadsFlat s rb r` and a zero count table and zero accumulators it builds
  `AccMem t (rb + nL + 4) (rb + nL + 8) ...` in
  `16 (nL) + 136 n + 13` steps.  Its accumulator base is tied to the *read*
  base `rb` (`rb + nL + 4`), while `GuardInW.hAcc` lives at `nL + 4`, and the
  concrete layout has `rb` far above `SBw`.  Reusing it would need either a
  variant of the theorem at an arbitrary accumulator base or a relocation of
  the reads, both a separate formalization.  The pass of this packet only
  *preserves* `AccMem`.
* **`(Q)` table.**  `QTabMem` is a per-group record over `GQ u` groups
  (`9 GQ u` words); building it needs a loop over the reads with a
  monotonically moving group pointer, and the per-read letter counts, which
  is the accumulators' inner work again.  No `Runs` theorem for it exists.
* **Scratch constants.**  `3481 L`, `59 L`, `bT L u`, `bDen n L`, `GB L`,
  `0`, `1`, `L` are closed arithmetic, but `B2 = 2 * 56 ^ (L - 1)` needs an
  exponentiation loop with `L - 1` multiplications; there is no proved
  `Runs` for that loop in the library.

Each of these is a real `O(nL)` algorithm (or `O(L)`), so the complexity
statement is not in doubt; what is missing is the formal `Runs` proof, not a
mathematical obstruction.  Because they are inputs of the bundle, the
composite theorem of this packet is about the guard *given* those prepared
tables: its explicit constant covers the pass, the sequencing and the guard,
not the preprocessing of the tables themselves.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet
proves the bundle-level assembly after a real pass and the explicit total
constant `800045` for `preCodeW; e43CodeW`, so the preprocessing cost is no
longer an unbound parameter *for that pass*; the other derived tables are
still not built, so the milestone item remains open.

STATUS: <<E43 stays OPEN: Noisy5BLGuardRAM37 carries GuardIn20W and SupIn through the proved pass preCodeW (30 L + 43 steps) and composes it with the guard, giving Runs (preCodeW; e43CodeW) st t (1 + (30 L + 43) + K) with K <= 800008 (nL + 1) and the explicit total constant 800045; but the letter accumulators, the (Q) table and the scratch constants are still prepared inputs of the bundle, so the E43 theorem including their preprocessing is not proved.>>

## 4. What the verifier checks

[verify_506_guard_q43.py](verify_506_guard_q43.py) parses the sources
(comments stripped, whitespace normalised) and checks the pinned declarations
by exact comparison of their normalised text (the few auxiliary `in` checks
only look for fragments of an already pinned statement):

* the exact whole-statement declarations of every theorem of
  `Noisy5BLGuardRAM37` (binders and type up to the proof), the exact body of
  `PassFrame` and the exact fields of `DataDisj`, with a completeness check
  that rejects a new unpinned declaration of any form (theorem, lemma, def,
  abbrev, structure, instance, example, whatever its modifiers or
  indentation);
* the cost expressions parsed out of the statements: exactly
  `30 * L + 43` steps of the pass in `preCodeW_guard_runs`, exactly
  `1 + (30 * L + 43) + K` and `K <= 800008 * (n * L + 1)` in
  `e43_total_runsW`, and `K <= 800045 * (n * L + 1)` in
  `e43_total_boundW`, plus the `psiOK` output tail;
* that the pass theorem concludes both `GuardIn20W` and `SupIn`, and that
  the bundle lemma's conclusion is a `GuardIn20W` at the final state;
* that the register frame names registers `0` and `1` (and no other) and the
  module never mentions the fixed `SB` (only `SBw`);
* the exact ordered registration list of the `RAM37` lines in
  `AssemblyP1.lean`;
* no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in the module;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note's Section 3, the `STATUS` quote
  is the one in Section 3 and the `LABEL` is still `OPEN`;
* a mutation suite (statement-level cost, constant, bundle-field, frame and
  register mutations, a definition mutation, registration mutations,
  gap-map mutations, and note mutations) is rejected.

It prints `OK: 1046 checks, 28 mutations rejected`.  It checks no proof
term; those are checked by `lake build`.

## Ledger

- **Question.** Can `GuardIn20W` and `SupIn` be carried through the proved
  preprocessing pass and the E43 bound be closed with an explicit total
  constant, and which derived tables still have to be prepared inputs?
- **Result.** Yes for the carry and the explicit constant: `guardIn20W_frame`
  and `supIn_frame` rebuild both bundles after `preCodeW`, `preCodeW_guard_runs`
  assembles the exactly `30 L + 43`-step pass, and `e43_total_runsW` /
  `e43_total_boundW` / `e43_total_runsW_at` give
  `Runs (preCodeW; e43CodeW)` with `800045 (nL + 1)` as the total bound and
  the `psiOK` output.  The letter accumulators, the `(Q)` table and the
  scratch constants (including `B2`) remain prepared inputs, so E43 stays
  OPEN as the milestone item.
- **Epistemic class.** Kernel-checked Lean for the module (`lake build
  --wfail` clean for `AssemblyP1.Noisy5BLGuardRAM37` and for `AssemblyP1`;
  every new endpoint reports only subsets of
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  statement-level check of the parsed declarations in the verifier.
  Independently reviewed in
  [lean-506-guard-q43-review-506.md](lean-506-guard-q43-review-506.md)
  (PASS with repairs; the repairs are documentation and verifier changes on
  the review branch, no Lean statement changed).
- **Assumptions.** Exactly `epsilon = 1/20`; in the assembled statements the
  concrete layout `LayoutW n L u`, `0 < L`, `17 <= nL` (only for the pass
  theorem, where the q42 statement carries it), and at the E43 level
  `GateFacts n L u`, `2 <= L`, `3 <= u`, `6 <= u` and the gate.  The bundles
  carry their own fields (Section 2 for the prepared inputs).
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM37.lean`, the registrations in
  `AssemblyP1.lean`, [verify_506_guard_q43.py](verify_506_guard_q43.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) Applying the library's `letterPass_runs` to
  build the accumulators: its accumulator base is `rb + nL + 4`, not
  `nL + 4`, so it does not match the bundle at the concrete layout.  (b)
  Reusing `preCodeW_runs` without `h17 : 17 <= nL`: the hypothesis is part of
  the reviewed statement even though the proof never uses it, so the wrapper
  carries it.  (c) Building the whole `RAM22`-`RAM36` chain in one Lake
  invocation was SIGKILLed (OOM in the shared cgroup); one module per
  invocation succeeded.
- **Recommended next packet.** Build the letter accumulators at `nL + 4`
  (a variant of `letterPass_runs` with an arbitrary accumulator base, or a
  new outer loop) and then the `(Q)` table; afterwards the scratch constants
  with the `56^(L-1)` exponentiation loop, and finally drop the prepared
  inputs from `GuardIn20W` to close E43.
- **Branch and commit.** `research/506-s50-leanq43-20261220`, based on
  `origin/optimal-noisy` (`04426dd9`).

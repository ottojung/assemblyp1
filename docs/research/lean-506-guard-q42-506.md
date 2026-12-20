# Operational word-RAM refinement of the whole guard assembly, part 16: a real genome pass and the count table (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM36.lean`; two of the derived tables are now
built by a proved in-program pass, and E43 stays OPEN**.  Session 50,
2026-12-20, branch `research/506-s50-leanq42-20261220`, based on
`origin/optimal-noisy`.  Exactly `epsilon = 1/20`; no other noise rate is
considered.  No milestone completion, `(GUARD)`, Theorem SG/SP or general
lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q41-506.md](lean-506-guard-q41-506.md) and its
review [lean-506-guard-q41-review-506.md](lean-506-guard-q41-review-506.md)
(PASS with repairs R1-R2; E43 stays OPEN), and the earlier notes
[lean-506-guard-q40-506.md](lean-506-guard-q40-506.md),
[lean-506-guard-q39-506.md](lean-506-guard-q39-506.md),
[lean-506-guard-q38-506.md](lean-506-guard-q38-506.md),
[lean-506-guard-q37-506.md](lean-506-guard-q37-506.md),
[lean-506-guard-q36-506.md](lean-506-guard-q36-506.md),
[lean-506-guard-q35-506.md](lean-506-guard-q35-506.md),
[lean-506-guard-q34-506.md](lean-506-guard-q34-506.md),
[lean-506-guard-q33-506.md](lean-506-guard-q33-506.md) and
[lean-506-guard-q32-506.md](lean-506-guard-q32-506.md) with the reviews
[lean-506-guard-q32-q33-review-506.md](lean-506-guard-q32-q33-review-506.md).
The clean operational model is that of `AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier: [verify_506_guard_q42.py](verify_506_guard_q42.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations instead of matching by substring and rejects a
statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Build the derived tables inside the guard program in `O(nL)` and carry `e43_runsW` through them | **PARTIAL - REAL PASS PROVED.**  `preCodeW n L` now runs a real genome pass: the setup (`preSetupW_runs`, 35 steps), a countdown copy loop (`preCopy_step`, `copyLoop_runs`, `14 (L - k) + 1` steps from `k`), a pointer reload, and the existing counting loop `innerCode` (`innerCode_runs`, `16 L + 1` steps).  `preCodeW_runs` composes them: `30 L + 43` steps in total, and it leaves `GMem` at `gBase` (the genome copy), `CntMem` at `cb` with the genome letter counts, the genome region and the letter accumulators unchanged, and changes nothing outside `[gBase, gBase+L)` and `[cb, cb+4)`.  The letter accumulators, the `(Q)` table and the scratch constants are still prepared inputs, and the `GuardIn20W` bundle is not assembled after the pass. |
| (2) State and prove the E43 theorem exactly, covering preprocessing and output | **NOT DONE.**  The q41 composition theorem `e43_after_pre_runs` is unchanged; an explicit total `C` for preprocessing plus the guard needs the `GuardIn20W` bundle at the end of the pass, which is not proved. |
| (3) Reusable proof infrastructure | **DONE.**  `CopyInv` (the copy-loop invariant with the two-interval frame), `mem_store`, `regVal_execBlock_of_preservesB` (register carries from the kernel-reducible `preservesB` check), `memVal_eq_of_mem`, `gMem_of_memVal`. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `preSetupW_runs`, `preCopy_step`, `copyLoop_runs`,
`preCodeW_runs`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM36.lean` contains:

* The pass: `preTailW` (11 instructions: zero the four count cells, start
  `rJ = 0`, `rK = L`), `preSetupW n L` (the three base loads via `ldList`
  plus `preTailW`), `preCopyBodyW` (6 instructions: load `g (rJ)`, store it
  at `gBase + rJ`, advance `rJ`, decrement `rK`) and
  `preCodeW n L = preSetupW; loop rK preCopyBodyW; mov rPtr rBase; innerCode`.
  All registers are the library registers of `Noisy5BLGuardRAM` (so the
  pass feeds `innerCode` directly), plus two scratch registers `rK = 21` and
  `rT = 12` that `innerCode` never touches.
* `preSetupW_runs`: the 17-instruction setup runs in 35 steps, loads
  `cb, gBase, gb` from `SBw + 0`, `SBw + 1`, `cellGb`, zeroes `cb..cb+3`
  (`update4_zero`), starts `rJ = 0`, `rK = L`, and frames the memory outside
  `[gBase, gBase) ∪ [cb, cb+4)` - i.e. outside the count table.
* `CopyInv st0 st L gb cb gBase g k`: `k <= L`, `rJ = k`, `rK = L - k`,
  the bases, `GenomeFlat`, the copied prefix `gBase + j = g j` for `j < k`,
  and the frame `st.mem = st0.mem` outside `[gBase, gBase+k)`.  Unlike q41's
  `PreInv` the loop counter is a countdown `rK` that the body
  *decrements*, so the loop terminates (`Runs.done` at `rK = 0`).
* `preCopy_step`: one iteration in 13 steps re-establishes the invariant at
  `k + 1` (the store at `gBase + k` is the only memory write of the body).
* `copyLoop_runs`: the countdown loop from the invariant at `k` runs
  `14 (L - k) + 1` steps and ends with the invariant at `L` and `rK = 0`.
* `preCodeW_runs`: the assembled pass,
  `Runs (preCodeW n L) st t (30 L + 43)` with `GMem t gBase g`,
  `CntMem t cb (fun a => readCount g a)`, `GenomeFlat t gb g`,
  `AccMem t (nL+4) (nL+8) (letterSum rr) (letterSqSum rr)` and the frame
  outside `[gBase, gBase+L)` and `[cb, cb+4)`.

The count table is the existing `innerCode` of
`AssemblyP1/Noisy5BLGuardRAM.lean` (`innerCode_runs`, `16 L + 1` steps),
applied to the genome `g` as the read and to `gb` as its flat base: the
genome region is already flat (`GenomeFlat`), so no separate counting proof
was needed.  `rPtr` is reloaded from `rBase` (one `mov`) because the copy
loop moved it.

## 2. What remains, and why

The remaining derived tables are still prepared inputs of `GuardIn20W`
(listed in [lean-506-guard-q40-506.md](lean-506-guard-q40-506.md) Section 3):

| Table | Bundle field | State |
|---|---|---|
| flat reads, genome | `hReads`, `hGenome` | raw input (nothing to build) |
| genome copy | `hGMem : GMem st gBase g` | **BUILT** (`preCodeW_runs`) |
| count table | `hCnt : CntMem st cb (readCount g)` | **BUILT** (`preCodeW_runs`) |
| letter accumulators | `hAcc : AccMem st (nL+4) (nL+8) (letterSum rr) (letterSqSum rr)` | not built (preserved only) |
| `(Q)` table | `hQTab : QTabMem st qbase n L u rr` | not built |
| scratch constants | `hCb hGBase ... hOne hBndBase ... ` and `B2` | not built |

Why the bundle is not assembled yet: `GuardIn20W` has 44 fields, each a fact
about a specific address of the memory.  After the pass the memory agrees
with the start memory outside the two written intervals, so every field
except `hGMem` and `hCnt` is preserved, but proving that field by field
(and the exponentiation loop for `B2`) is a separate, sizable formalization
that this packet did not finish.  Only then does `e43_after_pre_runs` yield
an explicit total `C`.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet
proves a real `O(L)` preprocessing pass with explicit cost `30 L + 43`
(for the genome copy and the count table) and nothing new about the rest of
the preprocessing; the guard's own cost `800008 (nL + 1)` remains the q40
theorem `e43_runsW` (over `GuardIn20W` plus `SupIn`) with its concrete
instance `e43_runsW_at`.

STATUS: <<E43 stays OPEN: Noisy5BLGuardRAM36 builds the genome copy (GMem) and the count table (CntMem) in one pass of the guard program (preCodeW_runs: 30 L + 43 steps, including the 16 L + 1-step counting loop innerCode), with an explicit frame outside [gBase, gBase+L) and [cb, cb+4); but the letter accumulators, the (Q) table and the scratch constants are still prepared inputs, and the GuardIn20W bundle is not assembled after the pass, so the E43 theorem covering preprocessing and output is not proved.>>

## 4. What the verifier checks

[verify_506_guard_q42.py](verify_506_guard_q42.py) parses the sources
(comments stripped, whitespace normalised) and checks, by exact comparison
of the normalised declarations (no substring matching):

* the exact bodies of `preTailW`, `preSetupW`, `preCopyBodyW` and
  `preCodeW`, and the exact fields of `CopyInv`;
* the exact whole statements of `preTailW_length`, `preSetupW_length` and
  `preCopyBodyW_length`;
* the exact cost `13` of `preCopy_step`'s `Runs`, the exact cost
  `14 * (L - k) + 1` of `copyLoop_runs`, and the exact cost `30 * L + 43`,
  cost bound, `GMem`/`CntMem`/`GenomeFlat`/`AccMem` conclusions and frame of
  `preCodeW_runs`, plus its hypothesis list (so an added or removed
  hypothesis is caught);
* that `preCodeW` ends in `innerCode`, so the count table is the library
  loop;
* the exact ordered registration list of the `RAM36` lines in
  `AssemblyP1.lean`;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in the module;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note's Section 3, and the `STATUS`
  quote is the one in Section 3;
* a mutation suite (statement-level, definition, structure, abbreviation,
  registration, gap-map, label and note mutations) is rejected.

It checks no proof term; those are checked by `lake build`.

## Ledger

- **Question.** Can the derived tables (count table, letter accumulators,
  `(Q)` table, genome copy, scratch constants) be built inside the guard
  program in `O(nL)` so that `e43_runsW` carries through them and E43 closes
  with an explicit constant?
- **Result.** Partially: the genome copy and the count table are now built by
  a proved pass `preCodeW` in `30 L + 43` steps (`preCodeW_runs`), with the
  explicit frame outside the two written intervals.  The other tables and
  the `GuardIn20W` assembly remain open, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for the module (`lake build`
  clean; every new endpoint reports only subsets of
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  statement-level check of the parsed declarations in the verifier.
  Independently reviewed in
  [lean-506-guard-q42-review-506.md](lean-506-guard-q42-review-506.md)
  (§Overall: PASS with repairs R1-R4, documentation and verifier only).
- **Assumptions.** Exactly `epsilon = 1/20`; in `preCodeW_runs` the layout
  `LayoutW n L u`, `0 < L`, `17 <= nL`, `cb <= nL`, `cb + 4 <= gBase`,
  `gBase + L <= gb`, `gb + L < 2^width`, `nL + 12 <= gBase`, the scratch
  cells `SBw+0 = cb`, `SBw+1 = gBase`, `cellGb = gb`, `rL = L`, the genome
  region `GenomeFlat` and the accumulators `AccMem`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM36.lean`, the registrations in
  `AssemblyP1.lean`, [verify_506_guard_q42.py](verify_506_guard_q42.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) A 10-instruction body that both copies and
  increments the counters in one loop: the single-theorem proof of its
  invariant exceeded the kernel memory budget and was SIGKILLed; splitting
  it and reusing the proved `innerCode` for the counting half removed the
  expensive arithmetic.  (b) The q41 loop counter started at zero while the
  body incremented it; the countdown `rK` fixes termination.  (c) Writing
  the register carries as `regVal_execBlock_of_preserves ... (by decide)`
  hit `maxRecDepth`; the `preservesB` boolean check of q41 reduces in the
  kernel (`regVal_execBlock_of_preservesB`).  (d) A Lake build of the whole
  `RAM22`-`RAM34` chain in one invocation was SIGKILLed (OOM in the shared
  cgroup); one module per invocation succeeded.
- **Recommended next packet.** Assemble `GuardIn20W` field by field from
  the frame of `preCodeW_runs` (a `GuardIn20W.of_tables` lemma), then apply
  `e43_after_pre_runs` with `pre := preCodeW` to obtain the explicit total
  `C`; afterwards build the accumulators, `(Q)` and the scratch constants
  (including the `56^(L-1)` exponentiation loop).
- **Branch and commit.** `research/506-s50-leanq42-20261220`.

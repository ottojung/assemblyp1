# Operational word-RAM refinement of the whole guard assembly, part 18: the letter pass at the guard's bases (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM38.lean`; the letter pass is generalised to
arbitrary count/sum/square bases and instantiated at the guard's own bases
(`cb = 17`, sums at `n L + 4`, square sums at `n L + 8`), so the accumulator
predicate is built by a proved `Runs`; the register setup and the assembly
into the bundle are not yet done and E43 stays OPEN**.  Session 50,
2026-12-20, branch `research/506-s50-leanq44-20261220` (based on
`origin/optimal-noisy`, `0ada5dab` at creation, with `f9314792` merged at
its tip); the review branch `research/506-s50-leanq44chk-20261220` merges
`origin/optimal-noisy` at `12a59cc1`.  Exactly `epsilon = 1/20`; no other
noise rate is considered.  No milestone completion, `(GUARD)`, Theorem SG/SP
or general lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q43-506.md](lean-506-guard-q43-506.md) and its
review [lean-506-guard-q43-review-506.md](lean-506-guard-q43-review-506.md)
(PASS with repairs R1-R4; E43 stays OPEN),
[lean-506-guard-q42-506.md](lean-506-guard-q42-506.md),
[lean-506-guard-q41-506.md](lean-506-guard-q41-506.md),
[lean-506-guard-q40-506.md](lean-506-guard-q40-506.md),
[lean-506-guard-q39-506.md](lean-506-guard-q39-506.md) and the earlier
q-notes.  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier: [verify_506_guard_q44.py](verify_506_guard_q44.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations instead of matching by substring and rejects a
statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Build the letter accumulators at `n L + 4` with `Runs`/spec | **PARTIAL.**  `letterPassAt_runs` proves the letter pass at arbitrary count/sum/square bases disjoint from the read region; `letterPassAt_concrete` instantiates it at `cb = 17`, sums at `n L + 4`, square sums at `n L + 8` under `LayoutW` and `UWordFits` and concludes `AccMem t (n L + 4) (n L + 8) (letterSum rr) (letterSqSum rr)` in `16 (n L) + 136 n + 13` steps.  The four-cell zeroing block `zero4_runs` is also proved.  The register setup (loading the bases from the bundle cells), the zeroing of the scratch cells and the assembly with `preCodeW` are not yet done (Section 2). |
| (2) The `(Q)` table in-program | Not done; still a prepared input. |
| (3) The scratch constants with the `56^(L-1)` loop | Not done; still prepared inputs. |
| (4) Close E43 | Not done: E43 stays OPEN. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `outerBody_runs_disj`, `ReadsMem_frame_disj`,
`letterPassAt_runs`, `zero4_length`, `zero4_runs`,
`letterPassAt_concrete`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM38.lean` contains:

* **The one-read body at a disjunctive arrangement.**
  `outerBody_runs_disj` is `outerBody_runs` with the hypothesis
  `start + L ≤ cb` replaced by `start + L ≤ cb ∨ cb + 4 ≤ start`.  The
  inner loop `innerCode_runs` already accepts the disjunction; the library
  wrapper only passed the left branch.
* **The read frame at a disjunctive arrangement.**
  `ReadsMem_frame_disj` is `ReadsMem_frame` with, for each of the count
  table, the sums and the square sums, the hypothesis that the region is
  either wholly above or wholly below the reads.
* **The letter pass at arbitrary bases.**  `letterPassAt_runs` is
  `letterPass_runs` with the three bases as parameters (`rb cb sb qb`):
  it runs `letterPass` in `16 (n L) + 136 n + 13` steps from
  `ReadsFlat s rb r`, a zero count table at `cb` and zero accumulators at
  `sb`, `qb`, and leaves `AccMem t sb qb (letterSum r) (letterSqSum r)`,
  the count table zero again, and the register facts.  Its hypotheses are
  the word-size facts it really uses (`L < 2^w`, `rb + n L + L < 2^w`,
  `4 < 2^w`, `n L + L < 2^w`, `n (L L) + L L < 2^w`, `L L < 2^w`,
  `1 < 2^w`), the three disjunctions, the ordering
  `cb + 4 ≤ sb`, `cb + 4 ≤ qb`, `sb + 4 ≤ qb`, and the register bases.
* **The concrete instance.**  `letterPassAt_concrete` discharges every
  bound of `letterPassAt_runs` at `cb = 17`, `sb = n L + 4`,
  `qb = n L + 8` from `LayoutW n L u`, `UWordFits n L` and `17 ≤ n L`
  (the disjunctions hold on their right branch because
  `n L + 12 ≤ SBw n L ≤ rb`).  This is the guard's own accumulator
  predicate (`GuardInW.hAcc`).
* **The four-cell zeroing block.**  `zero4` is the seven-instruction block
  that zeroes `rAdr`, `rAdr+1`, `rAdr+2`, `rAdr+3` (advancing `rAdr`);
  `zero4_runs` proves it in `15` steps and identifies the final memory as
  four `Function.update`s, so `update4_zero` / `update4_zero_other`
  (`Noisy5BLGuardRAM35`) give the zeroed interval and the frame.

The key observation that made the direct accumulator build possible: the
letter pass does not need the count table *above* the reads, only
*disjoint* from them.  The concrete count table `cb = 17` lies below the
read region, which the one-sided library lemmas excluded; with the
disjunctive variants the sums can sit directly at `n L + 4` and
`n L + 8` and no relocation is needed.

## 2. What remains prepared, and why

The remaining pieces of packet item (1) are:

* **The register setup.**  `letterPassAt_runs` takes
  `regVal s rCnt = cb`, `regVal s rSumBase = n L + 4`,
  `regVal s rSqBase = n L + 8` and `regVal s rBase = rb` as inputs.
  At the bundle state these bases are available in the cells
  `SBw + 0` (the count base), `SBw + 3`, `SBw + 4` and `cellRb`, so an
  `ldList` prefix can load them (`ldList_spec` is already proved); that
  prefix is not yet written.
* **The zeroing of the scratch cells.**  `letterPassAt_runs` also takes a
  zero count table at `cb` and zero accumulators at `sb`, `qb` as inputs.
  At the bundle state the count table holds `readCount g` and the
  accumulator cells hold `letterSum rr` / `letterSqSum rr`, so they must be
  zeroed first; `zero4_runs` is the block for that, but the composition is
  not yet proved.
* **The assembly.**  After the pass, `preCodeW` refills the count table and
  the genome copy and preserves the accumulators (`preCodeW_runs`), and the
  bundle `GuardIn20W` can be rebuilt with the new `hAcc`.  That assembly is
  not yet written.

The `(Q)` table and the scratch constants are still prepared inputs for
the reasons recorded in the q43 note (Section 2): no `Runs` theorem for
the per-group `(Q)` loop exists, and `B2 = 2 * 56 ^ (L - 1)` needs an
exponentiation loop.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet
proves the letter-accumulator pass at the guard's bases as a `Runs`
theorem, but the setup, the zeroing and the assembly are still missing and
the `(Q)` table and the scratch constants are still prepared inputs, so
the milestone item remains open.

STATUS: <<E43 stays OPEN: Noisy5BLGuardRAM38 proves letterPassAt_runs (the letter pass at arbitrary count/sum/square bases disjoint from the reads) and letterPassAt_concrete (at cb = 17, sums at n L + 4, squares at n L + 8, building AccMem (letterSum rr) (letterSqSum rr) in 16 (n L) + 136 n + 13 steps), plus the zeroing block zero4_runs; but the register setup, the zeroing of the scratch cells and the assembly into GuardIn20W are not yet proved, and the (Q) table and the scratch constants remain prepared inputs, so the E43 theorem including their preprocessing is not proved.>>

## 4. What the verifier checks

[verify_506_guard_q44.py](verify_506_guard_q44.py) parses the sources
(comments stripped, whitespace normalised) and checks the pinned
declarations by exact comparison of their normalised text:

* the exact whole-statement declarations of every theorem of
  `Noisy5BLGuardRAM38` and the exact body of `zero4`, with a completeness
  check that rejects a new unpinned declaration of any form;
* the exact cost expressions parsed out of the statements:
  `16 * (n * L) + 136 * n + 13` in `letterPassAt_runs` and
  `letterPassAt_concrete`, and `15` in `zero4_runs`;
* the disjunctive arrangement: `outerBody_runs_disj` has
  `start + L ≤ cb ∨ cb + 4 ≤ start` and `letterPassAt_runs` has the three
  disjunctions `rb + n * L ≤ cb ∨ cb + 4 ≤ rb` (and `sb`, `qb`);
* the concrete bases `17`, `n * L + 4`, `n * L + 8` in
  `letterPassAt_concrete`;
* no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in the module;
* the exact ordered registration list of the `RAM38` lines in
  `AssemblyP1.lean`;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE`
  and `STATUS` line, the `NOTE` cites this note's Section 3, the `STATUS`
  quote is the one in Section 3 and the label is still `OPEN`;
* a mutation suite (cost, hypothesis, base, definition, registration,
  gap-map and note mutations) is rejected.

It checks no proof term; those are checked by `lake build`.

## Ledger

- **Question.** Can the letter accumulators be built in-program at
  `n L + 4` with a proved `Runs`, as the first step of dropping them from
  `GuardIn20W` and closing E43?
- **Result.** Partially: `letterPassAt_runs` generalises the letter pass
  to arbitrary count/sum/square bases disjoint from the reads, and
  `letterPassAt_concrete` builds `AccMem t (n L + 4) (n L + 8)
  (letterSum rr) (letterSqSum rr)` at the guard's bases in
  `16 (n L) + 136 n + 13` steps under `LayoutW` and `UWordFits`; the
  four-cell zeroing block is proved.  The register setup, the zeroing and
  the assembly are not yet done, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for the module (`lake build
  --wfail` clean for `AssemblyP1.Noisy5BLGuardRAM38` and for
  `AssemblyP1`; every new endpoint reports only subsets of
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  statement-level check of the parsed declarations in the verifier.  Not
  reviewed in this packet.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); in
  `letterPassAt_concrete` the concrete layout `LayoutW n L u`,
  `UWordFits n L` and `17 ≤ n L`, plus the register bases.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM38.lean`, the registrations in
  `AssemblyP1.lean`, [verify_506_guard_q44.py](verify_506_guard_q44.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) Applying the library `letterPass_runs`
  directly at the concrete layout: its accumulator base is `rb + n L + 4`,
  and with the count table at `rb + n L` that is exactly the genome copy
  at `gb`; with the count table at `cb = 17` its one-sided frame lemmas
  (`ReadsMem_frame`, `outerBody_runs`) require the reads below the count
  table, which is false.  (b) A fully general `zero4` over a symbolic
  register: the `preserves` side conditions contain the register variable
  and `decide` cannot close them; the fixed `rAdr`-addressed block avoids
  this.  (c) Building `RAM22`-`RAM37` in one Lake invocation: the stale
  copied artifacts made Lake rebuild thirteen modules in parallel and the
  build was SIGKILLed; one module per invocation succeeded.
- **Recommended next packet.** Finish item (1): the `ldList` register
  setup from `SBw + 0`, `SBw + 3`, `SBw + 4`, `cellRb`, the zeroing of the
  count table and accumulator cells with `zero4_runs`, and the assembly
  with `preCodeW` rebuilding `GuardIn20W` with the new `hAcc`; then the
  `(Q)` table and the `56^(L-1)` loop.
- **Branch and commit.** `research/506-s50-leanq44-20261220`, based on
  `origin/optimal-noisy` (`0ada5dab` at creation, `f9314792` merged at its
  tip); reviewed on `research/506-s50-leanq44chk-20261220`, which merges
  `origin/optimal-noisy` at `12a59cc1`.

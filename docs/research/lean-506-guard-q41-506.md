# Operational word-RAM refinement of the whole guard assembly, part 15: the derived-table preprocessing frontier (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM35.lean`; the preprocessing of the derived
tables is not built, and E43 stays OPEN**.  Session 50, 2026-12-19, branch
`research/506-s50-leanq41-20261219`, based on `origin/optimal-noisy` (tip
`074d6957`).  Exactly `epsilon = 1/20`; no other noise rate is considered.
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

Predecessors: [lean-506-guard-q40-506.md](lean-506-guard-q40-506.md) and its
review [lean-506-guard-q40-review-506.md](lean-506-guard-q40-review-506.md)
(PASS with repairs R1-R2; E43 stays OPEN), [lean-506-guard-q39-506.md](lean-506-guard-q39-506.md),
[lean-506-guard-q38-506.md](lean-506-guard-q38-506.md),
[lean-506-guard-q37-506.md](lean-506-guard-q37-506.md),
[lean-506-guard-q36-506.md](lean-506-guard-q36-506.md),
[lean-506-guard-q35-506.md](lean-506-guard-q35-506.md),
[lean-506-guard-q34-506.md](lean-506-guard-q34-506.md),
[lean-506-guard-q33-506.md](lean-506-guard-q33-506.md) and
[lean-506-guard-q32-506.md](lean-506-guard-q32-506.md).  The clean
operational model is that of `AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier: [verify_506_guard_q41.py](verify_506_guard_q41.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations instead of matching by substring and rejects a
statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Build the derived tables (count table, letter accumulators, `(Q)` table, derived scratch constants) inside the guard program in `O(nL)` and carry `e43_runsW` through them | **NOT DONE.**  All prepared inputs remain inputs of the bundle (the count table, letter accumulators, `(Q)` table, genome copy and scratch constants, plus the raw read/genome regions; Section 2).  No table-building program is proved. |
| (2) State and prove the E43 theorem exactly, covering preprocessing and output | **PARTIAL.**  `e43_after_pre_runs` proves that the preprocessing cost is *additive*: if any program `pre` runs from `st` to `mid` in `Kpre` steps and `mid` satisfies the guard bundle, then `pre; e43CodeW n L` computes `psiOK` in `1 + Kpre + K` steps with `K <= 800008 (nL + 1)`.  The preprocessing program itself is a parameter, so no explicit `C` for the total is available and the milestone theorem is not proved. |
| (3) Reusable proof infrastructure for the table builds | **DONE.**  `OutFrame`/`OutFrame_step` (a memory frame for two written intervals), `preservesB`/`decide_preservesInstr`/`all_decide_preserves_eq` (register-preservation side conditions that reduce in the kernel without the `Fin` typeclass stack), `update4_zero`/`update4_zero_other` (a four-store zero block), `prefixCount_le`. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `e43_after_pre_runs`, `OutFrame_step`,
`all_decide_preserves_eq`, `update4_zero`, `prefixCount_le`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM35.lean` contains:

* `OutFrame s t A k B m`: the memory `t` agrees with the memory `s` on every
  address below `2 ^ w` outside the two intervals `[A, A+k)` and
  `[B, B+m)`; `OutFrame_refl` and `OutFrame_step` (two stores, one inside
  each interval, keep the frame and extend the first interval by one).  This
  is the invariant shape a table-building loop needs: the table region and
  the source region grow, everything else is untouched.
* `preservesB r i`, the register-preservation test as a boolean that the
  kernel reduces by pattern matching on the instruction (no `Fin` typeclass
  stack), `decide_preservesInstr : decide (preservesInstr r i) = preservesB r i`
  and `all_decide_preserves_eq`: a `List.all` of `decide (preservesInstr r i)`
  equals the `all` of `preservesB r`.  This makes the side conditions of
  `regVal_carry` cheap for long instruction spans.
* `update4_zero`/`update4_zero_other`: four zero stores at
  `b, b+1, b+2, b+3` leave zero on the interval and the base memory outside
  it (used to initialize a count table).
* `prefixCount_le g k a : prefixCount g k a <= k`, the count bound the
  table loop needs for its word fits.
* `PreInv`, the intended loop invariant of the genome pass (counters in
  registers, copied prefix, counted prefix, frame).  The loop itself is not
  proved (Section 2).
* `e43_after_pre_runs`: the E43 composition theorem.  Its statement is
  exactly `e43_runsW` with a prefix:

  ```
  (hpre : Runs pre st mid Kpre)
  (hbin : GuardIn20W mid L n u B2 rb gb cb gBase qbase bndBase g rr) ... :
  ∃ t K, Runs (.seq pre (e43CodeW n L)) st t (1 + Kpre + K) ∧
    K ≤ 800008 * (n * L + 1) ∧
    regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)
  ```

  The proof is `Runs.seq hpre (e43_runsW ...)`: the guard's own bound is
  unchanged and the preprocessing cost is added exactly.  In the clean
  word-RAM model this says: the total is `O(Kpre + nL)` with the guard's
  explicit constant, for *any* in-program preprocessing that establishes the
  bundle.

## 2. What remains prepared, and why

The prepared inputs of `GuardIn20W` (all listed in
[lean-506-guard-q40-506.md](lean-506-guard-q40-506.md) Section 3; the
layout facts are the separate hypothesis `hLa`):

| Table | Bundle field | Intended in-program build |
|---|---|---|
| flat reads | `hReads : ReadsFlat st rb rr` | raw input (the reads are the input; nothing to build) |
| genome | `hGenome : GenomeFlat st gb g` | raw input (the genome is the input; nothing to build) |
| genome copy | `hGMem : GMem st gBase g` | one pass over `L`: load `gb+j`, store to `gBase+j`, `O(L)` |
| count table | `hCnt : CntMem st cb (readCount g)` | one pass over `L`: load `gb+j`, increment `cb+a`, `O(L)` |
| letter accumulators | `hAcc : AccMem st (nL+4) (nL+8) (letterSum rr) (letterSqSum rr)` | one pass over `nL` positions for the sums; per read, an inner pass of `L` for the squared counts, `O(nL)` |
| `(Q)` table | `hQTab : QTabMem st qbase n L u rr` | for each read, count its `L` letters once, then add the counts and their squares to the `9 (6u+25)`-word group record of its group; the group pointer moves monotonically, `O(nL + u)` |
| scratch constants | `hCb hGBase hQBase hNL4 hNL8 hU2 hOne hMemL hBndBase hC0v hL59v hBTv hBDenv hGBv hZero hOnev` and `B2` | closed arithmetic on `n, L, u` (`3481*L`, `59*L`, `nL+4`, `nL+8`, `u+2`, `GB L`, `bT L u`, `bDen n L`) plus one exponentiation loop `56^(L-1)` with `O(L)` multiplications |

Each of these is a real algorithm with an `O(nL)` step count, so the
complexity statement is not in doubt; what is missing is the formal `Runs`
proof.  The module builds the first pieces of the genome pass: the frame
predicate (`OutFrame`), the register-carry side conditions
(`preservesB`/`all_decide_preserves_eq`), the count-table initialization
(`update4_zero`) and the loop invariant (`PreInv`).  The remaining work for
that one pass is the setup spec (initializing the four count cells, loading
the bases), the body step and the loop induction - and the loop counter has
to be redesigned first: `preSetup` ends with `.imm rJ 0` and the body
increments `rJ`, so under `Runs.done` the loop exits at once and the pass as
written does nothing (kernel-checked in
[verify_506_guard_q41_review_instance.lean](verify_506_guard_q41_review_instance.lean),
`preCode_loop_exits`).  Starting at `L` would not terminate either while the
body increments; a countdown with `index = L - rJ` (or a separate index
register) is needed.

Why it is not finished in this packet: the proofs are state-level `Runs`
derivations of concrete instruction blocks in the width-generic model, where
addresses are `Word (width n L)` and every fit is an inequality about
`SBw n L = Pw n L ^ 2`.  In this session the setup spec of the genome pass
repeatedly exceeded the kernel's reduction budget: with the default
`maxRecDepth` the memory-equality steps of the 25-instruction setup block hit
the recursion limit, and raising `maxRecDepth` moved the failure to
`whnf`/`isDefEq` heartbeat timeouts, i.e. the reduction is genuinely
expensive, not merely misconfigured.  The parts that do go through are kept
as the infrastructure above.  Apart from the loop-counter redesign above,
this is an unfinished formalization, not a mathematical obstruction: the
`O(nL)` step-count argument itself is not in doubt.

Consequently `e43_after_pre_runs`'s `pre` and `Kpre` are parameters: the
theorem is exactly as strong as "the guard's cost composes with preprocessing"
and no stronger.  Packet item (1) is unchanged from q40.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet proves
the additive composition `e43_after_pre_runs` and nothing new about the
preprocessing itself; the guard's own cost `800008 (nL + 1)` remains the q40
theorem `e43_runsW` (over `GuardIn20W` plus `SupIn`) with its concrete
instance `e43_runsW_at`.

STATUS: <<E43 stays OPEN: Noisy5BLGuardRAM35 proves the reusable frame and register-carry lemmas (OutFrame, preservesB, update4_zero, prefixCount_le) and the composition theorem e43_after_pre_runs, which adds any preprocessing prefix's cost Kpre to the guard's 800008 (nL + 1) bound while keeping the output psiOK; but no derived table is built in-program, so the preprocessing cost is an unbound parameter and the milestone runtime theorem including preprocessing is not proved.>>

## 4. What the verifier checks

[verify_506_guard_q41.py](verify_506_guard_q41.py) parses the sources
(comments stripped, whitespace normalised) and checks, with exact integer
arithmetic:

* the exact whole-statement declarations (binders and type) of every
  theorem of `Noisy5BLGuardRAM35`, the exact bodies of every definition and
  the exact fields of the `PreInv` structure, with a completeness check that
  rejects a new unpinned theorem, definition or structure;
* the exact cost expression `1 + Kpre + K` and output tail of
  `e43_after_pre_runs` parsed out of its statement;
* that the module never mentions the fixed `SB` (only `SBw`);
* the exact ordered registration list of the `RAM35` lines in
  `AssemblyP1.lean`;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in the module;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note's Section 3, and the `STATUS`
  quote is the one in Section 3;
* a mutation suite (statement-level, definition, structure, registration,
  gap-map and note mutations) is rejected.

It prints `OK: 457 checks, 19 mutations rejected`.  The review tried 25
further mutations (cost bound, layout exponent, `hn` strictness, `hu6`,
gate polarity, `B2` exponent, `Kpre`, output polarity, reordered total,
`preSetup`, `preBody`, `PreInv`, `OutFrame`, `update4_zero_other`,
`all_preserves_take_drop`, `decide_preservesInstr`, a new theorem, a new
definition, two registration changes, the E43 `AUDIT`/`NOTE`/`STATUS` and
the note's `STATUS`/`Ledger`): all 25 are rejected.

It checks no proof term; those are checked by `lake build`.

## Ledger

- **Question.** Can the derived tables (count table, letter accumulators,
  `(Q)` table, genome copy, scratch constants) be built inside the guard
  program in `O(nL)` so that `e43_runsW` carries through them and E43 closes
  with an explicit constant?
- **Result.** Not in this packet.  The module proves reusable frame/carry
  infrastructure and the composition theorem `e43_after_pre_runs`
  (`Runs (pre; e43CodeW) st t (1 + Kpre + K)` with `K <= 800008 (nL + 1)` and
  output `psiOK`), so the preprocessing cost is additive and the guard part is
  explicit; no table-building `Runs` is proved and E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for the module (`lake build`
  clean; every new endpoint reports only subsets of
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  statement-level check of the parsed declarations in the verifier.  The
  algorithm sketches of Section 2 are mathematical arguments, not
  formalized.  Independently reviewed in
  [lean-506-guard-q41-review-506.md](lean-506-guard-q41-review-506.md)
  (PASS with repairs R1-R2; the review's kernel-checked instance is
  [verify_506_guard_q41_review_instance.lean](verify_506_guard_q41_review_instance.lean)).
- **Assumptions.** Exactly `epsilon = 1/20`; in `e43_after_pre_runs` the
  same hypotheses as `e43_runsW` (`LayoutW`, the bundles at `mid`, the
  gates, `hB2def`, `hCb1`, `hG6`, `hUw`) plus the arbitrary prefix
  `hpre : Runs pre st mid Kpre`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM35.lean`, the registrations in
  `AssemblyP1.lean`, [verify_506_guard_q41.py](verify_506_guard_q41.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) Proving the genome-pass setup spec (25
  instructions: zero the four count cells, load the bases, start the index)
  with `rfl`-level memory equalities: default `maxRecDepth` is exceeded on
  the multi-instruction memory steps.  (b) Raising `maxRecDepth` to
  2000/4000: the failure moves to `whnf`/`isDefEq` heartbeat timeouts, so
  the reduction cost is intrinsic to the width-generic term, not a bad
  option.  (c) `decide` on register-preservation goals: rejects goals with
  free variables (`n L`); `preservesB` was introduced to make them reduce
  without the `Fin` typeclass stack, and it does, but the memory steps
  remain the bottleneck.  (d) A Lake build of the whole `RAM22`-`RAM34`
  chain in one invocation was SIGKILLed (OOM in the shared cgroup); one
  module per invocation succeeded.
- **Recommended next packet.** Split the table builds into one packet per
  table, starting with the genome copy (no count-table initialization): a
  5-instruction loop body with a single written region, `OutFrame` as the
  invariant, and the base loads via the existing `ldList_spec`.  Then the
  count table (adding `update4_zero` as the initialization), then the letter
  sums, then the per-read squared sums, then `(Q)` and the scratch
  constants; after each, extend `e43_after_pre_runs` with the concrete
  prefix to obtain an explicit total `C`.
- **Branch and commit.** `research/506-s50-leanq41-20261219`, based on
  `origin/optimal-noisy` (`074d6957`).

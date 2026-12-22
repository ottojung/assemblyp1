# A guard bundle without the input genome region and count table
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM50.lean`. It restates the reduced bundle
`GuardIn20W0` as `GuardIn20W1` without the two input fields `hGMem` and
`hCnt`, reproves the four passes that consumed the old bundle against it
(`zeroAll_reduced_runs1`, `letterAcc_reduced_runs1`,
`guardIn20W_frame_of1`, `e43_global_runsW1`), restates the low input layout
as `GuardIn20Pre50` without them, and reproves the setup and the `L <= 17`
branch (`setup_runs50`, `e43_global_runsW_small1`). The `B2` word fit remains
a hypothesis of the general theorem. E43 stays OPEN.**

Session 54, 2026-12-21, branch `research/506-s50-leanq54-20261221`, based on
`origin/optimal-noisy` (`012ebd1f`).  Exactly `epsilon = 1/20`; no other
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

Predecessors: [lean-506-guard-q53-506.md](lean-506-guard-q53-506.md) and its
review [lean-506-guard-q53-review-506.md](lean-506-guard-q53-review-506.md)
(PASS with repairs R-Q53-1..7; E43 stays OPEN), and the earlier q-notes.
The q53 review's recommended next packet is exactly this one.

Companion finite verifier: [verify_506_guard_q54.py](verify_506_guard_q54.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations, the programs and the costs instead of matching
substrings, and rejects a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Drop `hCnt`/`hGMem` by restating a smaller bundle | **Done for the bundle and the four passes.** `GuardInW1` is `GuardInW0` without `hGMem` and `hCnt` (15 fields), and `GuardIn20W1` extends it with the same 25 fields (40 instead of 42). `zeroAll_reduced_runs1`, `letterAcc_reduced_runs1`, `guardIn20W_frame_of1` and `e43_global_runsW1` are proved against it with the same costs and conclusions as in `Noisy5BLGuardRAM45`. The old bundle projects into the new one (`GuardIn20W0.toGuardIn20W1`), and the new one returns to the old whenever the two memories are supplied (`GuardIn20W1.toGuardIn20W0`). |
| (1b) Drop them from the low input layout too | **Done.** `GuardIn20Pre50` keeps the registers `n`, `L`, the low cells `u`, `n`, `rb`, `gb`, the read family and the genome copy, and no longer prepares the genome region or the count table. `setup_runs50` concludes `GuardIn20W1`, `GuardIn20Pre49.toGuardIn20Pre50` shows the old layout is an instance, and `e43_global_runsW_small1` composes the setup with `e43_global_runsW1`. |
| (2) Keep the `B2` fit restricted to `L <= 17` | **Kept.** `e43_global_runsW1` still takes `2 * 56 ^ (L - 1) < 2 ^ width n L` as a hypothesis. `e43_global_runsW_small1` discharges it with `b2_lt_width` under `L <= 17`. No general discharge is attempted: `Noisy5BLGuardRAM46` proved the fit false in general. |
| (3) What must remain a prepared input | The registers `n`, `L`, the low cells `u` (cell 1), `n` (cell 0), `rb` (cell 3), `gb` (cell 4), the read family and the genome copy; the gate parameters `GateFacts n L u` and `gate L u n = true`; and the `B2` word fit for the general theorem. The genome region and the count table are no longer inputs. E43 stays OPEN. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `GuardIn20W0.toGuardIn20W1`, `GuardIn20W1.toGuardIn20W0`,
`of_mem_eq_at_two1`, `zeroAll_reduced_runs1`, `letterAcc_reduced_runs1`,
`guardIn20W_frame_of1`, `e43_global_runsW1`, `setup_runs50`,
`e43_global_runsW_small1`, `GuardIn20Pre49.toGuardIn20Pre50`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM50.lean`, in the clean word-RAM of
`AssemblyP1/CleanRAMMachine.lean`:

* **The smaller bundle.**  `GuardInW1 st L n u B2 rb gb cb gBase qbase g rr`
  has the fifteen fields `hN`, `hL`, `hU`, `hCb`, `hGBase`, `hQBase`, `hNL4`,
  `hNL8`, `hU2`, `hOne`, `hReads`, `hGenome`, `hCb4`, `hQw`, `hGw`; it is
  `GuardInW0` without `hGMem` and `hCnt`.  `GuardIn20W1` extends it with the
  twenty-five fields of `GuardIn20W0`, so it has forty fields in total.  The
  projections are `GuardIn20W0.toGuardIn20W1` and, given
  `GMem st gBase g` and `CntMem st cb (fun a => readCount g a)`,
  `GuardIn20W1.toGuardIn20W0`.
* **The write at cell 2** (`of_mem_eq_at_two1`).  As `Noisy5BLGuardRAM45`'s
  `of_mem_eq_at_two`, but the two memory fields are not among the goals: a
  memory image equal away from cell 2 and the two register values rebuild the
  smaller bundle.  This is the form `b2Code` needs.
* **The zeroing** (`zeroAll_reduced_runs1`).  From the smaller bundle and
  `cb <= n L`, `zeroAll n L` runs in `73` steps, zeroes the count table and
  the four accumulators, leaves `rAdr = n L + 11`, `rTmp = 0`, `rOne = 1`,
  and frames everything outside `[cb, cb+4)` and `[n L+4, n L+12)`.
* **The letter pass** (`letterAcc_reduced_runs1`).  From the smaller bundle
  at the concrete layout, `letterAccCode n L` runs in
  `16 * (n * L) + 136 * n + 105` steps, rebuilds the accumulators, zeroes the
  count table, keeps registers `0` and `1`, and frames everything outside the
  genome region, the count table and the accumulator region.
* **The guard reassembly** (`guardIn20W_frame_of1`).  If the smaller bundle
  holds, the pass changes nothing outside the three regions and the `(Q)`
  table, and the genome region, count table, accumulators and `(Q)` table at
  the final state are supplied as separate hypotheses, then the full
  `GuardIn20W` holds there.  The two table inputs are conclusions, not
  bundle fields.
* **The global pipeline** (`e43_global_runsW1`).  From the smaller bundle
  and the `B2` word fit, `b2Code; letterAccCode; qTabCode; preCodeW; e43CodeW`
  runs in at most `803542 * (n L + 1)` steps and outputs `psiOK`.  The proof
  is the q50 one with the four restated passes; the genome region and the
  count table that `preCodeW` writes are exactly the ones `guardIn20W_frame_of1`
  receives.
* **The setup** (`setup_runs50`).  From `GuardIn20Pre50`, `setupCode49`
  (unchanged) runs in
  `1 + (11 * Nat.log 2 (n L + L + 2) + 36) +
   (1 + 5 + (1 + (10 * ceilLog2 (16 L) + 31) + (2 * (flat specs48).length + 1)))`
  steps and produces the smaller bundle.  The proof is the q53 one with the
  two memory goals removed.
* **The `L <= 17` branch** (`e43_global_runsW_small1`).  Composing the setup
  with `e43_global_runsW1` and discharging the `B2` fit by `b2_lt_width`, the
  program `.seq setupCode49 (globalCode n L)` runs in
  `K <= 803843 * (n L + 1)` steps from `GuardIn20Pre50` and outputs `psiOK`.

## 2. What remains

* **The `B2` word fit in general.**  It is still a hypothesis of
  `e43_global_runsW1`.  `Noisy5BLGuardRAM46` proved it false in general
  (`b2_fit_fails`) and even for some gate-admissible parameters
  (`b2_fit_fails_gated`), so it cannot be discharged without changing what
  the guard needs; only the `L <= 17` branch is unconditional
  (`e43_global_runsW_small1`).
* **The gate parameters.**  `GateFacts n L u` and `gate L u n = true` are
  arithmetic inputs, as in the q49 endpoints.
* **The input interface.**  The low cells and the genome copy are genuine
  inputs of the estimator; the genome region and the count table are now
  built by the pipeline instead.  This is a formalization statement about the
  guard, not a lower bound.

This is formalization work, not a mathematical obstruction.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet removes
the last two prepared memory regions from the bundle and from the low input
layout, and carries the q50 global pipeline theorem (`C = 803542`) and its
`L <= 17` branch (`803843`) over to the smaller bundle.  The `B2` fit is still
not discharged in general, so the milestone item remains open.

STATUS: <<E43 stays OPEN: Noisy5BLGuardRAM50 restates the reduced bundle as GuardIn20W1, dropping hGMem and hCnt (GuardInW1 has 15 fields and GuardIn20W1 40, instead of 17 and 42), and reproves zeroAll_reduced_runs1 (73 steps), letterAcc_reduced_runs1 (16(nL)+136n+105), guardIn20W_frame_of1 and the global e43_global_runsW1 (C = 803542) against it; it also restates the low input layout as GuardIn20Pre50 (no genome region, no count table), reproves setup_runs50 with the same exact setup cost, and proves e43_global_runsW_small1, which on the L <= 17 branch discharges the B2 fit by b2_lt_width and bounds the setup plus global guard by 803843 * (n L + 1). The B2 word fit remains a hypothesis of e43_global_runsW1 in general (Noisy5BLGuardRAM46 proved it false in general), so E43 is not refined.>>

## 4. What the verifier checks

[verify_506_guard_q54.py](verify_506_guard_q54.py) parses the source
(comments stripped, whitespace normalised) and checks by exact comparison of
the normalised text hashes:

* the exact whole-statement declarations of every declaration of
  `Noisy5BLGuardRAM50` (binders and type up to the proof for theorems, the
  whole body for definitions and structures), with a completeness check that
  rejects a new unpinned declaration of any form and a duplicate-name check;
* the exact field lists of `GuardInW1`, `GuardIn20W1` and `GuardIn20Pre50`,
  and that none of them contains `hGMem` or `hCnt`;
* the exact `Runs` cost of `zeroAll_reduced_runs1` (`73`),
  `letterAcc_reduced_runs1` (`16 * (n * L) + 136 * n + 105`) and
  `setup_runs50` (the parsed expression above);
* the exact `GuardIn20W1` hypothesis of `e43_global_runsW1` and its bound
  `803542 * (n * L + 1)`, the `B2` fit still being a hypothesis, and the
  `(hL17 : L <= 17)` branch of `e43_global_runsW_small1` with its bound
  `803843 * (n * L + 1)`;
* no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in the module;
* the exact ordered registration list of the `RAM50` lines in
  `AssemblyP1.lean` and the module import;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note's Section 3, the `STATUS` quote
  is the one in Section 3 and the label is still `OPEN`;
* the note still says E43 stays OPEN and still marks the general `B2` fit as
  not done;
* a mutation suite (statement, cost, field-list, registration, gap-map and
  note mutations) is rejected.

It checks no proof term; those are checked by the build.

## 5. Build and environment

The reference prefix `/home/lubko/ap1-506/check` contained oleans only
through `Noisy5BLGuardRAM21`.  I copied `.lake/build` and the config into my
own worktree, symlinked the read-only `.lake/packages`, and rebuilt the prefix
in dependency order one module per Lake invocation with `LEAN_NUM_THREADS=1`
and `LAKE_JOBS=1`, checking memory before each build.  `Noisy5BLGuardRAM45`
took 25 s and `Noisy5BLGuardRAM50` 20 s; the root build then completed with
`10101` jobs.  `#print axioms` on the ten registered endpoints reports only
`[propext, Classical.choice, Quot.sound]`.  The library still has only the
pre-existing unused-variable warning of `Noisy5BLGuardRAM43`; the new module
is warning-free, so a `lake build --wfail` of it fails only on that
pre-existing dependency warning.

## Ledger

- **Question.** Can `hCnt`/`hGMem` be dropped from the reduced guard bundle
  and from the low input layout, by restating a smaller bundle and reproving
  `zeroAll_reduced_runs`, `letterAcc_reduced_runs`, `guardIn20W_frame_of` and
  `e43_global_runsW` against it, keeping the `B2` fit restricted to `L <= 17`?
- **Result.** Yes for the bundle and the four passes
  (`zeroAll_reduced_runs1`, `letterAcc_reduced_runs1`,
  `guardIn20W_frame_of1`, `e43_global_runsW1` with `C = 803542`), and for the
  low input layout (`GuardIn20Pre50`, `setup_runs50`,
  `e43_global_runsW_small1` with `803843 * (n L + 1)` on `L <= 17`).  The
  `B2` word fit is still a hypothesis in general.  E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean (`Noisy5BLGuardRAM50` built
  against a locally rebuilt prefix; every registered endpoint reports only
  axioms among `[propext, Classical.choice, Quot.sound]`), plus a structural
  and statement-level check of the parsed declarations in the verifier.
  Independently reviewed in
  [lean-506-guard-q54-review-506.md](lean-506-guard-q54-review-506.md).
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); in the
  assembled statements `GateFacts n L u` and `2 <= L`; the
  `GuardIn20Pre50` input layout; the `B2` word fit remains an assumption of
  `e43_global_runsW1`.
- **Evidence.** [Noisy5BLGuardRAM50.lean](../../AssemblyP1/Noisy5BLGuardRAM50.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q54.py](verify_506_guard_q54.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) The first prefix build invocation was killed
  (`SIGKILL`) before producing anything; the retry, module by module, built
  `Noisy5BLGuardRAM22` and the rest of the prefix.  (b) Cutting the proofs
  out of `Noisy5BLGuardRAM45` by line ranges cut into a docstring and left a
  dangling comment; the fix is to restate the docstring and to check the
  assembled file.  (c) Opening both `Noisy5BLGuardRAM37` and
  `Noisy5BLGuardRAM43` made `mem_eq_of_memVal_eq` ambiguous; the `RAM43`
  copy is no longer opened.  (d) The mechanical rename left
  `zeroAll_reduced_runs` and `GuardIn20Pre49` un-renamed in two copied
  proofs; the build errors located them.
- **Recommended next packet.** The `B2` word fit cannot be discharged in
  general, so the next step is to decide whether the guard can avoid it (a
  different `56 ^ (L-1)` loop bound or a case split beyond `L <= 17`), or to
  state the exact conditional theorem that remains; independently, an
  audit of this packet.
- **Branch and commit.** `research/506-s50-leanq54-20261221`, based on
  `origin/optimal-noisy` (`012ebd1f`); commits `bc8703ee` (the smaller
  bundle and the four passes, the setup and the `L <= 17` branch),
  `e11e1876` (`GuardIn20Pre49.toGuardIn20Pre50`) and the documentation
  commit.

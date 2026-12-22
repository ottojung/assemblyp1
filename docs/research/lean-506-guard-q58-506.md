# The input layout `GuardIn20Pre50` is constructible
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardLayout.lean`. It constructs the last E43 input of
the operational chain: the concrete state `guardState` at the canonical
addresses satisfies `GuardIn20Pre50` (`guardIn20Pre50_at`,
`exists_guardIn20Pre50`), so the all-`L` runtime theorem
`e43_global_runsW_all` applies at the constructed state
(`e43_global_runsW_all_layout`, `K <= 803843 * (n L + 1)` and the correct
output bit), and the gate and `GateFacts` can also be derived from a
feasible sample size `N` at `delta = 2^-u` and the sample-size choice
`n >= 2^200 N` (`e43_global_runsW_all_from_sample`). The general-`delta`
form is also formalized: for any `0 < delta <= 1/8`, any `B >= L` and
`n >= 2^205 N`, the gate holds at `u = ceil(log2(1/delta)) + 2`
(`gate_of_feasible_sample_general`, `gateFacts_of_feasible_sample_general`),
using the assembled `NstarLB <= N`. E43 stays OPEN for the sample-size
choice, the existence of a feasible `N`, and the arithmetic admissibility
`3 <= u`, `6 <= u`.**

Session 58, 2026-12-22, branch `research/506-s50-leanq58-20261222`, based on
`origin/optimal-noisy` (`306f2de0` at the packet start, merged with
`6dd93537` before the final push).  Exactly `epsilon = 1/20`; no other
noise rate is considered.  No milestone completion, `(GUARD)`, Theorem SG/SP
or general lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This note changes no goal and proves no general lower bound.

Predecessors: the q57 note [lean-506-guard-q57-506.md](lean-506-guard-q57-506.md)
and its review [lean-506-guard-q57-review-506.md](lean-506-guard-q57-review-506.md)
(PASS with repairs R-Q57-1..4; E43 stays OPEN; the review's recommended next
packet is exactly this construction or the two-defect extension).  The
layout `GuardIn20Pre50` is stated in
[Noisy5BLGuardRAM50.lean](../../AssemblyP1/Noisy5BLGuardRAM50.lean), its
concrete state `guardState` and `LayoutW` in
[Noisy5BLGuardRAM30.lean](../../AssemblyP1/Noisy5BLGuardRAM30.lean), the
region lemmas in
[Noisy5BLGuardRAM32.lean](../../AssemblyP1/Noisy5BLGuardRAM32.lean), and the
all-`L` runtime theorem `e43_global_runsW_all` in
[Noisy5BLGuardRAM52.lean](../../AssemblyP1/Noisy5BLGuardRAM52.lean).

Companion finite verifier: [verify_506_guard_q58.py](verify_506_guard_q58.py)
(standard library only; no randomness; it parses the declarations (theorems
and lemmas) and statements of the new module and the source statement in
`Noisy5BLGuardRAM52` instead of matching substrings, pins the registration
list, the E43 entry (including its `AUDIT`/`AUDIT-STATUS` pair) and the note,
and runs a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Formalize the layout `GuardIn20Pre50` construction | **Done.** `guardIn20Pre50_at` proves all eight fields at `guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr`, and `exists_guardIn20Pre50` bundles it. No new hypothesis: `GateFacts n L u` and `2 <= L` are exactly those of the existing layout bundle. |
| (2) The operational consequence | **Done at the same scope.** `e43_global_runsW_all_layout` is `e43_global_runsW_all` with its layout hypothesis discharged; `e43_global_runsW_all_from_sample` additionally derives `gate L u n = true` and `GateFacts n L u` from `Feasible5 L L N (2^-u)` and `n >= 2^200 N`. |
| (2b) Extend to `B > L` and the general `delta` form (`2^205`) | **Done as a gate theorem.** `gate_of_feasible_sample_general` (and `gateFacts_of_feasible_sample_general`) takes `Feasible5 B L N delta` with `L <= B`, `0 < delta <= 1/8` and `n >= 2^205 N`, and concludes the gate at `u = ceil(log2(1/delta)) + 2`. The `B >= L` half is the assembled `Noisy5LowerBoundAssembly.feasible5_NstarLB_le`; the `2^205` half is the exponent shift `u <= log2(1/delta) + 3` plus `10^7 (t + 2 ln L + 7) <= 2^205 10^-8 (t + ln L)`. |
| (3) What must remain a prepared input | The sample-size choice `n >= 2^200 N` (integer form) or `n >= 2^205 N` (general `delta`), an algorithm-design hypothesis, not a property of the read family; the existence of a feasible `N` (`Feasible5`, not proved in the repository); and the arithmetic admissibility `3 <= u`, `6 <= u` of the exact chain. The layout is no longer an input. E43 stays OPEN. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `guardIn20Pre50_at`, `exists_guardIn20Pre50`,
`e43_global_runsW_all_layout`, `e43_global_runsW_all_from_sample`,
`gate_of_feasible_sample_general`, `gateFacts_of_feasible_sample_general`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardLayout.lean`:

* **The layout.**  `GuardIn20Pre50 st L n u g rr` is the eight-field `Prop`
  of `Noisy5BLGuardRAM50`: `regVal st 0 = n`, `regVal st 1 = L`,
  `memVal st 1 = u`, `memVal st cellN = n`, `memVal st cellRb = rbW n L u`,
  `memVal st cellGb = gbW n L u`, `ReadsFlat st (rbW n L u) rr` and
  `GenomeFlat st (gbW n L u) g`.  The concrete state is
  `guardState n L u B2 rb gb cb gBase qbase bndBase g rr` of
  `Noisy5BLGuardRAM30` (`regs 0 = n`, `regs 1 = L`, the region memory, no bit
  tape) at `B2 = 2 * 56 ^ (L - 1)`, `rb = rbW n L u`,
  `gb = gbW n L u`, `cb = cbW`, `gBase = gBaseW n L u`,
  `qbase = qBaseW n L`, `bndBase = bndBaseW n L u`.  The `B2` argument is
  irrelevant to `GuardIn20Pre50` (cell `2` is not read by any field); the
  chosen value is the one the setup writes.
* **The fields** (`guardIn20Pre50_at`).  Registers `0`, `1` are
  `guardState_reg_zero hLa.hnW` and `guardState_reg_one hLa.hLW`; cells
  `0, 1, 3, 4` are `memVal_0`, `memVal_1`, `memVal_3`, `memVal_4`
  (`hLa : LayoutW n L u` from `layoutW_facts hF hL2`); the read family and
  the genome copy are `reads_at hLa hL0` and `genome_at hLa`.  Each is an
  already kernel-checked region lemma of `Noisy5BLGuardRAM32`: the address
  is outside every other region (the `LayoutW` separation facts) and inside
  its own, so `guardMem` returns `readsVal`/`genomeVal`/`scratchVal`, and
  `encode_exact` converts to `memVal`.
* **Existence** (`exists_guardIn20Pre50`): for every `GateFacts n L u`,
  every `2 <= L`, every `g` and every `rr`, some state satisfies the layout.
* **Non-vacuity** (`gateFacts_witness`, not registered): `GateFacts
  140000000 2 3`, since `gate 2 3 140000000` is
  `10^7 * 2 * (3 + 1 + 3) <= 140000000`.
* **The whole guard at the constructed state** (`e43_global_runsW_all_layout`):
  from `GateFacts n L u`, `2 <= L`, `3 <= u`, `6 <= u`, `gate L u n = true`,
  the program `.seq setupCode49 (globalCode n L)` runs from the constructed
  state in `K <= 803843 * (n * L + 1)` steps and ends with
  `regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0)`.
* **From the read family** (`e43_global_runsW_all_from_sample`): the same
  run and bound with `GateFacts` and the gate derived from
  `Feasible5 L L N ((1 / 2 : ℝ) ^ u)` and `2 ^ 200 * N <= n`
  (`gateFacts_of_feasible_sample`, `gate_of_feasible_sample` of
  `Noisy5BLGuardGateFromSample`).
* **The general-`delta` gate** (`gate_of_feasible_sample_general`): for
  `0 < delta`, `delta <= 1/8`, `L <= B`, `Feasible5 B L N delta` and
  `2 ^ 205 * N <= n`, the gate holds at
  `u = ceil(log2(1/delta)) + 2`.  Write `t = log2(1/delta)`.  From
  `delta <= 1/8`, `t >= 3`; from `Nat.ceil` minimality,
  `u <= t + 3`; `ceilLog2 L < 2 ln L + 1`; and
  `NstarLB B L delta <= N` gives
  `10^-8 L (t + ln L) <= N` because the second component of the `max` is
  the two-defect bound.  Since `t >= 3` and `ln L >= 0`,
  `t + 2 ln L + 7 <= 4 (t + ln L)`, and `4 * 10^7 <= 2^205 * 10^-8`, so
  `2^205 N` dominates the gate's left side.  `gateFacts_of_feasible_sample_general`
  adds `GateFacts n L u`.

## 2. Why the construction is the last layout input

The assembled runtime theorems either start from `GuardIn20Pre50` or reach it
through the setup: the two wider branches of q55 and q56's
`e43_global_runsW_all` (in `Noisy5BLGuardRAM52`) take it directly, while
q55's `e43_global_runsW_cond` starts from the full layout `GuardIn20W1` that
`setup_runs50` produces from `GuardIn20Pre50`.  Before this packet the layout
was a hypothesis in all of them.  With `guardIn20Pre50_at` the state is
an explicit function of the input (`n`, `L`, `u`, `g`, `rr`), so those
theorems now apply to a concrete initial state.  Nothing about the read model
or the estimator changes; the internal addresses `rbW`, `gbW`, the low cells
and the width are the ones already fixed by the prefix.

The construction is not a claim that `GateFacts` is always available: it is
the width/size bundle `35 <= W n L`, `n, L, u, n L <= Pw n L`, `u <= n`,
`L <= n`, `L (u + ceil(log2 L) + 3) <= n`, which follows from the gate
(`GateFacts.of_gate`) or is assumed as before.  The q57 packet derives it
from the read family plus the sample-size choice.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet
removes the input layout from the operational chain: `GuardIn20Pre50` is
inhabited at `guardState` and the all-`L` theorem `e43_global_runsW_all` is
applied there, so the all-`L` runtime theorem of this chain is now stated at
a constructed initial state.  The conditional q55 theorem
`e43_global_runsW_cond` still takes the full layout `GuardIn20W1`;
`setup_runs50` produces it from `GuardIn20Pre50`, but this packet does not
formalize that composition (it is superseded for runtime by
`e43_global_runsW_all`).  E43 stays OPEN because the sample-size choice
`n >= 2^200 N` (or `n >= 2^205 N` at general `delta`), the existence of a
feasible `N`, and the arithmetic admissibility `3 <= u`, `6 <= u` remain
inputs of the assembled statements.

STATUS: <<E43 stays OPEN, but the input layout GuardIn20Pre50 is no longer an input: Noisy5BLGuardLayout constructs it at guardState with the canonical addresses (guardIn20Pre50_at, exists_guardIn20Pre50), applies the all-L runtime theorem e43_global_runsW_all at the constructed state (e43_global_runsW_all_layout, K <= 803843 * (n L + 1), correct output), and also derives the gate and GateFacts from a feasible sample size N at delta = 2^-u and the sample-size choice n >= 2^200 N (e43_global_runsW_all_from_sample). The general-delta form is gate_of_feasible_sample_general: for 0 < delta <= 1/8, B >= L and n >= 2^205 N, the gate holds at u = ceil(log2(1/delta)) + 2 (with gateFacts_of_feasible_sample_general), using the assembled NstarLB <= N. The remaining E43 inputs of this chain are the sample-size choice, the existence of a feasible N (Feasible5, not proved), and the arithmetic admissibility 3 <= u, 6 <= u.>>

## 4. Environment and checks

The `.lake` was copied from `/home/lubko/ap1-506/check` (config and build;
`packages` symlinked, read-only) as the packet requires.  That prefix ended at
`Noisy5BLGuardRAM21`, so the chain `RAM22..RAM52` was rebuilt in this
worktree, one Lake invocation at a time, single-threaded
(`LEAN_NUM_THREADS=1 LAKE_JOBS=1`), free memory checked before each build; the
peak resident set was about 7.5 GB, and the disk stayed above the 6 GB floor
(about 9.4 GB free at the end of the packet).  During the checks all `1180`
module oleans of the library were present (including this module); the
copied `.lake` files are removed when the packet is finished.

* `lake env lean -DwarningAsError=true AssemblyP1/Noisy5BLGuardLayout.lean`
  succeeds with no warning.
* `lake build AssemblyP1.Noisy5BLGuardLayout` completes
  (`Build completed successfully (9431 jobs)`).
* `lake build AssemblyP1` (the root) completes
  (`Build completed successfully (10105 jobs)`); the six new
  `#print axioms` lines print `[propext, Classical.choice, Quot.sound]`.
* `lake build --wfail AssemblyP1` fails only on the pre-existing unused
  variable warning `AssemblyP1/Noisy5BLGuardRAM43.lean:1007:24` (`u`), which
  is unrelated to this packet; the new module itself is warning-free under
  `-DwarningAsError=true`.

## Ledger

- **Question.** Can the input layout `GuardIn20Pre50` - the last layout input
  of the E43 operational chain - be constructed in Lean, and does the
  all-`L` runtime theorem then apply without a layout hypothesis?
- **Result.** Yes. `guardIn20Pre50_at` proves all eight fields at
  `guardState` with the canonical addresses, `exists_guardIn20Pre50` bundles
  it, `e43_global_runsW_all_layout` applies `e43_global_runsW_all` there
  (`K <= 803843 * (n L + 1)`, correct output), and
  `e43_global_runsW_all_from_sample` also derives the gate and `GateFacts`
  from `Feasible5 L L N (2^-u)` and `n >= 2^200 N`.  The general-`delta`
  form is `gate_of_feasible_sample_general` (and
  `gateFacts_of_feasible_sample_general`): from `Feasible5 B L N delta`,
  `L <= B`, `0 < delta <= 1/8` and `n >= 2^205 N`, the gate at
  `u = ceil(log2(1/delta)) + 2`.  E43 stays OPEN for the sample-size
  choice, the feasible-`N` existence and `6 <= u`.
- **Epistemic class.** Kernel-checked Lean theorems for the construction, the
  two runtime endpoints and the two general-`delta` gate endpoints (axioms
  `[propext, Classical.choice, Quot.sound]`); the finite verifier is
  evidence for the statement pins, not a proof; the E43 status is a research
  assessment.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `GateFacts n L u`
  and `2 <= L` for the layout; additionally `3 <= u`, `6 <= u` and
  `gate L u n = true` for the runtime; in the sample form
  `Feasible5 L L N (2^-u)` (existence not proved) and the sample-size choice
  `n >= 2^200 N`; in the general-`delta` form `Feasible5 B L N delta`
  (`L <= B`, `0 < delta <= 1/8`) and `n >= 2^205 N`.
- **Evidence.** [Noisy5BLGuardLayout.lean](../../AssemblyP1/Noisy5BLGuardLayout.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q58.py](verify_506_guard_q58.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  [Noisy5BLGuardRAM52.lean](../../AssemblyP1/Noisy5BLGuardRAM52.lean)
  (`e43_global_runsW_all`),
  [Noisy5BLGuardRAM50.lean](../../AssemblyP1/Noisy5BLGuardRAM50.lean)
  (`GuardIn20Pre50`), and the builds above.
- **Failed approaches.** (a) The first `RAM22` build in this session was
  killed when the backend failed; the retry succeeded (6.6 GB peak), so it
  was not an out-of-memory conclusion.  (b) `lake build --wfail` on the new
  module cannot pass in this repository because a *dependency*
  (`Noisy5BLGuardRAM43`) has an unused-variable warning; the per-module
  warning check is `lake env lean -DwarningAsError=true`.  (c) The q57
  prefix stopped at `RAM21`, so no theorem about `GuardIn20Pre50` could be
  built before the `RAM22..RAM52` chain was rebuilt here.
- **Recommended next packet.** Derive the sample-size choice from an
  algorithm-design constraint (the remaining E43 input), or compose the
  general-`delta` gate with the runtime chain at `6 <= u` (automatic for
  `delta < 1/8`) as a single capstone theorem.
- **Branch and commit.** `research/506-s50-leanq58-20261222`, based on
  `origin/optimal-noisy` (`306f2de0`, merged with `6dd93537`).  The layout
  endpoints and their registration are commit `ebc5f292`; the note, verifier
  and E43 update `ea85f7a2`; the general-`delta` endpoints and their note
  update `865bc1a0`.  The branch tip carries the final revision of this note.

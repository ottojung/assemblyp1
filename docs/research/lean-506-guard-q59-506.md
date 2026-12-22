# The sample-size choice as a design, and a feasible `N` at `B = L`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardSampleSize.lean`. At `B = L` the two remaining
E43 inputs "existence of a feasible `N`" and "the sample-size choice" are
now kernel-checked theorems: `feasible5_sampleSize` and
`exists_feasible5` prove `Feasible5 L L (sampleSize L delta) delta` for the
explicit `sampleSize = ceil(14000 L (log2(1/delta) + ln L))`, and at the
design `guardSample L u = 2^200 * sampleSize L (2^-u)` the gate, the
`GateFacts` bundle and the whole-guard runtime
`K <= 803843 * (n L + 1)` with the correct output hold for every `6 <= u`
with no `Feasible5` or sample-size hypothesis
(`gate_guardSample`, `gateFacts_guardSample`, `e43_guardSample`). The
design is sample-competitive against `Nstar5`
(`guardSample_le_const_mul_Nstar5`), and `n >= 2^53 N` already suffices
for the gate (`gate_of_feasible_sample_53`, the least shift of q57). The
general-`delta` capstone `e43_global_runsW_all_general` composes the
general gate with the runtime chain at `u = ceil(log2(1/delta)) + 2`, where
`6 <= u` is automatic for `delta < 1/8`. E43 stays OPEN for the runtime
below `6 <= u` (for the design `delta = 2^-u` this is `u` in `{3,4,5}`;
for the general capstone only `delta = 1/8` is left), for the existence of
a feasible `N` at `B > L`, and for the general-`delta` sample-size choice
`2^205 N`.**

Session 59, 2026-12-22, branch `research/506-s50-leanq59-20261222`, based on
`origin/optimal-noisy` (`39e9d441` at the packet start).  Exactly
`epsilon = 1/20`; no other noise rate is considered.  No milestone
completion, `(GUARD)`, Theorem SG/SP or general lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: the q58 note [lean-506-guard-q58-506.md](lean-506-guard-q58-506.md)
and its review [lean-506-guard-q58-review-506.md](lean-506-guard-q58-review-506.md)
(PASS with repairs R-Q58-1..4; E43 stays OPEN; the review's recommended next
packet is exactly the sample-size choice or a feasible `N`, or the
general-`delta` capstone at `6 <= u`).  The `B = L` decoder sample bound is
in [Noisy5BLDecoder.lean](../../AssemblyP1/Noisy5BLDecoder.lean)
(`feasible5_estimator_unconditional`), the guard-side chain in
[Noisy5BLGuardLayout.lean](../../AssemblyP1/Noisy5BLGuardLayout.lean) and
[Noisy5BLGuardRAM52.lean](../../AssemblyP1/Noisy5BLGuardRAM52.lean), and the
noisy minimax threshold in [Noisy5AdjacentLower.lean](../../AssemblyP1/Noisy5AdjacentLower.lean)
(`Feasible5`, `Nstar5`).

Companion finite verifier: [verify_506_guard_q59.py](verify_506_guard_q59.py)
(standard library only; no randomness; it parses the declarations and
statements of the new module and compares them exactly, pins the ten
registrations, the E43 entry (`AUDIT`/`AUDIT-STATUS` of q58, this packet's
`NOTE`/`STATUS`) and the note, and runs a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Derive the sample-size choice from an algorithm-design constraint, or prove the existence of a feasible `N`, with exact constants | **Done at `B = L`.** `feasible5_sampleSize` / `exists_feasible5` prove existence with the explicit `N = sampleSize L delta`; the design `n = guardSample L u = 2^200 * sampleSize L (2^-u)` meets the gate and runs the guard (`gate_guardSample`, `gateFacts_guardSample`, `e43_guardSample`); the design is within `2^200 * 15000 * 10^8` of `Nstar5`; and the gate already follows from `n >= 2^53 N` (`gate_of_feasible_sample_53`). At `B > L` existence is still the milestone-2 upper bound and stays open. |
| (2) Compose the general-`delta` gate with the runtime chain into one capstone at `6 <= u` | **Done.** `e43_global_runsW_all_general`: for `0 < delta < 1/8`, `L <= B`, `Feasible5 B L N delta` and `n >= 2^205 N`, the guard runs from the constructed layout in `K <= 803843 (n L + 1)` steps with the correct output at `u = ceil(log2(1/delta)) + 2`. The hypothesis `6 <= u` is derived from `delta < 1/8`, not assumed. |
| (3) What must remain a prepared input | The arithmetic admissibility `6 <= u` (`u` in `{3,4,5}` for the design `delta = 2^-u`, i.e. `delta` in `{1/8,1/16,1/32}`; for the general capstone only `delta = 1/8` gives `u = 5`); the existence of a feasible `N` at `B > L`; and the general-`delta` sample-size choice `2^205 N` (at `B = L` it is discharged by the explicit `N`). `E43` stays OPEN. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `feasible5_sampleSize`, `exists_feasible5`,
`sampleSize_le_upper`, `gate_guardSample`, `gateFacts_guardSample`,
`e43_guardSample`, `gate_of_feasible_sample_53`,
`sampleSize_le_const_mul_Nstar5`, `guardSample_le_const_mul_Nstar5`,
`e43_global_runsW_all_general`.

## 1. The explicit feasible sample size

`AssemblyP1/Noisy5BLDecoder.lean` proves the `B = L` upper bound of §4.4:
the unrestricted search estimator is a valid comparator at
`n >= 14000 L (log2(1/delta) + ln L)`
(`feasible5_estimator_unconditional`, with the uniqueness hypothesis
discharged by the phase reconstruction `uniqueProfile_all`).  The guard
chain never used it.  Taking

`sampleSize L delta = ceil(14000 L (log2(1/delta) + ln L))`,

`sampleSize_lower` is `Nat.le_ceil`, `feasible5_sampleSize` applies the
decoder bound at the ceiling, and `exists_feasible5` is the existential
form.  `sampleSize_le_upper` is the integer rounding
`ceil(14000 X) <= 15000 X` for `X = L (log2(1/delta) + ln L) >= 6`
(`ceil_14000_le`, `X_ge_six`).  Nothing statistical is new: this is the
already kernel-checked decoder bound read as an existence statement.  It
applies to `B = L` only; `feasible5_mono` goes from larger `B` to smaller,
so `B > L` is not covered.

## 2. The sample-size choice as a design

The sample-size choice `n >= 2^200 N` is not a property of the read family:
it says how many reads the algorithm takes relative to a feasible sample
size.  The design formalized here is the equality case

`guardSample L u = 2^200 * sampleSize L (2^-u)`.

`pow_half_le_eighth` gives `(1/2)^u <= 1/8` for `u >= 3`; hence
`Feasible5 L L (sampleSize L (2^-u)) (2^-u)`, and
`gate_guardSample` / `gateFacts_guardSample` are the q58 theorems
`gate_of_feasible_sample` / `gateFacts_of_feasible_sample` with the
sample-size hypothesis instantiated at equality.  `e43_guardSample` is then
the whole guard at the constructed layout: for `2 <= L` and `6 <= u` it
runs `.seq setupCode49 (globalCode n L)` from `guardState` in
`K <= 803843 (n L + 1)` steps with the correct output, with no `Feasible5`,
gate or `GateFacts` input.  What is *chosen* is `n`; what is *proved* is
that the choice meets the gate and the runtime bound.

The choice is also competitive.  `Nstar5` is the least feasible sample
size; the theorem below takes its existence `hex` as a hypothesis, which
`exists_feasible5` discharges for `3 <= u`.  Also
`NstarLB <= Nstar5` (`Nstar5_NstarLB_le`), whose second component
is `10^-8 L (log2(1/delta) + ln L)`; with `sampleSize <= 15000 X` this gives

`sampleSize L delta <= 15000 * 10^8 * Nstar5 L L delta`

(`sampleSize_le_const_mul_Nstar5`) and, multiplying by `2^200`,
`guardSample_le_const_mul_Nstar5`.  So the design does not buy correctness
with an unbounded number of reads: its sample size is a constant factor
(`2^200 * 15000 * 10^8`) above the minimax threshold.

## 2b. The least shift of this derivation

The choice at `2^200` is far from optimal.  `log2_inv_pow_two` is
`log2(1/(1/2)^u) = u`, so a feasible `N` at `delta = 2^-u` satisfies
`N >= 10^-8 L (u + ln L)` (`feasible5_full_length_combined`).  Since
`2^53 * 10^-8 >= 8 * 10^7` and `2^52 * 10^-8` is smaller
(`eight_e7_le`, `shift_fiftyTwo_not_enough`), `gate_of_sample_bound_53`
gives the gate from `n >= 2^53 N`: this is `gate_of_feasible_sample_53`.
The shift `53` is least for this derivation (the margin
`8 * 10^7 <= 2^c * 10^-8` of `gate_of_sample_bound_shift`), not proved least
for the gate itself, so the `2^200`/`2^205` of the E43 chain are sufficient
with a large margin, not necessary.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet
does not change the runtime theorem; it reduces its inputs.  At `B = L` the
sample-size choice and the feasible-`N` existence are now theorems for a
concrete design, so the runtime endpoint `e43_guardSample` has only
`2 <= L` and `6 <= u` as hypotheses.  The general-`delta` capstone
`e43_global_runsW_all_general` composes the q58 general gate with the same
runtime theorem and derives `6 <= u` from `delta < 1/8`.

What remains open is exactly: the runtime chain below `6 <= u` (for the
design `delta = 2^-u` this is `u = 3,4,5`, where `delta = 1/8, 1/16, 1/32`;
for the general capstone, where `u = ceil(log2(1/delta)) + 2`, only
`delta = 1/8` gives `u = 5`, and every `delta < 1/8` gives `u >= 6`), the
existence of a feasible `N` at `B > L` (milestone 2), and the
general-`delta` sample-size choice `2^205 N` when `N` is not explicit.

STATUS: <<E43 stays OPEN. At B = L the sample-size choice and the existence of a feasible N are no longer inputs: Noisy5BLGuardSampleSize proves Feasible5 L L (sampleSize L delta) delta for the explicit sampleSize = ceil(14000 L (log2(1/delta) + ln L)) (feasible5_sampleSize, exists_feasible5), and at the design n = 2^200 sampleSize (delta = 2^-u) the gate, GateFacts and the whole-guard runtime K <= 803843 (n L + 1) with correct output hold for 6 <= u with no Feasible5 or sample-size hypothesis (gate_guardSample, gateFacts_guardSample, e43_guardSample); the design is within 2^200 * 15000 * 10^8 of Nstar5 (guardSample_le_const_mul_Nstar5), and n >= 2^53 N already suffices for the gate (gate_of_feasible_sample_53). The general-delta capstone e43_global_runsW_all_general composes the general gate with the runtime at u = ceil(log2(1/delta)) + 2 for delta < 1/8, where 6 <= u is automatic. What remains open is the runtime below 6 <= u (for the design delta = 2^-u, u in {3,4,5}, i.e. delta in {1/8, 1/16, 1/32}; for the general capstone, exactly delta = 1/8, where u = 5), the existence of a feasible N for B > L, and the general-delta sample-size choice 2^205 N.>>

## 4. Environment and checks

The `.lake` was copied from `/home/lubko/ap1-506/check` (config and build;
`packages` symlinked, read-only) as the packet requires.  That prefix ended
at `Noisy5BLGuardRAM21`, so the chain `RAM22..RAM52`, then
`Noisy5BLGuardGateFromSample` and `Noisy5BLGuardLayout`, were rebuilt in
this worktree, one Lake invocation at a time, single-threaded
(`LEAN_NUM_THREADS=1 LAKE_JOBS=1`), free memory checked before each build.
No build came near the machine limit (about 12.5 GB available; peak RSS not
measured); the disk stayed above the 6 GB floor (about 8.5 GB free at the
time of writing).  The copied `.lake` files are removed when the packet is
finished.

* `lake build AssemblyP1.Noisy5BLGuardSampleSize` completes
  (`Build completed successfully (9439 jobs)`).
* `lake env lean -DwarningAsError=true AssemblyP1/Noisy5BLGuardSampleSize.lean`
  succeeds with no warning.
* `lake build AssemblyP1` (the root, with the ten registrations) completes
  (`Build completed successfully (10106 jobs)`); every registered endpoint
  prints `[propext, Classical.choice, Quot.sound]`.
* `python3 docs/research/verify_506_guard_q59.py` prints
  `OK: 103 checks, 30 mutations rejected`;
  `python3 docs/research/verify_506_m2_gap_map.py` prints
  `OK: 1542 gap-map checks passed` and
  `python3 scripts/check-research-docs.py` prints
  `research documentation integrity checks passed`.

## Ledger

- **Question.** Can the sample-size choice of the E43 chain be derived, or
  the existence of a feasible `N` proved, with exact constants - and can
  the general-`delta` gate be composed with the runtime chain at `6 <= u`?
- **Result.** At `B = L` both: `sampleSize = ceil(14000 L (log2(1/delta) +
  ln L))` is feasible (`feasible5_sampleSize`, `exists_feasible5`), the
  design `guardSample = 2^200 sampleSize L (2^-u)` satisfies the gate and
  the `GateFacts` bundle and runs the whole guard in `803843 (n L + 1)`
  steps with the correct output for `6 <= u` (`e43_guardSample`), the
  design is within `2^200 * 15000 * 10^8` of `Nstar5`, and the gate already
  follows from `n >= 2^53 N` (`gate_of_feasible_sample_53`). The
  general-`delta` capstone `e43_global_runsW_all_general` covers
  `0 < delta < 1/8` at `u = ceil(log2(1/delta)) + 2`. E43 stays OPEN for
  the runtime below `6 <= u` (`u` in `{3,4,5}` for the design; `delta = 1/8`
  for the capstone), `B > L` feasible-`N` existence and the
  `2^205 N` choice.
- **Epistemic class.** Kernel-checked Lean theorems for the ten registered
  endpoints (axioms `[propext, Classical.choice, Quot.sound]`); the finite
  verifier is evidence for the statement pins, not a proof; the E43 status
  is a research assessment.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `2 <= L` and
  `0 < delta <= 1/8` for the sample-size results; `6 <= u` (or
  `delta < 1/8`) for the runtime endpoints; `Feasible5 B L N delta` and
  `L <= B` for the general-`delta` capstone.
- **Evidence.** [Noisy5BLGuardSampleSize.lean](../../AssemblyP1/Noisy5BLGuardSampleSize.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q59.py](verify_506_guard_q59.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43, the source bounds in
  [Noisy5BLDecoder.lean](../../AssemblyP1/Noisy5BLDecoder.lean) and
  [Noisy5BLGuardLayout.lean](../../AssemblyP1/Noisy5BLGuardLayout.lean), and
  the builds above.
- **Failed approaches.** The dependency build was killed twice with
  `SIGKILL` in the packet session (no olean written in those runs), with
  about 12.5 GB of memory apparently available: no out-of-memory conclusion
  follows, but the cause is not established either, and the cgroup records a
  15 GB memory limit that includes page cache and past OOM kills (see the
  q59 review, item 7).  The single-module retry (`Noisy5BLGuardRAM22`) then
  succeeded, and the full `Noisy5BLGuardLayout` build completed on the next
  invocation.  Nothing in the module was abandoned for a mathematical
  reason.
- **Recommended next packet.** Extend the runtime chain below `6 <= u`
  (`u = 3,4,5`), or prove the `B > L` feasible-`N` existence (milestone 2),
  or instantiate the general-`delta` capstone at the explicit `B = L`
  sample size as a registered endpoint.
- **Branch and commit.** `research/506-s50-leanq59-20261222`, based on
  `origin/optimal-noisy` (`39e9d441`, merged with `fe45a2b0` before the
  final push).  The module and its registration are commit `82afe543`; the
  note, verifier and E43 update `b0c685df`, merged with `origin/optimal-noisy`
  in `e8fe6347`; the branch tip carries the final revision of this note.

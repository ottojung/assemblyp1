# The gate from the read family: `Feasible5` and `n >= 2^200 N` imply the guard's gate
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardGateFromSample.lean`. It derives the step-0 gate
`gate L u n` and the bundle `GateFacts n L u` from the read family instead
of assuming them: from a feasible sample size `N` at error `delta = 2^-u`
(`Feasible5 L L N (2^-u)`), the kernel-checked two-defect lower bound
`10^-8 L (u + ln L) <= N` and the sample-size choice `n >= 2^200 N`
(`gate_of_feasible_sample`, `gateFacts_of_feasible_sample`). The exact
constants are kernel-checked: `u + ceil(log2 L) + 3 <= 8 (u + ln L)`, and
`2^53 10^-8 >= 8 10^7 > 2^52 10^-8`, so `53` is the least shift and the
`2^200` of the analysis has between `2^147` and `2^148` to spare. E43 stays OPEN
for the input layout and the sample-size choice; the lower bound is not a
remaining input (§3: it is proved for every `B >= L` and `feasible5_mono`
reduces to `B = L`).**

Session 57, 2026-12-22, branch `research/506-s50-leanq57-20261222`, based on
`origin/optimal-noisy` (`295d2249` at the packet commit, merged with
`aaa2d3ed` in `2dd1157f`).  Exactly `epsilon = 1/20`; no other noise
rate is considered.  No milestone completion, `(GUARD)`, Theorem SG/SP or
general lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This note changes no goal and proves no general lower bound.

Predecessors: the q56 note [lean-506-guard-q56-506.md](lean-506-guard-q56-506.md)
and its review [lean-506-guard-q56-review-506.md](lean-506-guard-q56-review-506.md)
(PASS with repairs R-Q56-1..4; E43 stays OPEN; with `B2` eliminated the
remaining E43 inputs are the gate arithmetic and the layout).  The source
note [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md)
Section 5 assumes `n >= 2^200 N*(B,L,2^-u)` and Section 6 converts it into the
step-0 gate (`u + ceil(log2 L) + 3 <= 3(u + ln L)`, `2^29 >= 3*10^7`).  The
sample-complexity lower bound is formalized in
[Noisy5TwoDefectLower.lean](../../AssemblyP1/Noisy5TwoDefectLower.lean)
(`feasible5_full_length_combined`), and `Feasible5`/`Nstar5` in
[Noisy5AdjacentLower.lean](../../AssemblyP1/Noisy5AdjacentLower.lean).

Companion finite verifier: [verify_506_guard_q57.py](verify_506_guard_q57.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations and statements instead of matching substrings, pins the
registration list, the E43 entry and the note, audits the q56 preprocessing
proof against q51's, and runs a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Derive the gate from the read family (a statistical gate), with exact constants | **Done conditionally on the sample-size choice.** From `Feasible5 L L N (2^-u)` the formalized two-defect bound gives `10^-8 L (u + ln L) <= N`; with `n >= 2^200 N` this gives the gate (`gate_of_feasible_sample`) and `GateFacts n L u` (`gateFacts_of_feasible_sample`). The arithmetic is kernel-checked: `u + ceil(log2 L) + 3 <= 8 (u + ln L)` for `L >= 2`, `u >= 3`, and `8 10^7 <= 2^c 10^-8` for every `c >= 53`, failing at `c = 52`. |
| (2) If obstructed, the exact obstruction | **The lower bound alone does not imply the gate.** `gate_not_implied_by_lower_alone` exhibits `L = 2`, `u = 6`, `n = 1`: `10^-8 L (u + ln L) <= n` holds while `gate L u n = false`. The missing ingredient is exactly the sample-size choice `n >= 2^c N` (`c >= 53` suffices, the analysis uses `c = 200`); the lower bound is not a restriction: it is proved for every `B >= L` (`Noisy5LowerBoundAssembly.feasible5_NstarLB_le`, whose second component is `10^-8 L (log2(1/delta) + ln L)`) and `feasible5_mono` reduces `B >= L` to the `B = L` case (`Feasible5 L L`) used here. |
| (3) What must remain a prepared input | The input layout `GuardIn20Pre50` (registers `n`, `L`; low cells `u`, `n`, `rb`, `gb`; the read family and the genome copy), the sample-size choice `n >= 2^200 N` (an algorithm-design hypothesis, not a property of the read family), and the encoding `delta = 2^-u` of the integer exponent. The lower bound is not a prepared input: `Noisy5LowerBoundAssembly.feasible5_NstarLB_le` proves `NstarLB B L delta <= n` for every `B >= L`, and `feasible5_mono` reduces any `B >= L` to `B = L`. `GateFacts n L u` and `gate L u n = true` are no longer prepared: they are derived. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `ceilLog2_lt_two_log`, `gate_arg_le`,
`gate_of_sample_bound`, `gate_of_sample_bound_53`, `gate_of_feasible_sample`,
`gate_of_nstar5`, `gateFacts_of_feasible_sample`,
`gate_not_implied_by_lower_alone`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardGateFromSample.lean`:

* **`ceilLog2 L < 2 ln L + 1`** (`ceilLog2_lt_two_log`), for `L >= 2`.  By
  minimality of `Nat.clog` (`Nat.pow_pred_clog_lt_self`),
  `2 ^ (k - 1) < L` with `k = ceilLog2 L`, hence
  `(k - 1) ln 2 < ln L`; with `ln 2 > 1/2` (`Real.log_two_gt_d9`) this is
  `k < 2 ln L + 1`.
* **The gate conversion** (`gate_arg_le`):
  `u + ceilLog2 L + 3 <= 8 (u + ln L)` for `L >= 2`, `u >= 3`.
* **The constant margin** (`eight_e15_le_two_pow`, `eight_e7_le`,
  `shift_fiftyTwo_not_enough`): `8 10^15 <= 2^c` for `c >= 53`, hence
  `8 10^7 <= 2^c 10^-8`; at `c = 52` it fails.
* **The gate from a sample-size bound** (`gate_of_sample_bound_shift`, and its
  `c = 200` and `c = 53` instances `gate_of_sample_bound`,
  `gate_of_sample_bound_53`): if
  `2^c (10^-8 L (u + ln L)) <= n` and `8 10^7 <= 2^c 10^-8`, then
  `gate L u n = true`.
* **The gate from the read family** (`gate_of_feasible_sample`): for
  `L >= 2`, `u >= 3`, `Feasible5 L L N (2^-u)` and `2^200 N <= n`, the gate
  holds.  The `Nstar5` form is `gate_of_nstar5`, and
  `gateFacts_of_feasible_sample` adds `GateFacts n L u` via
  `GateFacts.of_gate`.
* **The exact obstruction** (`gate_not_implied_by_lower_alone`): there are
  `L`, `u`, `n` with `2 <= L`, `3 <= u`, `10^-8 L (u + ln L) <= n` and
  `gate L u n = false`.

Nothing is claimed about `B > L` sample complexity, the layout
`GuardIn20Pre50`, or the correctness of the estimator beyond the gate.

## 2. The exact constants

The two arithmetic facts are kernel-checked, not estimated:

* `u + ceilLog2 L + 3 <= 8 (u + ln L)`: from `ceilLog2 L < 2 ln L + 1` and
  `u >= 3`, `u + ceilLog2 L + 3 < u + 2 ln L + 4 <= 8u + 8 ln L` as
  `4 <= 7u + 6 ln L`.
* `8 10^7 <= 2^c 10^-8` iff `8 10^15 <= 2^c`: `2^52 < 8 10^15 <= 2^53`, so
  `53` is the least shift.  At `c = 200` the margin is
  `2^147 * 8 10^15 <= 2^200 < 2^148 * 8 10^15`, i.e. between `2^147` and
  `2^148` powers of two.  (The source note says "factor >= 2^176 to spare" in
  its own accounting at `u = ceil(t) + 2`; this note's exact statement is the
  `c = 53` sharpness and the `2^147..2^148` margin at `2^200`.)

The witness of the obstruction is exact: at `L = 2`, `u = 6`, `n = 1`,
`10^-8 * 2 * (6 + ln 2) < 10^-8 * 14 <= 1` while
`10^7 * 2 * (6 + 1 + 3) = 2 10^8 > 1`.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  The q56 packet
removed the `B2` word fit.  This packet removes the gate arithmetic from the
prepared inputs, conditionally on the sample-size choice: `gate L u n` and
`GateFacts n L u` follow from `Feasible5 L L N (2^-u)` and `n >= 2^200 N`.
It does not close E43, because the layout `GuardIn20Pre50` remains prepared
and the sample-size choice is an algorithm-design input.  The lower bound is
not a remaining input: `Noisy5LowerBoundAssembly.feasible5_NstarLB_le`
proves the assembled general-`B` form `NstarLB B L delta <= n` for every
`B >= L` (its second component is `10^-8 L (log2(1/delta) + ln L)`), and
`feasible5_mono` reduces any `B >= L` to the `B = L` case that
`gate_of_feasible_sample` states.

STATUS: <<E43 stays OPEN, but the gate is no longer assumed: Noisy5BLGuardGateFromSample derives gate L u n = true and GateFacts n L u from a feasible sample size N at delta = 2^-u (Feasible5 L L N (2^-u)), the kernel-checked two-defect lower bound 10^-8 L (u + ln L) <= N and the sample-size choice n >= 2^200 N (gate_of_feasible_sample, gateFacts_of_feasible_sample). The conversion u + ceil(log2 L) + 3 <= 8 (u + ln L) is kernel-checked; 2^53 10^-8 >= 8 10^7 > 2^52 10^-8, so 53 is the least shift and the margin at 2^200 is between 2^147 and 2^148. The remaining E43 inputs are the input layout GuardIn20Pre50 and the sample-size choice; the B >= L lower bound is proved (Noisy5LowerBoundAssembly.feasible5_NstarLB_le) and feasible5_mono reduces any B >= L to the B = L case used here; the lower-bound expression alone does not imply the gate (gate_not_implied_by_lower_alone).>>

## 4. Secondary audit: `e43_global_runsW52` against `e43_global_runsW1`

The q56 review recorded that "the preprocessing proof is the same except
that `b2Code_runs` is replaced by `b2Code_runs_any`".  As an independent
line-by-line check, the two proof bodies were extracted from
`Noisy5BLGuardRAM50.e43_global_runsW1` and
`Noisy5BLGuardRAM52.e43_global_runsW52` (comments stripped) and compared
after removing exactly five blocks:

1. the header (binders), where `hfit : 2 * 56 ^ (L - 1) < 2 ^ width n L` is
   removed and `h18 : 18 <= L` is added;
2. step (1), where the five-tuple `b2Code_runs ... hfit` becomes the
   four-tuple `b2Code_runs_any ...`;
3. the `hB2'` block (cell `2` after preprocessing), no longer needed;
4. the `hSup4` block (the `(S)`-chain input), no longer needed;
5. step (8), where `e43_after_pre_runs` becomes `e43_runsW52` and the
   `Runs.seq hpre hguard` argument is supplied.

After those removals the two bodies are textually identical (modulo
whitespace).  In particular every numeral is literally unchanged: the
`hpre` cost expression `32 * (n * L) + 272 * n + 96 * GQ u + 36 * L + 217`,
the `3533 (nL + 1)` bound, `800008`, `803542`, `803843` and the final
`hfin` arithmetic.  No discrepancy was found, so nothing was repaired.
`verify_506_guard_q57.py` re-runs this comparison and rejects mutations of
the shared numerals.

## 5. What the verifier checks

[verify_506_guard_q57.py](verify_506_guard_q57.py) parses the source
(comments stripped, whitespace normalised) and checks by exact comparison:

* every declaration of `Noisy5BLGuardGateFromSample` is pinned by the
  SHA-256 of its normalised statement (binders and type up to the proof),
  with a completeness check and a duplicate-name check;
* the exact normalised statements of the eight registered endpoints,
  including `gate_of_feasible_sample`
  (`{N n L u} ... (hN : Feasible5 L L N ((1 / 2) ^ u)) (hn : 2 ^ 200 * N ≤ n)
  : gate L u n = true`) and `gateFacts_of_feasible_sample` (conclusion
  `GateFacts n L u`);
* no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in the module;
* the exact ordered registration list of the `Noisy5BLGuardGateFromSample`
  lines in `AssemblyP1.lean` and the module import;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note's Section 3, the `STATUS` quote
  is the one in Section 3, the `AUDIT` pair still quotes the q56 review and
  the label is still `OPEN`;
* the note's exact numeric claims (`8 (u + ln L)`, `2^53`, `2^52`,
  `2^147`, `2^148`, `8 10^7`, `10^-8`) are present;
* the exact audit of Section 4, and that the cost expression appears
  identically in both proofs;
* a finite computation (exact integers, not a proof):
  `8 10^15 <= 2^53`, `2^52 < 8 10^15`,
  `2^147 * 8 10^15 <= 2^200 < 2^148 * 8 10^15`, the obstruction witness
  `10^-8 * 2 * 7 <= 1` and `10^7 * 2 * 10 > 1`;
* a mutation suite (statement, constant, registration, gap-map, note and
  audit mutations) is rejected.

It checks no proof term; those are checked by the build.

## 6. Build and environment

The reference prefix `/home/lubko/ap1-506/check` had oleans for the whole
dependency cone of this module (`Noisy5BLGuardPsi`, `Noisy5BLGuardCost`,
`Noisy5TwoDefectLower`, `Noisy5AdjacentLower`), so only the new module was
built in this session, against a `.lake` copied from
`/home/lubko/ap1-506/check` (config and build copied, read-only `packages`
symlinked), one Lake invocation, `LEAN_NUM_THREADS=1 LAKE_JOBS=1`, free
memory checked first (12.7 GB available): `Build completed successfully
(9373 jobs)`.  `lake env lean -DwarningAsError=true` on the module succeeds.
The root `AssemblyP1.lean` cannot be built in this session because the
prefix stops at `Noisy5BLGuardRAM21` (the `RAM22`..`52` oleans are absent),
and rebuilding that chain is far beyond this packet; the module itself is
registered in the root and built directly.  `#print axioms` on the eight
registered endpoints reports only subsets of
`[propext, Classical.choice, Quot.sound]`.

## Ledger

- **Question.** Can the guard's step-0 gate be derived from the read family
  instead of assumed, with exact constants, or what exactly obstructs it?
- **Result.** Conditionally on the sample-size choice `n >= 2^200 N`: yes.
  From `Feasible5 L L N (2^-u)` and the kernel-checked two-defect lower
  bound `10^-8 L (u + ln L) <= N`, the module proves `gate L u n = true`
  and `GateFacts n L u`.  The conversion
  `u + ceil(log2 L) + 3 <= 8 (u + ln L)` is kernel-checked, `c = 53` is the
  least sufficient shift (`c = 52` fails), and the margin at `2^200` is
  between `2^147` and `2^148`.  The lower bound alone does not imply the
  gate (exact witness `L = 2`, `u = 6`, `n = 1`).  E43 stays OPEN for the
  layout and the sample-size choice.
- **Epistemic class.** Kernel-checked Lean (one new module against an
  existing prefix; every registered endpoint reports only axioms among
  `[propext, Classical.choice, Quot.sound]`), plus statement-level parsing in
  the verifier.  The finite computations are evidence for the constants, not
  a proof beyond the kernel-checked theorems.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
  integer exponent `delta = 2^-u` with `u >= 3`; the sample-size choice
  `n >= 2^200 N`.  No `B`-restriction is assumed: `Feasible5 L L` is reached
  from any `B >= L` by `feasible5_mono`, and the assembled general-`B` lower
  bound is `Noisy5LowerBoundAssembly.feasible5_NstarLB_le`.  The existence of
  a feasible `N` is not proved in the repository (`Nstar5` is defined
  conditionally; a uniform upper bound is milestone 2), so the gate theorems
  are conditional on `Feasible5`.
- **Evidence.** [Noisy5BLGuardGateFromSample.lean](../../AssemblyP1/Noisy5BLGuardGateFromSample.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q57.py](verify_506_guard_q57.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** The gate is not implied by the lower-bound
  expression alone (`gate_not_implied_by_lower_alone`); a first plan used
  the crude bound `ceilLog2 L <= L`, which does not give the conversion
  uniformly in `L`, so the minimality of `Nat.clog`
  (`2 ^ (k - 1) < L`) is used instead.  The two-defect *proof* is at
  `B = L`; the general `B >= L` statement is not missing, since
  `Noisy5LowerBoundAssembly.feasible5_NstarLB_le` assembles it from the
  adjacent-length bound and the `B = L` full-length bound, and
  `feasible5_mono` reduces `B >= L` to `B = L`.
- **Recommended next packet.** Either formalize the layout `GuardIn20Pre50`
  construction (the last E43 input of the operational chain), or extend the
  two-defect lower bound itself to `B > L` and to the general `delta` form
  (the assembled statements already exist, so this strengthens the proof,
  not the interface).  An independent review of this packet is the
  natural companion.
- **Branch and commit.** `research/506-s50-leanq57-20261222`, based on
  `origin/optimal-noisy` (`295d2249` at the packet commit, merged with
  `aaa2d3ed` in `2dd1157f`); Lean commit `6074a7ba` (the module,
  the registrations and the gate derivation).

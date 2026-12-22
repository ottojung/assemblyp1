# The general-`delta` capstone at the explicit `B = L` sample size, and where the runtime chain stops below `6 <= u`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardCapstone.lean`. The general-`delta` capstone
`e43_global_runsW_all_general` is instantiated at the explicit `B = L` sample
size: `e43_guardSampleSize_general` proves the whole-guard runtime
`K <= 803843 (n L + 1)` with the correct output at
`u = ceil(log2(1/delta)) + 2` for `2 <= L`, `0 < delta < 1/8` and
`n >= 2^205 sampleSize L delta`, with no `Feasible5`, `L <= B` or `6 <= u`
hypothesis, where `sampleSize L delta = ceil(14000 L (log2(1/delta) + ln L))`.
The runtime chain below `6 <= u` is **not** extended: its `6 <= u` is
threaded from one stage that runs the `(V)`/`(UM)` program at exponent
`u - 3`, which is verified only for exponents at least `3`; at `u = 3,4,5`
that is exponent `0,1,2`. E43 stays OPEN for that case, for the existence of
a feasible `N` at `B > L`, and for the general sample-size choice
`n >= 2^205 sampleSize L delta`.**

Session 60, 2026-12-22, branch `research/506-s50-leanq60-20261222`, based on
`origin/optimal-noisy` (`71992ea6`).  Exactly `epsilon = 1/20`; no other
noise rate is considered.  No milestone completion, `(GUARD)`, Theorem SG/SP
or general lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 3: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).  This note changes no goal and
proves no general lower bound.

Predecessors: the q59 note
[lean-506-guard-q59-506.md](lean-506-guard-q59-506.md) and its review
[lean-506-guard-q59-review-506.md](lean-506-guard-q59-review-506.md) (PASS
with repairs R-Q59-1..4; E43 stays OPEN; recommended next packet: extend the
runtime chain below `6 <= u`, or prove the `B > L` feasible-`N` existence, or
instantiate the general-`delta` capstone at the explicit sample size), and the
operational chain
[Noisy5BLGuardRAM11.lean](../../AssemblyP1/Noisy5BLGuardRAM11.lean),
[Noisy5BLGuardRAM19.lean](../../AssemblyP1/Noisy5BLGuardRAM19.lean),
[Noisy5BLGuardRAM23.lean](../../AssemblyP1/Noisy5BLGuardRAM23.lean),
[Noisy5BLGuardRAM52.lean](../../AssemblyP1/Noisy5BLGuardRAM52.lean), with the
`(V)`/`(UM)` stage in
[Noisy5BLGuardRAM2.lean](../../AssemblyP1/Noisy5BLGuardRAM2.lean).

Companion finite verifier: [verify_506_guard_q60.py](verify_506_guard_q60.py)
(standard library only; no randomness; it parses the declarations and
statements of the new module and compares them exactly, pins the
registration, the E43 entry (`AUDIT`/`AUDIT-STATUS` of the q60 review,
this packet's `NOTE`/`STATUS`) and the note, and runs a statement-level
mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Extend the runtime chain below `6 <= u` (`u = 3,4,5`) | **Not done.** The obstruction is localized (Section 2): `umSmallStage_runs` runs the `(V)`/`(UM)` program at exponent `u - 3`, and `vumPre_runs`/`vumLoop_runs` are proved for exponent at least `3`. |
| (2) Instantiate the general-`delta` capstone at the explicit `B = L` sample size as a registered endpoint | **Done.** `e43_guardSampleSize_general`: `2 <= L`, `0 < delta < 1/8`, `n >= 2^205 sampleSize L delta` give the whole-guard runtime `K <= 803843 (n L + 1)` with the correct output at `u = ceil(log2(1/delta)) + 2`; no `Feasible5`, `L <= B` or `6 <= u` input. |
| (3) Prove the `B > L` feasible-`N` existence (milestone 2) | **Not done.** `Feasible5 B L N delta` with `L < B` is the milestone-2 upper bound; the repository's `B > L` results are lower bounds (`feasible5_lower`). |
| (4) What must remain a prepared input | The runtime below `6 <= u` (Section 2); at `B > L` the existence of a feasible `N`; and the general sample-size choice `n >= 2^205 sampleSize L delta` (a design hypothesis). E43 stays OPEN. |

New registered endpoint (reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the registration is in
`AssemblyP1.lean`): `e43_guardSampleSize_general`.

## 1. The capstone at the explicit `B = L` sample size

`AssemblyP1/Noisy5BLGuardSampleSize.lean` proves

* `feasible5_sampleSize`: `Feasible5 L L (sampleSize L delta) delta` for
  `2 <= L`, `0 < delta <= 1/8`, where
  `sampleSize L delta = ceil(14000 L (log2(1/delta) + ln L))` (the `B = L`
  decoder bound `feasible5_estimator_unconditional` at the ceiling);
* `e43_global_runsW_all_general`: for `0 < delta < 1/8`, `L <= B`, a feasible
  `N` at `delta` and `n >= 2^205 N`, the guard runs at
  `u = ceil(log2(1/delta)) + 2` in `K <= 803843 (n L + 1)` steps with the
  correct output.

`e43_guardSampleSize_general` is the second at `B = L` and
`N = sampleSize L delta`:

```
theorem e43_guardSampleSize_general {n L : ℕ} {δ : ℝ}
    (hL2 : 2 ≤ L) (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8)
    (hn : 2 ^ 205 * sampleSize L δ ≤ n)
    (g : DNARead L) (rr : Fin n → DNARead L) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L))
      (guardState n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2) ... g rr) t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK = (if psiOK ... then 1 else 0)
```

The proof is `e43_global_runsW_all_general hL2 le_rfl hδ0 hδ8
(feasible5_sampleSize hL2 hδ0 (le_of_lt hδ8)) hn g rr`: `B = L` discharges
`L <= B`, and the feasible `N` is the explicit `sampleSize`.  The `6 <= u`
of the runtime chain is derived inside the capstone from `delta < 1/8`
(`3 < log2(1/delta)`, hence `u >= 6`), so it is not an input either.

What is still chosen, not proved: `n >= 2^205 sampleSize L delta`.  This is
the general-`delta` sample-size choice of the E43 chain (an
algorithm-design hypothesis, not a property of the read family).  The
endpoint also does not cover `delta = 1/8` (where `u = 5`): that is the one
`delta` the capstone's strict bound leaves out, and it is exactly the
boundary of the `u >= 6` range.

The design `e43_guardSample` of q59 remains a different parameterization:
it runs at the design's own exponent `u` with `n = 2^200 sampleSize L (2^-u)`,
while this capstone runs at `u = ceil(log2(1/delta)) + 2` (for
`delta = 2^-u` that is the exponent `u + 2`).  Both are registered; they
cover different parameterizations.

## 2. Why the runtime chain is not extended below `6 <= u`

The chain's admissibility `6 <= u` is not a cost-model artifact: it is
threaded from one place where a sub-program is run at exponent `u - 3`.

* `AssemblyP1/Noisy5BLGuardRAM11.lean` `umSmallStage_runs` (line 472) runs
  `block vumPre; vumLoop` to compute the small `(UM)` test at exponent `u`.
  By `umOK_sub_three`/`umConjOK_sub_three` this is the strong `(UM)` test at
  exponent `u - 3`, so the program is run at exponent `u - 3`; the theorem
  needs `hu3 : 3 ≤ u - 3` and `VumFits n L (u - 3)`.
* `AssemblyP1/Noisy5BLGuardRAM2.lean` `vumPre_runs` (line 1865) and
  `vumLoop_runs` (line 1695) - and the `vumBody_inv` lemmas they use - are
  proved with `hu : 3 ≤ u`.
* Hence `u = 3,4,5` would need the `(V)`/`(UM)` stage at exponents `0,1,2`.
  The width bundle at those exponents is not the problem: `VumFits_mono`
  (`AssemblyP1/Noisy5BLGuardRAM11.lean`) gives `VumFits n L (u - 3)` from
  `VumFits n L u`.  What is missing is the operational `Runs` derivation at
  exponent below `3`.

Several downstream `6 <= u` binders are weaker than they look, which shows
the chain is wider than the mathematics, but does not remove them:

* `AssemblyP1/Noisy5BLGuardRAM23.lean` `vumFits_at_u34_of_gateSmall` takes
  `6 <= u`; its proof only needs the exponent `u + 34 >= 34` of
  `vumFits_of_gateSmall`.  The new module proves the strengthened
  `vumFits_at_u34_of_gateSmall_any` for every `u` (a kernel-checked
  diagnostic, not an extension of the chain).
* `AssemblyP1/Noisy5BLGuardRAM19.lean` `afterQ_runs` takes `hu : 6 <= u` but
  uses it only to derive `3 <= u` (for `qCode_runs`/`afterVum_runs`): the
  proof term passes it to the `omega` auxiliaries `afterQ_runs._proof_1_1`
  and `._proof_1_5`, whose goal is `3 <= u` from `not 3 <= u`.  So `3 <= u`
  would be enough there; the binder is wider than needed, not unused.

Extending the chain is therefore a real proof task, not a re-wiring: one
would have to re-prove the `(V)`/`(UM)` stage at exponents `0,1,2` (the
`vumBody_inv`/`vumPre_runs`/`vumLoop_runs` development), then re-thread
`3 <= u` through the operational chain up to `e43_global_runsW_all`.  This
packet did not attempt it.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet adds
one registered endpoint (Section 1) and localizes the `6 <= u` obstruction
(Section 2).  It does not change the runtime theorem and does not close E43.

STATUS: <<E43 stays OPEN. The general-delta capstone is now instantiated at the explicit B = L sample size: Noisy5BLGuardCapstone.e43_guardSampleSize_general proves, for 2 <= L, 0 < delta < 1/8 and n >= 2^205 sampleSize L delta, that the whole guard runs from the constructed layout in K <= 803843 (n L + 1) steps with the correct output at u = ceil(log2(1/delta)) + 2, with no Feasible5, L <= B or 6 <= u hypothesis (sampleSize = ceil(14000 L (log2(1/delta) + ln L)), feasible5_sampleSize). What remains open is the runtime below 6 <= u: the chain's 6 <= u is threaded from Noisy5BLGuardRAM11.umSmallStage_runs, which runs the (V)/(UM) program at exponent u - 3, and vumPre_runs/vumLoop_runs (Noisy5BLGuardRAM2) are proved for exponent at least 3, so u = 3,4,5 would need that stage re-proved at exponents 0,1,2 (for the general capstone the boundary delta = 1/8, u = 5); also open are the existence of a feasible N for B > L (milestone 2) and the general-delta sample-size choice n >= 2^205 sampleSize L delta.>>

## 4. Environment and checks

The `.lake` was copied from `/home/lubko/ap1-506/check` (config and build;
`packages` symlinked, read-only) as the packet requires.  That prefix ended
at `Noisy5BLGuardRAM21` (no `Noisy5BLGuardRAM.olean`), so the chain
`Noisy5BLGuardRAM`, `GateFromSample`, `RAM22..RAM52`, `Layout`,
`SampleSize`, then `Noisy5BLGuardCapstone` was rebuilt in this worktree, one
Lake invocation at a time, single-threaded (`LEAN_NUM_THREADS=1
LAKE_JOBS=1`), with the page cache evicted before each build after the first
killed invocation (the cgroup's 15 GB limit includes page cache; the q59
review measured `oom_kill` 29).  Three invocations were killed by the
session backend and succeeded on retry; the `oom_kill` count did not
increase (29 before and after), so no out-of-memory conclusion follows.
Free memory was checked before each build, and the disk stayed above the
6 GB floor (7.7 GB free after the builds).

* `lake build AssemblyP1.Noisy5BLGuardCapstone` completes
  (`Build completed successfully (9440 jobs)`); `lake env lean
  -DwarningAsError=true` on the module succeeds with no warning.  (`lake
  build --wfail` on the module stops during replay at the pre-existing
  unused-variable warning of `Noisy5BLGuardRAM43`, not in this module.)
* `lake env lean` on a probe importing the module prints for
  `e43_guardSampleSize_general` and `vumFits_at_u34_of_gateSmall_any` only
  `[propext, Classical.choice, Quot.sound]`.
* `lake build AssemblyP1` (the root, with the registration) completes
  (`Build completed successfully (10107 jobs)`); the registration line
  prints only `[propext, Classical.choice, Quot.sound]`.
* `python3 docs/research/verify_506_guard_q60.py` prints
  `OK: ... checks, ... mutations rejected`;
  `python3 docs/research/verify_506_m2_gap_map.py` prints
  `OK: ... gap-map checks passed` and
  `python3 scripts/check-research-docs.py` prints
  `research documentation integrity checks passed`.

## Ledger

- **Question.** Can the `6 <= u` input of the E43 runtime chain be removed
  (the chain extended at `u = 3,4,5`), or the general-`delta` capstone be
  instantiated at the explicit `B = L` sample size, or the `B > L`
  feasible-`N` existence be proved?
- **Result.** The general-`delta` capstone at the explicit sample size is a
  registered endpoint (`e43_guardSampleSize_general`), with no `Feasible5`,
  `L <= B` or `6 <= u` input.  The `6 <= u` obstruction is localized to
  `umSmallStage_runs` running the `(V)`/`(UM)` stage at exponent `u - 3`,
  which is verified only from `3`.  `B > L` feasible-`N` existence is not
  proved (milestone 2).  E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean theorem for the registered
  endpoint (axioms `[propext, Classical.choice, Quot.sound]`) and for the
  diagnostic `vumFits_at_u34_of_gateSmall_any`; the finite verifier is
  evidence for the statement pins, not a proof; the E43 status and the
  obstruction analysis are research assessments.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `2 <= L`,
  `0 < delta < 1/8` and `n >= 2^205 sampleSize L delta` for the endpoint;
  the `B = L` decoder bound for `Feasible5`.
- **Evidence.** [Noisy5BLGuardCapstone.lean](../../AssemblyP1/Noisy5BLGuardCapstone.lean),
  the registration in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q60.py](verify_506_guard_q60.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43, the source bounds in
  [Noisy5BLGuardSampleSize.lean](../../AssemblyP1/Noisy5BLGuardSampleSize.lean)
  and [Noisy5BLDecoder.lean](../../AssemblyP1/Noisy5BLDecoder.lean), and the
  builds above.
- **Failed approaches.** Extending the chain below `6 <= u` by dropping
  inert `6 <= u` binders: the binders are inert in places (RAM23's `VumFits`
  leaf, RAM19's `afterQ_runs`), but each theorem on the path still has to be
  re-proved to drop them, and the one non-inert place (`umSmallStage_runs` at
  exponent `u - 3 < 3`) needs the `(V)`/`(UM)` development redone at
  exponents `0,1,2`.  Not attempted here.  Three build invocations were
  killed by the session backend (`SIGKILL`, no increase of `oom_kill`); the
  retries succeeded, so nothing was abandoned for a mathematical reason.
- **Recommended next packet.** Re-prove the `(V)`/`(UM)` stage at exponents
  `0,1,2` (or a version of `vumPre_runs`/`vumLoop_runs` for every exponent),
  then re-thread `3 <= u` through the operational chain; or prove the
  `B > L` feasible-`N` existence (milestone 2); or derive the general
  sample-size choice `n >= 2^205 sampleSize L delta`.
- **Branch and commit.** `research/506-s50-leanq60-20261222`, based on
  `origin/optimal-noisy` (`71992ea6`, merged with `a873b406` before the
  final push).  The module and its registration are commit `a1c60371`; the
  note, verifier and E43 update are `7a8b746d`; the branch tip carries the
  final revision of this note.

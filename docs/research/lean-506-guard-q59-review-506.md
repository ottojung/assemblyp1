# Independent review of q59: the sample-size design, a feasible `N` at `B = L`, and the general-`delta` capstone (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R-Q59-1..4** (documentation and verifier repairs
on this branch; no Lean statement was narrowed).

Reviewer: independent review packet for
`research/506-s50-leanq59-20261222` at `467e7eb2` (based on `39e9d441`,
merged with `fe45a2b0`), on branch `research/506-s50-leanq59chk-20261222`,
based on `origin/optimal-noisy`.  Exactly `epsilon = 1/20`; no other noise
rate is considered.  No milestone completion, `(GUARD)`, Theorem SG/SP or
general lower bound is claimed.

Scope under review (only these; q41-q58 are reviewed and merged, and were
not re-reviewed except where q59 reads them):

- [`AssemblyP1/Noisy5BLGuardSampleSize.lean`](../../AssemblyP1/Noisy5BLGuardSampleSize.lean) (new module)
- its import and registrations in [`AssemblyP1.lean`](../../AssemblyP1.lean)
- [`lean-506-guard-q59-506.md`](lean-506-guard-q59-506.md)
- [`verify_506_guard_q59.py`](verify_506_guard_q59.py)
- the E43 entry of [`m2-gap-map-506.md`](m2-gap-map-506.md)

What I did independently: rebuilt the module from the copied prefix, reran
`#print axioms` for every registered endpoint (and three unregistered
supporting theorems), rebuilt the root `AssemblyP1` library, read every new
statement and the source statements it consumes, recounted the constants,
reran all verifiers, and ran 18 new mutations in
[`verify_506_guard_q59_review.py`](verify_506_guard_q59_review.py).

## 0. Verdicts

| Packet item | Verdict |
|---|---|
| 1. New module(s) and registrations; statements intended; axioms | **PASS** |
| 2. Main claim: sample-size choice derived / feasible `N` proved; capstone composed | **PASS** |
| 3. Exact arithmetic: constants, bounds, instruction counts | **PASS with repairs R-Q59-1** |
| 4. What is proved vs not; E43 stays OPEN | **PASS with repairs R-Q59-1** |
| 5. Hypotheses; width and overflow | **PASS** |
| 6. Note, gap map and verifier; 10+ further mutations | **PASS with repairs R-Q59-2, R-Q59-4** |
| 7. Failed-approach record | **PASS with repairs R-Q59-3** |
| 8. Root build | **PASS** |

## 1. The new module and its registrations

The packet adds one module, `AssemblyP1/Noisy5BLGuardSampleSize.lean` (319
lines, 13 theorems and 2 definitions), imported once at
`AssemblyP1.lean:89`, with ten `#print axioms` registrations at
`AssemblyP1.lean:2499-2508`.

Each endpoint's statement is the intended one, as stated in the note:

- `feasible5_sampleSize` / `exists_feasible5`: `Feasible5 L L (sampleSize L δ) δ`
  and its existential form, for `2 <= L`, `0 < δ <= 1/8`, with the explicit
  `sampleSize = ceil(14000 L (log2(1/δ) + ln L))`.
- `sampleSize_le_upper`: the integer rounding `sampleSize <= 15000 L (...)`.
- `gate_guardSample` / `gateFacts_guardSample`: the gate and the `GateFacts`
  bundle at the design `n = guardSample L u = 2^200 sampleSize L (2^-u)`,
  for `2 <= L`, `3 <= u`.
- `e43_guardSample`: the whole guard at the constructed layout at that
  design, `K <= 803843 (n L + 1)`, correct output, for `2 <= L`, `6 <= u`,
  with no `Feasible5`, gate, `GateFacts` or sample-size hypothesis.
- `gate_of_feasible_sample_53`: the gate from `n >= 2^53 N` for a feasible
  `N` at `2^-u`, `3 <= u`.
- `sampleSize_le_const_mul_Nstar5` / `guardSample_le_const_mul_Nstar5`:
  sample competitiveness against `Nstar5` with the constants
  `15000 * 10^8` and `2^200 * 15000 * 10^8`.
- `e43_global_runsW_all_general`: the general-`δ` capstone at
  `u = ceil(log2(1/δ)) + 2`, `0 < δ < 1/8`, `L <= B`, `Feasible5 B L N δ`,
  `n >= 2^205 N`.

Rebuild and axioms (all in this worktree, `LEAN_NUM_THREADS=1`,
`LAKE_JOBS=1`, foreground, memory checked first):

- `lake build AssemblyP1.Noisy5BLGuardSampleSize`: **Build completed
  successfully (9439 jobs)**, 129 s for the final module.
- A separate file importing the module with `#print axioms` for the ten
  registered endpoints and also `sampleSize_lower`, `pow_half_le_eighth`,
  `log2_inv_pow_two`: every one reports exactly
  `[propext, Classical.choice, Quot.sound]` - no `sorryAx`, no new axiom.
- `lake build AssemblyP1` (the root, with the registrations): **Build
  completed successfully (10106 jobs)**; all ten registration lines print
  only `[propext, Classical.choice, Quot.sound]`.

The job counts match the note (9439 and 10106).  **Verdict: PASS.**

## 2. The main claim

**Is the sample-size choice really derived, or still an input?**  At
`B = L` and at the design it is derived, not assumed.  `guardSample L u` is
a concrete function of `L` and `u`, and `e43_guardSample` proves the gate,
the `GateFacts` bundle and the whole-guard runtime for
`n = guardSample L u` with no `Feasible5` or sample-size hypothesis.  The
chain is real: `feasible5_sampleSize` (the decoder's `B = L` bound at the
ceiling), `pow_half_le_eighth`, then the q58 theorems
`gate_of_feasible_sample` and `gateFacts_of_feasible_sample` instantiated at
equality, then the q58 layout runtime theorem.

**Is a feasible `N` really proved?**  At `B = L`, yes:
`exists_feasible5` is `⟨sampleSize L δ, feasible5_sampleSize ...⟩`.  This is
not new statistics - the decoder bound already existed and the note says so
- but it is the existence input the E43 chain used to take.  At `B > L` it
is not proved, and the note does not claim it (it is the milestone-2 upper
bound).

**Is the capstone really composed if claimed?**  Yes.
`e43_global_runsW_all_general` applies
`e43_global_runsW_all_layout` to the `GateFacts` obtained from
`gateFacts_of_feasible_sample_general` and the gate obtained from
`gate_of_feasible_sample_general`; the `6 <= u` hypothesis of the runtime
chain is derived inside the proof from `δ < 1/8` (`3 < log2(1/δ)`, hence
`ceil >= 4`, hence `u >= 6`), not assumed.  The conclusion is the runtime
with correct output at `u = ceil(log2(1/δ)) + 2`.

**What is still an input in the general case?**  `Feasible5 B L N δ`,
`L <= B` and the sample-size choice `n >= 2^205 N`.  The note and the E43
STATUS say this explicitly.  So the packet's first target is met at
`B = L`, and its second target (the composed capstone) is met at
`6 <= u`; neither is claimed for the general case.  **Verdict: PASS.**

## 3. Exact arithmetic

Every constant, bound and count, recounted (the finite parts are rerun by
[`verify_506_guard_q59_review.py`](verify_506_guard_q59_review.py)):

| Quantity | Value / check | Source |
|---|---|---|
| Gate threshold | `10^7 L (u + ceilLog2 L + 3) <= n` | `gate`, `gate_eq_true_iff` |
| Decoder threshold | `14000 L (log2(1/δ) + ln L)` | `feasible5_estimator_unconditional` |
| Rounding | `ceil(14000 X) <= 15000 X` for `X >= 6`: `14000X + 1 <= 15000X` | `ceil_14000_le` |
| `X >= 6` | `t >= 3`, `L >= 2`, `ln L >= 0` | `X_ge_six` |
| Lower bound used | `10^-8 L (t + ln L) <= N` | `feasible5_full_length_combined` |
| `NstarLB` second component | `10^-8 L (t + ln L)` | `NstarLB` (`le_max_right`) |
| Design | `n = 2^200 sampleSize L (2^-u)` | `guardSample` |
| General margin | `2^205 = 32 * 2^200 >= 25 * 2^200` | `gate_of_feasible_sample_general` |
| Least shift | `2^53 10^-8 = 90071992.5 >= 8 * 10^7 > 2^52 10^-8 = 45035996.3` | `eight_e7_le`, `shift_fiftyTwo_not_enough` |
| `log2` identity | `log2(1/(1/2)^u) = u` | `log2_inv_pow_two` |
| Step count | `803843 = 803542 + 300 + 1` (global guard + setup + one) | `Noisy5BLGuardRAM49.lean:582` |
| Competitiveness | `15000 * 10^8 = 1.5 * 10^12` | `sampleSize_le_const_mul_Nstar5` |

The `u` ranges are the one place where the note's arithmetic conflated two
parameterizations, which is repair **R-Q59-1**:

- *Design* (`guardSample`, `δ = 2^-u`): the runtime endpoint needs
  `6 <= u`, so `u = 3,4,5`, i.e. `δ = 1/8, 1/16, 1/32`, are the uncovered
  design points.
- *General capstone* (`u = ceil(log2(1/δ)) + 2`, `δ <= 1/8`): `u >= 5`, and
  `u = 5` happens exactly at `δ = 1/8`; every `δ < 1/8` gives `u >= 6`
  (e.g. `δ = 1/16` gives `u = 6`, `δ = 1/32` gives `u = 7`).  So the
  capstone leaves only `δ = 1/8` open.

The note said "what remains open is `6 <= u` (`u` in `{3,4,5}`, i.e.
`delta` in `{1/8,1/16,1/32}`)" in the general context, which is wrong in
two ways: `6 <= u` is the proved hypothesis, not the open case, and
`u in {3,4}` cannot occur for the capstone.  The Status paragraph, the
result table, Section 3, the STATUS line and the Ledger were corrected
(R-Q59-1); the E43 entry's STATUS was regenerated from the note's.

**Verdict: PASS with repairs R-Q59-1.**  Every constant itself is correct.

## 4. What is proved vs not

- Every registered endpoint builds (root build above), so no endpoint is
  claimed that does not build.
- E43 is labelled **OPEN** in the gap map, and the note says so.  The exact
  E43 theorem for the whole scope with the explicit total `C` is not
  claimed: the runtime chain is still only at `6 <= u`, `B > L` feasible-`N`
  existence is milestone 2, and the general-`2^205 N` choice is a
  hypothesis.  The design's constant is explicit (`803843 (n L + 1)`), but
  only at `B = L` and `6 <= u`.
- The note separates kernel-checked theorems, the finite verifier (evidence
  for the pins, not a proof), and the E43 status (a research assessment).
- No milestone completion is claimed.

The same `u`-range wording repair applies here (R-Q59-1).  **Verdict: PASS
with repairs R-Q59-1.**

## 5. Hypotheses, width and overflow

Hypotheses, checked one by one:

- `feasible5_sampleSize`: `2 <= L`, `0 < δ`, `δ <= 1/8` - exactly the
  decoder bound's hypotheses; no more.
- `gate_guardSample`: `2 <= L`, `3 <= u` - exactly `gate_of_feasible_sample`'s.
- `e43_guardSample`: `2 <= L`, `6 <= u`, plus the input `g` and reads `rr`.
- `gate_of_feasible_sample_53`: `2 <= L`, `3 <= u`, `Feasible5 L L N (2^-u)`,
  `2^53 N <= n` - all used.
- `sampleSize_le_const_mul_Nstar5`: `hex : ∃ N, Feasible5 L L N δ` is needed
  because `Nstar5` is defined only under existence; it is discharged by
  `exists_feasible5` for `3 <= u` (R-Q59-2 corrects the note's phrasing that
  `exists_feasible5` "supplies" it inside the theorem).
- `guardSample_le_const_mul_Nstar5`: `hex` and `3 <= u` (to know
  `(1/2)^u <= 1/8`).
- `e43_global_runsW_all_general`: `L <= B` is needed by the general lower
  bound; `δ < 1/8` is needed for `6 <= u` (at `δ = 1/8`, `u = 5`), so it is
  not stronger than the target.

Non-vacuity: at `B = L` every `Feasible5` hypothesis is inhabited by
`exists_feasible5`; at `B > L` existence is exactly the open milestone-2
upper bound, so the capstone is there a conditional theorem, as stated.

Width and overflow: the machine is `State (width n L)` with
`width n L = 16 * W n L`, `W n L = log2(n L + L + 2) + 8`, words
`Fin (2^width)`, and `Pw n L = 2^W n L`, so `Pw^16 = 2^width`.
`GateFacts` supplies `35 <= W`, `n <= Pw`, `L <= Pw`, `u <= Pw`,
`n L <= Pw` and `2^35 <= Pw`.  The largest new machine-level quantity is
`n = guardSample L u` itself, bounded by `Pw n L = 2^W n L`; the largest
intermediate of the guard is a word, hence `< 2^width = Pw^16`.  Concretely at
`L = 2`, `u = 6`: `sampleSize = 187409`, `n = 2^200 * 187409` has 218 bits,
`W = 226`, `width = 3616` bits, so `n < 2^218` is far below `2^3616`.
The new *mathematical* constants (`2^200`, `2^205`, `2^53`, `15000`, `10^8`)
never enter a register: they only shape `n` and the thresholds, which are
then bounded by `Pw`.  No overflow is introduced.  **Verdict: PASS.**

## 6. The note, the gap map and the verifier

Rerun on this branch:

- `python3 docs/research/verify_506_guard_q59.py`: `OK: 103 checks, 30 mutations rejected`.
- `python3 docs/research/verify_506_m2_gap_map.py`: `OK` (1542 checks) after
  the E43 repairs.
- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.

Pins are by parsed statement, not by name or substring: `declarations()`
scans each `theorem`/`lemma` with balanced brackets up to the top-level
`:=` and compares the normalised statement exactly; `definitions()` does the
same for the two `def`s; a completeness check rejects any unpinned
declaration and a duplicate-name check rejects repeats.  The registration
list is compared in order, and the E43 entry is parsed into fields and
compared field by field (exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE`,
`STATUS`; `LABEL: OPEN`; `NOTE` cites the q59 note; `STATUS` equals the
note's `STATUS`).  These are statement-level pins, not name or substring
pins, and I found no pin that could be satisfied by a substring.

Limits I noted: `verify_note` falls back to prose markers (e.g. `2^53 N`),
which is acceptable for prose but not statement-level; and the source pins
cover exactly the one decoder and one gate statement the module reads
(`feasible5_estimator_unconditional`, `gate_of_sample_bound_53`).

Further mutations: the packet's suite rejects 30.  I wrote 18 *new* ones in
[`verify_506_guard_q59_review.py`](verify_506_guard_q59_review.py), reusing
the parsers but none of the mutation list: strict `δ` bound in
`feasible5_sampleSize`, rounding constant, swapped `guardSample` arguments,
the design cost shape, the initial memory bound, `Nat.ceil -> Nat.floor`,
`2^200 -> 2^199`, an appended `axiom`, registration order, an extra
registration, a duplicated E43 `STATUS`, a `STATUS` number, `LABEL` closed,
note/entry divergence, a renamed Ledger field, the note's least shift, the
decoder conclusion and the gate conclusion.  All 18 are rejected.  One of
them first *survived* - the decoder-conclusion mutation - because the target
string also matched an unpinned decoder theorem; retargeted to the pinned
statement it is rejected.  That is a real property of a narrow pin, not a
defect of the verifier, but it is why the mutation must hit the pinned text.

Repair **R-Q59-4**: the E43 `AUDIT`/`AUDIT-STATUS` pair now cites this
review and its verdict (exactly one of each, replacing the q58 pair; the
q59 `NOTE`/`STATUS` remain, one of each), and `verify_506_guard_q59.py` was
re-pointed (`REVIEW`, `REVIEW_VERDICT`, docstring).  **Verdict: PASS with
repairs R-Q59-2, R-Q59-4.**

## 7. The failed-approach record

The note records: "The dependency build was killed twice with `SIGKILL` and
no olean written, with about 12.5 GB of memory available: this was the
backend failure of the session, not an out-of-memory conclusion."

The second half of that sentence is an attribution, not an observation.
My independent evidence: I reproduced two `SIGKILL`s of multi-module Lake
invocations with about 12.7 GB "available", while single-module builds
succeeded; the cgroup has a 15 GB memory limit (15032385536 bytes) that
includes page cache, `memory.peak` is 15035379712 (at the limit), and
`oom_kill` is 29.  After evicting page cache the full chain and the root
build succeeded with no new OOM kill.  So OOM cannot be ruled out, and "backend
failure" is not established.  What *is* accurate is that nothing was
abandoned for a mathematical reason and that the retry succeeded.  Repair
**R-Q59-3** corrects the wording in the Ledger.  **Verdict: PASS with
repairs R-Q59-3.**

## 8. The root build

`lake build AssemblyP1` (single-threaded, foreground, memory checked first,
after evicting page cache) completed: **Build completed successfully
(10106 jobs)**.  The ten registration lines print only
`[propext, Classical.choice, Quot.sound]`.  It can be built here.
**Verdict: PASS.**

## Repairs made

- **R-Q59-1** (note, E43 entry STATUS): the remaining runtime case is
  described as *below* `6 <= u`, distinguishing the design
  (`u = 3,4,5`, `δ = 2^-u`) from the general capstone (only `δ = 1/8`,
  `u = 5`).  Applied in the Status paragraph, the result table, Section 3,
  the `STATUS` line (and the E43 entry regenerated from it) and the Ledger.
- **R-Q59-2** (note): the `53` is described as least *for the derivation's
  `8 * 10^7` margin*, not proved least for the gate itself; and
  `hex` is described as a hypothesis of the competitiveness theorems,
  discharged by `exists_feasible5` for `3 <= u`.
- **R-Q59-3** (note, Ledger): the `SIGKILL` attribution is corrected to
  "cause not established"; the 15 GB cgroup limit including page cache and
  the recorded OOM kills are cited.
- **R-Q59-4** (verifier, gap map): `verify_506_guard_q59.py` re-pointed to
  this review; E43 `AUDIT`/`AUDIT-STATUS` replaced by this review's citation
  and verdict (one line each); `verify_506_guard_q59_review.py` added with
  18 new mutations and the exact arithmetic recounts.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs R-Q59-1..4, E43 stays OPEN**

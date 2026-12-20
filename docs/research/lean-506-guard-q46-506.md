# Operational word-RAM refinement of the whole guard assembly, part 20: the letter pass assembled with the genome pass into the guard bundle (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM40.lean`; the letter-accumulator pass
`letterAccCode` is now assembled with the genome pass `preCodeW` into the
`GuardIn20W` record, with an exact cost and the `SupIn` record reassembled
too, and the E43 composition carries the explicit total constant
`C = 800271`; the `(Q)` table and the `56^(L-1)` loop are still prepared
inputs, so E43 stays OPEN**.
Session 50, 2026-12-20, branch `research/506-s50-leanq46-20261220` (based on
`origin/optimal-noisy`, `2f88ae87` at creation).  Exactly `epsilon = 1/20`;
no other noise rate is considered.  No milestone completion, `(GUARD)`,
Theorem SG/SP or general lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q45-506.md](lean-506-guard-q45-506.md) and its
review [lean-506-guard-q45-review-506.md](lean-506-guard-q45-review-506.md)
(PASS with repairs R1-R4; E43 stays OPEN),
[lean-506-guard-q44-506.md](lean-506-guard-q44-506.md),
[lean-506-guard-q43-506.md](lean-506-guard-q43-506.md) and the earlier
q-notes.  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean`.

Companion finite verifier: [verify_506_guard_q46.py](verify_506_guard_q46.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations instead of matching by substring and rejects a
statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) The `preCodeW` assembly into `GuardIn20W` from `letterAcc_runs` + `guardIn20W_frame` | **DONE.**  `letterAcc_pre_guard_runs`: at the concrete layout, `letterAccCode; preCodeW` runs in exactly `1 + (16 (n L) + 136 n + 105) + (30 L + 43)` steps and leaves both `GuardIn20W` and `SupIn` true.  The composite frame is the letter-pass frame followed by the genome-pass frame, and the two records are rebuilt by `guardIn20W_frame` and `supIn_frame`. |
| (2) The `(Q)` table in-program with `Runs`/spec | Not done; `QTabMem` is still a prepared input. |
| (3) The `56^(L-1)` exponentiation loop with `Runs`/spec | Not done; `B2 = 2 * 56 ^ (L - 1)` is still a parameter. |
| (4) Drop the prepared inputs from `GuardIn20W` and close E43 | Not done: `hAcc` and `hQTab` are still fields of the input bundle (the letter pass rebuilds the accumulator values, but the assembly theorem still starts from a `GuardIn20W`), and E43 stays OPEN. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `letterAcc_pre_guard_runs`, `e43_letter_total_runsW`,
`e43_letter_total_boundW`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM40.lean` contains:

* **The two-pass assembly.**  `letterAcc_pre_guard_runs` takes
  `LayoutW n L u`, `UWordFits n L`, `17 <= n L`, a `GuardIn20W` and a
  `SupIn` at the concrete bases, and runs
  `.seq (letterAccCode n L) (preCodeW n L)`.  The letter pass
  (`Noisy5BLGuardRAM39.letterAcc_runs`) builds
  `AccMem (letterSum rr) (letterSqSum rr)` at `n L + 4`/`n L + 8` and zeroes
  the count table; the genome pass (`Noisy5BLGuardRAM36.preCodeW_runs`) then
  rebuilds `GMem` and the count table `CntMem cbW (fun a => readCount g a)`,
  preserves the accumulators and the genome region, and yields a
  `PassFrame` outside `[gBaseW, gBaseW+L)` and `[cbW, cbW+4)`.  The composite
  frame is the transitive composition of the two frames.  Registers `0` and
  `1` are preserved by both passes, so `guardIn20W_frame` and `supIn_frame`
  rebuild every field of the two records.
* **The E43 composition.**  `e43_letter_total_runsW` appends `e43CodeW`
  (`Noisy5BLGuardRAM35.e43_after_pre_runs`), so the guard runs after the
  larger prefix with cost
  `1 + (1 + (16 (n L) + 136 n + 105) + (30 L + 43)) + K`,
  `K <= 800008 (n L + 1)`, and the `psiOK` output.
* **The explicit constant.**  `e43_letter_total_boundW` bounds the whole
  composition by `800271 (n L + 1)`: the letter pass and the genome pass
  fit in `262 (n L + 1)` (the letter pass in `189 (n L + 1)`, the genome
  pass in `73 (n L + 1)`), and `1 + 262 + 800008 = 800271` (the extra
  sequencing step is absorbed by `nL + 1 >= 2`, since `n >= 1` and `L >= 2`).

## 2. What remains, and why

The remaining pieces are:

* **The `(Q)` table.**  `QTabMem` is a per-group record over `GQ u` groups
  (`9 GQ u` words); building it needs a loop over the reads with a
  monotonically moving group pointer and the per-read letter counts.  No
  `Runs` theorem for it exists, so it stays a prepared input of
  `GuardIn20W`.
* **The scratch constants and `B2`.**  `3481 L`, `59 L`, `bT L u`,
  `bDen n L`, `GB L`, `0`, `1`, `L` are closed arithmetic, but
  `B2 = 2 * 56 ^ (L - 1)` needs an exponentiation loop with `L - 1`
  multiplications; there is no proved `Runs` for that loop either.
* **Dropping `hAcc` and `hQTab` from the input bundle.**  The letter pass
  overwrites the accumulator cells, so their final values no longer depend
  on the input `hAcc`; but the assembly theorem's frame argument still
  compares them with the assumed input values, and no structure without
  those fields has been assembled.  This is formalization work, not a
  mathematical obstruction.

Because these are inputs of the bundle, the E43 theorem of this packet
covers the letter-accumulator pass and the genome pass *given* the `(Q)`
table and the scratch constants (including `B2`), not their preprocessing.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet
adds the letter-accumulator pass to the in-program preprocessing and
assembles it with the genome pass into the guard bundle, with the explicit
total constant `C = 800271` for the composed run; the `(Q)` table and the
scratch constants (including `B2`) are still prepared inputs, so the
milestone item remains open.

STATUS: <<E43 stays OPEN: Noisy5BLGuardRAM40 proves letterAcc_pre_guard_runs (letterAccCode; preCodeW runs in 1 + (16 (n L) + 136 n + 105) + (30 L + 43) steps and leaves GuardIn20W and SupIn true), e43_letter_total_runsW (the guard afterwards with K <= 800008 (n L + 1)) and e43_letter_total_boundW (the explicit total 800271 (n L + 1)); but the (Q) table and the 56^(L-1) exponentiation loop are still prepared inputs, and hAcc and hQTab are still fields of the input bundle, so the E43 theorem including their preprocessing is not proved.>>

## 4. What the verifier checks

[verify_506_guard_q46.py](verify_506_guard_q46.py) parses the sources
(comments stripped, whitespace normalised) and checks the pinned
declarations by exact comparison of their normalised text:

* the exact whole-statement declarations of the three theorems of
  `Noisy5BLGuardRAM40` (binders and type up to the proof), with a
  completeness check that rejects a new unpinned declaration of any form;
* the exact cost expressions parsed out of the statements:
  `1 + (16 * (n * L) + 136 * n + 105) + (30 * L + 43)` in
  `letterAcc_pre_guard_runs`,
  `1 + (1 + (16 * (n * L) + 136 * n + 105) + (30 * L + 43)) + K` and
  `800008 * (n * L + 1)` in `e43_letter_total_runsW`, and
  `800271 * (n * L + 1)` in `e43_letter_total_boundW`;
* the bundle conclusions of the assembly (`GuardIn20W` and `SupIn` at the
  same concrete bases as the inputs) and the `psiOK` output of the two E43
  theorems;
* no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in the module;
* the exact ordered registration list of the `RAM40` lines in
  `AssemblyP1.lean`;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE`
  and `STATUS` line, the `NOTE` cites this note's Section 3, the `STATUS`
  quote is the one in Section 3 and the label is still `OPEN`;
* the note still marks the unfinished pieces as not done (the result rows
  for items (2)-(4), the `(Q)` table, the `56^(L-1)` loop and the remaining
  prepared inputs);
* a mutation suite (cost, statement, constant, registration, gap-map and
  note mutations) is rejected.

It checks no proof term; those are checked by `lake build`.

## Ledger

- **Question.** Can the letter-accumulator pass be assembled with the
  genome pass into the `GuardIn20W` and `SupIn` records, with an exact
  cost, as the next step of dropping the prepared inputs and closing E43?
- **Result.** Yes: `letterAcc_pre_guard_runs` proves
  `Runs (.seq (letterAccCode n L) (preCodeW n L))` in
  `1 + (16 (n L) + 136 n + 105) + (30 L + 43)` steps leaving both records
  true; `e43_letter_total_runsW` appends the guard with
  `K <= 800008 (n L + 1)` and `e43_letter_total_boundW` gives the explicit
  total `800271 (n L + 1)`.  The `(Q)` table and the `56^(L-1)` loop are not
  done, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for the module (`lake build
  --wfail` clean for `AssemblyP1.Noisy5BLGuardRAM40` and for
  `AssemblyP1`; every new endpoint reports only subsets of
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  statement-level check of the parsed declarations in the verifier.  Not
  reviewed in this packet.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); in the
  assembled statements the concrete layout `LayoutW n L u` (and
  `UWordFits n L`, `17 <= n L` for the assembly), and the two input bundles
  `GuardIn20W` and `SupIn` at the concrete bases.  The E43 composition adds
  `GateFacts n L u`, `2 <= L`, `3 <= u`, `6 <= u` and `gate L u n = true`.
- **Evidence.** [Noisy5BLGuardRAM40.lean](../../AssemblyP1/Noisy5BLGuardRAM40.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q46.py](verify_506_guard_q46.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) `omega` cannot see the fields of a bundle
  hypothesis: the goals `0 < L` and the strict genome bound are proved from
  `17 <= n L` (by cases on `L = 0`) and from `LayoutW.hRbW` with `gbW`
  unfolded, not from `omega` over `LayoutW`/`GuardIn20W`.  (b) Named
  arguments of `preCodeW_runs` must use the underscore-prefixed parameter
  names `_qbase`/`_bndBase`.  (c) `nlinarith` on the `Nat` products hit
  `maxRecDepth`; the arithmetic side conditions are explicit `Nat` chains
  (`Nat.add_le_add`, `Nat.mul_le_mul_left`, `ring`) followed by `omega`.
- **Recommended next packet.** The `(Q)` table in-program with
  `Runs`/`QTabMem`, then the `56^(L-1)` exponentiation loop; after that,
  drop `hAcc`/`hQTab` from the input bundle and close E43.
- **Branch and commit.** `research/506-s50-leanq46-20261220`, based on
  `origin/optimal-noisy` (`2f88ae87` at creation).

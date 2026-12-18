# Independent review of the q34 large-`L` guard assembly and the width-dependent scratch base (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Reviewed packet: the q34 part of `research/506-s50-leanq34-20261218`
(tip `f5887dea`), namely `AssemblyP1/Noisy5BLGuardRAM26.lean`,
`AssemblyP1/Noisy5BLGuardRAM27.lean`, their `#print axioms` registrations in
`AssemblyP1.lean`, [lean-506-guard-q34-506.md](lean-506-guard-q34-506.md),
[verify_506_guard_q34.py](verify_506_guard_q34.py) and the E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md).  q33 and earlier stages are not
re-reviewed; they are used only where q34 depends on them (`lGuard_runsW`,
`psiOK_big_iff`, `GuardIn`/`GuardIn20`/`SupIn`, `GateFacts`,
`ScratchBelowLayout`, `uCode_runs`).

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 3, exactly `eps = 1/20`).  No other noise rate is
considered, and this review claims no milestone completion, no `(GUARD)`,
no Theorem SG/SP and no general lower bound; E43 stays OPEN.

Method: read both modules, the note, the verifier and every cited
predecessor; rebuild with `lake build --wfail` for `RAM26`, `RAM27` and the
whole `AssemblyP1` library; `#print axioms` every registered endpoint;
kernel-check a new instance file
([verify_506_guard_q34_review_instance.lean](verify_506_guard_q34_review_instance.lean));
re-run the q34 verifier, the gap-map verifier, the documentation check, the
headline check and the proof-link tests; probe the verifier both through
its own mutation suite (25 mutations) and independently on a copied source
tree (15 single-edit source mutations, all rejected); and check
`git merge-tree` against `origin/optimal-noisy`.

## Verdicts

| Item | Subject | Verdict |
|---|---|---|
| 1 | `uSetup_spec` | **PASS** |
| 2 | `uCode_preserves_zero_one` and the bundle transfers | **PASS** |
| 3 | `gateSmall_at_u34_of_gate` | **PASS** |
| 4 | `bigCode_runs` | **PASS** |
| 5 | `Noisy5BLGuardRAM27`: `SBw`, `nL_lt_SBw`, `SBw_ne_acc`, `fixed_SB_clash_at`, `SBw_add_lt_width`, `exists_scratchBelowLayoutW` | **PASS with repairs** (R1) |
| 6 | Hypotheses of the new endpoints are not too strong and not vacuous | **PASS with repairs** (R2) |
| 7 | Width and overflow | **PASS** |
| 8 | Build and axioms | **PASS** |
| 9 | Note, gap map and verifier | **PASS with repairs** (R3, R4) |
| 10 | Failed-approach record | **PASS with repairs** (R4) |

## Repairs

* **R1** `AssemblyP1/Noisy5BLGuardRAM27.lean`: `SBw_add_lt_width` was stated
  for `k < 16`, but `GuardIn20` uses the scratch cells `SB + 0` through
  `SB + 16` (in particular `hMemL : memVal st (SB + 16) = L`), and the fixed
  theorem `SB_add_lt_width` uses `k < 32`.  The theorem now covers
  `k < 32` (same proof scheme, `Pw^2 + 32 <= Pw^3` instead of
  `Pw^2 + 16 <= Pw^3`); this strengthens a true statement and closes the
  off-by-one.  [verify_506_guard_q34.py](verify_506_guard_q34.py) now
  expects the `k < 32` signature and has a mutation for a return to
  `k < 16`.
* **R2** Added
  [verify_506_guard_q34_review_instance.lean](verify_506_guard_q34_review_instance.lean):
  at `L = 2`, `u = 3`, `n = 140000000` it proves `gate 2 3 140000000 = true`
  and `gate 2 3 139999999 = false` (the exact threshold),
  `gateSmall 2 37 140000000 = true` via `gateSmall_at_u34_of_gate`,
  `GateFacts 140000000 2 3` via `GateFacts.of_gate`, the conclusion of
  `exists_scratchBelowLayoutW` at those values, and `SBw 2 3 + 16 <
  2 ^ width 2 3` via the repaired `SBw_add_lt_width`.  It compiles with
  `lake env lean`; it evaluates only numerals and a short `Nat.log`, no large
  `Finset` cardinality or `List.ofFn`.
* **R3** [verify_506_guard_q34.py](verify_506_guard_q34.py): the original
  registration mutation compared `EXPECTED_REGISTRATIONS[:-1]` with
  `EXPECTED_REGISTRATIONS`, and the forbidden-token mutation searched a
  hand-written string rather than the source, so neither exercised the real
  check.  The registration mutations now act on the list parsed from
  `AssemblyP1.lean` (drop the last line, rename the last endpoint), the
  forbidden-token mutation injects `sorry` into the real source text, and
  there are new mutations for a dropped `uSetup` pair, a swapped
  `lGuardCode`/`failCode` branch and the `SBw_add_lt_width` range.  The
  script now also checks that both `RAM26` and `RAM27` are imported.  It
  reports `OK (64 checks, 25 mutations rejected)`.
* **R4** [lean-506-guard-q34-506.md](lean-506-guard-q34-506.md): the base tip
  was stale (`e99d1a93`; the branch actually sits on `be450e71`); Section 4
  said the small branch needs "the `(S)` chain at `u + 34`, then `(U')`",
  contradicting the recommended order and the ledger; the note now records
  why `(U')` must come first and the primitivity-array confinement gap
  (item 10 below); the `SBw_add_lt_width` range, the verifier's
  registration scope, the build/axiom counts and the branch/commit list were
  updated; the E43 entry now cites this review and carries its
  AUDIT-STATUS.

## Item-by-item evidence

### 1. `uSetup_spec`: PASS

`uSetup = [(rOne, SB + 7), (rSumBase, SB + 3), (rSqBase, SB + 4)]`
(`rOne = 10`, `rSumBase = 15`, `rSqBase = 16`) is exactly the three scratch
cells.  `ldList_spec` is applied with `uVals` (`10 => 1`, `15 => nL + 4`,
`16 => nL + 8`, else `0`); the cell fits come from `SB_add_lt_width`
(`k < 32`), and the three memory hypotheses are exactly `GuardIn.hOne`,
`hNL4`, `hNL8`.  The conclusion gives the three register values and
`(execBlock (ldList uSetup) st).mem = st.mem`; no other `GuardIn` field is
used.  `uSetup_length = 3` and the six instructions are checked by
`block_runs` in `bigCode_runs` (cost 13).

### 2. `uCode_preserves_zero_one`: PASS

`uCode = block [.imm rLHS 0, .imm rRHS 0, .imm rA2 4]; uLoop; block uFinal`.
`uBody_preserves` lists exactly the eight registers written by `uStep`
(`rA2`, `rAdr`, `rTmp`, `rAdr2`, `rTmp2`, `rLHS`, `rU`, `rRHS`), so
`uLoop_preserves` gives preservation of any `r` different from all eight;
`preserves_block` covers the first and last blocks.  For `rN = 0` and
`rL = 1` every `(by decide)` side condition is a numeral disequality, and
neither `uFinal` nor the initial block writes `0` or `1`.  The transfers are
sound: `GuardIn.of_mem_eq` and `GuardIn20.of_mem_eq` take the memory
equation `t1.mem = st.mem` and the two register values, and
`SupIn.of_mem_eq` takes `regVal t1 1 = regVal st 1` (proved by
`hL1.trans hin.hL.symm`).  `uCode_runs` supplies the memory equation and the
exact cost `111`.

### 3. `gateSmall_at_u34_of_gate`: PASS

`gate L u n = true` is `10^7 L (u + ceilLog2 L + 3) <= n`, and
`gateSmall L (u + 34) n` is `10^6 L (u + 34 + ceilLog2 L + 1) <= n`.  The
proof shows
`u + 34 + ceilLog2 L + 1 <= 10 * (u + ceilLog2 L + 3)` (true for all
`u`, `ceilLog2 L`), multiplies by `10^6 L` and uses
`10^6 * 10 = 10^7`, then transitivity with the gate.  `2 <= L` is used only
to record `1 <= ceilLog2 L` (`Nat.clog_pos`); the comparison itself does not
need it (the note's Section 1.3 now says so).  No `L`-specific case split or hidden hypothesis.

### 4. `bigCode_runs`: PASS

`bigCode = .seq (block (ldList uSetup)) (.seq uCode (.branch rOK lGuardCode failCode))`
is exactly `uSetup; uCode; branch (U') lGuard fail`; `rOK = 12` and
`outOK` is the abbreviation `rOK` (`Noisy5BLGuardRAM19.outOK`), so the branch
test and the output register are the same.  The failure leaf is
`failCode = block [.imm outOK 0]`.  The `Runs` value is built from
`block_runs`, `uCode_runs` (cost 111), `Runs.yes`/`Runs.no` and `Runs.seq`;
there is no oracle, no cost-free step and every instruction is an
`Instr` of `CleanRAMMachine`.  The `cases hu : uOK rr` split:
on failure `Runs.no` uses `(t1.get outOK).val = 0`, `fail_val` gives output
`0`, and `psiOK` is false because `psiOK_big_iff` (for `18 <= L`) says
`psiOK = allOK && uOK` and `uOK` failed; on success `Runs.yes` uses the
value `1`, `lGuard_runsW` leaves `allOK`, and `if_eq_if` converts
`(if allOK then 1 else 0)` into `(if psiOK then 1 else 0)`.  The cost is
recomputed as follows, with `K <= 400000 * (nL + 1)` for `lGuard`:

| Stage | Cost |
|---|---|
| `uSetup` block | `13` |
| `uCode` | `111` |
| branch | `1` |
| `lGuard` (success) | `K` |
| failure leaf | `3` |

Success path: `1 + 13 + (1 + 111 + (1 + K)) = 127 + K <= 800000 * (nL + 1)`;
failure path: `1 + 13 + (1 + 111 + (1 + 3)) = 130`.  The `Runs` costs
include every `Runs.seq` node (`1 + j + k`), so the arithmetic matches the
inductive definition.  The theorem assumes `18 <= L` and makes no claim for
`L <= 17`; that side is not assembled anywhere on the branch.

### 5. `Noisy5BLGuardRAM27`: PASS with repairs (R1)

`SBw n L = Pw n L ^ 2`.  `nL_lt_SBw`: from `nL + L + 2 < Pw` one gets
`nL < Pw` and `2 <= Pw`, hence `nL + 4 < Pw^2`; `SBw_ne_acc` is
`omega` from it, so the q33 clash cell cannot coincide.  `fixed_SB_clash_at`
is the q33 obstruction instance: `SB = 2^100` and
`2^100 + 3 = 1 * (2^100 - 1) + 4`.  `SBw_add_lt_width` was `k < 16` and is
now `k < 32` (R1): `W >= 8`, so `Pw >= 256`, `Pw^2 + k <= Pw^3` for
`k < 32`, and `Pw^3 < 2^width` because `3 < 16`.  `ScratchBelowLayoutW` has
exactly the 15 address fields of the q33 `ScratchBelowLayout` with `SB`
replaced by `SBw n L` (the verifier checks the field list), and
`exists_scratchBelowLayoutW` constructs
`bndBase = SBw + 32 + (nL + 16) + (2L + 32) + (22 + 9 GQ u)`,
`rb = bndBase + 2 GB L`, `gb = rb + nL`, `cb = 17`, `qbase = 21`,
`gBase = 25` and bounds each region by `Pw^4`/`Pw^5` (Section 7).  The module
docstring and the note say plainly that `GuardIn20` is still written with
the fixed `SB` and that no state is constructed.

### 6. Hypotheses of the new endpoints: PASS with repairs (R2)

No endpoint is vacuous: R2's instance file inhabits `gate` at the exact
threshold, `gateSmall_at_u34_of_gate`, `GateFacts`, the conclusion of
`exists_scratchBelowLayoutW` and `SBw_add_lt_width` at `k = 16`, all at
concrete values.  `exists_scratchBelowLayoutW` assumes `GateFacts n L u`,
which is the intended admissibility bundle and is inhabited (R2).
Observations about strength, none of them a defect worth changing a
registered statement for: `bigCode_runs` takes `hin : GuardIn` although
`GuardIn20` extends it (`hbin.toGuardIn` would do), and `hL0` follows from
`hL2`; `gateSmall_at_u34_of_gate`'s `hL2` is only used for the recorded
`ceilLog2` positivity (item 3).  None of these hypotheses is unsatisfiable
or hides a case split.

### 7. Width and overflow: PASS

In `bigCode_runs`, `u + 34 < 2^width` is an explicit hypothesis (needed by
the `(S)` bump), and all `uCode` intermediates are below `2^width` by
`uWordFits_of_gate`/`uStatFits_of_gate` (products such as
`180 * (n * S)`, `37 * (L * (n - 1) * n) + 180 * S2`).  In
`Noisy5BLGuardRAM27` the largest constructed intermediate is
`rb + nL + L = gb + L = scratchBelowBaseW + 2 GB L + nL + L`, bounded by
`Pw n L ^ 5`, and `Pw^5 < 2^width` since `5 < 16` and `width = 16 W`.
Smaller ones: `bndBase + 2 GB L <= Pw^4`, `SBw + k <= Pw^3` (`k < 32`),
`nL + 12 <= Pw^2`, `21 + 9 GQ u <= Pw^2`, `25 + 2L <= Pw^2`.  No
intermediate exceeds a word.

### 8. Build and axioms: PASS

`LEAN_NUM_THREADS=1`, one build at a time, with the Mathlib cache from the
read-only `check` tree (`.lake/build` and config copied, `.lake/packages`
symlinked):

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM26`: 9397 jobs, clean.
* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM27`: 9398 jobs, clean.
* `lake build --wfail AssemblyP1`: 10078 jobs, clean (exit 0).

`#print axioms` (all are subsets of the three standard axioms):

* `uSetup_spec`, `gateSmall_at_u34_of_gate`, `bigCode_runs`,
  `nL_lt_SBw`, `SBw_ne_acc`, `SBw_add_lt_width`,
  `exists_scratchBelowLayoutW`: `[propext, Classical.choice, Quot.sound]`;
* `uCode_preserves_zero_one`, `fixed_SB_clash_at`: `[propext]`.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` occurs in either module (the verifier scans both after
comment stripping).  `paper/test-proof-links.py`: 12 tests, OK.
`scripts/check-headlines.py`: 133 headline statements, 52 MainResults
signatures, all linked.

### 9. Note, gap map and verifier: PASS with repairs (R3, R4)

E43 stays OPEN in the entry and in the note §7.  The note's Section 0 table
labels the small-`L` branch, the inhabited `GuardIn20` bundle, the derived
tables and the exact E43 theorem as not done, matching the sources: no
`Runs` endpoint with `L <= 17` exists, `GuardIn20` still has the fixed
`SB`, and no derived-table construction is present.  The verifier parses
declarations (binders and type up to the proof) and normalises whitespace
before an exact comparison; it does not use substring matching for the
statement checks.  Its mutation suite rejects 25 mutations after R3,
covering programs, statements, cost, gate range, layout fields,
registrations and forbidden tokens, and an independent probe on a copied
source tree (15 single-edit mutations of the two modules and
`AssemblyP1.lean`: programs, statements, cost, gate range, `SBw` body,
layout field, registrations, injected `sorry`) rejects all 15.
`python3
docs/research/verify_506_guard_q34.py` gives
`OK (64 checks, 25 mutations rejected)`;
`python3 docs/research/verify_506_m2_gap_map.py` and
`python3 scripts/check-research-docs.py` pass after the gap-map update.
One residual limitation: the verifier checks no proof term, only the parsed
statements and structure; the proofs are covered by the kernel build.

### 10. Failed-approach record: PASS with repairs (R4)

The record in the note is now: `(U')` after the `L`-conditional guard is
not used because `bumpU_spec` writes the exponent cell `1` to `u + 34`, the
`(S)` chain clobbers register inputs and writes cell `5` (`sLinSetup` in
the `(S)` linear test), and `uCode` overwrites `outOK`; and
primitivity after `(S)` is blocked because the failure array
`[gBase + L, gBase + 2L)` (`primSetup` sets `fBase = gBase + L`,
`primPost` stores there) is not confined by `GuardIn20` (its `hGBaseOut`
only separates `gBase` from the `(BND)` table) and `sConj_runs` returns no
memory footprint.  These statements match the sources read above.  They are
not an excuse for a finished goal: the only `Runs` assembly on the branch is
the large-`L` one (`bigCode_runs`, with `h18`), and the small branch really
has no endpoint.

## Checks run

```
LEAN_NUM_THREADS=1 lake build --wfail AssemblyP1.Noisy5BLGuardRAM26   # 9397 jobs
LEAN_NUM_THREADS=1 lake build --wfail AssemblyP1.Noisy5BLGuardRAM27   # 9398 jobs
LEAN_NUM_THREADS=1 lake build --wfail AssemblyP1                      # 10078 jobs, exit 0
LEAN_NUM_THREADS=1 lake env lean docs/research/verify_506_guard_q34_review_instance.lean
python3 docs/research/verify_506_guard_q34.py        # OK (64 checks, 25 mutations rejected)
python3 docs/research/verify_506_m2_gap_map.py       # OK
python3 scripts/check-research-docs.py               # pass
python3 paper/test-proof-links.py                    # 12 tests, OK
python3 scripts/check-headlines.py                   # 133 statements, 52 MainResults
git merge-tree --write-tree origin/optimal-noisy HEAD # clean tree, exit 0
```

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (R1 is a Lean statement strengthening; R2-R4 are evidence, verifier and documentation); all ten packet items pass after the repairs; the large-`L` branch is one genuine `Runs` of `uSetup; uCode; branch (U') lGuard fail` costing at most `800000 (nL + 1)` and outputting exactly `psiOK` for `18 <= L`, `uSetup` loads exactly the three scratch cells without changing memory, `(U')` preserves registers `0`/`1`, and `gate L u n` with `2 <= L` implies `gateSmall L (u + 34) n`; `SBw = Pw^2` makes the q33 fixed-`SB` clash impossible, `SBw_add_lt_width` now covers `k < 32` (the `GuardIn20` scratch range) and the address layout is satisfiable for every `GateFacts` instance; the small-`L` branch, an inhabited `GuardIn20` bundle with width-dependent `SB`, the derived tables and the exact E43 theorem with explicit `C` are still not done, so E43 stays OPEN.

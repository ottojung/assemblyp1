# Review of q54: a guard bundle without the input genome region and count table (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **independent review of the packet branch
`research/506-s50-leanq54-20261221` at `ed2e6679`** (commits `bc8703ee`,
`e11e1876`, `ed2e6679`; based on `012ebd1f`) on
`research/506-s50-leanq54chk-20261221`, merged with `origin/optimal-noisy`
(`9cd211af`).  It reviews
[Noisy5BLGuardRAM50.lean](../../AssemblyP1/Noisy5BLGuardRAM50.lean), its ten
registrations in [AssemblyP1.lean](../../AssemblyP1.lean), the note
[lean-506-guard-q54-506.md](lean-506-guard-q54-506.md), the verifier
[verify_506_guard_q54.py](verify_506_guard_q54.py) and the E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md).  q41-q53 and all earlier stages are
already reviewed and merged (the q53 review was PASS with repairs
R-Q53-1..7, merged as 410) and are not re-reviewed here except where q54
depends on them.  Exactly `epsilon = 1/20`; no other noise rate is
considered.  No milestone completion, `(GUARD)`, Theorem SG/SP or general
lower bound is claimed.

## 0. Verdicts

| Item | Verdict |
|---|---|
| 1. The new module and registrations | **PASS** |
| 2. The smaller bundle and the four reproved passes | **PASS** |
| 3. `GuardIn20Pre49.toGuardIn20Pre50` | **PASS** |
| 4. The `B2` fit at `L <= 17` | **PASS** |
| 5. What is proved vs not (`hAcc`/`hQTab`/`B2`, E43) | **PASS** |
| 6. The claimed cost arithmetic | **PASS** |
| 7. Hypotheses, width and overflow | **PASS** (observations O1-O2, no repair) |
| 8. The note, gap map and verifier | **PASS with repairs** R-Q54-1, R-Q54-2 |
| 9. Failed-approach record | **PASS** (one entry independently corroborated) |
| 10. The root build | **PASS** (built here, `10101` jobs) |

Repairs applied on this review branch:

* **R-Q54-1.** The E43 gap-map entry still cited the q53 review in `AUDIT` and
  carried its `AUDIT-STATUS`, while `NOTE` and `STATUS` were already the q54
  ones.  `AUDIT` now cites this review's Overall section and `AUDIT-STATUS`
  quotes its verdict; `NOTE` and `STATUS` are unchanged.
  `verify_506_guard_q54.py` pins the two lines, and its re-pointing mutation
  now moves them to the q53 values.
* **R-Q54-2.** The note's Ledger still said "Not yet independently reviewed";
  it now points at this review.

No Lean statement was found wrong, so none was narrowed.  Observations O1
(the redundant `hu3` hypothesis) and O2 (`hL17` is a real restriction) are
recorded, not repaired.

## 1. The new module and registrations

`Noisy5BLGuardRAM50` is registered in `AssemblyP1.lean` (import at line 84)
and its ten endpoints appear in the `#print axioms` list (lines 2452-2461) in
the same order as the note: `GuardIn20W0.toGuardIn20W1`,
`GuardIn20W1.toGuardIn20W0`, `of_mem_eq_at_two1`, `zeroAll_reduced_runs1`,
`letterAcc_reduced_runs1`, `guardIn20W_frame_of1`, `e43_global_runsW1`,
`setup_runs50`, `e43_global_runsW_small1`,
`GuardIn20Pre49.toGuardIn20Pre50`.

Rebuilt in this session against the copied `/home/lubko/ap1-506/check`
prefix: `Noisy5BLGuardRAM22`..`49` in dependency order (the first
`RAM22` invocation was `SIGKILL`ed and the retry succeeded, the same symptom
as the packet's failed approach (a)), then `Noisy5BLGuardRAM50` in 27 s, with
`LEAN_NUM_THREADS=1`, `LAKE_JOBS=1` and memory checked before each build
(12.9-13.1 GB available, no swap).  `#print axioms` was re-run twice, by a
probe file (`lake env lean`) and through the root build:

| endpoint | axioms |
|---|---|
| `GuardIn20W0.toGuardIn20W1` | `[propext, Classical.choice, Quot.sound]` |
| `GuardIn20W1.toGuardIn20W0` | `[propext, Classical.choice, Quot.sound]` |
| `of_mem_eq_at_two1` | `[propext, Classical.choice, Quot.sound]` |
| `zeroAll_reduced_runs1` | `[propext, Classical.choice, Quot.sound]` |
| `letterAcc_reduced_runs1` | `[propext, Classical.choice, Quot.sound]` |
| `guardIn20W_frame_of1` | `[propext, Classical.choice, Quot.sound]` |
| `e43_global_runsW1` | `[propext, Classical.choice, Quot.sound]` |
| `setup_runs50` | `[propext, Classical.choice, Quot.sound]` |
| `e43_global_runsW_small1` | `[propext, Classical.choice, Quot.sound]` |
| `GuardIn20Pre49.toGuardIn20Pre50` | `[propext, Classical.choice, Quot.sound]` |

Each is a subset of `[propext, Classical.choice, Quot.sound]`.  Each
statement was read against its purpose: the two projections convert between
the bundles in the two directions (the second only when the two input
memories are supplied), `of_mem_eq_at_two1` rebuilds the bundle from a memory
image equal away from cell `2`, the four restated passes have the same
statements as in `Noisy5BLGuardRAM45` (Section 2), `setup_runs50` concludes
the `GuardIn20W1` instance with the concrete values, and
`e43_global_runsW_small1` composes the setup with the global guard on the
`L <= 17` branch.  No endpoint claims more than its proof delivers.

**Verdict: PASS.**

## 2. The smaller bundle and the four reproved passes

Parsed from the sources (comments stripped), the field lists are exactly:

* `GuardInW1` (15 fields) = `GuardInW0` (17) minus `hGMem` and `hCnt`, with
  nothing added and the order of the rest preserved;
* `GuardIn20W1` adds exactly the same 25 fields as `GuardIn20W0`, so it has
  40 fields instead of 42.

The four reproved statements were compared textually with their
`Noisy5BLGuardRAM45` originals after renaming the bundle and the `1` suffixes:

| new | old | difference |
|---|---|---|
| `zeroAll_reduced_runs1` | `zeroAll_reduced_runs` | none |
| `letterAcc_reduced_runs1` | `letterAcc_reduced_runs` | one blank line |
| `guardIn20W_frame_of1` | `guardIn20W_frame_of` | none |
| `e43_global_runsW1` | `e43_global_runsW` | `GuardIn20W.of_mem_eq_at_two` is now the local `of_mem_eq_at_two1` |

The proof bodies differ in the same way: the first three are copies modulo
the bundle name, and `e43_global_runsW1` differs only in that one call.  No
hypothesis was dropped, no conclusion weakened, no cost changed.  The old
bundle projects into the new one (`GuardIn20W0.toGuardIn20W1`) and the new
one returns to the old whenever `GMem` and `CntMem` are supplied
(`GuardIn20W1.toGuardIn20W0`), so the restatement is a genuine weakening of
the input assumptions, not a renaming.

`of_mem_eq_at_two1` is proved directly from `hmem` (a memory image equal away
from cell `2`), the two register values and `LayoutW`; each of the 40 fields
is either framed through `hmem` at an address below the width or carried
over unchanged.

**Verdict: PASS.**

## 3. `GuardIn20Pre49.toGuardIn20Pre50`

`GuardIn20Pre49` (RAM49) has exactly ten fields: the eight of
`GuardIn20Pre50` (`hN`, `hL`, `hU`, `hMem0`, `hMemRb`, `hMemGb`, `hReads`,
`hGenome`) plus `hGMem` and `hCnt`.  The theorem supplies exactly the eight,
field by field, from the corresponding old fields; the two memories are
discarded.  `setup_runs50` then repeats `setup_runs49`'s statement with the
same cost expression and the conclusion `GuardIn20W1`; its proof is the old
one minus the two goals `hGMem` and `hCnt` (a text diff shows no other
change).  The old layout is therefore an instance and the setup is not
weakened.

**Verdict: PASS.**

## 4. The `B2` fit at `L <= 17`

`e43_global_runsW1` still takes
`(hfit : 2 * 56 ^ (L - 1) < 2 ^ width n L)` as a hypothesis, exactly as
`e43_global_runsW` did, and its statement contains no `L <= 17`.
`e43_global_runsW_small1` takes `(hL17 : L <= 17)` and discharges the fit by
`b2_lt_width hF.hW hL17` (`Noisy5BLGuardRAM15`), whose hypotheses are
`35 <= W n L` (from `hF.hW`) and `L <= 17`.  The restriction is exact and
stated, in the theorem's binder, its docstring and the note's table.  No
general discharge is attempted, which is right:
`Noisy5BLGuardRAM46.b2_fit_fails` and `b2_fit_fails_gated` show the fit can
fail even under `GateFacts`.

**Verdict: PASS.**

## 5. What is proved vs not

* `hAcc`, `hQTab`: not fields of `GuardIn20W1`.  They are conclusions of
  `guardIn20W_frame_of1` (from separate hypotheses) and are produced inside
  `e43_global_runsW1` from the letter and `(Q)`-table passes; the docstring
  says "(no `hAcc`, no `hQTab`)" and this is exact.
* `B2`: a hypothesis of `e43_global_runsW1` in general, discharged only on
  `L <= 17`.  The note says so in its opening Status, its table, Section 2
  and Section 3.
* E43: stays OPEN.  No unconditional theorem with an explicit total `C` is
  proved; the general branch still assumes the `B2` fit.  The gap-map label
  is `OPEN` and its `STATUS` says "E43 is not refined".  This matches the
  scope lock: no milestone completion is claimed.

**Verdict: PASS.**

## 6. The claimed cost arithmetic

Recounted independently; each count is also the kernel-checked one, since
`Runs` is an exact step count.

* `zeroAll_reduced_runs1`: `73`.  The composition is
  `ldList 13 + zero4 15 + ldList 5 + zero4 15 + ldList 5 + zero4 15` plus the
  five `Runs.seq` ones: `68 + 5 = 73`.
* `letterAcc_reduced_runs1`: `1 + 73 + (1 + 17 + (16 (n L) + 136 n + 13)) =
  16 (n L) + 136 n + 105`, with `letterSetup` 17 and the letter pass
  `16 (n L) + 136 n + 13`.
* `setup_runs50`: `1 + (11 Nat.log 2 (n L + L + 2) + 36) +
  (1 + 5 + (1 + (10 ceilLog2 (16 L) + 31) + (2 * 96 + 1)))`, from
  `powCode` (`11 log + 36`), `prepCode` (5), `btCode`
  (`10 ceilLog2 (16 L) + 31`) and the 96-cell store phase (`2 * 96 + 1`),
  with three `seq` ones; `flat_specs48_length` is `96`.
* `e43_global_runsW1`: `1 + Kpre + Kg` with
  `Kpre = 32 (n L) + 272 n + 96 GQ u + 36 L + 217 <= 3533 (n L + 1)`
  (`pre_cost_bound`) and `Kg <= 800008 (n L + 1)` (`e43_after_pre_runs`);
  `1 + 3533 + 800008 = 803542`.
* `e43_global_runsW_small1`: the setup cost is at most `300 (n L + 1)`
  (`11 log <= 44 X`, `10 ceilLog2 (16 L) <= 160 X`, constants `268`), so
  `300 X + 803542 X = 803842 X <= 803843 X` for `X = n L + 1`.

All the numbers in the note and the gap-map `STATUS` are these.

**Verdict: PASS.**

## 7. Hypotheses, width and overflow

* **Not stronger than needed.**  The new passes take exactly the old
  hypotheses with two bundle fields fewer; `setup_runs50` and
  `e43_global_runsW_small1` take exactly the old ones with `GuardIn20Pre50`
  instead of `GuardIn20Pre49`.  `e43_global_runsW1` repeats both `hu3` and
  `hu6` because the old theorem did; `hu3` is redundant given `hu6` (O1,
  inherited from the q53 review), which is harmless.  `hL17` is a real
  restriction (O2).  The `B2` fit is necessary: the gated counterexample
  shows it cannot be dropped.
* **Not vacuous.**  `GuardIn20Pre50` is inhabited because `GuardIn20Pre49`
  is (it implies it, Section 3), and `GuardIn20W1` is produced from it by
  `setup_runs50`.  `gate L u n` is satisfiable (e.g. `L = 2`, `u = 6`,
  `n = 2 * 10^8`), and `GateFacts.of_gate` then builds `GateFacts`; the
  `L <= 17` branch is inhabited by `L = 2`.
* **Width and overflow.**  Every address used is below `2 ^ width n L`.
  The largest address expression anywhere in the packet is
  `gbW n L u + L`, which equals `rbW n L u + n * L + L` and is bounded by
  `hRbW : rbW + n * L + L < 2 ^ width n L` (the genome copy reads at most
  `gbW + L - 1`, and `hGbW` gives the same `<=` bound).  The next largest
  region end is `bndBaseW n L u + 2 * GB L = rbW n L u`, bounded by
  `hBndW`; the `(Q)` table end `qBaseW + 9 GQ u`, the genome region end
  `gBaseW + 2 L`, the accumulator end `n L + 12` and the count table end
  `cbW + 4` are bounded by `hQw`, `hGw`, `hAccW` and `hCb4`, and the high
  cells `SBw + k` (`k < 32`) by `SBw_add_lt_width`.  The largest stored
  values are the layout cells (`bT L u`, `bDen n L`, `GB L`, `3481 L`,
  `59 L`, bounded by the `LayoutW` fields) and `B2 = 2 * 56 ^ (L - 1)`,
  bounded by the `B2` fit in general and by `b2_lt_width` on `L <= 17`.
  No arithmetic wraps.

No hypothesis is vacuous or stronger than its use beyond the recorded O1.

**Verdict: PASS.**

## 8. The note, gap map and verifier

The note's result table, "what remains" section and E43 `STATUS` match the
modules: `hCnt`/`hGMem` are gone from the bundle and the low layout, the `B2`
fit is still a hypothesis in general, and E43 is still OPEN.  The gap-map
entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and `STATUS` line, and
the `STATUS` quote is the note's Section 3 verbatim.  Before the repair the
`AUDIT`/`AUDIT-STATUS` pair still cited the q53 review (R-Q54-1).

`verify_506_guard_q54.py` reruns `OK: 96 checks, 24 mutations rejected` as
delivered (`OK: 96 checks, 25 mutations rejected` after R-Q54-1, which
updates the `AUDIT`/`AUDIT-STATUS` pins and adds a mutation for the latter).  It
pins each declaration by **parsed statement** - SHA-256 of the normalised
binders and type up to the proof for theorems, of the whole body for
definitions and structures - not by name or substring, with a
completeness check that every declaration keyword belongs to a pinned
declaration and a duplicate-name check.  The field lists are parsed, the
costs are parsed out of the `Runs` conclusions, the registration list is
compared line by line after stripping comments, and the gap-map `NOTE` and
`STATUS` are compared with the note.

The 24 built-in mutations are real source edits and all are rejected.
Further independent mutations (a separate harness importing the verifier and
editing the real sources): 21 real mutations tried, 20 rejected, 1 survives.
Rejected, among others: `GuardInW1.hCb4` weakened `cb + 4 -> cb + 3`,
`GuardIn20W1.hRbW` weakened, `hu3` weakened, the `e43_global_runsW1` output
predicate replaced, `e43_global_runsW_small1` dropping the setup,
`GuardIn20Pre50.hMemRb` shifted, `of_mem_eq_at_two1` losing the width bound
of `hmem`, the scratch cost `+ 1`, the `CntMem` and `rAdr` conclusions
changed, the `GuardIn20W0.toGuardIn20W1` conclusion re-pointed, a duplicate
and an appended `#print axioms` line, the E43 `AUDIT` removed or duplicated,
the `AUDIT-STATUS` weakened, the E43 `STATUS` removed, the
`Pre49.toPre50` input re-pointed to `Pre48`, and the `hZero`/`hOnev` field
order swapped.  The survivor is a number in the note's prose
(`73 -> 74`): the note is pinned by markers and by its `STATUS`, not by a
whole-text hash, the same limitation the q53 review recorded.

After R-Q54-1, `python3 docs/research/verify_506_m2_gap_map.py` prints
`OK: 1488 gap-map checks passed` and `python3 scripts/check-research-docs.py`
prints `research documentation integrity checks passed`.

**Verdict: PASS with repairs R-Q54-1, R-Q54-2.**

## 9. Failed-approach record

The note's four entries are Lean-proof engineering, not mathematical
claims: (a) a prefix build invocation killed with `SIGKILL` and a successful
module-by-module retry, (b) a line-range cut into a docstring, (c) an
ambiguous `mem_eq_of_memVal_eq` when two modules are opened, (d) two
un-renamed names left by a mechanical rename.  I can confirm (a)'s symptom -
two of my builds were `SIGKILL`ed in this session and the retries succeeded -
and (c) and (d) are consistent with the final sources (only `RAM37`'s
`mem_eq_of_memVal_eq` is opened, and no un-renamed `zeroAll_reduced_runs` or
`GuardIn20Pre49` proof reference remains).  (b) is plausible but the
author's session history is not independently verifiable.  None of the four
is used as evidence in a proof.

**Verdict: PASS.**

## 10. The root build

`lake build AssemblyP1` (single-threaded, foreground, memory checked first:
12.9 GB available, no swap) completed successfully with exactly
**`10101` jobs** in 28 s against the copied prefix.  This is the packet's
claimed job count.  The `#print axioms` lines at `AssemblyP1.lean:2452-2461`
confirm the ten axiom sets of Section 1.  No warning was emitted for the new
module; the pre-existing unused-variable warning of `Noisy5BLGuardRAM43`
appears when that module is rebuilt, as the note says.

**Verdict: PASS.**

## Ledger

- **Question.** Can `hCnt`/`hGMem` be dropped from the reduced guard bundle
  and from the low input layout, by restating a smaller bundle and reproving
  `zeroAll_reduced_runs`, `letterAcc_reduced_runs`, `guardIn20W_frame_of` and
  `e43_global_runsW` against it, keeping the `B2` fit restricted to `L <= 17`?
- **Result.** Yes, exactly as the packet claims: `GuardInW1`/`GuardIn20W1`
  are the old bundles minus the two input memories (15/40 fields), the four
  passes are reproved with unchanged statements and costs
  (`73`; `16 (n L) + 136 n + 105`; `C = 803542`), `GuardIn20Pre50` drops the
  two regions from the input layout, `setup_runs50` has the unchanged setup
  cost, and `e43_global_runsW_small1` is `803843 * (n L + 1)` on `L <= 17`.
  The general `B2` fit remains a hypothesis, so E43 stays OPEN.  Two
  documentation repairs, none to a Lean statement.
- **Epistemic class.** Independent review plus kernel-checked Lean (rebuilt
  here, root build included), `#print axioms` re-run independently, and a
  re-run of the packet's finite verifier with 21 further mutations.  The
  non-vacuity argument is informal (an explicit gate instance plus the
  established `GuardIn20Pre` interface).
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
  copied build prefix from `/home/lubko/ap1-506/check`.
- **Evidence.** [Noisy5BLGuardRAM50.lean](../../AssemblyP1/Noisy5BLGuardRAM50.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean), the rebuilt
  library and root build, the axiom output, the two verifiers and
  `scripts/check-research-docs.py`.
- **Failed approaches.** Two whole-target builds were `SIGKILL`ed in this
  session (memory pressure on a shared machine); module-by-module retries
  succeeded.  Inherited from the packet: the four entries of Section 9.
- **Recommended next packet.** The `B2` word fit cannot be discharged in
  general, so decide whether the guard can avoid it (a different
  `56 ^ (L - 1)` loop bound or a case split beyond `L <= 17`), or state the
  exact conditional theorem that remains; the note's own recommendation.
- **Branch and commit.** `research/506-s50-leanq54chk-20261221`, based on
  `origin/research/506-s50-leanq54-20261221` (`ed2e6679`) merged with
  `origin/optimal-noisy` (`9cd211af`).

## Overall

The q54 packet is sound and does exactly what it targets.  The smaller
bundle is exactly the old one minus `hGMem`/`hCnt`, the four passes and the
setup are reproved with unchanged statements and costs, the low layout loses
the two regions through a complete field-by-field projection, and the `B2`
fit stays a hypothesis except on the stated `L <= 17` branch.  The module
builds, the root build is `10101` jobs and every endpoint's axioms are a
subset of `[propext, Classical.choice, Quot.sound]`.  The costs recount
exactly (`73`; `16 (n L) + 136 n + 105`; `803542`; `803843`), the largest
address is `gbW + L < 2 ^ width n L`, and E43 stays OPEN because the general
`B2` fit is not discharged.  The repairs are documentation (the E43
`AUDIT`/`AUDIT-STATUS` still citing q53, a stale "not yet reviewed" ledger
line) and the matching verifier pin; no Lean statement was changed.

Overall for merge into `optimal-noisy`: **PASS with repairs R-Q54-1..2, E43 stays OPEN**

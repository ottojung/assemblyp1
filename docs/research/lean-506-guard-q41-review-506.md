# Independent review of q41: the derived-table preprocessing frontier (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R2** (R1 a Lean module-docstring repair, R2 a
packet-note repair; no Lean statement changed; the module and the library
root were rebuilt after R1).  Session 50, 2026-12-19, reviewer branch
`research/506-s50-leanq41chk-20261219`, based on
`origin/research/506-s50-leanq41-20261219` (tip `9afd5309`) after merging
`origin/optimal-noisy` (`1892b2f6`).  Exactly `epsilon = 1/20`; no other
noise rate is considered.  No milestone completion, `(GUARD)`, Theorem SG/SP
or general lower bound is claimed, and E43 stays OPEN.

Reviewed: `AssemblyP1/Noisy5BLGuardRAM35.lean`, the new `#print axioms`
registrations in `AssemblyP1.lean`, `docs/research/lean-506-guard-q41-506.md`,
`docs/research/verify_506_guard_q41.py` and the E43 entry of
`docs/research/m2-gap-map-506.md`.  q40 and earlier stages are treated as
reviewed and merged; they are re-checked only where q41 depends on them.

## Verdicts

| Packet item | Verdict |
|---|---|
| 1. Derived tables built inside the guard in `O(nL)`, each a genuine `Runs` with recomputed cost | **PASS with repairs R1-R2**, as a report: the deliverable is **NOT DONE** (no table is built) and the note says so; the one operational program written, `preCode`, is a sketch whose loop exits at once |
| 2. `e43_runsW` carried through the derived tables | **PASS** for the composition `e43_after_pre_runs` (genuine `Runs.seq`, output exactly `psiOK`, guard constant recomputed); no table is carried |
| 3. The exact E43 theorem with an explicit `C` covering preprocessing and output | **PASS**: no explicit `C` is available and none is claimed; the note says PARTIAL and E43 stays OPEN |
| 4. Prepared inputs: which remain and why; E43 stays OPEN | **PASS with repairs R2**: all prepared inputs are listed with their intended builds; E43 is OPEN everywhere |
| 5. Hypotheses: not stronger than needed, not vacuous; kernel-checked instance | **PASS**: same hypotheses as `e43_runsW` plus an arbitrary prefix; inhabited at `n = 2*10^8, L = 2, u = 6` in [verify_506_guard_q41_review_instance.lean](verify_506_guard_q41_review_instance.lean) |
| 6. Width and overflow of every intermediate value | **PASS**: largest address expression `gb + L <= 2^width`; largest value `L + 1 <= SBw < 2^width`; checked at the instance |
| 7. Build and axioms, registrations, proof links, headline check | **PASS** |
| 8. Note, gap map and verifier: E43 OPEN, not-done parts labelled, verifier exact and non-vacuous | **PASS**: `OK: 457 checks, 19 mutations rejected`, and 25 further mutations (including statement-level ones) all rejected |
| 9. Failed-approach record | **PASS**: (c) reproduced; (a), (b), (d) not reproducible from the sources but consistent with them |

## 1. The derived tables (item 1: not done; documentation repaired)

**What exists.** `GuardIn20W` extends `GuardInW`, whose fields are exactly
the prepared inputs: `hReads : ReadsFlat st rb rr`,
`hGenome : GenomeFlat st gb g`, `hGMem : GMem st gBase g`,
`hCnt : CntMem st cb (readCount g)`,
`hAcc : AccMem st (nL+4) (nL+8) (letterSum rr) (letterSqSum rr)`,
`hQTab : QTabMem st qbase n L u rr`, and the scratch-constant fields
(`hCb`, `hGBase`, `hQBase`, ..., `hBndBase`, plus `B2`), together with the
word fits (`hCb4`, `hQw`, `hGw`) and the region disjointness fields
(`AssemblyP1/Noisy5BLGuardRAM30.lean`, Section 1).  All of them are
hypotheses of `e43_after_pre_runs`, not conclusions of any theorem of the
module.

**No table-building `Runs`.** `Noisy5BLGuardRAM35` has 13 theorems
(`encode_zero`, `OutFrame_refl`, `OutFrame_step`, `decide_ne_bne`,
`decide_preservesInstr`, `all_decide_preserves_eq`, `all_preserves_take_drop`,
`preSetup_length`, `preBody_length`, `prefixCount_le`, `update4_zero`,
`update4_zero_other`, `e43_after_pre_runs`), 5 definitions and the
`PreInv` structure.  The only theorem with a `Runs` conclusion is
`e43_after_pre_runs`, and its program is `.seq pre (e43CodeW n L)` with `pre`
an arbitrary parameter.  No theorem concludes `Runs` for the genome copy,
the count table, the letter accumulators, the `(Q)` table or the scratch
constants.  So for each table, "genuine `Runs`" is not applicable (there is
no derivation at all), and no cost can be recomputed from a program.

**The one written program is a sketch and does not run its loop.**
`preCode n L = .seq (block (preSetup n L)) (.loop rJ (block preBody))`,
`preSetup` ends with `.imm rJ 0, .imm rOne 1` (`rJ = 3`, `rOne = 10` in
`Noisy5BLGuardRAM`) and `preBody` ends with `.bin .add rJ rJ rOne`.  Under
the operational semantics `Runs.done` applies at a zero register, so the
loop exits after one test and the body never runs; starting at `L` would
not terminate either while the body increments.  This is kernel-checked in
the review instance (`get_execBlock_preSetup_rJ`, `preCode_loop_exits`:
`Runs (.loop rJ (block preBody)) (execBlock (preSetup n L) s) ... 1`).  No
theorem is affected - nothing about `preCode` is proved - but the pass has
to be redesigned (a countdown with `index = L - rJ`, or a separate index
register) before any loop induction.

**Intended costs (sketch only, not formalized).** Checked for arithmetic
consistency:

* genome copy and count table: one pass over the `L`-letter genome,
  `O(L)`;
* letter accumulators: one pass over all `nL` read letters, `O(nL)`;
* `(Q)` table: the groups are the consecutive partition
  `qStart n G j = j*n/G` (`Noisy5BLGuardPsi`), so a single pass over the
  reads with a monotone group index costs `O(nL)` for the counting and the
  9-word accumulation plus `O(G) = O(u)` for initializing the `6u+25`
  records, i.e. `O(nL + u)` as the note says;
* scratch constants: closed word arithmetic plus `56^(L-1)` by repeated
  multiplication, `O(L)`.

The total is `O(nL)` because `L <= nL` and `u <= n <= nL` under the gate
(`GateFacts.hLN`, `huN`).  The note's statement "Each of these is a real
algorithm with an `O(nL)` step count ... what is missing is the formal
`Runs` proof" is therefore arithmetically plausible, and its ledger
classifies the sketches as mathematical arguments, not formalized.

**Raw regions.** The flat read region and the genome region are the input
itself; the note's "raw input (nothing to build)" is the correct treatment
(the packet lists them among the tables, but they are not derived).

**Repair R1.** The module docstring said "This module starts building them
inside the program ... with an explicit `O(nL)` step count" and "Section 1:
one pass over the genome (`preCode`) that copies the genome to `gBase`
(`GMem`) and counts its four letters into `cb` (`CntMem`)".  No table is
built and the pass does nothing.  It now says that no table-building `Runs`
is proved, that `preCode` is a sketch with no `Runs` derivation, and that
its loop counter starts at zero while the body increments it, so the loop
exits at once and the loop has to be redesigned.  The module and the root
were rebuilt after the edit.

**Repair R2 (part).** The note's Section 2 now records the loop-counter
defect with the kernel check, and the Section 0 table row (1) and Section 2
lead-in say "prepared inputs" instead of a count of "five prepared tables"
(the table has seven rows, plus the separate layout hypothesis `hLa`).

## 2. `e43_runsW` carried through (item 2: PASS for the composition)

**Statement.** `e43_runsW` (`Noisy5BLGuardRAM34`) is

```
{L n u B2 rb gb cb gBase qbase bndBase : ℕ}
(hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L)
(hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
(hgateS : gateSmall L (u + 34) n = true)
(st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
(hB2def : B2 = 2 * 56 ^ (L - 1))
(hbin : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
(hsup : SupIn st L n u B2 rb gb g rr)
(hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
∃ t K, Runs (e43CodeW n L) st t K ∧ K ≤ 800008 * (n * L + 1) ∧
  regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)
```

and `e43_after_pre_runs` is the same statement with `st` replaced by `mid`,
`g`/`rr` implicit, and the extra arguments `(pre : Code)
(st mid : State (width n L)) (Kpre : ℕ) (hpre : Runs pre st mid Kpre)`,
concluding `∃ t K, Runs (.seq pre (e43CodeW n L)) st t (1 + Kpre + K) ∧
K ≤ 800008 * (n * L + 1) ∧ regVal t outOK = (if psiOK hn hL0 hL2 u g rr
then 1 else 0)`.  Every hypothesis of `e43_runsW` is present unchanged;
nothing is added except the prefix data, and nothing is weakened.

**Genuine composition, no cost-free step.** The proof is
`Runs.seq hpre (e43_runsW ...)`.  `Runs.seq` charges the sequencing
dispatch as `1 + j + k`, which is exactly the `1 + Kpre + K` in the
conclusion; there is no oracle constructor and no uncharged step.  The
`Runs` is a real derivation over the inductive operational relation of
`CleanRAMMachine`.

**Output exactly `psiOK`.** The conclusion's output tail is literally
`e43_runsW`'s (`hout` is returned unchanged by the composition), i.e.
`regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)` with `outOK
= rOK`.

**Cost constant recomputed.** In `e43_runsW` the guard is
`1 + 5 + (1 + K)` with `K ≤ max 200600 800000 * (nL+1)`, so
`7 + 800000 (nL+1) ≤ 800008 (nL+1)` (as `7 ≤ 8 (nL+1)`), which is the q40
constant; the composition adds one step, giving the total
`1 + Kpre + K ≤ 1 + Kpre + 800008 (nL + 1)`.  The theorem does not bound
`Kpre`, so this is not a uniform constant in `nL` alone.  The note states
`1 + Kpre + K` and `K <= 800008 (nL + 1)` and calls the total
`O(Kpre + nL)`, which is accurate.

**No table is carried.** The theorem composes an arbitrary prefix with the
guard, so it is the right shape for carrying table builds (a prefix ending
in a `mid` that satisfies the bundle), but no concrete prefix and no table
is supplied.  The note says exactly this ("the preprocessing program itself
is a parameter ... building the tables in-program is what remains open").

## 3. The exact E43 theorem with an explicit `C` (item 3: PASS, correctly not claimed)

E43 asks for one explicit `C` with total cost `<= C nL` covering
preprocessing and output.  `e43_after_pre_runs` gives
`total <= 1 + Kpre + 800008 (nL + 1)` with `Kpre` a parameter, and since
`pre` is an arbitrary `Code` no theorem of this shape can produce a uniform
`C`: `Kpre` can exceed any constant.  The note's Section 0 row (2) says
**PARTIAL**, that no explicit `C` for the total is available, and that the
milestone theorem is not proved; the E43 `STATUS` says "E43 stays OPEN".
`C` is therefore claimed only for the guard part (`800008 (nL+1)`), and only
because `e43_runsW` is in the module - not for the preprocessing.  Nothing
is overclaimed.

## 4. Prepared inputs (item 4: PASS with repairs R2)

The note's Section 2 table names every prepared input of `GuardIn20W` (the
raw flat reads and genome, the genome copy, the count table, the letter
accumulators, the `(Q)` table, the scratch constants including `B2`) with
the bundle field and an intended in-program build, and says why: no build
is proved (Section 1 above), the intended builds are `O(nL)` sketches.  The
layout facts are the separate hypothesis `hLa` (inhabited by
`layoutW_facts`).  E43 stays OPEN in the note's status line, Section 0,
Section 3 and the ledger, and the gap map keeps `LABEL: OPEN` with a
`STATUS` beginning "E43 stays OPEN".  The only repair is the count wording
("five prepared tables" for a seven-row table) recorded under R2.

## 5. Hypotheses and non-vacuity (item 5: PASS)

* `hLa : LayoutW n L u` is a separate bundle (not derivable from
  `GuardIn20W`), inhabited for every admissible `n, L` by `layoutW_facts`
  from `GateFacts n L u` and `2 ≤ L`; it supplies the `SBw` address fits and
  `u + 34 < 2^width` at the inhabitant (`hPP`, `hPw2W`).
* The bundle hypotheses are the q39 fields at `SBw`; no separate
  `hin : GuardIn` is needed because `GuardIn20W` extends `GuardInW`.
* The gates are `gate L u n = true` and
  `gateSmall L (u + 34) n = true`; the second follows from the first
  (`gateSmall_at_u34_of_gate`), exactly as in `e43_runsW`.
* `1 < cb`, `6 <= gBase`, `u + 34 < 2^width n L` are the q40 hypotheses; at
  the inhabitant `cb = cbW = 17`, `gBase = gBaseW n L u >= 16`, and
  `u + 34 <= SBw < 2^width`.
* Harmless inherited redundancies (q40 review, not defects): `hu3` follows
  from `hu6`; `hL0` follows from `hL2`.
* No hypothesis is stronger than in `e43_runsW`, and every one is used in
  the proof (all but `hpre` are passed to `e43_runsW`; `hpre` is the first
  premise of `Runs.seq`).

**Kernel-checked instance.**
[verify_506_guard_q41_review_instance.lean](verify_506_guard_q41_review_instance.lean)
takes `n0 = 2*10^8`, `L0 = 2`, `u0 = 6` (the gate forces
`n >= 10^7 * 2 * (6 + 1 + 3) = 2*10^8` at these `L, u`, so `n` cannot be
small), proves `gate L0 u0 n0 = true` and `gateSmall L0 (u0 + 34) n0 = true`
by `decide`, `GateFacts n0 L0 u0` (`GateFacts.of_gate`),
`LayoutW n0 L0 u0` (`layoutW_facts`), `B2 = 2 * 56^(L0-1) < 2^width`
(`b2_lt_width`), the bundle facts at `mid0 := guardState n0 L0 u0 B2 ...
g0 rr0` (`guardIn20W_at`, `supIn_at`), `1 < cbW`, `6 <= gBaseW`,
`u0 + 34 < 2^width` (from `hPP`/`hPw2W`, no evaluation of `Pw`), and the
minimal genuine prefix `Runs .skip mid0 mid0 1` (`Runs.skip`), and applies
the endpoint:

```
e43_after_pre_runs_applies :
  ∃ t K, Runs (.seq .skip (e43CodeW n0 L0)) mid0 t (1 + 1 + K) ∧
    K ≤ 800008 * (n0 * L0 + 1) ∧
    regVal t outOK = (if psiOK ... u0 g0 rr0 then 1 else 0)
```

It is checked with `lake env lean` (exit 0, about 14 s).  No large `Finset`
card and no `List.ofFn` is evaluated: the state, reads and proof terms are
abstract applications of checked theorems, and the only `decide`s are the
gate arithmetic, small bounds, width numerals and the genome-top numeral.

## 6. Width and overflow (item 6: PASS)

All registers and memory cells are `Word (width n L)`; register indices are
`Fin 32`.  The addresses of the intended genome pass are `gb + j`,
`gBase + j` (`j < L`), `cb + a` (`a < 4`), `SBw n L + 0`, `SBw n L + 1` and
`cellGb`.  Under `GuardIn20W`/`LayoutW`:

| Expression | Bound | Source |
|---|---|---|
| `gb + j`, `j < L` | `< gb + L <= 2^width` | `hGbW` |
| `gBase + j`, `j < L` | `< gBase + 2L < 2^width` | `hGw` |
| `cb + a`, `a < 4` | `< cb + 4 <= 2^width` | `hCb4` |
| `SBw + 0`, `SBw + 1` | `< SBw + 32 <= bndBase < 2^width` | `hSB`, `hBndW` |
| `cellGb` (= `gb`) | `< 2^width` | `hMemGb`, `hgbW` |

The largest address expression at the concrete layout is the genome-region
top `gb + L`: `gb = rb + nL`, `rb >= bndBase + 2 GB`, `bndBase >= SBw + 32`,
while `gBase + L <= SBw` (`hg_SB`) and `cb = 17 < SBw`.  Its exact value at
the instance is `4722366482870445214385` (`genome_top_value`, kernel-checked
by `decide`) and it is a word (`genome_top_word`, `<= 2^576`).  The
copy-loop top `gBase + (L-1)`, the count-table top `cb + 3` and the scratch
top `SBw + 1` are separately words at the instance (`gbase_loop_word`,
`cb_top_word`, `sB_top_word`).

The largest value stored is the incremented letter count `L + 1`:
counts are `prefixCount <= L`, and `L + 1 <= Pw + 1 <= Pw^2 = SBw <
2^width` (`GateFacts.hLP`, `LayoutW.hPwW`); indices are `<= L`, letters are
`< 4`, all words.  No intermediate value reaches the width.  Because no
`Runs` derivation exists, these are the obligations a future proof must
discharge, and the bundle fields above are exactly what supplies them; they
are not discharged in Lean yet.

## 7. Build and axioms (item 7: PASS)

Run in the foreground with `LEAN_NUM_THREADS=1` and `LAKE_JOBS=1`, one
module at a time, in a worktree whose `.lake/build` and `.lake/config` were
copied from `/home/lubko/ap1-506/check` and whose `.lake/packages` is a
read-only symlink to it (the source was not modified; Mathlib was not
rebuilt).  Disk stayed above 6 GB free throughout.

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM35`: clean, 9406 jobs,
  no `error:`/`warning:` line (after R1).
* `lake build --wfail AssemblyP1`: clean, 10086 jobs (after R1).
* The five registrations in `AssemblyP1.lean` (the only `RAM35` lines) are
  `#print axioms` for `OutFrame_step`, `all_decide_preserves_eq`,
  `update4_zero`, `prefixCount_le`, `e43_after_pre_runs`.  Their axiom sets
  are `[propext, Classical.choice, Quot.sound]` for all except
  `prefixCount_le`, which is `[propext]`.  All 13 theorems of the module
  report only subsets of `[propext, Classical.choice, Quot.sound]`
  (also checked: `all_preserves_take_drop` `[propext, Quot.sound]`,
  `decide_ne_bne`/`preSetup_length`/`preBody_length` `[propext]`); none
  reports `sorryAx` or any other axiom.
* No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in the module (the verifier checks
  the tokens; I also checked that the fixed `SB` never occurs).
* `python3 paper/test-proof-links.py`: OK (12 tests).
  `python3 scripts/check-headlines.py`: 133 explicit theorem statements, 52
  MainResults signatures, all linked.  `python3
  scripts/check-research-docs.py`: pass.  `python3
  docs/research/verify_506_m2_gap_map.py`: OK (1245 gap-map checks).
* Environment note: two early build attempts of `Noisy5BLGuardRAM35` were
  SIGKILLed when the session was interrupted; the cgroup `oom_kill` counter
  did not increase, so those were not OOM kills.  Every retry succeeded and
  no build was left running in the background.

## 8. Note, gap map and verifier (item 8: PASS)

**Openness and honesty.** E43 stays OPEN in the note (status line, Section
0, Section 3 `STATUS`, ledger) and in the gap map (`LABEL: OPEN`, `STATUS`
"E43 stays OPEN: ...").  The parts not done are labelled not done: Section
0 row (1) is NOT DONE, row (2) PARTIAL, and Section 2 repeats it.  No
milestone, `(GUARD)`, Theorem SG/SP or lower bound is claimed; the only new
theorem is `e43_after_pre_runs` and the note describes exactly its content.

**Exact parsing, not substring matching.**
`verify_506_guard_q41.py` strips comments, normalizes whitespace and
compares whole normalized strings: every theorem's binders and type up to
`:=` (`signature`), every definition body (`block`), the `PreInv` fields,
the `K <= ...` cost, the `Runs ... (1 + Kpre + K)` total and the output tail
parsed out of the statement, and the ordered registration list.  Set
equality completeness checks reject any new unpinned theorem, definition or
structure.  The only membership tests are the import line and the note
citation - citation checks, not statement checks.  It checks no proof term;
the build does that.  The `E43` `STATUS` check compares the gap-map quote
with the note's `STATUS` dynamically, after normalization.

**Non-vacuity.** The built-in suite rejects 19 mutations.  I tried 25
further mutations with a separate harness that imports the verifier: cost
bound weakened, layout exponent, `hn` non-strict, `hu6`, gate polarity,
`B2` exponent, `Kpre`, output polarity, the total reordered,
`preSetup` index initialization, `preBody` bump register, `PreInv` frame
width, `OutFrame` interval strictness, `update4_zero_other` tail,
`all_preserves_take_drop` conclusion, `decide_preservesInstr` right-hand
side, a new unpinned theorem, a new unpinned definition, two registration
changes, the E43 `AUDIT` removed, the E43 `NOTE` section, the E43 `STATUS`
by one character, the note's `STATUS` removed and the note's `Ledger`
heading.  All 25 were rejected (44 mutations in total).  Known
limitations, not false claims: the module's `import` lines are not pinned,
the content of the E43 `AUDIT` line is not pinned (only its uniqueness), and
the verifier does not check that the note actually has a Section 3 heading
(only that the gap-map `NOTE` says `§3`).

## 9. Failed-approach record (item 9: PASS)

* (a) Setup spec with `rfl`-level memory equalities exceeding `maxRecDepth`
  and (b) raising it to 2000/4000 moving to `whnf`/`isDefEq` heartbeats:
  these describe abandoned proof attempts and cannot be reproduced from the
  sources.  They are consistent with the module: no setup, body or loop
  theorem exists, only `PreInv` and the frame/carry helpers.
* (c) "`decide` on register-preservation goals rejects goals with free
  variables; `preservesB` was introduced to make them reduce and it does":
  reproduced exactly.  `by decide` on
  `is.all (fun i => decide (preservesInstr r i)) = true` with free
  `n L r is` fails with "Expected type must not contain free variables",
  while `of_decide_eq_true rfl` proves the `preservesB` form on `preBody`.
* (d) A whole `RAM22`-`RAM34` chain build SIGKILLed (OOM in the shared
  cgroup), succeeding one module per invocation: not reproduced, and not
  attempted, since a parallel whole-chain build risks the 14 GiB cgroup
  limit; sequential per-module builds succeeded here.  Plausible, and no
  source contradicts it.

## Repairs

* **R1** (module `AssemblyP1/Noisy5BLGuardRAM35.lean`, docstring): the
  `preCode` bullet claimed a genome pass with an explicit `O(nL)` step
  count.  It now states that no table-building `Runs` is proved and that
  `preCode` is a sketch whose loop exits at once (counter starts at 0, body
  increments), so the loop must be redesigned.  Module and root rebuilt.
* **R2** (note `docs/research/lean-506-guard-q41-506.md`): `OutFrame.refl`/
  `OutFrame.step` corrected to `OutFrame_refl`/`OutFrame_step` (Sections 0
  and 1); "five prepared tables" replaced by the prepared-inputs wording
  (Section 0 and Section 2); the `preCode` loop-counter defect and its
  kernel check added to Section 2; Section 4 now records the structure
  completeness check, the verifier's print `OK: 457 checks, 19 mutations
  rejected` and the 25 further rejected mutations; the ledger's epistemic
  class cites this review and the instance file instead of "Not
  independently reviewed".

The E43 gap-map entry keeps exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
`STATUS` line; `AUDIT`/`AUDIT-STATUS` now point at this review, and
`NOTE`/`STATUS` still cite the q41 note Section 3 and quote its `STATUS`
(unchanged, since it remains accurate).

No Lean statement was found wrong; nothing was narrowed in the module.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (R1 the q41 module docstring now says `preCode` is an unproved sketch whose loop exits at once; R2 the q41 note's declaration names, prepared-input wording, loop-counter record, verifier description and review citation are corrected).  No derived table is built in-program, the E43 theorem with an explicit `C` covering preprocessing is not proved, and E43 stays OPEN.

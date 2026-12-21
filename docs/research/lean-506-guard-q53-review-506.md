# Review of q53: the `bndBase` cell and the `bT` halving loop (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **independent review of the packet branch
`research/506-s50-leanq53-20261221` at `e56b4b6c`** (commits `ee09dcb9`,
`bc753627`, merge `452b73c2`, `029bb558`, `e56b4b6c`; based on `b489e438`,
merged with `86c20c2c`) on `research/506-s50-leanq53chk-20261221`, merged with
`origin/optimal-noisy` (`86c20c2c`, already contained).  It reviews
[Noisy5BLGuardRAM48.lean](../../AssemblyP1/Noisy5BLGuardRAM48.lean),
[Noisy5BLGuardRAM49.lean](../../AssemblyP1/Noisy5BLGuardRAM49.lean), their
eight registrations in [AssemblyP1.lean](../../AssemblyP1.lean), the note
[lean-506-guard-q53-506.md](lean-506-guard-q53-506.md), the verifier
[verify_506_guard_q53.py](verify_506_guard_q53.py) and the E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md).  q41-q52 are already reviewed and
merged (the q52 review was PASS with repairs R-Q52-1..6, merged as 406) and
are not re-reviewed here except where q53 depends on them.  Exactly
`epsilon = 1/20`; no other noise rate is considered.  No milestone
completion, `(GUARD)`, Theorem SG/SP or general lower bound is claimed.

## 0. Verdicts

| Item | Verdict |
|---|---|
| 1. The new modules and registrations | **PASS** |
| 2. `val_bndBase` | **PASS** |
| 3. `scratch_runs48` | **PASS** |
| 4. `setup_runs48` | **PASS** |
| 5. `btLoop_runs` | **PASS** |
| 6. `btCode_runs` | **PASS** |
| 7. The claimed root build | **PASS** (built here, `10100` jobs) |
| 8. Hypotheses, width and overflow | **PASS** (observations O1-O2, no repair) |
| 9. The note, gap map and verifier | **PASS with repairs** R-Q53-1, R-Q53-2, R-Q53-3, R-Q53-4, R-Q53-7 |
| 10. Failed-approach record | **PASS** (one entry independently corroborated, Section 10) |

Repairs applied on this review branch:

* **R-Q53-1.** The E43 gap-map entry still cited the q52 review in `AUDIT` and
  carried its `AUDIT-STATUS`, while its `NOTE` and `STATUS` were already the
  q53 ones.  `AUDIT` now cites this review's Overall section and
  `AUDIT-STATUS` quotes its verdict; `NOTE` and `STATUS` are unchanged.
  `verify_506_guard_q53.py` now pins both lines, with two regression
  mutations.
* **R-Q53-2.** The verifier's declaration-completeness check only saw
  declarations that start a line, so `theorem extra : True := trivial`
  appended to the `end` line survived.  A keyword-position check now rejects
  any declaration keyword outside a `DECL` match, with a regression mutation.
  This makes the note's "rejects a new unpinned declaration of any form"
  accurate.
* **R-Q53-3.** The note's Section 5 said "#print axioms on the six registered
  endpoints"; there are eight.  Corrected.
* **R-Q53-4.** The note's Section 1 said each chunk frame lemma names only
  the registers a later chunk needs; `bndC_frame` also carries `rW`, which no
  later chunk reads.  Corrected (nothing needed is lost).
* **R-Q53-5.** The `Noisy5BLGuardRAM48` docstrings repeated the `B2` error
  corrected for `RAM47` in R-Q52-4: the `B2` value is the low cell
  `cellB2 = 2`, and cell `6` is not a field of `GuardIn20W0`.  Three comments
  corrected (comments only; no statement changed).
* **R-Q53-6.** The `Noisy5BLGuardRAM48` module docstring gave the register
  lifetimes wrongly ("`rT` written second and read thirteen instructions
  later, `rY` eighth and twelfth").  `rT` is written first and read at the
  thirteenth instruction, `rY` third and read at the twelfth.  Corrected
  (comment only).
* **R-Q53-7.** The note's Ledger still said "Not yet independently reviewed";
  it now points at this review.

No Lean statement was found wrong, so none was narrowed.

## 1. The new modules and registrations

`Noisy5BLGuardRAM48` and `Noisy5BLGuardRAM49` are registered in
`AssemblyP1.lean` (lines 82-83) and their eight endpoints appear in the
`#print axioms` list (lines 2443-2450) in the same order as the note:
`val_bndBase`, `scratch_runs48`, `setup_runs48`, `btLoop_runs`, `btCode_runs`,
`setup_runs49`, `flat_specs48_length`, `e43_global_runsW_small`.

Rebuilt in this session against the copied `/home/lubko/ap1-506/check`
prefix: `Noisy5BLGuardRAM22`..`49` in dependency order, `LEAN_NUM_THREADS=1`,
`LAKE_JOBS=1`, memory checked before each build (12.6-13.1 GB available, no
swap).  The last invocation built `Noisy5BLGuardRAM48` in 9.9 s and
`Noisy5BLGuardRAM49` in 10 s.  `#print axioms` was re-run twice, by a probe
file (`lake env lean`) and through the root build:

| endpoint | axioms |
|---|---|
| `val_bndBase` | `[propext, Classical.choice, Quot.sound]` |
| `scratch_runs48` | `[propext, Classical.choice, Quot.sound]` |
| `setup_runs48` | `[propext, Classical.choice, Quot.sound]` |
| `btLoop_runs` | `[propext, Classical.choice, Quot.sound]` |
| `btCode_runs` | `[propext, Classical.choice, Quot.sound]` |
| `setup_runs49` | `[propext, Classical.choice, Quot.sound]` |
| `flat_specs48_length` | `[propext]` |
| `e43_global_runsW_small` | `[propext, Classical.choice, Quot.sound]` |

Each is a subset of `[propext, Classical.choice, Quot.sound]`.  Each
statement was read against its purpose.  `val_bndBase` concludes exactly the
`bndBase` value from the source invariant; `scratch_runs48` writes exactly the
fifteen cells of `offsets48` and frames the rest; `setup_runs48` concludes the
`GuardIn20W0` instance with `B2 = 2 * 56 ^ (L - 1)`, `rb = rbW`, `gb = gbW`,
`cb = cbW`, `gBase = gBaseW`, `qbase = qBaseW`, `bndBase = bndBaseW`, the same
`g` and `rr`; `btLoop_runs` and `btCode_runs` conclude the exact costs and
cell contents they claim; `setup_runs49` concludes the same bundle with
neither high cell prepared; `e43_global_runsW_small` composes the setup with
`e43_global_runsW` on the `L <= 17` branch.  No endpoint claims more than its
proof delivers.

**Verdict: PASS.**

## 2. `val_bndBase`

`valCode 8` is the fourteen-instruction straight-line program of
`Noisy5BLGuardRAM47`, and `valCode8_eq` is the six-chunk decomposition
`bndA ++ bndB ++ bndC ++ bndD ++ bndE ++ bndF` (3+6+2+1+1+1 = 14
instructions), by `rfl`.

The six chunks are proved against an arbitrary state:
`bndA_val` (`rT = n L`, `rY = 2 L`), `bndB_val` (`rW = 9 GQ u` through
`6 u`, `+25`, `*9`), `bndC_val` (`rV = 102 + 9 GQ u`), `bndD_val`
(`+ 2 L`), `bndE_val` (`+ n L`), `bndF_val` (`+ SBw`).  The frame lemmas carry
exactly what later chunks read: after A, `rU` (for B) and `rSB` (for F);
after B, `rT`, `rY`, `rSB`; after C, `rT`, `rY`, `rSB` (and `rW`, unused);
after D, `rT`, `rSB`; after E, `rSB`.  Nothing needed is lost.  The three head
bounds (`102 + 9 GQ u`, `+ 2 L`, `+ n L` below `bndBaseW`) are proved from
`bndBaseW_eq` (`SBw + n L + 2 L + 102 + 9 GQ u`, by `ring`) and `omega`.

`SBw` stays opaque: the proof never unfolds it (`SBw` is only ever passed as
a value), and `#print val_bndBase` contains no `Pw` occurrence and only the
single `SBw` of its statement.  `Pw = 2 ^ W` is used nowhere.

**Verdict: PASS.**

## 3. `scratch_runs48`

`offsets48 = [0,1,2,3,4,5,7,8,9,10,12,13,14,15,16]` has fifteen entries:
the sixteen high cells `0`-`5`, `7`-`16` of `GuardIn20W0` except the `bT`
cell `11` (cell `6` is not a bundle field).  `specs48` is
`offsets48.map (fun k => (k, cellCode k))`.

Instruction count, recounted independently: each cell contributes
`addrCode k` (2) + `valCode k` + the store (1).  The value-code lengths are
`1,10,3,3,3,2,1,14,2,2,3,4,1,1,1` for `k = 0,1,2,3,4,5,7,8,9,10,12,13,14,15,16`,
summing to `51`; `15 * 3 + 51 = 96`.  The kernel-checked
`flat_specs48_length` is `96`, and `scratch_runs48` runs in
`2 * 96 + 1 = 193` steps.  The frame excludes exactly the written cells and
preserves `Src`; the address and B2-cell-1 side conditions come from
`SBw_add_lt_width` and `17 <= SBw`.

**Verdict: PASS.**

## 4. `setup_runs48`

`setupCode48 = powCode; prepCode; flat specs48` runs in
`1 + (11 Nat.log 2 (n L + L + 2) + 36) + (1 + 5 + 193)` steps, matching
`Runs.seq` (`1 + j + k`) and `powCode_runs` (`11 log + 36`), `prep_runs` (5)
and `scratch_runs48` (193).

`GuardIn20Pre48` has `hN`, `hL`, `hU`, `hMem0`, `hMemRb`, `hMemGb`, `hBT`,
`hReads`, `hGenome`, `hGMem`, `hCnt`: it still prepares the `bT` cell `11`
but **not** the `bndBase` cell `8` (no `hBnd`).  The conclusion is
`GuardIn20W0` with all 42 fields - the 17 of `GuardInW0` and the 25 added
fields - and I checked each provided field against the structure: the low
cells `0`, `1`, `3`, `4` and the regions are framed back to the input, the
fifteen store cells give `hCb = 17`, `hGBase`, `hQBase`, `hNL4`, `hNL8`,
`hU2`, `hOne`, `hBndBase = bndBaseW`, `hC0v`, `hL59v`, `hBDenv`, `hGBv`,
`hZero`, `hOnev`, `hMemL = L`, the `bT` cell is framed from the prepared
input, and the layout inequalities are `LayoutW`'s.  The `GuardIn20W0`
instance is exactly the one `e43_global_runsW` consumes.

**Verdict: PASS.**

## 5. `btLoop_runs`

`btLoop = .loop rW (block btBody)` with
`btBody = [rK := 2; rW := rW / 2; rY := 1; rT := rT + 1]` (4 instructions,
9 steps).  The proof is strong induction on `x` (`Nat.strong_induction_on`,
generalizing `s` and `k`), not a fixed-point or well-founded wrapper.

* `x = 0`: the loop exits at once (`Runs.done`, 1 step = `10 * clog 1 + 1`)
  and leaves `rT = k + clog 1 = k`.
* `x = y + 1`: one dispatch (1) plus the body (9) plus the induction
  hypothesis at `(y+1)/2 < y+1` (which is smaller for every `y`), using
  `clog (y+2) = clog ((y+1)/2 + 1) + 1` (`clog_two_succ`, from Mathlib's
  `Nat.clog_of_one_lt`).  The arithmetic
  `1 + 9 + (10 c + 1) = 10 (c + 1) + 1` is exact.

The counter bound `k + clog (x+1) < 2^w` is carried and gives both the
`rT` increment fit at every iteration and the final value; the body preserves
memory and every register outside `[rW, rT, rK, rY]`.

**Verdict: PASS.**

## 6. `btCode_runs`

`btCode = btSetup; btLoop; btFinish` with `btSetup` 5 instructions
(`rW := 16 L - 1`, `rT := 0`), `btLoop` as above and `btFinish` 8
instructions.  By `Runs.seq`:

`(1 + 11) + (1 + (10 clog (16 L) + 1) + 17) = 10 ceilLog2 (16 L) + 31`,

where the loop is applied at `x = 16 L - 1` and `clog (16 L - 1 + 1) =
clog (16 L) = ceilLog2 (16 L)`.  `btFinish` forms
`64 * (u + 4 + ceilLog2 (16 L))`, which is `bT L u`, and stores it at
`SBw n L + 11`.  The theorem also proves `rN`, `rL`, `rU`, `rSB` preserved
and that every other cell is unchanged.  `16 L < 2 ^ width n L`
(`sixteen_L_lt_width`) makes the setup multiplication safe, and
`hbTW` makes the final product safe.

**Verdict: PASS.**

## 7. Root build

`lake build AssemblyP1` (single-threaded, foreground, memory checked before:
about 4.7 GB free, 12.9 GB available, no swap) completed with exactly
**`10100` jobs** in 58 s against the copied prefix.  This is the packet's
claimed job count.  The `#print axioms` lines at `AssemblyP1.lean:2443-2450`
confirm the eight axiom sets of Section 1.  The pre-existing unused-variable
warning of `Noisy5BLGuardRAM43` appears; both new modules are warning-free.

**Verdict: PASS.**

## 8. Hypotheses, width and overflow

* **Not stronger than needed.**  `val_bndBase` takes `LayoutW n L u`, not
  `GateFacts n L u + 2 <= L`: the width facts it needs are fields of
  `LayoutW`.  `btLoop_runs` carries exactly the counter bound
  `k + ceilLog2 (x+1) < 2^w`; no extra hypothesis on `x` is imposed beyond
  `rW = x` (which already forces `x < 2^w` in a state).  `btCode_runs` takes
  only the source-register values and `GateFacts + 2 <= L`.
  `e43_global_runsW_small` repeats both `hu3` and `hu6` because
  `e43_global_runsW` demands both; `hu3` is redundant given `hu6` (O1), which
  is harmless.
* **Not vacuous.**  `gate L u n` is satisfiable (e.g. `L = 2`, `u = 6`,
  `n = 2 * 10^8`), and `GateFacts.of_gate` then builds `GateFacts`; `LayoutW`
  follows from `layoutW_facts`.  `GuardIn20Pre49` is the established input
  interface of the guard pipeline, with `g` a `DNARead L` and `rr` a family of
  `n` reads.  The `L <= 17` branch of `e43_global_runsW_small` is inhabited by
  `L = 2` (O2).
* **Width and overflow.**  Every intermediate is below `2 ^ width n L`:
  `n L`, `2 L`, `6 u`, `GQ u`, `9 GQ u`, the running `bndBase` heads and
  `bndBaseW` itself (`val_bndBase`); `16 L` (`sixteen_L_lt_width`), the
  counter `ceilLog2 (16 L)`, `u + 4`, `u + 4 + ceilLog2 (16 L)` and
  `64 * (...)` (`btCode_runs`); `2 * 56 ^ (L - 1)` on the `L <= 17` branch
  (`b2_lt_width`).  Addresses `SBw + k` for `k <= 16` are below the width by
  `SBw_add_lt_width`.

No hypothesis is vacuous or stronger than its use.  Observations O1
(redundant `hu3`) and O2 (`hL17` is a real restriction) are recorded, not
repaired.

**Verdict: PASS.**

## 9. The note, gap map and verifier

The note's result table, its "what remains" section and its E43 STATUS match
the modules: `hCnt`/`hGMem` are still fields, the `B2` fit is still a
hypothesis in general, and E43 is still OPEN (only the `L <= 17` branch is
bounded, with the low layout and the regions prepared).  No exact E43 theorem
is proved, so the label stays OPEN.  The gap-map entry has exactly one
`AUDIT`, `AUDIT-STATUS`, `NOTE` and `STATUS` line, and the `STATUS` quote is
the note's.

`verify_506_guard_q53.py` reruns `OK: 185 checks, 20 mutations rejected` as
delivered (238 checks and 23 mutations after the repairs).  It does pin the
declarations by **parsed statement** (normalised binders and type up to the
proof, hashed with SHA-256; whole bodies for definitions and structures),
not by name or substring; the cost expressions are parsed out of the `Runs`
conclusions; the gap-map `NOTE`/`STATUS` are compared to the note.  The
twenty built-in mutations are real source edits, and a mutation suite run
against the final verifier kills them all.

Further independent mutations (a separate harness calling `verify` on edited
source): 21 tried; 19 were as expected against the delivered verifier and 20
against the final one (the remaining survivor is the note-prose mutation
below).  Killed, among others: `val_bndBase`'s
`hSB` weakened, its conclusion `+ 1`, `setup_runs48`'s cost `5 -> 4`,
`GuardIn20Pre48.hBT` `+ 1`, `btLoop_runs`'s cost `+ 1` and its conclusion
`k + 2 * clog`, `btCode_runs` storing cell `12` and its frame excluding cell
`10`, `setup_runs49`'s `B2` exponent `L - 1 -> L`, `GuardIn20Pre49` gaining
`hBnd` and losing `hCnt`, `e43_global_runsW_small`'s bound `803843 ->
803842` and its `L <= 17 -> L <= 18`, the `RAM49` registration order, and the
`E43` `AUDIT`/`AUDIT-STATUS` re-pointed or weakened.  A commented-out
duplicate registration survives by design (comments are stripped).  One
mutation still survives after the repairs: a number in the note's prose
(Section 1, `193 -> 194`) is not pinned - the note is pinned by markers and
by its `STATUS`, not by a whole-text hash.  The same-line declaration hole
was real and is repaired (R-Q53-2).

`python3 docs/research/verify_506_m2_gap_map.py` prints
`OK: 1465 gap-map checks passed` and `python3 scripts/check-research-docs.py`
prints `research documentation integrity checks passed`.

**Verdict: PASS with repairs R-Q53-1, R-Q53-2, R-Q53-3, R-Q53-4, R-Q53-7;
documentation repairs R-Q53-5, R-Q53-6.**

## 10. Failed-approach record

The four entries of the note's ledger are Lean-proof engineering, not
mathematical claims: (a) unification of `2 ^ w` with `2 ^ width n L` and
`norm_num` recursion, (b) `▸` across `let`-defined states exceeding the
recursion depth, (c) `rw [clog_two_succ]` matching the wrong side, (d) a
prefix rebuild killed with `SIGKILL` and a successful retry.  They are
plausible as far as the sources show; I can confirm (d)'s symptom - a
whole-target build was `SIGKILL`ed in this session too (memory pressure on a
shared machine), and the retry succeeded - but the author's session history
itself is not independently verifiable.  None of the four is used as
evidence in a proof.

**Verdict: PASS.**

## Ledger

- **Question.** Are the q53 modules, their statements, costs, hypotheses,
  width bounds, note, gap-map entry and verifier sound, and does the
  checkpointed `bndBase`/`bT` construction really compute the last two
  prepared high cells?
- **Result.** Yes.  Both modules build and the root build is `10100` jobs;
  all eight endpoints report only subsets of
  `[propext, Classical.choice, Quot.sound]`; `val_bndBase` has six chunks
  with sufficient frames and no `SBw` unfolding; `scratch_runs48` is 96
  instructions over fifteen cells (193 steps); `setup_runs48` fills all 42
  `GuardIn20W0` fields from a layout without cell `8`; `btLoop_runs` is the
  exact `10 ceilLog2 (x+1) + 1` by strong induction; `btCode_runs` is the
  exact `10 ceilLog2 (16 L) + 31` storing `bT L u` at cell `11`;
  `e43_global_runsW_small` bounds the `L <= 17` branch by
  `803843 (n L + 1)`.  `hCnt`/`hGMem` and the general `B2` fit remain, so E43
  stays OPEN.  Seven repairs, none to a Lean statement.
- **Epistemic class.** Independent review plus kernel-checked Lean (rebuilt
  here, root build included), `#print axioms` re-run independently, and a
  re-run of the packet's finite verifier with 21 extra mutations.  The
  non-vacuity argument is informal (an explicit gate instance plus the
  established `GuardIn20Pre` interface).
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
  copied build prefix from `/home/lubko/ap1-506/check`.
- **Evidence.** [Noisy5BLGuardRAM48.lean](../../AssemblyP1/Noisy5BLGuardRAM48.lean),
  [Noisy5BLGuardRAM49.lean](../../AssemblyP1/Noisy5BLGuardRAM49.lean), the
  registrations in [AssemblyP1.lean](../../AssemblyP1.lean), the rebuilt
  library and root build, the axiom output, the two verifiers and
  `scripts/check-research-docs.py`.
- **Failed approaches.** A single whole-target `lake build` was killed
  (`SIGKILL`) in this session; module-by-module builds succeeded.  Inherited
  from the packet: the four entries of Section 10.
- **Recommended next packet.** Drop `hCnt`/`hGMem` by restating a smaller
  bundle and reproving `zeroAll_reduced_runs`, `letterAcc_reduced_runs`,
  `guardIn20W_frame_of` and `e43_global_runsW` against it; keep the `B2` fit
  restricted to `L <= 17`.
- **Branch and commit.** `research/506-s50-leanq53chk-20261221`, based on
  `origin/research/506-s50-leanq53-20261221` (`e56b4b6c`) merged with
  `origin/optimal-noisy` (`86c20c2c`).

## Overall

The q53 packet is sound.  The checkpointed `bndBase` value code, the extended
store phase and the reassembly from `GuardIn20Pre48`, and the `ceilLog2`
halving loop with the `bT` cell and the reassembly from `GuardIn20Pre49` are
all kernel-checked, with exact costs (`96` instructions / `193` steps;
`10 ceilLog2 (x+1) + 1`; `10 ceilLog2 (16 L) + 31`) and every intermediate
within `width n L`.  The root build is `10100` jobs and every endpoint's
axioms are a subset of `[propext, Classical.choice, Quot.sound]`.  The note
states plainly what remains (`hCnt`/`hGMem`, the general `B2` fit), so E43
stays OPEN.  The repairs are documentation (a wrong `B2` cell and register
lifetimes in `RAM48` docstrings, two note wordings, a stale review pointer)
and verifier hardening (pinning the gap-map `AUDIT`/`AUDIT-STATUS` and the
same-line declaration check); no Lean statement was changed.

Overall for merge into `optimal-noisy`: **PASS with repairs R-Q53-1..7, E43 stays OPEN**

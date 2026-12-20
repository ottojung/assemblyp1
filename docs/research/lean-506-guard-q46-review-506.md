# Independent review of q46: the letter pass assembled with the genome pass into the guard bundle (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **review of `AssemblyP1/Noisy5BLGuardRAM40.lean`, its three
registrations in `AssemblyP1.lean`, the q46 note, the q46 verifier and the
E43 gap-map entry; PASS with repairs R1-R3** (documentation and verifier
repairs applied on the review branch
`research/506-s50-leanq46chk-20261220`; no Lean statement changed).
Session 50, 2026-12-20.  Exactly `epsilon = 1/20`; no other noise rate, no
`(GUARD)`, Theorem SG/SP, general lower bound or milestone completion is
claimed.

Reviewed: branch `research/506-s50-leanq46-20261220`, tip `9fbc2e91`
(`166e1184` the assembly of the letter pass with the genome pass into
`GuardIn20W`, `9fbc2e91` the merge of `origin/optimal-noisy`).  q45 and
earlier stages were already reviewed and merged (`leanq45chk`, PASS with
repairs R1-R4, merge 369) and are not re-reviewed here; only the library
statements q46 consumes are checked.  The review branch is based on the
packet branch and merged `origin/optimal-noisy` (`6c494131`) cleanly;
`git merge-tree --write-tree origin/optimal-noisy HEAD` is clean.

Method: every declaration of the new module was read against its library
predecessor (exact token diff of the normalised signatures), the `RAM3`-`RAM40`
chain and the whole library were rebuilt with `--wfail` in a copy of
`.lake/build` and `.lake/config` from `/home/lubko/ap1-506/check` with its
read-only `.lake/packages` symlinked (one module per Lake invocation), the
registered endpoints' axioms were read from the build, the verifier was
rerun and attacked with 23 further mutations, a kernel-checked instance file
was added for the hypotheses, and the width bounds and the failed-approach
record were checked one by one.

## Verdicts

| Item | Verdict |
|---|---|
| 1. `Noisy5BLGuardRAM40.lean` and its three registrations | **PASS** |
| 2. The `preCodeW` assembly into `GuardIn20W`, its inputs and its exact cost | **PASS** |
| 3. The done/not-done inventory, E43 OPEN, no unbuilt endpoint claimed | **PASS** |
| 4. Hypotheses not stronger than needed and not vacuous | **PASS** (instance file added) |
| 5. Width and overflow | **PASS** |
| 6. Build and axioms | **PASS** |
| 7. The note, gap map and verifier | **PASS with repairs R1-R3** |
| 8. The failed-approach record | **PASS** (one caveat on the memory record) |

## 1. The module and its three registrations (item 1: PASS)

**The three endpoints are the intended ones.**  Each was checked against the
statement it is meant to be:

| Endpoint | Intended statement | Axioms reported |
|---|---|---|
| `letterAcc_pre_guard_runs` | at the concrete layout, from `GuardIn20W` and `SupIn`, the code `letterAccCode; preCodeW` runs in exactly `1 + (16 (n L) + 136 n + 105) + (30 L + 43)` steps and leaves both bundles true | `[propext, Classical.choice, Quot.sound]` |
| `e43_letter_total_runsW` | the same prefix followed by `e43CodeW`: the guard's run with `K <= 800008 (n L + 1)` and the `psiOK` output | `[propext, Classical.choice, Quot.sound]` |
| `e43_letter_total_boundW` | the same run with the explicit total `K <= 800271 (n L + 1)` and the `psiOK` output | `[propext, Classical.choice, Quot.sound]` |

Every endpoint reports only a subset of
`[propext, Classical.choice, Quot.sound]`; none reports `sorryAx` and none
is an axiom.  The `psiOK hF.hn0 (by omega) hL2 u g rr` output is the
correctness proposition of `Noisy5BLGuardExact`, the same one the q45/q35
chain uses; it is a `Prop` in the statement, not an assumed conclusion.

**The registrations are exactly the three lines.**  `AssemblyP1.lean`
imports the module at line 74 and registers the three endpoints at lines
2376-2378 in the order above; no other line mentions `Noisy5BLGuardRAM40`.
The docstrings of the module and of the three theorems state what the
statements prove (the two-pass assembly and the two E43 compositions),
without claiming the `(Q)` table or the `56^(L-1)` loop.

## 2. The `preCodeW` assembly (item 2: PASS)

**The composition is correct.**  `letterAcc_pre_guard_runs` obtains from
`letterAcc_runs` a state `s1` with

* `Runs (letterAccCode n L) st s1 (16 (n L) + 136 n + 105)`,
* `AccMem s1 (n L + 4) (n L + 8) (letterSum rr) (letterSqSum rr)` and the
  count table zero at `cbW`,
* `regVal s1 0 = n`, `regVal s1 1 = L`, and the frame outside
  `[gBaseW, gBaseW+L)` and `[cbW, cbW+4)`.

The bundle cells `SBw + 0`, `SBw + 1` and `cellGb` survive that frame
(`frame_scratch` with `k = 0, 1` and `frame_below_cb`), and the genome region
survives it (`genomeFlat_frame`), so the hypotheses of `preCodeW_runs` are
met with `s1`: `cbW <= n L`, `cbW + 4 <= gBaseW`, `gBaseW + L <= gbW`,
`gbW + L < 2^width` (from `LayoutW.hRbW` with `gbW` unfolded), and
`n L + 12 <= gBaseW`.  `preCodeW_runs` returns `t` with

* `Runs (preCodeW n L) s1 t (30 L + 43)` (its `K` is fixed to `30 * L + 43`),
* `GMem t gBaseW g`, `CntMem t cbW (readCount g)`, `GenomeFlat t gbW g`,
  the accumulator memory unchanged, and the same two-interval frame.

**The composite frame is the two frames in execution order.**
`hframe x hx hg hcb = (hfr2 x hx hg hcb).trans (h1fr x hx hg hcb)`: first
the genome pass `st -> s1`, then the letter pass `s1 -> t`.  The records are
then rebuilt by `guardIn20W_frame` (which consumes exactly this frame,
`hGMem`, `hCnt`, and the preserved registers `0`, `1`) and by `supIn_frame`
(which needs the frame and the `hRbW`, `hGbW` bounds of `GuardIn20W`); the
register preservation is `regVal_zero_one_of_runs` composed with the
letter-pass register values.

**The cost is exact.**  `Runs.seq` has cost `1 + j + k` for
`Runs a s t j` and `Runs b t u k`; the two component costs are exactly
`16 (n L) + 136 n + 105` and `30 L + 43`, so the assembly's
`1 + (16 (n L) + 136 n + 105) + (30 L + 43)` is exactly the sum, with the
single sequencing dispatch at the front.  `e43_letter_total_runsW` passes
this run to `e43_after_pre_runs`, whose outer `Runs.seq` adds one more
dispatch, giving `1 + (1 + (16 (n L) + 136 n + 105) + (30 L + 43)) + K` with
the guard's `K <= 800008 (n L + 1)`.  `e43_letter_total_boundW` then uses
`16 nL + 136 n + 105 <= 189 (nL + 1)` (from `136 n <= 68 nL` at `L >= 2`
and `105 <= 105 nL`), `30 L + 43 <= 73 (nL + 1)` (from `L <= nL` at
`n >= 1`), and `2 + 262 (nL + 1) + 800008 (nL + 1) <= 800271 (nL + 1)`
using `nL + 1 >= 2` (the leading `2` is the two sequencing dispatches).

## 3. The done/not-done inventory (item 3: PASS)

The inventory is accurate and nothing is claimed that does not build:

* **(Q) table.**  `QTabMem st qbase n L u rr` is still a field of
  `GuardInW`, hence of `GuardIn20W`; no `Runs` theorem for it exists in the
  module or its predecessors.
* **Scratch constants and `B2`.**  `B2 = 2 * 56 ^ (L - 1)` is a parameter of
  both bundles and of every q46 theorem; the note says so.
* **Accumulator/(Q) fields.**  `hAcc` and `hQTab` are still fields of the
  input bundle, and the assembly theorem still starts from a `GuardIn20W`.
* **E43.**  It stays OPEN in the note, in the gap-map `LABEL: OPEN` and in
  the `STATUS`; the note's table marks (1) DONE and (2)-(4) Not done, which
  matches the module.

All three registered endpoints build in the library (Section 6), and no
`(GUARD)` or milestone completion is claimed.

## 4. Hypotheses (item 4: PASS, instance file added)

| Hypothesis | Why it is there | Stronger than needed? |
|---|---|---|
| `LayoutW n L u` | the concrete layout arithmetic (bases, disjointness, width fields) used by both passes | no; it is a conjunction of facts about the fixed bases, and it is inhabited by `layoutW_facts` from `GateFacts` |
| `UWordFits n L` | the register/accumulator word bounds consumed by `letterAcc_runs` | no; not implied by `GuardIn20W` |
| `17 <= n L` | needed by `dataDisj_layout` (`cbW <= n L`) and the letter pass | no; follows from `GateFacts` in the E43 theorems |
| `GuardIn20W` | the input bundle (including `hAcc`, `hQTab`) | no; it is what the assembly starts from |
| `SupIn` | needed to reassemble `SupIn` at `t` (its `hB2`, `hN`, `hU`, `h8r`, `h8g` fields are not implied by `GuardIn20W`) | no for this conclusion |
| E43: `GateFacts n L u` | layout and gate facts | derivable from `gate L u n = true`, `2 <= L`, `3 <= u` by `GateFacts.of_gate`, so not an extra assumption |
| E43: `2 <= L`, `3 <= u` | `LayoutW`, and `UWordFits` from the gate | no |
| E43: `6 <= u` | the guard's support loop | no |
| E43: `gate L u n = true` | the gate condition | no |

**Not vacuous.**  The new file
[verify_506_guard_q46_review_instance.lean](verify_506_guard_q46_review_instance.lean)
inhabits the hypotheses of `letterAcc_pre_guard_runs` jointly at `L = 2`,
`u = 6`, `n = 200000000`: `gate 2 6 200000000 = true` (by `decide`),
`GateFacts`, `LayoutW`, `UWordFits`, `17 <= n L`, `GuardIn20W` at
`guardState` (`guardIn20W_at`), and `SupIn` at `guardState` (`supIn_at`
with `b2_lt_width`, valid at `L = 2 <= 17`); the endpoint is then applied.
It is kernel-checked with `lake env lean`, exit 0.  The `Runs` conclusion is
only type-checked, never evaluated, and no `Finset` card or `List.ofFn`
over the reads is computed.

## 5. Width and overflow (item 5: PASS)

Every intermediate value is below `2 ^ width n L` under the hypotheses:

| Value | Bound | Hypothesis |
|---|---|---|
| read address, pointer, read-region end | `<= rbW + n L + L = gbW + L < 2^width` | `GuardIn20W.hRbW` (strict) |
| genome end | `gBaseW + L <= SBw < 2^width` | `LayoutW.hg_SB`, `hPw2W` |
| `(Q)` table end | `qBaseW + 9 GQ u <= SBw` | `LayoutW.hq_SB` |
| scratch cells `SBw + k`, `k < 32` | `< 2^width` | `SBw_add_lt_width` |
| `(BND)` table end | `bndBaseW + 2 GB L < 2^width` | `LayoutW.hBndW` |
| count table `cbW + 4` | `<= 2^width` | `LayoutW.hCb4` |
| accumulator region `n L + 12` | `< 2^width` | `LayoutW.hAccW` |
| `u + 34` (the shifted gate parameter) | `< 2^width` | proved in `e43_letter_total_runsW`: `u + 34 <= 2 Pw n L <= Pw n L^2 < 2^width` |

**The largest intermediate value is the read-region end
`rbW n L u + n L + L = gbW n L u + L`**, bounded strictly by
`GuardIn20W.hRbW : rb + n L + L < 2 ^ width n L`.  The new bound `u + 34`
is smaller: `u <= Pw` and `34 <= Pw` give `u + 34 <= Pw + Pw <= Pw^2 = SBw`,
and `SBw + 32 <= bndBaseW <= rbW`.  The `B2 = 2 * 56 ^ (L - 1)` argument of
the bundles is not read, written or bounded by this module (it is a carried
parameter); the concrete instance theorem `e43_total_runsW_at` bounds it
with `b2_lt_width` under `L <= 17`.  The step counts are `Nat` values in
the proposition, not machine words.

## 6. Build and axioms (item 6: PASS)

The copied build contained `Noisy5BLGuardRAM` up to `RAM21` (minus `RAM3`)
and no `RAM22`-`RAM40`; `RAM3`-`RAM40` were rebuilt one module per Lake
invocation, then the library:

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM40`:
  `Build completed successfully (9411 jobs).`
* `lake build --wfail AssemblyP1` (whole library):
  `Build completed successfully (10091 jobs).`
  No warning, so no `sorry`/`admit` warning and no declaration warning.
* Every one of the three registrations reports only
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`.
* No `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` occurs in the module
  (the only textual occurrences are in the docstring's negative sentence).
* `python3 docs/research/verify_506_m2_gap_map.py`:
  `OK: 1352 gap-map checks passed`.
* `python3 scripts/check-research-docs.py`: passed.
* `python3 paper/test-proof-links.py`: `Ran 12 tests ... OK`.
* `python3 scripts/check-headlines.py`: 133 explicit headline statements,
  52 MainResults signatures, all linked.
* `python3 docs/research/verify_506_guard_q46.py`, after the repairs of
  Section 7: `OK: 50 checks, 39 mutations rejected`.

The first multi-module invocation (`lake build --wfail
AssemblyP1.Noisy5BLGuardRAM40`) was SIGKILLed under the shared 16 GB; the
one-module-per-invocation sequence above succeeded.  Every build ran in the
foreground with `LEAN_NUM_THREADS=1`.

## 7. The note, gap map and verifier (item 7: PASS with repairs R1-R3)

**The note and the gap map.**  E43 stays OPEN in the note, in the entry's
`LABEL` and in its `STATUS`; the parts not done are labelled not done
(Section 3), and no claim goes beyond the proved statements.  The entry has
exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and `STATUS` line (this review
replaces the stale q45 `AUDIT`/`AUDIT-STATUS`; the `NOTE`/`STATUS` stay
q46's, which this review verified).

**Repair R1 (note).**  Section 1 said the extra sequencing step is absorbed
by `nL + 1 >= 1`; the proof needs `nL + 1 >= 2` (the total is
`2 + (A + B) + K` with `A + B <= 262 (nL + 1)` and `K <= 800008 (nL + 1)`).
The note now says `nL + 1 >= 2`, justified by `n >= 1` and `L >= 2`.

**The verifier is exact where it matters.**
`verify_506_guard_q46.py` strips comments, normalises whitespace, and pins
the three theorem declarations verbatim (binders and type up to the proof),
the exact cost expressions, the bundle conclusions, the ordered
registration block, the E43 entry shape and `NOTE`/`STATUS` identity, and
the note's not-done markers.  A completeness scan over every declaration
keyword (with attributes, modifiers and indentation) rejects any new
declaration.  The `WHOLE` comparison is exact, so no statement-level
mutation can survive even if a secondary assertion were weaker.

**Repair R2 (verifier).**  The note's cost inventory was not pinned, so
changing `C = 800271`, `800008`, `189 (n L + 1)`, `73 (n L + 1)` or the
decomposition `1 + 262 + 800008 = 800271` survived.  The verifier now pins
the counts of `800271` (7) and `800008` (5), the exact phrases
`the letter pass in 189 (n L + 1), the genome pass in 73 (n L + 1)`,
`1 + 262 + 800008 = 800271` and `the extra sequencing step is absorbed by
nL + 1 >= 2`, and adds six mutations for them.

**Repair R3 (verifier).**  The registration scan required a dot after
`AssemblyP1.Noisy5BLGuardRAM40`, so an extra bare
`#print axioms AssemblyP1.Noisy5BLGuardRAM40` line survived; the scan now
matches the module name with a word boundary and the extra registration is
rejected.

**Further mutation attack.**  Beyond the 39 the repaired verifier rejects,
23 further mutations were tried: 12 statement-level ones (input `B2`
changed, `17 <= n L` weakened to `16 <= n L`, `LayoutW n (L+1) u`,
letter-pass cost `136 n` to `135 n`, `preCodeW n (L+1)`, output register
`outOK` to `1`, `gate L u (n+1)`, `6 <= u` weakened to `5 <= u`,
`800271` to `800272`, `2 <= L` weakened to `1 <= L`, the `SupIn` conjunct
dropped, the conclusion's `B2` shifted by one), 2 registration ones
(`#print axioms` to `#check`, extra bare registration), 2 gap-map ones
(`AUDIT-STATUS` content changed, `NOTE` removed), 5 note ones (the constants
above) and 2 non-statement insertions (`set_option maxHeartbeats 0`, an
attributed `example`).  21 are killed after the repairs.  The 2 survivors do
not change a proved claim: the `AUDIT-STATUS` is review prose (and
`verify_506_m2_gap_map.py` requires it to match this review's Overall
section verbatim), and `set_option maxHeartbeats 0` changes no statement
(the kernel check is unaffected).

## 8. The failed-approach record (item 8: PASS, with one caveat)

Checked against the sources:

* **(a) `omega` on bundle hypotheses.**  The record is accurate: `0 < L` is
  proved by `rcases Nat.eq_zero_or_pos L` from `17 <= n L` (module lines
  95-99), and the strict genome bound is
  `have h1 := hLa.hRbW; unfold gbW; omega` (line 104), not `omega` over
  `LayoutW`/`GuardIn20W`.
* **(b) `preCodeW_runs` named arguments.**  The binders are `_rb ... _qbase
  _bndBase` and the call uses `(_rb := ...) (_qbase := ...) (_bndBase :=
  ...)`; accurate.
* **(c) `nlinarith` on `Nat` products.**  The final arithmetic is explicit
  `Nat` chains (`Nat.add_le_add`, `Nat.mul_le_mul_left`, `ring`) followed by
  `omega` (lines 179-202).  The `maxRecDepth` failure itself is not
  independently reproducible from the retained sources, but the record is
  consistent with the shape of the final proof.
* **(d) the first build killed.**  This is not recorded in the q46 note.  It
  was reproduced in this review: the first multi-module invocation was
  SIGKILLed under the shared 16 GB and the one-module-per-invocation builds
  succeeded.  The exact diagnosis "Lake rebuilt four dirty modules
  concurrently" is not confirmed by the retained evidence: the olean mtimes
  of the killed run (`Noisy5BLGuardCost` 18:58, `Noisy5BLGuardRAM` 19:00,
  `Noisy5BLGuardRAM2` 19:02) show sequential progress, so the defensible
  statement is that the first invocation was memory-killed and the
  per-module invocations avoided it, without a claim about the number of
  concurrent jobs.

## Repairs

* **R1 (note).**  `nL + 1 >= 1` corrected to `nL + 1 >= 2` in Section 1.
* **R2 (verifier).**  The note's cost inventory and constants are pinned and
  six mutations added (32 -> 38 mutations).
* **R3 (verifier).**  The registration scan is a word-boundary match on the
  module name and rejects an extra bare registration (38 -> 39 mutations;
  45 -> 50 checks).

No Lean statement or proof changed.

## Ledger

- **Question.** Is the q46 assembly of the letter-accumulator pass with the
  genome pass into `GuardIn20W`/`SupIn` correct, exact and axiom-clean, and
  does it keep E43 OPEN with the `(Q)` table and the `56^(L-1)` loop as
  prepared inputs?
- **Result.** Yes.  `letterAcc_pre_guard_runs` composes
  `letterAcc_runs` (`16 (n L) + 136 n + 105`) with `preCodeW_runs`
  (`30 L + 43`) through one sequencing dispatch, rebuilds both bundles with
  `guardIn20W_frame`/`supIn_frame`, and `e43_letter_total_runsW`/
  `e43_letter_total_boundW` give the guard composition with
  `K <= 800008 (n L + 1)` and the explicit total `800271 (n L + 1)`.
  E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for the module (`lake build
  --wfail` clean for `AssemblyP1.Noisy5BLGuardRAM40` and for `AssemblyP1`;
  every new endpoint reports only subsets of
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  statement-level check of the parsed declarations in the verifier, plus the
  kernel-checked instance file.  Independent review, not a proof of the
  remaining E43 parts.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); in the
  assembled statements the concrete layout `LayoutW n L u` (and
  `UWordFits n L`, `17 <= n L` for the assembly), and the two input bundles
  `GuardIn20W` and `SupIn` at the concrete bases.  The E43 composition adds
  `GateFacts n L u`, `2 <= L`, `3 <= u`, `6 <= u` and `gate L u n = true`.
- **Evidence.** [Noisy5BLGuardRAM40.lean](../../AssemblyP1/Noisy5BLGuardRAM40.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q46.py](verify_506_guard_q46.py),
  [verify_506_guard_q46_review_instance.lean](verify_506_guard_q46_review_instance.lean),
  [lean-506-guard-q46-506.md](lean-506-guard-q46-506.md),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`,
  `python3 scripts/check-headlines.py`,
  `python3 paper/test-proof-links.py`.
- **Failed approaches.** (a) `omega` cannot see the fields of a bundle
  hypothesis; the module proves `0 < L` by cases on `L = 0` from `17 <= n L`
  and the strict genome bound from `LayoutW.hRbW` with `gbW` unfolded.
  (b) `preCodeW_runs` named arguments must use the underscore-prefixed
  `_rb`/`_qbase`/`_bndBase`.  (c) `nlinarith` on `Nat` products hit
  `maxRecDepth`; the arithmetic uses explicit `Nat` chains then `omega`.
  (d) A first multi-module build was SIGKILLed under the shared memory; one
  module per Lake invocation succeeded (no claim about the concurrency at
  the kill).
- **Recommended next packet.** The `(Q)` table in-program with
  `Runs`/`QTabMem`, then the `56^(L-1)` exponentiation loop; after that,
  drop `hAcc`/`hQTab` from the input bundle and close E43.
- **Branch and commit.** `research/506-s50-leanq46chk-20261220`, based on
  `origin/research/506-s50-leanq46-20261220` (`9fbc2e91`) with
  `origin/optimal-noisy` (`6c494131`) merged; review commit on the branch.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (R1 the q46 note's absorption argument said the extra sequencing step is absorbed by `nL + 1 >= 1`; the proof needs `nL + 1 >= 2`, which follows from `n >= 1` and `L >= 2`, and the note now says so; R2 the q46 verifier did not pin the note's cost inventory, so changing `C = 800271`, `800008`, `189 (n L + 1)`, `73 (n L + 1)` or the decomposition `1 + 262 + 800008 = 800271` survived; it now pins them and rejects six further mutations; R3 the registration scan required a dot after `Noisy5BLGuardRAM40`, so a bare extra `#print axioms AssemblyP1.Noisy5BLGuardRAM40` line survived; the scan now uses a word boundary and rejects it). The three endpoints are the intended statements and report only `[propext, Classical.choice, Quot.sound]`; the two-pass cost `1 + (16 (n L) + 136 n + 105) + (30 L + 43)` is exact and the composition uses `letterAcc_runs`, `preCodeW_runs`, `guardIn20W_frame` and `supIn_frame` as intended; the hypotheses are inhabited at `L = 2`, `u = 6`, `n = 200000000` (instance file); the largest intermediate is the read-region end `gbW + L = rbW + n L + L < 2^width`; the build is `--wfail` clean for `Noisy5BLGuardRAM40` and `AssemblyP1`; E43 stays OPEN with the `(Q)` table, `B2 = 2 * 56 ^ (L - 1)` and the `hAcc`/`hQTab` fields still prepared inputs.

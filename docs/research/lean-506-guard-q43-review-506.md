# Independent review of q43: the bundle after the pass and the explicit total constant (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **review of `AssemblyP1/Noisy5BLGuardRAM37.lean`, its registrations,
the q43 note and verifier and the E43 gap-map entry; PASS with repairs
R1-R4** (documentation and verifier repairs applied on the review branch
`research/506-s50-leanq43chk-20261220`, no Lean statement changed).
Session 50, 2026-12-20.  Exactly `epsilon = 1/20`; no other noise rate and no
milestone completion is claimed.

Reviewed: branch `research/506-s50-leanq43-20261220`, commits `e8157a9d`
(the module, the registrations, the note, the verifier, the E43 entry) and
`04a52e60` (note wording).  Predecessor `q42` and earlier stages were already
reviewed and merged (`leanq42chk`, PASS with repairs R1-R4, merge 354) and are
not re-reviewed here; only their statements that q43 consumes are checked.
The review branch is based on the packet branch and merged
`origin/optimal-noisy` (already an ancestor) cleanly.

Method: the sources were read declaration by declaration against the
statements, the full library build was rerun, the registered endpoints'
axioms were read from the build log, the verifier was rerun and attacked with
25 further mutations, and a kernel-checked instance file was added for the
hypothesis sets.  The Lean setup was a copy of `.lake/build` and `.lake/config`
from `/home/lubko/ap1-506/check` with its read-only `.lake/packages` symlinked;
`RAM31`-`RAM37` were rebuilt one module per Lake invocation.

## Verdicts

| Item | Verdict |
|---|---|
| 1. `guardIn20W_frame` / `supIn_frame` rebuild every field | **PASS with repairs R1** |
| 2. `preCodeW_guard_runs` assembles the exact pass with both bundles | **PASS** |
| 3. `e43_total_runsW` composition and cost arithmetic | **PASS** |
| 4. `e43_total_boundW`, the explicit total `C = 800045` | **PASS** |
| 5. `e43_total_runsW_at`, the `guardState` instance | **PASS** |
| 6. Goal (1) PARTIAL and what remains prepared | **PASS with repairs R2** |
| 7. Hypotheses not stronger than needed, not vacuous | **PASS** |
| 8. Width and overflow | **PASS** |
| 9. Build, axioms, no `sorry`, proof links, headlines | **PASS** |
| 10. The note, gap map and verifier | **PASS with repairs R3-R4** |
| 11. The failed-approach record | **PASS** |

## 1. `guardIn20W_frame` and `supIn_frame` (item 1: PASS with repairs R1)

`GuardIn20W` has exactly 44 fields: 19 inherited from `GuardInW` plus the 25
own fields (`#print` was used to confirm this).  The structure literal in
`guardIn20W_frame` provides all 44 by name, and no field of either structure
has a default, so nothing can be silently omitted:

* 20 scalar memory cells: `hU` (cell 1), `hCb`, `hGBase`, `hQBase`, `hNL4`,
  `hNL8`, `hU2`, `hOne` (`SBw + 0,1,2,3,4,5,7`), `hMem0` (cell 0), `hMemRb`
  (3), `hMemGb` (4), `hMemL` (`SBw + 16`), `hBndBase` (8), `hC0v` (9),
  `hL59v` (10), `hBTv` (11), `hBDenv` (12), `hGBv` (13), `hZero` (14),
  `hOnev` (15).  The low cells go through `frame_below_cb` (which needs
  `x < cb`, from `hCb5 : 5 <= cb`) and the scratch cells through
  `frame_scratch` (which needs `gBase + L <= SBw`, from `hScratchGBase`);
  each is the real field, transported by the frame.
* 4 region predicates: `hReads` and `hGenome` by `readsFlat_frame` /
  `genomeFlat_frame`, `hAcc` by `accMem_frame` (accumulators at `nL+4`,
  `nL+8`, below `gBase` by `hAccGBase` and above `cb` by `hCbNL`), `hQTab`
  by `qTabMem_frame` (`qbase + 9 GQ u <= gBase`, `cb + 4 <= qbase`).  Each
  frame theorem proves the predicate at the same base with the same data as
  the input field.
* 2 built tables: `hGMem` and `hCnt` are the pass's own outputs
  (`preCodeW_runs` returns `GMem t gBase g` and `CntMem t cb (readCount g)`),
  supplied as hypotheses of the frame lemma.
* 2 register facts: `hN` and `hL` are `regVal` equalities at registers 0
  and 1, composed with `h.hN`/`h.hL` (registers 0 and 1 are preserved by
  the pass).
* 16 parameter facts (`hCb4`, `hQw`, `hGw`, `hBndDisjR`, `hDisjG`, `hBndW`,
  `hRbW`, `hGbW`, `hLow`, `hSB`, `hCbOut`, `hAcc4Out`, `hAcc8Out`, `hAccW`,
  `hQOut`, `hGBaseOut`): these mention no state, so carrying them unchanged
  is correct, not a gap.

`SupIn` has 10 fields (`hL`, `h8r`, `h8g`, `hReads`, `hGenome`, `hN`, `hU`,
`hB2`, `hRb`, `hGb`), and `supIn_frame` provides all 10: `hL` from the
register frame, `hReads`/`hGenome` by the two region frames, `hN`, `hU`,
`hB2`, `hRb`, `hGb` by `frame_below_cb` at cells 0, 1, 2, 3, 4 (all below
`cb = 17`), and `h8r`/`h8g` unchanged.

Repair R1: the note said "the 17 parameter facts" and "the 9 fields of
`SupIn`", and gave the scalar addresses as "`0..4` and `SBw + 0..16`".  The
correct decomposition is 20 scalar cells, 4 region predicates, 2 built
tables, 2 register facts and 16 parameter facts (44), and 10 `SupIn` fields;
the addresses are `0`, `1`, `3`, `4` and `SBw + {0..5, 7..16}`.  The note was
corrected; the Lean module was right.

## 2. `preCodeW_guard_runs` (item 2: PASS)

The statement is `∃ t, Runs (preCodeW n L) st t (30 * L + 43) ∧
GuardIn20W t ... ∧ SupIn t ...`, at the concrete layout
`(rbW, gbW, cbW, gBaseW, qBaseW, bndBaseW)`.  `preCodeW_runs` returns
`K = 30 * L + 43` and the wrapper rewrites by `hK ▸ hrun`, so the cost is the
exact one, not a bound.  The two bundles are conclusions at `t`, not inputs.
The `DataDisj` instance is discharged from `LayoutW` (`hg_SB`, `hrbSB`,
`hgbSB`, `hRbW`, `hGbW`, `hnL12_SB`) plus `cbW = 17` and
`qBaseW = n * L + 16`; `hnL : 17 <= n * L` is genuinely used there for
`cbW <= n * L`, and `hL0` is used by `preCodeW_runs`.  `hsup.hL` supplies the
`rL` register value, and `h.hCb`, `h.hGBase`, `h.hMemGb`, `h.hGenome`,
`h.hAcc` are the bundle fields the pass consumes.

## 3. `e43_total_runsW` (item 3: PASS)

`e43_after_pre_runs` (RAM35) is the composition theorem of the preceding
stage: `Runs (.seq pre (e43CodeW n L)) st t (1 + Kpre + K)` with
`K <= 800008 (nL + 1)` and the `psiOK` output, for any `pre` with
`Runs pre st mid Kpre` and both bundles at `mid`.  Applying it to
`pre = preCodeW n L`, `Kpre = 30 L + 43` gives exactly
`1 + (30 L + 43) + K`, and the `K` bound and output are unchanged.  The
`B2 = 2 * 56 ^ (L - 1)` definitional equality is `rfl`; `gateSmall L (u + 34) n`
is derived from `gate L u n` by `gateSmall_at_u34_of_gate`; `u + 34 < 2^width`
is derived from `hF.huP`, `hF.h235`, `hLa.hPP` and `hLa.hPw2W`; `1 < cbW`
and `6 <= gBaseW` are immediate.  No step is hidden: the sequencing overhead
is the `1` of `Runs.seq`.

## 4. `e43_total_boundW` (item 4: PASS)

The witness is `1 + (30 L + 43) + K` with `K <= 800008 (nL + 1)`.  The claimed
total is

`1 + 30 L + 43 + 800008 (nL + 1) <= 800045 (nL + 1)`

which reduces to `30 L + 44 <= 37 (nL + 1)`.  Since
`37 (nL + 1) - (30 L + 44) = L (37 n - 30) - 7 >= 7 L - 7 = 7 (L - 1) >= 7`
for `n >= 1`, `L >= 2`, the inequality is strict with slack at least 7 (it is
exactly 7 at `n = 1`, `L = 2`).  An exhaustive check over `1 <= n < 60`,
`2 <= L < 40` found no counterexample, and `800008 + 37 = 800045`.  The
theorem's range is exactly the admissible one: `n >= 1` comes from
`hF.hn0` and `L >= 2` from `hL2`; it does not need `L <= n` and does not
silently assume any other range.  The `Runs` in the conclusion is the same
run with the folded cost `K`.

## 5. `e43_total_runsW_at` (item 5: PASS)

The instance is `e43_total_boundW` at `guardState n L u (2 * 56 ^ (L - 1))
(rbW, gbW, cbW, gBaseW, qBaseW, bndBaseW)`, with the two bundles supplied by
theorems, not hypotheses: `guardIn20W_at hF hL2` and `supIn_at hF hL2 hB2`,
where `hB2 : 2 * 56 ^ (L - 1) < 2 ^ width n L` is `b2_lt_width hF.hW h17`.
`exists_guardIn20W` (`Noisy5BLGuardRAM32`) had already proved that this
`guardState` carries both bundles for every word-fitting `B2`, and
`layoutW_facts` derives `LayoutW n L u` from `GateFacts n L u` and `2 <= L`;
so nothing is assumed.  The extra hypothesis `h17 : L <= 17` is exactly what
`b2_lt_width` needs; it is not needed by the other items.

## 6. Goal (1) PARTIAL (item 6: PASS with repairs R2)

The note's Result table row (1) is PARTIAL and says: the genome copy and the
count table are the only derived tables built in-program (q42's
`preCodeW_runs`, `30 L + 43` steps), and this packet only carries the pass
through both bundles.  Section 2 lists the letter accumulators `hAcc`, the
`(Q)` table `hQTab` and the scratch constants (including `B2`) as still
prepared inputs, row (4) repeats it, and both the note's and the gap map's
STATUS say E43 stays OPEN.  That matches the module: `preCodeW_runs` concludes
`GMem` and `CntMem` and only preserves `AccMem`, `QTabMem` and the cells.
No milestone item is marked done.

Repair R2: the note said the scratch constants at `SBw + k` include `B2`;
`B2` is stored at cell `2` (`SupIn.hB2 : memVal st 2 = B2`), not at a scratch
cell above `SBw`.  It is still a prepared input, so the conclusion is
unchanged; the location was corrected.

## 7. Hypotheses (item 7: PASS)

The hypothesis sets are the ones the packet names, each in the endpoint that
needs it:

* `preCodeW_guard_runs`: `LayoutW n L u`, `0 < L`, `17 <= n L`, and the two
  bundles' own fields.
* `e43_total_runsW` / `e43_total_boundW`: `GateFacts n L u`, `2 <= L`,
  `3 <= u`, `6 <= u`, `gate L u n = true`, and the two bundles' fields.
* `e43_total_runsW_at`: `GateFacts n L u`, `2 <= L`, `L <= 17`, `3 <= u`,
  `6 <= u`, `gate L u n = true`; the bundles and `LayoutW` are derived.

None is vacuous.  `GateFacts` and the gate are jointly satisfiable (the gate
is `10 ^ 7 * L * (u + ceilLog2 L + 3) <= n`), and with `L = 2`, `u = 6` the
smallest gate-admissible `n` is `2 * 10 ^ 8`, where `W n L = 36 >= 35`.
[verify_506_guard_q43_review_instance.lean](verify_506_guard_q43_review_instance.lean)
is kernel-checked (`lake env lean`) and contains:

* `DataDisj 3 2 3 5 400 10 500 500` (a real structure term, all eight
  fields), and the four registered consequences `cbGBase`, `cbGb`, `cbRb`,
  `cbQBase` at those values;
* `GateFacts 200000000 2 6`, and an application of `e43_total_runsW_at` at
  `n = 200000000`, `L = 2`, `u = 6`, which inhabits its whole hypothesis set
  (the `Runs` conclusion is type-checked, not evaluated).

`hu3` is implied by `hu6`; both are carried because the reviewed downstream
statement `e43_after_pre_runs` has both.  `h17` restricts the instance
theorem `_at` only.  No hypothesis is stronger than the statement it feeds.

## 8. Width and overflow (item 8: PASS)

`width n L = 16 * W n L` and `W n L = Nat.log 2 (n * L + L + 2) + 8`, so under
`GateFacts` (`35 <= W`) the word is at least 560 bits.  The largest address
expression the module handles is the top of the read/genome region,

`gbW n L u + L = rbW n L u + n * L + L`,

bounded by `LayoutW.hRbW : rbW n L u + n * L + L < 2 ^ width n L`.  Every
other address is below it: `bndBaseW + 2 GB L = rbW`, `SBw + 32 <= bndBaseW`,
`gBase + L <= SBw`, `qBase + 9 GQ u <= SBw`, `nL + 12 <= SBw`,
`gbW = rbW + nL`, and `u + 34 <= nL + L` under the gate.  Scratch cells are
`SBw + k < 2 ^ width` for `k < 32` (`SBw_add_lt_width`).  The largest stored
value that is not a layout address is `B2 = 2 * 56 ^ (L - 1)`, bounded by
`b2_lt_width` (`< 2 ^ width`, needs `L <= 17`).  All other stored values are
counts `<= L < 2 ^ width`, genome letters `< 4`, or layout constants bounded
by the `LayoutW` width fields.  No intermediate is ever used as a word
without such a bound.

## 9. Build and axioms (item 9: PASS)

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM37`: clean.
* `lake build --wfail AssemblyP1`: clean, **10088 jobs**.
* All 27 registered endpoints report only subsets of
  `[propext, Classical.choice, Quot.sound]` (several only `[propext]` or
  `[propext, Quot.sound]`), read from the build log; no new axiom.
* No `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in the module, and the
  branch adds no axiom elsewhere (it touches only the module, the
  registrations, the note, the verifier and the E43 entry).
* `python3 paper/test-proof-links.py`: 12 tests, OK.
* `python3 scripts/check-headlines.py`: 133 explicit theorem statements,
  no witness exports, all linked; 52 explicit MainResults signatures match.

## 10. The note, gap map and verifier (item 10: PASS with repairs R3-R4)

The note stays within what is proved: E43 is OPEN in the gap map, the
STATUS quote is the note's, row (1) is PARTIAL, and no milestone or
`(GUARD)` claim is made.  The gap-map entry has exactly one `AUDIT`,
`AUDIT-STATUS`, `NOTE` and `STATUS` line; the `NOTE` cites Section 3 of the
q43 note and the `STATUS` is verbatim there (`verify_506_m2_gap_map.py`
passes).  After this review the `AUDIT`/`AUDIT-STATUS` cite this review
instead of the q42 one (R3's companion change, no line duplicated).

The verifier was rerun: it printed `OK: 853 checks, 24 mutations rejected`
before the repair.  Its pinned declarations are compared exactly (normalised
text), with only a few auxiliary `in` checks on fragments of already pinned
statements; the 853 checks are therefore not vacuous, and 24 mutations
(statement, definition, structure, frame, register, registration, gap-map and
note) are rejected.  I tried 25 further mutations beyond those 24, including
11 statement-level ones (changed `hN` register, weakened `hL2`/`hu6`,
narrowed `h17`, dropped the sequenced program from `Runs`, changed the
`800045` multiplier, raised the `DataDisj` lower bound, shifted the scratch
bound, reversed a frame conclusion, weakened a strict width bound, extended a
`DataDisj` binder).  With the original verifier 22 of the 25 were rejected and
three were accepted: a new `constant`, a new `inductive` and a new
`notation` declaration.  The first two are content-changing (a `constant` is
an axiom under another name), so this was a real gap in the completeness
claim.

Repair R3 (`verify_506_guard_q43.py`): the completeness scan now also covers
`inductive`, `class`, `macro`, `syntax`, `notation`, `elab`, `macro_rules`,
`attribute` and `mutual`, `constant` is forbidden like `axiom`, and four
mutations were added (constant, inductive, notation, E43 `AUDIT` removal).
After the repair it prints `OK: 1046 checks, 28 mutations rejected`, and all
25 of my extra mutations are rejected.

Repair R4 (note): the "no substring matching" phrasing is qualified (exact
for the pinned declarations, the `in` checks are auxiliary), the printed
count is updated to the repaired verifier, and the epistemic class now cites
this review.

## 11. The failed-approach record (item 11: PASS)

* `letterPass_runs` (`Noisy5BLGuardRAM.lean`) has `hSumB : regVal s rSumBase
  = rb + n * L + 4` and `hSqB : ... = rb + n * L + 8`, and `hCntR : regVal s
  rCnt = rb + n * L`: its accumulator base is tied to the read base `rb`,
  while `GuardInW.hAcc` is at `nL + 4`, `nL + 8`.  At the concrete layout
  `gbW = rbW + nL`, so its count table at `rb + nL` would be exactly the
  genome copy at `gbW`.  The recorded reason is accurate.
* `preCodeW_runs` has the hypothesis `_h17 : 17 <= n * L` (unused in the
  proof but part of the reviewed statement), so a wrapper must carry it.
  Confirmed in the source.
* Building the missing `RAM31`-`RAM37` chain in one Lake invocation was
  SIGKILLed twice in this environment (a single module peaks at 7.3-7.7 GB
  in the shared 15 GB cgroup), while seven one-module invocations all
  succeeded.  Reproduced as recorded.

## Repairs

* **R1** (note `docs/research/lean-506-guard-q43-506.md`): the bundle
  decomposition is corrected: 20 scalar cells at addresses `0`, `1`, `3`,
  `4` and `SBw + {0..5, 7..16}`, 4 region predicates, 2 built tables, the 2
  register facts and 16 parameter facts; `SupIn` has 10 fields.
* **R2** (same note): `B2` is at cell `2`, not among the `SBw + k` scratch
  constants (it remains a prepared input).
* **R3** (`docs/research/verify_506_guard_q43.py`): `constant` is forbidden,
  the completeness scan covers the other declaration forms, and four
  mutations are added; `OK: 1046 checks, 28 mutations rejected`.
* **R4** (same note): the exact-comparison wording is qualified, the printed
  verifier count is updated, and the epistemic class cites this review.

No Lean statement was found wrong; nothing was narrowed in the module.

## Ledger

- **Question.** Are the q43 module, its registrations, the note and verifier,
  and the E43 entry correct and within their stated claims?
- **Result.** Yes: `guardIn20W_frame` and `supIn_frame` rebuild all 44 and
  all 10 fields, `preCodeW_guard_runs` assembles the exact `30 L + 43` pass
  with both bundles, `e43_total_runsW` composes it with the guard at
  `1 + (30 L + 43) + K`, `K <= 800008 (nL + 1)`, and `e43_total_boundW`
  folds it into `800045 (nL + 1)` for every `n >= 1`, `L >= 2`;
  `e43_total_runsW_at` inhabits the bundles at `guardState`.  E43 stays OPEN
  because the accumulators, the `(Q)` table and the scratch constants are
  still prepared inputs.
- **Epistemic class.** Kernel-checked Lean (full library build) plus an
  independent structural review, a mutation-tested finite verifier and a
  kernel-checked non-vacuity instance file.  No proof of the open milestone.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM37.lean`, the `RAM37`
  registrations in `AssemblyP1.lean`,
  [lean-506-guard-q43-506.md](lean-506-guard-q43-506.md),
  [verify_506_guard_q43.py](verify_506_guard_q43.py),
  [verify_506_guard_q43_review_instance.lean](verify_506_guard_q43_review_instance.lean),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`, `python3 paper/test-proof-links.py`,
  `python3 scripts/check-headlines.py`.
- **Failed approaches.** The 25-mutation attack before the repair (three
  accepted mutations); the one-invocation build of the `RAM31`-`RAM37` chain
  (SIGKILL), one module per invocation succeeded.
- **Recommended next packet.** Build the letter accumulators at `nL + 4`,
  then the `(Q)` table, then the `56 ^ (L - 1)` exponentiation loop, and
  finally drop the prepared inputs from `GuardIn20W` to close E43.
- **Branch and commit.** `research/506-s50-leanq43chk-20261220`, based on
  `origin/research/506-s50-leanq43-20261220` (`04a52e60`) with
  `origin/optimal-noisy` merged; the review commit is on that branch.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (R1 the q43 note's GuardIn20W decomposition is corrected to 20 scalar cells at addresses 0, 1, 3, 4 and SBw + {0..5, 7..16}, 4 region predicates, 2 built tables, the 2 register facts and 16 parameter facts, and SupIn's 10 fields; R2 the note says B2 is at cell 2 rather than among the SBw + k scratch constants; R3 the q43 verifier now rejects `constant`, `inductive`, `class`, `macro`, `syntax`, `notation`, `elab`, `macro_rules`, `attribute` and `mutual` declarations, forbids `constant`, and rejects 4 more mutations, printing 1046 checks and 28 mutations; R4 the note's "no substring matching" is qualified and its epistemic class cites this review). The pass, the two bundle frames, the E43 composition and the explicit constant 800045 are genuine kernel-checked statements, and E43 stays OPEN.

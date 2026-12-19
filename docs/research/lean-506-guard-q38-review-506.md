# Independent review of q38: inhabiting the width-dependent guard bundle (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs (all documentation), overall for merge into
`optimal-noisy`.**  Independent review of branch
`research/506-s50-leanq38-20261219` (tip `fcdbe8a7`) for packet item E43 of
milestone 3.  Exactly `epsilon = 1/20`; no other noise rate is considered.
No milestone completion, `(GUARD)`, Theorem SG/SP or general lower bound is
claimed, and E43 stays OPEN.

Reviewer worktree: `research/506-s50-leanq38chk-20261219`, based on
`origin/research/506-s50-leanq38-20261219` after merging
`origin/optimal-noisy` (`d1d12619`, already an ancestor: "Already up to
date").  q37 and earlier stages are treated as reviewed and merged; they
are re-checked only where q38 depends on them.

## Verdicts

| Item | Verdict |
|---|---|
| 1. `exists_guardIn20W` statement and assembled fields | **PASS** (with R2) |
| 2. The 44-field record assembly | **PASS with repairs** R5 |
| 3. `exists_guardIn20W_small` | **PASS** |
| 4. Hypotheses and non-vacuity | **PASS** |
| 5. Width and overflow | **PASS** |
| 6. Goals (2)-(4) and E43 | **PASS with repairs** R3 |
| 7. The appendix port inventory | **PASS with repairs** R4 |
| 8. Build and axioms | **PASS** |
| 9. Note, gap map and verifier | **PASS** (with R2) |
| 10. The failed-approach record | **PASS with repairs** R6 |

## 1. `exists_guardIn20W` (PASS)

The statement is

```
theorem exists_guardIn20W {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (B2 : ℕ) (hB2 : B2 < 2 ^ width n L) (g : DNARead L) (rr : Fin n → DNARead L) :
    ∃ (st : State (width n L)) (rb gb cb gBase qbase bndBase : ℕ),
      GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr ∧
      SupIn st L n u B2 rb gb g rr
```

which is exactly the packet's claim (every `GateFacts n L u`, `2 <= L`,
`B2 < 2^width n L`, `g`, `rr`; the state is `guardState` at `rbW`, `gbW`,
`cbW`, `gBaseW`, `qBaseW`, `bndBaseW` in the proof).  The arities and
parameter orders match the bundles: `GuardIn20W` takes six layout
parameters (`rb gb cb gBase qbase bndBase`) plus `g rr`, `SupIn` takes
`rb gb` plus `g rr`.

The assembled fields are exactly the bundle fields.  `GuardIn20W` extends
`GuardInW`: 19 + 25 = 44 fields, and `SupIn` has 10 fields (the note said 9
in three places; R2).  The `guardInW_at`, `guardIn20W_at` and `supIn_at`
record literals assign every field once, in structure order (checked by the
verifier's field-list comparison against the parsed structures, and by the
kernel: a missing or weakened field cannot elaborate).  `GuardInW` is
`GuardIn` re-based from `SB` to `SBw`, and `GuardIn20W` is `GuardIn20High`
re-based the same way, with the same field names and types; the definitions
are from the already reviewed q37 module and are pinned by the verifier's
golden lists.

## 2. The 44-field record assembly (PASS with repairs R5)

Each field is a reference to a separate small lemma, and each such lemma
takes `LayoutW n L u` as a bundled hypothesis (obtained once per bundle by
`layoutW_facts hF hL2`): `memVal_h0..h5, h7..h16`, `memVal_0..4`,
`reads_at`, `genome_at`, `gmem_at`, `cnt_at`, `acc_at`, `qtab_at`, plus the
`guardState_reg_*` facts.  The layout consequences are themselves small
lemmas (`SBw_add_lt_width`, `SBw_add_lt_rbW`, `SBw_add_lt_gbW`,
`cbW_add4_le_SBw_add`, `nL_add12_le_SBw_add`, `qBaseW_add_le_SBw_add`,
`gBaseW_add_le_SBw_add`, `SBw_ge_21`).  The literal itself contains no
inline proof of a bundle field except five disjunction fields
(`hCbOut`, `hAcc4Out`, `hAcc8Out`, `hQOut`, `hGBaseOut`), each closed by
`omega` from a single layout fact; the note's "no field is proved inline"
was too strong and is repaired (R5).  These five are not the q37 failure
mode (which was the heavy data-region unification inside the literal).

No proof unfolds `Pw = 2^W`.  The only `Pw` reasoning is `SBw_ge_21`,
which derives `Pw >= 2^35` from `hW` and compares powers of `Pw`; `SBw` is
`Pw^2` by definition, and no proof reduces `Pw` to `2^W`.  The module raises
no heartbeat limit: it contains only `set_option autoImplicit false`
(checked by grep; the verifier also checks the forbidden constructs).

The assembly is not circular: the field lemmas take only `LayoutW`,
`GateFacts` and the region/value lemmas of `Noisy5BLGuardRAM30` and earlier;
none assumes `GuardInW`/`GuardIn20W`/`SupIn` for `guardState`.  `guardIn20W_at`
does not call `guardInW_at`; it lists the 19 inherited fields itself, and
`supIn_at` likewise uses the per-field lemmas.  Only `exists_guardIn20W`
combines the two records.

## 3. `exists_guardIn20W_small` (PASS)

```
theorem exists_guardIn20W_small {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (h17 : L ≤ 17) (g : DNARead L) (rr : Fin n → DNARead L) :
    ∃ (st : State (width n L)) (rb gb cb gBase qbase bndBase : ℕ),
      GuardIn20W st L n u (2 * 56 ^ (L - 1)) rb gb cb gBase qbase bndBase g rr ∧
      SupIn st L n u (2 * 56 ^ (L - 1)) rb gb g rr
```

This is the small branch's exact `B2 = 2 * 56^(L-1)` (the denominator
constant of `Tsmall`, `Noisy5BLGuardExact`) with `L <= 17`, the branch's
range.  It is `exists_guardIn20W` applied to
`Noisy5BLGuardRAM15.b2_lt_width hF.hW h17 : 2 * 56^(L-1) < 2^width n L`.
The instance is inhabited: the review instance file proves it at `L = 2`
(`review_exists_small`).  For large `L` the same `B2` need not fit a word,
which is why the general `B2` form matters.

## 4. Hypotheses and non-vacuity (PASS)

The three hypotheses are the ones the theorem uses:

* `GateFacts n L u` is the gate contract already used by q33 and later
  (`35 <= W n L`, `0 < n`, `L <= n`, `n * L <= Pw`, ...); it is not a new or
  stronger interface.
* `2 <= L` is the milestone's own scope (`h >= L >= 2`); the proof uses it
  for `0 < L` and for `17 <= n * L`.
* `B2 < 2 ^ width n L` is exactly the value-fit for the cell `2`: `B2`
  occurs in `guardMem` only through `scratchVal`'s `x = 2` entry, and
  `memVal_2` is the only place the bound is used (`SupIn.hB2`).  It is not
  stronger than needed, and it is not derivable from the rest (for large
  `L`, `2 * 56^(L-1)` can exceed the width bound).

Non-vacuity is kernel-checked in
`docs/research/verify_506_guard_q38_review_instance.lean` (checked with
`lake env lean`): `GateFacts 140000000 2 3` from the strong gate, then
`exists_guardIn20W` with `B2 = 0` and with `B2 = 112 = 2 * 56^(2-1)`.  No
large `Finset` cardinality or `List.ofFn` is evaluated; the only computation
is the gate comparison on numerals and a short `Nat.log`.

## 5. Width and overflow (PASS)

Every address used is bounded below `2^width n L` by `LayoutW`:
`hRbW`, `hGbW`, `hBndW`, `hQw`, `hGw`, `hAccW`, `hCb4`, `hnL4W`, `hnL8W`,
`hu2W`, `h3481W`, `h59W`, `hbTW`, `hbDenW`, `hGBW`, `hPw2W`, plus `hbndW`
and `hSB` for the scratch cells.  Every value stored at a scratch cell is
bounded by the same fields (`hCbW`, `hgW`, `hqbW`, `hnL4W`, `hnL8W`,
`hu2W`, `hbndW`, ...) and by `B2 < 2^width` for cell 2.  `B2 < 2^width` is
the right hypothesis for all the addresses this theorem touches: it is the
only value-fit not implied by the layout.

## 6. Goals (2)-(4) and E43 (PASS with repairs R3)

The note states that items (2) and (3) are NOT DONE, that the `Runs` chain
is still over the fixed-`SB` bundles, and that the derived tables remain
prepared inputs.  Item (4) was labelled PARTIAL, but the exact E43 theorem
for the inhabited bundle is not proved: `e43_runs` (`C = 800008`) is still
stated over `GuardIn20`/`GuardIn`/`SupIn` at the fixed `SB` and is not
joined to the inhabited `SBw` bundle.  The table and Status now say NOT
DONE (R3), matching Section 4 and the E43 STATUS, which plainly says E43
stays OPEN.

## 7. The appendix port inventory (PASS with repairs R4)

Every theorem in the table exists and is correctly attributed:
`tail_runs`, `bndGuard_runs` (RAM21); `sBranch_runs`, `lGuard_runs`
(RAM22); `sBranch_runsW`, `lGuard_runsW` (RAM24); `bndGuard_runsHigh`,
`lGuard_runsWHigh` (RAM25); `bigCode_runs` (RAM26); and the eight RAM29
stages `restore_spec`, `restore_sBranch_runs`, `primTail_runs`,
`uThenS_runs`, `uSPrim_runs`, `vThen_runs`, `gThen_runs`, `smallCode_runs`.

The inventory was incomplete as a list of the fixed-`SB` work: the block
definition and specs `bumpU`, `execBlock_bumpU_eq`, `bumpU_spec` (RAM22),
`bndSetup20_specHigh` (RAM25), `uSetup`, `uSetup_spec` (RAM26), the
`ScratchBelowLayout` layout of RAM24/25 and the frame facts
`SB16_not_mem_one_five`, `sBranch_memVal_SB16` (RAM28) are also stated at
`SB` and must be re-proved when the blocks are redefined.  They are added
to the appendix (R4), together with a pointer to the fixed-`SB` obstruction
`GuardIn20.not_of_SB_lt` that the `SBw` layout evades.

## 8. Build and axioms (PASS)

* `LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 lake build --wfail
  AssemblyP1.Noisy5BLGuardRAM32` - **Build completed successfully (9400
  jobs)**.
* `LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 lake build --wfail AssemblyP1`
  - **Build completed successfully (10083 jobs)**.
* `#print axioms` of every new endpoint (`memVal_scratch`, `memVal_h0`,
  `memVal_0`, `reads_at`, `qtab_at`, `guardInW_at`, `guardIn20W_at`,
  `supIn_at`, `exists_guardIn20W`, `exists_guardIn20W_small`) reports only
  subsets of `[propext, Classical.choice, Quot.sound]`.
* No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` occurs in the module (verifier and
  grep); `--wfail` would reject a `sorry` warning in any case.
* `python3 paper/test-proof-links.py`: 12 tests, OK.
* `python3 scripts/check-headlines.py`: 133 explicit theorem statements,
  52 MainResults signatures, all 98 numbered results covered.

Environment note: the shared cgroup is capped at 14 GiB and has no swap;
two earlier foreground builds (RAM32, then RAM22 alone) were OOM-killed at
that cap with only `LEAN_NUM_THREADS=1`.  Setting `LEAN_IMPORT_WORKERS=1` as
well made both builds succeed.  This is a host limit, not a defect of the
packet.

## 9. Note, gap map and verifier (PASS, with R2)

* E43 stays OPEN; the not-done parts are labelled not done (after R3).
* The E43 entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line.  `AUDIT`/`AUDIT-STATUS` now cite this review, `NOTE` cites
  the q38 note §4, and `STATUS` is the note's STATUS quote unchanged.
* `python3 docs/research/verify_506_guard_q38.py`: **OK: 1433 checks, 19
  mutations rejected**.
* `python3 docs/research/verify_506_m2_gap_map.py`: **OK: 1200 gap-map
  checks passed**.
* `python3 scripts/check-research-docs.py`: pass.
* The q38 verifier parses declarations (comments stripped, whitespace
  normalised) and compares whole signatures with `==`; it does not
  substring-match statements.  Some derived checks use regexes on the
  parsed signature (region bases, registration lines), which is still
  parsing, not raw-source matching.
* Not vacuous: beyond the 19 rejected mutations,
  `docs/research/verify_506_guard_q38_review.py` reuses the same parser and
  rejects **22 further mutations (16 statement-level)**: B2-fit and
  conclusion weakenings, address/value changes of scratch cells
  (`memVal_0`, `memVal_h0`, `memVal_h16`), region-base changes of
  `genome_at`, `gmem_at`, `acc_at`, a weakened `memVal_scratch` exclusion,
  strengthened/changed bundle conclusions, changed predecessors
  (`GuardIn20W.hMemL`, `SupIn.hB2`, `guardMem`, `scratchVal`, `e43_runs`),
  and registration/import/order/gap-map/note mutations.
* The q37 verifier reports exactly one `FAIL`, on the E43 NOTE citation
  ("does not cite this packet's note §4"), as the q38 note predicts; the
  repository checkers pass.
* R2: the note described `SupIn` as a 9-field record; it has 10 fields.

## 10. The failed-approach record (PASS with repairs R6)

* (a) Inline record fields do time out.  The q37 review independently
  reproduced a deterministic `whnf` heartbeat timeout at 1.6M heartbeats on
  the data-region part.  The note's 200000/1000000 figures are the packet's
  own measurements, not recorded elsewhere; they are consistent with (below)
  the 1.6M reproduction but are now attributed (R6).
* (b) Accurate: `cbW = 17`, so `cbW + 4 <= SBw + k` is `21 <= SBw + k`,
  which does not follow from `17 <= SBw` for small `k`; the module proves
  `21 <= SBw` from `Pw >= 2^35` (`SBw = Pw^2`).
* (c) Accurate: `qtab_at` rewrites with an explicit `ring` equality of the
  address into the exact argument shape of `guardMem_q`/`qOff_*` before
  rewriting, because the addresses are equal only up to associativity.

## Repairs

All repairs are documentation; no Lean statement or proof was changed
(the only Lean edit is a comment in the RAM32 module header, R1).

* **R1** (`AssemblyP1/Noisy5BLGuardRAM32.lean` header and note §1): the
  high scratch cells are 16, not 21, and the scratch cells are 21 in total,
  not 26 (`k in {0..5, 7..16}` plus `0..4`).
* **R2** (note): `SupIn` has 10 fields, not 9 (three places).
* **R3** (note): goal (4) is relabelled NOT DONE in the result table and in
  the Status section; the fixed-`SB` `e43_runs` is not the inhabited-bundle
  theorem.
* **R4** (note appendix): the other fixed-`SB` declarations needed by the
  port are listed (`bumpU`/`execBlock_bumpU_eq`/`bumpU_spec`,
  `bndSetup20_specHigh`, `uSetup`/`uSetup_spec`, `ScratchBelowLayout`, the
  RAM28 `SB16` frame facts, and `GuardIn20.not_of_SB_lt`).
* **R5** (note §1): "no field is proved inline" is qualified: five
  disjunction fields are closed by `omega` in a one-hypothesis context.
* **R6** (note Ledger): the 200000/1000000 heartbeat figures are attributed
  to the packet author's measurements, with the q37 review's independent
  1.6M reproduction recorded.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R6 (all documentation: the scratch-cell and SupIn field counts, goal (4) relabelled NOT DONE, the port inventory completed with the other SB-dependent declarations, the inline-field wording, and the heartbeat attribution).

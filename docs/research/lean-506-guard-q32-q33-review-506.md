# Independent review of the q32 width core and the q33 `(S)`-chain refactor
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

Reviewed packet: the q32/q33 part of `research/506-s50-leanq33-20261218`
(tip `7e43978c`): q32 is `research/506-s50-leanq32-20261218` (tip
`e76120a1`) with `AssemblyP1/Noisy5BLGuardRAM23.lean`,
[lean-506-guard-q32-506.md](lean-506-guard-q32-506.md) and
[verify_506_guard_q32.py](verify_506_guard_q32.py); q33 adds
`AssemblyP1/Noisy5BLGuardRAM24.lean` and
`AssemblyP1/Noisy5BLGuardRAM25.lean`, edits
`AssemblyP1/Noisy5BLGuardRAM5.lean` and the `(S)`-subtree modules
`AssemblyP1/Noisy5BLGuardCost.lean` and
`AssemblyP1/Noisy5BLGuardRAM12.lean` to
`AssemblyP1/Noisy5BLGuardRAM18.lean`,
[lean-506-guard-q33-506.md](lean-506-guard-q33-506.md),
[verify_506_guard_q33.py](verify_506_guard_q33.py) and the E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md).  q31 and earlier stages are not
re-reviewed; they are used only where q32/q33 call them (`gate_facts`,
`sConj_runs`, `sBranch_runs`, `lGuard_runs`, `bndGuard_runs`,
`GuardIn`/`GuardIn20`/`SupIn`).

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 3, exactly `eps = 1/20`).  No other noise rate is
considered, and this review claims no milestone completion, no `(GUARD)`,
no Theorem SG/SP and no general lower bound; E43 stays OPEN.

This review was done on branch `research/506-s50-leanq33chk-20261218`, based
on the q33 branch with `origin/optimal-noisy` merged.  Method: read the
modules, both notes, both verifiers and the cited predecessors; rebuild with
`lake build --wfail` for `RAM23`, `RAM24`, `RAM25` and the whole
`AssemblyP1` library; `#print axioms` every new or affected declaration (not
only the registered endpoints); compare the 23 wrappers and twins against the
pre-refactor tree (`010da759^`) with an independent parser; kernel-check a new
instance file
([verify_506_guard_q33_review_instance.lean](verify_506_guard_q33_review_instance.lean));
re-run both verifiers, the gap-map verifier, the documentation check, the
headline check and the proof-link tests; and run an independent mutation
probe of both verifiers on a copied source tree (15 source mutations).

## Verdicts

| Item | Subject | Verdict |
|---|---|---|
| 1 | q32 width core: `gateSmall_of_gate`, `gateSmall_facts`, `gateSmall_facts_at_u34`, `vumFits_of_gateSmall`, `vumFits_at_u34_of_gateSmall` | **PASS** |
| 2 | `GateFacts`, `of_gate`, `of_gateSmall` | **PASS with repairs** (R2) |
| 3 | The 23 converted declarations of the `(S)` subtree | **PASS with repairs** (R1, R3) |
| 4 | `sBranch_runsW`, `lGuard_runsW` | **PASS** |
| 5 | `psiOK_small_iff`, `psiOK_big_iff` | **PASS** |
| 6 | `GuardIn20High`, `ScratchBelowLayout`, the ported `(BND)`/`L`-conditional chain | **PASS with repairs** (R4) |
| 7 | Width and overflow | **PASS** |
| 8 | Hypotheses of the new endpoints | **PASS** |
| 9 | Build and axioms | **PASS** |
| 10 | Notes, gap map and verifiers | **PASS with repairs** (R5) |
| 11 | The recorded environment fact | **PASS** |

Repairs, all documentation or verifier (no Lean statement changes):

* **R1** [verify_506_guard_q33.py](verify_506_guard_q33.py): the twin check
  only established that the twin has a `GateFacts` binder, no strong-gate
  binder and the same conclusion; it did not exclude a twin that *adds* a
  hypothesis (a semantic weakening of the old statement).  Factored the check
  into `check_twin_shape`, which also requires every non-gate twin binder to
  occur in the wrapper binder list (dropped hypotheses are allowed, they
  strengthen), and added two mutations (an added binder, a changed
  conclusion).  The script now reports `OK (476 checks, 29 mutations
  rejected)`.
* **R2** [lean-506-guard-q33-506.md](lean-506-guard-q33-506.md) §1.1:
  `GateFacts` was described as "exactly the ten facts the `(S)` subtree
  consumes".  It has ten fields, but the subtree consumes only the seven
  `gate_facts` facts (through `GateFacts.toTuple`, or `hW`/`h235` directly);
  `huN`, `hLN` and `hLc` are derived consequences with no consumer in the
  tree.  The note now says so.
* **R3** [lean-506-guard-q33-506.md](lean-506-guard-q33-506.md) §1.2: "Every
  one of the 23 old declarations is preserved verbatim as a wrapper" was not
  literally true.  Against `010da759^`, 22 wrappers are identical after
  whitespace normalisation; `tauNum_fits` renames its two unused binders
  `_hn`/`_h17` to `hn`/`h17` (alpha-equivalent, same type).  Also recorded:
  seven twins drop an unused hypothesis (`hL : 2 ≤ L` and/or `hu : 3 ≤ u`),
  which is a strengthening, and no twin adds or retypes a binder.
* **R4** [lean-506-guard-q33-506.md](lean-506-guard-q33-506.md) §6 and §1.4:
  §6 still said that "porting `GuardIn20` and the `Runs` theorems to this
  direction is packet item (3)'s remaining work", although `RAM25` already
  ports the bundle and the chain; it now says the remaining work is an
  inhabited state for the bundle.  §1.4 records that `RAM25` repeats
  `RAM24`'s Sections 3 and 4 (`psiOK_small_iff`, `psiOK_big_iff`,
  `ScratchBelowLayout`, `scratchBelowBase`, `exists_scratchBelowLayout`) in
  its own namespace, unused and unregistered.
* **R5** [lean-506-guard-q33-506.md](lean-506-guard-q33-506.md): stale
  counts and commits.  "The five registered `RAM24` endpoints" is six, "the
  three new registered endpoints" is the thirteen registered endpoints of
  `RAM24`/`RAM25`, and the ledger's Lean commit list now includes
  `a52dcf43`, `ee1003d9`, `7641dd95` and `7e43978c`.

## 1. q32 width core - PASS

* `gateSmall_of_gate {L u n} (h : gate L u n = true) : gateSmall L u n = true`
  is correct: `10^6 L (u + c + 1) <= 10^7 L (u + c + 3) <= n` with
  `c = ceilLog2 L`.  `gate` is `10^7 L (u + ceilLog2 L + 3) <= n`
  (`Noisy5BLGuardPsi`) and `gateSmall` is `10^6 L (u + ceilLog2 L + 1) <= n`
  (`Noisy5BLGuardQ7`), as the q32 note says.
* `gateSmall_facts` has the *same conclusion* as `gate_facts` (verified
  character for character by the q32 verifier and by reading): the seven
  facts `35 ≤ W n L`, `0 < n`, `n ≤ Pw`, `L ≤ Pw`, `n L ≤ Pw`, `u ≤ Pw`,
  `2^35 ≤ Pw`.  Its hypotheses are `gateSmall L u n = true`, `2 ≤ L` and
  `34 ≤ u`; `34 ≤ u` is the only extra hypothesis relative to `gate_facts`,
  and it is what replaces the factor `10`.
  The proof forces `n L >= 10^6 * 35 * 4 = 140000000 >= 2^27`, hence
  `W n L >= 27 + 8 = 35`, exactly as the note says; the remaining facts come
  from `wordSize_sufficient`.  Nothing is assumed beyond `gateSmall`.
* `gateSmall_facts_at_u34` instantiates it at `u + 34` for `6 <= u`
  (`34 <= u + 34` by `omega`).
* `vumFits_of_gateSmall` has the same hypotheses as `vumFits_of_gate` except
  `gate` replaced by `gateSmall` with `34 <= u`; I compared its 169-line
  proof with the 167-line `vumFits_of_gate` proof and the only difference is
  the `obtain ... := gate_facts` line replaced by
  `obtain ... := gateSmall_facts`.  So the q32 note's claim that the strong
  gate occurs nowhere else in that proof is accurate.
* `vumFits_at_u34_of_gateSmall` concludes exactly `VumFits n L (u + 34) r g`
  with `r : Fin n → DNARead L` and `g : DNARead L`, which is exactly the
  `hfits` binder of `sBranch_runs` (`Noisy5BLGuardRAM22`), so it is the
  precise input the q33 branch needs.  No hidden stronger assumption is
  added: `6 <= u` and `2 <= L` are already hypotheses of `sBranch_runs`.
* The q32 note's claim that the restatements of `sConj_runs`, `sBranch_runs`
  and `lGuard_runs` were NOT done on q32 is accurate for that branch: the q32
  diff against its merge base touches only `Noisy5BLGuardRAM23.lean`,
  `AssemblyP1.lean` (three imports and five registrations) and the q32
  documentation/verifier/gap-map files; no `(S)`-chain module is changed.
* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM23` is clean; the five
  registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`.

## 2. `GateFacts` - PASS with repairs (R2)

`GateFacts n L u` (`Noisy5BLGuardCost`) has ten fields: the seven
`gate_facts` facts plus `huN : u ≤ n`, `hLN : L ≤ n` and
`hLc : L * (u + ceilLog2 L + 3) ≤ n`.

* **Not a hidden assumption.**  `GateFacts.of_gate` derives all ten from
  `gate L u n = true`, `2 ≤ L`, `3 ≤ u` (`gate_facts` plus the `10^7`
  product bound), so it is not stronger than the strong gate.  Conversely
  `GateFacts.of_gateSmall` derives all ten from `gateSmall L u n = true`
  and `34 ≤ u`: q32's `gateSmall_facts` for the seven, and the product bound
  `10^6 L (u + ceilLog2 L + 1) ≤ n` for the other three (`u` and `L` are at
  most the product, and `u + ceilLog2 L + 3 ≤ 10^6 (u + ceilLog2 L + 1)`
  needs `u + ceilLog2 L >= 1`, which `34 ≤ u` gives).  At `u + 34` with
  `6 ≤ u` the exponent condition holds.
* **Consumption (R2).**  Only the seven facts are consumed: `toTuple` in
  `smallFit_of_gateFacts`, `tauNum_fitsW`, `mul_L_lt_widthW`,
  `eTerm_lt_widthW`, and `hW`/`hLP`/`h235` directly in a few proofs.  No
  declaration in the tree projects `huN`, `hLN` or `hLc`; they are sound
  consequences but unused.  The note's "exactly the ten facts the subtree
  consumes" was repaired.
* `98`-field-style structure drift is guarded: the verifier pins the field
  list in order, and a mutation of `hLc`'s bound is rejected.
* The wrapper `smallFit` is verbatim (its twin drops the unused `hu`).

## 3. The 23 converted declarations - PASS with repairs (R1, R3)

The 23 are exactly the ones listed in the q33 note §1.2: `smallFit`
(`Cost`), `qFits_of_gate` (`RAM5`), three in `RAM12`, `fhFits_of_gate`
(`RAM13`), four in `RAM14`, one in `RAM15`, seven in `RAM16`, three in
`RAM17` and two in `RAM18`.

Independent check against `010da759^` (the parent of the refactor commit),
not against the branch's own text:

* **Wrappers.**  22 of the 23 wrappers have exactly the old signature after
  whitespace normalisation.  `tauNum_fits` differs only in two binder names:
  old `(_hn : 0 < n) (_h17 : L ≤ 17)`, wrapper `(hn : 0 < n) (h17 : L ≤ 17)`;
  the types are identical.  This is alpha-equivalence, not a statement
  change, but "verbatim" was too strong (R3).
* **Twins.**  For all 23, the conclusion is exactly the old conclusion, the
  binder order is the old order with the gate binder replaced in place by
  one `GateFacts n L u` binder, and no binder is added or retyped.  Seven
  twins drop an unused hypothesis (`smallFit`, `qFits_of_gate`,
  `pow35_le_pw`, `three_mul_add_one_lt_width`, `mul_L_n_lt_width`,
  `mul_L_n_B2_lt_width`, `succ_lt_width`): dropping is a strengthening, and
  the wrappers still offer the old statements.  Six sampled by hand across
  modules (`smallFit_of_gateFacts`, `linCmp_runsW`, `mul_L_lt_widthW`,
  `supSuffix_runsW`, `supLoop_runsW`, `sConj_runsW`) confirm the parsed
  result; the other 17 were parsed by the same script.
* **No earlier verifier or registration changes.**  The q33 diff changes no
  module outside the `(S)` subtree, `RAM5`, `RAM24`, `RAM25` and
  `AssemblyP1.lean`; `AssemblyP1.lean` only appends three imports and the
  registration lines (checked by `git diff`), and no existing verifier file
  is modified.
* **Verifier repair (R1).**  The twin check could not see an added
  hypothesis.  It now can, and the two new mutations are rejected.

## 4. `sBranch_runsW` and `lGuard_runsW` - PASS

* **Statements.**  Parsed binder by binder: `sBranch_runsW` is
  `sBranch_runs` and `lGuard_runsW` is `lGuard_runs` with the single binder
  `(hgate34 : gate L (u + 34) n = true)` replaced by
  `(hgateS : gateSmall L (u + 34) n = true)`, nothing else changed (the
  verifier checks full normalised signature equality, and I read both pairs).
  The strong gate at `u + 34` does not occur in either W statement.
* **Outputs unchanged.**  `sBranch_runsW` still concludes
  `SconjSmall hL0 hL2 (u + 34) n g rr` in `outOK` with cost
  `200000 * (n L + 1)`; `lGuard_runsW` still concludes
  `SconjSmall ... (u + 34)` for `L <= 17` and `allOK` otherwise, with cost
  `400000 * (n L + 1)`.
* **`hgate` retained.**  `lGuard_runsW` keeps `hgate : gate L u n = true`
  because the large-`L` branch runs the `(BND)`/`(Q)`/`(V)`/`(UM)` chain,
  which needs it, and `psiOK` itself has `gate L u n` as its first conjunct;
  the q33 note §1.3 says exactly this.
* **Split.**  `by_cases h17 : L ≤ 17`; in the negative branch `2 ≤ L` gives
  `18 ≤ L`, so the split covers every `L >= 2`.
* **Cost.**  Both branches produce `Runs ... (1 + 5 + (1 + K))` with
  `K ≤ 200000 (nL + 1)` (small) or `K ≤ 7000 (nL + 1)` (large), and
  `omega` derives `400000 (nL + 1)`; the q33 note §2 names the intermediates
  (`testL17 = 5`, dispatch `1`, `(S)` `200000 (nL + 1)`, `(BND)`
  `7000 (nL + 1)`).  Inside `sBranch_runsW` the `(S)` cost is discharged with
  `L (974 n + 7222) <= 17 (974 n + 7222) = 16558 n + 122774` and
  `n <= n L`, which gives `1 + 17 + K' <= 200000 (n L + 1)`.
* Both theorems build and report only the three standard axioms.

## 5. `psiOK_small_iff` and `psiOK_big_iff` - PASS

`psiOK` (`Noisy5BLGuardExact`) is
`gate ∧ primOK ∧ vConjOK hn (u+2) ∧ (if L <= 17 then smallConjOK (u+34) else
true) ∧ (if 18 <= L then umConjOK ∧ bndConjOK ∧ qConjOK else true) ∧ uOK`.

* `psiOK_small_iff` (for `L <= 17`) states
  `psiOK = true ↔ gate ∧ primOK ∧ vConjOK (u+2) ∧ uOK ∧ SconjSmall (u+34)`,
  using `smallConjOK_iff` and the fact that the `18 <= L` branch is `true`.
  Exactly the five atoms, none missing, none duplicated.
* `psiOK_big_iff` (for `18 <= L`) states
  `psiOK = true ↔ allOK ∧ uOK`, using `allOK = midOK ∧ bndConjOK` and
  `midOK = gate ∧ qConjOK ∧ vConjOK (u+2) ∧ umConjOK ∧ primOK`; the
  `L <= 17` branch is `true` there.  Again the same atom multiset as `psiOK`.
* The q33 note does **not** claim an assembled one-`Runs` `psiOK`: §4 says
  "Assembling them into one `Runs` whose output bit is `psiOK` is packet
  item (2), not done here", and §0 marks item (2) PARTIAL, interface only.
* `RAM25` repeats these two theorems (R4); the registered and reviewed ones
  are the `RAM24` declarations.

## 6. `GuardIn20High`, `ScratchBelowLayout` and the ported chain - PASS with repairs (R4)

* **The bundle.**  `GuardIn20High` extends `GuardIn` and declares the same
  25 fields, in the same order, as `GuardIn20` (`RAM20`), with exactly
  `hSB : SB + 32 ≤ bndBase` instead of `bndBase + 2 * GB L ≤ SB`; the other
  24 fields are character-identical (checked by the verifier's
  `struct_fields` comparison and by reading).  Since `GuardIn20` also
  extends `GuardIn`, this is "GuardIn plus GuardIn20's fields with the
  scratch region below the table".
* **`ScratchBelowLayout`** has 15 fields: `GuardIn20`'s address/width fields
  `hBndDisjR`, `hDisjG`, `hBndW`, `hRbW`, `hGbW`, `hLow`, `hSB` (flipped),
  `hCbOut`, `hAcc4Out`, `hAcc8Out`, `hAccW`, `hQOut`, `hGBaseOut`, plus
  `GuardIn`'s `hQw` and `hGw`.  It is the address/width core, not the whole
  bundle; it does not include `hCb4`, so the note's phrase "the fields are
  exactly those ... that constrain addresses" is slightly loose but not a
  correctness claim.
* **`exists_scratchBelowLayout`** is proved for every `n, L, u` satisfying
  `GateFacts n L u` (which is what "admissible" means here), with the
  witness stated in the note: `scratchBelowBase n L u =
  SB + 32 + (nL + 16) + (2L + 32) + (22 + 9 GQ u)`, `rb = bndBase + 2 GB L`,
  `gb = rb + n L`, `cb = 17`, `qbase = 21`, `gBase = 25`.  The proof
  establishes `bndBase + 2 GB L ≤ Pw^4`, `rb + n L + L ≤ Pw^5`,
  `gb + L ≤ Pw^5` and the other fields.  It uses only five `GateFacts`
  fields (`hW`, `hnLP`, `hLP`, `h235`, `huP`), so the hypothesis is mildly
  stronger than the proof needs; that is harmless but worth recording.
* **The ports.**  `bndSetup20_specHigh`, `GuardIn.of_frameHigh`,
  `bndGuard_runsHigh`, `GuardIn20High.of_mem_eq` and `lGuard_runsWHigh` are
  exact ports: the verifier parses each source statement and applies the
  single declared retyping (`GuardIn20 st -> GuardIn20High st`, or for
  `GuardIn.of_frame` the `hSB` flip and `hLow` rename), then requires full
  equality.  `bndGuard_runsHigh` keeps the cost `7000 * (n L + 1)` and the
  `allOK` output; `lGuard_runsWHigh` keeps `400000 * (n L + 1)` and the
  `L`-conditional output.  The frame argument in `GuardIn.of_frameHigh` is
  the same as `GuardIn.of_frame` with the low scratch cells now *below*
  `bndBase` (`SB + 32 ≤ bndBase`, `a < 17 ≤ bndBase`).
* **`not_inhabited_at`** is a genuine vacuity obstruction, not an inhabited
  bundle.  At `n = 1`, `L = 2^100 - 1` and the constant read of letter `1`,
  `GuardIn20High` gives `memVal (SB + 3) = n L + 4` (`hNL4`) and
  `memVal (n L + 4) = letterSum rr 0 = 0` (`hAcc`), while
  `SB + 3 = 1 * (2^100 - 1) + 4`; contradiction.  It is uniform in `u` and
  the table bases, and `L >= 2`, `n >= 1` hold.  It correctly shows that a
  fixed `SB` must become width-dependent even after the direction is
  flipped; it does not exhibit an inhabited bundle.
* **RAM25 duplication (R4).**  `RAM25` re-declares `RAM24`'s Sections 3 and
  4 (`psiOK_small_iff`, `psiOK_big_iff`, `ScratchBelowLayout`,
  `scratchBelowBase`, `exists_scratchBelowLayout`).  They are unused,
  unregistered and not checked by the verifier's expected statements; this
  is a cleanup item, not a wrong statement.
* Both modules build with `--wfail`; all their registered endpoints report
  only the three standard axioms.

## 7. Width and overflow - PASS

Every intermediate in the new code is bounded below `2 ^ width n L`:

* `u + 34 < 2 ^ width n L` is an explicit hypothesis of `sBranch_runsW` and
  `lGuard_runsW` (it is also implied by `gateSmall` at `u + 34`: the width
  facts give `u + 34 ≤ Pw` and `Pw ≤ 2 ^ width`).
* In `VumFits`: `Pw^k < 2 ^ width` for every `k < 16` (`hlt`), and the
  largest exponent actually used is **14**: `x * x * (5 * n) ≤ Pw^14` from
  `x * x ≤ Pw^12` and `5 n ≤ Pw^2`.  The next are `Pw^12`
  (`9 L^3 (u+2) (3600 n^2)^2`), `Pw^9`, `Pw^8`, `Pw^7`, `Pw^6`.
* In the layout: `SB + 32 ≤ Pw^3` (with `2^105 ≤ Pw^3`),
  `bndBase + 2 GB L ≤ Pw^4`, `rb + n L + L ≤ Pw^5`, `gb + L ≤ Pw^5`, and
  `qbase + 9 GQ u`, `gBase + 2 L`, `n L + 12` are at most `Pw^2`.
* `hlt`/`pw_pow_lt_width` give `Pw^k < 2 ^ (16 W) = 2 ^ width` for `k < 16`,
  so all of the above are below the machine width.

Largest one: `Pw n L ^ 14 < 2 ^ width n L` (the `x * x * (5 * n)` bound in
`vumFits`).  No exponent `>= 16` is used, so no `pw_pow_lt_width` call is
outside its hypothesis.

## 8. Hypotheses of the new endpoints - PASS

* [verify_506_guard_q33_review_instance.lean](verify_506_guard_q33_review_instance.lean)
  is kernel-checked with `lake env lean` (about 7 s, no `sorry`):
  - `GateFacts 84000000 2 40` and `GateFacts 782000000 17 40`, both from
    `GateFacts.of_gateSmall` with `gateSmall` proved by `decide`
    (`10^6 * 2 * 42 = 84000000`, `10^6 * 17 * 46 = 782000000`) and
    `34 ≤ 40`, `2 ≤ L`;
  - `ScratchBelowLayout` at both parameter sets, from
    `exists_scratchBelowLayout`.
  So the new bundles are inhabited at concrete admissible parameters (not
  just consistent on paper), and `L = 17` exercises the largest small-`L`
  value.
* A concrete `VumFits` instance was **tried and dropped**: instantiating
  `vumFits_at_u34_of_gateSmall` at the concrete numerals reached Lean's
  maximum recursion depth during elaboration even with `maxRecDepth 10000`
  (a reduction cost of the 40-field bundle at concrete values, not a
  refutation).  It is not needed for the packet.
* The full endpoint hypotheses are not shown inhabited: `GuardIn20` (and
  `GuardIn20High`) has no constructed state, and with the fixed
  `SB = 2^100` it is unsatisfiable for `L > 2^95`.  This is what the notes
  say (Section 6 and the "inhabited guard bundle" not-done item), so no
  stronger claim is made.  In particular the `Runs` endpoints are vacuous
  in that regime, as recorded.
* No hypothesis is vacuous in the sense of being contradictory at the
  intended parameters: `gateSmall` at `u + 34` is strictly weaker than
  `gate` there.  For
  `10^6 L (u + 35 + ceilLog2 L) <= n < 10^7 L (u + 37 + ceilLog2 L)` the
  weak gate holds and the strong one fails, so the W endpoints are strictly
  more applicable than the old ones; this regime is inside E43's scope.

## 9. Build and axioms - PASS

* `lake build --wfail` is clean for `AssemblyP1.Noisy5BLGuardRAM23`
  (113 s), `AssemblyP1.Noisy5BLGuardRAM24` (24 s),
  `AssemblyP1.Noisy5BLGuardRAM25` (34 s) and the whole `AssemblyP1`
  library (10076 jobs, exit 0).  Builds were run one at a time in the
  foreground with `LEAN_NUM_THREADS=2` and `free -m` checked before each.
* Axioms: all 18 registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`.  I also ran `#print axioms` on
  all 71 new or affected declarations (the 23 twins, their wrappers, the
  `GateFacts` definitions, and every theorem of `RAM23`-`RAM25`): every one
  is a subset of `[propext, Classical.choice, Quot.sound]`
  (`GateFacts.toTuple` and `pow35_le_pwW` use only `propext`).
* No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` occurs in the changed Lean sources
  (checked after stripping comments); there is no new axiom.
* `python3 paper/test-proof-links.py`: 12 tests, OK.
  `python3 scripts/check-headlines.py`: all 98 ledger results covered, 133
  headline statements linked, `MainResults` 52 signatures match.
  `python3 scripts/check-research-docs.py`: passed.

## 10. Notes, gap map and verifiers - PASS with repairs (R5)

* Both verifiers were re-run on the tree: `verify_506_guard_q32.py`
  `OK (314 checks, 15 mutations rejected)`, and after R1
  `verify_506_guard_q33.py` `OK (476 checks, 29 mutations rejected)`.
* Exact parsing, not substring matching: both scripts strip comments, then
  parse declarations into binder groups and conclusion (`signature`,
  `split_binders`, `binder_parts`) and compare normalised strings for
  equality.  The q32 script also compares the `gateSmall_facts` conclusion
  with `gate_facts`'s, and the q33 script compares `sBranch_runsW` /
  `lGuard_runsW` with the q31 statements parsed from `RAM22`, and the five
  ports with their sources parsed from `RAM20`/`RAM21`/`RAM22`/`RAM24`.
  The gap-map verifier likewise matches the quoted `STATUS`/`AUDIT-STATUS`
  strings verbatim (whitespace-normalised) in the cited note section.
* Non-vacuity: I copied a minimal source tree and applied 15 independent
  mutations, all rejected: `GateFacts` field bound; `sBranch` cost;
  `lGuard` gate binder; dropped `hgate`; `psiOK_small` `u + 34 -> u + 33`;
  `GuardIn20High` `hSB` flipped back; registration order; `sorry` injected
  into `RAM24`; `not_inhabited_at` length `2^100 - 1 -> 2^100`; a dropped
  layout field; `gateSmall_facts` bound; `vumFits` exponent; a dropped q32
  registration; `gateSmall_of_gate` hypothesis; `34 -> 33` exponent.  The
  scripts' own mutation suites (15 and 29) are additional.
* E43 stays OPEN (`LABEL: OPEN`), and the q33 note labels the one-`Runs`
  `psiOK` assembly, an inhabited guard bundle with width-dependent `SB`,
  the derived tables and the exact E43 theorem with explicit `C` as not
  done or partial.  Nothing in either note claims a completed E43 theorem,
  `(GUARD)`, Theorem SG/SP or a general lower bound.
* Repairs R2-R5 are in the q33 note; R1 is in the q33 verifier.  The E43
  entry now carries this review's `AUDIT`/`AUDIT-STATUS` (one each, with the
  q33 `NOTE`/`STATUS` kept).

## 11. The recorded environment fact - PASS

The q33 note's operational note says that the owner asked for every process
below 1.5 GB, that a single-threaded Lean build of this project peaks at
about 7 GB resident (measured with `resource.getrusage`), and that the cap
could not be met, so the Lean builds were run one at a time in the
foreground.  This is honest: it records a failed constraint instead of
pretending it was met, and it does not claim the 1.5 GB cap for Lean.  I did
not independently reproduce the 7 GB figure; what I checked on this host
(16 GB, no swap, shared by five agents) is that one Lean build at a time
fits while several would not, and I kept `/workspace` above 6 GB free
(9.5 GB after the `.lake/build` copy, 9.5 GB throughout the builds) and ran
every build in the foreground.  All non-Lean verifier runs in this review
are far below 1.5 GB: the q32, q33 and gap-map verifiers measure at most
about 17 MB peak RSS (`ru_maxrss` of the child processes).

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R5 (documentation and verifier only; no Lean statement changes); all eleven packet items pass after the repairs; the q32 width core is exactly the `hfits` input of the `(S)` branch and the q33 `GateFacts` refactor preserves every old statement (22 wrappers verbatim, `tauNum_fits` alpha-renamed, seven twins strengthened by dropped hypotheses); the strong gate at `u + 34` is genuinely stronger than `gateSmall` there (for `10^6 L (u + 35 + ceilLog2 L) <= n < 10^7 L (u + 37 + ceilLog2 L)` the weak gate holds and the strong one fails), the `(S)` chain, `sBranch_runsW` and `lGuard_runsW` now use only `gateSmall` at `u + 34`, but the common gate/primitivity/`(V)`/`(U')` stages are not assembled into one `Runs` outputting `psiOK`, the guard bundle has no inhabited state (and the fixed `SB = 2^100` is an obstruction), the derived tables remain prepared inputs, and E43 stays OPEN.

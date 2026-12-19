# Independent review of q39: porting the guard `Runs` chain to `SBw n L` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R2** (one verifier repair and one documentation
repair; no Lean statement change).  Session 50, 2026-12-19, reviewer branch
`research/506-s50-leanq39chk-20261219`, based on
`origin/research/506-s50-leanq39-20261219` (tip `11b9328c`) after merging
`origin/optimal-noisy` (`efa91b55`).  Exactly `epsilon = 1/20`; no other noise
rate is considered.  No milestone completion, `(GUARD)`, Theorem SG/SP or
general lower bound is claimed, and E43 stays OPEN.

Reviewed: `AssemblyP1/Noisy5BLGuardRAM33.lean`, the new `#print axioms`
registrations in `AssemblyP1.lean`, `docs/research/lean-506-guard-q39-506.md`,
`docs/research/verify_506_guard_q39.py` and the E43 entry of
`docs/research/m2-gap-map-506.md`.  q38 and earlier stages are treated as
reviewed and merged; they are re-checked only where q39 depends on them.

## Verdicts

| Item | Verdict |
|---|---|
| 1. Setup blocks redefined at `SBw n L` and their specs | **PASS** |
| 2. Bundle transfers `GuardInW.of_mem_eq`, `GuardIn20W.of_mem_eq`, `GuardInW.of_frame` | **PASS** |
| 3. The nine ported `Runs` endpoints | **PASS** |
| 4. What is not done | **PASS** |
| 5. Hypotheses and non-vacuity | **PASS** |
| 6. Width and overflow | **PASS** |
| 7. Build and axioms | **PASS** |
| 8. Note, gap map and verifier | **PASS with repairs** R1-R2 |
| 9. Failed-approach record | **PASS** |

## 1. Setup blocks and their specs (PASS)

Each redefined block is the fixed-`SB` block of `Noisy5BLGuardRAM19`/`20`
with `SB` replaced by `SBw n L`, entry for entry, and each spec has the same
conclusion as its fixed-`SB` analogue with `hLa : LayoutW n L u` added.

| `SBw` block | Fixed analogue | Shape | Spec |
|---|---|---|---|
| `qSetupW = [(10, SBw+2)]` | `qSetup = [(10, SB+2)]` | 1 load | `qSetupW_spec`: `regVal … 10 = qbase ∧ mem unchanged`, from `hQ : memVal st (SBw+2) = qbase` |
| `vumSetupW` (5 loads at `SBw+5,7,3,4,0`) | `vumSetup` | 5 loads | `vumSetupW_spec`: registers `2,10,15,16,17 = u+2,1,nL+4,nL+8,cb ∧ mem unchanged` |
| `primSetupW = [(2, SBw+1)]` | `primSetup` | 1 load | `primSetupW_spec`: `regVal … 2 = gBase ∧ mem unchanged` |
| `bndLdW` (15 loads) | `bndLd` | 15 loads | part of `bndSetup20W_spec` |
| `bndSetup20W = ldList (bndLdW) ++ [.mov rBi 7]` | `bndSetup20` | 31 instr | `bndSetup20W_spec`: `BndRegs … ∧ mem unchanged`, mirrors `bndSetup20_spec` |
| `guardLdW = [(0, cellN), (1, SBw+16)]` | `guardLd` | 2 loads | `guardLdW_spec`: `regVal … 0 = n ∧ regVal … 1 = L ∧ mem unchanged` |
| `bumpUW` (8 instr, `SB→SBw` only in `.imm rSetB (SBw+0)`) | `bumpU` | 8 instr | `bumpUW_spec`: the same six conclusions as `bumpU_spec` (cell 1 and register 2 become `u+34`, register 17 becomes `cb`, registers 1 and 0 preserved, frame except address 1) |
| `uSetupW` (3 loads at `SBw+7,3,4`) | `uSetup` | 3 loads | `uSetupW_spec`: `rOne, rSumBase, rSqBase = 1, nL+4, nL+8 ∧ mem unchanged` |

Correctness of each spec against the redefined block: the register/value
pairs are exactly the `GuardInW`/`GuardIn20W` fields they are meant to
restore (`hCb, hGBase, hQBase, hNL4, hNL8, hU2, hOne` at `SBw+0..7`;
`hMemL` at `SBw+16`; the `(BND)` cells `SBw+8..16`), and `bndLdW` loads
`SBw+15 ↦ 1` into `rOne`, `SBw+8 ↦ base` into `rBase` and `rRem`, `SBw+14 ↦ 0`
into `rS`, `cellU = 1 ↦ u` into `rTwo`, exactly as the fixed `bndLd` does.

No fixed-`SB` address leaks in: `grep -nE '\bSB\b'` finds `SB` only in the
comments at lines 9 and 22 of `Noisy5BLGuardRAM33.lean`; the verifier's
`FIXED_SB` regex (which does not match `SBw`) confirms this over the
comment-stripped source.  Address fits use the low-cell lemma `lt_pow_width`
for `cellN`/`cellU`/… and `Noisy5BLGuardRAM32.SBw_add_lt_width hLa (k ≤ 16)`
(proved from `hLa.hSB` and `hLa.hbndW`) for `SBw+k`; no proof unfolds
`Pw = 2^W`.

## 2. Bundle transfers (PASS)

* `GuardInW.of_mem_eq` (19 fields): the 17 memory/structural fields are
  transported through `hmem : t.mem = st.mem`, `hN`/`hL` are supplied, and the
  state-independent width fields `hCb4`, `hQw`, `hGw` are copied.  The field
  order in the constructor matches the structure (`Noisy5BLGuardRAM30`
  lines 67-87), so no field is silently swapped.
* `GuardIn20W.of_mem_eq`: extends `GuardInW.of_mem_eq` with the 12
  memory-valued fields of `GuardIn20W` (`hMem0, hMemRb, hMemGb, hMemL,
  hBndBase, hC0v, hL59v, hBTv, hBDenv, hGBv, hZero, hOnev`), each transported
  through `hmem`, and keeps the 13 address/disjointness fields from `hbin`.
  19 + 12 + 13 = 44 fields, none dropped.
* `GuardInW.of_frame`: transfers across a table write avoiding
  `[bndBase, bndBase + 2*GB L)`.  Every memory field is rewritten by
  `mem_frame` with an explicit width and avoidance side condition: the
  scratch cells use `Or.inl` from `hSB : SBw + 32 ≤ bndBase`; reads, genome,
  table, accumulators and `(Q)` table use `Or.inr` from `hBndDisjR` and
  `hDisjG` (or the explicit out-disjunctions); `hSBcell` bounds `SBw+k` by
  `hSB` and `hBndW`.  This is the correct direction: for the fixed `SB` the
  scratch is *above* the table (`Or.inr` in `GuardIn.of_frame`), for `SBw` it
  is *below* it (`Or.inl`).

The transfers match the memory equations the ported `Runs` actually produce:
`tail_runsW` passes `hmem3 = Runs.mem_eq hR3 (memSafeCode_block …)` and the
post-state register values `hN3`, `hL3` from `run_frame`; `bndGuard_runsW`
passes the frame `hfr` returned by `bndStage_runs_frame` and the reloaded
`hN2`, `hL2'` from `guardLdW_spec` (whose inputs `hmem0`, `hmemL` are
`memVal_frame` of `hfr`).  The build checks these applications.

## 3. The nine ported `Runs` endpoints (PASS)

The nine are `afterPrim_runsW`, `afterVum_runsW`, `afterQ_runsW`,
`guardMid_runsW`, `tail_runsW`, `bndGuard_runsW`, `sBranch_runsW`,
`lGuard_runsW` and `bigCode_runsW`.

**Genuine `Runs`.**  `CleanRAMMachine.Runs` counts every primitive
instruction and control dispatch (`skip` 1, `prim` 1, `seq` `1+j+k`, branch
`1+k`, loop `1+j+k`/`1`), and each `W` theorem is derived only from
`Runs.seq`/`yes`/`no` and from stage `Runs` theorems of the reviewed earlier
modules (`gateCode_runs`, `qCode_runs`, `vumCode_runs`, `primCode_runs`,
`sConj_runsW`, `uCode_runs`, `bndStage_runs_frame`, `bndEqTest_runs`); no
`Runs` is assumed and no `skip` is used to elide work.

**Cost recomputed from the programs** (each setup block has `2 * length`
instructions, so `block_runs` gives `2*(2*len)+1` steps):

| Endpoint | Decomposition | Bound |
|---|---|---|
| `afterPrim_runsW` | `5 + (64nL+64) + (1+3)` | `64 (nL) + 200` |
| `afterVum_runsW` | `21 + 525 + (1 + afterPrim)` | `64 (nL) + 800` |
| `afterQ_runsW` | `5 + 3339nL + (1 + afterVum)` | `3400 (nL) + 4000` |
| `guardMid_runsW` | `5 + (10nL+49) + (1 + afterQ)` | `4000 (nL + 1)` (needs `55 ≤ 590nL`, from `nL ≥ 2`) |
| `tail_runsW` | `5 + (1 + guardMid)` | `4006 (nL + 1)` |
| `bndGuard_runsW` | `63 + (2944nL+25) + 9 + tail` | `7000 (nL + 1)` |
| `sBranch_runsW` | `17 + sConj` (`≤ L(974n+7222)+669`) | `200000 (nL + 1)` (uses `n ≤ nL`, `L ≤ 17`) |
| `lGuard_runsW` | `5 + (1 + max(sBranch, bndGuard))` | `400000 (nL + 1)` |
| `bigCode_runsW` | `13 + 111 + (1 + lGuard)` | `800000 (nL + 1)` |

`vumCode` runs in exactly 525 steps and `uCode` in exactly 111; `gateCode`
costs `10*clog2 L + 49 ≤ 10nL + 49`; `bndStage` costs `≤ 2944nL + 25`.  All
constants match the fixed-`SB` theorems of the reviewed modules.

**Output unchanged from the fixed-`SB` version.**  `primOK g`;
`vConjOK ∧ umConjOK ∧ primOK`; `qConjOK ∧ vConjOK ∧ umConjOK ∧ primOK`;
`gate ∧ qConjOK ∧ vConjOK ∧ umConjOK ∧ primOK`; `midOK ∧ hbnd`; `allOK`;
`SconjSmall (u+34)`; the `L`-conditional bit; `psiOK`.  Each is literally the
same output expression as in `Noisy5BLGuardRAM19`/`21`/`22`/`25`/`26` with
`GuardIn` replaced by `GuardInW`.

**Old fixed-`SB` statements untouched.**  `git diff --stat
origin/optimal-noisy...11b9328c` touches only `AssemblyP1.lean`,
`AssemblyP1/Noisy5BLGuardRAM33.lean`, the q39 note, the q39 verifier and the
E43 entry; no earlier module is modified.

Hypothesis deltas relative to the fixed versions are only `hLa` (Section 5),
except that `sBranch_runsW` takes the weaker `gateSmall L (u+34) n = true`
where `sBranch_runs` took `gate L (u+34) n = true`.

## 4. What is not done (PASS)

* The note's Result table marks (1) PARTIAL, (2), (3) and (4) NOT DONE, and
  `STATUS` says `e43_runs (C = 800008)` is still only over the fixed-`SB`
  bundle and E43 stays OPEN.
* The eight `Noisy5BLGuardRAM29` stages listed in the note
  (`restore_spec`, `restore_sBranch_runs`, `primTail_runs`, `uThenS_runs`,
  `uSPrim_runs`, `vThen_runs`, `gThen_runs`, `smallCode_runs`) all exist in
  `Noisy5BLGuardRAM29`, which still mentions `SB +` ten times: they are indeed
  still at the fixed base, so the small-`L` branch cannot yet be restated.
* `Noisy5BLGuardRAM31.e43_runs` is over the fixed bundle `GuardIn20` (plus
  `GuardIn`, `SupIn`) with `C = 800008`, exactly as the note and gap map say.
* The derived tables remain prepared inputs: the ported endpoints take
  `QTabMem`, `CntMem`, `AccMem`, `GMem`, `GenomeFlat` and `ReadsFlat` as
  hypotheses of the bundle.
* E43 stays OPEN: the tree line is `[OPEN] (E43)` and the entry has
  `LABEL: OPEN`; no `e43_runs` at `SBw` is claimed.

## 5. Hypotheses and non-vacuity (PASS)

* Every new endpoint has exactly one `hLa : LayoutW n L u`.  `LayoutW` is
  provided for every admissible `n, L` by `layoutW_facts` from
  `GateFacts n L u` and `2 ≤ L`, and every gate hypothesis used is a
  `gate`/`gateSmall` truth at the same parameters as in the fixed version
  (`gateSmall` is the weaker one and is derived from `gate` by
  `gateSmall_at_u34_of_gate` where needed).
* The bundles are inhabited: `exists_guardIn20W`/`guardIn20W_at` build
  `GuardIn20W` and `SupIn` at `guardState` for every admissible `n, L`.
* Non-vacuous at concrete values:
  `docs/research/verify_506_guard_q39_review_instance.lean` (checked with
  `lake env lean`, exit 0) takes `n0 = 2*10^8`, `L0 = 2`, `u0 = 6`, proves
  `gate L0 u0 n0 = true` by `decide`, `GateFacts n0 L0 u0`,
  `LayoutW n0 L0 u0`, `hypotheses_inhabited : GuardIn20W (guardState n0 L0 u0
  …) L0 n0 u0 … g0 rr0`, and applies the endpoint:
  `bndGuard_runsW_at : ∃ (st t : State (width n0 L0)) (K : ℕ), Runs
  (bndGuardCodeW n0 L0) st t K ∧ K ≤ 7000 * (n0 * L0 + 1)`.
  `n` cannot be chosen small: the gate condition forces `n ≥ 2*10^8` at
  `L = 2`, `u = 6`, so only `L` and `u` are small.  No large `Finset` card and
  no `List.ofFn` is evaluated by the kernel; the state, reads and proofs are
  abstract applications of checked theorems, and only the gate arithmetic is
  decided.
* Observations, not defects: `LayoutW` is a uniform bundle and each endpoint
  uses only part of it; a few fields are consequences of others (`hCbW`
  follows from `hCb4` and `4 ≤ 2^width`).  Carrying the whole bundle is a
  deliberate design choice and costs applicability, not soundness; the bundle
  is inhabited, so nothing is vacuous.

## 6. Width and overflow (PASS)

Every address expression in the ported statements is below `2 ^ width n L`
under the hypotheses: the low cells (`≤ 16`) by `lt_pow_width`; `SBw+k`
(`k ≤ 16`) by `SBw_add_lt_width`; the `(BND)` table `bndBase … bndBase+2*GB-1`
by `hBndW`; the reads by `hRbW`; the genome by `hGbW`; the accumulators
`nL+4..nL+11` by `hAccW`; the `(Q)` table by `hQw`; the genome copy by
`hGw`.

Each region has its own explicit bound rather than one common one: `gb + L`
(`hGbW`), `gBase + 2L` (`hGw`), `qbase + 9*GQ u` (`hQw`), `rb + nL + L`
(`hRbW`), `bndBase + 2*GB L` (`hBndW`), `nL + 12` (`hAccW`), `cb + 4`
(`hCb4`) and `u + 34` (`hUw`).  At the concrete layout the largest of them is
the genome region top `gbW n L u + L`: `rbW + nL = gbW`,
`bndBase + 2*GB = rbW`, `qBaseW + 9*GQ u = gBaseW + … ≤ SBw ≤ bndBase`, and
`gBaseW + L ≤ SBw`; its bound is `gbW n L u + L ≤ 2 ^ width n L`
(`LayoutW.hGbW`), so the largest address used there is `gbW + L - 1`.  Under
an arbitrary bundle the order of `gBase + 2L` and `gb + L` is not fixed, but
both are separately bounded.

Among the values loaded or stored, the exponent `u + 34` written by the bump
is bounded by the endpoint hypothesis `hUw : u + 34 < 2 ^ width n L`; the
table values `3481L`, `59L`, `bT L u`, `bDen n L`, `GB L`, `cb`,
`qbase + 9*GQ u`, `gBase + 2L`, `nL+12` each have an explicit width bound in
`LayoutW` or in the endpoint hypotheses, and `nL+12`, `qBase + 9*GQ u` and
`gBase + L` are below `SBw` by `LayoutW`.  No single value dominates them all
symbolically, and each is separately a word.

At the concrete instance, `width 200000000 2 = 576` and
`gbW 200000000 2 6 = 4722366482870445214383`, far below `2 ^ 576`; the bound
is loose by design (`Pw` is a coarse power of two).

## 7. Build and axioms (PASS)

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM33`: clean.
* `lake build --wfail AssemblyP1`: clean.
* `#print axioms` of all 19 new registered endpoints: only
  `[propext, Classical.choice, Quot.sound]`; the four registered code values
  are `#print`ed definitions.
* No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in the module (grep and the
  verifier).
* `python3 paper/test-proof-links.py`: OK (12 tests).
  `python3 scripts/check-headlines.py`: passes.
  `python3 scripts/check-research-docs.py`: passes.
* Note: the first build attempt in the shared container was OOM-killed by
  the 15 GB cgroup limit (five agents, no swap); the rebuild succeeded on
  retry.  This is an environment event, not a source failure.

## 8. Note, gap map and verifier (PASS with repairs R1-R2)

* The verifier parses the sources (comments stripped, whitespace normalised)
  and compares whole normalised strings for the setup lists, code
  definitions, setup specs and the `Runs` cost/output/bundle, not
  substrings.  The one literal substring check (`"SBw n L" in sig` for
  endpoints without a bundle) is supplementary and not load-bearing.
* **R1 (verifier).**  Before the repair, the nine `Runs` endpoints were
  checked only on cost, output, bundle and the `hLa` count: adding an extra
  hypothesis to `guardMid_runsW` was *not* rejected.  The verifier now pins
  each of the nine whole statements (`RUNS_SPECS`), so binder changes are
  caught.  Rerun: `OK: 1023 checks, 12 mutations rejected`.
* **Extra mutations.**  Beyond the 12 in the verifier, 21 further mutations
  were tried and all are rejected after R1: the five remaining endpoint
  costs (`bigCode`, `sBranch`, `lGuard`, `tail`, `bndGuard`), `afterVum` and
  `afterPrim` costs, the `afterQ` and `guardMid` outputs, `bndLdW`,
  `guardLdW`, `vumSetupW` and `uSetupW` addresses, the `bumpUW` constant,
  `guardMid` without `hLa`, `lGuard`'s bundle changed to `GuardInW`,
  `tail`'s output `&& hbnd → && true`, the `lGuard` output bound
  `L ≤ 17 → L ≤ 18`, one registration turned from `#print axioms` to
  `#print`, `tailCodeW` using the fixed-`SB` `guardMidCode`, and (before R1
  only) the extra hypothesis.
* **R2 (note).**  The note's §5 sentence claiming all registered endpoints
  are compared whole-statement overstated the verifier; it is narrowed to
  the four setup specs and the nine `Runs` endpoints, and the six remaining
  registered declarations are stated to be covered by the axiom registration
  and the build only.
* Gap map: the E43 entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line after this review's update; the `NOTE` cites the q39 note §4
  and the `STATUS` is that note's §4 quote.  `python3
  docs/research/verify_506_m2_gap_map.py` prints OK.
* Confirmed as documented: `verify_506_guard_q38.py` now fails on exactly
  one check, "the E43 NOTE does not cite this packet's note §4".
* Nothing is claimed beyond what is proved: the note and the E43 entry say
  the small-`L` port and `e43_runs` over `SBw` are not done.

## 9. Failed-approach record (PASS)

* (a) Converting `GuardInW` to `GuardIn` to reuse the fixed-`SB` stages: the
  two bundles state their cells at different addresses (`SBw n L + k` versus
  `SB + k`, `Noisy5BLGuardRAM30` versus `Noisy5BLGuardRAM19`), and no theorem
  relates the memory at both.  The ported proofs use no fixed-`SB` stage
  theorem.  Accurate.
* (b) `by decide` for the list side conditions: tested on
  `rLdTmp ∉ (qSetupW n L).map Prod.fst` with free `n L`; `decide` fails with
  "Expected type must not contain free variables", while
  `by simp [qSetupW]; decide` passes.  Accurate (the `simp` first removes the
  list structure, and `decide` is only needed for the resulting register
  inequality).
* (c) `simp` alone on `preservesInstr` goals: tested on
  `preservesInstr r (.imm rSetA 1)`; `simp` reports "`simp` made no progress",
  while `simp [preservesInstr]` unfolds it to `¬ r = rSetA`, which `decide`
  closes for a concrete `r`.  Accurate.

## Repairs

* **R1** (verifier `verify_506_guard_q39.py`): the nine `Runs` endpoints are
  now compared whole-statement (`RUNS_SPECS`), closing the hole that let an
  added hypothesis pass.  The docstring is updated; the print is
  `OK: 1023 checks, 12 mutations rejected`.
* **R2** (note `lean-506-guard-q39-506.md` §5): the verifier-coverage
  sentence is narrowed to what is checked (four setup specs and the nine
  `Runs` endpoints whole-statement; the other six registered declarations by
  axiom registration and build only).

No Lean statement was found wrong; nothing was narrowed in the module.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (R1 the q39 verifier now pins the nine Runs endpoints whole-statement; R2 the note's verifier-coverage sentence narrowed).

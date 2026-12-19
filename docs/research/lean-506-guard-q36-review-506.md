# Independent review of the q36 small-`L` branch assembly (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Reviewed packet: the q36 part of `research/506-s50-leanq36-20261218` (tip
`4c42a45a`; q36 commits `a87d0d18`, `4c42a45a`), namely
`AssemblyP1/Noisy5BLGuardRAM29.lean` (575 lines), its ten `#print axioms`
registrations in `AssemblyP1.lean`,
[lean-506-guard-q36-506.md](lean-506-guard-q36-506.md),
[verify_506_guard_q36.py](verify_506_guard_q36.py) and the E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md).  q35 and earlier stages are not
re-reviewed; they are used only where q36 depends on them (`SB`, `width`,
`SupIn`, `GuardIn20`, `sBranchCode`, `sBranch_runsW`, `psiOK_small_iff`,
`primCode_runs`, `Runs.det`, `SB_add_lt_width`).

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 3, exactly `eps = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length
`L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).  No other noise rate is
considered, and this review claims no milestone completion, no `(GUARD)`,
no Theorem SG/SP, no whole-guard runtime theorem and no general lower bound;
E43 stays OPEN.

Method: read the module, the note, the verifier and the cited predecessors
(`CleanRAMMachine`, `CleanRAMArithmetic`, `RAM3`, `RAM15`, `RAM18`, `RAM19`,
`RAM20`, `RAM22`, `RAM24`, `RAM26`, `RAM28`); merge `origin/optimal-noisy`
(tip `616eecad`) into the review branch and rebuild with `lake build
--wfail` for `RAM29` and for the whole `AssemblyP1` library (the copied
check build did not contain `RAM22`-`RAM29`); `#print axioms` every
registered endpoint; kernel-check a new instance file
([verify_506_guard_q36_review_instance.lean](verify_506_guard_q36_review_instance.lean));
recompute every named cost by hand from the `Runs` derivations and the
programs; re-run the q36 verifier; probe it with 16 further single-edit
mutations (all rejected); run the gap-map verifier, the research-docs
check, the proof-link tests and the headline check; and check
`git merge-tree` against `origin/optimal-noisy`.

## Verdicts

| Item | Subject | Verdict |
|---|---|---|
| 1 | `smallCode_runs` is a genuine `Runs` of `smallCode` whose output is exactly `psiOK` | **PASS** |
| 2 | Cost `200600 * (nL + 1)` recomputed with every named intermediate | **PASS** |
| 3 | Restore registers, cell `5` and the gate/`(V)`/primitivity/`(U')`/`(S)` ordering | **PASS** |
| 4 | `GuardIn20`/`SupIn` transfers and register preservation | **PASS with repairs** (R1) |
| 5 | Width and overflow | **PASS** |
| 6 | Hypotheses not stronger than needed and not vacuous | **PASS** (new instance file) |
| 7 | Build and axioms | **PASS** |
| 8 | Note, gap map and verifier | **PASS with repairs** (R1, R2) |
| 9 | Failed-approach record | **PASS** |

## Repairs

* **R1** [lean-506-guard-q36-506.md](lean-506-guard-q36-506.md) §0 and the
  `smallCode_runs` docstring [documentation]: they said "from `GuardIn20`
  (hence `GuardIn` and `SupIn`)".  `GuardIn20` extends `GuardIn`, so
  `GuardIn` does follow, but `SupIn` does not: the bundle has no field
  `memVal st 2 = B2` (nor a register bound for `rb`, `gb`), and the endpoints
  therefore take `hsup : SupIn` as a separate hypothesis.  Reworded to
  "`GuardIn20` (hence `GuardIn`) plus `SupIn`".  (The `8 <= rb` and
  `8 <= gb` fields of `SupIn` would follow from `hLow`, `hBndDisjR` and
  `hDisjG`; only `memVal st 2 = B2` is genuinely absent.)
* **R2** [lean-506-guard-q36-506.md](lean-506-guard-q36-506.md) §4
  [documentation]: "Together with `bigCode_runs` (q34) both branches of the
  `L`-conditional guard are now single `Runs` with explicit `O(nL)` costs"
  read as if `smallCode` and `bigCode` were the two arms of one code.  They
  are two separate assemblies of the two `L` regimes: `lGuardCode`'s own
  small arm is `sBranchCode` (q31), while `smallCode` re-assembles the gate,
  `(V)`, the restore, `(U')`, the `(S)` chain and primitivity.  Reworded to
  say that both regimes now have an assembled `Runs` with an explicit
  `O(nL)` cost, without identifying the two codes.

No Lean statement was found wrong, so nothing was narrowed.  The new
instance file is review evidence, not a repair.

## Item-by-item evidence

### 1. `smallCode_runs` is a genuine `Runs`

`smallCode = gThenCode (vThenCode (restoreCode.seq uSPrimCode))` is a `Code`
built only from `CleanRAMMachine.Code` constructors (`.seq`, `.branch`) and
`block` of `CleanRAMMachine.Instr` instructions (`imm`, `mov`, `bin`,
`load`, `store`); no `.loop` and no `readBit` occurs in any of the q36
programs, and no instruction calls a Lean function on a genome, list or
array.  The proof is a composition of `Runs` derivations (`Runs.seq`,
`Runs.yes`, `Runs.no`) from `gateCode_runs`, `vumCode_runs`, `uCode_runs`,
`restore_runs`, `sBranch_runsW` and `primCode_runs`, so every primitive
instruction and every control dispatch is charged by the `Runs`
constructors: there is no cost-free step and no hidden oracle.  The one use
of determinism (`Runs.det` in `uThenS_runs`, to split the composite
`restoreCode.seq sBranchCode` back into its `sBranchCode` part) is a proved
property of the same `Runs` relation, not an assumption.  The final output
bit is exactly `psiOK`: `if_eq_if` converts the case-free reassociation of
`gate && (vConjOK && (uOK && Sconj && primOK))` with the five conjuncts of
`psiOK_small_iff` (for `L <= 17`).

### 2. Cost arithmetic

Recomputed from the `Runs` derivations (`Runs.seq` costs `1 + j + k`,
`Runs.yes`/`Runs.no` cost `1 + k`, a block of `m` instructions costs
`2m + 1`):

| Endpoint | Derivation | Bound |
|---|---|---|
| `restore_sBranch_runs` | `1 + 13 + K_S`, `K_S <= 200000 (nL+1)` | `200000 (nL+1) + 14` |
| `primTail_runs` | `1 + (1 + 5 + (1 + K_1 + (1 + 3)))`, `K_1 <= 64 nL + 64` | `64 nL + 79 <= 64 nL + 80` |
| `uThenS_runs` | `1 + 13 + (1 + 111 + (1 + (1 + 13 + K_S)))` | `200000 (nL+1) + 141 <= + 200` |
| `uSPrim_runs` | `1 + K_{uS} + K_2`, `K_{uS} <= 200000 (nL+1) + 200`, `K_2 <= 64 nL + 80` | `200300 (nL+1)` (needs `216 <= 236 (nL+1)`, `nL >= 2`) |
| `vThen_runs` | `1 + 21 + (1 + 525 + (1 + (1 + 13 + K_{uSP})))` | `200300 (nL+1) + 563 <= 200500 (nL+1)` (`563 <= 200 (nL+1)`) |
| `gThen_runs` | `1 + 5 + (1 + K_g + (1 + K_v))`, `K_g <= 10 nL + 49` | `200500 (nL+1) + 10 nL + 57 <= 200600 (nL+1)` (`10 nL + 57 <= 100 (nL+1)`) |
| `smallCode_runs` | same code and bound as `gThen_runs` | `200600 (nL+1)` |

The failure branches are smaller (`130`, `552`, `11 + K_g`).  `200600 *
(nL + 1) <= 401200 * nL` for `nL >= 1`, so the bound is `O(nL)`; the note's
table (`5 + (10 clog 2 L + 49)`, `21 + 525`, `13 + 111`, `1`, `13`,
`200000 (nL+1)`, `64 nL + 80`, `4` per leaf) matches the same derivations.

### 3. Restore, cell `5` and the ordering

`restoreLd = [(0, cellN), (2, cellU), (17, SB + 0)]` with `cellN = 0` and
`cellU = 1`, so the restore loads exactly registers `0`, `2`, `17` from the
cells `0`, `1`, `SB + 0`; `restore_spec` returns those three values and an
unchanged memory, `restore_preserves_one` keeps register `1`, and
`restore_runs` is 13 steps.  This must (and does) precede `sBranchCode`,
whose `bumpU` overwrites cell `1` with `u + 34`.

The `(S)` chain ends by loading `outOK` from cell `5`: `sConjCode` ends with
`sUMBranch`, `sLinBranch = sLinSetup; supLinCode; sOut`, `sOut = [.imm rA18 5,
.load outOK rA18]` (and `sLinSetup` stores into cell `5`).  Cell `5` is thus a
`(S)`-chain scratch cell; the primitivity stage runs after it, reads only
`gBase`, register `1` and `outOK`, and writes only `[gBase + L, gBase + 2L)`,
so the clobbering is harmless only because it is last.

The separations: `hG6 : 6 <= gBase` is the one separation the final order
needs, because the `(S)` footprint is `{1, 5}` (q35) and the genome copy read
by primitivity sits at `[gBase, gBase + L)`; `sBranch_GMem` is applied with
exactly `hG6` and `gBase + L < 2^w` (from `hbin.hGw`).  `gBase + 2L <= SB`
would be needed only if the failure array had to avoid the `SB + k` cells,
i.e. in the packet's suggested order (primitivity before `(U')`/`(S)`): then
it must also avoid the count table, the accumulators, the read region and
cell `5`.  Running it last removes all of those, which is exactly the reason
recorded in note §1.5.  The note's claim that the packet order would need
`gBase + 2L <= SB` and `6 <= gBase + L` is therefore accurate as a statement
about that order, and `hG6` is the only new layout hypothesis.

### 4. Transfers and register preservation

Register facts used: `uCode` preserves registers `0` and `1`
(`uCode_preserves_zero_one`); `vumCode` preserves register `1`
(`vumCode_preserves_one`); `gateCode` preserves `0`, `1`, `2`
(`gateCode_preserves`); the restore writes only `0`, `2`, `17` (plus the
address scratch `rLdTmp = 30`) and preserves `1`; `bumpU` writes registers
`28, 29, 31, 2, 17` and the cell `1`; `primSetup` writes register `2`; and
`Runs.get_frame` certifies that `1` is not in `codeDests sBranchCode`, so
the read length survives the `(S)` chain.

In `uThenS_runs`, `uSetup` writes `rOne`, `rSumBase`, `rSqBase` (registers
`10, 15, 16`) and preserves `0`, `1`; after `uCode`, `hmem : t1.mem =
st.mem` and registers `0`, `1` are unchanged, so `GuardIn20.of_mem_eq`,
`GuardIn.of_mem_eq` and `SupIn.of_mem_eq` transfer the three bundles, each
memory field being transported along `hmem` (`memVal_def` plus the
equation).  On the `(U')` success path the statement certifies the three
primitivity inputs: register `1 = L`, `memVal (SB + 1) = gBase` (via
`sBranch_memVal_of_six`, using `SB + 1 >= 6`) and `GMem gBase g` (via
`sBranch_GMem`).  In `vThen_runs` the same restore is run after `vumCode`
(which may clobber `0`, `2`, `17`), and the bundles are transferred again at
the restored state with `hN`, `hL` from `restore_spec` and
`restore_preserves_one`.

### 5. Width and overflow

Every address used by the q36 programs is at most `SB + 7 = 2 ^ 100 + 7`
(`uSetup`, `vumSetup`; `SB + 0`, `SB + 1`, `SB + 3`, `SB + 4`, `SB + 5` are
smaller), and `SB + 7 < 2 ^ 128 <= 2 ^ width n L` by `SB_add_lt_width`; the
bundle's largest scratch address is `SB + 16 = 2 ^ 100 + 16 < 2 ^ 128` (q35).

The largest value the q36 code computes is `u + 34` (stored into cell `1`
and register `2` by `bumpU`, and used by `gateSmall L (u + 34) n`); it is
bounded exactly by the hypothesis `hUw : u + 34 < 2 ^ width n L`, which is
also what `bin_add_val` needs for the addition.  `u + 2` (`vumSetup`) and
`u + 33` (`sUMRestore`'s subtraction) are smaller.  Everything else is
bounded by a bundle or endpoint hypothesis rather than by arithmetic in this
module: `cb + 4` (`hCb4`), `nL + 12` (`hAccW`), `gBase + 2L` (`hGw`),
`rb + nL + L` (`hRbW`), `gb + L` (`hGbW`), `qbase + 9 GQ u` (`hQw`),
`bndBase + 2 GB L` (`hBndW`), and `B2 = 2 * 56 ^ (L-1) < 2 ^ 94 < 2 ^ 128`
(`b2_lt_width`, from the `GateFacts` of the gate).  No overflow is assumed
away.

### 6. Hypotheses

New evidence: [verify_506_guard_q36_review_instance.lean](verify_506_guard_q36_review_instance.lean)
kernel-checks an inhabitant of `primTail_runs` at `n = 1`, `L = 2`,
`gBase = 6`, `b = false`, with `g` constantly `0` and the state having
register `1 = 2` and cell `SB + 1 = 6` (all else zero): it proves `hLr`,
`hGBase`, `hGw`, `hGmem` and `hOut`, applies the endpoint, and records the
exact four-step run of the failure leaf, so the `64 nL + 80` bound is real
but slack.  Nothing evaluates a large `Finset` cardinality or `List.ofFn`.

The full bundle of `smallCode_runs` is not claimed to be inhabited: the
`GuardIn20` bundle is still uninhabited (q36 §0 item (2), NOT DONE), and
this review does not change that.  On hypothesis strength: `hin :
GuardIn` is redundant, being `hbin.toGuardIn`; `hsup : SupIn` is necessary
as the bundle stands (R1); `hCb1 : 1 < cb` is genuinely needed (`hCb4`
allows `cb = 0` or `1`), `hG6 : 6 <= gBase` is not provided by the bundle
(which gives only `gBase + 2L < 2^w`), and `hUw` bounds the one value the
bundle does not bound.

### 7. Build and axioms

`lake build --wfail AssemblyP1.Noisy5BLGuardRAM29` (9400 jobs) and `lake
build --wfail AssemblyP1` (10080 jobs) both exit 0 with no warnings.  All ten
registered endpoints print `depends on axioms: [propext, Classical.choice,
Quot.sound]` (a subset of the allowed three), and `RAM29` contains no
`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
`implemented_by`, `opaque` or `extern`.  `paper/test-proof-links.py` passes
(12 tests) and `scripts/check-headlines.py` passes (133 headline statements,
52 `MainResults` signatures).

### 8. Note, gap map and verifier

The E43 entry keeps `LABEL: OPEN`, its q36 `NOTE` and `STATUS` lines say
that the small-`L` branch is assembled but that an inhabited `GuardIn20`
layout and the derived tables are not done, and E43 stays OPEN; q36 §0 marks
goals (2), (3), (4) NOT DONE and the note claims no milestone completion.
The entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and `STATUS` line;
this review replaced the q35 `AUDIT`/`AUDIT-STATUS` with the q36 ones.

The verifier parses rather than matches substrings: `signature()` extracts
the binders and type of each declaration (cut at the first top-level `:=`),
`definition()` extracts each program body, and both are compared whole after
whitespace normalisation; the only substring tests are the redundant
`h17`/`h18`/`hG6` presence checks.  It runs 222 checks and rejects its 15
mutations; 16 further single-edit mutations (program: `smallCode` without
`(V)`, swapped `uSPrim` order, `primTail` branching on `gOK`, `vThen` on
`uOK`, restore reading `SB + 2`; statement: `uSPrim` cost off by one, an
extra conjunct, weakened `hn`, widened `hUw`, replaced `hAccW`, strengthened
conclusion, renamed `h17`; registration: renamed, duplicated; import
redirected; an appended `axiom`) were all rejected as well
([verify_506_guard_q36_audit.py](verify_506_guard_q36_audit.py)).  It checks no
proof term; those are checked by the build.

### 9. Failed-approach record

(a) "Running primitivity before `(U')`/`(S)` as the packet suggested": the
note says the failure array would then need separation from every region
the later stages read, not only `{1, 5}` and the `(U')` scratch cells, and
that running it last leaves only `6 <= gBase`.  That matches the sources
(`sConjCode` reads the read region, the count table, the accumulators, cell
`5` and the `SB + k` cells; `sOut` loads from cell `5`).  It is a design
trade-off, not an impossibility, and the note does not claim that the other
order cannot be done - only that it needs more hypotheses.  (b) Passing the
memory predicates at the `(U')` output state directly to `sBranch_runsW`:
the predicates are `memVal` facts, and `uCode` preserves memory, so each is
transported along the memory equation; the code does exactly that
(`rw [hmem]` at each field).  (c) `Runs.get_frame` yields a `Fin` equality,
and the value form indeed goes through `congrArg Fin.val`.  None of the
three hides a reachable goal as unreachable.

## Checks run

```
LEAN_NUM_THREADS=1 lake build --wfail AssemblyP1.Noisy5BLGuardRAM29  # 9400 jobs, exit 0
LEAN_NUM_THREADS=1 lake build --wfail AssemblyP1                     # 10080 jobs, exit 0
LEAN_NUM_THREADS=1 lake env lean docs/research/verify_506_guard_q36_review_instance.lean  # exit 0
python3 docs/research/verify_506_guard_q36.py        # OK (222 checks, 15 mutations rejected)
python3 docs/research/verify_506_guard_q36_audit.py  # OK: 16/16 external mutations rejected
python3 docs/research/verify_506_m2_gap_map.py       # OK
python3 scripts/check-research-docs.py               # pass
python3 paper/test-proof-links.py                    # 12 tests, OK
python3 scripts/check-headlines.py                   # 133 statements, 52 MainResults
git merge-tree --write-tree origin/optimal-noisy HEAD # clean tree, exit 0
```

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (both documentation); all nine packet items pass after the repairs; the restore loads registers `0`, `2`, `17` from the cells `0`, `1`, `SB + 0`, the `(S)` chain's final load is from cell `5`, and primitivity runs last, so its failure array disturbs nothing and needs only `6 <= gBase` (the `(S)` footprint `{1, 5}` must not touch the genome copy); the named costs sum to `200600 * (nL + 1)`, which is `O(nL)`, and every intermediate fits the word, the largest being `u + 34 < 2 ^ width n L`; `lake build --wfail` is clean for `RAM29` and for `AssemblyP1`, the ten endpoints report only subsets of `[propext, Classical.choice, Quot.sound]`, and the q36 verifier rejects 16 external mutations; the q36 note overstates that `GuardIn20` implies `SupIn` (it does not: the endpoints take `SupIn` separately), the full `GuardIn20` bundle is still uninhabited, and E43 stays OPEN.

# Independent review of q40: the small-`L` branch and E43 at `SBw n L` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R2** (one verifier repair and one
documentation repair; no Lean statement change).  Session 50, 2026-12-19,
reviewer branch `research/506-s50-leanq40chk-20261219`, based on
`origin/research/506-s50-leanq40-20261219` (tip `d4442714`) after merging
`origin/optimal-noisy` (`607e7c59`).  Exactly `epsilon = 1/20`; no other
noise rate is considered.  No milestone completion, `(GUARD)`, Theorem SG/SP
or general lower bound is claimed, and E43 stays OPEN.

Reviewed: `AssemblyP1/Noisy5BLGuardRAM34.lean`, the new `#print axioms`
registrations in `AssemblyP1.lean`, `docs/research/lean-506-guard-q40-506.md`,
`docs/research/verify_506_guard_q40.py` and the E43 entry of
`docs/research/m2-gap-map-506.md`.  q39 and earlier stages are treated as
reviewed and merged; they are re-checked only where q40 depends on them.

## Verdicts

| Item | Verdict |
|---|---|
| 1. Ported small-`L` stages and `e43_runsW` over the inhabited bundle | **PASS** |
| 2. `Noisy5BLGuardRAM34` and the registrations | **PASS** |
| 3. Hypotheses and non-vacuity | **PASS** |
| 4. Width and overflow | **PASS** |
| 5. Build and axioms | **PASS** |
| 6. Note, gap map and verifier | **PASS with repairs** R1-R2 |
| 7. Failed-approach record | **PASS** |

## 1. The ported small-`L` chain (PASS)

The eight stages of the packet are `restore_spec`, `restore_sBranch_runs`,
`primTail_runs`, `uThenS_runs`, `uSPrim_runs`, `vThen_runs`, `gThen_runs` and
`smallCode_runs` of `Noisy5BLGuardRAM29`; `restore_runs` and
`restore_preserves_one` are ported as well, and the fixed proofs are the q36
proofs of `Noisy5BLGuardRAM29` replayed at `SBw`.

**Genuine `Runs`, no hidden oracle and no cost-free step.**
`CleanRAMMachine.Runs` (`AssemblyP1/CleanRAMMachine.lean`) has seven
constructors: `skip` 1, `prim` 1, `seq` `1+j+k`, branch `yes`/`no` `1+k`,
loop `done` 1 and `more` `1+j+k`.  Every primitive instruction and every
control dispatch is charged, `runs_pos` proves `0 < k` for every derivation,
and `Code` has no oracle, assume or callback constructor (only `skip`,
`prim`, `seq`, `branch`, `loop`).  Each new theorem is derived only from
these constructors and from earlier stage theorems; the only use of
`Runs.det` (uniqueness of the final state for a fixed code and start state,
`Noisy5BLGuardRAM20`) is to identify the restore run with the run already
inside the composed proof, never to elide a step:

| Endpoint | Decomposition in the proof | Bound |
|---|---|---|
| `restore_runsW` | `block` of `ldList restoreLdW` = 6 instructions | `2*6+1 = 13` |
| `restore_sBranch_runsW` | `1 + 13 + K_S`, `K_S ≤ 200000 (nL+1)` | `200000 (nL+1) + 14` |
| `primTail_runsW` | non-zero: `1 + (1+5+(1+K_prim+(1+3)))`, `K_prim ≤ 64nL+64`; zero: `1+3` | `64 nL + 80` |
| `uThenS_runsW` | `1+7+(1+111+(1+K_S))` | `200000 (nL+1) + 200` |
| `uSPrim_runsW` | `1 + uThenS + primTail` | `200300 (nL+1)` |
| `vThen_runsW` | `1+21+(1+525+(1+(1+13+K_uSPrim)))` | `200500 (nL+1)` |
| `gThen_runsW` | `1+5+(1+K_gate+(1+K_vThen))`, `K_gate = 10 clog2 L + 49 ≤ 10nL+49` | `200600 (nL+1)` |
| `smallCode_runsW` | `= gThen_runsW` | `200600 (nL+1)` |
| `e43_runsW` | `1+5+(1+K)`, `K ≤ max 200600 800000 * (nL+1)` | `800008 (nL+1)` |

The step counts of the sub-programs are the reviewed q39 ones (`uCode` 111,
`vumCode` 525, `sBranch_runsW ≤ 200000 (nL+1)`, `bigCode_runsW ≤
800000 (nL+1)`).  The slack is real but small: e.g. `uSPrim_runsW` has
`200300 (nL+1) - (200000 (nL+1) + 64nL + 281) = 236 nL + 19 ≥ 0` for
`nL ≥ 2`; the constant `C = 800008` is dominated by the large branch
`800000 (nL+1)` plus `7` steps of test, dispatch and sequencing, so
`800007` would also suffice and `800008` is a valid explicit constant, not
a tight one.  No step is skipped and no cost is assumed.

**Output exactly `psiOK`.**  `e43_runsW`'s conclusion is literally the
fixed-`SB` one,
`regVal t outOK = (if psiOK hn hL0 hL2 u g rr then 1 else 0)`, with the
same `hF`-free arguments; `smallCode_runsW` converts the conjunction of
`gThen_runsW` into `psiOK` through `psiOK_small_iff` under `L ≤ 17`, and
`bigCode_runsW` outputs `psiOK` directly under `18 ≤ L`.  `outOK` is
`rOK` (`Noisy5BLGuardRAM19`).

**Faithful port.**  Comparing every W signature with its fixed analogue
(`SBw n L` renamed to `SB`, `hLa` and the subsumed `hin : GuardIn` removed)
gives textual equality for `restore_spec`, `restore_sBranch_runs`,
`primTail_runs`, `uThenS_runs`, `uSPrim_runs`, `vThen_runs`, `gThen_runs`,
`smallCode_runs` and `e43_runs` modulo the code names (`restoreCode` versus
`restoreCodeW n L`, ...).  No hypothesis is added beyond `hLa` and the
`GuardInW`/`GuardIn20W` bundle renaming, and no conclusion is weakened.

**Old fixed-`SB` statements untouched.**  `git diff --stat e1d90527
d4442714` touches only `AssemblyP1.lean` (+22 lines), the new
`Noisy5BLGuardRAM34.lean`, the q40 note, the q40 verifier and the E43 entry;
`Noisy5BLGuardRAM28/29/31` are byte-identical.  The wrappers
`smallCode_runs_fixed` and `e43_runs_fixed` restate the old theorems with
their exact hypotheses.

## 2. The module and the registrations (PASS)

`Noisy5BLGuardRAM34.lean` is 781 lines with 20 theorems and 9 definitions.
All 18 endpoints named in the q40 note §0 are registered in
`AssemblyP1.lean` as `#print axioms` lines, and `smallCodeW`/`e43CodeW` as
`#print` lines; the ordered list is exactly the note's list.  The two
unregistered theorems are helpers (`restoreLdW_length`, a `rfl` length
fact, and `sBranchW_mem_addr`, used only to prove `sBranchW_GMem`).  This
matches the repository convention, where only endpoints and selected code
values are registered (`Noisy5BLGuardRAM30`: 81 theorems, 6 registered;
`Noisy5BLGuardRAM33`: 34 and 19; `Noisy5BLGuardRAM28`: 27 and 19), so no
endpoint is missing.

The statements are the intended ones: each is the fixed-`SB` statement with
the width-dependent addresses (Section 1), and `e43_runsW_at` is the
concrete corollary at `guardState` with `GateFacts`, `2 ≤ L`, `L ≤ 17`,
`3 ≤ u`, `6 ≤ u` and the strong gate, exactly as the note says.  The
`L ≤ 17` restriction is only `b2_lt_width` for `B2 = 2 * 56^(L-1)`; the
bundle theorem `e43_runsW` has no such restriction.

## 3. Hypotheses and non-vacuity (PASS)

* `hLa : LayoutW n L u` is a separate bundle, not derivable from
  `GuardIn20W`; it is inhabited for every admissible `n, L` by
  `layoutW_facts` from `GateFacts n L u` and `2 ≤ L`.  It is used for the
  `SBw n L + k` address fits (`SBw_add_lt_width`) and for
  `u + 34 ≤ SBw < 2^width` at the inhabitant (`hPP`, `hPw2W`).
* The bundle hypotheses (`GuardIn20W`, `SupIn`) are exactly the q39 fields
  at `SBw`; `GuardIn20W` extends `GuardInW`, which is field-for-field the
  fixed `GuardIn`, so `e43_runsW` needs no separate `hin : GuardIn` while
  `e43_runs` did.
* The explicit gates are `gate L u n = true` and
  `gateSmall L (u + 34) n = true`; the small gate is the weaker one and is
  also derived from the strong gate by `gateSmall_at_u34_of_gate` where
  needed.  The fixed statements take the same two gates.
* `1 < cb` is used by the `(S)` branch (the count-table addresses
  `cb + a`, `a < 4`, must avoid the exponent cell `1` written by the bump);
  `6 ≤ gBase` by
  `sBranchW_GMem` (the genome copy must avoid the written cells `1` and
  `5`); `u + 34 < 2^width n L` by the bump and the small gate address.
  Each is a hypothesis of the fixed analogue, and none is vacuous: at the
  inhabitant `cb = cbW = 17`, `gBase = gBaseW n L u ≥ 16` and
  `u + 34 ≤ SBw n L < 2^width`.

The hypotheses are therefore not stronger than the fixed versions plus the
genuinely necessary width-dependent layout.  Two harmless redundancies:
`e43_runsW_at`'s `hu3 : 3 ≤ u` follows from `hu6 : 6 ≤ u`, and
`primTail_runsW`'s implicit `u` is unconstrained except through
`hLa`; both are inherited from the underlying interfaces and are not
defects.

**Kernel-checked instance.**
`docs/research/verify_506_guard_q40_review_instance.lean` takes
`n0 = 2*10^8`, `L0 = 2`, `u0 = 6` and proves `gate L0 u0 n0 = true` by
`decide`, `GateFacts n0 L0 u0` (`GateFacts.of_gate`), `LayoutW n0 L0 u0`
(`layoutW_facts`), `width n0 L0 = 576` by `decide`, the genome-top word bound
`gbW n0 L0 u0 + L0 ≤ 2^width n0 L0` from `LayoutW.hGbW`, its exact value
`4722366482870445214385` by `decide`, and applies the endpoint:
`e43_runsW_at_applies : ∃ t K, Runs (e43CodeW n0 L0) (guardState ...) t K ∧
K ≤ 800008 * (n0 * L0 + 1) ∧ regVal t outOK = ...`.  It is checked with
`lake env lean` (exit 0, about 15 s).  `n` cannot be small: the gate forces
`n ≥ 10^7 * 2 * 10 = 2*10^8` at `L = 2`, `u = 6`.  No large `Finset` card
and no `List.ofFn` is evaluated by the kernel; the only `decide`s are the
gate arithmetic, the small bounds on `L0`/`u0` and `0 < L0`, the width
numeral and the numeral identity.

`e43_runsW_at` itself applies `e43_runsW` at `guardState` with
`GuardIn20W` from `guardIn20W_at`, `SupIn` from `supIn_at` (the two
components of `exists_guardIn20W_small`), and `B2 = 2 * 56^(L-1) <
2^width` from `b2_lt_width`.

## 4. Width and overflow (PASS)

The width is `width n L = 16 * W n L`; every address is a `Word`, i.e. must
be `< 2 ^ width n L`, while register indices are `Fin 32` and need no width
argument.  The width obligations in `Noisy5BLGuardRAM34` are:

| Value | Bound | Source |
|---|---|---|
| `1`, `5` | `< 2^width` | `one_five_lt_width` |
| `SBw n L + k`, `k ≤ 16` | `< 2^width` | `SBw_add_lt_width` (`hSB`, `hbndW`) |
| `u + 34` | `< 2^width` | `hUw`; at the inhabitant `≤ SBw` (`hPP`, `hPw2W`) |
| `gBase + L` / `gBase + 2L` | `< 2^width` | `hGw` |
| `cb + 4` | `≤ 2^width` | `hCb4` (`cb = 17` at the inhabitant) |
| `n * L + 12` | `< 2^width` | `hAccW` |
| `rb + n * L + L` | `< 2^width` | `hRbW` |
| `gb + L` | `≤ 2^width` | `hGbW` |

At the concrete layout the largest of these expressions is the common
genome/read-region top `gbW n L u + L = rbW n L u + n * L + L` (because
`rbW + nL = gbW`, `qBaseW + 9 GQ u = gBaseW < rbW`, `gBaseW + L ≤ SBw <
rbW` and `nL + 12 ≤ SBw`); its bound is `2 ^ width n L`
(`LayoutW.hGbW`, and `hRbW` gives the same value strictly).  At the
instance this is `4722366482870445214385 < 2^576`, kernel-checked.  Under
an arbitrary bundle the order of the regions is not fixed, but each is
separately bounded.

Among the addresses `Noisy5BLGuardRAM34` itself proves in range, the
largest at the concrete layout is `SBw n L + 1` (the cell `primSetupW`
reads `gBase` from, and where `sBranchW_memVal_of_six` is applied), bounded
by `SBw_add_lt_width`; the bump value satisfies `u + 34 ≤ Pw + Pw ≤
Pw^2 = SBw` at the inhabitant, and the primitivity stage reads the genome
copy up to `gBase + 2L - 1` through `hGw`.  At the instance
`SBw + 1 = 2^72 + 1` and `gBaseW + L = 400000567`, both far below
`2^576`.  No proof unfolds `Pw = 2^W`: the fits go through
`SBw_add_lt_width`, `lt_pow_width` and the bundle fields.

## 5. Build and axioms (PASS)

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM34`: clean.
* `lake build --wfail AssemblyP1`: clean (`Build completed successfully`,
  10085 jobs), so the registrations elaborate in the library root.
* `#print axioms` of all 18 new registered endpoints reports only
  `[propext, Classical.choice, Quot.sound]` (the two `#print`s are
  definitions).  No endpoint reports `sorryAx` or any other axiom.
* No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in the module (the verifier checks
  the tokens, and the q40 diff adds no axiom).
* `python3 paper/test-proof-links.py`: OK (12 tests).
  `python3 scripts/check-headlines.py`: passes (133 explicit theorem
  statements, 52 MainResults signatures).  `python3
  scripts/check-research-docs.py`: passes.
* Environment note: in the shared container (five agents, 15 GB cgroup, no
  swap) four first attempts were OOM-killed: three `lake build
  AssemblyP1.Noisy5BLGuardRAM34` runs before the chain was built, and one
  `Noisy5BLGuardRAM33` rebuild.  Every retry succeeded, and the final
  builds above finished in the foreground.  This is an environment event,
  not a source failure.

## 6. Note, gap map and verifier (PASS with repairs R1-R2)

* The verifier parses the sources (comments stripped, whitespace
  normalised) and compares whole normalised strings for the 9 definitions,
  the costs and output tails of 9 endpoints, the whole statements and the
  registration list; the only membership (rather than equality) tests are
  the import line and the note citation, which are citation checks, not
  statement checks.  It checks no proof term; those are checked by the
  build.
* **Non-vacuity tested independently.**  14 further mutations were tried
  beyond the 13 built-in ones.  Before the repair, 5 of them were
  *accepted*: `e43_runsW_at` with `h17` removed, `e43_runsW_at` with an
  extra hypothesis, `sBranchW_memVal_of_six` with `6 ≤ a` weakened to
  `5 ≤ a`, `sBranchCodeW_writesOnly` with `{1, 5}` changed to `{1, 6}`, and
  `restore_sBranch_runsW` with `u + 34 < 2^width` weakened to `≤`.  The
  other 9 (a dropped `GMem` conjunct, `restore_specW`'s `hCb`, a swapped
  `uSPrimCodeW`, a changed `primTailCodeW`, a reordered and an extra
  registration, an `e43_runsW` output tail, the E43 `NOTE` section and the
  note's `Ledger` heading) were rejected.
* **R1 (verifier `verify_506_guard_q40.py`).**  Only `restore_runsW`,
  `restore_preserves_oneW`, `restore_specW` and `e43_runsW` were pinned
  whole-statement, so statement-level changes of the other 16 theorems
  passed.  The repair pins every theorem of the module whole-statement and
  every definition, adds completeness checks (the set of declared
  theorems must equal the pinned set, likewise for definitions) and five
  statement-level mutations to the built-in suite.  The verifier now
  prints `OK: 917 checks, 18 mutations rejected` (before: `OK: 532 checks,
  13 mutations rejected`), and all 14 reviewer mutations are rejected.
* **R2 (note `lean-506-guard-q40-506.md` §5).**  The coverage sentence
  named only `restore_specW` and `e43_runsW` as whole-statement compared;
  it now states the repaired coverage (every theorem and definition, with
  the completeness check), and the mutation-suite sentence includes the
  statement-level mutations.
* Gap map: the E43 entry keeps exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE`
  and `STATUS` line; `AUDIT` cites this review's §Overall, `AUDIT-STATUS`
  is its Overall quote, `NOTE` cites the q40 note §4 and `STATUS` is that
  note's §4 quote.  `python3 docs/research/verify_506_m2_gap_map.py` prints
  OK, and `python3 docs/research/verify_506_guard_q40.py` prints OK.
* Nothing is claimed beyond what is proved: E43 keeps `LABEL: OPEN`, the
  note's Result table marks item (2) (the derived tables inside the guard)
  NOT DONE, and neither the note nor the entry claims milestone completion,
  `(GUARD)`, Theorem SG/SP or a general lower bound.

## 7. Failed-approach record (PASS)

* (a) Reusing only `Noisy5BLGuardRAM33`'s imports for the `(S)` footprint:
  the transitive import closure of `Noisy5BLGuardRAM33` (477 modules) does
  not contain `Noisy5BLGuardRAM28`, and `writesOnly`/`CodeWritesOnly` are
  defined in `Noisy5BLGuardRAM28`; `Noisy5BLGuardRAM34` imports it
  explicitly.  Accurate.
* (b) `by decide` for
  `writesOnly {1, 5} (sBranchCodeW n L) = true`: with free `n L` it fails
  with "Expected type must not contain free variables", and the proof uses
  `of_decide_eq_true rfl` (kernel reduction of the syntactic code tree).
  Reproduced.  Accurate.
* (c) `decide` for `(ldList (restoreLdW n L)).all memSafe = true` and for
  `1 ∉ codeDests (sBranchCodeW n L)`: both fail with the same free-variable
  message, and `of_decide_eq_true rfl` is used instead.  Reproduced.
  Accurate.
* (d) A first single-threaded rebuild of `Noisy5BLGuardRAM33` was
  SIGKILLed under memory pressure and succeeded on retry: observed again in
  this review (the retry took 66 s).  Accurate.

## Repairs

* **R1** (verifier `verify_506_guard_q40.py`): every theorem of
  `Noisy5BLGuardRAM34` is now compared whole-statement and every definition
  pinned, with completeness checks and five statement-level mutations; the
  print is `OK: 917 checks, 18 mutations rejected`.
* **R2** (note `lean-506-guard-q40-506.md` §5): the verifier-coverage and
  mutation-suite sentences are corrected to the repaired coverage.

No Lean statement was found wrong; nothing was narrowed in the module.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (R1 the q40 verifier now pins every theorem of Noisy5BLGuardRAM34 whole-statement with a completeness check; R2 the note's verifier-coverage sentence is corrected).

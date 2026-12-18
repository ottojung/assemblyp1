# Independent review of the q31 `L`-conditional guard fragment
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

Reviewed packet: the q31 part of `research/506-s50-leanq31-20261218`
(tip `16c2643d`), i.e. `AssemblyP1/Noisy5BLGuardRAM22.lean`, its seven new
`#print axioms` registrations in `AssemblyP1.lean`,
[lean-506-guard-q31-506.md](lean-506-guard-q31-506.md),
[verify_506_guard_q31.py](verify_506_guard_q31.py) and the E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md).  q30 and earlier stages are not
re-reviewed; they are used only where q31 calls them (`sConj_runs` from
q28, `bndGuard_runs`/`allOK` from q30, `GuardIn`/`GuardIn20`/`SupIn` from
q19/q20).

This review was done on branch `research/506-s50-leanq31chk-20261218`,
based on the q31 branch after merging `origin/optimal-noisy`.  Method:
read the module, the note, the verifier and the cited predecessors;
rebuild with `lake build --wfail` (the module and `AssemblyP1`);
re-run the q31 verifier, the gap-map verifier and the documentation
checks; run an independent mutation probe of the verifier (37 cases);
kernel-check a new instance file
([verify_506_guard_q31_review_instance.lean](verify_506_guard_q31_review_instance.lean))
for the hypotheses of `bumpU_spec`/`bumpU_runs` and the `L <= 17` test;
and `#print axioms` every new theorem of the module (not only the seven
registered endpoints).

## Verdict

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R5 (documentation and verifier only; no Lean statement changes); all ten packet items pass after the repairs; the strong gate at `u + 34` is a real extra hypothesis (for `10^6 L (u + 35 + ceilLog2 L) <= n < 10^7 L (u + 37 + ceilLog2 L)` the weak gate holds while the strong one fails, and this regime is in E43's scope), so the output is not yet `psiOK`; the count table, letter accumulators, (Q) table and derived scratch constants remain prepared inputs, `GuardIn20` is unsatisfiable for `L > 2^95` with the fixed `SB = 2^100` (so the endpoints taking it are vacuous there) and its layout is not otherwise constructed; E43 stays OPEN.

| Item | Subject | Verdict |
|---|---|---|
| 1 | `bumpU_runs`, `bumpU_spec` | **PASS** (one redundant hypothesis noted, §1) |
| 2 | `sBranch_runs` | **PASS** |
| 3 | `GuardIn20.of_mem_eq`, `SupIn.of_mem_eq`, `testL17_val` | **PASS** |
| 4 | `lGuard_runs` | **PASS** (cost slack and a redundant hypothesis noted, §4) |
| 5 | The strong gate hypothesis | **PASS** (genuine extra hypothesis, real excluded regime, documented) |
| 6 | `exists_bndBase`, `GuardIn20.not_of_SB_lt` | **PASS with repairs** (R1, R4, R5) |
| 7 | Width and overflow | **PASS** |
| 8 | Hypotheses of the new endpoints | **PASS** (instance kernel-checked; non-vacuity of the `GuardIn20` endpoints remains open as documented) |
| 9 | Build and axioms | **PASS** |
| 10 | Notes, gap map and verifier | **PASS with repairs** (R1-R5) |

Repairs, all documentation or verifier:

* **R1** [verify_506_guard_q31.py](verify_506_guard_q31.py): the two
  obstruction lemmas `exists_bndBase` and `GuardIn20.not_of_SB_lt` - the
  only kernel-checked support of the note's §6 vacuity claim - were not
  pinned at all.  Added their full declarations to `EXPECTED` and three
  mutations (table bound, conclusion, hypothesis).
* **R2** [verify_506_guard_q31.py](verify_506_guard_q31.py): the mutation
  labelled "statement lGuard gate" actually replaced the first occurrence
  of `(hgate34 : gate L (u + 34) n = true)`, which is in `sBranch_runs`,
  not in `lGuard_runs`.  Renamed it to "statement sBranch gate34" and
  added a genuine `lGuard_runs` mutation using the unique context
  `(hgate : gate L u n = true) (hgate34 : ...)`.
* **R3** [verify_506_guard_q31.py](verify_506_guard_q31.py): the statement
  checks normalise whitespace, but the mutation harness required the
  mutation text byte-exactly.  A whitespace-only reflow of a declaration
  therefore made the verifier fail with "mutation does not apply" (the
  conservative direction, but inconsistent with the normalisation claim).
  Mutation application now falls back to a whitespace-insensitive match;
  the reflowed source is accepted and its mutations are still rejected.
* **R4** [lean-506-guard-q31-506.md](lean-506-guard-q31-506.md): §3 said
  the cost tree evaluates "the exact `Runs` cost from the stage bounds"
  although the stage figures are upper bounds; reworded to "the cost
  bound of the `Runs` tree".  §6 attributed the "exactly when" to
  `exists_bndBase` alone; reworded so that `exists_bndBase` gives one
  direction and `GuardIn20.not_of_SB_lt` the other.
* **R5** [m2-gap-map-506.md](m2-gap-map-506.md) E43: replaced the q30
  `AUDIT`/`AUDIT-STATUS` pair by this review's, recording the strong-gate
  regime, the `SB`-vacuity obstruction, the prepared inputs and that E43
  stays OPEN.  The q31 `NOTE`/`STATUS` pair is unchanged.

No Lean statement or proof needed narrowing: every claim of the q31 note
that I checked is true as stated, and the module has no wrong statement.
The observations in §1, §4, §7 and §8 are not defects.

## 1. `bumpU_runs` / `bumpU_spec` - PASS

`bumpU` is eight instructions; `block_runs` gives `2 * 8 + 1 = 17`, and
`bumpU_runs` states exactly `Runs (block bumpU) st (execBlock bumpU st) 17`.

`bumpU_spec` gives, under `hU : memVal st 1 = u`,
`hUw : u + 34 < 2 ^ width n L`, `hCb : memVal st (SB + 0) = cb` and
`hCbW : cb < 2 ^ width n L`:

* `memVal (execBlock bumpU st) 1 = u + 34` and
  `regVal (execBlock bumpU st) 2 = u + 34`.  The proof loads cell `1`
  (`load_memVal`, using `hUw` for the add), adds `34` (`bin_add_val`),
  stores at address `1` (`memVal_store_same`) and moves the value into
  register `2` (`mov_val`).  So both the exponent cell and the exponent
  register really become `u + 34`.
* `regVal (execBlock bumpU st) 17 = cb`.  The program is
  `.imm rSetB (SB + 0)` then `.load 17 rSetB`: the immediate is the fixed
  address `SB + 0`, independent of `u`, and register `17` receives the
  value `cb` *from memory* (`load_memVal` with `hCbW`).  It is not an
  immediate depending on `u`.
* `regVal (execBlock bumpU st) 1 = regVal st 1` and the same for register
  `0`: `bumpU` writes only registers `28, 29, 31, 2, 17`.
* `∀ β, β < 2 ^ width n L → β ≠ 1 → memVal (execBlock bumpU st) β = memVal st β`:
  the only memory write is the store to address `1`.

Every cell a later stage reads is outside `β = 1` and below the width: the
read region starts at `rb >= 8` and ends below `rb + n L + L < 2^width`,
the genome at `gb >= 8`, the accumulators at `n L + 4 >= 6` (with
`n L + 12 < 2^width`), the count table at `cb + a` with `a < 4` and
`cb + 4 <= 2^width` and `1 < cb`, and the high scratch `SB + k` with
`SB + k < 2^128 <= 2^width`.  `sBranch_runs` discharges each side condition
exactly this way (`hframe` is applied at `rb + iL + j`, `gb + j`, `0,2,3,4`,
`cb + a`, `n L + 4 + a`, `n L + 8 + a`).

Observation (not a repair): `hCbW` is derivable from the state
(`memVal_lt st (SB + 0)` and `hCb`), so the theorem is stated with one
redundant hypothesis.  `hUw` is *not* derivable (`u < 2^width` does not
give `u + 34 < 2^width`), so it is genuinely needed.

## 2. `sBranch_runs` - PASS

`sBranchCode = (block bumpU).seq sConjCode`, and the proof is
`Runs.seq hrun0 hrunS` where `hrun0` is `bumpU_runs` and `hrunS` is the q28
`sConj_runs` instantiated at `u + 34` (`hin34` is `SupIn` after the bump,
`hV2` is register `2 = u + 34`, `h17r` is register `17 = cb`,
`hN1.trans hNr` is register `0 = n`).  It is a genuine `Runs` derivation:
every constructor is `Runs.seq`/`Runs.prim`/branch/loop from the model,
`sConjCode` is an ordinary `Code` built from `block` and `.seq`/`.branch`,
and `#print axioms sBranch_runs` reports only
`[propext, Classical.choice, Quot.sound]`, so there is no hidden oracle or
axiom.

Cost: the final cost is `1 + 17 + K` with `K <= L * (974 n + 7222) + 669`
from `sConj_runs`.  The claim `1 + 17 + K <= 200000 * (n L + 1)` is
recomputed with `h17 : L <= 17` and `n <= n L`:
`L (974 n + 7222) + 687 <= 17 (974 n + 7222) + 687 = 16558 n + 123461`,
and `200000 (n L + 1) >= 400000 n + 200000` for `n >= 1`, `L >= 2`.  The
verifier re-evaluates the same cost tree for `1 <= n <= 32`,
`2 <= L <= 64`; the Lean proof is for all `n, L`.  No cost-free step: the
`Runs.seq` charges `1`, and the branch/block costs are the model's.

## 3. `GuardIn20.of_mem_eq`, `SupIn.of_mem_eq`, `testL17_val` - PASS

* `GuardIn20.of_mem_eq`: the bundle constructor has 26 arguments -
  `toGuardIn` plus 25 fields.  The base is `GuardIn.of_mem_eq` with
  `hN : regVal t 0 = n`, `hL : regVal t 1 = L`; the 12 memory fields
  (`hMem0` ... `hOnev`) are transported by `t.mem = st.mem` (through
  `memVal_def`), and the 13 arithmetic/disjointness fields (`hBndDisjR`
  ... `hGBaseOut`) do not mention the state, so they are carried directly.
  The count of transferred fields matches the structure exactly (the
  kernel accepts the term; `#print axioms` shows no new axiom).
* `SupIn.of_mem_eq`: `hL` is composed
  (`regVal t 1 = regVal st 1` with `regVal st 1 = L`), `h8r`/`h8g` are
  carried, and the seven state-dependent fields (`hReads`, `hGenome`,
  `hN`, `hU`, `hB2`, `hRb`, `hGb`, all memory) are transported by
  `t.mem = st.mem`.  Register `1` is the only register it mentions, and the
  caller supplies its exact preservation.
* `testL17_val`: `testL17 = [.imm rLt 18, .bin .lt rLt 1 rLt]`, `rLt = 7`.
  The first instruction puts `18` in register `7`, the second compares
  register `1` with register `7` and writes `1` iff `regVal st 1 < 18`,
  else `0` (`bin_lt_val`).  It reads register `1`, which is the `L` cell
  (`GuardIn.hL : regVal st 1 = L`), not memory cell `1`.  The new instance
  file checks the concrete bits: register `1` holding `2` gives `1`,
  holding `18` gives `0`, and the concrete `st` (holding `L = 2`) gives
  `1`.

## 4. `lGuard_runs` - PASS

`lGuardCode = (block testL17).seq (.branch rLt sBranchCode bndGuardCode)`,
and the proof is one `Runs`: `Runs.seq hrun0 (Runs.yes ... hrun1)` or
`Runs.seq hrun0 (Runs.no ... hrun1)`, where `hrun0 : Runs (block testL17)
st ... 5` and the branch dispatch is charged `1` by `Runs.yes`/`Runs.no`.
There is no separate assembly step hidden in the statement.

Output: in the `L <= 17` case the final bit is rewritten to
`(if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)` (from
`sBranch_runs`, using the test bit `1`); in the other case to
`(if allOK L n u hn hL0 g rr then 1 else 0)` (from `bndGuard_runs`, using
the test bit `0`).  This is exactly the `if L <= 17 then ... else ...` of
the statement (`ite_eq_left`/`ite_eq_right` with `by_cases h17 : L <= 17`).

The `by_cases` split covers every `L >= 2`: the negative case is
`¬ L <= 17`, i.e. `18 <= L`; nothing depends on `L >= 2` for coverage, and
the hypotheses `hL0`/`hL2` are only passed to the two stages.

Cost: `1 + 5 + (1 + K)`.
* small branch: `K <= 200000 (n L + 1)`, so
  `7 + K <= 200000 n L + 200007 <= 400000 (n L + 1)` since `n L >= 1`;
* big branch: `K <= 7000 (n L + 1)`, so
  `7 + K <= 7000 (n L + 1) + 7 <= 400000 (n L + 1)`.
Every intermediate cost is named in the note's §2 table (`17`, `5`, `1`,
`L (974 n + 7222) + 669`, `<= 200000 (n L + 1)`, `<= 7000 (n L + 1)`,
`400000 (n L + 1)`).  The constant `400000` is very slack (the small branch
already fits in `200000 (n L + 1) + 7`), which is harmless for an `O(nL)`
claim.

Observations (not repairs): `hin : GuardIn` is redundant because
`GuardIn20` extends `GuardIn` (`hbin.toGuardIn` would do), and the two gate
hypotheses are jointly stronger than each branch needs (`hgate` is used
only when `18 <= L`, `hgate34` only when `L <= 17`).  Neither is wrong;
the combined form matches `psiOK`, which tests `gate L u n` in both cases.

## 5. The strong gate hypothesis - PASS

The hypotheses of `lGuard_runs` are exactly (as in the source):
`hn : 0 < n`, `hL0 : 0 < L`, `hL2 : 2 <= L`, `hu6 : 6 <= u`,
`hgate : gate L u n = true`, `hgate34 : gate L (u + 34) n = true`,
`st`, `g`, `rr`, `hB2def : B2 = 2 * 56 ^ (L - 1)`,
`hin : GuardIn`, `hbin : GuardIn20`, `hsup : SupIn`, `hCb1 : 1 < cb`,
`hUw : u + 34 < 2 ^ width n L`.

With `c = ceilLog2 L`:

```
gateSmall L (u+34) n  iff  10^6 L (u + 35 + c) <= n
gate L (u+34) n      iff  10^7 L (u + 37 + c) <= n
```

so the region where `gateSmall` holds but the strong gate fails is

```
10^6 L (u + 35 + c)  <=  n  <=  10^7 L (u + 37 + c) - 1
```

which is non-empty for every `L >= 2`, `u >= 0`.  Example `L = 2`,
`u = 6` (`c = 1`): `84 000 000 <= n <= 879 999 999`.  In that region
`gate L u n` may already hold: at `n = 2 * 10^8` (the q30 instance's `n`),
`gate 2 6 2*10^8` is true (`1.8 * 10^8 <= 2 * 10^8`) but
`gate 2 40 2*10^8` is false (`8.8 * 10^8 > 2 * 10^8`).  So the strong gate
at `u + 34` follows neither from the strong gate at `u` nor from the weak
gate at `u + 34`.

Is the hypothesis vacuous?  No: it is satisfiable (take `n` above the
strong bound).  Does it exclude a regime E43 needs?  Yes - E43 is about all
admissible inputs, and for `L <= 17` `psiOK` only tests `gateSmall` at
`u + 34` (`smallConjOK`), so inputs in the displayed range are in E43's
scope but outside `lGuard_runs`.

The note says this plainly: §0 row 1 says "The output is **not**
`psiOK`: the strong gate at `u + 34` is an extra hypothesis (Section 4)",
and §4 repeats it.  The claim that the extra hypothesis is genuine, and
that closing it needs the q15/q17 width bounds re-proved from `gateSmall`,
is correctly labelled as something this packet does not do.

## 6. `exists_bndBase` and `GuardIn20.not_of_SB_lt` - PASS with repairs

* `exists_bndBase {L} (h : 2 * GB L + 17 <= SB) : ∃ bndBase, 17 <= bndBase ∧ bndBase + 2 * GB L <= SB`
  with witness `17` is correct (it is exactly `hLow` and `hSB` of
  `GuardIn20` at `bndBase = 17`).
* `GuardIn20.not_of_SB_lt ... (h : SB < 2 * GB L + 17) : ¬ GuardIn20 ...`
  is correct: from `hLow : 17 <= bndBase` and
  `hSB : bndBase + 2 GB L <= SB` we get `2 GB L + 17 <= SB`, contradicting
  `h`.

Both are in the built module, so they are kernel-checked.  With
`GB L = 16 (L - 1)` and `SB = 2 ^ 100`, the bound is `32 L - 15 <= 2^100`,
i.e. `L <= 2^95`: `GuardIn20` is uninhabited for `L > 2^95`, so every
endpoint taking it is vacuous there.  The note's §6 states this correctly
("for L above about 2^95 the bundle is unsatisfiable and every endpoint
taking it is vacuous") and only claims exactness for the two layout
fields, not for the whole bundle.

Repairs: the verifier did not pin either statement (R1), and §6 attributed
"exactly when" to `exists_bndBase` alone (R4).  The E43 gap-map entry did
not mention the vacuity obstruction; the new `AUDIT-STATUS` (R5) does.

## 7. Width and overflow - PASS

`width n L = 16 * W n L` and `W n L = Nat.log 2 (n L + L + 2) + 8 >= 8`, so
`width n L >= 128` for all `n, L`.

* Fixed addresses: this fragment uses only `SB + 0`; the whole layout
  uses `SB + k` for `k <= 16` (`GuardIn20.hMemL` is `SB + 16`), and
  `SB_add_lt_width` covers `k < 32`.  So the largest fixed address that
  has to fit is `SB + 31 = 2^100 + 31 < 2^128 <= 2^width`.
* The intermediate written by `bumpU` is `u + 34`; it is bounded by
  `hUw : u + 34 < 2^width`.  `1 < 2^width` and `34 < 2^width` are fixed.
* The count base `cb` satisfies `cb < 2^width` (from `hCb4 : cb + 4 <= 2^width`).
* The later-stage addresses are bounded by `hReadW` (`rb + n L + L < 2^width`),
  `hGenW` (`gb + L <= 2^width`), `hAccW` (`n L + 12 < 2^width`),
  `hbin.hBndW`, `hbin.hQOut`-adjacent fields (`qbase + 9 GQ < 2^width`),
  `hbin.hGBaseOut`-adjacent fields (`gBase + 2 L < 2^width`).

Among the regional ends tied to the read layout, the largest is the
genome region end `gb + L`: `gb >= rb + n L` makes it dominate the read
region end `rb + n L + L` and the accumulators.  It is the only one bounded
non-strictly (`gb + L <= 2^width`); every other data-dependent address
(including `qbase + 9 GQ` and `gBase + 2 L`, which have their own width
hypotheses) is strictly below `2^width`.  Hence no word overflows under the
hypotheses, including `u + 34 < 2^width`.

## 8. Hypotheses of the new endpoints - PASS

[verify_506_guard_q31_review_instance.lean](verify_506_guard_q31_review_instance.lean)
is kernel-checked (`lake env lean`, exit 0) and concrete:
`(n, L) = (1, 2)`, `width = 160`, `u = 6`, `cb = 123`; the state is a pair
of functions (`U` at cell `1`, `CB` at cell `SB`, zero elsewhere; register
`1` holds `k`), with no `Finset.univ` card and no `List.ofFn` evaluated.
It proves:

* `hU : memVal st 1 = 6`, `hCb : memVal st (SB + 0) = 123`,
  `hUw : 6 + 34 < 2^width`, `hCbW : 123 < 2^width`, hence inhabits every
  hypothesis of `bumpU_spec` and of `bumpU_runs`;
* the conclusion of `bumpU_spec` at that state (exponent `40` in cell `1`
  and register `2`, count base `123` in register `17`, frame);
* `testL17_val` at register `1` holding `2` (bit `1`) and `18` (bit `0`),
  and at the concrete state (bit `1`).

Not stronger than needed: no endpoint assumes the conclusion; `bumpU_runs`
has no hypotheses, and `bumpU_spec`'s `hUw` is genuinely needed (§1).  The
redundant `hCbW` (§1), the redundant `hin` (§4) and the joint gate
hypotheses (§4, §5) are observed, not defects.  Non-vacuity of the
endpoints taking `GuardIn20` is *not* established - the packet's item (2)
is NOT DONE and the note says so - so the instance covers exactly what the
packet asked (`bumpU_runs`/`testL17_val`).

## 9. Build and axioms - PASS

Commands, all run in the foreground with `LEAN_NUM_THREADS=2` (one build at
a time, 12 GB of memory available before each):

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM22`: built, 9393 jobs
  (most replayed), no warning.
* `lake build --wfail AssemblyP1`: completed successfully, 10073 jobs, no
  warning.  The seven `#print axioms` lines in `AssemblyP1.lean` report
  `[propext, Classical.choice, Quot.sound]` for `bumpU_runs`, `bumpU_spec`,
  `testL17_val`, `sBranch_runs`, `GuardIn20.of_mem_eq`, `SupIn.of_mem_eq`
  and `lGuard_runs`.
* `#print axioms` of *every* new theorem of the module (17 declarations,
  including `exists_bndBase`, `GuardIn20.not_of_SB_lt`, `testL17_runs`,
  `memVal_lt`, `mem_eq_of_memVal_eq`): every set is a subset of
  `[propext, Classical.choice, Quot.sound]`; the smallest are
  `bumpU_length`, `sBranchCode_eq`, `testL17_length` with `[propext]` and
  `exists_bndBase` with `[propext, Quot.sound]`.  No `sorryAx`, no new
  axiom.
* No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in the module (checked by the
  verifier after comment stripping; the module's header mentions them only
  in a comment).
* `python3 paper/test-proof-links.py`: 12 tests, OK.
* `python3 scripts/check-headlines.py`: 133 headline statements, 52
  MainResults signatures, 98 manuscript results, all linked.

## 10. Notes, gap map and verifier - PASS with repairs

* E43 stays **OPEN** in the gap map and in the note's §7 `STATUS`.
* The parts not done are labelled not done: §0 row 2 (a satisfiable
  `GuardIn20` layout) NOT DONE, row 3 (the derived tables and `(U')`) NOT
  DONE, row 4 (the exact E43 theorem) NOT DONE; §4 says the gate,
  primitivity and `(V)` conjuncts at `u` and `uOK` are not in the output;
  §5 lists the prepared inputs.  Nothing is claimed beyond what is proved.
* `python3 docs/research/verify_506_guard_q31.py`: `OK (6577 checks, 31
  mutations rejected)` after the repairs.
* `python3 docs/research/verify_506_m2_gap_map.py`: OK (1125 checks
  after the E43 update).
* `python3 scripts/check-research-docs.py`: passed.

The verifier parses rather than substrings: instruction lists by bracket
matching, `Code` definitions by a small token parser, declarations by
bracket-aware scanning up to `:=`, and the registration list by an exact
ordered regex over `AssemblyP1.lean`.  An independent mutation probe (37
cases applied to a scratch copy of the tree, not the repository) gave 33
rejections and 4 acceptances:

* rejected: 7 instruction mutations (`34 -> 35`, store address, exponent
  register, count base, address cell, test constant, test source), 4 code
  mutations (sBranch order, lGuard branch register/order, test order),
  18 statement mutations (bump cell/register/frame/cost, test value/cell,
  sBranch bound/output, lGuard bound/output/small exponent/gate34 unique,
  GuardIn20 and SupIn transfer, obstruction bound/conclusion, dropped
  bump hypothesis), 3 registration mutations (order, dropped, extra) and
  1 forbidden-token mutation (`theorem` -> `axiom`);
* accepted, correctly not claimed by the verifier: `rLt := 7 -> 8` and
  `rSetA := 28 -> 27` (semantically irrelevant scratch aliases), and
  `testL17_length : ... = 2 -> 3` (a false statement caught by the build,
  not by the structural verifier); and a double-space reflow of a statement
  is accepted after R3 (it was rejected before, by the mutation harness).

The cost tree is checked only for `1 <= n <= 32`, `2 <= L <= 64`; that is a
finite check of the arithmetic and the Lean proofs are for all `n, L`.

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R5 (documentation and verifier only; no Lean statement changes); all ten packet items pass after the repairs; the strong gate at `u + 34` is a real extra hypothesis (for `10^6 L (u + 35 + ceilLog2 L) <= n < 10^7 L (u + 37 + ceilLog2 L)` the weak gate holds while the strong one fails, and this regime is in E43's scope), so the output is not yet `psiOK`; the count table, letter accumulators, (Q) table and derived scratch constants remain prepared inputs, `GuardIn20` is unsatisfiable for `L > 2^95` with the fixed `SB = 2^100` (so the endpoints taking it are vacuous there) and its layout is not otherwise constructed; E43 stays OPEN.

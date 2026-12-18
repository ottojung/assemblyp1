# Independent Lean review of the rest of the per-word prefix and the per-start loop (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R3** (documentation and verifier; no Lean
statement changes) plus one new kernel-checked evidence file,
[verify_506_guard_q27_review_instance.lean](verify_506_guard_q27_review_instance.lean).
Session 50, 2026-12-18, review branch
`research/506-s50-leanq27chk-20261218`, based on
`origin/research/506-s50-leanq27-20261218` (tip `1a4f4d70`);
`origin/optimal-noisy` (`504b8e0e`) was already an ancestor of the base, so
no merge commit was needed.  `git merge-tree --write-tree
origin/optimal-noisy HEAD` exits 0 (tree
`8cd287151ebf35678172e04da821afb981db6124`): the branch merges cleanly into
`origin/optimal-noisy`.  Reviewed packet:
`AssemblyP1/Noisy5BLGuardRAM16.lean` and
`AssemblyP1/Noisy5BLGuardRAM17.lean`, their thirteen registrations in
`AssemblyP1.lean` (lines 2121-2133),
[lean-506-guard-q26-506.md](lean-506-guard-q26-506.md),
[lean-506-guard-q27-506.md](lean-506-guard-q27-506.md),
[verify_506_guard_q26.py](verify_506_guard_q26.py),
[verify_506_guard_q27.py](verify_506_guard_q27.py) and the E43 gap-map
entry in [m2-gap-map-506.md](m2-gap-map-506.md).
The q25 stage (`Noisy5BLGuardRAM15.lean`) is not re-reviewed: its review
[lean-506-guard-q25-review-506.md](lean-506-guard-q25-review-506.md) is
read only where q26/q27 depend on it (`supQ24_runs`, `SupIn`, `SupInv`).
Exactly `epsilon = 1/20`; no other noise rate is considered.  No milestone
completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime theorem or
general lower bound is claimed, and E43 remains OPEN.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This review changes no goal and considers no other noise rate.

Predecessors read first: the q25 packet
[lean-506-guard-q25-506.md](lean-506-guard-q25-506.md) with its review
[lean-506-guard-q25-review-506.md](lean-506-guard-q25-review-506.md), the
q24 packet [lean-506-guard-q24-506.md](lean-506-guard-q24-506.md), the q22
packet [lean-506-guard-q22-506.md](lean-506-guard-q22-506.md) and the q21
packet [lean-506-guard-q21-506.md](lean-506-guard-q21-506.md).  The clean
operational model is `AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`,
`Instr`, `Bin`); `Runs` has no oracle constructor and every primitive,
`seq` dispatch, loop test and empty-tail `skip` is charged.

## Verdicts

| Packet item | Verdict | Evidence |
|---|---|---|
| (1) `supPrefix_runs` (q26): a genuine `Runs` composition of the per-start prefix (reload, q24 stage, comparison), the cost `974n+7217` recomputed from the programs with every intermediate cost named, and the output state holding what is claimed | **PASS** | Section 1: the composition is `Runs.seq` of `supQ24_runs` (`24L^2+4L+n(56L+22)+63`) and `supSuffix_runs` (`10C+89`) with one dispatch, total `24L^2+4L+n(56L+22)+10C+153`; the six stage costs recompute as `10C+21`, `19`, `11`, `19`, `9`, `5`; `supPrefix_cost_le` (q27) gives `<= 974n+7217` at `L <= 17`, tight at `L = 17, C = 6`; the output facts are `sP = i+1`, cell `5 = ok*bit`, `sBit`, `sT = linT`, `sDen = linDen` and the memory preservation. |
| (2) `supLinOK_runs` (q27): a genuine `Runs` derivation of the loop over the `L` starts, no hidden oracle, no cost-free step, no instruction outside the model; on exit cell 5 is exactly `smallLinOK`; `L(974n+7222)+5` recomputed and `O(nL)` under the gate and `2 <= L <= 17` | **PASS** | Section 2: `supBody_step_runs` is prefix + one dispatch + the 3-step test; `supLoop_runs` is an induction on `d = L - i` with cost `d(974n+7222)+1`; `supLinOK_runs` adds the 3-step entry test and its dispatch (4) for `L(974n+7222)+5 <= 974nL + 122779`; `ok_final_eq` gives `memVal 5 = if smallLinOK then 1 else 0`; the code uses only `Runs.prim/seq/done/more` over `Code.loop`. |
| (3) The loop invariant: the one q25 stated (`SupInv`), any change sound; paper proof of the step and the exit case compared with the Lean | **PASS** | Section 3: `SupInv` is imported unchanged from `Noisy5BLGuardRAM15` (fields `hin`, `hi`, `hP`, `hOK`, `hokle`, `hOKsem`); the step is `ok' = ok*bit`, `mul_eq_one`, `ite_one_eq_one` and the split `j.val < i` vs `j.val = i` (`Fin.ext`); the exit is `smallLinOK_iff_all_starts` plus the `0/1` case split; the Lean `supBody_step_runs` and `ok_final_eq` follow the paper proof line by line. |
| (4) Indexing: every start `i : Fin L` visited exactly once, in the order of `smallLinOK_iff_all_starts`; no off-by-one, no early exit changing the bit | **PASS** | Section 4: `sP` starts at `0`, `incBlock` adds exactly `1`, the test is `sP < sL` only (independent of the accumulator), and `sL` is never written by the prefix, so there are exactly `L` bodies at starts `0..L-1`; `hOKsem` accumulates `j.val < i`, so at `i = L` it is all `j : Fin L`; the cyclic index is only inside `nodeWindow`. |
| (5) Width and overflow: every intermediate below the machine width; the largest one and its bound stated | **PASS** | Section 5: the largest intermediate is the comparison's right product `linT * linDen^2`, bounded by `Pw^15 < 2^(15W) <= 2^(16W) = 2^width`; the others are `linD^2 * Ln <= Pw^13`, `linD^2 <= Pw^12`, `linT*linDen <= Pw^11`, `LnB2 <= Pw^5`, `linD <= Pw^6`, `linT <= Pw^7`, `linDen <= Pw^4`, and the small counters/bit/accumulator `<= 1` or `<= L`. |
| (6) Genuineness of inputs: exactly which inputs are prepared, and the notes and gap map say so; each allowed by E43 | **PASS with repairs R1** | Section 6: prepared are the flat read and genome regions (bases in cells 3/4), scratch cells `0..5` (`n, u, B2, rb, gb`, accumulator), `sL = L`, the window start `0` and the accumulator `1`; everything else (multiplicity, numerator, `B_w`, threshold numerator, denominator, comparison bit, accumulator product, start increment) is computed.  Before R1 the q26/q27 `STATUS` quotes omitted `sL = L`; R1 adds it.  All items are input layout, `O(1)`/`O(L)` preprocessing or loop state, allowed by the E43 scope lock. |
| (7) Hypotheses of the new endpoints: not stronger than needed, not vacuous; a kernel-checked instance file | **PASS** | Section 7: every hypothesis of `supLinOK_runs` is used by the proof; the five unused hypotheses of `supSuffix_runs` are documented redundancy, not unsoundness; [verify_506_guard_q27_review_instance.lean](verify_506_guard_q27_review_instance.lean) builds a concrete state at `(n,L,u) = (220000000,2,7)`, `rb = gb = 8`, `B2 = 112`, proves `allHypotheses` and applies `supLinOK_runs` (`supLinOK_conclusion`); both report only `[propext, Classical.choice, Quot.sound]`.  No large `Finset` card and no `List.ofFn` is evaluated. |
| (8) Build and axioms: `lake build --wfail` clean for both modules and for `AssemblyP1`; every new endpoint reports only `propext, Classical.choice, Quot.sound`; no `sorry`, `admit` or new axiom; proof-link and headline checkers pass | **PASS** | Section 8: `Noisy5BLGuardRAM16` 9387 jobs, `Noisy5BLGuardRAM17` 9388 jobs, `AssemblyP1` 10068 jobs, all clean with `--wfail`; the thirteen endpoints report `[propext, Classical.choice, Quot.sound]`; no forbidden token outside the doc comments; `paper/test-proof-links.py` 12 tests OK; `scripts/check-headlines.py` 133 statements, 52 MainResults signatures, 98 manuscript results. |
| (9) The notes and gap map: E43 stays OPEN; the `(S)` short-circuit and whole-guard assemblies labelled not done; nothing claimed beyond what is proved | **PASS with repairs R1** | Section 9: E43 keeps `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; the q27 table marks the loop DONE and the `(S)` assembly and whole-guard assembly NOT DONE; the q26 table marks the prefix DONE and the loop/`(S)`/whole guard NOT DONE (the loop is supplied by q27); no milestone is claimed.  R1 updates the review status, the prepared-input sentence, the verifier descriptions and the evidence counts in both notes and in E43. |
| (10) The verifiers: rerun; exact parsing, not substring matching; not vacuous (at least 10 mutations, including statement-level ones) | **PASS with repairs R2-R3** | Section 10: reruns print `OK (200242 checks, 21 mutations rejected)` and `OK (86440 checks, 22 mutations rejected)`; both parse programs, code trees and full declarations exactly.  An independent probe of 20 mutations (10 per verifier, statement-level, code-level, hypotheses) found 4 escapes in each before R2/R3 and 0 after; R2 adds the q26 stage `Code` definitions and `memVal_congr`, R3 adds five q27 auxiliary declarations. |

## 1. `supPrefix_runs` (q26, item 1)

**The composition is genuine.**  `supPrefix_runs` calls `supQ24_runs` (the
reviewed q25 endpoint) on `st` and then `supSuffix_runs` on the resulting
state `t1`; the conclusion is `Runs.seq hrun1 hrun2` with no skipped state
and no free step.  `supQ24_runs` itself is `supReloadCode` (23) followed by
the q24 code; `supSuffix_runs` is the composition of the six stages below.
Every program is a `Code` built from `Instr` of `CleanRAMMachine`; there is
no oracle and no uncharged test.

**The intermediate costs, recomputed from the programs.**

| Stage | Recomposition |
|---|---|
| `bStage` | `mov` 1 + `seq` 1 + `bsmallCode` `10*clog 2 x + 19` = `10*clog 2 x + 21` |
| `tauStage` | `seq` 1 + `block tauPrep` `2*3+1 = 7` + `block tauNumPrep` `2*5+1 = 11` = `19` |
| `denStage` | `seq` 1 + `block denPrep` `2*2+1 = 5` + `block linDenPrep` `2*2+1 = 5` = `11` |
| `cmpStage` | `seq` 1 + `mul` 1 + (`seq` 1 + `mov` 1 + `block bndCmp` `2*7+1 = 15`) = `19` |
| `accStage` | `block accBlock` `2*4+1 = 9` |
| `incStage` | `block incBlock` `2*2+1 = 5` |

Hence `supSuffix` costs
`1 + (10C+21) + (1 + 19 + (1 + 11 + (1 + 19 + (1 + 9 + 5)))) = 10C + 89`
with `C = clog 2 ((2L+c-1)/c)`, and
`supPrefix` costs `1 + (24L^2+4L+n(56L+22)+63) + (10C+89) =
24L^2+4L+n(56L+22)+10C+153`.  The corresponding Lean numerals are
typechecked (`Runs ... 7`, `... 19`, `... 11`, `... 19`, `... 9`, `... 5`,
`... 89`, `... 153`), not merely written in the note.
`supPrefix_cost_le` (`L <= 17`, `c > 0`) proves
`24L^2+4L+n(56L+22)+10C+153 <= 974n+7217`: at `L = 17`, `C = 6` both sides
are `974n + 7217` (`24*289 + 68 + 60 + 153 = 7217`, `56*17 + 22 = 974`), so
the bound is tight, not slack.

**The output state.**  The seven conclusions are the ones the loop
consumes: `sP = i+1` (increment), `memVal 5 = ok * bit` and
`sBit = bit` (accumulator and comparison), `sT = linT`,
`sDen = linDen` (threshold numerator and denominator), and
`∀ a < 2^width, a ≠ 5, memVal t a = memVal st a` (the flat regions and the
scratch cells survive, which is what `SupIn` at `i+1` needs).  `bit` is
`if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i,hi⟩) rr then 1 else 0`, so
`sBit` is the exact decision bit of the window at `i`, and `ok * bit` is
the conjunction update.  Nothing is claimed that the derivation does not
produce.

**Observation (no repair).**  The q26 note's item (2) says the loop
invariant at `i+1` is not established: true for the q26 module alone,
which does not restore `sRb`/`sGb`; q27 re-establishes `SupIn` because the
*next* iteration's `supReload` restores those registers, and `SupInv` does
not require them as registers.

## 2. `supLinOK_runs` (q27, item 2)

**One iteration.**  `supBody = supPrefixCode.seq (block supCond)`.
`supBody_step_runs` applies `supPrefix_runs` and then the 3-step test
`block supCond` (`2*1+1`), plus the `seq` dispatch: cost
`prefix + 4`.  The test computes `rCond = (i+1 < L)` and writes nothing
else (`supCond_preserves_sP`, `supCond_preserves_sL`, memory equality by
`mem_execBlock_of_all`).

**The loop.**  `supLoop = .loop rCond supBody`.  `supLoop_runs` proves by
induction on `d = L - i`:
```
∀ d, d ≤ L → SupInv ... (L - d) ok → regVal s rCond = (if L - d < L then 1 else 0) →
  ∃ t K ok', Runs supLoop s t K ∧ K ≤ d (974n+7222) + 1 ∧ SupInv ... L ok'
    ∧ regVal t rCond = 0
```
* `d = 0`: `i = L`, the test is `0`, and `Runs.done` costs the one final
  test (no cost-free exit).
* `d+1`: the step runs at `i = L-(d+1) < L`, gives `SupInv` at `i+1` and
  `rCond = (if i+1 < L then 1 else 0) ≠ 0`; `Runs.more` costs
  `1 + body + rest`, and the induction hypothesis gives
  `1 + (974n+7221) + (d (974n+7222) + 1) = (d+1)(974n+7222) + 1`.
Every iteration is charged (one loop test, one body, one dispatch), and
the body is the exact `supPrefixCode` of q26.

**The entry test.**  `supLinCode = (block supCond).seq supLoop`;
`supLinOK_runs` runs the 3-step entry test, sets up `SupInv 0 1` (the
vacuous conjunction), and composes: cost
`1 + 3 + K <= L(974n+7222) + 5`.

**O(nL).**  For `n >= 1` and `L <= 17`,
`974n + 7222 <= 974n + 7222n = 8196n`, so
`K <= 8196 n L + 5`; the sharper displayed bound is
`L(974n+7222)+5 <= 974 n L + 122779`.

**The exit bit.**  At `i = L`, `ok_final_eq` needs
`ok <= 1` and `ok = 1 ↔ ∀ j : Fin L, j.val < L → smallOK ... = true`.
The bound `j.val < L` is automatic, `smallLinOK_iff_all_starts` (q25,
reviewed) identifies the right side with `smallLinOK ... = true`, and the
`0/1` case split gives `ok = if smallLinOK ... then 1 else 0` exactly.
`supLinOK_runs` returns this as `memVal t 5`, so on exit the cell is the
exact `smallLinOK` bit, not an upper or lower approximation.

## 3. The loop invariant (item 3)

`SupInv hn hL0 hL2 st u B2 rb gb g rr i ok` is imported unchanged from
`Noisy5BLGuardRAM15` (no local redefinition in q27):
```
SupIn st L n u B2 rb gb g rr ∧ i ≤ L ∧ regVal st sP = i ∧ memVal st 5 = ok
  ∧ ok ≤ 1 ∧ (ok = 1 ↔ ∀ j : Fin L, j.val < i → P j)
```
with `P j := smallOK hn hL0 hL2 u g (nodeWindow hL0 g j) rr = true`.

**Paper proof of the step** (`i < L`).  Let `bit` be the comparison bit at
`⟨i, hi⟩`, `ok' = ok * bit`.  The prefix leaves `SupIn`, sets `sP = i+1`
and `memVal 5 = ok'`, and `ok, bit <= 1` gives `ok' <= 1`.  Then
`ok' = 1 ↔ ok = 1 ∧ bit = 1` (as the factors are `0/1`)
`↔ (∀ j < i, P j) ∧ P i` (the induction meaning and the comparison's
correctness)
`↔ ∀ j < i+1, P j`: forward, split `j.val < i` or `j.val = i`, and in the
second case `j = ⟨i, hi⟩` by `Fin.ext`; backward, `j < i` by transitivity
and `j = ⟨i, hi⟩`.

**Paper proof of the exit** (`i = L`, test `0`).  The invariant gives
`ok = 1 ↔ ∀ j : Fin L, j.val < L → P j`, i.e. `ok = 1 ↔ ∀ j, P j`, i.e.
`ok = 1 ↔ smallLinOK = true`.  With `ok <= 1`: if `smallLinOK` then
`ok = 1`; otherwise `ok ≠ 1` and `ok <= 1` give `ok = 0`.  So
`ok = if smallLinOK then 1 else 0`.

**Compared with the Lean.**  `supBody_step_runs` proves `hokle'` by the
`calc ok * bit <= 1 * 1 = 1`, and `hOKsem` by
`ok_mul_bit` (`rw [hstep]`) followed exactly by the `rintro`/`rintro`
split above; the `SupIn` field is rebuilt from `mem_eq_of_memVal_eq` for
the flat regions and from the six scratch cells.  `supLoop_runs` is the
induction displayed in Section 2, and `ok_final_eq` is the exit proof by
`by_cases` on `smallLinOK`.  The Lean matches the paper proof; no step is
hidden.

## 4. Indexing (item 4)

* The counter `sP` starts at `0` (`hP0`) and `incBlock` is
  `[imm rA18 1, bin .add sP sP rA18]`, i.e. exactly `+1`.
* `supPrefixCode_preserves_sL` proves the whole prefix never writes
  `sL`, so the test always compares against the same `L`; the test itself
  preserves `sL`.  Hence the loop runs exactly while `i < L`, i.e. `L`
  bodies for `i = 0, 1, ..., L-1`, each exactly once, in increasing order.
* There is no early exit that changes the bit: the loop condition is
  `sP < sL` only; the accumulator is never tested inside the loop.
* `SupInv.hOKsem` accumulates `∀ j : Fin L, j.val < i`; after the `k`-th
  body the accumulated set is `{0,...,k-1}`.  At the exit `i = L` it is all
  of `Fin L`, the same index set as `smallLinOK_iff_all_starts`
  (`∀ i : Fin L, ...`); the order is irrelevant for a conjunction, and the
  accumulated order (increasing) matches the loop.
* The cyclic indexing `(r + d) % L` lives only inside `nodeWindow`, not in
  the loop.

No off-by-one: the loop stops *after* processing `L-1` and incrementing to
`L`, not before.

## 5. Width and overflow (item 5)

`width n L = 16 W n L`, `Pw n L = 2^(W n L)`, and `gate_facts` gives
`2^35 <= Pw` under the gate.  Every fit used by q26/q27 is proved, not
assumed:

| Value | Bound | Where |
|---|---|---|
| `linT * linDen^2` | `Pw^7 * (Pw^4)^2 = Pw^15 < 2^(15W) <= 2^(16W) = 2^width` | largest: `bndCmp` `h4`, from `smallFit` `hcross2` |
| `linD^2 * (L n)` | `Pw^12 * Pw^2 = Pw^13 < 2^width` | `bndCmp` `h2`, `hcross1` |
| `linD^2` | `Pw^12` | `bndCmp` `h1` |
| `linT * linDen` | `Pw^7 * Pw^4 = Pw^11` | `bndCmp` `h3` |
| `L n B2` | `Pw^2 * Pw^3 = Pw^5` | `mul_L_n_B2_lt_width` |
| `linT` | `Pw^7` | `smallFit` |
| `linD` | `Pw^6` | `smallFit` |
| `linDen` | `Pw^4` | `smallFit` |
| `B2 = 2*56^(L-1)` | `Pw^3` (at `L = 17`: `18708476716210578622892736512 < 2^94`) | `b2_lt_width` |
| `L n` | `Pw^2` | `mul_L_n_lt_width` |
| `u` | `Pw` | `gate_facts` |
| `3L+1`, `i+1` | `Pw^2`, `Pw` | `three_mul_add_one_lt_width`, `succ_lt_width` |
| bit, accumulator | `<= 1` | `linPass_bit`, `accBlock_spec` |
| `sP` | `<= L <= Pw` | `SupInv.hi` |

The largest intermediate is therefore `linT * linDen^2`, with the bound
`Pw^15 < 2^width`; `15 < 16` is exactly why the width suffices.  No
overflow can occur under the hypotheses.

## 6. Genuineness of inputs (item 6)

**Prepared rather than computed (q26/q27).**

* the flat read region (`ReadsFlat` at `rb`) and the flat genome region
  (`GenomeFlat` at `gb`), with their bases in scratch cells `3` and `4`;
* scratch cells `0..5`: `n`, `u`, `B2 = 2*56^(L-1)`, `rb`, `gb`, and the
  accumulator bit;
* the read length in register `sL = L` (`SupIn.hL`);
* the window start `sP = 0`;
* the accumulator `memVal 5 = 1`.

**Computed by the program.**  The multiplicity `countSmall`, the absolute
numerator `linD`, the halving count `B_w`, the threshold numerator
`tauLinSq.num`, the denominator `L n B2`, the comparison bit `smallOK`,
the accumulator product and the start increment; `n`, `u`, `B2`, `rb`,
`gb` are *loaded* from the scratch cells by the reload/tau/den blocks but
not computed.

**What the notes say.**  The q26 and q27 `STATUS` quotes (and the q27
Section 1.1) list these.  Before R1 the `STATUS` quotes omitted the read
length in `sL`; R1 adds "the read length in sL" to both and to E43.
Section 7 of the q25 review had listed the same kind of items, and the
q26 note's Section 1.1 explains the `sBCnt = sB2 = 23` reload.

**Allowed by E43.**  E43 is the worst-case `O(nL)` word-RAM runtime
including preprocessing.  The reads, candidate, `n`, `L`, `u`, `rb`, `gb`
are input data or input layout; `B2 = 2*56^(L-1)` is a function of the
known `L` alone (`O(L)` preprocessing, `O(L log L)` bit operations or
`O(L)` word operations); the window start and accumulator are loop state.
Nothing about `h`, `B` or the noise is assumed, and no mathematical value
is smuggled in.  (The *computation* of these values inside the whole
algorithm is a task of the remaining assembly, and the notes say so.)

## 7. Hypotheses of the new endpoints (item 7)

**`supLinOK_runs`.**  `hn, hL0, hL, hgate, hu, h17, hB2def, hGenW, hReadW,
hin, hP0, hOK0` are all used: `hgate/hu/h17` for the width fits, `hB2def`
for the value and width of `B2`, `hGenW/hReadW` for the address bounds of
the flat regions (the largest read address is `rb + nL - 1`), `hin` for
the static memory and register facts, `hP0/hOK0` for the initial loop
state.  `SupIn` bundles ten facts, each consumed by the reload, tau, den,
comparison or step reasoning.  None is vacuous - the instance below
inhabits them.

**`supSuffix_runs`.**  The five hypotheses `hGenW`, `hReadW`, `hB2reg`,
`hRbreg`, `hGbreg` are bound with `_` and unused in its proof.  This is
redundant API, not unsoundness: they are true at every call site and keep
the signature uniform with `supPrefix_runs`; the q25 review recorded the
same kind of harmless redundancy (`hx` in `load_memVal`).

**Non-vacuity.**
[verify_506_guard_q27_review_instance.lean](verify_506_guard_q27_review_instance.lean)
builds one state with `(n, L, u) = (220000000, 2, 7)` (the gate exactly
saturated: `10^7 * 2 * 11 = n`), `rb = gb = 8`, `B2 = 112`, all-zero reads
and genome, scratch memory `0..5 = n, u, B2, rb, gb, 1`, register `sL = 2`,
`sP = 0`, and every other register zero.  It proves

```
allHypotheses : ... ∧ SupIn st LL N U B2 RB GB G R ∧ regVal st sP = 0 ∧ memVal st 5 = 1
supLinOK_conclusion : ∃ t K, Runs supLinCode st t K ∧ K ≤ LL * (974 * N + 7222) + 5
  ∧ memVal t 5 = (if smallLinOK hN hL0 hL2 U G R then 1 else 0)
  ∧ SupIn t LL N U B2 RB GB G R
```

by applying `supLinOK_runs`.  `lake env lean` compiles it and prints only
`[propext, Classical.choice, Quot.sound]` for both.  `countSmall`, `linD`,
`nodeWindow`, `smallOK`, `smallLinOK` and the read function stay symbolic;
only the small register words and the scratch cells are unfolded, and
`width 220000000 2 = 576` is the one computed numeral.  No large `Finset`
card and no `List.ofFn` is evaluated (at `i = 0` the initial `hOKsem`
quantifier is vacuous).

## 8. Build and axioms (item 8)

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM16`: clean, 9387 jobs.
* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM17`: clean, 9388 jobs.
* `lake build --wfail AssemblyP1`: clean, 10068 jobs.
* `#print axioms` of the thirteen new registered endpoints
  (`Noisy5BLGuardRAM16.tauPrep_spec`, `denPrep_spec`, `accBlock_spec`,
  `incBlock_spec`, `bStage_runs`, `supSuffix_runs`, `supPrefix_runs`;
  `Noisy5BLGuardRAM17.clog_six`, `supPrefix_cost_le`, `ok_final_eq`,
  `supBody_step_runs`, `supLoop_runs`, `supLinOK_runs`): all report exactly
  `[propext, Classical.choice, Quot.sound]`.
* No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `implemented_by`, `opaque` or `extern` in the two modules: the only
  textual occurrences are in the doc comments, which the verifiers strip.
* `paper/test-proof-links.py`: 12 tests OK.  `scripts/check-headlines.py`:
  133 explicit theorem statements, 52 MainResults signatures, all 98
  numbered manuscript results covered.

## 9. The notes and the gap map (item 9)

* E43 keeps `LABEL: OPEN`; its `STATUS` begins "E43 stays OPEN" and its
  `AUDIT` now points here.  The tree label of E43 in the map is `OPEN`.
* The q27 note's table marks the loop DONE and both the `(S)`
  short-circuit assembly and the whole-guard assembly NOT DONE; the q26
  note marks the prefix DONE and the loop, `(S)` and whole guard NOT DONE
  (the loop is the q27 packet).  Neither note claims a milestone,
  `(GUARD)`, Theorem SG/SP, a whole-guard runtime theorem or a lower bound.
* The `O(nL)` claim is explicitly conditional on `L <= 17` and is exactly
  what `supPrefix_cost_le` and the loop arithmetic prove
  (`O(nL)` at `L <= 17`); it is not a statement for all `L`.
* The q26 note's item (2) ("loop invariant at i+1 not established") is a
  correct snapshot of q26 alone; q27 establishes it.
* R1 updates both notes' review status, prepared-input sentence, verifier
  descriptions and evidence counts, and the E43 `AUDIT`/`AUDIT-STATUS`/
  `STATUS` fields.

## 10. The verifiers (item 10)

**Reruns.**  `python3 docs/research/verify_506_guard_q26.py` prints
`OK (200242 checks, 21 mutations rejected)`;
`python3 docs/research/verify_506_guard_q27.py` prints
`OK (86440 checks, 22 mutations rejected)`.

**Exact parsing, not substring matching.**  Both scripts parse instruction
lists into opcode/operand tuples and cut theorem declarations at the
top-level `:=` (balanced brackets), comparing the whitespace-normalised
binder/type text with an independent restatement.  The q26 script resolves
each register alias to an exact index and now also parses the seven stage
`Code` definitions; the q27 script parses the four `Code` definitions and
now also pins five auxiliary declarations.  Neither script checks a proof
term; `lake build` does.

**Independent mutation probe.**  I wrote a separate probe (20 mutations,
10 per verifier) naming declarations the suites do not name:

| Verifier | Mutation | Before | After |
|---|---|---|---|
| q26 | `bStage`: `mov sBCnt sC` -> `mov sBCnt sBCnt` | escaped | rejected |
| q26 | `tauStage`: `tauNumPrep` -> `linDenPrep` | escaped | rejected |
| q26 | `supSuffix`: `accStage.seq incStage` -> `incStage.seq accStage` | escaped | rejected |
| q26 | `memVal_congr`: `memVal s a` -> `memVal s (a+1)` | escaped | rejected |
| q26 | `tauPrep_spec` result `sU = u` -> `u+1` | rejected | rejected |
| q26 | `accBlock_spec` `ok ≤ 1` -> `ok ≤ 2` | rejected | rejected |
| q26 | `supSuffix_runs` `sN = n` -> `n+1` | rejected | rejected |
| q26 | `denPrep_length` `2` -> `3` | rejected | rejected |
| q26 | `bStage_runs` `c ≤ L` -> `c ≤ L+1` | rejected | rejected |
| q26 | `supPrefix_runs` `a < 2^width` -> `a ≤ 2^width` | rejected | rejected |
| q27 | `supCond_preserves_sP` conclusion `= regVal s sP + 0` | escaped | rejected |
| q27 | `mul_eq_one` `b = 1` -> `b ≤ 1` | escaped | rejected |
| q27 | `ite_one_eq_one` `↔ P` -> `↔ ¬P` | escaped | rejected |
| q27 | `ok_mul_bit` `Q ∧ P` -> `Q ∨ P` | escaped | rejected |
| q27 | `supCond_spec` `1 < 2^w` -> `2 < 2^w` | rejected | rejected |
| q27 | `ok_final_eq` `j.val < L` -> `j.val ≤ L` | rejected | rejected |
| q27 | `supLoop_runs` final index `ok'` -> `ok` | rejected | rejected |
| q27 | `supLinOK_runs` `memVal st 5 = 1` -> `= 2` | rejected | rejected |
| q27 | `clog_six` `1 ≤ L` -> `0 ≤ L` | rejected | rejected |
| q27 | `supPrefixCode` dispatch `cntCode.seq` -> `cntCode` | rejected | rejected |

**Repair R2 (`docs/research/verify_506_guard_q26.py`).**  It now parses
and pins the exact text of `bStage`, `tauStage`, `denStage`, `cmpStage`,
`accStage`, `incStage` and `supSuffix`, and pins `memVal_congr`; four
mutations are added (17 -> 21).

**Repair R3 (`docs/research/verify_506_guard_q27.py`).**  It now pins
`supCond_preserves_sP`, `supCond_preserves_sL`, `mul_eq_one`,
`ite_one_eq_one` and `ok_mul_bit`; three mutations are added (19 -> 22).

**Residual limits** (documented, not defects of the claims): proof terms
are not checked by either verifier; the q27 verifier does not pin q25's
`SupIn`/`SupInv` (the q25 verifier in the same branch does), and neither
pins the imported code of the other module (each verifier covers its own
module).  These are covered by the kernel, the sibling verifiers and the
cited reviews.

## Repairs

* **R1 (documentation).**  Both notes now link this review instead of
  saying "Not yet independently reviewed"; the prepared-input sentence of
  both `STATUS` quotes (and of E43) now includes "the read length in sL";
  the verifier descriptions and evidence counts are updated; the E43
  `AUDIT`/`AUDIT-STATUS`/`STATUS` fields are updated.
* **R2 (q26 verifier).**  Seven stage `Code` definitions and
  `memVal_congr` pinned; four mutations added.
* **R3 (q27 verifier).**  Five auxiliary declarations pinned; three
  mutations added.

## Ledger

- **Question.** Are the rest of the per-word prefix (`supPrefix_runs`) and
  the loop over the `L` window starts (`supLinOK_runs`) of the `(S)`
  linear test of #506 milestone 3 genuine, correctly costed, correctly
  indexed and width-safe `Runs` derivations with a sound invariant and the
  exact `smallLinOK` exit bit; and are the notes, the E43 entry and the
  verifiers faithful, non-vacuous and exact?
- **Result.** Yes.  `supPrefix_runs` composes the q24 stage and the six
  remaining stages into `24L^2+4L+n(56L+22)+10C+153 <= 974n+7217` steps;
  `supBody_step_runs`, `supLoop_runs` and `supLinOK_runs` close the loop in
  `L(974n+7222)+5` steps with the exact `smallLinOK` bit; the invariant is
  q25's `SupInv`, unchanged and sound; the starts `0..L-1` are visited
  once each with no early exit; the largest intermediate is
  `linT*linDen^2 < 2^width` via `Pw^15`; the prepared inputs are listed and
  allowed.  Repairs: R1 (documentation), R2 (q26 verifier), R3 (q27
  verifier).  E43 stays OPEN.
- **Epistemic class.** Independent review of kernel-checked Lean and of
  finite scripts: the Lean claims are checked by `lake build --wfail` and
  `#print axioms`; the program, cost and statement claims by exact parsing
  in the Python verifiers and an independent 20-mutation probe; the
  non-vacuity claim by a new kernel-checked instance file.  No new
  mathematical theorem is claimed, and nothing here is a proof of E43.
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 1`; `2 <= L <= 17`
  where the `(S)` branch applies; the gate; the flat regions with the
  address bounds; the scratch cells `0..5`, `sL = L`, the window start and
  the accumulator `1` prepared; `B2 = 2*56^(L-1)` prepared; the q25 stage
  accepted as reviewed.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM16.lean`,
  `AssemblyP1/Noisy5BLGuardRAM17.lean`; `AssemblyP1.lean:2121-2133`;
  [lean-506-guard-q26-506.md](lean-506-guard-q26-506.md),
  [lean-506-guard-q27-506.md](lean-506-guard-q27-506.md);
  [verify_506_guard_q26.py](verify_506_guard_q26.py) (`OK (200242 checks,
  21 mutations rejected)`), [verify_506_guard_q27.py](verify_506_guard_q27.py)
  (`OK (86440 checks, 22 mutations rejected)`), both with 10/10 independent
  mutations rejected after R2/R3;
  [verify_506_guard_q27_review_instance.lean](verify_506_guard_q27_review_instance.lean);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py` (OK);
  `python3 scripts/check-research-docs.py` (OK).
- **Failed approaches.** (1) The first gap-map edit script searched the
  first `AUDIT-STATUS` line of the whole map instead of E43's block and
  overwrote the E40 quote; found by `git diff` and restored before commit.
  (2) `obtain` on the long tuple of `supQ24_runs` fails with a
  dependent-elimination error on the final memory equality; the packet
  destructs it component by component (`hrest.2.2`) - the same issue the
  q26 note records.  (3) The q26/q27 verifiers originally pinned only the
  four small instruction lists (q26) and the eight endpoint statements
  (q27), so code-level and auxiliary-statement mutations escaped; the
  probe found four escapes in each, fixed by R2/R3.
- **Recommended next packet.** The `(S)` short-circuit assembly:
  `gateSmallCode`, then the letter-mean stage, then `supLinCode` only when
  the preceding bit is `1`, using `Code.branch`, outputting the
  `SconjSmall` bit; then the whole-guard assembly with an explicit `O(nL)`
  bound.
- **Branch and commit.** `research/506-s50-leanq27chk-20261218`, based on
  `origin/research/506-s50-leanq27-20261218` (`1a4f4d70`) with
  `origin/optimal-noisy` (`504b8e0e`) already an ancestor; the review
  commits carry R1-R3 and the instance file, and the tip is pushed as
  `origin/research/506-s50-leanq27chk-20261218`.

## Verdict

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (documentation and verifier; no Lean statement changes); every packet item passes after the repairs, and E43 stays OPEN.

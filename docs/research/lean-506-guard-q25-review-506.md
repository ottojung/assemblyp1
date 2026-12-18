# Independent Lean review of the support enumeration and the reload-plus-q24 composition (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R2** (documentation and verifier; no Lean
statement changes) plus one new kernel-checked evidence file,
[verify_506_guard_q25_review_instance.lean](verify_506_guard_q25_review_instance.lean).
Session 50, 2026-12-18, review branch
`research/506-s50-leanq25chk-20261218`, based on
`origin/research/506-s50-leanq25-20261218` (tip `70ddc336`) with
`origin/optimal-noisy` (`7b733e94`) merged in.  `git merge-tree` of this
branch into `origin/optimal-noisy` reports no conflict.  Reviewed packet:
`AssemblyP1/Noisy5BLGuardRAM15.lean`, its nine registrations in
`AssemblyP1.lean` (lines 2110-2118),
[lean-506-guard-q25-506.md](lean-506-guard-q25-506.md),
[verify_506_guard_q25.py](verify_506_guard_q25.py) and the E43 gap-map
entry in [m2-gap-map-506.md](m2-gap-map-506.md).  The q24 half of the
branch (`Noisy5BLGuardRAM14.lean`) is not re-reviewed; its review
[lean-506-guard-q24-review-506.md](lean-506-guard-q24-review-506.md) is
read only where q25 depends on it (`fhatCntDStage_runs` and its cost).
Exactly `epsilon = 1/20`; no other noise rate is considered.  No
milestone completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime
theorem or general lower bound is claimed, and E43 remains OPEN.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This review changes no goal and considers no other noise rate.

Predecessors read first: the q21 packet
[lean-506-guard-q21-506.md](lean-506-guard-q21-506.md), the q22 packet
[lean-506-guard-q22-506.md](lean-506-guard-q22-506.md) with its review
[lean-506-guard-q22-review-506.md](lean-506-guard-q22-review-506.md), the
q23 packet [lean-506-guard-q23-506.md](lean-506-guard-q23-506.md) with its
review [lean-506-guard-q23-review-506.md](lean-506-guard-q23-review-506.md),
and the q24 packet [lean-506-guard-q24-506.md](lean-506-guard-q24-506.md)
with its review.  The clean operational model is
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`); `Runs`
has no oracle constructor and every primitive, `seq` dispatch, loop test
and empty-tail `skip` is charged.

## Verdicts

| Packet item | Verdict | Evidence |
|---|---|---|
| (1) `smallLinOK_iff_all_starts` and `mem_suppSmall`: the conjunction over `suppSmall` is literally the conjunction over the `L` window starts `i : Fin L`, cyclic indexing, duplicates, no off-by-one, and it is the statement the later loop needs | **PASS** | Section 1: `smallLinOK` unfolds to `∀ w ∈ suppSmall hL g, smallOK ... w r = true` and `mem_suppSmall` is `w ∈ suppSmall ↔ ∃ r : Fin L, w = nodeWindow hL g r`; the proof goes through the `Finset.image` in both directions, so repeated windows are harmless and the starts are exactly `Fin L = 0..L-1`.  At the loop exit `i = L`, `SupInv.hOKsem` is the same conjunction. |
| (2) The scratch-memory lemmas `load_memVal`, `memVal_store_same`, `memVal_store_other` are correct in the `CleanRAMMachine` model with natural hypotheses | **PASS** | Section 2: `memVal st a = (st.mem (encode w a)).val`; the three proofs are the model's `load`/`store` semantics plus `encode_exact`/`encode_ne`.  `hx : x < 2^w` in `load_memVal` is in fact derivable from `hm`, and `_hr` in `memVal_store_other` is unused; both are harmless API hypotheses, not unsound ones. |
| (3) The width bounds `width_ge_128`, `b2_lt_width`, `le_pw_lt_width` under the gate and `2 <= L <= 17`; largest intermediate value and its bound | **PASS** | Section 3: `width n L = 16 * W n L` with `W n L = log2(nL+L+2) + 8 >= 8`, so `width >= 128`.  At `L = 17`, `2 * 56^16 = 18708476716210578622892736512 < 2^94 < 2^97 <= Pw^3 = 2^(3W) < 2^(16W) = 2^width` (using `W >= 35` from the gate); `le_pw_lt_width` bounds the largest value `Pw = 2^W` by `Pw < 2^width`. |
| (4) `supReload_spec` and `supQ24_runs`: every cost recomputed from the programs, a genuine `Runs` composition with the q24 stage, and the final state holds what is claimed | **PASS** | Section 4: `supReload` has 11 instructions, `block` costs `2*11+1 = 23`, `seq` adds 1, the q24 cost is `(24 L^2 + 4 L + 9) + (n (56 L + 22) + 11) + 17 + 2`, total `24 L^2 + 4 L + n (56 L + 22) + 63` (`<= 974 n + 7067` at `L = 17`); `Runs.seq hrun0 hrun1` with `hrun1` starting at `execBlock supReload st`; the 14 final facts are `sC`/`sD` from `fhatCntDStage_runs`, eight registers from frame lemmas, and the accumulator bit, flat regions and memory from `Runs.mem_eq`. |
| (5) Genuineness: a real `Runs` derivation, no oracle, no unmodelled instruction, no cost-free step; the prepared inputs listed, and the note and gap map say so and each is allowed by the E43 statement | **PASS with repairs R1** | Section 5: the new program uses only `imm` and `load`; no `store`, `readBit`, `branch`, no oracle constructor; every step is charged by `block_runs`/`Runs.seq`.  Prepared rather than computed: `B2`, scratch cells `0..5` (`n, u, B2, rb, gb` and the accumulator bit `ok`), the flat read and genome regions, the window start and the accumulator bit; the constants `1, 2, 58` are program immediates.  All are input data or `O(L)`/`O(1)` preprocessing, allowed by the E43 scope.  R1 adds this list to the E43 `STATUS` quote. |
| (6) The stated loop invariant `SupInv` is a sound and sufficient invariant for the per-start loop of the next packet | **PASS** | Section 6: at the step, `ok' = ok * bit` with `ok <= 1` and `bit <= 1` gives `ok' = 1 ↔ ok = 1 ∧ bit = 1 ↔ (∀ j < i, P j) ∧ P i ↔ ∀ j < i+1, P j`; at the exit `i = L` it gives `ok = 1 ↔ ∀ j : Fin L, P j ↔ smallLinOK = true`, and `ok <= 1` turns the biconditional into `ok = if smallLinOK then 1 else 0`.  One design warning for the next packet: `sBCnt` and `sB2` both resolve to register `23`. |
| (7) Hypotheses of the new endpoints: not stronger than needed, not vacuous; a kernel-checked instance file inhabits them | **PASS** | Section 7: each hypothesis of `supQ24_runs` is used and has a concrete witness: `(n, L, u) = (220000000, 2, 7)` (the gate exactly saturated), `rb = gb = 8`, `B2 = 112`, `i = 0`, `ok = 1`; [verify_506_guard_q25_review_instance.lean](verify_506_guard_q25_review_instance.lean) proves `allHypotheses` and applies `supQ24_runs` (`supQ24_conclusion`); it compiles with `lake env lean` and reports only `[propext, Classical.choice, Quot.sound]`.  `countSmall`, `linD`, `nodeWindow` and `smallOK` stay symbolic; no large `Finset` card and no `List.ofFn` is evaluated. |
| (8) Build and axioms: `lake build --wfail` clean for the module and for `AssemblyP1`; the nine endpoints use only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, `admit` or new axiom; proof-link and headline checkers pass | **PASS** | Section 8: module `9386` jobs and `AssemblyP1` `10066` jobs, both clean with `--wfail`; eight endpoints report `[propext, Classical.choice, Quot.sound]` and `width_ge_128` reports `[propext, Quot.sound]`; no forbidden declaration token; `paper/test-proof-links.py` (12 tests) and `scripts/check-headlines.py` (133 headline statements, 52 MainResults signatures) pass. |
| (9) The note and gap map: E43 stays OPEN; the loop, the `(S)` assembly and the whole-guard assembly are labelled not done; nothing is claimed beyond what is proved | **PASS with repairs R1** | Section 9: E43 keeps `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; the note's table marks (1) PARTIAL and (2)-(4) NOT DONE; the note claims no milestone completion.  R1 updates the review status, the prepared-input list in the `STATUS`, the verifier description and the evidence counts. |
| (10) The verifier: rerun; exact parsing, not substring matching; not vacuous (at least 10 mutations, including statement-level ones) | **PASS with repairs R2** | Section 10: it reruns `OK (2761 checks, 17 mutations rejected)`; it parses instruction lists, code trees, theorem declarations, structures, the register table and the registration list exactly.  An independent probe of 16 mutations caught 10 and let 6 escape before R2 (the `SupInv` bounds, the `memVal` body, a `SupIn` bound, a `SupIn` scratch cell and a register index); after pinning those declarations it catches 16/16. |

## 1. The support conjunction is the conjunction over the starts (item 1)

**Definitions.**  `smallLinOK hn hL hL2 u g r =
decide (∀ w ∈ suppSmall hL g, smallOK hn hL hL2 u g w r = true)`
(`Noisy5BLGuardExact.lean:836-838`) and
`suppSmall hL g = OrientedRigidity.genomeNodes hL g =
Finset.univ.image (nodeWindow hL g)` over `Fin L`
(`Noisy5BLGuardQ7.lean:136-137`, `OrientedRigidity.lean:635-637`), with
`nodeWindow hL g r = fun d : Fin (L-1) => cyc hL g (r.val + d.val)` and
`cyc hL g i = g ⟨i % L, _⟩` (`OrientedRigidity.lean:611-623`).

**Membership.**  `mem_suppSmall` is exactly
`w ∈ suppSmall hL g ↔ ∃ r : Fin L, w = nodeWindow hL g r`
(`Noisy5BLGuardQ7.lean:191-200`), proved by unfolding the image.

**The proof.**  After `unfold smallLinOK` and `decide_eq_true_eq` the two
directions are:
* forward: for `i : Fin L`, `nodeWindow hL g i` is in the support by
  `mem_suppSmall.mpr ⟨i, rfl⟩`;
* backward: for `w ∈ suppSmall`, `mem_suppSmall.mp` gives `⟨i, rfl⟩` and
  the hypothesis at `i` applies.

**Cyclic indexing, duplicates, off-by-one.**  There is no off-by-one: the
starts are `Fin L = {0, ..., L-1}`, the same L starts that
`genomeNodes`/`nodeCount` count and over which the `(L-1)`-window is taken;
the cyclic index appears only inside `nodeWindow` (`(r + d) % L`).  The
image is a `Finset`, so `nodeWindow` need not be injective (the all-zero
candidate is the extreme case): a repeated window contributes one element
to the support, but a conjunction over a set is unchanged by repetitions,
and the iff proof above handles this exactly rather than by cardinality.

**What the loop needs.**  `SupInv.hOKsem` at the exit `i = L` reads
`ok = 1 ↔ ∀ j : Fin L, j.val < L → smallOK ... (nodeWindow hL0 g j) rr = true`,
whose right side is `∀ j : Fin L, smallOK ...`; by the theorem this is
`smallLinOK ... = true`.  This is precisely the theorem the exit case of
the per-start loop consumes, and it is also the form `psiOK`'s `(S)`
conjunct needs.  No repair.

## 2. The scratch-memory lemmas (item 2)

`memVal st a = (st.mem (encode w a)).val` is the natural value of the word
at address `a`.  In `CleanRAMMachine`, `mem : Word w → Word w` and
`Word w = Fin (2^w)`, `load d a` writes `s.mem (s.get a)` into `d`, and
`store a r` writes `s.get r` at address `s.get a` (`CleanRAMMachine.lean`).

* `load_memVal` (`ha : regVal s a = α`, `hm : memVal s α = x`,
  `hx : x < 2^w`) concludes `regVal ((load d a).exec s) d = x`.  The proof
  turns `hm` into `s.mem (encode w α) = encode w x` by `Fin.ext` and
  `encode_exact`, then applies the q2 `load_val`.  The hypothesis
  `hx : x < 2^w` is redundant: `hm` already forces it because
  `s.mem ... : Fin (2^w)`.  It is the same hypothesis `load_val` takes, so
  the API is natural, just not minimal.
* `memVal_store_same` (`ha : regVal s a = α`, `hr : regVal s r = x`)
  concludes `memVal ((store a r).exec s) α = x`; it identifies
  `s.get a = encode w α` and uses `mem_write_same`.  No width hypothesis is
  needed, correctly.
* `memVal_store_other` (`hαβ : β ≠ α`, `hβ : β < 2^w`) concludes
  `memVal ((store a r).exec s) β = memVal s β`; it needs `hβ` for the
  injectivity `encode_ne` of the address, and `_hr` is unused because the
  stored value is irrelevant at another address.

All three are correct; no repair.

## 3. The width bounds (item 3)

`width n L = 16 * W n L` (`CleanRAMArithmetic.lean:18`) and
`W n L = wordBits n L = Nat.log 2 (n * L + L + 2) + 8`
(`CleanTableCost.lean:302`, `CleanScoreWidth.lean:75`), so `W >= 8` always.

* `width_ge_128 : 128 ≤ width n L` is `16 * 8 <= 16 * W`.
* `b2_lt_width {n L} (hW : 35 ≤ W n L) (h17 : L ≤ 17) :
  2 * 56 ^ (L - 1) < 2 ^ width n L`.  `pow59_le_pw hW h17` gives
  `2 * 56^(L-1) <= Pw^3`, and `pw_pow_lt_width` (with `a = 3 < 16`)
  gives `Pw^3 = 2^(3W) < 2^(16W) = 2^width`.  The largest value of
  `2 * 56^(L-1)` is at `L = 17`: `2 * 56^16 =
  18708476716210578622892736512 < 2^94`; the proof's largest intermediate
  is `Pw^3 = 2^(3W)`, which is `< 2^width` and, under the gate, at least
  `2^105`.  The chain `2*56^16 < 2^97 <= Pw^3 < 2^width` is valid.
* `le_pw_lt_width {n L c} (hW : 35 ≤ W n L) (hc : c ≤ Pw n L) :
  c < 2 ^ width n L` is `c <= Pw^1 < 2^width`; the largest `c` is
  `Pw = 2^W`, bounded by `2^width`.

Under the gate `gate_facts` supplies `hW`, and `2 <= L <= 17` is the `(S)`
range; both bounds hold on that whole range.  No repair.

## 4. `supReload_spec` and `supQ24_runs` (item 4)

**The reload block.**  `supReload` is the 11-instruction list
`imm 1, imm 2, imm 58, imm rA18 0, load sN rA18, imm rA18 3, load sRb
rA18, imm rA18 4, load sGb rA18, imm rA18 2, load sB2 rA18`.
`supReload_spec` requires exactly the memory cells it reads
(`memVal st 0 = n`, `2 = B2`, `3 = rb`, `4 = gb`) and that the four values
fit a word; it concludes the seven register values after the block.  The
proof is instruction by instruction: `execBlock_succ`, `imm_val` for the
immediates (with `one_lt_pow_width`, `fiftyEight_lt_pow_width`), and
`load_memVal` for the loads, with `mem_execBlock_of_all` carrying the
unchanged memory cells; the values of untouched registers are carried
across by `regVal_carry`, whose side condition
`((is.take k).drop j).all (fun i => decide (preservesInstr r i)) = true`
is a genuine computation over the concrete instruction list, discharged by
`decide`.  Nothing is assumed about the final memory: `supQ24_runs`
separately proves it with `mem_execBlock_of_all`.

**The costs, recomputed from the programs.**
* `block is` costs `2 * is.length + 1`, so `supReloadCode` costs
  `2*11+1 = 23` (`block_runs`, `supReload_length`).
* `seq` costs `1 + k1 + k2`.
* the q24 stage costs, from `fhatCntDStage_runs`,
  `(24 L^2 + 4 L + 9) + (n (56 L + 22) + 11) + 17 + 2`:
  `cntCode = 24 L^2 + 4 L + 9`, `fhatCode = n (56 L + 22) + 11`,
  `dCode = 17` and two `seq` dispatches.
* total: `1 + 23 + ((24 L^2 + 4 L + 9) + (n (56 L + 22) + 11) + 17 + 2)
  = 24 L^2 + 4 L + n (56 L + 22) + 63`; at `L = 17` this is at most
  `974 n + 7067` (`24*289 + 68 + 63 = 7067`).

The note's table writes the same numbers in a different grouping
(`1 + 23 + (1 + q24 + (1 + fhat + 17))`); it is the same total.

**Genuine composition.**  `hrun0 : Runs supReloadCode st
(execBlock supReload st) 23` and `hrun1 : Runs (cntCode; fhatCode;
block dCode) (execBlock supReload st) t1 K1`, and the conclusion is
`Runs.seq hrun0 hrun1`; no state is skipped and no step is free.

**The final state.**  Of the 14 facts after the `Runs`: `sC` and `sD` are
the conclusions of `fhatCntDStage_runs` (literally `countSmall` at
`nodeWindow hL0 g ⟨i, hi⟩` and `linD` at the same window); `sP`, `sL`,
`sN`, `sRb`, `sGb`, `sOne`, `sTwo`, `sB2` are carried across the q24 stage
by `regVal_of_preserves` with the destination lists checked by `decide`
(`cntCode_preserves`, `fhatCode_preserves`, `preserves_of_dests`); the
accumulator bit `memVal t 5 = ok` uses the memory equality
`t1.mem = (execBlock supReload st).mem = st.mem` (`Runs.mem_eq` on the
store-free q24 code, then `mem_execBlock_of_all`), as do `ReadsFlat`,
`GenomeFlat` and `t.mem = st.mem`.  Nothing is claimed that is not one of
these.

## 5. Genuineness (item 5)

**What is derived.**  The new program in this module is `supReload`
(only `imm` and `load`); the rest is the already-reviewed q24 code.  There
is no oracle constructor in `Runs`, no instruction outside
`CleanRAMMachine.Instr`, and every primitive, `seq` dispatch and block
skip is counted: `block_runs` charges `2k+1` and `Runs.seq` charges one.
`supReload_spec` and `supQ24_runs` are ordinary `Runs` derivations.

**Prepared rather than computed.**
* `B2 = 2 * 56^(L-1)`: a register input (and scratch cell 2); the program
  never builds it.
* scratch cells `0..4`: `n`, `u`, `B2`, `rb`, `gb`.
* the flat read region (`ReadsFlat` at `rb`) and genome region
  (`GenomeFlat` at `gb`), with their bases `rb`, `gb`.
* the window start `i` (the loop counter `sP`).
* the accumulator bit `ok` (scratch cell 5).

The constants `1, 2, 58` are program immediates, not prepared data.  The
multiplicity and the numerator are computed from the prepared data by the
q24 stage.

**Allowed by the E43 statement.**  E43 is the worst-case `O(nL)` runtime in
the cost model, and the scope lock explicitly includes preprocessing and
output.  The reads, the candidate and `n` are input; `B2 = 2*56^(L-1)` is a
function of the known read length `L` alone (`O(L)` preprocessing); the
bases and the flat regions are input layout; the window start and the
accumulator are loop state.  None is a mathematical shortcut: `h` and `B`
are not used, and nothing about the noise is assumed.  What is not yet done
is the *computation* of these values inside the algorithm (the note says
so); that is a task for the next packets, not a hidden oracle in this one.

**Repair R1.**  The note already listed the prepared inputs in Section 2,
but the E43 `STATUS` quote did not.  R1 adds the sentence "The reload
block takes B2, the scratch cells 0..5, the flat read and genome regions,
the window start and the accumulator bit as prepared inputs and computes
none of them." to both the note's `STATUS` and the E43 entry.

## 6. The loop invariant `SupInv` (item 6)

`SupInv hn hL0 hL2 st u B2 rb gb g rr i ok` is: `SupIn` (static facts),
`i <= L`, `sP = i`, `memVal 5 = ok`, `ok <= 1`, and
`hOKsem : ok = 1 ↔ ∀ j : Fin L, j.val < i → smallOK ... (nodeWindow hL0 g j) rr = true`.

**Soundness.**  Each field is a true statement about the state at loop
entry and is preserved by a loop body that (a) leaves `SupIn` true (the
stages are memory-safe and the constants are restored by the reload),
(b) increments `sP` from `i` to `i+1`, and (c) updates the bit.

**The step (paper).**  Let `P j` be `smallOK ... (nodeWindow hL0 g j) rr = true`,
let `ok` be the old bit and `bit` the q22 comparison bit at start `i`
(`hi : i < L`), with `ok <= 1` and `bit <= 1` (the latter from
`linPass_bit`).  Put `ok' = ok * bit`.  Then
`ok' = 1 ↔ ok = 1 ∧ bit = 1` (as `ok, bit <= 1`)
`↔ (∀ j : Fin L, j.val < i → P j) ∧ P i` (the second by the comparison
stage's correctness at the window `⟨i, hi⟩`)
`↔ ∀ j : Fin L, j.val < i+1 → P j`:
the forward direction splits on `j.val < i` or `j.val = i`, and the
backward direction instantiates `j = ⟨i, hi⟩`.  Finally `ok' <= 1`.  The
new `sP = i+1` and the unchanged `SupIn` complete `SupInv ... (i+1) ok'`.

**The exit case.**  The loop exits when the condition register is zero;
from `hi : i <= L` and the loop condition `sP < L` this is `i = L`.
Then `hOKsem` is `ok = 1 ↔ ∀ j : Fin L, j.val < L → P j`, i.e.
`ok = 1 ↔ smallLinOK ... = true` by `smallLinOK_iff_all_starts`
(item 1), and with `ok <= 1`,
`ok = if smallLinOK ... then 1 else 0`.  That is exactly the bit the
`(S)` assembly consumes.

**What the next packet must supply.**  The body must actually produce
`bit <= 1`, `ok' = ok * bit` (or an equivalent update), `sP = i+1` and
`SupIn`; `SupInv` itself needs no change for that.  One warning, not a
defect of `SupInv`: `sBCnt` (`Noisy5BLGuardRAM12.bCnt`) and `sB2`
(`Noisy5BLGuardRAM14.rB2`) both resolve to register `23`.  A `B_w` stage
that loads the multiplicity into `bCnt` overwrites `B2`; since
`SupInv`/`SupIn` keep `B2` in scratch cell 2 and every q24/q22 stage is
memory-safe, the next packet must reload `B2` (or use another register)
before the denominator stage, and should say so.

## 7. Hypotheses of the new endpoints (item 7)

**`supQ24_runs`.**  Its hypotheses are `hn, hL0, hL, st, g, rr, hgate,
hu, h17, B2, rb, gb, hB2def, hGenW, hReadW, inv, hi`.
* `hgate`, `hu`, `h17` are exactly what `gate_facts`/`FhFits` need for the
  width bounds (`n`, `L`, `u`, `nL` fit); `h17` is used for `B2`.
* `hB2def` is needed both for the value of `B2` and for its width
  (`b2_lt_width`).
* `hGenW : gb + L <= 2^width` and `hReadW : rb + n*L + L < 2^width` are
  the address bounds of the flat regions: the genome occupies
  `gb..gb+L-1` and the read/window stage reads at most `L` consecutive
  cells from `rb + i*L` for `i < n`, so the largest address is at most
  `rb + (n-1)L + L - 1 = rb + nL - 1 < rb + nL + L`.  They are not
  stronger than needed, and `hReadW` is the natural `FhFits.hacc`
  consequence.
* `inv` bundles the static facts, the counter and the accumulator
  semantics; `hi : i < L` is the window-start bound used by
  `fhatCntDStage_runs`.

**Non-vacuity.**  [verify_506_guard_q25_review_instance.lean](verify_506_guard_q25_review_instance.lean)
builds one concrete state at `(n, L, u) = (220000000, 2, 7)` (the gate
exactly saturated: `10^7 * 2 * 11 = n`), `rb = gb = 8`, `B2 = 112`,
`i = 0`, `ok = 1`, all-zero reads and genome, scratch memory
`0..5 = n, u, B2, rb, gb, ok` and zero elsewhere.  It proves the packaged
`allHypotheses` and applies `supQ24_runs`, obtaining
`supQ24_conclusion` (the `Runs` of the stated cost leaving `countSmall`,
`linD` and the accumulator bit).  The file compiles with `lake env lean`
and prints only `[propext, Classical.choice, Quot.sound]` for both
theorems.

**Kernel cost.**  `countSmall`, `linD`, `nodeWindow`, `smallOK` and the
read function stay symbolic; only the small register words and scratch
cells are unfolded, and `width 220000000 2 = 576` is the one computed
numeral.  No large `Finset` cardinality and no `List.ofFn` is evaluated;
at `i = 0` the `hOKsem` quantifier is vacuous, so `smallOK` is never
evaluated.

## 8. Build and axioms (item 8)

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM15`: clean, `9386` jobs.
* `lake build --wfail AssemblyP1`: clean, `10066` jobs.
* `#print axioms` of the nine registered endpoints:
  `smallLinOK_iff_all_starts`, `load_memVal`, `memVal_store_same`,
  `memVal_store_other`, `b2_lt_width`, `le_pw_lt_width`, `supReload_spec`,
  `supQ24_runs` report `[propext, Classical.choice, Quot.sound]`;
  `width_ge_128` reports `[propext, Quot.sound]`.  None reports anything
  else.
* No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `implemented_by`, `opaque` or `extern` in the module: the only textual
  occurrences are in the doc comment, which the verifier strips.
* `paper/test-proof-links.py`: 12 tests OK.  `scripts/check-headlines.py`:
  133 explicit theorem statements, 52 MainResults signatures, the
  manuscript ledger covers all 98 numbered results.

## 9. The note and the gap map (item 9)

The E43 entry keeps `LABEL: OPEN` and a `STATUS` that begins "E43 stays
OPEN"; the note's table marks (1) PARTIAL (support-as-starts and the
reload-plus-q24 composition done, the rest of the enumeration not) and
(2)-(4) NOT DONE (the `smallLinOK` loop, the `(S)` assembly, the
whole-guard assembly), and says no milestone completion, `(GUARD)`,
Theorem SG/SP or whole-guard runtime theorem is claimed.  The runtime
arithmetic `24 L^2 + 4 L + n(56 L+22) + 63 <= 974n + 7067` at `L <= 17`
recomputes exactly.  Nothing in the note is claimed beyond what the module
proves.

**Repairs R1 (documentation).**
* the note's Status no longer says that no independent review exists: it
  links this review;
* the `STATUS` quote in the note and in E43 now lists the prepared inputs
  (Section 5);
* the note's verifier description and evidence line are updated to the
  repaired verifier (`OK (2761 checks, 17 mutations rejected)`);
* the E43 `AUDIT`/`AUDIT-STATUS` now quote this review instead of the q24
  one.

## 10. The verifier (item 10)

**Rerun.**  `python3 docs/research/verify_506_guard_q25.py` prints
`OK (2761 checks, 17 mutations rejected)`.

**Exact parsing, not substring matching.**  The script parses
`supReload` as an instruction list, `supReloadCode` as a code tree,
`theorem_signature` cuts each registered declaration at the top-level
`:=` and compares the normalized binders and type with an independent
restatement, `parse_structure` does the same for the structure
declarations, the register aliases are resolved through the q4/q7/q12/q13/q14
tables, and the registration list is matched in order.  The one
substring-style check against the script's own `EXPECTED` constant (the
`∀ i : Fin L` check) was removed in R2: it tested no source text.  The
script checks no proof term; `lake build` does.

**Non-vacuity, independent probe.**  I wrote a separate probe of 16
mutations, deliberately naming auxiliary declarations the packet's own
suite does not name.  Before R2, 6 escaped:

| Mutation | Before R2 | After R2 |
|---|---|---|
| `SupInv`: `j.val < i` -> `j.val ≤ i` | escaped | rejected |
| `SupInv`: `ok ≤ 1` -> `ok ≤ 2` | escaped | rejected |
| `memVal`: address `a` -> `a + 1` | escaped | rejected |
| `SupIn`: `8 ≤ rb` -> `7 ≤ rb` | escaped | rejected |
| register `rA18 : Reg := 18` -> `19` | escaped | rejected |
| `SupIn`: `memVal st 1 = u` -> `memVal st 0 = u` | escaped | rejected |
| the other 10 (statement-level ones on the nine endpoints, cost, `B2` exponent, accumulator bit, memory equality, immediate, load operand, registration order, code tree, `memVal_store_same` statement) | rejected | rejected |

**Repair R2 (`docs/research/verify_506_guard_q25.py`).**  It now pins the
exact resolved index of every register alias of q15, the exact body of
`memVal`, and the exact declarations of `SupIn` and `SupInv`; seven
mutations are added to the suite (10 -> 17).  While adding the register
check I found and fixed a real hole: it first resolved the register table
from the files on disk, so a mutation of the q15 aliases could never be
seen; the table for q15 is now parsed from the source text under test.

**Residual limits** (documented, not defects of the claims): the q13/q14
declarations that q25 imports (`FhFits`, `WinIn`, the q24 code) are not
pinned textually here - their reviews and the kernel proofs cover them;
proof terms are not checked by the verifier.

## Ledger

- **Question.** Are the support-as-starts equivalence, the scratch-memory
  value lemmas, the width bounds, the reload block and its composition
  with the q24 counting/`fhatInt`/numerator stage - the q25 part of the
  `(S)` linear test of #506 milestone 3 - correct, genuine, correctly
  costed and faithfully documented, with a sound loop invariant for the
  next packet, and are the note, the gap map and the verifier faithful and
  non-vacuous?
- **Result.** Yes.  `smallLinOK_iff_all_starts` reduces the support
  conjunction to the `L` starts; the three scratch-memory lemmas hold;
  `width >= 128`, `2*56^(L-1) < 2^width` and `c <= Pw < 2^width` hold on
  the gate range; `supReload_spec` restores the seven constants in 23
  steps and `supQ24_runs` composes it with the q24 stage into one `Runs`
  of `24 L^2 + 4 L + n(56 L + 22) + 63` steps leaving `countSmall` and
  `linD`; `SupInv` is sound and sufficient.  Repairs: R1 (documentation:
  review status, prepared inputs in the `STATUS`, verifier description and
  evidence counts, E43 audit link), R2 (verifier: exact register table,
  `memVal`, `SupIn`, `SupInv`, seven new mutations, and the register table
  parsed from the source under test).  E43 stays OPEN.
- **Epistemic class.** Independent review of kernel-checked Lean and of
  finite scripts: the Lean claims are checked by `lake build --wfail` and
  `#print axioms`; the program, cost and statement claims by exact parsing
  in the Python verifier and by an independent mutation probe; the
  non-vacuity claim by a new kernel-checked instance file.  No new
  mathematical theorem is claimed, and nothing here is a proof of E43.
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 1`; `2 <= L <= 17`
  where the `(S)` branch applies; the gate; the flat regions with the
  address bounds; `i < L`; `B2 = 2 * 56^(L-1)` prepared; the q24 stage
  accepted as reviewed.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM15.lean`;
  `AssemblyP1.lean:2110-2118`;
  [lean-506-guard-q25-506.md](lean-506-guard-q25-506.md);
  [verify_506_guard_q25.py](verify_506_guard_q25.py) (`OK (2761 checks,
  17 mutations rejected)`, plus a 16-mutation independent probe rejected
  16/16 after R2);
  [verify_506_guard_q25_review_instance.lean](verify_506_guard_q25_review_instance.lean);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py` (OK);
  `python3 scripts/check-research-docs.py` (OK).
- **Failed approaches.** (1) In the instance file, `haddr` for the read
  region is not linear for `omega` with `LL` symbolic: it needs
  `i.val * LL <= N * LL` (`Nat.mul_le_mul_right`) as an explicit fact.
  (2) In the first version of the repaired verifier the register table was
  still read from disk rather than from the source under test, so the
  register mutation escaped; the probe found it.
- **Recommended next packet.** The rest of the per-word prefix (`B_w`, the
  threshold numerator, the denominator, the q22 comparison and the
  accumulator update), reloading `B2` after the `B_w` stage because
  `sBCnt = sB2 = 23`, then the loop invariant theorem and the `(S)`
  short-circuit assembly.
- **Branch and commit.** `research/506-s50-leanq25chk-20261218`, based on
  `origin/research/506-s50-leanq25-20261218` (`70ddc336`) with
  `origin/optimal-noisy` (`7b733e94`) merged; the review commits are the
  documentation and verifier repairs R1-R2 plus the instance file, and the
  tip is pushed as `origin/research/506-s50-leanq25chk-20261218`.

## Verdict

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (documentation and verifier; no Lean statement changes); every packet item passes after the repairs, and E43 stays OPEN.

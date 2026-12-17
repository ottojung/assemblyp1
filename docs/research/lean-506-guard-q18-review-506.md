# Independent Lean review of the `xiSum` half of the `(BND)` table build (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R3** (verifier and documentation only; no
Lean statement changes) plus one new kernel-checked evidence file,
[verify_506_guard_q18_review_instance.lean](verify_506_guard_q18_review_instance.lean).
Session 50, 2026-12-17, review branch
`research/506-s50-leanq18chk-20261217`, based on
`origin/research/506-s50-leanq18-20261217` (tip `07947cfd`, which already
contains the merge of `origin/optimal-noisy` at `c6578c1d`; no further
merge was needed and both sides of every gap-map entry are kept).
`git merge-tree` of the branch into `origin/optimal-noisy` reports no
conflict (tree `be143188`). Reviewed packet:
`AssemblyP1/Noisy5BLGuardRAM8.lean`, its registration in
`AssemblyP1.lean` (lines 2030-2035), `docs/research/lean-506-guard-q18-506.md`,
`docs/research/verify_506_guard_q18.py` and the updated E43 gap-map entry.
Exactly `epsilon = 1/20`; no other noise rate is considered. No milestone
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
output). This review changes no goal and considers no other noise rate.

Accepted predecessors read first: the q17 packet
[lean-506-guard-q17-506.md](lean-506-guard-q17-506.md) and its
[review](lean-506-guard-q17-review-506.md) (PASS with repairs R1-R4), and
the q16-q9 notes behind them. The clean operational model is
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`);
`Runs` has no oracle constructor and every primitive, `seq` dispatch and
loop test is charged.

## Item verdicts

| Packet item | Verdict | Evidence |
|---|---|---|
| (1) `xiInd_runs` (15 steps): a genuine `Runs` derivation; the indicators are exactly the boundary indicators of `xiSum` | **PASS** | Section 1: `block_runs` gives `2 * 7 + 1 = 15`; the seven instructions are only `Instr.load` and `Instr.bin` (no `branch`, no `readBit`, no oracle, no free step); the outputs are `i0 = (Y 0 == a ? 1 : 0)`, `i1 = (Y p1 == b ? 1 : 0)` with `p1 = L - (s+1)`, and `xiInt_eq_ite` shows `xiInt` is exactly `(i0 ? 59 : -1) * (i1 ? 59 : -1)`. The second load address `rb + k L + p1` fits by `haddr` and `k < n`. |
| (2) `xiAcc_runs` (19 steps) and `corr_L`: the correction is exact in range; `corr_L` is stated for the values used | **PASS** | Section 2: `19 = 2 * 9 + 1`; all three additions fit by `hbig : acc + 3481 L + L + 3481 L < 2^w`; the subtraction is the machine's saturated `sub`, the conclusion is in `Nat` subtraction, and `xiBody_runs` discharges the range side condition with `Nat.cast_sub hno` before casting to `Int`. `corr_L` is the exhaustive case identity in `Int` for arbitrary propositions `P Q`, in particular the used `P := (Y 0).val = a.val`, `Q := (Y p1).val = b.val`; `c <= 2` and `pm <= 1` come from `ind_pair_le`, `ind_mul_one`. |
| (3) `xiBody_runs` (41 = 1+15+(1+19+5)) and `XiInv` re-established via `xiLSum_take_succ`; the invariant says what the loop needs and the recurrence matches `xiSum` | **PASS** | Section 3: the `41` is the two `Runs.seq` dispatches plus `15 + 19 + 5` of `xiCoord = seq (block xiInd) (seq (block xiAcc) (block xiTail))`; `XiInv` carries every register the body reads plus `ReadsFlat`; the recurrence is `xiLSum_take_succ` at `k = n - i` (valid because `0 < i <= n`), and `xiLSum_ofFn` identifies `xiLSum` over `List.ofFn r` with `xiSum`, the sum `(BND)` uses. |
| (4) `xiLoop_runs` (42 i + 1) and `XiInv.acc_eq_bX` (final `bX = 3481 n L + L xiSum`): exactly the `bX` that q17's `bndAbs`/`bndBody` consume | **PASS** | Section 4: induction on `i`; `Runs.done` costs 1 and each iteration costs `1 + 41`; `acc_eq_bX` turns `3481 L (n-0) + L xiSum` into `bX n L (xiSum ...) = ((bOff n L : Z) + L xiSum).toNat` with `bOff = 3481 n L`; q17's `BTabMem` stores exactly `bX n L (xiSum ...)` at the even table addresses and `bndLoad`/`bndAbs` consume it with the same `bOff`, `3136 n lag` offset and `L xi` scale. |
| (5) Hypotheses `ReadsFlat`, `rb + nL + L < 2^w`, `n >= 1`, `L >= 2`, `u >= 3`, width `"width n L"`: not stronger than the prepared inputs and not vacuous | **PASS** | Section 5: each hypothesis is derived from the gate or is the flat-region placement assumption; `u` does not occur in this stage; new [verify_506_guard_q18_review_instance.lean](verify_506_guard_q18_review_instance.lean) inhabits all of them at `(n, L, u, rb) = (3, 2, 3, 0)`. |
| (6) Build and axioms: `lake build --wfail` clean for the module and for `AssemblyP1`; the new registered endpoints use only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`/`admit`/new axiom; proof-link and headline checkers pass | **PASS** | Section 6: 9379 and 10059 jobs completed; the five `Runs`/`bX` endpoints report exactly the three standard axioms and `corr_L` only `[propext]`; no forbidden declaration; `paper/test-proof-links.py` (12 tests), `scripts/check-headlines.py` (133 headlines, 52 MainResults signatures) and `scripts/check-research-docs.py` pass. |
| (7) The note and gap map: E43 stays OPEN; the lag scan, the driver with table writes, `BTabMem`, the `(S)` branch and the short-circuit assembly are labelled not done; nothing is claimed beyond one coordinate's `xiSum` | **PASS with repairs R2** | Section 7: E43 keeps `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; the note's table, Section 2 and the ledger all mark the same pieces NOT DONE and claim only the `xiSum` word of one coordinate. R2: the note's verifier section described checks the old verifier did not really perform; the `corr_L` axiom sentence said the three axioms where the endpoint reports only `[propext]`; the status and ledger did not cite this review. |
| (8) The verifier: rerun; the 1277 checks test the stated claims and are not vacuous | **PASS with repairs R1** | Section 8: rerun gives `OK: 1277 checks passed`; mutation testing found ten of fourteen module mutations uncaught, because the programs and constants were restated in Python and the boundary-sum loop compared a running total with itself. R1 repairs it: it now parses the exact opcode/operand sequences, the code tree, the `Runs` costs, `K = 42 i + 1`, `xiLSum`, `xiLSum_take_succ`, `59 * 59 = 3481` and `6962 = 2 * 3481`; `OK: 1703 checks passed` and all fourteen mutations are caught. |

## 1. `xiInd_runs` (item 1)

`xiInd` is the seven-instruction block

```
load rTmp rPtr; bin eq rT1 rTmp rA; bin add rAdr rPtr rOff; load rTmp2 rAdr;
bin eq rT2 rTmp2 rB; bin add rC rT1 rT2; bin mul rPm rT1 rT2
```

and `xiInd_runs` returns `Runs (block xiInd) st (execBlock xiInd st) 15`
together with the four register values. The `Runs` derivation is
`block_runs xiInd st`, the induction over the instruction list whose cost
is `2 * length + 1 = 15`; it uses only `Runs.prim`, `Runs.seq` and
`Runs.skip` for the empty tail. Every instruction is a constructor of
`Instr` (`load`, `bin` with `eq`, `add`, `mul`), so there is no hidden
oracle, no instruction outside the model and no cost-free step. The two
loaded letters are the read's first letter at address `rb + k L` and the
letter at `rb + k L + p1`, `p1 = L - (s+1)`; both loads use `ReadsFlat`,
and the address fits because `rb + k L + p1 < rb + n L + L < 2^w`
(`k < n`, `p1 < L`). The outputs are the two indicators of the comparisons
`(Y 0).val = a.val` and `(Y p1).val = b.val`, their sum and product. Those
are exactly the boundary indicators of `xiSum`: `xiInt_eq_ite` proves
`xiInt hL Y s a b = (if (Y ⟨0, hL⟩).val = a.val then 59 else -1) *
(if (Y ⟨L - (s+1), _⟩).val = b.val then 59 else -1)`, and `xiSum` is the
sum of `xiInt` over the reads.

## 2. `xiAcc_runs` and `corr_L` (item 2)

`xiAcc` is the nine-instruction block

```
add rAcc rAcc rC0; eq rTmp rC rZero; mul rTmp rTmp rL; add rAcc rAcc rTmp;
eq rTmp rC rOne; mul rTmp rTmp rL59; sub rAcc rAcc rTmp; mul rPm rPm rC0; add rAcc rAcc rPm
```

with `Runs ... 19` from `block_runs`. **Range.** The three additions are
exact because `hbig : acc + 3481 L + L + 3481 L < 2^w` covers the largest
possible summands (`(c=0) L <= L`, `pm (3481 L) <= 3481 L`). The
subtraction is the machine's saturating `CleanRAMArithmetic.sub`, and the
theorem's conclusion is written in `Nat` subtraction, so it states exactly
the machine's value; the mathematical reading is recovered in
`xiBody_runs`, which proves the side condition
`(c=1 ? 59L : 0) <= acc + 3481 L + (c=0 ? L : 0)` (from `acc >= 0`,
`L >= 1`) and rewrites with `Nat.cast_sub hno` before working in `Int`.
So no saturation or wrap-around is left unaccounted.

`corr_L` is the pure identity

```
(L * (c=0) - 59L * (c=1) + 3481L * (i0 i1)) = L * ((i0 ? 59 : -1) * (i1 ? 59 : -1))
```

with `c = i0 + i1`, `i0 = (P ? 1 : 0)`, `i1 = (Q ? 1 : 0)`, proved by the
four cases on `P Q` and `ring`. It is stated for **arbitrary** `P Q : Prop`,
hence in particular for the values the machine uses,
`P := (Y 0).val = a.val` and `Q := (Y p1).val = b.val`; and `xiInt_eq_ite`
uses the same comparison orientation, so the identity applies to `xiInt`.
The bounds fed to the block are the actual ones: `c <= 2` (`ind_pair_le`)
and `pm <= 1` (`ind_mul_one`).

## 3. `xiBody_runs` and `XiInv` (item 3)

`xiCoord = .seq (block xiInd) (.seq (block xiAcc) (block xiTail))`, and
`xiBody_runs` composes the three `Runs` with `Runs.seq`, costing
`1 + 15 + (1 + 19 + 5) = 41` - the two `seq` dispatches of the tree are
charged (a flat 18-instruction block would cost 37; both are constant per
read).

`XiInv` states `i <= n`, the register values the body needs (`n`, `L`,
`one`, `zero`, `off = L - (s+1)`, `C0 = 3481 L`, `L59 = 59 L`, `a`, `b`,
`i`, `ptr = rb + (n-i) L`, and the accumulator
`(regVal rAcc : Z) = 3481 L (n-i) + L * xiLSum (take (n-i))`), plus
`ReadsFlat st rb r`. That is exactly what the loop body consumes: the
indicator prefix needs `ptr`, `a`, `b`, `off` and `ReadsFlat`; the
accumulator block needs `L`, `L59`, `C0`, `zero`, `one`, the `c`/`pm`
bounds and the accumulator fit; the tail needs `L`, `i`, `one`.

**Recurrence.** For `i > 0`, `k = n - i < n`, so
`xiLSum_take_succ hL s a b r (n-i) hklt` gives
`xiLSum (take (n-i+1)) = xiLSum (take (n-i)) + xiInt (r ⟨n-i, hklt⟩)`,
and `n - (i-1) = n - i + 1`. `xiLSum_ofFn` proves
`xiLSum ... (List.ofFn r) = xiSum ...`, so the invariant's sum is the
`xiSum` of the `(BND)` predicate, not a variant of it.

## 4. `xiLoop_runs` and `XiInv.acc_eq_bX` (item 4)

`xiLoop = .loop rI xiCoord`. The inner induction proves, for every `i'`
and every state satisfying `XiInv ... i'`, `Runs xiLoop s' t K` with
`K = 42 i' + 1` and the final accumulator `bX`. Base: `Runs.done` when
`rI = 0`, cost 1. Step: `Runs.more` (1) plus the 41-step body plus the
rest `42 k + 1`, i.e. `42 (k+1) + 1`. So `i` remaining reads cost
`42 i + 1` steps.

`XiInv.acc_eq_bX` at `i = 0` rewrites `take (n-0) = take n = List.ofFn r`
and `xiLSum_ofFn`, then `bX n L xi = ((bOff n L : Z) + L xi).toNat` with
`bOff n L = 3481 n L`.

**Composition with q17.** `BTabMem` in `Noisy5BLGuardRAM7` stores at
`base + 2j` the word `bX n L (xiSum hL0 r s a b)` and at `base + 2j + 1`
the lag count; `bndLoad` loads the even word into `rX`, and `bndAbs`
computes `Nat.dist xp (3136 n lag + c)` with `c = bOff n L`. So the word
produced by this loop is exactly the `xp` consumed by the reviewed q17
`bndAbs`/`bndBody` blocks: same `3481 n L` offset, same `bX` sign
convention (a `Nat`, `toNat` of the nonnegative `bOff + L xi`), same
`L xi` scale. The two pieces compose as far as the `xiSum` word goes.

## 5. Hypotheses (item 5)

Each hypothesis of `xiLoop_runs` and where it comes from:

* `0 < L` and `L >= 2`: given (`L >= 2` is not needed by this stage).
* `ReadsFlat st rb r` and `rb + nL + L < 2^w`: the flat read region and
  its placement in memory - the same assumption as in the earlier packets
  (the q17 instance assumed `base + 2 GB < 2^width`). Under the gate,
  `nL <= Pw`, so this is just "one more read fits below `2^w`".
* `4 <= 2^w`, `L < 2^w`, `59 L < 2^w`, `3481 L < 2^w`,
  `14000 n L < 2^w`: from the gate. With `Pw = 2^W`, `W >= 1`,
  `nL <= Pw`, `L <= Pw`: `59 < 2^6`, `3481 < 2^12`, `14000 < 2^14`, so
  each product is `< 2^(14+W) < 2^(16 W) = 2^width`.
* `n >= 1`: **not** a hypothesis of `xiLoop_runs`; the body derives
  `1 <= n` from `0 < i <= n`, which is all it needs.
* `u >= 3`: `u` does not occur in this stage's statement at all; the gate
  enters only through the width facts above.

**Non-vacuity.** New
[verify_506_guard_q18_review_instance.lean](verify_506_guard_q18_review_instance.lean)
at `(n, L, u, rb) = (3, 2, 3, 0)`, all-zero reads and memory, `a = b = 0`,
`s = 0`, word width `width 3 2 = 176` (`wordBits 3 2 = 11`): it proves
`width N LL = 176`, the register values of `st`, `ReadsFlat st RB R`, all
six width side conditions and `XiInv st N LL hL0 R sCoord A B RB 0`, and
collects them in `xiLoop_hypotheses`. `#print axioms` reports only
`[propext, Classical.choice, Quot.sound]`.

A large instance is deliberately avoided: an attempt at `n = 140000000`
that forces the kernel to reduce over `List.ofFn` at that length (for
example through `List.sum_replicate` or `List.take_length`) exhausted
the machine's memory. q17's instance avoided this by never computing
anything about `xiSum`; this review's instance avoids it by using a
small concrete `n` and evaluating the three reads.

## 6. Build and axioms (item 6)

With the local `.lake` (build copied from the shared checkout, packages
symlinked, `LEAN_NUM_THREADS=2`, one build at a time):

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM8`: completed (9379 jobs).
* `lake build --wfail AssemblyP1`: completed (10059 jobs).

`#print axioms` of the six new registrations in `AssemblyP1.lean`
(lines 2030-2035):

```
xiInd_runs        [propext, Classical.choice, Quot.sound]
xiAcc_runs        [propext, Classical.choice, Quot.sound]
xiBody_runs       [propext, Classical.choice, Quot.sound]
xiLoop_runs       [propext, Classical.choice, Quot.sound]
XiInv.acc_eq_bX   [propext, Classical.choice, Quot.sound]
corr_L            [propext]
```

`corr_L` uses only `propext`, a subset of the three. A grep of the module
for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
`extern`, `implemented_by` and `opaque` is empty (the verifier checks the
first three). `paper/test-proof-links.py` passes (12 tests),
`scripts/check-headlines.py` passes (133 headline statements, 52
MainResults signatures, all linked) and `python3
scripts/check-research-docs.py` passes.

## 7. The note and the gap map (item 7)

E43 keeps `LABEL: OPEN`, a `NOTE` citing
[lean-506-guard-q18-506.md](lean-506-guard-q18-506.md) §2. Runtime and a
`STATUS` beginning "E43 stays OPEN". The note's table marks the `xiSum`
loop refinement PARTIAL and the `lagCount` scan, the driver with the table
writes, `BTabMem`, the `(S)` branch and the short-circuit assembly NOT
DONE; Section 2 and the ledger repeat it. Nothing is claimed beyond one
coordinate's `xiSum` word: no `lagCount`, no table write, no `BTabMem`,
no `(S)` bit, no assembly, no whole-guard runtime.

Repairs R2 in the note: Section 3 now describes the actual (repaired)
verifier; the endpoint sentence no longer claims the three axioms for
`corr_L`; the status block and epistemic class cite this review; the
branch line records the merged `origin/optimal-noisy` (`c6578c1d`).

## 8. The verifier (item 8)

Rerunning the packet verifier on the packet source gives
`OK: 1277 checks passed`. Its checks are the register table (all indices
below 32 and distinct), the absence of `sorry`/`admit`/`axiom`, the
instruction counts 7/9/2, the block costs `2k+1`, the body cost
`41 = 1 + 15 + (1 + 19 + 5)`, the loop cost identity and `O(nL)`
inequality, the correction identity exhaustively over the indicator
pairs for `1 <= L <= 8`, a boundary-sum loop and an accumulator-bound
sample.

**Weaknesses found by mutation.** Of fourteen module mutations, four
were caught (injected `sorry`; duplicated register index; a dropped
`xiInd` instruction; body cost `41 -> 40`) and ten were **not**:
`xiAcc`'s `.mul rTmp rTmp rL59 -> rL`, `xiTail`'s `.sub -> .add`,
`K = 42 i + 1 -> 43 i + 1`, `xiInd`'s `.add rAdr rPtr rOff -> rPtr rL`,
the invariant's `rC0 = 3481 L -> 3482 L`, `xiInd`'s
`.load rTmp rPtr -> rAcc`, the per-read bound `3481 -> 3482`,
`acc_le`'s `6962 -> 6963`, `xiInd`'s `.eq -> .lt`, and the tail cost
`5 -> 6`. The causes: the instruction lists were only counted (the
opcodes and operands were restated in Python, not compared); the loop
statement `K = 42 i + 1` was only checked as arithmetic in Python; the
boundary-sum loop recomputed the prefix it was comparing; and the
`3481`/`6962` constants were never tied to each other or to the module.

**Repair R1.** The verifier now (a) parses the exact opcode and operand
sequence of `xiInd`, `xiAcc`, `xiTail` and compares them with the intended
program, and checks the code tree `xiCoord` and `xiLoop`; (b) compares
each `Runs` statement's cost with the parsed block cost and checks the
module states `K = 42 i + 1` and the final `bX`; (c) checks `xiLSum` is
the list sum of `xiInt` and `xiLSum_take_succ` is the take-succ recurrence
as stated in the module; (d) checks the per-read bound is `59 * 59`,
exhaustively over all `4^4` boundary letter pairs and attained, that the
correction identity holds on all of them, and that `6962 = 2 * 3481` and
`rC0 = 3481 L` in both the invariant and the accumulator block.

The repaired verifier reports

```
OK: 1703 checks passed
```

and catches all fourteen mutations above.

**Limits.** It checks no proof term and no `Runs` derivation; the
`lake build` covers the Lean statements. It does not tie the `3481` of
`xiInt_natAbs_le` to `mInt`'s `59` by parsing `mInt` itself (it parses
the `59` from `mInt_eq`'s stated normal form).

## Repairs

* **R1** (`docs/research/verify_506_guard_q18.py`): parse the programs,
  the code tree, the `Runs` costs, the loop statement and the `3481` /
  `6962` constants instead of restating them; drop the self-comparing
  boundary-sum loop. Mutation evidence in Section 8.
* **R2** (`docs/research/lean-506-guard-q18-506.md`): Section 3 describes
  the repaired verifier; the `corr_L` endpoint is no longer said to use
  the three axioms; the status and the epistemic class cite this review;
  the branch line records the merge of `origin/optimal-noisy`.
* **R3** (`docs/research/m2-gap-map-506.md`, E43): the `AUDIT` now cites
  this review and the `AUDIT-STATUS` records its verdict; the entry stays
  `LABEL: OPEN`.
* New evidence: `docs/research/verify_506_guard_q18_review_instance.lean`
  (Section 5).

No Lean statement was changed. Two observations that are not defects:
`xiAcc_runs` takes `_hc : c <= 2`, which is unused (the dot-prefixed name
says so), so its docstring's mention of `c <= 2` describes the caller's
knowledge rather than a proof input; and `xiLoop_runs` does not need
`n >= 1` at `i = 0`.

## Verdict

Every packet item passes after the repairs. The indicator prefix is a
genuine 15-step `Runs` derivation whose indicators are exactly the
boundary comparisons of `xiInt`; the accumulator block is exact in range
with the saturation discharged before the `Int` reading; the body
re-establishes an invariant that carries the `xiSum` recurrence; the loop
runs in `42 i + 1` steps and leaves exactly the `bX` that the reviewed
q17 blocks consume; the hypotheses follow from the gate and the flat read
region and are inhabited by a kernel-checked instance; the build is clean
and the endpoints use only the three standard axioms; the note and gap
map keep E43 OPEN and mark the unfinished pieces; and the verifier now
checks the programs and constants it claims to check. E43 stays OPEN: the
`lagCount` scan, the driver and table writes, `BTabMem`, the `(S)` branch
and the short-circuit assembly of `psiOK` are not refined.

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (verifier and documentation only, no Lean statement changes); every packet item passes after the repairs, and E43 stays OPEN.

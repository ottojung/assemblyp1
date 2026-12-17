# Independent Lean review of the `(BND)` coordinate driver (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R3** (verifier and documentation only; no
Lean statement changes) plus one new kernel-checked evidence file,
[verify_506_guard_q20_review_instance.lean](verify_506_guard_q20_review_instance.lean).
Session 50, 2026-12-17, review branch
`research/506-s50-leanq20chk-20261217`, based on
`origin/research/506-s50-leanq20-20261217` (tip `790017ce`) with
`origin/optimal-noisy` merged in (merge `36d0ef01`; both sides of every
gap-map entry kept). `git merge-tree` of this branch into
`origin/optimal-noisy` reports no conflict. Reviewed packet:
`AssemblyP1/Noisy5BLGuardRAM10.lean`, its eleven registrations in
`AssemblyP1.lean` (lines 2045-2055), `docs/research/lean-506-guard-q20-506.md`,
`docs/research/verify_506_guard_q20.py` and the updated E43 gap-map entry.
The q17/q18/q19 halves are not re-reviewed here; their reviews
[q17](lean-506-guard-q17-review-506.md) (PASS with repairs R1-R4),
[q18](lean-506-guard-q18-review-506.md) (PASS with repairs R1-R3) and
[q19](lean-506-guard-q19-review-506.md) (PASS with repairs R1-R3) are read
only where q20 depends on them. Exactly `epsilon = 1/20`; no other noise
rate is considered. No milestone completion, `(GUARD)`, Theorem SG/SP,
whole-guard runtime theorem or general lower bound is claimed, and E43
remains OPEN.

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
[lean-506-guard-q17-506.md](lean-506-guard-q17-506.md), the q18 packet
[lean-506-guard-q18-506.md](lean-506-guard-q18-506.md), the q19 packet
[lean-506-guard-q19-506.md](lean-506-guard-q19-506.md) and their reviews.
The clean operational model is `AssemblyP1/CleanRAMMachine.lean` (`Code`,
`Runs`, `Instr`, `Bin`); `Runs` has no oracle constructor and every
primitive, `seq` dispatch and loop test is charged.

## Verdicts

| Packet item | Verdict | Evidence |
|---|---|---|
| (1) `drvStep` (`42n + 28L + 65`): a genuine `Runs` derivation; every register a later block reads is restored (`rT` in particular); the stored words are exactly the `bX`/`lagCount` values `BTabMem` asks for; no earlier entry is overwritten | **PASS** | Section 1: `42n + 28L + 65 = 1 + (42n + 28L + 51) + 13` from `Runs.seq drvStep` of `preLag_runs` and `storeStep`; only `Instr.imm/mov/bin/store` occur (the q18/q19 loops are `load/bin` trees); `rI = rT = 5` is clobbered by the xi loop and `lagPre` recomputes it as `rJ + 1 = s + 1`; `preLag_preserves` covers every `DrvInv` register; the write is at `base + 2i` and `base + 2i + 1` with `2i + 1 < 2 GB`, and the four `encode_ne` bounds keep every prefix entry `j < i`. |
| (2) `drvLoop_runs` (`(42n+28L+66)(GB-i) + 1`): the invariant says what is needed; the loop covers all `16(L-1)` coordinates; `BTabMem` is proved, not assumed | **PASS** | Section 2: `DrvInv` carries `rS = i`, `rOut = base + 2i`, `rRem = GB - i`, the table prefix and the two flat regions; the induction on `GB - i` (with an explicit `k <= GB` bound) gives `(1 + 65) k + 1` and ends at `DrvInv ... (GB L)`; `GB L = |Fin (GB L)| = 16(L-1) = (L-1) * 4 * 4`; `DrvInv.btab` at `i = GB` is `BTabMem`, whose entries were written in `storeStep`, not assumed. |
| (3) `bndStage_runs` (`(42n+28L+114) GB + 25`, output `wOK = 1` iff `bndConjOK`): the composition with q17's `bndLoop_runs` is real (`BTabMem` is no longer a prepared input); `bndConjOK` is literally the `(BND)` conjunct `psiOK` uses | **PASS** | Section 3: `bndStage = .seq drvLoop (.seq (block bndSetup) bndLoop)`; `invB : BLoopInv t2 ... 0 1` is built with `htab2 := inv1.btab rfl : BTabMem t2 base hL0 g r`, and `bndLoop_conj` consumes it; `wOK` is q17's `rOK`, `bndConjOK` is `AssemblyP1.Noisy5BLGuardExact.bndConjOK` (the constant at `Noisy5BLGuardExact.lean:877` inside `psiOK`), and the cost is `1 + K1 + (1 + 21 + K3) = (42n + 28L + 114) GB + 25`. |
| (4) `bndStage_cost_le` (`<= 2944 nL + 25` under the gate): recompute the constant; the gate hypothesis is the one the prepared inputs give | **PASS** | Section 4: `(42n+28L+114) GB <= (70n+114) * 16L = 1120 nL + 1824 L <= 2944 nL` for `L <= n`; the exact certificate `2944 nL - (42n+28L+114) * 16(L-1) = 448L(n-L) + L(1824n-1376) + 672n + 1824` is termwise nonnegative for `n >= L >= 2`; the gate gives `L <= n` because `1 <= 10^7 (u + ceilLog2 L + 3)`, as `stageCost_le` derives inline. The module takes `L <= n` directly (a packaging remark, not a defect). |
| (5) Hypotheses not stronger than needed and not vacuous | **PASS** | Section 5: new [verify_506_guard_q20_review_instance.lean](verify_506_guard_q20_review_instance.lean) at `(n, L, u, base, rb, gb) = (140000000, 2, 3, 0, 32, 280000032)`, width `576`, all-zero reads/genome/memory: it proves the gate (saturated), the layout, `DrvFits` through `drvFits_of_gate`, `DrvInv` at `i = 0`, applies `drvStep`, `drvLoop_runs`, `DrvInv.btab` (`BTabMem`) and `bndStage_runs`; all five endpoints report only `[propext, Classical.choice, Quot.sound]`. |
| (6) Build and axioms: `lake build --wfail` clean for the module and for `AssemblyP1`; the eleven endpoints use only the three standard axioms; no `sorry`/`admit`/new axiom; proof-link and headline checkers pass | **PASS** | Section 6: `9381` and `10061` jobs completed; all eleven endpoints report exactly `[propext, Classical.choice, Quot.sound]`; the nine forbidden-declaration grep is empty; `paper/test-proof-links.py` (12 tests), `scripts/check-headlines.py` (133 headlines, 52 MainResults signatures) and `scripts/check-research-docs.py` pass. |
| (7) The note and gap map: E43 stays OPEN; the `(S)` branch and the short-circuit assembly are labelled not done; nothing is claimed beyond the `(BND)` stage | **PASS with repairs R2** | Section 7: E43 keeps `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; the note's table, Section 2 and the ledger mark `(S)` and the assembly NOT DONE and claim only the `(BND)` stage. R2: the ledger cited a nonexistent Lean commit `0c43f022` (the module commit is `9bc5ab3c`, the note/verifier commit `790017ce`); the status and epistemic class did not cite this review; Section 3 described the old verifier. |
| (8) The verifier: rerun; the checks test the stated claims by exact parsing, not substring matching, and are not vacuous | **PASS with repairs R1** | Section 8: rerun gives `OK: 28806 checks passed, 12 mutations rejected`; the programs, code trees, costs, the bound certificate, the coordinate bijection and the address disjointness are parsed exactly, but the statements were not. A probe of 18 further applicable mutations left 13 uncaught (the `DrvInv`/`DrvFits` fields, the `drvLoop_runs`/`bndStage_runs`/`storeStep` conclusions, `preLag_runs`' memory, `lagPre_runs`' `rT`, the `bndStage_cost_le` signature, `GB_le_mul`, `coordSlice_runs`, `hS0`, ...). R1 adds exact statement checks and fourteen built-in mutations; it now reports `OK: 29404 checks passed, 26 mutations rejected`, and all 18 further mutations are caught. |

## 1. `drvStep` (item 1)

The driver body is `drvBody = .seq preLag (block storeAdv)` with
`preLag = .seq (block coordSlice) (.seq (block xiPre) (.seq xiLoop
(.seq (block lagPre) lagLoop)))`. `drvStep` composes `preLag_runs` and
`storeStep` with one `Runs.seq`:

```
1 + (42 n + 28 L + 51) + 13 = 42 n + 28 L + 65.
```

**The derivation is genuine.** Every instruction of the six new blocks is a
constructor of `Instr`: `imm`, `mov`, `bin` (`div`, `mod`, `add`, `sub`,
`mul`) or `store` (Section 5 of the module). `xiLoop` and `lagLoop` are the
q18/q19 code trees made of `load` and `bin`. There is no `branch`, no
`readBit`, no oracle and no `Runs.skip` used to hide a step: the blocks are
closed by `block_runs` (`2k+1` for `k` instructions, an induction over
`Runs.prim`, `Runs.seq` and the charged `Runs.skip` of the empty tail), and
the nests by `Runs.seq`/`Runs.more`/`Runs.done`, each charged.

**Register discipline.** At the start of a body the driver has `rS = i`,
`rOut = base + 2i`, `rRem = GB - i` and the constants of `DrvInv`.
`coordSlice` writes `rJ = s`, `rP = a`, `rQ = b`; `xiPre` writes `rOff`,
`rA`, `rB`, `rI`, `rPtr`, `rAcc`. q18's `rI` is register 5, which is q17's
`rT` (`Noisy5BLGuardRAM8.lean:51`, `Noisy5BLGuardRAM7.lean:168`), so the xi
loop destroys the lag `t`; `lagPre` starts with `rT := rJ + rOne = s + 1`
and then sets `rA = b`, `rB = a`, `rP = 0`, `rQ = (s+1) % L`, `rJ = L`,
`rCnt = 0`, which is the start state of q19's scan. `preLag_preserves`
(the `invRegList` registers, including `rL`, `rOne`, `rN`, `rZero`, `rC0`,
`rL59`, `rBase`, `rRb`, `rGb`, `rAi`, `rBi`, `rTwo`, `rS`, `rOut`, `rRem`)
and the loop-preservation lemmas show nothing a later block reads is stale:
`storeAdv` reads `rOut`, `rAcc`, `rCnt`, `rS`, `rRem`, `rOne`, and the next
iteration's `coordSlice`/`xiPre` rewrite everything else they read.

**The stored words.** `xiLoop_runs` at `i = n` leaves
`rAcc = bX n L (xiSum hL0 r s a b)` and `lagScan_runs` leaves
`rCnt = lagCount hL0 g (s+1) b a`. `BTabMem` asks exactly
`bX n L (xiSum hL0 r (coordAt L j).1 (coordAt L j).2.1 (coordAt L j).2.2)`
and `lagCount hL0 g ((coordAt L j).1.val + 1) (coordAt L j).2.2
(coordAt L j).2.1` at `base + 2j` and `base + 2j + 1`; `preLag_runs` proves
`coordAt L ⟨i, hi⟩ = (s, a, b)` by construction, so the two sides are the
same term.

**No earlier entry is overwritten.** At `i < GB` the writes are at
`base + 2i` and `base + 2i + 1`; both are below `base + 2 GB <= rb` and, with
`i < GB`, below `2^w` (`storeStep`'s `hOut0`, `hOut1`). A prefix entry
`j' < i` has addresses `base + 2j' < base + 2i` and
`base + 2j' + 1 < base + 2i`, so the four pairs are distinct as naturals,
and `encode_ne` (injectivity below `2^w`) keeps the old contents. Reads and
genome are disjoint by `hDisjR`/`hDisjG`.

## 2. `drvLoop_runs` (item 2)

`DrvInv st ... i` carries the fifteen register facts, `i <= GB L`, the
table prefix `forall j < i` with the two `BTabMem` words, `ReadsFlat` and
`GenomeFlat`. That is exactly what `drvStep` consumes (plus `DrvFits`) and
what the final `BTabMem` needs. The proof is an induction on
`k = GB - i`, with the explicit bound `k <= GB` (needed for
`(GB - (k+1)) + 1 = GB - k`); the base is `Runs.done` on `rRem = 0`, the
step is `Runs.more` (`regVal rRem != 0`) plus the 65-step body plus the rest:

```
K = 1 + (42 n + 28 L + 65) + ((42 n + 28 L + 66) k + 1)
  = (42 n + 28 L + 66) (k + 1) + 1.
```

The number of coordinates is `GB L = 16(L-1)`: `Fin (GB L)` has that many
elements, and `coordAt` is the bijection onto `Fin (L-1) x DNA x DNA`
(`(L-1) * 4 * 4`). At `i = GB` the prefix covers every coordinate, and
`DrvInv.btab` gives `BTabMem`. `BTabMem` is not an input of
`drvLoop_runs`: the `hTab` field is built by `storeStep` from the writes.

## 3. `bndStage_runs` (item 3)

`bndStage = .seq drvLoop (.seq (block bndSetup) bndLoop)`. With
`inv0 : DrvInv st ... 0` (start registers `rS = 0`, `rOut = base`,
`rRem = GB`), `drvLoop_runs` gives `DrvInv t1 ... (GB L)`; `bndSetup`
moves the constants into q17's registers (in particular `wT = bT L u`,
`wDen = bDen n L`, `wC = bOff n L`, `wPtr = base`, `wRem = GB L`,
`wOK = 1`, `wOne = 1`); `DrvInv.btab` turns the table prefix into
`BTabMem t2 base hL0 g r` (the `bndSetup` block does not write memory), and
`invB : BLoopInv t2 n L u base g r hL0 0 1` is assembled with that field.
Then q17's `bndLoop_conj` runs the walk. So the composition is real:
q17's invariant still has a `htab` field, but here it is proved, not
prepared.

The cost is `1 + K1 + (1 + 21 + K3)` with `K1 = (42n + 28L + 66) GB + 1`
and `K3 = 48 GB + 1`, i.e. `(42n + 28L + 114) GB + 25`.

The output bit: `wOK` is q17's `rOK`, `bndLoop_conj` concludes
`regVal t rOK = 1 ↔ bndConjOK hn hL0 u g r = true`, and `bndConjOK` is the
same constant used in `psiOK` (`Noisy5BLGuardExact.lean:877`), not a local
look-alike.

## 4. `bndStage_cost_le` (item 4)

```
(42 n + 28 L + 114) * GB L + 25 <= 2944 * n * L + 25
```

Under `L <= n`: `GB L <= 16 L`, so
`(42n + 28L + 114) GB <= (70n + 114) * 16L = 1120 nL + 1824 L`, and
`1824 L <= 1824 nL` gives `2944 nL`. The exact certificate
`2944 nL - (42n+28L+114) * 16(L-1) = 448L(n-L) + L(1824n-1376) +
672n + 1824` is termwise nonnegative for `n >= L >= 2` (the verifier checks
it at `n <= 59` and the identity symbolically).

The hypothesis is `L <= n`, not `gate L u n = true`. The gate
`10^7 L (u + ceilLog2 L + 3) <= n` gives `L <= n` because
`1 <= 10^7 (u + ceilLog2 L + 3)`; `stageCost_le` derives it inline. The
q20 module states the arithmetic fact directly, which is weaker than the
gate and therefore not a strengthening; it is the same packaging as
`lagScan_cost_le` (q19).

## 5. Hypotheses (item 5)

The new instance file uses `(n, L, u) = (140000000, 2, 3)`, `base = 0`,
`rb = 2 * GB 2 = 32`, `gb = rb + nL = 280000032`, `w = width n L = 576`,
all-zero reads and genome and the constant-zero memory. It proves:

* the gate, exactly saturated: `10^7 * 2 * (3 + 1 + 3) = 140000000 = n`;
* the layout `rb + nL + L < 2^w`, `gb + L <= 2^w`, `base + 2 GB < 2^w`,
  `base + 2 GB <= rb`, `rb + nL <= gb`;
* `DrvFits` from `drvFits_of_gate` (so the gate-to-fits link is exercised,
  not restated);
* `DrvInv st ... 0` with the fifteen register values (the table-prefix
  clause is vacuous at `i = 0`);
* the conclusions of `drvStep`, `drvLoop_runs`, `DrvInv.btab` (`BTabMem`)
  and `bndStage_runs`.

`#print axioms` of the five instance endpoints reports only
`[propext, Classical.choice, Quot.sound]`; no large `Finset` or
`List.ofFn` is evaluated. So no hypothesis of `drvStep`, `drvLoop_runs` or
`bndStage_runs` is vacuous. Each is either a register assignment the driver
performs, the flat-region placement (`ReadsFlat`, `GenomeFlat`, the layout),
or a word fit that follows from the gate.

## 6. Build and axioms (item 6)

With the local `.lake` (build copied from the shared checkout, packages
symlinked, `LEAN_NUM_THREADS=1`, one build at a time):

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM10`: completed (9381 jobs).
* `lake build --wfail AssemblyP1`: completed (10061 jobs).

The q20 module needs about 6-8 GB to elaborate; single-threaded peaks of
6.2-8.0 GB were observed across runs (the q18 import alone needs more than
4 GB, as the packet says). The builds were run alone on the 15 GB machine
and completed without OOM; the 6 GB target was exceeded by the module
itself, which is a fact about the module, not a flag.

`#print axioms` of the eleven registrations in `AssemblyP1.lean`
(lines 2045-2055):

```
coordSlice_runs     [propext, Classical.choice, Quot.sound]
xiPre_runs          [propext, Classical.choice, Quot.sound]
lagPre_runs         [propext, Classical.choice, Quot.sound]
storeAdv_runs       [propext, Classical.choice, Quot.sound]
preLag_runs         [propext, Classical.choice, Quot.sound]
storeStep           [propext, Classical.choice, Quot.sound]
drvStep             [propext, Classical.choice, Quot.sound]
drvLoop_runs        [propext, Classical.choice, Quot.sound]
bndSetup_runs       [propext, Classical.choice, Quot.sound]
bndStage_runs       [propext, Classical.choice, Quot.sound]
bndStage_cost_le    [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
`extern`, `implemented_by` or `opaque` occurs in the module (grep empty;
the verifier checks all nine). `paper/test-proof-links.py` passes (12
tests), `scripts/check-headlines.py` passes (133 headline statements, 52
MainResults signatures, all linked) and
`python3 scripts/check-research-docs.py` passes.

## 7. The note and the gap map (item 7)

E43 keeps `LABEL: OPEN`, a `NOTE` citing
[lean-506-guard-q20-506.md](lean-506-guard-q20-506.md) §2. Runtime and a
`STATUS` beginning "E43 stays OPEN". The note's table marks the `(S)`
branch and the short-circuit assembly NOT DONE, and Section 2 and the
ledger say only the `(BND)` stage is assembled. Nothing is claimed beyond
it: no `(S)` bit, no whole-guard `Runs`, no whole-guard runtime, no general
lower bound.

Repairs R2 in the note:

* The ledger's `Lean commit: 0c43f022` does not exist in the repository;
  the module commit is `9bc5ab3c` and the note/verifier/E43 commit is
  `790017ce`.
* The status block and the ledger's epistemic class now cite this review
  instead of "no independent review".
* Section 3 now describes the repaired verifier (exact statement checks)
  and its mutation suite.

The E43 entry is updated in R3: its `AUDIT` cites this review and its
`AUDIT-STATUS` records the verdict below, replacing the q19 audit quote
(the entry format allows one `AUDIT`/`AUDIT-STATUS` field; the q19 quote
remains on `origin/optimal-noisy` and in the merged history). The `LABEL`
stays `OPEN`.

## 8. The verifier (item 8)

Rerunning the packet verifier gives
`OK: 28806 checks passed, 12 mutations rejected`. What it did check
exactly: the register tables of q18 and q17 (indices below 32, pairwise
distinct within each module), the local `w*` aliases, the exact
opcode/operand sequence of `coordSlice`, `xiPre`, `lagPre`, `storeAdv`,
`bndSetup`, the exact code trees `preLag`, `drvBody`, `drvLoop`,
`bndStage`, every stated `Runs` cost as an exact polynomial recomputed from
the parsed trees, the predecessor loop costs `42i+1`, `28j+1`,
`48(GB-i)+1` parsed from q18/q19/q17, the `2944` bound with its polynomial
certificate, the coordinate bijection at `L = 2..8`, the table-address
disjointness, and the nine forbidden declarations.

**What it did not check: the statements.** A scratch harness (a copy of the
tree, one textual mutation at a time) tried 21 further mutations, of which
18 apply exactly once: 13 escaped the original verifier - the two `DrvInv.hTab` words, `DrvInv.btab`'s base, the `drvLoop_runs` conclusion
(`GB` to `GB-1`), the `bndStage_runs` output bit (`true` to `false`, `1` to
`0`), `storeStep`'s index, `preLag_runs`' memory conclusion, `lagPre_runs`'
`rT`, `bndStage_cost_le`'s `L <= n`, `GB_le_mul`, `coordSlice_runs`' `rJ`
and `DrvFits.hBig`.

**Repair R1.** The verifier now parses and compares exactly (normalized
whitespace): the full field dictionaries of `DrvInv` (including the two
`BTabMem` words) and `DrvFits`; the conclusions of `preLag_runs`,
`drvStep`, `storeStep`, `drvLoop_runs`, `bndStage_runs` and `DrvInv.btab`;
the `bndStage_cost_le` signature `L <= n`; `GB_le_mul`; `bX_le`; the
conjuncts of `coordSlice_runs`, `xiPre_runs`, `lagPre_runs`,
`storeAdv_runs` and `bndSetup_runs`; and the `bndStage_runs` start
registers `rS = 0`, `rOut = base`, `rRem = GB`. Fourteen of these
mutations are added to the built-in suite.

The repaired verifier reports

```
OK: 29404 checks passed, 26 mutations rejected
```

and all 18 further mutations are now caught (the last one, `hS0`, only
after the start-state check).

**Limits.** It checks no proof term and no `Runs` derivation; the
`lake build` covers the Lean statements. It does not check the
`AssemblyP1.lean` registration list. The exhaustive parts recompute the
mathematics in Python and are tied to the Lean definitions by the parsed
text.

## Repairs

* **R1** (`docs/research/verify_506_guard_q20.py`): parse and check the
  invariant fields and the key conclusions exactly, and add the
  corresponding built-in mutations; `28806/12` becomes `29404/26`.
  Mutation evidence in Section 8.
* **R2** (`docs/research/lean-506-guard-q20-506.md`): the nonexistent Lean
  commit `0c43f022` corrected to `9bc5ab3c` (module) and `790017ce`
  (note/verifier/E43); the status and epistemic class cite this review;
  Section 3 describes the repaired verifier.
* **R3** (`docs/research/m2-gap-map-506.md`, E43): the `AUDIT` cites this
  review and the `AUDIT-STATUS` records its verdict; the entry stays
  `LABEL: OPEN`.
* New evidence: `docs/research/verify_506_guard_q20_review_instance.lean`
  (Section 5).

No Lean statement was changed.

## Verdict

Every packet item passes after the repairs. `drvStep` is a genuine
`Runs` derivation of `42n + 28L + 65` steps that restores `rT` after the xi
loop, stores exactly the two `BTabMem` words at fresh addresses and
re-establishes the driver invariant; `drvLoop_runs` iterates it over all
`16(L-1)` coordinates to `BTabMem` in `(42n+28L+66)(GB-i) + 1` steps;
`bndStage_runs` composes the driver with q17's walk (the table is built, not
prepared) into `(42n+28L+114) GB + 25` steps whose output bit is the same
`bndConjOK` that `psiOK` uses; the `2944` constant recomputes under the
gate's `L <= n`; every hypothesis is inhabited by a kernel-checked instance;
the build is clean and the eleven endpoints use only the three standard
axioms; the note and gap map keep E43 OPEN and mark the unfinished pieces;
and the verifier now checks the statements it claims to check. E43 stays
OPEN: the `(S)` branch and the short-circuit assembly of `psiOK` are not
refined.

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (verifier and documentation only, no Lean statement changes); every packet item passes after the repairs, and E43 stays OPEN.

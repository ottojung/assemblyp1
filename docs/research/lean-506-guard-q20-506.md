# Operational word-RAM refinement of the guard's `(BND)` table build: the coordinate driver (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM10.lean`, the coordinate driver of the `(BND)`
table build composed with the table walk**.  Independently reviewed in
[lean-506-guard-q20-review-506.md](lean-506-guard-q20-review-506.md)
(PASS with repairs R1-R3, verifier and documentation only).  Session 50,
2026-12-17, branch
`research/506-s50-leanq20-20261217`, based on
`origin/research/506-s50-leanq19chk-20261217` (tip `a0dc2f3a`) with
`origin/optimal-noisy` merged in.  Exactly `epsilon = 1/20`; no other noise
rate is considered.  No milestone completion, `(GUARD)`, Theorem SG/SP,
whole-guard runtime theorem or general lower bound is claimed, and **E43
remains OPEN** (Section 2).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q17-506.md](lean-506-guard-q17-506.md) (the
table walk), [lean-506-guard-q18-506.md](lean-506-guard-q18-506.md) (the
`xiSum` word) and [lean-506-guard-q19-506.md](lean-506-guard-q19-506.md)
(the `lagCount` word).  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`).

Companion finite verifier:
[verify_506_guard_q20.py](verify_506_guard_q20.py) (standard library only;
exact integer arithmetic; no randomness; it parses the Lean programs and
costs instead of restating them).

## 0. Result

The `(BND)` table stores two words per coordinate `j : Fin (GB L)`,
`GB L = 16 (L-1)`:

* `bX n L xiSum = 3481 n L + L * xiSum`, computed by q18's `xiLoop`
  (`42 n + 1` steps), and
* `lagCount hL g (s+1) b a`, computed by q19's `lagLoop` (`28 L + 1`
  steps),

and q17's `bndLoop` walks it in `48 (GB) + 1` steps.  q17's `bndLoop_runs`
took `BTabMem` as a prepared input of its invariant; this packet builds the
table with a fixed program and discharges that input.

| Packet item | State in this note |
|---|---|
| (1) the coordinate driver over all `16(L-1)` coordinates, restoring every register the later blocks read (`rT` in particular), storing the two words, cost `O(nL)` with an exact constant, `BTabMem`, and one `(BND)` stage derivation with the output of `psiOK`'s `(BND)` conjunct | **DONE for `(BND)`**: `coordSlice_runs` (13), `xiPre_runs` (15), `lagPre_runs` (17, `rT = s+1`), `storeAdv_runs` (13), `preLag_runs` (`42 n + 28 L + 51`), `storeStep`, `drvStep` (`42 n + 28 L + 65`), `drvLoop_runs` (`(42 n + 28 L + 66)(GB - i) + 1`), `DrvInv.btab` (`BTabMem` at `i = GB`), `bndSetup_runs` (21), `bndStage_runs` (`(42 n + 28 L + 114) GB + 25`, output `wOK = 1 ↔ bndConjOK = true`) and `bndStage_cost_le` (`<= 2944 n L + 25`). |
| (2) the `(S)` branch, same standard | **NOT DONE**.  The small-`L` test `SconjSmall` (`gateSmall`, `UMsmall`, `smallLinOK` over `suppSmall`) is not refined operationally. |
| (3) short-circuit assembly of all refined stages (`vum`, `prim`, `gate`, `Q`, `BND`, `S`) into one `Runs` for the whole guard with output `psiOK` | **NOT DONE**.  Only the `(BND)` stage is assembled here. |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`): `coordSlice_runs`, `xiPre_runs`,
`lagPre_runs`, `storeAdv_runs`, `preLag_runs`, `storeStep`, `drvStep`,
`drvLoop_runs`, `bndSetup_runs`, `bndStage_runs`, `bndStage_cost_le`.
Supporting module-checked (not separately registered) endpoints include
`DrvFits`, `DrvInv`, `DrvInv.btab`, `bX_le`, `GB_le_mul`, the loop
preservation lemmas `xiLoop_preserves`/`lagLoop_preserves`/
`preLag_preserves`, the memory-safety lemmas `xiLoop_memSafe`/
`lagLoop_memSafe`/`preLag_memSafe`, and `drvFits_of_gate`.

## 1. The program

The driver is a loop over `rRem` coordinates.  At step `i` the registers are

* `rS = i` (coordinate index), `rOut = base + 2i` (table write pointer),
  `rRem = GB - i` (coordinates remaining);
* the persistent constants `rN = n`, `rL = L`, `rOne = 1`, `rZero = 0`,
  `rC0 = 3481 L`, `rL59 = 59 L`, `rBase = base`, `rRb = rb` (read region),
  `rGb = gb` (genome region), `rTwo = u`, `rAi = bT L u`,
  `rBi = bDen n L`.

The body is `drvBody = .seq preLag (block storeAdv)` with
`preLag = .seq (block coordSlice) (.seq (block xiPre) (.seq xiLoop
(.seq (block lagPre) lagLoop)))`.  In order:

* `coordSlice` (6 instructions) splits the index:
  `s = i / 16`, `a = (i % 16) / 4`, `b = (i % 16) % 4 = i % 4`, using two
  immediate constants and exact word division and remainder;
* `xiPre` (7 instructions) sets `rOff = L - (s+1)`, `rA = a`, `rB = b`,
  `rI = n`, `rPtr = rb`, `rAcc = 0` and runs q18's `xiLoop`, which leaves
  `bX n L (xiSum ...)` in `rAcc` in `42 n + 1` steps;
* `lagPre` (8 instructions) re-establishes the lag registers.  Since q18's
  `rI` **is** q17's `rT` (register 5), the xi loop has destroyed `t`; the
  block recomputes `rT = s+1` from `rS`, sets `rA = b`, `rB = a`, `rP = 0`,
  `rQ = (s+1) % L`, `rJ = L`, `rCnt = 0`, and runs q19's `lagLoop`, which
  leaves `lagCount hL g (s+1) b a` in `rCnt` in `28 L + 1` steps;
* `storeAdv` (6 instructions) stores `rAcc` at `rOut`, advances `rOut`,
  stores `rCnt`, advances `rOut` again, increments `rS` and decrements
  `rRem`.

The layout is `base + 2 GB <= rb` and `rb + n L <= gb`: the table is
disjoint from both flat input regions, so the writes never disturb
`ReadsFlat` or `GenomeFlat`.

The invariant `DrvInv st ... i` says: the register constants above, the
table prefix `forall j < i, st.mem (base + 2j) = bX ... and
st.mem (base + 2j + 1) = lagCount ...`, `ReadsFlat` and `GenomeFlat`.
`DrvInv.btab` at `i = GB` is exactly q17's `BTabMem`.  `storeStep` adds
entry `i` while preserving entries `j < i` (their addresses differ from
`base + 2i` and `base + 2i + 1`), and `drvLoop_runs` iterates it.

After the driver, `bndSetup` (10 instructions) moves the constants into
q17's walk registers (`wT = bT`, `wDen = bDen`, `wU = u`, `wC = bOff`,
`wPtr = base`, `wRem = GB`, `wOK = 1`, `wOne = 1`) and q17's `bndLoop`
walks the table.  The `(BND)` stage is
`bndStage = .seq drvLoop (.seq (block bndSetup) bndLoop)`.

## 2. Runtime

What is refined operationally, with exact `Runs` derivations:

| Piece | Cost |
|---|---|
| `coordSlice` (6) | `13 = 2*6 + 1` |
| `xiPre` (7) | `15 = 2*7 + 1` |
| `xiLoop` | `42 n + 1` (q18) |
| `lagPre` (8) | `17 = 2*8 + 1` |
| `lagLoop` | `28 L + 1` (q19) |
| `storeAdv` (6) | `13 = 2*6 + 1` |
| `drvBody` | `42 n + 28 L + 65` (five `seq` dispatches included) |
| `drvLoop` for `GB - i` coordinates | `(42 n + 28 L + 66)(GB - i) + 1` |
| `bndSetup` (10) | `21 = 2*10 + 1` |
| `bndLoop` | `48 GB + 1` (q17) |
| `bndStage` from `i = 0` | `(42 n + 28 L + 114) GB + 25` |

Under the gate `L <= n`, `GB = 16(L-1) <= 16 L`, so

`(42n + 28L + 114) GB + 25 <= (70n + 114) * 16 L + 25
 = 1120 nL + 1824 L + 25 <= 2944 nL + 25`,

which is `O(nL)`; the exact constant is `2944` (`bndStage_cost_le`).
Every primitive, `seq` dispatch and loop test is charged; the two nested
loops are the `Runs` derivations of q18 and q19, and the driver's own loop
adds one test per coordinate plus one final test.

What is **not** proved: the `(S)` branch and the short-circuit assembly of
all stages into one `Runs` for the whole guard.  Only `(BND)` is assembled.

STATUS: <<E43 stays OPEN: this packet refines the coordinate driver of the (BND) table build end to end - for each of the 16(L-1) coordinates it runs q18's xiSum loop and q19's lagCount scan (recomputing rT = s+1 after the xi loop, since q18's rI is q17's rT), stores the two words at base + 2j and base + 2j + 1, proves the resulting memory is BTabMem, and composes with q17's bndLoop into one (BND) stage derivation in (42 n + 28 L + 114) GB + 25 steps (at most 2944 nL + 25 under the gate) whose output bit is the (BND) conjunct bndConjOK of psiOK - but the (S) branch and the short-circuit assembly of psiOK are not refined, so the whole-guard O(nL) runtime is not proved.>>

## 3. What the verifier checks

[verify_506_guard_q20.py](verify_506_guard_q20.py) parses the module and
checks with exact integer arithmetic:

* the register scope of the two source modules (`Reg = Fin 32`, pairwise
  distinct) and the local `(BND)` aliases against q17's registers;
* the exact opcode and operand sequence of `coordSlice`, `xiPre`, `lagPre`,
  `storeAdv` and `bndSetup`, and the exact code trees `preLag`, `drvBody`,
  `drvLoop` and `bndStage` (a small parser, not a substring search);
* the `Runs` costs stated in the module against the parsed programs
  (`2 k + 1` for a `k`-instruction block, `42 n + 1`, `28 L + 1`,
  `42 n + 28 L + 51`, `42 n + 28 L + 65`, `(42 n + 28 L + 66)(GB - i) + 1`,
  `(42 n + 28 L + 114) GB + 25`), as exact polynomials in `n`, `L`, `GB`;
* the exact statements: the full `DrvInv` field dictionary (including the
  two `BTabMem` words at `base + 2j` and `base + 2j + 1`), the full
  `DrvFits` field dictionary, the conclusions of `preLag_runs`, `drvStep`,
  `storeStep`, `drvLoop_runs`, `bndStage_runs` and `DrvInv.btab`, the
  `bndStage_cost_le` signature `L ≤ n`, `GB_le_mul`, `bX_le`, the
  conjuncts of `coordSlice_runs`, `xiPre_runs`, `lagPre_runs`,
  `storeAdv_runs` and `bndSetup_runs`, and the `bndStage_runs` start
  registers `rS = 0`, `rOut = base`, `rRem = GB`;
* the `O(nL)` constant: the exact polynomial certificate
  `2944 nL - (42n+28L+114)(16(L-1)) = 448 L (n-L) + L(1824 n - 1376) + 672 n + 1824`,
  all terms nonnegative for `n >= L >= 2`;
* the coordinate map `i |-> (i/16, (i%16)/4, (i%16)%4)` is exactly a
  bijection onto `Fin (L-1) x 4 x 4` (exhaustively for `L = 2..8`), and
  `i%16%4 = i%4`;
* the table addresses `base + 2j` and `base + 2j + 1` are pairwise distinct
  for `j < GB`, and the addresses written at step `i` are disjoint from
  every prefix entry `j < i`;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` occurs in the module;
* a mutation suite of 26 mutations (altered opcode, altered operand,
  altered cost, altered loop constant, altered bound, a code tree, a
  register collision, an altered invariant word, an altered conclusion) is
  rejected.

It checks no proof term; those are checked by `lake build`.  It reports
`OK: 29404 checks passed, 26 mutations rejected`.

## Ledger

- **Question.** Does the guard `Psi_U'` of #506 milestone 3 have an
  operational worst-case `O(nL)` word-RAM runtime in the clean cost model
  (E43), and can the `(BND)` table build be refined as a fixed program that
  feeds q17's walk?
- **Result.** Yes for the `(BND)` stage: the coordinate driver over all
  `16(L-1)` coordinates runs the q18 boundary-score loop and the q19 lag
  scan, restores `rT`, writes the two table words, proves `BTabMem`, and
  composes with q17's walk into one `(BND)` stage derivation of
  `(42 n + 28 L + 114) GB + 25` steps (`<= 2944 nL + 25` under the gate)
  whose output bit is `bndConjOK`.  The `(S)` branch and the short-circuit
  assembly of the whole guard are not refined, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean
  (`lake build --wfail` clean for the module and for `AssemblyP1`;
  registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  arithmetic check of the parsed programs, costs and statements in the
  verifier.  Independently reviewed in
  [lean-506-guard-q20-review-506.md](lean-506-guard-q20-review-506.md)
  (PASS with repairs R1-R3, verifier and documentation only).
- **Assumptions.** Exactly `epsilon = 1/20` (the stage is combinatorial and
  does not use the noise rate); `n >= 1`, `2 <= L`, `0 < L`; word width
  `w`; the flat regions `ReadsFlat st rb r` and `GenomeFlat st gb g`; the
  layout `base + 2 GB <= rb`, `rb + n L <= gb` and the address bounds
  `rb + n L + L < 2^w`, `gb + L <= 2^w`, `base + 2 GB < 2^w`; the register
  inputs listed in Section 1.  The gate is used only for the word fits and
  the final `O(nL)` accounting.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM10.lean`; the eleven
  `#print axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q20.py](verify_506_guard_q20.py);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) A `Runs` composition is a code-tree `seq`, so
  the mem-safe prefix and the table write had to be associated as
  `drvBody = .seq preLag (block storeAdv)`; with the write nested inside,
  the prefix derivation did not syntactically fit the body.  (2) `simp`
  cannot discharge `at_put_other`'s side condition for the named register
  definitions; `attribute [local simp]` on the register table (as q17 did)
  makes the concrete inequalities reduce.  (3) `encode w x ≠ encode w y`
  needs both values below `2^w`; using the `+1` address bound for the
  even address gave the wrong statement, so the step keeps separate
  `base + 2i` and `base + 2i + 1` bounds.  (4) The loop induction needs the
  bound `k <= GB` explicitly: without it `(GB - (k+1)) + 1` is not
  `GB - k` in the zero case.  (5) `DrvInv` facts about `ReadsFlat`/
  `GenomeFlat`/`BTabMem` do not rewrite as `t.mem` under `rw`; the goals
  have to be unfolded with `intro` first.  (6) `ring` cannot see through
  `GB L - 0`; the loop cost is rewritten with `Nat.sub_zero` before
  normalizing.
- **Recommended next packet.** The `(S)` branch: refine `SconjSmall`
  (`gateSmall`, `UMsmall`, and `smallLinOK` over `suppSmall`) operationally,
  noting `L <= 17` makes any `L`-dependent factor a constant; then the
  short-circuit assembly of `vum`, `prim`, `gate`, `Q`, `BND`, `S` with the
  explicit total cost.
- **Branch and commit.** `research/506-s50-leanq20-20261217`, based on
  `origin/research/506-s50-leanq19chk-20261217` (`a0dc2f3a`) with
  `origin/optimal-noisy` merged.  Lean commits: `9bc5ab3c` (the module and
  the eleven endpoint registrations) and `790017ce` (the note, verifier and
  E43 entry); reviewed on `research/506-s50-leanq20chk-20261217`.

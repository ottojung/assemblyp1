# Independent Lean review of the `(BND)` table walk (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R4** (documentation and verifier only; R1
in the packet note, R2-R3 in the packet verifier, R4 in the module
docstrings) plus one new kernel-checked evidence file,
[verify_506_guard_q17_review_instance.lean](verify_506_guard_q17_review_instance.lean).
Session 50, 2026-12-17, review branch
`research/506-s50-leanq17chk-20261217`, based on
`origin/research/506-s50-leanq17-20261217` (tip `2b86b5da`, which already
contains the merge of `origin/optimal-noisy`), with the current
`origin/optimal-noisy` (`2943c0b7`) merged in (already up to date; both
sides of every gap-map entry kept). `git merge-tree` of the branch into
`origin/optimal-noisy` reports no conflict (tree `b9cb14ac`). Reviewed
packet: `AssemblyP1/Noisy5BLGuardRAM7.lean`, its registration in
`AssemblyP1.lean` (lines 2020-2028), `docs/research/lean-506-guard-q17-506.md`,
`docs/research/verify_506_guard_q17.py` and the updated E43 gap-map entry.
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

Accepted predecessors read first:
[lean-506-guard-q16-506.md](lean-506-guard-q16-506.md) and its
[review](lean-506-guard-q16-review-506.md) (PASS with repairs R1-R3), and
the q15-q9 notes behind them. The clean operational model is
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`); `Runs`
has no oracle constructor and every primitive, `seq` dispatch and loop
test is charged.

## Item verdicts

| Packet item | Verdict | Evidence |
|---|---|---|
| (1) `bndOK_eq_bPass`: the `Frac.absLeSqrt` decision equals the natural-number test `d^2 n <= bT bDen^2`, no change of meaning | **PASS** | Section 1: `bndOK = (bndDiff ...).absLeSqrt (tauBSq ...) = sqLe = decide (num^2 * tauBSq.den <= tauBSq.num * den^2)`; `bndDiff.num = L xiSum - 3136 n lagCount`, `bndDiff.den = 3136 n L`, `tauBSq.num = bT`, `tauBSq.den = n` are the definitions themselves (`rfl` lemmas `bndDiff_num`, `bndDiff_den`, `tauBSq_num`, `tauBSq_den`), and `bPass = decide (bD^2 * n <= bT * bDen^2)` with `bD = |num|` and `bDen = 3136 n L`. `num^2 = bD^2` (`Int.natAbs_pow_two`), so the two integer comparisons are the same one; the proof finishes with `Int.ofNat_le`. Signs are handled by `natAbs`, the 3136 constant and both denominators are shared definitions, not re-derived numbers. |
| (2) `bndAbs_runs`, `bndCmp_runs`, `bndBody_runs`: genuine `Runs` derivations, offset makes the saturated difference exact | **PASS** (module docstrings repaired in R4) | Section 2: all three are `Runs` built from `block_runs` (cost `2k+1`) and `Runs.seq` (cost 1 each); the blocks contain only `Instr.imm`, `Instr.bin` and `Instr.load` - no `branch`, no `readBit`, no oracle, no `Runs.skip` used to hide a step. `bndAbs` computes `(xp - t1) + (t1 - xp) = Nat.dist xp t1` with `t1 = 3136 n lag + c`; the sum fits because `dist <= max xp t1 < 2^w` (from `h4`, `h3`), so the saturating subtractions are exact. `bndCmp` tests `d^2 n <= t den^2` by the `lt`/`eq` indicator sum. The body is `47 = 1 + 9 + (1 + 15 + (1 + 15 + 5))` with only the three `seq` dispatches charged. |
| (3) `bndCoordFits`: every word fits, from the gate and `bndFit` | **PASS** | Section 3: the only hypotheses are `gate L u n`, `2 <= L`, `3 <= u`, `0 < n`, `0 < L`, `g`, `r` and the index `j` - no state and no table. The eleven conjuncts are exactly the fits `bndBody_runs` consumes; `hc1`, `hc2` of `bndFit` are rewritten through `bndDiff_num`, `bndDiff_den`, `tauBSq_num`, `tauBSq_den` and `bD_eq_dist`; the rest is `Pw` arithmetic, `bX_lt`, `bY_lt`, `lagCount_le` and `pw_pow_lt_width`. Nothing is assumed that the prepared inputs do not give. |
| (4) `BLoopInv`, `bndStep`, `bndLoop_runs`, `bndConjOK_eq_coordOK`, `bndLoop_conj`: the `GB = 16(L-1)` loop at 48 steps plus the final test, `768L-767 <= 768(nL)` under the gate, and the bit is exactly the `(BND)` conjunct | **PASS** | Section 4: `BLoopInv` records `rem = GB - i`, `ptr = base + 2i`, `ok` equal to the prefix conjunction, the table and `i <= GB`; `bndStep` is one `bndCoord` (47) and re-establishes the invariant at `j+1`; `bndLoop_runs` proves by induction on `GB - i` that `K = 48 (GB - i) + 1` (one `Runs.more` dispatch plus the body per coordinate, `Runs.done` for the final test), so from `i = 0` it is `48 * 16 (L-1) + 1 = 768L - 767`, and `L <= nL` under the gate gives `<= 768 (nL)`. `bndConjOK_eq_coordOK` identifies the conjunction over `Fin (GB L)` with the one over `(s, a, b)` through `coordIdx`/`coordAt`; `psiOK` uses exactly `bndConjOK hn hL u g r` (`Noisy5BLGuardExact.lean:877`), and `bndLoop_conj` turns the output bit into `rOK = 1 ↔ bndConjOK = true`. |
| (5) `bndCharge_le`: `64(nL) + 64L^2 + 64 <= 129 nL` under the gate | **PASS** | Section 5: the gate gives `L^2 <= nL` (`L_sq_le_nL_of_gate`, via `L <= n`) and `nL >= 64` (`n >= 6 * 10^7`); then `64(nL) + 64L^2 + 64 <= 128 nL + 64 <= 129 nL`. The arithmetic and the gate hypothesis are exactly as stated. |
| (6) Build and axioms: `lake build --wfail` clean for the module and for `AssemblyP1`; the nine new endpoints use only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`/`admit`/new axiom; proof-link and headline checkers pass | **PASS** | Section 6: `lake build --wfail AssemblyP1.Noisy5BLGuardRAM7` completed (9378 jobs) and `lake build --wfail AssemblyP1` completed (10058 jobs), with `LEAN_NUM_THREADS=2` and one build at a time. Each of the nine registered endpoints `bndOK_eq_bPass`, `bndCharge_le`, `bndAbs_runs`, `bndCmp_runs`, `bndBody_runs`, `bndCoordFits`, `bndLoop_runs`, `bndLoop_conj`, `bndConjOK_eq_coordOK` (`AssemblyP1.lean:2020-2028`) reports exactly `[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `extern`, `implemented_by` or `opaque` in the module. `paper/test-proof-links.py` (12 tests, OK), `scripts/check-headlines.py` (133 headlines, 52 MainResults signatures, all linked) and `scripts/check-research-docs.py` pass. |
| (7) Hypotheses not vacuous: a kernel-checked instance inhabiting `bndLoop_runs`' hypotheses (including `BTabMem` and `base + 2 GB < 2^width`) | **PASS** | Section 7: new [verify_506_guard_q17_review_instance.lean](verify_506_guard_q17_review_instance.lean) at `(n,L,u,base) = (140000000,2,3,1000)` with all-zero reads and genome. It proves the gate, `W >= 4` (so `width >= 64`), `BASE + 2 * GB LL = 1032 < 2^width`, the register values of `st`, and `BTabMem st BASE hL0 G R` for an explicit table (a finite sum of indicator terms, each address isolated with `Finset.sum_eq_single`), then collects `BLoopInv st N LL U BASE G R hL0 0 1` and all of `bndLoop_hypotheses`. It never evaluates `xiSum` over the `140000000` reads. `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`. |
| (8) The note and gap map: E43 OPEN; table build, `(S)` branch and assembly not done; prepared-input sense stated plainly | **PASS with repairs R1** | Section 8: E43 keeps `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; the note's table marks the table walk PARTIAL and `(S)`/assembly NOT DONE, and Section 2 repeats it. Section 1 now says plainly that `BTabMem` is a hypothesis on the state and the program only loads the table; it never computes or stores `xiSum`/`lagCount`. R1: the status block and ledger said "no independent review"; they now cite this review, and Section 3 describes the verifier's actual (repaired) checks. |
| (9) The verifier: rerun; the 9967 checks test the stated claims and are not vacuous | **PASS with repairs R2-R3** | Section 9: rerun gives `OK: 9967 checks passed`. Mutation testing found six module mutations it did not catch: `bOff` 3481 -> 3482, the `bndAbs` immediate 3136 -> 3135, `bDen` 3136 -> 3135, `GB` 16 -> 15, `bndLoop` body changed, `bndCoord` reordered - the constants and the two program definitions were restated in Python instead of parsed, and the `bY` samples were a tautology. R2 parses `bT`, `bDen`, `bNum`, `bD`, `bPass`, `bOff`, `bX`, `bY`, `GB`, `bndLoop`, `bndCoord` from the module and checks their consistency (including the `bndAbs` immediate against `bDen`); R3 replaces the tautological `bY` sample with an offset-domination check for `|xi| <= 3481 n`. The repaired verifier reports `OK: 121303 checks passed`, catches all ten mutations, and further module mutations (`bT` 64 -> 65, `bNum` 3136 -> 3135, `bPass` `n` -> `L`, both `K = 48 ...` occurrences, `bndLoop_conj` bit) and verifier mutations (wrong `dist`, wrong indicator, `d = |num|+1`) are caught too. |

## 1. `bndOK_eq_bPass` (item 1)

The `(BND)` predicate of one coordinate is
`bndOK hn hL u g r s a b = (bndDiff hn hL g r s a b).absLeSqrt (tauBSq L n u hn)`,
and `Frac.absLeSqrt f t = f.sqLe t = decide (f.num ^ 2 * (t.den : ℤ) <= t.num * (f.den : ℤ) ^ 2)`
(`AssemblyP1/Noisy5BLGuardExact.lean`). The four component equalities are
`rfl` lemmas:

* `bndDiff.num = L * xiSum - 3136 * n * lagCount` (`bndDiff_num`),
* `bndDiff.den = 3136 * n * L` (`bndDiff_den`),
* `tauBSq.num = 64 * (u + 4 + ceilLog2 (16L))` (`tauBSq_num`),
* `tauBSq.den = n` (`tauBSq_den`).

`bPass n L u xi lag = decide (bD n L xi lag ^ 2 * n <= bT L u * bDen n L ^ 2)`
with `bD = (bNum n L xi lag).natAbs = |L xi - 3136 n lag|` and
`bDen = 3136 n L`. The only difference from `sqLe` is that `sqLe` squares the
signed `num` while `bPass` squares `|num|`; `Int.natAbs_pow_two` proves
`num ^ 2 = (|num| : ℤ) ^ 2`, and after the cast both sides are nonnegative,
so `Int.ofNat_le` converts the `<=` in `Int` to the `<=` in `Nat`. The
statement is the exact equality of Booleans for every `g`, `r`, `s`, `a`, `b`
(no hypothesis beyond `0 < n`, `0 < L`), so there is no change of meaning in
the signs, the 3136 constant or the denominators.

The whole `(BND)` conjunct follows: `bndConjOK_eq` rewrites each `bndOK`
to `bPass`, `bndConjOK_eq_coordOK` identifies the resulting `forall` over
`(s, a, b)` with the `forall` over `j : Fin (GB L)` via the round trips
`coordIdx_coordAt` and `coordAt_coordIdx`, and `psiOK` uses `bndConjOK`
directly.

## 2. `bndAbs_runs`, `bndCmp_runs`, `bndBody_runs` (item 2)

**A genuine `Runs`, no oracle and no free step.** Each theorem returns
`Runs (block ...) s t (2 * length + 1)` obtained from `block_runs`, or a
`Runs.seq` composition of such derivations. `block_runs` is an induction over
the instruction list using only `Runs.prim`, `Runs.skip` for the empty list
and `Runs.seq`; every primitive costs 1 and every `seq` dispatch costs 1.
The only instructions in the blocks are `Instr.imm`, `Instr.bin` and
`Instr.load` - no `branch`, no `readBit`, no memory store, no external
function.

**`bndAbs` (7 instructions, 15 steps).** It forms `t1 = 3136 n lag + c`
(`rTmp2`), then `rA = xp - t1`, `rB = t1 - xp` with the machine's saturating
subtraction, and `rD = rA + rB`. `Nat.dist xp t1 = (xp - t1) + (t1 - xp)`, and
the addition is exact because
`(xp - t1) + (t1 - xp) <= max xp t1 < 2^w` (`h4 : xp < 2^w`,
`h3 : t1 < 2^w`). So the saturated difference is the true `|xp - t1|` in
range. The intermediate products fit by `h1`-`h3`.

**`bndCmp` (7 instructions, 15 steps).** `A = d * d * n`, `B = t * den * den`,
then `lt` and `eq` indicators summed. The identity
`(if a < b then 1 else 0) + (if a = b then 1 else 0) = (if a <= b then 1 else 0)`
is proved for all `a b`, and the sum is at most 1, so the final `add` is
exact. `A` and `B` fit by `h1`-`h4`.

**`bndCoord` (47 steps).** `seq (block bndLoad) (seq (block bndAbs) (seq (block bndCmp) (block bndMul)))`
composes the four derivations with exactly three `seq` dispatches:
`1 + 9 + (1 + 15 + (1 + 15 + 5)) = 47`. `bndMul` is the two-instruction
`ok := ok * bit`, `rem := rem - 1` block (cost 5). The final state keeps
`ptr = p + 2`, the comparison bit, `ok * bit`, `rem - 1` and the persistent
registers.

**Offset.** `bX = bOff + L xi` with `bOff = 3481 n L` and `|xi| <= 3481 n`
(`xiSum_abs`), so `bX` is nonnegative and `Nat.dist bX bY = |L xi - 3136 n lag|`
(`bD_eq_dist`). The verifier now checks the constant `3481` against the
`xiSum_abs` bound and the offset domination exhaustively for `n = 1` and the
extremes for `n = 2` (repair R3).

## 3. `bndCoordFits` (item 3)

The theorem takes `hgate`, `2 <= L`, `3 <= u`, `0 < n`, `0 < L`, `g`, `r`
and `j`, and returns the eleven facts the body needs:

```
d*d < 2^width, d^2 * n < 2^width, bT*bDen < 2^width, bT*bDen*bDen < 2^width,
3136 < 2^width, 3136*n < 2^width, 3136*n*lag < 2^width, 3136*n*lag + bOff < 2^width,
bX < 2^width, lag < 2^width, 1 < 2^width
```

with `d = coordD`, `lag = coordLag`, `bX = coordXp`. `bndFit` gives
`(bndDiff ...).num.natAbs ^ 2 * (tauBSq ...).den < 2^width` and
`(tauBSq ...).num.natAbs * (bndDiff ...).den ^ 2 < 2^width`; rewriting the
four components and `bD_eq_dist` turns these into `d^2 * n < 2^width` and
`bT * bDen * bDen < 2^width`. `d*d < 2^width` follows from the first with
`n >= 1`; `bT*bDen < 2^width` from the second with `bDen >= 1`; the
`3136`/`bX`/`lag`/`1` facts are `Pw` arithmetic under the gate
(`gate_facts`, `pw_pow_lt_width`, `bX_lt`, `bY_lt`, `lagCount_le`). No fit is
assumed that the prepared inputs do not provide: the only data are `g`, `r`,
the gate and `n >= 1`, `L >= 2`.

## 4. The loop and the decision (item 4)

`GB L = 16 (L - 1)` is the number of triples `(s, a, b)`, and
`coordAt L j = (s, a, b)` with `j = 16 s + 4 a + b` is a bijection
(`coordIdx_coordAt`, `coordAt_coordIdx`, `coordIdx_lt`).

`BLoopInv st n L u base g r hL0 i ok` records the register values
(`rN = n`, `rL = L`, `rU = u`, `rC = bOff`, `rT = bT`, `rDen = bDen`,
`rOne = 1`), `rPtr = base + 2i`, `rRem = GB - i`, `rOK = ok`,
`ok = if (forall j < i, coordOK j) then 1 else 0`, `BTabMem st base` and
`i <= GB`.

`bndStep` applies `bndBody_runs` at coordinate `j` (with `hp2` from
`hbase` and `j.isLt`), then re-establishes the invariant at `j + 1`: the
pointer by `ring`, `rem` by `omega`, the accumulator by the equivalence
between `(forall j' < j) and coordOK j` and `forall j' < j+1` (the same
case split as `forall_lt_succ`), and the table by `Runs.mem_eq` (the body
contains no store). The body is `47` steps and the `Runs.more` dispatch is
the `1` of the iteration.

`bndLoop_runs` proves by induction on `k = GB - i` that
`exists t K, Runs bndLoop s t K and K = 48 * k + 1` with
`rOK = if (forall j, coordOK j) then 1 else 0`, `rRem = 0` and
`rPtr = base + 2 GB`. The base case is the single `Runs.done` test (cost 1).
The step is `1 + 47 + (48k + 1) = 48(k+1) + 1`. At `i = 0` this is
`48 * GB L + 1 = 768 L - 767`, and `L <= nL` (from the gate) gives
`768 L - 767 <= 768 (n L)`.

`bndConjOK_eq_coordOK` states
`bndConjOK hn hL0 u g r = decide (forall j, coordOK hL0 u g r j = true)`,
and `bndLoop_conj` states the output bit `rOK = 1` iff `bndConjOK = true`.
`psiOK` uses `bndConjOK hn hL u g r` as its `(BND)` conjunct, so this is
exactly the predicate needed.

## 5. `bndCharge_le` (item 5)

`64 * (n * L) + 64 * L^2 + 64 <= 129 * (n * L)`. Under the gate
`10^7 * L * (u + ceilLog2 L + 3) <= n`, so `L <= n` and hence `L^2 <= n L`;
also `n >= 6 * 10^7` and `L >= 2`, so `n L >= 64`. Then
`64 nL + 64 L^2 + 64 <= 64 nL + 64 nL + nL = 129 nL`. The Lean proof derives
each hypothesis (`hL2`, `hnL`, `hn`) from the gate and closes with
`nlinarith`; nothing is assumed beyond `hgate`, `2 <= L`, `3 <= u`.

## 6. Build and axioms (item 6)

`lake build --wfail AssemblyP1.Noisy5BLGuardRAM7` completed (9378 jobs)
and `lake build --wfail AssemblyP1` completed (10058 jobs), with
`LEAN_NUM_THREADS=2` and a single build at a time. The log contains

```
'AssemblyP1.Noisy5BLGuardRAM7.bndOK_eq_bPass' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5BLGuardRAM7.bndCharge_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5BLGuardRAM7.bndAbs_runs' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5BLGuardRAM7.bndCmp_runs' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5BLGuardRAM7.bndBody_runs' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5BLGuardRAM7.bndCoordFits' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5BLGuardRAM7.bndLoop_runs' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5BLGuardRAM7.bndLoop_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5BLGuardRAM7.bndConjOK_eq_coordOK' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A grep of the module for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `partial`, `extern`, `implemented_by` and `opaque` finds nothing
in the code. `paper/test-proof-links.py` passes (12 tests),
`scripts/check-headlines.py` passes (133 headline statements, 52
MainResults signatures, all linked) and
`python3 scripts/check-research-docs.py` passes.

## 7. The instance file (item 7)

[verify_506_guard_q17_review_instance.lean](verify_506_guard_q17_review_instance.lean)
at `(n,L,u,base) = (140000000,2,3,1000)` with `R` the constant zero read
family and `G` the constant zero genome:

* `hgate : gate 2 3 140000000 = true` (`ceilLog2 2 = 1`);
* `W_ge_four : 4 <= W N LL` from `nL_le_word`, hence `64 <= width`;
* `BASE + 2 * GB LL = 1032 < 2^width`;
* `regWord` gives `rN = N`, `rL = LL`, `rU = U`, `rT = bT LL U`,
  `rDen = bDen N LL`, `rC = bOff N LL`, `rPtr = BASE`, `rRem = GB LL`,
  `rOK = 1`, `rOne = 1` (each by `encode_exact` and `lt_width_64`);
* `BTabMem st BASE hL0 G R`: `tab` is the sum of the indicator terms
  `BASE + 2j -> tabX j` and `BASE + 2j + 1 -> tabLag j`; each address is
  isolated with `Finset.sum_eq_single` and the disjointness is `omega`.
  `tabX j = bX N LL (xiSum ...)` stays symbolic - no `xiSum` over the
  `140000000` reads is evaluated;
* `BLoopInv st N LL U BASE G R hL0 0 1` with `hOKeq` vacuous (no `j < 0`),
  `ptr = BASE = BASE + 2*0`, `rem = GB LL = GB LL - 0`;
* `bndLoop_hypotheses` conjoins the gate, the size facts, `base_bound` and
  the invariant, so every hypothesis of `bndLoop_runs` (and of
  `bndLoop_conj`) is inhabited.

The file checks with `lake env lean` and `#print axioms` reports only
`[propext, Classical.choice, Quot.sound]`. It does not apply
`bndLoop_runs` itself (that would re-check the 800000-heartbeat proof at
concrete values); the hypotheses are the vacuity question, and
`bndLoop_runs` is already kernel-checked in the module.

## 8. The note and the gap map (item 8)

E43 keeps `LABEL: OPEN` and a `STATUS` that begins "E43 stays OPEN" and
names what is refined (`bndOK_eq_bPass`, `bndAbs_runs`, `bndCmp_runs`,
`bndBody_runs`, `bndLoop_runs`, `bndConjOK_eq_coordOK`, `bndLoop_conj`,
`bndCharge_le`) and what is not (the table build, the `(S)` branch, the
short-circuit assembly of `psiOK`). The note's table has the same split and
Section 2 repeats it; no milestone completion is claimed.

The prepared-input sense is now stated plainly in Section 1: `BTabMem` is
a hypothesis on the state, the program only loads the two words per
coordinate, and it never computes or writes `xiSum`/`lagCount`; producing
the table from the reads and the genome is the table build, which is not
done. The `bndCharge_le` row is described as an accounting charge, not as
a program.

R1: the status block said "no independent review yet" and the ledger said
"No independent review"; both now cite this review. Section 3 now
describes the verifier's actual checks (the repaired constants and the
`121303` count). The branch line records the merged `origin/optimal-noisy`.

## 9. The verifier (item 9)

Rerunning [verify_506_guard_q17.py](verify_506_guard_q17.py) on the packet
source gives

```
OK: 9967 checks passed
```

The checks are the structural and arithmetic facts the note states: the
register table (22 definitions, indices below 32 and distinct); no
`sorry`/`admit`/`axiom` in the module; the instruction counts of
`bndLoad`, `bndAbs`, `bndCmp`, `bndMul`; the block costs `2k+1`; the body
cost `47` and the `Runs bndCoord s t' 47` statement; the loop cost
`48 GB + 1 = 768L - 767 <= 768 nL`; the `dist` identity and the `lt`/`eq`
indicator identity exhaustively for small values; `d^2 <= d^2 n`; and the
bridge samples `num^2 = d^2` with the same comparison.

**Weaknesses found by mutation.** Of ten mutations of the module, four
were caught (injected `sorry`; duplicated register index; shortened
`bndAbs`; body cost `47 -> 48`) and six were not: `bOff` 3481 -> 3482, the
`bndAbs` immediate 3136 -> 3135, `bDen` 3136 -> 3135, `GB` 16 -> 15,
`bndLoop` body changed to `block bndAbs`, and `bndCoord` reordered. The
cause is that the verifier restated these constants and definitions in
Python instead of parsing the module, and the `bY` loop checked
`3481 * n * L + 3136 * n * lag = 3481 * n * L + 3136 * n * lag`, a
tautology.

**Repairs.**

* **R2**: the verifier now parses `bT`, `bDen`, `bNum`, `bD`, `bPass`,
  `bOff`, `bX`, `bY`, `GB`, `bndLoop`, `bndCoord` from the module text and
  checks their exact normal forms and mutual consistency: `bOff`'s constant
  is 3481 (the `xiSum_abs` bound), `bDen`'s is 3136, `bY = bOff + 3136 n lag`,
  `bX = (bOff + L xi).toNat`, `bT = 64 (u + 4 + ceilLog2 (16L))`,
  `bNum = L xi - 3136 n lag`, `bD = |bNum|`,
  `bPass = decide (bD^2 n <= bT bDen^2)`, the `bndAbs` immediate equals the
  `bDen` constant, `GB = 16 (L - 1)`, `bndLoop = loop rRem bndCoord`,
  `bndCoord` is the stated composition, and the module states
  `bndOK_eq_bPass`, `K = 48 (GB - i) + 1` and the `bndLoop_conj` bit.
* **R3**: the tautological `bY` sample is replaced by the offset-domination
  property the proof uses (`bOff + L xi >= 0` for `|xi| <= 3481 n`),
  exhaustively for `n = 1`, `L = 2..17`, and at the extremes for `n = 2`.

The repaired verifier reports

```
OK: 121303 checks passed
```

and catches all ten mutations above. Further mutations, `bT` 64 -> 65,
`bNum` 3136 -> 3135, `bPass` `n` -> `L`, both `K = 48 ...` occurrences,
`bndLoop_conj`'s bit, are also caught; so are verifier-side mutations
(`dist` dropping one branch, the indicator using `<` twice,
`d = |num| + 1`).

**Limits.** It checks no proof term, no register value and no `Runs`
statement; the bridge samples are arithmetic values, not necessarily
realizable boundary statistics. The `lake build` covers the Lean
statements.

## Repairs

* **R1** (`docs/research/lean-506-guard-q17-506.md`): the status block and
  ledger now cite this review; Section 1 states the prepared-input sense of
  `BTabMem` plainly; Section 3 describes the verifier's actual checks; the
  branch line records the merged `origin/optimal-noisy`.
* **R2** (`docs/research/verify_506_guard_q17.py`): the module definitions
  and constants are parsed and checked against each other instead of being
  restated; the register count is the exact 22; the `bndAbs` immediate is
  tied to `bDen`.
* **R3** (`docs/research/verify_506_guard_q17.py`): the tautological `bY`
  sample is replaced by the offset-domination check; the mutation evidence
  is in Section 9.
* **R4** (`AssemblyP1/Noisy5BLGuardRAM7.lean`, docstrings only): the module
  header no longer says "no `Runs` derivation of a `(BND)` program is given
  yet" (it is: `bndBody_runs`, `bndLoop_runs`); it now says the table walk
  is refined while the table build, `(S)` and the assembly are not. The
  register comments `rX`/`rC` said `59 n L`; they now say `3481 n L`.
* New evidence: `docs/research/verify_506_guard_q17_review_instance.lean`
  (item 7).

No Lean statement was changed.

## Verdict

Every packet item passes after the repairs: the arithmetic bridge is the
same integer comparison as `bndOK` with the shared 3136 and denominators;
the three word derivations are genuine `Runs` in the clean model with the
saturated difference exact in range; the fits are derived from the gate and
`bndFit`, not assumed; the loop carries the prefix-conjunction invariant at
48 steps per coordinate plus the final test and its bit is exactly the
`(BND)` conjunct `psiOK` uses; the accounting charge is `129 nL` under the
gate; the build is clean and the nine registered endpoints use only the
three standard axioms; the hypotheses are inhabited by a kernel-checked
instance; and the verifier now checks the constants and definitions it
claims. E43 stays OPEN: the table build, the `(S)` branch and the
short-circuit assembly of `psiOK` are not refined.

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (documentation and verifier only, no Lean statement changes); every packet item passes after the repairs, and E43 stays OPEN.

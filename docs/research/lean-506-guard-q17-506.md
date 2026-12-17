# Operational word-RAM refinement of the guard's `(BND)` stage, table walk (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM7.lean`, partial stage refinement of the
`(BND)` table walk**, independently reviewed in
[lean-506-guard-q17-review-506.md](lean-506-guard-q17-review-506.md)
(E43 remains OPEN).
Session 50, 2026-12-17, branch `research/506-s50-leanq17-20261217`, based on
`origin/research/506-s50-leanq16-20261217` (tip `7b16b3e8`). Exactly
`epsilon = 1/20`; no other noise rate is considered. No milestone
completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime theorem or
general lower bound is claimed, and **E43 remains OPEN** (Section 2).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q16-506.md](lean-506-guard-q16-506.md) (the
whole `(Q)` stage), and through it the q15-q9 stages. The clean operational
model is that of `AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`,
`Instr`, `Bin`).

Companion finite verifier:
[verify_506_guard_q17.py](verify_506_guard_q17.py) (standard library only;
exact integer arithmetic; no randomness).

## 0. Result

The `(BND)` stage is the boundary-score conjunction
`BNDconj u hL g r = ∀ s : Fin (L-1), ∀ a b : DNA, bndOK ...`, one coordinate
per triple `(s, a, b)`, `16 (L-1)` coordinates in all.  This packet refines
the **table walk** that decides the conjunction once the per-coordinate
words `xiSum` and `lagCount` are prepared in memory, exactly as the `(Q)`
stage takes its group table as prepared input.

| Packet item | State in this note |
|---|---|
| (1) `(BND)` with a `Runs` derivation of fixed code, faithful cost within `O(nL)` under the gate | **PARTIAL**: the fixed code `bndLoop` and the `Runs` derivation `bndLoop_runs` for the table walk are proved (48 steps per coordinate plus the final test, `768L-767 <= 768(nL)` under the gate), with the arithmetic bridge `bndOK_eq_bPass` and the word blocks `bndAbs_runs`, `bndCmp_runs`, `bndBody_runs`.  The **table build** (the `xiSum`/`lagCount` words from the reads and the genome, the `64(nL)+64L^2+64` accounting charge) is **NOT DONE**; `bndCharge_le` proves that charge is `O(nL)` under the gate. |
| (2) the `(S)` branch | **NOT DONE**. |
| (3) short-circuit assembly of `psiOK` | **NOT DONE**. |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only
`[propext, Classical.choice, Quot.sound]`): `bndOK_eq_bPass`,
`bndCharge_le`, `bndAbs_runs`, `bndCmp_runs`, `bndBody_runs`,
`bndCoordFits`, `bndLoop_runs`, `bndLoop_conj`, `bndConjOK_eq_coordOK`.
Supporting module-checked (not separately registered) endpoints include
`GB`, `coordAt`, `coordIdx` with `coordIdx_coordAt`, `coordIdx_lt` and
`coordAt_coordIdx`, `BTabMem`, `coordOK`, `bD_eq_dist`, `bX_lt`, `bY_lt`,
`BLoopInv`, `bndStep`, `bndLoad_runs`, `forall_lt_succ`, `mul_indicator`,
`natAbs_sub_eq_dist` and `neg_natAbs_le`.

## 1. The program

**The decision.**  `bndOK hn hL u g r s a b` is
`(bndDiff hn hL g r s a b).absLeSqrt (tauBSq L n u hn)`, i.e.
`(num)^2 * n <= bT * (den)^2` with
`num = L * xiSum - 3136 * n * lagCount`, `den = 3136 * n * L` and
`bT = 64 (u + 4 + ceilLog2 (16L))` (`AssemblyP1/Noisy5BLGuardExact.lean`).
A word cannot square a signed word, so the program first forms
`d = |num| = Nat.dist (bOff + L xiSum) (bOff + 3136 n lagCount)` with the
offset `bOff = 3481 n L` dominating `|L xiSum|` (`bD_eq_dist`, using
`xiSum_abs`), then tests `d^2 n <= bT den^2` in natural numbers.

**The table (`BTabMem`).**  Coordinate `j : Fin (GB L)`, `GB L = 16(L-1)`,
is `coordAt L j = (s, a, b)` with `j = 16 s.val + 4 a.val + b.val`
(`coordIdx`); the round trips `coordIdx_coordAt` and `coordAt_coordIdx`
are proved.  The table stores two words per coordinate, `bX n L xiSum` and
`lagCount`, at `base + 2j` and `base + 2j + 1`; the address space
hypothesis is `base + 2 GB < 2^width`.  This is a **prepared input**:
`BTabMem` is a hypothesis on the state, and the program only `load`s those
two words per coordinate (it never computes `xiSum` or `lagCount` and never
writes the table).  Producing the table from the reads and the genome is the
table build, which is not done here.

**The blocks.**  In the word width `width n L`:

* `bndAbs` (7 instructions, `15` steps): `t1 = 3136 n lag + bOff` and
  `d = Nat.dist xp t1` by two saturated subtractions (`bndAbs_runs`);
* `bndCmp` (7 instructions, `15` steps): `d^2`, `d^2 n`, `bT den`,
  `bT den^2`, then the `lt`/`eq` pair summed to the `<=` indicator
  (`bndCmp_runs`);
* `bndMul` (2 instructions, `5` steps): `ok := ok * bit` and
  `rem := rem - 1`;
* `bndCoord = seq (block bndLoad) (seq (block bndAbs) (seq (block bndCmp)
  (block bndMul)))`: `47` steps, pointer advanced by two, the persistent
  registers preserved (`bndBody_runs`);
* `bndLoop = loop rRem bndCoord`: `BLoopInv` states `rem = GB - i`,
  `ptr = base + 2i`, `ok = if all coordinates before i pass then 1 else 0`;
  `bndStep` re-establishes it, `bndLoop_runs` gives
  `K = 48 (GB - i) + 1` and the final conjunction, and `bndLoop_conj`
  identifies the bit with `bndConjOK` via `bndConjOK_eq_coordOK`.

`bndCoordFits` derives every word fit of one coordinate from the gate and
`bndFit` (`AssemblyP1/Noisy5BLGuardCost.lean`): `num.natAbs^2 * n` and
`bT * den^2` fit one word, whence also `d^2`, `d^2 n`, `bT den` and
`bT den^2`; the offset and lag words are two-word values (`bX_lt`,
`bY_lt`).

## 2. Runtime

What is refined operationally, with exact `Runs` derivations:

* one coordinate: `47 = 1 + 9 + (1 + 15 + (1 + 15 + 5))` steps;
* one loop iteration: `48 = 1 + 47`;
* the loop from `i`: `48 * (GB L - i) + 1`; from the start of the table,
  `48 * GB L + 1 = 768 L - 767`.

Under the gate `L <= n` (`L_sq_le_nL_of_gate`), so `L <= n L` and
`768 L - 767 <= 768 (n L)`: the table walk is `O(nL)` worst case.  There is
no real `L^2` term in the walk; the `L^2` of the table build is absorbed by
`L^2 <= n L` (`bndCharge_le`: `64(nL) + 64L^2 + 64 <= 129(nL)`).

What is **not** proved: a program for the table build (`xiSum` is a sum of
`n` per-read boundary products and `lagCount` scans the genome `L` times,
so the honest charge is `64(nL) + 64L^2 + 64`, `O(nL)` under the gate), the
`(S)` branch and the short-circuit assembly of all stages into one `Runs`
for the whole guard.

STATUS: <<E43 stays OPEN: this packet refines the (BND) stage's table walk in the prepared-input sense - the arithmetic bridge bndOK_eq_bPass, the absolute-numerator block bndAbs_runs, the bounded comparison bndCmp_runs, the coordinate body bndBody_runs at 47 steps, the GB = 16(L-1)-coordinate loop bndLoop_runs at 48 steps per coordinate plus the final test, and the decision bridge bndConjOK_eq_coordOK/bndLoop_conj - with the loop cost 48*GB+1 = 768L-767 <= 768*(nL) under the gate, but the table build (the xiSum and lagCount words from the reads and the genome), the (S) branch and the short-circuit assembly of psiOK are not refined, so the whole-guard O(nL) runtime is not proved.>>

## 3. What the verifier checks

[verify_506_guard_q17.py](verify_506_guard_q17.py) parses the module and
checks with exact integer arithmetic: the register table (the 22 defined
registers all below 32, pairwise distinct), the instruction-list lengths
(`bndLoad` 4, `bndAbs` 7, `bndCmp` 7, `bndMul` 2), the block costs (`2k+1`:
9, 15, 15, 5), the body cost `47 = 1 + 9 + (1 + 15 + (1 + 15 + 5))` and the
definitions of `bndCoord` and `bndLoop`, the loop step `48`,
`GB = 16(L-1)` parsed from the module and `K = 48 GB + 1 = 768 L - 767 <=
768 (nL)` under `L <= nL`, the constants parsed from the module's own
definitions (`bOff = 3481 n L`, `bDen = 3136 n L`, `bT`, `bNum`, `bY =
bOff + 3136 n lag`, `bX`, `bPass`) with the offset identities
`3481 + 3136 = 6617` and `3481 + 3481 = 6962`, the `bndAbs` immediate equal
to the `bDen` constant, the `dist` identity `Nat.dist a b = |a - b|`
exhaustively for small values, the `lt`/`eq` indicator identity
exhaustively, `d^2 <= d^2 n` for `n >= 1`, that the offset dominates
`|L xi|` for `|xi| <= 3481 n`, and that the module contains no `sorry`,
`admit` or `axiom`.  It checks no proof term; those are checked by
`lake build`.  121303 checks pass.

## Ledger

- **Question.** Does the guard `Psi_U'` of #506 milestone 3 have an
  operational worst-case `O(nL)` word-RAM runtime in the clean cost model
  (E43), and can the `(BND)` stage be refined as a fixed program?
- **Result.** Partial: the `(BND)` **table walk** is refined end to end -
  `bndOK_eq_bPass`, `bndAbs_runs`, `bndCmp_runs`, `bndBody_runs` (47),
  `bndLoop_runs` (48 per coordinate, `768L-767 <= 768 nL`),
  `bndConjOK_eq_coordOK`, `bndLoop_conj` - together with `bndCharge_le` for
  the `O(nL)` accounting charge of the table build.  The table build, the
  `(S)` branch and the assembly are not refined, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for the bridge, the blocks, the
  coordinate body, the loop and the decision bridge (`lake build --wfail`
  clean for the module and for `AssemblyP1`; registered endpoints report
  only `[propext, Classical.choice, Quot.sound]`), plus a structural and
  arithmetic check of the program text and costs in the verifier.
  Independently reviewed in
  [lean-506-guard-q17-review-506.md](lean-506-guard-q17-review-506.md)
  (PASS with repairs R1-R4, documentation and verifier only).
- **Assumptions.** Exactly `epsilon = 1/20` (the stage is combinatorial and
  does not use the noise rate); `n >= 1`, `L >= 2`, `u >= 3`; word width
  `width n L`; input register values `n`, `L`, `u`, `bT`, the offset and
  denominator words; the `BTabMem` table and the address bound
  `base + 2 GB < 2^width` (prepared-input sense).
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM7.lean`; the nine `#print
  axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q17.py](verify_506_guard_q17.py);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) `const_le_pw` returns `c <= Pw^1`, and unifying
  `Pw^1` with `Pw` spins at `whnf` until the heartbeat limit; the fix is to
  `rw [pow_one]` at the lemma's result before using it.  (2) `omega` does
  not reduce `(⟨i, hi⟩ : Fin G).val` to `i`, so index goals are stated with
  `show` or fed `Nat.lt_succ_self`. (3) `rw` under an `if` fails with
  "motive is not type correct" when the `Decidable` instance of the
  rewritten proposition differs; the proofs split with `by_cases` and use
  `ite_eq_left`/`ite_eq_right` instead. (4) `Nat.mod_mod` is the wrong
  modulus lemma for `(j % 16) % 4`; `Nat.mod_mul_right_mod` with
  `16 = 4*4` is the right one.
- **Recommended next packet.** The table build: a program that fills
  `bndX`/`bndLag` from the read region and the genome (the `xiSum` boundary
  products and the `lagCount` scan), then the `(S)` branch, then the
  short-circuit assembly of all stages with an `O(nL)` total cost and
  output bit `psiOK`.
- **Branch and commit.** `research/506-s50-leanq17-20261217`, based on
  `origin/research/506-s50-leanq16-20261217` (`7b16b3e8`), with
  `origin/optimal-noisy` merged (tip `2b86b5da`). Lean commits:
  the BND arithmetic bridge and blocks; the table enumeration and the
  coordinate body; the table loop and the decision bridge; registration.

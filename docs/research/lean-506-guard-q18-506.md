# Operational word-RAM refinement of the guard's `(BND)` table build, first stage (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM8.lean`, partial stage refinement of the
`(BND)` table build** (independently reviewed in
[lean-506-guard-q18-review-506.md](lean-506-guard-q18-review-506.md); E43 remains OPEN).
Session 50, 2026-12-17, branch `research/506-s50-leanq18-20261217`, based on
`origin/research/506-s50-leanq17-20261217` (tip `2b86b5da`). Exactly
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

Predecessor: [lean-506-guard-q17-506.md](lean-506-guard-q17-506.md) (the
`(BND)` table walk). The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`).

Companion finite verifier:
[verify_506_guard_q18.py](verify_506_guard_q18.py) (standard library only;
exact integer arithmetic; no randomness).

## 0. Result

The `(BND)` table stores two words per coordinate `j : Fin (GB L)`:
`bX n L xiSum = 3481 n L + L * xiSum` with
`xiSum hL r s a b = sum_i xiInt hL (r i) s a b` over the `n` reads, and the
lag count `lagCount hL g (s+1) b a` of the candidate.  The q17 packet
refined the table *walk*; this packet starts the table *build* from the
actual input.

| Packet item | State in this note |
|---|---|
| (1) `(BND)` with a `Runs` derivation of fixed code, faithful cost within `O(nL)` under the gate | **PARTIAL**: the `xiSum` accumulator loop is refined (`xiInd_runs` 15 steps, `xiAcc_runs` 19 steps, `xiBody_runs` 41 steps re-establishing `XiInv`, `xiLoop_runs` `42 i + 1` steps leaving `bX` in the accumulator, `XiInv.acc_eq_bX`).  The `lagCount` scan, the driver that fills the table for all `16(L-1)` coordinates, the table writes and `BTabMem` itself are **NOT DONE**. |
| (2) the `(S)` branch | **NOT DONE**. |
| (3) short-circuit assembly of `psiOK` | **NOT DONE**. |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints: `xiInd_runs`, `xiAcc_runs`, `xiBody_runs`,
`xiLoop_runs` and `XiInv.acc_eq_bX` report only
`[propext, Classical.choice, Quot.sound]`; `corr_L` reports only
`[propext]` (a subset of the three).  Supporting
module-checked (not separately registered) endpoints include the
registers, `xiLSum` with `xiLSum_ofFn`, `xiLSum_take_succ` and
`xiLSum_natAbs_le`, the `3481` per-read bound `xiInt_natAbs_le`, the
`xiInt_eq_ite`/`xiCorr` bridge, the `XiInv` invariant with
`XiInv.acc_le`, the register-carry lemma `carry`, the indicator bounds
`ind_pair_lt`, `ind_pair_le`, `ind_mul_lt`, `ind_mul_one`, `ind_mul_le`,
`ind_le_one`, the block preservation `agreeExcept_block`, and the code
tree `xiCoord = block xiInd ; block xiAcc ; block xiTail` with the loop
`xiLoop`.

## 1. The program

The per-read body is the code tree
`xiCoord = .seq (block xiInd) (.seq (block xiAcc) (block xiTail))`, run
as `xiLoop = .loop rI xiCoord` while the remaining-read counter `rI` is
nonzero.

* `xiInd` (7 instructions): load the read letters at the two boundary
  positions, compare them with `a` and `b`, and form the two indicators
  `i0`, `i1`, their sum `c = i0 + i1` and their product `pm = i0 i1`.
* `xiAcc` (9 instructions): `rAcc += 3481 L`, then add the correction
  `(c = 0 ? L : 0) - (c = 1 ? 59L : 0) + pm (3481L)`.  The correction
  identity `corr_L` is the pure case analysis
  `1 - 60 i0 - 60 i1 + 3600 i0 i1 = xiInt` written out in `(c=0)`,
  `(c=1)` form: `L * xiInt` is the correction when
  `xiInt = (i0 ? 59 : -1)(i1 ? 59 : -1)`.
* `xiTail` (2 instructions): advance the read pointer by `L` and
  decrement the remaining counter.

The loop invariant `XiInv` says: `i` reads remain,
`rPtr = rb + (n - i) L`, and the accumulator, read as a signed integer, is
`3481 L (n - i) + L *` (the boundary sum over the first `n - i` reads),
where the read list is `List.ofFn r`; the recurrence is
`xiLSum_take_succ`.  The accumulator stays below the `bX` bound
`6962 n L` (`XiInv.acc_le`, from the `3481`-per-read bound
`xiLSum_natAbs_le`).

## 2. Runtime

What is refined operationally, with exact `Runs` derivations:

* `xiInd`: `15 = 2*7 + 1` steps;
* `xiAcc`: `19 = 2*9 + 1` steps;
* one body: `41 = 1 + 15 + (1 + 19 + 5)` steps (the code tree has two
  extra `seq` dispatches compared with a flat 18-instruction block, whose
  cost would be `37`; both are constant per read);
* the loop with `i` reads remaining: `42 i + 1` steps, so from the start
  `42 n + 1` steps for one coordinate.

Under the gate `L <= n` (`L_sq_le_nL_of_gate`), `n <= nL`, so the loop is
`O(nL)` worst case.  The table build for all `16(L-1)` coordinates costs
`16(L-1) * (42 n + 1)` for the `xiSum` words, `O(nL)`; the lag scan costs
`O(L)` per coordinate, `O(L^2)`, absorbed by `L^2 <= nL`.  Only the first
of these three is refined in Lean.

What is **not** proved: the `lagCount` scan, the driver that fills the
table for every coordinate and writes it, the statement that the built
table satisfies `BTabMem`, the `(S)` branch and the short-circuit
assembly of all stages into one `Runs` for the whole guard.

STATUS: <<E43 stays OPEN: this packet refines the xiSum half of the (BND) table build - the indicator prefix xiInd (15 steps), the accumulator correction block xiAcc (19 steps, with the correction identity corr_L), the read body xiBody at 41 steps re-establishing the XiInv invariant, and the loop xiLoop at 42 i + 1 steps leaving bX = 3481 n L + L xiSum (XiInv.acc_eq_bX) - so that per coordinate the boundary-score word is computed from the flat read region in O(n) words, but the lagCount scan, the driver and table writes, BTabMem, the (S) branch and the short-circuit assembly of psiOK are not refined, so the whole-guard O(nL) runtime is not proved.>>

## 3. What the verifier checks

[verify_506_guard_q18.py](verify_506_guard_q18.py) parses the module and
checks with exact integer arithmetic: the register table (every register
index below 32 and pairwise distinct), the instruction lists (`xiInd` 7,
`xiAcc` 9, `xiTail` 2) including their exact opcode and operand
sequences against the intended program of the note and the code tree
`xiCoord = seq (block xiInd) (seq (block xiAcc) (block xiTail))` with
`xiLoop = loop rI xiCoord`, the block costs `2k+1` (15, 19, 5) and the
`Runs` statements carrying exactly those costs, the body cost
`41 = 1 + 15 + (1 + 19 + 5)`, the loop cost `K = 42 i + 1` with
`42 i + 1 <= 42 n + 1 <= 42 nL + 1` under `L >= 1`, the correction
identity `(c=0 ? L : 0) - (c=1 ? 59L : 0) + pm (3481L) = L xiInt`
exhaustively for all indicator pairs and `L <= 8`, the boundary-sum
definition `xiLSum` as the list sum of `xiInt` and the recurrence
`xiLSum_take_succ` as stated in the module, the per-read bound
`59 * 59 = 3481` (exhaustive over all boundary letter pairs and
attained), the invariant's accumulator form with the bound
`6962 = 2 * 3481`, and that the module contains no `sorry`, `admit` or
`axiom`. It checks no proof term; those are checked by `lake build`.
Mutation-tested against 14 module mutations (all caught).

## Ledger

- **Question.** Does the guard `Psi_U'` of #506 milestone 3 have an
  operational worst-case `O(nL)` word-RAM runtime in the clean cost model
  (E43), and can the `(BND)` table build be refined as a fixed program?
- **Result.** Partial: the `xiSum` half of the table build is refined end
  to end for one coordinate - `xiInd_runs`, `xiAcc_runs`, `xiBody_runs`
  (41 steps), `xiLoop_runs` (`42 i + 1`), `XiInv.acc_eq_bX` - with the
  supporting list-sum algebra (`xiLSum_take_succ`, `xiLSum_natAbs_le`),
  the correction identity `corr_L` and the carry machinery.  The lag scan,
  the driver and table writes, `BTabMem`, the `(S)` branch and the
  assembly are not refined, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for the blocks and the loop
  (`lake build --wfail` clean for the module and for `AssemblyP1`;
  registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  arithmetic check of the program text and costs in the verifier.
  Independently reviewed in
  [lean-506-guard-q18-review-506.md](lean-506-guard-q18-review-506.md).
- **Assumptions.** Exactly `epsilon = 1/20` (the stage is combinatorial
  and does not use the noise rate); `n >= 1`, `L >= 2`, `u >= 3`; word
  width `width n L`; the flat read region `ReadsFlat st rb r` with
  `rb + nL + L < 2^w`; register inputs `n`, `L`, the offset `L-(s+1)`,
  `3481 L` and `59 L`.  The gate is used only for the word fits and the
  final `O(nL)` accounting.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM8.lean`; the six `#print
  axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q18.py](verify_506_guard_q18.py);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) A monolithic proof of the whole 18-instruction
  body as one `execBlock` term blew up elaboration memory (the process was
  SIGKILLed at multi-million heartbeats); splitting the body into three
  block lemmas with abstract states bounds each term.  (2) Chain-`simp`
  through a long `let`-chain of states times out in `whnf`; the fix is to
  phrase intermediate states as `execBlock (is.take k) st` and carry
  register facts with a generic `carry` lemma.  (3) Rewriting an
  `if`-condition whose proposition is only propositionally equal to the
  hypothesis (Fin equality versus `.val` equality, or a different
  `Decidable` instance) fails or leaves goals; keep one syntactic form
  (`.val` comparisons) and prove the numeric core with abstract
  propositions (`corr_L`).  (4) `linarith` cannot see through differing
  `Decidable` instances in `if`-conditions of a cast goal; `split <;>
  split <;> simp_all <;> ring` closes it instead.  (5) The pair notation
  `⟨by omega, hP⟩` against a conjunction expected by `ite_eq_left`
  mis-elaborates; feed the pieces through `simp [hP, show ...]`.  (6) The
  index `L - (s+1)` is normalized by `simp` to `L - (1+s)` in some
  positions, so `by_cases` hypotheses stated in the other form do not
  fire; this is what stalled the lag scan.
- **Recommended next packet.** Finish the `lagCount` scan (the genome
  walk with the rotating index `(p + s + 1) mod L`), then the driver over
  the `16(L-1)` coordinates with the table writes and `BTabMem`, then the
  `(S)` branch and the short-circuit assembly of all stages with an
  `O(nL)` total cost and output bit `psiOK`.
- **Branch and commit.** `research/506-s50-leanq18-20261217`, based on
  `origin/research/506-s50-leanq17-20261217` (`2b86b5da`) and merged with
  `origin/optimal-noisy` (`c6578c1d`).  Lean commits:
  the module checkpoint (list sums, invariant); the xi accumulation loop.

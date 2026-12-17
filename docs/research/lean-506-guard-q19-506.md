# Operational word-RAM refinement of the guard's `(BND)` table build, the lag scan (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM9.lean`, one more stage refinement of the
`(BND)` table build** (independent review:
[lean-506-guard-q19-review-506.md](lean-506-guard-q19-review-506.md)
§Verdicts -- PASS with repairs R1-R3; E43 remains OPEN).
Session 50, 2026-12-17, branch `research/506-s50-leanq19-20261217`, based on
`origin/research/506-s50-leanq18-20261217` (tip `07947cfd`) with
`origin/optimal-noisy` merged in. Exactly `epsilon = 1/20`; no other noise
rate is considered. No milestone completion, `(GUARD)`, Theorem SG/SP,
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
output). This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q18-506.md](lean-506-guard-q18-506.md) (the
`xiSum` half of the table build) and
[lean-506-guard-q17-506.md](lean-506-guard-q17-506.md) (the table walk).
The clean operational model is that of `AssemblyP1/CleanRAMMachine.lean`
(`Code`, `Runs`, `Instr`, `Bin`).

Companion finite verifier:
[verify_506_guard_q19.py](verify_506_guard_q19.py) (standard library only;
exact integer arithmetic; no randomness).

## 0. Result

The `(BND)` table stores two words per coordinate `j : Fin (GB L)`:
`bX n L xiSum = 3481 n L + L * xiSum` and
`lagCount hL g (s+1) b a`.  The q18 packet refined the `xiSum` word; this
packet refines the `lagCount` word from the flat genome region.

| Packet item | State in this note |
|---|---|
| (1) the `lagCount` genome scan for one coordinate, faithful cost, output `lagCount` | **DONE**: `lagInd_runs` (15 steps), `lagInc_runs` (11 steps), `lagStep` (27-step body, re-establishing the invariant), `lagLoop_runs` (`28 j + 1` for `j` positions remaining), `lagScan_runs` (`28 L + 1` from the start registers, counter `= lagCount`), `lagPref_eq_lagCount`, `lagScan_cost_le` (`28 L + 1 <= 28 n L + 1` under the gate). |
| (2) the coordinate driver over all `16(L-1)` coordinates, table writes, `BTabMem` | **NOT DONE** (Section 4).  The per-coordinate `xiSum` and `lagCount` words are now both refined separately, but no driver runs them and stores the two table words. |
| (3) the `(S)` branch | **NOT DONE**. |
| (4) short-circuit assembly of `psiOK` | **NOT DONE**. |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; `lagScan_cost_le` reports just
`[propext, Quot.sound]`): `lagInd_runs`, `lagInc_runs`,
`lagStep`, `lagLoop_runs`, `lagScan_runs`, `lagPref_eq_lagCount`,
`lagScan_cost_le`.  Supporting module-checked (not separately registered)
endpoints include `GenomeFlat`, `lagP`, `lagPref` with `lagPref_succ`,
`lagPref_le` and `lagP_eq`, `bin_mod_val`, the block preservation lemmas
`lagInd_agree`/`lagInc_agree`, the pair-indicator bound `ind_mul_le_one`,
and the invariant `LagInv`.

## 1. The program

The genome region is `GenomeFlat st gb g`, the analogue of `ReadsFlat` for
the candidate: `st.mem (gb + j) = g j` for every `j : Fin L`.

One position is the code tree
`lagBody = .seq (block lagInd) (block lagInc)`, run as
`lagLoop = .loop rJ lagBody` while the remaining-position counter `rJ` is
nonzero.

* `lagInd` (7 instructions): with `p` the walk position and
  `q = (p + t) % L`, form the address `gb + p`, load `g p`, compare it with
  `aa`; form `gb + q`, load `g q`, compare it with `bb`; multiply the two
  indicators.
* `lagInc` (5 instructions): add the pair indicator to the counter, advance
  `p`, recompute `q = (p + t) % L` by one addition and one `mod` (the
  machine has `Bin.mod`, and `mod_exact` is exact even at divisor zero, so
  no side condition is needed), and decrement the remaining counter.

The invariant `LagInv` at `j` positions remaining says: `j <= L`,
`rJ = j`, `rP = L - j`, `rQ = (L - j + t) % L`,
`rCnt = lagPref ... (L - j)`, where

`lagPref hL g aa bb t k = sum_{i<k} (if g (i mod L) = aa and
g ((i mod L + t) mod L) = bb then 1 else 0)`

is the value-form prefix count, plus the fixed register facts and the genome
region.  The one-step recurrence is `lagPref_succ`, the bound
`lagPref k <= k` is `lagPref_le`, and at `k = L` the value form is the `Fin`
form of `lagCount` (`lagP_eq`), so `lagPref L = lagCount` is
`lagPref_eq_lagCount` (through `Finset.card_filter` and
`Finset.sum_fin_eq_sum_range`).

## 2. Runtime

What is refined operationally, with exact `Runs` derivations:

* `lagInd`: `15 = 2*7 + 1` steps;
* `lagInc`: `11 = 2*5 + 1` steps;
* one position: `27 = 1 + 15 + 11` steps (the code tree has one extra
  `seq` dispatch, counted faithfully);
* the loop with `j` positions remaining: `28 j + 1` steps, so from the
  start `28 L + 1` steps for one coordinate;
* under the gate `L <= n`, `28 L + 1 <= 28 n L + 1` (`lagScan_cost_le`).

Together with q18's `42 n + 1` for the boundary score, the two loops cost
`42 n + 28 L + 2` before the table writes (a driver that sequences them
would add at least one dispatch, and no driver is refined), which is
`O(nL)` under the gate; for all `16(L-1)` coordinates this would be
`O(nL)` as well.  **Only the two
per-coordinate word computations are refined in Lean**; the driver, the
writes, `BTabMem`, `(S)` and the assembly are not.

STATUS: <<E43 stays OPEN: this packet refines the lagCount word of the (BND) table build for one coordinate - the pair-indicator block lagInd (15 steps), the counter block lagInc (11 steps, with q = (p+t) mod L recomputed by one addition and one mod), the 27-step body re-establishing the LagInv invariant, and the loop lagLoop at 28 j + 1 steps leaving lagCount in the counter (lagScan_runs, lagPref_eq_lagCount) - so that with q18 both table words are computed per coordinate from the flat input in O(nL) under the gate, but the driver over the 16(L-1) coordinates and the table writes, BTabMem, the (S) branch and the short-circuit assembly of psiOK are not refined, so the whole-guard O(nL) runtime is not proved.>>

## 3. What the verifier checks

[verify_506_guard_q19.py](verify_506_guard_q19.py) parses the module and
checks with exact integer arithmetic: the register scope as Lean resolves
it (q18's table, then q17 only for names q18 does not define), every index
below 32, the registers q19 uses pairwise distinct, the constant registers
never written, and no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
`partial`, `extern`, `implemented_by` or `opaque`; the exact opcode and
operand sequence of `lagInd` (7) and `lagInc` (5), with only `bin` and
`load` instructions; the code trees `lagBody` and `lagLoop`; the `Runs`
costs stated in the module (15 = 2*7+1, 11 = 2*5+1, the body
`27 = 1 + 15 + 11`, the loop `28 j + 1`, the scan `28 L + 1`) and the gate
inequality `28 L + 1 <= 28 n L + 1`; the `LagInv` fields and the
`lagScan_runs` start registers `p = 0`, `q = t % L`, `j = L`, counter `0`;
the position predicate (the module's `lagP` is the value form of the `Fin`
form used by `lagCount`, and the indicator product equals the indicator)
exhaustively over all genomes of length `L <= 4`, every shift `t <= 2L`,
every letter pair; the prefix recurrence
`lagPref (k+1) = lagPref k + indicator`, the bound `lagPref k <= k`, and
`lagPref L = lagCount` (the filtered cardinality) exhaustively on the same
finite family.  It checks no proof term; those are checked by `lake build`.
It reports `OK: 778056 checks passed`, and the review's mutation suite
([lean-506-guard-q19-review-506.md](lean-506-guard-q19-review-506.md) §8)
finds that all 29 program, cost, invariant and definition mutations are
rejected.

## Ledger

- **Question.** Does the guard `Psi_U'` of #506 milestone 3 have an
  operational worst-case `O(nL)` word-RAM runtime in the clean cost model
  (E43), and can the `lagCount` word of the `(BND)` table build be refined
  as a fixed program?
- **Result.** Yes for the `lagCount` word of one coordinate:
  `lagInd_runs`, `lagInc_runs`, `lagStep` (27-step body),
  `lagLoop_runs` (`28 j + 1`), `lagScan_runs` (`28 L + 1`, counter
  `= lagCount`), `lagPref_eq_lagCount`, `lagScan_cost_le`.  The driver, the
  table writes, `BTabMem`, `(S)` and the assembly are not refined, so E43
  stays OPEN.
- **Epistemic class.** Kernel-checked Lean for the two blocks and the loop
  (`lake build --wfail` clean for the module and for `AssemblyP1`;
  registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  arithmetic check of the program text and costs in the verifier.
  Independently reviewed: [lean-506-guard-q19-review-506.md](lean-506-guard-q19-review-506.md)
  §Verdicts -- PASS with repairs R1-R3.
- **Assumptions.** Exactly `epsilon = 1/20` (the stage is combinatorial
  and does not use the noise rate); `0 < L`; word width `w`; the flat
  genome region `GenomeFlat st gb g` with `gb + L <= 2^w`, `4 <= 2^w`,
  `L < 2^w`, `2 L < 2^w`; register inputs `L`, `gb`, the letters, `t`, and
  the start values `p = 0`, `q = t % L`, `j = L`, counter `0`.  The gate is
  used only for the word fits and the final `O(nL)` accounting.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM9.lean`; the seven
  `#print axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q19.py](verify_506_guard_q19.py) (778056 checks, OK);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) This Mathlib spells the finset sum
  `∑ i ∈ s, f i`, not `∑ i in s, f i`; the latter is a parse error, so the
  range-sum formulation was rewritten in the accepted form. (2) A `def`
  for the position predicate loses its `Decidable` instance in dependent
  `if` terms; an `abbrev` keeps it, which fixes the `if lagP ... then 1
  else 0` sums. (3) `rw [Nat.mod_eq_of_lt hk]` fails on the dependent
  `Fin` index `⟨i % L, _⟩` (motive not type correct); `simp only` handles
  the dependent rewrite. (4) Naming both the positivity assumption and the
  register fact `hL` shadowed them; the scan uses `hL0` for `0 < L` and
  `hL` for `regVal rL = L`. (5) The `-M` memory flag is not a diagnostic
  here: even a file that only imports q18 exceeds 4 GB, so failures under
  `-M 3000` said nothing about this module; the unbounded build is the
  reliable check. (6) Long full-file checks were repeatedly killed by the
  backend during this session; checking prefixes as short standalone files
  (with a closing `end`) located each elaboration error without losing work.
- **Recommended next packet.** The coordinate driver: run `xiLoop` (q18)
  and `lagLoop` (q19) per coordinate, store the two words at
  `base + 2 j` and `base + 2 j + 1`, prove the resulting memory satisfies
  `BTabMem`, and compose with q17's `bndLoop_runs` into one `(BND)` stage
  derivation; then the `(S)` branch and the short-circuit assembly.
- **Branch and commit.** `research/506-s50-leanq19-20261217`, based on
  `origin/research/506-s50-leanq18-20261217` (`07947cfd`) with
  `origin/optimal-noisy` merged.  Lean commit: `6a655638` (the module, the
  verifier and the seven endpoint registrations); the note and the E43
  update follow in the next commit.  The independent review is on
  `research/506-s50-leanq19chk-20261217`, which merges
  `origin/optimal-noisy` (tip `e4b925df`, including the q18 review) into
  the packet tip.

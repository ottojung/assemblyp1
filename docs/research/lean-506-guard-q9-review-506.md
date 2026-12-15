# Independent Lean review of the guard letter-pass/`(U')` operational refinement (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **PASS with repairs R1 (documentation only, in the Lean module
docstring; module and root rebuilt after the repair).** Session 50,
2026-12-15, review branch `research/506-s50-leanq9chk-20261215`, based on
`origin/research/506-s50-leanq9-20261215` (tip `e33efd7b`) merged with
`origin/optimal-noisy` (`656d1a35`). Reviewed packet: commit `e33efd7b`
(`AssemblyP1/Noisy5BLGuardRAM.lean`, `docs/research/lean-506-guard-q9-506.md`,
`docs/research/verify_506_guard_q9.py`, E43 gap-map entry). Exactly
`epsilon = 1/20`; no other noise rate is considered. No milestone
completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime theorem or
general lower bound is claimed, and E43 remains OPEN.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)`). This review changes no goal.

## Verdicts

| Packet check | Verdict | Evidence |
|---|---|---|
| (1) Builds with `lake build --wfail` (module and `AssemblyP1`); no `sorry`/`admit`/new axiom; `#print axioms` of the four endpoints; proof-link checker | **PASS with repairs R1** | Section 1: `AssemblyP1.Noisy5BLGuardRAM` built (9372 jobs), then `AssemblyP1` (10052 jobs), both clean; all four registered endpoints report `[propext, Classical.choice, Quot.sound]`; comment-stripped scan finds no forbidden constructs; `scripts/check-headlines.py` passes. R1: the module docstring claimed cost `<= 64*(nL)+64` and sums in "registers"; repaired to the proved `256*(nL)+64` and accumulator memory, then rebuilt. |
| (2) Theorem statements say what the note claims: real `CleanRAMMachine.Code` with `Runs` derivation; hypotheses reasonable and non-vacuous; same `(U')` bit as `psiOK`; cost bound is the `Runs` cost | **PASS** | Section 2: `letterPass`/`uCode` are built from `Instr` lists via `block`/`.seq`/`.loop` (`CleanRAMMachine.Code`), and the headline is an existential `Runs (.seq letterPass uCode)` derivation whose cost argument is simultaneously bounded by `256*(nL)+64`. Hypotheses are explicit (flat layout, zeroed counter/accumulator regions, gate) and satisfiable: a kernel-checked scratch witness at `n=140000000`, `L=2`, `u=3` is given in Section 2. The `rOK` value is `if uOK r then 1 else 0` for the same `uOK` term that is the last conjunct of `psiOK`. |
| (3) Note and gap-map entry: E43 stays OPEN, no milestone claimed, accounting labelled accounting-only and arithmetically right, verifier checks something real | **PASS** | Section 3: E43 label is `OPEN` in both note and gap map; corrected charges are explicitly "accounting requirements, not proved `Runs` costs"; the bound `<= 2048*(nL)+L+1024` is re-derived symbolically here (coefficient `<= 507`, constant `<= 277`); `verify_506_guard_q9.py` recomputes the cost formulas, the `(Q)` threshold, the accounting grid and the exponent pattern with exact integer arithmetic. Minor observation: the verifier's worst-ratio grid point has `u=2` (outside `u>=3`); the bound is still verified there, so nothing load-bearing depends on it. |

Overall for merge into `optimal-noisy`: **PASS with repairs** R1
(documentation only, applied on this review branch; Lean module and root
rebuilt after the repair). The letter pass and `(U')` stages are genuinely
refined operationally; the remaining guard stages are not, so E43 stays OPEN.

## 1. Builds, axioms, forbidden constructs (check 1)

Independent rerun on `billy-dev` (Lean `v4.34.0`, `LEAN_NUM_THREADS=2`, one
build at a time). Disk had only ~12 GB free, so per packet instructions
only needed modules were built: the worktree `.lake/build` (796 MB) and
`.lake/config` were copied from `/home/lubko/ap1-506/check` and
`.lake/packages` was symlinked read-only to that source (the source was
not modified; Mathlib was not rebuilt). The copied `.lake` was deleted
after the review.

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM` -- success,
  `Built AssemblyP1.Noisy5BLGuardRAM (439s)`, 9372 jobs, zero
  `error:`/`warning:` lines.
* `lake build --wfail AssemblyP1` -- `Build completed successfully
  (10052 jobs)`, zero `error:`/`warning:` lines, zero `sorryAx` in the log.

The four registered `#print axioms` entries (`AssemblyP1.lean:1982-1985`)
report exactly
`[propext, Classical.choice, Quot.sound]` for `guardLetterUOK_runs`,
`letterPass_runs`, `uCode_runs` and `uOK_iff_nat`. A comment-stripped scan
of `AssemblyP1/Noisy5BLGuardRAM.lean` finds no `sorry`, `admit`, `axiom`,
`native_decide`, `implemented_by`, `unsafe`, `opaque` or `extern`
(8 `set_option maxHeartbeats` uses only raise elaboration limits; the
kernel check above is the evidence). `python3 scripts/check-headlines.py`
passes (98 manuscript ledger results, 133 headline statements, 52
MainResults signatures all linked).

**Repair R1 (applied).** The module docstring (lines 17-23) claimed the
accumulator sums live in "sum registers" and that the derivation "costs at
most `64 * (n * L) + 64`". The proved theorem gives sums in accumulator
*memory* at cost `1 + (16*(nL) + 136n + 13) + 111 <= 256*(nL) + 64`, and
`64*(nL)+64` is false already at `L=2` (it would need `136n+61 <= 48nL`).
The docstring now states the proved cost and the memory location; the
module and root were rebuilt clean after the edit (the builds above are
post-repair). No theorem statement or proof was changed.

## 2. Do the statements say what the note claims? (check 2)

**Real program, real derivation.** `letterPass = .seq setupCode outerCode`
and `uCode = .seq (block […]) (.seq uLoop (block uFinal))` are terms of
`CleanRAMMachine.Code` (`skip | prim | seq | branch | loop`,
`AssemblyP1/CleanRAMMachine.lean:88`) built from fixed `Instr` lists
(`innerStep` 7 instructions, `afterStep` 14, `uStep` 8, `uFinal` 14). The
results are `Runs` derivations assembled from `Runs.prim/seq/more/done`
and `block_runs`, with loop-exit side conditions discharged from the
register invariants (`rI`, `rJ`, `rA2` nonzero exactly while iterations
remain). There is no definitional shortcut: the final states are
characterised register-by-register/memory-cell-by-memory-cell from the
step semantics, and termination is the existence of the derivation.

**Headline statement.** `guardLetterUOK_runs` (`Noisy5BLGuardRAM.lean:2813`)
concludes, from `gate L u n = true`, `2 <= L`, `3 <= u`, `2 <= n`, the flat
layout `ReadsFlat s 0 r`, zeroed counters/accumulators
(`CntMem s (n*L) (fun _ => 0)`, `AccMem s (n*L+4) (n*L+8) 0 0`) and the
six input-register equations, that some `t` satisfies
`Runs (.seq letterPass uCode) s t (1 + (16*(n*L) + 136*n + 13) + 111)` with
that cost `<= 256*(n*L) + 64`, `regVal t rOK = if uOK r then 1 else 0`, and
`AccMem t (n*L+4) (n*L+8) (letterSum r) (letterSqSum r)`. The cost bound is
therefore a bound on the `Runs` derivation cost itself, as claimed. The
zeroed-region hypotheses are assumptions of the input layout (disclosed
in note Section 1), not proved preprocessing; the unused `setupCounters/
setupSums/setupSqs` definitions in the module do not affect any theorem.

**Same `(U')` bit.** `psiOK` ends with the conjunct `uOK r`
(`AssemblyP1/Noisy5BLGuardExact.lean:879`), where `uOK` is the integer
decision `decide (180 * ∑ a, (n * letterSqSum r a - (letterSum r a)^2) <=
37 * L * n * (n-1))`. `uOK_iff_nat` proves this equals the natural-number
form computed by `uCode`'s final block, and `uOK_value` restates the
register value `(LHS' < RHS') + (LHS' = RHS')` as `if uOK r then 1 else 0`.
So `rOK` is the same bit `psiOK` uses (and `uOK_iff` there identifies it
with `Udecide`); no look-alike predicate is introduced.

**Non-vacuity.** The gate holds iff
`10^7 * L * (u + ceilLog2 L + 3) <= n` (`gate_eq_true_iff`), so the smallest
instance at `L=2`, `u=3` is `n = 140000000` (`ceilLog2 2 = 1`). I verified
in a scratch file compiled with `lake env lean` (kernel-checked, not
committed to the library) that at `n=140000000`, `L=2`, `u=3` there is a
state `s : State (width n L)` satisfying every headline hypothesis for the
all-zero reads `r = fun _ _ => ⟨0, _⟩`: registers given by an if-chain on
`rN/rL/rBase/rCnt/rSumBase/rSqBase` with `encode w` values (exactness from
`uWordFits_of_gate`: `n, L, n*L <= Pw < 2^width`, `n*L+12 <= 2^width`), and
constant-zero memory, which makes `ReadsFlat`, `CntMem` and `AccMem`
hold by `rfl`. Hence the hypotheses are satisfiable and the theorem is not
vacuous. The word fits themselves (`uWordFits_of_gate`,
`uStatFits_of_gate`) are proved in-module from `gate_facts`
(`W >= 35`, `n, L, n*L, u <= Pw = 2^W`, `Pw^k < 2^(16W)` for `k < 16`).

## 3. Note, gap map, accounting, verifier (check 3)

**E43 stays OPEN.** The note's status line, Section 0 table, Section 2 and
ledger all say the remaining stages (gate test, primitivity, `(V)`,
`(UM)`, `(BND)`, `(Q)`, `(S)`, assembly) have no `Runs` refinement and
claim no milestone completion. Gap-map entry E43 has `LABEL: OPEN`, its
`STATUS` quotes the same sentence, and this review updates its
`AUDIT`/`AUDIT-STATUS` to point here while keeping the label `OPEN`
(merged `origin/optimal-noisy` content on both sides was preserved).

**Accounting is labelled and arithmetically right.** Section 2 calls the
corrected charges "accounting requirements, not proved `Runs` costs" and
the total "an accounting statement, not a proved `Runs` cost". I
re-derived the total independently. With the proved part
`1 + (16nL + 136n + 13) + 111`, primitivity `L^2+2L+4`, `(V)/(UM)`
`8nL+8`, `(BND)` `64nL + 64L^2 + 64`, `(Q)` `16u+64`, `(S)` `200nL+4`
(for `L <= 17`) and assembly `8+L`, under the gate consequences
`L <= n`, `u <= n` (so `L^2 <= nL`, `n <= nL`, `L <= nL`):
the `nL` coefficient is at most `16+136 + 3 + 8 + 128 + 16 + 200 = 507`
and the constant at most `277`, plus the `+L` term -- well inside
`2048*(nL) + L + 1024`. The `(Q)` correction is exact:
`8u+8 < 6u+25 = G_Q` iff `u <= 8`, and `16u+64 >= G_Q` for all `u`.
The `(BND)` charge `64(nL) + 64L^2 + 64` is presented as an honest
allowance, not a derived cost; as accounting it is conservative relative
to the summed bound above. The combined-cost bound's extremal case is
`L=2`: `136n + 61 <= 240*n*L` holds since `240*n*2 - 136n - 61 = 344n - 61 > 0`.

**Verifier.** `verify_506_guard_q9.py` (stdlib only, exact integers) checks
[A] the `Runs` cost formulas from the instruction counts
(`16L+1`, `121`, `16(nL)+136n+13`, `111`, combined `<= 256(nL)+64`),
[B] the `(Q)` threshold, [C] the corrected accounting bound on a grid
including boundary shapes `L=n`, `u=n`, `L=2..17`, and [D] the
`Pw^k < 2^(16W)` exponent pattern and threshold fits. It does not read the
Lean file, so [A] verifies the note's arithmetic against the stated
instruction counts rather than the kernel derivations -- but those
derivations are kernel-checked in Section 1 above, and the arithmetic is
re-derived independently here. It prints `OK`; 
`python3 docs/research/verify_506_m2_gap_map.py` prints
`OK: 877 gap-map checks passed`, and
`python3 scripts/check-research-docs.py` passes.

## Ledger

- **Question.** Independent review of #506 milestone 3 packet
  `research/506-s50-leanq9-20261215` (`e33efd7b`): does the Lean module
  prove what the note claims, with E43 correctly left OPEN?
- **Result.** Yes for the two named stages, after documentation repair
  R1. `guardLetterUOK_runs` is a genuine `Runs` derivation for the fixed
  `letterPass + uCode` program deciding the same `uOK` bit `psiOK` uses,
  with sums in accumulator memory and cost `<= 256*(nL)+64` under the
  gate; hypotheses are satisfiable (witness at `n=140000000, L=2, u=3`).
  E43 stays OPEN; corrected charges are accounting only and re-derived.
- **Epistemic class.** Kernel-checked Lean (both `--wfail` builds clean;
  four endpoints standard-axioms only; scratch non-vacuity witness
  kernel-checked) plus exact finite/symbolic arithmetic re-derived here.
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 2`, `L >= 2`, `u >= 3`;
  gate true for word fits; flat layout with zeroed counter/accumulator
  regions as explicit input hypotheses.
- **Evidence.** This review; note `lean-506-guard-q9-506.md`;
  `verify_506_guard_q9.py` (`OK`); `verify_506_m2_gap_map.py` (`OK`);
  `scripts/check-headlines.py` and `scripts/check-research-docs.py` pass.
- **Failed approaches.** None for the packet itself. Environment note: a
  full `cp -a` of the 8.8 GB source `.lake` was killed (SIGKILL) with the
  disk at 4.3 GB free; recovered by deleting the partial copy and using
  copied `build`/`config` plus symlinked read-only `packages` (11 GB free),
  building only the needed modules. No source files in
  `/home/lubko/ap1-506/check` were modified.
- **Recommended next packet.** Operational refinement of `(V)` and `(UM)`
  over the accumulator memory produced here (as the note recommends),
  then primitivity, `(Q)` at `16u+64` and `(BND)` at the honest charge,
  then assembly; E43 reconsidered only after a single short-circuit
  `psiOK` program exists.
- **Branch and commit.** `research/506-s50-leanq9chk-20261215`, based on
  `origin/research/506-s50-leanq9-20261215` (`e33efd7b`) merged with
  `origin/optimal-noisy` (`656d1a35`); this review commit on top.

Overall for merge into `optimal-noisy`: **PASS with repairs**

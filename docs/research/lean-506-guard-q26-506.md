# Operational word-RAM refinement of the `(S)` linear test `smallLinOK`, part 5: the rest of the per-word prefix and the accumulator update (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM16.lean`; the `B_w` stage, the threshold
numerator, the denominator, the q22 comparison and the accumulator
multiply, composed after the q24 stage into one `Runs`**.  Independently reviewed in
[lean-506-guard-q27-review-506.md](lean-506-guard-q27-review-506.md)
(PASS with repairs R1-R3, documentation and verifier).  Session 50,
2026-12-18, branch `research/506-s50-leanq26-20261218`, based on
`origin/research/506-s50-leanq25chk-20261218` (tip `c5b56321`).
Exactly `epsilon = 1/20`; no other noise rate is considered.  No milestone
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
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q25-506.md](lean-506-guard-q25-506.md) (the
support-as-starts equivalence, the scratch-memory lemmas, the width
bounds, the reload block and `supQ24_runs`), with the q25 review
[lean-506-guard-q25-review-506.md](lean-506-guard-q25-review-506.md);
[lean-506-guard-q22-506.md](lean-506-guard-q22-506.md) (`B_w`, the
threshold words and `linCmp_runs`), [lean-506-guard-q24-506.md](lean-506-guard-q24-506.md)
(the per-read window products, `fhatInt`, the multiplicity and the
absolute numerator), and [lean-506-guard-q21-506.md](lean-506-guard-q21-506.md)
(the `(S)` gate and the letter-mean test).  The clean operational model is
that of `AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`);
the exact decision `smallOK` and the `Frac` test are those of
`AssemblyP1/Noisy5BLGuardExact.lean`, the word fits those of
`AssemblyP1/Noisy5BLGuardCost.lean` (`smallFit`, `pow59_le_pw`), and the
flat input regions are `AssemblyP1.Noisy5BLGuardRAM.ReadsFlat` and
`AssemblyP1.Noisy5BLGuardRAM9.GenomeFlat`.

Companion finite verifier:
[verify_506_guard_q26.py](verify_506_guard_q26.py) (standard library only;
exact integer arithmetic; no randomness; it parses the Lean programs and
pins the full declarations of the registered endpoints, and rejects a
mutation suite).

## 0. Result

`psiOK`'s `(S)` branch is `SconjSmall`, the conjunction of `gateSmall`,
`UMsmall` and the linear test `smallLinOK` over `suppSmall`.  The q22-q25
modules refined the per-word comparison and its inputs and left the
multiplicity and the absolute numerator of the window at the current
start in registers.  This packet finishes the rest of that per-word
prefix.

| Packet item | State in this note |
|---|---|
| (1) The rest of the per-word prefix for one window start: `B_w`, the threshold numerator and denominator, `linCmp_runs`, composed after `supQ24_runs`, with the accumulator multiply into cell 5, as one `Runs` with explicit cost, every intermediate word below `2^w` | **DONE** for the prefix: `supPrefix_runs` composes `supQ24_runs` with `supSuffix_runs` into one `Runs` of cost `24 L^2 + 4 L + n (56 L + 22) + 10 * clog 2 ((2 L + c - 1)/c) + 153`, leaving `sT = linT`, `sDen = linDen`, `sBit` the `smallOK` bit and cell 5 equal to `ok * bit`. |
| (2) `smallLinOK` over `suppSmall` via a per-start loop with the invariant `SupInv`, one `Runs` with the `smallLinOK` bit | **NOT DONE.** The step's register facts are produced, but the suffix overwrites `sRb`/`sGb` (registers 24, 25) and the loop invariant at `i + 1` is not established. |
| (3) Short-circuit assembly of `gateSmall`, `UMsmall` and `smallLinOK` into one `Runs` for `SconjSmall` | **NOT DONE.** |
| (4) Short-circuit assembly of every refined stage into one `Runs` for the whole guard with an explicit `O(nL)` cost bound | **NOT DONE.** |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`): `tauPrep_spec`, `denPrep_spec`,
`accBlock_spec`, `incBlock_spec`, `bStage_runs`, `supSuffix_runs`,
`supPrefix_runs`.

## 1. What is established

### 1.1 Register choreography

The remaining stages reuse registers of the earlier ones, so the prefix
moves values explicitly:

* the `B_w` stage reads the multiplicity in `sBCnt = 23`, the same
  register as `sB2`; the multiplicity is moved there from `sC = 29`, so
  `B2` must be reloaded (`denPrep`) from the scratch cell `2` before the
  denominator block;
* the threshold numerator reads `u` in `sU = 2`, which the reload block
  set to `1`; `tauPrep` loads `u` from the scratch cell `1` (destroying the
  `1` in register 2, which no later stage of the body needs), and sets the
  numerator's own `1` in `sBOne = 4`;
* the denominator block reads `B2` in register `26`;
* the comparison reads `d` in `sCmpD = 4` (moved from `sD = 30`) and
  `L n` in `sN = 0` (computed from `L` in register 1 and `n` in register 0);
* the threshold numerator writes its temporaries into registers `24` and
  `25`, which are `sRb` and `sGb`; the suffix therefore does not restore
  `rb` and `gb`.  The reload block of the next iteration does.

### 1.2 The `B_w` stage

`bStage` is `mov sBCnt sC; bsmallCode`.  `bStage_runs` proves: from
`c = countSmall hL0 g w` in `sC`, `0 < c <= L`, `L` in `sL` and
`3 L + 1 < 2^width`, the stage runs in `10 * clog 2 ((2 L + c - 1)/c) + 21`
steps and leaves `B_w = clog 2 ((2 L + c - 1)/c)` in `sClog = 14`,
preserving every register outside `[4, 6, 13, 14, 15, 16]` and the memory.
The `B_w` value is `Bsmall hL0 g w` by definition.  At most `6` halvings
under `L <= 17`, hence at most `81` steps.

### 1.3 The threshold numerator

`tauStage` is `block tauPrep; block tauNumPrep`, where
`tauPrep = [imm 4 1, imm 18 1, load 2 18]`.  `tauPrep_spec` gives the
register effects, and `tauNumStage_runs` (q22) gives
`(regVal t sT : ℤ) = (tauLinSq hn hL0 u g w).num` in `11` steps.  The
composed stage costs `19` steps.

### 1.4 The denominator

`denStage` is `block denPrep; block linDenPrep`, where
`denPrep = [imm 18 2, load 26 18]` reloads `B2` from the scratch cell `2`.
`linDenPrep_spec` (q22) computes `sDen = L n B2`, which is
`linDen = diffSmall.den = L n (2 * 56^(L-1))`.  The composed stage costs
`11` steps; the two word fits are `L n < 2^width` and
`L n B2 < 2^width`, both from `Pw`-powers.

### 1.5 The comparison, the accumulator and the increment

`cmpStage` is `mul 0 1 0; mov 4 30; block bndCmp`: it computes `L n` into
`sN`, moves `d` into the comparison's `rD`, and `linCmp_runs` (q22)
produces the `smallOK` bit in `sBit = 3` at cost `19`.

`accStage` is `block [imm 18 5, load 8 18, mul 8 8 3, store 18 8]`:
`accBlock_spec` proves that cell `5` becomes `ok * bit` and that every
other address is unchanged.  `incStage` is `block [imm 18 1, add 19 19 18]`
and increments the window start.

### 1.6 The composed prefix

`supPrefix_runs` composes `supQ24_runs` (q25) and `supSuffix_runs`:

```
Runs ((supReloadCode; cntCode; fhatCode; dCode).seq supSuffix) st t
  (24 L^2 + 4 L + n (56 L + 22) + 10 * clog 2 ((2 L + c - 1)/c) + 153)
```

with `c = countSmall hL0 g (nodeWindow hL0 g ⟨i, hi⟩)`, and leaves
`sP = i + 1`, `sT = linT`, `sDen = linDen`, `sBit` the `smallOK` bit and
`memVal t 5 = ok * bit`; every address other than `5` keeps its value.

## 2. Runtime

What is refined operationally, with exact `Runs` derivations:

| Piece | Cost |
|---|---|
| `bStage` | `1 + 1 + (10 * clog 2 x + 19) = 10 * clog 2 x + 21` |
| `tauStage` | `1 + 7 + 11 = 19` |
| `denStage` | `1 + 5 + 5 = 11` |
| `cmpStage` | `1 + 1 + (1 + 1 + 15) = 19` |
| `accStage` | `9` |
| `incStage` | `5` |
| `supSuffix` | `1 + (10 C + 21) + (1 + 19 + (1 + 11 + (1 + 19 + (1 + 9 + 5)))) = 10 C + 89` |
| `supPrefix` | `1 + (24 L^2 + 4 L + n(56 L + 22) + 63) + (10 C + 89) = 24 L^2 + 4 L + n(56 L + 22) + 10 C + 153` |

with `x = (2 L + c - 1)/c` and `C = clog 2 x`.  Under `L <= 17` we have
`C <= 6`, so `supPrefix` costs at most `974 n + 7217`.

STATUS: <<E43 stays OPEN: this packet completes the rest of the per-word prefix of the (S) linear test after the q24 stage - the B_w ceil-halving stage, the threshold numerator tauLinSq.num, the denominator L n (2 * 56^(L-1)), the q22 comparison linCmp_runs and the accumulator multiply into cell 5 - and composes it with supQ24_runs into one Runs of cost 24 L^2 + 4 L + n (56 L + 22) + 10 * clog 2 ((2 L + c - 1)/c) + 153 (at most 974 n + 7217 for L <= 17), with every intermediate word proved below 2^width; but the loop over the L starts, the smallLinOK bit, the (S) assembly and the short-circuit assembly of psiOK are not refined, so the whole-guard O(nL) runtime is not proved. The prefix takes B2, the scratch cells 0..5, the flat read and genome regions, the read length in sL, the window start and the accumulator bit as prepared inputs and computes none of them; the suffix does not restore the registers rb and gb (24, 25) that the threshold numerator overwrites, so SupInv at i + 1 is not yet established.>>

## 3. What the verifier checks

[verify_506_guard_q26.py](verify_506_guard_q26.py) parses the module and
checks with exact integer arithmetic:

* the new register aliases `sBOne = 4` and `sDenB2 = 26`, resolved through
  the tables of `Noisy5BLGuardRAM4` and `Noisy5BLGuardRAM12`;
* the exact opcode/operand sequences of `tauPrep`, `denPrep`, `accBlock`
  and `incBlock`, and their declared lengths;
* the exact right-hand sides of the stage `Code` definitions `bStage`,
  `tauStage`, `denStage`, `cmpStage`, `accStage`, `incStage` and
  `supSuffix` (whitespace-normalised full text, not a substring);
* the full declarations (binders and type) of the seven registered
  endpoints and of `memVal_congr`, compared verbatim after whitespace
  normalisation - not by substring;
* the two cost identities of the composition over the whole parameter
  range;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` occurs in the module;
* the exact ordered list of `#print axioms
  AssemblyP1.Noisy5BLGuardRAM16.*` registrations in `AssemblyP1.lean`;
* a mutation suite (immediate, opcode, operand, dropped instruction,
  length, statement-level, cost, registration, register-table and
  forbidden-token mutations) is rejected.

It checks no proof term; those are checked by `lake build`.

## Ledger

- **Question.** Can the rest of the per-word prefix of the `(S)` linear
  test - `B_w`, the threshold numerator, the denominator, the comparison
  and the accumulator multiply - be composed after the q24 stage into one
  charged `Runs` derivation with explicit cost and word fits, and what part
  of E43 does this packet close?
- **Result.** Yes for the prefix: `supPrefix_runs` is one `Runs` of cost
  `24 L^2 + 4 L + n (56 L + 22) + 10 * clog 2 ((2 L + c - 1)/c) + 153`
  (at most `974 n + 7217` for `L <= 17`) leaving the comparison bit, the
  threshold numerator, the denominator and the accumulator product
  `ok * bit` in cell 5, with every intermediate word below `2^width`.  The
  loop over the starts, the `smallLinOK` bit, the `(S)` assembly and the
  whole-guard assembly are not done, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  the module and for `AssemblyP1`; the seven registered endpoints report
  only `[propext, Classical.choice, Quot.sound]`), plus a structural,
  statement-level and arithmetic check of the parsed programs and
  declarations in the verifier, and the independent review
  [lean-506-guard-q27-review-506.md](lean-506-guard-q27-review-506.md).
- **Assumptions.** Exactly `epsilon = 1/20` (the stages are combinatorial
  and do not use the noise rate); `n >= 1`, `2 <= L <= 17` where the `(S)`
  branch applies; word width `width n L`; `gate L u n = true`; the read and
  genome regions are flat and the addresses fit
  (`rb + n L + L < 2^width`, `gb + L <= 2^width`); the window start
  `i < L`; `B2 = 2 * 56^(L-1)` is a prepared register input; the scratch
  cells `0..5` hold `n`, `u`, `B2`, `rb`, `gb` and the accumulator bit.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM16.lean`; the seven
  `#print axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q26.py](verify_506_guard_q26.py) (OK, 200242 checks,
  21 mutations rejected); [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) `obtain` on the long conjunction returned by
  `supQ24_runs` fails with a dependent-elimination error on the final
  memory equality (`t.mem = st.mem`); destructing the tuple one component
  at a time and projecting the memory equality (`hrest.2.2`) avoids it.
  (2) `by decide` does not synthesize `Decidable (preserves r (.prim i))`;
  state the primitive case through `preservesInstr` (`preserves_prim`).
  (3) `linDenPrep_spec` returns only the register equality, not a `Runs`
  with a witness: the `Runs` is `block_runs` separately.  (4) The
  `B_w` stage needs `3 L + 1 < 2^width`; comparing with `Pw` directly in a
  larger term is expensive, so the width bounds are isolated in their own
  lemmas (`three_mul_add_one_lt_width`, `mul_L_n_lt_width`,
  `mul_L_n_B2_lt_width`, `succ_lt_width`).
- **Recommended next packet.** The loop over the `L` starts: restore `rb`
  and `gb` (registers 24, 25) before the next iteration, prove the step of
  `SupInv` from `supPrefix_runs` and the bit semantics, then the exit case
  with `smallLinOK_iff_all_starts`, and the `(S)` short-circuit assembly.
- **Branch and commit.** `research/506-s50-leanq26-20261218`, based on
  `origin/research/506-s50-leanq25chk-20261218` (`c5b56321`).  The Lean
  commit carries the module and the registrations; the commit carrying
  this note, the verifier and the E43 update follows at push time.

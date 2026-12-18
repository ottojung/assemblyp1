# Operational word-RAM refinement of the `(S)` linear test `smallLinOK`, part 6: the loop over the window starts (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM17.lean`; the per-start loop and the
`smallLinOK` accumulator bit**.  Independently reviewed in
[lean-506-guard-q27-review-506.md](lean-506-guard-q27-review-506.md)
(PASS with repairs R1-R3, documentation and verifier).  Session
50, 2026-12-18, branch `research/506-s50-leanq27-20261218`, based on
`origin/research/506-s50-leanq26-20261218` (tip `787895cf`).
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

Predecessors: [lean-506-guard-q26-506.md](lean-506-guard-q26-506.md) (the
rest of the per-word prefix, `supPrefix_runs`), with the q25 note
[lean-506-guard-q25-506.md](lean-506-guard-q25-506.md) and the q25 review
[lean-506-guard-q25-review-506.md](lean-506-guard-q25-review-506.md) (the
support-as-starts equivalence, `SupIn`/`SupInv`, `supQ24_runs`),
[lean-506-guard-q24-506.md](lean-506-guard-q24-506.md) (the per-read window
products and the absolute numerator), [lean-506-guard-q22-506.md](lean-506-guard-q22-506.md)
(`B_w`, the threshold words and `linCmp_runs`) and
[lean-506-guard-q21-506.md](lean-506-guard-q21-506.md) (the `(S)` gate and
the letter-mean test).  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`); the exact
decision `smallOK` and the `Frac` test are those of
`AssemblyP1/Noisy5BLGuardExact.lean`, the word fits those of
`AssemblyP1/Noisy5BLGuardCost.lean`, and the flat input regions are
`AssemblyP1.Noisy5BLGuardRAM.ReadsFlat` and
`AssemblyP1.Noisy5BLGuardRAM9.GenomeFlat`.

Companion finite verifier:
[verify_506_guard_q27.py](verify_506_guard_q27.py) (standard library only;
exact integer arithmetic; no randomness; it parses the Lean programs and
pins the full declarations of the registered endpoints, and rejects a
mutation suite).

## 0. Result

`psiOK`'s `(S)` branch is `SconjSmall`, the conjunction of `gateSmall`,
`UMsmall` and the linear test `smallLinOK` over `suppSmall`.  The q26
module finished the per-word prefix at one window start; this packet turns
it into the loop over the `L` starts and derives the `smallLinOK`
accumulator bit.

| Packet item | State in this note |
|---|---|
| (1) The loop over the `L` window starts: restore `rb`/`gb`, prove the `SupInv` step from `supPrefix_runs` and the bit semantics, the exit case via `smallLinOK_iff_all_starts`, one `Runs` for the loop with explicit cost and the `smallLinOK` bit | **DONE.** `supBody_step_runs` advances `SupInv` from `i` to `i + 1`; `supLoop_runs` runs the loop by induction on `L - i` in at most `(L - i) (974 n + 7222) + 1` steps; `supLinOK_runs` (entry test included) leaves `memVal 5 = (if smallLinOK ... then 1 else 0)` in at most `L (974 n + 7222) + 5` steps, i.e. `O(nL)` at `L <= 17`. |
| (2) Short-circuit assembly of `gateSmall`, `UMsmall` and `smallLinOK` into one `Runs` for `SconjSmall` | **NOT DONE.** |
| (3) Short-circuit assembly of every refined stage into one `Runs` for the whole guard with an explicit `O(nL)` cost bound | **NOT DONE.** |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`): `clog_six`,
`supPrefix_cost_le`, `ok_final_eq`, `supBody_step_runs`, `supLoop_runs`,
`supLinOK_runs`.

## 1. What is established

### 1.1 The loop program

`supCond` is the single instruction `[.bin .lt rCond sP sL]`; `supBody` is
`supPrefixCode.seq (block supCond)`, where `supPrefixCode` is exactly the
code of the q26 `supPrefix_runs`; `supLoop` is `.loop rCond supBody`; and
`supLinCode` is `(block supCond).seq supLoop`, the loop with its entry
test.

`supCond_spec` computes `rCond = (if sP < sL then 1 else 0)`.  The prefix
never writes the read length (`supPrefixCode_preserves_sL`), so at every
iteration the test compares the start `i` with the same `L`.

### 1.2 The per-iteration step

`supBody_step_runs` takes `SupInv hn hL0 hL st u B2 rb gb g rr i ok` at a
start `i < L` and returns a `Runs` of `supBody` of cost
`24 L^2 + 4 L + n (56 L + 22) + 10 C + 153 + 4` (the prefix plus the
`1 + 3` of the sequence and the test), with

* `SupInv ... (i + 1) (ok * bit)`, where
  `bit = if smallOK hn hL0 hL u g (nodeWindow hL0 g ⟨i, hi⟩) rr then 1 else 0`;
* `regVal t rCond = (if i + 1 < L then 1 else 0)`.

The `SupIn` field is re-established because the prefix only changes the
scratch cell `5`: the flat read and genome regions start at `rb, gb >= 8`
so they avoid address `5`, and each region address fits a word
(`rb + a L + b < rb + n L + L < 2^width`).  The meaning field is the
arithmetic of `0/1` bits: `ok * bit = 1` iff `ok = 1` and `bit = 1`
(`mul_eq_one`), and `bit = 1` iff the window passes (`ite_one_eq_one`), so
the accumulated meaning extends from `j < i` to `j < i + 1`.  The registers
`rb` and `gb` (24, 25), which the threshold numerator overwrites, are
reloaded from the scratch cells `3` and `4` by `supReload` at the start of
the next iteration; `SupInv` itself does not need them as registers.

### 1.3 The loop

`supLoop_runs` is an induction on `d = L - i`: at `d = 0` the start is `L`,
the test is `0` and `Runs.done` costs `1`; at `d + 1` the step runs, the
start becomes `L - d`, and the induction hypothesis applies.  The cost is
`(L - i) (974 n + 7222) + 1`.

### 1.4 The final bit

At `i = L` the invariant gives `ok <= 1` and
`ok = 1 ↔ ∀ j : Fin L, smallOK ... j = true`.  Since `j.val < L` is
automatic and `smallLinOK_iff_all_starts` identifies the conjunction over
the starts with the conjunction over `suppSmall`, `ok_final_eq` concludes
`ok = (if smallLinOK ... then 1 else 0)`.  `supLinOK_runs` runs the entry
test and the loop from `SupIn`, `sP = 0` and accumulator `1`, and returns
that bit in cell `5`.

## 2. Runtime

What is refined operationally, with exact `Runs` derivations:

| Piece | Cost |
|---|---|
| one prefix | `24 L^2 + 4 L + n (56 L + 22) + 10 C + 153`, at most `974 n + 7217` for `L <= 17` |
| the test | `3` |
| one body | prefix `+ 4` |
| one loop iteration | at most `974 n + 7222` |
| the loop from `i` | at most `(L - i) (974 n + 7222) + 1` |
| entry test and loop | at most `L (974 n + 7222) + 5` |

with `C = clog 2 ((2 L + c - 1)/c)` and `c = countSmall hL0 g w`.  The
halving count is at most `6` at `L <= 17` (`clog_six`), so each prefix is
`974 n + 7217` (`supPrefix_cost_le`).  Since `L <= 17` on this branch, the
whole loop is `O(nL)` with the explicit constants above.

STATUS: <<E43 stays OPEN: this packet closes the per-start loop of the (S) linear test - supLoop_runs carries SupInv from a start i to i = L, multiplying the accumulator by each smallOK bit, in at most (L - i)(974 n + 7222) + 1 steps, and supLinOK_runs (entry test included) leaves the accumulator bit equal to smallLinOK in at most L(974 n + 7222) + 5 steps, so O(nL) at L <= 17 - but the (S) short-circuit assembly of gateSmall, UMsmall and smallLinOK, and the whole-guard assembly, are not refined, so the whole-guard O(nL) runtime is not proved. The loop takes the flat read and genome regions, the scratch cells 0..5 (n, u, B2, rb, gb, and the accumulator bit), the read length in sL, the window start and the accumulator 1 as prepared inputs; it computes none of them.>>

## 3. What the verifier checks

[verify_506_guard_q27.py](verify_506_guard_q27.py) parses the module and
checks with exact integer arithmetic:

* the exact instruction list of `supCond`, and the exact right-hand sides
  of the `Code` definitions `supPrefixCode`, `supBody`, `supLoop` and
  `supLinCode` (full normalized text, not a substring);
* the full declarations (binders and type) of the eight theorems
  `supCond_spec`, `supPrefixCode_preserves_sL`, `clog_six`,
  `supPrefix_cost_le`, `ok_final_eq`, `supBody_step_runs`, `supLoop_runs`
  and `supLinOK_runs`, and of the five auxiliary declarations
  `supCond_preserves_sP`, `supCond_preserves_sL`, `mul_eq_one`,
  `ite_one_eq_one` and `ok_mul_bit`, compared verbatim after whitespace
  normalisation;
* a Python `clog2` self-test, `clog 2 ((2 L + c - 1)/c) <= 6` for
  `1 <= L <= 17` and `1 <= c`, the prefix bound
  `24 L^2 + 4 L + n (56 L + 22) + 10 C + 153 <= 974 n + 7217`, and the
  per-iteration accounting `1 + (P + 4) + (d X + 1) = (d + 1) X + 1` for
  `X = 974 n + 7222` with `P = 974 n + 7217`;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` occurs in the module;
* the exact ordered list of `#print axioms
  AssemblyP1.Noisy5BLGuardRAM17.*` registrations in `AssemblyP1.lean`;
* a mutation suite (instruction, code, statement-level, cost,
  registration and forbidden-token mutations) is rejected.

It checks no proof term; those are checked by `lake build`.

## Ledger

- **Question.** Can the per-word prefix be iterated over the `L` window
  starts into one charged `Runs` derivation whose final accumulator bit is
  `smallLinOK`, with an explicit `O(nL)` cost, thus closing packet item (1)
  of E43?
- **Result.** Yes: `supLoop_runs` carries `SupInv` from a start `i` to
  `i = L` in at most `(L - i) (974 n + 7222) + 1` steps, multiplying the
  accumulator by each `smallOK` bit, and `supLinOK_runs` (entry test
  included) leaves `memVal 5 = (if smallLinOK ... then 1 else 0)` in at most
  `L (974 n + 7222) + 5` steps.  The `(S)` short-circuit assembly and the
  whole-guard assembly are not done, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  the module and for `AssemblyP1`; the six registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`), plus a structural,
  statement-level and arithmetic check of the parsed programs and
  declarations in the verifier, and the independent review
  [lean-506-guard-q27-review-506.md](lean-506-guard-q27-review-506.md).
- **Assumptions.** Exactly `epsilon = 1/20` (the stages are combinatorial
  and do not use the noise rate); `n >= 1`, `2 <= L <= 17`; word width
  `width n L`; `gate L u n = true`; `3 <= u`; the read and genome regions
  are flat and the addresses fit (`rb + n L + L < 2^width`,
  `gb + L <= 2^width`); `B2 = 2 * 56^(L-1)`; the scratch cells `0..4` hold
  `n`, `u`, `B2`, `rb`, `gb`; the window start is `0` and the accumulator
  cell `5` is `1`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM17.lean`; the six
  `#print axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q27.py](verify_506_guard_q27.py) (OK, 86440 checks,
  22 mutations rejected); [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) The loop cannot return `SupInv ... L ok` for
  the *entry* `ok`: each iteration multiplies in a new bit, so the final
  accumulator must be existentially quantified (`∃ t K ok', ...`).
  (2) `Runs.seq` costs `1 + j + k`, so the body costs the prefix plus `4`,
  not plus `3`; the cost identity is stated explicitly and bounded before
  the induction.  (3) `omega` cannot relate `(L - 0) * X` and `L * X`
  syntactically, nor `(n - 1) * L + L` with `n * L`; the first is fixed by
  `simpa`, the second by going through `(a + 1) * L` and
  `Nat.mul_le_mul_right`.
- **Recommended next packet.** The `(S)` short-circuit assembly: run
  `gateSmallCode`, then the letter-mean stage and then `supLinCode` only
  when the preceding bit is `1`, with `Code.branch`, and output the
  `SconjSmall` bit.
- **Branch and commit.** `research/506-s50-leanq27-20261218`, based on
  `origin/research/506-s50-leanq26-20261218` (`787895cf`).  The Lean
  commit carries the module and the registrations; the commit carrying
  this note, the verifier and the E43 update follows at push time.

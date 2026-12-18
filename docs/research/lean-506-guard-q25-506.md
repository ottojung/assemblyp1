# Operational word-RAM refinement of the `(S)` linear test `smallLinOK`, part 4: the support enumeration and the reload-plus-q24 composition (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM15.lean`; the support-as-starts equivalence,
the scratch-memory value lemmas, the width bounds, the reload block and
its composition with the q24 counting/`fhatInt`/numerator stage**.
Independently reviewed in
[lean-506-guard-q25-review-506.md](lean-506-guard-q25-review-506.md)
(PASS with repairs R1-R2: documentation and verifier; no Lean statement
changes).
Session 50, 2026-12-18, branch `research/506-s50-leanq25-20261218`,
based on `origin/research/506-s50-leanq24-20261217` (tip `453a54ba`).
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

Predecessors: [lean-506-guard-q21-506.md](lean-506-guard-q21-506.md) (the
`(S)` gate `gateSmall` and the letter-mean test `UMsmall`),
[lean-506-guard-q22-506.md](lean-506-guard-q22-506.md) (the comparison,
`B_w` and the threshold words of `smallLinOK`) and
[lean-506-guard-q23-506.md](lean-506-guard-q23-506.md),
[lean-506-guard-q24-506.md](lean-506-guard-q24-506.md) (the per-read window
products, `fhatInt`, the multiplicity and the absolute numerator), with
and the q23 and q24 reviews
[lean-506-guard-q23-review-506.md](lean-506-guard-q23-review-506.md),
[lean-506-guard-q24-review-506.md](lean-506-guard-q24-review-506.md).
The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`); the
exact decision `smallOK` and the `Frac` test are those of
`AssemblyP1/Noisy5BLGuardExact.lean`, the word fits those of
`AssemblyP1/Noisy5BLGuardCost.lean` (`smallFit`, `pow59_le_pw`), and the
flat input regions are `AssemblyP1.Noisy5BLGuardRAM.ReadsFlat` and
`AssemblyP1.Noisy5BLGuardRAM9.GenomeFlat`.

Companion finite verifier:
[verify_506_guard_q25.py](verify_506_guard_q25.py) (standard library only;
exact integer arithmetic; no randomness; it parses the Lean programs, code
trees, costs and the full declarations of the registered endpoints and
rejects a mutation suite).

## 0. Result

`psiOK`'s `(S)` branch is `SconjSmall`, the conjunction of `gateSmall`,
`UMsmall` and the linear test `smallLinOK` over `suppSmall`.  The q22-q24
modules refined the per-word comparison and its inputs; this packet starts
the loop that enumerates the support and accumulates the bit.

| Packet item | State in this note |
|---|---|
| (1) `suppSmall` as a stored list of distinct windows with a membership test, computed by a `Runs` derivation with explicit cost, every intermediate word below `2^w`, composed with the q24 stage | **PARTIAL.** The support is not stored; instead `smallLinOK_iff_all_starts` proves that the conjunction over `suppSmall` is exactly the conjunction over the `L` window starts `i : Fin L` (`mem_suppSmall`), so a sweep of the starts enumerates the support. The reload block is refined (`supReload_spec`) and composed with the q24 stage (`supQ24_runs`: one `Runs` of cost `24 L^2 + 4 L + n (56 L + 22) + 63` leaving `countSmall` and `linD`). The remaining stages and the loop are **NOT DONE**. |
| (2) `smallLinOK` over `suppSmall` via a per-word loop wrapping `linCmp_runs`, one `Runs` with the `smallLinOK` bit | **NOT DONE.** The loop invariant `SupInv` is stated; the loop is not built. |
| (3) Short-circuit assembly of `gateSmall`, `UMsmall` and `smallLinOK` into one `Runs` for `SconjSmall` | **NOT DONE.** |
| (4) Short-circuit assembly of every refined stage into one `Runs` for the whole guard with an explicit `O(nL)` cost bound | **NOT DONE.** |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`): `smallLinOK_iff_all_starts`,
`load_memVal`, `memVal_store_same`, `memVal_store_other`, `width_ge_128`,
`b2_lt_width`, `le_pw_lt_width`, `supReload_spec`, `supQ24_runs`.

## 1. What is established

### 1.1 The support is the set of starts

For `g : DNARead L`, `suppSmall hL g` is the list of distinct `(L-1)`-window
words of `g` (`Noisy5BLGuardQ7`), and `smallLinOK` is the decision
`∀ w ∈ suppSmall, smallOK ... g w r`.  `mem_suppSmall` says that a word is in
the support exactly when it is the cyclic window `nodeWindow hL g i` at some
start `i : Fin L`.  Hence

* `smallLinOK_iff_all_starts`: `smallLinOK hn hL hL2 u g r = true` iff
  `∀ i : Fin L, smallOK hn hL hL2 u g (nodeWindow hL g i) r = true`.

This is the equivalence that lets a loop over `i = 0, ..., L-1` compute the
`smallLinOK` bit without storing the support.

### 1.2 Scratch memory

The stages of the `(S)` branch together write almost every register, so the
loop keeps the per-iteration constants in a small scratch area of the word
memory.  `memVal st a` is the natural value of the word at address `a`, and

* `load_memVal`: a load from a register holding the address reads that value
  (given it fits a word);
* `memVal_store_same`: a store writes it;
* `memVal_store_other`: a store leaves every other address unchanged.

### 1.3 Width bounds

At the score width `width n L = 16 * W n L` (at least 128 bits),
`width_ge_128`, `lt_pow_width`, `one_lt_pow_width` and
`fiftyEight_lt_pow_width` give room for the small immediates; `b2_lt_width`
proves `2 * 56^(L-1) < 2^width` from `35 <= W n L` and `L <= 17` (via
`pow59_le_pw`), and `le_pw_lt_width` any `c <= Pw n L`.  These are stated
separately because the definitional comparison with `Pw` costs far more
heartbeats inside a larger term.

### 1.4 The reload block

`supReload` (11 instructions) restores `sOne = 1`, `sTwo = 2`, `sC58 = 58`,
`sN = n`, `sRb = rb`, `sGb = gb` and `sB2 = B2` from registers and from the
scratch cells `0, 2, 3, 4`.  `supReload_spec` is proved instruction by
instruction with `execBlock_succ`, `imm_val` and `load_memVal`, carrying the
untouched registers across with `regVal_carry`.

### 1.5 The reload-plus-q24 composition

`supReloadCode = block supReload`, and `SupIn` collects the static facts of
the loop input (the flat read and genome regions, the scratch cells, the
register constants); `SupInv` adds the start counter `sP = i`, the
accumulated bit `memVal 5 = ok` and its meaning "every start below `i`
passes", for the fixed `hn`, `hL0`, `hL2`.

`supQ24_runs` composes `supReloadCode` with
`cntCode; fhatCode; block dCode` (the q24 stage, `fhatCntDStage_runs`) into
one `Runs` with explicit cost, leaving `sC = countSmall` of the window at the
current start, `sD = linD`, and preserving the constants, the accumulator
bit, the flat regions and the memory (`Runs.mem_eq` on the store-free q24
code).  Every intermediate word is bounded by the width lemmas of Section
1.3 under the gate.

## 2. Runtime

What is refined operationally, with exact `Runs` derivations:

| Piece | Cost |
|---|---|
| `supReload` (11) | `23 = 2*11 + 1` |
| q24 stage `cntCode; fhatCode; dCode` | `24 L^2 + 4 L + 9 + (n (56 L + 22) + 11) + 19` |
| composed `supReloadCode; cntCode; fhatCode; dCode` | `1 + 23 + (1 + (24 L^2 + 4 L + 9) + (1 + (n (56 L + 22) + 11) + 17)) = 24 L^2 + 4 L + n (56 L + 22) + 63` |

Under `L <= 17` the composed cost is at most `974 n + 7067`
(`24 * 17^2 + 4 * 17 = 7004`, `56 * 17 + 22 = 974`, plus `63`): linear in
`n` with an explicit constant, plus the address bound.  What is **not**
proved: the remaining stages, the per-word loop, the `smallLinOK` bit, the
`(S)` conjunction of the three bits and the short-circuit assembly of
`psiOK`.

Inputs still prepared rather than computed in this module: `B2 = 2 *
56^(L-1)` (a register input; the program never builds it), the scratch cells
`0..4` holding `n`, `u`, `B2`, `rb`, `gb`, the flat read and genome regions,
the window start (the loop counter `sP`) and the accumulator bit `ok` (the
scratch cell `5`).  The multiplicity and the numerator are computed from
these by the q24 stage.

STATUS: <<E43 stays OPEN: this packet proves the support-as-starts equivalence smallLinOK = ∀ i : Fin L, smallOK (nodeWindow g i) and composes the reload block with the q24 counting, fhatInt and numerator stages into one Runs of cost 24 L^2 + 4 L + n (56 L + 22) + 63; but the per-word loop, the smallLinOK bit, the (S) assembly and the short-circuit assembly of psiOK are not refined, so the whole-guard O(nL) runtime is not proved. The reload block takes B2, the scratch cells 0..5, the flat read and genome regions, the window start and the accumulator bit as prepared inputs and computes none of them.>>

## 3. What the verifier checks

[verify_506_guard_q25.py](verify_506_guard_q25.py) parses the module and
checks with exact integer arithmetic:

* the register aliases of `Noisy5BLGuardRAM15`, resolved through the tables
  of `Noisy5BLGuardRAM4`, `7`, `12`, `13` and `14`, each to its exact
  expected index (below `32`), and that the registers used together in
  `supReload` are pairwise distinct;
* the exact declarations of `memVal`, `SupIn` and `SupInv`;
* the exact opcode and operand sequence of `supReload` and the exact code
  tree `supReloadCode = block supReload`, the declared length `11`;
* the full declarations (binders and type) of the nine registered
  endpoints, compared verbatim after whitespace normalisation - not by
  substring;
* the cost identity of `supQ24_runs`,
  `1 + 23 + (1 + (24 L^2 + 4 L + 9) + (1 + (n (56 L + 22) + 11) + 17)) =
  24 L^2 + 4 L + n (56 L + 22) + 63`, for every `2 <= L <= 17` and
  `1 <= n <= 64`;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` occurs in the module;
* the exact ordered list of `#print axioms
  AssemblyP1.Noisy5BLGuardRAM15.*` registrations in `AssemblyP1.lean`;
* a mutation suite (immediate, opcode, operand, dropped instruction, code
  tree, cost, length, statement-level, registration, register-table,
  `memVal`, `SupIn` and `SupInv` mutations) is rejected.

It checks no proof term; those are checked by `lake build`.

## Ledger

- **Question.** Can the support of the candidate be enumerated operationally
  and the per-word stages of the `(S)` linear test be composed into the
  `smallLinOK` bit of #506 milestone 3, and what part of E43 does this
  packet close?
- **Result.** Partially: `smallLinOK_iff_all_starts` reduces the support
  conjunction to the `L` window starts, the scratch-memory and width
  helpers are proved, the reload block is refined (`supReload_spec`), and
  `supQ24_runs` composes it with the q24 stage into one `Runs` of cost
  `24 L^2 + 4 L + n (56 L + 22) + 63` (at most `974 n + 7067` for
  `L <= 17`) leaving `countSmall` and `linD`.  The per-word loop, the
  `smallLinOK` bit, the `(S)` assembly and the whole-guard assembly are not
  done, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  the module and for `AssemblyP1`; the nine registered endpoints report
  only `[propext, Classical.choice, Quot.sound]`), plus a structural,
  statement-level and arithmetic check of the parsed programs and
  declarations in the verifier.  Reviewed independently in
  [lean-506-guard-q25-review-506.md](lean-506-guard-q25-review-506.md).
- **Assumptions.** Exactly `epsilon = 1/20` (the stages are combinatorial
  and do not use the noise rate); `n >= 1`, `2 <= L <= 17` where the `(S)`
  branch applies; word width `width n L`; `gate L u n = true` where the
  fits are used; the read and genome regions are flat and the addresses fit
  (`rb + n L + L < 2^width`, `gb + L <= 2^width`); the window start
  `i < L`; `B2 = 2 * 56^(L-1)` is a prepared register input; the scratch
  cells `0..5` hold `n`, `u`, `B2`, `rb`, `gb` and the accumulator bit.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM15.lean`; the nine
  `#print axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q25.py](verify_506_guard_q25.py) (OK, 2761 checks,
  17 mutations rejected); [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) Stating the whole per-word prefix theorem at
  once (all stages in one `Runs`) exhausts the heartbeat budget at the
  definitional comparison with `Pw`; isolate each numeric bound in its own
  lemma with its own budget (`b2_lt_width`, `le_pw_lt_width`).  (2) Chaining
  `set_option ... in` after a doc comment is a syntax error: the doc
  comment must directly precede the declaration, after the options.
  (3) `memSafeCode_block` with the list left implicit fails to infer it
  ("expected type must not contain metavariables"); give `is := ...`
  explicitly.  (4) A `have` inside a `refine` bullet is not visible in the
  sibling bullets; hoist shared facts before the `refine`.  (5) `rw` with a
  `Runs` cost hypothesis must rewrite the hypothesis `hrun` before it is
  used, not the goal.
- **Recommended next packet.** The rest of the per-word prefix (the `B_w`
  stage, the threshold numerator, the denominator, `linCmp_runs` and the
  accumulator multiply), then the loop invariant theorem and the
  `(S)` short-circuit assembly.
- **Branch and commit.** `research/506-s50-leanq25-20261218`, based on
  `origin/research/506-s50-leanq24-20261217` (`453a54ba`).  Lean commit:
  `cbae3ada` (the support equivalence, the scratch-memory value lemmas and
  the width bounds); the commit carrying this note, the verifier, the
  registrations and the E43 update is the branch tip and follows at push
  time.

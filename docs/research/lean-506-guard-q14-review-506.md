# Independent Lean review of the gate stage (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R3** (R1 and R3 in the packet note, R2 in
the packet verifier plus the note; no Lean change; one new evidence file,
[verify_506_guard_q14_review_instance.lean](verify_506_guard_q14_review_instance.lean)).
Session 50, 2026-12-16, review branch
`research/506-s50-leanq14chk-20261216`, based on
`origin/research/506-s50-leanq14-20261216` (tip `f11e2d2f`, which already
contains `origin/optimal-noisy` `3fb451f3`; `git merge-base --is-ancestor
origin/optimal-noisy HEAD` holds, so the requested merge was a no-op and
nothing had to be resolved). Reviewed packet: the q14 diff of that branch,
commits `ee5f4952` (`gateCode` with its `Runs` derivation and cost) and
`f11e2d2f` (note, verifier and E43 gap-map update):
`AssemblyP1/Noisy5BLGuardRAM4.lean`, its registration in
`AssemblyP1.lean`, `docs/research/lean-506-guard-q14-506.md`,
`docs/research/verify_506_guard_q14.py` and the E43 gap-map entry.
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
[lean-506-guard-q13-506.md](lean-506-guard-q13-506.md) and its
[review](lean-506-guard-q13-review-506.md),
[lean-506-guard-q12-506.md](lean-506-guard-q12-506.md),
[lean-506-guard-q11-506.md](lean-506-guard-q11-506.md),
[lean-506-guard-q10-506.md](lean-506-guard-q10-506.md) and
[lean-506-guard-q9-506.md](lean-506-guard-q9-506.md) (the corrected
accounting charges for the uncovered stages).

## Item verdicts

| Packet item | Verdict | Evidence |
|---|---|---|
| (1) `gateCode` (26 instructions) and `gateCode_runs`: genuine `Runs` of that fixed program in the `CleanRAMMachine` model, no hidden oracle or cost-free step; output bit exactly `gate L u n = (10^7 * L * (u + ceilLog2 L + 3) <= n)` as `psiOK` uses it; cost `K = 10 * Nat.clog 2 L + 49 <= 10 * (n * L) + 49` from exactly the stated hypotheses | **PASS** | Section 1: `gateCode` is a term of the inductive `Code` built from `block`/`.loop`; `gateCode_runs` is `Runs.seq` of `gateSetup_runs` (33), `clogLoop_runs` (`10 * clog 2 L + 1`) and `gateFinish_runs` (13), cost `1 + 33 + (1 + K2 + 13)`. Only `.imm`, `.mov`, `.bin` (`add`, `sub`, `div`, `lt`) and `.loop` occur; every primitive instruction, `seq` dispatch and loop dispatch is charged by the `Runs` constructors. The decision is `gate_iff_fails` applied to the four register bits, and `psiOK`'s first conjunct is exactly `gate L u n`. Hypotheses used: `hn` only for `clog 2 L <= L <= n L`, `hL2` for `gate_iff_fails` and `Nat.clog` at `L >= 2`, `hN/hL/hU` for the three inputs, width from the state type. |
| (2) `gate_iff_fails` and `clogLoop_runs`: overflow-free comparison chain equivalent to the gate predicate for all inputs in range (no modular wrap); the loop really computes `Nat.clog 2 L` | **PASS** | Section 2: `gate_iff_fails` is a pure `Nat` identity proved through `Nat.le_div_iff_mul_le`, `Nat.div_mul_le_self` and `s_le_iff` (omega), so it holds for every `L >= 1`, `u`, `n`, not just small products. The program performs only exact divisions (`div_exact`), saturated subtractions (`sub_exact`) and comparisons; the only additions are `x+1`, `c+1` and the four `0/1` sums, each guarded by an explicit `< 2^w` bound, so no intermediate value wraps. `clogLoop_runs` proves `c + clog 2 x = T` inductively with `Nat.clog_of_two_le` and `(x+1)/2 < x`, ending at `c = T = clog 2 L`. |
| (3) Build and axioms: `lake build --wfail` clean for the module and `AssemblyP1`; `#print axioms` of every new registered endpoint only `[propext, Classical.choice, Quot.sound]`; no `sorry`/`admit`/new axiom; proof-link and headline checkers pass | **PASS** | Section 3: `lake build --wfail AssemblyP1.Noisy5BLGuardRAM4` and `lake build --wfail AssemblyP1` both completed successfully (`LEAN_NUM_THREADS=2`, one build at a time). `gate_iff_fails`, `clogLoop_runs` and `gateCode_runs` (the three new `#print axioms` lines in `AssemblyP1.lean`) report exactly the three standard axioms; so do the supporting `gateSetup_runs`, `clogBody_step`, `gateFinish_runs` and `s_le_iff`. No forbidden construct in the module or in the branch diff. `paper/test-proof-links.py` (12 tests, OK), `scripts/check-headlines.py` (133 headline statements, 52 MainResults signatures), `scripts/check-research-docs.py` (pass). |
| (4) Layout hypotheses: a small kernel-checked instance file inhabiting the hypotheses of `gateCode_runs` for a concrete state | **PASS** | Section 4: new [verify_506_guard_q14_review_instance.lean](verify_506_guard_q14_review_instance.lean) builds `instState` with `rN = n`, `rL = L`, `rU = u` and proves the three `regVal` hypotheses, then applies `gateCode_runs` at `(n, L, u) = (140000000, 2, 3)` (`gate` true, `rOK = 1`) and at `(100, 4, 1)` (`gate` false, `rOK = 0`), so both branches are inhabited. `lake env lean` reports only the three standard axioms for both theorems. |
| (5) Note and gap map: E43 stays OPEN; `(Q)`, `(BND)`, `(S)` and the assembly labelled not refined; the q9 `16u+64` charge for `(Q)` correctly described as a lower-bound charge, not a faithful cost | **PASS with repairs R1** | Section 5: E43 keeps `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; the note's table and §2 mark `(Q)`, `(BND)`, `(S)` and the assembly NOT DONE / not refined; no milestone is claimed. The q9 note says `(Q)` needs "at least `16u+64`" and that this is "not a proved `Runs` cost", so the q14 note's "a charge, not a proved `Runs` cost" and "a lower-bound charge" are correct and plain. R1: the status block and ledger said "no independent review yet"; they now cite this review. |
| (6) The verifier: rerun it; its 13944 checks test the stated claims and are not vacuous | **PASS with repairs R2, R3** | Section 6: rerun gives exactly `OK: 13944 checks passed (arithmetic cases: 9160, simulated inputs: 762)`. The A/B/C checks are non-vacuous (a wrapped duplicate register index, a wrong length, a wrong cost or a wrong arithmetic case would fail). Mutation testing showed that the D simulation was one-sided: all 762 simulated inputs have `gate = false`, so mutations making `rOK` always 0 or making the `b4` comparison useless survived. R2 adds the gate threshold and its neighbours to the D grid (both branches; 804 simulated inputs, `14072` checks) plus two guard checks that the grid contains an accepting and a rejecting input; the repaired verifier now catches both mutations. R3 models `Nat` truncated subtraction explicitly in the C check. |

## 1. The fixed program and its `Runs` derivation (item 1)

**A real program, a real derivation.** `gateCode` is
`.seq (block gateSetup) (.seq clogLoop (block gateFinish))`, a term of the
inductive `Code` of `AssemblyP1/CleanRAMMachine.lean:88`, with
`gateSetup` (16), `clogBody` (4) and `gateFinish` (6) instructions: 26
primitive instructions and one `loop` node (`clogLoop` on `rCond`).
`Runs` is the inductive operational relation of
`AssemblyP1/CleanRAMMachine.lean:101`; there is no oracle constructor,
and every `prim`, `seq` dispatch and loop dispatch (including the final
test) has cost one. `gateCode_runs` is
`Runs.seq hsetup (Runs.seq hloop hfin)` with `hsetup : Runs (block
gateSetup) s t1 33`, `hloop : Runs clogLoop t1 t2 K2` and
`hfin : Runs (block gateFinish) t2 t3 13`.

**Nothing is assumed about the cost.**
`block_runs` gives `2k+1` for a block, `clogLoop_runs` gives
`K2 = 10 * Nat.clog 2 L + 1` with `regVal t2 rC = Nat.clog 2 L`, and the
two `seq` dispatches add `2`: `K = 1 + 33 + (1 + K2 + 13) =
10 * Nat.clog 2 L + 49`. This is an equality, not an upper bound, and it
is derived from the `Runs` constructors.

**The output bit is exactly the guard's gate.** `gateFinish_runs` gives
`regVal t3 rOK = (if b1 = 0 and b2 = 0 and b3 = 0 and b4 = 0 then 1 else
0)` with `b1 = (n/10^7 < L)`, `b2 = (n/10^7/L < 3)`,
`b3 = (n/10^7/L - 3 < u)`, `b4 = (n/10^7/L - 3 - u < Nat.clog 2 L)`
(`finish_value`, `ite_one_eq_zero`). `gate_iff_fails` identifies this
conjunction with `AssemblyP1.Noisy5BLGuardPsi.gate L u n = true`, and
`psiOK` (`Noisy5BLGuardExact.lean:873`) begins with exactly `gate L u n`.

**Hypotheses.** `gateCode_runs` takes exactly `s : State (width n L)`,
`hn : 1 ≤ n`, `hL2 : 2 ≤ L`, `hN`, `hL`, `hU`. `hn` is used only for the
final `K ≤ 10 * (n * L) + 49` (`clog 2 L ≤ L ≤ n * L`); `hL2` supplies
`1 ≤ L` to `gate_iff_fails` and the `L >= 2` case of `Nat.clog`. The word
width is the ambient one, and all additions are bounded: `x+1` and `c+1`
by `nL+L+2 < 2^width`, the four `0/1` sums by `4 < 2^width`.

## 2. The comparison chain and the ceil-halving loop (item 2)

**The chain.** `gate_iff_fails` proves, for all `L >= 1`, `u`, `n`,

`10^7 * L * (u + Nat.clog 2 L + 3) <= n`
`↔ ¬ (n/10^7 < L) ∧ ¬ (n/10^7/L < 3) ∧ ¬ (n/10^7/L - 3 < u) ∧ ¬ (n/10^7/L - 3 - u < Nat.clog 2 L)`.

The three steps are `10^7 * L * s <= n ↔ L * s <= n / 10^7`
(`Nat.le_div_iff_mul_le`, `10^7 > 0`), `L * s <= q ↔ L <= q ∧ s <= q/L`
(for `L > 0`; forward `s >= 1`, backward `Nat.div_mul_le_self`), and
`s <= d ↔ d >= 3 ∧ d - 3 >= u ∧ d - 3 - u >= c` for `s = u + c + 3`
(`s_le_iff`, omega, with `Nat` truncated subtraction). This is a statement
about arbitrary `Nat`s: no product is ever formed, so nothing can wrap.

**In the program.** `CleanRAMArithmetic.div_exact` and `sub_exact` say the
word operations are exactly `Nat` division and saturated subtraction;
`bin_lt_val` compares the represented values. The setup computes
`q = n/10^7`, `d = q/L`, `e = d-3`, `f = e-u`, the four bits, `x = L` and
`c = 0`; no instruction multiplies. The only additions are guarded as
above. So the simulated register values are the mathematical ones, and
the decision bit is the gate.

**The loop.** `ClogInv` bundles `c + Nat.clog 2 x = T`, `1 <= x`, the
constants and `cond = (1 < x)`. The body proves
`c+1 + Nat.clog 2 ((x+1)/2) = T` from `Nat.clog_of_two_le`
(`clog 2 x = clog 2 ((x+1)/2) + 1` for `x >= 2`, with `(x+2-1)/2 =
(x+1)/2`) and terminates by `(x+1)/2 < x`. The strong induction on `x`
therefore gives `regVal t rC = T = Nat.clog 2 L`: the loop really counts
the ceiling logarithm, not the floor one.

## 3. Builds, axioms, forbidden constructs (item 3)

Independent rerun on `billy-dev` (Lean `v4.34.0` from `lean-toolchain`,
`LEAN_NUM_THREADS=2`, one Lean build at a time, everything in the
foreground). Another unrelated `leanchecker`/`lean` job was running in
`/home/lubko/ap1-506/check` on the host and was left alone; that directory
was read only. `/workspace` had 16 GB free before the copy (above the
6 GB floor) and 15 GB after. Per the packet, `.lake/build` and
`.lake/config` were copied from `/home/lubko/ap1-506/check` and
`.lake/packages` was symlinked read-only to that source; Mathlib was not
rebuilt. The copied `.lake` is deleted after this review.

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM4` -- success,
  `Built AssemblyP1.Noisy5BLGuardRAM4 (16s)`, `Build completed
  successfully (9375 jobs)`, no `error:` line.
* `lake build --wfail AssemblyP1` -- `Build completed successfully
  (10055 jobs)`, no `error:` line.

The three registered `#print axioms` entries of this module
(`AssemblyP1.lean:2005-2007`) report exactly
`[propext, Classical.choice, Quot.sound]`: `gate_iff_fails`,
`clogLoop_runs`, `gateCode_runs`. The supporting `gateSetup_runs`,
`clogBody_step`, `gateFinish_runs` and `s_le_iff` report the same. A scan
of `AssemblyP1/Noisy5BLGuardRAM4.lean` finds no `sorry`, `admit`,
`axiom`, `native_decide`, `unsafe`, `partial`, `extern`,
`implemented_by` or `opaque`, and its only `set_option` is the
repository-required `autoImplicit false`; the branch diff adds no such
construct either.

Checkers: `paper/test-proof-links.py` (12 tests, `OK`),
`scripts/check-headlines.py` (133 headline statements, 52 MainResults
signatures, all linked), `scripts/check-research-docs.py` (pass).

## 4. The instance file (item 4)

[verify_506_guard_q14_review_instance.lean](verify_506_guard_q14_review_instance.lean)
defines `instState w n L u` with register file `if r = rN then n else if
r = rL then L else if r = rU then u else 0` (encoded in a `w`-bit word) and
empty memory and bit tape. It proves `n_lt_width : n < 2 ^ width n L`
(from `nL_le_word` and `W <= width`, for `L >= 1`) and the three
hypotheses `regVal (instState w n L u) rN = n`, `... rL = L`,
`... rU = u`. It then applies `gateCode_runs` twice:

* `gate_instance_true` at `(140000000, 2, 3)`: `gate 2 3 140000000 = true`
  (`10^7 * 2 * (3 + 1 + 3) = 140000000`), so `regVal t rOK = 1`, with
  `K = 10 * Nat.clog 2 2 + 49` and `K <= 10 * (140000000 * 2) + 49`;
* `gate_instance_false` at `(100, 4, 1)`: `gate 4 1 100 = false`
  (`10^7 * 4 * (1 + 2 + 3) = 240000000 > 100`), so `regVal t rOK = 0`,
  with `K = 10 * Nat.clog 2 4 + 49` and `K <= 10 * (100 * 4) + 49`.

Both theorems report only `[propext, Classical.choice, Quot.sound]`. The
hypotheses are therefore inhabited, and the accepting branch is not
vacuous. This is one (two) concrete instance(s), not a general layout
theorem.

## 5. Note and gap map (item 5)

**E43 stays OPEN.** Gap-map entry E43 is `LABEL: OPEN`; its quoted
`STATUS` begins "E43 stays OPEN" and occurs verbatim in note §2. The note
claims no milestone, and §0/§2 list `(Q)`, `(BND)`, the `(S)` branch and
the short-circuit assembly as NOT DONE / not refined. The gate stage is
called PROVED at the stage level only.

**The `(Q)` charge is correctly described.** The q9 note
([lean-506-guard-q9-506.md](lean-506-guard-q9-506.md) §2, line 160) says
that for `(Q)` "at least `16u+64` must be charged" and that these charges
are "accounting requirements, not proved `Runs` costs". The q14 note
therefore correctly writes "`16u+64`, a charge, not a proved `Runs`
cost" and, in the recommended next packet, "a lower-bound charge, not a
proved cost of a faithful per-group computation". Nothing is promoted to a
cost.

**Gap-map merge.** `origin/optimal-noisy` `3fb451f3` is an ancestor of the
packet tip `f11e2d2f`, so the requested merge was already contained and
no entry had two sides to keep. `git merge-tree --write-tree
origin/optimal-noisy HEAD` is clean (no conflicts) for this review commit.

**R1.** The status block said "no independent review yet" and the ledger
`Epistemic class` said "No independent review of this packet yet." Both
now cite this review. No mathematical statement changed.

## 6. The verifier (item 6)

Rerun: `OK: 13944 checks passed (arithmetic cases: 9160, simulated
inputs: 762)` (0.16 s), exactly the number the note reports.

What it checks, and whether that is real:

* **A** parses `gateSetup`, `clogBody`, `gateFinish` from the module
  source; lengths (16, 4, 6), every named register `< 32`, no duplicate
  register index, only modelled instructions and `Bin` operations. This
  is meaningful because Lean silently wraps `(40 : Fin 32)` to `8`: the
  duplicate check is exactly what catches such a wrapped index.
* **B** recomputes the block costs, the whole cost `10 * clog2 L + 49`
  and the bound for `L = 2..299` at several `n`.
* **C** checks `gate L u n ↔` all four negated failure comparisons on
  9160 cases (a box plus a fixed deterministic sample). A one-off
  independent check of 3770800 cases (box `n <= 3000`, `L <= 40`,
  `u <= 30`, plus `n` around `k * 10^7`) found no mismatch. The
  four-conjunct equivalence is insensitive to the fact that Python `-`
  is not `Nat` subtraction: when `d < 3` or `d - 3 < u` the corresponding
  conjunct already fails in both semantics, and otherwise the
  subtractions agree. R3 now models the truncated subtraction explicitly
  anyway.
* **D** simulates the tree exactly (registers, mod-`2^32` words, control
  flow, dispatch, step count) and checks the decision against
  `gate L u n`, the steps against `10 * clog2 L + 49` and the iterations
  against `clog2 L`.

**The defect found and repaired (R2).** All 762 original D inputs have
`gate = false`: the largest grid `n` is `3 * 10^7 + 5`, while even
`L = 2`, `u = 0` needs `n >= 8 * 10^7`. Mutation testing confirmed the
consequence: `.bin .sub rOK rOne rBad` replaced by
`.bin .sub rOK rOne rOne` (decision always `0`) and
`.bin .lt rB4 rF rC` replaced by `.bin .lt rB4 rF rF` (fourth bit always
`0`) both survived the original 13944 checks. R2 adds, for `L` in
`2, 3, 4, 5, 7, 16, 17` and `u` in `0, 1`, the threshold
`10^7 * L * (u + clog2 L + 3)` and its two neighbours (when below
`2^32`), plus two guard checks that the grid contains an accepting and a
rejecting input. The verifier now reports `OK: 14072 checks passed
(arithmetic cases: 9160, simulated inputs: 804)` and catches both
mutations (14 and 28 failures). Other mutations (wrong divisor in the
loop, wrong `tmp`, dropped instruction, changed `10^7`) were already
caught. One surviving mutation is *equivalent* rather than a gap:
`.bin .lt rB1 rQ rL` replaced by `.bin .lt rB1 rQ rThree` cannot change
the decision, because `b1 = (q < L)` implies `d = q/L = 0 < 3`, so `b2`
already rejects; `b1` is redundant in the conjunction (it is still a
faithful part of the stated equivalence).

Limits, stated plainly: the verifier reconstructs the tree by hand from
the three parsed blocks (it does not parse the `gateCode`/`clogLoop`
definitions), it keys registers by name, and it checks no proof term --
the build does. It is not a proof of the general theorem, which is
`gateCode_runs`.

## Repairs applied

* **R1**: `docs/research/lean-506-guard-q14-506.md` status block and
  ledger `Epistemic class` -- "no independent review yet" replaced by a
  reference to this review.
* **R2**: `docs/research/verify_506_guard_q14.py` section D -- the gate
  threshold and its neighbours added to the simulation grid for both
  branches, with guard checks that the grid is not one-sided; note §3
  updated from 762 to 804 simulated inputs and from 13944 to 14072 checks.
* **R3**: `docs/research/verify_506_guard_q14.py` section C -- explicit
  `Nat` truncated subtraction in the failure vector; note §3 wording
  updated.
* No Lean repair: the module and root needed none. No source line of
  `AssemblyP1/Noisy5BLGuardRAM4.lean` changed in this review, so the
  builds above are the evidence for the reviewed tree.

## Verdict

Every packet item was checked independently: the program is genuine, the
`Runs` derivation is complete, the comparison chain and the ceiling-log
loop are correct without overflow, the module and root build `--wfail`,
the registered endpoints use only the three standard axioms, a
kernel-checked instance inhabits the hypotheses on both branches, E43
stays OPEN with the uncovered stages plainly labelled, and the finite
verifier checks real claims (after R2, both branches of the decision).

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (documentation and evidence-script only, applied on this review branch).

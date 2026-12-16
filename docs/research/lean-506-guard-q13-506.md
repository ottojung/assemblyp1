# Operational word-RAM refinement of the guard's primitivity stage: an `O(L)` border pass (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM3.lean`, PROVED-AUDITED for the primitivity
stage, partial stage refinement** (independent review:
[lean-506-guard-q13-review-506.md](lean-506-guard-q13-review-506.md);
E43 remains OPEN). Session 50,
2026-12-16, branch `research/506-s50-leanq13-20261216`, based on
`origin/research/506-s50-leanq12chk-20261216` (tip `6582e026`). Exactly
`epsilon = 1/20`; no other noise rate is considered. No milestone
completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime theorem or
general lower bound is claimed, and **E43 remains OPEN**
(Section 2).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q12-506.md](lean-506-guard-q12-506.md) (the
complete `(V)`/`(UM)` stage: `vumPre_runs` 53, `vumEpi_runs` 5,
`vumCode_runs` 525) with its review
[lean-506-guard-q12-review-506.md](lean-506-guard-q12-review-506.md)
(PASS with repairs R1-R4), and [lean-506-guard-q11-506.md](lean-506-guard-q11-506.md)
(the decision blocks and the four-letter loop). The clean operational
model and building blocks are those of
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`),
`AssemblyP1/CleanRAMRegisterFrame.lean` (`preserves`, `run_frame`) and
`AssemblyP1/CleanRAMSparseAccum.lean` (`regVal`, `at_put_same`,
`at_put_other`, `get_of_regVal`).

Companion finite verifier:
[verify_506_guard_q13.py](verify_506_guard_q13.py) (standard library
only; exact integer arithmetic; exhaustive small words; no randomness).

## 0. Result

This packet refines the primitivity stage of the guard. `primOK` is trial
division: for every `H <= L` with `H | L` and `H < L` it checks `repAt g H`,
and `repAtB` costs `L` per divisor, so the plan is `O(L * d(L))`, not
`O(L)` (the packet's `O(L^2)` conservative count). This packet replaces it
by a single KMP failure-function pass, proves the pass decides
`PopulationReduction.IsPrimitive` (hence `primOK`), and refines it in the
clean RAM model.

| Packet item | State in this note |
|---|---|
| (1) `primOK` as a fixed `Code` with a `Runs` derivation, output bit equal to the decision `psiOK` uses, `O(nL)` under the gate | **PROVED**: `primCode` (39 instructions in five blocks and two loops) with `primCode_runs`, cost `K <= 64 * (n * L) + 64`, output register `rOK = (if primOK g then 1 else 0)`. The decision is `lb = 0 ∨ L % (L - lb) ≠ 0` and `primOK_eq_decision` proves it is `primOK`'s predicate. The `O(L)` plan is the border pass: `isPrimitive_iff_lb` shows the decision is exactly `IsPrimitive`. |
| (2) `(Q)` at cost `16u+64` | **NOT DONE**: `(Q)` still has only the q9 accounting charge (`16u+64`), no `Code` and no `Runs` derivation. |
| (3) `(BND)` at cost `64(nL)+64L^2+64` | **NOT DONE**: still only the q9 accounting charge. |
| (4) gate test, `(S)` branch, short-circuit assembly with `(U')` | **NOT DONE**. |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only
`[propext, Classical.choice, Quot.sound]`): `lb_succ`, `isPrimitive_iff_lb`,
`primOK_eq_decision`, `primCode_runs`. Supporting module-checked (not
separately registered) endpoints include `IsBorder` with
`isBorder_iff_getElem?`, `isBorder_take`, `isBorder_iff_hasPeriod`,
`isBorder_succ`, `lb` with `lb_le`, `lb_isBorder`, `lb_lt`, `le_lb`,
`isBorder_lb_take`, `hasPeriod_rep_g`, and the `Runs` derivations
`primSetup_runs`, `primPre_runs`, `primInner_runs`, `primInnerLoop_runs`,
`primPost_runs`, `primOuterBody_runs`, `primOuterLoop_runs`,
`primFinal_runs`.

## 1. The algorithm and the fixed program

**The decision.** `primOK g` (trial division) is equivalent to
`IsPrimitive g` (`primOK_iff`, `Noisy5BLGuardExact`). For a word `w` of
length `L`, `b = lb w` is the longest proper border (0 for the empty
word). `isPrimitive_iff_lb` proves

* `IsPrimitive g ↔ lb (List.ofFn g) = 0 ∨ L % (L - lb (List.ofFn g)) ≠ 0`.

The forward direction: if `b > 0` and `L % (L-b) = 0`, then
`p = L - b` is a period dividing `L`; the modular form of the period
(`List.hasPeriod_iff_forall_getElem?_mod`) writes `g` as a repetition of
the circular word `g[0..p)`, contradicting primitivity. The backward
direction: a repetition with root `H | L` is a period `H`; then
`L - H` is a border, so `p = L - b <= H`; `p` is the minimal period
(any period `q` gives the border `L - q <= b`), and Fine-Wilf
(`List.HasPeriod.gcd`, `p + H - gcd p H <= 2H - 1 < L`) makes `gcd p H` a
period, so `p | H | L`, contradicting `L % p ≠ 0`.

**The program.** `primCode` is the fixed `Code`

* `primSetup` (7 instructions): `rOne = 1`, `rZero = 0`, `rI = 1`,
  `rK = 0`, `rF = gBase + L`, `f[0] = 0`, `rRem = L - 1`;
* the outer loop `.loop rRem` over `i = 1, ..., L-1`, with body
  * `primPre` (8): `rA = g i`, `rB = g k`,
    `rCont = (0 < k) * (g k != g i)`;
  * the walk `.loop rCont` with body `primInner` (9):
    `k := f[k-1]`, `rB = g k`, recompute `rCont`;
  * `primPost` (6): `k := k + (g k = g i)`, `f[i] := k`, `i := i+1`,
    `rem := rem-1`;
* `primFinal` (9): `b := f[L-1]`, `p := L - b`,
  `rOK := (b = 0) + (L % p != 0)`.

The failure array is stored at `gBase + L`, right after the candidate,
so the layout assumption is `gBase + 2L < 2^w` (both regions inside the
word) plus `GMem s gBase g` (the candidate is flat, one letter word per
cell) and `rL = L`, `rG = gBase`.

**Layout satisfiability and coexistence with the earlier stages.** The
hypothesis is satisfiable for every `n >= 1`, `L >= 2`: the eight slack
bits of `wordBits` give `128 * (nL + L + 2) < 2^(W n L)`, hence
`gBase + 2L < 2^(width n L)` for `gBase = nL + 12` (`gBase_add_two_mul_lt`
in the review instance). The failure array `[gBase + L, gBase + 2L)` then
starts above every cell the `(V)`/`(UM)` stage relies on: that stage
reads the flat reads at `[0, nL)`, the candidate counts at `[cb, cb+4)`,
the letter sums at `[nL+4, nL+8)` and the square sums at
`[nL+8, nL+12)` (with `cb + 4 <= nL`), all below `nL + 12`; the only
stores of `primCode` target `rF`/`rFi`, i.e. `[gBase+L, gBase+2L)`. The
review instance
[verify_506_guard_q13_review_instance.lean](verify_506_guard_q13_review_instance.lean)
kernel-checks both stages on the same memory at `n = 140000000`, `L = 2`,
`u = 3`, `cb = 0` (`gate 2 3 140000000 = true`): `prim_instance` applies
`primCode_runs` and `vum_instance` applies `vumCode_runs` to two states
sharing that memory. The stages reuse registers (`rG = rV = 2`,
`rI = rU = 3`, ...), so they must run sequentially, and the final
placement of `gBase` in the assembled guard still needs checking at
assembly time.

**Pure theory.** `IsBorder t w` is `t <= |w|` and `take t w = drop (|w|-t) w`;
`isBorder_take` shows a border of a border is a border, `isBorder_succ`
gives the extension recurrence
`t+1` border of `w.take (i+1)` iff `t` border of `w.take i` and
`w[t] = w[i]`, and `lb_succ` turns the walk exit state into
`lb (w.take (i+1)) = k + (if w[k] = w[i] then 1 else 0)`.

## 2. Runtime

What is refined operationally, with an exact `Runs` derivation:
`primCode_runs` gives `Runs primCode s t K` with
`K <= 64 * (n * L) + 64` for `n >= 1`, `L >= 2`, at word width
`width n L`, from the input layout above. The bound is `O(nL)` including
the preprocessing of this stage.

The `O(L)` accounting inside the proof is:

* the walk terminates with at most `k` iterations (each iteration replaces
  `k` by `f[k-1] = lb (take k) < k`), and `primInnerLoop_runs` states the
  potential form `K + 20 * m <= 20 * k + 1` for the final `m`;
* one outer iteration costs `1 + (1 + 17 + (1 + walk + 13))`, i.e.
  `34 + 20 m`, and `primOuterBody_runs` states `K + 20 m <= 20 lb_i + 33`;
* `k` grows by at most one per outer iteration, so the potential
  `54 * (L - i) + 20 * lb_i` telescopes: `primOuterLoop_runs` gives
  `K + 20 lb w <= 20 lb (take i) + 54 * (L - i) + 1`, and at `i = 1`
  (`lb (take 1) = 0`) this is `K <= 54 L`.
* setup `15`, final `19` and the two `seq` dispatches add `36`, so
  `K <= 54 L + 36 <= 64 (n L) + 64` for `n >= 1`, `L >= 2`.

STATUS: <<E43 stays OPEN: this packet refines the primitivity stage (`primCode_runs` at cost at most `64 (n L) + 64`, decision bit `primOK`) with the border-pass design and its decision equivalence `isPrimitive_iff_lb`, but `(Q)`, `(BND)`, the `(S)` branch, the gate test and the short-circuit assembly of the whole guard `psiOK` are still not refined, so the whole-guard `O(nL)` runtime is not proved.>>

What remains: the q9 accounting charges for `(Q)` (`16u+64`) and
`(BND)` (`64(nL)+64L^2+64`) -- accounting requirements, not proved `Runs`
costs -- plus the `(S)` branch, the gate test and the short-circuit
assembly with `(U')`
(`guardLetterUOK_runs`, cost `<= 256 * (n * L) + 64`) and the `(V)`/`(UM)`
stage (`vumCode_runs`, 525).

## 3. What the verifier checks

[verify_506_guard_q13.py](verify_506_guard_q13.py) parses the five
instruction blocks from the module, checks their lengths (7, 8, 9, 6, 9)
and register indices, recomputes the block and iteration costs and the
potential inequality `34 + 20 m <= 54 + 20 (k - k')` whenever
`m <= k - k' + 1`, and then simulates the whole `primCode` tree exactly
(registers, memory, control flow, step count) on every word over `{0,1}`
of length 2..8 and over `{0,1,2}` of length 2..6 (1597 words). For each
word it checks that the decision register is the brute-force `primOK`,
that the failure array in memory is the brute-force longest-border
array, that the walk runs at most `L` iterations, and that the counted
steps obey `steps <= 64 (n L) + 64` at `n = 1`. It reports
`OK: 7221 checks passed (simulated words: 1597, max steps 395)`.

## Ledger

- **Question.** Does the guard `Psi_U'` of #506 milestone 3 have an
  operational worst-case `O(nL)` word-RAM runtime in the clean cost model
  (E43), and can the primitivity stage be refined with an `O(L)` plan?
- **Result.** Partial, primitivity stage complete. `primCode_runs` is a
  real `Runs` of a fixed 39-instruction program with two loops, cost
  `<= 64 (n L) + 64`, output bit `primOK g`; `primOK_eq_decision` and
  `isPrimitive_iff_lb` prove the failure-function decision is the guard's
  primitivity predicate. `(Q)`, `(BND)`, `(S)`, the gate test and the
  assembly are not refined, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean for the theory and the `Runs`
  derivation (`lake build --wfail` clean for the module and for
  `AssemblyP1`; registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`), plus an exact finite
  simulation of the program on 1597 words in the verifier, and the layout
  instance of
  [verify_506_guard_q13_review_instance.lean](verify_506_guard_q13_review_instance.lean).
  Independent review:
  [lean-506-guard-q13-review-506.md](lean-506-guard-q13-review-506.md).
- **Assumptions.** Exactly `epsilon = 1/20` (the stage is combinatorial
  and does not use the noise rate); `n >= 1`, `L >= 2`; word width
  `width n L`; the candidate is flat in memory at `gBase` and
  `gBase + 2L < 2^w` (the failure array lives at `gBase + L`);
  `rL = L`, `rG = gBase`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM3.lean`;
  `AssemblyP1.lean` registration;
  [verify_506_guard_q13.py](verify_506_guard_q13.py) (`OK: 7221 checks
  passed`); [verify_506_guard_q13_review_instance.lean](verify_506_guard_q13_review_instance.lean)
  (layout instance, kernel-checked); [m2-gap-map-506.md](m2-gap-map-506.md)
  entry E43; `python3 docs/research/verify_506_m2_gap_map.py` (`OK`);
  `python3 scripts/check-research-docs.py` (pass).
- **Failed approaches.** (1) `omega` cannot see facts that live in a
  structure field: `min_eq_left (by omega)` failed to prove `k <= L` from
  `hWalk.hKlt : k < i`; destructure the invariant (`have := hWalk.hKlt`)
  before calling `omega`. (2) `omega` does not know `L % L = 0`, so
  `lb ≠ 0` from `L % (L - lb) ≠ 0` must be proved by hand
  (`rw [hh, Nat.sub_zero, Nat.mod_self]`). (3) Rewriting with
  `hk'def : k' = lb ...` in the wrong direction silently asks for an `lb`
  occurrence that is not there; use the direction matching the goal.
  (4) `rw` with the conditional `List.getElem?_take_of_lt` needs the index
  as an explicit argument (`h d hd`), otherwise the pattern does not
  match the goal's index expression. (5) `h1 ▸ e` rewrites in whichever
  direction makes the target typecheck, and can rewrite the `1` inside
  `i + 1`; `rwa [h1] at h` on a copied hypothesis is predictable.
  (6) Cost arithmetic with truncated subtraction (`20 * (k - m)`) is
  fragile in `omega`; state the potential additively
  (`K + 20 * m <= 20 * k + 1`) so that no truncation appears.
- **Recommended next packet.** `(Q)` as a fixed `Code` with a `Runs`
  derivation at `16u+64`, then `(BND)` at `64(nL)+64L^2+64`, then the
  gate test, the `(S)` branch and the short-circuit assembly with `(U')`
  and the `(V)`/`(UM)` stage, and finally the whole-guard `O(nL)` cost.
- **Branch and commit.** `research/506-s50-leanq13-20261216`, based on
  `origin/research/506-s50-leanq12chk-20261216` (`6582e026`); Lean phase
  commits `d4a40168` (border/failure theory) and `0a9ea48e` (`primCode`
  with `Runs` and cost); the note, verifier and gap-map update follow.

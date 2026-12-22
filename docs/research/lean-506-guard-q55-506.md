# The `B2` word fit: intrinsic to the statistic, proved on `L <= 97` (width) and `L <= 135` (gate), exact at `135`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM51.lean`. It names the `B2` word fit
`B2Fits n L`, proves it from the width alone for `L <= 97` (sharp), proves it
under the gate for `L <= 135` (exact: it fails at `L = 136` with the
gate-minimal `n`), shows that the denominator of the exact linear-test
difference already forces the fit (so no `56 ^ (L - 1)` loop bound can avoid
it), restates the exact conditional global theorem `e43_global_runsW_cond`
(`C = 803542`) with the fit as an explicit hypothesis, and proves the two
wider unconditional branches `e43_global_runsW_small97` and
`e43_global_runsW_gate135` (`C = 803843`). The `B2` fit is still not discharged
in general. E43 stays OPEN.**

Session 55, 2026-12-22, branch `research/506-s50-leanq55-20261222`, based on
`origin/optimal-noisy` (`53422dbf`).  Exactly `epsilon = 1/20`; no other noise
rate is considered.  No milestone completion, `(GUARD)`, Theorem SG/SP or
general lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: the q54 note [lean-506-guard-q54-506.md](lean-506-guard-q54-506.md)
and its review [lean-506-guard-q54-review-506.md](lean-506-guard-q54-review-506.md)
(PASS with repairs R-Q54-1..2; E43 stays OPEN), and the earlier q-notes.  The
q54 review's recommended next packet is exactly this one.

Companion finite verifier: [verify_506_guard_q55.py](verify_506_guard_q55.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations, the program expressions and the bounds instead of matching
substrings, and rejects a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Can the guard avoid the `B2` word fit? A different `56 ^ (L - 1)` loop bound? | **No, not without changing the statistic.** `diffSmall`'s denominator is exactly `L * n * (2 * 56 ^ (L - 1))` (`diffSmall_den_eq`, by `rfl`), and any word that holds the denominator holds `B2` (`den_lt_width_implies_b2Fits`). The `56 ^ (L - 1)` factor is the denominator of the inverse-channel score, not a by-product of the exponentiation loop, so no choice of loop bound removes it. Only a different statistic or multi-word arithmetic would, and neither is in this guard. |
| (1b) A case split beyond `L <= 17`? | **Done, twice.** `b2_lt_width97`: `35 <= W n L` and `L <= 97` imply the fit (width `>= 560`), sharp at `L = 98` (`b2Fits_98_1369568_fails`). `b2_lt_width_gate135`: under the gate and `u >= 3` the fit holds for `L <= 135`, and `gate135_sharp` shows it fails at `L = 136` with the gate-minimal `n = 19040000000`, so `135` is exact. |
| (2) The exact conditional theorem that remains | **`e43_global_runsW_cond`**: from `GateFacts n L u`, `gate L u n = true`, `GuardIn20W1 ...` and `(hfit : B2Fits n L)`, the pipeline `globalCode n L` runs in `K <= 803542 * (n L + 1)` steps and outputs `psiOK`. The wider branches with the setup included have `C = 803843`. |
| (3) What must remain a prepared input | `hCnt`/`hGMem` stay dropped (q54). Still prepared: the registers `n`, `L`, the low cells `u` (cell 1), `n` (cell 0), `rb` (cell 3), `gb` (cell 4), the read family and the genome copy; the arithmetic inputs `GateFacts n L u` and `gate L u n = true`; and, for the general theorem, the fit `B2Fits n L`. Why: the guard's exact integer arithmetic needs `B2` in one word, and the gate is an estimator parameter, not something the algorithm derives. E43 stays OPEN. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `b2_lt_width97`, `b2Fits_98_1369568_fails`,
`b2_lt_width_gate135`, `gate135_sharp`, `diffSmall_den_eq`,
`den_lt_width_implies_b2Fits`, `e43_global_runsW_cond`,
`e43_global_runsW_of_fit`, `e43_global_runsW_small97`,
`e43_global_runsW_gate135`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM51.lean`, in the clean word-RAM of
`AssemblyP1/CleanRAMMachine.lean` (the width is `width n L = 16 * W n L` with
`W n L = Nat.log 2 (n * L + L + 2) + 8`):

* **The predicate.**  `B2Fits n L` is `2 * 56 ^ (L - 1) < 2 ^ width n L`, and
  `b2Fits_iff` unfolds the width to
  `16 * (Nat.log 2 (n * L + L + 2) + 8)`.  `width_mono_n` and `b2Fits_mono_n`
  record monotonicity in `n`.
* **The width branch** (`b2_lt_width97`).  If `35 <= W n L` then
  `width n L >= 560`, and `2 * 56 ^ (L - 1) <= 2 * 56 ^ 96 < 2 ^ 560`
  (`b2_97_lt`) for `L <= 97`.  This replaces the old `L <= 17` route through
  `Pw n L ^ 3` (which only gives about `105` bits) by the direct `16 * W` width.
* **Sharpness of the width branch** (`b2Fits_98_1369568_fails`).  At `L = 98`
  and `n = 1369568` one has `n L + L + 2 = 134217764`, so
  `2 ^ 27 <= n L + L + 2 < 2 ^ 28`, `W n L = 35`, `width = 560`, and
  `2 * 56 ^ 97 > 2 ^ 560`.  So `L <= 97` cannot be extended with only
  `35 <= W n L`.
* **The gate branch** (`b2_lt_width_gate135`).  For `L <= 97` it is the width
  branch.  For `98 <= L <= 130` the gate gives
  `n >= 10 ^ 7 L (u + ceilLog2 L + 3) >= 7 * 10 ^ 7 L`, hence
  `n L >= 7 * 10 ^ 7 * 98 ^ 2 >= 2 ^ 39`, `W n L >= 39`, `width >= 752`, and
  `2 * 56 ^ 129 < 2 ^ 752` (`b2_130_lt`).  For `131 <= L <= 135` one also has
  `ceilLog2 L >= 8`, so `n >= 1.4 * 10 ^ 8 L`, `n L >= 2 ^ 41`,
  `width >= 784`, and `2 * 56 ^ 134 < 2 ^ 784` (`b2_135_lt`).
* **Exactness of the gate branch** (`gate135_sharp`).  At `L = 136`, `u = 3`
  and `n = 10 ^ 7 * 136 * (3 + 8 + 3) = 19040000000` the gate holds
  (`gate 136 3 19040000000 = true`), yet `B2Fits 19040000000 136` fails:
  `width` is `784` and `2 * 56 ^ 135 > 2 ^ 784`.  So no branch `L <= K` with
  `K >= 136` follows from the gate alone.
* **Intrinsic necessity** (`diffSmall_den_eq`, `den_lt_width_implies_b2Fits`).
  The denominator of the exact linear-test difference is
  `L * n * (2 * 56 ^ (L - 1))` by definition, and for `n >= 1`, `L >= 1`,
  `B2 <= L * n * B2`.  Hence a word that holds the denominator holds `B2`:
  the fit is a property of the statistic, not of the loop that computes it.
* **The conditional global theorem** (`e43_global_runsW_cond`).  From the
  reduced bundle `GuardIn20W1` and `(hfit : B2Fits n L)`,
  `b2Code; letterAccCode; qTabCode; preCodeW; e43CodeW` runs in at most
  `803542 * (n L + 1)` steps and outputs `psiOK`.  It is
  `e43_global_runsW1` with the fit named.
* **The unconditional branches** (`e43_global_runsW_of_fit`,
  `e43_global_runsW_small97`, `e43_global_runsW_gate135`).  Composing with the
  setup `setupCode49` from `GuardIn20Pre50`, `.seq setupCode49 (globalCode n L)`
  runs in `K <= 803843 * (n L + 1)` steps and outputs `psiOK`, on `L <= 97`
  (width) and on `L <= 135` (gate).

## 2. What remains

* **The `B2` word fit in general.**  It is still a hypothesis of
  `e43_global_runsW_cond`; no theorem of this packet discharges it for all
  `L`.  Beyond `L = 135` under the gate, or beyond `L = 97` without it, the
  fit depends on `n` (it can hold again for astronomically large `n`, since
  `width` grows like `16 log2 n` while `B2` grows like `56 ^ L`).  There is no
  uniform discharge: `Noisy5BLGuardRAM46.b2_fit_fails_gated` already proved
  the fit false for some gate-admissible parameters, and `gate135_sharp`
  locates the exact gate boundary.
* **The gate parameters.**  `GateFacts n L u` and `gate L u n = true` are
  arithmetic inputs, as in the q49 endpoints.
* **The input interface.**  The low cells and the genome copy are genuine
  inputs of the estimator; the genome region and the count table are built by
  the pipeline (q54).

This is formalization work, not a mathematical obstruction.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet does
not refine E43: it decides the `B2` question left by q54.  The fit cannot be
avoided by a different loop bound because it is the denominator of the
statistic; it is now proved for `L <= 97` from the width alone (sharp) and for
`L <= 135` under the gate (exact), and the global theorem is stated with the
fit as an explicit hypothesis (`C = 803542`) or with the wider branches
(`C = 803843`).  The fit is still not discharged in general, so the milestone
item remains open.

STATUS: <<E43 stays OPEN: Noisy5BLGuardRAM51 names the B2 word fit as B2Fits n L. b2_lt_width97 proves it for L <= 97 from 35 <= W n L alone (width >= 560 bits), sharp at L = 98, n = 1369568; b2_lt_width_gate135 proves it under the gate for L <= 135, exact by gate135_sharp (at L = 136, u = 3, n = 19040000000 the gate holds and the fit fails). diffSmall_den_eq shows the exact difference's denominator is L * n * (2 * 56^(L-1)), so den_lt_width_implies_b2Fits shows no 56^(L-1) loop bound can avoid the fit. The exact conditional theorem remains e43_global_runsW_cond (hfit : B2Fits n L, C = 803542); e43_global_runsW_small97 and e43_global_runsW_gate135 give C = 803843. The fit is still not discharged in general (Noisy5BLGuardRAM46 proved it false in general), so E43 is not refined.>>

## 4. What the verifier checks

[verify_506_guard_q55.py](verify_506_guard_q55.py) parses the source
(comments stripped, whitespace normalised) and checks by exact comparison of
the normalised text hashes:

* the exact whole-statement declarations of every declaration of
  `Noisy5BLGuardRAM51` (binders and type up to the proof for theorems, the
  whole body for definitions), with a completeness check that rejects a new
  unpinned declaration of any form and a duplicate-name check;
* the body of `B2Fits` is exactly `2 * 56 ^ (L - 1) < 2 ^ width n L`;
* the exact hypotheses and conclusions: `(hW : 35 <= W n L)` and
  `(h97 : L <= 97)` for `b2_lt_width97` with conclusion `B2Fits n L`;
  `(hgate : gate L u n = true)`, `(hu : 3 <= u)`, `(h135 : L <= 135)` for
  `b2_lt_width_gate135`; the exact counterexample `¬ B2Fits 1369568 98` and
  the exact conjunction `gate 136 3 19040000000 = true ∧ ¬ B2Fits 19040000000 136`;
  the denominator identity `(diffSmall hn hL hL2 g w r).den = L * n * (2 * 56 ^ (L - 1))`;
  `(hfit : B2Fits n L)` and the `Runs (globalCode n L)` conclusion with
  `K <= 803542 * (n L + 1)` for `e43_global_runsW_cond`; the `Runs (.seq
  setupCode49 (globalCode n L))` conclusions with `K <= 803843 * (n L + 1)`
  for the three branches, with `(hL97 : L <= 97)` and `(hL135 : L <= 135)`
  respectively;
* no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in the module;
* the exact ordered registration list of the `RAM51` lines in
  `AssemblyP1.lean` and the module import;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note's Section 3, the `STATUS` quote
  is the one in Section 3, the `AUDIT`/`AUDIT-STATUS` pair quotes
  [lean-506-guard-q55-review-506.md](lean-506-guard-q55-review-506.md)
  §Overall and the label is still `OPEN`;
* the note still says E43 stays OPEN and still marks the general `B2` fit as
  not done;
* a finite computation (exact integers) of the gate threshold
  `n_min(L) = 10 ^ 7 L (3 + ceilLog2 L + 3)` reproduces `135`: the fit holds
  for every `L <= 135` and fails at `136`.  This is a computation, not a
  proof; the proved statements are the two branches and `gate135_sharp`;
* a mutation suite (statement, bound, branch, registration, gap-map and note
  mutations) is rejected.

It checks no proof term; those are checked by the build.

## 5. Build and environment

The reference prefix `/home/lubko/ap1-506/check` contained oleans only
through `Noisy5BLGuardRAM21`, and `.lake/build` was copied from it into my
own worktree with `.lake/packages` symlinked read-only.  I rebuilt the prefix
in dependency order one module per Lake invocation with `LEAN_NUM_THREADS=1`
and `LAKE_JOBS=1`, checking memory before each build.  Two invocations
(`Noisy5BLGuardRAM23`, `Noisy5BLGuardRAM38`) were killed by the harness
mid-build; the retries succeeded, and the partial `RAM38` output was deleted
before rebuilding.  The root build then completed with `10102` jobs.
`#print axioms` on the ten registered endpoints reports only subsets of
`[propext, Classical.choice, Quot.sound]`.  The library still has only the
pre-existing unused-variable warning of `Noisy5BLGuardRAM43`; the new module
is warning-free (`lake env lean -DwarningAsError=true` succeeds), so a
`lake build --wfail` of the root fails only on that pre-existing dependency
warning.

## Ledger

- **Question.** Can the guard avoid the `B2` word fit (`2 * 56 ^ (L - 1) <
  2 ^ width n L`) by a different `56 ^ (L - 1)` loop bound, or by a case split
  beyond `L <= 17`; and if not, what is the exact conditional theorem that
  remains?
- **Result.** The fit cannot be avoided: it is the denominator of the
  statistic (`diffSmall_den_eq`, `den_lt_width_implies_b2Fits`).  It is now
  proved for `L <= 97` from the width alone (sharp at `L = 98`) and for
  `L <= 135` under the gate (exact at `136`).  The exact conditional theorem
  is `e43_global_runsW_cond` (`hfit : B2Fits n L`, `C = 803542`); the wider
  unconditional branches are `e43_global_runsW_small97` and
  `e43_global_runsW_gate135` (`C = 803843`).  E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean (`Noisy5BLGuardRAM51` built
  against a locally rebuilt prefix; every registered endpoint reports only
  axioms among `[propext, Classical.choice, Quot.sound]`), plus a structural
  and statement-level check of the parsed declarations in the verifier.  The
  gate threshold computation is finite evidence, not a proof beyond the
  proved branch and its sharpness witness.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); in the
  assembled statements `GateFacts n L u` and `gate L u n = true`; the
  `GuardIn20Pre50` input layout; `B2Fits n L` remains an assumption of the
  general conditional theorem.
- **Evidence.** [Noisy5BLGuardRAM51.lean](../../AssemblyP1/Noisy5BLGuardRAM51.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q55.py](verify_506_guard_q55.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) Two prefix builds were killed by the harness
  (`RAM23`, `RAM38`); the retries succeeded after deleting the partial
  `RAM38` olean.  (b) A first version of the range split used `45` as the
  second boundary, which is wrong: `2 ^ 11 = 2048 > 45 ^ 2 = 2025`, so the
  `omega` step for `11 <= Nat.log 2 (n L + L + 2)` closed on a contradiction;
  the fix is `2 ^ 11 <= 45 ^ 2 + 45 + 2` (the `+ L + 2` of the argument).
  (c) A first version claimed sharpness at `n = L = 54`, which is not in the
  `35 <= W n L` region (`W 54 54 = 19`); the sharp point is
  `L = 98, n = 1369568` where `W` is exactly `35`.  (d) Chaining
  `lt_of_lt_of_le b2_lt hw` with `hw : 560 <= width` instead of
  `2 ^ 560 <= 2 ^ width` sent the elaborator into a deep reduction; the fix
  is `pow_two_le_of_le hw`.  (e) `nlinarith` on the `10 ^ 7` products hit the
  recursion limit; the fix is explicit `Nat.mul_le_mul` steps.
- **Recommended next packet.** Beyond `L = 135` under the gate the fit can
  only hold for astronomically large `n`; the remaining honest options are
  to keep `B2Fits` as the conditional hypothesis of E43, or to change the
  arithmetic (multi-word or modular) so the statistic no longer needs
  `56 ^ (L - 1)` in one word.  Independently, an audit of this packet
  (done: [lean-506-guard-q55-review-506.md](lean-506-guard-q55-review-506.md),
  PASS with repairs R-Q55-1..2).
- **Branch and commit.** `research/506-s50-leanq55-20261222`, based on
  `origin/optimal-noisy` (`53422dbf`); commits `c0473a55`, `b45b0994`,
  `391948fa` (the Lean module and registrations), `4e002d9a` (the
  documentation) and the merge `386c3434` with `origin/optimal-noisy`
  (`72aecf9c`).

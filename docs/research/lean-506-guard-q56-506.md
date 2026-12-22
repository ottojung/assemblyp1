# `B2` is read only on the small-`L` branch: the fit is not a pipeline input
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM52.lean`. It shows that the word fit
`B2Fits n L` of `AssemblyP1/Noisy5BLGuardRAM51.lean` is only needed where it
always holds: the `(S)` chain, the only reader of low cell `2` in the guard
pipeline, runs only for `L <= 17`. The whole pipeline is reproved without the fit:
`e43_global_runsW52` (`C = 803542`) and `e43_global_runsW52_of_setup`
(`C = 803843`, `18 <= L`), and `e43_global_runsW_all` covers every `L` with
`C = 803843` by combining the q55 width branch with the no-fit branch. No
multi-word or modular arithmetic is needed. E43 stays OPEN only for the
remaining gate and layout inputs.**

Session 56, 2026-12-22, branch `research/506-s50-leanq56-20261222`, based on
`origin/optimal-noisy` (`1954559a`).  Exactly `epsilon = 1/20`; no other noise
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

Predecessors: the q55 note [lean-506-guard-q55-506.md](lean-506-guard-q55-506.md)
and its review [lean-506-guard-q55-review-506.md](lean-506-guard-q55-review-506.md)
(PASS with repairs R-Q55-1..2; E43 stays OPEN).  The q55 review's
recommendation was to keep `B2Fits` as the conditional hypothesis of E43,
or to change the arithmetic (multi-word or modular) so the statistic no
longer needs `56 ^ (L - 1)` in one word.  This note takes the second route
in its exact operational form: the arithmetic is already modular, and the
modular value is only read where it is exact.

Companion finite verifier: [verify_506_guard_q56.py](verify_506_guard_q56.py)
(standard library only; exact integer arithmetic; no randomness; it parses
the declarations, the statements and the bounds instead of matching
substrings, and runs a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Change the arithmetic so the statistic no longer needs `56 ^ (L - 1)` in one word, or prove exactly what a variant gives | **Done without multi-word arithmetic.** `b2Code` already computes the value in the machine's modular word arithmetic; `b2Code_runs_any` proves it terminates in `6 L + 11` steps at *any* width. What was missing was that low cell `2` is only read by the `(S)` chain at `L <= 17`, where the true `B2` always fits (`b2_lt_width`). This is now kernel-checked (`lGuard_runs_big`, `bigCode_runsW52`, `e43_runsW52`), and the pipeline is reproved without the fit: `e43_global_runsW52` (`C = 803542`), `e43_global_runsW52_of_setup` (`C = 803843`), `e43_global_runsW_all` (every `L`). |
| (2) If obstructed, the exact obstruction | **The predicate itself is obstructed, the pipeline is not.** `B2Fits` is false in general: at `L = 136`, `u = 3`, `n = 19040000000` the gate holds and `2 * 56 ^ 135 > 2 ^ 784` (`gate135_sharp`), and `Noisy5BLGuardRAM46.b2_fit_fails_gated` already proved the fit false for gate-admissible parameters. So no theorem can discharge `B2Fits` as a fact, and none is claimed. What is proved is that the pipeline theorem does not need it. |
| (3) Keep `B2Fits` as a conditional hypothesis only if (1) fails | Not needed for the all-`L` statement. The q55 conditional theorem `e43_global_runsW_cond` (`hfit : B2Fits n L`, `C = 803542`) still exists, but `e43_global_runsW_all` supersedes it for runtime: `C = 803843` with no fit and no `L` bound. |
| (4) What must remain a prepared input | `GateFacts n L u` and `gate L u n = true` (the gate is an estimator parameter, not derived from the reads), and the input layout `GuardIn20Pre50` (registers `n`, `L`; low cells `u`, `n`, `rb`, `gb`; the read family and the genome copy). `B2` is no longer an input; `hAcc`/`hQTab` were already dropped in q54. Because the gate arithmetic remains an input, E43 stays OPEN. |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`; the full list is in
`AssemblyP1.lean`): `b2Code_runs_any`, `supIn_at`, `lGuard_runs_big`,
`bigCode_runsW52`, `e43_runsW52`, `e43_global_runsW52`,
`e43_global_runsW52_of_setup`, `e43_global_runsW_all`.

## 1. What is proved

`AssemblyP1/Noisy5BLGuardRAM52.lean`, in the clean word-RAM of
`AssemblyP1/CleanRAMMachine.lean` (`width n L = 16 * W n L`):

* **`b2Code` at any width** (`b2Body_runs_any`, `b2Loop_runs_any`,
  `b2Code_runs_any`).  The loop counter is decremented independently of the
  running product, so the countdown always terminates: from `rL = L`,
  `1 <= L` and `56 < 2 ^ w`, `b2Code` runs in `6 L + 11` steps, preserves
  registers `0` and `1`, and changes no memory outside cell `2`.  Nothing is
  claimed about the value stored in cell `2`; when `B2` overflows it is the
  residue `B2 % 2 ^ w`.
* **The big branch never reads cell `2`** (`lGuard_runs_big`,
  `bigCode_runsW52`, `e43_runsW52`).  For `18 <= L`, `lGuardCodeW` takes the
  `(BND)` path (`bndGuard_runsW`); the statement of `lGuard_runs_big` has no
  `SupIn` hypothesis, and `bigCode_runsW52` has no hypothesis at all on the
  content of cell `2`.  `e43_runsW52` takes
  instead `(h2 : L <= 17 -> memVal st 2 = 2 * 56 ^ (L - 1))`, used only in
  the unreachable small branch (the packet supplies it as an absurd premise at
  `18 <= L`).
* **The pipeline without the fit** (`e43_global_runsW52`).  From
  `GateFacts n L u`, `gate L u n = true`, `18 <= L` and the reduced bundle
  `GuardIn20W1`, the pipeline `b2Code; letterAccCode; qTabCode; preCodeW;
  e43CodeW` runs in `K <= 803542 * (nL + 1)` steps and outputs `psiOK`.
  This is `e43_global_runsW1` with `(hfit : B2Fits n L)` removed: the
  preprocessing proof is the same except that `b2Code_runs` is replaced by
  `b2Code_runs_any`.
* **The whole guard with setup** (`e43_global_runsW52_of_setup`).  From the
  low input layout `GuardIn20Pre50`, `setupCode49; globalCode n L` runs in
  `K <= 803843 * (nL + 1)` steps and outputs `psiOK` for `18 <= L`.
* **Every `L`** (`e43_global_runsW_all`).  For `L <= 97` this is the q55
  width branch `e43_global_runsW_small97`; for `L >= 98` (hence `18 <= L`)
  it is `e43_global_runsW52_of_setup`.  Both give `C = 803843` from
  `GuardIn20Pre50`.

The constant arithmetic is the q55 one: the preprocessing bound
`3533 (nL + 1)` (`pre_cost_bound`), the guard bound `800008 (nL + 1)`
(`e43_runsW`), `1 + 3533 + 800008 = 803542`, and the setup bound
`300 (nL + 1)` with `1 + 300 + 803542 = 803843`.

## 2. Why no multi-word or modular arithmetic is needed

The q55 obstruction is exact and remains true as a statement about the
predicate: `B2 = 2 * 56 ^ (L - 1)` has `~5.8 L` bits while `width` grows only
like `16 log2 n`, so `B2Fits n L` fails at `L = 136` at the gate-minimal `n`
(`gate135_sharp` is the exact witness there); by `b2Fits_mono_n` it then fails
for every smaller `n`, and holds again only for astronomically large `n`.  A
multi-word representation of `B2` would force the low cell `2` to become
several cells and change every bundle that carries `B2`.

The operational point is that this is not needed.  `B2` is stored by
`b2Code` in cell `2`, and the only field that reads cell `2` is `SupIn.hB2`
of the `(S)` chain, which runs only for `L <= 17`.  There the width is at
least `128` bits (`width_ge_128`), so `B2 <= 2 * 56 ^ 16 < 2 ^ 128` fits
(`b2_lt_width` from `35 <= W n L` and `L <= 17`).  For `L >= 18` the value is
dead: `bigCode_runsW52` is proved with no hypothesis about it.  So the
modular arithmetic of the machine is already the right arithmetic; the
program simply must not demand an exact value outside the branch that reads
it.  `e43_global_runsW_all` makes this unconditional in `L`.

This is a statement about the *runtime pipeline*, not about the statistic:
`diffSmall_den_eq` and `den_lt_width_implies_b2Fits` (q55) remain true, and
`B2Fits` remains a meaningful (and generally false) predicate.

## 3. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model, including preprocessing and output.  This packet
removes the `B2` word fit from the pipeline theorem: the runtime statement is
now unconditional in `L` with `C = 803843` (`e43_global_runsW_all`).  It does
not close E43, because the gate arithmetic (`GateFacts n L u`,
`gate L u n = true`) and the input layout remain prepared inputs.

STATUS: <<E43 stays OPEN only for the remaining inputs, not for B2: Noisy5BLGuardRAM52 proves that low cell 2 is read only on the L <= 17 branch (lGuard_runs_big for 18 <= L, bigCode_runsW52, e43_runsW52) and that b2Code terminates in 6 L + 11 steps at any width (b2Code_runs_any), so no B2Fits hypothesis is needed: e43_global_runsW52 runs the whole pipeline in C = 803542, e43_global_runsW52_of_setup with the setup in C = 803843 for 18 <= L, and e43_global_runsW_all gives C = 803843 for every L (combining the q55 width branch for L <= 97 with the no-fit branch for L >= 98). B2Fits remains false in general (gate135_sharp at L = 136), so it is an eliminated hypothesis, not a discharged fact; no multi-word or modular arithmetic is needed.>>

## 4. What the verifier checks

[verify_506_guard_q56.py](verify_506_guard_q56.py) parses the source
(comments stripped, whitespace normalised) and checks by exact comparison:

* the exact whole-statement declarations of every declaration of
  `Noisy5BLGuardRAM52` (binders and type up to the proof for theorems, the
  whole body for definitions), with a completeness check that rejects a new
  unpinned declaration of any form and a duplicate-name check;
* the exact hypotheses and conclusions of the eight registered endpoints:
  `b2Code_runs_any` (`6 * L + 11`, preservation of registers `0`, `1` and of
  memory outside cell `2`, no cell-`2` value), `supIn_at`,
  `lGuard_runs_big` (`(h18 : 18 <= L)`, `K <= 400000 * (nL + 1)`),
  `bigCode_runsW52` (`K <= 800000 * (nL + 1)`), `e43_runsW52`
  (`(h2 : L <= 17 -> memVal st 2 = 2 * 56 ^ (L - 1))`, `K <= 800008 * (nL + 1)`),
  `e43_global_runsW52` (`K <= 803542 * (nL + 1)`), and
  `e43_global_runsW52_of_setup` / `e43_global_runsW_all`
  (`K <= 803843 * (nL + 1)`);
* that no registered statement mentions `B2Fits` or `hfit` (the fit is not a
  hypothesis of any new endpoint), while the module does import the q55
  predicate;
* no `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` in the module;
* the exact ordered registration list of the `RAM52` lines in
  `AssemblyP1.lean` and the module import;
* the E43 gap-map entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and
  `STATUS` line, the `NOTE` cites this note's Section 3, the `STATUS` quote is
  the one in Section 3, the `AUDIT`/`AUDIT-STATUS` pair still quotes the q55
  review's verdict and the label is still `OPEN`;
* the note still says E43 stays OPEN and records `B2Fits` as not discharged
  as a fact;
* a finite computation (exact integers, not a proof): the cost arithmetic
  `7 + 200600 <= 800008`, `1 + 3533 + 800008 <= 803542`,
  `1 + 300 + 803542 <= 803843`; and at the q55 sharp point
  `L = 136, u = 3, n = 19040000000` the fit fails while `18 <= L`, so the
  point is inside `e43_global_runsW52`'s range and outside `B2Fits`'s;
* a mutation suite (statement, bound, branch, registration, gap-map and note
  mutations) is rejected.

It checks no proof term; those are checked by the build.

## 5. Build and environment

The reference prefix `/home/lubko/ap1-506/check` contained oleans only
through `Noisy5BLGuardRAM20` (the `.lake/build` tree is shared by many
sessions), so I rebuilt `Noisy5BLGuardRAM22`..`51` in dependency order in my
own worktree, one Lake invocation per module, `LEAN_NUM_THREADS=1`,
`LAKE_JOBS=1`, checking free memory before each build (about 12.8 GB
available throughout).  One `RAM22` invocation was `SIGKILL`ed by the harness
and the retry succeeded; the same flake is recorded in q55 for `RAM23` and
`RAM38`.  `AssemblyP1/Noisy5BLGuardRAM52.lean` is warning-free
(`lake env lean -DwarningAsError=true` succeeds); a library-level
`lake build --wfail` stops on the pre-existing unused-variable warning of
`Noisy5BLGuardRAM43`, which this packet does not touch.  The root
`AssemblyP1.lean` builds (`10103` jobs).  `#print axioms` on the eight
registered endpoints reports only subsets of
`[propext, Classical.choice, Quot.sound]`.

## Ledger

- **Question.** Can the guard avoid needing `56 ^ (L - 1)` in one word
  (multi-word or modular arithmetic), or what exactly does such a variant
  give; and can `B2Fits` be discharged from the pipeline theorem?
- **Result.** Yes, without changing the arithmetic: `B2` is read only on the
  `L <= 17` branch, where it always fits.  `b2Code_runs_any` proves the loop
  terminates at any width, and the pipeline is reproved without the fit:
  `e43_global_runsW52` (`C = 803542`), `e43_global_runsW52_of_setup`
  (`C = 803843`, `18 <= L`) and `e43_global_runsW_all` (`C = 803843`, every
  `L`).  `B2Fits` is not discharged as a fact (it is false at `L = 136`); it
  is eliminated as a hypothesis.  E43 stays OPEN for the gate and layout
  inputs.
- **Epistemic class.** Kernel-checked Lean (`Noisy5BLGuardRAM52` built
  against a locally rebuilt prefix; every registered endpoint reports only
  axioms among `[propext, Classical.choice, Quot.sound]`), plus a structural
  and statement-level check of the parsed declarations in the verifier.  The
  cost arithmetic in the verifier is finite evidence for the constants, not
  a proof beyond the kernel-checked bounds themselves.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); in the
  assembled statements `GateFacts n L u` and `gate L u n = true`; the
  `GuardIn20Pre50` input layout.
- **Evidence.** [Noisy5BLGuardRAM52.lean](../../AssemblyP1/Noisy5BLGuardRAM52.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [verify_506_guard_q56.py](verify_506_guard_q56.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (a) Discharging `B2Fits` as a fact is impossible
  (`gate135_sharp`, `Noisy5BLGuardRAM46.b2_fit_fails_gated`); a first plan
  tracked the stored residue `2 * 56 ^ (L - 1) % 2 ^ w` so that one theorem
  would cover every `L` in a single run.  The branch-local formulation makes
  that modular bookkeeping unnecessary because cell `2` is never read for
  `L >= 18`; the residue version would only be a cosmetic single-run
  restatement.  (b) `lake build --wfail` at the library level fails on the
  pre-existing `RAM43` warning, not on this module.  (c) One `RAM22` build
  invocation was killed by the harness; the retry succeeded.  (d) A first
  extraction of the q55 global proof body cut at the wrong line and mixed in
  `setup_runs50`; it was redone from the exact theorem boundaries
  (`674`-`940`).
- **Recommended next packet.** With `B2` eliminated, the remaining E43
  inputs are the gate arithmetic and the layout.  A next packet could try to
  derive the gate from the read family (a statistical gate), or formalize
  the residue version for a single all-`L` run; an independent audit of this
  packet is the natural companion.
- **Branch and commit.** `research/506-s50-leanq56-20261222`, based on
  `origin/optimal-noisy` (`1954559a`); Lean commit `91d64b5a` (the module and
  registrations) and the documentation commit (this note, the verifier and
  the E43 entry).

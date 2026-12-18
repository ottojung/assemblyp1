# Operational word-RAM refinement of the whole guard assembly, part 5: the `(S)` width facts from the weak gate (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM23.lean`; the `(S)` width facts and the
`VumFits` bundle re-proved from `gateSmall` at the exponent `u + 34`**.
Not yet independently reviewed.  Session 50, 2026-12-18, branch
`research/506-s50-leanq32-20261218`, based on
`origin/research/506-s50-leanq31chk-20261218` (tip `3a0d9e07`, the q31
review branch, so the q31 repairs R1-R5 are included) with
`origin/optimal-noisy` merged in.  Exactly `epsilon = 1/20`; no other
noise rate is considered.  No milestone completion, `(GUARD)`, Theorem
SG/SP, whole-guard runtime theorem or general lower bound is claimed, and
**E43 remains OPEN** (Section 7).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q31-506.md](lean-506-guard-q31-506.md) (the
`L`-conditional fragment, `lGuard_runs`) and its review
[lean-506-guard-q31-review-506.md](lean-506-guard-q31-review-506.md)
(which identified the strong gate at `u + 34` as a genuine extra
hypothesis); [lean-506-guard-q28-506.md](lean-506-guard-q28-506.md) (the
`(S)` assembly, `sConj_runs`); [lean-506-guard-q17-506.md](lean-506-guard-q17-506.md),
[lean-506-guard-q16-506.md](lean-506-guard-q16-506.md) and
[lean-506-guard-q15-506.md](lean-506-guard-q15-506.md) (the `(UM)`/`(Q)`
stages whose proofs consume the strong gate).  The clean operational model
is that of `AssemblyP1/CleanRAMMachine.lean`; the word fit is that of
`AssemblyP1/CleanRAMArithmetic.lean` and `AssemblyP1/CleanScoreWidth.lean`.

Companion finite verifier:
[verify_506_guard_q32.py](verify_506_guard_q32.py) (standard library only;
exact integer arithmetic; no randomness; it parses the module's theorem
declarations, checks that they agree exactly with the q31 `gate_facts`
conclusion, and rejects a mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Re-prove the `(S)` width bounds from `gateSmall` at `u + 34`, so `sConj_runs` and `sBranch_runs` need no `gate L (u + 34) n`; restate `lGuard_runs` without it | **PARTIAL (width core).** `gateSmall_facts` proves the seven `gate_facts` width facts from `gateSmall` at any exponent `>= 34`, and `vumFits_of_gateSmall` / `vumFits_at_u34_of_gateSmall` prove the whole `VumFits` word-fit bundle of the `(V)`/`(UM)` program from `gateSmall` at `u + 34`.  The restatements of `sConj_runs`, `sBranch_runs` and `lGuard_runs` are **NOT DONE**: the q15-q17 chain threads `hgate` through its proofs, so removing it is a refactor of those modules, not a new lemma. |
| (2) Add gate, primitivity and `(V)` at `u` to the small branch and `(U')` to the assembly, with an explicit cost polynomial with every intermediate cost named | **NOT DONE.** No new `Code` or `Runs` is introduced by this packet. |
| (3) A `GuardIn20` layout with `SB` depending on the word width, satisfied for every admissible `n, L` | **NOT DONE.** `SB = 2 ^ 100` is fixed in `Noisy5BLGuardRAM19`; changing it would change every earlier module.  `GuardIn20.not_of_SB_lt` still shows the current bundle is unsatisfiable for `L` above about `2 ^ 95`. |
| (4) Build the derived tables inside the guard program in `O(nL)`, or state which remain prepared | **NOT DONE.** They remain prepared inputs (Section 5). |
| (5) The exact E43 theorem with an explicit `C` | **NOT DONE.** E43 remains OPEN (Section 7). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`): `gateSmall_of_gate`,
`gateSmall_facts`, `gateSmall_facts_at_u34`, `vumFits_of_gateSmall`,
`vumFits_at_u34_of_gateSmall`.

## 1. What is established

### 1.1 The weak gate

`gateSmall L u n` is `10 ^ 6 * L * (u + ceilLog2 L + 1) <= n`
(`Noisy5BLGuardQ7`); `gate L u n` is the same with `10 ^ 7` and `+ 3`
(`Noisy5BLGuardPsi`).  Hence `gateSmall_of_gate : gate L u n = true ->
gateSmall L u n = true`; the converse is false, and the q31 review's
regime `10 ^ 6 L (u + 35 + c) <= n < 10 ^ 7 L (u + 37 + c)` is exactly
where the two differ.

### 1.2 The width facts

`gateSmall_facts` has the same conclusion as `gate_facts`
(`Noisy5BLGuardCost`):

```
35 ≤ W n L ∧ 0 < n ∧ n ≤ Pw n L ∧ L ≤ Pw n L ∧ n * L ≤ Pw n L ∧
  u ≤ Pw n L ∧ 2 ^ 35 ≤ Pw n L
```

from `gateSmall L u n = true`, `2 <= L` and `34 <= u`.  The proof follows
`gate_facts`: the weak gate still gives `10 ^ 6 * L * 35 <= n`, hence
`n L >= 10 ^ 6 * 35 * 4 = 140000000 >= 2 ^ 27`, which is all the word-size
argument needs.  The exponent condition `34 <= u` is what replaces the
`10 ^ 7` factor: at `u + 34 >= 40`, `10 ^ 6 * L * 41` already exceeds
`2 ^ 27 / L`.  `gateSmall_facts_at_u34` instantiates it at `u + 34` for
`6 <= u`, the exponent `psiOK` uses.

### 1.3 The `VumFits` bundle

`vumFits_of_gateSmall` is `vumFits_of_gate` with `gate_facts` replaced by
`gateSmall_facts`; the original proof uses the strong gate nowhere else
(its only occurrence is the one `obtain`).  `vumFits_at_u34_of_gateSmall`
is the instance at `u + 34` for `6 <= u`, i.e. exactly the `hfits` input
of `sBranch_runs`.

## 2. Runtime

This packet introduces no `Code`, no `Runs` and no cost.  The runtime
bound of the assembled fragment is still q31's
`400000 * (nL + 1)`: `bumpU` costs `17`, `testL17` costs `5`, the branch
dispatch `1`, the `(S)` branch at most `200000 * (nL + 1)` and the
`(BND)` branch at most `7000 * (nL + 1)`.  Nothing here improves or
re-proves that bound.

## 3. What the verifier checks

[verify_506_guard_q32.py](verify_506_guard_q32.py) parses the module and
checks with exact integer arithmetic:

* the exact declarations (binders and type) of the five registered
  endpoints, compared verbatim after whitespace normalisation - not by
  substring;
* that the conclusion of `gateSmall_facts` (the part after `:`) is
  character-for-character the conclusion of `gate_facts`, and that the
  hypothesis is `gateSmall`, not `gate`;
* that the module defines no `Code`, no instruction list and no `Runs`
  (this packet adds no program and no cost; that part of the check is
  vacuous by construction and is asserted, not silently skipped);
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in the module;
* the exact ordered list of `#print axioms
  AssemblyP1.Noisy5BLGuardRAM23.*` registrations in `AssemblyP1.lean`;
* a mutation suite (statement-level, registration and forbidden-token
  mutations) is rejected.

It checks no proof term; those are checked by `lake build`.

## 4. Relation to `psiOK`: what is still missing

`psiOK` tests `gateSmall` at `u + 34` in the `L <= 17` branch, and
`sBranch_runs` now has all of its *width* hypotheses available from that
test.  But `sConj_runs` and the theorems it calls (`supLinOK_runs` and the
q15-q17 stages) still take `hgate : gate L u n = true` as an argument and
pass it down; each of those proofs would have to be refactored to consume
`gateSmall_facts` instead.  That refactor is not done here, so
`sConj_runs`, `sBranch_runs` and `lGuard_runs` still carry the strong gate
at `u + 34`, and the output is still not exactly `psiOK`.  The gate,
primitivity and `(V)` conjuncts at `u`, the `(Q)`/`(BND)` stages in the
small branch, and `(U')` are also still not assembled.

## 5. Prepared inputs

As in q31: the branch takes from `GuardIn20` the flat read and genome
regions (allowed by E43), the count table, the letter accumulators, the
`(Q)` table and the derived scratch constants.  It builds none of them,
and `hB2def` (`B2 = 2 * 56 ^ (L - 1)`) is an extra hypothesis, as in q28.

## 6. Layout satisfiability and vacuity

Unchanged from q31: `GuardIn20` is a hypothesis bundle and no concrete
layout is exhibited.  With `GB L = 16 (L - 1)` and `SB = 2 ^ 100`,
`exists_bndBase` and `GuardIn20.not_of_SB_lt` show the two layout fields
are satisfiable exactly on `32 L - 15 <= 2 ^ 100`; for `L > 2 ^ 95` the
bundle is unsatisfiable and every endpoint taking it is vacuous.  The
structural fix (make `SB` depend on `width n L`) is not attempted.

## 7. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model.  This packet removes the strong gate from the width
inputs of the `(S)` chain but does not restate the `Runs` theorems without
it, does not assemble `(U')`, does not construct a `GuardIn20` layout and
does not build the derived tables.  E43 stays OPEN.

STATUS: <<E43 stays OPEN: this packet re-proves the (S) width facts from the weak gate gateSmall at u + 34 (gateSmall_facts, vumFits_of_gateSmall), the test psiOK performs there, so the strong gate is no longer needed for the width inputs, but sConj_runs, sBranch_runs and lGuard_runs still carry gate L (u + 34) n because the q15-q17 chain threads it, and the gate/primitivity/(V) conjuncts at u, (U'), the GuardIn20 layout and the derived tables remain unfinished; this is not the E43 theorem.>>

## Ledger

- **Question.** Do the `(S)` width bounds - the seven `gate_facts` facts and
  the `VumFits` word-fit bundle - follow from the weak gate `gateSmall` at
  `u + 34`, the test `psiOK` actually performs, so the strong gate can be
  dropped from the `(S)` chain?
- **Result.** The width facts do: `gateSmall_facts`,
  `gateSmall_facts_at_u34`, `vumFits_of_gateSmall` and
  `vumFits_at_u34_of_gateSmall` are proved.  Dropping the strong gate from
  `sConj_runs`, `sBranch_runs` and `lGuard_runs` is not done; those
  theorems are unchanged and E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  `Noisy5BLGuardRAM23` and for `AssemblyP1`; the five new registered
  endpoints report only `[propext, Classical.choice, Quot.sound]`), plus a
  structural, statement-level and mutation check of the parsed
  declarations in the verifier.  No independent review yet.
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 1`, `2 <= L`;
  `gateSmall L u n = true` with `34 <= u` (or `gateSmall L (u + 34) n` with
  `6 <= u`); word width `width n L`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM23.lean`; the five
  `#print axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q32.py](verify_506_guard_q32.py);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) Deriving the strong gate at `u + 34` from
  `gateSmall` there fails by the factor `10` and the offset `+2`; choosing
  a smaller exponent `u'` for `gate_facts` would need
  `10 (u' + c + 3) <= u + 34 + c + 1`, i.e. `u >= 9 c - 5` at `u' = 0`,
  which is false for the packet's `u >= 6` and `L <= 17` (`c <= 5`).
  (2) Reusing `sConj_runs` with a `gateSmall` hypothesis is impossible
  without changing its statement; the gate is threaded through the q15-q17
  proofs, so the refactor cannot be done additively from a new module.
- **Recommended next packet.** Refactor the q15-q17 `(S)` stages to take
  `gateSmall_facts` (or the `VumFits` bundle) instead of `hgate`, restate
  `sConj_runs`, `sBranch_runs` and `lGuard_runs` without the strong gate,
  then add gate/primitivity/`(V)` at `u` and `(U')`, then a `GuardIn20`
  layout with `SB` depending on the word width, then the exact E43
  statement.
- **Branch and commit.** `research/506-s50-leanq32-20261218`, based on
  `origin/research/506-s50-leanq31chk-20261218` (`3a0d9e07`) with
  `origin/optimal-noisy` merged in.  Lean commit: `0a938141` (the module
  and the five registrations); this note, the verifier and the gap-map
  entry are in the documentation commit on the same branch.

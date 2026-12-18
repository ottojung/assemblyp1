# Operational word-RAM refinement of the whole guard assembly, part 4: the `L`-conditional fragment (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM22.lean`; the `L`-conditional whole-guard
fragment and the `(S)` chain at the exponent `u + 34`**.  Not yet
independently reviewed.  Session 50, 2026-12-18, branch
`research/506-s50-leanq31-20261218`, based on
`origin/research/506-s50-leanq30chk-20261218` (tip `7e33a510`, the q30
review branch, so the q30 repairs R1-R4 are included).  Exactly
`epsilon = 1/20`; no other noise rate is considered.  No milestone
completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime theorem or
general lower bound is claimed, and **E43 remains OPEN** (Section 7).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q30-506.md](lean-506-guard-q30-506.md) (the
`(BND)` chain, `bndGuard_runs`) and its review
[lean-506-guard-q30-review-506.md](lean-506-guard-q30-review-506.md);
[lean-506-guard-q29-506.md](lean-506-guard-q29-506.md) (the first
whole-guard assembly, `guardMid_runs`);
[lean-506-guard-q28-506.md](lean-506-guard-q28-506.md) (the `(S)`
assembly, `sConj_runs`); [lean-506-guard-q16-506.md](lean-506-guard-q16-506.md)
(the `(Q)` stage); [lean-506-guard-q12-506.md](lean-506-guard-q12-506.md)
(the `(V)`/`(UM)` stage); [lean-506-guard-q13-506.md](lean-506-guard-q13-506.md)
(primitivity); [lean-506-guard-q9-506.md](lean-506-guard-q9-506.md)
(the letter pass and `(U')`).  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`,
`Code.branch`); the exact decisions are those of
`AssemblyP1/Noisy5BLGuardPsi.lean`, `AssemblyP1/Noisy5BLGuardQ7.lean` and
`AssemblyP1/Noisy5BLGuardExact.lean`, and the word fits those of
`AssemblyP1/Noisy5BLGuardCost.lean`.

Companion finite verifier:
[verify_506_guard_q31.py](verify_506_guard_q31.py) (standard library only;
exact integer arithmetic; no randomness; it parses the module's
instruction lists, the `Code` definitions and the registered
declarations, and rejects a mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) The `(S)` chain inside the `L <= 17` branch, then the `L`-conditional guard code, giving one `Runs` whose output bit equals `psiOK` with an explicit `O(nL)` cost | **PARTIAL.**  `sBranch_runs` runs the q28 `(S)` chain at the exponent `u + 34` (the exponent `psiOK` uses for the small-`L` test) after `bumpU` raises the exponent cell `1` and register `2` and reloads the count base.  `lGuardCode` branches on `L < 18`; `lGuard_runs` is one `Runs` of cost at most `400000 (nL + 1)` whose output is `SconjSmall` at `u + 34` for `L <= 17` and `allOK` for `18 <= L`.  The output is **not** `psiOK`: the strong gate at `u + 34` is an extra hypothesis (Section 4), the gate/primitivity/`(V)` conjuncts at `u` and `(U')` are not assembled. |
| (2) `GuardIn20`'s disjointness bundle satisfied by one concrete layout for every admissible `n, L`, with `SB` not vacuous for large `L` | **NOT DONE.**  `SB = 2 ^ 100` is fixed in `Noisy5BLGuardRAM19`, and `17 <= bndBase` with `bndBase + 2 GB L <= SB` forces `2 GB L <= 2 ^ 100 - 17`, i.e. `L` below about `2 ^ 95` (Section 6).  Making `SB` depend on the word width would change every earlier module; this packet does not attempt it. |
| (3) Build the derived tables (count table, letter accumulators, `(Q)` table, derived scratch constants) and `(U')` inside the guard with their own `O(nL)` cost | **NOT DONE.**  They remain prepared inputs of `GuardIn20`; no code for them exists in the library (Section 7). |
| (4) The exact E43 theorem with an explicit `C` | **NOT DONE.**  E43 remains OPEN (Section 7). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`): `bumpU_runs`, `bumpU_spec`,
`testL17_val`, `sBranch_runs`, `GuardIn20.of_mem_eq`, `SupIn.of_mem_eq`,
`lGuard_runs`.

## 1. What is established

### 1.1 The exponent bump

`bumpU` is the eight-instruction block

```
bumpU = [.imm rSetA 1, .load rSetV rSetA, .imm rSetB 34,
         .bin .add rSetV rSetV rSetB, .store rSetA rSetV, .mov 2 rSetV,
         .imm rSetB (SB + 0), .load 17 rSetB]
```

with `rSetA = 28`, `rSetV = 29`, `rSetB = 31`.  It reads the exponent cell
`1`, adds `34`, writes the result back to cell `1`, copies it into
register `2` (the `(S)` stage's exponent register), and loads the
count-table base from `SB + 0` into register `17`.

`bumpU_runs`: `Runs (block bumpU) st (execBlock bumpU st) 17`
(`2 * 8 + 1`).  `bumpU_spec` proves, for `u + 34 < 2 ^ width n L` and
`cb < 2 ^ width n L`:

* `memVal (execBlock bumpU st) 1 = u + 34`;
* `regVal (execBlock bumpU st) 2 = u + 34`;
* `regVal (execBlock bumpU st) 17 = cb`;
* registers `1` and `0` are unchanged;
* every memory cell `beta < 2 ^ width n L` with `beta != 1` is unchanged.

The last clause is what lets the `SupIn`, `CntMem` and `AccMem` fields
survive the bump (the read and genome regions start at `rb, gb >= 8`, the
accumulators at `nL + 4`, and the count table at `cb` with `1 < cb`).

### 1.2 The `(S)` chain at `u + 34`

`sBranchCode = (block bumpU).seq sConjCode`.  `sBranch_runs` takes the
q28 inputs (`SupIn`, `CntMem`, `AccMem`, `VumFits`-relevant width facts,
`cb + 4 <= 2 ^ width`, `1 < cb`, `n * L + 12 < 2 ^ width`), the strong
gate `gate L (u + 34) n`, and `L <= 17`, and gives

```
∃ t K, Runs sBranchCode st t K ∧ K <= 200000 * (nL + 1) ∧
  regVal t outOK = (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0).
```

The `VumFits` input at `u + 34` is derived from the gate by
`vumFits_of_gate` (q1), and the q28 theorem `sConj_runs` is instantiated at
`u + 34`; its own internal gate stage at `u + 34` is the same hypothesis.

### 1.3 The `L`-conditional guard

`testL17 = [.imm rLt 18, .bin .lt rLt 1 rLt]` (`rLt = 7`) sets register
`7` to `1` exactly when `L < 18` (`testL17_val`).  Then

```
lGuardCode = (block testL17).seq (.branch rLt sBranchCode bndGuardCode)
```

`lGuard_runs` proves, from `GuardIn`, `GuardIn20`, `SupIn`, the strong gates
at `u` and `u + 34`, `1 < cb` and `u + 34 < 2 ^ width`, that

```
∃ t K, Runs lGuardCode st t K ∧ K <= 400000 * (nL + 1) ∧
  regVal t outOK = (if L <= 17 then
      (if SconjSmall hL0 hL2 (u + 34) n g rr then 1 else 0)
    else (if allOK L n u hn hL0 g rr then 1 else 0)).
```

`GuardIn20.of_mem_eq` transfers the whole 26-field bundle across the test
block (which preserves memory and registers `0`, `1`), and `SupIn.of_mem_eq`
transfers `SupIn`; both are used in the proof.

## 2. Runtime

| Piece | Cost |
|---|---|
| `bumpU` (8 instructions) | `17` |
| `testL17` (2 instructions) | `5` |
| branch dispatch | `1` |
| `sConjCode` at `u + 34` | `L (974 n + 7222) + 669` |
| `(S)` branch, worst case at `L <= 17` | `1 + 17 + L (974 n + 7222) + 669 <= 200000 (nL + 1)` |
| `bndGuardCode` | `<= 7000 (nL + 1)` |
| `lGuardCode`, worst case | `1 + 5 + 1 + max(...) <= 400000 (nL + 1)` |

The explicit polynomial is `400000 (nL + 1)`, i.e. `O(nL)` with a constant
of `400000`.

## 3. What the verifier checks

[verify_506_guard_q31.py](verify_506_guard_q31.py) parses the module and
checks with exact integer arithmetic:

* the exact instruction lists `bumpU` and `testL17`;
* the exact right-hand sides of `sBranchCode` and `lGuardCode` (full
  normalised text, not a substring);
* the full declarations (binders and type) of the seven registered
  endpoints, compared verbatim after whitespace normalisation;
* the cost tree: it parses `sBranchCode` and `lGuardCode` and evaluates the
  cost bound of the `Runs` tree from the stage bounds (`sConjCode <= L (974 n + 7222) +
  669`, `bndGuardCode <= 7000 (nL + 1)`), checking `400000 (nL + 1)` for
  `1 <= n <= 32` and `2 <= L <= 64`, and the two branch-specific bounds;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in the module;
* the exact ordered list of `#print axioms
  AssemblyP1.Noisy5BLGuardRAM22.*` registrations in `AssemblyP1.lean`;
* a mutation suite (instruction, code, statement-level, cost, registration
  and forbidden-token mutations) is rejected.

It checks no proof term; those are checked by `lake build`.

## 4. Relation to `psiOK`: the exact-match gap

`psiOK` (in `Noisy5BLGuardExact`) is

```
gate L u n && primOK g && vConjOK hn (u + 2) g rr &&
  (if L <= 17 then smallConjOK hn hL hL2 (u + 34) g rr else true) &&
  (if 18 <= L then umConjOK ... && bndConjOK ... && qConjOK ... else true) &&
  uOK rr
```

so for `L <= 17` the `(S)` test is `smallConjOK` at `u + 34`, whose gate
conjunct is the **weak** `gateSmall L (u + 34) n` (`10 ^ 6 L (u + 34 +
ceilLog2 L + 1) <= n`), while `sConj_runs` needs the **strong**
`gate L (u + 34) n` (`10 ^ 7 L (u + 34 + ceilLog2 L + 3) <= n`).  The strong
gate at `u + 34` does not follow from the strong gate at `u` (both have the
same `10 ^ 7` factor and the left side only grows), nor from `gateSmall` at
`u + 34` (a factor `10` apart).  So `lGuard_runs` is exact only on the
sub-domain where `gate L (u + 34) n` holds.  Closing the gap requires
re-proving the `(S)` width bounds (q15/q17) from `gateSmall` at `u + 34`,
which this packet does not do; `psiOK` is unchanged.

The output also omits the `gate L u n`, `primOK g`, `vConjOK hn (u + 2) g rr`
and `uOK rr` conjuncts: the first three are computed by `guardMidCode` at
the cost of also computing `(Q)` and `(UM)`, which `psiOK` skips for
`L <= 17`, and no `(U')` code exists in the library.

## 5. Prepared inputs

The branch still takes from `GuardIn20` the flat read and genome regions
(allowed by E43), the count table, the letter accumulators, the `(Q)`
table and the derived scratch constants.  It does not build any of them,
and `hB2def` (`B2 = 2 * 56 ^ (L - 1)`) is an extra hypothesis, as in q28.

## 6. Layout satisfiability and vacuity

`GuardIn20` is a hypothesis bundle; no concrete layout is exhibited here.
The review of q30 already observed that `SB = 2 ^ 100` is fixed and that
`hLow : 17 <= bndBase` together with `hSB : bndBase + 2 GB L <= SB` force
`2 GB L <= 2 ^ 100 - 17`, so for `L` above about `2 ^ 95` the bundle is
unsatisfiable and every endpoint taking it is vacuous.  This packet
kernel-checks the exact form of that obstruction in the module:
`exists_bndBase` shows the two fields are satisfiable when
`2 GB L + 17 <= SB` (witness `bndBase = 17`), and `GuardIn20.not_of_SB_lt`
shows they are contradictory when `SB < 2 GB L + 17`; together the two
fields are satisfiable exactly on `2 GB L + 17 <= SB`.  Since
`GB L = 16 (L - 1)` and `SB = 2 ^ 100`, this is `32 L - 15 <= 2 ^ 100`.
The rest of the bundle (the semantic memory predicates) is still not
constructed.  The structural fix is to make the scratch region (and
hence `SB`) depend on the word width `width n L` instead of being the
constant `2 ^ 100`; that changes `Noisy5BLGuardRAM19` and every module
using `SB`, so it is left to a dedicated packet.

## 7. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model.  This packet proves a `Runs` for one `L`-conditional
fragment with an explicit polynomial, but not for `psiOK`, and not for the
whole guard: `(U')` is not assembled, the derived tables are prepared, and
`GuardIn20` is not shown satisfiable.  E43 stays OPEN.

STATUS: <<E43 stays OPEN: this packet assembles the L-conditional guard fragment - lGuardCode branches on L < 18, sBranch_runs runs the (S) chain at exponent u + 34 after bumpU raises the exponent cell and register 2 and reloads the count base, and lGuard_runs bounds the fragment by 400000 (nL + 1) with output bit SconjSmall at u + 34 for L <= 17 and allOK for 18 <= L - but the strong gate at u + 34 is an extra hypothesis (psiOK only tests gateSmall there), the gate/primitivity/(V) conjuncts at u and (U') are not in the assembled output, GuardIn20's layout satisfiability and the derived tables remain unproved, and this is not the E43 theorem.>>

## Ledger

- **Question.** Can the `(S)` chain be placed in the `L <= 17` branch of the
  whole guard - at the exponent `u + 34` that `psiOK` uses - and combined
  with the `(BND)` chain into one `L`-conditional `Runs` with an explicit
  `O(nL)` cost?
- **Result.** Partly: `bumpU` and `bumpU_spec`, `sBranch_runs` (the `(S)`
  chain at `u + 34` under the strong gate), `GuardIn20.of_mem_eq`,
  `SupIn.of_mem_eq`, `testL17_val` and `lGuard_runs` (`400000 (nL + 1)`,
  `L`-conditional output) are proved.  The output is not exactly `psiOK`
  (Section 4), and E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  `Noisy5BLGuardRAM22` and for `AssemblyP1`; the seven new registered
  endpoints report only `[propext, Classical.choice, Quot.sound]`), plus a
  structural, statement-level, cost-tree and mutation check of the parsed
  programs and declarations in the verifier.  No independent review yet.
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 1`, `2 <= L`, `6 <= u`;
  `gate L u n = true` and (for the small branch) `gate L (u + 34) n = true`;
  word width `width n L`; `1 < cb`; `u + 34 < 2 ^ width n L`; the
  `GuardIn`/`GuardIn20` input bundle and `SupIn`; `B2 = 2 * 56 ^ (L - 1)`.
  `GuardIn20`'s satisfiability is not proved.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM22.lean` (including the
  auxiliary obstruction lemmas `exists_bndBase` and
  `GuardIn20.not_of_SB_lt`); the seven
  `#print axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q31.py](verify_506_guard_q31.py);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) Trying to derive `gate L (u + 34) n` from
  `gate L u n` fails: both use `10 ^ 7` and the same `+3`, so the left side
  only grows with `u`; the strong gate at `u + 34` is a genuine extra
  hypothesis.  (2) Deriving it from `gateSmall L (u + 34) n` fails by the
  factor `10`; matching `psiOK` therefore needs the q15/q17 width bounds
  re-proved from `gateSmall`.  (3) Storing the bumped exponent requires an
  address register and a value register; the address cell is loaded from
  memory rather than an immediate, because cell `1` is a memory cell and the
  program is fixed independently of `u`.  (4) `cases h17 : L <= 17` does not
  generalize the goal (the `if` depends on the instance), so the branch
  proof uses `by_cases`.
- **Recommended next packet.** Re-prove the `(S)` width bounds from
  `gateSmall` at `u + 34` so `sConj_runs` no longer needs the strong gate,
  then add `gate`/`prim`/`(V)` at `u` to the small branch, then `(U')`, then
  a `GuardIn20` layout with `SB` depending on the word width, then the exact
  E43 statement.
- **Branch and commit.** `research/506-s50-leanq31-20261218`, based on
  `origin/research/506-s50-leanq30chk-20261218` (`7e33a510`).  Lean commits:
  `1a8de4af` (the module and the seven registrations) and `e13ea278` (the
  obstruction lemmas); this note, the verifier and the gap-map entry are in
  the documentation commit on the same branch.

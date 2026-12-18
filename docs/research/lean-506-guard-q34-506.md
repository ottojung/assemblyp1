# Operational word-RAM refinement of the whole guard assembly, parts 7-8: the large-`L` branch assembled into one `Runs` outputting `psiOK` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean modules
`AssemblyP1/Noisy5BLGuardRAM26.lean` and
`AssemblyP1/Noisy5BLGuardRAM27.lean`; one branch of the whole guard is now a
single `Runs` whose output bit is exactly `psiOK`**.  Independently reviewed
in [lean-506-guard-q34-review-506.md](lean-506-guard-q34-review-506.md)
(PASS with repairs R1-R4).  Session 50, 2026-12-18, branch
`research/506-s50-leanq34-20261218`, based on `origin/optimal-noisy`
(tip `be450e71`).  Exactly `epsilon = 1/20`; no other noise rate is
considered.  No milestone completion, `(GUARD)`, Theorem SG/SP,
whole-guard runtime theorem or general lower bound is claimed, and **E43
remains OPEN** (Section 7).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q33-506.md](lean-506-guard-q33-506.md) (the
`GateFacts` refactor, `psiOK_small_iff`/`psiOK_big_iff`, the scratch-below
layout and the fixed-`SB` obstruction), [lean-506-guard-q32-506.md](lean-506-guard-q32-506.md)
(the width core), and the q28-q31 assembly notes
[lean-506-guard-q31-506.md](lean-506-guard-q31-506.md),
[lean-506-guard-q28-506.md](lean-506-guard-q28-506.md),
[lean-506-guard-q17-506.md](lean-506-guard-q17-506.md).  The clean
operational model is that of `AssemblyP1/CleanRAMMachine.lean`; the word fit
is that of `AssemblyP1/CleanRAMArithmetic.lean` and
`AssemblyP1/CleanScoreWidth.lean`.

Companion finite verifier:
[verify_506_guard_q34.py](verify_506_guard_q34.py) (standard library only;
exact integer arithmetic; no randomness; it parses the declarations rather
than matching by substring, and rejects a statement-level mutation suite).

## 0. Result

| Packet item | State in this note |
|---|---|
| (1) Assemble the common gate, primitivity, `(V)` and `(U')` stages with the `L`-conditional guard into one `Runs` outputting exactly `psiOK`, naming every cost | **PARTIAL: the large-`L` branch is DONE.** `Noisy5BLGuardRAM26.bigCode_runs` is one `Runs` of `bigCode = uSetup; uCode; branch (U') (lGuard) fail` whose output bit is exactly `psiOK` for `18 <= L`, with cost at most `800000 * (nL + 1)`. The small-`L` branch (common gate/primitivity/`(V)` before `(S)`) is not assembled. |
| (2) An inhabited `GuardIn20`-style layout with `SB` depending on the word width | **PARTIAL (arithmetic core).** `SBw n L := Pw n L ^ 2` is width-dependent, every low region is below it (`nL_lt_SBw`), so the q33 clash is impossible (`SBw_ne_acc`), and the address layout with `SBw` is satisfiable for every admissible `n, L` (`exists_scratchBelowLayoutW`). The `GuardIn20` bundle is still written with the fixed `SB`; no state is constructed. |
| (3) Build the derived tables inside the guard program in `O(nL)` | **NOT DONE.** They remain prepared inputs. |
| (4) The exact E43 theorem with an explicit `C` | **NOT DONE.** E43 remains OPEN (Section 7). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`):
`Noisy5BLGuardRAM26.uSetup_spec`,
`Noisy5BLGuardRAM26.uCode_preserves_zero_one`,
`Noisy5BLGuardRAM26.gateSmall_at_u34_of_gate`,
`Noisy5BLGuardRAM26.bigCode_runs`,
`Noisy5BLGuardRAM27.nL_lt_SBw`,
`Noisy5BLGuardRAM27.SBw_ne_acc`,
`Noisy5BLGuardRAM27.fixed_SB_clash_at`,
`Noisy5BLGuardRAM27.SBw_add_lt_width`,
`Noisy5BLGuardRAM27.exists_scratchBelowLayoutW`.

## 1. What is established

### 1.1 The `(U')` setup

`uSetup` is the three-pair load list `[(rOne, SB+7), (rSumBase, SB+3),
(rSqBase, SB+4)]`, i.e. six instructions.  `uSetup_spec` shows that from
`GuardIn` it loads `rOne = 1`, `rSumBase = nL + 4`, `rSqBase = nL + 8` from
the fixed scratch cells and changes no memory.  It is the `(U')` analogue of
the q28 `vumSetup`/`primSetup` blocks, and uses only `GuardIn.hOne`,
`hNL4`, `hNL8`.

### 1.2 `(U')` preserves the read count and length registers

`uCode_preserves_zero_one` proves `preserves rN uCode` and
`preserves rL uCode`: the `(U')` program writes only the registers named in
`uBody_preserves` (neither `0` nor `1`).  This is what lets the `GuardIn`,
`GuardIn20` and `SupIn` bundles transfer across the `(U')` stage with
`GuardIn.of_mem_eq`, `GuardIn20.of_mem_eq` and `SupIn.of_mem_eq`, using the
memory equation returned by `uCode_runs`.

### 1.3 The weak gate at the bumped exponent

`gateSmall_at_u34_of_gate`: `gate L u n = true` and `2 <= L` imply
`gateSmall L (u + 34) n = true`, the hypothesis `lGuard_runsW` still takes
for its `(S)` branch.  The proof is the two-factor comparison
`10^6 L (u + 35 + ceilLog2 L) <= 10^7 L (u + 3 + ceilLog2 L)`.  The
statement keeps `2 <= L`, which supplies `1 <= ceilLog2 L`
(`Nat.clog_pos`), although the comparison itself needs no lower bound on
`L`; `L >= 2` is needed by the callers, not by this implication.

### 1.4 The assembled large-`L` branch

`bigCode` is

```
uSetup; uCode; if (U') then lGuard else fail
```

where the branch tests the `(U')` output register `rOK = outOK = 12` and the
failure leaf is `[.imm outOK 0]`.  `bigCode_runs` states: from `GuardIn`,
`GuardIn20`, `SupIn`, the strong gate at `u`, `1 < cb`, `u + 34` in the word
and `18 <= L`, one run costs at most `800000 * (nL + 1)` and leaves exactly
`psiOK` in `outOK`.

The final bit is exact because `psiOK_big_iff` gives, for `18 <= L`,
`psiOK = allOK && uOK`: when `(U')` succeeds, `lGuard_runsW` leaves `allOK`
(the `(BND)`/`(Q)`/`(V)`/`(UM)`/primitivity/gate chain) in `outOK`; when
`(U')` fails, the failure leaf writes `0`, which is `psiOK` because `uOK`
failed.

### 1.5 A width-dependent scratch base

`Noisy5BLGuardRAM27` defines `SBw n L := Pw n L ^ 2`.  Since
`n L + L + 2 < Pw n L`, every low region is strictly below `SBw`
(`nL_lt_SBw`: `n L + 4 < SBw n L`), so the clash used by
`GuardIn20High.not_inhabited_at` cannot occur (`SBw_ne_acc`), while at the
old fixed base the instance is real (`fixed_SB_clash_at`:
`SB + 3 = 1 * (2 ^ 100 - 1) + 4`).  The high scratch cells `SBw + k`,
`k < 32`, still fit a word (`SBw_add_lt_width`, the same range as
`SB_add_lt_width`, covering `GuardIn20`'s `SB + 16`).  `ScratchBelowLayoutW` is
the q33 address-only layout with `SB` replaced by `SBw`, and
`exists_scratchBelowLayoutW` proves it satisfiable for every admissible
`n, L`.  This is arithmetic only: the `GuardIn20` bundle still has the
fixed `SB`, and no state is constructed.

## 2. Runtime

Named intermediates of `bigCode_runs`:

| Stage | Cost |
|---|---|
| `uSetup` (six instructions) | `13` |
| `uCode` | `111` |
| branch on `(U')` | `1` |
| `lGuard` on success | at most `400000 * (nL + 1)` |
| failure leaf | `3` |

The `Runs` cost on the success path is `1 + 13 + (1 + 111 + (1 + K))` with
`K <= 400000 * (nL + 1)`, hence at most `800000 * (nL + 1)`.  On the failure
path it is `1 + 13 + (1 + 111 + (1 + 3))`, which is smaller.  This is
`O(nL)` for `n >= 1`.

## 3. What the verifier checks

[verify_506_guard_q34.py](verify_506_guard_q34.py) parses the sources and
checks, with exact integer arithmetic:

* the exact declaration (binders and type) of `uSetup`, `uSetup_spec`,
  `uCode_preserves_zero_one`, `gateSmall_at_u34_of_gate`, `bigCode` and
  `bigCode_runs`, compared after whitespace normalisation - whole
  statements, not substrings;
* that `uSetup` is exactly the three `(register, cell)` pairs with cells
  `SB + 7`, `SB + 3`, `SB + 4`, and that `bigCode` is exactly
  `uSetup; uCode; branch (U') lGuard fail`;
* that `bigCode_runs` bounds the cost by `800000 * (n * L + 1)`, outputs
  `psiOK`, and assumes `18 <= L` (not `L <= 17`);
* the exact ordered list of the `RAM26`/`RAM27` `#print axioms`
  registrations in `AssemblyP1.lean`;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in `RAM26`;
* a mutation suite (statement-level, cost, branch, program and registration
  mutations) is rejected.

It checks no proof term; those are checked by `lake build --wfail`.

## 4. Relation to `psiOK`: what is still missing on the small branch

On `L <= 17`, `psiOK_small_iff` says `psiOK = gate && primOK && vConjOK
(u+2) && uOK && SconjSmall (u+34)`.  The large-branch assembly does not
cover it: the common gate/primitivity/`(V)` stages have to run at exponent
`u`, then `(U')` at `u`, then the `(S)` chain at `u + 34`.  The order
matters.  `bumpU_spec` shows that the `(S)` branch writes the exponent cell
`1` (to `u + 34`) and that the `(S)` chain writes the scratch cell `5`
(`sLinSetup`), and the chain clobbers register inputs; running
`(U')` after the guard would therefore have to undo the exponent bump and
the clobbered registers, and `uCode` overwrites `outOK` with its own bit, so
the `(S)` bit would be lost.  Putting `(U')` before the branch avoids all
three.

The primitivity failure array is the other obstruction: `primSetup` sets
`fBase = gBase + L` and `primPost` stores `f[i]` there, so the array is
`[gBase + L, gBase + 2L)`.  `GuardIn20` confines `gBase` only against the
`(BND)` table (`hGBaseOut`), not against the count table, the letter
accumulators, the `(Q)` table or the scratch cells `1`/`5`, so the array is
not yet confined away from the memory the later stages read.  Conversely
`sConj_runs` returns no memory equation, so the `(S)` footprint is not yet a
reusable preservation theorem.  Both are genuine gaps, not a reason to skip
a finished goal: no `Runs` endpoint for `L <= 17` exists on this branch, so
the small branch is really not assembled.

## 5. Prepared inputs

As in q31/q33: the branch takes from `GuardIn20` the flat read and genome
regions (allowed by E43), the count table, the letter accumulators, the
`(Q)` table and the derived scratch constants.  It builds none of them, and
`hB2def` (`B2 = 2 * 56 ^ (L - 1)`) is an extra hypothesis, as in q28.

## 6. Layout

The fixed `SB = 2 ^ 100` is still a `GuardIn20` input; the large-branch
assembly inherits `GuardIn20` and therefore inherits its layout
obstruction (`GuardIn20High.not_inhabited_at` in the q33 note).  No new
`GuardIn20` bundle is constructed here; the width-dependent address layout
of Section 1.5 is arithmetic only.

## 7. E43

E43 is the worst-case `O(nL)` runtime of the whole guard `Psi_U'` in the
clean word-RAM model.  This packet assembles one branch of `psiOK` into a
single `Runs` with an explicit `O(nL)` polynomial, which is progress on
packet item (1), but it does not assemble the small-`L` branch, does not
construct an inhabited guard layout and does not build the derived
tables.  E43 stays OPEN.

STATUS: <<E43 stays OPEN: this packet assembles the large-L branch of the guard into one Runs whose output bit is exactly psiOK (bigCode_runs, cost at most 800000 (nL + 1)) and gives a width-dependent scratch base SBw with a satisfiable address layout (exists_scratchBelowLayoutW, SBw_ne_acc; SBw_add_lt_width now covers the GuardIn20 range k < 32), but the small-L branch, an inhabited GuardIn20 bundle and the derived tables are not done, so this is not the E43 theorem.>>

## Status

- **Done.** One branch of packet item (1): `bigCode_runs` is a single
  `Runs` of `uSetup; uCode; branch (U') (lGuard) fail` with output bit
  exactly `psiOK` for `18 <= L`, cost at most `800000 * (nL + 1)`, from
  `GuardIn20`.  `uSetup_spec`, `uCode_preserves_zero_one` and
  `gateSmall_at_u34_of_gate` are the supporting endpoints.
  `lake build --wfail` is clean for `RAM26`, `RAM27` and for `AssemblyP1`;
  the nine registered endpoints across `RAM26`/`RAM27` report only subsets
  of `[propext, Classical.choice, Quot.sound]`.
- **Partial.** Packet item (1) on the small-`L` branch (Section 4).
- **Partial, item (2).** The width-dependent base `SBw` removes the
  arithmetic clash and supports the address layout for every admissible
  `n, L` (Section 1.5); the bundle is not re-parameterised and no state is
  inhabited.
- **Not done.** The inhabited `GuardIn20` bundle, item (3) (derived tables
  inside the program), item (4) (the exact E43 theorem with an explicit
  `C`).
- **Exact next step.** Assemble the small branch: run the gate, `(V)` and
  `(U')` at `u`, then `sBranch_runsW` at `u + 34`, with a layout bundle
  that separates the primitivity failure array from the count table,
  accumulators, `(Q)` table and scratch cells (or stash the earlier bit and
  run primitivity last, proving that the `(S)` chain writes only the scratch
  cells `1` and `5`).

## Ledger

- **Question.** Can the common gate, primitivity, `(V)` and `(U')` stages be
  assembled with the `L`-conditional guard into one `Runs` whose output bit
  is exactly `psiOK`, with an explicit `O(nL)` cost?
- **Result.** One branch: yes.  For `18 <= L`, `bigCode_runs` is a single
  `Runs` with output bit exactly `psiOK` and cost at most
  `800000 * (nL + 1)`, built from `uSetup`, `uCode`, the `(U')` branch and
  `lGuard_runsW`.  The small-`L` branch is not assembled, so packet item (1)
  is partial.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  `Noisy5BLGuardRAM26`, `Noisy5BLGuardRAM27` and for `AssemblyP1`; the nine
  registered endpoints report only subsets of
  `[propext, Classical.choice, Quot.sound]`), plus a structural,
  statement-level and mutation check of the parsed declarations in the
  verifier, and the independent review
  [lean-506-guard-q34-review-506.md](lean-506-guard-q34-review-506.md).
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 1`, `2 <= L`;
  `GuardIn20` (hence `GuardIn` and `SupIn`) at the initial state; the strong
  gate at `u`; `1 < cb`; `u + 34` in the word; `18 <= L`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM26.lean`,
  `AssemblyP1/Noisy5BLGuardRAM27.lean`; the nine `#print axioms`
  registrations in `AssemblyP1.lean`;
  [verify_506_guard_q34.py](verify_506_guard_q34.py);
  [verify_506_guard_q34_review_instance.lean](verify_506_guard_q34_review_instance.lean);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** Running `(U')` after the `L`-conditional guard:
  `bumpU_spec` updates the exponent cell `1` to `u + 34`, the `(S)` chain
  clobbers register inputs and writes cell `5` (`sLinSetup`),
  and `uCode` overwrites `outOK`, so the guard bit is lost; the large branch
  therefore runs `(U')` first.  Running primitivity after `(S)`: the failure
  array `[gBase + L, gBase + 2L)` is not confined by `GuardIn20` away from
  the count table, accumulators, `(Q)` table or scratch cells, and
  `sConj_runs` gives no memory footprint to preserve.  The other design
  saving was on the large branch: reusing `lGuard_runsW` instead of
  re-proving the `(BND)`/`(Q)`/`(V)`/`(UM)` chain.
- **Recommended next packet.** The small-`L` branch of item (1): gate,
  `(V)`, `(U')` at `u`, then the `(S)` chain at `u + 34`, then
  primitivity, with an explicit layout bundle for the primitivity failure
  array (or a proof that the `(S)` chain writes only cells `1` and `5`);
  then a width-dependent `SB` layout.
- **Branch and commit.** `research/506-s50-leanq34-20261218`, based on
  `origin/optimal-noisy` (`be450e71`).  Lean commits: `a522bb21` (the
  large-`L` assembly and its registrations) and `4c897070`
  (`Noisy5BLGuardRAM27`, the width-dependent scratch base); the note,
  verifier and gap-map updates are `d5b8cbfc` and `9c6157c0`.  The review
  and its repairs are on `research/506-s50-leanq34chk-20261218`.

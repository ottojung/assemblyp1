# Operational word-RAM refinement of two `(S)` conjuncts: `gateSmall` and `UMsmall` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM11.lean`, the `gateSmall` and `UMsmall`
conjuncts of the `(S)` branch refined operationally**, independently
reviewed in
[lean-506-guard-q21-review-506.md](lean-506-guard-q21-review-506.md)
(PASS with repairs R1-R3: verifier and documentation only; no Lean
statement changed).  Session 50, 2026-12-17, branch
`research/506-s50-leanq21-20261217`, based on
`origin/research/506-s50-leanq20-20261217` (tip `790017ce`) with
`origin/optimal-noisy` merged in.  Exactly `epsilon = 1/20`; no other noise
rate is considered.  No milestone completion, `(GUARD)`, Theorem SG/SP,
whole-guard runtime theorem or general lower bound is claimed, and **E43
remains OPEN** (Section 2).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This note changes no goal and proves no general lower bound.

Predecessors: [lean-506-guard-q17-506.md](lean-506-guard-q17-506.md) (the
table walk), [lean-506-guard-q18-506.md](lean-506-guard-q18-506.md) (the
`xiSum` word), [lean-506-guard-q19-506.md](lean-506-guard-q19-506.md) (the
`lagCount` word) and [lean-506-guard-q20-506.md](lean-506-guard-q20-506.md)
(the `(BND)` coordinate driver).  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`); the
`(UM)` machine reused here is that of `AssemblyP1/Noisy5BLGuardRAM2.lean`.

Companion finite verifier:
[verify_506_guard_q21.py](verify_506_guard_q21.py) (standard library only;
exact integer arithmetic; no randomness; it parses the Lean programs and
costs instead of restating them).

## 0. Result

`psiOK`'s `(S)` branch is `SconjSmall`, the conjunction of three
conjuncts: `gateSmall`, `UMsmall`, and the linear test `smallLinOK` over
`suppSmall`.  This packet refines the first two operationally; the third
is not refined.

| Packet item | State in this note |
|---|---|
| (1) The `(S)` branch (`gateSmall`, `UMsmall`, `smallLinOK` over `suppSmall`), a `Runs` derivation with explicit cost and output bit equal to the `(S)` conjunct `psiOK` uses | **PARTIAL**. `gateSmallCode_runs`: `Runs gateSmallCode s t K` with `K = 10 * Nat.clog 2 L + 53` and `regVal t rOK = (if gateSmall L u n then 1 else 0)`; `gateSmallCode_cost_le`: `K <= 103` on `L <= 17`. `umSmallStage_runs`: `Runs (.seq (block vumPre) vumLoop) s t 519` with `regVal t rOKU = (if umSmallConjOK hn hL u g r then 1 else 0)`. **`smallLinOK` is NOT refined.** |
| (2) Short-circuit assembly of every refined stage (`vum`, `prim`, `gate`, `Q`, `BND`, `S`) into one `Runs` for the whole guard with an explicit `O(nL)` bound | **NOT DONE**. There is no assembly theorem; `(S)` is incomplete and no single `Runs` for `psiOK` exists. |
| (3) The E43 theorem | Not applicable (item 2 is not done); the missing stages are named in Section 2. |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`): `gateSmall_iff`,
`finish_small_value`, `gateSmallSetup_spec`, `gateSmallPrep_spec`,
`gateSmallCode_runs`, `gateSmallCode_cost_le`, `if_eq_if`,
`umOK_sub_three`, `umConjOK_sub_three`, `VumFits_mono`,
`umSmallStage_runs`.

## 1. The programs

### `gateSmall`

`gateSmall L u n = decide (10^6 * L * (u + ceilLog2 L + 1) <= n)` with
`ceilLog2 L = Nat.clog 2 L`.  The fixed program is

```
gateSmallCode = .seq (block gateSmallSetup)
                  (.seq clogLoop
                    (.seq (block gateSmallPrep) (block gateFinish)))
```

where `clogLoop` and `gateFinish` are q14's ceil-halving loop and final
decision block (`AssemblyP1/Noisy5BLGuardRAM4.lean`), reused unchanged:

* `gateSmallSetup` (10 instructions): `rTenM = 10^6`, the constants
  `2`, `1`, `0`, `rOK = 0`, the bounded division chain
  `rQ = n / 10^6`, `rD = rQ / L`, `rX = L`, `rC = 0` and the loop entry
  test `rCond = (1 < L)`;
* `clogLoop` counts `Nat.clog 2 L` by repeated `x := (x+1)/2`;
* `gateSmallPrep` (7 instructions): `rF = clog + 1`,
  `rB1 = (rD < clog + 1)`, `rF = rD - (clog + 1)`, `rB2 = rB3 = 0`,
  `rC = u`;
* `gateFinish` sets `rB4 = (rF < rC)`, `rBad = 0 < rB1+rB2+rB3+rB4` and
  `rOK = 1 - rBad`.

The decision is exactly the arithmetic equivalence
`10^6 L k <= n ↔ k <= n / 10^6 / L` (`k = u + clog + 1`), proved as
`gateSmall_le_iff`, together with `finish_small_value`: the final block
returns `1` exactly when `u + c + 1 <= d`.

### `UMsmall`

`UMsmall u n g r = ∀ a : DNA, |Xbar r a / L - (lam5 * readFreq g a + 1/60)|
<= sqrt (256 u / (n L))`, decided by `umSmallConjOK` as
`∀ a, (umDiff ...).absLeSqrt (tauUMsmallSq L n u)` with
`tauUMsmallSq = 256 u / (n L)`.  The `(UM)` machine of
`AssemblyP1/Noisy5BLGuardRAM2.lean` decides
`(umDiff ...).absLeSqrt (tauUMSq L n u')` with `tauUMSq = 256 (u'+3) / (n L)`.
Since `256 ((u-3)+3) = 256 u`, the very same machine at exponent `u - 3`
decides `UMsmall` at exponent `u`; `umOK_sub_three` and
`umConjOK_sub_three` state this, `VumFits_mono` weakens the width
requirements in the exponent, and `umSmallStage_runs` is
`vumPre_runs` + `vumLoop_runs` at exponent `u - 3` (for `u >= 6`).

The letter-sum tables `CntMem` (read counts) and `AccMem` (letter sums and
squared sums) are inputs of this stage, exactly as in the `(V)`/`(UM)`
stage of `Noisy5BLGuardRAM2`: the scan that builds them from the flat reads
is the one of `AssemblyP1/Noisy5BLGuardRAM.lean` and is not part of this
stage.

## 2. Runtime

What is refined operationally, with exact `Runs` derivations:

| Piece | Cost |
|---|---|
| `gateSmallSetup` (10) | `21 = 2*10 + 1` |
| `clogLoop` | `10 * Nat.clog 2 L + 1` (q14) |
| `gateSmallPrep` (7) | `15 = 2*7 + 1` |
| `gateFinish` (6) | `13 = 2*6 + 1` |
| `gateSmallCode` | `10 * Nat.clog 2 L + 53` (three `seq` dispatches) |
| `vumPre` (26) | `53` (q12) |
| `vumLoop` | `465` (q12, four letters) |
| `.seq (block vumPre) vumLoop` | `519` |

On the `(S)` branch `L <= 17` we have `Nat.clog 2 L <= 5`, hence
`10 * Nat.clog 2 L + 53 <= 103` (`gateSmallCode_cost_le`): every
`L`-dependent factor is a constant.  Both stages are constant-cost; the
`O(nL)` work of the `(S)` branch is concentrated in `smallLinOK` (the
per-read products over `suppSmall`), which is not refined.

What is **not** proved: `smallLinOK`, the `(S)` conjunction of the three
bits under the `L <= 17` branch, the `18 <= L` branch assembly, and the
short-circuit assembly of `psiOK`.  Concretely missing:

* **`(S)`/`smallLinOK`**: for each `w ∈ suppSmall hL g`, the exact rational
  `fhatSmall - Fsmall` (products of `M5R` over the two linear `(L-1)` windows
  of every read, summed over `n` reads) compared with `tauLin`, as one
  fixed program with a `Runs` derivation;
* **`(S)` assembly**: `.seq`/`.branch` of `gateSmall`, `UMsmall`,
  `smallLinOK` into one bit for `SconjSmall`, and the `L <= 17` branch;
* **whole-guard assembly**: the `Runs` tree of `gate`, `prim`, `vum`,
  `(S)`, `18 <= L` (`(UM)`, `(BND)`, `(Q)`) and `(U')` with the total cost
  bound, i.e. the E43 theorem itself.

STATUS: <<E43 stays OPEN: this packet refines two of the three conjuncts of the (S) branch operationally - the gate gateSmall L u n as a fixed program with the bounded division chain q = n/10^6, d = q/L, q14's ceil-halving count of Nat.clog 2 L and the truncated comparison u + clog + 1 <= d, in 10 * clog 2 L + 53 steps (at most 103 for L <= 17), and the letter-mean test UMsmall by running q12's (UM) machine at exponent u-3, in 519 steps - with output bits equal to the corresponding (S) conjuncts; but smallLinOK over suppSmall is not refined operationally, so the (S) branch is not assembled, and the short-circuit assembly of psiOK is not done, so the whole-guard O(nL) runtime is not proved.>>

## 3. What the verifier checks

[verify_506_guard_q21.py](verify_506_guard_q21.py) parses the module and
checks with exact integer arithmetic:

* the register scope of `Noisy5BLGuardRAM4` and the local aliases
  (`Reg = Fin 32`, pairwise distinct);
* the exact opcode and operand sequence of `gateSmallSetup` and
  `gateSmallPrep` (parsed instruction tuples compared with the canonical
  sequence, so a reordering is rejected too), and the exact code tree
  `gateSmallCode` (a small parser, not a substring search);
* the exact statements of the eleven new endpoints (whitespace-normalized
  signatures from `theorem NAME` to `:= by`), so a changed conclusion,
  output bit, cost equation or hypothesis is rejected;
* the semantic invariants of the parsed blocks: the immediates are exactly
  `10^6`, `1`, `0`, `0`; the bounded division chain `rQ = rN / rTenM` and
  `rD = rQ / rL` is present with the parsed `rTenM = 10^6`; `rX = rL`;
  `rC = 0`; `rCond = (rOne < rX)`; `rF = rC + 1` then `rF = rD - rF`;
  `rB1 = (rD < rF)`; `rB2 = rB3 = 0`; `rC = rU`; no instruction writes the
  inputs `rN` or `rL`;
* every `Runs` cost stated in the module and in the reused q14/q12
  stages, as an exact pair `(constant, coefficient of Nat.clog 2 L)`,
  recomputed from the parsed code tree (`block k = 2k+1`,
  `seq = 1 + a + b`, `clogLoop = 10 * clog 2 L + 1`);
* `519 = 1 + 53 + 465` and `Nat.clog 2 L <= 5` for every
  `2 <= L <= 17`, hence `10 * clog 2 L + 53 <= 103`; the stated bound is
  exactly `103` and is attained at `L = 17` (a weaker bound is rejected);
* the arithmetic identities behind the two output bits, exhaustively:
  `10^6 L k <= n <-> k <= n / 10^6 / L` and `finish_small_value`;
* no `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`/
  `extern`/`implemented_by`/`opaque` in the module;
* a mutation suite of 21 mutations (immediate, opcode, destination,
  operand, loop, cost, bound, input write, prep swap, eleven
  statement-level mutations and a program reordering) is rejected; the
  repaired verifier reports `OK: 181179 checks passed (21 mutations
  rejected)`.

It checks no proof term; those are checked by `lake build`.  The check
count is cumulative over the mutation replays, as in the earlier packet
verifiers.

## Ledger

- **Question.** Can the `(S)` branch of the guard `Psi_U'` of #506
  milestone 3 be refined operationally in the clean word-RAM cost model,
  and what part of E43 does this packet close?
- **Result.** The `gateSmall` conjunct is a fixed program with an exact
  `Runs` of cost `10 * clog 2 L + 53` (at most `103` for `L <= 17`) and the
  `UMsmall` conjunct is q12's `(UM)` machine at exponent `u-3` with an
  exact `Runs` of cost `519`; both output bits are the `(S)` conjuncts.
  `smallLinOK`, the `(S)` assembly and the whole-guard assembly are not
  done, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  the module and for `AssemblyP1`; registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`), plus a structural and
  arithmetic check of the parsed programs, statements and costs in the
  verifier.  Independently reviewed in
  [lean-506-guard-q21-review-506.md](lean-506-guard-q21-review-506.md)
  (PASS with repairs R1-R3, no Lean statement changed).
- **Assumptions.** Exactly `epsilon = 1/20` (the stages are combinatorial
  and do not use the noise rate); `n >= 1`, `2 <= L`; word width `w`;
  for `umSmallStage_runs`, `u >= 6` and `VumFits n L u r g`; the letter
  tables `CntMem`/`AccMem` are prepared inputs of the `(UM)` stage, as in
  q12.  The `(S)` branch instantiates `u` at `u+34`, so `u >= 34 >= 6`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM11.lean`; the eleven
  `#print axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q21.py](verify_506_guard_q21.py);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) `set_option ... in` must precede the docstring
  of a theorem, not follow it. (2) `regVal_carry` expects its input fact at
  the *same* prefix index `j` it is given; passing a fact established at a
  later prefix left the register metavariable unsolved and made the
  `decide` side condition diverge.  (3) Composing `Runs` requires the state
  of the second derivation to be definitionally the output of the first;
  applying `gateFinish_runs` at the pre-prep state timed out instead of
  failing, so the prep must be a `Runs` of its own. (4) `rw` cannot rewrite
  a `if`-condition inside the dependent `Decidable` instance of the `if`;
  `finish_small_value` is proved by an `↔` between the conditions.
- **Recommended next packet.** `smallLinOK`: the per-support-word exact
  rational statistic over the reads, then the `(S)` assembly and the
  short-circuit assembly of `psiOK`.
- **Branch and commit.** `research/506-s50-leanq21-20261217`, based on
  `origin/research/506-s50-leanq20-20261217` (`790017ce`) with
  `origin/optimal-noisy` merged.  Lean commits: `f5ed5711` (the
  `gateSmall` stage) and `09e92eaa` (the `UMsmall` stage).

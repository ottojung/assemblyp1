# Operational word-RAM refinement of the `(S)` linear test `smallLinOK`, part 3: the window multiplicity and the absolute numerator (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM14.lean`, the multiplicity `countSmall` and the
absolute numerator `d` refined operationally and composed with the q23
`fhatInt` stage**.  Independently reviewed in
[lean-506-guard-q24-review-506.md](lean-506-guard-q24-review-506.md): PASS
with repairs R1-R2 (documentation and verifier; no Lean statement
changes), E43 stays OPEN.
Session 50, 2026-12-17/18, branch `research/506-s50-leanq24-20261217`,
based on `origin/research/506-s50-leanq23-20261217` (tip `74e50ee6`) with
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
`lagCount` word), [lean-506-guard-q20-506.md](lean-506-guard-q20-506.md)
(the `(BND)` coordinate driver), [lean-506-guard-q21-506.md](lean-506-guard-q21-506.md)
(the `(S)` gate `gateSmall` and the letter-mean test `UMsmall`),
[lean-506-guard-q22-506.md](lean-506-guard-q22-506.md) (the comparison,
`B_w` and the threshold words of `smallLinOK`) and
[lean-506-guard-q23-506.md](lean-506-guard-q23-506.md) (the per-read window
products and the accumulation of `fhatInt`), with the q22 review
[lean-506-guard-q22-review-506.md](lean-506-guard-q22-review-506.md).
The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`); the
exact decision `smallOK` and the `Frac` test are those of
`AssemblyP1/Noisy5BLGuardExact.lean`, the word fits those of
`AssemblyP1/Noisy5BLGuardCost.lean` (`smallFit`, `pow59_le_pw`), and the
flat input regions are `AssemblyP1.Noisy5BLGuardRAM.ReadsFlat` and
`AssemblyP1.Noisy5BLGuardRAM9.GenomeFlat`.

Companion finite verifier:
[verify_506_guard_q24.py](verify_506_guard_q24.py) (standard library only;
exact integer arithmetic; no randomness; it parses the Lean programs, code
trees, costs and the full declarations of the registered endpoints and
rejects a mutation suite).

## 0. Result

`psiOK`'s `(S)` branch is `SconjSmall`, the conjunction of `gateSmall`,
`UMsmall` and the linear test `smallLinOK` over `suppSmall`.  The q23
module refined `fhatInt`; this packet refines the two remaining inputs of
the per-word comparison `smallOK` that q22 consumes: the multiplicity `c`
and the absolute numerator `d = |L fhatInt - c n B2|`.

| Packet item | State in this note |
|---|---|
| (1) The multiplicity `countSmall` (cyclic window count, `O(L^2)` under `L <= 17`) and the absolute numerator `d`, each by a `Runs` derivation with explicit cost and every intermediate word below `2^w`, composed with the q23 `fhatInt` stage | **DONE for `countSmall` and `d`.** `cntStage_runs`: `Runs cntCode` of cost `24 L^2 + 4 L + 9` leaving `rC = countSmall g (nodeWindow g p)` and preserving the two accumulators. `dStage_runs`: the eight-instruction `dCode` in `17` steps leaves `d = |L P - (L N + c n B2)|` from `P, N` with `(P : Z) - N = fhatInt`. `fhatCntDStage_runs` composes the counting, the q23 `fhatInt` and the numerator stages into one `Runs` of cost `24 L^2 + 4 L + 9 + (n (56 L + 22) + 11) + 17 + 2` ending with `rC = countSmall` and `rdD = linD`. |
| (2) `smallLinOK` over `suppSmall`: loop over the support words, compose with `linCmp_runs`, one `Runs` with output bit equal to the `smallLinOK` conjunct | **NOT DONE**. The support enumeration, the per-word loop and the bit are not built. |
| (3) Short-circuit assembly of `gateSmall`, `UMsmall` and `smallLinOK` into one `Runs` for `SconjSmall` | **NOT DONE**. |
| (4) Short-circuit assembly of every refined stage into one `Runs` for the whole guard with an explicit `O(nL)` cost bound | **NOT DONE**. |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`): `cmpMatch_eq_iff`,
`countStarts_eq_countSmall`, `cntBody_runs`, `cntLoop_runs`,
`cntOuterBody_runs`, `cntOuter_runs`, `cntStage_runs`, `natAbs_nat_sub`,
`dStage_runs`, `fhatStage_bounds_runs`, `cntCode_preserves`,
`fhatCode_preserves`, `fhatCntDStage_runs`.

## 1. The stages

### 1.1 The window comparison and the start count

For a candidate `g : DNARead L` the multiplicity of the `(L-1)`-window at
start `p` is the number of starts `s : Fin L` whose cyclic window equals
it (`OrientedRigidity.nodeCount`).  The machine compares the two windows
letter by letter:

* `cmpMatch hL g s p k` is the number of matching letters among the first
  `k` comparisons `(g ((s+j) % L), g ((p+j) % L))`, `j < k`; it is
  recursive in `k` and bounded by `k` (`cmpMatch_le`);
* `cmpMatch_eq_iff`: `cmpMatch ... k = k` exactly when the first `k`
  letters agree; `cmpMatch_full_eq_iff` at `k = L-1` says the full
  comparison agrees with equality of the two cyclic windows
  (`nodeWindow_val` writes the cyclic letter as `g ⟨(p+j) % L, _⟩`);
* `startInd hL g p s` is the indicator of that window equality and
  `countStarts hL g p s = sum_{i < s} startInd i`; `countStarts_le`;
* `countStarts_eq_countSmall`: `countStarts hL g p L` is
  `countSmall hL g (nodeWindow g ⟨p, hp⟩)` (a reindexing of
  `Finset.card_filter` by `Fin.sum_univ_eq_sum_range`).

### 1.2 Registers

`Reg = Fin 32`, pairwise distinct inside each block:
read length `rL = 1`, one `rOne = 2`, two `rTwo = 31`, genome base
`rGb = 25`, window start `rP = 19`, compared start `rS = 27`, starts
remaining `rI = 5`, cyclic indices `rQ1 = 20`, `rQ2 = 28`, comparisons
remaining `rJ = 21`, match count `rM = 14`, indicator `rT = 12`, address
`rAdr = 18`, loaded letters `rA = 10`, `rB = 11`, the count `rC = 29`,
scratch `rT2 = 30`; the numerator adds `rB2 = 23` (the prepared
`2 * 56^(L-1)`), its output `rdD = 30`, `rdE = 27`, `rdX = 28`, `rdY = 26`,
and reuses `rAccP = 6`, `rAccN = 7`, `rN = 0`, `rL = 1`, `rC`, `rP` of the
`fhatInt` stage.

### 1.3 The inner loop

`cntBody` (11 instructions) loads the two cyclic letters from the flat
genome region, compares them, adds the indicator to the match count and
advances the two cyclic indices modulo `L` and the counter.
`CntJInv` carries `k`, the two cyclic indices `(s+k) % L`, `(p+k) % L`,
`(L-1)-k` comparisons remaining, the match count `cmpMatch ... k`, and the
static facts (`rL`, `rOne`, `rTwo`, `rGb`, the genome region, `rP`).
`cntBody_runs`: one comparison costs `23` and re-establishes the invariant
at `k+1` (every intermediate word is checked against `2^width`: addresses
`gb + ... ≤ 2^width` from `gb + L ≤ 2^width`, and the match count `≤ L-1`
from `cmpMatch_le`).  `cntLoop = .loop rJ (block cntBody)` and
`cntLoop_runs`: from `k <= L-1` it runs in `24 (L-1-k) + 1` steps and
reaches `k = L-1`.

### 1.4 The outer loop

`cntSetup` (5 instructions) sets `rQ1 = s`, `rQ2 = p`, `rM = 0`,
`rJ = L`, `rJ = rJ - 1` (`cntSetup_spec`); `cntTail` (6) tests
`m = L-1` against `rT2 = L-1`, adds the indicator to `rC`, advances `rS`
and decrements `rI` (`cntTail_spec`).  `CntInv` says `i` starts remain,
`s = L - i`, `rC = countStarts ... s`, `rP = p` and the static facts hold.
`cntOuterBody_runs`: one start costs `24 L + 3` and re-establishes `CntInv`
at `s+1`, `i-1` (`hstart`: the indicator of `m = L-1` is `startInd`).
`cntOuter_runs`: the loop costs `i (24 L + 4) + 1` and reaches `i = 0`.
`cntInit` (3 instructions) sets `rS = 0`, `rI = L`, `rC = 0`
(`cntInit_spec`); `cntCode = init; loop` and `cntStage_runs`: cost
`24 L^2 + 4 L + 9`, `rC = countSmall g (nodeWindow g p)`, and the
accumulators and the static facts are untouched.

### 1.5 The absolute numerator

`dCode` (8 instructions) forms `rdD = P L`, `rdE = N L + c n B2`,
`rdX = P L - rdE`, `rdY = rdE - P L`, `rdD = rdX + rdY`.  The integer
identity `natAbs_nat_sub`: `((a : Z) - (b : Z)).natAbs = (a - b) + (b - a)`
turns the sum of the two truncated differences into an absolute value.
The word fits are separate lemmas: `mul_L_lt_width` (`P L < 2^width` from
`P ≤ n (2 * 59^(L-1))`), `eTerm_lt_width` (`N L + c n B2 < 2^width` from
the same bound, `c ≤ L` and `B2 = 2 * 56^(L-1)`) and `absDiff_lt_width`.
`dStage_runs`: from `P, N` with `(P : Z) - N = fhatInt` the block runs in
`17` steps and leaves
`d = |L P - (L N + c n B2)|` as a `natAbs`.

### 1.6 The composition

`fhatStage_bounds_runs` repeats the end of the q23 `fhatInt` stage but
exposes both accumulator bounds `≤ n (2 * 59^(L-1))` (`posLSum_le`,
`negLSum_le`).  `cntCode_preserves` and `fhatCode_preserves` give the
register preservation the composition needs.  `fhatCntDStage_runs`: from
the flat regions, the window start, the gate and `L ≤ 17`, the program
`cntCode; fhatCode; dCode` runs in
`24 L^2 + 4 L + 9 + (n (56 L + 22) + 11) + 17 + 2` steps and ends with
`rC = countSmall` and `rdD = linD` (`diffSmall.num.natAbs`).

## 2. Runtime

What is refined operationally, with exact `Runs` derivations:

| Piece | Cost |
|---|---|
| `cntBody` (11) | `23 = 2*11 + 1` per comparison |
| `cntLoop` from `k` | `24 (L-1-k) + 1` |
| `cntSetup` (5) | `11 = 2*5 + 1` |
| `cntTail` (6) | `13 = 2*6 + 1` |
| `cntOuterBody` | `24 L + 3` |
| outer loop from `i` | `i (24 L + 4) + 1` |
| `cntInit` (3) | `7 = 2*3 + 1` |
| `cntCode` | `24 L^2 + 4 L + 9` |
| `dCode` (8) | `17 = 2*8 + 1` |
| composed `cntCode; fhatCode; dCode` | `24 L^2 + 4 L + 9 + (n (56 L + 22) + 11) + 19` |

Under `L <= 17` the counting stage is a constant (`24 * 17^2 + 4 * 17 + 9
= 7013`), and the composed cost is at most `78 n L + 7013 + 11 + 17 + 2 =
78 n L + 7043`: linear in `n L` with an explicit constant, plus the
address bound.  What is **not** proved: the support enumeration, the
per-word loop, the `smallLinOK` bit, the `(S)` conjunction of the three
bits and the short-circuit assembly of `psiOK`.

Inputs still prepared rather than computed in this module: `B2 = 2 *
56^(L-1)` (a register input; the program never builds it), the support
`suppSmall` and its enumeration, the threshold numerator `t` and the
denominator `L n B2` (computed by q22 from `c`, `u`, `B`), and the
comparison bit itself (`linCmp_runs` of q22 consumes `d`, `L n`, `t`,
`den`).

STATUS: <<E43 stays OPEN: this packet refines the window multiplicity countSmall (the cyclic start count, one Runs cntCode of cost 24 L^2 + 4 L + 9) and the absolute numerator d = |L fhatInt - c n B2| (the eight-instruction dCode in 17 steps, with the word fits under the gate and L <= 17), composed with the q23 fhatInt stage into one Runs of cost 24 L^2 + 4 L + 9 + (n (56 L + 22) + 11) + 19 leaving countSmall and linD, with B2 = 2 * 56^(L-1) a prepared register input; but the support enumeration, the smallLinOK bit, the (S) assembly and the short-circuit assembly of psiOK are not refined, so the whole-guard O(nL) runtime is not proved.>>

## 3. What the verifier checks

[verify_506_guard_q24.py](verify_506_guard_q24.py) parses the module and
checks with exact integer arithmetic:

* the register aliases of `Noisy5BLGuardRAM14`, resolving the aliases that
  point into `Noisy5BLGuardRAM13` through that module's parsed table (the
  complete alias table is pinned exactly, each resolves to an index below
  `32`, and the registers used together in one block are pairwise distinct);
* the exact opcode and operand sequence of `cntBody`, `cntSetup`,
  `cntTail`, `cntInit` and `dCode`, and the exact code trees `cntLoop`,
  `cntOuterBody` and `cntCode` (a small parser, not a substring search);
* the full declarations (binders and type) of the thirteen registered
  endpoints, compared verbatim after whitespace normalisation - not by
  substring - and the auxiliary declarations that carry the multiplicity
  semantics (`cmpMatch`, `startInd`, `countStarts`, the three invariants
  `CntIn`/`CntJInv`/`CntInv`, and their specification, length and
  word-fit lemmas);
* the `Runs` costs stated in the module against the parsed programs
  (`23`, `24 (L-1-k) + 1`, `11`, `13`, `24 L + 3`, `i (24 L + 4) + 1`,
  `7`, `24 L^2 + 4 L + 9`, `17`) and the composed total, for every
  `2 <= L <= 17`, `0 <= k < L`, `0 <= i <= L` and `1 <= n <= 64`;
* the integer identity `(a - b) + (b - a) = |a - b|` behind the numerator,
  exhaustively for small values;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` occurs in the module;
* the exact ordered list of `#print axioms
  AssemblyP1.Noisy5BLGuardRAM14.*` registrations in `AssemblyP1.lean`;
* a mutation suite (immediate, opcode, operand, dropped instruction, code
  tree, cost, bound, statement-level and registration mutations) is
  rejected.

It checks no proof term; those are checked by `lake build`.

## Ledger

- **Question.** Can the window multiplicity `countSmall` and the absolute
  numerator `d = |L fhatInt - c n B2|` - two inputs of the per-word linear
  test of the `(S)` branch of #506 milestone 3 - be refined operationally
  in the clean word-RAM cost model, composed with the q23 `fhatInt`
  stage, and what part of E43 does this packet close?
- **Result.** Yes for both: `cntStage_runs` (one `Runs cntCode` of cost
  `24 L^2 + 4 L + 9`, at most `7013` under `L <= 17`, leaving
  `countSmall`) and `dStage_runs` (17 steps, leaving `|L P - (L N + c n
  B2)|`), composed in `fhatCntDStage_runs` with the q23 stage into one
  `Runs` of cost `24 L^2 + 4 L + 9 + (n (56 L + 22) + 11) + 19` (at most
  `78 n L + 7043`), every intermediate word below `2^width` under the
  gate and `L <= 17`.  The support loop, the `smallLinOK` bit, the `(S)`
  assembly and the whole-guard assembly are not done, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  the module and for `AssemblyP1`; the thirteen registered endpoints
  report only `[propext, Classical.choice, Quot.sound]`), plus a
  structural, statement-level and arithmetic check of the parsed programs
  and declarations in the verifier.  Independently reviewed in
  [lean-506-guard-q24-review-506.md](lean-506-guard-q24-review-506.md):
  PASS with repairs R1-R2 (documentation and verifier).
- **Assumptions.** Exactly `epsilon = 1/20` (the stages are combinatorial
  and do not use the noise rate); `n >= 1`, `2 <= L <= 17` where the `(S)`
  branch applies; word width `width n L`; `gate L u n = true` where the
  fits are used; the read and genome regions are flat and the addresses
  fit (`rb + n L + L < 2^width`, `gb + L <= 2^width`); the window start
  `p < L`; `B2 = 2 * 56^(L-1)` is a prepared register input.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM14.lean`; the thirteen
  `#print axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q24.py](verify_506_guard_q24.py) (OK, 21832 checks,
  23 mutations rejected); [m2-gap-map-506.md](m2-gap-map-506.md) entry
  E43; `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) Giving `Pw n L ^ a < 2 ^ width n L` to
  `pw_pow_lt_width` without explicit `n`, `L`, `a` can spend the whole
  heartbeat budget unifying `2 ^ W n L` with the goal; pass the arguments
  explicitly.  (2) A `calc ... ≤ Pw n L ^ 5 + Pw n L ^ 5` whose first
  step actually proves `≤ Pw n L ^ 6` sends Lean into a definitional
  comparison of `Pw ^ 5` and `Pw ^ 6`; prove each summand at the level of
  the final power instead.  (3) `Nat.le_mul_of_pos_right` bounds
  `a ≤ a * b`, not `a * b` by a larger sum; pick the right monotonicity
  lemma.  (4) `bin_add_val` with explicit `x y` fixes the summands twice
  (once from the expected type, once from the hypothesis); leave them
  implicit so the expected type drives them.  (5) `rw` cannot see through
  the `regVal` abbreviation; use `congrArg Fin.val` on `run_frame` and
  transpose.  (6) `decide` cannot prove `r ∉ [...]` for a variable `r`;
  prove the subset of the list first (`List.mem_append_left`) and let
  `winStage_preserves` do the rest.  (7) Reusing one destructuring of a
  long `not_or` chain across blocks of different lengths silently shifts
  the hypotheses; derive each block's list separately or avoid the
  destructuring.  (8) `congr 1` on `(a * n).natAbs = (b * n).natAbs`
  splits into a disjunction with `n = 0`; prove the equality of the two
  arguments first and rewrite.
- **Recommended next packet.** The support enumeration (`suppSmall` as a
  stored list of distinct windows with a membership test) and the
  per-word loop wrapping `linCmp_runs` into the `smallLinOK` bit, then the
  `(S)` short-circuit assembly.
- **Branch and commit.** `research/506-s50-leanq24-20261217`, based on
  `origin/research/506-s50-leanq23-20261217` (`74e50ee6`) with
  `origin/optimal-noisy` (`ad4efd6b`) merged.  Lean commits: `c258ccc5`
  (the window comparison and the start count), `ad3591d1` (the counting
  stage), `66fbb25e` (the numerator stage), `9fead801` (the composition),
  `1c064a16` (registrations, this note, the verifier and the E43 entry),
  and the merge `e6f36ecf`; the ledger update follows.  The tip is pushed
  as `origin/research/506-s50-leanq24-20261217`.

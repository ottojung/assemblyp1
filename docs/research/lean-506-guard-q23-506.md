# Operational word-RAM refinement of the `(S)` linear test `smallLinOK`, part 2: the per-read window products and the accumulation of `fhatInt` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM13.lean`, the per-read window products of
`mInt` and their accumulation into `fhatInt` refined operationally**.  Independently
reviewed in [lean-506-guard-q23-review-506.md](lean-506-guard-q23-review-506.md):
PASS with repairs R1-R3 (documentation and verifier; no Lean statement
changes), E43 stays OPEN.  Session 50, 2026-12-17,
branch `research/506-s50-leanq23-20261217`, based on
`origin/research/506-s50-leanq22-20261217` (tip `c093acc2`) with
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
(the `(S)` gate `gateSmall` and the letter-mean test `UMsmall`) and
[lean-506-guard-q22-506.md](lean-506-guard-q22-506.md) (the comparison,
`B_w` and the threshold words of `smallLinOK`), with the q22 review
[lean-506-guard-q22-review-506.md](lean-506-guard-q22-review-506.md),
which names the per-read accumulation of `fhatInt` as the next missing
piece.  The clean operational model is that of
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`); the
exact decision `smallOK` and the `Frac` test are those of
`AssemblyP1/Noisy5BLGuardExact.lean`, the word fits those of
`AssemblyP1/Noisy5BLGuardCost.lean` (`smallFit`, `pow59_le_pw`), and the
flat input regions are `AssemblyP1.Noisy5BLGuardRAM.ReadsFlat` and
`AssemblyP1.Noisy5BLGuardRAM9.GenomeFlat`.

Companion finite verifier:
[verify_506_guard_q23.py](verify_506_guard_q23.py) (standard library only;
exact integer arithmetic; no randomness; it parses the Lean programs, code
trees, costs and the full declarations of the registered endpoints and
rejects a mutation suite).

## 0. Result

`psiOK`'s `(S)` branch is `SconjSmall`, the conjunction of three
conjuncts: `gateSmall`, `UMsmall`, and the linear test `smallLinOK` over
`suppSmall`.  The q22 module refined the per-support-word comparison of the
third; this packet refines the statistic it compares, the integer
`fhatInt` accumulated over the reads.

| Packet item | State in this note |
|---|---|
| (1) The inputs q22 left prepared, computed by `Runs` derivations with explicit cost and every intermediate word below `2^w`: the per-read sliding `(L-1)`-window product of `mInt` (match counts, `59^m`, the signed split `P`, `N`) accumulated over all reads into `fhatInt`; the multiplicity `countSmall`; the absolute numerator `d`; cost `O(nL)` with an explicit constant | **PARTIAL**. `fhatInt` is **DONE**: `fhatStage_runs` is one `Runs fhatCode` of cost `n (56 L + 22) + 11` from the flat read and genome regions and the window start `p`, leaving `(regVal t rAccP : Z) - regVal t rAccN = fhatInt w r hL` (`fhatStage_cost_le`: at most `78 n L + 11`). The stages are `winStage_runs` (one window, `28 L + 7`), `readBody_runs` (one read, `56 L + 21`) and `readLoop_runs` (`i (56 L + 22) + 1`). **`countSmall` and `d` are NOT refined** and remain prepared inputs. |
| (2) `smallLinOK` over `suppSmall`: loop over the support words, compose with `linCmp_runs`, one `Runs` with output bit equal to the `smallLinOK` conjunct | **NOT DONE**. No support enumeration and no `smallLinOK` bit. |
| (3) Short-circuit assembly of `gateSmall`, `UMsmall` and `smallLinOK` into one `Runs` for `SconjSmall` | **NOT DONE**. |
| (4) Short-circuit assembly of every refined stage into one `Runs` for the whole guard with an explicit `O(nL)` cost bound | **NOT DONE**. |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`): `pairsPow_eq_pow_match`,
`zInt_eq_pos_sub_neg`, `winBody_runs`, `winLoop_runs`, `winSetup_spec`,
`winSplit_runs`, `winStage_runs`, `readBody_runs`, `readLoop_runs`,
`fhatLSum_eq`, `fhatLSum_ofFn`, `fhatStage_runs`, `fhatStage_cost_le`.

## 1. The stages

### 1.1 The pair layer

For a window `x` of a read `Y` the comparisons are the list
`winPairs w Y hL x = [(Y (x+j), w j)]_{j < L-1}` (read letter first, the
orientation the machine compares).  On such a list:

* `pairsMatch` counts the matching pairs and `pairsPow` is the product of
  `59` over matches and `1` otherwise; `pairsPow_eq_pow_match` proves
  `pairsPow = 59 ^ pairsMatch`;
* `pairsProd` is the signed product (`59`/`-1`), and
  `pairsProd_eq_signed` proves
  `pairsProd = 59^m (-1)^(length-m)` from `pairsMatch_le_length`;
* `zInt_eq_pairsProd`: `zInt w Y hL x` is that signed product;
* `zInt_eq_pos_sub_neg`: with `zPos L m = if (L-1-m) % 2 = 0 then 59^m else 0`
  and `zNeg` its complement, `zInt = zPos - zNeg` (via
  `neg_one_pow_mod_two`, a parity form of `(-1)^k`).

### 1.2 The word fits

`FhFits n L` bundles the fits used by every stage: `35 <= W n L`,
`L < 2^width`, `1 < 2^width`, `4 <= 2^width`, `59^(L-1) < 2^width`,
`59 < 2^width`, `59^L < 2^width` and `n (2 * 59^(L-1)) + 2 * 59^(L-1) < 2^width`.
`fhFits_of_gate` derives all of them from `gate L u n = true`, `2 <= L`,
`3 <= u` and `L <= 17`: the powers are bounded by `pow59_le_pw` and
`pw_pow_lt_width`, the accumulator by `n <= Pw`, `2 * 59^(L-1) <= Pw^3` and
`Pw^5 < 2^width`.  No definition of `Pw = 2^W` is unfolded.

### 1.3 The window loop

Registers (`Reg = Fin 32`, pairwise distinct inside each block):
`rN = 0`, `rL = 1`, `rOne = 2`, `rZero = 3`, `rPtr = 4`, `rI = 5`,
`rAccP = 6`, `rAccN = 7`, `rK = 8`, `rPar = 9`, `rA = 10`, `rB = 11`,
`rT = 12`, `rTmp2 = 13`, `rM = 14`, `rF = 15`, `rFp = 16`, `rXo = 17`,
`rAdr = 18`, `rP = 19`, `rQ = 20`, `rJ = 21`, `rOff = 22`, `rRb = 24`,
`rGb = 25`, `rC58 = 26`, `rTwo = 31`.

`WinIn` carries the static input facts (`rL`, `rOne`, `rTwo`, `rC58`,
`rGb`, the flat reads and the flat genome); `WinInv` the dynamic ones
(`k`, `p`, `x`, the read pointer, the offset, the cyclic index
`(p+k) % L`, the comparisons remaining `(L-1)-k`, the match count and the
power, each truncated to the first `k` pairs).  The thirteen-instruction
`winBody` loads the two letters, updates the match count, forms the factor
`58 t + 1` (= `59` on a match, `1` otherwise), multiplies, advances the
cyclic index `(q+1) % L` and the offset, and decrements the counter.
`winBody_runs`: one comparison costs `27` and re-establishes the invariant
with the next pair; `winBody_WinIn`: the static facts survive.

`winLoop = .loop rJ (block winBody)`; `winLoop_runs` proves by induction on
the remaining comparisons that from `k <= L-1` it runs in `28 (L-1-k) + 1`
steps and reaches `k = L-1`.

### 1.4 The window stage and the read loop

`winSetup xo` (7 instructions) sets `rXo = xo`, `rM = 0`, `rFp = 1`,
`rOff = xo`, `rQ = p`, `rJ = L`; `winSetup_spec` proves the register
effects (and `winSetup_preserves` the untouched registers).
`winSplit` (8 instructions) computes `k = (L-1) - m`, its parity,
`f * (1-par)` and `f * par`, and adds them to `rAccP` and `rAccN`;
`winSplit_runs` proves those additions are `zPos L m` and `zNeg L m`
(`pos_neg_words`), cost `17`.  `winStage xo = setup; loop; split` and
`winStage_runs` gives one window of one read at cost `28 L + 7`, adding
`zPos`/`zNeg` of the window's match count to the two accumulators;
`winStage_preserves`/`winStage_WinIn` keep the static facts.

`readBody = winStage 0; winStage 1; tail` with the two-instruction tail
`rPtr += rL`, `rI -= 1`.  `RdInv` says `i` reads remain, the pointer is
past the first `n-i`, the accumulators hold `posLSum`/`negLSum` of the
processed prefix (list sums of the per-read parts), `rP = p` and the
static facts hold.  `readBody_runs`: one read costs `56 L + 21` and
preserves `RdInv` at `i-1`; `readLoop_runs`: the loop costs
`i (56 L + 22) + 1` and reaches `i = 0`.

### 1.5 The `fhatInt` stage

`initBlock` (4 instructions) sets `rI = rN`, `rPtr = rRb`, `rAccP = 0`,
`rAccN = 0`; `fhatCode = initBlock; loop`.  `fhatStage_runs` starts from
the flat regions (`ReadsFlat st rb r`, `GenomeFlat st gb g`), the window
start `p < L`, the fits and the base facts `rN = n`, `rRb = rb`, and
concludes

`exists t K, Runs fhatCode st t K ∧ K = n * (56 * L + 22) + 11 ∧ (regVal t rAccP : Z) - regVal t rAccN = fhatInt w r hL`,

using `fhatLSum_eq` (`fhatLSum = posLSum - negLSum`), `fhatLSum_ofFn`
and the definition of `fhatInt`.  The program is fixed independently of
`n`, `L`, the reads and the genome; it uses `imm`, `mov`, `bin` and
`load` only, never `store` or `readBit`, so every input region is
read-only.

## 2. Runtime

What is refined operationally, with exact `Runs` derivations:

| Piece | Cost |
|---|---|
| `winBody` (13) | `27 = 2*13 + 1` per comparison |
| `winLoop` from `k` | `28 (L-1-k) + 1` |
| `winSetup` (7) | `15 = 2*7 + 1` |
| `winSplit` (8) | `17 = 2*8 + 1` |
| `winStage` (one window) | `28 L + 7` |
| `readBody` (one read) | `56 L + 21` |
| `readLoop` from `i` | `i (56 L + 22) + 1` |
| `initBlock` (4) | `9 = 2*4 + 1` |
| `fhatCode` | `n (56 L + 22) + 11` |
| `fhatCode`, bound | at most `78 n L + 11` (`fhatStage_cost_le`) |

Every `L`-dependent factor is a constant on the `(S)` branch (`L <= 17`),
and the total is linear in `n L` with the explicit constant `78` plus the
address bound.  What is **not** proved: the multiplicity `countSmall`, the
absolute numerator `d`, the constant `B2 = 2 * 56^(L-1)`, the support
enumeration, the `smallLinOK` bit, the `(S)` conjunction of the three bits
and the short-circuit assembly of `psiOK`.

Inputs prepared rather than computed in this module: the flat read region
(`n` reads of length `L` at base `rb`) and the flat genome region (`L`
letters at base `gb`); the register constants `L`, `1`, `2` and `58`; the
bases `rb` and `gb`; the number of reads `n`; the window start `p < L` and
the candidate window `wv = nodeWindow g p`.  The word fits `FhFits n L` are
not assumed where the gate is available: `fhFits_of_gate` derives them from
`gate L u n = true`, `2 <= L`, `3 <= u` and `L <= 17`.  Still prepared
downstream: the multiplicity `c = countSmall hL g w`, the word
`B2 = 2 * 56^(L-1)`, the absolute numerator `d`, and the support
`suppSmall` (the stage is for one window start `p`; the loop over the
support is not built).

STATUS: <<E43 stays OPEN: this packet refines the per-read window products of mInt operationally - the match count and the power 59^m of each of the two linear (L-1)-windows of a read, split by parity into the positive and negative accumulators and summed over all reads - as one Runs fhatCode of cost n (56 L + 22) + 11 (at most 78 n L + 11), leaving (rAccP : Z) - rAccN = fhatInt w r hL with every intermediate word proved below 2^width under the gate and L <= 17; the stage takes as prepared inputs the flat read and genome regions, the register constants L, 1, 2, 58, the bases rb and gb, n, the window start p and the candidate window wv; but the multiplicity countSmall, the absolute numerator d, the support enumeration, the smallLinOK bit, the (S) assembly and the short-circuit assembly of psiOK are not refined, so the whole-guard O(nL) runtime is not proved.>>

## 3. What the verifier checks

[verify_506_guard_q23.py](verify_506_guard_q23.py) parses the module and
checks with exact integer arithmetic:

* the register aliases of `Noisy5BLGuardRAM13` (each resolves to an index
  below `32`, and the registers used together in one block are pairwise
  distinct);
* the exact opcode and operand sequence of `winBody`, `winSetup`,
  `winSplit`, `readTail` and `initBlock`, and the exact code trees
  `winLoop`, `winStage0`, `winStage1`, `readBody` and `fhatCode` (a small
  parser, not a substring search);
* the full declarations (binders and type) of the registered endpoints
  and of eleven pinned auxiliary declarations (`winPairs_length`,
  `pairsProd_eq_signed`, `pairsMatch_winPairs`, `zInt_eq_pairsProd`,
  `nodeWindow_apply`, `pos_neg_words`, `tInt_eq_readPos_sub` and the four
  block length lemmas), compared verbatim after whitespace normalisation -
  not by substring;
* the `Runs` costs stated in the module against the parsed programs
  (`27`, `28 (L-1-k) + 1`, `15`, `17`, `28 L + 7`, `56 L + 21`,
  `i (56 L + 22) + 1`, `9`, `n (56 L + 22) + 11`), and the constant
  `56 L + 22 <= 78 L` for `2 <= L` behind `fhatStage_cost_le`;
* the pure arithmetic of `pairsPow`/`pairsProd`/`zPos`/`zNeg` on small
  lists, exhaustively;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` occurs in the module;
* the exact ordered list of `#print axioms AssemblyP1.Noisy5BLGuardRAM13.*`
  registrations in `AssemblyP1.lean`;
* a mutation suite of nineteen mutations (immediate, opcode, operand,
  dropped instruction, code tree, cost, bound, statement-level, registration
  and auxiliary-statement mutations) is rejected.

It checks no proof term; those are checked by `lake build`.

## Ledger

- **Question.** Can the per-read window products and the accumulation of
  `fhatInt` - the `O(nL)` work of the `(S)` linear test of #506 milestone 3
  - be refined operationally in the clean word-RAM cost model, and what
  part of E43 does this packet close?
- **Result.** Yes for `fhatInt`: one fixed program reads the flat read and
  genome regions, computes both linear `(L-1)`-window products of every
  read with match counts and `59^m`, splits them by parity into two
  accumulators, and runs in `n (56 L + 22) + 11` steps (at most
  `78 n L + 11`) with `(rAccP : Z) - rAccN = fhatInt`, every intermediate
  word below `2^width` under the gate and `L <= 17`.  The multiplicity
  `countSmall`, the numerator `d`, the support loop, the `smallLinOK` bit,
  the `(S)` assembly and the whole-guard assembly are not done, so E43
  stays OPEN.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  the module and for `AssemblyP1`; the thirteen registered endpoints report
  only `[propext, Classical.choice, Quot.sound]`), plus a structural,
  statement-level and arithmetic check of the parsed programs and
  declarations in the verifier.  Independently reviewed in
  [lean-506-guard-q23-review-506.md](lean-506-guard-q23-review-506.md):
  PASS with repairs R1-R3 (documentation and verifier).
- **Assumptions.** Exactly `epsilon = 1/20` (the stages are combinatorial
  and do not use the noise rate); `n >= 1`, `2 <= L <= 17` where the `(S)`
  branch applies; word width `width n L`; `gate L u n = true` where the
  fits are used; the read and genome regions are flat and the addresses fit
  (`rb + n L + L < 2^width`, `gb + L <= 2^width`); the window start
  `p < L`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM13.lean`; the thirteen
  `#print axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q23.py](verify_506_guard_q23.py);
  [verify_506_guard_q23_review_instance.lean](verify_506_guard_q23_review_instance.lean);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) `omega` on a goal that still contains
   `2 ^ width n L` can spend its whole budget normalising the exponent
  (`width` unfolds to `16 * W` and `W` to `Nat.log` of the input size):
   prove `L < 2^width` and friends as separate facts and use
  `lt_of_le_of_lt`/`lt_of_lt_of_le` instead of asking `omega` to combine
  them with `2^width` in the goal.  (2) `Nat.pow_le_pow_right` does not
   unify when the goal's left side is a numeral (`4`) rather than a
   syntactic power; `show 2^2 <= ...` first.  (3) A `calc` whose last
   relation is `<=` cannot prove a `<` goal: `Lean` tries to fill the gap
   with `X < X`.  Keep the final hypothesis strict.  (4) `rw` on an
   `if`-condition inside its `Decidable` instance fails; prove an `Iff`
   and rewrite with `if_congr`.  (5) Elaborating `encode w 0` for symbolic
   `w` can exceed the recursion depth (the `Nat.mod` equation tries to
  unfold the exponent); avoid re-introducing the literal and reuse the
   one already in the program.  (6) In `Nat`, `ring` does not handle
   truncated subtraction; use `omega` for associativity rewrites involving
   `n - i`.
- **Recommended next packet.** The multiplicity `countSmall` (the cyclic
   window count of the candidate, `O(L^2)` under `L <= 17`) and the
   absolute numerator `d = |L fhatInt - c n B2|`, then the support loop
  wrapping `linCmp_runs` into the `smallLinOK` bit and the `(S)`
  short-circuit assembly.
- **Branch and commit.** `research/506-s50-leanq23-20261217`, based on
  `origin/research/506-s50-leanq22-20261217` (`c093acc2`) with
  `origin/optimal-noisy` (`d3c0f038`) merged.  Lean commits: `6d47bb80`
  (the pair layer), `f3b0f294` (the window body), `51ad1d23` (the loop,
  setup and split), `ef8e1d1a` (the window stage), `386546d8` (the read loop
  body), `58646371` (the read loop and the `fhatInt` stage), the merge
  `6e61185d`, and `ba00b22b` (registrations, this note, the verifier and
  the E43 entry).  The tip is pushed as
  `origin/research/506-s50-leanq23-20261217`.

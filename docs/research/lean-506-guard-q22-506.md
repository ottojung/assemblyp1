# Operational word-RAM refinement of the `(S)` linear test, part 1: the comparison, `B_w` and the threshold words (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **research note plus kernel-checked Lean module
`AssemblyP1/Noisy5BLGuardRAM12.lean`, the comparison, the
multiplicity-dependent constant `B_w` and the threshold words of
`smallLinOK` refined operationally**.  Independently reviewed in
[lean-506-guard-q22-review-506.md](lean-506-guard-q22-review-506.md):
PASS with repairs R1-R4 (documentation, verifier and one comment-only
Lean docstring; no Lean statement changes), E43 stays OPEN.  Session 50,
2026-12-17, branch
`research/506-s50-leanq22-20261217`, based on
`origin/research/506-s50-leanq21-20261217` (tip `a8de7fed`) with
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
(the `(BND)` coordinate driver) and
[lean-506-guard-q21-506.md](lean-506-guard-q21-506.md) (the `(S)` gate
`gateSmall` and the letter-mean test `UMsmall`).  The clean operational
model is that of `AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`,
`Instr`, `Bin`); the exact decision `smallOK` and the `Frac` test are those
of `AssemblyP1/Noisy5BLGuardExact.lean`, the word fits those of
`AssemblyP1/Noisy5BLGuardCost.lean` (`smallFit`), and the reused
seven-instruction comparison block is
`AssemblyP1.Noisy5BLGuardRAM7.bndCmp`.

Companion finite verifier:
[verify_506_guard_q22.py](verify_506_guard_q22.py) (standard library only;
exact integer arithmetic; no randomness; it parses the Lean programs and
pins the full declarations of the registered endpoints instead of
restating them).

## 0. Result

`psiOK`'s `(S)` branch is `SconjSmall`, the conjunction of three
conjuncts: `gateSmall`, `UMsmall`, and the linear test `smallLinOK` over
`suppSmall`.  This packet works on the third, the linear test

`|fhat_w - F_w| <= tau_w` for every `w in supp_{L-1}(g)`,

with `fhat_w` the average over the reads of the inverse-channel product
`T_w` and `tau_w^2 = 10^5 (F_w + 1/L) (u + B_w) / n`.

| Packet item | State in this note |
|---|---|
| (1) `smallLinOK` over `suppSmall`: the per-support-word exact rational statistic compared against `tauLin`, as a `Runs` derivation with explicit cost and the `smallLinOK` bit | **PARTIAL**. `smallOK_eq_linPass`: the exact `Frac.absLeSqrt` decision of one support word is the natural comparison `d^2 (L n) <= t den^2` (`d = |num|`, `t = tauLinSq.num`, `den = diffSmall.den`). `linCmp_runs`: the reused comparison block executes that comparison at cost `15` with output bit the `smallOK` bit, from the four prepared words. `bsmallCode_runs`: `B_w = Nat.clog 2 ((2L+c-1)/c)` is computed from the multiplicity `c` at cost `10 * clog 2 ((2L+c-1)/c) + 19 <= 79` (`bsmallCode_cost_le`). `tauNumStage_runs`: `tauLinSq.num = 10^5 (c+1)(u+B)` is computed at cost `11` (`tauNum_fits` proves every intermediate word below `2^width`); `linDenPrep_spec` computes `diffSmall.den = L n (2 * 56^(L-1))` from `L`, `n` and the prepared `2 * 56^(L-1)`. **The per-read accumulation of `fhatInt` and the multiplicity `c` are NOT refined**, and `d` is prepared. |
| (2) Short-circuit assembly of every refined stage into one `Runs` for the whole guard with an explicit `O(nL)` bound | **NOT DONE**. There is no assembly theorem; `(S)` is incomplete and no single `Runs` for `psiOK` exists. |
| (3) The E43 theorem | Not applicable (item 2 is not done); the missing stages are named in Section 2. |
| E43 | **stays OPEN** (Section 2). |

New registered endpoints (each reports only axioms among
`[propext, Classical.choice, Quot.sound]`): `smallOK_eq_linPass`,
`linPass_bit`, `linCmp_runs`, `div_bsmall_le`, `Bsmall_eq_clog`,
`bsmallPrep_spec`, `bsmallCode_runs`, `bsmallCode_cost_le`,
`tauNumPrep_spec`, `linDenPrep_spec`, `tauNum_fits`, `tauNumStage_runs`.

## 1. The stages

### 1.1 The arithmetic bridge

`diffSmall` is the exact fraction of `fhat_w - F_w`,
`diffSmall.num = L * fhatInt - c * n * (2 * 56^(L-1))` with denominator
`den = L n (2 * 56^(L-1))`; `tauLinSq` is the exact fraction of
`tau_w^2`, `10^5 (c+1)(u+B)` over `L n`.  The `Frac.absLeSqrt` test is
`diffSmall.sqLe tauLinSq`, i.e.
`diffSmall.num^2 * tauLinSq.den <= tauLinSq.num * diffSmall.den^2`.
`smallOK_eq_linPass` rewrites `diffSmall.num^2` as `(d)^2` with
`d = num.natAbs`, `tauLinSq.den` as `L n`, `tauLinSq.num` as `t.natAbs`
(the numerator is nonnegative, `tauLinSq_num_nonneg`), and then applies
`Int.ofNat_le`.  This is exactly the form the word RAM executes, and
`linPass_bit` states the corresponding `0/1` word.

### 1.2 The comparison stage

`linCmp_runs` instantiates the q20 block
`AssemblyP1.Noisy5BLGuardRAM7.bndCmp` (seven instructions, cost `15`)
with `d`, `L n`, `t` and `den`.  The four word fits it needs are
`Noisy5BLGuardCost.smallFit` under the outer gate `gate L u n` and
`L <= 17`: `d^2 * (L n) < 2^width` and `t * den^2 < 2^width` directly,
and the two one-sided products by monotonicity.  The output bit is the
`smallOK` bit, by `smallOK_eq_linPass`.

### 1.3 The multiplicity constant `B_w`

`B_w = clog 2 (ceil(2L/c))` with `c = c_{L-1}(w;g) >= 1`.  The program
`bsmallPrep` (eight instructions) sets `2`, `1`, computes
`x = (2L+c-1)/c` by the bounded chain `2L`, `+c`, `-1`, `/c`, zeroes the
counter and enters the ceil-halving loop of
`AssemblyP1/Noisy5BLGuardRAM4.lean`.  `bsmallPrep_spec` proves the
register effects; `bsmallCode_runs` derives
`Runs bsmallCode s t K` with `regVal t rC = B_w` and
`K = 10 * clog 2 ((2L+c-1)/c) + 19`; `div_bsmall_le` gives
`(2L+c-1)/c <= 2L`, hence at most `6` halvings and `K <= 79` for
`L <= 17` (`bsmallCode_cost_le`).  `Bsmall_eq_clog` is the definitional
bridge to `AssemblyP1.Noisy5BLGuardQ7.Bsmall`.

### 1.4 The threshold words

`tauNumPrep` (five instructions) computes
`t = 10^5 (c+1)(u+B)` into the comparison block's `rT` at cost `11`;
`linDenPrep` (two instructions, cost `5`) computes
`den = L n B2` from `L`, `n` and the prepared word `B2 = 2 * 56^(L-1)`.
`tauNum_fits` proves all five intermediate words below `2^width` under
the gate: from `Pw^7 < 2^width` (`pw_pow_lt_width`) and `c+1 <= Pw^2`,
`u+B <= Pw^4` so the final product is at most `Pw^7`, and each
intermediate is smaller than `10^5` times it.

## 2. Runtime

What is refined operationally, with exact `Runs` derivations:

| Piece | Cost |
|---|---|
| `bsmallPrep` (8) | `17 = 2*8 + 1` |
| `clogLoop` on `x = (2L+c-1)/c` | `10 * clog 2 x + 1` (q14) |
| `bsmallCode` | `10 * clog 2 x + 19` (at most `79` for `L <= 17`) |
| `tauNumPrep` (5) | `11 = 2*5 + 1` |
| `linDenPrep` (2) | `5 = 2*2 + 1` (spec only: `linDenPrep_spec` is an `execBlock` statement, the `Runs` is immediate from `block_runs` but is not registered) |
| `bndCmp` (7, reused q20 block) | `15 = 2*7 + 1` |

On the `(S)` branch `L <= 17` every `L`-dependent factor here is a
constant (`clog 2 x <= 6`).  The `O(nL)` work of `(S)` is the per-read
accumulation of `fhatInt` (and the support/multiplicity enumeration),
which is not refined.

What is **not** proved: the per-read product `T_w` and its sum `fhatInt`,
the multiplicity `c = countSmall hL g w`, the signed absolute numerator
`d = |L * fhatInt - c n (2*56^(L-1))|`, the `(S)` conjunction of the three
bits, and the short-circuit assembly of `psiOK`.

Inputs still prepared rather than computed in this module: the
multiplicity `c`; the read sums (the positive and negative parts of the
read sum, not used in Lean yet); the word `B2 = 2 * 56^(L-1)`; and the
absolute numerator `d`.  For `linCmp_runs` the four register words `d`,
`L n`, `t` and `den` are hypotheses; `t` and `den` are produced by
`tauNumStage_runs` and `linDenPrep_spec` elsewhere in the module, while
`d` and `L n` are not computed by any registered stage.  The support
`suppSmall` is not enumerated.

STATUS: <<E43 stays OPEN: this packet refines three word-level pieces of the (S) branch's linear conjunct smallLinOK operationally - the exact absLeSqrt comparison of one support word as the word test d^2 (L n) <= t den^2 executed by the reused q20 block at cost 15 with the smallOK bit (linCmp_runs), the multiplicity-dependent constant B_w = clog 2 ((2L+c-1)/c) computed from c at cost 10*clog 2 ((2L+c-1)/c)+19, at most 79 for L <= 17 (bsmallCode_runs, bsmallCode_cost_le), and the threshold numerator 10^5 (c+1)(u+B) at cost 11 with every intermediate word proved below 2^width under the gate (tauNumStage_runs, tauNum_fits) - but the per-read accumulation of fhatInt, the multiplicity countSmall, the absolute numerator d and the constant B2 = 2*56^(L-1) are not refined and remain prepared inputs, so the (S) branch is not assembled and the short-circuit assembly of psiOK is not done, hence the whole-guard O(nL) runtime is not proved.>>

## 3. What the verifier checks

[verify_506_guard_q22.py](verify_506_guard_q22.py) parses the module and
checks with exact integer arithmetic:

* the register scope of `Noisy5BLGuardRAM4`/`Noisy5BLGuardRAM7` and the
  local aliases of `Noisy5BLGuardRAM12` (each resolves to an index below
  `32`; the registers used together in one block are pairwise distinct);
* the exact opcode and operand sequence of `bsmallPrep`, `tauNumPrep` and
  `linDenPrep`, and the exact code tree
  `bsmallCode = .seq (block bsmallPrep) clogLoop` (a small parser, not a
  substring search);
* the exact target of every local register alias (resolved through the
  same register tables), the full declarations (statement and body) of
  `linD`, `linT`, `linDen` and `linPass`, and the three length lemmas;
* the full declarations (binders and type) of twelve registered
  endpoints, compared verbatim after whitespace normalisation - not by
  substring;
* the exact list of `#print axioms AssemblyP1.Noisy5BLGuardRAM12.*`
  registrations in `AssemblyP1.lean`, in file order;
* the `Runs` costs stated in the module against the parsed programs
  (`17`, `10 * clog 2 x + 1`, `10 * clog 2 x + 19`, `11`, `5`, `15`);
* `(2L+c-1)/c <= 2L`, `clog 2 ((2L+c-1)/c) <= 6` and
  `10 * clog 2 ((2L+c-1)/c) + 19 <= 79` for every `2 <= L <= 17` and
  `1 <= c <= L`;
* no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` occurs in the module;
* a mutation suite (immediate, opcode, operand, dropped instruction,
  code tree, cost, bound, statement-level, alias, definition, length and
  registration mutations) is rejected.

It reports `OK: 1126 checks passed (22 mutations rejected)`.  It checks
no proof term; those are checked by `lake build`.  An independent probe
of 16 further mutations (statement-level, definition-level, alias,
length and registration changes, plus a q14 and a q20 change) is caught
15 times; the one escape is a change to q14's `clogLoop` cost equation,
which the verifier only takes as a named atom because q14 is a reviewed
predecessor outside this packet.

## Ledger

- **Question.** Can the `(S)` linear conjunct `smallLinOK` of the guard
  `Psi_U'` of #506 milestone 3 be refined operationally in the clean
  word-RAM cost model, and what part of E43 does this packet close?
- **Result.** The exact `smallOK` decision of one support word is the word
  comparison `d^2 (L n) <= t den^2` and the reused q20 block executes it
  at cost `15` with the `smallOK` bit; the constant
  `B_w = clog 2 ((2L+c-1)/c)` is computed from the multiplicity at cost
  `10 * clog 2 ((2L+c-1)/c) + 19 <= 79`; the threshold numerator
  `10^5 (c+1)(u+B)` is computed at cost `11` with all intermediate words
  below `2^width` under the gate.  The per-read `fhatInt` accumulation,
  the multiplicity, the absolute numerator, the `(S)` assembly and the
  whole-guard assembly are not done, so E43 stays OPEN.
- **Epistemic class.** Kernel-checked Lean (`lake build --wfail` clean for
  the module and for `AssemblyP1`; registered endpoints report only
  `[propext, Classical.choice, Quot.sound]`), plus a structural,
  statement-level and arithmetic check of the parsed programs and
  declarations in the verifier.  Independently reviewed in
  [lean-506-guard-q22-review-506.md](lean-506-guard-q22-review-506.md)
  (PASS with repairs R1-R4, E43 stays OPEN).
- **Assumptions.** Exactly `epsilon = 1/20` (the stages are combinatorial
  and do not use the noise rate); `n >= 1`, `2 <= L <= 17` where the
  `(S)` branch applies; word width `w = width n L`; `gate L u n = true`
  where the word fits are used; for `bsmallCode_runs`, `0 < c <= L`.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM12.lean`; the twelve
  `#print axioms` registrations in `AssemblyP1.lean`;
  [verify_506_guard_q22.py](verify_506_guard_q22.py);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py`;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** (1) `rw` does not unfold an `abbrev` inside its
  pattern: facts stated at the alias `bX` do not rewrite goals stated at
  `Noisy5BLGuardRAM4.rX`; restating the fact at the unfolded name
  (`have hX' : ... := hX`) does.  (2) `regVal_carry` needs its input fact
  at the exact prefix index where it holds (after instruction `i` the
  index is `i+1`, not `i`), otherwise the preservation side condition is
  about the wrong instruction.  (3) In `Nat` goals, `rw [mul_assoc, ←
  pow_two]` must be applied in that order for `(t * d) * d` to become
  `t * d^2`.  (4) `exact Int.ofNat_le` only unifies when both sides are
  literal casts of `Nat` expressions; the `show` with the `natAbs` forms
  has to expose them.
- **Recommended next packet.** The per-read accumulation of `fhatInt`:
  the sliding `(L-1)`-window product of `mInt` over one read (as the pair
  of match counts `m_0`, `m_1` and `59^m`), its signed split into the
  positive and negative sums `P`, `N`, and then the multiplicity
  enumeration and the `(S)` assembly.
- **Branch and commit.** `research/506-s50-leanq22-20261217`, based on
  `origin/research/506-s50-leanq21-20261217` (`a8de7fed`) with
  `origin/optimal-noisy` merged.  Commits: `91cb8a1e` (the comparison and
  `B_w` stages), `bb131b2d` (the threshold words), `f82d77ec` (this note,
  the verifier and the E43 entry) and the merge `4df6a817`; the tip is
  pushed as `origin/research/506-s50-leanq22-20261217`.

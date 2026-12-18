# Independent Lean review of the window multiplicity and the absolute numerator (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R2** (documentation and verifier; no Lean
statement changes) plus one new kernel-checked evidence file,
[verify_506_guard_q24_review_instance.lean](verify_506_guard_q24_review_instance.lean).
Session 50, 2026-12-18, review branch
`research/506-s50-leanq24chk-20261218`, based on
`origin/research/506-s50-leanq24-20261217` (tip `453a54ba`) with
`origin/optimal-noisy` (`8ebc1b7e`) merged in.  `git merge-tree` of this
branch into `origin/optimal-noisy` reports no conflict.  Reviewed packet:
`AssemblyP1/Noisy5BLGuardRAM14.lean`, its thirteen registrations in
`AssemblyP1.lean` (lines 2096-2108),
[lean-506-guard-q24-506.md](lean-506-guard-q24-506.md),
[verify_506_guard_q24.py](verify_506_guard_q24.py) and the E43 gap-map
entry in [m2-gap-map-506.md](m2-gap-map-506.md).  The q23 half of the
branch (`Noisy5BLGuardRAM13.lean`) is not re-reviewed here; its review
[lean-506-guard-q23-review-506.md](lean-506-guard-q23-review-506.md) is
read only where q24 depends on it (the `fhatInt` stage and its cost).
Exactly `epsilon = 1/20`; no other noise rate is considered.  No
milestone completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime
theorem or general lower bound is claimed, and E43 remains OPEN.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This review changes no goal and considers no other noise rate.

Predecessors read first: the q21 packet [lean-506-guard-q21-506.md](lean-506-guard-q21-506.md),
the q22 packet [lean-506-guard-q22-506.md](lean-506-guard-q22-506.md) with
its review [lean-506-guard-q22-review-506.md](lean-506-guard-q22-review-506.md),
the q23 packet [lean-506-guard-q23-506.md](lean-506-guard-q23-506.md) with
its review [lean-506-guard-q23-review-506.md](lean-506-guard-q23-review-506.md),
and the q24 packet [lean-506-guard-q24-506.md](lean-506-guard-q24-506.md).
The clean operational model is `AssemblyP1/CleanRAMMachine.lean` (`Code`,
`Runs`, `Instr`, `Bin`); `Runs` has no oracle constructor and every
primitive, `seq` dispatch, loop test and empty-tail `skip` is charged.

## Verdicts

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (documentation and verifier; no Lean statement changes); every packet item passes after the repairs, and E43 stays OPEN.

| Packet item | Verdict | Evidence |
|---|---|---|
| (1) The `countSmall` stage: the computed quantity is literally the cyclic window multiplicity `countSmall` used by `psiOK` and the `smallLinOK` conjunct (window length, cyclic indexing, which windows are counted, no off-by-one) | **PASS** | Section 1: `countSmall hL g w = nodeCount hL g w` (`Noisy5BLGuardQ7.lean:140-141`) is the card of the starts `r : Fin L` with `nodeWindow g r = w` (`OrientedRigidity.lean:611-646`); `smallLinOK` consumes exactly it through `smallOK`/`diffSmall` (`Noisy5BLGuardExact.lean:739-750, 779-781, 836-838`) and `psiOK` through `smallConjOK` (`:850-852, 873-879`); the machine compares `j = 0..L-2` (the full `(L-1)`-window) at cyclic indices `(s+j) % L`, `(p+j) % L`, and sums the indicator over `s = L` starts; `countStarts_eq_countSmall` is the kernel-checked bridge. |
| (2) The `d` stage: the eight-instruction `dCode` computes literally `d = \|L fhatInt - c n B2\|` as `psiOK` uses it, including the sign split, `c`, `n`, `B2 = 2 * 56^(L-1)` and the absolute value in both sign cases | **PASS** | Section 2: `dCode` forms `rdD = P L`, `rdE = N L + c n B2`, `rdX = P L - rdE`, `rdY = rdE - P L`, `rdD = rdX + rdY`; `natAbs_nat_sub` turns the sum into `\|P L - E\|` for both orders; with `(P : Z) - N = fhatInt` the result is exactly `diffSmall.num.natAbs = linD` (`Noisy5BLGuardRAM12.lean:63-66`, `Noisy5BLGuardExact.lean:739-750`). |
| (3) The composed stage with the q23 `fhatInt` stage: every cost recomputed from the programs, and the composition is a genuine `Runs` composition whose final state holds `countSmall` and `linD` | **PASS** | Section 3: `block k = 2k+1`, `seq = 1+a+b`, `loop = j (1 + body) + 1`; `cntCode = 24 L^2 + 4 L + 9`, `fhatCode = n (56 L + 22) + 11`, `dCode = 17`, composed `= K1 + K2 + 17 + 2`; `Runs.seq` of the three stages; `rC` is preserved through `fhatCode` and `dCode`, and `rdD` is `linD`. |
| (4) Word fits: every intermediate word below `2^width` under the gate and `L <= 17`; the largest intermediate and its bound | **PASS** | Section 4: addresses `gb + L - 1 < 2^width`; counting words `<= L`; the largest arithmetic word is `rdE = N L + c n B2 <= Pw n L ^ 7 < 2 ^ width n L`; `P L <= Pw n L ^ 6`; the absolute-difference sum `< 2^width` by `absDiff_lt_width`. |
| (5) Genuineness: a real `Runs` derivation, no oracle, no unmodelled instruction, no cost-free step; the prepared inputs listed, and the note and gap map say so and each is allowed by the E43 statement | **PASS with repairs R1** | Section 5: the programs use only `imm`, `mov`, `bin` (`add`, `sub`, `mul`, `mod`, `eq`) and `load`; no `store`, `readBit`, `branch`, no oracle constructor; every step is charged.  Prepared: the flat read and genome regions, the bases, the constants `L, 1, 2, 58`, `n`, the window start `p`, the candidate window `wv`, `B2 = 2 * 56^(L-1)`, and (downstream) `suppSmall`, `t`, `L n B2`, the comparison bit.  R1 adds `B2` to the `STATUS` and the E43 quote. |
| (6) Hypotheses of the new endpoints: not stronger than needed, not vacuous; a kernel-checked instance file inhabits the main composed endpoint | **PASS** | Section 6: [verify_506_guard_q24_review_instance.lean](verify_506_guard_q24_review_instance.lean) builds a concrete state at `(n, L) = (220000000, 2)`, `u = 7` (the gate exactly saturated), all-zero reads/genome and zero memory, and inhabits every hypothesis of `fhatCntDStage_runs`; it compiles with `lake env lean` and reports only `[propext, Classical.choice, Quot.sound]`. |
| (7) Build and axioms: `lake build --wfail` clean for the module and for `AssemblyP1`; the 13 endpoints use only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, `admit` or new axiom; proof-link and headline checkers pass | **PASS** | Section 7: module `9385` jobs, `AssemblyP1` `10065` jobs, both clean with `--wfail`; twelve endpoints report `[propext, Classical.choice, Quot.sound]` and `natAbs_nat_sub` reports `[propext, Quot.sound]`; no forbidden declaration token; `paper/test-proof-links.py` (12 tests) and `scripts/check-headlines.py` (133 headline statements, 52 MainResults signatures) pass. |
| (8) The note and gap map: E43 stays OPEN; the support enumeration, the `smallLinOK` bit, the `(S)` assembly and the whole-guard assembly are labelled not done; nothing is claimed beyond what is proved | **PASS with repairs R1** | Section 8: E43 keeps `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; the note's table marks (1) DONE only for `countSmall`/`d` and (2)-(4) NOT DONE; the note claims no milestone completion.  R1 corrects an arithmetic slip (`7012 -> 7013`, `7042 -> 7043`), adds the prepared `B2` to the `STATUS`, and updates the verifier description, the evidence counts and the review link. |
| (9) The verifier: rerun; checks by exact parsing, not substring matching; not vacuous (at least 10 mutations, including statement-level ones) | **PASS with repairs R2** | Section 9: it reruns `OK: 21832 checks passed (23 mutations rejected)` after R2; it parses instruction lists, code trees, theorem statements and the registration list exactly.  An independent probe of 19 mutations (auxiliary statements, invariants, register aliases, preservation lists) caught 3 and let 16 escape before R2; after pinning the register table and 25 auxiliary declarations it catches 19/19. |

## 1. `countSmall` is literally the multiplicity `psiOK` tests (item 1)

**The source definition.**  `countSmall hL g w =
OrientedRigidity.nodeCount hL g w`
(`Noisy5BLGuardQ7.lean:140-141`), and `nodeCount hG S k` is the cardinality
of `Finset.univ.filter (fun r : Fin G => nodeWindow hG S r = k)`
(`OrientedRigidity.lean:644-646`) with
`nodeWindow hG S r = fun d : Fin (L - 1) => cyc hG S (r.val + d.val)` and
`cyc hG S i = S ⟨i % G, _⟩` (lines 611-623).  So the counted objects are
the starts `r : Fin L`, the window length is `L - 1`, and the indexing is
cyclic modulo `L`.

**The consumer.**  `smallLinOK hn hL hL2 u g r = decide (∀ w ∈ suppSmall hL g,
smallOK hn hL hL2 u g w r = true)` (`Noisy5BLGuardExact.lean:836-838`), and
`smallOK` is `(diffSmall ...).absLeSqrt (tauLinSq ...)` (lines 779-781),
whose numerator and denominator use `countSmall hL g w` (lines 739-750).
`psiOK`'s `(S)` slot is the third conjunct of `smallConjOK` (lines
850-852), reached from `psiOK` at lines 873-879.  The same `countSmall`,
not a look-alike, is thus refined.

**The machine's count.**  `cmpMatch hL g s p k` is the number of matching
letters among `j < k` at `(s+j) % L` and `(p+j) % L`
(`Noisy5BLGuardRAM14.lean:38-43`), bounded by `k` (`cmpMatch_le`), and
`cmpMatch_eq_iff` says `cmpMatch ... k = k` exactly when those first `k`
letters agree.  `nodeWindow_val` identifies the window's `j`-th letter
with `g ⟨(p + j) % L, _⟩`, so `cmpMatch_full_eq_iff` at `k = L - 1` is
exactly `nodeWindow g s = nodeWindow g p` (lines 110-134).  `startInd` is
that indicator (lines 45-48) and `countStarts hL g p s = sum_{i < s}
startInd i` (lines 50-52).

**The program.**  `cntBody` (lines 252-263) loads `g[(s+k) % L]` and
`g[(p+k) % L]` from the flat genome region, compares them, adds the
indicator to the match count, advances both cyclic indices modulo `L` and
decrements the comparisons remaining; `cntLoop` runs it `L - 1` times
(`rJ` from `L - 1` to `0`); `cntTail` tests `m = L - 1` and adds the
indicator to the count `rC` (lines 479-485).  So start `s` is counted
exactly when its full `(L-1)`-window equals the window at `p`, and
`countStarts g p L` sums over `s = 0..L-1`, i.e. all of `Fin L`.

**No off-by-one.**  At `k = L - 1` the comparisons performed are
`j = 0..L-2`, which is all `L-1` letters of the window (not `L` and not
`L-2`); `Finset.range L` is exactly `Fin L`; and `countStarts_eq_countSmall`
(lines 152-166) proves the equality with `p < L` used only to identify
`⟨p % L, _⟩` with `⟨p, hp⟩`.  The match-count bound `cmpMatch_le` is what
keeps the word small, not a silent truncation.

## 2. `d` is literally the numerator of `diffSmall` (item 2)

`diffSmall num = (L : Z) * fhatInt w r hL2 - (countSmall hL g w : Z) * (n : Z)
* ((2 * 56^(L-1) : N) : Z)` and `den = L * n * (2 * 56^(L-1))`
(`Noisy5BLGuardExact.lean:739-750`); `linD = num.natAbs`
(`Noisy5BLGuardRAM12.lean:63-66`).

`dCode` (lines 909-917) executes, in order:

1. `rdD = rAccP * rL`, i.e. `P L`;
2. `rdE = rAccN * rL`, i.e. `N L`;
3. `rdX = rC * rN`, i.e. `c n`;
4. `rdX = rdX * rB2`, i.e. `c n B2`;
5. `rdE = rdE + rdX`, i.e. `N L + c n B2`;
6. `rdX = rdD - rdE`, the truncated `P L - E`;
7. `rdY = rdE - rdD`, the truncated `E - P L`;
8. `rdD = rdX + rdY`.

`natAbs_nat_sub a b : ((a : Z) - (b : Z)).natAbs = (a - b) + (b - a)`
(lines 923-929) covers both sign cases at once: if `E <= P L` then
`rdX = P L - E` and `rdY = 0`; if `P L <= E` then `rdX = 0` and
`rdY = E - P L`; either way the sum is `|P L - E|`.  The final rewrite
(lines 1116-1119) casts to `Z` and rings
`L * (P - N) - c * n * B2 = P * L - (N * L + c * n * B2)`, so the endpoint's
`((L : Z) * ((P : Z) - (N : Z)) - (c : Z) * (n : Z) * (B2 : Z)).natAbs` is
`linD` once `(P : Z) - N = fhatInt` and `B2 = 2 * 56^(L-1)`.

`c` is the register `rC` (the output of the counting stage), `n` is `rN`,
`B2` is the register `rB2` with `hB2def`.  The three products are shown to
fit: `mul_L_lt_width` (`P L < 2^width`), `eTerm_lt_width`
(`N L + c n B2 < 2^width`), and `absDiff_lt_width` for the final sum.

## 3. The composition and the cost (item 3)

The cost algebra of the model (`CleanRAMMachine.lean:94-114`): a block of
`k` instructions costs `2k+1`; `Runs.seq` costs `1 + a + b`; a loop run
`j` times costs `j (1 + body) + 1` (each `more` is `1 + body + rest`, the
final `done` is `1`).

| Piece | Recomputation | Cost |
|---|---|---|
| `cntBody` (11) | `2*11+1` | `23` |
| `cntLoop` from `k` | `(L-1-k) * (1+23) + 1` | `24 (L-1-k) + 1` |
| `cntSetup` (5) | `2*5+1` | `11` |
| `cntTail` (6) | `2*6+1` | `13` |
| `cntOuterBody` | `1 + 11 + (1 + (24(L-1)+1) + 13)` | `24 L + 3` |
| outer loop from `i` | `i (1 + (24 L + 3)) + 1` | `i (24 L + 4) + 1` |
| `cntInit` (3) | `2*3+1` | `7` |
| `cntCode` | `1 + 7 + (L (24 L + 4) + 1)` | `24 L^2 + 4 L + 9` |
| `winStage` (q23) | `1 + 15 + (1 + (28(L-1)+1) + 17)` | `28 L + 7` |
| `readBody` (q23) | `1 + (28L+7) + (1 + (28L+7) + 5)` | `56 L + 21` |
| `readLoop` from `n` (q23) | `n (1 + 56 L + 21) + 1` | `n (56 L + 22) + 1` |
| `initBlock` (q23, 4) | `2*4+1` | `9` |
| `fhatCode` (q23) | `1 + 9 + (n (56 L + 22) + 1)` | `n (56 L + 22) + 11` |
| `dCode` (8) | `2*8+1` | `17` |
| composed | `1 + K1 + (1 + K2 + 17)` | `K1 + K2 + 17 + 2` |

The q23 rows use only the q23 module's own definitions (`winSetup` 7
instructions, `winSplit` 8, `readTail` 2) and are consistent with the q23
review's Section 2; they enter here only through the composed total.  The
composed total is `24 L^2 + 4 L + 9 + (n (56 L + 22) + 11) + 17 + 2`, the
statement's `K`.

**Genuine composition.**  `fhatCntDStage_runs` proves
`Runs (cntCode.seq (fhatCode.seq (block dCode))) st t3 K` by
`Runs.seq hrun1 (Runs.seq hrun2 hrun3)` (lines 1348-1352), where `hrun1`,
`hrun2`, `hrun3` are the three stages' `Runs` derivations.  The final state
`t3` satisfies `regVal t3 rC = countSmall ...` (the counting output,
preserved by `fhatCode_preserves` and by `dCode`, lines 1353-1357) and
`regVal t3 rdD = linD ...` (lines 1358-1367).  Note `rdD = rT2 = 30`,
`rdE = rS = 27`, `rdX = rQ2 = 28`, `rdY = rC58 = 26` are reused registers;
this is safe because the count stage is finished and the final claim names
only `rC` and `rdD`.

## 4. Word fits (item 4)

Under `FhFits n L` (derived from the gate, `2 <= L`, `3 <= u`, `L <= 17` by
`fhFits_of_gate`) and `hGenW : gb + L <= 2^width`, `hReadW`:

* addresses: `gb + j` for `j < L` is `< 2^width`; the largest is
  `gb + L - 1`, bounded only by the region hypothesis;
* cyclic indices `(s+k) % L`, `(p+k) % L` are `< L < 2^width` (`fits.hLw`);
* match count `cmpMatch ... k <= k <= L-1 < 2^width`; `rJ <= L-1`;
  `rT2 = L-1`; `rS <= L`; `rC <= L` (`countSmall_le`); `rI <= L`;
* the `fhatInt` stage: accumulators plus `59^(L-1) < 2^width`
  (`fits.hacc`), powers `59^L < 2^width` (`fits.h59L`) - q23-reviewed;
* the numerator: `P L <= Pw^6 < 2^width` (`mul_L_lt_width`),
  `N L + c n B2 <= Pw^7 < 2^width` (`eTerm_lt_width`), and
  `(P L - E) + (E - P L) < 2^width` (`absDiff_lt_width`); intermediate
  `c n < 2^width` and `N L < 2^width` follow by monotonicity.

**The largest arithmetic intermediate** is `rdE = N L + c n B2`, bounded by
`Pw n L ^ 7` and hence by `pw_pow_lt_width` (`a = 7 < 16`) below
`2 ^ width n L`.  The second is `rdD = P L <= Pw n L ^ 6`.  No word is
bounded by `2^width` itself: every strict inequality is `<`.

## 5. Genuineness and the prepared inputs (item 5)

**A genuine `Runs` derivation.**  The programs `cntBody`, `cntSetup`,
`cntTail`, `cntInit`, `dCode` contain only `.imm`, `.mov`, `.bin`
(`.add`, `.sub`, `.mul`, `.mod`, `.eq`) and `.load` (lines 252-263,
475-485, 777, 909-917).  There is no `.store`, `.readBit` or `.branch`, no
oracle constructor exists in `Runs`
(`CleanRAMMachine.lean:94-114`), and every step is charged: the proofs are
built from `block_runs`, `Runs.seq`, `Runs.more` and `Runs.done`, with
`Runs.more` requiring a nonzero loop test and `Runs.done` a zero one.
No step is cost-free.

**Prepared rather than computed** (exactly):

* the flat read region `rr`, the flat genome region `g` and the bases
  `rb`, `gb` (input data of the problem);
* the register constants `L`, `1`, `2`, `58`, `n` and the window start
  `p` (parameters of the problem);
* the candidate window `wv = nodeWindow g p` (a view of the input);
* `B2 = 2 * 56^(L-1)` (a register input; the program never builds it);
* outside this module: the support `suppSmall` and its enumeration, the
  threshold numerator `t = tauLinSq.num` and denominator `L n B2` (q22),
  and the comparison bit (`linCmp_runs` of q22 consumes `d`, `L n`, `t`,
  `den`).

The note §1.6 lists the last four groups and, after R1, the E43 `STATUS`
names `B2`.  Each is a function of `L`, `n`, `g`, `u` alone: `B2` depends
only on `L`, `suppSmall` has at most `L` words, `t` and `den` depend on the
already-computed `c`, on `u` and on `Bsmall`.  The E43 node ("`Psi_U`
worst-case `O(nL)` runtime in a cost model") fixes no input convention, so
preparing them is admissible only as an intermediate refinement: the
assembly that computes them is exactly what E43 still lacks.  No hidden
superlinear work is assumed - `B2` is a constant of `L` only - but the
claim that computing them costs `O(nL)` is not proved here.  This is part
of why E43 stays OPEN, not a defect of this packet's statements.

## 6. Hypotheses and the instance file (item 6)

The main composed endpoint `fhatCntDStage_runs` (lines 1280-1292) assumes
`2 <= L`, `0 < n`, the gate, `3 <= u`, `L <= 17`, `p < L`,
`wv = nodeWindow g p`, the two flat-region address bounds, `WinIn st ...`,
`regVal st rP = p`, `regVal st rN = n`, `regVal st rRb = rb`, and
`regVal st rB2 = B2` with `B2 = 2 * 56^(L-1)`.

*Necessity.*  `2 <= L` is needed for the `(L-1)`-window and `mod L`; the
gate, `3 <= u` and `L <= 17` are needed for the word fits (`gate_facts`,
`pow59_le_pw` needs `L <= 17`, and the `(S)` branch of `psiOK` runs only for
`L <= 17`); `p < L` for the window start; the region bounds for the
addresses; `WinIn` for both stages; the four register values for the
counting and the numerator.  One hypothesis is redundant but satisfiable:
`hn : 0 < n` follows from the gate (`gate_facts`), and it is needed as an
argument of `linD` in the conclusion.

*Non-vacuity.*  [verify_506_guard_q24_review_instance.lean](verify_506_guard_q24_review_instance.lean)
builds `(n, L, u) = (220000000, 2, 7)` (the same scale as the q21-q23
instances; the gate is exactly saturated), all-zero reads and genome,
zero memory, `gb = 0`, `rb = 2`, `p = 0` and `B2 = 112`, proves every
hypothesis (`hL2`, `hN`, `hgate`, `hU3`, `h17`, `hp`, the `wv` identity,
`hGenW`, `hReadW`, `hCtx`, `hPr`, `hNr`, `hRb`, `hB2r`, `hB2def`) and
applies `fhatCntDStage_runs` (`fhatCntDStage_conclusion`).  No large
`Finset` card and no `List.ofFn` is evaluated: `countSmall`, `linD` and
`nodeWindow` stay symbolic.  It compiles with `lake env lean` and reports
only `[propext, Classical.choice, Quot.sound]`.

## 7. Build and axioms (item 7)

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM14`: `9385` jobs, "Build
  completed successfully" (the module itself built in 23 s).
* `lake build --wfail AssemblyP1`: `10065` jobs, "Build completed
  successfully".
* `#print axioms` of the thirteen registrations (`AssemblyP1.lean:2096-2108`):
  twelve report `[propext, Classical.choice, Quot.sound]`;
  `natAbs_nat_sub` reports `[propext, Quot.sound]` (a subset).  Nothing
  else appears.
* No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` occurs in the module outside its
  docstring (the verifier checks the comment-stripped source; an
  independent grep finds only the docstring sentence saying they are not
  used).
* `python3 paper/test-proof-links.py`: 12 tests, OK.
  `python3 scripts/check-headlines.py`: 133 headline statements, 52
  MainResults signatures, all linked.

## 8. The note and the gap map (item 8)

E43 keeps `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; the
table in the note marks (1) DONE only for `countSmall` and `d`, and (2)
the support loop, (3) the `(S)` assembly and (4) the whole-guard assembly
as NOT DONE.  The note claims no milestone completion and no general
lower bound.

**Repair R1** (documentation):

* the note's `L <= 17` bound on `cntCode` was arithmetically wrong:
  `24 * 17^2 + 4 * 17 + 9 = 7013`, not `7012`, so the composed bound is
  `78 n L + 7043`, not `78 n L + 7042` (both occurrences in §2 and in the
  ledger are corrected); `n (56 L + 22) <= 78 n L` for `L >= 1` and
  `24 L^2 + 4 L + 9 <= 7013` for `L <= 17` (monotone in `L`);
* the note's `STATUS` (and the E43 quote) now name `B2 = 2 * 56^(L-1)` as
  a prepared register input;
* the note's §3 now describes the pinned register table and the pinned
  auxiliary declarations;
* the note's header and ledger now link this review and record its
  verdict; the evidence counts are the rerun ones.

## 9. The verifier (item 9)

Rerun after R2: `OK: 21832 checks passed (23 mutations rejected)` (before
R2: `OK: 17093 checks passed (19 mutations rejected)`).

**Exact parsing, not substring matching.**  Instruction lists are found by
a bracket-matching scan and split into opcode/operand tuples
(`parse_instr_list`); code trees are read by a recursive-descent parser
over their own token stream (`parse_code_tree`); theorem statements are cut
at the top-level `:=` (`theorem_signature`); the registration list is an
anchored regex over `AssemblyP1.lean`.  All comparisons are of normalised
whole strings.

**Independent probe.**  I wrote 19 mutations of my own, separate from the
built-in suite: 14 auxiliary statement or declaration mutations
(`cmpMatch_le`, `startInd`, `cntBody_agree`'s register list,
`cntSetup_spec`, `cntTail_spec`, `cntInit_spec`, `countStarts_succ`,
`CntIn.hP`, `CntJInv.hM`, `mul_L_lt_width`'s hypothesis, `eTerm_lt_width`'s
conclusion, `absDiff_lt_width`'s conclusion, `dCode_length`,
`cntBody_length`, `fhatStage_bounds_runs`' difference), 3 register-alias
mutations (`rB2 := 24`, `rdY := 20`, `rT2 := 29`) and 1 preservation-list
mutation (`cntCode_preserves`).  Before R2, 3 were rejected and 16 escaped
(the register table is only range-checked, and only the thirteen registered
endpoints were pinned).

**Repair R2** (`docs/research/verify_506_guard_q24.py`): the complete
register alias table is pinned exactly (`REGISTERS14`), and 25 auxiliary
declarations are pinned: the definitions `cmpMatch`, `startInd`,
`countStarts`, the invariants `CntIn`, `CntJInv`, `CntInv`, and the
statements of `cmpMatch_le`, `cmpMatch_succ`, `cmpMatch_full_eq_iff`,
`nodeWindow_val`, `countStarts_succ`, `countStarts_le`, `cntBody_length`,
`cntSetup_length`, `cntTail_length`, `cntInit_length`, `dCode_length`,
`cntSetup_spec`, `cntTail_spec`, `cntInit_spec`, `mul_L_lt_width`,
`eTerm_lt_width`, `absDiff_lt_width`, `cntBody_agree`, `cntBody_preserves`.
Four mutations are added for them.  After R2 the same probe is rejected
19/19.

**Residual limits** (documented, not defects of the claims): the
parameterised definitions are not parsed as code trees beyond what is
pinned; the field definitions of `FhFits` and `WinIn` (q23 declarations)
are not pinned textually - the kernel proofs check their use.  The
verifier checks no proof term.

## Ledger

- **Question.** Are the window multiplicity `countSmall` and the absolute
  numerator `d = |L fhatInt - c n B2|` - two inputs of the per-word linear
  test of the `(S)` branch of #506 milestone 3 - refined operationally by
  the q24 module as claimed, composed with the q23 `fhatInt` stage, with
  correct costs and word fits, and are the note, the gap map and the
  verifier faithful and non-vacuous?
- **Result.** Yes.  `cntStage_runs` computes literally `countSmall` of the
  window at `p` in `24 L^2 + 4 L + 9` steps; `dStage_runs` computes
  literally `diffSmall.num.natAbs` in 17 steps; `fhatCntDStage_runs`
  composes them with the q23 stage into one `Runs` of
  `24 L^2 + 4 L + 9 + (n (56 L + 22) + 11) + 19` steps leaving
  `countSmall` and `linD`.  Repairs: R1 (documentation: an off-by-one in
  the `L <= 17` bound, the prepared `B2`, the verifier description, the
  evidence counts), R2 (verifier: the register table and 25 auxiliary
  declarations pinned).  E43 stays OPEN.
- **Epistemic class.** Independent review of kernel-checked Lean and of
  finite scripts: the Lean claims are checked by `lake build --wfail` and
  `#print axioms`; the program, cost and statement claims by exact parsing
  in the Python verifier and by an independent mutation probe; the
  non-vacuity claim by a new kernel-checked instance file.  No new
  mathematical theorem is claimed, and nothing here is a proof of E43.
- **Assumptions.** Exactly `epsilon = 1/20`; `n >= 1`; `2 <= L <= 17`
  where the `(S)` branch applies; the gate; the flat regions with the
  address bounds; `p < L`; `B2 = 2 * 56^(L-1)` prepared; the q23 stage
  accepted as reviewed.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRAM14.lean`;
  `AssemblyP1.lean:2096-2108`;
  [lean-506-guard-q24-506.md](lean-506-guard-q24-506.md);
  [verify_506_guard_q24.py](verify_506_guard_q24.py) (`OK: 21832 checks
  passed (23 mutations rejected)`);
  [verify_506_guard_q24_review_instance.lean](verify_506_guard_q24_review_instance.lean);
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43;
  `python3 docs/research/verify_506_m2_gap_map.py` (OK);
  `python3 scripts/check-research-docs.py` (OK).
- **Failed approaches.** (1) A first mutation probe reused the packet's
  own mutation strings; it is not independent, so the probe was rewritten
  from scratch against declarations the packet suite does not name.
  (2) Opening both `Noisy5BLGuardRAM13` and `Noisy5BLGuardRAM14` in the
  instance file makes the shared register aliases ambiguous; open the q24
  names explicitly instead.  (3) Writing `countSmall (by omega : 0 < L)`
  in an instance-file statement fails: `omega` sees no local hypothesis
  about the concrete `L`; pass the explicit proof `hL0`.
- **Recommended next packet.** The support enumeration (`suppSmall` as a
  stored list of distinct windows with a membership test) and the per-word
  loop wrapping `linCmp_runs` into the `smallLinOK` bit, computing `B2`,
  `t` and `den` along the way, then the `(S)` short-circuit assembly.
- **Branch and commit.** `research/506-s50-leanq24chk-20261218`, based on
  `origin/research/506-s50-leanq24-20261217` (`453a54ba`) with
  `origin/optimal-noisy` (`8ebc1b7e`) merged; the review commits are the
  documentation and verifier repairs R1-R2 plus the instance file, and the
  tip is pushed as `origin/research/506-s50-leanq24chk-20261218`.

## Verdict

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (documentation and verifier; no Lean statement changes); every packet item passes after the repairs, and E43 stays OPEN.

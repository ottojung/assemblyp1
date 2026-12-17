# Independent Lean review of the `(S)` gate and `UMsmall` stages (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R3** (verifier and documentation only; no
Lean statement changes) plus one new kernel-checked evidence file,
[verify_506_guard_q21_review_instance.lean](verify_506_guard_q21_review_instance.lean).
Session 50, 2026-12-17, review branch
`research/506-s50-leanq21chk-20261217`, based on
`origin/research/506-s50-leanq21-20261217` (tip `a8de7fed`) with
`origin/optimal-noisy` merged in (the merge is a no-op: `a8de7fed` already
merges `origin/optimal-noisy` at `cb8e5e05`; the merge command reported
`Already up to date`). `git merge-tree` of this branch into
`origin/optimal-noisy` reports no conflict. Reviewed packet:
`AssemblyP1/Noisy5BLGuardRAM11.lean`, its eleven registrations in
`AssemblyP1.lean` (lines 2057-2067),
`docs/research/lean-506-guard-q21-506.md`,
`docs/research/verify_506_guard_q21.py` and the updated E43 gap-map entry.
The q20 half of the branch (`Noisy5BLGuardRAM10.lean`) is not re-reviewed
here; its review
[lean-506-guard-q20-review-506.md](lean-506-guard-q20-review-506.md) is
read only where q21 depends on it. Exactly `epsilon = 1/20`; no other
noise rate is considered. No milestone completion, `(GUARD)`, Theorem
SG/SP, whole-guard runtime theorem or general lower bound is claimed, and
E43 remains OPEN.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). This review changes no goal and considers no other noise rate.

Accepted predecessors read first: the q17 packet
[lean-506-guard-q17-506.md](lean-506-guard-q17-506.md), the q18 packet
[lean-506-guard-q18-506.md](lean-506-guard-q18-506.md), the q19 packet
[lean-506-guard-q19-506.md](lean-506-guard-q19-506.md), the q20 packet
[lean-506-guard-q20-506.md](lean-506-guard-q20-506.md) and their reviews.
The clean operational model is `AssemblyP1/CleanRAMMachine.lean` (`Code`,
`Runs`, `Instr`, `Bin`); `Runs` has no oracle constructor and every
primitive, `seq` dispatch, loop test and empty-tail `skip` is charged.

## Verdicts

| Packet item | Verdict | Evidence |
|---|---|---|
| (1) `gateSmall_iff` and `gateSmallCode_runs` (`K = 10 * Nat.clog 2 L + 53`, output bit `gateSmall`): `gateSmall` is literally the `(S)` conjunct; a genuine `Runs` derivation in the model; q14's `clogLoop`/`gateFinish` used within their hypotheses; no intermediate product overflows | **PASS** | Section 1: `gateSmall L u n = decide (10^6 L (u + ceilLog2 L + 1) <= n)` (`Noisy5BLGuardQ7.lean:172`), `ceilLog2 = Nat.clog 2` by `rfl`, and `SconjSmall`/`smallConjOK` (hence `psiOK` at `u+34`) use exactly that `gateSmall`; the program is `block`/`clogLoop`/`block`/`block` composed by `Runs.seq`, with only `imm`/`mov`/`bin` instructions and the charged q14 loop; `21 + (10 clog + 1) + 15 + 13 + 3` `seq` dispatches `= 10 clog + 53`; the word bounds are `10^6 < 2^128 <= 2^width`, `L + 1 < 2^width` (`nL_le_word`), `clog L + 1 < 2^width` and `4 < 2^width`; no `mul` instruction is executed at all. |
| (2) `gateSmallCode_cost_le` (`K <= 103` on `L <= 17`): recompute | **PASS** | Section 2: `Nat.clog 2 L <= 5` for `L <= 17` (`L <= 2^5`), so `10 clog + 53 <= 103`; the bound is tight: `Nat.clog 2 17 = 5` and `10*5 + 53 = 103`. |
| (3) `umSmallStage_runs` (`Runs (.seq (block vumPre) vumLoop) s t 519`, output `umSmallConjOK`), with `umOK_sub_three`, `umConjOK_sub_three`, `VumFits_mono`: `umSmallConjOK` is literally the `UMsmall` conjunct; `519` is right for every `L <= 17`; the `(UM)` machine is used within its hypotheses | **PASS** | Section 3: `SconjSmall`'s second conjunct is `UMsmall`, and `umSmallConjOK_iff` proves `umSmallConjOK ... = true <-> UMsmall ...`; `psiOK` uses `smallConjOK` at `u+34`, whose second conjunct is `umSmallConjOK`; `519 = 1 + 53 + 465` from `Runs.seq`, and both costs are independent of `L` (`vumPre` is 26 instructions; `vumLoop` runs the four letters); `tauUMSq L n (u-3)` has numerator `256 ((u-3)+3) = 256 u`, the numerator of `tauUMsmallSq L n u`, so `umOK (u-3) = umSmallOK u`; `vumPre_runs` is applied at exponent `u-3` with `VumFits_mono`, `hV' : (u-3)+2 = u-1`, `hu3 : 3 <= u-3`, and `vumLoop_runs` consumes the resulting `VumInv`. |
| (4) `finish_small_value` and `if_eq_if`: say what they claim, not vacuous | **PASS** | Section 4: `finish_small_value` is the exact identity `[b1 = 0 and b4 = 0] = [u + c + 1 <= d]` for all `d c u` (proved through the equivalence of the two conditions), with both truth values realized; `if_eq_if` is the general `0/1` test congruence under `P <-> Q`, used at the end of `umSmallStage_runs`; the verifier checks `finish_small_value` exhaustively on `d < 25`, `c < 12`, `u < 12`. |
| (5) Hypotheses of the endpoints not stronger than needed and not vacuous | **PASS with a packaging remark** | Section 5: the new instance file inhabits every hypothesis of `gateSmallCode_runs` and `umSmallStage_runs` at `(n, L) = (220000000, 2)`, `u = 7` for the `(UM)` stage and `u = 6` for the gate, with `VumFits` derived from the exactly saturated gate and `CntMem`/`AccMem` proved for symbolic letter sums; both endpoints report only `[propext, Classical.choice, Quot.sound]`. Remark: `hfits : VumFits n L u r g` is stronger than the `VumFits n L (u-3) r g` the reused machine consumes; `VumFits_mono` bridges it and the guard exponent is the natural interface, so this is packaging, not a defect. |
| (6) Build and axioms: `lake build --wfail` clean for the module and for `AssemblyP1`; the eleven endpoints use only the three standard axioms; no `sorry`/`admit`/new axiom; proof-link and headline checkers pass | **PASS** | Section 6: `9382` and `10062` jobs completed; all eleven endpoints report a subset of `[propext, Classical.choice, Quot.sound]` (`if_eq_if` reports none); the nine forbidden-declaration grep is empty; `paper/test-proof-links.py` (12 tests), `scripts/check-headlines.py` (133 headlines, 52 MainResults signatures) and `scripts/check-research-docs.py` pass. |
| (7) The note and gap map: E43 stays OPEN; `smallLinOK`, the `(S)` assembly and the short-circuit assembly labelled not done; nothing claimed beyond the two refined conjuncts | **PASS with repairs R2** | Section 7: E43 keeps `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; the note's table, Section 2 and the ledger mark `smallLinOK`, the `(S)` assembly and the short-circuit assembly NOT DONE and claim only the two stages. R2: the note's status said no review existed, its Section 3 described the pre-repair verifier, and the ledger's epistemic class said "not yet independently reviewed"; all three are updated. |
| (8) The verifier: rerun; exact parsing, not substring matching; not vacuous (at least 10 mutations, including statement-level) | **PASS with repairs R1** | Section 8: the packet verifier reruns `OK: 16573 checks passed (9 mutations rejected)`; the programs and costs are parsed, but the statements are not. A probe of 13 further mutations left 12 uncaught (all eleven statement-level ones - output bits, `gateSmall_iff`'s `true`, the `Runs` code, `finish_small_value`'s right side, `hu`, `hL2`, `hOne`, the weaker bound `104`, `umOK`'s `u-3`, `VumFits_mono`'s `u' <= u` - and a setup reordering). R1 adds exact sequence and statement checks, a sharp bound check and twelve built-in mutations; it now reports `OK: 181179 checks passed (21 mutations rejected)`, and all 13 probe mutations are caught. |

## 1. `gateSmall_iff` and `gateSmallCode_runs` (item 1)

**The conjunct is literal.** `gateSmall` is defined in
`Noisy5BLGuardQ7.lean:172` as
`decide (10 ^ 6 * L * (u + ceilLog2 L + 1) <= n)`, and
`ceilLog2 L = Nat.clog 2 L` holds by `rfl` (`Noisy5BLGuardPsi.lean:55`).
`SconjSmall hL hL2 u n g r` is `gateSmall L u n = true /\ UMsmall ... /\
...`, and `psiOK`'s `(S)` slot is `smallConjOK ... (u + 34)`, whose first
`Bool` conjunct is `gateSmall L (u + 34) n` (`smallConjOK` and
`smallConjOK_iff`). So no look-alike gate is used.

**The arithmetic.** `gateSmall_iff` (for `1 <= L`) states
`gateSmall L u n = true <-> u + Nat.clog 2 L + 1 <= n / 10^6 / L`. It
rewrites `gateSmall_eq_true_iff`, replaces `ceilLog2` by `Nat.clog 2`, and
applies `gateSmall_le_iff`: `n / 10^6 / L = n / (10^6 * L)` by
`Nat.div_div_eq_div_mul`, and `k <= n / m <-> k * m <= n` for `m = 10^6 L
> 0`. The product `10^6 * L * k` is a `Nat` expression in the proof, never
a machine word.

**The derivation is genuine.** `gateSmallCode` is
`.seq (block gateSmallSetup) (.seq clogLoop (.seq (block gateSmallPrep)
(block gateFinish)))`. Every instruction in the two new blocks is an
`Instr` constructor (`imm`, `mov`, `bin` with `div`, `add`, `sub`, `lt`),
and `block_runs` proves `Runs (block is) s (execBlock is s) (2 * |is| + 1)`
by `Runs.prim`, `Runs.seq` and the charged `Runs.skip` of the empty tail.
`clogLoop` is q14's `.loop rCond (block clogBody)`, run by
`clogLoop_runs` through `Runs.more`/`Runs.done` (every test counted), and
`gateFinish` is q14's six-instruction block run by `gateFinish_runs`
through `block_runs`. The three `Runs.seq` dispatches are the only extra
steps: `1 + 21 + (1 + (10 clog + 1) + (1 + 15 + 13)) = 10 clog + 53`.
There is no `Runs` oracle constructor to hide a step in, and no
`branch`/`readBit`/`skip` shortcut is used.

**Reuse within hypotheses.** `clogLoop_runs` is called with
`ClogInv (execBlock gateSmallSetup s) (Nat.clog 2 L)`: `rOne = 1`,
`rTwo = 2`, `rX = L >= 1`, `rC + clog rX = clog L` (both sides from the
setup spec), `rCond = (1 < rX)`; with `h1w`, `hXw : L + 1 < 2^width`, and
`hT`. `gateFinish_runs` is called with `b1 = (d < clog+1)`, `b2 = b3 = 0`,
`f = d - (clog+1)`, `c = u`, `hb1 : b1 <= 1`, `h4w`, `h1w`, `hOne`,
`hZero`. Both are applied exactly at their stated hypotheses.

**No intermediate product overflows.** The program executes no `mul` at
all; the largest word it manipulates is the input `n` (divisions only
decrease), and the only nontrivial sums are `clog + 1` and
`b1 + b2 + b3 + b4 <= 4`. The word bounds used are
`10^6 < 2^128 <= 2^width`, `2^128 <= 2^width` for `1, 2, 4`,
`L + 1 < 2^width` (from `n L + L + 2 < 2^W <= 2^width`), and
`Nat.clog 2 L + 1 < 2^width` (from `Nat.clog 2 L <= L`).

## 2. `gateSmallCode_cost_le` (item 2)

For `L <= 17 <= 2^5`, `Nat.clog_le_of_le_pow` gives `Nat.clog 2 L <= 5`,
hence `10 * Nat.clog 2 L + 53 <= 103` under `K = 10 * Nat.clog 2 L + 53`.
The bound is attained: `Nat.clog 2 17 = 5` (17 -> 9 -> 5 -> 3 -> 2 -> 1,
five halvings), so `K = 103`. The verifier recomputes `clog2` in Python
and checks both the bound and its attainment.

## 3. `umSmallStage_runs` (item 3)

**The conjunct is literal.** `SconjSmall`'s second conjunct is
`UMsmall u n g r`; `umSmallConjOK` decides `forall a, umSmallOK ... a`, and
`umSmallConjOK_iff` proves it equal to `UMsmall`. `psiOK` reaches it
through `smallConjOK (u + 34)`.

**The `(UM)` reuse.** `tauUMSq L n u'` has numerator `256 (u' + 3)` and
`tauUMsmallSq L n u` has numerator `256 u`; for `u' = u - 3` and `u >= 3`,
`(u - 3) + 3 = u`, so `umOK (u-3) = umSmallOK u` by `rfl` on the threshold
fraction (`umOK_sub_three`, which needs only `hn`, `hL`, `hu`).
`umConjOK_sub_three` lifts the equality through the `Bool` conjunction and
`decide`.

**The constant.** `vumPre_runs` gives `Runs (block vumPre) s t 53` and
`vumLoop_runs` gives `Runs vumLoop t1 t 465` (four letter iterations of
115 steps plus the five loop tests); one `Runs.seq` dispatch gives
`1 + 53 + 465 = 519`. Neither cost mentions `L`, so the constant holds for
every `L`, in particular every `L <= 17`.

**Within hypotheses.** `vumPre_runs` is applied at exponent `u - 3`
(`hu3 : 3 <= u - 3` from `hu : 6 <= u`) with `VumFits_mono (u' := u-3)`
from `hfits : VumFits n L u r g`, `hV' : regVal s uV = (u-3) + 2` (from
`hV : regVal s uV = u - 1`), and all scan hypotheses unchanged;
`vumLoop_runs` then consumes exactly the `VumInv` it returns. The `6 <= u`
bound is exactly what the reused `vumPre_runs` needs at exponent `u - 3`;
the `(S)` branch runs at `u + 34`, so it is satisfied.

## 4. `finish_small_value` and `if_eq_if` (item 4)

`finish_small_value d c u` states that the final block's output on failure
bits `(d < c+1)` and `(d - (c+1) < u)` is `1` exactly when `u + c + 1 <= d`.
It is not vacuous: it is an identity for every triple, and both values
occur (`d = 3, c = 1, u = 1` gives `1`; `d = 0, c = 0, u = 0` gives `0`).
The proof is the equivalence `(d >= c+1 and d-(c+1) >= u) <-> u+c+1 <= d`
(by `omega`), then case analysis on the right side.

`if_eq_if` states `(if P then 1 else 0) = (if Q then 1 else 0)` from
`P <-> Q` for decidable `P`, `Q` - the standard test congruence, applied
in `umSmallStage_runs` with `P = umConjOK (u-3)` and
`Q = umSmallConjOK u`. It has no content about the propositions themselves;
its use is non-vacuous because `umConjOK_sub_three` supplies the `Bool`
equality.

## 5. Hypotheses (item 5)

The new instance file uses `(n, L) = (220000000, 2)`, `u = 7` for
`umSmallStage_runs` and `u = 6` for `gateSmallCode_runs`; `width n L =
576`, `Pw n L = 2^36`. The state has register `2` equal to `6` (it is both
the q14 `rU` and the `(UM)` `rV = u - 1`), `rN = n`, `rL = L`, `rOne = 1`,
`rSumBase = n L + 4 = 440000004`, `rSqBase = n L + 8 = 440000008`,
`rCntG = 0`; the memory stores `readCount G a` at `a`, `letterSum R a` at
`n L + 4 + a` and `letterSqSum R a` at `n L + 8 + a`, and zero elsewhere.
It proves:

* the gate, exactly saturated: `10^7 * 2 * (7 + 1 + 3) = 220000000 = n`,
  hence `VumFits n L 7 R G` through `vumFits_of_gate` (not restated);
* the register values and `CB + 4 <= 2^width`;
* `CntMem st 0 (fun a => readCount G a)` and
  `AccMem st (n L + 4) (n L + 8) (letterSum R) (letterSqSum R)`; the
  letter sums are never computed - they are stored symbolically, so no
  `Finset` over `Fin n` or `List.ofFn` is evaluated (the only sums
  evaluated are the `Fin 2` read counts);
* the conclusions of `gateSmallCode_runs` and `umSmallStage_runs`.

`#print axioms` of the two instance endpoints reports only
`[propext, Classical.choice, Quot.sound]`.

Remark on strength: `umSmallStage_runs` asks for `VumFits n L u r g` but
the machine runs at exponent `u - 3`, where `VumFits n L (u-3) r g`
suffices; `VumFits_mono` derives it and the stronger form is what a caller
holding the guard gate has. This is a packaging choice, not a defect. The
`hn`, `hL`, `hu` and register hypotheses are all needed by the reused
theorems, and the instance shows none is vacuous.

## 6. Build and axioms (item 6)

With the local `.lake` (build copied from the shared checkout, packages
symlinked read-only, `LEAN_NUM_THREADS=2`, one build at a time):

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM11`: completed
  (`9382` jobs; the cached dependencies replayed and the module itself
  built in 8.8 s).
* `lake build --wfail AssemblyP1`: completed (`10062` jobs).

`#print axioms` of the eleven registrations in `AssemblyP1.lean`
(lines 2057-2067):

```
gateSmall_iff        [propext, Classical.choice, Quot.sound]
finish_small_value   [propext, Quot.sound]
gateSmallSetup_spec  [propext, Classical.choice, Quot.sound]
gateSmallPrep_spec   [propext, Classical.choice, Quot.sound]
gateSmallCode_runs   [propext, Classical.choice, Quot.sound]
gateSmallCode_cost_le [propext, Classical.choice, Quot.sound]
if_eq_if             (none)
umOK_sub_three       [propext, Classical.choice, Quot.sound]
umConjOK_sub_three   [propext, Classical.choice, Quot.sound]
VumFits_mono         [propext, Classical.choice, Quot.sound]
umSmallStage_runs    [propext, Classical.choice, Quot.sound]
```

Each is a subset of `[propext, Classical.choice, Quot.sound]`. No
`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `extern`,
`implemented_by` or `opaque` occurs in the module (grep empty; the
verifier checks all nine). `paper/test-proof-links.py` passes (12 tests),
`scripts/check-headlines.py` passes (133 headline statements, 52
MainResults signatures, all linked) and `python3
scripts/check-research-docs.py` passes.

## 7. The note and the gap map (item 7)

E43 keeps `LABEL: OPEN`, a `NOTE` citing
[lean-506-guard-q21-506.md](lean-506-guard-q21-506.md) §2. Runtime and a
`STATUS` beginning "E43 stays OPEN". The note's table marks `smallLinOK`,
the `(S)` assembly and the short-circuit assembly NOT DONE, and Section 2
and the ledger say only the two stages are refined. Nothing is claimed
beyond them: no `(S)` bit, no whole-guard `Runs`, no whole-guard runtime,
no general lower bound. The note's claim that the branch is based on
`origin/research/506-s50-leanq20-20261217` (tip `790017ce`) with
`origin/optimal-noisy` merged is correct (`f5ed5711^ = 790017ce`,
`a8de7fed` merges `cb8e5e05`), and the Lean commits it cites
(`f5ed5711`, `09e92eaa`) exist.

Repairs R2 in the note:

* the status block said "No independent review of this packet exists
  yet"; it now cites this review;
* Section 3 described the pre-repair verifier (`16573` checks, `9`
  mutations); it now describes the repaired one (`181179` checks, `21`
  mutations) and the new statement checks;
* the ledger's epistemic class said "Not yet independently reviewed"; it
  now cites this review.

The E43 entry is updated in R3: its `AUDIT` cites this review and its
`AUDIT-STATUS` records the verdict below, replacing the q20 audit quote
(the entry format allows one `AUDIT`/`AUDIT-STATUS` field; the q20 quote
remains on `origin/optimal-noisy` and in the merged history). The `LABEL`
stays `OPEN`.

## 8. The verifier (item 8)

The packet verifier reruns `OK: 16573 checks passed (9 mutations
rejected)`. What it did check exactly: the register table of q14, the
parsed instruction lists and code tree, the presence of the division
chain and comparison instructions, the immediates, the code-tree cost
recomputed as an exact polynomial, the `Runs` costs of `vumPre_runs`,
`vumLoop_runs` and `umSmallStage_runs`, the `519 = 1 + 53 + 465` identity,
the arithmetic identities exhaustively, and the nine forbidden
declarations.

**What it did not check: the statements.** A probe harness (importing the
verifier and calling `verify_text` on one textual mutation at a time)
tried 13 further mutations, all of which apply exactly once. 12 escaped:

* `gateSmallCode_runs`' output bit `then 1` to `then 0`;
* `gateSmall_iff`'s `gateSmall L u n = true` to `= false`;
* `gateSmallCode_runs`' `Runs gateSmallCode` to `Runs (.skip)`;
* `finish_small_value`'s right side `u + c + 1 <= d` to `u + c <= d`;
* `umSmallStage_runs`' output bit `then 1` to `then 0`;
* `umSmallStage_runs`' `hu : 6 <= u` to `hu : 3 <= u`;
* `gateSmallCode_runs`' `hL2 : 2 <= L` to `hL2 : 1 <= L`;
* `umSmallStage_runs`' `hOne : regVal s uOne = 1` to `= 2`;
* `gateSmallCode_cost_le`'s bound `K <= 103` to `K <= 104` (the check
  only tested that some bound holds);
* `umOK_sub_three`'s `umOK ... (u - 3)` to `umOK ... u`;
* `VumFits_mono`'s `hu : u' <= u` to `u <= u'`;
* a reordering of two `gateSmallSetup` instructions (the verifier claimed
  to check the exact sequence but only checked membership).

The 13th (the q14 `clogLoop` cost `+ 1` to `+ 2`) was caught.

**Repair R1.** The verifier now additionally checks:

* the parsed instruction lists against the canonical `gateSmallSetup` and
  `gateSmallPrep` sequences (so reorderings are rejected);
* the exact whitespace-normalized signature of each of the eleven new
  theorems (so a changed conclusion, output bit, cost equation or
  hypothesis is rejected);
* that the stated bound is exactly `103` and is attained at `L = 17`
  (a weaker bound is rejected);
* twelve new built-in mutations for the cases above.

The repaired verifier reports

```
OK: 181179 checks passed (21 mutations rejected)
```

and all 13 probe mutations are now caught. The check count is cumulative
over the mutation replays (the mutation runs execute the checks up to the
point where they fail), as in the earlier packet verifiers.

**Limits.** It checks no proof term and no `Runs` derivation; the `lake
build` covers the Lean statements. The statement check is textual
(whitespace-normalized), not an elaborated-term comparison. It does not
check the `AssemblyP1.lean` registration list. The exhaustive parts
recompute the mathematics in Python and are tied to the Lean definitions
by the parsed text.

## Repairs

* **R1** (`docs/research/verify_506_guard_q21.py`): exact instruction
  sequences, exact theorem statements, the sharp cost bound and twelve
  built-in mutations; `16573/9` becomes `181179/21`. Mutation evidence in
  Section 8.
* **R2** (`docs/research/lean-506-guard-q21-506.md`): the status and the
  ledger's epistemic class cite this review; Section 3 describes the
  repaired verifier.
* **R3** (`docs/research/m2-gap-map-506.md`, E43): the `AUDIT` cites this
  review and the `AUDIT-STATUS` records its verdict; the entry stays
  `LABEL: OPEN`.
* New evidence:
  `docs/research/verify_506_guard_q21_review_instance.lean` (Section 5).

No Lean statement was changed.

## Verdict

Every packet item passes after the repairs. The `gateSmall` stage is a
genuine ten-plus-loop-plus-seven-plus-six instruction `Runs` derivation of
`10 * clog 2 L + 53` steps (at most `103` for `L <= 17`) whose output bit
is literally the `gateSmall` conjunct of `psiOK`'s `(S)` branch, with no
oracle, no unmodelled instruction, no cost-free step and no overflowing
intermediate; the `UMsmall` stage reuses q12's `(UM)` machine at exponent
`u - 3` within its hypotheses for `519` steps and returns the literal
`UMsmall` conjunct; the two helper identities are exact and non-vacuous;
every hypothesis is inhabited by a kernel-checked instance; the build is
clean and the eleven endpoints use only the three standard axioms; the
note and gap map keep E43 OPEN and mark the unfinished pieces; and the
verifier now checks the statements it claims to check. E43 stays OPEN:
`smallLinOK`, the `(S)` assembly and the short-circuit assembly of
`psiOK` are not refined.

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (verifier and documentation only, no Lean statement changes); every packet item passes after the repairs, and E43 stays OPEN.

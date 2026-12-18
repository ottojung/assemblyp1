# Independent Lean review of the `smallLinOK` comparison, `B_w` and threshold stages (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R4** (documentation, verifier and one
comment-only Lean docstring; no Lean statement changes) plus one new
kernel-checked evidence file,
[verify_506_guard_q22_review_instance.lean](verify_506_guard_q22_review_instance.lean).
Session 50, 2026-12-17, review branch
`research/506-s50-leanq22chk-20261217`, based on
`origin/research/506-s50-leanq22-20261217` (tip `c093acc2`) with
`origin/optimal-noisy` (`3e3d2c9b`) merged in.  `git merge-tree` of this
branch into `origin/optimal-noisy` reports no conflict.  Reviewed packet:
`AssemblyP1/Noisy5BLGuardRAM12.lean`, its twelve registrations in
`AssemblyP1.lean` (lines 2069-2080),
`docs/research/lean-506-guard-q22-506.md`,
`docs/research/verify_506_guard_q22.py` and the updated E43 gap-map entry.
The q21 half of the branch (`Noisy5BLGuardRAM11.lean`) is not re-reviewed
here; its review
[lean-506-guard-q21-review-506.md](lean-506-guard-q21-review-506.md) is
read only where q22 depends on it.  Exactly `epsilon = 1/20`; no other
noise rate is considered.  No milestone completion, `(GUARD)`, Theorem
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
output).  This review changes no goal and considers no other noise rate.

Accepted predecessors read first: the q17 packet
[lean-506-guard-q17-506.md](lean-506-guard-q17-506.md), the q18 packet
[lean-506-guard-q18-506.md](lean-506-guard-q18-506.md), the q19 packet
[lean-506-guard-q19-506.md](lean-506-guard-q19-506.md), the q20 packet
[lean-506-guard-q20-506.md](lean-506-guard-q20-506.md) with its review,
and the q21 packet [lean-506-guard-q21-506.md](lean-506-guard-q21-506.md)
with its review.  The clean operational model is
`AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`);
`Runs` has no oracle constructor and every primitive, `seq` dispatch,
loop test and empty-tail `skip` is charged.

## Verdicts

| Packet item | Verdict | Evidence |
|---|---|---|
| (1) `smallOK_eq_linPass` and `linCmp_runs`: `smallOK` is literally the per-word decision of `smallLinOK`; `d^2 (L n) <= t den^2` is exactly the `absLeSqrt` decision; the q20 block is used within its hypotheses; every intermediate word is covered | **PASS** | Section 1: `smallLinOK = decide (forall w in suppSmall, smallOK ... = true)` (`Noisy5BLGuardExact.lean:836-838`) and `psiOK`'s `(S)` slot is `smallConjOK (u+34)` whose third conjunct is exactly that `smallLinOK` (lines 850-852, 873-879); `smallOK = diffSmall.absLeSqrt tauLinSq`, `absLeSqrt = sqLe = decide (num^2 * t.den <= t.num * den^2)`; `t.num >= 0`, `d = num.natAbs`, `t.den = L n`, `den = diffSmall.den`, and `Int.ofNat_le` closes the cast comparison; `bndCmp_runs` is applied with `h1 : d*d < 2^w`, `h2 : d*d*(L n) < 2^w`, `h3 : t*den < 2^w`, `h4 : t*den*den < 2^w`, `hw1 : 1 < 2^w` from `smallFit`, and the block's largest intermediates are exactly these four products. |
| (2) `bsmallCode_runs` and `bsmallCode_cost_le` (`K = 10 * clog 2 ((2L+c-1)/c) + 19 <= 79` for `L <= 17`): the formula is the one `psiOK` uses; recompute the bound | **PASS** | Section 2: `Bsmall` is defined as `Nat.clog 2 ((2*L + countSmall - 1) / countSmall)` (`Noisy5BLGuardQ7.lean:151-152`) and `tauLin` uses exactly `Bsmall`; `bsmallPrep` costs `17 = 2*8+1`, `clogLoop` costs `10 * clog 2 x + 1` (`clogLoop_runs`), one `Runs.seq` dispatch gives `10 * clog 2 x + 19`; `x <= 2L <= 34 <= 2^6` gives `clog <= 6` and `K <= 79`, attained at `L = 17`, `c = 1` (`x = 34`, `clog 2 34 = 6`). |
| (3) `tauNumStage_runs` and `tauNum_fits` (`10^5 (c+1)(u+B)` at cost `11`, every word below `2^width` under the gate) and `linDenPrep_spec` against the definitions `psiOK` uses | **PASS** | Section 3: `tauLinSq.num = 10^5 ((c : Z)+1) ((u : Z)+B)` (`Noisy5BLGuardExact.lean:760-764`), `tauLinSq.den = L n`, `diffSmall.den = L n (2*56^(L-1))`; `tauNumPrep` is `[c+1, u+B, product, 100000, t := product*100000]`, five instructions, cost `11 = 2*5+1`; the five `tauNum_fits` conclusions are exactly the five `tauNumPrep_spec` word-fit hypotheses, with `c+1 <= Pw^2`, `u+B <= Pw^4`, `(c+1)(u+B) <= Pw^6`, `10^5 (c+1)(u+B) <= Pw^7 < 2^width` and `100000 < 2^width`; `linDenPrep_spec` computes `L n B2`, and `B2 = 2*56^(L-1)` makes that `diffSmall.den`.  Remarks: `tauNum_fits` does not use `hn` or `h17` (they are `_hn`, `_h17`), and `linDenPrep` has no registered `Runs` (spec only; the note's table now says so). |
| (4) Genuineness: a real `Runs` derivation, no oracle, no unmodelled instruction, no cost-free step; the prepared inputs are listed and the note/gap map say so | **PASS with repairs R2** | Section 4: `Runs` is an inductive over `skip`/`prim`/`seq`/`branch`/`loop` with every step counted (`CleanRAMMachine.lean:99-114`); the q22 programs contain only `imm`/`bin` instructions and q14's charged `clogLoop`; no `load`/`store`/`readBit`/`branch` is used and no `Runs` constructor is an oracle.  Prepared: `c = countSmall`, the read sums, `B2 = 2*56^(L-1)`, `d = |num|`, and (for `linCmp_runs`) the four register words `d`, `L n`, `t`, `den`; `t` and `den` are computed elsewhere in the module.  R2: the note's prepared-input list is now exact and its `STATUS` and the E43 quote list `B2`. |
| (5) Hypotheses of the new endpoints not stronger than needed and not vacuous | **PASS** | Section 5: [verify_506_guard_q22_review_instance.lean](verify_506_guard_q22_review_instance.lean) inhabits every hypothesis of `linCmp_runs`, `bsmallCode_runs` and `tauNumStage_runs` at concrete states; the four instance endpoints report only `[propext, Classical.choice, Quot.sound]`.  The only redundant hypotheses are `hn`/`h17` of `tauNumStage_runs` (unused by `tauNum_fits`), and they are satisfiable, so nothing is vacuous. |
| (6) Build and axioms: `lake build --wfail` clean for the module and for `AssemblyP1`; all twelve endpoints use only the three standard axioms; no `sorry`/`admit`/new axiom; proof-link and headline checkers pass | **PASS** | Section 6: `9383` jobs for the module (`Noisy5BLGuardRAM11` 18 s, `Noisy5BLGuardRAM12` 17 s) and `10063` jobs for `AssemblyP1`; all twelve endpoints report a subset of `[propext, Classical.choice, Quot.sound]`; the nine forbidden-declaration tokens are absent; `paper/test-proof-links.py` (12 tests), `scripts/check-headlines.py` (133 headline statements, 52 MainResults signatures) and `scripts/check-research-docs.py` pass. |
| (7) The note and gap map: E43 stays OPEN; the per-read `fhatInt` accumulation, `countSmall`, `d`, the `(S)` assembly and the short-circuit assembly are labelled not done; nothing is overclaimed | **PASS with repairs R2/R4** | Section 7: E43 keeps `LABEL: OPEN`, a `STATUS` beginning "E43 stays OPEN" and a `NOTE` to the q22 note; the note's table marks `(S)` assembly and the short-circuit assembly NOT DONE and claims only the three word-level stages.  R2/R4 update the review status and the prepared-input list; no claim is added. |
| (8) The verifier: rerun; exact parsing, not substring matching; not vacuous (at least 10 mutations, including statement-level ones) | **PASS with repairs R3** | Section 8: the packet verifier reruns `OK: 767 checks passed (13 mutations rejected)`; it parses instructions, code trees and statements exactly, but `tauNum_fits` was not pinned and neither were the aliases, the stage definitions, the length lemmas or the `AssemblyP1.lean` registration list.  A probe of 12 applicable mutations caught 3 and let 9 escape (including two `tauNum_fits` statement mutations, `tT -> rA`, `tCnt -> 27`, the three length lemmas and `linPass`'s `<=` -> `<`).  R3 pins them all and adds nine built-in mutations; it now reports `OK: 1126 checks passed (22 mutations rejected)`, and a second probe of 16 mutations is caught 15 times (the escape is q14's `clogLoop` cost, a predecessor outside this packet). |

## 1. `smallOK_eq_linPass` and `linCmp_runs` (item 1)

**The decision is literally the `smallLinOK` conjunct.**
`smallLinOK hn hL hL2 u g r` is
`decide (∀ w ∈ suppSmall hL g, smallOK hn hL hL2 u g w r = true)`
(`Noisy5BLGuardExact.lean:836-838`), and `psiOK`'s `(S)` slot is
`smallConjOK ... (u + 34)`, whose third `Bool` conjunct is that
`smallLinOK` (lines 850-852 and 873-879).  So the per-word predicate is
exactly `smallOK`, not a look-alike.  `SconjSmall`'s third conjunct is
`for w in suppSmall, |fhat_w - F_w| <= tau_w`, and `smallOK_iff` connects
the two through `Frac.absLeSqrt_iff`.

**The exact-fraction chain.**  `smallOK` is
`(diffSmall ...).absLeSqrt (tauLinSq ...)`; `Frac.absLeSqrt f t` is
`f.sqLe t` and `Frac.sqLe` is
`decide (f.num ^ 2 * (t.den : Z) <= t.num * (f.den : Z) ^ 2)`
(`Noisy5BLGuardExact.lean:99-100, 134`).  With
`linD = f.num.natAbs`, `linT = t.num.natAbs`,
`linDen = f.den`, `t.den = L*n` (by `rfl`; `tauLinSq`'s denominator is
`L * n`), and `t.num >= 0` (`tauLinSq_num_nonneg`), the two sides are:

* `f.num ^ 2 = (linD : Z) ^ 2` (`Int.natAbs_pow_two`), and squaring makes
  the sign of `f.num` irrelevant;
* `t.num = (linT : Z)` (`Int.natAbs_of_nonneg`), so no `natAbs` remains on
  the threshold side;
* there is no rounding: `Frac` is an exact pair `num/den` with `den > 0`,
  so `sqLe` is the integer comparison of the two cross products.

`linPass` is `decide (linD^2 * (L n) <= linT * linDen^2)`, and the proof
of `smallOK_eq_linPass` closes the equivalence `hiff` by rewriting those
three facts and applying `Int.ofNat_le` (the `show` exposes both sides as
literal `Nat` casts).  Both cross products are nonnegative, so `decide`
on the `Nat` comparison is the same as on the `Z` one.

**The reused block is within its hypotheses.**  `bndCmp` is the seven
instruction block `d*d, *n, t*den, *den, lt, eq, add`
(`Noisy5BLGuardRAM7.lean:293-300`) and `bndCmp_runs` requires
`h1 : d*d < 2^w`, `h2 : d*d*n < 2^w`, `h3 : t*den < 2^w`,
`h4 : t*den*den < 2^w`, `hw1 : 1 < 2^w`.  `linCmp_runs` instantiates it
with `d := linD`, `n := L*n`, `t := linT`, `den := linDen` and supplies:

* `h2` and `h4` directly from `smallFit`'s cross-product bounds
  (`hcross1` at `t.den = L n`, `hcross2`);
* `h1` and `h3` by monotonicity, since `L*n >= 1` and `den >= 1`;
* `hw1` from `35 <= W n L`.

**Every intermediate word is covered.**  The executed values are
`d*d`, `d*d*(L n)`, `t*den`, `t*den*den`, the two comparison bits (each
`<= 1`) and their sum (`<= 1`).  The four products are bounded by
`smallFit` (`< 2^width`), the bits and the sum by `1 < 2^width`; hence
every word written is below `2^width` and no operation wraps.  The
output bit is `(if smallOK ... then 1 else 0)` by `smallOK_eq_linPass`
through `if_eq_if`.

## 2. `bsmallCode_runs` and `bsmallCode_cost_le` (item 2)

**The formula is the one `psiOK` uses.**  `Bsmall hL g w` is defined as
`Nat.clog 2 ((2 * L + countSmall hL g w - 1) / countSmall hL g w)`
(`Noisy5BLGuardQ7.lean:151-152`), which is `clog 2 (ceil (2L/c))` for
`c = countSmall >= 1`; `Bsmall_eq_clog` is that definition by `rfl`, and
`tauLin`'s threshold contains exactly this `Bsmall` (`Q7:155-157`).  Off
the support `c = 0` the value is irrelevant, and the stage assumes
`0 < c` (the support case).

**The derivation.**  `bsmallPrep` is eight instructions: constants `2`,
`1`, then `2L`, `+c`, `-1`, `/c`, `c := 0` for the counter and
`cond := 1 < x`.  `bsmallPrep_spec` proves all register effects from
`c > 0`, `c <= L`, the register hypotheses and the word fits
`3L+1 < 2^w`, `1 < 2^w`; the bound `3L+1` covers the largest intermediate
`2L + c <= 3L`.  Then `clogLoop_runs` is applied with `ClogInv`,
`T = clog 2 x`, `x+1 < 2^w` from `x <= 2L`, and `hXw`, `h1w`.  The costs
are `17 = 2*8+1` for the block, `10 * clog 2 x + 1` for the loop, and one
`Runs.seq` dispatch: `1 + 17 + (10 clog + 1) = 10 clog + 19`.

**The bound.**  `div_bsmall_le` gives `x = (2L+c-1)/c <= 2L`; for
`L <= 17`, `x <= 34 <= 2^6`, so `clog 2 x <= 6` and `K <= 79`.  It is
attained at `L = 17`, `c = 1`: `x = 34` and `clog 2 34 = 6` (34 -> 17 ->
9 -> 5 -> 3 -> 2 -> 1).  The hypothesis `c <= L` is what lets the prep
block bound `2L + c`; `c <= L` holds for `c = countSmall`.

## 3. `tauNumStage_runs`, `tauNum_fits`, `linDenPrep_spec` (item 3)

**The threshold numerator is the one `psiOK` uses.**  `tauLinSq`'s
numerator is `10^5 * ((countSmall : Z) + 1) * ((u : Z) + Bsmall)`
(`Noisy5BLGuardExact.lean:760-764`).  `tauNumPrep` is five instructions
computing `c+1`, `u+B`, their product, the constant `100000`, and
`t := product * 100000`; its block costs `11 = 2*5+1`.
`tauNumPrep_spec` proves the register value `10^5 (c+1)(u+B)` from five
word-fit hypotheses.  `tauNumStage_runs` supplies them from
`tauNum_fits` and concludes `regVal t tT = (tauLinSq ...).num`.  The
conclusion is elaborated at `Z` (Lean coerces the `Nat` register value
up); since `num >= 0` and the register is a word, this is the same as the
`Nat` equality.

**Every intermediate word.**  The five values are `c+1`, `u+B`,
`(c+1)(u+B)`, `100000` and `(c+1)(u+B)*100000`.  Under the gate:
`c+1 <= Pw^2`, `u+B <= Pw^4`, so the product is `<= Pw^6`, and
`10^5` times it is `<= Pw^7 < 2^width` (`pw_pow_lt_width`, `7 < 16`);
`100000 < 2^width` from `Thresholds_fit`.  Hence the five conclusions of
`tauNum_fits` are exactly the five hypotheses of `tauNumPrep_spec`, each
intermediate included.  `hn` and `h17` are not used (they are `_hn`,
`_h17`); that is redundant packaging, not a defect, and the instance file
inhabits them.

**The denominator.**  `linDenPrep` is two instructions
`den := L*n; den := den*B2`.  `linDenPrep_spec` proves
`regVal (execBlock linDenPrep s) tDen = L*n*B2` from `L*n < 2^w` and
`L*n*B2 < 2^w`.  With `B2 = 2*56^(L-1)` this is exactly `diffSmall.den`
(`Noisy5BLGuardExact.lean:743`).  It is an `execBlock` specification, not
a registered `Runs`: `block_runs` would give `Runs (block linDenPrep) s
(execBlock linDenPrep s) 5` immediately, but no such theorem is stated.
The note's runtime table now marks this.

## 4. Genuineness and prepared inputs (item 4)

`Runs` is an inductive with constructors `skip`, `prim`, `seq`, `yes`,
`no`, `done`, `more` (`CleanRAMMachine.lean:99-114`): there is no oracle
constructor, a primitive instruction costs one, a `seq` dispatch costs
one, a loop test costs one and the empty tail is a charged `skip`.
`block_runs` is proved from these constructors (`2k+1` for `k`
instructions) and `clogLoop_runs` from `Runs.more`/`Runs.done`.

* `linCmp_runs` is `Runs (block bndCmp)` from `block_runs`: real `imm`
  and `bin` instructions only.
* `bsmallCode_runs` is `Runs.seq` of `block_runs bsmallPrep` and
  `clogLoop_runs`: real instructions plus q14's charged loop.
* `tauNumStage_runs` is `Runs (block tauNumPrep)` from `block_runs`.

No program uses `load`, `store`, `readBit` or `branch`, and no step is
cost-free.  What is prepared rather than computed: the multiplicity
`c = countSmall`, the read sums (positive and negative parts; not used in
Lean yet), the constant `B2 = 2*56^(L-1)`, the absolute numerator `d`,
and, for `linCmp_runs`, the four register words `d`, `L n`, `t`, `den`
(the latter two are outputs of `tauNumStage_runs` and `linDenPrep_spec`
elsewhere).  The note and the E43 `STATUS` say so after R2/R4.

## 5. Hypotheses of the new endpoints (item 5)

[verify_506_guard_q22_review_instance.lean](verify_506_guard_q22_review_instance.lean)
uses `(N, LL, U) = (220000000, 2, 7)`, for which
`10^7 * 2 * (7 + 1 + 3) = 220000000` exactly saturates the gate and
`width N LL = 576`.  It builds:

* `stCmp`: registers `rD = linD`, `rN = L n = 440000000`, `rT = linT`,
  `rDen = linDen`.  Each fits because `smallFit` bounds it by
  `Pw^a` (`a = 6, 4, 7` and `1` for `L n`) and `Pw^a < 2^width` for
  `a < 16`.  `linCmp_runs` then gives the `15`-step `Runs` and the
  `smallOK` bit.
* `stTau`: registers `tCnt = countSmall`, `tOne = 1`, `tU = U`,
  `tB = Bsmall`; the fits are `countSmall <= L`, `Bsmall <= 3L+3` and
  `U <= 2^35 <= Pw`.  `tauNumStage_runs` then gives the `11`-step
  `Runs` and `tauLinSq.num`.
* `stB` at word width `3`: `bL = 2`, `bCnt = 1`.  `bsmallCode_runs` gives
  `K = 10 * clog 2 4 + 19`; the file also derives the numeral form
  `Runs bsmallCode stB t 39` and `regVal t bC = 2`.

Nothing large is evaluated: `linD`, `linT`, `linDen`, `countSmall` and
`Bsmall` stay symbolic in the register file and are only bounded, never
unfolded; no `Finset` over `Fin N` and no `List.ofFn` is reduced.  The
four instance endpoints report only `[propext, Classical.choice,
Quot.sound]`.

## 6. Build and axioms (item 6)

With the local `.lake` (build copied from the shared checkout, packages
symlinked read-only, `LEAN_NUM_THREADS=2`, one build at a time):

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM12`: completed
  (`9383` jobs; `Noisy5BLGuardRAM11` built in 18 s and
  `Noisy5BLGuardRAM12` in 17 s after the cached dependencies replayed).
* `lake build --wfail AssemblyP1`: completed (`10063` jobs).

`#print axioms` of the twelve registrations in `AssemblyP1.lean`
(lines 2069-2080):

```
smallOK_eq_linPass   [propext, Classical.choice, Quot.sound]
linPass_bit          [propext, Classical.choice, Quot.sound]
linCmp_runs          [propext, Classical.choice, Quot.sound]
div_bsmall_le        [propext, Classical.choice, Quot.sound]
Bsmall_eq_clog       [propext, Classical.choice, Quot.sound]
bsmallPrep_spec      [propext, Classical.choice, Quot.sound]
bsmallCode_runs      [propext, Classical.choice, Quot.sound]
bsmallCode_cost_le   [propext, Classical.choice, Quot.sound]
tauNumPrep_spec      [propext, Classical.choice, Quot.sound]
linDenPrep_spec      [propext, Classical.choice, Quot.sound]
tauNum_fits          [propext, Classical.choice, Quot.sound]
tauNumStage_runs     [propext, Classical.choice, Quot.sound]
```

Each is a subset of `[propext, Classical.choice, Quot.sound]`.  No
`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
`extern`, `implemented_by` or `opaque` occurs in the module (the verifier
checks all nine tokens).  `paper/test-proof-links.py` passes (12 tests),
`scripts/check-headlines.py` passes (133 headline statements, 52
MainResults signatures, all linked) and `python3
scripts/check-research-docs.py` passes.

## 7. The note and the gap map (item 7)

E43 keeps `LABEL: OPEN`, a `NOTE` citing
[lean-506-guard-q22-506.md](lean-506-guard-q22-506.md) §2. Runtime, and a
`STATUS` beginning "E43 stays OPEN".  The note's table marks the
per-support-word `smallLinOK` item PARTIAL, the `(S)` assembly and the
short-circuit assembly NOT DONE, and names the missing pieces: the
per-read accumulation of `fhatInt`, the multiplicity `countSmall`, the
absolute numerator `d`, the constant `B2`, the `(S)` conjunction and the
short-circuit assembly of `psiOK`.  Nothing is claimed beyond the three
word-level stages: no `(S)` bit, no whole-guard `Runs`, no whole-guard
runtime, no general lower bound.

R2 updates the note (review status, verifier section, `linDenPrep`
remark, prepared-input list, ledger).  R4 updates the E43 entry: `AUDIT`
cites this review, `AUDIT-STATUS` records its verdict, `STATUS` is the
note's current `STATUS`; `LABEL` stays `OPEN`.

## 8. The verifier (item 8)

The packet verifier reruns `OK: 767 checks passed (13 mutations
rejected)`.  What it checked exactly before R3: the q14/q20 register
tables, the parsed instruction lists and code tree, the immediates, the
register disjointness of each block, the block costs recomputed from the
parsed lengths, the full declarations of eleven endpoints, the
arithmetic bounds exhaustively for `2 <= L <= 17` and `1 <= c <= L`, the
nine forbidden tokens, and thirteen built-in mutations.

**What it did not check.**  A probe harness (importing the verifier and
calling `verify_text` on one textual mutation at a time) applied 12
mutable cases; 3 were caught and 9 escaped:

* `tauNum_fits`' `_h17 : L ≤ 17` to `L ≤ 16`;
* `tauNum_fits`' last conjunct `<` to `<=`;
* the alias `tT` redirected from `rT` to `rA`;
* the alias `tCnt` changed from `bCnt` to `27`;
* `bsmallPrep_length`, `tauNumPrep_length` and `linDenPrep_length`
  changed by one;
* `linPass`'s comparison `<=` to `<`;
* `linT`'s `num.natAbs` to `num`.

The reason is that only the eleven endpoint declarations were pinned;
`tauNum_fits` was missing, and the aliases, definitions and length lemmas
were unchecked.

**Repair R3.**  The verifier now additionally checks:

* the full declaration of `tauNum_fits` (the twelfth endpoint);
* the full declaration and body of `linD`, `linT`, `linDen` and
  `linPass`;
* the three length lemmas;
* that every local alias resolves to the same register index as its
  pinned target (and that the alias set is unchanged);
* the exact ordered list of `#print axioms AssemblyP1.Noisy5BLGuardRAM12.*`
  registrations in `AssemblyP1.lean`.

Nine built-in mutations were added for these cases (plus a dropped
registration in `main`).  The repaired verifier reports

```
OK: 1126 checks passed (22 mutations rejected)
```

A second probe applied 16 mutations (the former escapes that still
apply, plus statement, cost, registration and q20 changes) and catches
15; the only escape is the q14 `clogLoop` cost equation, which the
verifier takes as a named atom because q14 is a reviewed predecessor
outside this packet.

**Limits.**  It checks no proof term and no `Runs` derivation; `lake
build` covers the Lean statements.  The statement pin is textual
(whitespace-normalized), not an elaborated-term comparison, and it is a
snapshot: it detects changes, it does not judge their meaning.  The
exhaustive arithmetic parts recompute the mathematics in Python and are
tied to the Lean definitions by the parsed text.

## Repairs

* **R1** (`AssemblyP1/Noisy5BLGuardRAM12.lean`, comment only): the module
  docstring said the `B_w` stage costs `10 * clog + 17` (at most `77`);
  the theorem is `10 * clog + 19` (at most `79`).  It also named a
  nonexistent `linDenStage_runs` and said the denominator is `L n`; it
  now names `linDenPrep_spec` and the denominator `L n (2 * 56^(L-1))`.
  No statement or proof text changed.
* **R2** (`docs/research/lean-506-guard-q22-506.md`): the status and the
  ledger's epistemic class cite this review; Section 3 describes the
  repaired verifier; the runtime table marks `linDenPrep` as spec-only;
  the prepared-input list is exact and the `STATUS` names `B2`.
* **R3** (`docs/research/verify_506_guard_q22.py`): pins for
  `tauNum_fits`, the aliases, the four stage definitions, the three
  length lemmas and the registration list, plus nine built-in mutations;
  `767/13` becomes `1126/22`.
* **R4** (`docs/research/m2-gap-map-506.md`, E43): the `AUDIT` cites
  this review, the `AUDIT-STATUS` records its verdict, and the `STATUS`
  is the note's current one; the entry stays `LABEL: OPEN`.
* New evidence:
  `docs/research/verify_506_guard_q22_review_instance.lean` (Section 5).

No Lean statement was changed.

## Verdict

Every packet item passes after the repairs.  The per-support-word decision
`smallOK` is literally the conjunct of `smallLinOK`, and its `absLeSqrt`
test is exactly the word comparison `d^2 (L n) <= t den^2` that the reused
q20 block executes at cost `15` with no unwrapped intermediate; the
constant `B_w` is the one `tauLin` uses, computed from the multiplicity at
cost `10 * clog + 19 <= 79`; the threshold numerator and denominator words
are the exact `tauLinSq.num` and `diffSmall.den`, computed at cost `11`
(and `5`, spec only) with every intermediate proved below `2^width`; every
program is a genuine charged `Runs` derivation; every hypothesis is
inhabited by a kernel-checked instance; the build is clean and the twelve
endpoints use only the three standard axioms; the note and gap map keep
E43 OPEN and mark the unfinished pieces; and the verifier now checks the
statements it claims to check.  E43 stays OPEN: the per-read `fhatInt`
accumulation, `countSmall`, `d`, `B2`, the `(S)` assembly and the
short-circuit assembly of `psiOK` are not refined.

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (documentation, verifier and one comment-only Lean docstring; no Lean statement changes); every packet item passes after the repairs, and E43 stays OPEN.

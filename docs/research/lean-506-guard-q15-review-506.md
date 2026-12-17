# Independent Lean review of the `(Q)` stage packet (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R2** (documentation only; R1 and R2 in the
packet note) plus one new kernel-checked evidence file,
[verify_506_guard_q15_review_instance.lean](verify_506_guard_q15_review_instance.lean).
Session 50, 2026-12-17, review branch
`research/506-s50-leanq15chk-20261216`, based on
`origin/research/506-s50-leanq15-20261216` (tip `3fae82a3`), with the current
`origin/optimal-noisy` (`1dcd3426`) merged in (merge commit `b7a4cd12`,
clean, both sides of every gap-map entry kept). Reviewed packet: the q15 diff
of that branch, commits `81ffd924` (per-group body segments), `1e3e22fa`
(`card*sqs` sum), and `f9ac5eff` (note, finite verifier, registration and
E43 gap-map update): `AssemblyP1/Noisy5BLGuardRAM5.lean`, its registration
in `AssemblyP1.lean`, `docs/research/lean-506-guard-q15-506.md`,
`docs/research/verify_506_guard_q15.py` and the E43 gap-map entry.
Exactly `epsilon = 1/20`; no other noise rate is considered. No milestone
completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime theorem or general
lower bound is claimed, and E43 remains OPEN.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). This review changes no goal and considers no other noise rate.

Accepted predecessors read first:
[lean-506-guard-q14-506.md](lean-506-guard-q14-506.md) and its
[review](lean-506-guard-q14-review-506.md),
[lean-506-guard-q13-506.md](lean-506-guard-q13-506.md),
[lean-506-guard-q12-506.md](lean-506-guard-q12-506.md),
[lean-506-guard-q11-506.md](lean-506-guard-q11-506.md),
[lean-506-guard-q10-506.md](lean-506-guard-q10-506.md) and
[lean-506-guard-q9-506.md](lean-506-guard-q9-506.md) (the corrected
accounting charges for the uncovered stages).

## Item verdicts

| Packet item | Verdict | Evidence |
|---|---|---|
| (1) `qPre_runs` (45-step prelude computing `G = 6u+25`, `half = 3u+13`, `T = 49 L^2 (u+2)`, table pointer, remaining groups, passing count): a genuine `Runs` derivation of that fixed code in the `CleanRAMMachine` model (no hidden oracle, no instruction outside the model, no cost-free step); every computed value exactly as stated; no modular wrap under the stated hypotheses | **PASS** | Section 1: `qPreCode` is a term of the inductive `Code` built from `block`s; `qPre_runs` is `Runs.seq h1 (Runs.seq h2 (Runs.seq h3 (Runs.seq h4 h5)))` with block costs `11, 9, 7, 7, 7` and cost `1+11+(1+9+(1+7+(1+7+7))) = 45`. Each block is a `block_runs` instance (`2k+1`); the `Runs` inductive has no oracle constructor and every primitive, `seq` and loop dispatch is charged. Values: `G = 6u+25`, `half = 3u+13`, `T = 49 L^2 (u+2)`, `ptr = base`, `rem = G`, `count = 0`, all with explicit `< 2^width` guards from `QFits`. |
| (2) The eight per-group body segments, each with a `Runs` derivation, costs summing to 112 per group: each derivation, value and cost; and whether the segments really chain (end state of one meets the start hypotheses of the next), or precisely what is still missing for `qBody_runs` | **PASS with repairs R2** | Section 2: all eight derivations are genuine `block_runs` instances with exact final values (`21+17+15+5+15+5+17+17 = 112`). The chaining analysis finds: the pointer chain `qSeg1a -> qSeg1b` works; the next segments need bound facts (`s_i <= Pw`, `q_i <= Pw^2`, `card <= Pw`) that no segment produces, two start hypotheses (`qSeg4` `a <= Pw^4`, `qSeg5` `T <= Pw^4`) are **not** derivable from the preceding outputs (the outputs give `Pw^5`), `qSeg5` needs loop invariants and has no preservation postcondition, and the flat `qBody` versus nested segments needs a cost reconciliation. R2: the note's "112 steps per group" is the plain sum of eight separate block costs, not a composed cost (nested `Runs.seq` is 119, the flat block is 105, a loop iteration adds 1). |
| (3) QFits: the word-fit bundle really proved from the gate and with the right hypotheses | **PASS** | Section 3: `QFits` has exactly seven fields and `qFits_of_gate` builds it from `gate_facts hgate hL hu` with `hL : 2 <= L`, `hu : 3 <= u` -- the gate's own side conditions as `psiOK` uses them. `hW : 35 <= W`, `hP2 : 2 <= Pw`, `hlt : k < 16 -> Pw^k < 2^width`, `hnP/hLP/huP/hNLP`. Every field except `hNLP` is used in the module; the largest power index used is 9, so `k < 16` is generous. `qFits_instance : QFits 140000000 2 3` in the instance file shows the bundle is inhabited. |
| (4) Build and axioms: `lake build --wfail` clean for the module and for `AssemblyP1`; `#print axioms` of every new registered endpoint only `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit` or new axiom; proof-link and headline checkers pass | **PASS** | Section 4: `lake build --wfail AssemblyP1.Noisy5BLGuardRAM5` succeeded (9376 jobs, 14 s on replay) and `lake build --wfail AssemblyP1` succeeded (10056 jobs), with `LEAN_NUM_THREADS=2` and one build at a time. The three registered endpoints `qPre_runs`, `qSeg2a_runs`, `qSeg5_runs` (`AssemblyP1.lean:2009-2011`) each report exactly `[propext, Classical.choice, Quot.sound]` in the build log. No `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`/`extern`/`implemented_by`/`opaque` in the module. `paper/test-proof-links.py` (12 tests, OK), `scripts/check-headlines.py` (133 headlines, 52 MainResults signatures, all linked), `scripts/check-research-docs.py` (pass). |
| (5) Layout hypotheses: a small kernel-checked instance file inhabiting the hypotheses of `qPre_runs` and of at least two body segments for a concrete state | **PASS** | Section 5: new [verify_506_guard_q15_review_instance.lean](verify_506_guard_q15_review_instance.lean) builds `instState` and proves the `regVal` hypotheses, then applies `qPre_runs` (`Runs qPreCode ... 45` with `QPreInv ... 43 ...` at `(n,L,u,base) = (140000000,2,3,1000)`), `qSeg1a_runs` (21 steps, five zero table words, pointer `1000 -> 1005`) and `qSeg2a_runs` (15 steps, letter sums `1,2,3,4`, `rX = 30`). Each `#print axioms` reports only the three standard axioms. |
| (6) The note and gap map: E43 stays OPEN; the composed `qBody_runs`, the `G_Q`-group loop, the median bit, the `groupOK` bridge, `(BND)`, `(S)` and the assembly labelled not done; the prepared-input sense of the per-group table words stated plainly | **PASS with repairs R1** | Section 6: E43 keeps `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; the note's table and Section 2 mark the list, loop, median bit, `groupOK` bridge, `(BND)`, the `(S)` branch and the assembly NOT DONE / not refined; Section 1 "Input layout" and the module docstring say plainly that the per-group statistics are *prepared in memory* (the table is a hypothesis, not computed by this program); the q9 `16u+64` charge is correctly described as an accounting charge, not a proved cost. R1: the status block and ledger said "no independent review yet"; they now cite this review. |
| (7) The verifier: rerun it; its 106 checks test the stated claims and are not vacuous | **PASS** | Section 7: rerun gives exactly `OK: 106 checks passed (registers: 32, prelude cost: 45, body cost: 112)`. Five mutations of the module (duplicate register index, shortened `qSeg2a`, unmodelled `.jump`, an injected `sorry`, an extra `qPre4` instruction) each make it fail; the original passes. Limits: it checks no proof term, no register values and no `Runs` statement, and it recomputes `qPreCode`'s cost from its own nesting formula rather than parsing `qPreCode`; the build covers those. |

## 1. The prelude (item 1)

**A real program, a real derivation.** `qPreCode` is
`.seq (block qPre1) (.seq (block qPre2) (.seq (block qPre3a) (.seq (block qPre3b) (block qPre4))))`,
a term of the inductive `Code` of `AssemblyP1/CleanRAMMachine.lean`, and
`qPre` is the flat concatenation of the same five lists
(`qPre_eq_segments`, lengths `5+4+3+3+3 = 18`). `Runs` is the operational
relation of `CleanRAMMachine` with constructors `skip`, `prim`, `seq`,
`branch` and `loop`; there is no oracle constructor, and every dispatch,
including the loop test, costs one. `qPre1_runs`-`qPre4_runs` are
`block_runs` instances (`block` of `k` instructions costs `2k+1`, i.e. one
step per instruction plus one `seq` per instruction), and `qPre_runs`
composes them: `45 = 1+11+(1+9+(1+7+(1+7+7)))`. Nothing is assumed about
the cost.

**Every value is exactly as stated.** `qPre1` computes
`rG = (6 * u) + 25` (`imm 1`; `imm 6`; `mul rG rT2 rU`; `imm 25`;
`add rG rG rT2`), `qPre2` computes `rHalf = (3 * u) + 13`, `qPre3a`
computes `rT = L * L` and `rT2 = u + 2`, `qPre3b` computes
`rT = ((L * L) * 49) * (u + 2) = 49 * L^2 * (u + 2)` (`ring`), and `qPre4`
sets `rPtr = base`, `rRem = rG`, `rCount = 0`. `QPreInv` records all
eleven facts.

**No modular wrap.** Every `mul`/`add` argument comes with an explicit
`< 2^width` fact discharged from `QFits`: `6u, 3u <= Pw^2`, `u+2 <= Pw^2`,
`L^2 <= Pw^2`, `T <= Pw^5` (`hlt 5`, `5 < 16`), `49 * L^2 <= Pw^3`. The
word operations are then the exact `Nat` operations (`bin_mul_val`,
`bin_add_val`), not truncated ones.

**Hypotheses.** `qPre_runs` takes `hf : QFits n L u` and the four input
register values `hN, hLr, hU, hBase`; the four inputs are preserved by
`preserves_of_dests` + `decide` frame conditions. `n >= 1` is not needed by
the prelude itself; it enters only through the gate-derived `QFits`.

**One interface nuance.** `qPre_runs` proves `Runs qPreCode` (45), while
`qCode`'s prelude is the flat `block qPre` (block cost 37). The state
bridge is `execBlock_take_drop` (`Noisy5BLGuardRAM2`), but the `Runs` costs
differ, so `qCode_runs` must be stated against one of the two forms; this
is part of the not-yet-proved composition, not an error.

## 2. The eight segments (item 2)

**Each derivation.** Every `qSeg*_runs` is a `block_runs` instance
(`2k+1` steps for `k` instructions), with the intermediate register values
tracked through `bin_add_val`, `bin_mul_val`, `bin_sub_val`, `bin_lt_val`,
`load_val` and `regVal_carry`/`regVal_carry'`. No step is cost-free and no
instruction is outside the model.

| Segment | Length | Cost | Established values |
|---|---|---|---|
| `qSeg1a` | 10 | 21 | `card, s0..s3` from memory; `ptr = p+5` |
| `qSeg1b` | 8 | 17 | `q0..q3` from memory; `ptr = p+4` |
| `qSeg2a` | 7 | 15 | `X = ((s0^2+s1^2)+s2^2)+s3^2` |
| `qSeg2b` | 2 | 5 | `X = 300 * sx`, `T2 = 300` |
| `qSeg3a` | 7 | 15 | `A = ((card q0 + card q1) + card q2) + card q3` |
| `qSeg3b` | 2 | 5 | `A = 300 * sa`, `T2 = 300` |
| `qSeg4` | 8 | 17 | `c2 = card^2`, `B = (c2 L) 29 + X`, `D = (A-B)^2`, `lhs = D^2 n` |
| `qSeg5` | 8 | 17 | `c4 = c2^2`, `den = c4 * 90000`, `rhs = den * T`, bit `= not (rhs < lhs)`, `count += bit`, `rem -= 1` |

Sum: `112`.

**Cost as a composition (R2).** The `112` is the plain sum of the eight
separate block costs. Composing them with `Runs.seq` would cost
`112 + 7 = 119` (one dispatch per `seq`); running `qBody` as a single block
of 52 instructions costs `2*52+1 = 105`; each loop iteration adds one more
(`Runs.loop` costs `1 + body + rest`). The note's "112 steps per group
(and the intended loop dispatches add one per group)" therefore understates
the dispatch overhead; R2 repairs the wording.

**The comparison is semantically the right one.** With
`num = A - B = groupDiff.num`, `den' = c2^2 * 90000 = 9*10^4 card^4 = (300 card^2)^2 = groupDiff.den^2`
and `T = 49 L^2 (u+2)`, the program's bit is
`lhs <= rhs` i.e. `D^2 n <= T den'^2`. When `A <= B` the saturated `D` is
`0` and both `groupOK`'s `leZero` branch and the bit are true; when `A > B`,
`D = A - B = num` exactly and the bit is `num^2 n <= 49 L^2 (u+2) den^2`.
This matches `Frac.leSqrt` (`f.leZero || f.sqLe t`) of
`groupDiff`/`tauQSq`. What is missing is only the formal bridge
`groupBit_eq`, which the note labels not done. `qFin`'s
`OK = (half <= count)` with `half = G/2+1` likewise matches
`qConjOK`'s `decide (GQ u / 2 + 1 <= #{...})` (`GQ u = 6u+25`); `qFin_runs`
is not proved.

**What is still missing for `qBody_runs`.** The segments establish values,
but the bound hypotheses that the next segment needs are not part of any
preceding conclusion:

1. `qSeg1a -> qSeg1b`: chains. The pointer is `p+5`, `rOne = 1` is kept by
   `AgreeExcept`, the memory reads are at `p+5..p+8`, `p+9 < 2^w` gives the
   address bound, and the loaded values are `< 2^w` by the load hypotheses.
2. `qSeg1a/qSeg1b -> qSeg2a`: the values `s_i` are available, but
   `b_i : s_i <= Pw` is not: `qSeg1a` only proves `s_i < 2^w` for the
   memory words. This needs a table predicate `QTabMem` bounding the nine
   words by `Pw` powers (the prepared-input sense), which does not exist.
3. `qSeg1b -> qSeg3a`: `card` and `q_i` are available, but
   `bc : card <= Pw` and `q_i <= Pw^2` are missing for the same reason.
4. `qSeg2a -> qSeg2b`, `qSeg3a -> qSeg3b`: `bx : sx <= Pw^3` and
   `ba : sa <= Pw^4` are derivable from the table bounds (`hf.sum4Le`,
   `hf.add4Le3`) but are not returned; the caller must re-derive them.
5. `qSeg2b -> qSeg4`: `bx : x <= Pw^4` is derivable (`x = 300 sx`,
   `300 <= Pw`, `sx <= Pw^3`).
6. `qSeg3b -> qSeg4`: **not derivable.** `qSeg3b` returns
   `a = 300 * sa` with `sa <= Pw^4`, hence `a <= Pw^5`, while
   `qSeg4_runs` requires `ba : a <= Pw^4`. The internal estimates of
   `qSeg4` fit a `Pw^5` input (`D <= Pw^5`, `D^2 <= Pw^10`, `lhs <= Pw^11`,
   all indices `< 16`), so the fix is to widen the hypothesis (or to bound
   the table words more tightly), not to distrust the proof.
7. `qPre/qSeg4 -> qSeg5`: **`hT4 : T <= Pw^4` is not derivable.**
   `T = 49 L^2 (u+2) <= Pw * Pw^2 * Pw^2 = Pw^5`; again the internal
   estimate (`rhs <= Pw^10`) fits. `hlhs : lhs <= Pw^9` is derivable from
   `D <= Pw^4` and `n <= Pw`; `hc2 : c2 <= Pw^2` from `card <= Pw`.
8. `qSeg5`: `hcount/hrem : <= Pw^2` are loop invariants, not per-group
   facts, and `qSeg5_runs` returns no `AgreeExcept`, so preservation of
   the registers the next iteration relies on is not stated.
9. Flat versus nested: `qLoop` runs `block qBody` while the segments are
   separate `Code` terms; the state bridge is `execBlock_take_drop`, but the
   `Runs` costs must be reconciled (105 versus 119).

So `qBody_runs` is missing more than a type: a `QTabMem` bound predicate,
two widened start hypotheses (`qSeg4` `ba`, `qSeg5` `hT4`), bound
propagation from the segments' outputs, loop invariants, a `qSeg5`
preservation postcondition, and the flat/nested bridge. None of this is
claimed in the note, which says the composition is not proved.

## 3. QFits (item 3)

`QFits n L u` is a structure with seven fields: `hW : 35 <= W n L`,
`hP2 : 2 <= Pw n L`, `hlt : forall k, k < 16 -> Pw n L ^ k < 2 ^ (width n L)`,
`hnP : n <= Pw`, `hLP : L <= Pw`, `huP : u <= Pw`, `hNLP : n * L <= Pw`.
`qFits_of_gate` obtains them from `gate_facts hgate hL hu` (which returns
`35 <= W`, `0 < n`, `n, L, nL, u <= Pw` and `2^35 <= Pw`) plus
`pw_pow_lt_width hk (0 < W)`. The hypotheses `hL : 2 <= L`, `hu : 3 <= u`
are exactly the gate's side conditions used when `psiOK` applies the gate,
so they are the right ones. `hNLP` is unused in this module (kept for later
stages); the other six are used. The instance file proves
`QFits 140000000 2 3`, so the bundle is not vacuous.

## 4. Builds, axioms, forbidden constructs (item 4)

Environment: `billy-dev`, Lean `v4.34.0` from `lean-toolchain`,
`LEAN_NUM_THREADS=2`, one Lean build at a time, all foreground. Per the
packet, `.lake/build` and `.lake/config` were copied from
`/home/lubko/ap1-506/check` and `.lake/packages` was symlinked read-only to
that source; Mathlib was not rebuilt; `/workspace` had 16 GB free before
the copy (above the 6 GB floor). The copied `.lake` is deleted after this
review.

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM5` -- success,
  `Built AssemblyP1.Noisy5BLGuardRAM5 (14s)`, `Build completed successfully
  (9376 jobs)`, no `error:` line.
* `lake build --wfail AssemblyP1` -- `Build completed successfully
  (10056 jobs)`, no `error:` line.

The three registered `#print axioms` entries (`AssemblyP1.lean:2009-2011`)
report exactly `[propext, Classical.choice, Quot.sound]`: `qPre_runs`,
`qSeg2a_runs`, `qSeg5_runs`. A scan of `AssemblyP1/Noisy5BLGuardRAM5.lean`
finds no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
`extern`, `implemented_by` or `opaque`; its `set_option`s are
`autoImplicit false` and heartbeat/rec-depth limits only.

Checkers: `paper/test-proof-links.py` (12 tests, `OK`),
`scripts/check-headlines.py` (133 headline statements, 52 MainResults
signatures, all linked), `scripts/check-research-docs.py` (pass).

## 5. The instance file (item 5)

[verify_506_guard_q15_review_instance.lean](verify_506_guard_q15_review_instance.lean)
defines `regs`/`instState` with the inputs, the table base, the pointer,
the constant one and the four letter sums in the register file (empty
memory, empty bit tape), proves `n_lt_width` from `nL_le_word`, and proves
the `regVal` hypotheses with `encode_exact`. It then applies the
kernel-checked theorems:

* `qFits_instance : QFits 140000000 2 3` -- the gate holds exactly:
  `10^7 * 2 * (3 + ceilLog2 2 + 3) = 140000000`;
* `qPre_instance` -- `Runs qPreCode s t 45` with
  `QPreInv t 140000000 2 3 1000` (so `G = 43`, `half = 22`, `T = 980`,
  `rPtr = 1000`, `rRem = 43`, `rCount = 0`);
* `qSeg1a_instance` -- `Runs (block qSeg1a) s t 21` with
  `rCard = rS0 = ... = rS3 = 0` and `rPtr = 1005` from five zero table
  words at `1000..1004`;
* `qSeg2a_instance` -- `Runs (block qSeg2a) s t 15` with `rX = 30` on the
  state with letter sums `1, 2, 3, 4` (nonzero, so the sum of squares is
  exercised, not just the all-zero case).

`lake env lean` accepts the file, and each `#print axioms` reports only
`[propext, Classical.choice, Quot.sound]`. This is concrete evidence that
the hypotheses are inhabited; it is not a general layout theorem.

## 6. Note and gap map (item 6)

**E43 stays OPEN.** Gap-map entry E43 is `LABEL: OPEN`; its quoted
`STATUS` begins "E43 stays OPEN" and occurs verbatim in note Section 2.
The note's table and Section 2 mark the composed `qBody_runs`, the
`G_Q`-group loop, the final median comparison, the `groupOK` bridge,
`(BND)`, the `(S)` branch and the assembly as NOT DONE / not refined.
No milestone, `(GUARD)` or runtime theorem is claimed.

**The prepared-input sense is plain.** Section 1 "Input layout" says the
per-group statistics are prepared in memory (the letter pass of the
pipeline would produce them) and that the table layout is a hypothesis of
the per-group segment theorems; the module docstring repeats it. The
segments do not compute the table.

**The q9 charge.** The note correctly keeps `16u+64` as a lower-bound
accounting charge, not a faithful cost; the proved segments alone cost more
than that per group (see R2).

**R1.** The status block said "(no independent review yet; E43 remains
OPEN)" and the ledger `Epistemic class` ended "No independent review."
Both now cite this review. No mathematical statement changed.

**Gap map.** The E43 `AUDIT`/`AUDIT-STATUS` fields are updated to this
review and its verdict; the q14 audit pointer remains in git history.

## 7. The verifier (item 7)

Rerun: `OK: 106 checks passed (registers: 32, prelude cost: 45, body cost:
112)`.

What the 106 checks are: 2 on the register table (32 entries, exactly
`0..31`), for each of the 13 instruction lists one parse and one length
check (26) plus 70 per-instruction grammar checks (18 prelude + 52 body),
2 totals (18, 52), 1 register-coverage check, 2 cost equalities (45, 112)
and 3 forbidden-word checks.

Non-vacuity: I mutated a copy of the module five ways -- `rQ3 : Reg := 30`
(duplicate index), a `qSeg2a` with one instruction removed, `.jump` in
`qSeg2b`, an appended `sorry`, and an extra `qPre4` instruction. Each
mutation makes the verifier fail (`register indices are not exactly 0..31`,
`qSeg2a: length 6 != 7`, `qSeg2b: unmodelled instruction '.jump rX'`,
`module contains 'sorry'`, `qPre4: length 4 != 3`); the unmutated module
passes.

Limits, stated plainly: it checks no proof term, no register value and no
`Runs` statement; it recomputes `qPreCode`'s cost from its own nesting
formula rather than parsing the `qPreCode` definition; and it checks the
eight segment lengths but not their concatenation into `qBody` (that is
`qBody_eq_segments`, checked by the build). Its docstring says this.

## Repairs applied

* **R1**: `docs/research/lean-506-guard-q15-506.md` status block and
  ledger `Epistemic class` -- "no independent review yet" replaced by a
  reference to this review.
* **R2**: `docs/research/lean-506-guard-q15-506.md` Section 2 -- the
  cost sentence now says that 112 is the plain sum of the eight separate
  block costs, that a nested `Runs.seq` composition costs 119, that the
  flat `qBody` block costs 105, and that a loop iteration adds one.
* New evidence file:
  `docs/research/verify_506_guard_q15_review_instance.lean` (item 5).
* No Lean repair: the module, its registration and the root needed none.
  None of the reviewed Lean statements is wrong; the interface gaps of
  Section 2 are missing hypotheses of the future `qBody_runs`, which the
  note already labels unproved.

## Verdict

Every packet item was checked independently: the prelude is a genuine
45-step `Runs` derivation with exact values and no wrap; the eight body
segments are genuine `Runs` derivations with exact values and costs summing
to 112, but the composition still needs table bounds, two widened start
hypotheses, loop invariants and a flat/nested bridge; `QFits` is correctly
derived from the gate; the module and root build `--wfail`; the registered
endpoints use only the three standard axioms; a kernel-checked instance
inhabits the hypotheses of the prelude and of two body segments; E43 stays
OPEN with the uncovered stages plainly labelled; and the finite verifier's
106 checks are non-vacuous under mutation. No FAIL.

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (documentation only) plus one new kernel-checked evidence file; every packet item passes, and E43 stays OPEN.

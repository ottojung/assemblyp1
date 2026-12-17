# Independent Lean review of the `(Q)` stage composition (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R3** (documentation and verifier only; R1
in the packet note, R2-R3 in the packet verifier) plus one new
kernel-checked evidence file,
[verify_506_guard_q16_review_instance.lean](verify_506_guard_q16_review_instance.lean).
Session 50, 2026-12-17, review branch
`research/506-s50-leanq16chk-20261217`, based on
`origin/research/506-s50-leanq16-20261217` (tip `7b16b3e8`, which already
contains the merge of `origin/optimal-noisy`), with the current
`origin/optimal-noisy` (`13448bab`) merged in (already up to date; both
sides of every gap-map entry kept). `git merge-tree` of the branch into
`origin/optimal-noisy` reports no conflict. Reviewed packet: the q16 diff
of that branch, commits `53e81ec5` (`Runs` determinism, `QTabMem`,
`qBody_runs`), `80880fad` (`groupBit_eq`), `7dc34a3e` (`qLoop_runs`),
`d8666766` (`qFin_runs`, `qCode_runs`), `eb8e6984` (registration) and
`77623ecf` (note, finite verifier, E43 gap-map update):
`AssemblyP1/Noisy5BLGuardRAM6.lean`, its registration in `AssemblyP1.lean`
(lines 2013-2018), `docs/research/lean-506-guard-q16-506.md`,
`docs/research/verify_506_guard_q16.py` and the E43 gap-map entry.
Exactly `epsilon = 1/20`; no other noise rate is considered. No milestone
completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime theorem or
general lower bound is claimed, and E43 remains OPEN.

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
[lean-506-guard-q15-506.md](lean-506-guard-q15-506.md) and its
[review](lean-506-guard-q15-review-506.md) (PASS with repairs R1-R2; the
review had noted that the `qSeg4` `ba` and `qSeg5` `hT4` bounds needed
widening before the segments could chain), the q14 review, and the q13-q9
notes (the gate, primitivity and `(V)`/`(UM)` stages). The clean
operational model is `AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`,
`Instr`, `Bin`); `Runs` has no oracle constructor and every primitive,
`seq` and loop dispatch is charged.

## Item verdicts

| Packet item | Verdict | Evidence |
|---|---|---|
| (1) `QTabMem` and `qBody_runs`: one group as a single `Runs` of the flat 52-instruction block in exactly 105 = 2*52+1 steps, count increased by the group's word bit; a genuine `Runs` derivation (no hidden oracle, no instruction outside the model, no cost-free step), including the `Runs`-determinism transport and the new `agree_trans` | **PASS** | Section 1: `QTabMem` is a plain hypothesis on `s.mem` with three accessors; `qBody_runs` returns `Runs (block qBody) s t 105` where `t = execBlock qBody s`; `105` is `block_runs`' own `2*52+1`, and the eight q15 segment derivations are used only to identify the final state (`Runs.det`), never as cost-free steps. `Runs.det` and `agree_trans` are proved, with only the three standard axioms. The q15 review's open bounds are closed at this level: `bX4`/`bA6` are derived from `QGroupWords`, `hlhsB` from `qA <= Pw^4` and `n <= Pw`, and `hT4` is derived from the gate in `qCode_runs`. |
| (2) `groupBit_eq`: the word bit equals `groupOK` (empty groups pass; otherwise the saturated difference comparison decides the `leSqrt` test), with no change of meaning | **PASS** | Section 2: the statement is exactly `1 - (if qRHS < qLHS then 1 else 0) = (if groupOK ... = true then 1 else 0)`; `groupOK` is `(groupDiff ...).leSqrt (tauQSq ...)` for nonempty groups and `true` for empty ones, and `leSqrt = leZero || sqLe`. The proof identifies `groupDiff.num = qA - qB` in `Int`, `den = 300 card^2`, `tauQSq.num = qT`, `den = n`, proves `leZero ↔ qA <= qB`, `sqLe ↔ qLHS <= qRHS` when `qB < qA` (using `(300 card^2)^2 = card^4 * 90000`), and the empty case `qLHS = qRHS = 0`. |
| (3) `qLoop_runs`: the `G_Q = 6u+25` group loop with invariant `count = #{i < j | groupOK i}`, exactly 106 steps per group plus one final test | **PASS** | Section 3: the invariant `QLoopInv` records `rem = G_Q - j`, `ptr = base + 9j`, the filter count, the table and `j <= G_Q`; one iteration is `Runs.more` (1 dispatch) + `qBody_runs` (105) + the rest, so `K = 106*(G_Q-j)+1`; the count step is `filter_count_succ` and the word bound is `GQ_le_pw2`. The final state has `count = #{all groups}` and `rem = 0`. |
| (4) `qFin_runs`, `half_eq`, `qCode_runs` (exact total `636u+2703 <= 3339*(n*L)` under the gate, output bit `qConjOK`) and `qCode_conj` (bit 1 iff `Qconj`, the predicate `psiOK` uses); cost arithmetic and exactness of `Qconj` | **PASS** | Section 4: `half_eq : G_Q/2+1 = 3u+13`; `qFin_runs` gives `Runs (block qFin) s t 5` with `OK = 1 - (count < half) = (half <= count)`; `qCode_runs` composes `qPre_runs` (45), `qLoop_runs` (`636u+2651`), `qFin_runs` (5) and two `seq` nodes: `45 + (636u+2651) + 5 + 2 = 636u+2703`, and `636u+2703 <= 636(nL) + 2703(nL) = 3339(nL)` from `u <= nL` and `1 <= nL` under the gate. `qCode_conj` turns the bit into `qConjOK = true ↔ Qconj` via `qConjOK_iff`; `psiOK` uses `qConjOK hn u r` and `otherConj` contains `Qconj u r` for `18 <= L`, so this is exactly the `(Q)` conjunct. |
| (5) Build and axioms: `lake build --wfail` clean for the module and for `AssemblyP1`; `#print axioms` of all six new registered endpoints only `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit` or new axiom; proof-link and headline checkers pass | **PASS** | Section 5: `lake build --wfail AssemblyP1.Noisy5BLGuardRAM6` completed (9377 jobs, 19 s replay) and `lake build --wfail AssemblyP1` completed (10057 jobs), with `LEAN_NUM_THREADS=2` and one build at a time. The six registered endpoints `qBody_runs`, `groupBit_eq`, `qLoop_runs`, `qFin_runs`, `qCode_runs`, `qCode_conj` (`AssemblyP1.lean:2013-2018`) each report exactly `[propext, Classical.choice, Quot.sound]`. No `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`/`extern`/`implemented_by`/`opaque` in the module. `paper/test-proof-links.py` (12 tests, OK), `scripts/check-headlines.py` (133 headlines, 52 MainResults signatures, all linked), `scripts/check-research-docs.py` (pass). |
| (6) Hypotheses not vacuous: a small kernel-checked instance file inhabiting the hypotheses of `qCode_runs` (including `QTabMem` and `base + 9 G_Q < 2^width`) for a concrete state | **PASS** | Section 6: new [verify_506_guard_q16_review_instance.lean](verify_506_guard_q16_review_instance.lean) at `(n,L,u,base) = (140000000,2,3,1000)` with the all-zero read family. It proves the gate, the register values, `BASE + 9*GQ U = 1387 < 2^width`, and `QTabMem` for an explicit table (a finite sum of indicator terms, evaluated with `Finset.sum_eq_single`), and collects all hypotheses in `qCode_hypotheses`. `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`. |
| (7) The note and gap map: E43 stays OPEN; `(BND)`, the `(S)` branch and the short-circuit assembly labelled not done; the prepared-input sense of the table words stated plainly | **PASS with repairs R1** | Section 7: E43 keeps `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; the note's table marks `(BND)`, `(S)` and the assembly NOT DONE, and Section 2 says so again; the note now says plainly in Section 1 that the table is a prepared input (`QTabMem` is a hypothesis, the program only reads it). R1: the status block and ledger said "no independent review yet"; they now cite this review, and the ledger's Evidence lists this review and the instance file. |
| (8) The verifier: rerun it; its checks test the stated claims and are not vacuous | **PASS with repairs R2-R3** | Section 8: rerun gives exactly `OK: 224368 checks passed (registers: 32, costs: prelude 45, body 105, loop 636u+2651, total 636u+2703; 3002 bridge samples: 2548 pass, 454 fail)`. The register table, the concatenations `qBody = qSeg1a++...+qSeg5`, `qPre = qPre1++...+qPre4` and both outcomes of the bridge are now checked; six mutations of the module or verifier each make it fail. Limits: it checks no proof term, and the bridge samples are arithmetic samples, not realizable group statistics; the build covers the Lean statements. |

## 1. `QTabMem` and `qBody_runs` (item 1)

**`QTabMem` is a prepared-input hypothesis, not a computation.**
`QTabMem s base n L u r` says that for every group `j : Fin (GQ u)` the nine
words at `base + 9j .. base + 9j + 8` of `s.mem` are the cardinality, the
four letter sums and the four squared letter sums of `qGroup n (GQ u) j`.
It is a `Prop` about the input state; the program reads those words and
never writes them. The loop keeps the table across the body by
`Runs.mem_eq hbody (memSafeCode_block (by decide))`, i.e. a proof that the
52-instruction block contains no store. The address bound
`base + 9 G_Q < 2^width` is a separate hypothesis, used only to make the
nine loads addressable (`p + 9 < 2^width`).

**A genuine `Runs`, with the flat cost.** `qBody_runs` concludes
`∃ t, Runs (block qBody) s t 105 ∧ ...` with `t = execBlock qBody s`. The
`Runs` is `block_runs qBody s` (cost `2*52+1 = 105`), transported along
`hEq : s8 = execBlock qBody s`; no other `Runs` is used, so there is no
cost-free step and no oracle. The eight q15 segment derivations supply the
register values of the intermediate states, and `s8 = execBlock qBody s`
is proved by chaining the equalities `s_i = execBlock qSeg_i s_{i-1}`
(each from `Runs.det hR_i (block_runs qSeg_i s_{i-1})`) and
`qBody_eq_segments` + `execBlock_append`. This is exactly the transport the
q15 review asked for: the nested composition would cost `119`, while the
flat block costs `105`.

**`Runs.det` and `agree_trans`.** `Runs.det` is an induction on the `Runs`
derivation (all seven constructors, `Runs` being deterministic), with no
axioms. `agree_trans` composes `AgreeExcept s t l1` and
`AgreeExcept t u l2` into `AgreeExcept s u (l1 ++ l2)` by pointwise
transitivity outside `l1 ++ l2`; it removes the q15 limitation that
`AgreeExcept.trans` required the same register list on both sides.

**The bounds the q15 review left open.** `qSeg4` needs
`ba : a <= Pw^4` and `qSeg5` needs `hT4 : T <= Pw^4`, neither derivable
from the preceding segment outputs (they give `Pw^5`). q16 supplies them
at this level: `bX4` bounds `300 * sum (sm a)^2` by `Pw^4`, `bA6` bounds
`qA` by `Pw^4` (from `QGroupWords.hA`), `hlhsB` bounds `qLHS` by `Pw^9`
(from `qA <= Pw^4` and `n <= Pw`), and `qCode_runs` derives
`hT4 : qT L u <= Pw^4` from the gate (`L*(u+2) <= n`, hence
`L*(L*(u+2)) <= n*L <= Pw`, and `49 <= Pw`). So the chain closes under the
gate rather than assuming the bounds at the top.

**Final values.** `rPtr = p + 9`, `rRem = rem - 1`,
`rCount = count + (1 - (if qRHS < qLHS then 1 else 0))`, and the persistent
registers `rOne, rL, rN, rT` are unchanged.

## 2. `groupBit_eq` (item 2)

The `(Q)` group predicate is
`groupOK hn u r j = if hs : 0 < card then (groupDiff ...).leSqrt (tauQSq ...) else true`
with `groupDiff.num = 300 * sum_a (card * sqs_a - sum_a^2) - 29 L card^2`,
`den = 300 card^2`, `tauQSq.num = 49 L^2 (u+2)`, `den = n`, and
`leSqrt = leZero || sqLe`, `leZero = decide (num <= 0)`,
`sqLe = decide (num^2 * n <= 49 L^2 (u+2) * den^2)`.

`groupBit_eq` states that the program's word bit
`1 - (if qRHS L u card < qLHS n card L sm sq then 1 else 0)` equals
`(if groupOK ... then 1 else 0)`, where `qA = 300 sum card*sq`,
`qB = 29 L card^2 + 300 sum sm^2`, `D = qA - qB` (saturated),
`qLHS = D^2 n` and `qRHS = card^4 * 90000 * T` with `T = 49 L^2 (u+2)`.
This is exactly the bit left by `qSeg5` and exactly the predicate `Qconj`
uses, with no change of meaning:

* nonempty group: `groupDiff.num = qA - qB` in `Int` and
  `groupDiff.den = 300 card^2`; `tauQSq.num = qT` and `den = n`;
  `leZero ↔ qA <= qB`; when `qB < qA`, `sqLe ↔ qLHS <= qRHS` because
  `(300 card^2)^2 = card^4 * 90000`; hence `leSqrt ↔ qLHS <= qRHS`, which
  is the complement of `qRHS < qLHS`;
* empty group: `card = 0` and all sums vanish, so `qA = qB = qLHS = 0`,
  the word bit is `1` and `groupOK` is `true` (empty groups pass, as the
  definition says).

The saturating subtraction is harmless because the saturated difference is
only compared when `qB < qA`; when `qA <= qB` the `leZero` branch decides.

## 3. `qLoop_runs` (item 3)

`QLoopInv s n L u base r hn j count` records `rN = n`, `rL = L`,
`rOne = 1`, `rT = qT`, `rHalf = 3u+13`, `rPtr = base + 9j`,
`rRem = G_Q - j`, `rCount = count`,
`count = #{i < j | groupOK i}`, the word bounds and `QTabMem`. The inner
induction `aux k` (for `jj + k = G_Q`) proves
`∃ t K, Runs qLoop st t K ∧ K = 106k + 1 ∧ ...`:

* `k = 0`: `rRem = 0`, so `Runs.done` (one final test, cost 1) and the
  filter over `i < G_Q` is the whole filter (`Finset.filter_congr` with
  `i.isLt`);
* `k+1`: `rRem ≠ 0`, `qBody_runs` costs 105, the recursive `Runs.more`
  dispatch adds 1, so `1 + 105 + (106k+1) = 106(k+1)+1`. The count step is
  `filter_count_succ`, and the new count is bounded by
  `GQ_le_pw2`.

The theorem is then `aux (G_Q - j) s j count`. Exactly 106 steps per group
plus one final test.

## 4. `qFin_runs`, `half_eq`, `qCode_runs`, `qCode_conj` (item 4)

`half_eq : GQ u / 2 + 1 = 3u + 13` (from `GQ = 6u+25` odd).
`qFin = [.bin .lt rT2 rCount rHalf, .bin .sub rOK rOne rT2]`, a two-instruction
block: `qFin_runs` gives `Runs (block qFin) s t 5` (with `2*2+1 = 5`) and
`rOK = 1 - (if count < 3u+13 then 1 else 0) = (if 3u+13 <= count then 1 else 0)`.

`qCode6 = .seq qPreCode (.seq qLoop (block qFin))`. `qCode_runs` composes
the prelude (`45`), the loop (`106 * GQ + 1 = 636u + 2651`) and the final
block (`5`) with two `seq` dispatches:
`1 + 45 + (1 + (636u+2651) + 5) = 636u + 2703`. Under the gate,
`u <= nL` and `1 <= nL`, so
`636u + 2703 <= 636(nL) + 2703(nL) = 3339(nL)`. The output bit is
`qConjOK`, proved equal to the `decide` of the median test `GQ/2+1 <= count`
after `qLoop_runs`'s final count and `half_eq`.

`qCode_conj` converts the bit into the proposition: `rOK = 1 ↔ Qconj u r`
using `qConjOK_iff` (which itself rewrites `groupOK` to the `Qhat` threshold
with `groupOK_iff`). `Qconj u r` is the `(Q)` conjunct of `otherConj`
(`AssemblyP1/Noisy5BLGuardPsi.lean:443`), which is the predicate `psiOK`
uses via `qConjOK` (`Noisy5BLGuardExact.lean:878`), so the bit is exactly
the conjunct `psiOK` needs.

A minor caveat, already stated in the note: `qCode6` is not literally
`qCode` of `Noisy5BLGuardRAM5.lean`; it keeps the prelude as the nested
`qPreCode`, which executes the same instruction sequence but costs `45`
instead of the flat block's `37` (four extra `seq` dispatches). The exact
cost `636u+2703` is therefore the cost of `qCode6`; the `O(nL)` bound holds
for it and the note says so.

## 5. Build and axioms (item 5)

`lake build --wfail AssemblyP1.Noisy5BLGuardRAM6` completed successfully
(9377 jobs; the module itself replayed in 19 s), and
`lake build --wfail AssemblyP1` completed successfully (10057 jobs), with
`LEAN_NUM_THREADS=2` and a single build at a time. The build log contains

```
'AssemblyP1.Noisy5BLGuardRAM6.qBody_runs' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5BLGuardRAM6.groupBit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5BLGuardRAM6.qLoop_runs' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5BLGuardRAM6.qFin_runs' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5BLGuardRAM6.qCode_runs' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.Noisy5BLGuardRAM6.qCode_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A grep of the module for `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `partial`, `extern`, `implemented_by` and `opaque` finds nothing.
`paper/test-proof-links.py` passes (12 tests), `scripts/check-headlines.py`
passes (133 headline statements, 52 MainResults signatures, all linked),
and `python3 scripts/check-research-docs.py` passes.

## 6. The instance file (item 6)

[verify_506_guard_q16_review_instance.lean](verify_506_guard_q16_review_instance.lean)
at `(n,L,u,base) = (140000000,2,3,1000)` with `R` the constant zero read and

* `hgate : gate 2 3 140000000 = true` (`ceilLog2 2 = 1`);
* `hn, hL, hu`; `hN, hLr, hU, hBase` (the register values of `st`);
* `base_bound : 1000 + 9 * 43 = 1387 < 2^width` (`width = 16*W`, `W > 0`);
* `qTabMem : QTabMem st 1000 140000000 2 3 R`, where `st.mem x` is
  `encode (tab x.val)` and `tab` is a sum of indicator terms: the
  cardinality at `1000 + 9j`, the letter sums at `1000 + 9j + 1 + a` and the
  squared letter sums at `1000 + 9j + 5 + a`. Each table address is
  isolated with `Finset.sum_eq_single` and the disjointness is `omega`
  (addresses differ by a multiple of 9 plus an offset `< 9`).

`qCode_hypotheses` conjoins them, so every hypothesis of `qCode_runs`
(and of `qCode_conj`) is inhabited. The file checks with
`lake env lean` and `#print axioms` reports only
`[propext, Classical.choice, Quot.sound]`. It does not apply `qCode_runs`
itself (that would re-check the whole 800000-heartbeat proof at concrete
values); the hypotheses are the vacuity question, and `qCode_runs` is
already kernel-checked in the module.

## 7. The note and the gap map (item 7)

E43 keeps `LABEL: OPEN` and a `STATUS` that begins "E43 stays OPEN" and
names what is refined (`QTabMem`, `qBody_runs`, `qLoop_runs`, `qFin_runs`,
`groupBit_eq`, `qCode_runs`, `qConjOK`) and what is not (`(BND)`, the
`(S)` branch, the short-circuit assembly of `psiOK`). The note's table has
the same split and Section 2 repeats it; no milestone completion is
claimed. Section 1 now states plainly that the table is prepared in
memory: `QTabMem` is a hypothesis on the input state and the program only
reads it (it does not compute the statistics). The q9 `16u+64` charge is
described as an accounting charge superseded by the exact `636u+2703`.

R1: the status block said "no independent review yet" and the ledger said
"No independent review"; both now cite this review, and the ledger's
Evidence lists this review and the instance file. The branch line now
records the merged `origin/optimal-noisy`.

## 8. The verifier (item 8)

Rerunning [verify_506_guard_q16.py](verify_506_guard_q16.py) gives

```
OK: 224368 checks passed (registers: 32, costs: prelude 45, body 105, loop 636u+2651, total 636u+2703; 3002 bridge samples: 2548 pass, 454 fail)
```

The checks are the structural and arithmetic facts the note states: the
composition `qCode6`; no `sorry`/`admit`/`axiom` in the module; the
register table of RAM5 (32 distinct indices covering `0..31`); the
instruction counts of the reused segments and the concatenations
`qBody = qSeg1a ++ ... ++ qSeg5`, `qPre = qPre1 ++ ... ++ qPre4`; the block
costs `2k+1` and the totals `45`, `105`, `5`, `106`, `636u+2651`,
`636u+2703` for `u < 2001`; the bound `636u+2703 <= 3339 nL` for all
`u <= nL < 400`; `G_Q` odd and `G_Q/2+1 = 3u+13`; the count step of
`filter_count_succ` exhaustively for `G <= 12` (all bit vectors, all `j`);
the median arithmetic for `c,h < 200`; and the bridge identity with the
denominator identity over fixed deterministic samples.

Non-vacuity. The samples now exercise both outcomes of the bridge
(2548 passing, 454 rejecting), and two hand-built edge samples are added:
the empty group (`card = 0`, all sums zero), and a boundary sample with
`rhs = lhs` exactly (`card = 300`, `L = 2`, `n = u+2`, `sm = 0`,
`sq = [4258,0,0,0]`), which is the only case distinguishing the strict
comparison `rhs < lhs` from `rhs <= lhs`. Mutations that make the verifier
fail: an injected `sorry`; a shortened `qSeg2a` (length and concatenation);
a duplicated register index; a shortened `qBody` (concatenation); the bit
changed from `rhs < lhs` to `rhs <= lhs`; an off-by-one comparison
`rhs < lhs + 1`; the denominator identity `90000 -> 90001`; and the `rhs`
constant `90000 -> 90001` (the boundary sample). The original passes.

Limits: it checks no proof term, no register values, no `Runs` statement,
and it recomputes the prelude cost from its own nesting formula rather than
parsing `qPreCode`. The samples are arithmetic values, not necessarily
realizable group statistics. The `lake build` covers the Lean statements.

## Repairs

* **R1** (`docs/research/lean-506-guard-q16-506.md`): status block and
  ledger now cite this review; Section 1 states the prepared-input sense of
  `QTabMem` plainly; Section 3 describes the verifier's actual checks;
  the merged `origin/optimal-noisy` is recorded.
* **R2** (`docs/research/verify_506_guard_q16.py`): the register-table
  check (RAM5, 32 registers `0..31`) and the concatenation checks
  `qBody = qSeg1a ++ ... ++ qSeg5`, `qPre = qPre1 ++ ... ++ qPre4` are
  added; the docstring is updated. The note's Section 3 had claimed the
  register check before it existed.
* **R3** (`docs/research/verify_506_guard_q16.py`): the bridge samples are
  retuned to exercise both outcomes, with edge samples (empty group,
  `rhs = lhs`), and both outcomes are asserted to occur.
* New evidence: `docs/research/verify_506_guard_q16_review_instance.lean`
  (item 6).
* No Lean statement was changed; no repair was needed in
  `AssemblyP1/Noisy5BLGuardRAM6.lean` or `AssemblyP1.lean`.

## Verdict

Every packet item passes after the repairs: the `(Q)` stage is refined as a
fixed program with a genuine `Runs` derivation (no oracle, no cost-free
step), the word bit is exactly `groupOK`, the loop carries the passing-count
invariant at 106 steps per group plus one final test, the assembled stage
costs exactly `636u+2703 <= 3339(nL)` under the gate, its output bit is the
`Qconj` conjunct of `psiOK`, the build is clean and the six registered
endpoints use only the three standard axioms, the hypotheses are inhabited
by a kernel-checked instance, and the verifier now checks what the note
claims. E43 stays OPEN: `(BND)`, the `(S)` branch and the short-circuit
assembly of `psiOK` are not refined.

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (documentation and verifier only, no Lean statement changes); every packet item passes after the repairs, and E43 stays OPEN.

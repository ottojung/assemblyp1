# Independent review of q44: the letter accumulators at `n L + 4` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **review of `AssemblyP1/Noisy5BLGuardRAM38.lean`, its six
registrations in `AssemblyP1.lean`, the q44 note, the q44 verifier and the
E43 gap-map entry; PASS with repairs R1-R3** (documentation and verifier
repairs applied on the review branch
`research/506-s50-leanq44chk-20261220`; no Lean statement changed).
Session 50, 2026-12-20.  Exactly `epsilon = 1/20`; no other noise rate, no
`(GUARD)`, Theorem SG/SP, general lower bound or milestone completion is
claimed.

Reviewed: branch `research/506-s50-leanq44-20261220`, tip `9970b5b9`
(`a92c94f9` the module, `e37e950e` the zeroing block, `baa16056` the
concrete instance, `9bd4a79c` the note, verifier, registrations and E43
entry).  q43 and earlier stages were already reviewed and merged
(`leanq43chk`, PASS with repairs R1-R4, merge 357) and are not re-reviewed
here; only the library statements q44 consumes are checked.  The review
branch is based on the packet branch and merged `origin/optimal-noisy`
(`12a59cc1`) cleanly; `git merge-tree --write-tree origin/optimal-noisy
HEAD` is clean (tree `5a0a045d`).

Method: every declaration of the new module was read against its library
predecessor (exact token diff of the normalised signatures), the module and
the whole library were rebuilt with `--wfail`, the registered endpoints'
axioms were read from the build log, the verifier was rerun and attacked
with 21 further mutations, a kernel-checked instance file was added for the
hypothesis set, and the width bounds and the recovery record were checked
one by one.  The Lean setup was a copy of `.lake/build` and `.lake/config`
from `/home/lubko/ap1-506/check` with its read-only `.lake/packages`
symlinked; `RAM34`-`RAM38` were rebuilt one module per Lake invocation.

## Verdicts

| Item | Verdict |
|---|---|
| 1. The letter accumulators at `n L + 4`: `letterPassAt_runs` / `letterPassAt_concrete`, the statistic, `Runs`, exact cost and the genome collision | **PASS** |
| 2. What the note says is done versus not done; E43 not claimed closed | **PASS with repairs R1** |
| 3. The six registered endpoints and their axiom sets | **PASS** |
| 4. Build and axioms | **PASS** |
| 5. Hypotheses not stronger than needed and not vacuous | **PASS** (instance file added) |
| 6. Width and overflow | **PASS** |
| 7. The note, gap map and verifier | **PASS with repairs R2-R3** |
| 8. The recovery note | **PASS** with one wording correction (Section 8) |

## 1. The letter accumulators at `n L + 4` (item 1: PASS)

**The statistic is the intended one.**  `letterPass`'s accumulator state is
`AccMem s sumBase sqBase sums sqs`, i.e. `s.mem (sumBase + a) = sums a` and
`s.mem (sqBase + a) = sqs a` for the four letters (`Noisy5BLGuardRAM`).
`letterSum r a = Σ_i readCount (r i) a` and
`letterSqSum r a = Σ_i (readCount (r i) a)^2` (`Noisy5BLGuardExact`), and
`letterPassAt_runs` concludes `AccMem t sb qb (letterSum r) (letterSqSum r)`.
That is exactly `GuardInW.hAcc` (`Noisy5BLGuardRAM30` line 84), which is
`AccMem st (n L + 4) (n L + 8) (letterSum rr) (letterSqSum rr)`; the
concrete endpoint concludes it at `sb = n L + 4`, `qb = n L + 8`.  The
after-loop step adds the per-read count to the sum and its square to the
square sum, so the final square sum is a sum of squares, not a squared sum.

**The generalisation is exact.**  Token-diffing the normalised signatures:

* `outerBody_runs_disj` against `outerBody_runs`: the *only* change is
  `hdisjRead : start + L ≤ cb` becoming
  `start + L ≤ cb ∨ cb + 4 ≤ start` (the inner loop already accepted the
  disjunction; the library wrapper passed only the left branch);
* `ReadsMem_frame_disj` against `ReadsMem_frame`: `cb ≤ sb` and `cb ≤ qb`
  are dropped and, for each of the count table, sums and square sums, the
  premise `start + rs.length * L ≤ base ∨ base + 4 ≤ start` is added to the
  conclusion; the recursive clauses gain exactly the two matching premises;
* `letterPassAt_runs` against `letterPass_runs`: the three bases are
  parameters, `hlayout : rb + n L + 12 ≤ 2 ^ w` is replaced by
  `hstartAll : rb + n L + L < 2 ^ w` plus `h4w : 4 < 2 ^ w`, the three
  disjunctions and the ordering/width facts are added, and every
  `rb + n L`, `rb + n L + 4`, `rb + n L + 8` becomes `cb`, `sb`, `qb`.
  Nothing else changed.

**`Runs` and the cost are exact.**  `outerBody` is
`mov (3) + innerCode (16 L + 1) + imm (3) + afterCode (121) + sub (3)` plus
the sequencing dispatches, i.e. `16 L + 135`; the outer loop adds one
dispatch per read and one final test, so with the `setupCode` (`11` steps)
and the two outer dispatches `letterPass` runs
`1 + 11 + ((16 L + 136) n + 1) = 16 (n L) + 136 n + 13`, the stated cost.
For `n, L ≥ 1` this is at most `165 n L`, hence `O(n L)`; the statement has
no `L ≥ 1` hypothesis, and at `L = 0` the cost is `136 n + 13` (the pass has
no per-read body), so the `O(n L)` reading is under `L ≥ 1` - the milestone
scope is `L ≥ 2`.

**The genome collision is really avoided.**  In the concrete layout the
genome starts at `gbW = rbW + n L` (`Noisy5BLGuardRAM30`), while the new
accumulators are at `n L + 4` and `n L + 8`.  `LayoutW.hnL12_SB` and
`LayoutW.hrbSB` give `n L + 12 ≤ SBw ≤ rbW - 32`, and `17 ≤ n L` gives
`21 ≤ n L + 4`, so the count table `[17, 21)`, the sums `[n L + 4, n L + 8)`,
the square sums `[n L + 8, n L + 12)` and the `(Q)` table at `n L + 16` are
pairwise disjoint and all below the reads at `rbW`; the genome at
`rbW + n L` is above the reads.  The library version would have put the
count table exactly at `gb`, the sums at `gb + 4` and the squares at
`gb + 8`, inside the genome region as soon as `L > 11`.  The note's failed
approach (a) records exactly this.

## 2. What is done versus not done (item 2: PASS with repairs R1)

Proved in `Noisy5BLGuardRAM38`: the disjunctive one-read body and read
frame, the letter pass at arbitrary bases, the concrete instance at the
guard's bases, and one four-cell zeroing block (`zero4_runs`) with its
frame.

Still not done, exactly as the note's Section 0 table and Section 2 say:

* the register setup from the bundle cells (`SBw + 0`, `SBw + 3`,
  `SBw + 4`, `cellRb`) by an `ldList` prefix;
* the zeroing composition: `zero4` is one block at `rAdr` and leaves
  `rAdr = b + 3`, so the count table and the two accumulator regions still
  need to be zeroed in sequence with a reloaded address register;
* the assembly with `preCodeW` (which refills the count table and the
  genome copy and preserves the accumulators) rebuilding `GuardIn20W` with
  the new `hAcc`;
* the `(Q)` table construction loop (`QTabMem` is still an input; `qCode6`
  only runs the `(Q)` *decision* over a given table) and the
  `56 ^ (L - 1)` exponentiation loop for `B2`.

The E43 gap-map entry keeps `LABEL: OPEN`, and the note's Section 3 STATUS
says `E43 stays OPEN`; no label is upgraded and no milestone is claimed.

**Repair R1.**  The module docstring at the top of
`AssemblyP1/Noisy5BLGuardRAM38.lean` claimed that the module builds
`letterAccCode` and `letterAcc_runs` (the register setup, the zeroing, the
pass and `preCodeW` with an explicit total cost).  No such declarations
exist - the module has exactly the eight pinned declarations of Section 3 -
so that was an overclaim in a comment.  The docstring now says that the
register setup, the zeroing composition and the `preCodeW` assembly are
*not* done in this module, matching the note and the E43 STATUS.  The Lean
declarations are unchanged.

## 3. The six registered endpoints (item 3: PASS)

| Endpoint | Intended statement | Axioms reported |
|---|---|---|
| `outerBody_runs_disj` | one-read body, disjunctive read/count arrangement, `16 L + 135` steps, accumulator/count/register conclusions and the frame | `[propext, Classical.choice, Quot.sound]` |
| `ReadsMem_frame_disj` | read frame when each base region is wholly above or below the reads | `[propext, Classical.choice, Quot.sound]` |
| `letterPassAt_runs` | letter pass at arbitrary `rb cb sb qb`, `16 (n L) + 136 n + 13` steps, `AccMem (letterSum) (letterSqSum)` | `[propext, Classical.choice, Quot.sound]` |
| `zero4_length` | `zero4.length = 7` | `[propext]` |
| `zero4_runs` | four zero stores, `15` steps, `rAdr = b + 3`, `rOne = 1`, `rTmp = 0`, interval zeroed and the frame | `[propext, Classical.choice, Quot.sound]` |
| `letterPassAt_concrete` | `cb = 17`, sums at `n L + 4`, squares at `n L + 8`, same cost and accumulator conclusion, from `LayoutW`/`UWordFits`/`17 ≤ n L` | `[propext, Classical.choice, Quot.sound]` |

Each statement is the intended one (Section 1 for the three main ones;
`zero4` is the seven-instruction block that stores `rTmp` four times while
advancing `rAdr`, and its final memory is identified with the four
`Function.update`s consumed by `update4_zero` / `update4_zero_other`).  Every
endpoint reports only a subset of `[propext, Classical.choice, Quot.sound]`;
none reports `sorryAx` and none is an axiom.

## 4. Build and axioms (item 4: PASS)

* `lake build AssemblyP1.Noisy5BLGuardRAM38`: `Build completed successfully (9409 jobs).`
* `lake build --wfail` (target `AssemblyP1`): `Build completed successfully (10089 jobs).`
  No warning, so no `sorry`/`admit` warning and no declaration warning.
* No `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `unsafe`,
  `partial`, `extern`, `implemented_by` or `opaque` occurs in the module
  (the only textual occurrences are in the docstring's negative sentence).
* The six registrations are the exact ordered block in `AssemblyP1.lean`
  lines 2358-2363; the import is present.
* `python3 docs/research/verify_506_m2_gap_map.py`: `OK: 1310 gap-map checks passed`.
* `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.
* `python3 paper/test-proof-links.py`: `Ran 12 tests ... OK`.
* `python3 scripts/check-headlines.py`: 133 explicit headline statements,
  52 MainResults signatures, all linked.

## 5. Hypotheses (item 5: PASS)

**Not vacuous (kernel-checked).**
[docs/research/verify_506_guard_q44_review_instance.lean](verify_506_guard_q44_review_instance.lean)
inhabits every hypothesis of `letterPassAt_runs` at `w = 8`, `n = 2`,
`L = 2`, `rb = 100`, `cb = 17`, `sb = 30`, `qb = 40`, with two length-two
reads of letter `1` and a state whose six registers hold
`2, 2, 100, 17, 30, 40`, whose memory is `1` on `[100, 104)` and `0`
elsewhere.  It concludes the full stated conclusion
(`Runs letterPass ... 349` steps, `AccMem t 30 40 ...`).  `lake env lean`
on the file exits 0.  All evaluations are tiny (two reads, no large `Finset`
card and no large `List.ofFn`).

**Not stronger than needed.**  Each hypothesis is consumed: the word facts
for the addressed cells and for the exact arithmetic (`hcb4`, `hsb4`,
`hqb4`, `hstartAll`, `hLw`, `h4w`, `hw1`), the three disjunctions for the
frames, `hCS`/`hCQ`/`hSQ` for `Regions3`, `hfitS`/`hfitQ`/`hfit2` for the
sum and square bounds, and the register/memory premises as the initial
state.  Two observations: `hstartAll : rb + n L + L < 2 ^ w` is *weaker*
than the library's `rb + n L + 12 ≤ 2 ^ w` when `L < 12` (and is the bound
the layout provides); and `hfitS : n L + L < 2 ^ w` and
`hfitQ : n (L L) + L L < 2 ^ w` are one read stronger than the sharp
bounds `n L < 2 ^ w` and `n (L L) < 2 ^ w`, because at the last read
`done.length ≤ n - 1`.  They are sufficient, satisfied in the real layout
(`UWordFits`), and harmless; no statement needed narrowing.

## 6. Width and overflow (item 6: PASS)

Every register and memory word is bounded under the hypotheses of
`letterPassAt_runs` / `letterPassAt_concrete`:

| Value | Bound | Hypothesis |
|---|---|---|
| read address `start + j` (`j < L`), final pointer `rb + n L` | `< rb + n L + L` | `hstartAll` |
| count cell `cb + a` | `≤ cb + 3 < cb + 4` | `hcb4` |
| sum cell `sb + a` | `≤ sb + 3 < sb + 4` | `hsb4` |
| square cell `qb + a` | `≤ qb + 3 < qb + 4` | `hqb4` |
| count word, one letter's count, `rTmp`, `rJ` | `≤ L` | `hLw` |
| sum word `Σ counts` | `≤ n L` | `hfitS` (`n L + L`) |
| square-sum word `Σ counts^2` | `≤ n L^2` | `hfitQ` (`n L^2 + L^2`) |
| one count squared | `≤ L^2` | `hfit2` |
| letter index `rA`, `rA2` | `≤ 4` | `h4w` |
| constant one | `1` | `hw1` |

The largest stored data word is the square-sum word, bounded by `hfitQ`;
the largest address is the read-region end, bounded by `hstartAll`.  Which
of the two bound values is numerically larger depends on `rb` and `n, L`,
but each is separately `< 2 ^ w`.  The `Runs` step count
`16 (n L) + 136 n + 13` is a natural number in the proposition, not a
machine word, so it is not a width concern.

## 7. The note, gap map and verifier (item 7: PASS with repairs R2-R3)

**The note and the gap map.**  E43 stays OPEN in the note, in the entry's
`LABEL` and in its STATUS; the parts not done are labelled not done
(Section 2), and no claim goes beyond the proved statements (after R1).
The entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and `STATUS` line
(the `AUDIT`/`AUDIT-STATUS` are now this review's, the `NOTE`/`STATUS` stay
q44's).

**Repair R2.**  The note's branch line said the branch is based on
`origin/optimal-noisy` at tip `0ada5dab`.  The durable record: `0ada5dab`
is an ancestor of `origin/optimal-noisy`, but the packet branch actually
merged `f9314792` at its tip `9970b5b9`, and the review branch merges
`12a59cc1`.  The note and its ledger now state this exactly.

**The verifier is exact and not vacuous.**  `verify_506_guard_q44.py`
strips comments, normalises whitespace and pins every declaration of the
module verbatim (the completeness scan rejects any new declaration of any
form), the `zero4` body, the ordered registration block, the E43 entry
shape and the note/STATUS identity.  It runs against the real sources and
rejects mutants for the expected reason (e.g. a cost mutant fails on the
pinned cost, a disjunction mutant on the pinned declaration, a gap-map
mutant on the STATUS equality).

**Repair R3 (verifier).**  Three weaknesses were repaired:

* the arrangement/base assertions were substring (`in`) tests on the
  signature; they now extract the unique top-level hypothesis group and
  compare it exactly (`(hdisjC : rb + n * L ≤ cb ∨ cb + 4 ≤ rb)`, ...), the
  `AccMem` conclusion is compared exactly, and the import check is an exact
  line rather than a substring;
* the note's completion markers were not checked: flipping `**PARTIAL.**`
  to `**DONE.**`, flipping a result row, or claiming the `ldList` prefix,
  the composition or the assembly written all went unnoticed.  They are now
  pinned;
* `CHECKS` counted checks performed before a mutant was rejected, so the
  printed number was 42 + 448 = 490 with 27 mutations and would drift with
  every mutation added.  Rejected-mutant checks are no longer counted.

The repaired verifier prints `OK: 52 checks, 36 mutations rejected`
(the mutation suite grew from 27 to 36 with the note-overclaim and two
further statement mutations).

**Further mutation attack.**  Beyond the 27 (now 36) the verifier rejects,
21 further mutations were tried: eleven statement/hypothesis mutations of
the new endpoints (changed `rI`/`rN`/count/accumulator conclusions, `hLw`,
`hstartAll`, `hfitQ`, `hstart`, `rTmp`, the `zero4` frame and the
`ReadsMem_frame_disj` conclusion), a `zero4` definition mutation, removed
import, duplicated registration, a second `AUDIT-STATUS`, and six
note-overclaim mutations.  20 of 21 were killed; the survivor changes only
the note's title (cosmetic prose, not a claim the verifier pins).  No
statement-level mutation survived.

## 8. The recovery note (item 8: PASS with one wording correction)

The durable record at the start of this session: the working directory
`/workspace/assemblyp1-session50-20261212/leanq44chk` was empty; no
`research/506-s50-leanq44chk-20261220` branch existed locally or on the
remote; the local repository had the q44 branch `9970b5b9` and a q44
worktree; `/tmp/opencode` held q44 build logs from the implementation run
(`q44_build_RAM*.log`, `08:44`-`08:49`) but nothing named `q44chk`.

So "the interrupted earlier turn left no trace ... so nothing was
duplicated" is accurate for the interrupted review: no review worktree,
branch, commit or push existed, and this review started from scratch.  The
parenthetical "no q44 branch on the remote" is imprecise: the remote does
have `research/506-s50-leanq44-20261220`, the branch under review (created
by the implementation packet, not by the interrupted turn).  What is true
is that no *q44chk* branch was on the remote.  Nothing was duplicated.

## Repairs

* **R1.** `AssemblyP1/Noisy5BLGuardRAM38.lean`: the module docstring no
  longer claims `letterAccCode`/`letterAcc_runs`; it says the register
  setup, the zeroing composition and the `preCodeW` assembly remain.  No
  Lean declaration changed.
* **R2.** `docs/research/lean-506-guard-q44-506.md`: the branch/tip line and
  the ledger now record `0ada5dab` at creation, `f9314792` merged at the
  packet tip, and `12a59cc1` merged in the review branch.
* **R3.** `docs/research/verify_506_guard_q44.py`: exact parsed-group
  comparisons instead of substring assertions, an exact import line, pins
  for the note's PARTIAL/not-done markers, eight more mutations (27 to 36)
  and a check count that excludes rejected-mutant checks.

## Ledger

- **Question.** Is the q44 packet - the letter accumulators at `n L + 4`,
  its registrations, the q44 note, the exact verifier and the E43 entry -
  correct, exact about what is and is not done, and free of overclaims?
- **Result.** Yes, after R1-R3: the three generalisations are exact, the
  cost `16 (n L) + 136 n + 13` is exact and `O(n L)`, the concrete
  accumulator build at `n L + 4`/`n L + 8` avoids the genome at `rb + n L`,
  the six endpoints are axiom-clean, the module and library build with
  `--wfail`, the hypotheses are non-vacuous (instance file), and E43 stays
  OPEN with the remaining pieces labelled not done.
- **Epistemic class.** Kernel-checked Lean (module and full library build),
  an exact finite verifier with a mutation attack, a kernel-checked
  non-vacuity instance, plus an independent structural review.  No proof of
  the open milestone item.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
  concrete layout facts `LayoutW n L u` and `UWordFits n L`.
- **Evidence.** [Noisy5BLGuardRAM38.lean](../../AssemblyP1/Noisy5BLGuardRAM38.lean),
  the `RAM38` registrations in [AssemblyP1.lean](../../AssemblyP1.lean),
  [lean-506-guard-q44-506.md](lean-506-guard-q44-506.md),
  [verify_506_guard_q44.py](verify_506_guard_q44.py),
  [verify_506_guard_q44_review_instance.lean](verify_506_guard_q44_review_instance.lean),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`,
  `python3 paper/test-proof-links.py`, `python3 scripts/check-headlines.py`.
- **Failed approaches.** Not a failed proof; the review found (a) the
  module docstring overclaim (R1), (b) the stale tip line (R2), and (c) the
  verifier's substring assertions and uncounted note overclaims (R3).  The
  one surviving extra mutation is the note title, which carries no claim.
- **Recommended next packet.** Finish q44's item (1): the `ldList` register
  setup from `SBw + 0`, `SBw + 3`, `SBw + 4`, `cellRb`, the zeroing of the
  count table and the two accumulator regions with `zero4_runs`, and the
  assembly with `preCodeW` rebuilding `GuardIn20W` with the new `hAcc`;
  then the `(Q)` table and the `56 ^ (L - 1)` loop.
- **Branch and commit.** `research/506-s50-leanq44chk-20261220`, based on
  `research/506-s50-leanq44-20261220` (`9970b5b9`) with `origin/optimal-noisy`
  (`12a59cc1`) merged; the review commit is on that branch.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (R1 the RAM38 module docstring claimed `letterAccCode` and `letterAcc_runs` were built; they do not exist, and the docstring now says the register setup, the zeroing composition and the `preCodeW` assembly remain; R2 the q44 note's branch line now records `0ada5dab` at creation, `f9314792` merged at the packet tip and `12a59cc1` merged in the review branch; R3 the q44 verifier's remaining substring assertions are replaced by exact comparisons of parsed top-level hypothesis groups, the import check is an exact line, the note's PARTIAL/not-done markers are pinned, the mutation suite grows from 27 to 36 and the printed check count (52) no longer includes checks consumed by rejected mutants). The disjunctive letter pass, its exact cost 16 (n L) + 136 n + 13, the concrete accumulator build at n L + 4 and n L + 8 avoiding the genome at rb + n L, the zeroing block and the six axiom-clean registrations are genuine kernel-checked statements, and E43 stays OPEN.

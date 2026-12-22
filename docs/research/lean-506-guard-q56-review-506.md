# Review of q56: `B2` read only on the small-`L` branch, the pipeline without `B2Fits` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **independent review of the packet branch
`research/506-s50-leanq56-20261222` at `a9897ff9`** (base `1954559a`,
merged with `origin/optimal-noisy` `f280baf1`) on
`research/506-s50-leanq56chk-20261222`. It reviews
[Noisy5BLGuardRAM52.lean](../../AssemblyP1/Noisy5BLGuardRAM52.lean), its eight
registrations in [AssemblyP1.lean](../../AssemblyP1.lean), the note
[lean-506-guard-q56-506.md](lean-506-guard-q56-506.md), the verifier
[verify_506_guard_q56.py](verify_506_guard_q56.py) and the E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md). q41-q55 and all earlier stages are
already reviewed and merged (the q55 review was merged as 417, PASS with
repairs R-Q55-1..2), and are not re-reviewed here except where q56 depends on
them. Exactly `epsilon = 1/20`; no other noise rate is considered. No
milestone completion, `(GUARD)`, Theorem SG/SP or general lower bound is
claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 3). This review changes no goal.

## 0. Verdicts

| Item | Verdict |
|---|---|
| 1. The new module and registrations | **PASS** |
| 2. The main claim: arithmetic changed or `B2Fits` discharged | **PASS** |
| 3. The exact arithmetic (word lengths, modulus, instruction counts) | **PASS** |
| 4. What is proved vs not (`hAcc`/`hQTab`, `B2`, E43) | **PASS** (observation O2) |
| 5. Hypotheses, width and overflow | **PASS** (observations O1, O4) |
| 6. The note, gap map and verifier | **PASS with repairs** R-Q56-1..4 |
| 7. Failed-approach record | **PASS** |
| 8. The root build | **PASS** (built here, `10103` jobs) |

Repairs applied on this review branch:

* **R-Q56-1.** The note's §1 said that "`bigCode_runsW52` and `e43_runsW52`
  have no hypothesis at all on the content of cell `2`". `e43_runsW52` does
  have one, conditional: `(h2 : L <= 17 -> memVal st 2 = 2 * 56 ^ (L - 1))`
  (the next sentence of the note says so). The sentence now names only
  `bigCode_runsW52` and records that `e43_runsW52`'s `h2` is supplied as an
  absurd premise at `18 <= L`.
* **R-Q56-2.** The note's §2 said "`B2Fits n L` fails for every `L` beyond
  `135` at the gate-minimal `n`". Only `L = 136` is kernel-checked
  (`gate135_sharp`). The sentence now states exactly that, adds the
  monotonicity consequence that it then fails for every smaller `n`
  (`b2Fits_mono_n`), and keeps the qualitative "holds again only for
  astronomically large `n`".
* **R-Q56-3.** The E43 gap-map entry still cited the q55 review in `AUDIT`
  and carried its `AUDIT-STATUS`. `AUDIT` now cites this review's Overall
  section and `AUDIT-STATUS` quotes its verdict; `NOTE` and `STATUS` are
  unchanged. `verify_506_guard_q56.py` is re-pointed accordingly (its
  `REVIEW`, `REVIEW_VERDICT`, the two audit checks and the two audit
  mutations).
* **R-Q56-4.** Note-prose facts that survived mutations of the packet
  verifier (its note pins were markers only) are now pinned exactly:
  `runs in 6 L + 11 steps`, `1 + 3533 + 800008 = 803542`, the `L = 136`
  gate witness, and both occurrences of the `18 <= L` range of
  `e43_global_runsW52_of_setup` (the phrase occurs twice in the note, so one
  pin was not enough). The packet verifier prints `OK: 96 checks, 28
  mutations rejected` (91 before); my independent harness
  [verify_506_guard_q56_review.py](verify_506_guard_q56_review.py) now has
  21 of 21 mutations rejected.

No Lean statement was found wrong, so none was narrowed.

Observations, not repaired:

* **O1.** The new statements inherit redundant hypotheses from the q55
  signatures: `hL2 : 2 <= L` under `h18 : 18 <= L`, `hu3 : 3 <= u` under
  `hu6 : 6 <= u`, and `hL0 : 0 < L` under `hL2`. They are harmless and do not
  make any statement vacuous.
* **O2.** "`hAcc`/`hQTab` were already dropped in q54" is exact for the
  value bundles `AccMem`/`QTabMem`, but the disjunctive region-out fields
  `hAcc4Out`, `hAcc8Out`, `hAccW`, `hQOut` are still inputs of
  `GuardIn20W1`, as the q55 review also recorded. This packet does not
  change that.
* **O3.** The theorem pins cover binders and type, not proof terms (the
  kernel does that), and the note is pinned by markers plus the 5 exact
  facts of R-Q56-4; a prose mutation outside them can still survive.
* **O4.** The `B2` loop's accumulator may overflow the word; the module
  deliberately claims nothing about its value (only the residue
  `B2 % 2 ^ w` is stored), and at `18 <= L` the cell is never needed. This is
  the correct treatment, not a gap.

## 1. The new module and registrations

`Noisy5BLGuardRAM52` (763 lines) has 11 declarations: `b2One`, the two
helper theorems `b2Body_runs_any`, `b2Loop_runs_any`, and the eight
registered endpoints `b2Code_runs_any`, `supIn_at`, `lGuard_runs_big`,
`bigCode_runsW52`, `e43_runsW52`, `e43_global_runsW52`,
`e43_global_runsW52_of_setup`, `e43_global_runsW_all`. It is imported by
`AssemblyP1.lean` (line 86) and its eight `#print axioms` lines are at
`2474-2481`, in exactly the order of the note and of the verifier's
`REG_52`.

Rebuilt in this session against a `.lake` copied from
`/home/lubko/ap1-506/check` (config and build copied, read-only `packages`
symlinked), one Lake invocation per module with `LEAN_NUM_THREADS=1
LAKE_JOBS=1`, free memory checked first (about 12.8 GB available):
`Noisy5BLGuardRAM22` (`9393` jobs), then `Noisy5BLGuardRAM52` (`9423`
jobs). A first `RAM52` invocation was `SIGKILL`ed by the harness; the retry
succeeded - the same flake the q55 note records for `RAM23`/`RAM38`.
`#print axioms` on the eight endpoints, with my own file and `lake env
lean`, prints for each of them exactly
`[propext, Classical.choice, Quot.sound]`:

| Endpoint | Axioms |
|---|---|
| `b2Code_runs_any` | `propext`, `Classical.choice`, `Quot.sound` |
| `supIn_at` | `propext`, `Classical.choice`, `Quot.sound` |
| `lGuard_runs_big` | `propext`, `Classical.choice`, `Quot.sound` |
| `bigCode_runsW52` | `propext`, `Classical.choice`, `Quot.sound` |
| `e43_runsW52` | `propext`, `Classical.choice`, `Quot.sound` |
| `e43_global_runsW52` | `propext`, `Classical.choice`, `Quot.sound` |
| `e43_global_runsW52_of_setup` | `propext`, `Classical.choice`, `Quot.sound` |
| `e43_global_runsW_all` | `propext`, `Classical.choice`, `Quot.sound` |

Each list is a subset of `[propext, Classical.choice, Quot.sound]`.

Each statement is the intended one, compared with its q55 predecessor:
`lGuard_runs_big` is `lGuard_runsW` without `hB2def`/`hsup`/`hgateS`/
`hCb1`/`hUw`, with `h18`, the same `400000` bound and the same
`L`-conditional conclusion; `bigCode_runsW52` is `bigCode_runsW` without
`hB2def`/`hsup`/`hCb1`/`hUw` and the same `800000` bound;
`e43_runsW52` is `e43_runsW` with `hsup` replaced by the conditional
`h2` and `B2` concretised to `2 * 56 ^ (L - 1)`, the same `800008` bound;
`e43_global_runsW52` is `e43_global_runsW1` without `hfit` and with
`h18`, the same `803542` bound; `e43_global_runsW52_of_setup` is
`e43_global_runsW_small1` with `h18` instead of the `L <= 17` branch and
the same `803843`; `e43_global_runsW_all` branches between the q55
`L <= 97` theorem and the new `L >= 98` one; `b2Code_runs_any` is
`b2Code_runs` without `hFit` and with a weaker conclusion (no cell-`2`
value); `supIn_at` is the `SupIn` constructor from `GuardIn20W` and the
cell-`2` value.

**Verdict: PASS.**

## 2. The main claim: arithmetic changed or `B2Fits` discharged

The packet's target was: change the arithmetic (multi-word or modular) so
the statistic no longer needs `56 ^ (L - 1)` in one word, or the exact
statement with explicit `C` discharging `B2Fits`, or the exact obstruction;
keep `B2Fits` conditional only if obstructed.

What the packet does is the exact middle route, and it is a real
resolution, not a restatement:

* The modular arithmetic is the machine's own word arithmetic, already
  present: `b2Code` computes `2 * 56 ^ (L - 1)` modulo `2 ^ w` in the
  register `rAccB`. `b2Code_runs_any` proves the loop terminates at any
  width (`6 L + 11` steps) and says nothing about the stored value - the
  exact limitation that makes it honest.
* The exact statement is: low cell `2` is consulted only through
  `SupIn.hB2`, and the `(S)` chain that consumes `SupIn` runs only at
  `L <= 17`, where `B2 <= 2 * 56 ^ 16 < 2 ^ 94 < 2 ^ 128 <= 2 ^ (width n L)`.
  This is kernel-checked on the `L >= 18` path: `lGuard_runs_big`,
  `bigCode_runsW52`, `e43_runsW52` (the last with the conditional `h2`),
  and then `e43_global_runsW52` composes the whole pipeline with
  `C = 803542`, `e43_global_runsW52_of_setup` with setup at `C = 803843`,
  and `e43_global_runsW_all` for every `L` at `C = 803843`.
* `B2Fits` is therefore **eliminated as a hypothesis, not discharged as a
  fact**. It is false in general: `gate135_sharp` proves the gate holds at
  `(L, u, n) = (136, 3, 19040000000)` while
  `2 * 56 ^ 135 > 2 ^ 784 = 2 ^ width`, and
  `Noisy5BLGuardRAM46.b2_fit_fails_gated` already exhibited gate-admissible
  parameters where the fit fails. The q55 conditional theorem
  `e43_global_runsW_cond` (`hfit : B2Fits n L`, `C = 803542`) still exists.

The note keeps the two levels apart: `diffSmall_den_eq` and
`den_lt_width_implies_b2Fits` (q55) remain true of the *statistic*, while
the *runtime pipeline* no longer reads `B2` at large `L`. That distinction
is exactly right: this packet does not refute the q55 obstruction, it
shows the pipeline does not need the obstructed value.

**Verdict: PASS.**

## 3. The exact arithmetic

Recounted with exact integers:

* `b2Code` instruction count: 4 setup instructions (`9` steps), `L - 1`
  loop iterations of 2 instructions (`5` steps) plus the loop test (`1`),
  i.e. `6 (L - 1) + 1`, 2 store instructions (`5` steps), and 2 `Runs.seq`
  steps: `9 + (6 (L - 1) + 1) + 5 + 2 = 6 L + 11`.
* Modulus: `2 ^ w` with `w = width n L = 16 * (Nat.log 2 (n L + L + 2) + 8)`.
  At `L <= 17`, `B2 = 2 * 56 ^ (L - 1) <= 2 * 56 ^ 16`, whose bit length is
  exactly `94`, so `B2 < 2 ^ 94 < 2 ^ 128 <= 2 ^ w`.
* `lGuard_runs_big`: `1 + 5 + (1 + K1)` with `K1 <= 7000 (nL + 1)`, so
  `7 + 7000 <= 400000` per `nL + 1 >= 1`.
* `bigCode_runsW52`: `1 + 13 + (1 + 111 + (1 + K))` with
  `K <= 400000 (nL + 1)`, so `127 + 400000 <= 800000`.
* `e43_runsW52`: `7 + 200600 <= 800008` on the small branch and
  `7 + 800000 <= 800008` on the big one.
* Preprocessing: `32 nL + 272 n + 96 GQ u + 36 L + 217 <= 3533 (nL + 1)`
  (`pre_cost_bound`, using `GQ u <= 6 n + 25` and `u <= n`), then
  `1 + 3533 + 800008 = 803542`.
* Setup: `11 log2 (nL + L + 2) + 10 ceilLog2 (16 L) + 268 <= 300 (nL + 1)`
  with `(flat specs48).length = 96`, then `1 + 300 + 803542 = 803843`.
* Sharp point: `gate 136 3 19040000000 = true` is decided and
  `2 * 56 ^ 135` has `785` bits, so it exceeds `2 ^ 784 = 2 ^ (width n L)` at
  that point; the gate-minimal `n` is `10 ^ 7 * 136 * (3 + 8 + 3) =
  19040000000`.

No count is wrong. The kernel-checked bounds themselves are the proof; the
recount is evidence that the note's constants match them.

**Verdict: PASS.**

## 4. What is proved vs not

* Every one of the eight endpoints is claimed and builds (olean and root
  build); nothing is claimed that does not build.
* `hAcc`/`hQTab`: the value bundles are not inputs of `GuardIn20W1`, the
  bundle of `e43_global_runsW52` - they were dropped in q54. The region-out
  disjunctions `hAcc4Out`, `hAcc8Out`, `hAccW`, `hQOut` remain inputs (O2).
* `B2`: it is not a field of any bundle; only `SupIn.hB2` constrains cell
  `2`, and `e43_runsW52`'s `h2` is conditional. `B2Fits` is not an input of
  any new endpoint (the verifier checks that no registered statement
  mentions `B2Fits` or `hfit`).
* E43 stays **OPEN**: `GateFacts n L u` and `gate L u n = true` (the gate is
  an estimator parameter), and the input layout `GuardIn20Pre50`, remain
  prepared inputs. The gap-map label is `LABEL: OPEN`, and the note's
  `STATUS` says so. No exact E43 theorem is claimed.
* No milestone completion, `(GUARD)`, Theorem SG/SP or lower bound is
  claimed: the module proves runtime bounds for the guard's program only.

**Verdict: PASS** (observation O2).

## 5. Hypotheses, width and overflow

* Not stronger than needed: each new endpoint strictly removes hypotheses
  of its predecessor (`SupIn`, `B2Fits`, `hB2def`, `hgateS`, `hCb1`, `hUw`),
  except that `e43_runsW52` adds the conditional `h2`, which is exactly the
  `hB2` field of `SupIn` and nothing more (`supIn_at` fills the rest from
  `GuardIn20W`). O1 records the redundant `hL2`/`hu3`/`hL0`.
* Not vacuous: `hpre` is the real low input layout (q50's
  `GuardIn20Pre49.toGuardIn20Pre50` shows it is the weaker one), `h2` is
  exactly what `b2Code` leaves in cell `2` when `B2` fits (at `L <= 17` it
  always does), and at `18 <= L` it is an empty premise - which is the
  theorem. `gate 136 3 19040000000 = true` is decided, so the gate premise
  is inhabited.
* Width and overflow: every machine register always holds `< 2 ^ w` by the
  model, and the `B2` accumulator may wrap - the module explicitly makes no
  claim about it (only the residue `B2 % 2 ^ w` is stored, and at
  `18 <= L` it is never needed). The largest value this packet claims fits
  a word is `B2` at `L = 17`: `2 * 56 ^ 16 < 2 ^ 94 < 2 ^ 128 <= 2 ^ (width n L)`.
  For `L >= 18` no value in cell `2` is claimed. The huge numerals
  (`2 * 56 ^ 135`, `2 ^ 784`) are mathematical `Nat`s in sharpness facts,
  not machine intermediates.

**Verdict: PASS** (observations O1, O4).

## 6. The note, gap map and verifier

The packet verifier pins by *parsed statement*, not by name or substring:
it strips comments, parses every declaration, hashes the normalised binder
and type (the whole body for definitions), checks the declaration set for
completeness and duplicates, pins the eight registered endpoints by exact
normalised statement, pins the ordered registration list and the import,
checks the gap-map entry's field structure and quotes, and runs a mutation
suite. Rerun here after R-Q56-3/R-Q56-4: `OK: 96 checks, 28 mutations
rejected`. `python3 docs/research/verify_506_m2_gap_map.py` prints
`OK: 1506 gap-map checks passed` and `python3 scripts/check-research-docs.py`
prints `research documentation integrity checks passed`.

Independent mutations ([verify_506_guard_q56_review.py](verify_506_guard_q56_review.py),
a separate harness importing the verifier and editing the real sources):
21 tried, 21 rejected after the repairs (the 4 note-prose probes of the
first 20-mutation run survived before R-Q56-4). The rejected statement-level
ones include: `18 <= L` to
`19 <= L` and `400000` to `399999` in `lGuard_runs_big`; `L <= 17` to
`L <= 16` and `800008` to `800007` in `e43_runsW52`; `803542` to `803541`;
`18 <= L` to `17 <= L` in `e43_global_runsW52_of_setup`; `803843` to
`803842` in `e43_global_runsW_all`; `1 <= L` to `0 <= L`, a register
preservation re-pointed from `0` to `1`, and `6 L + 11` to `6 L + 10` in
`b2Code_runs_any`; `memVal st 2` to `memVal st 1` in `supIn_at`;
`bigCodeW n L` to `bigCodeW n (L + 1)`; the `b2One` alias re-pointed; a
registration turned into `#check`; a duplicated registration; and the E43
STATUS naming `RAM51`. The survivors were note prose only (the ones now
pinned by R-Q56-4).

The E43 entry has exactly one `AUDIT`, `AUDIT-STATUS`, `NOTE` and `STATUS`
line. `NOTE` cites the q56 note §3, `STATUS` is verbatim the note's
`STATUS`, and after R-Q56-3 the `AUDIT`/`AUDIT-STATUS` pair quotes this
review. The label is `OPEN`.

**Verdict: PASS with repairs R-Q56-1..4.**

## 7. Failed-approach record

The four entries are Lean-engineering records, not mathematical claims:
(a) the residue-tracking single-run plan, dropped because the branch-local
formulation needs no modular bookkeeping; (b) `lake build --wfail` stopping
on the pre-existing `RAM43` unused-variable warning; (c) a `RAM22` build
`SIGKILL`ed by the harness and retried; (d) a proof-body extraction cut at
the wrong line, redone from exact theorem boundaries.

I can confirm (b): my build prints the `RAM43` unused-variable warning. I
can confirm (c)'s symptom independently: my own first `RAM52` build was
`SIGKILL`ed and the retry succeeded. (a) is consistent with the module as
written (`b2Code_runs_any` makes no claim about cell `2`, so a residue
version would indeed only restate it). (d) I cannot verify. None is used as
evidence in a proof.

**Verdict: PASS.**

## 8. The root build

Built here in the foreground, single-threaded (`LEAN_NUM_THREADS=1
LAKE_JOBS=1 lake build`), against the copied prefix, free memory checked
first (12.9 GB available; 8.7 GB free on `/workspace`, with the copied
`.lake` of about 1 GB in place, so the 6 GB reserve was kept):
`Build completed successfully (10103 jobs)` in 22 s - exactly the job
count the note reports. The eight `RAM52` `#print axioms` lines print in the
root build with the axioms of Section 1.
`lake env lean -DwarningAsError=true AssemblyP1/Noisy5BLGuardRAM52.lean`
succeeds (warning-free); `RAM43` keeps its pre-existing warning.

**Verdict: PASS.**

## Ledger

- **Question.** Is the q56 packet sound: does it really remove
  `56 ^ (L - 1)` from the pipeline's needs (multi-word/modular arithmetic,
  or the exact statement), is `B2Fits` discharged or still conditional, and
  are the module, registrations, note, verifier and E43 entry correct?
- **Result.** Yes at the claimed scope, with four documentation and verifier
  repairs. The arithmetic is not changed: the machine's modular word
  arithmetic already suffices because low cell `2` is consulted only at
  `L <= 17`, where `B2 < 2 ^ 94 < 2 ^ 128 <= 2 ^ width`. `B2Fits` is
  *eliminated* as a hypothesis of the all-`L` pipeline theorem
  (`e43_global_runsW_all`, `C = 803843`), not discharged - it is false in
  general. E43 stays OPEN for the gate and layout inputs.
- **Epistemic class.** Independent review with an independent rebuild and
  kernel check, exact recomputation of every numeric claim, and a mutation
  search of the packet verifier. The cost arithmetic is finite evidence
  for the constants; the constants themselves are kernel-checked in the
  module.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; the q41-q55
  results as reviewed and merged; in the assembled statements
  `GateFacts n L u`, `gate L u n = true`, and the `GuardIn20Pre50` input
  layout.
- **Evidence.** [Noisy5BLGuardRAM52.lean](../../AssemblyP1/Noisy5BLGuardRAM52.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean) (lines
  2474-2481), [lean-506-guard-q56-506.md](lean-506-guard-q56-506.md),
  [verify_506_guard_q56.py](verify_506_guard_q56.py),
  [verify_506_guard_q56_review.py](verify_506_guard_q56_review.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`, and the root build of
  AssemblyP1.
- **Failed approaches.** (a) My first `RAM52` build was `SIGKILL`ed; the
  retry succeeded. (b) A first mutation probe used a note phrase that my own
  R-Q56-2 repair then removed; the probe was re-pointed to the repaired
  sentence. (c) The `18 <= L` phrase occurs twice in the note, so a single
  presence pin could not catch a mutation of one occurrence: both
  occurrences are now pinned (R-Q56-4). Inherited from the packet: its
  Section 5 and Ledger.
- **Recommended next packet.** With `B2` eliminated, the remaining E43
  inputs are the gate arithmetic and the layout. A next packet could try to
  derive the gate from the read family (a statistical gate), or audit the
  `e43_global_runsW52` preprocessing proof against `e43_global_runsW1`
  line by line.
- **Branch and commit.** `research/506-s50-leanq56chk-20261222`, based on
  `origin/research/506-s50-leanq56-20261222` (`a9897ff9`) merged with
  `origin/optimal-noisy` (`f280baf1`). A `git merge-tree` of this branch
  into the `origin/optimal-noisy` tip at review time (`9a0912b0`) is clean
  (exit 0, no conflict).

## Overall

The q56 packet is sound and does what it targets. The key exact fact is
kernel-checked: the `B2` value in low cell `2` is consumed only through
`SupIn.hB2`, and the `(S)` chain runs only at `L <= 17`, where
`2 * 56 ^ 16 < 2 ^ 94` fits the word comfortably; for `L >= 18` the whole
pipeline is proved with no hypothesis on cell `2`, and `b2Code` is proved to
terminate at any width without claiming its value. Hence `B2Fits` disappears
as a hypothesis from `e43_global_runsW_all` (`C = 803843`, every `L`) while
remaining false in general (`gate135_sharp`) - an eliminated hypothesis, not
a discharged fact - and E43 stays OPEN for the gate and layout inputs. The
module builds, every endpoint's axioms are a subset of `[propext,
Classical.choice, Quot.sound]`, the root build is `10103` jobs, and the
costs recount exactly (`6 L + 11`, `1 + 3533 + 800008 = 803542`,
`1 + 300 + 803542 = 803843`). The repairs are documentation and verifier
pins (two note sentences, the E43 `AUDIT`/`AUDIT-STATUS` still citing q55,
five unpinned prose facts); no Lean statement was changed.

Overall for merge into `optimal-noisy`: **PASS with repairs R-Q56-1..4, E43 stays OPEN**

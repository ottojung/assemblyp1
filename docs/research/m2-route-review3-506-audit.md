# Independent audit of the third M2 route review: per-leaf record, dependency table, ranks, slot plan, merged-claim cross-check, labels, verifier and scope (#506, milestone 2)

Status: **independent audit, 2026-12-21**, branch
`research/506-s50-m2route3audit-20261221`, based on
`origin/research/506-s50-m2route3-20261221` at `149c00d9` with
`origin/optimal-noisy` (`1a11698e`) merged first (already an ancestor, so the
merge is a no-op). Audited object:
[m2-route-review3-506.md](m2-route-review3-506.md) with
[verify_506_m2_route3.py](verify_506_m2_route3.py), against the #506 scope
lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the
merged record [m2-gap-map-506.md](m2-gap-map-506.md) (Sections 1-5 and every
AUDIT-STATUS paragraph of the entries the review cites),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
the first route review [m2-route-review-506.md](m2-route-review-506.md) with
[m2-route-review-506-audit.md](m2-route-review-506-audit.md), the second route
review [m2-route-review2-506.md](m2-route-review2-506.md) with
[m2-route-review2-506-audit.md](m2-route-review2-506-audit.md) (R-M2R2-1--5 in
force), the balance note [x7-balance-506.md](x7-balance-506.md) with
[x7-balance-audit-506.md](x7-balance-audit-506.md), and the notes and reviews
the target cites, in their repaired forms. I did not write the target; every
check below is from scratch. No Lean, no new estimator, no lower bound, and no
milestone completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
No other noise rate is considered anywhere below.

Machine check:
[verify_506_m2_route3_audit.py](verify_506_m2_route3_audit.py) (standard
library only, exact integers and `Fraction`s, no floating point in any
decision, written from the definitions and sharing no code with the target
verifier or any other 506 verifier). It runs `4124` checks in about `3.7` s at
`25.6` MB peak RSS. The blocks are: the scope-lock clauses in the controlling
plan and the absence of any other noise rate; every local citation; an `85`-entry
citation map in which each pinned fact must occur in the review and verbatim
(whitespace-normalised with token boundaries, never a bare substring) in the
note or review it names; negative pins for the superseded forms; exact
arithmetic (the two-run ranges parsed from every occurrence and their `596`
count, the O5 covering end and `z_need` from an independent all-positive
`ln 2 = sum_k 1/(k 2^k)` bracket with the exact `p_loc`, `V = 3307/3136 <
(59/56)^2 = 3481/3136`); the structure (ten ranks in order, seven dependency
rows with the repaired independence marks, two rotation cycles of `5 + 3`
research slots with no repeated leaf, two Lean slots per cycle with the running
`leanq48` counted, every leaf `OPEN`, `M2 NOT CLAIMED`, the single `CLOSED`
node O6); a sentence-level no-closure scan; and a mutation suite of `25`
one-change mutations of the review, each re-run through the whole pipeline,
each required to be non-vacuous and to be rejected. It reads files and writes
none.

## 0. Verdicts

| Item | Verdict |
|---|---|
| 1. Plain-words summary and per-leaf reconciliation (RECORD rows; no leaf closer than its label) | **PASS with repairs** (R-M2R3-1--8, R-M2R3-11) |
| 2. Dependency table (edges, independence, Lean E43 row) | **PASS with repairs** (R-M2R3-9; the E43 row is accurate) |
| 3. Ranked list (statements, supporting facts, obstructions; JUDGEMENT not proved) | **PASS with repairs** (R-M2R3-7; rank 1 was already served) |
| 4. Slot plan (5-helper / 2-Lean caps, fair rotation, no duplicate running packet) | **PASS with repairs** (R-M2R3-10) |
| 5. WRONG MERGED CLAIMS cross-check (no omission at risk of over-read) | **PASS with repairs** (R-M2R3-12; all 12 gap-map items are present) |
| 6. Labels (the note's vocabulary, none misused) | **PASS with repairs** (R-M2R3-5, R-M2R3-6) |
| 7. Verifier (rerun, 146 checks, exact pins, fatal blocks, file unchanged, 10+ further mutations) | **PASS with repairs** (R-M2R3-13) |
| 8. Scope (no new theorem, no label change, exactly `epsilon = 1/20`, no axiom/sorry/admit, gap map unchanged) | **PASS** |

Overall: **PASS with repairs**; no leaf is closed, no label is changed, and
milestone 2 is not claimed.

## 1. Item 1: the plain-words summary and the per-leaf reconciliation

I went leaf by leaf through O1, O2, O3, O4, O5, O7, E43 and O8, and checked
each RECORD statement of §1 against the leaf's gap-map entry, its cited notes
and their reviews, in the repaired forms. The plain-words summary itself is
accurate and does not describe any leaf as closer than OPEN: every leaf
section ends in a missing input, `O6` is the only closed node, `E43` is marked
M3 and OPEN, and `O8` is marked out of scope. The mismatches are these.

- **R-M2R3-1, §0, the near-periodic obligations.** The review lists "the
  near-periodic marginal band and total `>= 2` (Theorem 4.6)".
  [shared-verify-composition-506.md](shared-verify-composition-506.md) §5
  lists "the marginal band, the high-frequency total `>= 2` case, the `R2`
  concentration/bias control, and full `(P-sound)`", and
  [shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
  §5 records that Theorem 4.6's inline parenthetical omits the `R2`
  concentration/bias control. *Repair:* the list now adds the `R2`
  concentration/bias control and full `(P-sound)`, attributed to Theorem 4.6
  completed by §5 of its note.

- **R-M2R3-2, O1, four record forms.**
  (a) `TB` is glossed "triple-balanced truths"; the repaired record is
  [x7-o1-tb-review-506.md](x7-o1-tb-review-506.md) R-TB1: "By Definition 1.1,
  `TB = PB1 \ A3*`", and
  [x10-o1-jp-506-review.md](x10-o1-jp-506-review.md) R-O1JP-4: "`TB` is not the
  triple-balanced set at larger `L` (R-TB1)".
  (b) `r0 in [4,L]` is stated unqualified three times; the pair review says
  "Corollary 4.2 reverts to `r0 in [3,L]` (and `[4,L]` for triple-balanced
  truths)" and R-O1JP-4 repeats the qualifier.
  (c) The `S_401` coverage is cited as "R-O1P-3", but that repair is only the
  theorem-citation fix "The citation `Theorems 5.4-5.5` is corrected to
  `Theorems 5.3-5.4`"; the coverage is the review's item 1, "the arm certifies
  the `S_401` truth through the `CCC` triple".
  (d) `(P-complete)` on `H7^Q` is cited as "E31/E32", but the gap-map tree has
  E31 = `(P-sound)` and E32 = `(P-complete)`.
  *Repair:* `TB = PB1 \ A3*` (triple-balanced exactly at `L = 400`), the `r0`
  qualifier everywhere, the item-1 citation, and E32 with E31 named as the
  sound half.

- **R-M2R3-3, O1, joint-pattern attribution.** "the joint-pattern arm (pair
  note, audited)" attaches the joint-pattern arm to
  [x10-o1-pair-506.md](x10-o1-pair-506.md). The joint-pattern arm is
  [x10-o1-jp-506.md](x10-o1-jp-506.md) ("Exact joint-pattern covariances at
  high degree"), audited with R-O1JP-1--7; the vertex arm is the pair note's.
  *Repair:* the two arms are attributed separately.

- **R-M2R3-4, O4, the `NP1-home \ VC` half.** The review says "slice
  `(P-sound)` open (ALIGN/NOBIAS)".
  [x10-o4-np1-506.md](x10-o4-np1-506.md) says "`(P-sound)` at `C_0 = 1.575 x
  10^12` is already supplied by the audited break-rate certificate ... it uses
  neither (ALIGN) nor (NOBIAS)", and that "the **tag-level** soundness of the
  selector interface is exactly a new statement, profile rigidity `RIG`",
  which is "**REFUTED** at `L = 2000`". *Repair:* the branch-level slice
  soundness at `1.575 x 10^12` is recorded, the tag-level certificate is
  identified with the refuted `RIG`, and `(ALIGN)`/`(NOBIAS)` are no longer
  named as the obstruction.

- **R-M2R3-5, O5, `H_SM`.** The review lists `H_SM` under slice `(P-sound)`
  "by Theorem S with `N_q = 32L(u+2)`".
  [x10-shiftmass-506.md](x10-shiftmass-506.md) says "Theorem S (Section 4): a
  located `ANCHOR` that is `(P-complete)` on `H_SM`. It is not a
  promise-certified branch of Definition P: `(P-sound)` for every truth is not
  proved". *Repair:* `H_SM` is recorded as a `(P-complete)` class, not a slice
  `(P-sound)` result, and the plain-words list says "for completeness".

- **R-M2R3-6, O5 and the provenance paragraph, the two unmerged notes.** The
  review says x10-o1-rig2-506.md is on `research/506-s50-o1rig2audit-20261220`
  and that both unmerged notes are PROVED-UNAUDITED. The merged git record has
  x10-o1-rig2-506.md on `origin/research/506-s50-o1rig2-20261220`, and
  x10-o5-front-506.md is **audited**: its review
  (x10-o5-front-506-review.md on `research/506-s50-o5frontaudit-20261220`, with
  the repaired form on `research/506-s50-o5frontfix-20261220`) ends "Overall
  for merge into `optimal-noisy`: **PASS with repairs R-O5FR-1--R-O5FR-5
  (applied on this audit branch)".
  *Repair:* the rig2 branch is corrected, the front note is labelled
  PROVED-AUDITED with R-O5FR-1--5 (not merged at this base), the frontier
  numbers in the O5 RECORD paragraph are marked as coming from it, and rank
  6's "unaudited x10-o5-front" becomes "audited-but-unmerged".

- **R-M2R3-7, O7 and rank 1, general fixed-order blindness is already proved.**
  The O7 entry's strongest fact stops at Theorem Blind (`R = 4`) and the rank-1
  packet asks to "extend the lemmaw-select construction ... from `r = 4` to
  general `r`". That exact statement is **already served**: Theorem FO-R of
  [x10-o7-blind-506.md](x10-o7-blind-506.md) proves (paraphrased from its
  statement) that for every `L >= 32` and every `1 <= R <= L` with
  `2^{L-1} >= L + (L-1) N_tot(R,L)` there are a prime `h` with
  `2^{L-2} < h < 2^{L-1}` and DNA words `S, g` of length `h`, both in
  `C_506(L)`, in distinct rotation classes, with equal order-`<= R` profiles;
  it is audited in [x10-o7-blind-506-review.md](x10-o7-blind-506-review.md)
  R-O7BL-1--3, is merged, and the O7 entry of the gap map records that it
  "extends Theorem Blind of [lemmaw-select-506.md](lemmaw-select-506.md) §2
  from `R = 4` to every `R`" with `R = floor(L/8)` proved for every `L >= 128`.
  *Repair:* the O7 entry records FO-R; rank 1 keeps the O7 slot and the first
  rank, but its statement is now the next open question, the aggregated
  `r`-mer spectrum at the FO-R pair for `1 <= r <= L-1`:
  [x10-o7-spec-506.md](x10-o7-spec-506.md) §7 records it as OPEN
  (R-O7SA-2), and the spec review says "R-O7SA-2 withdraws the `r = 1` claim
  at the FO-R pair". The ranking order is not changed: the repair removes a
  served statement, and the successor question is still the O7 question. The
  O7 exact missing input and the "`(P-sound)` for O1-O5" phrasing are corrected
  at the same time (O1's `(P-sound)` is already proved).

- **R-M2R3-8, O7, the `Psi^sharp_u` definition.** The review says "header
  `|g| = L` plus `spectrum-rigidity` `V_{u+2}`".
  [psound-selfcheck-506.md](psound-selfcheck-506.md) defines
  `Psi^sharp_u := V_{u+2} AND Psi_long_{u+2}` with the saturated header
  first. The omitted `Psi_long` carries the `h > L` case of the stated
  soundness. The review also says "noiseless checks"; the refuted checks are
  `Psi_W` (studentised, deconvolved) and `Psi_N`, the **noisy**
  support-restricted variant ([psound-wide-506.md](psound-wide-506.md) §0).
  *Repair:* all three conjuncts are named, and "noiseless" becomes "noisy
  support-restricted".

- **R-M2R3-11, E43, the build caveat.** The review says the listed declarations
  are "all kernel-checked". That is what the q47 review records per
  declaration, but [lean-506-guard-q47-506.md](lean-506-guard-q47-506.md)
  §"Environment limitation" records that "the reference Lean build available
  here stops at `AssemblyP1.Noisy5BLGuardRAM38`", so the root registration is
  not exercised by a root build. *Repair:* the caveat is recorded next to the
  axiom sentence.

Statements checked and found consistent (a selection, each pinned by the
verifier): the `52500 C_eff` scale, `C' = 1252698796` and
`C_eff = max(C_Q(Q), C')` in [x7-residual-506.md](x7-residual-506.md); the
residual `lcm(varying) > 127L/128` in
[x7-tail-506.md](x7-tail-506.md); the pair's `1197` of `1200` windows,
`rank R = 2`, `max |R| = 196/225` and `190/333/485` in
[r2-full-506.md](r2-full-506.md); `c_q = 5.25 * 10^14` in
[x10-o3-reg-review-506.md](x10-o3-reg-review-506.md) and the four computed
counts `1080/1080`, `1780/1780`, `2699/2699`, `4941/4941` in
[x10-o3-sym-506.md](x10-o3-sym-506.md); `c_R1 = C_0 = 3 x 10^12`,
`10^18 N*`, `2^205`/`2^210`, `10^13 N*`, tag 21, the `L = 2000` collision and
tag 22 in the x10-o4 notes and reviews; the O5 covering end, `z_need`, the
res8 characterisation and the res14 box in the O5 notes; `2^203`/`2^206`,
`(MW)` on `[4,600] \ {465}`, `[601,640]`, `L = 5000`, `(6.1)` on
`[4,464] u [466,600]` and at `465`, Theorem HC, Theorem Q and Theorem R/
Corollary R1 in the O7 notes and the gap map; and the q41/q42/q47 E43 costs
with their axiom subsets.

## 2. Item 2: the dependency table

**PASS with repairs R-M2R3-9.** The table has exactly seven leaf rows
(O1-O5, O7, E43), each leaf appears once, and the rows for O2-O5 and O7 are
consistent with the record: O2 and O3 need the shared `(P-sound)` half or a
per-leaf proof; O4 needs the O5 slice (E23) and the shared half for `B > L`;
O5 needs the shared half for the universal vote bound; O7 needs no leaf.

- **R-M2R3-9, O1's row.** It says O1 needs "`(P-sound)` half (would discharge
  tag-0 soundness)" from O7 and marks O1 "**No** (needs O7's shared check for
  `(P-sound)`, or its own per-regime proof)". But O1's own tag-0 `(P-sound)` is
  already proved for every truth at `52500 C_eff` (§1 above and
  [x7-balance-audit-506.md](x7-balance-audit-506.md) item 6: "Theorem 4.2
  `(P-sound)` at `52500 C_eff` for every truth"), so the O7 half is optional and O1 needs
  no other leaf for closure. *Repair:* the cell says "optional", the
  independence mark becomes **Yes** for closure (with O1's own remaining
  `(P-complete)` and part (iv) named), and the summary paragraph says O7 and O1
  are independent of the other leaves while O2, O3 and O5 each need O7 or a
  per-leaf proof.

The Lean E43 row is accurate: E43 is marked as not needed by any M2 leaf and
independent, `hAcc`/`hQTab` are still fields of the input bundle, `B2` is not
yet fed from the `56^(L-1)` loop, and the `(Q)` group loop and `QTabMem`
assembly are not done (gap map E43 and [lean-506-guard-q47-review-506.md](lean-506-guard-q47-review-506.md) §"The bundle"; the RAM38 build
caveat is now recorded, R-M2R3-11).

## 3. Item 3: the ranked list

**PASS with repairs R-M2R3-7.** The ten ranks are numbered 1-10 in order and
the ranking is explicitly labelled a **JUDGEMENT** ("Ranking by expected
progress toward closing leaves, not novelty"), not a proved statement. Rank
headers, served leaves and the two refutation-leaning packets are as recorded,
and no rank claims to close a leaf. I checked rank 1 against
[x10-o7-blind-506.md](x10-o7-blind-506.md) with its review (R-O7BL-1--3) and
against [x10-o7-spec-506.md](x10-o7-spec-506.md) with its review; the finding
is R-M2R3-7 above: the rank-1 statement of `149c00d9` is exactly Theorem FO-R,
which is proved and audited, and the repaired rank 1 attacks the remaining
open aggregated-spectrum question instead. Ranks 2-10 state the packets of the
second review's §3.2 with the same order; their obstructions are the recorded
repaired ones (for example rank 5 uses the R-M2R2-1 direction: certifying
`(M0)` is what proves `(6.1)` false; rank 9 uses the `1197/1200` pair data;
rank 10 uses the q41/q42 costs). I did not find a rank whose supporting fact is
a refuted or unrepaired form other than rank 1.

## 4. Item 4: the slot plan

**PASS with repairs R-M2R3-10.** The plan states the fair-rotation rule (cap
`5` research helpers and `2` Lean slots per cycle, no repeated leaf within a
cycle unless it is the only leaf with actionable work; E43 is a Lean slot),
and none of the eight research slots duplicates the running packets
`o1rig2audit` (O1 rig2 audit), `o3idcut` (O3 ideal-cut) or `o4ho2audit` (O4
`ho2` audit): the scheduled O1/O3/O4 packets are different (`TB`, the
`E-FORCE` remainder, `E => D`, the separating family, `ADM`).

- **R-M2R3-10.** At `149c00d9` the table had eight research slots but the cap
  check said "5 research helpers <= cap 5", and slots 1 and 5 were both O7;
  with slots 1-5 read as one cycle, O7 repeated inside a cycle although other
  leaves had actionable work. The Lean side also scheduled the four remaining
  E43 steps while `leanq48` is already running one of them, without counting
  it. *Repair:* the research slots are split into two cycles (`5 + 3`), slots
  5 and 6 are exchanged so cycle 1 is O7, O3, O1, O4, O5 and cycle 2 is O7,
  O3, O4 (no repeated leaf in a cycle), the cap check counts them exactly, and
  `leanq48` is counted against Lean cycle 1's cap of two. The rank order of §3
  is unchanged.

## 5. Item 5: the WRONG MERGED CLAIMS cross-check

**PASS with repairs R-M2R3-12.** The twelve numbered warnings map one-to-one,
in order, onto gap map §4 items 1-12, and each named source really carries the
unrepaired form: composition3 §6.4's `X6'` `(P-sound) OPEN`, the nstar8 and
`B = L` dispatch UNAUDITED labels, the same-length `(US)` constant, the six/
seven dense repair count, the self-contradictory alignment status line, the
stale shared-verify audit bullet, the `r2-mass-fp` `N*` comparison, the
unreviewed filtered-spectrum candidate, the overloaded `R1`/`R2`, the dispatch
Branch E slice, the stale x10-decoder §7 item 4, and the `L < 400` bullet.
Nothing from gap map §4 is omitted, and the eight at-risk bullets match their
gap-map entries (O1 `52500 C_eff`; O2 `Psi^sharp`; O3 `W_R1`; O4 `H_R1`;
O5 named classes; O7 `(MW)` and `(6.1)`; E43 `readLoop_runs`).

- **R-M2R3-12.** Two currently at-risk claims were missing. First, the dense
  note's repair 5 replacement `F*` witness at `n = 4D` is not established
  (`K4 > U` for `L = 2..100`; shared-verify-composition-audit §1.5), although
  the divergence conclusion stands independently. Second, Theorem 4.6's inline
  near-periodic list is incomplete (the `R2` concentration/bias control and
  full `(P-sound)`; the audit §5). *Repair:* both are now recorded in §5 (the
  first with item 4, the second with item 6).

## 6. Item 6: labels

**PASS with repairs R-M2R3-5, R-M2R3-6.** Every statement uses the note's
declared vocabulary (PROVED-AUDITED / PROVED-UNAUDITED / CONDITIONAL / OPEN /
REFUTED for cited notes, COMPUTED, JUDGEMENT, SOURCE FACT, RECORD), the only
upper-case `CLOSED` label is O6's, `PROVED-UNAUDITED` is applied only to the
unmerged rig2 note, and no leaf header carries anything but OPEN. The misuses I
found are the two repaired above: `H_SM` presented as a slice `(P-sound)`
result inside a RECORD paragraph (R-M2R3-5), and the unmerged x10-o5-front
values presented in a RECORD paragraph without their provenance, with the
note labelled PROVED-UNAUDITED when its audit says PASS with repairs
(R-M2R3-6). No statement is labelled PROVED-AUDITED without an audit: the
joint-pattern arm's audit is real (only its attribution was wrong,
R-M2R3-3), and FO-R is audited (R-M2R3-7).

## 7. Item 7: the verifier

**PASS with repairs R-M2R3-13.** I reran
`python3 docs/research/verify_506_m2_route3.py`: `OK: 146 route-review3 checks
passed (12 semantic mutations killed, 0 survived)`, exit 0. Every block calls
`check`, which raises through `fail` on failure, so block failures are fatal.
The script reads only and the sha256 of the review and of the verifier are
identical before and after the run.

- **R-M2R3-13.** Three defects. (a) Mutation `M3` claimed to change rank 1's
  leaf, but its replaced text ``**1. `O7` `` does not occur in the review, so
  the mutation was vacuous and was "killed" only because the rank regex found
  nothing. (b) `pinned_quote` used unbounded containment after whitespace
  normalisation, so a quote could match inside a longer word. (c) Four checks
  were stale with the repaired review (the rig2 branch name, the
  x10-o5-front label, "Every leaf stays OPEN" with O6 closed, and O1's
  independence). *Repair:* M3 now mutates the real rank header and asserts the
  mutation applies; matching is token-bounded; the four checks follow the
  repaired records.

Further mutations of the repaired target verifier (a scratch copy of
`docs/research`, never the repository): in a separate run of `22` one-change mutations,
`13` are killed and `9` survive. The survivors are all facts the
verifier does not pin: `52500 -> 52501`, `485 -> 486`, `[601,640] ->
[601,641]`, `1080/1080 -> 1080/1081`, `C = 2 x 10^15 -> 2 x 10^16`,
`2^203 -> 2^204`, an inline `X6'` "proved" -> "open", a dependency-table cell,
and a gap-map fact (the gap map is loaded but never used). My verifier pins all
of these; the mutation experiment is the evidence for the R-M2R3-13 repair.

## 8. Item 8: scope

**PASS.** `git diff --stat origin/optimal-noisy..149c00d9` is exactly two files,
the review and its verifier; the gap map is unchanged and carries no NOTE for
this review (my verifier checks that). The review states it proves no
estimator, no lower bound and no branch, and I found none: no theorem is
stated as new or complete, every leaf stays OPEN, milestone 2 is not claimed,
and E43 stays OPEN. Exactly `epsilon = 1/20` is used (no other rate occurs),
and there is no `axiom`, `sorry` or `admit` (no Lean file is touched on the
branch at all). No label is changed: the review adds notes and judgements, and
my repairs correct record forms only. The one place where the target records a
stronger status than before (x10-o5-front PROVED-AUDITED) is not a label
change: it is a citation of an audit that exists on another branch, and the
note is still not merged.

## 9. Repairs

| Repair | Item | Where | Repair |
|---|---|---|---|
| R-M2R3-1 | 1 | §0 | The near-periodic obligations add the `R2` concentration/bias control and full `(P-sound)` (shared-verify §5, audit §5). |
| R-M2R3-2 | 1 | O1 | `TB = PB1 \ A3*` (triple-balanced only at `L = 400`); `r0 in [3,L]`, `[4,L]` only for triple-balanced truths, everywhere; `S_401` coverage cited to the pair audit's item 1; `H7^Q` completeness cited to E32. |
| R-M2R3-3 | 1 | O1 | The joint-pattern arm is attributed to x10-o1-jp, the vertex arm to x10-o1-pair. |
| R-M2R3-4 | 1 | O4 | `NP1-home \ VC`: branch-level slice `(P-sound)` at `1.575 x 10^12` without `(ALIGN)`/`(NOBIAS)`; the tag-level certificate is `RIG`, refuted at `L = 2000`. |
| R-M2R3-5 | 1, 6 | O5 | `H_SM` is `(P-complete)` (Theorem S), not a slice `(P-sound)` class. |
| R-M2R3-6 | 1, 6 | O5, provenance, rank 6 | x10-o5-front is PROVED-AUDITED with R-O5FR-1--5 (not merged; repaired form on `research/506-s50-o5frontfix-20261220`), and the rig2 branch is `research/506-s50-o1rig2-20261220`; the frontier numbers are marked with their provenance. |
| R-M2R3-7 | 1, 3 | O7, rank 1 | Theorem FO-R is recorded as proved and audited; the served rank-1 statement is replaced by the aggregated-spectrum question at the FO-R pair (R-O7SA-2) at the same rank, with the reason recorded; `(P-sound)` for O1-O5 becomes the remaining halves of O2-O5. |
| R-M2R3-8 | 1 | O7 | `Psi^sharp_u` is header, `V_{u+2}` and `Psi_long_{u+2}`; "noiseless" becomes "noisy support-restricted" (`Psi_N`). |
| R-M2R3-9 | 2 | dependency table | O1's O7 `(P-sound)` half is optional (own tag-0 proof at `52500 C_eff`); O1 is independent for closure; the summary follows. |
| R-M2R3-10 | 4 | slot plan | Two research cycles (`5 + 3`) with no repeated leaf in a cycle (slots 5/6 exchanged); the cap check counts them; `leanq48` is counted against Lean cycle 1. |
| R-M2R3-11 | 1 | E43 | The RAM38 root-build caveat is recorded. |
| R-M2R3-12 | 5 | §5 | The dense `F*` witness caveat and the Theorem 4.6 near-periodic omission are recorded. |
| R-M2R3-13 | 7 | verify_506_m2_route3.py | Non-vacuous M3, token-bounded pins, and the four stale checks updated. |

No repair changes a label, closes a leaf, or changes the rank order.

## Ledger

**Question.** At exactly `epsilon = 1/20` and under the #506 scope lock, is the
third M2 route review at `149c00d9` faithful to the merged record in its
plain-words summary and per-leaf RECORD rows, in its dependency table, in its
ranked packets and their supporting facts and obstructions, in its slot plan
under the 5-helper/2-Lean caps and fair rotation, in its cross-check of merged
claims not to reuse, in its labels, and in its companion verifier, and does it
change no label and claim no new theorem?

**Result.** Yes, with repairs. The review is a genuine reconciliation: every
leaf stays OPEN, M2 is not claimed, E43 stays OPEN, exactly `epsilon = 1/20` is
used, the gap map is unchanged, and the composition and shared-verify claims it
imports are the audited ones. Thirteen record repairs are made: the incomplete
near-periodic list; four O1 record forms (`TB`, `r0`, the `S_401` citation,
E31/E32); the joint-pattern attribution; the `NP1-home` slice soundness; `H_SM`;
the provenance and labels of the two unmerged notes; the already-served rank 1
(FO-R is proved and audited, so rank 1 now attacks the aggregated spectrum);
`Psi^sharp`'s full definition and the `Psi_N` name; O1's independence; the
rotation cycles and `leanq48`; the RAM38 build caveat; two §5 omissions; and
the target verifier's vacuous M3, unbounded pins and stale checks. The ranking
order is unchanged. No leaf is closed and no label is changed.

**Epistemic class.** Independent documentation audit (reconciliation of
audited notes) with JUDGEMENTS only where the target itself judges (distance
and ranking). No new mathematics, no estimator, no lower bound, no Lean. The
labels of the cited notes are imported, not re-verified.

**Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; the gap map
and cited notes as merged on `origin/optimal-noisy` at `1a11698e`, plus the two
unmerged notes at their stated branches; the repaired forms of the cited
reviews; `t >= 3`.

**Evidence.** The audited review and verifier at `149c00d9`; the gap map
Sections 1-5 with the AUDIT-STATUS paragraphs of the cited entries;
composition3 with its audit; shared-verify-composition with its audit; the
first and second route reviews with their audits; the balance note with its
audit; x10-o7-blind with its review and x10-o7-spec with its review; the
per-leaf notes and reviews cited in §1; and
[verify_506_m2_route3_audit.py](verify_506_m2_route3_audit.py) (`4124` exact
checks, about `3.7` s, `25.6` MB peak, 25 non-vacuous mutations killed).

**Failed approaches.** Trusting a merged route review's rank statement without
checking whether a later merged theorem already served it (rank 1: FO-R).
Trusting a "strongest audited fact" list to be complete. Reading `TB` as the
triple-balanced set at every length (R-TB1) and `r0 in [4,L]` without the
triple-balanced qualifier (R-O1JP-4). Citing a repair ID from memory (R-O1P-3
is the theorem-citation fix, not the `S_401` coverage). Reading `H_SM` as a
`(P-sound)` class. Treating an unmerged note as unaudited without checking its
audit branch. Counting eight research slots as five. Reading `Psi^sharp` as
two conjuncts. Trusting a verifier's mutation count when one mutation never
applies (`M3`).

**Recommended next packet.** Rank 1 as repaired: decide the aggregated `r`-mer
spectrum at the FO-R pair for `1 <= r <= L-1` (R-O7SA-2), with the `r = 1`
and `r = L` endpoints settled only in the repaired scopes (Spec-1 under
order-`L` equality, Spec-2). Rank 2 (the `E-FORCE` short-end remainder for O3)
and rank 3 (deciding `TB` for O1) remain the best parallel bets.

**Branch and commit.** `research/506-s50-m2route3audit-20261221`, based on
`origin/research/506-s50-m2route3-20261221` at `149c00d9` with
`origin/optimal-noisy` (`1a11698e`) merged first (a no-op, already an
ancestor); the repairs, [verify_506_m2_route3_audit.py](verify_506_m2_route3_audit.py)
and this note are committed there (signed commit, `Co-authored-by` per
`AGENTS.md`).

Overall for merge into `optimal-noisy`: **PASS with repairs** R-M2R3-1--R-M2R3-13 (no label changed; every leaf stays OPEN and milestone 2 is not claimed).

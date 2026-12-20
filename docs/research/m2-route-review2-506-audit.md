# Independent audit of the second M2 route review: leaf summaries, no-closure claims, ranked packets, verifier and scope (#506, milestone 2)

Status: **independent audit, 2026-12-20**, branch
`research/506-s50-m2route2audit-20261220`, based on
`origin/research/506-s50-m2route2-20261220` at `1b449b55` with
`origin/optimal-noisy` merged first (`c96c3768`; already an ancestor, so the
merge is a no-op). Audited object:
[m2-route-review2-506.md](m2-route-review2-506.md) with
[verify_506_m2_route2.py](verify_506_m2_route2.py), against the #506 scope
lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and the
merged record [m2-gap-map-506.md](m2-gap-map-506.md) (Sections 1-5), the
composition [composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md), the newer
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
and the first route review [m2-route-review-506.md](m2-route-review-506.md)
with its audit [m2-route-review-506-audit.md](m2-route-review-506-audit.md).
I did not write the audited review; every check below is from scratch. No
Lean, no new estimator, no lower bound, and no milestone completion is
claimed.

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
[verify_506_m2_route2_audit.py](verify_506_m2_route2_audit.py) (standard
library only, exact integers and `Fraction`s, no floating point in any
decision, written from the definitions and sharing no code with the target
verifier). It runs 155 checks in about 1.5 s at 24.5 MB peak RSS. The blocks
are: the scope-lock clauses and the absence of any other noise rate; the O5
covering arithmetic parsed from the review, with an independent all-positive
series `ln 2 = sum_k 1/(k 2^k)`; the two-run range parsed from every
occurrence; the ten ranks with ranks 1-4 pinned to `O7, O3, O1, O4`; a
sentence-level no-closure scan; every local citation; record pins as exact
quotes of the cited notes and the gap-map NOTE; the git diff against
`origin/optimal-noisy`; the target verifier run as a black box on mutated
copies; and mutation self-tests of the blocks themselves.

## 0. Verdicts

| Item | Verdict |
|---|---|
| 1. Per-leaf summaries match the merged notes and reviews | **PASS with repairs** (one mismatch, R-M2R2-2) |
| 2. Nothing is claimed closed (no leaf, no M2/M3/M4, no theorem) | **PASS** |
| 3. Ranked packets stay inside the scope lock | **PASS with repairs** (R-M2R2-1; the rank order is the requested one) |
| 4. The ranking is a genuine update of the first review's ranks | **PASS with repairs** (R-M2R2-4) |
| 5. The plain-words summary is accurate and does not overstate | **PASS with repairs** (R-M2R2-3) |
| 6. The verifier is non-vacuous and parses exactly, not by substring | **PASS with repairs** (R-M2R2-5) |
| 7. Scope: no new mathematics, no label upgrade, gap map unchanged except the NOTE | **PASS** |
| 8. Directive 5's audit spec (items 1-3) | **PASS with repairs** (recorded in §8) |

Overall: **PASS with repairs**; no leaf is closed, no label is changed, and
milestone 2 is not claimed.

## 1. Item 1: the per-leaf summaries against the merged record

I went leaf by leaf through `O1`, `O2`, `O3`, `O4`, `O5`, `O6`, `O7`, `O8`
and `E43`, and checked each statement of Sections 1 and 2 of the review
against the leaf's gap-map entry, its cited notes and their reviews. Most
statements reproduce exactly. The mismatch is:

- **M1, repaired R-M2R2-2.** `m2-route-review2-506.md` line 363 of
  `1b449b55` dates the decoder-remainder packet `2026-12-20`; that packet
  and its audit are `x10-o4-dec-506.md` / `x10-o4-dec-506-review.md` at
  `2026-12-19 22:32` (`5a9de44d`, `37d7d4b7`), while the slice packet is
  `2026-12-20 02:02` (`eade4a9c`). *Repair:* the bullet now reads
  `2026-12-19/20`.

Statements checked and found consistent (a selection, with the source):

- **O1.** `52500 C_eff`, `C' = 1252698796`, `C_eff = max(C_Q(Q), C')` are in
  [x7-residual-506.md](x7-residual-506.md); the residual `lcm(varying) >
  127L/128`, no arm `(A),(B),(C_Q),(E)`, `not (D)` with `D > n/4` is the
  x7-residual/x7-tail statement; the `S_401` record correction, the
  `r0 <= L-1` failure (R-O1P-1) and the `r0 in [4,L]` standing are the
  x10-o1-pair audit; `V = 3307/3136` and the `O(1)` chain maximum are the
  x10-o1-jp note and audit; the sparse-inversion obstruction is
  [x7-sparse-506.md](x7-sparse-506.md).
- **O2.** `1197` of `1200` windows, `rank R = 2`, `max |R| = 196/225`, the
  `190/333/485` frontier and the `(7.30, 7.31) x 10^-12` bracket are
  [r2-full-506.md](r2-full-506.md); `A^{h-1}C` and the sub-read obstruction
  are [r2-open-506.md](r2-open-506.md) Theorems 2.2 and 3.2; the two-point
  test below `3 N*`, the six unit circulations with exactly two single-cycle
  words `S`, `T` and the `Psi^sharp` scope are [r2-pos-506.md](r2-pos-506.md)
  (repaired by [r2-pos-506-review.md](r2-pos-506-review.md)).
- **O3.** `LIMIT-Z` for every `q,rho,k` (both inclusions), the
  `S0`-conditioned `E-FORCE`, `ROT-CLS-(1)` for `q | m` and for `q ∤ m` with
  `h < 2d` are the limitz/revz/base11/s0 record; `D = b b^-`, the full
  `D`-system `= locus(g12)`, complement invariance, the `q = 6` rotation
  refutation and `SYM-RED` are [x10-o3-sym-506.md](x10-o3-sym-506.md) with
  its audit; the `1080/1780/2699/4941` counts are the s0 and sym deep scans.
- **O4.** `c_R1 = C_0 = 3 x 10^12` (`E19/E29`), `3.15 x 10^11` for the
  folding amplification, `10^18 N*` and `2^205`/`2^210` for `WIDE`,
  `out_inv16` as PROVED-UNAUDITED (`E30`), `ADM` at `10^13 N*` registered at
  tag 21, the `E! 2^E` excess bound, the `E <= 1` class, the `L = 2000`
  all-lag collision and tag 22 are the x10-o4-dec/slice entries with their
  audits; law13's all-`N` two-sided `(MI)` is [x10-o4-law13-506.md](x10-o4-law13-506.md)
  with its audit, and `(Info-Upper)` stays a conjecture.
- **O5.** `C_slice = 2.5 x 10^19`, `1.575 x 10^12`, `N_q = 32L(u+2)`,
  `p_loc`, `c`, `s`, the `c - 2 z_0 + s` covering and `z_need` are the
  res10-res12 and earlier O5 entries; the exact satisfiable box tuple is
  [x10-o5-res14-506.md](x10-o5-res14-506.md).
- **O6.** Closed at `E24`, as the review says.
- **O7.** `Psi^sharp` at `2^203`/`2^206`; the width-`k` support checks;
  `(MW)` on `[4,600] \ {465}`, `[601,640]`, `5000`; `(6.1)` on
  `[4,464] u [466,600]`, false at `465`; `(H-cov)` refuted for `L >= 20000`;
  Theorem Q false in general and open at the pair; the fixed-order blind
  pairs; the seven dense `L` failing - all are the o7be/anti6/quant/tq/
  lemmaw-select/dense entries with their audits. The btag audit is
  [x10-o7-btag-506-review.md](x10-o7-btag-506-review.md): it confirms
  `(MW)` only as `L != 465`, that Lemma W restricted to the support
  projection is not proved and that no "Lemma SEP" is claimed at this scope.
- **O8.** `X5(5)` is not used by Theorem 3.1'' (Proposition 5.1''), the
  polynomial upper bound `N* <= 4 B^4 (B+u)` is [psound-wide-506.md](psound-wide-506.md)
  Lemma Upoly; the review places it off the critical path without claiming it.
- **E43.** The guard's `K <= 800008 (nL + 1)` and the additive `Kpre` frame
  are [lean-506-guard-q41-506.md](lean-506-guard-q41-506.md); `preCodeW`
  runs `30 L + 43` steps and leaves `GMem` at `gBase` and `CntMem` at `cb`,
  changing nothing outside `[gBase, gBase+L)` and `[cb, cb+4)`, per
  [lean-506-guard-q42-506.md](lean-506-guard-q42-506.md) and its review.
  `E43` stays `OPEN`, as the gap map's `E43` entry says.

## 2. Item 2: nothing is claimed closed

**PASS.** The opening says "every leaf discussed stays **OPEN** and
milestone 2 is **NOT CLAIMED**", and the ledger says "No leaf is closed and
M2 is not complete." Every leaf section ends in a distance judgement, not a
closure; the `Closes M2 if proved?` lines are conditional questions or
explicit negations ("alone it does not close M2", "it does not by itself
close M2"). Both admitted combinations are `CONDITIONAL`. `O6` is the only
closed node and is cited at `E24`. `E43` is treated as an `M3` obligation
and is not claimed. `M4` is not claimed anywhere. Theorem 3.1'' and Theorem
4.6 appear only as conditional implications, with their audited
unconditional parts named. No theorem is stated as complete beyond the
merged record.

## 3. Item 3: the ranked packets inside the scope lock

**PASS with repairs R-M2R2-1.** All ten ranked packets and the review's
other recommendations work at exactly `epsilon = 1/20`, keep the estimator
blind to `h` and `B`, aim at the `C N*` scale uniformly in `B >= L` and
`0 < delta <= 1/8`, and stay in worst-case `O(nL)` word-RAM work. No packet
names another noise rate, a fixed-`L` extension, a known-length-only
algorithm, heterogeneous read lengths or a benchmark. Rank 10 (`E43`) is a
named milestone-3 obligation, which the scope lock allows, and the review
says it does not shorten the M2 route. The requested order holds exactly:
rank 1 is general fixed-order blindness for `O7` (refutation-leaning),
rank 2 the `E-FORCE` short-end remainder for `O3`, rank 3 deciding `TB` for
`O1`.

- **M2, repaired R-M2R2-1.** Line 728-731 of `1b449b55` attached
  "(which would prove `(6.1)` false and retire the pair)" to *refuting*
  `(M0)`. At the pair's inert upper side, [x10-o7-qpair-506.md](x10-o7-qpair-506.md)
  §1 states `(6.1)` iff `u_g(7/8) >= v_S(1/8)`, and
  [x10-o7-quant-506.md](x10-o7-quant-506.md) §3 says `(M0)` is necessary and
  sufficient; so `(M0)` (the inequality `u_g < v_S`) is equivalent to
  `(6.1)` being false. *Certifying* `(M0)` proves `(6.1)` false; *refuting*
  it would prove `(6.1)`. *Repair:* the packet now says this explicitly and
  attaches the `(6.1)`-false conclusion to certifying the inequality, the
  anti-concentration route to refuting it. The ranking itself is unchanged.

## 4. Item 4: the ranking is a genuine update

**PASS with repairs R-M2R2-4.** Section 3.1 maps each of the first review's
eight ranks to the packets served and what they achieved, and Section 3.2 is
a new ranking, not a repetition. Rank by rank the first ranking becomes:
1 tag -> 1 blindness; 2 box criterion -> 5 `(M0)`; 3 O1 pair-balanced arm ->
3 `TB`; 4 O4 `RES \ H_R1` decoder -> 4 beyond-pair separating family;
5 O5 far-singleton -> 6; 6 O3 `Z-G-LOCUS` -> 7 `E => D`; 7 O2 second pair ->
9 exact Chernoff; 8 O4 `NP1-home` certificate -> 8 `ADM`; with new entries
2 (`E-FORCE` short end) and 10 (`E43`). The reordering is driven by the
recorded outcomes (the btag audit on rank 1, the `E-FORCE` remainder, the
`TB` gap), not by restating the old list.

- **M3, repaired R-M2R2-4.** Several packets listed as "served since" in
  the Section 3.1 table predate the first review (committed 2026-12-19
  21:50): `be`, `mw`, `dense`, `quant`, `tq`, `qpair` (O7), `res12`,
  `res13` (O5) and the `LIMIT-Z` chain (O3) were already read by it - its
  Section 0 table names exactly these notes. Every rank does have a packet
  after it (`btag`; `m1`; `pair`/`jp`; `slice`; `res14`; `zglocus`/`sym`;
  `win`; `np1`), so the sentence "every one has had at least one packet" is
  true on the date reading. *Repair:* the table header and the sentence now
  say "in this round (some were already read by the first review)" instead
  of implying that all listed packets are new.

## 5. Item 5: the plain-words summary

**PASS with repairs R-M2R2-3.** The summary is accurate about the state:
six remaining pieces (O1-O5, O7), none closed; the composition is a valid
conditional theorem; the shared check lost ground; the near-full band has
structural progress but no general branch and no soundness; three
undecoded kinds and a refuted certificate at a concrete length for the
shortest-genome decoder; no working middle-band branch; many special classes
but no universal soundness proof. It does not overstate what is known.

- **M4, repaired R-M2R2-3.** Lines 49-52 of `1b449b55` said "Since the
  first review, the shared-check piece has lost ground"; the losses it
  lists (the finite box range, the failure at `465`, the refuted quantile
  step) are already in the first review's own O7 entry, and the packets
  after it (`btag`, `m1`) confirmed rather than newly established them.
  *Repair:* the sentence is no longer attributed to the period after the
  first review, and the note now records that the first review already had
  these losses and that nothing since reversed them.

## 6. Item 6: the verifier

**PASS with repairs R-M2R2-5.** The target verifier reruns `OK: 42
route-review2 checks passed` in 0.04 s at `1b449b55` (and `OK: 58` after the
repair). It is not vacuous overall: the citation block really parses every
markdown link of the review and checks the file exists, the rank block
parses the ranked lines, and the no-closure block reads the review. But it
was vacuous or stale on three statement-level points:

- **F1, repaired R-M2R2-5.** Blocks `[A]` and `[B]` never read the review.
  `[A]` hardcoded `p_loc` and the covering targets, including
  `0.588991910282`, which the audited review does **not** state - it is the
  first review's `res10` constant - and `[B]` computed
  `len(set(range(4,465)) | set(range(466,601))) == 596`, a pure arithmetic
  identity. I confirmed this on a copy of `docs/research` with the verifier
  and review at `1b449b55`: replacing `[466,600]` by `[465,600]`, replacing
  `0.588869560347` by `0.588869560348`, or renaming rank 1's `O7` to `O1`
  each still printed `OK: 42 route-review2 checks passed`; only breaking a
  citation was caught. *Repair:* `[A]` now parses `p_loc`, `c`, `s`, the
  covering end and `z_need` from the review and pins them with exact
  brackets, `[B]` parses every `[a,b] u [c,d]` occurrence and requires
  `[4,464] u [466,600]`, and `[E]` requires the first four leaves in the
  order `O7, O3, O1, O4`. The audit verifier reruns these four mutations as
  a black-box test and all are now rejected while the unmutated copy
  passes.
- **F2, recorded (coverage limit, mitigated).** The record pins of `[D]`
  and the no-closure sentence of `[F]` are substring tests; a token can
  occur in text that does not support the claim. The repair replaces the
  short tokens by longer exact quotes (for example "is confirmed only as
  `L != 465`" and the exact `q42` sentence), which is what the audit
  verifier pins. This is a strength limit, not a false claim: every pinned
  quote is exact in the cited note.

## 7. Item 7: scope

**PASS.** `git diff --stat origin/optimal-noisy..1b449b55` is exactly three
files: `m2-gap-map-506.md` (+1 line), `m2-route-review2-506.md` (new, 840
lines) and `verify_506_m2_route2.py` (new, 128 lines). The gap-map addition
is the single NOTE line

```
NOTE (2026-12-20): the second route review [m2-route-review2-506.md](m2-route-review2-506.md) updates the ranking after the first review's ranks 1-8 were served; it changes no label.
```

and no other gap-map line is added or removed. I checked the NOTE against
the review: it is a ranking review and it changes no label. No Lean file,
no manuscript, no other research note is touched. The review claims no new
estimator, lower bound or branch, and I found none: every `PROVED` label it
uses is imported from a merged, audited note (Section 1 above). No label is
upgraded: `O1`-`O5`, `O7` and `O8` stay `OPEN`, `O6` stays closed, `E43`
stays `OPEN`, `E27` keeps its label. My own branch adds only this audit and
its verifier (and the two repaired target files); the audit verifier checks
that diff by `git`.

## 8. Item 8: Directive 5's audit spec

**PASS with repairs, recorded explicitly.** Directive 5 asks for the same
three checks as items 1-3. They are: every per-leaf summary matches the
merged notes and reviews (item 1, PASS with R-M2R2-2); nothing is claimed
closed (item 2, PASS - no leaf, no `M2`/`M3`/`M4`, no theorem); the ranked
packets stay inside the scope lock (item 3, PASS with R-M2R2-1, with rank 1
general fixed-order blindness for `O7`, rank 2 the `E-FORCE` short-end
remainder for `O3`, and rank 3 deciding `TB` for `O1`).

## 9. Repairs

| Repair | Where | Repair |
|---|---|---|
| R-M2R2-1 | `m2-route-review2-506.md` §3.2 rank 5 | The `(6.1)`-false conclusion is attached to certifying `(M0)` (`u_g < v_S`), which is equivalent to `(6.1)` false at the inert-upper pair; refuting `(M0)` would prove `(6.1)`. The anti-concentration route is attached to the refutation. |
| R-M2R2-2 | `m2-route-review2-506.md` O4 proved list | `2026-12-20` -> `2026-12-19/20` for the decoder-remainder and slice packets. |
| R-M2R2-3 | `m2-route-review2-506.md` plain-words summary | The shared-check losses are no longer attributed to the period after the first review; the note records that the first review already had them. |
| R-M2R2-4 | `m2-route-review2-506.md` §3.1 | The service table and its sentence say "in this round", marking that some listed packets were already read by the first review. |
| R-M2R2-5 | `verify_506_m2_route2.py` | `[A]`/`[B]` parse the review instead of hardcoding (and drop the stale first-review constant `0.588991910282`), `[E]` pins the order of the four top packets, `[D]` uses longer exact quotes. |

No repair changes a claim about the mathematics, a label or the ranking.

## Ledger

**Question.** Is the second M2 route review at `1b449b55` faithful to the
merged record leaf by leaf, free of closure claims, inside the scope lock in
its ranked packets, a genuine update of the first review's ranking,
accurate in its plain-words summary, mechanically checked by a non-vacuous
verifier that parses exactly, and free of new mathematics or label
upgrades?

**Result.** Yes, with repairs. One per-leaf record mismatch (the O4 packet
date), one inverted parenthetical in rank 5, one temporal overstatement in
the plain summary and one loose service-table header are repaired as
R-M2R2-1 to R-M2R2-4, and the target verifier's stale or vacuous blocks are
repaired as R-M2R2-5. No leaf is closed, no label is upgraded, and
milestone 2 is not claimed. The ranking's requested order (O7 blindness,
O3 `E-FORCE`, O1 `TB`) is exact.

**Epistemic class.** Independent documentation audit (reconciliation of
audited notes) with JUDGEMENTS only where the target itself judges
(distance and ranking). No new mathematics, no estimator, no lower bound,
no Lean. The labels of the cited notes are imported, not re-verified.

**Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; the gap map
and cited notes as merged on `origin/optimal-noisy` at `c96c3768`; the
repaired forms of the cited reviews; `t >= 3`.

**Evidence.** The audited review and verifier at `1b449b55`; the gap map
Sections 1-5; composition3 with its audit; shared-verify-composition; the
first route review with its audit; the per-leaf notes and reviews cited in
§1; and [verify_506_m2_route2_audit.py](verify_506_m2_route2_audit.py)
(155 exact checks, 1.5 s, 24.5 MB peak).

**Failed approaches.** Trusting a verifier's `OK` count as evidence that
each block reads the audited object (blocks `[A]`/`[B]` did not). Reading
the rank-5 parenthetical as consistent with the `(M0)`/`(6.1)` equivalence
without checking the direction. Treating the service table's "since" as
strictly post-review without checking commit times. Attributing a loss to
the period after the first review when the first review already recorded it.
Treating a substring pin as a structural parse.

**Recommended next packet.** No further route-review packet is needed.
The substantive next packets remain the review's ranks 1-3: general
fixed-order blindness for `O7`, the `E-FORCE` short-end remainder for `O3`,
and deciding `TB` for `O1`.

**Branch and commit.** `research/506-s50-m2route2audit-20261220`, based on
`origin/research/506-s50-m2route2-20261220` at `1b449b55` with
`origin/optimal-noisy` merged first; the repaired review, the repaired
target verifier, `verify_506_m2_route2_audit.py` and this note are committed
there (signed commit, `Co-authored-by` per `AGENTS.md`).

Overall for merge into `optimal-noisy`: **PASS with repairs** R-M2R2-1-R-M2R2-5 (no label changed; every leaf stays OPEN and milestone 2 is not claimed).

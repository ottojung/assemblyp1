# Independent audit of the O5 joint-law ceiling packet (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **independent audit; PASS with repairs R-O5JL-1--R-O5JL-8 (applied on
this audit branch); the universal O5 statement stays OPEN and O5 stays OPEN.**
No leaf is upgraded, no milestone is completed, no general lower bound is
claimed, and the packet's note is not Lean-checked.

Session 50, audit packet `o5jointlawaudit`, 2026-12-22, branch
`research/506-s50-o5jointlawaudit-20261221`, based on the audited packet branch
`research/506-s50-o5jointlaw-20261221` (tip `d2c821a3`, which is
`origin/optimal-noisy` at `012ebd1f` merged with the packet commit `021f91e2`),
and on `origin/optimal-noisy` (`012ebd1f`) for every imported note. Exactly
`eps = 1/20`; no other noise rate is considered; the goal is unchanged.

Audited note: [x10-o5-jointlaw-506.md](x10-o5-jointlaw-506.md).
Audited verifier: [verify_506_x10_o5_jointlaw.py](verify_506_x10_o5_jointlaw.py).
Audit verifier: [verify_506_x10_o5_jointlaw_audit.py](verify_506_x10_o5_jointlaw_audit.py)
(my own code, standard library only, no repository module imported).

## 0. Verdicts

| Item | Verdict |
|---|---|
| 1. The clustering identity | **PASS** |
| 2. The target `K > K_req` | **PASS** |
| 3. The order-2 ceiling | **PASS with repair R-O5JL-1** |
| 4. What a strict improvement needs | **PASS with repairs R-O5JL-4** |
| 5. Every exact computation | **PASS with repair R-O5JL-3** |
| 6. Imports | **PASS** |
| 7. Failed approaches | **PASS** |
| 8. Scope | **PASS** |
| 9. The verifier | **PASS with repairs R-O5JL-8** |
| 10. The gap-map update | **PASS with notes** |

Overall for the packet: **PASS with repairs R-O5JL-1--R-O5JL-8**.

## 1. What is proved, and what I re-derived

I rebuilt the object from the definitions, not from the packet verifier: my own
Aho-Corasick automaton on the sixteen anchor windows, my own hit DP over the
`31` windows containing an origin, my own two-origin joint DP over
`60^(31+|s|)`, and my own exact exhaustive enumeration of the literal read law
on small `SING` words.

* **Item 1, the clustering identity: PASS.** With
  `alpha = P[N >= 2, O_0]`, `K := Sigma0 - alpha`, the identities
  `alpha = p_loc - P_0`,
  `Sigma0 = E[(N-1) 1_{O_0}] = E[(N-2)_+ 1_{O_0}] + alpha`, hence
  `K = E[(N-2)_+ 1_{O_0}]`, and
  `Psi_0 = 2 p_loc - P - 1/10 - 2 Sigma0 + 2K` are exact (Lemma 2.1). The
  audit verifier checks them on four small words by exhaustive enumeration
  (`L = 5..7`, anchor window `2` and `3`), together with
  `Psi_0 = P - 2Q - 1/10` and `f(0) = p_loc` at `w = 16`; the Remark 2.1a
  identity `E[(N - 2 1_{O_0}) 1_{N>=2}] = K + E[N 1_{N>=2} 1_{O_0^c}]` also
  holds exactly on every instance.
* **Item 2, the target: PASS.** `Psi_0 > s` is equivalent to
  `K > Sigma0 + (P + 1/10 + s - 2 p_loc)/2 = K_req` by exact rearrangement,
  and the audit verifier checks the equivalence at three values of `s` on
  every small instance and the identity `K = K_req + slack` on the ledger.
* **Item 3, the order-2 ceiling: PASS with repair R-O5JL-1.** Theorem 3.1 is
  exactly the statement that every bound `alpha <= g((m_d))` valid for all
  systems with marginals `m_d` obeys `g >= min(1, sum m_d)`: the disjoint
  realization attains `sum m_d`, and (for `sum m_d > 1`) a covering
  realization attains `1`. Corollary 3.2 is exactly the `A_d = O_0 cap O_d`
  case, and its "moreover" for upper bounds on intersections is correct
  because the disjoint realization has zero intersections of every order.
  The theorem proves no more than that: it says nothing against an argument
  that uses model-specific structure rather than the numerical intersection
  data. The proof as written stopped at `alpha <= 1` in the `sum m_d > 1`
  case, which does not give `g >= 1`; repair R-O5JL-1 supplies the covering
  construction, and the audit verifier checks it exactly on rational atom
  spaces.
* **Item 4, what a strict improvement needs: PASS with repair R-O5JL-4.**
  The O5 goal remains labelled OPEN throughout, and the characterisation is
  correct in the exact form: to exclude the disjoint realization one needs a
  *lower* bound on an intersection of at least three origins (a lower bound on
  a marginal is already part of the data). I checked the record for any
  multi-origin lower bound or exact three-origin value and found none: only
  two-origin values, disjoint-window products and upper bounds are recorded,
  and the near-near pairs are explicitly uncomputed in the packet itself. The
  phrase "positive-correlation statement" is a gloss; the proved content is
  the lower-bound form. Repair R-O5JL-4 narrows the margin-line wording
  (below).
* **Item 5, every exact computation: PASS with repair R-O5JL-3.** The audit
  verifier recomputes `f`, `J(0,s)`, `S_sum`, `Sigma0`, `alpha`, `K`, `Amax`,
  `slack` and `K_req` for all eight family words with its own DP, and pins every
  cell of Table 1 at its printed precision. It reproduces
  `F1_140`: `Sigma0 = 0.790838286`, `alpha = 0.528658710`, `K = 0.262179576`,
  `K_req = 0.252948587`; `B_139`: `Sigma0 = 0.795135905`, `K = 0.265407918`;
  and the order-3 terms `Pair_far = 0.126308236`, `NearFar = 0.113648232`,
  `Triple_far = 0.006261563`, hence `Sum_pairs >= 0.239956468` and the
  near-near requirement `0.019253682`. As an independent control, the same DP
  reproduces the audited `X6080` displays `S_sum = 0.850870194`,
  `Sigma0 = 0.614381772331950` and `S1 = 0.236488421773056` to every printed
  digit. The only defect is the `L = 500` rows: every row is evaluated at the
  `L = 400` upper bracket `S_HI`, so the displayed `96.7%` is a bound at
  `S_HI`, not the actual `L = 500` fraction `96.1%`; repair R-O5JL-3 states
  both.
* **Item 6, imports: PASS.** All eight imported `P`, `P_0` displays equal the
  source notes' exact 15-decimal displays
  ([x10-o5-far2-506.md](x10-o5-far2-506.md),
  [x10-o5-qbound-506.md](x10-o5-qbound-506.md),
  [x10-o5-qsearch-506.md](x10-o5-qsearch-506.md),
  [x10-o5-fs-506.md](x10-o5-fs-506.md)), and each cited source exists with the
  cited label and a review recording a PASS. The repaired forms are used: the
  `RES'''` characterisation carries the `RES'` intersection, `s` is the
  R-O5R9-1 value, `Q` (not `S1`) is the located step, there is no
  `Tau = T_run`, and no claim removed by an earlier audit (the margin-line
  crossing, the `RES'''` form without `RES'`) is reintroduced. The packet
  header's base commit was repaired (R-O5JL-7).
* **Item 7, failed approaches: PASS.** Section 6 records the union bound and
  the Hunter tree, the no-hit route, the run structure, the recorded box, the
  `Q`-at-the-gate search and the direct Bonferroni-3 certificate, and none is
  used as a proof line: the Result still says the goal is not closed.
* **Item 8, scope: PASS.** The note says O5 stays OPEN (repeatedly), that no
  milestone is completed, and works at exactly `eps = 1/20`; it introduces no
  axiom, `sorry` or `admit` (it touches no Lean file), and neither O5 nor E23
  is upgraded.
* **Item 9, the verifier: PASS with repairs R-O5JL-8.** The count is pinned
  (`1236` after the repairs), every block failure is fatal (`FAILS` nonempty
  makes `main` return `1`), the note pins are exact parsing of cells, and the
  run is `12.6 s` at `34.7 MB` peak. Three defects were found and repaired:
  a vacuous check (`best == d["slack"] or True`), a vacuous `[V]` triple
  validation (at `L = 100` every triple has a near pair, so it compared
  `0 == 0`), and the `L = 500` margin decisions, which were only checked
  against the `L = 400` bracket `S_HI` (not sufficient for a *below*-margin
  conclusion at `L = 500`; the true decision holds at `s(500)` with margin
  `0.00157`). The gap-map `OPEN` label and the near-near requirement are now
  pinned as well. Sixteen further semantic mutations of the note and the
  gap map are each caught (see Section 3).
* **Item 10, the gap-map update: PASS with notes.** The packet added one
  progress paragraph under O5 and changed no label; the O5 entry and `ENTRY
  E23` stay OPEN. The paragraph is accurate except that its `96.7%` is at
  `S_HI` (covered by R-O5JL-3 in the note; the AUDIT-STATUS below records the
  `s(500)` value). This audit adds an `AUDIT-STATUS` quote to the O5 entry and
  does not upgrade the label.

## 2. Repairs

All repairs are applied on this audit branch.

* **R-O5JL-1** (Section 3, proof of Theorem 3.1). The `sum m_d > 1` case only
  said `alpha <= 1`, which does not imply `g >= 1`. The proof now contains
  the covering construction (greedy: each `A_d` covers the uncovered mass and
  fills the rest inside the covered set, possible since `m_d <= 1`), so
  `alpha = 1` is attained. The audit verifier checks the construction exactly
  on four rational marginal vectors.
* **R-O5JL-2** (Section 0(b)). "the union bound is `0.252949` above the
  threshold" is reversed: the union bound certifies `K >= 0`, which is
  `0.252949` *below* `K_req`. Corrected.
* **R-O5JL-3** (Section 0(b) and Table 1 header). Every row uses `S_HI =
  s(400)` upper bracket, which bounds `s(L)` for all `L >= 400`; the `B_139`
  fraction `96.7%` is therefore a value at `S_HI`. At `s(500)` it is `96.1%`
  (`K_req = 0.255043` against `K = 0.265408`), and the `B_151` slack is
  `-0.000785` (still negative). Both values are now stated and checked.
* **R-O5JL-4** (Section 0(b)). "reproducing the audited margin-line
  crossings" is narrowed to "bracketing the audited margin line (the crossing
  itself is only screened, not located: R-O5F-5, R-O5R11-2)", in accordance
  with the earlier repairs.
* **R-O5JL-5** (Section 0(c)). "terms at least an order of magnitude larger
  than `K`" is false: `Sigma0 = 0.79` is three times `K`. Replaced by the
  exact statement that `Sigma0` is three times `K` and that `Sum_pairs` must
  reach `0.259` against the computable `0.240`.
* **R-O5JL-6** (Section 4). "The displays are 15-decimal roundings" now says
  that the *imported* `P`, `P_0` displays are 15-decimal roundings and that
  Table 1 shows them at 9 decimals.
* **R-O5JL-7** (header and ledger). The packet was written at `0db5c984` but
  its branch was merged with `origin/optimal-noisy` at `012ebd1f`; both places
  now record the merge instead of the stale tip.
* **R-O5JL-8** (packet verifier). Four repairs, with the expected count
  updated `1229 -> 1236`: the vacuous slack-ordering check is now a real check
  over the `L = 400` above-gate words; the `[V]` triple aggregation is
  validated a second time at a toy with a nonzero triple sum; the `L = 500`
  rows are decided at `s(500)` (a rigorous bracket derived from the audited
  `ln 2` brackets); the near-near requirement `> 0.01925368` and the gap-map
  `OPEN` label are pinned. The packet verifier then prints
  `1236 checks, 0 failed` / `OK`.

## 3. The verifier: mutations

After the repairs I ran the packet verifier in a sandbox on sixteen semantic
mutations of the note and the gap map; every one is caught (nonzero exit):
a `P` cell, a `P_0` cell, a `Sigma0` cell, a `K` cell, a `K_req` cell, a
`Psi_0` sign, a length cell, a gate decision, a margin decision, `Pair_far`,
`NearFar`, `Triple_far`, a row label, two gap-map decimals, and a gap-map
`OPEN -> CLOSED` statement. Two prose mutations are recorded as outside its
scope and are not defects of a computation verifier: changing "proved here"
to "conjectured here" for Theorem 3.1, and changing the displayed `0.9648` to
`0.9548`; the second is pinned by the audit verifier instead.

## 4. Failed approaches

None is retried. My first two DP attempts in the audit had an off-by-fifteen
window indexing; they were corrected against the audited `X6080` control
before any value was used. The packet's own failed approaches (Section 6) are
recorded and not used.

## 5. Evidence

* `python3 docs/research/verify_506_x10_o5_jointlaw.py`:
  `1236 checks, 0 failed`, `OK`, `12.6 s`, `34.7 MB` peak.
* `python3 docs/research/verify_506_x10_o5_jointlaw_audit.py`:
  `536 checks, 0 failed`, `OK` (standard library only, no shared code).
* `python3 docs/research/verify_506_m2_gap_map.py`: `OK`.
* `python3 scripts/check-research-docs.py`: passed.

## Ledger

- **Question.** Is the O5 joint-law ceiling packet exact: the clustering
  identity, the `K`-form target, the order-2 ceiling, and the eight-word
  clustering ledger, at exactly `eps = 1/20`, `B = L`, `L >= 400`?
- **Result.** Yes, with repairs R-O5JL-1--R-O5JL-8. The two structural
  identities are exact, the ceiling is exactly Theorem 3.1 (its `sum m_d > 1`
  case completed), the characterisation of a new input is correct in its
  precise lower-bound form, and the ledger is independently reproduced. The
  `L = 500` fraction `96.7%` is at the `L = 400` bracket (`96.1%` at
  `s(500)`), and the packet verifier had two vacuous checks and an
  insufficient `L = 500` margin check; all are repaired.
- **Epistemic class.** Independent audit with an independently written exact
  verifier; no Lean, no general lower bound, no milestone completion.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; Definition P/V; the Section 1 imports at their audited scopes
  and repaired forms.
- **Evidence.** `verify_506_x10_o5_jointlaw_audit.py` (536 checks: own
  constants, exhaustive small instances, the X6080 control, the eight-word
  ledger, the order-3 terms, imports, scope, and the mutation harness).
- **Failed approaches.** None used; the packet's Section 6 list is recorded,
  not retried.
- **Recommended next packet.** As the packet recommends: a rigorous lower
  bound on a near-near three-origin probability plus a rigorous upper bound on
  `Sum_triples`, against the exact requirement `> 0.01925368` at `F1_140`; or
  a positive exactly computable clustering term on a genuine subclass.
- **Branch and commit.** `research/506-s50-o5jointlawaudit-20261221`, based on
  the packet branch and `origin/optimal-noisy` (`012ebd1f`); signed commits
  per `AGENTS.md`, pushed by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5JL-1--R-O5JL-8 (applied on this audit branch); the clustering identity, the K-form target, the order-2 ceiling and the eight-word ledger are independently reproduced, the universal O5 statement stays OPEN, and O5 stays OPEN**

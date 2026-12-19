# Independent audit of the M2 route review: leaf summaries, no-closure claims, ranked packets, verifier and scope (#506, milestone 2)

Status: **independent audit, 2026-12-19**, branch
`research/506-s50-m2routeaudit-20261219`, based on
`origin/research/506-s50-m2route-20261219` at `30a3fa11` with
`origin/optimal-noisy` merged first. Audited object:
[m2-route-review-506.md](m2-route-review-506.md) with
[verify_506_m2_route.py](verify_506_m2_route.py), against the #506 scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and the merged
record [m2-gap-map-506.md](m2-gap-map-506.md) (Sections 1-5), the composition
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md), and
[shared-verify-composition-506.md](shared-verify-composition-506.md). I did not
write the audited review; every check below is from scratch. No Lean, no new
estimator, no lower bound, and no milestone completion is claimed.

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
[verify_506_m2_route_audit.py](verify_506_m2_route_audit.py) (standard
library only, exact integers and `Fraction`s, no floating point in any
decision). It shares no code with the target verifier. It runs 298 checks in
about 1.2 s at 25 MB peak RSS: local links, the per-leaf table against the gap
map entries, 42 exact constants checked both in the review and in the note
that proves them, the O5 covering inequality recomputed from the exact
`p_loc` with an independent `ln 2` series (`ln(4/3) + ln(3/2)` through
`atanh`) and integer square roots, the O1 witness arithmetic
`h = (m+1)p`, every leaf label in the gap map tree, the no-closure sentences,
the scope-lock phrases, the eight ranked packets, the one-line gap-map diff
against `origin/optimal-noisy`, and the non-vacuity of the target verifier by
five mutations.

## 0. Verdicts

| Item | Verdict |
|---|---|
| 1. Per-leaf summaries match the merged notes and reviews | **PASS with repairs** (four mismatches, R-M2R-1, -2, -3, -5) |
| 2. Nothing is claimed closed | **PASS** |
| 3. Ranked packets stay inside the scope lock | **PASS** |
| 4. The ranked list is usable | **PASS** |
| 5. The verifier | **PASS with repair** (R-M2R-4) |
| 6. Scope: no new mathematics, no label upgrade, gap map unchanged except the NOTE | **PASS** |

Overall: **PASS with repairs**; no leaf is closed, no label is changed, and
milestone 2 is not claimed.

## 1. Item 1: the per-leaf summaries against the merged record

I went leaf by leaf through O1, O2, O3, O4, O5, O6, O7, O8 and E43, and checked
each statement of Sections 2.1-2.6 of the review against the leaf's gap-map
entry, its cited notes and their reviews. Most statements reproduce exactly.
The mismatches are these, with the line numbers of the audited commit
`30a3fa11`:

- **M1, repaired R-M2R-1.** `m2-route-review-506.md` lines 357-358 call the
  `out_inv16` slice `{k* = 15}` "PROVED-AUDITED, E30", while the gap map labels
  E30 `PROVED-UNAUDITED` (tree line 132; E30 entry lines 407-413, whose
  AUDIT-STATUS passes only Theorem I16). The review's own parenthesis, "the
  repaired note is not re-audited", contradicts its label. *Repair:* the label
  is now `PROVED-UNAUDITED`, with the audit of `I16` and the missing
  re-audit stated.
- **M2, repaired R-M2R-2.** `m2-route-review-506.md` line 193 cites the
  shared-one exclusion as "x10-o1-fibre Conjecture 5.1". In
  `x10-o1-fibre-506.md` it is **Conjecture 3.1** (line 200), there defined as
  Conjecture 5.1 of `x10-o1-share-506.md`; the note has no Conjecture 5.1.
  *Repair:* the citation now names Conjecture 3.1 and its origin.
- **M3, repaired R-M2R-3.** `m2-route-review-506.md` lines 259-260 say the
  exact-window multiplicity kind is "REFUTED as a competitive kind at the
  pair". `r2-full-506.md` line 87 proves the kind exponentially suboptimal on
  the pair but explicitly says "The kind is not refuted at `L = 400` (its
  constant ratio is of order `10^-5`)". *Repair:* the sentence now says
  "PROVED exponentially suboptimal, hence not competitive", and records the
  note's own wording and the `10^-5` ratio.
- **M4, repaired R-M2R-5.** `m2-route-review-506.md` line 12 promises "the
  three most recent notes and reviews of each open leaf" and line 92 listed
  `x10-o7-qpair`, `x10-o7-be`, `x10-o7-dense` for O7, omitting
  `x10-o7-mw-506.md` and its audit `x10-o7-mw-506-review.md`. The O7 entry
  records the four packets in the order qpair, mw, be, dense (git first
  commits `8b84f134`, `8e4128f4`, `c0f435b1`, `e2951ee6`), so the three most
  recent are mw, be, dense. *Repair:* the O7 row now lists mw, be, dense with
  their reviews (qpair remains cited in the text), and the target verifier's
  hardcoded expected set for O7 follows the repair; the check count is
  unchanged. This is a reading-list repair: qpair is the source of the
  `(6.1)` range and mw is superseded by be for `(MW)`, but the table's word
  "latest" is now exact.

Statements checked and found consistent (a selection):

- **O1.** `C_eff = max(C_Q(Q), C')`, `C' = 1252698796` and the `52500 C_eff`
  scale are in `x7-residual-506.md`; the pair-balanced `J = 1` witness
  `S = C^m W`, `m = 17921310237374902377966781967607865937338905871278056212439`,
  `h = (m+1)p` at `L = 400`, `p = 401`, with `(D)` and `D <= n/4` at `n = N_7`,
  is in `x7-o1-arm-506.md` and the gap-map O1 entry (the arithmetic
  `(m+1)*401 = h` is recomputed by the audit verifier); Theorem 2.1 of
  `x10-o1-fibre-506.md` proves the two-petal fibre `>= 2` at all
  multiplicities and Corollary 4.2 (as repaired R-F1) is the unconditional
  triple-balance consequence; the shared-one exclusion is proved only at
  `L = 3, 4`; `r0 = 4` is Conjecture 5.1 of `x7-o1-r0-506.md`; the residual
  `(a) lcm(varying) > 127L/128` with no arm, `(b) not (D)`, `D > n/4`, is the
  statement of `x7-tail-506.md` (independently audited, PASS with RA1-RA6).
- **O2.** `1197` of `1200` windows, `rank R = 2`, `max |R| = 196/225`,
  `n >= 190/333/485`, `m >= 345`, the `KL` bracket `(7.30, 7.31) x 10^-12`,
  `1.1 x 10^11` against `880000`, and `max(c_q,C_0) >= 6.7 x 10^6` are all in
  `r2-full-506.md`/`r2-open-506.md`; `A^{h-1}C` is Theorem 2.2 of r2-open;
  the sub-read obstruction is its Theorem 3.2 (repair R1); the score
  self-check failure is composition3 §6.3 `(F4)`.
- **O3.** `c_q = 5.25*10^14` (`x10-o3-reg-506.md`), `CHI_u` at `2^203`
  (`x10-r1-sound-506.md`), `S* = A^83 C` at `L = 71`
  (`long-read-soundness-506.md`), the span refutation with
  `rank{E_s} = 3 < 4` (`x10-o3-span-506.md`), `m <= 50` and `m <= 80` at
  `rho = 0` (`x10-o3-eid-506.md` and its review). After R-O3RZ-1/R-O3RZ-2 the
  record has `LIMIT-Z` proved for every `q, rho, k`, `E-FORCE` only in the
  `S0`-conditioned form, and `ROT-CLS-(1)` only for `q | m` or `h < 2d`; the
  review states exactly that, and the remainder `G-k in [1,q-1]`, `q ∤ k` is
  unreachable by `LIMIT-REDUCTION` per Proposition REMAINDER-UNREACHABLE
  (repair R-O3S0-1).
- **O4.** `c_R1 = 3x10^12` (`x10-decoder-506.md`), `3.15 x 10^11`
  (`x10-np1-506.md`), `2^205`/`2^210` and `10^18 N*` (`x10-o4-wide-506.md`,
  `x10-o4-reg-506.md`), Theorem CHAR (`x10-o4-next-506.md`); the `E30` label
  is M1 above.
- **O5.** `C_slice = 2.5 x 10^19` (`x10-decoder-half-506.md`),
  `1.575 x 10^12` (`x10-pe16-506.md`), `N_q = 32L(u+2)` (the shiftmass
  re-audit review), the exact `p_loc = 2019089894973348173767 /
  2621440000000000000000` (`x10-anchor-off-506.md`), and
  `0.588991910282`, `0.0294352505`, `+0.046` (`x10-o5-res11-506.md`); the
  FKG step, the rejected `6 x 10^8 N*` claim and the `A^{399}C`/`A^{398}CG`
  refutation are in the gap-map O5 entry and `x10-o5-res2-506.md`.
- **O6.** Closed at E24, exactly as the review says.
- **O7.** `[4,464] u [466,600]` positive, `465` refuted (`x10-o7-qpair`);
  `(MW)` on `[4,600]` except `465` (`x10-o7-be`, R-O7BE-1-R-O7BE-4); the seven
  dense `L` in `[40000,46000]` all failing (`x10-o7-dense`).
- **O8.** `X5(5)` is not used by Theorem 3.1'' (composition3 §5.3, gap-map O8),
  and the review places it off the critical path without claiming it.
- **E43.** The `Psi_U` runtime item is `OPEN` in the gap map (E43) and the
  review neither mentions nor claims it; nothing in the review contradicts it.

## 2. Item 2: nothing is claimed closed

**PASS.** The review's opening says every leaf it discusses "stays **OPEN**
and milestone 2 is **not** claimed", and its ledger says "No leaf is closed and
no combination is proved." Every leaf section ends in a `JUDGEMENT` of
distance, not of closure; no sentence of a leaf section asserts that the leaf
is proved or closed (the audit verifier checks this with a sentence-level
regex that skips explicit conditionals such as "If `O7` is proved"). Both
admitted combinations are labelled CONDITIONAL, and `O6` is the only closed
node, correctly cited at E24. No theorem is claimed complete beyond what is
merged: Theorem 3.1'' and Theorem 4.6 are stated as conditional implications,
with the audited unconditional parts named.

## 3. Item 3: the ranked packets inside the scope lock

**PASS.** All eight ranked packets and the route-freeze option satisfy the
scope lock: exactly `epsilon = 1/20` (the review contains no other rate),
the estimator stays blind to `h` and `B` (the packets speak of `(O3)` and
`|g| <= B`, never of knowing either), the statistical target is the `C N*`
scale with `B >= L` and `delta <= 1/8`, and the work is `O(nL)` in worst case.
Rank 1 is exactly the packet named by the directive: a `B`-scaled `VERIFY_u`
tag beyond fixed-order marginals, a two-sided comparison against a computable
reference law at `C N*`, `O(nL)`, tested on the two-run pair and on the
Theorem Blind pair. Rank 2 is the box criterion at the two-run pair on the
remaining range. One redundancy, not a scope violation: rank 2 offers to
"decide `L = 465`", which `x10-o7-qpair-506.md` already decides (refuted at
`465`); the other ranges (`[40000,46000]`, `L >= 601`) are genuinely open.

## 4. Item 4: the usability of the ranked list

**PASS.** Each of the eight items names a concrete packet, names the leaf it
serves (`It serves O?`), and states what it would close; all served leaves
(O1, O2, O3, O4, O5, O7) are open in the gap map, with `O7` and `O4` served
twice. The order is a labelled JUDGEMENT, not a claim. None retries a recorded
failed approach as its method: rank 1 is explicitly *beyond* fixed-order
marginals (obstructed at every order for reversal-invariant statistics), rank
2 is refutation-leaning and retires the pair rather than re-proving the box
criterion (which fails at `L = 465`), and rank 7 extends the exact-window
refutation to a second pair instead of repeating the first. The ninth
route-freeze option is explicitly labelled as serving the route, not a leaf.

## 5. Item 5: the verifier

**PASS with repair R-M2R-4.** `python3 docs/research/verify_506_m2_route.py`
prints `OK: 70 route-review checks passed` in about 0.06 s. It checks the
local links, the 17 latest-note citations, the O5 covering constant (with a
rigorous `ln 2` bracket and integer square roots), the `[4,464] u [466,600]`
range of 596 values, the gap-map Summary's two combinations and the NOTE line,
and the O1 witness number. It is non-vacuous: in a temporary copy, mutating the
witness digits, breaking a link, deleting the NOTE line, renaming a latest
note, or changing the quoted `0.588991910282` each make it fail (5 of 5 after
the repair).

Two findings:

- **F1, repaired R-M2R-4.** At `30a3fa11`, the check of the 596 count
  (`verify_506_m2_route.py` lines 126-128) was `(464-4+1)+(600-466+1) != 596`,
  a pure arithmetic identity that never reads the review; and the check of
  `c + s <= 0.588991910282` verified the arithmetic but not the review's
  quoted decimal. The repair makes the count block parse the review's
  `[4,464] u [466,600]` (exact regex on the two intervals) and makes the
  covering block require the review's exact decimal. The check count is
  unchanged at 70.
- **F2, recorded (not a defect of correctness).** The latest-note check is a
  token-substring test (`note not in text`) and the O1 witness check is a
  substring test of a 59-digit integer in both the review and the gap map.
  Both are exact in practice (the tokens are unique file names and a unique
  integer), but they are not structural parses. My independent verifier parses
  the per-leaf table by row and link and recomputes `(m+1)p = h`, so the
  audited claims are covered structurally by the audit's verifier.

## 6. Item 6: scope

**PASS.** The review adds no mathematics: it proves no estimator, no lower
bound, no branch, and it changes no label (it says so, and the gap map is
unchanged except its one NOTE line, checked by an exact diff against
`origin/optimal-noisy`). Exactly `epsilon = 1/20` is used throughout; the only
other spelling is `5%` in the title, which is the same rate, and no other
noise rate occurs. The gap-map NOTE is the review's own addition; no other
gap-map line differs.

## Ledger

**Question.** Is the M2 route review at `30a3fa11` faithful to the merged
record leaf by leaf, free of closure claims, inside the scope lock in its
ranked packets, usable, mechanically checked by a non-vacuous verifier, and
free of new mathematics or label upgrades?

**Result.** Yes, with repairs: four documentation mismatches (the `E30` label,
the `x10-o1-fibre` conjecture number, the O2 "refuted" wording, and the O7
latest-note row) and one verifier non-vacuity gap are repaired as R-M2R-1 to
R-M2R-5. Every leaf (O1, O2, O3, O4, O5, O7) stays OPEN, O6 stays CLOSED,
O8 is off the critical path, E43 is untouched and OPEN, and milestone 2 is not
claimed.

**Epistemic class.** Independent documentation audit (reconciliation of
audited notes) with JUDGEMENTS only where the target itself judges (ranking
and distance). No new mathematics, no estimator, no lower bound, no Lean. The
labels of the cited notes are imported, not re-verified.

**Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; the gap map
and cited notes as merged on `origin/optimal-noisy`; the repaired forms of the
cited reviews; `t >= 3`.

**Evidence.** The audited review and verifier at `30a3fa11`; the gap map
Sections 1-5; composition3 with its audit; shared-verify-composition; the per
leaf notes and reviews of the review's own table; and
`verify_506_m2_route_audit.py` (298 exact checks, 1.2 s, 25 MB peak).

**Failed approaches.** Trusting a leaf label in the review without opening the
gap-map entry (it hides the E30 mismatch). Trusting a conjecture number across
notes (it hides the 5.1/3.1 mismatch). Treating a note's own "refuted"
shorthand as the note's verdict. Reading a verifier's check count as evidence
that each check tests something (the 596 check did not). Treating the
substring tests as structural parses.

**Recommended next packet.** No further M2 route-review packet is needed. The
substantive next packets remain the review's ranks 1-2 (the `B`-scaled
`VERIFY_u` tag and the box criterion at the two-run pair), which this audit
does not advance.

**Branch and commit.** `research/506-s50-m2routeaudit-20261219`, based on
`origin/research/506-s50-m2route-20261219` at `30a3fa11` with
`origin/optimal-noisy` merged first; the repaired review, the repaired target
verifier, `verify_506_m2_route_audit.py` and this note are committed there
(signed commit, `Co-authored-by` per `AGENTS.md`).

Overall for merge into `optimal-noisy`: **PASS with repairs** R-M2R-1-R-M2R-5 (no label changed; every leaf stays OPEN and milestone 2 is not claimed).

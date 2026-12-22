# Independent audit of `x10-o4-whole-506.md`: the whole-read certificate for `RES \ H_R1`, its exact classification half and the exact obstruction of the whole-read `10`-mer threshold (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **independent audit; PASS with repairs R-O4WH-1--R-O4WH-8**
(applied on this audit branch; the repaired note is unaudited). O4 stays
**OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf is
upgraded and milestone 2 is not complete. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Session 50, 2026-12-22, branch `research/506-s50-o4wholeaudit-20261222`, based
on `origin/research/506-s50-o4whole-20261222` (`970b5d4c`) with
`origin/optimal-noisy` (`1954559a`) merged first (it is an ancestor of the
target). I did not write the audited note and I did not reuse its verifier
code: my verifier is
[verify_506_x10_o4_whole_audit.py](verify_506_x10_o4_whole_audit.py) (standard
library only, exact integers and `Fraction`s, written from the definitions;
whole-statement pins with occurrence counts, `15` statement-level note
mutations and `15` packet-verifier source mutations, all caught).

Audit target: [x10-o4-whole-506.md](x10-o4-whole-506.md) at
`origin/research/506-s50-o4whole-20261222` (`970b5d4c`), companion verifier
[verify_506_x10_o4_whole.py](verify_506_x10_o4_whole.py), and the O4/E22
entries of [m2-gap-map-506.md](m2-gap-map-506.md).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
milestone 2; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length
`L`; the estimator gets neither `h` nor `B`; `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The certificate definition: exact, and well-defined for every `S_506` truth | **PASS**. Definitions 2.1-2.2 are total and deterministic: the payload of a truth `S` is `D_9(S)`, a sparse list of distinct `9`-mers with positive multiplicities summing to `L` (checked on exhaustive small words and on `S`); every cap is a finite comparison; the class predicate of step 3 is the exact imported one; the `(I-FE)` estimator and the `10`-mer hash table are finite. The shared envelope rejects `n < L` first, and the tag caps `L >= 400`, which is the E22 slice range. No division, no unbounded loop and no undefined field. |
| 2 | The acceptance claim: it accepts every `RES \ H_R1` member (proof and exact constants) | **PASS**. Theorem 2.1(a) is step 3 by definition (`g in RES \ H_R1`), and Corollary 2.4 correctly says that steps 1-4 accept `g = S` with probability `>= 1 - 2^{-(u+1)}` on the `(I-FE)` good event: the caps (`L >= 400`, `|g| = L`, payload `D_9(S)`), primitivity, membership and `Dhat = D_9(S) = D_9(g)` all hold. Its gate `n >= 14000 L(u+2+ln L)` is stronger than the `(I-FE)` gate `n >= 14000 L(u+1+ln L)` at exponent `u+1` (Theorem A1 of [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)), so the constants are consistent. The full tag is **not** claimed complete: step 5 is obstructed (Theorem 3.4). |
| 3 | The rejection claim: it rejects every `S_506` truth outside `H_R1`, or the exact one-sided statement proved; no stronger claim | **PASS with repairs R-O4WH-2**. The claim "rejects every truth outside `H_R1`" was **false as written**: a truth in `RES \ H_R1` is outside `H_R1` and step 3 accepts it (the note's own piece witness at `L = 2000` is such a truth). The exact one-sided statement proved is: for every length-`L` word `g`, step 3 accepts iff `g in RES \ H_R1`; hence at the slice a truth is accepted iff it lies in the piece, and the rejected truths are exactly `H_R1 u (H_10 \ RES)`. The Status, the Result bullet, Theorem 2.1(b), the Ledger and the gap-map paragraph are narrowed to that statement. No stronger rejection claim remains. |
| 4 | The `O(nL)` cost of the certificate if claimed: exact | **PASS**. Theorem 2.2 is correct: with `n >= L` (enforced by the envelope), the core is `O(L^2) <= O(nL)`, the divisor test `O(L tau(L)) <= O(L^{3/2})`, the membership predicates `O(L^2)`, the front end and the threshold pass `O(nL)` each. For `n < L` the saturated envelope rejects in `O(1)` field reads. The `(I-FE)` estimator is `O(nL)` regardless of whether its `n` is above the accuracy gate, so the worst-case work claim does not need the (I-FE) hypothesis. Length-blindness holds (only `n`, `L`, `u`, the reads and `g` are read). |
| 5 | Every exact computation: rerun the verifier; recompute a meaningful part independently | **PASS**. The packet verifier reruns green at `157` checks default (about `2` s) and `163` with `--long` (about `2` s), both totals asserted. My verifier recomputes with its own code: the whole `[B]` word data (counts, `16` runs, run lengths, `19`/`21` distinct `9`/`10`-mers, histogram `{4:18, 1928:1}`, `A^9` multiplicity `1928` also by the run formula, successor split `{A:1920, C:4, G:4}`, period by KMP, `D_q` by equal-pair counts, first `C-G`/`G-C` lag), the exact `FW` by a non-A window histogram (`72` windows with `8` `A`s and `1928` with `9`), the Bernstein exponent, the `u` range, the `u = 3` gate, the `47/48` thresholds, the score means by literal enumeration of the read law, the exhaustive one-read instance `2521/4096`, and the amplification pins. The packet verifier's `[H]` comment `D_50 = 8` is wrong (exact value `11`), recorded as R-O4WH-7; the check itself still fails as intended. |
| 6 | Imports: every imported statement at its audited scope, in repaired form; no removed claim reintroduced | **PASS with repairs R-O4WH-4, R-O4WH-5**. I checked the ten import rows against the merged sources: `(I-PV)`, `(I-SPEC)`, `(I-YARD)` from composition3 Sections 1-3; `(I-FE)` is Theorem A1; `(I-DEF)` from the anchor/reaudit and x10-decoder Section 2, with the `REFL`/`C2odd`/`C3neq` readings labelled as the recorded interpretations (x10-res audit F11); `(I-PIECE)` is x10-decoder Section 6.2 verbatim; `(I-SPLIT)` is R13-C/R13-S with F1-F15; `(I-SLICE-COLL)` is slice Theorem 5.1 with R-O4SL-1--7; `(I-ENV)` is shared-verify Section 2. The registry sentence was wrong (R-O4WH-4: `(I-REG)` lists `21`-`23`, not `21`-`25`) and the Bernstein row attributed a specialization to the source (R-O4WH-5). No claim removed by an earlier audit reappears: no `(MI)`/`(D1)` constants, no `Psi_U` guard route, no general `10`-mer clause, no `M = O(1)` claim, no one-defect rigidity, no growing lag bound; the fixed-order bounds are quoted in the repaired R-O4K/R-O4RS forms (`k <= 3`, width `L/5`, order `k >= 4` open). |
| 7 | The failed approaches are recorded, not used | **PASS**. Section 7 records the `10`-mer threshold on repeated spectra, fixed-order statistics, score means, linear inversion and the exact likelihood. None is used as a premise for a positive closure: Theorem 3.4 uses the threshold only to obstruct it, Theorem 4.1 only to show a first-order tie, Theorem 5.1 only as a method obstruction, and no read-side certificate is claimed. |
| 8 | Scope: O4 stays OPEN, E22 stays OPEN, `(Info-Upper)` stays a conjecture, milestone 2 not complete, exactly `epsilon = 1/20`, no new axiom, sorry or admit | **PASS**. The note keeps O4 and E22 **OPEN** and upgrades no label; the E22 entry stays `LABEL: OPEN`; milestone 2 is not claimed; every `eps`/`epsilon` occurrence is `1/20`; `grep` finds no `axiom`, `sorry` or `admit` in the note or either verifier; no Lean change and no general lower bound are claimed. |
| 9 | The verifier: counts pinned, block failures fatal, exact parsing (not substring), non-vacuous; at least `10` further mutations including statement-level ones | **PASS with repair R-O4WH-7** (recorded defects, no edit). Both totals are asserted per mode; every `pin`/`ok` failure raises `SystemExit` with no handler around the blocks; each pin is an exact value comparison, not a substring test; the blocks are non-vacuous (real `L = 2000` word, exact `FW` sum, exhaustive `4^8` instance, exact matrix pins). Defects recorded: the `[H]` `D_50` comment (`8` vs exact `11`), `[E]` tests the per-read mean formula only, and two trivial `ok(...)` inequalities. `15` further source mutations (constants, thresholds, counts, exponents, a flipped window predicate, a fraction) are all caught by my mutation campaign. The verifier does not parse the note at all; whole-statement parsing is supplied by my verifier. |
| 10 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repairs R-O4WH-1, R-O4WH-2, R-O4WH-6**. The O4 paragraph is labelled **unaudited**, cites the note, keeps O4 and E22 **OPEN** and upgrades nothing. Its rejection sentence (R-O4WH-2), its rejection-probability equality (R-O4WH-6) and its "max-shift" anagram sentence (R-O4WH-1) were corrected. This audit appends its `AUDIT-STATUS` below the paragraph. |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4WH-1-R-O4WH-8 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

## 1. What I read, what I imported, what I re-derived

I read the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the O4 and
E22 entries of [m2-gap-map-506.md](m2-gap-map-506.md), the target note and its
verifier, and the merged sources it cites or that constrain it:
[composition3-promise-506.md](composition3-promise-506.md) Sections 1-3,
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
Theorem A1,
[full-read-dispatch-506.md](full-read-dispatch-506.md),
[x10-shiftmass-506.md](x10-shiftmass-506.md) Section 1,
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) with its
[reaudit](full-read-bl-anchor-reaudit-506.md),
[x10-decoder-506.md](x10-decoder-506.md) Sections 2 and 6.2,
[x10-res-506.md](x10-res-506.md) with its [audit](x10-res-audit-506.md)
(F1-F15),
[x10-o4-slice-506.md](x10-o4-slice-506.md) with its
[review](x10-o4-slice-506-review.md) (R-O4SL-1--7),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with its
[audit](shared-verify-composition-audit-506.md), and the earlier O4 line with
its reviews, in particular [x10-o4-k4-506.md](x10-o4-k4-506.md) (R-O4K),
[x10-o4-resid-506.md](x10-o4-resid-506.md) (R-O4RS),
[x10-o4-pcomp-506.md](x10-o4-pcomp-506.md) (R-O4PC),
[x10-o4-adm-506.md](x10-o4-adm-506.md) (R-O4A),
[x10-o4-np1-506.md](x10-o4-np1-506.md) (R-O4NP),
[x10-o4-ho2-506.md](x10-o4-ho2-506.md) (R-O4H2) and
[x10-o4-ho-506.md](x10-o4-ho-506.md) (R-O4H). I re-derived every new
statement of the target from the read law and the quoted imports; no
unaudited statement is used as a premise in my checking. My verifier is a
fresh implementation (own KMP period, own Gauss-Jordan inverse, own run and
window code, own literal read-law enumeration and own statement pins).

## 2. The Result section, claim by claim

| Result bullet | Verdict | Detail |
|---|---|---|
| The certificate (Section 2) | **PASS with repair R-O4WH-4** | `WR` is extension tag `26` with payload `g` and a sparse `9`-mer spectrum; `check_26` is the six steps of Definition 2.2. The registry sentence is corrected: the shared `VERIFY_u` dispatches `0`-`9`, `(I-REG)` lists `21`-`23`, `24` is the ho extension and `25` the pcomp extension. |
| The classification half is exact (Theorem 2.1) | **PASS with repair R-O4WH-2** | The deterministic conjunct is exactly `g in RES \ H_R1`. The parenthetical "rejects every `S_506` truth outside `H_R1`" is false and is narrowed to "rejects every truth outside the piece, in particular every truth in `H_R1`". |
| Work (Theorem 2.2) | **PASS** | `O(nL)` worst case, including the `L^2` membership at `n >= L`, the `L^{3/2}` divisor test, the `(I-FE)` run and the threshold pass. |
| The whole-read `10`-mer threshold is not complete (Theorems 3.3-3.4) | **PASS with repair R-O4WH-6** | The instance, `FW = 38909342926931/1920000000000`, `g(mu) = 1440152628585807918005078761/395974071571773440000000000000`, `L g(mu) = 7.273974...`, `u <= 10`, `u = 3` at `n >= 578` and the refutation of `(P-complete)` all reproduce. The rejection probability is `>= 1 - exp(-n g(mu))`, not equal to it. |
| Anagram invariance of the max-shift score (Theorem 4.1) | **PASS with repairs R-O4WH-1, R-O4WH-3** | The mean of the `n`-read score is `n (L/60 + (14/15)(1/h) sum_a c_a(g) m_a(S))`, not the per-read mean with `1/L`; the anagram clause and the maximum are slice statements. The `L = 2000` collision pair **is** an anagram pair (identical counts), not "not one". The theorem does not compute `E[max_r score_g(r)]`. |
| Inverse channel amplification (Section 5) | **PASS** | `M 1 = 1`, `M v = (15/14) v` on sum-zero `v`, `||M^{tensor k}||_2 = (15/14)^k`; the amplification is exact and the noise-floor consequence is labelled heuristic. |
| What remains (Section 6) | **PASS** | The four open items are correctly labelled open, with E22 pieces, `L in [400, 2000)`, `B > L` (O5/E23) and O4/E22 **OPEN**; `(Info-Upper)` stays a **conjecture**. |

## 3. The theorems and the exact values

**Theorem 2.1 (classification).** Immediate from step 3: the predicate is
`g in RES \ H_R1` by definition, so (a) holds, (c) holds, and (b) holds only
for words outside the piece. The target's "in particular every truth outside
`H_R1`" is the repaired R-O4WH-2 error: piece members are outside `H_R1`.

**Corollary 2.4.** Correct on the `(I-FE)` good event at exponent `u+1`; the
gate `u+2` is stronger than required. The other conjuncts are deterministic
and true for a piece member. It does not claim step 5 accepts.

**Theorem 2.2 (work).** The cost arithmetic is exact; see item 4.

**Theorem 3.2 (multiplicity criterion).** The statement is correct. The
proof's last-factor line was wrong (`K(e_0, c)` instead of the successor's
channel, with a garbled position count) and is rewritten (R-O4WH-8): among
the `m_e` positions with `9`-window `e`, `D10_S(e c)` have successor `c` and
contribute `(19/20)^10`, the other `m_e - D10_S(e c)` contribute
`(19/20)^9 (1/60)`. My verifier checks the inequality exhaustively on all
binary `L = 10` words and on several quaternary words, and the exact
`47/48` thresholds (`(19/20)^9 (1/60) = 322687697779/30720000000000`).

**Theorem 3.3 (exact false-match weight).** Verified two independent ways:
the direct sum over the `2000` windows, and the non-`A` histogram
`H_8 = 72`, `H_9 = 1928`, giving
`72 (19/20)^8 (1/60)^2 + 1928 (19/20)^9 (1/60) = 38909342926931/1920000000000`.
The word data (`counts = (1992,4,4,0)`, `D_9(A^9) = 1928`, the histogram
`{4:18, 1928:1}`, `21` distinct `10`-mers, successors `A:1920, C:4, G:4`,
run lengths `49,49,49,249,49,149,49,1349`) all reproduce; `A^9 T` is not a
window because `T` does not occur. The method is validated on small words
against literal enumeration of the read law.

**Theorem 3.4 (threshold obstruction).** `E[N(U)] = n mu` and
`Var <= L mu` are exact. The audited general Bernstein form with `b = L`,
`sigma^2 <= L mu` and `delta = mu - 1/2` gives exactly
`g(mu) = (mu-1/2)^2/(2L mu + (2/3)L(mu-1/2))`; the specialization is checked
exactly (R-O4WH-5). `L g(mu) = 7.273974...` has floor `7`; `u ln 2 <= u (7/10)`
gives `u <= 10` (`11` fails), and the `u = 3` gate solves to `578`. The
probability statement is one-sided and correct; the derived "no tag requiring
`F subset T_g` is `(P-complete)`" holds because `F subset T_g` is
rotation-invariant in `g` and fails at this piece truth with probability at
least `1 - 2^-10` for every `n >= L`.

**Theorem 4.1 (score mean).** Corrected (R-O4WH-1):
`E[score_g(r)] = n (L/60 + (14/15)(1/h) sum_a c_a(g) m_a(S))`. My verifier
checks this by literal enumeration of all starts and all noisy reads for
`L = 3`, `h = 3, 4` and every `(S, g, r)`, and it checks the `n` factor. At
`h = L` the anagram identity and the maximum `n (L/60 + (14/15) max_a m_a(S))`
are exact; the maximum is attained by a constant word on a most frequent
letter. The exhaustive one-read instance at `L = 8` reproduces
`Pr[max_g >= max_S] = 2521/4096`; the `58/15` remark reproduces. The title
"max-shift" is narrowed because `E[max_r score]` is not computed.

**Theorem 5.1 (eigen-structure).** `K = alpha J + beta I`, `K 1 = 1`,
`K v = beta v` on sum-zero `v`; the inverse is
`(15/14) I - (1/56) J` (checked by Gauss-Jordan, not by the formula), with
`M 1 = 1`, `M v = (15/14) v`, row sum of squares `871/784`, and the exact
pins `(15/14)^18 = 1477891880035400390625/426878854210636742656`,
`(15/14)^20 in (39/10, 4)`, `(15/14)^800 > 10^20`. The noise-floor
consequence is labelled heuristic and is not a lower bound.

## 4. Exact computations

- Packet verifier: `157` checks default, `163` with `--long`, both asserted,
  about `2` s each, well under `1.5` GB.
- My verifier: `100770` checks default (about `16` s), `100773` with
  `--long`, `100772` with `--target-mutations`, `100775` with both (about
  `36` s), all under a `1.5` GiB virtual-memory limit. The totals are
  asserted per mode.
- Independent recomputation: the `FW` value above; the `[B]` data; the
  Bernstein exponent; the `u` range; the `u = 3` gate; the multiplicity
  thresholds; the score means by literal read-law enumeration; the
  `2521/4096` instance; the matrix pins.
- The only exact-value discrepancy found is in a verifier comment
  (`D_50 = 8`; exact `11`), recorded as R-O4WH-7; no displayed value of the
  note is wrong.

## 5. Imports

Every import row is a named merged statement with its review, and each is
used at its audited scope with its repairs in force (item 6 above). Two
attributions were wrong and are repaired: the tag registry (R-O4WH-4) and
the Bernstein form (R-O4WH-5). The `REFL`/`C2odd`/`C3neq` readings are
labelled interpretations (F11), not definitions. Tag `23` (and `24`) are
unaudited registrations (R-O4NP-9, R-O4PC-5); tag `26` is used nowhere else.

## 6. Failed approaches

Recorded in Section 7 and not used as premises: the `10`-mer threshold on
repeated spectra (obstructed by Theorem 3.4), fixed-order statistics
(obstructed up to order `3` and width `L/5` in the repaired R-O4RS/R-O4K
forms), score means (anagram-invariant, Theorem 4.1), linear inversion
(amplification, Theorem 5.1) and the exact likelihood (optimization open).
None is turned into an impossibility proof.

## 7. Scope

O4 and E22 stay **OPEN**; the E22 entry keeps `LABEL: OPEN`; no leaf is
upgraded; milestone 2 is not complete; every noise rate is exactly
`eps = 1/20`; `(Info-Upper)` stays a **conjecture**; there is no axiom,
`sorry` or `admit`, and no Lean or manuscript change.

## 8. The companion verifier

Rerun: `157`/`163`, both green and asserted. Every failure is fatal, the pins
are exact comparisons and the blocks are non-vacuous. I ran `15` source
mutations of my own, including statement-level ones (spectrum sizes,
`FW > 1/2`, the `u` range, the `u = 3` gate, the Bernstein numerator, letter
counts, the least period, the `R1mult` witness, `2521/4096`, `871/784`, the
non-window predicate, the exhaustive total, the `Lg` inequality and an
amplification fraction); all `15` are caught. The recorded defects are
R-O4WH-7. The verifier does not parse the note; my verifier pins `22`
whole statements of the note and catches `15/15` statement-level note
mutations.

## 9. The gap-map update

The O4 paragraph is labelled **unaudited**, keeps O4 and E22 **OPEN**, and
upgrades no label. Its counts (`157`/`163`), its `FW` value and its `O(nL)`
summary are accurate; its rejection sentence (R-O4WH-2), its rejection
probability (R-O4WH-6) and its "max-shift" anagram sentence (R-O4WH-1) were
corrected. The E22 entry is unchanged and stays `LABEL: OPEN`. I appended an
`AUDIT-STATUS` line below the paragraph; it does not change the label.

## 10. Repairs applied

R-O4WH-1 (score mean: the `n` factor, `1/h` instead of `1/L`, the slice
scope of the anagram clause, "max-shift" narrowed), R-O4WH-2 (the rejection
statement in the Status, the Result, Theorem 2.1(b), the Ledger and the gap
map), R-O4WH-3 (the `L = 2000` collision pair is an anagram pair), R-O4WH-4
(the tag registry citation), R-O4WH-5 (the Bernstein form: general audited
form plus specialization), R-O4WH-6 (the rejection probability is a lower
bound), R-O4WH-7 (companion-verifier defects recorded), R-O4WH-8 (Theorem
3.2's proof of the last channel factor). The repaired note is unaudited.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O4WH-1-R-O4WH-8**.

# Independent audit of `x10-o4-pcomp-506.md`: the connected-anchor decoder `ADM2` on `H_chain(D)` and the two exact pair-statistics obstructions (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **independent audit; PASS with repairs R-O4PC-1--R-O4PC-10**
(applied on this audit branch; the repaired note is unaudited). O4 stays
**OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf is
upgraded and milestone 2 is not complete. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Session 50, 2026-12-21, branch `research/506-s50-o4pcompaudit-20261221`,
based on `origin/research/506-s50-o4pcomp-20261221` (`58eba8c2`) with
`origin/optimal-noisy` (`aa8cfc02`) merged first (it is an ancestor of the
target). I did not write the audited note and I did not reuse its verifier
code: my verifier is
[verify_506_x10_o4_pcomp_audit.py](verify_506_x10_o4_pcomp_audit.py)
(standard library only, exact integers and `Fraction`s, written from the
definitions; whole-statement pins with occurrence counts and 18 further
statement-level mutations).

Audit target: [x10-o4-pcomp-506.md](x10-o4-pcomp-506.md) at
`origin/research/506-s50-o4pcomp-20261221` (`58eba8c2`), companion verifier
[verify_506_x10_o4_pcomp.py](verify_506_x10_o4_pcomp.py), and the O4/E22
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
| 1 | The `(P-complete)` decoder for the E22 parts outside `H_adm(D)`: exact statement, constants, side conditions, proof line by line, goal fully or partly done | **PASS with repairs R-O4PC-1, R-O4PC-2, R-O4PC-3**. The statement (Theorem 3.1) is correct after the repairs and the gate `10^5 L(v+2) <= 10^13 N*(B,L,2^-v)` follows from `(I-YARD)` and `ln L >= 2`. Two decoder rules were **false as written**, each with an exact real-scale counterexample: steps 6-7 lost the orientation of the anchor pair counts, and step 8's pre-check counted the antipodal position twice. Goal 1 is only partly done: `H_chain(D)` is decoded, the rest of E22 is not (the note says so). |
| 2 | The exact obstruction claimed, exact values at the failing instance | **PASS**. At `L = 5000`, `D = 2000`, `W_2500` and `W_2700` (`T` at `0`, `C` at `q`, `A` elsewhere) have the same multiplicity vector `(4998,1,0,1)` and the same all-`16` ordered pair counts at every `d <= D`, are primitive distinct classes and lie outside `H_chain`; the `L = 8` pair (`m = (5,3,0,0)`) and the classical `L = 20` pair (`m = (14,0,0,6)`) have identical full pair patterns at every lag and distinct classes. Recomputed independently. |
| 3 | Every theorem and lemma: nothing overclaimed; `L in [400, 2000)` not claimed | **PASS with repairs R-O4PC-4, R-O4PC-6, R-O4PC-8, R-O4PC-9**. Proposition 9.1 is **false as stated** (`H_adm(D) subset H_chain(D)`): at `L = 2002`, `D = 1000` the word `C 0, G 1001, A` elsewhere is in `H_adm` and not in `H_chain`. The abstract/Result containment is narrowed to incomparability. "All multiplicities at least `2`" is false for the exact vectors (they have zeros) and is narrowed to "no multiplicity `1`". Section 12 cites a non-existent Theorem 6.3. The obstruction bullets are narrowed to the exact-estimate-branch model. `L in [400, 2000)` is explicitly not claimed. |
| 4 | Every exact computation: rerun the verifier; recompute a meaningful part independently | **PASS**. The author verifier reruns at `27979` default, `28140` with `--mutations`, `83183` with `--long` and `83344` with both (about 9/14/24/17 s, about 17 MB). My independent verifier recomputes the constants, the read law by literal enumeration, an exhaustive `ADM2` census, the real-scale instances, both obstructions and the statement pins: `13666` exact checks, about 3 s, about 18 MB. |
| 5 | Imports: every imported statement at its audited scope in repaired form; no removed claim reintroduced | **PASS with repair R-O4PC-5**. I checked the directly used rows against the merged sources (`(I-MEAN)`/`(I-LET-VAR)`/`(I-PAIR-VAR)`, `(I-SHIFT)`, `(I-YARD)`, the guard constants `(2^29, 2^200)`/`2^205`, `(I-ENV)`, `(I-ADM)` with R-O4D-1--7 and R-O4A-1--6 in force, `(I-CUR)`). The tag-`23` registration is unaudited (R-O4NP-9), not audited as the note said. No removed claim (the `(MI)`/`(D1)` constants, the `Psi_U` route, the general `10`-mer clause, `M = O(1)`, one-defect rigidity, a growing lag bound) reappears. |
| 6 | Failed approaches recorded, not used | **PASS**. The component shift, the no-singleton homometry, the repeated anchor (`m = 3` only) and the growing lag bound are recorded as obstructions and none is used as a premise. |
| 7 | Scope: O4/E22 OPEN, `(Info-Upper)` conjecture, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/sorry/admit | **PASS**. Both entries stay `LABEL: OPEN`, the note says it does not close E22 or O4, milestone 2 is not claimed, exactly `eps = 1/20` is used, and `grep` finds no `axiom`, `sorry` or `admit` in the note or either verifier. |
| 8 | The verifier: counts pinned, every block failure fatal, exact parsing (not substring), non-vacuous; at least 10 further mutations | **PASS with repair R-O4PC-10**. Every `check`/`check_eq` failure is fatal, there is no handler around the blocks, and the blocks are non-vacuous. The totals were only printed, not asserted; they are now asserted per mode. Its text pins are token/occurrence counts, not whole statements: of 14 applicable single-line statement-level probes, 4 are caught by its pins and 10 survive; my verifier's whole-statement pins catch all 14 (and all 18 of its own mutations). |
| 9 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair R-O4PC-4**. The paragraph is labelled **unaudited**, keeps O4 and E22 **OPEN** and upgrades no label; its `H_adm subset H_chain` sentence was false and is corrected to incomparability. This audit appends its own paragraph and `AUDIT-STATUS` below it. |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4PC-1-R-O4PC-10 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

## 1. What I read, what I imported, what I re-derived

I read the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
the O4 and E22 entries of [m2-gap-map-506.md](m2-gap-map-506.md), the target
note and its verifier, and the merged sources it cites:
[x10-o4-dec-506.md](x10-o4-dec-506.md) with its
[review](x10-o4-dec-506-review.md) (R-O4D-1--R-O4D-7 in force),
[x10-o4-adm-506.md](x10-o4-adm-506.md) with its
[review](x10-o4-adm-506-review.md) (R-O4A-1--R-O4A-6),
[x10-o4-np1-506.md](x10-o4-np1-506.md) with its
[review](x10-o4-np1-506-review.md) (R-O4NP-1--R-O4NP-9),
[x10-o4-ho-506.md](x10-o4-ho-506.md) with its
[review](x10-o4-ho-506-review.md) (R-O4H-1--R-O4H-9),
[x10-o4-ho2-506.md](x10-o4-ho2-506.md) with its
[review](x10-o4-ho2-506-review.md) (R-O4H2-1--R-O4H2-6),
[x10-o4-slice-506.md](x10-o4-slice-506.md) with its
[review](x10-o4-slice-506-review.md) (R-O4SL-1--R-O4SL-7),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with its
[audit](shared-verify-composition-audit-506.md),
[x10-o4-nonloc-506.md](x10-o4-nonloc-506.md),
[x10-o4-next-506.md](x10-o4-next-506.md),
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md),
[composition3-promise-506.md](composition3-promise-506.md) and
[x10-o4-reg-506.md](x10-o4-reg-506.md).
I re-derived every new statement of the target from the read law and the
quoted audited imports; no unaudited statement is used as a premise in my
checking. My verifier is a fresh implementation (its own word utilities,
class membership, `ADM2`, census, homometry, statement parser and gap-map
check).

## 2. The Result section, claim by claim

| Result bullet | Verdict | Detail |
|---|---|---|
| The class and the decoder (Section 2) | PASS with R-O4PC-1, R-O4PC-2, R-O4PC-3, R-O4PC-4 | The definition of `H_chain(D)` is as used. The claim `H_adm(D) subset H_chain(D)` is false (Section 4.3). Steps 6-7 needed the pair-count orientation and step 8 the antipodal-once pre-check; "every `d`" is narrowed to the recovered lags. |
| `(P-complete)` (Section 3) | PASS with R-O4PC-1, R-O4PC-2 | After the two repairs the proof is correct: on `E_v` the counts are exact, the anchor graph is connected, every non-background position is placed, and the fill is the remaining background. The gate is `(I-YARD)` plus `ln L >= 2`. |
| Slice `(P-sound)` (Section 4) | PASS | On `E_v` every placed position is a true occurrence in the anchor frame, positions are distinct, and the `|U| = 0`/`{b}` cases give a rotation of the truth. The `2^205` form is `(I-SHIFT)` at `s' = 3` with `25 * 10^13 <= 2^205`. |
| Full `(P-sound)` (Section 5) | PASS | `h = L` reduces to Theorem 4.1; `h > L` is the guard's strong existential soundness at `2^200` with `25 * 2^200 <= 2^205`; the general-`delta` conversion uses `25 * 2^205 <= 2^210`. |
| Registration (Section 6) | PASS with R-O4PC-5, R-O4PC-7 | `k = 8` (or `9` with the pe16 branch) is consistent with `(I-CUR)` at `k = 7` after the `ADM` registration and `16 >= k+1`; the union bound and affordability chain are exact. The union is now capped at `|S| = L` and includes `H_adm`, and tag `23` is recorded as unaudited. |
| Exact obstruction I (Section 7) | PASS with R-O4PC-9 | Lemma 7.1 (all `16` counts at every `d <= D`) is exact; Lemma 7.2 (primitive, distinct, outside `H_chain`) holds; Theorem 7.3's two-point argument is correct. The closing sentence is narrowed to the exact-estimate-branch model. |
| Exact obstruction II (Section 8) | PASS with R-O4PC-6, R-O4PC-9 | The `L = 8` and `L = 20` pairs are exact, primitive, distinct, no-singleton, with identical full pair patterns. The Result bullet's "all multiplicities at least 2" is false and is narrowed. |
| What remains (Section 10) | PASS | E22 is unchanged as a leaf; `H_chain` membership does not decode the parts outside it; `L in [400, 2000)` is not claimed; `B > L` is O5/E23; O4 is OPEN. |

## 3. The Ledger, row by row

| Ledger row | Verdict | Detail |
|---|---|---|
| Question | PASS | The O4/E22 question at exactly `eps = 1/20`, with the slice and the `O(nL)` target. |
| Result | PASS with R-O4PC-4, R-O4PC-6, R-O4PC-9 | It summarizes the content; the containment is incomparability, the multiplicity sentence is narrowed, and the obstructions are method obstructions. |
| Epistemic class | PASS | "Analytical research note ... not Lean-checked; unaudited" was accurate at the target commit; this audit is independent and the note remains unaudited. |
| Assumptions | PASS | Exactly `eps = 1/20`; the scope lock; `B = L`, `L >= 2000`; `D(L) in {1000, 2000}`; `u >= 3`; Definition P/V; the imports at their audited scopes with the repairs in force. |
| Evidence | PASS with R-O4PC-10 | The proofs are Sections 2-9; the verifier's computed blocks are exact, and its totals are now asserted. |
| Failed approaches | PASS | The two obstructions, the `m = 3` repeated anchor and the growing lag bound are recorded and not used. |
| Recommended next packet | PASS | The residual outside `H_chain`, the order-`k` line, `L in [400, 2000)` and the `B > L` half are the right next steps. |
| Branch and commit | PASS | The branch is `research/506-s50-o4pcomp-20261221`; the note cites `68808b0c` and the branch has since merged `optimal-noisy`; historical, not wrong. |

## 4. The mathematical audit

### 4.1 The `(P-complete)` statement

Theorem 3.1: for `L >= 2000`, `v >= 3`, `n >= 10^5 L(v+2)` and
`S in H_chain(D(L))`, `ADM2` returns a `VERIFY^{ADM2}_v`-accepted rotation of
`S` with probability at least `1 - 2^-v`, and
`10^5 L(v+2) <= 10^13 N*(B,L,2^-v)` for every `B >= L`. The last inequality
is `(I-YARD)` (`10^13 N* >= 10^5 L(v + ln L)`) and `ln L >= 2` at
`L >= 2000`. The good event `E_v` has probability at least `1 - 2^-v` by
`(I-EV)` at the same gate. Nothing else is assumed.

### 4.2 The decoder, line by line

`ADM2` recovers the multiplicities and the exact `N_d(x,y)`, `N_d(y,x)` for
`d <= D` from the anchor letter `x` (`m_x = 1`). The placement rules are
correct once the two repaired rules are used:

* **Orientation (R-O4PC-1).** For a singleton `x` at `p`,
  `N_d(x,y) >= 1` iff `S_{p+d} = y` and `N_d(y,x) >= 1` iff `S_{p-d} = y`.
  The target's step 6 only added the edge from `N_d(x,x')` and step 7 always
  wrote `pos(x') = pos(x) + d`. Exact counterexample: `L = 2000`,
  `D = 1000`, `C` at `0`, `T` at `1100`, `A` elsewhere; the word is in
  `H_chain` (singletons `900` apart) but only `N_900(T,C) = 1`, so the
  target rule misses the edge and leaves `T` unplaced. My verifier decodes it
  with the repaired rule and records the failure of the one-orientation
  mutant.
* **Antipodal pre-check (R-O4PC-2).** At `d = L/2` the two directions name
  the same position; `N_d(x,y) = N_d(y,x)` because `m_x = 1`. The target's
  `sum_d (N_d(x,y) + N_d(y,x)) <= m_y` counts it twice. Exact
  counterexample: `L = 2000`, `D = 1000`, `S = T A^{999} C A^{999}` is in
  `H_chain` (indeed in `H_adm`), but both anchors are rejected by the double
  count. The repaired pre-check counts the term once.
* **Recovered lags (R-O4PC-3).** Step 8 said "every `d`" although step 4
  recovers only `1 <= d <= D`.

My census runs the repaired decoder on **9267** `(word, D)` instances
(every word at binary `L <= 9`, ternary `L <= 6`, DNA `L <= 5`, every
`D <= L/2`, including `L = 2D`): every output is the truth's class, every
`H_chain` member is decoded, and the mutants `antipodal_twice`,
`one_orientation`, `no_fill`, `fill_first`, `d_minus_1` each differ on at
least one instance.

### 4.3 The class relation (R-O4PC-4)

`H_adm(D)` (Definition 4.1 of the decoder note) asks for one anchor `x` and
a background `b` with every non-`b` position within `D` of `x`; it does not
require `|A(S)| = 1`, and it says nothing about other singletons.
`H_chain(D)` requires the graph on **all** singletons to be connected.
Exact counterexample: `L = 2002`, `D = 1000`, `C` at `0`, `G` at `1001`,
`A` elsewhere. With anchor `C` and background `G` every non-`G` position is
within `1000` of `0` (the only farther position is `1001` itself), so the
word is in `H_adm`; its singletons are `1001` apart, so `G_D` is
disconnected and it is not in `H_chain`. Hence the classes are incomparable:
`H_adm cap {G_D connected} subset H_chain`, `H_chain \ H_adm` is nonempty
(Proposition 9.2: the `L = 5000` witness), and `H_adm \ H_chain` is nonempty
(this witness). The selector covers both by the two tags `21` and `25`.

### 4.4 The exact obstructions

* **Component shift.** For `L = 5000`, `D = 2000` and `q != q'` in
  `[2001, 2999]`, `W_q` (`T` at `0`, `C` at `q`, `A` elsewhere) is primitive
  and `W_q != W_{q'}` as classes. At `(q,q') = (2500,2700)`, `(2001,2999)`
  and `(2300,2500)` my verifier checks all `16` ordered pair counts for
  every `d <= 2000` against each other (by an exact sparse formula that is
  itself checked against the literal counts), the multiplicity vector
  `(4998,1,0,1)`, and that both words are outside `H_chain` (the two
  singletons are farther apart than `D`). The full pair pattern does
  separate them at `d = q`.
* **No-singleton homometry.** `AAAACACC`/`AAAACCAC` at `L = 8` with
  `m = (5,3,0,0)`, and the classical pair `{0,1,4,10,12,17}`/`{0,1,8,11,13,17}`
  at `L = 20` with `m = (14,0,0,6)`: the difference multisets of the
  marker sets agree, hence every ordered pair count at every lag agrees;
  both words are primitive and in distinct classes; no multiplicity is `1`.

### 4.5 Registration and constants

`N_q^G = 2^29 L(u+3+b) >= 10^5 L(u+5)` and
`N_q^G <= 10^18 N*(B,L,2^-u)` (`b = ceil(log2 L)`), `25 * 10^13 <= 2^205`,
`25 * 2^200 <= 2^205`, `25 * 2^205 <= 2^210`, `125 * 2^205`,
`125 * 10^18`, `125 * 2^210 <= 2^4148`, `2^4148 + 1 <= 2^4149`, and
`24*2000 + 1 = 48001` are all exact. `k = 8` is `(I-CUR)`'s `k = 7` after
the `ADM` registration plus one; `s = 4` satisfies `2^4 >= k+1` for every
`k <= 15`.

## 5. Imports and scope

Every imported row is used at the scope of its merged source with the
recorded repairs in force: `(I-MEAN)`/`(I-LET-VAR)` (nonloc Lemmas 2.1/2.2),
`(I-PAIR-VAR) = 1002/L` (next Lemma 4.1), `(I-SHIFT)` (factor `25` at
`s' = 3`), `(I-YARD)` (composition3 `X5(3)`), the guard constants
`(2^29, 2^200)`/`2^205` (guard-long Theorem COMP, Corollary SG-ALL),
`(I-ENV)` (shared-verify Section 2), `(I-ADM)` (dec Theorem 5.1/6.1/7.2 and
adm Theorem 4.2/4.3 with R-O4D and R-O4A in force), and `(I-CUR)`. The only
import-status error is the tag-`23` row (R-O4PC-5): R-O4NP-9 records tags
`21`, `22` as audited and tag `23` as the only unaudited registration of
that line; tag `24` is registered by the unaudited higher-order note. The
note keeps the scope: O4 and E22 OPEN, `(Info-Upper)` a conjecture,
milestone 2 not complete, exactly `eps = 1/20`, no new axiom, `sorry` or
`admit`.

## 6. The verifiers

**The author's.** Rerun at the target commit and after the repairs:
`27979` (default), `28140` (`--mutations`), `83183` (`--long`), `83344`
(both); about 9/14/24/17 s and about 17 MB. All four totals are now asserted
by the script (R-O4PC-10). Every block failure is fatal and the blocks are
non-vacuous. Its `[G]` pins are occurrence counts of constants, not whole
statements: on the raw text I applied 14 single-line statement-level probes and
4 were caught; 10 survived (the pins do not cover, e.g., "Work at most",
`H_chain` -> `H_adm` in Theorem 3.1, the antipodal rule, `(Info-Upper)`, the
`delta` range or the `D(L)` cutoff), while my whole-statement pins catch all
14.

**Mine.** `python3 docs/research/verify_506_x10_o4_pcomp_audit.py`:
`13666` exact checks in about 3 s at about 18 MB, no shared code.
Blocks: `[A]` constants and exact inequalities; `[B]` the read law by
literal enumeration at `L = 2, 3, 4` and the strict half-spacing rounding;
`[C]` the exhaustive `ADM2` census above plus the mutants; `[D]` the
real-scale instances (the strictness witness, a `WIDE2` word, the
far-marker word, the antipodal boundary `L = 2D`, the `H_adm \ H_chain`
witness and the orientation witness); `[E]` the component shift for three
pairs; `[F]` the two no-singleton pairs; `[G]` whole-statement pins of the
note and 18 statement-level mutations, all caught; `[H]` the O4/E22
gap-map entries (labels OPEN, the paragraph labelled unaudited, no upgrade).

## 7. The gap-map update

The target's paragraph is under O4, labelled **unaudited**, keeps O4 and E22
**OPEN** and upgrades no label. Its `H_adm subset H_chain` sentence was false
and is corrected to incomparability (R-O4PC-4). The counts it quotes
(`27979`, `28140`, `83183`) reproduce. This audit adds a dated paragraph and
the `AUDIT-STATUS` below it; the O4 and E22 labels are unchanged.

## 8. Repairs applied

* **R-O4PC-1.** Definition 2.2 steps 6-7: the anchor edges are oriented
  (`x -> x'` at `+d` from `N_d(x,x')`, `x' -> x` at `+d` from `N_d(x',x)`),
  the traversal uses the stored offset, and an unreachable anchor abstains.
  Dated note with the `L = 2000` counterexample.
* **R-O4PC-2.** Definition 2.2 step 8: the pre-check counts the antipodal
  term `max(N_{L/2}(x,y), N_{L/2}(y,x))` once. Dated note with the
  `L = 2000` counterexample.
* **R-O4PC-3.** Definition 2.2 step 8: "every `d`" narrowed to the recovered
  `1 <= d <= D`.
* **R-O4PC-4.** Proposition 9.1 narrowed to the exact relation (with the
  `L = 2002` counterexample); Definition 2.1's description of `H_adm`, the
  abstract, the Result bullet and the gap-map paragraph corrected from
  containment to incomparability.
* **R-O4PC-5.** `(I-REG)` row and the registration bullet: tags `23`, `24`
  are unaudited registrations (R-O4NP-9); only `0`-`22` are audited.
* **R-O4PC-6.** The obstruction II bullet: "all multiplicities at least
  `2`" narrowed to "no multiplicity `1`" (the exact vectors are
  `(5,3,0,0)` and `(14,0,0,6)`).
* **R-O4PC-7.** Theorem 6.2: the union is `(U_aud''' u WIDE2 u H_adm(D) u
  H_chain(D)) cap {|S| = L}` (the home classes are length-`L` classes).
* **R-O4PC-8.** Section 12: "Theorem 6.3" corrected to Theorem 6.2.
* **R-O4PC-9.** The obstruction bullets narrowed to the
  exact-estimate-branch model of Theorems 7.3/8.3.
* **R-O4PC-10.** The author verifier: the four totals are asserted per mode
  (they were only printed), and the `unaudited` pin follows the repaired
  text.

## 9. Limits of this audit

I did not Lean-check anything (the note is not Lean-checked). The
probabilistic statements are checked as proofs plus exact finite instances;
the general statements rest on the audited imports at their scopes. The
`ADM2` decoder is checked exhaustively only at small scale (9267 instances)
and at the displayed real-scale instances; the class relations are checked by
exact instances plus general arguments. The obstructions are method
obstructions for the named statistics, not lower bounds. No general lower
bound and no milestone completion is established.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4PC-1-R-O4PC-10 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.

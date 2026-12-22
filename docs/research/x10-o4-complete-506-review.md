# Independent audit of `x10-o4-complete-506.md`: the anchor boundary outside `H_adm(D)` and the local-statistic obstruction at the slice (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **independent audit; PASS with repairs R-O4CP-1--R-O4CP-3**
(applied on this audit branch; the repaired note is unaudited). O4 stays
**OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf is
upgraded and milestone 2 is not complete. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Session 50, 2026-12-22, branch `research/506-s50-o4completeaudit-20261222`,
based on `origin/research/506-s50-o4complete-20261222` (`faffe2ec`) with
`origin/optimal-noisy` (`bf5d1131`) merged first. I did not write the audited
note and I did not reuse its verifier code: my verifier is
[verify_506_x10_o4_complete_audit.py](verify_506_x10_o4_complete_audit.py)
(standard library only, exact integers and `Fraction`s, written from the
definitions; whole-statement pins with occurrence counts and `25`
statement-level mutations, all rejected; `29787` exact checks default with a
pinned total in about `2` s and `41` MB peak RSS, `30162` with `--mutations`,
`39875` with `--long` and `40250` with both).

Audit target: [x10-o4-complete-506.md](x10-o4-complete-506.md) at
`origin/research/506-s50-o4complete-20261222` (`faffe2ec`), companion
verifier [verify_506_x10_o4_complete.py](verify_506_x10_o4_complete.py), and
the O4/E22 entries of [m2-gap-map-506.md](m2-gap-map-506.md).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
milestone 2; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length
`L`; the estimator gets neither `h` nor `B`; `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1`, including preprocessing and output). The packet works in the slice
`B = L` (`h = L`) and touches only the `B = L` decoder remainder E22 of leaf
O4.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The `(P-complete)` decoder statement and proof line by line, or the exact obstruction: constants, side conditions, and whether it really covers the E22 parts outside `H_adm(D)` | **PASS with repairs R-O4CP-1, R-O4CP-2**. The note proves **no new decoder**, and that is exact: `H_chain(D)` (tag `25`, unaudited registration) stays the last registered anchor class, and the parts of E22 outside it are not decoded. The two new general statements are correct: Proposition 2.2 (`H_adm(D) = H_chain(D) = {A(S) != empty}` at the antipodal lag) and Lemma 3.2/Theorem 3.4/Corollary 3.5 (the component shift for every `R`-local statistic at `R <=` the marker gap, hence no exact-estimate branch on `H_10`). Two sentences were wrong: the connectivity condition does not "only bite at `L > 4000`" (it already bites at `L = 2002`, where `H_adm \ H_chain != empty`), and Remark 3.6's "for larger `R` ... the shift is visible" is false at even `L` and `R = (L-2)/2`. Both are narrowed. The obstruction is a method obstruction for the named model (exact-estimate branches for `R`-local statistics, and the full pair pattern on the no-singleton part); it does not cover E22 in general, and the note says so. |
| 2 | The `O(nL)` cost if claimed: exact | **PASS**. The note claims no new runtime. The imported `48001 nL` is pcomp Proposition 3.2 (the `ADM2` stage at `n >= 1`), and `24*2000 + 1 = 48001` is exact; `D(L) <= L/2` and `D(L) in {1000, 2000}` are the merged convention. No cost claim is made for the new lemmas (they are combinatorial, not algorithmic). |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part with your own code | **PASS**. The packet verifier reruns green at all four pinned totals: `13373` default (about `10` s, about `36` MB), `13593` with `--mutations`, `14819` with `--long`, `15039` with both. My own code recomputes the substance independently: the antipodal census at binary `L = 8` and DNA `L = 6` (plus binary `L = 12` and DNA `L = 5` with `--long`) with Mobius and inclusion-exclusion counts (`240`/`16`, `4020`/`3432`, ...), the `368` component-shift instances and `1100` window checks, the real-scale instance at `L = 5000, D = 2000, q = 2500, q' = 2700`, the two no-singleton homometry pairs with first separating orders `4` and `5`, and the three class instances. Every value of the note reproduces. |
| 4 | Imports: every imported statement at its audited scope, in repaired form; no claim removed by an earlier audit reintroduced | **PASS with repair R-O4CP-1**. The eight import rows are the merged statements at their scopes with R-O4D-1--7, R-O4A-1--6, R-O4PC-1--10, R-O4V-1--5 in force: `(I-PV)`, `(I-SPEC)`, `(I-YARD)` (composition3), `(I-E22)` (x10-decoder 6.2 + dec 1), `(I-ADM)` (dec + adm), `(I-CHAIN)` (pcomp), `(I-VAR)` (var), `(I-GUARD)` (guard-long). The `H_chain` results are used only in the repaired forms: incomparability (R-O4PC-4), "no multiplicity `1`" (R-O4PC-6), exact-estimate model statements (R-O4PC-9). No removed claim reappears: `H_adm subset H_chain` is stated as **false**, the general `10`-mer clause, the `M = O(1)` claim, one-defect rigidity, a growing lag bound and the `Psi_U` route are absent, and `D(L)` is the merged convention (R-O4D-1). |
| 5 | The failed approaches are recorded, not used | **PASS**. The ledger records the `D`-bounded pair counts, the full pair pattern on the no-singleton part, the `D > L/2` double placement and the tag-`23` interface blocked by `RIG`. None is a premise: the note uses `H_chain`/`H_adm` (imported), Proposition 2.2, Lemma 3.2, Theorem 3.4 and Corollary 3.5 only. |
| 6 | Scope: O4 stays OPEN, E22 stays OPEN, `(Info-Upper)` stays a conjecture, milestone 2 not complete, exactly `eps = 1/20`, no new axiom, sorry or admit | **PASS**. O4 and E22 stay **OPEN** (the E22 entry keeps `LABEL: OPEN`, the O4 tree line `[OPEN]`), no leaf is upgraded, `(Info-Upper)` stays a **conjecture**, milestone 2 is not claimed, every noise rate is exactly `eps = 1/20`, and `\baxiom\b`, `\bsorry\b`, `\badmit\b` do not occur in the note or in either verifier. No general lower bound is claimed. |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing (not substring), non-vacuous; try at least 10 further mutations including statement-level ones | **PASS with repair R-O4CP-3**. The four totals are pinned and asserted; every `check`/`check_eq` failure is an uncaught `AssertionError`, so every block failure is fatal; the blocks are non-vacuous (my verifier recomputes their substance). Defects recorded, not applied to the packet verifier: `[A]`'s gate comparison is a tautology (`lhs` and `rhs` are the same expression) and the `e` bound is assumed rather than proved; `[G]` is occurrence-count pinning, not whole-statement parsing: of `27` statement-level note mutations `11` are caught and `16` survive. Of `16` source mutations of the packet verifier `14` are caught and `2` survive (the pair-count orientation, because the one asymmetry pin is invariant under reversal, and the last window of `windows`, because every window check compares two words and the dropped window is common to both). My verifier supplies exact whole-statement pins and rejects all `25` of its mutations. |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair R-O4CP-1**. The O4 paragraph is labelled **unaudited**, cites the note and the verifier, keeps O4 and E22 **OPEN** and upgrades no label. Its counts (`13373`/`13593`/`14819`/`15039`), its `10` s and `36` MB reproduce, as do its mathematical summaries (the antipodal identity, the `L = 5000` instance at `2300`/`2301`, the exact-estimate consequence) except the connectivity sentence, which repeated the false `L > 4000` claim and is corrected. This audit appends its own paragraph and `AUDIT-STATUS` below; the labels are unchanged. |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4CP-1-R-O4CP-3 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

## 1. What I read, what I imported, what I re-derived

I read the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the O4 and
E22 entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all `AUDIT-STATUS`
paragraphs, the target note and its verifier, and the merged sources it cites
or that constrain it:
[x10-o4-dec-506.md](x10-o4-dec-506.md) with its review (R-O4D-1--7),
[x10-o4-adm-506.md](x10-o4-adm-506.md) with its review (R-O4A-1--6),
[x10-o4-pcomp-506.md](x10-o4-pcomp-506.md) with its review (R-O4PC-1--10),
[x10-o4-var-506.md](x10-o4-var-506.md) with its review (R-O4V-1--5),
[x10-o4-np1-506.md](x10-o4-np1-506.md) with its review (R-O4NP-1--9),
[x10-o4-range-506.md](x10-o4-range-506.md) with its review (R-O4RG-1--6),
[x10-o4-e1-506.md](x10-o4-e1-506.md) with its review (R-O4E1-1--8),
[x10-o4-whole-506.md](x10-o4-whole-506.md) with its review (R-O4WH-1--8),
[x10-o4-next-506.md](x10-o4-next-506.md) (Theorem CHAR) with its review,
[x10-decoder-506.md](x10-decoder-506.md) Section 6.2,
[composition3-promise-506.md](composition3-promise-506.md) Sections 1-3.2,
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md), and the
earlier O4 notes through the gap map's verdicts.

I re-derived every new statement of the target from the definitions: the
antipodal identity, the component shift, the two-point exact-estimate
argument and the corollary. I imported only the merged statements of the
note's Section 1 table, at their audited scopes with their repairs in force.
My verifier is a fresh implementation (its own word and window code, own
class membership, own rational `e`/`ln` bounds by series, own statement
parser).

## 2. The Result section, claim by claim

| Result bullet | Verdict | Detail |
|---|---|---|
| The anchor classes (Section 2) | **PASS with R-O4CP-1** | The definitions are dec Definition 4.1 and pcomp Definition 2.1. Incomparability is R-O4PC-4. Proposition 2.2 is correct (Section 4.1). The connectivity sentence is false at `L = 2002` and is narrowed. |
| The local-statistic obstruction (Section 3) | **PASS with R-O4CP-2** | Lemma 3.2, Theorem 3.4 and Corollary 3.5 are correct (Sections 4.2-4.4). The `R = (L-2)/2` boundary of Remark 3.6 is narrowed. |
| The exact residual of E22 (Section 4) | **PASS** | The decoded list (the registered branches `U_aud'''`, `WIDE2`, `H_adm`, `H_chain` and the unregistered pe16 at branch level) and the not-decoded list are the merged record's status; the obstructions recorded are the ones proved (Section 4.5). |
| O4 stays OPEN | **PASS** | Nothing decodes `H_10`; `(Info-Upper)` stays a conjecture; milestone 2 is not complete. |

## 3. The Ledger, row by row

| Ledger row | Verdict | Detail |
|---|---|---|
| Question | **PASS** | The O4/E22 question at exactly `eps = 1/20`, with the slice and the `O(nL)` target. |
| Result | **PASS with R-O4CP-1, R-O4CP-2** | It summarizes the content; the two repaired sentences are the only wrong ones. |
| Epistemic class | **PASS** | "Analytical research note ... not Lean-checked; unaudited" is accurate; this audit does not change the note's class (the repaired note remains unaudited). |
| Assumptions | **PASS** | Exactly `eps = 1/20`; the scope lock; `B = L`, `L >= 2000` (finite checks excepted); `D(L) in {1000, 2000}`; `u >= 3`; Definition P/V; the imports with their repairs in force. The "no removed claim" sentence is accurate (Section 5). |
| Evidence | **PASS** | Sections 2-3 plus the verifier blocks; the finite checks are evidence for the displayed instances only, as stated. |
| Failed approaches | **PASS** | Recorded and not used (Section 5). |
| Recommended next packet | **PASS** | The audit (this), the residual routes, the range and the `B > L` half are the right next steps. |
| Branch and commit | **PASS** | Historical base `a9b5ae67`, now merged forward; not wrong. |

## 4. The mathematical audit

### 4.1 Proposition 2.2

*Statement.* For even `L >= 2000` with `D = D(L) = L/2`,
`H_adm(D) = H_chain(D) = {S in H_10(L) : A(S) != empty}`.

*Proof re-derived.* If `S` has a singleton `x`, every position `p` satisfies
`dist(p,x) <= L/2 = D` (the maximal cyclic distance at even `L`), so the
coverage condition holds for every background `b`, giving `H_adm`; and from
`A(S)` it holds for every `b`, while any two distinct singleton positions have
distance in `[1, L/2]`, so `G_D` is complete and connected, giving `H_chain`.
The converse inclusions are the definitions. Correct.

*Exact instances.* Binary `L = 8` and DNA `L = 6` exhaustively (all primitive
words), plus binary `L = 12` and DNA `L = 5` with `--long`: membership equals
`A(S) != empty` in both classes. The counts `240`/`16` and `4020`/`3432` match
Mobius and inclusion-exclusion formulas computed independently.

*Boundary.* At DNA `L = 6` (even) it holds; at `L = 2002`, `D = 1000 < L/2`,
the word `C` at `0`, `G` at `1001`, `A` elsewhere is in `H_adm` and not in
`H_chain`, and my verifier checks that its coverage from `A(S)` holds - so
connectivity is the only failing condition there.

### 4.2 Lemma 3.2

*Statement.* For `R <= min(q, L-q, q', L-q')`, the length-`R` cyclic window
multisets of `W_q` and `W_{q'}` agree.

*Proof re-derived.* A window of length `R` containing both markers would have
to cover one of the two arcs between them, of `q+1` resp. `L-q+1` positions,
contradicting `R <= q`, `R <= L-q`. Hence the multiset is `L-2R` all-`A`
windows plus `R` windows `A^j T A^{R-1-j}` and `R` windows
`A^j C A^{R-1-j}` (`0 <= j < R`), independent of the marker position. Correct.

*Exact instances.* Every `L = 6..12` and `1 <= D <= L//4`, every distinct pair
in `[D+1, L-D-1]`: `368` instances and `1100` window checks, all equal, the
words primitive and in distinct classes. At `L = 50`, `q = 10`, `q' = 12` the
multisets agree at `R = 10` and differ at `R = 11`.

### 4.3 Theorem 3.4

*Statement.* If `F(S_1) = F(S_2)` for distinct classes and `K` contains both,
every exact-estimate branch for `F` on `K` with failure `eta` has, for one of
the two truths, error at least `1/2 - eta`.

*Proof re-derived.* Let `p = Pr[f(F(S_1), coins) = [S_1]]`; since the first
argument is the same for both truths and the classes differ, the probability
of `[S_2]` is at most `1-p`. Under `S_1` the correct probability is at most
`eta + p`, under `S_2` at most `eta + 1-p`; one is at most `eta + 1/2`, so one
error is at least `1/2 - eta`. Correct; this is the pcomp Theorem 7.3/8.3
argument with `K` general.

### 4.4 Corollary 3.5 and Remark 3.6

*Statement.* For `L >= 5`, `1 <= R <= (L-3)/2`, the words `W_{R+1}` and
`W_{R+2}` are primitive, in `H_10`, in distinct classes, and every `R`-local
statistic agrees on them; hence no `R`-local statistic has an exact-estimate
branch that is `(P-complete)` on `H_10(L)` with `eps < 1/2 - eta`.

*Proof re-derived.* Primitivity: a unique `T` forces any period to be `0`.
Distinctness: a rotation maps the unique `T` to itself, so it is the identity,
and the `C` positions differ. The min-gap inequalities are exactly
`R <= R+1`, `R <= L-R-2` (from `2R <= L-3`), `R <= L-R-1` and `R < R+2`.
Theorem 3.4 applies with `K = H_10(L)`. Correct.

*Boundary (repair R-O4CP-2).* The corollary's range is not the exact range of
the lemma for this pair: at even `L` and `R = (L-2)/2` one has
`min(R+1, L-R-1, R+2, L-R-2) = L-R-2 = R`, so the window multisets still
agree and the same argument still gives the obstruction. I check
`g = min(...) = R` and window equality at `R = g` for every `L = 6..54`,
and difference at `g+1`. The note's Remark 3.6 said the shift is visible for
"larger `R`"; that is false at the first such `R` for even `L`, and the
sentence is narrowed.

### 4.5 What the residual statement covers

The note proves no new decoder, and that is what I find: the decoded set is the
registered `(U_aud''' u WIDE2 u H_adm(D) u H_chain(D)) cap {|S| = L}` (with
`U_aud'''` empty on the slice by next Theorem CHAR) plus the unregistered
pe16 branch on `NP1-home`. The parts of E22 outside `H_adm(D)` are *not*
covered by a decoder. What is covered is (i) every `R`-local exact-estimate
front end with `R` at most the marker gap, by Lemma 3.2/Theorem 3.4, and
(ii) the full pair pattern on promise classes containing the no-singleton
pairs, by pcomp Theorem 8.3. The remaining range `R` above the gap, order-`k`
separation, the `10`-mer classification on `NP1-home` and the whole-read
likelihood stay **open**, and the note says so. The `ADM2` non-completeness
for `D > L/2` is recorded from var Theorem 3.2 and is not used as a premise.

### 4.6 Work

No new runtime is claimed. The imported `ADM2` work `48001 nL` is pcomp
Proposition 3.2 at `n >= 1`; `24*2000 + 1 = 48001` is exact, and the lag bound
is `D(L) <= L/2` with `D(L) in {1000, 2000}`. The new lemmas are combinatorial
(no algorithm is specified), so there is nothing else to cost.

## 5. Imports, removals and failed approaches

Every import is a merged statement at its audited scope with its repairs in
force (Section 0 item 4). No claim removed by an earlier audit is
reintroduced: the containment is stated as false (R-O4PC-4), the
no-singleton instances only claim "no multiplicity `1`" (R-O4PC-6), the
obstructions are exact-estimate model statements (R-O4PC-9), the variance
is not used in its refuted general clause (R-O4V-1), and the `E(T_S) <= 1`
singleton route (R-O4E1-2) does not appear. The recorded failed approaches
are the four in the ledger; none is used as a premise.

## 6. The verifiers

**The packet verifier.** `python3 docs/research/verify_506_x10_o4_complete.py`:
`OK: 13373` (about `10` s, about `36` MB), `13593` with `--mutations`,
`14819` with `--long`, `15039` with both; all four totals are pinned and
asserted, every failure is fatal, and the blocks are non-vacuous (recomputed
above). Its defects, recorded and not applied:

1. `[A]`'s gate check is a tautology: `lhs` and `rhs` are the same expression
   `10**5 * (v + 2)`. The mathematical reduction is valid (Section 4.6 of the
   range review: `(I-YARD)` and `ln L >= 2`), but the verifier does not test
   it. My verifier checks the exact `e` bound `e < 27183/10000` by the
   factorial series with a tail bound, and an exact rational lower bound
   `ln 2000 > 2` by the `atanh` series, then `v + ln L >= v + 2`.
2. The `e` bound itself is assumed: the verifier only checks
   `(27183/10000)^2 < 2000`.
3. `[G]` pins occurrence counts of tokens and phrases; it does not parse whole
   statements.
4. `pair_counts`' orientation is not pinned: replacing `p + d` by `p - d`
   survives every check (the `N_q(T,C)` pin is invariant under reversal for
   the displayed words).
5. `windows` drops its last window undetected: `range(L)` -> `range(L-1)`
   survives, because every window check compares two words and the dropped
   window is common to both.

**Source mutation matrix (`16` mutations of `verify_506_x10_o4_complete.py`,
each run in full).** Caught (`14`): `d_of` `1000 -> 1001` and `2000 -> 2001`;
work `48001 -> 48002`; `[B]` `240 -> 241` and `3432 -> 3431`; `[C]` `368 -> 369`
and `1100 -> 1101`; `[D]` `Rmax 2300 -> 2301` and the `N_q(T,C)` pin `1 -> 0`;
`[E]` first order `4 -> 5` and `5 -> 4`; `[F]` `not in H_chain` -> `in`;
`[G]` tag-`25` count `5 -> 4`; the default total `13373 -> 13372`. Survived
(`2`): the pair-count orientation and the dropped window (defects 4-5).

**Statement-level mutations through its `[G]` (`27` tried).** Caught (`11`):
`O4 OPEN -> closed`, `E22 OPEN -> closed`, `eps = 1/20 -> 1/10`, tag `25 ->
24`, `10^13 -> 10^12`, `D(L) = 1000 -> 999`, the first `(L-3)/2`, `2300 ->
2299`, `L = 5000 -> 5001`, `unaudited tag 25 -> audited`, `the unaudited tag
25 -> the audited tag`. Survived (`16`): Prop 2.2's `A(S) != empty ->
== empty`, the `W_q` markers swapped, `R <= min -> max`, `(P-complete) ->
(P-sound)`, `eps < 1/2 - eta -> 1/2 + eta`, `no -> every exact-estimate
branch`, the `W` pair "are primitive -> are not", `milestone 2 is complete`,
`(Info-Upper)` theorem, pe16 registered, the switched piece summands, the
no-singleton part "obstructed -> decoded", `B = L -> B > L`, the theorem's
`eta + 1/2 -> eta - 1/2`, `H_chain` last -> first, and no lower bound ->
lower bound. This is the pin gap of R-O4CP-3.

**My verifier.**
`python3 docs/research/verify_506_x10_o4_complete_audit.py`:
`29787` exact checks with a pinned total (about `2` s, `41` MB peak RSS),
`30162` with `--mutations`, `39875` with `--long`, `40250` with both; no code
is shared with the packet verifier. Blocks: `[A]` exact arithmetic (the lag
convention on `L = 2000..4399` plus `10^6`, the `e` series bound, the `ln 2000`
lower bound, the gate reduction, the `2^205` chain, the work constant, the
`R` range); `[B]` the exhaustive antipodal census; `[C]` the component shift,
the `Rmax+1` mutation and the exact min-gap threshold; `[D]` the real-scale
instance (`2000` lags, `R = 9, 1000, 2300, 2301`, class exclusions, the full
pattern at lag `q`); `[E]` the two no-singleton pairs and the first separating
orders; `[F]` the three class instances; `[G]` `25` whole-statement pins of
the repaired note and `25` statement-level mutations, all rejected; `[H]` the
gap-map entry (E22 `LABEL: OPEN`, tree lines `[OPEN]`, the packet paragraph
labelled unaudited, the appended `AUDIT-STATUS`, no upgrade).

## 7. The gap-map update

The packet's O4 paragraph is labelled **unaudited**, cites the note and the
verifier, keeps O4 and E22 **OPEN** and upgrades no label. Its figures
reproduce: `13373`/`13593`/`14819`/`15039`, about `10` s, about `36` MB, the
`L = 5000` instance with equality at `2300` and difference at `2301`, and the
model consequence. Its connectivity sentence repeated the false `L > 4000`
claim and is corrected (R-O4CP-1). This audit appends a dated paragraph and
the `AUDIT-STATUS` below it; neither O4 nor E22 changes label.

## 8. Repairs applied

All are applied to [x10-o4-complete-506.md](x10-o4-complete-506.md) with
dated inline repair notes (and R-O4CP-1 also to the gap-map paragraph).

* **R-O4CP-1.** Result bullet, Section 2 and the gap-map paragraph: the claim
  that connectivity "only bites at `L > 4000`" and that
  `H_chain \ H_adm != empty` is "a property of `L > 4000`" is narrowed. At
  `L = 2002` (`D = 1000 < L/2`) the R-O4PC-4 witness has coverage from `A(S)`
  and disconnected `G_D`, so connectivity already bites there; the equality
  at the antipodal lengths shows nothing about other lengths, and the two
  strict directions are witnessed at `L = 2002` and `L = 5000`.
* **R-O4CP-2.** Remark 3.6: "for larger `R` ... the shift is visible" is
  narrowed. At even `L`, `R = (L-2)/2` still satisfies the min-gap condition
  with equality, so the corollary is not sharp there; the exact threshold is
  pinned in verifier block `[C]`.
* **R-O4CP-3.** Section 5 verifier description: narrowed to what the
  companion verifier does (`[A]`'s vacuous gate comparison and unchecked `e`
  bound, `[C]`'s exact `D` range, `[G]`'s occurrence-count pins). The
  companion verifier is not edited; its two surviving source mutations and
  its `16` surviving statement mutations are recorded in Section 6.

## 9. Limits of this audit

I did not Lean-check anything (the note is not Lean-checked). The
probabilistic and combinatorial statements are checked as proofs plus exact
finite instances; the general statements rest on the audited imports at their
scopes. The exhaustive computations are finite (`L <= 12` for the antipodal
census, `L <= 54` for the threshold) and are evidence for those instances
only. The obstructions are method obstructions in the exact-estimate model,
not lower bounds. No general lower bound and no milestone completion is
established.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O4CP-1-R-O4CP-3; the repaired note is unaudited, O4 and E22 stay OPEN, `(Info-Upper)` stays a conjecture, and milestone 2 is not complete.**

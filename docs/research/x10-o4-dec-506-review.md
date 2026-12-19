# Independent audit of `x10-o4-dec-506.md`: E22 restated, exact pair counts, and the anchor decoder `ADM` on `H_adm(D)` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs R-O4D-1--R-O4D-7**
(applied on this audit branch; the repaired note is unaudited). O4 stays
**OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf is
upgraded and milestone 2 is not complete. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Session 50, 2026-12-19, branch `research/506-s50-o4decaudit-20261219`, based
on `origin/research/506-s50-o4dec-20261219` (`31517791`) with
`origin/optimal-noisy` (`f22cfab2`) already merged (it is an ancestor of the
target). I did not write the audited note and I did not reuse its verifier
code: my verifier is
[verify_506_x10_o4_dec_audit.py](verify_506_x10_o4_dec_audit.py) (standard
library only, exact integers and `Fraction`s, written from the definitions).

Audit target: [x10-o4-dec-506.md](x10-o4-dec-506.md) at
`origin/research/506-s50-o4dec-20261219` (`31517791`, signed commits
`c3b9a4df`, `ed392242`, merge `31517791`), companion verifier
[verify_506_x10_o4_dec.py](verify_506_x10_o4_dec.py), and the O4/E22 entries
of [m2-gap-map-506.md](m2-gap-map-506.md).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
milestone 2; exactly `epsilon = 1/20`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed;
`n` iid uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)`).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The E22 statement, exactly from the merged record, and remains OPEN | **PASS**. The `STATUS` quote is verbatim from the E22 entry (m2-gap-map Section 2.1), the entry is `LABEL: OPEN` and the tree line is `[OPEN] (E22)`. The note quotes it and does not close it. |
| 2 | Lemma 3.2: exact pair counts on the good event | **PASS**. `2 tau_L = beta/L` and `2 tau_P = beta^2/L` are exact; with a deviation strictly below half the spacing the nearest integer is unique; the merged present-set test `Z > mu0 + tau_P` is exactly `N_d >= 1` on `E_v`. No merged claim changes. |
| 3 | `H_adm(D)`, the Fill rule, Theorems 5.1/6.1/7.1/7.2/8.1, constants, tag, cost, composition | **PASS with repairs R-O4D-1, R-O4D-2, R-O4D-3, R-O4D-4, R-O4D-6**. The class and the Fill rule are right; Theorem 5.1 was **false at `L = 2000`** as written (`D = L/2`, antipodal double count; R-O4D-2); Lemma 7.1's last inequality and Theorem 8.1's gate-domination sentence were false as displayed (the conclusions are true; R-O4D-3, R-O4D-4). |
| 4 | Propositions 9.1-9.2: `WIDE2` strictly inside `H_adm(D)` | **PASS with repair R-O4D-1**. With the merged lag bound the containment proof is correct at every boundary (`L = 2000, 4000`); the target's `D = 1000` at `L = 4000` made Proposition 9.1 false (exact word below). Strictness is correct. |
| 5 | Propositions 9.3-9.4: far markers, repeated anchor | **PASS with repairs R-O4D-5, R-O4D-7**. Proposition 9.3 is true but its proof omitted the case `b != A`; Proposition 9.4 is correct for `m = 3` only, and the "`>= 3`" claims are narrowed. The reflected-triangle instance is exact; a real `D = 300` five-marker ambiguity is verified in my verifier. |
| 6 | Scope | **PASS**. O4 does not move, E22 is not closed, `(Info-Upper)` stays a conjecture, no leaf is upgraded, milestone 2 is not claimed complete, there is no general lower bound, no axiom/`sorry`/`admit`, exactly `eps = 1/20`, and no claim removed by an earlier audit is reintroduced (the note does not use the `(MI)`/`(D1)` material of the law8-law13 line at all). |
| 7 | The verifier | **PASS with repairs R-O4D-6**. Rerun: `OK: 66778 exact checks passed`, 3.5 s, about 16 MB, `--mutations` 11 of 11. Blocks [A]-[E] are genuine exact computations, but [F] is a list of substring pins: 11 of 20 statement-level mutations of the note still survive my added parser, the four-marker `WIDE2` membership predicate was vacuous (it included `T` among the markers), and completeness at `L = 2D` was not tested. The exact-parsing requirement is met by my independent verifier, not by the author verifier. |
| 8 | The gap-map update | **PASS with repair R-O4D-1**. One D parenthetical was wrong (corrected); the paragraph is labelled **unaudited**, keeps O4 and E22 OPEN, and upgrades no label. The phrase "11 of 11 statement-level mutations" overstates what the verifier's mutations are (most are constant-level). |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4D-1-R-O4D-7 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

## 1. What I read, what I imported, what I re-derived

I read the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
the O4 and E22 entries of [m2-gap-map-506.md](m2-gap-map-506.md), the target
note and its verifier, and the merged sources it cites:
[x10-decoder-506.md](x10-decoder-506.md) Sections 6.2/7,
[composition3-promise-506.md](composition3-promise-506.md) Sections 1-3,
[x10-o4-nonloc-506.md](x10-o4-nonloc-506.md),
[x10-o4-next-506.md](x10-o4-next-506.md) with its
[review](x10-o4-next-review-506.md),
[x10-o4-wide-506.md](x10-o4-wide-506.md),
[x10-o4-reg-506.md](x10-o4-reg-506.md),
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md),
[x10-pe16-506.md](x10-pe16-506.md),
[x10-asym-decoder-506.md](x10-asym-decoder-506.md) with its
[audit](x10-asym-decoder-audit-506.md),
[x10-superlin-506.md](x10-superlin-506.md),
[x10-wholeread-decoder-506.md](x10-wholeread-decoder-506.md), and the
law8-law13 notes with their reviews
([x10-o4-law13-506-review.md](x10-o4-law13-506-review.md) in particular).
The law line concerns the `e = L/4` information slice `(MI)`/`(D1)`; the
target does not cite or use it, so its repairs cannot be undone here, and I
checked that none of its removed constants or claims reappears in the target.
I re-derived every new statement of the target from the read law and the
quoted audited imports; no unaudited statement is used as a premise in my
checking.

## 2. The Result section, claim by claim

| Result bullet | Verdict | Detail |
|---|---|---|
| E22, exactly, and O4 OPEN | PASS | Section 1 quotes the merged E22 entry; the quote is verbatim and the label is OPEN. The three-piece display is the Boolean identity of x10-decoder Section 6.2 (my verifier [G] checks it on every constrained assignment on a four-point universe). The four "what each piece needs" items match x10-decoder Section 7. |
| Exact counts are free (Lemma 3.2) | PASS | The two spacings are exactly twice the tolerances, the rounding is strict, and the present-set equivalence holds. |
| New decoder `ADM` | PASS with R-O4D-1, R-O4D-2, R-O4D-3, R-O4D-4 | The home class and Fill rule are correct. Theorem 5.1 needs the antipodal rule; Lemma 7.1 and Theorem 8.1 need arithmetic repairs; the D convention is the merged one. |
| Size and limits | PASS with R-O4D-1, R-O4D-5, R-O4D-7 | 9.1-9.2 hold with the merged D; 9.3 is true (proof repaired); 9.4 is the `m = 3` instance (narrowed). |
| What remains | PASS | E22 remains a leaf; the listed pieces are open; no closure is claimed. |

## 3. The Ledger, row by row

| Ledger row | Verdict | Detail |
|---|---|---|
| Question | PASS | It is the O4/E22 question at exactly `eps = 1/20`, with the class, guards and `O(nL)` target stated. |
| Result | PASS with R-O4D-1, R-O4D-2, R-O4D-7 | It summarizes the actual content. The `H_adm` lag constants are the merged ones after R-O4D-1; the repeated-anchor sentence is narrowed to `m = 3`. |
| Epistemic class | PASS | "Analytical research note ... not Lean-checked; unaudited" was accurate at the target commit; this audit is an independent audit, the note is still not Lean-checked. |
| Assumptions | PASS | Exactly `eps = 1/20`; #506 scope lock; slice `B = L`, `L >= 2000`; `u >= 3`; Definition P/V; the imports at their audited scopes. |
| Evidence | PASS with R-O4D-6 | Sections 3-9 are the proofs; the verifier's computed blocks are exact. Its text pins are weaker than the note says (item 7). |
| Failed approaches | PASS with R-O4D-7 | The five-marker `D = 300` ambiguity is real (my verifier constructs one at `D = 300`, `L = 2000`); the repeated-anchor obstruction is the `m = 3` reflected triangle, not every `m >= 3`; the growing-lag statements are imported, not lower bounds. |
| Recommended next packet | PASS | It names the right next steps (non-anchor residual, `NP1-home` composition, full `(P-sound)` bookkeeping). |
| Branch and commit | PASS | The branch is correct; the note cites the base `074d6957`, and the target branch has since merged `f22cfab2` (the merge `31517791`). Historical, not wrong. |

## 4. The mathematical audit

### 4.1 E22

The E22 entry reads `NODE: X10' decoder remainder`, `LABEL: OPEN`,
`NOTE: [x10-decoder-506.md](x10-decoder-506.md) §7. What remains of X10', exactly`, with the
status "After Sections 4-6, `X10'` (both clauses on the full `H_10`) is open
with the following exact remaining content at `L>=400`." The target's quote
is character-for-character the same after whitespace normalization. The
note adds no closure and says O4 is OPEN. Nothing in the merged record was
upgraded.

### 4.2 Lemma 3.2 and the good event

`alpha = 1/60`, `beta = 14/15`, `tau_L = 7/(15L)`, `tau_P = 98/(225L)`;
`2 tau_L = 14/(15L) = beta/L` and `2 tau_P = 196/(225L) = beta^2/L` exactly.
By (I-MEAN), `E[X_a] = alpha + beta m_a/L` and
`E[Z_d^{a,c}] = mu0(a,c) + beta^2 N_d(a,c)/L` with `mu0` known from the
multiplicities. If `|X_a - E[X_a]| < tau_L`, then
`|(X_a - alpha)L/beta - m_a| < 1/2`, and two distinct integers are at
distance at least 1, so the recovered integer is unique. The same argument
gives the pair counts. The merged decoders test `Z > mu0 + tau_P` for
presence: with `N_d = 0` one has `Z < mu0 + tau_P`; with `N_d >= 1` one has
`Z > mu0 + 2 tau_P - tau_P = mu0 + tau_P`. So on `E_v` presence is exactly
`N_d >= 1`, and every merged present-set argument is a special case of the
exact counts. My verifier checks the rounding on a grid of rational
deviations and both equivalences exactly.

Corollary 3.1 is also correct: the Bernstein coefficients are
`98/365` (letters) and `2401/25366800` (pairs); at `n = 10^5 L(v+2)` the
pair exponent is at least `10^5 (2401/25366800)(v+2)`, which dominates
`(7/10)(v+17)` for `v >= 3` (value `47.32...` at `v = 3`, slope `9.46...`
against `0.7`), and the union is over `4 + 16*2000 = 32004 < 2^16`
statistics. The target's displayed values reproduce exactly.

### 4.3 The class, `ADM`, and the lag bound

`H_adm(D)` is exactly as the note says: `S in H_10(L)`, a letter `x` with
`m_x = 1`, and a letter `b` with every non-`b` position at cyclic distance
at most `D` from `x`. The Fill rule (all positions in the `|U| = 0` case, the
remaining `b` positions in the `|U| = 1` case) is sound: every placed
position is a true position of its letter, and the unplaced positions are
exactly the remaining `b` occurrences.

**The lag bound (R-O4D-1).** The merged `WIDE2` uses
`D(L) = 1000` for `2000 <= L < 4000` and `D(L) = 2000` for `L >= 4000`
([x10-o4-next-506.md](x10-o4-next-506.md) Definition 3.1), so
`D(L) <= L/2`, with equality exactly at `L = 2000` and `L = 4000`. The
target said `L <= 4000` / `L >= 4001` and `D(L) <= (L-1)/2`; the second is
false at `L = 2000` and the first makes Proposition 9.1 false at `L = 4000`:
the word `T` at `0`, `C` at `1500`, `G` at `3000` (`L = 4000`) is in
`H2000^TCG` (`a1 = a2 = 1500`, sum `3000 < L`) but not in `H_adm(1000)`
(each anchor is more than `1000` from one of the other markers). It is in
`H_adm(2000)`. The note and the gap-map parenthetical are aligned with the
merged convention.

**The antipodal case (R-O4D-2).** At `D = L/2` the two directions name the
same position. The target's step 4b added `N_d(x,y)` copies of `d` and
`N_d(y,x)` copies of `L-d = d`, so any letter at the antipode of `x` made the
anchor bad. Exact counterexample at the real scale: `L = 2000`, `D = 1000`,
`S = T A^{999} C A^{999}`. `S in H_adm(1000)`, but `N_1000(T,C) =
N_1000(C,T) = 1` and both anchors were rejected, so `ADM` abstained. This is
a counterexample to Theorem 5.1 as written, not just to its proof. The
repair adds the position once at `d = L/2` (the two counts are equal because
`m_x = 1`); the proof then goes through unchanged, and the verifier's
census now includes `L = 2D`. My verifier checks the real-scale instances at
`L = 2000` and `L = 4000` and the exhaustive small-scale boundary.

**Lemma 7.1 (R-O4D-3).** The target's last inequality
`(u+3+b)/(u+ln L) <= 1` is false (`b >= ln L`, `u+3 > u`). What is true:
`b <= 2 ln L` and `u >= 3` give `u+3+b <= 3(u+ln L)`, hence
`N_q^G/N* <= 3*2^29*10^8 <= 10^18`, the audited computation of
x10-o4-next Lemma 6.2. The lemma's statement is correct; only the displayed
proof step was wrong.

**Theorem 8.1 (R-O4D-4).** The target argued that the `FULLREAD` gate
`G_= L(ti+b) = 10^5 L(ti+b)` dominates `N_q^G = 2^29 L(ti+7+b)` because
`2^29 (ti+b+7) >= 10^5 (ti+b)`. That inequality is true but has the wrong
direction: `2^29 >> 10^5`, so `N_q^G` is much larger than the gate. The
theorem is still correct: at the composed promise
`n >= 2^4148 N*(B,L,delta)` one has
`N_q^G <= 10^18 N*(B,L,2^-u) <= 125*10^18 N*(B,L,delta) <= 2^4148 N* <= n`
(reg-note Lemma 3.1(3)), and the gate holds by Lemma 3.1(4). The error
budget `8*2^{-(ti+4)} = 2^{-(ti+1)} <= delta`, the affordability
`125*2^205 <= 2^4148`, `125*10^18 <= 2^4148`, `s = 4`, `k = 7` and
`C = 2^4149` are all exact.

### 4.4 Propositions 9.1-9.2

With the merged lag bound each subclass has the anchor of the note's proof:
`C` for `H^TCG_D` (`a1, a2 <= D`), `G` for `H^TGC_D`, `T` for `H4` and
`H4G` (cumulative gaps `<= 900 <= D`). My verifier checks one word of each
family at `L = 2000, 3999, 4000, 4001, 8000`. The strictness witness
(`T` at `0`, `C` at `500, 900`, `G` at `1200`) is in `H_adm` and not in
`WIDE2` at `L = 2000, 4000, 4001`; its multiplicity vector is `B*` but the
cyclic order is `C, C, G`, which is neither `H4` (`C, G, C`) nor `H4G`
(`G, C, G`), and the two `H1000`/`H2000` subclasses have `m_C = m_G = 1`.

### 4.5 Propositions 9.3-9.4

**9.3 (R-O4D-5).** The statement is true: for `T` at `0`, `C` at `D+1`,
`G` at `D+2` and `A` elsewhere, with background `A` no singleton anchor is
within `D` of all three markers, and if the background is a marker letter
then the `A` positions are non-background and some `A` is farther than `D`
(the `A`-run has length `L-3 > 2D+1`). The target's proof checked only the
first case. My verifier checks the statement for `D = 2, 3, 10, 1000` at
`L = 2D+5`.

**9.4 (R-O4D-7).** For `L >= 903`, the two `T`-sets `{0, 151, 451}` and
`{0, 300, 451}` have the same unordered distance multiset `{151, 300, 451}`,
hence the same directed `T-T` counts; the identities
`N_d(T,A) = m - N_d(T,T)`, `N_d(A,T) = m - N_d(T,T)`,
`N_d(A,A) = (L-m) - (m - N_d(T,T))` then give the whole `T/A` pattern, and
all other pairs vanish. My verifier checks all `16` pairs at all `d` for
`L = 903`. Distinctness holds because `2*451 < L`. The proof is for `m = 3`
only; the target's "`>= 3`" is narrowed.

**The five-marker obstruction.** The target's verifier checks a scaled
`D = 12` instance. The ledger's claim is at `D = 300`. My verifier checks a
real one: `T, C, G, C, G` with gaps `150, 200, 150, 175` versus
`150, 175, 150, 200` at `L = 2000`; all marker-pair counts agree for
`d <= 300`, the `A`-involving counts are determined by them, and the two
rotation classes differ. The resolving `(C,C)`/`(G,G)` distances are
`350`/`325`, outside `300`, as the ledger says.

## 5. Scope

The note keeps every distinction: source fact (the merged definitions and
the read law), audited imports (the Section 2 table), proofs here (Sections
3-9), finite evidence (the verifier), and open statements (Section 11). It
does not claim a general lower bound, a milestone completion, or any leaf
upgrade; O4 and E22 stay OPEN and `(Info-Upper)` stays a conjecture. There is
no axiom, `sorry` or `admit`, and exactly `eps = 1/20` appears. The
law10-law13 material is neither used nor contradicted, and the constants
removed by those audits (`0.999999931426`, `2.191457`, the `nonincreasing`
claim) do not reappear.

## 6. The verifier

Rerun at the target commit: `OK: 66778 exact checks passed` in 3.5 s (about
16 MB), `--mutations` 11 of 11. After my repairs: `OK: 70725 exact checks
passed` in about 4 s (16.4 MB), `--mutations` 11 of 11.

What holds: [A] is exact constant arithmetic; [B] checks the mean formula by a
literal read enumeration at `L = 4` and the rounding identity; [C] is an
exhaustive reconstruction census; [D] and [E] are literal instances. None of
them is vacuous in the range it displays.

What does not hold:

* **Substring pins.** [F] pins substrings, not statements. I mutated the note
  one statement at a time (the D cutoff, `2^210`, `10^13`, `48001`, tag
  `21`, `m = 3`, `L >= 903`, `2^205`, `L >= 2`, `C = 2^4149`, `s = 4`,
  `k = 7`, the Proposition 9.2 positions, a `2401/25366800` occurrence, the
  antipodal multiplicity, the ratio bound): 11 of 20 still survived after my
  added parser, because the same phrase occurs elsewhere in the note and the
  pin is satisfied by the other occurrence (the survivors include `2^210`,
  `10^13`, `48001`, the Theorem 7.2 `2^205` occurrence, `L >= 2`, the
  Proposition 9.2 positions, a `2401/25366800` occurrence, the antipodal
  multiplicity, the ratio bound and the Theorem 5.1 probability).
* **Vacuous four-marker membership.** The author's `wide2_member` built its
  marker list including `T` itself, so `letters == ["C","G","C"]` (or
  `["G","C","G"]`) was never true; the `H4`/`H4G` branches and the
  "strictness witness not in `WIDE2`" check were therefore vacuous. Repaired
  to exclude `T`.
* **The `L = 2D` boundary.** Completeness was skipped exactly at `L = 2D`,
  which is the case where the target's rule failed. Repaired to test it.

My independent verifier supplies the exact parsing: it reads the displayed D
formula, the `N*` gate, `C_0`, the selector constants, the tag, the
homometry instance, the work constant and the `N_q^G` formula from the note
with regular expressions and compares each with an independently computed
value, and it checks E22's STATUS against the gap-map entry text. It runs in
about 2.5 s at about 19 MB: `OK: 67389 exact checks passed` (default),
`OK: 67482 ...` with `--mutations`, 8 of 8 mutations caught. (The counts
differ because the mutation mode re-runs the parsed-statement block on each
mutated text.)

## 7. The gap-map update

The target's paragraph is placed under O4 before "Closes M2 if proved?",
is labelled **unaudited**, says O4 and E22 stay OPEN, and upgrades no label.
Its D parenthetical (`1000` up to `4000`, `2000` from `4001`) was the one
inaccurate value and is corrected (R-O4D-1). Its "66778 exact checks" and
"11 of 11" reproduce, but the mutations are mostly constant-level checks in
the verifier, not mutations of the note's statements; the paragraph should
not be read as evidence that the statements are pinned. This audit adds a
dated paragraph and the AUDIT-STATUS below it.

## 8. Repairs applied

* **R-O4D-1.** `D(L)` aligned with the merged `WIDE2` convention
  (`1000` for `2000 <= L < 4000`, `2000` for `L >= 4000`) and
  `D(L) <= L/2` (equality at `L = 2000, 4000`); the lag-bound paragraph, the
  Result bullet and the gap-map parenthetical are corrected, with a dated
  repair note.
* **R-O4D-2.** `ADM` step 4b counts the antipodal position once at
  `d = L/2`; Theorem 5.1's proof is updated; a dated repair note records the
  `L = 2000` counterexample.
* **R-O4D-3.** Lemma 7.1's ratio step replaced by the factor-`3` bound.
* **R-O4D-4.** Theorem 8.1's gate-domination sentence replaced by the
  reg-note affordability chain.
* **R-O4D-5.** Proposition 9.3's proof handles the background `b != A`.
* **R-O4D-6.** In the author verifier: the four-marker `WIDE2` predicate
  repaired, completeness tested at `L = 2D`, the real-scale antipodal
  instance added, the D pin updated, and a semantic parser for the key
  displayed values added. The remaining substring-pin weakness is recorded,
  not hidden.
* **R-O4D-7.** The repeated-anchor claims are narrowed from `m >= 3` to
  `m = 3` (Result bullet, Proposition 9.4 heading and closing sentence), with
  a dated repair note.

## 9. Limits of this audit

I did not Lean-check anything (the note is not Lean-checked). The
probabilistic statements are checked as proofs plus exact finite instances;
the general statements rest on the audited imports at their scopes. The
`WIDE2` containment is a general proof, sampled exactly at the boundaries in
my verifier. The `m = 3` homometry is one exact instance plus a general
argument for `m = 3`; no other multiplicity is claimed. No general lower
bound and no milestone completion is established.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4D-1-R-O4D-7 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.

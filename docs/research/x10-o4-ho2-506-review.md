# Independent audit of `x10-o4-ho2-506.md`: order-3 separation for `RES \ H_R1` and the exact read-side classification (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **independent audit; PASS with repairs R-O4H2-1--R-O4H2-6**
(applied on this audit branch; the repaired note is unaudited). O4 stays
**OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf is
upgraded and milestone 2 is not complete. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Session 50, 2026-12-21, branch `research/506-s50-o4ho2audit-20261221`, based
on `origin/research/506-s50-o4ho2-20261221` at `24dca930` (signed target
commit) with `origin/optimal-noisy` (`1a11698e`) merged first (it is an
ancestor of the target). I did not write the audited note and I did not reuse
its verifier code: my verifier is

[verify_506_x10_o4_ho2_audit.py](verify_506_x10_o4_ho2_audit.py)

(standard library only, exact integers, written from the definitions; exact
whole-statement pins of the note plus a statement-level mutation block).

Audit target: [x10-o4-ho2-506.md](x10-o4-ho2-506.md) at
`origin/research/506-s50-o4ho2-20261221` (`24dca930`), companion verifier
[verify_506_x10_o4_ho2.py](verify_506_x10_o4_ho2.py), and the O4 entry of
[m2-gap-map-506.md](m2-gap-map-506.md).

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
| 1 | The order-3 separation theorem: exact statement and parameters; the triple `(C,C,C)` at `(100,400)` with count `1` vs `0` at `L = 2000`; proof line by line; independent recomputation | **PASS with repairs R-O4H2-1, R-O4H2-2, R-O4H2-3**. Theorem 2.3 is correct: the case analysis over the four `C`-positions is complete and my independent code gives `1` vs `0` (and `1` vs `0` at `L = 1000`). The pair-count total was `32000` instead of `31984`; the triple statement was called new although slice Remark 5.1b already records it; `order <= 2` needed the rotation-invariance qualifier. No mathematical error in the theorem or its proof. |
| 2 | The exact read-side classification: each claimed case against its source and exact computation; no overclaim | **PASS with repair R-O4H2-4**. Pair-only insufficiency is slice Theorem 5.1 (audited, `RES \ H_R1`, `L = 2000`); order-3 separation is exact on the displayed pair; fixed-order whole-piece separation is correctly left open. The `10`-mer-plus-pairs bullet cited ho Theorem 2.5 without a home class: that collision is on `NP1-home`, not `RES \ H_R1` (on `RES \ H_R1` the bullet follows from the pair collision). Scoped accordingly. The theorem itself (Theorem 3.1) is not overclaimed: it is explicitly partial. |
| 3 | The `B > L` conditional statement: clearly conditional; states what `(P-sound)` would need | **PASS with repair R-O4H2-5** (typography only). The section is explicitly conditional, claims no `B > L` proof, and its three requirements (slice half O5/E23 open, guard half `Psi_long` E20 audited, a sound tag-level certificate on the full remainder) match E22 and slice Section 7 item 4. A dangling `\)` and a missing backtick are removed. |
| 4 | Imports: used at their audited scopes in repaired form; no removed claim reintroduced | **PASS with repair R-O4H2-4**. Every import is a named merged statement with its review: composition3 (Definitions P/V, `N*`), Theorem A1 of the linear-time decoder, the anchor definitions, the x10-decoder Section 6.2 identity, x10-res Section 7 (F10/F12 in force), slice Theorem 5.1 (R-O4SL-1--7), ho Theorem 2.5 (R-O4H-3), `Psi_long` SG-ALL (E20), E23 open. No claim removed by an earlier audit reappears (no `(MI)`/`(D1)` constants, no `Psi_U` route, no general `10`-mer clause, no `M = O(1)`, no one-defect rigidity). |
| 5 | Scope: O4 and E22 OPEN, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/sorry/admit, no merged statement contradicted | **PASS**. Both stays OPEN in the tree line, the E22 entry and the note; milestone 2 is not claimed; exactly `eps = 1/20`; grep finds no `axiom`, `sorry` or `admit` in the note or verifier; the note agrees with the repaired R-O4SL/R-O4H/R-O4NP/R-O4D forms and with E20/E23. |
| 6 | The verifier: rerun (`32011` default, `64003` with `--mutations`); total pinned; block failures fatal; exact rather than substring pins; at least 10 further mutations | **PASS with repair R-O4H2-6**. Rerun: `32011` (4.2 s), `64003` (14.1 s), `32021` with `--long` (6.8 s), about `47` MB peak; all three counts reproduce exactly. Every `check`/`eq` failure is fatal (`fail` exits non-zero). Defects: the totals are only printed, never asserted; the script reads no note text at all, so it has no text pins (nothing substring, but nothing statement-level either); its second "mutation" merely repeats the base triple counts; the printed "5 semantic mutations" counts base cases. My verifier pins its own total and requires 21 statement-level note mutations to be caught. |
| 7 | The gap-map update: O4 entry text accurate, labelled unaudited, no label upgraded | **PASS with repair R-O4H2-4** (text). The new paragraph is labelled **unaudited**, cites the note and keeps O4/E22 **OPEN** with no upgrade. Its `10`-mer-plus-pairs phrase is scoped (the same correction as the note); everything else checked (counts, pair collision, triple counts, open order-3, conditional `B > L`) is accurate. This audit appends its own paragraph and the `AUDIT-STATUS` below. |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4H2-1-R-O4H2-6 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

## 1. What I read, what I imported, what I re-derived

I read the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
the O4 and E22 entries of [m2-gap-map-506.md](m2-gap-map-506.md), the target
note and its verifier, and the merged sources it cites or that constrain it:
[x10-o4-slice-506.md](x10-o4-slice-506.md) with its
[review](x10-o4-slice-506-review.md) (R-O4SL-1--7 in force),
[x10-o4-ho-506.md](x10-o4-ho-506.md) with its
[review](x10-o4-ho-506-review.md) (R-O4H-1--9 in force),
[x10-np1-506.md](x10-np1-506.md) with its
[review](x10-o4-np1-506-review.md) (R-O4NP-1--9 in force),
[x10-o4-dec-506.md](x10-o4-dec-506.md) with its
[review](x10-o4-dec-506-review.md) (R-O4D-1--7 in force),
[x10-decoder-506.md](x10-decoder-506.md) Sections 6.2/7 with its
[audit](x10-decoder-audit-506.md),
[x10-res-506.md](x10-res-506.md) Section 7 with its
[audit](x10-res-audit-506.md) (F1-F15),
[composition3-promise-506.md](composition3-promise-506.md) Sections 1-3,
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
Theorem A1 with its audit,
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) SG-LONG and
SG-ALL with their audit,
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Section 2 with the
[reaudit](full-read-bl-anchor-reaudit-506.md), and the earlier O4 notes with
their reviews (the law3-law13 line, `upper`, `wide`, `next`), checking in
particular that nothing they removed reappears. I re-derived every new
statement of the target from the read law and the quoted imports; no
unaudited statement is used as a premise in my checking. My verifier is a
fresh implementation (integer-coded words, divisor-based primitivity,
substring rotation test, tuple-indexed pair tables, a whole-statement regex
parser); it shares no code with the target's.

## 2. The Result section, claim by claim

| Result claim | Verdict | Detail |
|---|---|---|
| Goal 1: the `L = 2000` pair with `P`, `P'`, `delta = 50`, primitive, distinct classes, in `RES \ H_R1`, equal `D_9`, `D_10`, counts, all pair counts | **PASS** (imported) | Slice Theorem 5.1 with R-O4SL in force. My verifier rebuilds the words and confirms: primitive, distinct classes, counts `(1992,4,4,0)`, `19` distinct 9-mers (`A^9` `1928`, min `4`), `21` distinct 10-mers (`A^10` `1920`, min `4`), all `31984` labelled pair counts equal at every lag, and `RES \ H_R1` membership from the recorded definitions. |
| Goal 1: `32000` pair counts | **FAIL as written; R-O4H2-1** | The exact total is `16 x 1999 = 31984`. |
| Goal 1: the triple statement as "New" | **FAIL as written; R-O4H2-2** | Slice Remark 5.1b already states `T_{100,400}(C,C,C) = 1` in `S` and `0` in `S'` (verifier `[E]` there). The full proof here is new work, the statement is not. |
| Goal 1: "no statistic of order `<= 2` separates them" | **PASS with R-O4H2-3** | True for rotation-invariant statistics, which are exactly the functions of the letter counts and the labelled pair counts at all lags; the qualifier was missing. |
| Goal 2: read-side statistics estimable in `O(nL)` | **PASS** | Fixed-`k` spectrum, fixed lag family of pair counts and fixed offset family of triple counts are each `O(L)` per read; the `k`-mer bound is Theorem A1 (audited), the pair-count exactness is dec Lemma 3.2 (audited; `2 tau_P = beta^2/L` exactly). |
| Goal 2: pair-only insufficient | **PASS** | Slice Theorem 5.1 (imported audited); the pair is in `RES \ H_R1` at `L = 2000`. |
| Goal 2: `10`-mer plus fixed lag pairs insufficient | **PASS with R-O4H2-4** | ho Theorem 2.5 gives such a collision with `S in NP1-home` (used in Theorem 2.7); it does not live on `RES \ H_R1`. On `RES \ H_R1` the claim follows from the pair collision. The bullet now says both. |
| Goal 2: order-3 separates the displayed pair | **PASS** | Exact: `1` vs `0`, independently recomputed. |
| Goal 2: fixed-order whole piece open | **PASS** | No proof is claimed; the separating-family problem is open in the slice note Section 7 item 1. |
| Goal 3: `B > L` conditional | **PASS with R-O4H2-5** | Clearly conditional, no proof claimed; the decomposition matches E22 and slice Section 7 item 4. Only the typography was wrong. |
| Goal 4: O4/E22/state | **PASS** | O4 and E22 stay OPEN, milestone 2 not complete, `(Info-Upper)` a conjecture. |

## 3. The Ledger, row by row

| Ledger row | Verdict | Detail |
|---|---|---|
| Question | PASS | The four sub-questions are exactly the packet's, at `eps = 1/20`, O4/E22, `B = L`. |
| Result | PASS with R-O4H2-1--R-O4H2-4 | It summarizes the actual content after the repairs: the count, the novelty, the invariance qualifier and the `NP1-home` scope of the 10-mer-plus-pairs case. |
| Epistemic class | PASS | "Analytical research note ... computed-exact finite verification as evidence; not Lean-checked; unaudited" is accurate at the target commit; the repairs do not change the class. |
| Assumptions | PASS | Exactly `eps = 1/20`; the #506 scope lock; the slice; `L >= 2000` for the pair; `u >= 3`; Definition P/V; the Section 1 imports at their audited scopes with the reviews' repairs in force; no removed claim reintroduced. |
| Evidence | PASS with R-O4H2-6 | Sections 2-3 are the proofs; the companion verifier's computed blocks are exact but it pins no note text and does not assert its own totals; exact statement pinning is supplied by the audit verifier. |
| Failed approaches | PASS | The four recorded refutations are real and none is used as a closure. |
| Recommended next packet | PASS | It names the right next steps (fixed-order separation of the piece, the `E <= 1` intersection, O5). |
| Branch and commit | PASS | The branch is correct and its base `origin/optimal-noisy` (`1a11698e`) is the merge base of the target. |

## 4. The mathematical audit

### 4.1 The order-3 separation theorem (item 1)

**Statement.** At `L = 2000`, `S` has `C` at `P = {0,100,400,600}` and `G` at
`P + 50`, `S'` has `C` at `P' = {0,200,500,600}` and `G` at `P' + 50`. Then
`T_{100,400}(C,C,C; S) = 1` and `T_{100,400}(C,C,C; S') = 0`, where
`T_{d1,d2}(a,b,c; X) = #{i in Z_L : X_i = a, X_{i+d1} = b, X_{i+d2} = c}`.

**Proof, line by line.** In `S` the `C`-positions are exactly `P` (the `G`-set
`P + 50` is disjoint from `P`). Only `i in P` can contribute. At `i = 0`:
`S_0 = C`, `S_100 = C`, `S_400 = C`, so it contributes. At `i = 100`:
`S_100 = C` but `S_200 = A` (and `200` is neither in `P` nor in `P + 50`);
`i = 400`: `S_500 = A`; `i = 600`: `S_700 = A`. Hence exactly `1`.
In `S'` the `C`-positions are exactly `P'`. `i = 0`: `S'_100 = A`; `i = 200`:
`S'_300 = A`; `i = 500`: `S'_600 = C` but `S'_900 = A`; `i = 600`:
`S'_700 = A`. Hence exactly `0`. Every step is correct (all indices mod
`2000`; `900` is not in `P'`). My verifier recomputes the contributing starts
(`[0]` for `S`, `[]` for `S'`), the `C`-position sets, and the `L = 1000`
analogue, and all `31984` pair equalities.

**Parameters.** Offsets `(100,400)`, pattern `(C,C,C)`, `L = 2000`, `delta =
50`, `P = {0,100,400,600}`, `P' = {0,200,500,600}`. All are correct.

**Repairs.** R-O4H2-1 (`32000 -> 31984` in Goal 1), R-O4H2-2 (the "New"
label), R-O4H2-3 (rotation-invariance).

### 4.2 The exact read-side classification (item 2)

Theorem 3.1 is explicitly a partial classification on `RES \ H_R1` at
`L = 2000`:

1. *pair-only insufficient*: valid. If a predicate depends only on the
   statistics that agree on `S` and `S'`, it gives them the same verdict; accepting
   `S` (completeness at `S`) then accepts `S'`, which is not a rotation of `S`
   and violates (P-sound). The same convention as the audited ho Theorem 2.7
   (R-O4H-4 in force).
2. *order-3 separates this pair*: exact, Section 4.1.
3. *fixed order, whole piece, open*: a negative statement, correctly left
   open.

The `10`-mer-plus-pairs case in the Result is not part of Theorem 3.1 and is
not on `RES \ H_R1`: ho Theorem 2.5's collision is on `NP1-home` (the note's
Theorem 2.7 uses `S in NP1-home`; `p | L`, `2p <= L`, `p <= H_max` hold for
`L = p^3`). R-O4H2-4 scopes it. No other case is overclaimed: "separate"
is used truth-side (exact counts), and the note does not claim a noisy
statistical test.

### 4.3 The `B > L` statement (item 3)

It is explicitly labelled "conditional on goals 1 and 2" and "stated, not
proved", and it says "No `B > L` proof is claimed". The three listed needs are
the recorded ones: slice half O5/E23 **OPEN**, guard half `Psi_long` E20
**PROVED-AUDITED** (SG-ALL at `2^200`), and a sound tag-level certificate on
the full remainder (not proved; the `RES \ H_R1` separating family is open).
This agrees with the E22 entry and with slice Section 7 item 4. The only defect
was typographical (`|S| > L\)` with a dangling backslash and an unclosed code
span), repaired by R-O4H2-5.

### 4.4 Imports (item 4)

All imports are named merged statements with their independent reviews, and
after R-O4H2-4 each is used at its audited scope:

* `(I-PV)`, `(I-SPEC)`: composition3 Sections 1-3 (Definition P/V, `N*`,
  `C_506(L) = H_10(L)` at `h = L`; the latter is immediate at `h = L`).
* `(I-FE)`: Theorem A1 (`n = 14000 L(t + ln L)`, `O(nL)`), audit PASS.
* `(I-DEF)`, `(I-PIECE)`: anchor definitions (reaudit) and the x10-decoder
  Section 6.2 Boolean identity (audit PASS with repairs; the identity is
  verified exactly there).
* `(I-RES-SPLIT)`: x10-res Section 7, audit PASS with F1-F15 (F10/F12 in
  force).
* `(I-SLICE-COLL)`: slice Theorem 5.1, R-O4SL-1--7 in force.
* `(I-HO-RIG)`: ho Theorem 2.5, R-O4H-3 in force, now scoped to `NP1-home`.
* `(I-GUARD-S)`: guard-long SG-LONG/SG-ALL, audit PASS with repairs.
* `(I-O5)`: E23 is OPEN, quoted as open, not used as a premise.

No statement removed by an earlier audit reappears. I checked the law3-law13
line (no `(MI)`/`(D1)` constants), `upper`, `wide`, `next` (no `M = O(1)`),
`slice` (no general `(P-sound)`), `np1` (no certified tag 23) and `ho` (no
unconditional one-defect rigidity, no general `10`-mer classification).

### 4.5 Scope (item 5)

O4 and E22 are **OPEN** in the tree line, the E22 entry and the
note; milestone 2 is not complete; exactly `eps = 1/20`; `grep` finds no
`axiom`, `sorry` or `admit` in the note or the verifier; `(Info-Upper)` stays a
conjecture. The note contradicts no merged statement: it agrees with
R-O4SL (pair collision, `E <= 1` intersection open), R-O4H (Theorem 2.5
repaired, tag 24 not certified), R-O4NP (`RIG` refuted, tag 23 unaudited),
R-O4D (Lemma 3.2), E20 (`Psi_long`) and E23 (open).

### 4.6 The verifier (item 6)

Rerun here: `32011` exact checks default (4.2 s), `64003` with `--mutations`
(14.1 s), `32021` with `--long` (6.8 s), about `47` MB peak, all under a
`1.5` GB address-space limit. All three counts reproduce exactly, so the
note's numbers are right. Every block failure is fatal: `check`/`eq` call
`fail`, which prints and `sys.exit(1)`; `OK` is printed last.

Defects (recorded, not hidden; R-O4H2-6):

* the totals are only printed, not asserted (`PINNED_TOTAL`-style regression
  pins are absent; the precedent R-O4SL-7/R-O4L13-7 asked for them);
* the script never reads the note, so it has no text pins at all: nothing is
  substring, but nothing statement-level is pinned either; any statement
  mutation of the note survives it;
* the second counted "mutation" repeats the base triple counts, and the third
  asserts *no* separation (a base case), so the printed "5 semantic
  mutations" is not five caught mutations;
* `[G]` and `[long]` are evidence-only and assert no classification.

My verifier supplies what the companion lacks: it pins its own total
(`32088`), parses `27` whole statements of the note exactly, requires `21`
statement-level mutations of the note to be caught, and includes semantic
mutation controls of the computation.

### 4.7 The gap map (item 7)

The O4 tree line is unchanged (`[OPEN] (E22)`) and the new paragraph is
labelled **unaudited**; it upgrades no label. Its `32011/64003/32021`
counts, `RES \ H_R1` collision description and triple counts are accurate.
Its `10`-mer-plus-pairs phrase needed the same scope correction as the note
(R-O4H2-4). This audit replaces the "Not yet performed" placeholder with its
own paragraph and the `AUDIT-STATUS` quote; O4 and E22 stay **OPEN**.

## 5. Repairs applied

* **R-O4H2-1.** Goal 1: "all `32000` pair counts" -> "all `31984` pair
  counts" (the verifier checks `16 x 1999`). Dated repair note in the note.
* **R-O4H2-2.** Goal 1: the triple statement is not new; it is slice Remark
  5.1b. Reworded to "Re-proved here ...", with a dated repair note.
* **R-O4H2-3.** `order <= 2` -> rotation-invariant `order <= 2` (Goal 1,
  Theorem 2.3's consequence, Section 2.3, the Ledger), with a dated repair
  note: only rotation-invariant statistics are accessible in the read model.
* **R-O4H2-4.** The `10`-mer-plus-pairs insufficiency is scoped to
  `NP1-home` (ho Theorem 2.5 is used with `S in NP1-home`) and, separately, to
  `RES \ H_R1` as a special case of the pair collision; same in the import
  table, Section 3.1, Section 5.2, the Ledger and the gap-map paragraph.
* **R-O4H2-5.** Guard-half typography: `|S| > L\)` -> `|S| > L` (and the
  missing closing backtick), with a dated repair note; no content change.
* **R-O4H2-6.** The Section 7 mutation description is aligned with the
  companion verifier (two moved-marker mutations caught, one base-case
  non-separation, one vacuous counted item); the verifier's missing total
  assertion and missing text pins are recorded. The companion verifier itself
  is unchanged. The audit verifier pins its own total and does exact
  statement parsing.

The two remaining Result/ledger statements about O4 and E22 were already
correct and stay **OPEN**.

## 6. Limits of this audit

I did not Lean-check anything (the note is not Lean-checked). The probabilistic
statements are checked as proofs plus exact finite instances; the general
statements rest on the audited imports at their scopes. The collision
membership in `RES \ H_R1` is exact at `L = 2000` under the recorded
definitions and the documented readings of `REFL`/`C2odd`/`C3neq` (F11); a
change of those readings would change that part. The statement pins parse the
note's text and are tested by mutation; they are not a proof of the note. The
triple separation is truth-side: no noisy statistical test is proved. O4 and
E22 remain **OPEN**, and no lower bound or milestone completion is claimed.
My verifier's figures: `32088` exact checks, about `5` s, about `47` MB, all
under the `1.5` GB limit.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4H2-1-R-O4H2-6; the note merges as an audited partial note with corrected statements, and O4 stays **OPEN**.

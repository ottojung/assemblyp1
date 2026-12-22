# Independent audit of the O5 order-4 `Q`-bound packet: the exact certificate, the sign obstruction, and the ceiling it does not prove (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **independent audit; PASS with repairs R-O5O4-1--R-O5O4-5 (applied on
this audit branch); the universal O5 statement stays OPEN and O5 stays OPEN.**
No leaf is upgraded, no milestone is completed, no general lower bound is
claimed, and the packet's note is not Lean-checked.

Session 50, audit packet `o5order4audit`, 2026-12-22, branch
`research/506-s50-o5order4audit-20261222`, based on the packet branch
`research/506-s50-o5order4-20261222` (tip `7048d2e0`, checked with
`git ls-remote`) and on `origin/optimal-noisy` for every imported note; the
merge of `origin/optimal-noisy` (`1358a5da`) was already contained in the
packet branch. Exactly `eps = 1/20`; no other noise rate is considered; the
goal is unchanged.

Audited note: [x10-o5-order4-506.md](x10-o5-order4-506.md).
Audited verifier: [verify_506_x10_o5_order4.py](verify_506_x10_o5_order4.py).
Audit verifier: [verify_506_x10_o5_order4_audit.py](verify_506_x10_o5_order4_audit.py)
(my own code, standard library only, no repository module imported, no code
shared with any other verifier).

The record this audit builds on, read first on `origin/optimal-noisy` and used
only in its repaired form: [x10-o5-order3c-506.md](x10-o5-order3c-506.md) with
[x10-o5-order3c-506-review.md](x10-o5-order3c-506-review.md)
(R-O5O3C-1--R-O5O3C-4), [x10-o5-order3b-506.md](x10-o5-order3b-506.md) with
[x10-o5-order3b-506-review.md](x10-o5-order3b-506-review.md)
(R-O5O3B-1--R-O5O3B-6), [x10-o5-order3-506.md](x10-o5-order3-506.md) with
[x10-o5-order3-506-review.md](x10-o5-order3-506-review.md)
(R-O5O3-1--R-O5O3-6), [x10-o5-jointlaw-506.md](x10-o5-jointlaw-506.md) with
[x10-o5-jointlaw-506-review.md](x10-o5-jointlaw-506-review.md)
(R-O5JL-1--R-O5JL-8), [x10-o5-qsearch-506.md](x10-o5-qsearch-506.md) with
[x10-o5-qsearch-506-review.md](x10-o5-qsearch-506-review.md)
(R-O5QS-1--R-O5QS-2), [x10-o5-qbound-506.md](x10-o5-qbound-506.md) with
[x10-o5-qbound-506-review.md](x10-o5-qbound-506-review.md)
(R-O5QB-1--R-O5QB-5), and the earlier O5 notes and reviews they cite (res8
with R-O5R8-1--R-O5R8-7, res14 with R-O5R14-1, fs with R-O5F-1--R-O5F-8,
mass, trace, wit, res). The repaired forms in force are respected: `s = sqrt(ln 2/(2L)) =
0.0294352505...` (R-O5R9-1), `Q` (not `S1`) as the located step (R-O5R7-2,
R-O5R8-2), the `RES'` intersection in the `RES'''` characterisation (R-O5F-2,
R-O5QB-1), `(I-RES8)` Lemma 3.1 for the far-singleton reduction (R-O5QB-4,
R-O5O3C-1), no `Tau = T_run` (R-O5R9-4), no `Psi = s` crossing claim beyond a
screen (R-O5F-5, R-O5R11-2), and the safe truncated far displays
(R-O5O3C-2).

## 0. Verdicts

| Packet item | Verdict |
|---|---|
| 1. The order-4 term: exact statement, proof, constants, independent count | **PASS with repair R-O5O4-1** (the ceiling display; Theorems 3.2 and 3.3 are correct) |
| 2. The best constant and the exact gap to `(7/30 - s)/2` at `P = 1/3` | **PASS with repair R-O5O4-1** (the gap `0.247529500357667` recomputes; the order-4 ceiling does not) |
| 3. The exact obstruction | **PASS** (`S_4 >= Quad_far = 0.000119026880715... > 0`, exact) |
| 4. Every exact computation | **PASS with repairs R-O5O4-1, R-O5O4-2** |
| 5. Imports at their audited scope in repaired form | **PASS** |
| 6. Failed approaches recorded, not used | **PASS with notes** |
| 7. Scope | **PASS** |
| 8. The verifier | **PASS with repairs R-O5O4-2, R-O5O4-3, R-O5O4-4 and a recorded limitation** |
| 9. The gap-map update | **PASS with repair R-O5O4-1**; the added `AUDIT-STATUS` changes no label |

Overall for the packet: **PASS with repairs R-O5O4-1--R-O5O4-5**.

AUDIT-STATUS: <<Independent audit `o5order4audit-20261222` (2026-12-22), [x10-o5-order4-506-review.md](x10-o5-order4-506-review.md) §0. Verdicts, verifier `verify_506_x10_o5_order4_audit.py` (my own code, standard library only, no shared code, `134` exact checks, `0` failed, `OK`, about `3` s, `19` MB peak): overall **PASS with repairs** R-O5O4-1--R-O5O4-5 (applied on this audit branch); the `Q` identity, the margin identity and the order-4 certificate are independently re-derived, the far sums are independently reproduced by an own run-length hit DP (`Pair_far = 0.126308236114382`, `Triple_far = 0.006261562929628`, `Quad_far = 0.000119026880715`, `Quint_far = 0.000001061094150`), the claimed order-4 ceiling `0.349359515572` is not proved (`A_3 >= W_full` is missing from the record; the proved ceiling is `Q_lb4 <= Q <= 0.349478541742891`), the packet verifier is repaired (count `2581` -> `2585`: its cell comparison was vacuous at tolerance `1/2`, its 9-decimal rounding radius ten times too small, and its `Q_ub3` check bounded the tree value), and the universal O5 statement stays **OPEN**; O5 stays **OPEN**.>>

## 1. What is proved, and what I re-derived

I rebuilt the object from the definitions, not from the packet verifier: my own
word structure, my own **run-length DP over the literal substitution law** for
the hit marginals `f(d)` (no Aho-Corasick automaton, no imported module), my
own hard-core prefix DP validated against an exhaustive subset enumeration
with the same `>= gap` predicate and against a direct pair loop at `F1_140`,
my own rational atom spaces for the algebra, my own `atanh`-series `ln 2`
bracket and integer-`sqrt` bracket, and my own note / gap-map parsers.
The model is fixed by the audited `Z`-coordinate rotation
([x10-o5-mass-506.md](x10-o5-mass-506.md) Section 2: `Z[t] = Y[t+i0]` with truth
letter `S[p+t]`, independently substituted): a hit at origin `d` is a
`16`-window on which the read equals the truth shifted by `d`, so with
`X_u = 1[read[u] = Z[u-d]]` it is a run of `16` matches in a `31`-block, and
`f(d)` is the probability of such a run starting at a window containing the
origin. The positive-`d` convention is validated by the four audited far
products, not assumed.

* **Item 1, the order-4 term: PASS with repair R-O5O4-1.** The exact
  statements are re-derived line by line.
  * Lemma 2.1: `P_0 = p_loc - alpha` (on `O_0`, `N >= 1`) and
    `alpha = Sigma0 - K` give `Q = P - P_0 = P - p_loc + Sigma0 - K`. Correct.
  * Lemma 2.3: `Q - (P - 1/10 - s)/2 = (2Q - P + 1/10 + s)/2 = (s - Psi_0)/2`
    by `Psi_0 = P - 2Q - 1/10`. Correct for every real `s`; on `RES'''`
    (`Psi_0 <= s`, (I-RES8) Corollary 2.3) it gives `Q >= Q_box`, and
    `P > 1/3` gives `Q > (7/30 - s)/2`. This is the repaired direction of
    (I-QB) Lemma 2.2.
  * Lemma 2.4: `2K_req = 2Sigma0 + P + 1/10 + s - 2p_loc` and
    `Psi_0 = 2p_loc - P - 1/10 - 2Sigma0 + 2K`, so
    `Psi_0 - s = 2(K - K_req)`. Correct; on the far-singleton class of
    `RES'` this turns `RES''' <=> {P > 1/3, Psi_0 <= s}` into
    `RES''' <=> {P > 1/3, K <= K_req}`.
  * Theorem 3.2: `K = A_4 - E'[C(N_A-1,4)]`, so
    `Q = Q_lb4 + E'[C(N_A-1,4)] >= Q_lb4`, and `K >= A_3` gives
    `Q <= Q_ub3`; `Q_lb4 = Q_ub3 - S_4` is exact. Correct. The order-4 term
    on the `Q` lower side is exactly `-S_4`.
  * Theorem 3.3: `A_4 - A_3 = S_4`, and each far quadruple contributes
    `p_loc prod f` by (I-Z) because the `31`-windows around pairwise-far
    origins (and around `0`) are pairwise disjoint (`2 * 15 < 31`). Hence
    `S_4 >= Quad_far > 0` and `Q_lb4 <= Q_ub3 - Quad_far`. Correct, and the
    sign statement (even orders upper for `K`, hence lower for `Q`; odd
    orders `m >= 5` need an upper bound on `S_{2t'+1}`) is correct.
  * The combinatorial count is independent: `L - 61 = 339` far origins
    (`d = 31..369`, and on this range the cyclic distance is `|a-b|` because
    `max - min = 338 < L - 31`), and my own hard-core DP gives the far subset
    counts `339`, `47586`, `3580779`, `156340626`, `4009325418` for sizes
    `1..5`. The far-pair count `47586` equals the audited `FarFarSpread` class
    count of [x10-o5-order3c-506.md](x10-o5-order3c-506.md) Table 3 - an
    independent cross-check of the far-origin set.
  * **R-O5O4-1.** Corollary 3.5 (and Section 4, the ledger and the gap map)
    claimed the ceiling `Q_lb4 <= 0.349359515572`, using
    `Q_ub3 <= P - p_loc + Sigma0 - W_full`. That step is `A_3 >= W_full`,
    which is **not** in the record: the tree certificate gives `K >= W_full`
    and `K = A_3 + E'[C(N_A-1,3)]`, which does not bound `A_3` from below;
    `A_3 >= W_full` is not a general identity either (my verifier exhibits a
    five-origin atom space with `A_3 = 2 < W_max = 3`). The display also does
    not reproduce: `Q_O3C - Quad_far` is `0.349359514862` from the recorded
displays and `0.349359514859` from the 9-decimal ones, and the
    claimed gap is `0.247410474`, not `0.247410473`. The proved ceiling is
    `Q_lb4 <= Q <= 0.349478541742891`. Table 2's row `Q_ub3` was the
    order-3 tree bound, not `Q_ub3 = P - p_loc + Sigma0 - A_3`; it is renamed
    `Q_O3C`.
* **Item 2, the best constant and the exact gap: PASS with repair
  R-O5O4-1.** The order-4 term gives **no** evaluated `Q` upper constant (its
  sign is wrong for that); the best evaluated `Q` upper bound remains the
  order-3 tree value `0.349478541742891` ((I-O3C) Theorem 4.3). With my own
  brackets `s(400)` in `(0.029435250, 0.029435251)` and
  `(7/30 - s)/2 = 0.101949041385223...`, the gap recomputes as
  `0.349478541742891 - (7/30 - s)/2 = 0.247529500357667...` (both ends of my
  gap bracket round to the displayed 15 decimals). The order-4 lower bound's
  ceiling is the same number; the claimed `0.349359515572` / `0.247410473`
  is unproved (R-O5O4-1).
* **Item 3, the exact obstruction: PASS.** `A_4 - A_3 = S_4 >= Quad_far`
  with the exact `Quad_far` =
  `426892721375069337939169220757344312065675409696707566417690052667360771333708726063568096749925046596471927512114326427401330334998871509`
  `/ 3586523639107348852776908614667171923948374787324309929984000000000000000000000000000000000000000000000000000000000000000000000000000000000000`
  `= 0.000119026880715421...`, reproduced by my run-length hit DP and hard-core
  DP. `Quint_far = 0.000001061094150...` is reproduced too. The obstruction
  is exact and positive, and the conclusion (no order-4 `Q` upper bound) is
  correct.
* **Item 4, every exact computation: PASS with repairs R-O5O4-1, R-O5O4-2.**
  The packet verifier reruns green (after this audit's repairs:
  `2585 checks, 0 failed`, `OK`, under one second, `34` MB peak); before the
  repairs it was `2581 checks`. My independent recomputation: `f(0) = p_loc`
  exactly, `sum_{d != 0} f(d) = 1.055170552574...` against the audited
  `1.055170553`, and `Pair_far = 0.126308236114382...`,
  `Triple_far = 0.006261562929628...`,
  `Quad_far = 0.000119026880715...`, `Quint_far = 0.000001061094150...`
  with `Pair > Triple > Quad > Quint > 0`. Every value of the note is
  reproduced; the only wrong value was the ceiling display (R-O5O4-1).
  **R-O5O4-2**: see item 8.
* **Item 5, imports: PASS.** Every row of Section 1 is cited at an audited
  scope and in repaired form, and I checked each cited statement exists in its
  source at the cited number: (I-RES8) Theorem 2.1, Corollaries 2.2 and 2.3,
  Lemma 3.1 and Theorem 3.2 of [x10-o5-res8-506.md](x10-o5-res8-506.md);
  (I-RES14) Theorems 2.1 and 2.2; (I-FS) Lemmas 2.1 and 2.2; (I-QB) Lemmas
  2.2 and 2.3 and Proposition 2.4; (I-QS) the `Y105`/`Y110`/`Y120` rows;
  (I-JL) Lemma 2.1, Theorems 2.2 and 3.1, Corollary 3.2 and the three far
  displays; (I-O3) Lemmas 2.2 and Theorem 2.3; (I-O3B) Theorem 2.1, Theorem
  3.1, Proposition 3.2 and Lemma 4.1; (I-O3C) Theorems 4.3 and 3.3. No claim
  removed by an earlier audit is reintroduced: `RES'''` carries the `RES'`
  intersection, `Q` (not `S1`) is the located step, `T_exact = 0` and
  `Psi = Psi_0` are attributed to Lemma 3.1 (R-O5QB-4, R-O5O3C-1), there is
  no `Tau = T_run` claim (only the explicit negation), and the far2 `Q`-window
  direction is not used as a consequence of the box.
* **Item 6, failed approaches: PASS with notes.** Section 6 records the
  even-order `Q` upper certificate (impossible by sign), the tree/union
  family, the three-term certificate, the near-near input, the no-hit route,
  the recorded box and the `Q` frontier search; none is used as a proof line.
  Two displays are nearest roundings, not safe floors: `0.004772078`
  (`0.004772077715...`) and the `S_3` window ends `0.006261563` /
  `0.068582397`; they are recorded values, not bounds used in a proof, so
  this is a note, not a repair (cf. R-O5O3C-2).
* **Item 7, scope: PASS.** The note works at exactly `eps = 1/20`, says O5
  stays **OPEN** and that no milestone is completed, claims no general lower
  bound, and contains no `axiom`, `sorry` or `admit` (it touches no Lean
  file). `O5` and `ENTRY E23` are not upgraded; the goal
  (`N_A <= C N*` uniformly in `B >= L`, `0 < delta <= 1/8`, `O(nL)` time) is
  unchanged.
* **Item 8, the verifier: PASS with repairs R-O5O4-2, R-O5O4-3, R-O5O4-4.**
  * *Counts pinned.* `EXPECTED_CHECKS = 2585` after the repairs (`2581`
    before), and `main` returns `1` on a mismatch.
  * *Every block failure fatal.* `check` appends to `FAILS` and `main`
    returns `1` when it is nonempty; an `AssertionError` from `pin_note`
    propagates and exits nonzero.
  * *Non-vacuous.* `[A]` runs on real rational atom spaces, `[F]` on the real
    hit marginals with a toy brute force, `[G]` on the real constants.
  * *Exact parsing: repaired.* `dec_ok` converted the cell to `Fraction`
    **before** reading its precision from `str(...)`; for a reduced fraction
    that string is `p/q` with no decimal point, so `digits = 0`, tolerance
    `1/2`, and the nearest-cell check accepted every mutation (the
    one-sided checks were ten ulps loose). It now reads the precision from
    the original cell string and uses one ulp for the one-sided directions.
    `ROUND10` was `5/10^11` for 9-decimal displays (ten times too small); it
    is `5/10^10`. Every conclusion still holds with the honest radii, but two
    coarse checks had to be relaxed to what the 9-decimal imports certify:
    `K - K_req > 0.009230978` (exact margin `0.009230988...`) and
    `gap > 0.2475294` (exact gap `0.247529500...`).
  * *`[G]` label: repaired.* The check labelled "`Q_ub3` display inside its
    bracket" bounded `P + Sigma0 - p_loc - W_full`, not
    `Q_ub3 = P - p_loc + Sigma0 - A_3`; it is relabelled as the order-3 tree
    bound, and the unproved ceiling check is replaced by the proved one.
  * *Pins strengthened.* The statement pins now cover the repaired ceiling,
    the `Q` chain directions, the `A_m` sign, `0.093666`, the exact-noise
    sentence, and negative pins for `CLOSED` and a claimed completion;
    sixteen mutations are required to be caught.
  * *Recorded limitation.* The statement pins are still substring pins. In a
    black-box campaign of fifteen further single-occurrence mutations of the
    note (including statement-level ones) run against the repaired verifier,
    five are caught and eight survive (two sources differ from the internal
    list) because a phrase that occurs several times is pinned only once
    (e.g. `Q_lb4 <= Q <= Q_ub3` occurs three times, `K <= A_m` three times).
    My audit verifier pins occurrence counts instead, and all eighteen of its
    mutations are rejected.
* **Item 9, the gap-map update: PASS with repair R-O5O4-1.** The paragraph is
  labelled "(2026-12-22, O5 order-4 `Q`-bound packet; unaudited)", upgrades
  no label (`O5` and `ENTRY E23` stay `OPEN`), and its decimals are the
  note's displays, reparsed as a whole ordered decimal list by my verifier.
  Its only wrong value was the ceiling `0.349359515572` / gap `0.247410473`,
  repaired with the note (R-O5O4-1). I add the `AUDIT-STATUS` above and
  change no label.

## 2. Repairs

All repairs are applied on this audit branch; the note carries dated repair
notes.

* **R-O5O4-1** (Result (a) Corollary 3.5, Table 2, Section 4, Section 7,
  ledger, gap map). The ceiling `Q_lb4 <= 0.349359515572` and the gap
  `0.247410473` used `Q_ub3 <= P - p_loc + Sigma0 - W_full`, i.e.
  `A_3 >= W_full`, which the record does not prove (the tree certificate gives
  `K >= W_full`; `K = A_3 + E'[C(N_A-1,3)]`), and the display does not
  reproduce from the record's displayed values (`Q_O3C - Quad_far =
  0.349359514862`, 9-decimal `0.349359514859`, its own gap `0.247410474`). The proved ceiling
  is `Q_lb4 <= Q <= 0.349478541742891`. Table 2's row `Q_ub3` is renamed
  `Q_O3C`: it is the order-3 tree bound `P - p_loc + Sigma0 - W_full`, not
  `Q_ub3 = P - p_loc + Sigma0 - A_3`.
* **R-O5O4-2** (packet verifier). `dec_ok` now reads the precision from the
  original cell string (the old code read it from `str(Fraction)`, which has
  no decimal point for a reduced fraction, so the nearest tolerance was
  `1/2`); the one-sided tolerance is one ulp; `ROUND10 = 5/10^10` for
  9-decimal displays. The two coarse `[G]` thresholds are relaxed to what the
  9-decimal imports certify.
* **R-O5O4-3** (packet verifier `[G]`). The check formerly labelled
  "`Q_ub3` display inside its bracket" is relabelled as the order-3 tree
  bound, and the unproved ceiling checks are replaced by the proved ceiling
  and a check that the claimed value is not a rounding of any recorded value.
* **R-O5O4-4** (packet verifier `[P]`). Statement pins strengthened (repaired
  ceiling and gap, `Q` chain directions, `A_m` sign, `0.093666`, the
  exact-noise sentence, negative pins for `CLOSED` and a claimed completion);
  the downward table mutation, the `W_full` cell and five statement mutations
  are required to be caught. Count `2581 -> 2585`.
* **R-O5O4-5** (Section 4). "The tightest above-gate far-singleton `RES'` word
  of the record" is narrowed to "at `L = 400`": `B_139` (`L = 500`) has the
  larger `K_req/K` at the `S_HI` bracket and `Y105` the smaller `Q`-to-gate
  deficit, as R-O5O3-3 already recorded for the same phrase.

## 3. Failed approaches of this audit

My first hit-marginal DP used the wrong sign in the window comparison
(`Z[v+d]` instead of `Z[v-d]`) and a `v in [0,15]` run-end condition; the
audited far products exposed it immediately (`Pair_far` off at the first
digit), and the convention was fixed by matching `f(0) = p_loc`, the audited
sum and all four far products. My first `ln 2` bracket used an alternating
sign in the `atanh` series (all terms are positive), which put `s(400)` at
`0.0283`; it was caught by the `s^2` bracket check. My first attempt to show
`f(d) = f(L-d)` failed (the anchor windows are not reflection symmetric) and
the false symmetry check was removed, not assumed. None of these was used as
a value.

## 4. Evidence

* `python3 docs/research/verify_506_x10_o5_order4.py`:
  `2585 checks, 0 failed`, `OK`, under one second, `34` MB peak (after the
  repairs; `2581` before).
* `python3 docs/research/verify_506_x10_o5_order4_audit.py`:
  `134 checks, 0 failed`, `OK`, about `3` s, `19` MB peak (standard library
  only, no shared code).
* `python3 docs/research/verify_506_m2_gap_map.py`: `OK`.
* `python3 scripts/check-research-docs.py`: passed.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O5 at the gate: what exactly does the order-4 term add to the `Q`
  lower bound, with exact constants; what is the best constant it gives and
  the exact gap to `(7/30 - s)/2` at `P = 1/3`; is the claimed obstruction
  exact; and are the imports, failed approaches, scope, verifier and gap map
  sound?
- **Result.** Yes, with repairs R-O5O4-1--R-O5O4-5. The `Q` identity, the
  margin identity, the order-4 certificate (`Q = Q_lb4 + E'[C(N_A-1,4)]` with
  `Q_lb4 = Q_ub3 - S_4` and `Q_lb4 <= Q <= Q_ub3`) and the sign obstruction
  (`A_4 - A_3 = S_4 >= Quad_far > 0`) are correct and independently
  re-derived. The far sums are independently reproduced with my own
  run-length hit DP: `Pair_far = 0.126308236114382`,
  `Triple_far = 0.006261562929628`,
  `Quad_far = 0.000119026880715`, `Quint_far = 0.000001061094150`. The best
  evaluated `Q` upper bound is `0.349478541742891` with exact gap
  `0.247529500357667` to the gate `(7/30 - s)/2 = 0.101949041385...`. The
  claimed order-4 ceiling `0.349359515572` (gap `0.247410473`) is **not
  proved**: it needs `A_3 >= W_full`, which is missing and is not a general
  identity; the proved ceiling is `Q_lb4 <= Q <= 0.349478541742891`. The
  packet verifier's cell comparison was vacuous (tolerance `1/2`) and its
  9-decimal rounding radius ten times too small; both are repaired.
- **Epistemic class.** Independent audit with an independently written exact
  verifier; no Lean, no general lower bound, no milestone completion; the
  packet note remains unaudited research prose outside the audited claims.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; Definition P/V; the Section 1 imports at their audited
  scopes and repaired forms.
- **Evidence.** `verify_506_x10_o5_order4_audit.py` (`134` checks: own
  constants and brackets, own word structure, own run-length hit DP for all
  `400` origins, own hard-core DP with a toy brute force and a direct pair
  loop, own atom-space algebra with the `A_3 >= W_full` counterexample, the
  honest-radius obstruction arithmetic, exact table and full-sentence pins
  with occurrence counts, the gap-map decimal list, and `18` rejected
  mutations).
- **Failed approaches.** Section 3; none used. The packet's Section 6 list is
  recorded, not retried.
- **Recommended next packet.** A rigorous upper bound on `S_3` (or any odd
  intersection sum) in the window `[0.006261562929..., 0.068582396570...)`,
  e.g. a fourth-order intersection upper bound from disjoint-window products
  plus a certified near-block DP - this is what the ceiling `0.349359515572`
  would need (it would give `A_3 >= W_full` if `S_3 <= S_2 - W_full`); or the
  exact value of `A_4` via `S_3`; or a counterexample where `Q` at the gate
  exceeds `(7/30 - s)/2` (none is known).
- **Branch and commit.** `research/506-s50-o5order4audit-20261222`, based on
  the packet branch `7048d2e0` and `origin/optimal-noisy` (`1358a5da`);
  signed commits per `AGENTS.md`, pushed by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5O4-1--R-O5O4-5 (applied on this audit branch); the Q identity, the margin identity, the order-4 certificate and the sign obstruction are independently re-derived, the four far sums are independently reproduced with an own run-length hit DP, the claimed order-4 ceiling 0.349359515572 is not proved (A_3 >= W_full is missing; the proved ceiling is Q_lb4 <= Q <= 0.349478541742891 at gap 0.247529500357667), the packet verifier's cell comparison and rounding radius are repaired, and the universal O5 statement stays OPEN**

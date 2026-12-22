# Independent audit of the O5 order-3 completion packet: the corrected tree certificate, the exact pair sum and the `Q` window (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **independent audit; PASS with repairs R-O5O3C-1--R-O5O3C-4 (applied on
this audit branch); the universal O5 statement stays OPEN and O5 stays OPEN.**
No leaf is upgraded, no milestone is completed, no general lower bound is
claimed, and the packet's note is not Lean-checked.

Session 50, audit packet `o5order3caudit`, 2026-12-22, branch
`research/506-s50-o5order3caudit-20261222`, based on the packet branch
`research/506-s50-o5order3c-20261222` (tip `a6852d82`), with
`origin/optimal-noisy` (`a873b406`, the packet branch's parent) merged first
(already up to date). Exactly `eps = 1/20`; no other noise rate is considered;
the goal is unchanged.

Audited note: [x10-o5-order3c-506.md](x10-o5-order3c-506.md).
Audited verifier: [verify_506_x10_o5_order3c.py](verify_506_x10_o5_order3c.py).
Audit verifier: [verify_506_x10_o5_order3c_audit.py](verify_506_x10_o5_order3c_audit.py)
(my own code, standard library only, no repository module imported, no code
shared with any other verifier).

## 0. Verdicts

| Packet item | Verdict |
|---|---|
| 1. The re-derived order-3 constant with the corrected tree certificate | **PASS** (the tree values are exact; the dependent displays carry R-O5O3C-2, R-O5O3C-3) |
| 2. The remaining gap to `Q <= (7/30 - s)/2` at `P = 1/3` | **PASS with repair R-O5O3C-3** (not closed, and the note does not claim it is) |
| 3. The next higher-order term | **PASS with repair R-O5O3C-2** |
| 4. Every exact computation | **PASS with repairs R-O5O3C-2, R-O5O3C-3** |
| 5. Imports | **PASS with repair R-O5O3C-1** |
| 6. Failed approaches recorded, not used | **PASS** |
| 7. Scope | **PASS** |
| 8. The verifier | **PASS with repair R-O5O3C-4** |
| 9. The gap-map update | **PASS with notes** (an `AUDIT-STATUS` is added; no label changed) |

Overall for the packet: **PASS with repairs R-O5O3C-1--R-O5O3C-4**.

Every claim of the note's Result is covered: (a) item 1, (b) items 1 and 4,
(c) item 2, (d) item 3, (e) item 7. Every row of its ledger is covered by the
corresponding verdict and by this review's ledger: the question (item 1), the
result (items 1-3), the epistemic class and assumptions (item 7), the evidence
(item 8), the failed approaches (item 6), the recommended next packet (kept,
not upgraded) and the branch and commit (checked: `a873b406` is the parent of
`a6852d82`).

AUDIT-STATUS: <<Independent audit `o5order3caudit` (2026-12-22), [x10-o5-order3c-506-review.md](x10-o5-order3c-506-review.md) §0. Verdicts, verifier `verify_506_x10_o5_order3c_audit.py` (my own code, standard library only, no shared code, no repository module imported, `628` exact checks, `0` failed, `OK`, about `58` s, `51` MB peak): overall **PASS with repairs** R-O5O3C-1--R-O5O3C-4 (applied on this audit branch); the complete pair set (`79401` pairs, five classes), the exact maximum spanning tree over it (`W_full = 0.006366766337923`), the repaired baseline tree (`W_tree = 0.006366676148367`), the complete pair sum (`S_2 = 0.321530983717791`) and the class sums are independently reproduced, and a second maximum-spanning-tree algorithm (Prim) confirms the maximum; the repairs are the `(I-RES8)` citation (Lemma 3.1, not Theorem 3.2, gives the far-singleton reduction), safe truncated displays for `Triple_far`/`Quad_far`/`Quint_far`, exact `K_req`-based gap displays (`S_2 - K_req` was written as the insufficient `0.068582396718` instead of `0.068582396570...`), and a half-ulp nearest-cell pin in the packet verifier; the universal far-singleton statement stays **OPEN**; O5 stays **OPEN**.>>

## 1. What is proved, and what I re-derived

I rebuilt the object from the definitions, not from the packet verifier: my own
word structure, my own exact joint law for hit origins (a run-length DP over
the literal read law, not the packet's anchor automaton), my own far chain
sums, my own Kruskal **and** Prim passes, my own rigorous `ln 2`/`sqrt`
brackets, my own note parser and my own mutation harness. The engine is
validated against audited displays before it is used: `P[O_0] = p_loc`
exactly (three closed forms), `S_sum = 1.055170553` and
`Sigma0 = 0.790838286` at nine decimals, `Pair_far = 0.126308236`,
`Triple_far = 0.006261563`, `Quad_far = 0.000119026881`,
`Quint_far = 0.000001061094151`, `NearNear = 0.004772078`,
`NearFar = 0.113648232`, `NearFarClose = 0.017251919`,
`FarFarSpread = 0.126308236`, `FarFarClose = 0.059550519`,
`T_star = 0.005069709` and `J(0,16) = 0.006250`.

The scope boundary is the same as the packet's: the exact `P` and `P_0` of
`F1_140` are imported audited displays (their CRT transfer-matrix passes are
audited in far2/qsearch/qbound), and this audit recomputes everything the
packet derives from them.

* **Item 1, the order-3 constant: PASS.** The repaired baseline tree is
  `W_tree = 0.006366676148366684` (the note's `0.006366676148367`, and the
  9-decimal safe floor `0.006366676148`), over the complete edge set the
  maximum is `W_full = 0.006366766337922809` (the note's
  `0.006366766337923`, 12-decimal cell `0.006366766338`), and
  `W_full - W_tree = 0.000000090189556125` (the note's
  `0.000000090189556`). Kruskal over the complete edge set is the true
  maximum over all spanning trees, so "no Hunter tree can give more" is
  correct; Prim on the same edge list returns the same `W_full`, so the
  maximum is not an artefact of one algorithm. The cap is
  `K = 0.262179575773479` against `K_req` in
  `[0.2529485871470254, 0.2529485871470259]`, so `K > K_req` and the cap alone
  does not exclude the route; `W_full < K_req` does.
* **Item 2, the gap to the `Q` target at `P = 1/3`: PASS with repair
  R-O5O3C-3.** The note does **not** claim closure: `Q <= 0.349478541742891`
  (a safe upper display; the exact upper value is
  `0.3494785417428908...`) against `(7/30 - s)/2 <= 0.101949042`, with the
  `Q`-scale gap `0.247529500357667`. At `P = 1/3` the requirement is
  `K_req(P = 1/3) = 0.252000907...`, i.e. `39.58...` times `W_full` (the
  note's `39.6`). What was wrong is one input: `K_req - W_full` was displayed
  as `0.246581820662077`, which is `0.252948587 - W_full` from the
  9-decimal `K_req` display, not `K_req - W_full`; the exact bracket is
  `[0.2465818208091026, 0.2465818208091031]`.
* **Item 3, the next higher-order term: PASS with repair R-O5O3C-2.**
  `A_4 = A_3 + S_4` and `S_4 >= Quad_far > 0`, so order 4 is an upper term
  only and `A_3 = S_2 - S_3` is unchanged; `A_5 = A_3 + (S_4 - S_5)` needs an
  upper bound on `S_5`, and every later lower certificate needs an upper
  bound on an odd sum. The exact far sums are `Quad_far =
  0.000119026880715...` and `Quint_far = 0.000001061094150...`; the note's
  displays `0.000119026881...` and `0.000001061094151...` are nearest
  roundings above the values and are not lower bounds (R-O5O3C-2).
* **Item 4, every exact computation: PASS with repairs R-O5O3C-2,
  R-O5O3C-3.** The packet verifier reruns green (`560 checks, 0 failed`,
  `OK`) both before and after the note repairs, and my own recomputation
  reproduces every computed value of the note: the five class counts
  (`1770`, `19410`, `930`, `47586`, `9705`, total `79401 = C(399,2)`, no
  duplicate pair), the five class sums (`0.004772077715...`,
  `0.113648232167...`, `0.017251918822...`, `0.126308236114...`,
  `0.059550518898...`), `S_2 = 0.3215309837177911`, both trees, and the
  `K`/`K_req` displays. The product identities of classes 2, 4 and the new
  class 5 are checked directly on samples: class 5 is
  `P[O_0 O_a O_b] = p_loc P[O_a O_b]`, exactly as claimed (the read windows of
  `O_0` and of `O_a O_b` are disjoint when both origins are far).
* **Item 5, imports: PASS with repair R-O5O3C-1.** Every row is cited at an
  audited scope and in repaired form, and no claim removed by an earlier
  audit is reintroduced: the `RES'''` characterisation carries the `RES'`
  intersection, `Q` (not `S1`) is the located step, `s` is the R-O5R9-1
  value, and there is no `Tau = T_run` and no `Psi = s` crossing claim. The
  one defect: the `(I-RES8)` row attributes `T_exact = 0` and `Psi = Psi_0` to
  Theorem 3.2; they are Lemma 3.1's far-singleton conclusion (Theorem 3.2
  uses it) - the same citation repair as R-O5QB-4 in the qbound note
  (R-O5O3C-1).
* **Item 6, failed approaches: PASS.** Section 6 records the tree/union
  family (capped at `K`, exactly exhausted at `W_full`), the three-term
  certificate (no `S_3` upper bound), the near-near input (exhausted), the
  no-hit route (disjoint from `RES'''`), the recorded box (satisfiable with
  `Psi_0 < s`), the `Q` frontier search and the pair-data ceiling. None is
  used as a proof line, and the Result still says the goal is not closed.
  (Its `S_3 < 0.068582397` and `S_3 >= 0.006261563` are the nearest 9-decimal
  displays; the safe forms are `0.068582396` and `0.006261562929...`, now
  used in the repaired text.)
* **Item 7, scope: PASS.** The note works at exactly `eps = 1/20`, says O5
  stays **OPEN** repeatedly, claims no milestone completion and no general
  lower bound, and introduces no axiom, `sorry` or `admit` (it touches no
  Lean file). O5 and `ENTRY E23` are not upgraded.
* **Item 8, the verifier: PASS with repair R-O5O3C-4.** The count is pinned
  (`EXPECTED_CHECKS = 560`), every block failure is fatal (`check` appends to
  `FAILS`; `main` returns `1` when it is nonempty), table cells are parsed
  exactly (split on `|`, keyed by label, compared numerically at the printed
  precision - never by substring), the gap-map paragraph is compared as a
  whole ordered decimal list, and the run is non-vacuous (the full edge list,
  the real masses, the real trees). Sixteen further mutations of the note and
  gap map (Section 3) were run as a black box; three one-ulp table-cell
  mutations survived because the nearest-cell check accepted either
  neighbouring grid point. R-O5O3C-4 tightens it to the half-ulp nearest and
  the three are now caught. Six prose/decimal mutations survive (unpinned
  Result decimals, the import citation, one duplicated phrase); they are
  pinned by this audit's verifier instead, and are recorded, not defects of
  the exact computation blocks.
* **Item 9, the gap-map update: PASS with notes.** The paragraph is labelled
  unaudited and upgrades no label: the O5 node and `ENTRY E23` stay `OPEN`.
  Its decimals are the note's displays; one caveat: `0.006261563` as the lower
  end of the three-term window is the nearest 9-decimal display of
  `Triple_far = 0.006261562929...`, not a certified floor. I add the
  `AUDIT-STATUS` above and change no label.

## 2. Repairs

All repairs are applied on this audit branch; the note carries dated repair
notes.

* **R-O5O3C-1** (Section 1, `(I-RES8)` row). `T_exact = 0` and `Psi = Psi_0`
  are Lemma 3.1's far-singleton reduction; Theorem 3.2 is the `RES'''`
  characterisation that uses it (R-O5QB-4 in the qbound note). The row now
  cites both.
* **R-O5O3C-2** (Result (d), Proposition 4.4, Section 6, ledger). One-sided
  displays that were nearest roundings above the exact value are replaced by
  truncated safe displays: `Triple_far` `0.006261562930...` ->
  `0.006261562929...`, `Quad_far` `0.000119026881...` ->
  `0.000119026880...`, `Quint_far` `0.000001061094151...` ->
  `0.000001061094150...`, and the 9-decimal window ends `0.006261563` /
  `0.068582397` -> `0.006261562` / `0.068582396`.
* **R-O5O3C-3** (Result (c), Theorem 4.3, Proposition 4.4, Section 6). The
  values `K_req - W_full = 0.246581820662077` and `S_2 - K_req =
  0.068582396718` were computed from the 9-decimal display `K_req =
  0.252948587`. The exact brackets are
  `K_req - W_full in [0.2465818208091026, 0.2465818208091031]` and
  `S_2 - K_req in [0.0685823965707652, 0.0685823965707657]`; they are now
  displayed as `0.246581820809...` and `0.068582396570...`. The second is the
  sufficient upper bound on `S_3`, so the old `...718` was on the unsafe side;
  the 9-decimal values `0.246581821` and `0.068582397` are unchanged.
* **R-O5O3C-4** (packet verifier, `dec_ok`). The nearest-cell check accepted
  either neighbouring grid point of the exact value; it now requires the
  half-ulp nearest. The verifier reruns green (`560 checks, 0 failed`, `OK`)
  and the three one-ulp mutations are caught.

## 3. The verifier: mutations

Black-box runs of `verify_506_x10_o5_order3c.py` on a sandboxed copy of the
note and gap map (each run the full verifier; `CAUGHT` = nonzero exit).
`N01`-`N11`, `N12b`, `N13`-`N16` are sixteen real mutations, including
statement-level ones; `N12` was discarded because it hit an earlier
paragraph, and `N12b` is its targeted form.

| id | mutation | before R-O5O3C-4 | after R-O5O3C-4 |
|---|---|---|---|
| N01 | `Triple_far` cell `0.006261563 -> 0.006261562` | survived | **caught** |
| N02 | `T_star` cell `0.005069709 -> 0.005069708` | caught | - |
| N03 | `NearFarSpread` cell `...232 -> ...233` | survived | **caught** |
| N04 | `S_2` pair count `79401 -> 79400` | caught | - |
| N05 | `W_tree` cell `...148 -> ...147` | caught | - |
| N06 | `FarFarSpread` cell `...236 -> ...237` | survived | **caught** |
| N07 | Result `W_full = ...923 -> ...922` | survived | survived |
| N08 | `Quad_far = ...880 -> ...881` | survived | survived |
| N09 | class 1-4 provenance `imported audited -> proved here` | caught | - |
| N10 | import row `Lemma 3.1 -> Theorem 3.2` (reverting R-O5O3C-1) | survived | survived |
| N11 | gap-map `Triple_far` token `0.006261563 -> 0.006261562` | caught | - |
| N12b | gap-map order-3c `K = 0.262179576 -> ...577` | caught | - |
| N13 | `The universal O5 statement stays **OPEN** -> is **CLOSED**` | caught | - |
| N14 | `No general lower bound is claimed -> A general ...` | survived | survived |
| N15 | Result `K_req - W_full = 0.246581820809... -> ...808...` | survived | survived |
| N16 | Proposition window end `0.068582396570... -> 0.068582396718` | survived | survived |

The survivors are outside the packet verifier's pinning scope (Result
decimals, the import row, a phrase that occurs twice); this audit's verifier
pins N07, N08, N10, N15 and N16 (N14 is a duplicated phrase and is not a
meaningful single mutation).

## 4. Failed approaches of this audit

None is retried. My first `Prim` draft consumed one loop iteration on the
start vertex and missed an edge (caught against Kruskal on random graphs); my
first Y105 margin estimate was hand-rounded and wrongly suggested a repair
(the exact margin is `0.00409318820319...`, so the note's display is a safe
floor and was reverted); two long mutation batches were killed from outside
on this shared host, so the campaign was run in short foreground batches with
durable logging.

## 5. Evidence

* `python3 docs/research/verify_506_x10_o5_order3c.py`:
  `560 checks, 0 failed`, `OK`, about `86`-`118` s, `59`-`60` MB peak (before
  and after the note repairs and after R-O5O3C-4).
* `python3 docs/research/verify_506_x10_o5_order3c_audit.py`:
  `628 checks, 0 failed`, `OK`, about `58` s, `51` MB peak (standard library
  only, no shared code).
* `python3 docs/research/verify_506_m2_gap_map.py`: `OK`.
* `python3 scripts/check-research-docs.py`: passed.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O5 at the gate: is the completed order-3 input correct - the corrected
  tree certificate, the exact pair sum, the `Q` window, the next higher-order
  term - and are its exact values, imports, failed approaches, scope,
  verifier and gap-map update sound?
- **Result.** Yes, with repairs R-O5O3C-1--R-O5O3C-4. The complete pair set,
  `W_full = 0.006366766337923`, `W_tree = 0.006366676148367`,
  `S_2 = 0.321530983717791` and every class sum are independently reproduced
  (and the maximum is confirmed by a second MST algorithm). The goal is not
  closed: the `Q`-scale gap is `0.247529500357667` against
  `(7/30 - s)/2 = 0.101949041385...`; the tree family is exactly exhausted and
  the three-term certificate still lacks an `S_3` upper bound. The repairs are
  one import citation, three unsafe nearest-rounded lower displays, two
  `K_req`-derived gap displays, and one verifier pin tightened to the half-ulp
  nearest.
- **Epistemic class.** Independent audit with an independently written exact
  verifier; no Lean, no general lower bound, no milestone completion; the
  packet note remains research prose outside the audited claims.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; Definition P/V; the Section 1 imports at their audited
  scopes and repaired forms.
- **Evidence.** `verify_506_x10_o5_order3c_audit.py` (`628` checks: own
  constants, own exact joint law validated against `p_loc`, `S_sum` and
  `Sigma0`, the far chain sums with a direct double loop, the full `79401`-edge
  set with class counts and sums, Kruskal and Prim, the `S_2` ledger, the
  `K_req`/`Q` gaps with safe-display directions, the `P = 1/3` requirement,
  the three-term window, exact table/Result/Proposition parsing and `23`
  required mutations).
- **Failed approaches.** Section 4; none used.
- **Recommended next packet.** As the packet recommends: a rigorous upper
  bound on `S_3` (or any odd intersection sum) for the three-term
  certificate; or the exact far-far joint structure for `S_3`; or a
  counterexample where `Q` at the gate exceeds `(7/30 - s)/2` (none is
  known).
- **Branch and commit.** `research/506-s50-o5order3caudit-20261222`, based on
  the packet branch `a6852d82` and `origin/optimal-noisy` (`a873b406`);
  signed commits per `AGENTS.md`, pushed by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5O3C-1--R-O5O3C-4 (applied on this audit branch); the complete pair set, the maximum spanning tree (confirmed by a second algorithm), the pair sum and every class sum are independently reproduced, the one-sided displays and the `K_req`-derived gaps are corrected, the packet verifier's nearest-cell pin is tightened, and the universal O5 statement stays OPEN**

# Independent audit of the O5 order-3 joint-law packet (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **independent audit; PASS with repairs R-O5O3-1--R-O5O3-6 (applied on
this audit branch); the universal O5 statement stays OPEN and O5 stays OPEN.**
No leaf is upgraded, no milestone is completed, no general lower bound is
claimed, and the packet's note is not Lean-checked.

Session 50, audit packet `o5order3audit`, 2026-12-22, branch
`research/506-s50-o5order3audit-20261222`, based on the audited packet branch
`research/506-s50-o5order3-20261222` (tip `47c072f9`, which is
`origin/optimal-noisy` at `295d2249` merged with the packet commit `b5916955`),
and on `origin/optimal-noisy` for every imported note. Exactly `eps = 1/20`;
no other noise rate is considered; the goal is unchanged.

Audited note: [x10-o5-order3-506.md](x10-o5-order3-506.md).
Audited verifier: [verify_506_x10_o5_order3.py](verify_506_x10_o5_order3.py).
Audit verifier: [verify_506_x10_o5_order3_audit.py](verify_506_x10_o5_order3_audit.py)
(my own code, standard library only, no repository module imported).

## 0. Verdicts

| Item | Verdict |
|---|---|
| 1. The order-3 joint-law input | **PASS** |
| 2. `Q <= (7/30 - s)/2` at `P = 1/3` or only a strict improvement | **PASS** (only the strict improvement is claimed) |
| 3. Every exact computation | **PASS with repair R-O5O3-1** |
| 4. Imports | **PASS** (with the R-O5O3-2 scope narrowing) |
| 5. Failed approaches | **PASS** |
| 6. Scope | **PASS** |
| 7. The verifier | **PASS with repairs R-O5O3-5, R-O5O3-6** |
| 8. The gap-map update | **PASS with repair R-O5O3-1** |

Overall for the packet: **PASS with repairs R-O5O3-1--R-O5O3-6**.

## 1. What is proved, and what I re-derived

I rebuilt the object from the definitions, not from the packet verifier: my own
word object, my own joint diagonal-run DP over the exact read law (validated
against exhaustive enumeration of the literal read law on short `SING` words),
my own Aho-Corasick pending-mask DP (validated against a direct 1770-pair exact
sum), my own constant brackets, and my own exact far-term aggregation.

* **Item 1, the order-3 joint-law input: PASS.** The exact statement is
  Lemma 2.1: for `N_near` the number of hit origins in `[-R,R] \ {0}`,
  `sum_{{a,b} subset [-R,R]\{0}} P[O_0 cap O_a cap O_b] = E[C(N_near,2) 1_{O_0}]`
  (order 3, `R = 30`, `60` origins, `1770` pairs). The proof is the one-line
  expectation identity `C(N_near,2) = sum_{a<b} 1_{O_a}1_{O_b}` against `1_{O_0}`,
  correct. It escapes the audited order-2 ceiling exactly in the way
  Corollary 3.2 of the joint-law note requires: it is a **lower** bound on
  `Sum_pairs` (a sum of exact three-origin intersections, not a function of
  the two-point data `J(0,d)` and not an upper bound on any intersection). The
  same holds for the Hunter edge weights `t_ab = P[O_0 O_a O_b]`, which are
  exact three-origin probabilities. The ceiling does not cover lower bounds on
  intersections, so neither input is excluded by it. The tree proof
  (Lemma 2.2, induction on the spanning tree with the leaf argument
  `B cap A_v >= A_u cap A_v`), the cap `w(T) <= K` (Theorem 2.3) and the
  three-term requirement (Theorem 2.4) are correct line by line.
* **Item 2, which bound is claimed: PASS.** The note claims only the strict
  improvement over the union bound (`alpha <= Sigma0 - w(T_star)`), explicitly
  says "Goal 1 is not closed", and never claims `Q <= (7/30 - s)/2` at
  `P = 1/3`. The tree actually gives `alpha <= 0.785768577` against the union
  bound `Sigma0 = 0.790838286`, so the strict improvement is real. The `Q`
  target is not touched.
* **Item 3, every exact computation: PASS with repair R-O5O3-1.** My exact
  values: `S_sum = 1.055170552574`, `Sigma0 = 0.790838285791`,
  `K = 0.262179575773`, `K_req = 0.252948587147` (`K_req/K = 0.964791`), all
  reproducing the displayed cells; `Pair_far = 0.126308236114`,
  `NearFar = 0.113648232167`, `Triple_far = 0.006261562930`, all reproducing
  the joint-law displays; the near-near sums `0.004772077715` at `F1_140` and
  `B_139` and `0.036409242817` at `X6080`, reproducing the 9-decimal cells and
  independently confirming `P[O_0] = p_loc` in every row. The one defect is
  the star tree: `323`, not `339`, of its far edges are disjoint products.
  The 16 far origins `b = 31..46` are within 30 of the centre `16`, so their
  windows overlap the origin-16 window and `J(0,16) f(b)` is not
  `P[O_0 O_16 O_b]` (at `b = 31`: `4.8450e-5` exact against `5.0716e-5`
  product). The exact tree weight is `0.005069709261`, not `0.005072015`: the
  Table 2 cell, the implied `alpha` bound (`0.785768577`, not `0.785766271`),
  the Result (c) and ledger sentences, the gap-map paragraph and the packet
  verifier were repaired. The qualitative conclusions are unchanged (strict
  improvement; `2.0%` of `K_req`; below `K_req/40`; cap `K`).
* **Item 4, imports: PASS.** All imported displays the note uses are the
  source displays: `F1_140` `P = 0.335228692430462`,
  `P_0 = 0.241562960123128` ([x10-o5-far2-506.md](x10-o5-far2-506.md));
  `B_139` `P = 0.333930279088679`, `P_0 = 0.240493682408931`
  ([x10-o5-qbound-506.md](x10-o5-qbound-506.md)); the order-3 terms, `K` and
  `K_req` ([x10-o5-jointlaw-506.md](x10-o5-jointlaw-506.md)); the `X6080`
  control (`0.850870194` in [x10-o5-res8-506.md](x10-o5-res8-506.md),
  `0.614381772331950` and `0.236488421773056` in the joint-law note). The
  repaired forms are cited (`R-O5R9-1`, `R-O5R9-5`, `R-O5R7-2`, `R-O5R8-2`,
  `R-O5R9-4`, `R-O5JL-1`, `R-O5F-1`, `R-O5F2-1`, `R-O5QB-1`, `R-O5QS-1`),
  `RES'''` carries the `RES'` intersection, `Q` (not `S1`) is the located
  step, and no claim removed by an earlier audit is reintroduced (no
  margin-line crossing, no `Tau = T_run` claim). The family sentence was
  narrowed (R-O5O3-2): `X6080`'s only singleton is `C`, so the far singleton
  `G` is a property of the two frontier words, and the structural checks are
  stated for `F1_140` and `B_139`.
* **Item 5, failed approaches: PASS.** Section 7 records the union/Hunter tree
  (capped at `K`), the near-near three-origin input (exhausted at `F1_140`),
  the three-term certificate (no triple-sum upper bound), the no-hit route
  (disjoint from `RES'''`) and the recorded box (satisfiable); none is used as
  a proof line and the Result still says the goal is not closed.
* **Item 6, scope: PASS.** The note says O5 stays **OPEN** (repeatedly), that
  no milestone is completed, and works at exactly `eps = 1/20`; it introduces
  no axiom, `sorry` or `admit` (it touches no Lean file); O5 and E23 are not
  upgraded.
* **Item 7, the verifier: PASS with repairs R-O5O3-5, R-O5O3-6.** The count is
  pinned (`191` after the repairs), every block failure is fatal (`FAILS`
  nonempty makes `main` return `1`), the note-table pins are exact cell
  parsing, and I found no vacuous check. The `s(400)` bracket check had its
  two directions reversed (it used `LN2_HI` where `LN2_LO` is needed and vice
  versa, so it established nothing); repaired. The gap-map pins are substring
  pins, and the note's Section 8 sentence was narrowed accordingly (R-O5O3-6).
  I ran 12 further mutations of the repaired note and gap map against the
  packet verifier's `[P]` block: 7 are caught (the note table cells and the
  gap-map `OPEN` label; four of them only because its own mutation harness
  asserts on the original text, which is still a nonzero exit) and 5 are not
  pinned (the gap-map star value `0.005069709 -> 0.005072015`, a gap-map
  percentage, the gap-map `K_req`, and the statement-level mutations
  `proved here -> conjectured here` and `Goal 1 is not closed -> closed`).
  My audit verifier pins all of these and catches all 25 of its own mutation
  cases, including the statement-level ones.
* **Item 8, the gap-map update: PASS with repair R-O5O3-1.** The paragraph
  is labelled unaudited and keeps O5 and E23 OPEN; its only wrong value was
  the star weight, repaired. This audit adds an `AUDIT-STATUS` quote and does
  not upgrade any label.

## 2. Repairs

All repairs are applied on this audit branch; the note carries dated repair
notes.

* **R-O5O3-1** (Result (c), Table 2, Section 4, ledger, gap map, packet
  verifier `[E]`). The star tree's far part used the disjoint-window product
  for all `339` far edges. The `16` origins `b = 31..46` are within `30` of
  the centre `16`, so the product is not exact there; exact joint DPs give the
  tree weight `0.005069709261` (`0.785768577` for the implied `alpha` bound)
  instead of `0.005072015` (`0.785766271`). The packet verifier now computes
  the `323` disjoint products and the `16` exact values, and asserts that the
  edge at `31` is not a product (count `189 -> 191`).
* **R-O5O3-2** (Definition 3.1). `X6080`'s only singleton is `C`; the far
  singleton `G` belongs to the two frontier words only, and the structural
  facts are stated for `F1_140` and `B_139`.
* **R-O5O3-3** (Result (b), Theorem 2.3). The "tightest above-gate shape"
  qualifier is attached to `L = 400`; at `L = 500` `B_139` has the larger
  `K_req/K` at the `S_HI` bracket (`96.7%`; `96.1%` at `s(500)`).
* **R-O5O3-4** (ledger). `Sum_pairs >= K` gives
  `Sum_pairs - K_req >= K - K_req`, not `<=`; the direction is corrected.
* **R-O5O3-5** (packet verifier `[0]`). The `s(400)` bracket check had both
  directions reversed; it now checks `S_LO^2 <= LN2_LO/800` and
  `LN2_HI/800 <= S_HI^2`.
* **R-O5O3-6** (Section 8). The gap-map paragraph is pinned by substring, so
  the note no longer says the whole `[P]` block is exact cell parsing.

## 3. The verifier: mutations

The packet verifier after the repairs: `191 checks, 0 failed`, `OK`, about
`2m14s` (the `[E]` block gained the 16 exact far edges). My audit verifier:
`312 checks, 0 failed`, `OK`, `11.2s`, `25.3 MB` peak. Its 25 mutation cases
include the near-near cells of all three words, the length and decision cells,
the star weight and edge count, the `K`, `K_req` and `K_req/K` cells, the
gap-map star value (including reintroducing the old wrong `0.005072015`), the
gap-map `OPEN -> CLOSED` statement, the percentages, and the statement-level
mutations `Goal 1 is not closed -> closed`, `a strict improvement -> the exact
Q bound`, `O5 stays OPEN -> CLOSED`, `Exactly eps = 1/20 -> 1/10`,
`no milestone completion -> milestone 2 is completed`, and
`no general lower bound -> a general lower bound is proved`.

## 4. Failed approaches of this audit

My first joint DP grouped the "other letter" outcome without the true letter's
weight `q` (it assigned `1/60` to it), and my first pending-mask DP counted the
origin-0 hit in the near-pair moments; both were caught by comparison with
exhaustive enumeration and with the direct pair sum before any value was used.
The direct 1770-pair near-near sum and the 339-edge exact far sum (Fraction
DP) were kept only as cross-checks of the fast integer DP.

## 5. Evidence

* `python3 docs/research/verify_506_x10_o5_order3.py`:
  `191 checks, 0 failed`, `OK` (repaired, about `2m14s`).
* `python3 docs/research/verify_506_x10_o5_order3_audit.py`:
  `312 checks, 0 failed`, `OK`, `11.2s`, `25.3 MB` peak (standard library
  only, no shared code).
* `python3 docs/research/verify_506_m2_gap_map.py`: `OK`.
* `python3 scripts/check-research-docs.py`: passed.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O5 at the gate: is the order-3 joint-law input (a three-origin lower
  bound, or a higher-order intersection bound beyond the order-2 ceiling) with
  its exact constants correct, does it give `Q <= (7/30 - s)/2` at `P = 1/3`
  or only a strict improvement over the union bound, and are the exact values,
  imports, failed approaches, scope, verifier and gap map sound?
- **Result.** Yes, with repairs R-O5O3-1--R-O5O3-6. The near-near factorial
  form and the Hunter tree with its cap are correct and are genuine order-3
  lower-bound inputs, outside the order-2 ceiling. Only the strict improvement
  over the union bound is claimed (not the `Q` bound). The near-near sums
  (`0.004772078`, `0.004772078`, `0.036409243`), the `K` ledger
  (`K = 0.262179575773`, `K_req = 0.252948587147`), and the order-3 far terms
  are independently reproduced; the star weight is `0.005069709`, not
  `0.005072015` (16 far edges at `b = 31..46` are not disjoint products).
- **Epistemic class.** Independent audit with an independently written exact
  verifier; no Lean, no general lower bound, no milestone completion; the
  packet note remains unaudited research prose outside the audited claims.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; Definition P/V; the Section 1 imports at their audited scopes and
  repaired forms.
- **Evidence.** `verify_506_x10_o5_order3_audit.py` (312 checks: own
  constants, exhaustive small instances, the three-word near-near sums by a
  pending-mask DP validated against a direct 1770-pair sum, the exact star
  tree, the order-3 far terms, exact cell parsing of every note table and the
  gap-map paragraph, 25 mutations, imports and scope).
- **Failed approaches.** None of the packet's is retried; my two buggy DP
  variants are recorded above and were discarded.
- **Recommended next packet.** As the packet recommends: a rigorous upper
  bound on `Sum_triples` at the tightest shape, or the far-far within-30 pair
  sum, or a counterexample where `Q` at the gate exceeds `(7/30 - s)/2`.
- **Branch and commit.** `research/506-s50-o5order3audit-20261222`, based on
  the packet branch and `origin/optimal-noisy` (`295d2249`); signed commits per
  `AGENTS.md`, pushed by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5O3-1--R-O5O3-6 (applied on this audit branch); the order-3 lower-bound input is genuine and outside the order-2 ceiling, only the strict improvement over the union bound is claimed, the exact near-near sums and the K ledger are independently reproduced, the star tree weight is corrected from 0.005072015 to 0.005069709, and the universal O5 statement stays OPEN**

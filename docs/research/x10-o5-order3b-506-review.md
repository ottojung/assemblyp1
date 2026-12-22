# Independent audit of the O5 alternating-order ledger packet (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **independent audit; PASS with repairs R-O5O3B-1--R-O5O3B-6 (applied on
this audit branch); the universal O5 statement stays OPEN and O5 stays OPEN.**
No leaf is upgraded, no milestone is completed, no general lower bound is
claimed, and the packet's note is not Lean-checked.

Session 50, audit packet `o5order3baudit`, 2026-12-22, branch
`research/506-s50-o5order3baudit-20261222`, based on the packet branch
`research/506-s50-o5order3b-20261222` (tip `27f0b90a`, checked with
`git ls-remote`), merged with `origin/optimal-noisy` (`ddce6217`), and on
`origin/optimal-noisy` for every imported note. Exactly `eps = 1/20`; no other
noise rate is considered; the goal is unchanged.

Audited note: [x10-o5-order3b-506.md](x10-o5-order3b-506.md).
Audited verifier: [verify_506_x10_o5_order3b.py](verify_506_x10_o5_order3b.py).
Audit verifier: [verify_506_x10_o5_order3b_audit.py](verify_506_x10_o5_order3b_audit.py)
(my own code, standard library only, no repository module imported, no code
shared with any other verifier).

## 0. Verdicts

| Packet item | Verdict |
|---|---|
| 1. What the strengthened order-3 bound gives | **PASS with repair R-O5O3B-1** |
| 2. The next higher-order term | **PASS** |
| 3. Every exact computation | **PASS with repairs R-O5O3B-1, R-O5O3B-2** |
| 4. Imports | **PASS with repair R-O5O3B-3** |
| 5. Failed approaches recorded, not used | **PASS** (wording under R-O5O3B-1) |
| 6. Scope | **PASS** |
| 7. The verifier | **PASS with repair R-O5O3B-5** |
| 8. The gap-map update | **PASS with repairs R-O5O3B-1, R-O5O3B-2, R-O5O3B-6** |

Overall for the packet: **PASS with repairs R-O5O3B-1--R-O5O3B-6**.

AUDIT-STATUS: <<Independent audit `o5order3baudit` (2026-12-22), [x10-o5-order3b-506-review.md](x10-o5-order3b-506-review.md) §0. Verdicts, verifier `verify_506_x10_o5_order3b_audit.py` (my own code, standard library only, no shared code, no repository module imported): overall **PASS with repairs** R-O5O3B-1--R-O5O3B-6 (applied on this audit branch); the alternating expansion, the order-4 upper-term statement and the far sums are independently re-derived and reproduced, the tree certificate is repaired because the near-far loop treated the near residues `L-30..L-1` as far origins (30 selected edges overestimated their exact three-origin probability by `4.622406 x 10^-6` in total), so the certified value is `W_tree = 0.006366676148`, not `0.006371297532`, and the universal O5 statement stays **OPEN**; O5 stays **OPEN**.>>

## 1. What is proved, and what I re-derived

I rebuilt the object from the definitions, not from the packet verifier: my own
`Z`-coordinate word, my own Aho-Corasick automaton on the sixteen anchor
windows, my own pending-mask joint DP, my own hit DP (no-hit complement), my own
near-near moment DP, my own near/far category moment DP, my own far-origin
chain DP and my own Kruskal pass. The joint DP is validated against a direct
pair sum at `R = 5`; the hit DP reproduces `f(0) = p_loc` exactly; the category
DP reproduces `P[O_0] = p_loc`; the chain DP pair term is checked against a
direct double loop.

* **Item 1, the strengthened order-3 bound: PASS with repair R-O5O3B-1.** The
  exact statement is Hunter's inequality with three-origin weights:
  `alpha <= Sigma0 - w(T)`, `w(T) = sum_{(a,b) in T} P[O_0 O_a O_b]`, for every
  spanning tree `T` of `{d != 0}`; combined with `K = Sigma0 - alpha` it gives
  `K >= w(T)`. The best certified tree computed here is
  `W_tree = 0.006366676148367` (my exact value, `39 MB` peak, `433 s`), against
  the recorded star `T_star = 0.005069709260993`. It is only a better constant,
  by `0.001296967`: it does **not** reach `Q <= (7/30 - s)/2` at `P = 1/3`.
  The certificate gives `Q <= 0.349478632642` while
  `(7/30 - s)/2 = 0.101949041385`, an exact gap of `0.247529591256`. The note's
  `W_tree = 0.006371297532` is not a certified lower bound: its near-far loop
  ran over `b = 1..L-1` and skipped only the signed near set, so the near
  residues `b = L-30..L-1` received the product `J(a) f(b)`; `30` selected tree
  edges overestimate the exact three-origin probability by `4.622406 x 10^-6`
  in total. The repair is R-O5O3B-1.
* **Item 2, the next higher-order term: PASS.** With
  `A_m = sum_{k=2}^m (-1)^k S_k`, `A_4 = A_3 + S_4` and
  `S_4 >= Quad_far = 0.000119026880715... > 0`, so order 4 is an **upper**
  term only: `K <= A_4`, and the lower certificate `A_3 = S_2 - S_3` is
  unchanged. At order 5, `A_5 = A_3 + (S_4 - S_5)`: it needs an upper bound on
  `S_5`, which the record does not have (`S_5 >= Quint_far =
  0.000001061094150...` is only a lower bound). Both statements are correct.
* **Item 3, every exact computation: PASS with repairs R-O5O3B-1,
  R-O5O3B-2.** My independent values reproduce `Pair_far = 0.126308236114`,
  `Triple_far = 0.006261562930`, `Quad_far = 0.000119026880715`,
  `Quint_far = 0.000001061094151`, `NearNear = 0.004772077715`,
  `NearFar = 0.113648232167`, `NearFarClose = 0.017251918822`,
  `S_2 lower = 0.261980464819634`, `Sigma0 = 0.790838285791`,
  `T_star = 0.005069709261` and `J(0,16) = 0.006250097634`. One displayed value
  was wrong (the tree, R-O5O3B-1) and several one-sided displays were rounded
  in the wrong direction (R-O5O3B-2): `S_2 >= 0.261980464820` (exact
  `0.261980464819634`), `S_2 - K_req >= 0.009031878` (`0.009031877673`),
  `S_3 >= Triple_far = 0.006261563` (`0.006261562930`),
  `(7/30 - s)/2 <= 0.101949041` (`0.101949041385`) and
  `Q <= 0.349474011` (`0.349474011258`). The qualitative conclusions are
  unchanged.
* **Item 4, imports: PASS with repair R-O5O3B-3.** Every imported statement
  is cited in its repaired form: the `RES'''` characterisation carries the
  `RES'` intersection, `Q` (not `S1`) is the located step, there is no
  `Tau = T_run` and no margin-line crossing claim. `(I-F2)`, `(I-QS)` and
  `(I-RES12)` were used in Section 6 but missing from the Section 1 table; the
  audited rows are added. No claim removed by an earlier audit is
  reintroduced: the far2 `Q` window's second inequality is not used as a
  consequence of the box (the note cites the corrected `(I-QB)` direction),
  and the `W_lo`/`B_151` words are not claimed to locate the margin crossing.
* **Item 5, failed approaches: PASS.** Section 6 records the tree/union family
  (capped at `K`), the exhausted near-near input, the three-term certificate
  (no `S_3` upper bound), the no-hit route (disjoint from `RES'''`), the
  recorded box (satisfiable) and the `Q` frontier search; none is used as a
  proof line, and the Result still says the goal is not closed.
* **Item 6, scope: PASS.** The note works at exactly `eps = 1/20`, says O5
  stays **OPEN** repeatedly, claims no milestone completion and no general
  lower bound, and introduces no axiom, `sorry` or `admit` (it touches no Lean
  file). O5 and E23 are not upgraded.
* **Item 7, the verifier: PASS with repair R-O5O3B-5.** After the repairs the
  packet verifier prints `582 checks, 0 failed`, `OK` in about `81 s`. The
  count is pinned (`EXPECTED_CHECKS = 582`), every block failure is fatal
  (`FAILS` nonempty makes `main` return `1`), the note-table pins are exact cell
  parsing (`dec_ok`), the gap-map paragraph is pinned by its exact decimal
  token list, and the statement-level claims are pinned with exact phrases.
  I found no vacuous check. Before the repair the gap pin enforced the wrong
  token `0.261980464538` (instead of `0.261980464819`) and there were no
  statement-level pins; `13` semantic mutations, including statement-level
  ones, are now each required to be caught.
* **Item 8, the gap-map update: PASS with repairs R-O5O3B-1, R-O5O3B-2,
  R-O5O3B-6.** The O5 paragraph stays labelled unaudited and no label is
  upgraded; the O5 node and `ENTRY E23` stay OPEN. Its `W_tree`-dependent
  values and `S_2` token were wrong (`0.261980464538`) and are corrected. This
  audit adds an `AUDIT-STATUS` quote and does not change any label.

## 2. Repairs

All repairs are applied on this audit branch; the note carries dated repair
notes.

* **R-O5O3B-1** (Result (b), Table 2, Section 4, Section 6, ledger, gap map,
  packet verifier `[E]`). The tree's near-far loop ran over `b = 1..L-1` and
  skipped only the signed near set, so the positive representatives
  `b = L-30..L-1` were treated as far origins and given the product
  `J(a) f(b)`. They are the near residues `-30..-1`; the product is not
  `P[O_0 O_a O_b]` there. On the selected tree `30` edges are overestimated by
  `4.622406 x 10^-6` in total, so `0.006371297532` is not a certified lower
  bound. With those duplicates removed the packet verifier computes
  `W_tree = 0.006366676148`; the dependent displays become
  `K_req - W_tree = 0.246581911`, `Q <= 0.349478633` and `Q`-gap
  `0.247529591` (`2.52%` unchanged).
* **R-O5O3B-2** (Result (b), Section 4, ledger, gap map). One-sided displays
  rounded in the wrong direction are replaced by safe ones:
  `S_2 >= 0.261980464819`, `S_2 - K_req >= 0.009031877`,
  `S_3 >= Triple_far = 0.006261562930...`, `(7/30 - s)/2 <= 0.101949042`;
  the gaps `0.246577289` and `0.247524970` become `0.246581911` and
  `0.247529591`.
* **R-O5O3B-3** (Section 1). The rows `(I-F2)`, `(I-QS)` and `(I-RES12)` are
  added for the three audited statements already used in Section 6.
* **R-O5O3B-4** (Result (b), Table 3). Lemma 4.1 has five pair classes; the
  lower bound uses four and omits class 5. The wording now says so, and
  Table 3 records that the last cell is a rounded display whose safe floor is
  `0.261980464819`.
* **R-O5O3B-5** (packet verifier). `[E]` skips the near residues in the
  near-far loop; `[P]` no longer pins the wrong `S_2` token, and it now pins
  statement-level claims and runs `13` mutations (count
  `575 -> 582`).
* **R-O5O3B-6** (gap map). The O5 paragraph carries the corrected values and
  `S_2 >= 0.261980464819`; it remains labelled unaudited and an
  `AUDIT-STATUS` quote is added.

## 3. The verifier: mutations

After the repair the packet verifier's `[P]` block requires each of these
mutations to be caught (nonzero `FAILS`): `Pair_far`, `W_tree`, `K_req` and
`NearFarClose` cells, a row label, `Goal 1 is not closed -> closed`,
`proved here -> conjectured here` in Theorem 2.1, `O5 stays OPEN -> CLOSED`,
`Exactly eps = 1/20 -> 1/10`, `no milestone completion -> milestone 2 is
complete`, the gap-map `W_tree` and `S_2` decimals, and the gap-map `OPEN`
label. Before the repair, the statement-level cases and the `S_2` token were
not caught (the token was pinned to the wrong value).

My audit verifier's `[M]` block independently runs `12` mutations of the note
and the gap map, including the statement-level ones, against its own exact
parsers; all are caught.

## 4. Failed approaches of this audit

My first fast joint DP encoded the pending mask in a key whose decoder dropped
the top mask bit, giving `J(0,16) = 0`; it was caught against the tuple DP and
the audited `0.006250`. My first category DP used `<= R` for the near branch,
mixing far origins into the near count; it was caught by the known
`NearFarClose` value. I first excluded the `b = L-30..L-1` product edges as
invalid; reproducing the note's `W_tree` only after including them is what
exposed the overestimate. Two full runs of the audit verifier were killed by
the shared host (SIGKILL, no output) although the completed run measures only
`39 MB` peak RSS; the rerun completed.

## 5. Evidence

* `python3 docs/research/verify_506_x10_o5_order3b.py`:
  `582 checks, 0 failed`, `OK`, about `81 s` (after the repairs).
* `python3 docs/research/verify_506_x10_o5_order3b_audit.py`:
  `463 checks, 0 failed`, `OK`, `433 s`, `39 MB` peak RSS (standard library
  only, no shared code).
* `python3 docs/research/verify_506_m2_gap_map.py`: `OK`.
* `python3 scripts/check-research-docs.py`: passed.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O5 at the gate: what does the strengthened order-3 lower bound give,
  does it reach `Q <= (7/30 - s)/2` at `P = 1/3`, what does the next
  higher-order term add, and are the exact values, imports, failed approaches,
  scope, verifier and gap map sound?
- **Result.** It gives only a better constant: the certified tree is
  `W_tree = 0.006366676148` (star `0.005069709`), which gives
  `Q <= 0.349478633`, far above the gate `(7/30 - s)/2 = 0.101949041...` (gap
  `0.247529591`); it does not reach the `Q` bound. The order-4 term is an upper
  term only (`S_4 >= Quad_far = 0.000119027`), and order 5 needs an upper bound
  on `S_5` that the record lacks. The packet's `W_tree = 0.006371297532` is
  not certified because `30` selected near-residue product edges overestimate
  by `4.622406 x 10^-6`; the dependent displays and several one-sided
  roundings are repaired. The alternating expansion, the far sums and the
  other exact values are independently reproduced.
- **Epistemic class.** Independent audit with an independently written exact
  verifier; no Lean, no general lower bound, no milestone completion; the
  packet note remains unaudited research prose outside the audited claims.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; Definition P/V; the Section 1 imports at their audited scopes and
  repaired forms.
- **Evidence.** `verify_506_x10_o5_order3b_audit.py` (463 checks: own
  constants and brackets, the alternating algebra and a synthetic-law check,
  the word structure, the exact hit/marginal and pair values, the near-near
  moment DP validated against a direct pair sum, the far chain sums with a
  direct pair check, the category DP and `S_2` bound with rounding directions,
  the star, the full `1770`-edge tree with the note-style and certified edge
  sets, the gap arithmetic, exact table and gap-map parsing, statement pins
  and 12 mutations).
- **Failed approaches.** The packet's Section 6 list is recorded, not
  retried; my own two buggy DP variants and the initial edge-set exclusion are
  recorded above and were discarded before any value was used.
- **Recommended next packet.** As the packet recommends: a rigorous upper
  bound on `S_3` (or any odd intersection sum) for the three-term certificate,
  or the exact far-far close pair sum to complete `S_2`, or a counterexample
  where `Q` at the gate exceeds `(7/30 - s)/2` (none is known).
- **Branch and commit.** `research/506-s50-o5order3baudit-20261222`, based on
  the packet branch `27f0b90a` and `origin/optimal-noisy` (`ddce6217`);
  signed commits per `AGENTS.md`, pushed by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5O3B-1--R-O5O3B-6 (applied on this audit branch); the alternating expansion and the far sums are independently reproduced, the tree certificate is corrected from 0.006371297532 to 0.006366676148 (30 near-residue product edges overestimated), the one-sided displays are rounded safely, the missing import rows are added, and the universal O5 statement stays OPEN**

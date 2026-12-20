# Independent audit of the O1 TB vertex-degree packet (#506, milestone 2, leaf O1, `X7'` on `R3`, gap-map entry E10)

Status: **independent audit; PASS with repairs R-O1T-1-R-O1T-8, applied on
this audit branch to [x10-o1-tbdec-506.md](x10-o1-tbdec-506.md) and the O1
gap-map paragraph; no Lean; no manuscript change.** Session 50, 2026-12-20,
branch `research/506-s50-o1tbdecaudit-20261220`, based on
`origin/research/506-s50-o1tbdec-20261220` at `dbd638eb`, with
`origin/optimal-noisy` merged first (it was already an ancestor at
`cc0fd14c`; both sides of the gap map kept). Exactly `epsilon = 1/20`
symmetric substitution; no other noise rate. Milestone 2 is **not** claimed,
no general lower bound is proved, and leaf O1 stays **OPEN**.

Audited target: [x10-o1-tbdec-506.md](x10-o1-tbdec-506.md) with its exact
verifier [verify_506_x10_o1_tbdec.py](verify_506_x10_o1_tbdec.py), and the O1
paragraph it added to [m2-gap-map-506.md](m2-gap-map-506.md).

Inputs read on `origin/optimal-noisy` and the target branch, at their audited
scope: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O1 and
E10 entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all
`AUDIT-STATUS` paragraphs; [x10-o1-jp-506.md](x10-o1-jp-506.md) /
[x10-o1-jp-506-review.md](x10-o1-jp-506-review.md) (R-O1JP-1-R-O1JP-7);
[x10-o1-pair-506.md](x10-o1-pair-506.md) /
[x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) (R-O1P-1-R-O1P-3);
[x10-o1-rig-506.md](x10-o1-rig-506.md) /
[x10-o1-rig-506-review.md](x10-o1-rig-506-review.md) (R-O1R-1-R-O1R-6);
[x7-q3-506.md](x7-q3-506.md) / [x7-q3-audit-506.md](x7-q3-audit-506.md)
(R1-R5); and the earlier O1 packets with their reviews --
[x7-o1-arm-506.md](x7-o1-arm-506.md) /
[x7-o1-arm-review-506.md](x7-o1-arm-review-506.md) (R1-R4),
[x7-o1-tag0-506.md](x7-o1-tag0-506.md) /
[x7-o1-tag0-review-506.md](x7-o1-tag0-review-506.md) (R1-R5),
[x7-o1-tb-506.md](x7-o1-tb-506.md) /
[x7-o1-tb-review-506.md](x7-o1-tb-review-506.md) (R-TB1-R-TB7),
[x7-o1-r0-506.md](x7-o1-r0-506.md) /
[x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) (R-r0-1-R-r0-6),
[x10-o1-share-506.md](x10-o1-share-506.md) /
[x10-o1-share-506-review.md](x10-o1-share-506-review.md) (R-S1-R-S8),
[x10-o1-fibre-506.md](x10-o1-fibre-506.md) /
[x10-o1-fibre-506-review.md](x10-o1-fibre-506-review.md) (R-F1-R-F2),
[x10-o1-l5-506.md](x10-o1-l5-506.md) /
[x10-o1-l5-506-review.md](x10-o1-l5-506-review.md) (R-L5-1-R-L5-4), and
[x7-balance-506.md](x7-balance-506.md) with
[x7-balance-audit-506.md](x7-balance-audit-506.md). Only repaired forms are
used; R-L5-1..4 and every earlier repair stay in force.

Independent verifier written for this audit:
[verify_506_x10_o1_tbdec_audit.py](verify_506_x10_o1_tbdec_audit.py) (no code
reuse; standard library only; words as strings, multisets as integer dicts,
integer-preserving elimination with exact back-substitution, Kahn
acyclicity, brute-force fibre; every decision an exact equality on integers,
word multisets or `Fraction`s; `806` checks in the default run, and `2218` in
blocks `[A]`-`[E]` with `--wide` (`--no-mut` skips the mutation block); about
`4` min default and `2` s without the mutation block; peak RSS about
`16` MB). It recomputes the `L = 3` instance by brute force, the induced
graph criterion on every small binary cycle, the Proposition 4.1 equivalence
on random instances, the `L = 400` constants from the substitution matrix,
and runs an independent bounded search plus `37` semantic mutations of the
packet verifier on copies. It checks no analytical proof.

## 0. Verdicts

| # | Packet item | Audit verdict |
|---|---|---|
| 1 | Every new analytical claim of the note, line by line, inside the audited imports and the scope lock | **PASS with repairs** R-O1T-1 (Corollary 2.2 cites (5) for the vertex degree), R-O1T-2 (base-bound comparisons use `C'` and `V^{L-1}` where `J*` uses `C_eff` and the full-window base is `V^L`), R-O1T-4 (a cited import is claimed used and is not), R-O1T-5 (pair balance alone does not give `(L-1)`-balance at `L = 3`), R-O1T-6 (resource list in the summary); Theorem 2.1, Corollary 2.2, Lemma 3.2, Theorem 3.3 and Proposition 4.1 are correct (with the listed repairs) |
| 2 | The open list labelled open and not claimed: `D = 0` general (R-O1P-1), `TB subset J*`, `TB cap C_506`, shared-one, length rigidity; O1 OPEN | **PASS with repair** R-O1T-3 (the Ledger Question reintroduces "`TB` (triple-balanced truths)", removed by R-TB1/R-O1JP-4); every other remainder is labelled open and O1 stays OPEN |
| 3 | The exact finite computations: rerun, pinned total, every block failure fatal, semantic mutations | **PASS with caveats** (rerun `OK 77 checks passed`, `9.4` s, `14.6` MB; per block `A 34, B 14, C 8, D 19, E 2`; the total is asserted after the `OK` print; `37` further mutations: `26` caught, `11` survivors, all weakenings, equivalents or loop-range changes, listed in Sec. 3) |
| 4 | The failed approaches recorded, not used, and each record accurate | **PASS with repair** R-O1T-2 ((iii) only; the comparison is `C_eff`-dependent and the full-window base is `V^L`); (i), (ii), (iv), (v) are accurate |
| 5 | Scope: O1 OPEN, no leaf upgraded, milestone 2 not claimed, no merged statement contradicted, exactly `epsilon = 1/20`, no axiom/sorry/admit, no earlier removal reintroduced | **PASS with repair** R-O1T-3 (the one reintroduction); everything else holds: no leaf upgraded, `epsilon = 1/20` only, no `axiom`/`sorry`/`admit` in the note or verifier |
| 6 | The verifier: rerun, non-vacuous, exact parsing, further mutations including statement-level | **PASS with caveats** (exact `==` decisions only, every block runs; loop ranges are not pinned, so range changes survive; the `[E]` `hits == 0` is implied by `tested == 0`, which my independent search reproduces; `[A]` checks the vertex identity only over the support of `C`) |
| 7 | The gap-map update: O1 entry accurate, labelled unaudited, upgrades no label | **PASS with repairs** R-O1T-2, R-O1T-8 ("Theorems 3.2-3.3" for a note with only Lemma 3.2 and Theorem 3.3); the paragraph is labelled "not independently audited" and upgrades no label |

Extra claims of the Result and rows of the Ledger:

| Claim | Audit verdict |
|---|---|
| Vertex-degree structure `c_S(u) = (h/p) c_C(u)`, `D` a circulation with `out_D = in_D = 0` (Result; ledger row 1) | **PASS** (Theorem 2.1 re-derived; the support fact that `D` vanishes off `G(C)` is used implicitly in Theorem 3.3 and is correct) |
| `D != 0` in `C_506`, vertex numerators `0`, full-window numerator `p |D(e)|` (Result; row 2) | **PASS** (Corollary 2.2 after R-O1T-1) |
| Rigidity `G(C) = C => D = 0`, `r0 <= L-1` (Result; row 3) | **PASS** (Theorem 3.3 re-derived; exhaustive binary check `L <= 5`, `p <= 8`) |
| Acyclic high-degree extension refuted (Result; row 4) | **PASS** (the `L = 5`, `C = 00101` nonzero circulation is supported on the acyclic high-degree subgraph, exactly as Remark 3.4 says) |
| Exact constraint reduction (Result; row 5) | **PASS** (Proposition 4.1 re-derived and checked on random instances) |
| `L = 3` nonzero solution, fibre `12`, outside `C_506` (Result; row 6) | **PASS with repair** R-O1T-5 (the fibre `12` reproduces by brute force over all `2^14` words) |
| `TB subset J*` / `TB cap C_506` / `r0 <= L-1` / shared-one / length rigidity open (Result; row 7) | **PASS** (row 7 is accurate; the Ledger Question is repaired under R-O1T-3) |
| `O1` / Milestone 2 / Lean / manuscript (Result; row 8) | **PASS** (unchanged labels) |

The honest summary: the new mathematics of the packet is correct. I re-derived
Theorem 2.1 (all six items), Corollary 2.2, Lemma 3.2, Theorem 3.3 and
Proposition 4.1, and reproduced the `L = 3` instance and the `L = 400`
constants exactly with independent code. The defects are in scope and
accuracy, not in the proved statements: one reintroduced `TB` identification,
one `C_eff`/base-exponent slip in the record of a failed approach, one
incomplete justification at the `L = 3` instance, and several small citation
or wording errors. No label is upgraded: `TB` stays **OPEN** and `O1` stays
**OPEN**.

## 1. The new analytical claims (item 1) -- PASS with repairs

**Theorem 2.1** is re-derived and correct. At `A = (0,...,L-2)` the pattern is a
vertex and `T_A(X)(u) = c_X(u)` is the out-degree, so balance gives (1) for
every `(L-1)`-mer, including the ones with zero count. For simple `C`,
`c_C(u) = 1` on the `p` vertices, so `kappa = h/p` is an integer and
`w = (kappa - m) p`, giving (2); this is Corollary 3.3 of
[x10-o1-pair-506.md](x10-o1-pair-506.md) in the simple case, re-derived and
not upgraded. Item (3) is `out_D = c_S - kappa c_C = 0` by (1) and
`in_D = 0` because both spectra are Eulerian. Items (4) and (5) are the exact
identities `N_P = |p kappa c_C - h c_C| = 0` and
`N_e = |p c_S(e) - h c_C(e)| = p |D(e)|`. Item (6): if `C` is simple and
`D = 0`, the spectrum graph is `kappa` parallel copies of the simple cycle,
every Euler circuit is `C^kappa`, and `S in C_506` is primitive while
`C^kappa` is not (`kappa >= 2` since `W` is nonempty).

**Corollary 2.2** is correct: at `r0 = L` every degree `<= L-1` numerator
vanishes (balance below `L`, item (4) at `L-1`), the separating patterns at
degree `L` are the full-window `L`-mers with `N_e = p|D(e)| >= p` by item (6),
and `p | w`. The proof cited item (5) for the vertex degree where item (4) is
the right one: **R-O1T-1**.

**Lemma 3.2** is correct (`u_i -> u_j` iff the `(L-2)`-mer at `i+1` equals the
one at `j`; the induced graph is the cycle iff all `(L-2)`-mers are distinct).
I checked the equivalence exhaustively for every binary `C` at `L in {3,4,5}`,
`p <= 8` (`342` simple cycles; `638` with `--wide`, `p <= 10`).

**Theorem 3.3** is correct, with one implicit step worth naming: a nonzero
`D(e)` forces `e` to be an edge of `G(C)` (its tail and head have positive
`c_S`, hence positive `c_C` by item (1), hence lie on `C`). Then `out_D = 0`
on the directed cycle kills every edge weight. The statement's hypothesis
"under the setting of Section 2" is implicit; the "Hence" sentence uses
Theorem 2.1(6). The exhaustive check confirms the circulation space of
`G(C) = C` is zero at every checked instance with distinct `(L-2)`-mers.

**Proposition 4.1** is correct: if `L-1` is not in `A`, then `e_A` is a function
of the tail vertex, so `(*)` is `sum_{u : u_A = phi} out_D(u) = 0`, implied by
(1); if `L-1` is in `A`, `(*)` is (2); and (1) is the vertex case. I verified
the tail identity and the exact nullspace equality of the full and reduced
systems on `8` random small instances (`40` with `--wide`) and on the `L = 3`
instance.

**Proposition 4.3** is reproduced exactly: `S = 00010111001001` is primitive,
`(L-1)`-balanced (all three degree-2 offset sets, not only the pairs),
`c_S = 2 c_C` at every `(L-1)`-mer including the zero ones, `D` has eight
nonzero entries, `out_D = in_D = 0`, every constraint at `r <= L-1` holds,
`C = 0001011` is not simple (4 distinct 2-mers), and the fibre is `12` by
brute force over all `2^14` binary words. The item-1 sentence "pair-balanced
at `t = 0,1,2`, so it is `(L-1)`-balanced" is incomplete: at `L = 3` pair
balance covers `{0}`, `{0,1}`, `{0,2}` but not `{1,2}`: **R-O1T-5**.

**Section 5 item 2** is where the packet has a substantive slip. The `J*`
threshold is `(560 L/C_eff) V_v` with `C_eff = max(C_Q(Q), C')`, so a
comparison made at `C'` establishes the obstruction only when
`C_eff = C'` (`Q <= 2`); and the separating pattern at `r0 = L` is the full
window, whose base is `V^L`, not `V^{L-1}` (that is the vertex-degree base).
Exact: `560 V^{399} 400/C' = 283530.36...` and
`560 V^{400} 400/C' = 298990.72...`, both `> 400^2`; at `Q = 3`
(`C_eff = C_Q(3) = 22548731222`) `560 V^{400} 400/C_eff = 16610.48... <
400^2`. So the base-bound obstruction is specific to `C_eff = C'` and is not
uniform in `Q`: **R-O1T-2**. (Whether `J*` membership follows at larger
`C_eff` depends on the training list containing the full-window weight, a
design question this note does not settle and I do not claim.)

**Imports.** Every use is inside its audited scope: Corollary 3.3 (simple
`C`, `(L-1)`-balanced) is re-derived, and the `J*` definition, `V_v` and the
cost sentence are the audited joint-arm forms (R-O1JP-1..7). But the inputs
paragraph says the balance note "is used for the divisibility
`p/gcd(p,w) | M_t(C)(a,b)`" and no argument in the note uses it (the vertex
case is re-derived from balance, not from the divisibility): **R-O1T-4**.
The `r0`-range and Euler-fibre imports are context only as well; they are not
claimed used anywhere.

## 2. The open list (item 2) -- PASS with repair

Every remainder is labelled open and not claimed: `D = 0` in general (`r0 <=
L-1`) with R-O1P-1 cited; `TB subset J*`; `TB cap C_506`; shared-one
exclusion and length rigidity (Conjectures 5.1 and 2.3); `O1` stays
**OPEN** on `Res400`; no selector or constant changes. The one defect is the
Ledger Question, "decide `TB` (triple-balanced truths)" and "prove that some
product weight separates every triple-balanced truth": by R-TB1 and
R-O1JP-4, `TB = PB1 \ A3*` is not the triple-balanced set at larger `L` (it
also contains truths with sub-threshold triple numerators and `r0 = 3`).
**R-O1T-3** restores the definition and qualifies the triple-balanced subset
by `r0 in [4,L]`.

The honest summary's "must use the singleton-fibre or `L >= 400` hypothesis"
also omits the simplicity of `C` (`C` is simple in `PB1`), which Sec. 4.2
lists: **R-O1T-6** (wording only).

## 3. The exact finite computations (item 3) -- PASS with caveats

Rerun: `python3 docs/research/verify_506_x10_o1_tbdec.py` prints
`OK 77 checks passed` in `9.4` s at `14.6` MB peak RSS. Per block
(instrumented import of the module): `[A] 34`, `[B] 14`, `[C] 8`, `[D] 19`,
`[E] 2`; every block runs. The total is pinned (`EXPECTED_CHECKS = 77`) and
asserted (`assert CHECKS == EXPECTED_CHECKS`), though the `OK` line is printed
before the assert, so a count mismatch prints `OK` and then a traceback with a
nonzero exit: asserted, but the printed line alone is not the decision. Every
`check` failure calls `sys.exit(1)`; exceptions propagate, so no block failure
is silent.

Redundancy and vacuity caveats: `[A]` runs the same `pair_balance(S, C, L)`
three times (once per `t`, though the predicate does not depend on `t`);
`[E]`'s `hits == 0` is implied by its `tested == 0`, i.e. no candidate in the
bounds even passes balance. That stronger fact is not vacuous, and I
reproduced it independently: my own search (same bounds, different order,
pruned by the necessary letter-count condition, which I prove from the vertex
balance) examines `134804` `(C,W)` pairs and `77456` triples and finds no
balance-passing candidate. `[A]`'s vertex identity is checked only over the
support of `C`; my verifier checks all `(L-1)`-mers and it holds.

Further mutations (`37` on copies, including statement-level ones): `26`
caught. Caught examples: a changed length/`kappa`/`p | w` pin, `D` support,
the `C_506` rejection, `V`, `K`, `N`, `R0` upper, both base comparisons, the
mutated-`C`/`D`/`k`/`h` rejections, the threshold-constant mutation, the
`hits`/`tested` pins, `EXPECTED_CHECKS = 78`, a deleted check, `pair_balance`
made true, `r_balance` made true, the fibre canonicalisation removed, and
`prim` made true. Survived (`11`): `simplicity pin` (`len(cc) <= p` is trivial
where `len(cc) < p`), `D nonzero` (`check(True)`), `nullity pin` (`<=` equals
`==` here), `C_506 rejection` (`F != 2` holds at `F = 12`), `N minimality`
(`<=` holds where `<` holds), `R0 lower` (`r = 21` is weaker than `22`),
`mutated k` and `mutated h rejected` (the alternative wrong value is also
rejected), `threshold bracket` (`th < N*N` holds), and the loop-range changes
`search range` and `search length cap` (not pinned by the total). All
survivors are weakenings, equivalents on the pinned instance or range
changes; none asserts a false statement. As in every verifier of this chain,
check removals and weakenings can survive, and here range narrowing inside
`[E]` does.

## 4. The failed approaches (item 4) -- PASS with repair

All five records are present, and none of the failed arguments is used in a
proof.

* (i) `D = 0` from `out_D = 0` plus the circulation property alone: accurate.
  The `L = 3` circulation of Proposition 4.3 is a nonzero solution of the
  whole constraint system, and at `L = 3`, `C = 001` the circulation space is
  one-dimensional but the Proposition 4.1 rows kill it (both reproduced).
* (ii) The R-O1P-1 nonnegativity step: accurate; the note does not retry it.
* (iii) Bounding the full-window chain maximum by the base to reach the `J*`
  threshold: **R-O1T-2**. The base for the full window is `V^L`, not
  `V^{L-1}`, and the exact comparison is `C_eff`-dependent: it fails at
  `C_eff = C'` (`298990... > 160000`) and reverses at `C_eff = C_Q(3)`
  (`16610... < 160000`).
* (iv) The vertex-pattern arm at `r0 = L`: accurate. Every vertex numerator
  is `0` at `r0 = L` (Corollary 2.2), so the arm cannot fire.
* (v) Acyclicity of the high-degree subgraph implying `D = 0`: accurately
  refuted. At `L = 5`, `C = 00101` the high-degree subgraph has two vertices
  of out-degree `2` and no edges out of their targets (acyclic by Kahn), the
  `out = in = 0` space is one-dimensional, and its generator is supported on
  the high-degree edges: a zero-divergence flow with signs on a DAG.

## 5. Scope (item 5) -- PASS with repair

`O1` stays **OPEN**, no leaf is upgraded (`TB`, `TB cap C_506`, `r0 <= L-1`,
Conjectures 5.1 and 2.3 stay open), milestone 2 is not claimed, the noise rate
is exactly `epsilon = 1/20`, and neither the note nor its verifier contains
`axiom`, `sorry` or `admit` (no Lean file is touched). No merged statement is
contradicted except by the Ledger Question's `TB` identification
(**R-O1T-3**), which is exactly the one claim removed by an earlier audit
(R-TB1, R-O1JP-4) that this note reintroduced. The note's Theorem 2.1(6) is
consistent with the repaired Theorem 4.1 of the pair note (it does not claim
`D = 0`), and Theorem 3.3 proves a subcase of the open `r0 <= L-1` rather than
reasserting it.

## 6. The verifier (item 6) -- PASS with caveats

Rerun as in Sec. 3. Every decision is an exact equality on integers,
`Fraction`s, tuples or dictionaries of them; no substring test decides
anything, and no floating point is used. All five blocks execute, and my
independent verifier reproduces their content (the fibre count, the
circulation, the constants, the induced-graph instances) with different
algorithms. The mutations are in Sec. 3. The caveats: the `OK` print precedes
the total assert; the `[E]` search ranges are not pinned, so a narrowed range
survives; and `[A]`'s vertex identity is checked only over `C`'s support. None
of them lets a false statement pass.

## 7. The gap-map update (item 7) -- PASS with repairs

The new O1 paragraph is labelled "not independently audited" and upgrades no
label: ENTRY E10 stays `LABEL: OPEN`, `O1` stays **OPEN**. Its counts
(`77` checks pinned and asserted), constants and cross-references match the
note after two repairs: "Theorems 3.2-3.3" became "Lemma 3.2 and Theorem 3.3"
(the note has no Theorem 3.2): **R-O1T-8**; and the base-bound sentence now
carries `C_eff = C'` and both exponents: **R-O1T-2**. The `AUDIT-STATUS` is
appended to the O1 entry.

## Repairs applied (2026-12-20)

* **R-O1T-1 (Corollary 2.2 proof).** "(5) gives zero at the vertex degree" ->
  "(4)".
* **R-O1T-2 (Sec. 5 item 2, Result, failed approach (iii), gap-map
  paragraph).** The `J*` threshold is `(560 L/C_eff) V_v`; the comparison is
  stated at `C_eff = C'` and the full-window base is `V^L` (the `V^{L-1}`
  comparison is the vertex-degree one). At `C_eff = C_Q(3)` the full-window
  comparison reverses, so no uniform-in-`Q` obstruction is claimed.
* **R-O1T-3 (Ledger Question).** `TB = PB1 \ A3*` restored; the
  triple-balanced truths are qualified as the `r0 in [4,L]` subset
  (R-TB1, R-O1JP-4).
* **R-O1T-4 (inputs paragraph).** The balance note is cited, not used; "is
  used for" narrowed to "is cited for ... (context only)".
* **R-O1T-5 (Proposition 4.3 item 1).** The remaining degree-2 constraint
  `A = {1,2}` is named; pair balance alone does not cover it at `L = 3`.
* **R-O1T-6 (honest summary).** The simplicity of `C` is included in the list
  of resources a proof of `D = 0` would need, as in Sec. 4.2.
* **R-O1T-7 (Verifier section `[D]`).** "a mutated `(L-2)`-mer" ->
  "a repeated `(L-2)`-mer (`00101` against `0011`)".
* **R-O1T-8 (O1 gap-map paragraph).** "Theorems 3.2-3.3" -> "Lemma 3.2 and
  Theorem 3.3".

## Verifier

`python3 docs/research/verify_506_x10_o1_tbdec_audit.py` (`806` checks,
`--wide` `2218`; `--no-mut` skips block `[F]`; about `4` min with the
mutations, `2` s without, `16` MB peak RSS) checks independently and exactly:
`[A]` the `L = 3` instance (full balance, full support, brute-force fibre,
non-simplicity); `[B]` Lemma 3.2/Theorem 3.3 on `342` simple cycles and the
three Remark 3.4 instances (`638` with `--wide`); `[C]` Proposition 4.1 on the
instance and random exact instances; `[D]` the `L = 400` constants from the
substitution matrix, `K`, the vertex threshold `N`, `R0 = 22`, `C_Q(1..3)`
and the comparisons at `C'` and at `C_eff(Q=3)`; `[E]` an independent bounded
search; `[F]` `37` mutations of the packet verifier. It checks no analytical
proof.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1T-1-R-O1T-8 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**.

# Independent audit of `x10-o1-r05-506.md`: the `r0 = 5` analogue, the `TB` reduction and the exact difference-level certificate (#506, milestone 2, leaf O1, gap-map entry E10)

Status: **independent audit; PASS with repairs R-O1R5-1-R-O1R5-4, applied on
this audit branch to [x10-o1-r05-506.md](x10-o1-r05-506.md); no Lean; no
manuscript change.** Session 50, 2026-12-22, audit branch
`research/506-s50-o1r05audit-20261222`, based on the target branch
`origin/research/506-s50-o1r05-20261222` at `7fada52a` with
`origin/optimal-noisy` at `1358a5da` merged first (it was already an
ancestor). Exactly `epsilon = 1/20` symmetric substitution; no other noise
rate. Milestone 2 is **not** claimed, no general lower bound is proved, and
leaf O1 stays **OPEN** on `Res400` (ENTRY E10 stays `LABEL: OPEN`).

Target note: [x10-o1-r05-506.md](x10-o1-r05-506.md) and its exact verifier
[verify_506_x10_o1_r05.py](verify_506_x10_o1_r05.py).

Independent verifier written for this audit (no code reuse):
[verify_506_x10_o1_r05_audit.py](verify_506_x10_o1_r05_audit.py) (`8307`
exact checks with a pinned total, about `34` s and `16` MB peak RSS, standard
library only, exact integers, no floating point in any decision, every block
failure fatal). It uses an independent representation (a length-`9` word is
the integer bit vector `sum_j w[j] 2^j`; the prefix is `e & 255`, the suffix
`e >> 1`), computes marginals by tensor contraction instead of pattern
matching, checks support connectivity by union-find instead of BFS, and runs
two mutation blocks (certificate predicates and temporary copies of the
packet verifier source).

Inputs consulted on `origin/optimal-noisy` (tip `1358a5da`), each import
checked against its source in repaired form: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(scope lock); the O1 and E10 entries of [m2-gap-map-506.md](m2-gap-map-506.md)
with every `AUDIT-STATUS`;
[x10-o1-r04-506.md](x10-o1-r04-506.md) with
[x10-o1-r04-506-review.md](x10-o1-r04-506-review.md) (R-O1R4-1..4);
[x10-o1-s401-506.md](x10-o1-s401-506.md) with
[x10-o1-s401-506-review.md](x10-o1-s401-506-review.md) (R-O1S4-1..5);
[x10-o1-petals-506.md](x10-o1-petals-506.md) with
[x10-o1-petals-506-review.md](x10-o1-petals-506-review.md) (R-O1PE-1..5);
[x10-o1-upper2-506.md](x10-o1-upper2-506.md) with
[x10-o1-upper2-506-review.md](x10-o1-upper2-506-review.md) (R-O1UP-1..7);
[x10-o1-struct-506.md](x10-o1-struct-506.md) with
[x10-o1-struct-506-review.md](x10-o1-struct-506-review.md) (R-O1ST-1..8);
[x10-o1-jointw-506.md](x10-o1-jointw-506.md) with
[x10-o1-jointw-506-review.md](x10-o1-jointw-506-review.md) (R-O1JW-1..7);
and the earlier O1 notes the target imports from,
[x10-o1-share-506.md](x10-o1-share-506.md) (R-S1..8),
[x7-o1-r0-506.md](x7-o1-r0-506.md) (R-r0-1..6),
[x10-o1-l5-506.md](x10-o1-l5-506.md) (R-L5-1..4),
[x10-o1-rig-506.md](x10-o1-rig-506.md) (R-O1R-1..6),
[x10-o1-pair-506.md](x10-o1-pair-506.md) (R-O1P-1..3),
[x7-o1-tb-506.md](x7-o1-tb-506.md) (R-TB1..7),
[x7-balance-506.md](x7-balance-506.md) with its audit.
Only repaired forms are used below.

## 0. Verdicts

| # | Packet item | Audit verdict |
|---|---|---|
| 1 | The `r0 = 5` statement: exact range, side conditions, proof line by line, or the exact counterexample; every constant | **PASS with repairs** R-O1R5-1 (Corollary 1.2 proof: the `r0 <= L` bound is definitional, not the `PB1` import) and R-O1R5-4 (the `p = 401, L = 400` coverage sentence is narrowed to `p = 401`). `FS(5)` is exact and stays **OPEN**; Lemma 1.1 and the whole `L = 9` certificate are re-derived |
| 2 | The general pattern if stated: labelled open unless proved | **PASS**: Sec. 4 proves no general pattern, and verdict row 6 labels it "No general pattern proved"; the certificate method is described as finite linear feasibility, not an impossibility |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part with own code | **PASS**: the packet verifier reruns green at `4272` pinned checks; my independent verifier recomputes the entire certificate (`C`, `E`, every marginal, the short separation, `c_S`) and every pinned constant |
| 4 | Imports at their audited scope, repaired form; no claim removed by an earlier audit reintroduced | **PASS with repairs** R-O1R5-2 (the two-petal `r0 <= L-1` row is narrowed to Corollary 5.2's scope) and R-O1R5-3 (the `C'` citation is completed); `r0 <= L-1` appears only as **OPEN** (R-O1P-1), `r0 in [4,L]` only for triple-balanced truths (R-TB1), `TB = PB1 \ A3*` is kept, and the full-span `r0 = 3` refutation is not reused |
| 5 | The failed approaches recorded, not used | **PASS**: the four Ledger records are consistent with the proofs and none is used |
| 6 | Scope: O1 OPEN on `Res400`, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`, no new axiom/sorry/admit | **PASS**: ENTRY E10 stays `LABEL: OPEN`; no `axiom`, `sorry` or `admit`; only `epsilon = 1/20` |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing (not substring), non-vacuous; at least 10 further mutations including statement-level | **PASS**: `TOTAL = 4272` is asserted at the end, `check` raises, every decision is an exact integer/set comparison, and my independent verifier reproduces every datum; `16` certificate mutations and `16` packet-source mutations are all caught |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS**: every number, constant and open label of the appended O1 paragraph matches the note; it is labelled "not independently audited"; `E10` is untouched and no label is upgraded; an `AUDIT-STATUS` is appended |

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1R5-1-R-O1R5-4 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**.

## 1. The `r0 = 5` statement (item 1) -- PASS with repairs R-O1R5-1, R-O1R5-4

**The statement.** Definition 1.1 is the audited full-span notion at degree
`r0` (`span A = max A - min A = L-1`, equivalently `q = L - span A = 1`), and
Definition 1.2 (`FS(5)`: every `S in PB1` with `r0 = 5` has a separating
`5`-set of span `L-1`) is the exact `r0 = 5` analogue of `FS(4)` of
[x10-o1-r04-506.md](x10-o1-r04-506.md) Definition 1.2. It is correctly
distinguished from "`r0 = 5` for every `TB` truth" and from "every `TB` truth
has `r0 <= 5`". `FS(5)` is labelled **OPEN** and is not confused with a
`C_506` statement. Since an offset set is a subset of `[0,L-1]`, `r0 = 5`
already forces `L >= 5`; for `L < 5` the statement is vacuous. The note does
not say this, but nothing depends on it.

**Lemma 1.1 (proved here).** Correct, line by line. `r0(S,C) = 5` means
`T_A(S) = (h/p) T_A(C)` for every `|A| < 5`, in particular at degrees `2` and
`3`; that is exactly triple balance. For a triple pattern `P`,
`N_P = |p d_h(P) - e_P h| = 0` because `d_h(P) = (h/p) e_P`. Since
`A3*` requires `N_P^2 >= 560 Var_P L/C'` with a strictly positive right side
(`Var_P = 9 alpha^6/(L-t) + 1/4 > 0`, `L - t >= 1`), `S` is not in `A3*`, and
with `S in PB1` this gives `S in TB = PB1 \ A3*` ([x7-o1-tb-506.md](x7-o1-tb-506.md)
Definition 1.1, Sec. 1.4, R-TB1). No removed claim is used.

**Corollary 1.2 (imported audited).** The mathematical content is
[x10-o1-r04-506.md](x10-o1-r04-506.md) Corollary 2.3 in its audited form
(R-O1R4-1..4, in particular R-O1R4-4 for the empty word in the rotation
proof): a triple-balanced equal-length two-petal truth in the range
`L >= 2p/3 + 1` is a rotation and is balanced at every offset set, so its
`r0` is infinite (written `r0 > L`). The conclusion of the corollary is then
immediate. The proof as written attributed the contradiction
`r0 = 5 <= L` to the audited `r0 <= L` for `PB1`
([x7-o1-tb-506.md](x7-o1-tb-506.md) Corollary 4.3, R-TB1), but Corollary 1.2
is stated for an arbitrary two-petal truth, not only a `PB1` truth, so that
import is not available. The missing step is one line: `|A| <= L` for every
offset set, so a finite `r0` is at most `L`. **R-O1R5-1** replaces the
citation and the statement is unchanged.

**R-O1R5-4.** "At the span-`3` parameters `p = 401`, `L = 400`, Corollary 1.2
covers every equal-length two-petal truth" is too broad read literally: the
corollary covers the equal-length case when `p` is prime and
`L >= 2p/3 + 1`, which at `L = 400` holds for `p = 401` but not for every
prime `p` (e.g. `p = 599`). The sentence is narrowed to the `p = 401` case
that the paragraph is about.

**Theorem 2.1 (exact certificate).** Every datum and every constant is
reproduced by my independent verifier. `L = 9`; `C` is a `256`-bit circular
word whose `256` length-`8` vertices are distinct and exhaust all `2^8`
vertices (a Hamiltonian cycle of the binary de Bruijn graph `B(2,8)`) and
whose `256` length-`9` windows are distinct. `E` is a `512`-entry integer
window function with `gcd(E) = 1`, `sum E = 0`, `min E = -263782109575`,
`max E = 269967216868`, `256` negative, `35` zero and `221` positive entries;
`E` is a circulation at every one of the `256` vertices; every marginal of
order `1,2,3,4` vanishes (`2850` exact values); every full-span `5`-marginal
vanishes (`35` offset sets, `2^5` patterns, `1120` exact values; `C(7,3)=35`);
the negative support of `E` is exactly the edge set of `C` and `E >= 0` off
`C`; the short `5`-set `A0 = (0,1,2,3,4)` with pattern `00000` has
`T_{A0}(E) = 7252674016` and `T_{A0}(C) = 8`. With
`m = 263782109575` and `h = 256 m = 67528220051200`, the vector
`c_S = E + m 1_C` is nonnegative, has total `h`, is a circulation, is
supported on a connected graph meeting all `256` vertices, has `476`
positive edges and exactly one zero `C` edge (the unique `C` edge where
`E = -m`). Hence an Euler circuit `S` exists with window multiset `c_S`.
By linearity `T_A(S) = T_A(E) + m T_A(C)`: at `|A| <= 4` and at full-span
`5`-sets this equals `(h/p) T_A(C)` with `h/p = m`, so `S` is balanced there;
at `A0` it is `8m + 7252674016 = 2117509550616 != 2110256876600 = 8m`, so it
separates. Therefore `r0(S,C) = 5` and every separating `5`-set has span
`<= L-2 = 7`. The Euler circuit exists by the directed Euler theorem
(balanced and connected). The note correctly does not claim `S in C_506` or a
singleton fibre. The certificate is a finite statement about circular words
and exact balance, and it is not `FS(5)`.

## 2. The general pattern (item 2) -- PASS

Section 4 states no general pattern and proves none. It describes the
certificate method as a finite linear-feasibility construction (an integer
circulation `E` annihilating the marginals below `r` and the full-span
`r`-sets, with negative support a simple cycle, then a multiple of `C` for
nonnegativity and connectivity), notes that it does not encode the
singleton-fibre condition, and says that a finite search for certificates is
not a proof of non-existence at any `r`. Verdict row 6 says "No general
pattern proved". The three `C_506` routes are labelled **OPEN**. Nothing
here is presented as proved, so the open/proved labels are correct.

## 3. Every exact computation (item 3) -- PASS

`python3 docs/research/verify_506_x10_o1_r05.py` prints
`4272 checks passed (pinned total 4272)` and `OK` (about `1.4` s here; the
note says about `1.3` s, a load-dependent timing).

My independent verifier prints `8307 checks passed (pinned total 8307)` and
`OK` (about `34` s, `16` MB peak RSS, well inside the `1.5` GB and `20` min
budget). It shares no code with the packet verifier and recomputes, in its
own bit-vector representation with tensor-contraction marginals and
union-find connectivity, every item listed in Sec. 1 above: the `C` cycle and
its Hamiltonicity, the circulation of `E`, all `2850` order-`<= 4` and
`1120` full-span `5` marginals, the short marginal, the sign support, `m`,
`h`, the nonnegativity, connectivity and circulation of `c_S`, the `476`
positive edges and the one zero `C` edge, and the balance of `c_S` against
`C` at every degree `<= 4` and every full-span `5`-set. Every pinned value
agrees with the packet verifier.

## 4. Imports (item 4) -- PASS with repairs R-O1R5-2, R-O1R5-3

Each import row is used at its audited, repaired scope:

* **`r0` range.** `r0 <= L` and `r0 in [4,L]` only for triple-balanced truths
  from [x7-o1-tb-506.md](x7-o1-tb-506.md) Corollary 4.3 (R-TB1); `3 <= r0`
  in general from [x10-o1-pair-506.md](x10-o1-pair-506.md) Corollary 4.2
  (R-O1P-1, which also records `r0 <= L-1` as **OPEN**). Correct, and the
  triple-balanced qualifier is kept.
* **`TB` definition.** `TB = PB1 \ A3*` with `A3*` the triple-active part
  ([x7-o1-tb-506.md](x7-o1-tb-506.md) Sec. 1.4, R-TB1..7). Correct.
* **Equal-length rotation.** Theorem 2.1, Corollaries 2.2-2.3 of
  [x10-o1-r04-506.md](x10-o1-r04-506.md), audited R-O1R4-1..4 (R-O1R4-4 is
  the empty-word case). Correct.
* **Two-petal reduction.** [x10-o1-share-506.md](x10-o1-share-506.md)
  Theorem 4.3 (R-S3: item (2) is stated under triple balance),
  [x7-o1-r0-506.md](x7-o1-r0-506.md) Theorem 3.5 (R-r0-1 the `m2` factor,
  R-r0-2 the singleton sentence only for `m = 1` or `m2 = 1`), and
  [x10-o1-l5-506.md](x10-o1-l5-506.md) Lemma 1.1 (the balance algebra).
  Correct for the algebra actually used.
* **Shared-one exclusion.** Still **CONJECTURE** 5.1 of
  [x10-o1-share-506.md](x10-o1-share-506.md); proved only at `L = 3, 4`
  ([x10-o1-l5-506.md](x10-o1-l5-506.md) Theorem 2.1, R-L5-1..4). Correct.
* **Length rigidity.** Theorems 2.1-2.2 of
  [x10-o1-rig-506.md](x10-o1-rig-506.md) (R-O1R-1..6 do not change these
  statements); the general `L >= 5` case is Conjecture 2.3 and stays open.
  Correct.
* **Two-petal `r0`.** The row said "every two-petal truth has `r0 <= L-1`",
  but [x10-o1-s401-506.md](x10-o1-s401-506.md) Corollary 5.2 as repaired
  (R-O1S4-1..5, in particular R-O1S4-2) is stated for `S in C_506` with
  edge-disjoint petals. **R-O1R5-2** narrows the row; the note only cites it
  as not deciding the remaining routes, so no proof changes.
* **Branch constants.** `C' = 1252698796` is not in the cited `x7-q3`
  sections; it originates in [x7-residual-506.md](x7-residual-506.md) Sec. 1
  and is audited in [x7-residual-audit-506.md](x7-residual-audit-506.md)
  (`K' = 2^14`, `C'` least with slack exactly `16`). **R-O1R5-3** completes
  the citation. `C_Q(Q)`, `Qmax = 1021` and `C = 2^4149` are the `x7-q3`
  imports (R1-R5).

No claim removed by an earlier audit is reintroduced. `r0 <= L-1` appears
only as **OPEN** (R-O1P-1); the invalid vertex-circulation nonnegativity
argument is not retried; `r0 in [4,L]` carries the triple-balanced qualifier;
`TB = PB1 \ A3*` is kept (R-TB1, R-O1JP-4); the full-span `r0 = 3`
conjecture is not reused (R-O1SP-1..3); and no shared-one equal-`(2,3)` pair
is used as a witness.

## 5. Failed approaches (item 5) -- PASS

The four Ledger records are accurate and none is used: (i) the direct
integer search at `L = 7` and `L = 8` (infeasible or timed out on tested
cycles; finite evidence only); (ii) the `L = 9` mixed-integer program killed
by `SIGKILL` (the certificate was reconstructed by exact linear algebra
instead); (iii) the `r0 <= L-1` vertex-circulation argument, invalid under
R-O1P-1 and not retried; (iv) the shared-one equal-length pair as a
two-petal witness, not retried (it is absent from the searched universes and
excluded in the covered range by Corollary 2.2). The proofs use none of
them: Theorem 2.1 is the exact certificate, and the only `r0 <= L-1`
statements are the audited two-petal theorem (R-O1R5-2) and the open label.

## 6. Scope (item 6) -- PASS

`O1` stays **OPEN** on `Res400`; ENTRY E10 stays `LABEL: OPEN`; no leaf is
upgraded (`FS(5)`, a `C_506` truth at `r0 = 5`, `TB cap C_506`, `r0 <= L-1`
R-O1P-1, shared-one exclusion and length rigidity all stay open); milestone 2
is not claimed; exactly `epsilon = 1/20` appears and no other rate; no
general lower bound is claimed; and there is no `axiom`, `sorry` or `admit`
in the note or the verifier (exact word scan).

## 7. The verifier (item 7) -- PASS

The packet verifier pins its total (`TOTAL = 4272`, asserted at the end),
`check` raises immediately so every block failure is fatal, and every
decision is an exact equality on integers, tuples or sets -- there is no text
parsing and no substring test. It is non-vacuous: my independent verifier
reproduces every datum it asserts. Its `[G]` block runs `11` semantic
mutations plus one assertion that a full-span set does not separate.

My audit verifier tries `16` further certificate mutations (including
statement-level ones); all are caught:

| Mutation | Result |
|---|---|
| `[H-1]` a `C` edge weight set to zero keeps the negative support | caught |
| `[H-2]` one moved `E` entry is a circulation | caught |
| `[H-3]` swapped `E` entries are a circulation | caught |
| `[H-4]` `E` is nonnegative | caught |
| `[H-5]` the negative support is a strict subset of `C` | caught |
| `[H-6]` a different `256`-set is the negative support | caught |
| `[H-7]` `E` positive count `220` | caught |
| `[H-8]` `H = 255 M` | caught |
| `[H-9]` `T_{A0}(C) = 9` | caught |
| `[H-10]` `T_{A0}(E) = 7252674017` | caught |
| `[H-11]` some `4`-set separates | caught |
| `[H-12]` some full-span `5`-set separates | caught |
| `[H-13]` the short `5`-set vanishes | caught |
| `[H-14]` every `5`-set is balanced | caught |
| `[H-15]` `M-1` keeps nonnegativity and one zero edge | caught |
| `[H-16]` `c_S` total is `2H` | caught |

It also mutates `16` copies of the packet verifier source; every one is
rejected by the intended assertion: `[A]` min `E`, max `E`, sum `E`, `gcd`,
negative count, zero count, distinct `C` vertices; `[D]` the full-span count;
`[E]` `SHORT_E`, `SHORT_C` and the flipped `C` short comparison; `[F]` the
`c_S` positive count, the one-zero-`C`-edge count and `H = 256M`; a no-op
`E_circ[nonloop] += 0` is rejected by the inner `must_fail` ("MUTATION
SURVIVED"); and the pinned total `4272 -> 4273` is rejected by the final
assertion.

As in every verifier of this chain, a same-count weakening (replacing a
check by a tautology) can survive; the pinned total catches deletions and
duplications but not a same-count weakening. This is a coverage limitation,
not a false statement, and the packet's declared semantic mutations do not
have that form.

## 8. The gap-map update (item 8) -- PASS

The appended O1 paragraph "Progress, not a closure (2026-12-22, O1 `r0 = 5`
analogue packet)" is accurate against the note: `FS(5)` defined and **OPEN**;
Lemma 1.1; the equal-length two-petal exclusion in the covered range; the
exact `L = 9` difference-level refutation with the `512` `9`-mers, the
Hamiltonian `256`-cycle, the negative support `C`, the vanishing marginals of
order `<= 4` and full-span `5`, the short `(0,1,2,3,4)`/`00000` separation
`7252674016` against `8`; `m`, `h = 256m`; `c_S` nonnegative connected
circulation; `r0(S,C) = 5`; not in `C_506`; the three open routes; and the
unchanged open list. It is labelled "not independently audited" (true before
this audit), keeps `TB cap C_506`, `r0 <= L-1` (R-O1P-1), the shared-one
exclusion and length rigidity **OPEN**, and upgrades no label: ENTRY E10 is
untouched at `LABEL: OPEN`. An `AUDIT-STATUS` is appended to the O1 entry.

## 9. The note's Ledger, row by row

* **Question.** Matches the packet: `r0 = 5` analogue under the #506 scope
  lock, O1/E10, exactly `epsilon = 1/20`, neither `h` nor `B` known,
  uniform in `B >= L`, `O(nL)`. The exact statement and the obstruction
  documentation are given.
* **Result.** (1) `FS(5)` defined and undecided; Lemma 1.1; Corollary 1.2
  (after R-O1R5-1/4). (2) The difference-level refutation at `L = 9` with
  the exact certificate (Theorem 2.1), explicitly not a `C_506` statement.
  (3) The three routes to a `C_506` witness all need open statements, and no
  general `r0` pattern is proved. Every clause holds; nothing is overstated.
* **Epistemic class.** Correct: new analytical proofs modulo the audited
  imports, an exact finite certificate for the computed data, and explicitly
  labelled open statements. It is not a Lean result and nothing is upgraded.
  (The note's "not independently audited" predates this review.)
* **Assumptions.** Correct: the #506 benchmark and scope lock, exactly
  `epsilon = 1/20`, oriented uniform-start reads of common length `L`,
  `N*` knows `B` but not `h`, the audited imports at their scopes, fixed
  `Q <= 1021` with `C = 2^4149`.
* **Evidence.** Correct: the proofs of Secs. 1-4 and the exact computations
  of the packet verifier, independently reproduced by my audit verifier.
* **Failed approaches.** Accurate and unused (Sec. 5 above).
* **Recommended next packet.** (a) the independent audit -- done by this
  review; (b) the shared-one exclusion at `p, q >= L`, or length rigidity;
  (c) `TB cap C_506`; (d) a decision of the `L = 8` feasibility question
  rather than a blind extension. All remain reasonable and open.
* **Branch and commit.** `research/506-s50-o1r05-20261222`, based on
  `origin/optimal-noisy` at `1358a5da`, signed commit `7fada52a` (verified
  signature by the repository key, author and committer Otto Jung, with the
  agent co-author trailer). Correct. This audit branch is
  `research/506-s50-o1r05audit-20261222`, based on `7fada52a` with
  `origin/optimal-noisy` at `1358a5da` merged first.

## Repairs applied on this branch

* **R-O1R5-1 (Sec. 1.2, Corollary 1.2 proof).** The contradiction
  `r0 = 5 <= L` is justified by the definitional bound `|A| <= L` for
  `A subset [0,L-1]`, not by the audited `r0 <= L` for `PB1` (which does not
  apply to an arbitrary two-petal truth). The statement is unchanged.
* **R-O1R5-2 (Sec. 1.3, two-petal `r0` import row).** "every two-petal truth
  has `r0 <= L-1`" is narrowed to the scope of [x10-o1-s401-506.md](x10-o1-s401-506.md)
  Corollary 5.2 as repaired: `S in C_506` with edge-disjoint petals. The row
  is not used as a proof step.
* **R-O1R5-3 (Sec. 1.3, branch-constants import row).** `C' = 1252698796` is
  cited from its origin [x7-residual-506.md](x7-residual-506.md) Sec. 1 and
  [x7-residual-audit-506.md](x7-residual-audit-506.md), in addition to the
  `x7-q3` sources for `C_Q(Q)`, `Qmax` and `C = 2^4149`.
* **R-O1R5-4 (Sec. 1.2, after Corollary 1.2).** "covers every equal-length
  two-petal truth" at `p = 401`, `L = 400` is narrowed to `p = 401`; for a
  general prime `p` the hypothesis is `L >= 2p/3 + 1`.

No repair changes a proved theorem, a branch, a selector or a constant,
upgrades a label, or completes a milestone.

## Verifier

`python3 docs/research/verify_506_x10_o1_r05_audit.py` (`8307` checks,
pinned total, about `34` s, `16` MB peak RSS) checks independently and
exactly: `[A]` the `C`/`E` data, the encoding bijection, the Hamiltonian
`C` cycle and every pinned range, sum, gcd and sign count; `[B]` the
circulation at all `256` vertices; `[C]` all `2850` order-`<= 4` marginals by
tensor contraction; `[D]` all `1120` full-span `5` marginals and the `35`
sets; `[E]` the short separating marginal and the exact values `8`,
`7252674016`, `2117509550616`, `2110256876600`; `[F]` the sign support,
nonnegativity, total, `476` positive edges, one zero `C` edge, circulation
and union-find connectivity of `c_S`; `[G]` the balance of `c_S` against `C`
at every degree `<= 4` and every full-span `5`-set, the separation at `A0`,
the minimal separating degree `5`, the maximal separating span `<= L-2`, and
the exact table counts; `[H]` `16` certificate mutations; `[I]` `16`
mutations of the packet verifier source. It checks no analytical proof; its
exhaustive statements are complete only for the stated bounds.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1R5-1-R-O1R5-4 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**.

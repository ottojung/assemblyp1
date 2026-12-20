# Independent audit of `x10-o4-slice-506.md`: the `RES \ H_R1` slice piece, the excess bound, the `E <= 1` class and the pair-statistics collision (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **independent audit; PASS with repairs R-O4SL-1--R-O4SL-7**
(applied on this audit branch; the repaired note is unaudited). O4 stays
**OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf
is upgraded and milestone 2 is not complete. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Session 50, 2026-12-20, branch `research/506-s50-o4sliceaudit-20261219`,
based on `origin/research/506-s50-o4slice-20261219` (`ffa31c16`) with
`origin/optimal-noisy` (`268fcbd4`) merged first on this branch. I did not
write the audited note and I did not reuse its verifier code: my verifier is
[verify_506_x10_o4_slice_audit.py](verify_506_x10_o4_slice_audit.py)
(standard library only, exact integers and `Fraction`s, written from the
definitions).

Audit target: [x10-o4-slice-506.md](x10-o4-slice-506.md) at
`origin/research/506-s50-o4slice-20261219` (`ffa31c16`, signed commits
`221bf2e5` and merge `ffa31c16`), companion verifier
[verify_506_x10_o4_slice.py](verify_506_x10_o4_slice.py), and the O4/E22
entries of [m2-gap-map-506.md](m2-gap-map-506.md).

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
| 1 | Lemma 4.1 and the `E = O(1)` candidate generation | **PASS**. The BEST argument is correct: `|C(T)| <= t_w prod (d_v-1)! <= E! 2^E`, with each step proved (`t_w <= prod d_v`, `prod (d_v-1)! <= E!` by the multinomial integrality, `prod d_v <= 2^E` by `1+x <= 2^x`). The support of `G10(T)` is strongly connected because `S` is a closed walk using every edge. My verifier checks the two inequalities and `#classes <= E! 2^E` on every Eulerian multigraph with `E <= 2` on `<= 3` vertices and `<= 6` edges, and on the binary census `L = 10..14`. |
| 2 | The `E <= 1` class; Theorem 3.4 via Lemma 3.3; the whole-read front end at `T22`; every constant | **PASS with repairs R-O4SL-4, R-O4SL-5**. Theorem 3.4 and Lemmas 3.1/3.2 are correct, and `Q1 = 1581186115547/3840000000000 < 1/2`, `p = 6131066257801/10240000000000 > 1/2`, `p + Q1 < 11/10 < 2p` and the four Bernstein coefficients `>= 1/280` all reproduce exactly (my verifier checks them at the worst admissible means, not just at the displayed points). `T22 <= 28000 L(u+ln L)` and `T22 <= 3x10^12 N*` reproduce on a grid with a rigorous range-reduced `ln` bracket, and so does the gate actually needed by check_22, `T22(u+1) <= 3x10^12 N*(u)`. Lemma 3.3's proof fixed an arbitrary edge but BEST's root is the edge's tail (R-O4SL-4); the mean of the per-read count is `mu(U)`, not `mu(U) L` (R-O4SL-5). |
| 3 | Theorem 5.1: the exact collision at `L = 2000` | **PASS with repair R-O4SL-1**. See Section 4.3 for exactly what was verified. The construction's statistics equality is correct for every `L >= 2000`; the membership is verified at `L = 2000` (and `L = 4000` under `--long`, and the statistics at `L = 1000`). One displayed pair formula was wrong (R-O4SL-1); the theorem's conclusion is not affected. |
| 4 | Scope of the collision: a method class, and `(H-List)` alone | **PASS with repair R-O4SL-2**. The collision refutes every method whose data are the `9`-mer spectrum, the `10`-mer multiset and pair counts at any lags; it does not refute `(H-List)` and does not close the leaf, and the note says so (Remark 5.1b). Lemma 4.2's arithmetic was wrong (R-O4SL-2): at `n = O(L polylog L)` the cost allows `M = O(L polylog L)`, not only `M = O(1)`. |
| 5 | The tag-`22` certificate interface | **PASS with repair R-O4SL-3**. `check_22` is fixed, deterministic, length-blind and `O(nL)` (the step-5 enumeration is capped at `W_max = 48001 nL` edge steps; step 3 is `O(L^2) = O(nL)` at `n >= L`). `(P-complete)` holds on separating subclasses once the enumeration is required to complete. `(P-sound)` is proved only for `E(T_S) <= 1`; the general `H_10` clause used Lemma 3.2 outside its hypothesis and stays **OPEN** (exact mean-level counterexample `S = A^{1999}C`, `U = A^9G`). |
| 6 | The multigraph census and the 9-mer-excess correction | **PASS**. The excess used is `E = L - |supp D_9(S)|` and the census computes it from the prefix out-degrees of the `10`-mer multiset, so the check is genuinely about the 9-mer excess; `E(T) = L - |supp T| <= E` is asserted for every group. My independent census reproduces every reported number: group counts `99, 186, 335, 630, 1161` and `E = 1` counts `0, 10, 6, 18, 36` at `L = 10..14`, and `18` `E = 1` multigraphs. |
| 7 | Failed approaches recorded, not used | **PASS with repair R-O4SL-2**. Pair-only separation is refuted by the collision (used only as a refutation); spectrum-only and transition-only are imported refutations; `(H-List)` is not used as a closure and the note keeps the piece open; the `E <= 1` route is not used as a closure and no `L >= 400` instance is claimed (`{E <= 1} cap RES \ H_R1` nonemptiness at `L >= 400` remains open). The `(H-List)` cost reason was repaired (R-O4SL-2); the pair-only obstruction remains. |
| 8 | Scope | **PASS**. O4 and E22 stay OPEN, `(Info-Upper)` stays a conjecture, no leaf is upgraded, milestone 2 is not claimed complete, no claim removed by an earlier audit is reintroduced (in particular the `(MI)`/`(D1)` law-line constants do not reappear and the `Psi_U` guard route is not used), exactly `eps = 1/20`, and there is no axiom, `sorry` or `admit` in the note or the verifier. |
| 9 | The verifier | **PASS with repairs R-O4SL-6, R-O4SL-7**. Rerun: `8122` checks in 18.7 s (default), `8133` with `--mutations` (25.8 s), `8122` with `--long` (37.4 s). The counts are now pinned and asserted (R-O4SL-7). Every block failure is fatal. `[A]`-`[E]` are genuine exact computations, but `[F]` is a list of substring pins: `15` of `20` statement-level mutations of the note survive it (Section 4.9). The exact parsing is supplied by my verifier, not by the author's. Item 4's `L = 1000` parenthetical overstated what the verifier checks (R-O4SL-6). |
| 10 | The gap-map update | **PASS**. The author's paragraph is labelled **unaudited**, cites the note, keeps O4 and E22 OPEN and upgrades no label. Its `(P-sound)` summary is now corrected by R-O4SL-3 in the audit paragraph, and the audit adds the `AUDIT-STATUS` below. |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4SL-1-R-O4SL-7 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

## 1. What I read, what I imported, what I re-derived

I read the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
the O4 and E22 entries of [m2-gap-map-506.md](m2-gap-map-506.md), the target
note and its verifier, and the merged sources it cites:
[x10-decoder-506.md](x10-decoder-506.md) Sections 2, 6.2 and 7,
[x10-o4-dec-506.md](x10-o4-dec-506.md) with its
[review](x10-o4-dec-506-review.md) (R-O4D-1--R-O4D-7 in force),
[x10-res-506.md](x10-res-506.md) Sections 2 and 7 with its
[audit](x10-res-audit-506.md) (F1-F15),
[composition3-promise-506.md](composition3-promise-506.md) Sections 1-3,
[shared-verify-composition-506.md](shared-verify-composition-506.md) Section 2,
[x10-anchor-506.md](x10-anchor-506.md) Section 2 and the E22 definitions of
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Sections 2 and 5.2
with the [reaudit](full-read-bl-anchor-reaudit-506.md), and the near-periodic
home class of [near-periodic-final-506.md](near-periodic-final-506.md).
I re-derived every new statement of the target from the read law and the
quoted imports; no unaudited statement is used as a premise in my checking.
My verifier is a fresh implementation (integer-coded words, dict-based
multisets, a regex statement parser); it shares no code with the target's.

## 2. The Result section, claim by claim

| Result bullet | Verdict | Detail |
|---|---|---|
| The piece, exactly (Section 1, imported) | PASS | `RES \ H_R1 = H_T u R_res` is x10-res Section 7 (audited, F10/F12 repairs in force); `H_T` is the 9-mer-singleton part, closed by tag `13`, and `R_res` is the repeated-9-mer part, OPEN. The E22 quote is verbatim after whitespace normalization and the entry is `LABEL: OPEN`. |
| The excess bound (Lemma 4.1) | PASS | Correct, with the BEST steps as in the verdict table; finite census in my `[B]`/`[C]`. The consequence `E = O(log L/log log L) => L^{O(1)}` candidates is correct arithmetic (`E! <= E^E`). |
| The `E = 1` class (Theorem 3.4) | PASS with R-O4SL-4 | Lemma 3.3 is true; its displayed BEST root needed the explicit choice of an edge out of `t`. The `E = 0` functional case is correct. |
| The front end (Lemmas 3.1, 3.2) | PASS with R-O4SL-5 | The false-window bound, the exact constants, the union bound and the `T22` gate reproduce; the per-read mean in the proof was mislabelled. |
| The collision (Theorem 5.1) | PASS with R-O4SL-1 | All statistics verified independently at `L = 2000`; membership verified from the recorded definitions (Section 4.3); one displayed pair formula corrected. |
| Separation cost (Lemma 4.2) | PASS with R-O4SL-2 | `O(MKL) = O(nL)` iff `MK = O(n)`; the `M = O(1)` consequence was wrong. |
| The certificate interface (Section 6) | PASS with R-O4SL-3 | `O(nL)`, deterministic, length-blind; `(P-complete)` needs the enumeration bound; `(P-sound)` is proved only for `E(T_S) <= 1`. |
| What remains (Section 7) | PASS | The four items are the honest remainder; item 3 records the `E <= 1` intersection as open at `L >= 400`, and item 4 keeps the `B > L` bookkeeping open. |

## 3. The Ledger, row by row

| Ledger row | Verdict | Detail |
|---|---|---|
| Question | PASS | The O4/E22 question at exactly `eps = 1/20`, with the class, guards and `O(nL)` target stated. |
| Result | PASS with R-O4SL-1, R-O4SL-2, R-O4SL-3 | It summarizes the actual content; after the repairs the certificate sentence is narrowed to `{E(T_S) <= 1}` and the lister-size claim to the `O(n)` budget. |
| Epistemic class | PASS | "Analytical research note ... not Lean-checked; unaudited" was accurate at the target commit; this audit is independent and the note is still not Lean-checked. |
| Assumptions | PASS | Exactly `eps = 1/20`; #506 scope lock; slice `B = L`, `L >= 400`; `u >= 3`; Definition P/V; imports at their audited scopes. |
| Evidence | PASS with R-O4SL-7 | Sections 3-6 are the proofs; the verifier's `[A]`-`[E]` are exact; its `[F]` is weak (Section 4.9). |
| Failed approaches | PASS with R-O4SL-2 | The four recorded refutations are real; the `(H-List)` cost reason is corrected. |
| Recommended next packet | PASS | It names the right next steps (a non-pair separating family, the `E <= 1` intersection, the `B > L` bookkeeping). |
| Branch and commit | PASS | The branch is correct; the note cites `880ac1be` as base, historical since the target merged a later `optimal-noisy` at `ffa31c16`. |

## 4. The mathematical audit

### 4.1 Lemma 4.1 and candidate generation (item 1)

`C(T)` is the set of rotation classes with 10-mer multiset `T`. Every class
contains an Euler circuit of `G10(T)` starting with a fixed edge occurrence
`e`. BEST counts those as `t_w prod_v (d_v-1)!` with `w = tail(e)`. Then
`t_w <= prod_{v != w} indeg(v) = prod_{v != w} d_v <= prod_v d_v`, because an
in-arborescence picks one in-edge at every non-root vertex. The factorial
product is at most `E!` since `E!/(prod (d_v-1)!)` is a multinomial
coefficient, and `prod_v d_v = prod (1+e_v) <= 2^{sum e_v} = 2^E`. The support
is strongly connected since `S` is a closed walk through every edge. All
steps are correct. My `[C]` checks `prod (d_v-1)! <= E!`, `prod d_v <= 2^E`
and `#classes <= E! 2^E` for every Eulerian strongly connected multigraph on
`<= 3` vertices with `<= 6` edges and `E <= 2`, and `[B]` checks the word-level
bound exhaustively at `L = 10..14`. The `E = O(1)` consequence is exactly
`E! 2^E` candidates.

### 4.2 The `E <= 1` class and the front end (item 2)

* **Lemma 3.1.** Correct: the sum over distinct windows is at most
  `(19/20 + 3/60)^10 - (19/20)^10 = 1 - p`, the one repeated window adds at
  most `(19/20)^9/60`, and `mu(U) >= m p` for a window of multiplicity `m`.
* **Lemma 3.2.** Correct modulo R-O4SL-5. The four Bernstein coefficients at
  the worst admissible means are
  `0.008822993...` (false, `1/2`), `0.008614845...` (`m = 1`, `1/2`),
  `0.0038549...` (`m = 1`, `11/10`), `0.004077810...` (`m = 2`, `11/10`), all
  `>= 1/280 = 0.0035714...`; the admissible mean ranges are
  `[0, Q1]`, `[p, p+Q1]`, `[p, p+Q1]`, `[2p, 1+p]` and my verifier scans each
  exactly (401 rational points plus endpoints). `Q1 < 1/2`, `p > 1/2`,
  `p + Q1 < 11/10` and `2p > 11/10` are exact.
* **The gate.** `T22(u,L) = 14000 L(u+2) + 9800 L b <= 28000 L(u+ln L)` with
  `b = ceil(log2 L)`, and `28000 * 10^8 <= 3 * 10^12`, so `T22 <= 3x10^12 N*`.
  The same holds at `u+1`, which is the exponent check_22 actually uses.
* **The union bound.** `4^10 e^{-100} <= 1` from `e > 27/10` and
  `27^10 > 4*10^10`; `e^{-50} <= 1/4` from `27^50 > 4*10^50`; hence
  `4^10 exp(-50(u+2)-35 ln L) <= 2^{-2u} <= 2^{-(u+1)}`.
* **Lemma 3.3 / Theorem 3.4.** With `E = 1` exactly one vertex `t` has
  out-degree `2`. BEST at a fixed edge `e` needs `w = tail(e)`; choosing `e`
  out of `t` gives `t_t = 1` because every other out-edge is forced. The
  target's "Choose `w = t`" skipped that choice (R-O4SL-4). My `[C]` confirms
  `t_w = 1` at every root for all `18` small `E = 1` graphs, and that each has
  exactly one Euler class. `E = 0` is the single directed cycle.

### 4.3 Theorem 5.1, the exact collision (item 3)

At `L = 2000`, with `P = {0,100,400,600}`, `P' = {0,200,500,600}`, `delta = 50`,
`C` at `P` (resp. `P'`) and `G` at each set `+ 50`, `A` elsewhere, my
independent implementation verifies:

* both words are primitive (rotation stabilizer `1`), and the canonical
  rotations differ (distinct rotation classes);
* the cyclic 9-mer spectra are equal: `19` distinct 9-mers, `A^9` occurs
  `1928` times, the other `18` occur `4` times each, minimum count `4`;
* the cyclic 10-mer multisets are equal: `21` distinct 10-mers, `A^10` occurs
  `1920` times, the other `20` occur `4` times each;
* all labelled pair counts `N_d(a,c)` agree for every ordered pair `(a,c)`
  and every lag `d = 1..1999` (all `1999` tables compare equal, `31984`
  pair-lag equalities);
* the proof's pair formulas against `D_P`: `N_d(C,C) = N_d(G,G) = D_P(d)`,
  `N_d(C,G) = D_P(d-delta)`, `N_d(G,C) = D_P(d+delta)`,
  `N_d(C,A) = 4-D_P(d)-D_P(d-delta)`, `N_d(A,C) = 4-D_P(d)-D_P(d+delta)`,
  `N_d(G,A) = 4-D_P(d)-D_P(d+delta)`, `N_d(A,G) = 4-D_P(d)-D_P(d-delta)` at
  every lag, and `D_P(d) = D_{P'}(d)` at every lag;
* `D_P` has the unordered difference multiset `{100,200,300,400,500,600}`,
  exactly one at `d` and one at `L-d` for each;
* membership in `RES \ H_R1` from the recorded definitions: `S` is in
  `H_10`; it is **not** in `H_R1` (the vertex `A^8` has non-loop
  out-multiplicity `8`); it is **not** in `A_dag` (no 9-mer is unique, so no
  anchor witness exists); it is **not** in `SING`, `C2odd` or `C3neq` under
  the recorded reading (all letter multiplicities are `0` or `>= 4`);
  it is **not** in `REFL` under the recorded reading `[rev S] in P(S)` (its
  pair counts differ from the reversal exactly at lags
  `50, 650, 1350, 1950`); it is **not** in `H_ACAG^bal` (all four `G`-runs
  have length `1`, while the four-block form needs every block
  `>= ceil(L/8) = 250`); it is **not** in `NP1-home` (at every divisor
  `q <= sqrt(L/2)` - a superset of `sqrt(L/ln L)` - the mismatch count is
  `D_q = 16`, whereas a representation with a one-position defect would give
  `D_q <= 2`); and it is **not** in `H_V` (its `L >= 100` part needs `R1`).
* the run items: `16` runs, exactly `8` of length `1`, longest `1349`.

The same statistics equality is verified at `L = 1000` (and full membership
there), and at `L = 4000` under `--long`. The readings of `REFL`, `C2odd`
and `C3neq` are the documented interpretation (x10-res audit F11), not
audited definitions; under those readings the membership conclusion is
exact. This is the decisive negative claim and it is verified as stated
above, not inferred from the note's text.

### 4.4 Scope of the collision (item 4)

Two distinct rotation classes with the same 9-mer spectrum, the same 10-mer
multiset and the same labelled pair counts at *every* lag cannot be
separated by any statistic that is a function of those data, at any number
of lags. That refutes a method class on the piece; it is not a lower bound
for the leaf and does not refute `(H-List)` (the pair class can be listed;
it just cannot be separated by pairs). The note states both points
(Remark 5.1b: "nothing here shows `M` grows"). What needed repair is the
cost arithmetic (R-O4SL-2), not the scope.

### 4.5 The tag-`22` interface (item 5)

* **Deterministic `O(nL)`, fixed, length-blind.** Steps 1-2 are one front end
  plus `O(nL)` counting; step 3 is `O(L^2) = O(nL)` at the selector guard
  `n >= L`; step 4 is `O(KL)` per class plus one estimate; step 5 is capped
  at `W_max = 48001 nL` edge steps. Correct.
* **`(P-complete)`.** On the good event `S` is in the list and matches every
  `Q_lambda`; if `Lambda` separates, it is the unique match. But the
  enumeration can abort at `W_max` even under separation, and the target's
  proof did not mention it; the clause now carries the hypothesis
  `|C(P_T)| L <= W_max` (R-O4SL-3). At `E = O(1)`, `E! 2^E L = O(1) n L`.
* **`(P-sound)`.** The target's proof needs `P_T = T_S`, which is Lemma 3.2
  and therefore `E(T_S) <= 1`. For general `S` the threshold classification
  fails: with `S = A^{1999}C` and `U = A^9 G` (not a window), the exact mean
  is `80315269620889/3840000000000 > 1/2`, so `U` enters the classified
  support while `D10(U) = 0`. The clause is narrowed to `{E(T_S) <= 1}` and
  the general case is recorded OPEN (R-O4SL-3). This is a proof gap, not a
  demonstrated wrong output.

### 4.6 The multigraph census (item 6)

The excess is `E = L - |supp D_9(S)|`, not `L - |supp T|`. The target's `[B]`
computes `L - len(d9)` and asserts `E >= L - len(T)` for every group. My `[B]`
computes the 9-mer excess independently from the prefix out-degrees of the
10-mer multiset (so it cannot silently use the 10-mer excess), asserts
`E(T) <= E`, `#classes <= E! 2^E` and `#classes = 1` for every `E <= 1`
group, and pins the same group and `E = 1` counts. The correction is real and
all reported numbers use it.

### 4.7 Failed approaches (item 7)

Pair-only separation is refuted by Theorem 5.1 and used only as a
refutation; spectrum-only and transition-only decoding are imported
refutations (x10-res Proposition O13 and 6.3, audited with repairs F5/F9);
`(H-List)` is not used as a closure and the piece stays open; the `E <= 1`
route is not used as a closure and no `L >= 400` instance of
`{E <= 1} cap RES \ H_R1` is constructed (the `E = 1` census instances are
short binary words, not piece members). Nonemptiness of that intersection at
`L >= 400` remains open, as the note says.

### 4.8 Scope (item 8)

O4 and E22 remain OPEN; `(Info-Upper)` remains a conjecture; no leaf is
upgraded; milestone 2 is not claimed complete; no claim removed by an earlier
audit reappears (the law8-law13 `(MI)`/`(D1)` constants and the refuted
`Psi_U` route are absent); exactly `eps = 1/20`; no `axiom`, `sorry` or
`admit` occurs in the note or its verifier (grep).

### 4.9 The verifier (item 9)

Rerun at the audit base: `8122` checks in 18.7 s (default), `8133` in 25.8 s
with `--mutations`, `8122` in 37.4 s with `--long`. Blocks `[A]`-`[E]` are
genuine exact computations; every block failure raises and is fatal. What
does not hold:

* the check count was only printed, not asserted (repaired, R-O4SL-7: the
  count is pinned per mode);
* `[F]` pins substrings. I mutated the note at `20` statement-level anchors
  (constants, thresholds, formulas, set definitions, the `E` excess, the
  `H_R1` graph, `beta`, the `N_q` gate, ...): `15` of the `20` mutations
  still pass the author verifier, because the same phrase occurs elsewhere
  or the statement is not pinned at all. One of the survivors reverts my
  pair-formula repair, so the author verifier would not have caught the
  original error. Exact parsing is supplied by my verifier;
* item 4's `L = 1000` sentence said the exclusions are re-verified there;
  they are not (R-O4SL-6, and my verifier does check them).

My verifier: `27660` exact checks in about `4` s at about `24` MB (default),
`27679` with `--mutations`, `67681` with `--long`, `67700` with both; the
counts are pinned and asserted, and `[G]` requires each of `19`
statement-level mutations of the note to be caught by the exact parser.

### 4.10 The gap map (item 10)

The author's slice paragraph is labelled **unaudited**, cites the note, keeps
`O4 stays **OPEN**` and upgrades no label. Its `(P-sound)` summary is now
corrected by R-O4SL-3, and its "decoded by the audited 9-mer front end"
phrasing overstates the role of the 9-mer front end in Lemma 3.2 (only the
10-mer averages are used there). This audit adds its own paragraph and the
`AUDIT-STATUS` quote; the O4 and E22 labels are unchanged.

## 5. Repairs applied

* **R-O4SL-1.** Theorem 5.1's proof: `N_d(C,G) = D_P(d-delta)` and
  `N_d(G,C) = D_P(d+delta)`; the false equality between them is removed,
  with a dated repair note. Verified against the literal counts at every lag.
* **R-O4SL-2.** Lemma 4.2 and its consequences: at `n = O(L polylog L)` the
  cost `O(MKL)` is `O(nL)` for `MK = O(L polylog L)`; `M = O(1)` is
  sufficient, not forced. The Result bullet, Section 7 items and Section 8
  are aligned, with a dated repair note.
* **R-O4SL-3.** Theorem 6.1: `(P-sound)` narrowed to `{E(T_S) <= 1}` (the
  general clause is OPEN), `(P-complete)` gains the completing-enumeration
  hypothesis; Result bullet and ledger aligned, with the exact counterexample
  and a dated repair note.
* **R-O4SL-4.** Lemma 3.3: fix `e` with tail `t`, so BEST's root is `t`.
* **R-O4SL-5.** Lemma 3.2's proof: `E X_i = mu(U)`, not `mu(U) L`.
* **R-O4SL-6.** Theorem 5.1 item 4: the `L = 1000` parenthetical is narrowed
  to what the companion verifier checks.
* **R-O4SL-7.** The companion verifier asserts its pinned counts
  (`8122`/`8133`, `--long` adds none).

## 6. Limits of this audit

I did not Lean-check anything (the note is not Lean-checked). The
probabilistic statements are checked as proofs plus exact finite instances;
the general statements rest on the audited imports at their scopes. The
membership of the collision words in `RES \ H_R1` is exact under the
recorded definitions and the documented readings of `REFL`/`C2odd`/`C3neq`
(F11); a change of those readings would change that part. The collision is
verified at `L = 2000` (and `4000`), not for every `L >= 2000`: the
statistics equality is proved in general, the membership is finite evidence.
The `(P-sound)` general clause of tag `22` is now open, not closed. No
general lower bound and no milestone completion is established.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4SL-1-R-O4SL-7 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.

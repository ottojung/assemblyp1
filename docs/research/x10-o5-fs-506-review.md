# Independent audit of the O5 far-singleton packet: the `Q` form, the saturated run condition, and the three-word exact search (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`, `L >= 400`)

Status: **independent audit note; the audited packet is
[x10-o5-fs-506.md](x10-o5-fs-506.md) at `addaf86a` on
`origin/research/506-s50-o5fs-20261219`. Verdicts are per item below; eight
repairs are applied on this audit branch (R-O5F-1--R-O5F-8: R-O5F-1--R-O5F-5
to the packet note, R-O5F-6--R-O5F-8 to its verifier), and an
`AUDIT-STATUS` paragraph is added to the O5 entry of the gap map. The
universal O5 statement stays OPEN; O5 stays OPEN; no milestone is
completed.**

Session 50, 2026-12-20, branch `research/506-s50-o5fsaudit-20261220`, based on
`origin/research/506-s50-o5fs-20261219` (`addaf86a`) with
`origin/optimal-noisy` (`79a9533b`) merged first. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2). Exactly `eps = 1/20`; no other noise rate is considered, and no
goal is changed.

The record this audit builds on, read first on `origin/optimal-noisy` and
used only in its repaired form: [x10-o5-res14-506.md](x10-o5-res14-506.md)
with [x10-o5-res14-506-review.md](x10-o5-res14-506-review.md) (R-O5R14-1),
[x10-o5-res13-506.md](x10-o5-res13-506.md) with
[x10-o5-res13-506-review.md](x10-o5-res13-506-review.md)
(R-O5R13-1--R-O5R13-4), [x10-o5-res12-506.md](x10-o5-res12-506.md) with
[x10-o5-res12-506-review.md](x10-o5-res12-506-review.md)
(R-O5R12-1--R-O5R12-2), [x10-o5-res9-506.md](x10-o5-res9-506.md) with
[x10-o5-res9-506-review.md](x10-o5-res9-506-review.md) (R-O5R9-1--R-O5R9-9),
[x10-o5-res8-506.md](x10-o5-res8-506.md) with
[x10-o5-res8-506-review.md](x10-o5-res8-506-review.md) (R-O5R8-1--R-O5R8-7),
and the earlier O5 notes and reviews they cite (res10, res11, res7, res6,
res5, res4, res3, res2, res, wit, vote, mass, trace, next, anchor), each with
its repair labels. The repaired forms in force are respected in the packet:
`s = sqrt(ln 2/(2L)) = 0.0294352505...` (R-O5R9-1), the res9 Corollary 3.2
condition as the first display only (R-O5R9-2), `Q` (not `S1`) as the located
step (R-O5R7-2, R-O5R8-2), `X6080 in RES''` (R-O5R9-5), no `Tau = T_run`
(R-O5R9-4), no `Psi = s` crossing claim (R-O5R11-2) and no "equivalently" for
the two sufficient routes (R-O5R10-2).

My verifier is
[verify_506_x10_o5_fs_audit.py](verify_506_x10_o5_fs_audit.py), written for
this audit and sharing no code with the packet's: my own Aho-Corasick
construction, my own transfer matrices (prefix/suffix products of no-output
steps, a sparse left/right application, the origin product assembled from the
prefix and suffix factors plus a 16-step special block and the cyclic
no-output segment), my own prime set (111 primes descending from `2599999`,
product 2366 bits, all below `2.6 x 10^6`, disjoint from every O5 prime set on
record, whose smallest is `[2796223, 2797961]`), my own CRT, my own `F_J`
automaton DP, my own exhaustive enumeration of the literal read law, and my
own parsing of the note. The default run is the full family;
`--chunk K` and `--cache DIR` are the resumable development route, and
`--long` prints the mutation record. On this host the delivered run was
obtained in chunks because long cold runs are killed from outside (the
packet's verifier has the same documented behaviour); the chunked cache
changes no decision, and cached residues are re-validated by fresh spot
residues before use.

## 0. Summary

Independent audit `o5fsaudit-20261220` (2026-12-20), [x10-o5-fs-506-review.md](x10-o5-fs-506-review.md) §0. Verdicts (audit verifier `verify_506_x10_o5_fs_audit.py`, my own code, 111 primes below 2.6e6 disjoint from every O5 prime set on record, 3835 checks, 0 failed, `OK`): overall **PASS with repairs** R-O5F-1--R-O5F-8 (applied on this audit branch); the Q form, the saturation lemma, the far-singleton reduction at its `RES'` scope, the failed-approach records, the long-`T` shape, the satisfiable box and the scope all stand, and the three family rows are independently reproduced with a disjoint prime set; the universal O5 statement stays **OPEN**.

## 1. My verifier and its counts

`python3 docs/research/verify_506_x10_o5_fs_audit.py` prints, in the delivered
run, `3835 checks, 0 failed` and `OK`. The block counts are `[0] 8`, `[F] 6`,
`[A] 43`, `[V] 11`, `[B] 59`, `[C] 3613`, `[D] 24`, `[X] 31`, `[E] 40`
(`[L] 1` with `--long`). `[C]` is the cost: 111 primes x 3 words, exact CRT
with a modulus above `60^400`, then every origin in its a priori range, every
residue re-checked, and the margin algebra in exact `Fraction` arithmetic.
Peak memory is `371.5 MB` maximum resident (measured; the largest objects are
the prefix and suffix product lists, 401 matrices of `152 x 152` float64,
about 74 MB each; the CRT is done origin by origin), well under `1.5 GB`.
With the full residue cache the run takes about `49` s; the residue work
itself is about ten minutes on this host, under the `20`-minute bound, and
the chunked resumable route is the documented workaround for the external
kills. `[V]` validates the fast factorisation against the dense
product at `L = 33` for every origin tested, and at `L = 400` for two wrapped
origins and for the block segment against the direct product.

## 2. Item verdicts

### Item 1 - the `Q` form and the saturation at the far counter: PASS

* `Q = P - P_0` by definition, so `P - 2Q - 1/10 = 2P_0 - P - 1/10 = Psi_0`;
  the equivalence `Psi_0 > s <=> Q < (P - 1/10 - s)/2` is the rearrangement
  `2Q < P - 1/10 - s`. I checked both on five toy words by exhaustive
  enumeration (`[A]`), and the note's Remark 2.1a floor
  `Psi_0 >= P - c` is the audited `Q <= 1 - p_loc` again.
* Saturation: at the far counter `r = q - p` the positions with
  `Z[q'] = Z[r]` are exactly `{r}` (multiplicity 1), so the run has length
  `1`, offset `j = 0`, and `m = floor((1-1)/2) = 0`; `A_0 = B_0 = 0` are empty
  sums. Then `min(A_0, B_0) = 0 <= (s - Psi_0)/2` holds exactly when
  `Psi_0 <= s`. I checked on the toy words with a far singleton that the run
  length is indeed `1` and that the two sides agree. The logical conclusion
  ("any proof of `Psi_0 > s` contradicts the necessary condition, so it must
  use more than the run structure") is correct.

### Item 2 - the far-singleton characterisation at its scope: PASS with repair R-O5F-2

Theorem 3.2 of res8 is stated for `S in RES'`, `L >= 400`, and a far
singleton, and `RES''' <= RES'` by definition. The packet's set equality was
written in two places as `RES''' = {P > 1/3, Psi_0 <= s}` without the `RES'`
intersection; as a set of all words that is not what the audited theorem says
(a far-singleton word outside `RES'` is not classified by it). The equality
with the intersection is correct and is what every use in the packet needs;
the two displays are repaired. `T_exact = 0` and `Psi = Psi_0` are correctly
used, and the family words are in `RES'` (Item 3).

### Item 3 - the three-word exact search: PASS with repairs R-O5F-1, R-O5F-5

* Prime set. The packet uses 111 primes in `[2796223, 2797961]`. I checked
  every O5 prime set on record in `docs/research` (22 ranges, minimum
  `2796223`): the packet's set is disjoint from every other one. I did not
  verify the exact set by inspection of its text only; the range is what the
  note states and the packet verifier enforces `max(primes) < 2798611`. My own
  set (below `2.6 x 10^6`) is disjoint from all of them including the
  packet's.
* Independent recomputation. I recomputed **all three** words with my own
  code and prime set, exact CRT over 111 primes: `X6080` `P =
  0.410281486946032`, `P_0 = 0.313971852066425`, `Psi = 0.199429118272675`,
  `T_exact = 0.040883450542928`; `W_hi` `P = 0.382081604771662`, `P_0 =
  0.285308776230073`, `Psi_0 = Psi = 0.088535947688484`; `W_lo` `P =
  0.303814505127024`, `P_0 = 0.213282980106512`, `Psi_0 = Psi =
  0.022751455086000`. These agree with the note's table at every printed
  digit, and `X6080` reproduces the res8 display (`P`, `P_0`, `Psi`,
  `T_exact`).
* `RES'` certification. `W_hi` and `W_lo` are `SING` with `c* = C`,
  primitive, outside `H^(16)` (a repeated 16-window), with the stated cyclic
  runs, `R = 2.449111264415` and `3.148112067814 > 3/8`, and the SPLITF /
  SPLITCLEAN premises empty. The ARC check as written was incomplete
  (R-O5F-1): `T` is active too (`alpha_T = 0`, `beta_T = 15` capped), and its
  runs `276`, `246` must be below `M(0,15) = 292`; they are. The `A`-runs are
  below `M(2,15) = 265`. The conclusion `W_hi, W_lo in RES'` stands.
* No `RES'''` member, no above-gate word with `Psi <= s`. `X6080` and `W_hi`
  have `Psi > s` (hence `RED_exact`), `W_lo` has `P <= 1/3`. I reproduce the
  strict decisions against my rigorous `s` bracket.
* The margin line (R-O5F-5). The exact words bracket `Psi_0 = s`: `W_hi` is
  above both lines, `W_lo` below both. That the crossing itself lies below the
  gate is only the float screen (evidence); the note's "the margin line is
  crossed only below the gate" is narrowed to the exact content, in the note
  and in the gap-map paragraph, consistent with the earlier R-O5R11-2.

### Item 4 - the structural cap as a failed approach: PASS with repairs R-O5F-3, R-O5F-4

The inequality `Q <= sum_{d != 0} min(r_d, 1/60)` is valid: `P_d <= r_d` and,
for `d != 0`, `P_d <= 1/60` because a hit at origin `d` forces the read letter
to be `c*` while the truth letter there is not `c*` (`c*` is a singleton). My
exact shift profile gives `sum min(r_d, 1/60) = 0.868947` (`X6080`),
`1.765626` (`W_hi`), `2.265553` (`W_lo`), against the needed `0.102`
(`(7/30 - s)/2 = 0.101949...`). It is recorded as a failed approach in
Section 7 and the ledger, not as a proof. Two display repairs: the ledger range
`0.43`-`2.27` does not match any family value (R-O5F-3; the `0.43` is from an
earlier packet's words) and `W_lo`'s `2.265554` is a last-digit error for
`2.265553019849787` (R-O5F-4).

### Item 5 - the long-`T` four-run shape has no far singleton: PASS

For `A^a C G^g T^t` with `a, g, t >= 2`, the multiplicities are
`a, 1, g, t`, so the only singleton is `C`, and it is the least singleton at
`p`. A far singleton needs some letter of multiplicity `1` at cyclic distance
`>= 16` from `p`, which does not exist. I checked several instances
(including `X6080` itself); none has a far singleton. This correctly rules
out the res9/res13/res14 frontier family on this subclass.

### Item 6 - the recorded box is satisfiable with `Psi_0 < s`, the run condition saturated: PASS

With exact rational arithmetic I checked the res14 tuple
`(P, P_0, S_sum, Sigma0, S1, P[N=0]) = (7/20, 1/5, 73/100, 29/50, 3/20,
7/100)`: `Psi_0 = 2P_0 - P - 1/10 = -1/20 < s` (strictly, against the lower
`s` bracket), `P = 7/20 > 1/3`, `P <= c - 2 z_0(400) + s`
(`0.35 <= 0.588870`), `Q = 3/20 > (7/30 - s)/2 = 0.101949...`,
`P_0 = 0.2 <= (P + 1/10 + s)/2 = 0.239718...`, `z_0(400) = 0.000061... <=
0.07 < z_need = 0.127829...`, `T_exact = 0 <= (s - Psi_0)/2`,
`S1 = S_sum - Sigma0` and `P_0 = P - S1`, `P_0 >= p_loc - Sigma0`
(`0.2 >= 0.190221...`), `Q <= 1 - p_loc - P[N=0]` (`0.15 <= 0.159778...`),
`Phi = -0.059778... <= Psi_0`, `P_0 <= P` and `P_0 <= p_loc = 0.770221...`.
The run condition at `m = 0` is `0 <= (s - Psi_0)/2 = 0.029717...`, saturated
(true). Hence no chain of the recorded inequalities can prove `RES'''`
empty; a closure needs a genuinely new input. This is a statement about the
method, not about O5, and the packet says so.

### Item 7 - what remains: PASS with repair R-O5F-2

By Theorem 3.2, `RES''' cap {far singleton} = RES' cap {far singleton} cap
{P > 1/3, Psi_0 <= s}`, and `RES''' <= {1/3 < P <= c + s}`. So the exact
remaining obligation is `Psi_0 > s` on the far-singleton subclass of
`RES' ∩ {1/3 < P <= c+s}`, equivalently the far-singleton part of `RES'''`
is empty. The packet's ledger and Section 6 wrote the subclass of the band
without `RES'`, i.e. a strictly stronger sufficient statement; "exactly what
remains" is therefore slightly too strong and is narrowed by adding the
intersection. No other overclaim: the packet says the far-singleton case is
neither proved nor refuted, that `RES''' = empty` is neither proved nor
refuted, and that `(DICH)` is open.

### Item 8 - scope: PASS

O5 stays OPEN (six explicit occurrences, plus the ledger and the gap-map
paragraph), no leaf is upgraded, milestone 2 is not claimed complete,
`epsilon = 1/20` is the only rate, no axiom, `sorry` or `admit` is introduced
(the branch touches only `docs/research`: the note, the verifier and the gap
map; no Lean file), and no merged theorem is contradicted. I checked the
repaired forms are respected rather than reintroduced: `s` is the R-O5R9-1
value, Corollary 3.2 is used as the first display, `Q` is the located step,
`X6080` is called a `RES''` control, and `Tau = T_run` appears only as a
negated mention. The packet correctly builds on the audited res8/res9/res12/
res13/res14 statements at their scopes.

### Item 9 - the verifier: PASS with repairs R-O5F-6, R-O5F-7, R-O5F-8, with notes

* Rerun. `python3 docs/research/verify_506_x10_o5_fs.py` reruns green:
  `2575 checks, 0 failed`, `OK`, with the resumable cache (the cold run is
  killed from outside on this host, as the note records; the cache changes no
  decision). The block counts are `[0] 9`, `[F] 5`, `[A] 36`, `[V] 5`,
  `[C] 2432`, `[D] 49`, `[E] 39`; they are deterministic across reruns and
  are recorded here, but the script itself only prints the total and does
  not assert it.
* Blocks. `[0]` constants, `[F]` the `F_J` DP (`169`, `292`, `292`, `265`,
  monotonicity), `[A]` exact toys against brute force (trace identity,
  `Q` form, target equivalence, far-singleton lemma, run bound), `[V]` the
  fast factorisation against the dense product, `[B]` the structural facts
  with run mutations, `[C]` the CRT masses with every residue re-checked,
  `[D]` the exact decisions and the control, `[E]` the note and gap-map pins
  with mutations. All run.
* Failures fatal. Every `check` appends to `FAILS` and `main` returns `1` if
  it is nonempty, so in the default mode every block failure is fatal.
  R-O5F-8: in `--chunk` mode the residue pass returned early and the script
  still printed `OK` and exited `0`; it now prints `INCOMPLETE` and exits `2`.
* Two constant-bracket defects (R-O5F-6, R-O5F-7). The atanh tail bound was
  only the next term, not the geometric tail (the true remainder is smaller
  by the factor `1/(1-z^2) = 9/8`; the very same invalid bound is also used
  by my own first draft, where I found it). And `S400_LO` was the square root
  of the *upper* `ln 2` bracket, so `S400_LO <= s` was not justified (it is
  now `sqrt(LN2_LO/800)` for the lower end and `sqrt(LN2_HI/800)` for the
  upper end, each checked by squaring). The pinned digits are unchanged
  after the repair.
* Exact parsing. `[E]` splits table rows by `|`, keys them by label, and
  compares each cell with the exact value at its printed precision
  (`dec_ok`); the gap-map paragraph is scanned into decimal tokens and
  compared in order. There is no substring test in the note pins.
* Non-vacuous. The packet's own mutations M1 (a one-digit `P` change), M2 (a
  row label) and M4 (a gap-map decimal) are real and caught; M3 is only a
  replace-count test of the `OPEN` string. Further mutations I tried
  (`--long` in my verifier): `X6080`'s gate cells, the `RES'''`
  characterisation, the `T_exact` statement, a prose `Psi_0` digit, the
  prime count and the gap-map far-singleton `OPEN` token survive (no
  statement-level pins); the far-singleton column survives the packet's
  verifier but is caught by mine; the numeric table cells and the gap-map
  decimals are caught. The `[C]` block is substantive (2432 checks).

### Item 10 - the gap-map update: PASS with repair R-O5F-5

The O5 paragraph is accurate after R-O5F-5: the 111-prime set, the disjointness,
the `RES'` certification of the two new words, the reproduced control, the two
decimals and the two `P` values are as in the note and my recomputation. It is
labelled `unaudited`, it is a "Progress, not a closure", it says "The universal
far-singleton statement stays **OPEN**; O5 stays **OPEN**", and it upgrades no
label. The one sentence about the margin-line crossing is narrowed as in
Item 3. This audit's `AUDIT-STATUS` is added after it.

## 3. Repairs

* **R-O5F-1** (note Section 3.1). The ARC check said only `A` is active; `T`
  is active too (`alpha_T = 0`, `beta_T = 15`). The `T`-runs (`276`, `246`)
  are checked below `M(0,15) = 292`. Conclusion unchanged.
* **R-O5F-2** (note Section 0(a), Section 2, Section 6, ledger). The set
  equality is `RES''' = RES' ∩ {P > 1/3, Psi_0 <= s}`, and the remaining
  statement is the far-singleton subclass of `RES' ∩ {1/3 < P <= c+s}`.
* **R-O5F-3** (note ledger, failed approaches). The structural-cap range is
  `0.87`-`2.27` (`0.868947`, `1.765626`, `2.265553`), not `0.43`-`2.27`.
* **R-O5F-4** (note Section 7). `W_lo`'s cap is `2.265553`, not `2.265554`.
* **R-O5F-5** (note Section 0(b), gap-map paragraph). The exact words bracket
  the margin line; the crossing's location below the gate is screen evidence
  only.
* **R-O5F-6** (packet verifier `[0]`). The atanh tail is divided by `1 - z^2`.
* **R-O5F-7** (packet verifier `[0]`). `S400_LO = sqrt(LN2_LO/800)`,
  `S400_HI = sqrt(LN2_HI/800)`, checked by squaring.
* **R-O5F-8** (packet verifier `main`). A chunk-limited run prints
  `INCOMPLETE` and exits `2` instead of printing `OK`.

## 4. Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, is the
  far-singleton packet correct: the `Q` form, the saturation, the exact search,
  the failed-approach records, the box, the remaining statement, the scope,
  the verifier and the gap-map update?
- **Result.** Overall PASS with repairs R-O5F-1--R-O5F-8. Every item passes
  after the repairs; the three family words are independently reproduced
  with a disjoint prime set; the universal O5 statement stays OPEN.
- **Epistemic class.** Independent audit note with independent exact
  verification: my own code, my own prime set, exact rational decisions,
  five narrowed displays, two rigorous brackets and one verifier exit code.
- **Assumptions.** The scope lock; exactly `eps = 1/20`; the packet at
  `addaf86a`; the repaired forms of the merged O5 record.
- **Evidence.** Sections 1-3; `verify_506_x10_o5_fs_audit.py` (3835 checks,
  0 failed, `OK`); the packet verifier rerun (2575 checks, 0 failed, `OK`).
- **Failed approaches.** None of my own beyond the first-draft constant
  bracket (recorded in R-O5F-6); the packet's failed approaches are correctly
  recorded and not used.
- **Recommended next packet.** `Psi_0 > s` on the far-singleton subclass of
  `RES' ∩ {1/3 < P <= c+s}`: by Lemma 2.2 it needs an input beyond the run
  structure, and by Lemma 2.1 a `Q` bound below `(P - 1/10 - s)/2`; the exact
  family puts the crossing near `Psi_0 ~ 0.05` below the gate, so a proof must
  gain about `0.05` at `P = 1/3`.
- **Branch and commit.** `research/506-s50-o5fsaudit-20261220`, based on
  `origin/research/506-s50-o5fs-20261219` with `origin/optimal-noisy` merged;
  signed commits per `AGENTS.md`.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5F-1-R-O5F-8 (applied on this audit branch); every packet item passes after the repairs, the three family rows are independently reproduced with a disjoint prime set, and the universal O5 statement stays OPEN**

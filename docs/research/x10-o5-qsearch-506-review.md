# Independent audit of the O5 Q-at-the-gate search packet: the targeting reduction and the exact three-word frontier (#506 milestone 2, exactly eps = 1/20, gap-map leaf O5, slice B = L, L >= 400)

Status: **independent audit note; the audited packet is
[x10-o5-qsearch-506.md](x10-o5-qsearch-506.md) at `f0f5a523` on
`origin/research/506-s50-o5qsearch-20261221`. Verdicts are per item in
Section 1; two display repairs are applied on this audit branch
(R-O5QS-1--R-O5QS-2, both to the packet note), and an `AUDIT-STATUS`
paragraph is added to the O5 entry of the gap map. The universal O5 statement
stays OPEN; O5 stays OPEN; no milestone is completed.**

Session 50, 2026-12-21, branch `research/506-s50-o5qsearchaudit-20261221`, based
on `origin/research/506-s50-o5qsearch-20261221` (`f0f5a523`) with
`origin/optimal-noisy` (`ab64b15a`) merged first. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2). Exactly `eps = 1/20`; no other noise rate is considered, and no
goal is changed.

The record this audit builds on, read first on `origin/optimal-noisy` and used
only in its repaired form: [x10-o5-qbound-506.md](x10-o5-qbound-506.md) with
[x10-o5-qbound-506-review.md](x10-o5-qbound-506-review.md) (R-O5QB-1--R-O5QB-5),
[x10-o5-far2-506.md](x10-o5-far2-506.md) with
[x10-o5-far2-506-review.md](x10-o5-far2-506-review.md) (R-O5F2-1--R-O5F2-3),
[x10-o5-fs-506.md](x10-o5-fs-506.md) with
[x10-o5-fs-506-review.md](x10-o5-fs-506-review.md) (R-O5F-1--R-O5F-8), and the
earlier O5 notes and reviews they cite (res14 with R-O5R14-1, res13 with
R-O5R13-1--R-O5R13-4, res12 with R-O5R12-1--R-O5R12-2, res11 with
R-O5R11-1--R-O5R11-2, res10 with R-O5R10-1--R-O5R10-3, res9 with
R-O5R9-1--R-O5R9-9, res8 with R-O5R8-1--R-O5R8-7, res7 with R-O5R7-1--R-O5R7-2,
res6 with R-O5R6-1, and res, wit, vote, mass, trace, next, anchor). The repaired
forms in force are respected in the packet: `s = sqrt(ln 2/(2L)) =
0.0294352505...` at `L = 400` (R-O5R9-1), the res9 Corollary 3.2 condition as
the first display only (R-O5R9-2), `Q` (not `S1`) as the located step
(R-O5R7-2, R-O5R8-2), `X6080 in RES''` (R-O5R9-5), no `Tau = T_run`
(R-O5R9-4), no `Psi = s` crossing claim beyond a screen (R-O5F-5,
R-O5R11-2), and the `RES'` intersection in the `RES'''` characterisation
(R-O5F-2, R-O5QB-1).

My verifier is
[verify_506_x10_o5_qsearch_audit.py](verify_506_x10_o5_qsearch_audit.py),
written from the definitions for this audit and sharing no code with the
packet's verifier or with the O5 machinery it imports: my own Aho-Corasick
construction, my own dense integer trace, my own sparse step application, my
own prefix/suffix window decomposition, my own prime set (111 primes in
`[2698303, 2699999]`, product 2372 bits, disjoint from every O5 prime set on
record), my own CRT, my own `F_J` automaton DP, my own exhaustive enumeration
of the literal read law for the toys, and my own parser of the note and gap
map. A toy instance validates the full pipeline (fast residues -> CRT ->
margins) against brute-force enumeration before any family run. The default
run is the full family; `O5QSA_JOBS` sets the residue workers (default 2, at
most 2) and `O5QSA_CACHE` / `O5QSA_CHUNK` are the resumable development route
(off by default; cached primes are re-validated by fresh spot residues).
Because long runs are killed from outside on this shared host (the cgroup OOM
counter does not move), the delivered residue pass was obtained in chunks with
that cache; it changes no decision.

## 0. Summary

Independent audit `o5qsearchaudit-20261221` (2026-12-21). My verifier
`verify_506_x10_o5_qsearch_audit.py` runs `2695` checks cold (`2701` with a
six-prime warm cache), `0` failed, `OK`, about `345` MB peak in the residue
worker. Verdicts: items 1, 2, 4, 5, 6 and 8 **PASS**; item 3 **PASS with
repairs** R-O5QS-1--R-O5QS-2 (two display errors in Section 4 of the note;
all exact values reproduce); item 7 **PASS with notes** (the packet verifier is
sound and its numeric pins strong, but its statement-level prose is not
pinned). The three family rows are independently reproduced with a disjoint
111-prime set. No leaf is upgraded; O5 stays **OPEN**.

## 1. Item verdicts

### Item 1 - the targeted search: PASS

* **Exact family and range.** Definition 3.1 fixes three words at `L = 400`,
  `p = index(C) = 2`, `c* = C`:
  `Y105 = A^2 C A^105 G T^291`, `Y110 = A^2 C A^110 G T^286`,
  `Y120 = A^2 C A^120 G T^276`. I checked the strings letter by letter against
  the definition, that each has length `400`, `SING` with the least singleton
  `C` at `p = 2`, that they are primitive and outside `H^(16)`, and their exact
  cyclic runs `(A,2),(C,1),(A,105),(G,1),(T,291)` and the two variants. The
  range is exactly these three words; the note says so in the Result and the
  ledger and does not extend it.
* **The extremal shape.** The exact `Q` values are strictly ordered
  `Y105 > Y110 > Y120` (checked exactly), so `Y105` is the extremal shape of
  the family, with `Q = 0.097855853182032` and `P = 0.427841155212832`.
* **It targets `Q` at the gate, not `P` near `1/3`.** The decision coordinate
  is `Q = P - P_0`: the note proves (Lemma 2.2) that a `RES'''` member has
  `P > 1/3` and `Q > (P - 1/10 - s)/2 > (7/30 - s)/2`, and (Proposition 2.4)
  that `Q <= (7/30 - s)/2` at `P > 1/3` already gives `Psi_0 > s`. I re-derived
  both from `Psi_0 = P - 2Q - 1/10` and checked the algebra on a rational grid
  (my `[A]`). The three words have `P = 0.428 / 0.412 / 0.382`, far above
  `1/3`, and the family was chosen at the screened `Q` maximum - `P` near
  `1/3` is not the selection criterion. `Lemma 2.3` (the `P_0` line
  `P_0 < P - (7/30 - s)/2`, and `13/60 + s/2 < 0.2314` at the gate) is a
  correct rearrangement and is what makes the search geometric.
* **No false witness.** The three words are certified `RES'` far-singleton
  shapes (structural checks below) with `T_exact = 0`, `Psi = Psi_0`. The note
  does **not** claim any of them is a `RES'''` member; it says the opposite
  (`Psi_0 > s`), and I confirm `RED_exact` (`Psi_0 > s` implies
  `2L Psi_0^2 > ln 2`). So no witness is claimed that is not a genuine
  `RES'''`/far-singleton shape: what is claimed is exactly "far-singleton
  `RES'` word with `Q` below the gate", not membership in `RES'''`.

### Item 2 - a witness, or a proved range: PASS

No witness refutes the `Q` route: all three words have `Q` strictly below
`(7/30 - s)/2` (by more than `0.004` at `Y105`) and `Psi_0 > s`. The note does
not claim a proved range in which no counterexample exists - it explicitly says
the exact range is the three-word family, that it stops there because the
evaluation is the per-word CRT pass and no general `Q` bound is available, and
that "the finite range is not a proof" (Section 0(b), 0(d)). The `Q` bound
`Q <= (7/30 - s)/2` on `{P > 1/3} cap RES'` is neither proved nor refuted, and
`RES''' = empty` is neither proved nor refuted. That is the correct epistemic
statement; the search is targeted but not exhaustive, and the note says so.

### Item 3 - every exact computation: PASS with repairs R-O5QS-1, R-O5QS-2

I recomputed all three words from scratch with my own code and the disjoint
111-prime set `[2698303, 2699999]` (product 2372 bits against the 2363 needed
for `60^400`; per-word exactness bound `n p^2 < 2^53` with `n = 178` AC
states; every origin in `[0, 60^400)` and every residue re-checked against an
independent CRT; `P[N=0] + P[N=1] <= 1`). The values reproduce the note's table
at every printed digit:

| word | `P` | `P_0` | `Q` | `Psi_0` | `T_exact` | `P[N = 0]` |
|---|---|---|---|---|---|---|
| `Y105` | 0.427841155212832 | 0.329985302030800 | 0.097855853182032 | +0.132129448848768 | 0 | 0.083942341517309 |
| `Y110` | 0.412057466438287 | 0.314365424803287 | 0.097692041635000 | +0.116673383168286 | 0 | 0.079968924935254 |
| `Y120` | 0.382081604771662 | 0.285308776230073 | 0.096772828541589 | +0.088535947688484 | 0 | 0.072577434758338 |

I also reproduce `Psi = Psi_0` and `T_exact = 0`, `p_loc` two ways
(`(19/20)^16 (7/4) = 16 q^16 - 15 q^17 = 2019089894973348173767/2621440000000000000000`),
the rigorous brackets of `ln 2` and of `s(400)`, `c = 0.559556...`,
`z_need = 0.127829...`, the identity `1 - p_loc - z_need = (7/30 - s)/2` at both
brackets, the gate constant in `(0.101949, 0.101950)`, the `F_J` thresholds
`M(15,15) = 169`, `M(15,0) = M(0,15) = 292`, `M(1,15) = 278`, `M(2,15) = 265`,
and the packet's prime set regenerated from its stated rule (`113` primes,
`[2098351, 2099963]`, 2374 bits). The structural facts of all three words also
reproduce: `SING` with `c* = C` at `p = 2`, primitive, outside `H^(16)`, exact
runs, far singleton `G` at cyclic distance `106 / 111 / 121`, exact `R > 3/8`,
ARC failing (only `A` active with `alpha_A = 2`, `beta_A = 15`; `A`-runs
`105/110/120` below `M(2,15) = 265`; `T`, `G` not adjacent to `p`),
`SPLITF'`/`SPLITCLEAN'` premises empty. `Y120` reproduces the audited `W_hi`
display of [x10-o5-fs-506.md](x10-o5-fs-506.md) (`P`, `P_0`, `Psi_0`).

Two display errors in Section 4 are repaired (both in the note, with dated
repair notes; no exact value changes):

* **R-O5QS-1**: the deficit at `B_139` is `0.010066...`
  (`(7/30 - s(500))/2 - 0.093437... = 0.103502... - 0.093437...`), not
  `0.010665...` (a digit transposition); and `W_hi` was called "the previous
  best exact above-gate word", but the res14 word `Q_16_120` is above the gate
  with `Q = 0.097659 > 0.096773` (deficit `0.004290...`). The conclusion (the
  new `Y105`, deficit `0.004093...`, is the closest exact approach) is
  unchanged.
* **R-O5QS-2**: the sentence "The merged record's exact words (`F1_139`, ...,
  `B_151`) have displayed `Q` at most `W_hi`'s `0.096773`" omitted the res14
  words; `Q_16_120` has `Q = 0.097659`. The list is extended; every value is
  still below the gate constant, so "None is a `Q` counterexample" stands.

The packet verifier was also rerun (item 7): `python3
docs/research/verify_506_x10_o5_qsearch.py` gives `2692 checks, 0 failed`,
`OK` (with its full residue cache; `47 s` warm).

### Item 4 - imports: PASS

Each row of Section 1 is cited at its audited scope and in repaired form:
`(I-PV)`, `(I-DEF)`, `(I-GATE)` (the R-O5V-1 form), `(I-Z)`, `(I-TRA)`,
`(I-RES')`, `(I-WIT)`, `(I-RES6)`, `(I-RES8)` (with the `RES'` intersection of
Corollary 2.2 and Lemma 3.1), `(I-RES9)` (Corollary 3.2 first display),
`(I-RES11)`, `(I-RES12)`, `(I-RES14)`, `(I-FS)` (Lemmas 2.1-2.2),
`(I-F2)` (Theorem 2.6) and `(I-QB)` (Lemma 2.2, Proposition 2.4). No claim
removed by an earlier audit is reintroduced: `RES'''` is intersected with
`RES'`, `s` is the R-O5R9-1 value, the res9 condition appears only as the first
display, `Q` is the located step, `X6080` is called a `RES''` control, and
`Tau = T_run` does not appear. Theorem 3.2 of res8 is used only at its `RES'`
scope. The import of `(I-FS)` Lemma 2.1 and `(I-QB)` Proposition 2.4 as the two
"named forms" is correct: both are proved in audited notes, and the note
re-proves the necessity itself rather than leaning on qbound Lemma 2.2 alone.

### Item 5 - failed approaches recorded, not used: PASS

Section 7 records seven dead ends (the `P`-only search, the structural cap
`0.87`-`2.27` against the needed `0.102` in the R-O5F-3 form, the saturated run
structure, the no-hit route disjoint from `RES'''`, the satisfiable recorded
box, the cost of a larger exact range, and the float search for `Q > 0.1`).
None is used as a proof line; I checked that no proof section cites them. The
values quoted are the repaired ones (`0.87`-`2.27`, not the removed `1.77`).

### Item 6 - scope: PASS

O5 stays **OPEN** in the Status line, Section 0(d), Section 6, Section 10 and
the ledger; no leaf is upgraded; milestone 2 is not claimed complete; no
general lower bound is claimed; exactly `eps = 1/20` appears and no other noise
rate is considered; no axiom, `sorry` or `admit` is introduced (the packet is
a note and a Python verifier, no Lean). `RES'''` emptiness is stated as
neither proved nor refuted and `(DICH)` as open. The goal
(`N_A <= C N*` uniformly in `B >= L`, `0 < delta <= 1/8`, `O(nL)` time) is
unchanged; only the `B = L` slice is touched.

### Item 7 - the verifier: PASS with notes

* **Rerun.** `2692 checks, 0 failed`, `OK` with the full cache (`47 s` warm).
  The cold residue pass (`113` primes x `3` words) is the cost and was
  delivered in resumable chunks; the cache changes no decision (cached
  residues are re-validated by fresh spot residues, and the packet asserts
  the count as `2686` plus one per re-validated cached residue, so `2692`
  warm and `2686` cold).
* **Counts pinned.** The substantive counts are asserted (exactly `113`
  primes, the range, the `2374`-bit product above `60^400` and the `2363` bits
  of `60^400`, `178` AC states, three family words, at most `L` nonzero
  origin masses) and the total count is asserted as above.
* **Every block failure fatal.** `check` appends to `FAILS`; `main` returns
  `1` when it is nonempty; an incomplete chunked residue pass prints
  `INCOMPLETE` and returns `2` (I observed exactly that on the chunked runs).
* **Exact parsing, not substring.** The table rows are split on `|`, keyed by
  row label, and each cell is compared with the exact value at its printed
  precision (`dec_ok`); the gap-map paragraph's decimals are parsed into an
  ordered list; decision cells are exact strings.
* **Non-vacuous.** `[C]` reconstructs all `400` origin masses per word with
  range, residue and sum checks, `[A]` validates the machinery against
  exhaustive enumeration, `[B]` checks `RES'` structurally.
* **Mutations.** I ran `18` further mutations of the note / gap map through the
  packet's pin block (in process, warm cache). Caught (`10`): row label, `P`
  cell, `Q` cell, `Psi_0` cell, `T_exact` cell, `P[N=0]` cell, both decision
  columns, the gap-map `OPEN` label, the gap-map decimal. Survived (`8`):
  the gap-map `unaudited` label, and statement-level prose - "no word is a
  `RES'''` member", the three-word range, `O5 stays **OPEN**`, a word
  definition, the Lemma 2.2 direction, `proved -> imported`, and the gate
  constant. So the numeric pins are strong but the note's statements are not
  pinned; the evidence for them is this audit's own reading. I record it
  rather than repair the packet verifier.

### Item 8 - the gap-map update: PASS

The O5 progress paragraph of this packet states the gate reduction, the three
exact `Q` values, the maximum at `Y105` below the gate by more than `0.004`,
`Psi_0 > s` on every word, the `Y120 = W_hi` control and the evidence-only
screen. I parse it as a whole ordered decimal list and reproduce all three
decimals exactly; it contains both `OPEN` labels, is labelled "(2026-12-21, O5
Q-at-the-gate search packet; unaudited)", is a "Progress, not a closure", and
upgrades no label: `ENTRY E23` keeps `LABEL: OPEN` and `NODE: X10' slice
(P-sound) at B=L`. I add an `AUDIT-STATUS` paragraph; no label changes.

### The note's ledger rows

* **Question / Result.** Items 1-3: the question is the `Q` coordinate of the
  far-singleton gate and the exact search; the Result's claim "goal 1 not
  closed by a counterexample, the exact search finds none" is correct, the
  proved targeting forms are re-derived, and the exact values are reproduced.
* **Epistemic class.** Correct: the exact values are finite-instance
  statements, the screen is float evidence only, and the note says it is
  unaudited, not Lean-checked, with no milestone completion and no general
  lower bound.
* **Assumptions.** Correct and unchanged: exactly `eps = 1/20`, the #506 scope
  lock, slice `B = L`, `L >= 400`, Definition P/V and the Section 1 imports at
  their audited scopes (item 6).
* **Evidence.** The verifier blocks `[0]`-`[E]` exist and run; the check count
  is asserted; the count claim is accurate (item 7).
* **Failed approaches.** Correctly recorded and not used (item 5).
* **Recommended next packet.** Each element follows from the proved facts:
  the `Q` bound remains the sharpest coordinate (Lemma 2.2 and Proposition
  2.4), the joint-law lower bound on `P[N = 0] + P[N >= 2, O_0^c]` is exactly
  `Q` by the (I-RES11) identity, the `P_0` target is Lemma 2.1, and the exact
  frontier's closest approach `0.004093...` at `Y105` is computed.
* **Branch and commit.** The note's branch is the packet's; this audit branch
  is `research/506-s50-o5qsearchaudit-20261221` based on `f0f5a523` with
  `ab64b15a` merged, and its commit is signed per `AGENTS.md`.

## 2. Repairs applied

Both are narrowings of displays in [x10-o5-qsearch-506.md](x10-o5-qsearch-506.md),
each with a dated repair note in place; no mathematical claim and no exact
value changes.

* **R-O5QS-1** (Section 4, "The exact frontier's closest approach"). `B_139`'s
  deficit is `0.010066...`, not `0.010665...`, and `W_hi` is not the previous
  best above-gate exact word: the res14 `Q_16_120` has `Q = 0.097659`.
* **R-O5QS-2** (Section 4, "The imported exact words"). The res14 words are
  added to the list; the largest listed `Q` is `Q_16_120`'s `0.097659`, still
  below the gate constant.

## 3. What is not established

Nothing here closes O5 or decides `(DICH)`: the `Q` bound
`Q <= (7/30 - s)/2` on `{P > 1/3} cap RES'` remains unproved, `RES'''`
emptiness stays open, and the exact search is a finite statement about three
words, not a general bound. The float screen of Section 5 is evidence only and
is not shipped as code, so it cannot be reproduced from the packet; the exact
statements are the three words. The packet verifier does not pin
statement-level prose. O5 stays **OPEN**.

## Ledger

- **Question.** Independent audit of the O5 Q-at-the-gate search packet at
  `f0f5a523`: the exact search family and range, whether the search targets
  `Q` at the gate rather than `P` near `1/3`, whether any witness is claimed
  that is not a genuine far-singleton shape, whether a witness refutes the `Q`
  route or a proved range is claimed, every exact computation (rerun and
  recomputed independently), the imports in repaired form, the recorded
  failed approaches, scope, the verifier, and the gap-map update.
- **Result.** Items 1, 2, 4, 5, 6 and 8 **PASS**; item 3 **PASS with
  repairs** R-O5QS-1--R-O5QS-2 (two display errors: the `B_139` deficit and
  the "previous best" / merged-record list, which omitted the res14
  `Q_16_120 = 0.097659`); item 7 **PASS with notes** (numeric pins strong,
  statement-level prose not pinned). All three family rows are independently
  reproduced with the disjoint 111-prime set `[2698303, 2699999]`, and the
  packet verifier reruns green (`2692 checks, 0 failed, OK`). No witness, no
  counterexample; the universal far-singleton statement stays **OPEN**.
- **Epistemic class.** Independent audit note with independent exact
  verification: my own code, my own prime set, exact rational and integer
  decisions, two narrowed displays.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; Definition P/V; the packet's Section 1 imports at their audited
  scopes.
- **Evidence.** [verify_506_x10_o5_qsearch_audit.py](verify_506_x10_o5_qsearch_audit.py)
  (`2695` checks cold, `2701` warm, `0` failed, `OK`, about `345` MB peak,
  blocks `[0]`, `[A]`, `[F]`, `[V]`, `[B]`, `[C]`, `[D]`, `[E]`, 14 mutations
  caught); the packet verifier's rerun (`2692 checks`, `0 failed`, `OK`,
  `47 s` warm); the 18-mutation record of item 7.
- **Failed approaches.** None of my own beyond the development bugs caught by
  my own toy pipeline before any family run (an initial wrong product order in
  the dense trace, an `F_J` weight convention, and a float64 trace contraction
  that overflowed `2^53`; each was caught by comparing against brute force or
  the exact integer bound, and the delivered code uses the corrected forms).
  The packet's failed approaches are correctly recorded and not used.
- **Recommended next packet.** The packet's own: the universal `Q` bound on
  `{P > 1/3} cap RES'` needs a genuinely new joint-law input (a lower bound on
  `P[N = 0] + P[N >= 2, O_0^c]` beyond the no-hit floor, or a `P_0` lower bound
  above `(P + 1/10 + s)/2` without the union bound); on the search side, the
  exact frontier's closest approach is `0.004093...` at `Y105`, so a packet
  could extend the exact family along the screened plateau or prove
  monotonicity in the run parameters so one exact word covers a tail. The
  audit adds: ship the screen code if its shapes are to be cited, and pin the
  note's statements, not only its numbers.
- **Branch and commit.** `research/506-s50-o5qsearchaudit-20261221`, based on
  `origin/research/506-s50-o5qsearch-20261221` (`f0f5a523`) with
  `origin/optimal-noisy` (`ab64b15a`) merged; signed commits per `AGENTS.md`,
  pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5QS-1--R-O5QS-2 (applied on this audit branch); every packet item passes after the repairs, the three exact family rows are independently reproduced with a disjoint 111-prime set, and the universal far-singleton statement stays OPEN**

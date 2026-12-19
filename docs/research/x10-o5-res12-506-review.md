# Independent audit of the O5 res12 packet: the no-hit floor, the ceiling of the no-hit route, and the three-word exact search (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit note; the audited packet is
[x10-o5-res12-506.md](x10-o5-res12-506.md) at `ec64da9b` on
`origin/research/506-s50-o5res12-20261219`. Verdicts are per item below; two
repairs are applied on this audit branch (R-O5R12-1 and R-O5R12-2, both to the
packet note), and an `AUDIT-STATUS` paragraph is added to the O5 entry of the
gap map. The universal O5 statement stays OPEN; O5 stays OPEN; no milestone is
completed.**

Session 50, 2026-12-19, branch `research/506-s50-o5res12audit-20261219`, based
on `origin/research/506-s50-o5res12-20261219` (`ec64da9b`) with
`origin/optimal-noisy` (`d1d12619`) merged first. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2). Exactly `eps = 1/20`; no other noise rate is considered.

The record this audit builds on, read first on `origin/optimal-noisy` and used
only in its repaired form: [x10-o5-res11-506.md](x10-o5-res11-506.md) with
[x10-o5-res11-506-review.md](x10-o5-res11-506-review.md)
(R-O5R11-1--R-O5R11-2), [x10-o5-res10-506.md](x10-o5-res10-506.md) with
[x10-o5-res10-506-review.md](x10-o5-res10-506-review.md)
(R-O5R10-1--R-O5R10-3), [x10-o5-res9-506.md](x10-o5-res9-506.md) with
[x10-o5-res9-506-review.md](x10-o5-res9-506-review.md) (R-O5R9-1--R-O5R9-9),
[x10-o5-res8-506.md](x10-o5-res8-506.md) with
[x10-o5-res8-506-review.md](x10-o5-res8-506-review.md) (R-O5R8-1--R-O5R8-7),
[x10-o5-res7-506.md](x10-o5-res7-506.md) with
[x10-o5-res7-506-review.md](x10-o5-res7-506-review.md) (R-O5R7-1--R-O5R7-2),
[x10-o5-res6-506.md](x10-o5-res6-506.md) with
[x10-o5-res6-506-review.md](x10-o5-res6-506-review.md) (R-O5R6-1), and the
earlier O5 notes and reviews they cite.

My verifier is
[verify_506_x10_o5_res12_audit.py](verify_506_x10_o5_res12_audit.py), written
for this audit and sharing no code with the packet's: my own Aho-Corasick
construction, my own modular trace factorisation (a cyclic-interval
prefix/suffix split, all-integer numpy arithmetic - `int32` step matrices,
`int64` contraction - with explicit overflow bounds, no float carrier), my own prime set (110 primes in
`[3198421, 3199997]`, 2378 bits, disjoint from every other O5 prime set on
record), my own 31-window DP, my own CRT and my own structure checks. The
default run is one family word (`F_08_150`), the longer run behind `--full` is
all three.

The packet verifier was also rerun (item 7): `6137 checks, 0 failed, OK`,
cold and cache-free, `344012 kB` peak resident, `1067.8 s` residue pass.

## 1. Item verdicts

### Item 1 - Theorem 2.1 (the floor) and Corollary 2.2 (the covering): PASS with repair R-O5R12-1

* Lemma 2.1 is correct line by line: `W_j[i] = Z[-j+i]` is the definition of
  `W_j` in Z coordinates, `Z[0] = c*` occurs exactly once because `c*` is a
  singleton of `S`, a window equal to `W_j` has `c*` at offset `j`, and hence
  `N >= 1` implies an observed `c*`.
* The floor event: in Z coordinates exactly one read position has truth
  letter `c*` (a length-`L` window of a circular truth with `h >= L` visits
  every position at most once), and there `P[Y != c*] = 1/20`; at the other
  `L-1` positions `P[Y != c*] = 59/60` (only a corruption to `c*` shows it,
  probability `(1/20)(1/3)`). The product is `(1/20)(59/60)^{L-1}`; a window
  missing `p` gives `(59/60)^L`, which is larger. The proof displays these
  two per-position probabilities as `P[Y[t] = c*]`, but the values are those
  of `P[Y[t] != c*]` (at `t = 0` in Z coordinates the truth is `c*`, so
  `P[Y[0] = c*] = 29/30`). That is R-O5R12-1, a display repair; the floor
  value is unchanged.
* `P[N = 0] >= P[no c*]` follows from Lemma 2.1, so the floor holds for every
  `S in SING` and `L >= 2`.
* Corollary 2.2: (I-RES11) Theorem 2.1 gives
  `RES''' cap {P[N=0] >= z} subseteq {1/3 < P <= c - 2z + s}` for every
  `z >= 0`; Theorem 2.1 puts `RES'''` inside the class at `z = z_0(L)`; hence
  the covering. Correct.
* Constants, exact (my `[0]`): `z_0(400) = (1/20)(59/60)^399` in
  `(0.00006117, 0.00006118)`, `2 z_0(400)` in `(0.0001223, 0.0001224)`,
  `c - 2 z_0(400) + s` in `(0.588869560346, 0.588869560347)` and
  `c + s` in `(0.588991910281, 0.588991910282)`. The improvement `2 z_0` is
  strict and the res11 end `0.588991910282...` is really improved; `z_0` is
  strictly decreasing in `L`.

### Item 2 - Theorem 2.3 (the ceiling of the no-hit route): PASS

* The derivation uses exactly two imports: (I-RES11) Theorem 2.1
  (`Q <= 1 - p_loc - P[N=0]`, hence
  `Psi_0 = P - 2Q - 1/10 >= P - 2(1 - p_loc - P[N=0]) - 1/10`), with
  `Psi = Psi_0 + 2 T_exact <= s` on `RES'''` ((I-RES8) Corollary 2.2 and
  (I-RES6) Proposition 3.2), and `P > 1/3` on `RES'''` ((I-RES8)
  Corollary 2.2). Then
  `2 P[N=0] <= 2(1 - p_loc) + 1/10 + s - P < c + s - 1/3 = 2 z_need`. Correct.
* The constant: `z_need = (c+s-1/3)/2` at `L = 400` lies in
  `(0.127829288, 0.127829289)` and equals `1 - p_loc - 7/60 + s/2` exactly
  (my `[0]`).
* Strictness: `RES'''` has `P > 1/3` strictly, so
  `P[N=0] <= z_need - (P - 1/3)/2 < z_need`. Correct.
* The logical conclusion: `{P <= c - 2z + s}` meets `{P > 1/3}` exactly when
  `z < z_need`, and on `RES'''` `P[N=0] < z_need <= z` empties the class
  `{P[N=0] >= z}` for every `z >= z_need`; no floor can both contain
  `RES'''` and empty the band. Correct as a statement about the method
  (`(DICH)` itself is untouched).

### Item 3 - Compatibility of Theorems 2.1 and 2.3: PASS

* `z_0(400) < z_need` exactly (`~6.1e-5` against `~0.1278`), and `z_0`
  decreases in `L`: the lower bound of Theorem 2.1 stays far below the upper
  bound of Theorem 2.3, so there is no tension.
* The band is nonempty: `c - 2 z_0 + s > 1/3` exactly.
* No circularity: Corollary 2.2 uses this note's Theorem 2.1 and (I-RES11);
  Theorem 2.3 uses (I-RES11) and (I-RES8) and never this note's Theorem 2.1 or
  Corollary 2.2; Theorem 2.1 uses Lemma 2.1 and (I-TRA). The dependency order
  is acyclic.

### Item 4 - The exact search: PASS

* The family of Definition 4.1 is exactly `A^8 C G^150 T^241`,
  `A^2 C G^148 T^120 G^20 T^109`, `A^8 C G^148 T^120 G^16 T^107`, all of
  length `400`. Each is `SING` with `c* = C`, primitive, outside `H^(16)`,
  with the stated cyclic runs and exact `R = 1.063532511036 /
  1.094368653646 / 1.063953550579 > 3/8` (my exact values); the `SPLITF'`
  and `SPLITCLEAN'` premises are empty (so both conditions hold), and ARC
  fails (every active letter's runs are below `169`, and
  `M(alpha,beta) >= M(15,15) = 169` because `J(alpha,beta) subseteq {0..15}`),
  so all three lie in `RES'`.
* The prime set `[3298103, 3299969]`: regenerating it from the stated top
  `3299999` with the same stopping rule gives exactly `110` primes, minimum
  `3298103`, maximum `3299969`, product `2382` bits (against the `2363`
  needed for `60^400`), so the stated set is right. It is disjoint from every
  other O5 prime set on record: every other set lies above `3898417`
  (res11's), the rest above `4.19e6`, and no O5 verifier on record uses a
  prime below `3.3e6` besides this packet; my own set `[3198421, 3199997]` is
  disjoint from it too.
* No `RES'''` member and no above-gate word with `Psi <= s`: the two
  above-gate words (`P = 0.336926`, `0.337233`) have `Psi = +0.048312` and
  `+0.048846`, both `> s = 0.029435...`, and the third is below the gate
  (`P = 0.328524`).
* The no-hit values `P[N=0] = 0.062548 / 0.060680 / 0.062656` and the covers
  `0.463896 / 0.467632 / 0.463679` reproduce in the packet verifier's rerun;
  the independent values on `F_08_150` are `0.062548` and `0.463896`.
* Independent recomputation: my verifier recomputes `F_08_150` in full - all
  `400` origin masses by CRT over the disjoint `110`-prime set
  `[3198421, 3199997]` (`2378` bits), every margin, `T_exact = 0.000081`,
  `T_run`, `P = 0.336925891805929`, `P_0 = 0.242537283578528`,
  `Psi = +0.048312` at `r = 151`, `P[N=0] = 0.062548`, `cover = 0.463896`,
  `S_sum = 1.043983332`, `Phi = -0.373761662`, `RED_exact` yes, `RES''` yes,
  `RES'''` no - every value equal to the note's at printed precision
  (`1349 checks, 0 failed, OK`). What I could afford: one full word; the
  other two words are covered by the packet verifier's cold rerun
  (`6137 checks`).

### Item 5 - The cold-run note: PASS

* The cache is documented: in the note's Section 8 (`O5_RES12_CACHE`, off by
  default, "re-validated by two fresh spot residues per word when used";
  `O5_RES12_CHUNK` for resuming; `--compute-only`) and in the verifier's
  docstring.
* No decision depends on stale or partial state. (i) My own rerun was
  cache-free and reproduced the delivered `6137 checks, 0 failed, OK`; every
  exact value was recomputed from scratch. (ii) An incomplete residue pass
  cannot decide anything: the verifier stops before the CRT
  ("chunk mode or incomplete residue pass: stopping before the CRT pass").
  (iii) A cache record is keyed by its word and prime, and the final values
  are re-derived by the CRT with range and sum checks. The honest caveat:
  the spot validation covers only two primes per word, so a corrupted record
  at another prime could in principle survive a warm run; the cache-free
  rerun is what rules this out for the delivered values. The note's
  cold-run paragraph (a run killed from outside, the cgroup OOM counter
  unchanged) is consistent with what I saw on this host, where my own cold
  run completed only slowly under external load.

### Item 6 - Scope: PASS

* O5 stays **OPEN** in the Status line, Section 0(c), Section 6, Section 10
  and the ledger; no leaf is upgraded; milestone 2 is not claimed complete;
  the gap-map entry keeps `ENTRY E23` `LABEL: OPEN` and adds only a progress
  paragraph.
* No claim removed by an earlier audit is reintroduced: `s = 0.029435...`
  (R-O5R9-1), `Q` (not `S1`) as the located step (R-O5R7-2, R-O5R8-2),
  `X6080 in RES''` (R-O5R9-5), no `Tau = T_run`, no
  `sum_{0<|d|<=m} P_d <= s - Psi_0`, no `Psi = s` crossing claim
  (R-O5R11-2) and no "equivalently" for the two sufficient routes
  (R-O5R10-2).
* No merged theorem is contradicted: the note strengthens `Q <= 1 - p_loc`
  and agrees with `Psi >= Psi_0 >= P - c` and with
  `RES''' = {P > 1/3, Psi <= s}`.
* Exactly `eps = 1/20`; no other noise rate appears. No Lean is involved, so
  no new axiom, `sorry` or `admit` (and none occurs in the text).

### Item 7 - The verifier: PASS with notes

* **Rerun.** `python3 docs/research/verify_506_x10_o5_res12.py` gives
  `6137 checks, 0 failed, OK`, the delivered count, on a cold cache-free run
  (`1067.8 s` residue pass, `344012 kB` peak resident - the note's "few
  hundred MB" and the `1.5 GB` limit are respected). The note's cold-run
  paragraph is consistent with this host: long cold runs here are killed from
  outside, and my own rerun only completed slowly under load.
* **Strength.** The checks test the stated claims at the stated strength:
  `Fraction`/integer arithmetic in every exact decision, rigorous
  atanh-series log brackets, a per-word `n p^2 < 2^53` exactness bound before
  the `float64` carrier, a toy validation of the trace against exhaustive
  enumeration of the literal read law, the `F_J` thresholds computed, all
  `400` origin masses CRT-reconstructed with range and sum checks, and the
  note and gap-map tables compared numerically at their printed precision.
* **Non-vacuity and mutations.** Not vacuous overall: I ran real mutations on
  copies (the note repaired, the cache reused). `M1` (a `P` table cell),
  `M2` (`ENTRY E23 LABEL: OPEN -> CLOSED`) and `M6` (the `Psi` argmin
  `(151) -> (152)`) are caught; the statement-level mutations `M3`
  ("no above-gate word with `Psi <= s`" -> "some ..."), `M4` (the floor
  direction `>=` -> `<=`) and `M9` (Theorem 2.3 `<` -> `>`) **survive**. The
  tables and a few tokens are pinned; the note's statements are not.
* **Exact parsing.** Single values are pinned by exact parsing, not substring
  tests: table rows are split on `|`, each cell must match a full decimal
  regex and agree numerically at its printed precision, the E23
  `LABEL`/`NODE` are exact line matches, and the gap-map decimals are
  compared as a whole list. Some pins are consistency pins against
  hard-coded literals (the `s` token, the gap-map decimal list) rather than
  against exact values, and the `[C]` re-check `x % p == res` is automatic
  once the CRT used those residues; the independent evidence for the masses
  is the prime set and the range/sum certification.
* **Files.** It reads only the note and the gap map from its own directory,
  both in the repository; `numpy` is the only non-standard-library
  dependency. It does not depend on files absent from the repository.
* **Documentation defect** (no decision depends on it): the module docstring
  states `z_0(L) = (19/20)(59/60)^(L-1)` in two places, while the code checks
  the correct `(1/20)(59/60)^(L-1)` (`[A]`, against exhaustive enumeration);
  the docstring is wrong, the check is right.

### Item 8 - The gap-map update: PASS

* The res12 paragraph states the floor, the covering with `0.588870` (a
  truncation of `0.588869560346...`) against `0.588992` (the rounding of
  `0.588991910...`), the improvement `0.000122`, the ceiling `0.127829`, the
  three-word search with its margins, no-hit masses and band, and the OPEN
  status. Every decimal is at my exact value, it is labelled "unaudited", and
  it upgrades no label (`ENTRY E23` stays `LABEL: OPEN`).
* I added an `AUDIT-STATUS` paragraph with this audit's verdict; no label
  changed.

## 2. Repairs applied

Both repairs are narrowing displays in [x10-o5-res12-506.md](x10-o5-res12-506.md),
each with a dated repair note in place; no mathematical claim and no pinned
value changes.

* **R-O5R12-1** (Section 2, Theorem 2.1 proof). The sentence
  "`P[Y[t] = c*] = 1/20` at `t = 0` and `1/60` elsewhere" displays the
  probabilities of the complementary events: the values are
  `P[Y[0] != c*] = 1/20` and `P[Y[t] != c*] = 59/60` for `t != 0`
  (`P[Y[t] = c*] = 1/60` there). Corrected to the complementary form; the
  floor `(1/20)(59/60)^{L-1}` is unchanged.
* **R-O5R12-2** (Remark 2.1a). "any event forcing `N = 0` must block every
  observed `c*`" is not true as stated: a read can show a `c*` that is not at
  a hit origin and still have `N = 0`. Narrowed to "must block every hit,
  and every hit needs an observed `c*` (Lemma 2.1)".

## 3. What is not established

Nothing here closes O5 or decides `(DICH)`: `RES'''` emptiness stays open, the
band `{1/3 < P <= c+s}` has no `Psi > s` proof (the no-hit route is now capped
by Theorem 2.3), and `(P-sound)` on the rest of `RES''`, `(P-complete)` on
`U \ E_16`, `B > L` and composition into `X10'` remain open. The three-word
search is a finite statement and not a general bound.

The failed approaches of Section 7 and the ledger are confined to those
places; none is a proof line. Their figures are heuristic displays: the
`1 - (35/20)(19/20)^15 = 0.1892...` and `E[0.1892^K] ~ 0.005` (with
`K ~ Poisson(6.67)`) reproduce (`0.18924...`, `exp(-6.67(1 - 0.1892)) =
0.00455...`), the "about `0.0016`" is not derived in the note, and `Tau` in
the third bullet is not defined in this note (res9's `Tau < T_run` repair
stays in force). No decision depends on any of them.

## Ledger

- **Question.** Independent audit of the O5 res12 packet at `ec64da9b`: the
  universal no-hit floor `P[N = 0] >= z_0(L)` and the unconditional covering
  `RES''' <= {1/3 < P <= c - 2 z_0 + s}`, the ceiling
  `P[N = 0] < z_need` on `RES'''`, their compatibility, the three-word exact
  search with its prime set and no-hit values, the cold-run note, scope, the
  verifier and the gap-map update.
- **Result.** Items 1-6 PASS (item 1 with repair R-O5R12-1), item 7 PASS with
  notes, item 8 PASS. Two repairs applied. The `F_08_150` row and its no-hit
  values reproduce exactly with my own code and the disjoint prime set
  `[3198421, 3199997]` (`1349 checks, 0 failed, OK`); the other two words are
  covered by the packet verifier's cold rerun (`6137 checks, 0 failed, OK`).
- **Epistemic class.** Audit note with independent exact verification: my own
  code, my own prime set, exact integer/rational decisions, two narrowed
  displays.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; the packet's Section 1 imports at their audited scopes.
- **Evidence.** [verify_506_x10_o5_res12_audit.py](verify_506_x10_o5_res12_audit.py)
  (`1349 checks, 0 failed, OK` on `F_08_150`; resumable dev cache for the long
  residue pass, off by default); the packet verifier's cold rerun
  (`6137 checks, 0 failed, OK`, `344012 kB`); the mutations of item 7.
- **Failed approaches.** Cold runs of my verifier on this loaded shared host
  were killed from outside (the same phenomenon the packet records), so its
  residue pass was resumed from its own documented chunk cache; the cached
  records are then cross-validated by the note pins they reproduce. An
  all-three-word run in the default time budget: the per-prime cost here makes
  three words about an hour, so the default run covers `F_08_150` and the
  packet verifier's cold rerun covers all three.
- **Recommended next packet.** The packet's own: `Psi > s` on
  `{1/3 < P <= c+s} cap RES'` remains the universal statement; the no-hit
  route is capped, so the remaining Route-A options are a `P_0` lower bound
  stronger than `P - c` or a `T_exact` lower bound above `(s - Psi_0)/2`, or
  the far-singleton subclass where `Psi = Psi_0`.
- **Branch and commit.** `research/506-s50-o5res12audit-20261219`, based on
  `origin/research/506-s50-o5res12-20261219` (`ec64da9b`) with
  `origin/optimal-noisy` merged; signed commits per `AGENTS.md`, pushed to
  `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R12-1--R-O5R12-2 (applied on this audit branch); every packet item passes after the repairs, the `F_08_150` row is independently reproduced with a disjoint prime set, and the universal O5 statement stays OPEN**

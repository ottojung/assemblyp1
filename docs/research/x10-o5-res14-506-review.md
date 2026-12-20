# Independent audit of the O5 res14 packet: the `RES'''` constraint box, its satisfiability, and the three-word exact search (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`, `L >= 400`)

Status: **independent audit note; the audited packet is
[x10-o5-res14-506.md](x10-o5-res14-506.md) at `17f5e19e` on
`origin/research/506-s50-o5res14-20261219`. Verdicts are per item below; one
repair is applied on this audit branch (R-O5R14-1, to the packet note), and an
`AUDIT-STATUS` paragraph is added to the O5 entry of the gap map. The
universal O5 statement stays OPEN; O5 stays OPEN; no milestone is
completed.**

Session 50, 2026-12-20, branch `research/506-s50-o5res14audit-20261219`, based
on `origin/research/506-s50-o5res14-20261219` (`17f5e19e`) with
`origin/optimal-noisy` merged first. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2). Exactly `eps = 1/20`; no other noise rate is considered.

The record this audit builds on, read first on `origin/optimal-noisy` and used
only in its repaired form: [x10-o5-res13-506.md](x10-o5-res13-506.md) with
[x10-o5-res13-506-review.md](x10-o5-res13-506-review.md)
(R-O5R13-1--R-O5R13-4), [x10-o5-res12-506.md](x10-o5-res12-506.md) with
[x10-o5-res12-506-review.md](x10-o5-res12-506-review.md)
(R-O5R12-1--R-O5R12-2), [x10-o5-res11-506.md](x10-o5-res11-506.md) with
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
earlier O5 notes and reviews they cite (res5, res4, res3, res2, res, wit, vote,
mass, trace, next), each with its repair labels. The repaired forms in force
are respected: `s = sqrt(ln 2/(2L)) = 0.0294352505...` (R-O5R9-1), the
Corollary 3.2 condition as the first display only (R-O5R9-2), `Q` (not `S1`)
as the located step (R-O5R7-2, R-O5R8-2), `X6080 in RES''` (R-O5R9-5), no
`Tau = T_run` (R-O5R9-4), no `Psi = s` crossing claim (R-O5R11-2) and no
"equivalently" for the two sufficient routes (R-O5R10-2).

My verifier is
[verify_506_x10_o5_res14_audit.py](verify_506_x10_o5_res14_audit.py), written
for this audit and sharing no code with the packet's: my own Aho-Corasick
construction, my own modular trace factorisation (`T_d = tr(Seg_d . REST_d)`
with `PRE`/`SUF` products and the wrapped-origin `LEFT`/`MID`/`RIGHT` pieces,
all-integer decisions with the `n p^2 < 2^53` exactness bound), my own prime
set (111 primes in `[2798611, 2799991]`, disjoint from the packet set
`[2898503, 2899997]` and from every other O5 prime set on record), my own
31-window hit DP, two-window joint DP, `F_J` automaton, CRT, and structural
checks. The default run is the constants block only; `--full` covers all
three family words. The delivered run is `--full` with the documented
resumable cache (seeded by my independent scratch residues and spot-validated
per word): `3744 checks, 0 failed, OK`. Cold residue runs on this host were
killed from outside (SIGKILL), as the packet records; the cache resumes them
in chunks without changing a decision.

## 1. Item verdicts

### Item 1 - Theorem 2.1 (the `RES'''` constraint box): PASS with repair R-O5R14-1

Every line is a valid consequence of the audited imports at their repaired
scopes, checked line by line:

* `1/3 < P`: (I-RES8) Corollary 2.2 (`RES''' = {P > 1/3, Psi <= s}`). The upper
  end `P <= c - 2 z_0(L) + s`: (I-RES12) Corollary 2.2, itself (I-RES11)
  Theorem 2.1 with `z = z_0(L)` from (I-RES12) Theorem 2.1. Valid.
* `Psi_0 <= s`: (I-RES8) Corollary 2.3 (`Psi_0 <= Psi <= s` on `RES'''`).
  `Psi = Psi_0 + 2 T_exact`: (I-RES6) Proposition 3.2. `Psi <= s`: the
  definition of `RES'''` via Corollary 2.2. Valid.
* `Q > (7/30 - s)/2 > 0.1019`: the identity `Psi_0 = P - 2Q - 1/10` with
  `Psi_0 <= s` and `P > 1/3` gives `Q >= (P - 1/10 - s)/2 > (7/30 - s)/2`.
  Valid; this is exactly the repaired `Q` step (not `S1`).
* `P_0 <= (P + 1/10 + s)/2`: (I-RES8) Corollary 2.3. Valid.
* `z_0(L) <= P[N=0]`: (I-RES12) Theorem 2.1 (probability no position shows
  `c*`; repaired form R-O5R12-1). `P[N=0] < z_need = (c+s-1/3)/2`: (I-RES12)
  Theorem 2.3. Valid.
* `T_exact <= (s - Psi_0)/2`: `Psi <= s` again. `min(A_m,B_m) <= (s-Psi_0)/2`
  at every counter: (I-RES9) Corollary 3.2, first display only (R-O5R9-2).
  Valid.

Rigorous constants recomputed in my verifier `[0]` (atanh-series `ln`
brackets, `isqrt` square-root brackets, exact rationals):

* `s(400) = 0.0294352505628...`, truncating to `0.0294352505`;
  `c = 0.559556659718820...`; `c + s in (0.5889919102, 0.5889919103)`.
* `z_0(400) = (1/20)(59/60)^399 = 0.00006117496...`;
  `c - 2 z_0(400) + s(400) in (0.588869560346, 0.588869560347]`.
* `(7/30 - s)/2 > 0.1019` (value `0.101982...` at `s = s(400)`, using the
  upper `s` bracket for the strict bound).
* `(c + 2s + 1/10)/2 <= 0.359214` (value `0.359213...`).
* `z_need = (c+s-1/3)/2 <= 0.127829289` and `> 0.127829288`.

One scope clarification, applied as **R-O5R14-1**: the note's bracket is at
`L = 400`, while the display reads for general `L >= 400`. The constant
does bound every `L >= 400` (my verifier checks `400 <= L <= 2000` exactly
and the tail `L > 2000` by `c + s(2001) < 0.588869560347`), and the note now
says so in a dated repair note. No value changes.

### Item 2 - Theorem 2.2 (the exact tuple is satisfiable): PASS

With my own exact rational arithmetic (`[G]` in my verifier), the tuple
`(P, P_0, S_sum, Sigma0, S1, P[N=0]) = (7/20, 1/5, 73/100, 29/50, 3/20, 7/100)`
satisfies every listed inequality, including: `Q = 3/20`, `Psi_0 = -1/20 < s`
(strictly, against the lower `s` bracket); `P > 1/3`;
`P <= c - 2 P[N=0] + s`; `Q > (7/30-s)/2`; `Q <= 1 - p_loc - P[N=0]`
(`0.15 <= 0.159778...`); `P_0 <= (P+1/10+s)/2`; `P_0 >= p_loc - Sigma0`
(`0.20 >= 0.190221...`); `P_0 >= P - S1` with equality (`1/5 = 7/20 - 3/20`);
`P_0 <= min(P, p_loc)`; the four floors of (I-RES10) Proposition 2.2
(`Psi_0 >= P - c`, `Psi_0 >= Phi`, etc., with `Phi = -0.059778... <= Psi_0`);
`Sigma0 <= S_sum`, `S1 = S_sum - Sigma0`; `P[N=0] <= 1 - p_loc - Q`
(`0.07 <= 0.079778...`); `P[N=0] < z_need`; `P <= 2(1-p_loc-P[N=0])+1/10+s`;
and `T_exact = 0 <= (s-Psi_0)/2`.

This really implies no derivation from those recorded inequalities alone can
prove `RES'''` empty: the tuple is a point of that inequality system with
`P > 1/3` and `Psi_0 < s` (and `P[N=0] = 0.07` between `z_0(L) <= 0.000062`
for `L >= 400` and `z_need`), so any such derivation would apply to it and
yield a contradiction. The scope is exactly the listed recorded inequalities
(Theorem 2.2's own list); the run line enters through the `T_exact = 0`
condition, `A_m/B_m` and `Tree` not being tuple variables. The note says
this correctly: Remark 2.2a calls it a statement about the method, and no
claim is made that the tuple is realised by a word.

### Item 3 - The three-word exact search at `L = 400`: PASS

* Family: `F5_02_151_120_16`, `F_03_151`, `Q_16_120` exactly as in Definition
  4.1, all length `400`. Structural `RES'` facts reproduced exactly with my
  own code (`[B]`): `SING` with `c* = C`, primitive, outside `H^(16)` (the 400
  cyclic 16-windows are not pairwise distinct), the exact cyclic runs of
  Definition 4.1, `R = 1.086511667871 / 1.070046609283 / 0.837509205950 >
  3/8` at printed precision, and ARC / `SPLITF'` / `SPLITCLEAN'` failing
  (for `Q_16_120` the `SPLITF'` premise holds and `F(16)F(120) > 1/3`
  exactly; for the other two words and for clean neighbourhood the split
  premises are empty).
* Prime set: the packet set is exactly the 111 primes in
  `[2898503, 2899997]` (2383 bits, `> 2363 = bitlength(60^400)`), all below
  `2.9e6`. Every other recorded O5 CRT set on record lies at or above
  `2998313` (the res13 audit set, the nearest), so the packet set is
  disjoint from every other O5 prime set, as claimed. My own set
  `[2798611, 2799991]` is likewise disjoint from the packet set and from all
  others.
* No `RES'''` member and no word with `Psi <= s`: all three words are
  `RED_exact` (minimal `u* = 7 / 5 / 3`, with `u*-1` failing where `u* > 3`),
  so none is in `RES'''`; the two above-gate words have
  `Psi = +0.046337` (`1.574` times `s`) and `+0.120455` (`4.092` times `s`);
  the third is below the gate (`P = 0.330146`) with `Psi = +0.042988`
  (`1.460` times `s`), still above `s`, and below the gate (I-GATE) covers
  it. The largest exact `Q` is `0.097659` (`Q_16_120`), below
  `(7/30 - s)/2 > 0.1019`.
* Independent recomputation, with my own code and the disjoint prime set
  `[2798611, 2799991]`: **all three words** in full - every one of the `400`
  origin masses by CRT for each word, every residue re-checked, every origin
  in `[0, 60^400)`, `P[N=0] + P[N=1] <= 1`, and every margin. The exact
  values equal the note's at printed precision:
  `P = 0.330145712056833 / 0.334596022959695 / 0.412519700918815`,
  `P_0 = 0.236469020791411 / 0.240394289816086 / 0.314861072483081`,
  `Psi = +0.042988 (r=152) / +0.046337 (152) / +0.120455 (384)`,
  `T_exact = 0.000098 / 0.000072 / 0.001626`,
  `Q = 0.093677 / 0.094202 / 0.097659`,
  `P[N=0] = 0.061003 / 0.062014 / 0.080069`. What I could afford: the full
  three-word family (the packet's three-word limit), not a larger search.
* `S_sum`, `Sigma0`, `S1` and `Phi` are reproduced by my own 31-window DP and
  two-window joint DP (`f(0) = p_loc` exactly), and the note's display table
  agrees at printed precision; `Q <= 1 - p_loc - P[N=0]`,
  `P_0 >= p_loc - Sigma0`, `S1 >= Q` and the four floors all hold exactly.

### Item 4 - Consistency between the box and the search: PASS

The two above-gate words have margins above `s` (`Psi - s > 0.017` in both
cases, exactly), so they cannot be `RES'''` members - consistent with the
box. The third word is the explained exception: it is below the gate
(`P = 0.330146 <= 1/3`), so the box's `RES'''`-only lines (`Psi_0 <= s`,
`Q > 0.1019`, `P[N=0] < z_need` as a `RES'''` necessary condition) do not
apply to it; it is instead covered by (I-GATE), and it in fact has
`Psi > s` all the same. Every searched value respects the band
(`P <= 0.588869560347` for the above-gate words) and the located inequalities
checked in item 3; no unexplained exception remains.

### Item 5 - Scope: PASS

* O5 stays **OPEN** in the Status line, Section 0(c), Section 6, Section 10,
  the ledger and the gap map; `(DICH)` is open; no leaf is upgraded;
  milestone 2 is not claimed complete; no general lower bound is claimed.
* No claim removed by an earlier audit is reintroduced: the repaired forms
  in force are all respected (checked each of R-O5R13-1--R-O5R13-4,
  R-O5R12-1--R-O5R12-2, R-O5R11-1--R-O5R11-2, R-O5R10-1--R-O5R10-3,
  R-O5R9-1--R-O5R9-9 in the text).
* No merged theorem is contradicted: the box collects (I-RES12)'s covering,
  (I-RES8)'s `Psi_0`/`P_0` lines, (I-RES9)'s first-display run condition and
  (I-RES12)'s no-hit range without strengthening any of them beyond their
  scopes; Theorem 2.2 is scoped to the listed inequalities.
* Exactly `eps = 1/20`; no other noise rate appears. No Lean is involved, so
  no new axiom, `sorry` or `admit` (none occurs in the packet note or
  verifier as a claim).

### Item 6 - The verifier: PASS with notes

* **Rerun.** `python3 docs/research/verify_506_x10_o5_res14.py` gives
  `8562 checks, 0 failed, OK`, the delivered count: `277 MB` peak resident
  (child maximum RSS `277.25 MB` measured here, matching the note) and `43 s`
  on a fully warm cache. Cold runs without the cache were killed from
  outside (SIGKILL) part-way through the residue pass on this host here as
  well; the documented resumable cache (`O5_RES14_CACHE`, `O5_RES14_CHUNK`,
  `--compute-only`, two spot residues re-validated per word) completes it in
  chunks without changing a decision.
* **Strength.** The checks test the stated claims at the stated strength:
  `Fraction`/integer arithmetic in every exact decision, rigorous
  atanh-series log brackets, a per-word `n p^2 < 2^53` bound before the
  `float64` carrier, toy validation of the trace against exhaustive
  enumeration of the literal read law, the `F_J` thresholds computed, all
  `400` origin masses CRT-reconstructed with range and sum checks, and the
  note and gap-map tables compared numerically at their printed precision.
* **Non-vacuity and mutations.** Not vacuous overall. Its internal mutations
  (`M1`-`M9`) are real, and I ran two external mutations on copies (warm
  cache): a one-digit mutation of a `P` table cell is **caught**
  (`8562 checks, 1 failed, FAILED`); a statement-level mutation
  ("no `RES'''` member" -> "a `RES'''` member") **survives**
  (`8562 checks, 0 failed, OK`). The tables and single values are pinned;
  the note's theorem prose is not.
* **Exact parsing.** Single values are pinned by exact parsing, not substring
  tests: table cells are split on `|` and compared numerically at their
  printed precision, prose tokens are parsed and compared as exact values or
  exact bounds, sequences of three decimals are parsed positionally, and the
  gap-map decimals are compared as a whole list. Weaknesses: some pins are
  against hard-coded expected literals (the gap-map decimal list, the
  `1.460/1.574/4.092` factor table), though each is itself checked against
  the exact computed value; and the `[C]` re-check `x % p == res` is
  automatic once the CRT used those residues - the independent evidence for
  the masses is the prime set and the range/sum certification (reproduced
  here with a disjoint prime set).
* **Files.** It reads only the note and the gap map from its own directory,
  both in the repository; `numpy` is the only non-standard-library
  dependency. It does not depend on files absent from the repository.

### Item 7 - The gap-map update: PASS

* The res14 progress paragraph states the box, the tuple, the prime set and
  margins, and the OPEN status. Every decimal is at the exact value (checked
  as a whole parsed list by the packet verifier `[E]` and consistent with my
  recomputation), it is labelled "(2026-12-19, O5 res14 packet; unaudited)",
  and it upgrades no label: `ENTRY E23` stays `LABEL: OPEN`.
* I added an `AUDIT-STATUS` paragraph with this audit's verdict; no label
  changed.

## 2. Repairs applied

One repair, a scope clarification in [x10-o5-res14-506.md](x10-o5-res14-506.md)
with a dated repair note in place; no mathematical claim and no pinned value
changes.

* **R-O5R14-1** (Section 2, Theorem 2.1 proof). The numerical bracket
  `c - 2 z_0(400) + s <= 0.588869560347` is at `L = 400`; the display's last
  inequality is now explicitly recorded to hold for every `L >= 400` with
  the same constant (exact finite check `400 <= L <= 2000` plus tail bound
  in the audit verifier). The packet verifier's pins are unaffected.

## 3. What is not established

Nothing here closes O5 or decides `(DICH)`: `RES'''` emptiness stays open,
the band `{1/3 < P <= c+s}` has no `Psi > s` proof, and the box is proved
satisfiable from the recorded inequalities alone, so a closure needs a
genuinely new input as the note records. `(P-sound)` on the rest of `RES''`,
`(P-complete)` on `U \ E_16`, `B > L` and composition into `X10'` remain
open. The three-word search is a finite statement and not a general bound.

## Ledger

- **Question.** Independent audit of the O5 res14 packet at `17f5e19e`:
  Theorem 2.1 (the `RES'''` constraint box, every constant as a rigorous
  interval), Theorem 2.2 (the exact tuple and its implication), the
  three-word exact search at `L = 400` with its prime set and margins,
  box/search consistency, scope, the verifier and the gap-map update.
- **Result.** Items 1-5 and 7 PASS (item 1 with repair R-O5R14-1); item 6
  PASS with notes. One repair applied. All three family rows reproduce
  exactly with my own code and the disjoint prime set `[2798611, 2799991]`
  (`3744 checks, 0 failed, OK`), including the margins
  `+0.042988 / +0.046337 / +0.120455` and the largest exact `Q = 0.097659`;
  the packet verifier reruns green (`8562 checks, 0 failed, OK`, `277 MB`).
- **Epistemic class.** Audit note with independent exact verification: my own
  code, my own prime set, exact integer/rational decisions, one clarified
  statement.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; the packet's Section 1 imports at their audited scopes.
- **Evidence.** [verify_506_x10_o5_res14_audit.py](verify_506_x10_o5_res14_audit.py)
  (`3744 checks, 0 failed, OK` on all three words; resumable development
  cache, off by default); the packet verifier's rerun; the mutations of
  item 6.
- **Failed approaches.** My first `sqrt_bounds` used float `** 0.5` on a huge
  integer and the correction loop did not terminate in practice; replaced by
  exact `math.isqrt` (the bracket is then a two-line exact check). Long cold
  runs of both verifiers were killed from outside on this shared host (the
  same phenomenon the packet records), so both residue passes were completed
  with their documented chunk caches; cached records are spot-validated and
  cross-checked by the note pins they reproduce.
- **Recommended next packet.** The packet's own: `Psi > s` on
  `{1/3 < P <= c+s} cap RES'` remains the universal statement; the box shows
  the next input must be genuinely new - a joint-law input for `P_0` beyond
  union/tree/no-hit bounds (the `Q > 0.1019` line says where it must bite),
  a `T_exact` lower bound on `RES'''` words, or the far-singleton subclass
  where the problem is the single inequality `Psi_0 > s`.
- **Branch and commit.**
  `research/506-s50-o5res14audit-20261219`, based on
  `origin/research/506-s50-o5res14-20261219` (`17f5e19e`) with
  `origin/optimal-noisy` merged; signed commits per `AGENTS.md`, pushed to
  `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repair R-O5R14-1 (applied on this audit branch); every packet item passes after the repair, all three family rows are independently reproduced with a disjoint prime set, the box and its satisfiability are re-derived, and the universal O5 statement stays OPEN**

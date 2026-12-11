# Independent audit of the session-49 middle-band notes (#506)

Status: **independent audit note with finite exact checks**, written by an
auditor who wrote neither audited note, 2026-12-11 UTC. Issue #506, milestone
2, exactly `eps = 1/20` symmetric substitution noise, under the scope lock in
`docs/research/joint-input-linear-goal-506.md`. This audit proves no new
estimator, no lower bound on `N*`, and no completed milestone.

Materials audited, fetched from `origin` at the stated heads:

* `docs/research/middle-band-506.md` with
  `docs/research/verify_506_middle_band.py` on
  `origin/research/506-s49-midband-20261211` at `c0ae234` (note 1 below);
* `docs/research/three-stage-middle-band-506.md` with
  `docs/research/verify_506_three_stage.py` on
  `origin/research/506-s49-midband2-20261211` at `98b4829` (note 2 below).

Both audited verifiers pass unchanged when run from the repository root
(recorded output in §D). The accepted notes on `main` were read first
(benchmark/scope lock, bounded-defect, sparse-lag, filtered-spectrum,
partial-rotation-ambiguity, and the count-one witness note at `c43083c` on its
own branch, which note 1 cites for its Lemma 1 / Theorem 1).

Companion verifier: `verify_506_middle_band_audit.py` in this directory
(standard library only; exact `Fraction`/integer arithmetic except for
explicitly labelled floating-point rate comparisons with large margins).

## Summary of verdicts

Verdicts are per claim: **PASS**, **PASS with stated repairs**, or **FAIL**
(as stated). "PASS with stated repairs" means the mathematical content is
correct after the repair written in this audit; the audited text as written
does not yet contain that repair.

| Claim | Verdict |
|---|---|
| Note 1, Theorem 3(1): band, primitivity, singleton fibre | PASS with stated repairs |
| Note 1, Theorem 3(2): no count-one pattern of degree `<= q-2` | PASS |
| Note 1, Theorem 3(3): minimum count-one degree exactly `q-1` | PASS with stated repairs |
| Note 1, Theorem 3(4): cost factor `(alpha^2)^(q-1)` | PASS with stated repairs (exact display FAIL) |
| Note 1: obstruction framed as restricted-model, not a lower bound | PASS |
| Note 1: m-sequence lies in the uncovered target region for all `q >= 5` | FAIL (for large `q`) |
| Note 1, §4(b) conditional composition | PASS with stated repairs |
| Note 2, Lemma 2.2 budget ceiling `U >= h` | PASS |
| Note 2, Lemma 2.3 affordability | PASS with stated repairs |
| Note 2, Theorem 3.4 three-stage composition | FAIL as stated (repairable form in §C) |
| Note 2, Lemma 4.2 shift-and-add separation | PASS |
| Note 2, Lemma 4.3 clustering lemma | FAIL as stated (counterexample in §B.3) |
| Note 2, Lemma 4.4 spectrum/traversal | PASS with stated repairs |
| Note 2, Lemma 4.5 multiplicity selection | FAIL as stated (repaired form in §C) |
| Note 2, Theorem 4.6 m-sequence Stage 1 | FAIL unconditional; conditional implication PASS with repairs modulo a repaired clustering lemma |
| Note 2, §5 Stage-2 branches (C)/(A) in the middle band | FAIL (imported scope is near-full only) |
| Note 2, Lemma 6.1 implication `(MIX)+(CR) => KL >= cL/B^4` | PASS (algebra) |
| Note 2, `(CR)` as stated for all `u` | FAIL (false; counterexample in §B.6) |
| Note 2, Lemma 6.2 autocorrelation identity and `(MIX)` for m-sequences, `C_mix <= 2` | PASS |
| Note 2, `(MIX)` with `C_mix = O(1)` for arbitrary competitors | FAIL (false; §B.6) |
| Note 2, conditional `KL >= (49/900) L/B^4` | PASS with stated repairs (repaired constant in §C; premises as stated are false) |
| Note 2, §7 open list `(O1), (O1''), (O2), (O3), (O4)` is exactly what remains | FAIL (incomplete and partly misstated; corrected list in §B.7) |

Neither note establishes the middle-band uniform theorem, and neither is
repaired by this audit into one. Note 1's Theorem 3 core (items 1–3) is
correct and is a genuine restricted-route obstruction. Note 2's ceiling,
separation, and autocorrelation identities are correct; its composition
theorem, clustering lemma, multiplicity lemma, and separation premises are
not correct as stated, for the concrete reasons below.

## A. Note 1 (`middle-band-506.md` at `c0ae234`)

Benchmark notation is as in note 1 §1: `V = 3307/3136`,
`K = ceil(L sqrt(V^L))`, band `B_M = {h >= L : 6L/5 <= h < K}`.

### A.1 Theorem 3(1): band, primitive, singleton fibre — PASS with repairs

For `q >= 4`, `h = 2^q - 1`, `L = floor(5h/6)`, `S[x] = Tr(alpha^x)`:

* **Band lower edge.** `L <= 5h/6` gives `6L/5 <= h` immediately. Correct.
* **Band upper edge `h < K`.** The note's proof reduces this to
  `V^(h/3) > h/L`, then asserts it "for all `h >= 15` (checked exactly for
  `h = 15..1000`)". A finite check to 1000 is not a proof for all `h`, and
  the verifier's line `V ** Fraction(h, 3)` is in fact evaluated in floating
  point, not exactly. The statement is nevertheless true for all `h >= 15`,
  with this repair: `V^5 > 19/15` exactly
  (`(3307/3136)^5 > 19/15`, verifier block 1), `V^(h/3) >= V^5` for
  `h >= 15`, and `h/L <= 19/15` for all `h >= 15` along
  `L = floor(5h/6)` (for `15 <= h <= 29` by direct exact check, maximum
  `19/15` at `h = 19`; for `h >= 30`, `L >= 5h/6 - 1 >= 4h/5`, so
  `h/L <= 5/4`). Hence `K >= L V^(L/2) >= L V^(h/3) > h`, using
  `L >= 5h/6 - 1` and `5h/12 - 1/2 >= h/3` iff `h >= 6`. Verdict: statement
  PASS, proof as written incomplete; repair supplied and checked.
* **Primitivity.** Correct provided `alpha` is a primitive element of
  `GF(2^q)^*` (multiplicative order `h`); the note should say this
  explicitly ("m-sequence" presupposes it). A shift by `0 < p < h` fixing
  `S` would give `Tr(alpha^x (alpha^p - 1)) = 0` for all `x`, forcing
  `alpha^p = 1`, a contradiction.
* **Singleton own-length `L`-spectrum fibre.** Correct. Distinct rotations
  of an m-sequence differ in exactly `2^(q-1)` positions (shift-and-add:
  `s[x] + s[x+d]` is a shift of `s`, of weight `2^(q-1)`). The floor in
  `L = floor(5h/6)` needs one line the note omits:
  `L > 5h/6 - 1 >= (h+1)/2` for `h >= 5`, i.e.
  `L - 1 > h - 2^(q-1) = (h-1)/2`, so no two rotations agree on `L-1`
  consecutive positions. Hence all `(L-1)`-mers are distinct, the
  `L`-spectrum graph has in/out-degree one at every vertex, and `S` itself
  is a closed walk using every edge, so the graph is one directed cycle
  with a unique Euler circuit up to rotation. Any word of length `h` with
  the same `L`-spectrum multiset spells that circuit. PASS with repairs.

### A.2 Theorem 3(2): every pattern of degree `r <= q-2` has count `!= 1` — PASS

The rank argument is correct. Starts `x` correspond bijectively to
`y = alpha^x in GF(2^q)^*`; a pattern is `r` linear equations
`Tr(alpha^{d_i} y) = b_i` of rank `rho <= r`. In the image, the affine
solution space in `GF(2^q)` has `2^(q-rho)` points; removing `y = 0` when
`b = 0` gives `2^(q-rho) - 1`, and for `b != 0` all solutions are nonzero.
Out-of-image targets give `0`. Since `q - rho >= 2`, every nonzero count is
`>= 3`. Letters outside `{A,C}` give count `0`. This covers all offsets by
cyclic translation invariance. No repair needed. Finite exhaustive checks
for `q = 4, 5` in both verifiers agree (19,938 patterns).

### A.3 Theorem 3(3): minimum count-one degree exactly `q-1` — PASS with repairs

The consecutive all-`A` pattern at offsets `0, ..., q-2` has count one:
its functionals `y |-> Tr(alpha^i y)`, `0 <= i <= q-2`, are independent.
This needs the explicit justification that `1, alpha, ..., alpha^(q-1)` are
a basis of `GF(2^q)` over `GF(2)`, i.e. `alpha` has minimal-polynomial
degree `q` (true for a multiplicative primitive element: an element of a
proper subfield `GF(2^d)`, `d < q`, has order dividing `2^d - 1 < h`), and
that `q - 2 <= L - 1` (true for `q >= 4`, `L = floor(5(2^q-1)/6)`). With
those two lines added, PASS. Together with §A.2 the minimum count-one
degree over all patterns (any span `< L`) is exactly `q-1`.

### A.4 Theorem 3(4): the `(alpha^2)^(q-1)` cost factor — PASS with stated repairs; exact display FAIL

`alpha = 59/56`, `alpha^2 = 3481/3136 > 1`, correct. The argument that the
audited count-one template's constant `W = R^2 alpha^(2R)/eta + 1/eta^2`
satisfies `W >= alpha^(2r) >= (alpha^2)^(q-1)` for `R >= r >= q-1`,
`eta <= m/L <= 1`, is correct. The thematic conclusion — on this family the
placement-average length route through Lemma 1 of the count-one note has
prescribed sufficient count larger than the band scale by the unbounded
factor `(alpha^2)^(q-1)` — is correct. Three repairs are required:

1. **Spurious factor `t` in the exact display.** The template takes
   `t+4` groups of `2^14 W U^4 / L` reads (`U >= h`), i.e. prescribed total
   `(t+4) 2^14 W h^4 / L` at scale, with **no** additional factor `t`. The
   displayed bound `(t+4) 2^14 (alpha^2)^(q-1) h^4 t / L` overstates the
   template's own prescribed count by exactly `t` (verifier block 5 checks
   the ratio is `t`). Corrected display in §C.
2. **"Sufficient count" is a property of the proof template, not of the
   pattern.** Lemma 1 is an upper bound on variance; the template plugs
   that bound in. The theorem therefore lower-bounds the sample count
   *prescribed by that proof*, not the true sample complexity of using this
   pattern (a sharper variance analysis for this specific pattern is not
   ruled out), and a fortiori not `N*`. The note's Scope paragraph does say
   this ("one count-one pattern plus the audited placement-average
   bound"); item 4's wording "has sufficient sample count at least" should
   carry that qualifier wherever quoted.
3. **Asymptotic constant.** `(alpha^2)^(q-1) = alpha^(-2) h^(log2(alpha^2))
   (1+o(1))`, not `h^(log2(alpha^2)) (1+o(1))` (constant `1/alpha^2`,
   checked in verifier block 5). The matching upper bound
   `O((q-1)^2 (alpha^2)^(q-1) h^4 t/L)` via the same witness
   (`m = L-q+2 = Theta(L)`) is correct, so "tight up to `poly(q)`" is
   correct **for the template**, with the lower bound read as
   `Omega((alpha^2)^(q-1) h^4 t/L)` up to the bounded factor `(t+4)/t`.

### A.5 Restricted-model framing — PASS

The packet's central framing check passes. Note 1 states in §3 that
Theorem 3 "is a statement about this route (one count-one pattern plus the
audited placement-average bound), not a lower bound on `N*` and not a
general lower bound on word-RAM algorithms"; its Scope paragraph repeats
that it "says nothing about `N*`, about other estimators, or about general
word-RAM lower bounds"; §7 and §8 repeat it. No general lower bound is
claimed anywhere in note 1. The only repair needed is §A.4(2): keep the
"plus the audited bound / prescribed by the template" qualifier attached to
item 4 and to the word "costs".

### A.6 Target-region placement for all `q >= 5` — FAIL for large `q`

Note 1's Scope paragraph argues the family lies in the uncovered target
region (band minus bounded-defect, sparse-lag, bounded-close-start `(C_Q)`,
and degree-3 marker classes), citing a verifier check "at `q = 4..10` …
the radius `12(Q+1)a` already exceeds `(h+1)/2` for every `Q = 1..6`, so
every start is close and `(C_Q)` fails". This finite check does not extend
to all `q`, and the conclusion is false for large `q`:

* Window Hamming distances of an m-sequence lie between
  `L - (h-1)/2` and `(h+1)/2` (shift-and-add weights). The `(C_Q)` radius
  `tau_Q = 12(Q+1) ceil(sqrt((Q+32) L ceil(log2 L)))` is
  `Theta_Q(sqrt(L log L))`, while the minimum distance is `Theta(L)`.
  Hence for all sufficiently large `q`, `tau_Q <=` minimum distance and
  `|Close(x)| = 1 <= Q`: `(C_Q)` **holds**.
* Exact crossing (verifier block 4): first `q` with
  `tau_Q <= L - (h-1)/2` is `22, 23, 24, 25, 26, 26` for `Q = 1..6`;
  `tau_1 > (h+1)/2` (the note's argument) holds only through `q = 20`.

Repair: restrict the target-region claim to `5 <= q <= 20` (where
`tau_1 > (h+1)/2 >= tau` argument works for every `Q >= 1`), or drop the
`(C_Q)` exclusion for larger `q`. The degree-3 marker exclusion
(`q >= 5` forces every degree-`<=3` pattern to have count `!= 1`, by §A.2)
and the bounded-defect/sparse-lag exclusions (`D_p(S) = 2^(q-1)`) are valid
for all `q`. This failure does not affect Theorem 3(1)–(4), which never use
`(C_Q)`; it affects only the sentence placing the whole family in the
target region, and §4(c)'s "(C_Q) fails there" reason.

### A.7 §4(b) conditional composition — PASS with stated repairs

The composition (count-one length stage + filtered-spectrum recovery at
certified `h < 2L` under `(C_Q)`) is honestly labelled conditional and
unreviewed, and its hypotheses are correctly noted not to be implied by the
benchmark. Two gaps must be added to its hypothesis list: (i) the count-one
pattern must be *supplied* (or found by the profile search within `O(nL)`
work; the count-one note's search accounting gives `O(nL)` only under an
explicit condition such as `K_r R^2 <= U^2`, which fails for general fixed
`R >= 3`); (ii) the filtered-spectrum subroutine is stated on `main` under
the near-full hypothesis `5h < 6L`; its use at `6L/5 <= h < 2L` relies on
the `§§2–4` arguments needing only `h < 2L`, which is asserted but not
proved in either note. With (i) and (ii) listed as hypotheses, the
composition statement is correct as a conditional.

### A.8 §6 explicit witness and verifier of note 1 — PASS with repairs

The `L=30, h=60` witness checks (primitive, distinct `(L-1)`-mers, unit
windows, in band, `>6` defects for every background letter, `D_p > 6`) are
correct and reproduced in verifier block 6, including the `(C*)` radius
check the note's text claims but its verifier does not in fact perform.
Finite-verifier defects found by this audit (none affects the analytic
proofs): the `q = 6..9` "rank samples" reuse a single random draw inside a
set comprehension, so accepted samples effectively have `r = 1` only
(repaired in verifier block 3 here: 1,250 proper samples, `q = 6..10`);
the `V^(h/3) > h/L` line is floating-point, not exact (repaired by §A.1).

## B. Note 2 (`three-stage-middle-band-506.md` at `98b4829`)

### B.1 Budget ceiling (Lemmas 2.2–2.3) — PASS / PASS with repairs

Lemma 2.2 is correct: `n >= G B^4 t / L` gives `B^4 <= nL/(Gt)`, hence the
integer `B <= floor((nL/(Gt))^(1/4)) = U`, and `nL >= Gt h^4`. This is the
ceiling in the competitive regime, conditional on the design constant `G`
being absorbed into the competitiveness constant `C` via
`N* >= c0 B^4 t/L` — as the note's §2 setup intends.

Lemma 2.3(1) (`O(U^4) = O(nL)`) and the `floor(n/U)`-read representative
scan (Lemma 2.3(3)) are correct for `U >= 1` (in the competitive regime
`U >= B >= L >= 2`). Repairs: (a) Lemma 2.3(2)'s "exactly when" should read
"`O(U^4 L) = O(nL)` iff `U^4 = O(n)`; `L <= Gt` is *sufficient* (via
`U^4 <= nL/(Gt) <= n`), not necessary in general (floor effects, larger
`n`)" — the verifier's label `U4L_only_if_L_le_Gt` overstates necessity,
while the note's text ("can fail for `L >> t`") is the correct qualitative
claim, witnessed concretely at `L=200 > Gt=192` (verifier block 11);
(b) Lemma 2.3(4)'s "only `O(U^2)` pairwise alignments fit" needs the
competitive-regime qualification (it uses `U^2 = O(n)`, which follows from
`U^4 t <= nL` together with `n >= G B^4 t/L`, `B >= L`).

### B.2 Theorem 3.4 (three-stage composition) — FAIL as stated

The architecture (generator + AP branch + likelihood selector) is sound in
outline, but the theorem as stated and proved is false, for three
independent reasons:

1. **The pairwise bound is false.** The proof uses
   `P_S[L_T >= L_S] <= exp(-n KL(q_S || q_T))` ("Neyman–Pearson bound").
   No such bound holds: by Markov on the likelihood ratio to power
   `theta in (0,1)` the valid exponent is the Chernoff information
   `C(q_S,q_T) = max_theta -log sum_y q_S^(1-theta) q_T^theta`, which is
   `<= KL` and typically strictly smaller. Concrete counterexample
   (verifier block 7, exact binomial probability): Bernoulli truth
   `p = 1/2`, competitor `q = 9/10`, `n = 20` gives
   `P = 0.0207` versus `exp(-20 KL) = 3.7e-5`, a factor `566` violation.
   For close pairs the Chernoff exponent is asymptotically `KL/4`, so this
   is not a finite-`n` artefact.
2. **Error accounting.** Stage failures contribute `2^-t/3 + 2^-t/3` and
   the selector is budgeted a further `2^-t`, totalling
   `(5/3) 2^-t`, not `2^-t` as claimed. The selector budget must be
   `2^-t/3`, i.e. `n kappa >= t ln 2 + ln 3 + ln(M+M')`.
3. **Data-dependent candidates and work.** The union bound over `M+M'`
   competitors requires the candidate set to be fixed independently of the
   selector's reads (sample splitting), or a union over the whole candidate
   universe; neither is stated. The selector work `O((M+M') nL)` assumes
   an `O(L)`-per-read likelihood evaluation oracle for `q_T(y)` (a mixture
   over `h_T` windows); no such evaluation is constructed (cf. the note's
   own Remark 3.5 interface `(W)`).

A corrected theorem (Chernoff separation, fresh selector reads, `ln 3`
budget, likelihood-evaluation interface as an explicit hypothesis) is
stated in §C. Under that correction the qualitative `ln M = O(t)`
conclusion of Remark 6.5 survives, but every constant derived from
`kappa = KL` (including `12.73` and `77.7`) is conditional on a Chernoff
separation that note 2 does not prove.

### B.3 Stage 1 for m-sequences: Lemma 4.2 PASS; Lemma 4.3 FAIL; Lemma 4.4/4.5 repairs; Theorem 4.6 FAIL unconditional

**Lemma 4.2 (shift-and-add separation) — PASS.** For `d != 0`,
`S[z] + S[z+d] = S[z+e(d)]` with `alpha^(e(d)) = 1 + alpha^d`, so
`Hamming(W_x, W_{x+d})` is a length-`L` window weight, at least
`L - (h-1)/2` (total zeros are `(h-1)/2`). Hence
`rho = 1 - (h-1)/(2L)`, `rho > 2/5` in the near-full band, and
`rho L >= 2L/5 - 1` for `L = floor(5h/6)`. Correct as stated (the
verifier's direct Hamming checks agree).

**Lemma 4.3 (clustering) — FAIL as stated.** This is the load-bearing
sketch for Theorem 4.6, and the packet asks whether it is true. It is not,
as stated, for the following reasons:

* *Underspecification.* No creation rule (threshold/likelihood criterion
  for opening a new cluster), tie-breaking, or pruning rule is defined;
  "assign to the cluster maximizing likelihood" without a creation rule
  never creates a second cluster. The lemma is therefore not a well-posed
  statement about a defined algorithm. The note itself labels it a sketch
  whose "first-seed and outlier details are not written out".
* *Wrong Bernstein constant.* Fact 1 claims assignment error
  `exp(-2.13 A)`. The verifier's `bernstein()` uses bound `M = 1` for the
  centred log-likelihood summands, but those summands lie in
  `{0, +-ln 57}` with centred bound `ln 57 + kl ~= 7.82`. With the correct
  bound the Bernstein exponent is `0.62 A`, not `2.13 A`
  (`kl = 3.774`, verifier block 8). The sharp exponent for exact
  representatives is instead the Chernoff information
  `1.255 A` per differing coordinate
  (`-ln(2 sqrt((19/20)(1/60)) + 2/60) = 1.2553`).
  Fact 2's `0.12 L` first-comparison exponent is likewise produced by the
  `M = 1` formula for pair likelihoods and is not proved by that
  calculation.
* *Failure accounting omits `t`.* The sketch compares per-comparison
  exponents `O(L)` only with `ln(mK) ~= 0.053 L + O(log L + log t)` and
  concludes total failure `<= 2^-t/6`. A union bound over `mK`
  comparisons needs exponent `>= ln(mK) + t ln 2 + O(1)`. For
  `t >> L` (allowed: `t = ceil(log2(1/delta))` is unbounded as
  `delta -> 0` at fixed `L`) this is impossible with `O(L)` exponents.
* *Counterexample for the natural completion.* Complete the algorithm in
  the standard way: create a new cluster iff the read is at Hamming
  distance `> 3L/10` from every current majority representative, otherwise
  assign to the nearest (max-likelihood) representative, update by
  per-position majority (incumbent tie-break), output the representatives
  with no pruning. Take an m-sequence instance with `L` large,
  `t = L^2`, `B = h`, `n = ceil(G h^4 t / L)` (`G = 64`), so
  `m <= K ceil(20 L t)` and `ln m = (L/2) ln V + O(log L)`.
  On the read-sequence good event (all read-to-prefix-majority distances
  `<= 0.28 L` for the true start and `>= 0.32 L` for other starts; per-pair
  Chernoff rates `0.138 L` and `0.064 L` at the stated thresholds —
  verifier block 8 — against `ln(m^2)/L -> ln V ~= 0.053`), induction on
  the read order shows every assignment before the last read is correct,
  each start occurs `>= L t` times except with probability
  `exp(-Omega(L t))`, and each final majority equals its clean window.
  This bulk-good event has probability `1 - o(1)`. The last read equals a
  fixed string `Y0` at distance `> 3L/10` from every window (such strings
  exist: Hamming balls of radius `0.3 L` around `h < K` windows cover
  `exp(L(0.994 + o(1))) << 4^L` strings) with probability at least
  `(1/60)^L`, independently of the history. On that event the algorithm
  either abstains (cap `U` already reached) or opens a stranded cluster
  whose representative is `Y0`, which is at distance `> 3L/10 >= 1` from
  every window and is never updated. Hence failure probability is at
  least `(1 - o(1)) (1/60)^L = exp(-4.1 L + o(L))`, while the lemma claims
  failure `<= 2^-t/6 = exp(-0.693 L^2 + O(1))`. For large `L` the former
  is larger by an exponential-in-`L^2` factor (verifier block 8). So the
  stated conclusion is false for this completion; and because the lemma
  never defines the completion, it cannot be rescued by pointing to a
  different one — a version with end-of-run pruning of small clusters
  would be a different algorithm and a different (open) lemma (§C).

**Lemma 4.4 (spectrum/traversal) — PASS with repairs.** Given exact
consensuses equal to the window set with distinct windows, the spectrum
set is recovered and, the `(L-1)`-mers being distinct, the graph is one
directed cycle spelling `S`. Repair: the proof's "cluster sizes divided
by `m/h` give the multiplicities" is incorrect as stated (cluster sizes
are Binomial, not exact multiples); multiplicities are all `1` by
distinctness of windows here, and in general must come from Lemma 4.5.

**Lemma 4.5 (multiplicity selection) — FAIL as stated; repaired in §C.**
Three defects: (i) the Sanov polynomial factor is `(m+1)^(h-1)` (types
over `h` clusters), not `(m+1)^4`; the claimed
`eta0 >= (t ln 2 + 4 ln(m+1))/m` is false (verifier block 9 exhibits the
reverse inequality at competitive parameters); (ii) the minimizer is
**not** unique: `(h', r) = (2h, 2*1)` gives the same law `r/h' = 1/h` and
`KL = 0`, so "returns the true `(h, m)`" and "unique minimizer" are false
as stated (this proportional ambiguity is exactly what Theorem 4.6 then
discards by primitivity, so the repair is "unique up to common scale");
(iii) the lower bound `m/h >= G t h^2/L` holds only in the uncapped case
`m = floor(n/U)`; in the capped case `m = K ceil(20Lt)` it fails, and the
derived sufficient condition `m/(2h) >= 32 t h/L` fails at
`L = 200, h = K(200), t = 3, 10` (verifier block 9, `capped_bound_failures=2`).
With the corrected threshold
`eta0 = (t ln 2 + ln 6 + (h-1) ln(m+1))/m` and the case-split lower bound
on `m/h` (uncapped: `>= G t h^2/L` up to the floor; capped: `>= 20 L t`),
the separation condition holds with large margin at all tested
competitive parameters, because `(m/h)^2 >> 2 ln m`. Sanov's bound then
gives failure `<= 2^-t/6` after the `ln 6` adjustment.

**Theorem 4.6 — FAIL unconditional.** It is conditional on Lemma 4.3,
which is false as stated (§B.3), so no unconditional Stage-1 theorem for
the m-sequence family is established. The conditional implication itself
(Stage-1 separation + repaired clustering + repaired Lemma 4.5 with
failure `<= 2^-t/6` + single-cycle traversal + primitivity discarding
`c >= 2` covers, with a work bound for the `c`-search that should be made
explicit) is correct with the repairs above; note also the stated
probability `1 - 2^-t/3` needs the Lemma 4.5 failure budgeted at
`2^-t/6`, not its stated `2^-t`. Unit multiplicities and the singleton
output `{S}` then follow as claimed. Whether a repaired (e.g. two-pass
with pruning) clustering lemma is true is open (§C), so Theorem 4.6's
conclusion remains open, not disproved: the counterexample above defeats
the stated online algorithm, not every clustering procedure.

### B.4 Stage 2 (§5): imported branches do not cover the middle band — FAIL

Lemmas 5.2 and 5.3 are correct (Lemma 5.2 is definitional; Lemma 5.3's
second clause is vacuous for the radius-`0` close set). Remark 5.4
correctly states that `not WinSep` does **not** imply `(C)` or `(A)`, and
defines the residual class `R` honestly. However §5 presents `(C)` and
`(A)` as Stage-2 branches for the band architecture, while both imported
results on `main` are stated only for the near-full band `5h < 6L`:
filtered-spectrum assumes `5h < 6L` in its §1 (and is in any case an
unreviewed proof candidate), and partial-rotation-ambiguity treats
`L <= h < 6L/5` with a candidate list and no selector. Neither supplies a
middle-band `(AP, M')` branch at `6L/5 <= h < K`. The three-stage
architecture therefore does not cover `(C) union (A)` in the band even
before the residual class `R` is considered. This is a missing open lemma,
not covered by `(O2)` as stated (which is only about `R`, defined by
excluding `(C)` and `(A)`).

### B.5 Lemma 6.2 autocorrelation identity and `(MIX)` for m-sequences — PASS

The identity
`Var_{q_S}(f_u) = L V(u) + L rho_0 (h-L)/(h-1)` is exact, and
`C_mix <= 2`. Re-derivation: conditional on the start, positions are
independent after the channel slip `(14/15)` (using `sum u = 0`); the
window-mean covariance is `rho_(j-i)` with `rho_d` constant for `d != 0`
(shift-and-add gives `#{(x): s[x]=s[x+d]=1} = 2^(q-2)`, hence constant
`E[g(S[x]) g(S[x+d])]`; the note compresses this step), and
`sum_d rho_d = 0` forces `rho_d = -rho_0/(h-1)`. Summing over pairs gives
the stated term; `V(u) <= ||u||_inf^2` and
`rho_0 <= (14/15)^2 ||u||_inf^2` give `C_mix <= 2`. Verifier block 10
rechecks the identity by direct enumeration of the full read law at
`q=4, L=3` (all `4^3` reads, exact fractions), not only via the
decomposition. PASS. Note the scope: this is `(MIX)` for the m-sequence
law `q_S` itself only.

### B.6 Lemma 6.1: implication PASS; `(CR)` FAIL; `(MIX)` general FAIL

The algebra `(MIX) + (CR) => KL >= (14/15)^2 L / (8 C_mix B^4)` is correct,
including `||pi - pi'||_1 >= 2/(hh')` for `pi != pi'`, and at
`C_mix = 2` the constant is `(49/900) L/B^4` (`(14/15)^2/16 = 49/900`).
The premises, however, are false as stated in the generality Lemma 6.1
uses them:

* **`(CR)` is false for read laws, even for primitive singleton-fibre
  pairs.** Take `S = A^(L-1) C`, `T = C^(L-1) A` (length `L`, primitive),
  `u = (1,-1,0,0)`. Both laws satisfy `(MIX)` with `C_mix = 1` (every
  length-`L` window is a rotation of the whole word, so the window-mean
  variance vanishes) and
  `Var_S(f_u) = Var_T(f_u) = 43L/450`,
  `E_S f_u - E_T f_u = (28/15)(L-2)`.
  The `(CR)` right-hand side is therefore `~18.2 L`, while
  `KL(q_S || q_T) <= (14/15) ln 57 * L ~= 3.77 L` by data processing from
  the joint `(start, read)` law (per-coordinate
  `KL(F_a || F_b) = (14/15) ln 57` for `a != b`). So `(CR)` fails by a
  factor approaching `4.8` for every `L >= 4` (verifier block 10).
  The note's remark that only the naive single-variance forms are known
  false understates this: the `max`-variance form is also false. A true
  Bernstein form `(CR')` is given in §C.
* **`(MIX)` with absolute `C_mix` is false for arbitrary competitors.**
  For the block word `S = A^m C^m` with `L = m` and `u = (1,-1,0,0)`,
  `Var(f_u) >= Var_x(mu_x)` and `Var_x(mu_x)/L ~ 0.29 m` is unbounded
  (verifier block 10: `5.8, 11.6, 23.2` at `m = 20, 40, 80`). So `(O1'')`'s
  request to "prove `(MIX)` with `C_mix = O(1)` for arbitrary primitive
  competitor laws" cannot be fulfilled as stated (the note's own §7 text
  acknowledges `Theta(L^2)` autocorrelation sums, contradicting its
  `(O1'')` formulation).

Consequently the unconditional degree-one separation is **not** proved.
What survives: for an m-sequence truth `S` and a competitor `T` satisfying
`(MIX_T)`, the repaired `(CR')` gives
`KL(q_S || q_T) >= 49 L / ((450 C_T + 70) B^4)` when compositions differ
(§C). The large-variance competitor case and the equal-composition case
`(O1)` remain open, and in any case the selector needs Chernoff, not KL,
separation (§B.2).

Remark 6.4's statement of `(O1)` correctly quotes conjecture (ii) of the
`N*` scale note (proportional-composition survivors), but its sharpness
justification is misstated: the one-C adjacent pair has *unequal*
compositions and witnesses sharpness for the Lemma 6.1 regime, not for
`(O1)`. Remark 6.5's arithmetic (`12.73` at `M=1`; `77.7` at `M=K(200)`,
`t=3`) is correct given its premises (verifier block 11 reproduces both);
its conclusion that a growing list at fixed `t` is not competitive under
the naive union bound is qualitatively correct under the repaired
selector too, with constants conditional on a Chernoff separation.

### B.7 The open list `(O1), (O1''), (O2), (O3), (O4)` is not exactly what remains — FAIL

The list omits load-bearing gaps and misstates two items. Corrected list
of what remains open after this audit:

* **(O0) Repaired clustering (new; missing from note 2).** A two-pass or
  pruning clustering lemma for `WinSep(2/5 - 1/L)` truths (including the
  m-sequence family) with failure `<= 2^-t` for all `t >= 3`, replacing
  Lemma 4.3. Precise form in §C.
* **(O1) Chernoff separation at equal composition (restated).** Note 2's
  `(O1)` asks for `KL >= cL/B^4`. The selector (repaired Theorem 3.4)
  needs `C(q_S,q_T) >= c' L/B^4`. KL separation alone does not supply it.
  `(O1)` as a KL conjecture remains open and correctly quoted from the
  `N*` note; the architecture needs the Chernoff analogue (or a
  KL-to-Chernoff transfer for read laws).
* **(O1'') Second-order step and variance hypotheses (restated; print
  form is false).** Replace `(CR)` by the Bernstein form `(CR')` (§C,
  true for bounded statistics) and replace "(MIX) for arbitrary
  competitors" by a case split: `(MIX_T)` with `C_T = O(1)` (then §C
  gives KL separation), versus large window-sum variance competitors,
  which need a separate (degree-two) separation argument. Both `(CR)`
  for all `u` and absolute `(MIX)` for arbitrary competitors are
  disproved above.
* **(O2) Residual class (as stated) plus (O2') middle-band (C)/(A)
  branches (new).** `(O2)` correctly leaves
  `R = {not WinSep, not (C), not (A)}` open. Additionally, the `(C)` and
  `(A)` branches themselves must be extended from near-full
  (`5h < 6L`, their imported scope) to the middle band, including
  length discovery there.
* **(O3) Selector count and work (expanded).** Still open as stated
  (`ln M = O(t)` or a near-competitor union refinement), plus: sample
  splitting between stages and selector, the `ln 3` error-budget term,
  and an `O(L)`-per-read likelihood evaluation interface even for
  `M = O(1)` (or a replacement statistic with its own separation lemma).
* **(O4) Candidate enumeration (narrowed).** For `WinSep` truths with
  `L >= 6`, `(L-1)`-mers are automatically distinct (equal prefixes give
  Hamming `<= 1 < 2L/5 - 1`), so the spectrum graph is a single cycle and
  enumeration is trivial — `(O4)` is moot for the Stage-1 class. It
  remains only for non-`WinSep` branches / uncertain multiplicities.

With (O0)–(O4) so corrected, the conditional architecture statement
becomes: *if* (O0), (O1-Chernoff), (O1''-repaired), (O2)+(O2'), (O3)
(including the work interface) hold, *then* the repaired composition
theorem gives a length-blind `O(nL)` estimator at `O(B^4 t/L)` reads on
the band and near-full band. For the m-sequence family, everything except
(O0) is now in order (§§B.3, C), so its Stage-1 coverage is exactly
equivalently (O0) for that family.

## C. Corrected statements

**Theorem 3 (note 1), repaired item 4.** *For `q >= 4`,
`h = 2^q - 1`, `L = floor(5h/6)`, `S` the binary m-sequence embedded in
DNA: (i) `S` is primitive, `6L/5 <= h < K` (proof §A.1), and has singleton
own-length `L`-spectrum fibre; (ii) every pattern of degree `r <= q-2` has
cyclic count `!= 1`; (iii) the consecutive all-`A` pattern of degree
`q-1` has count one, so the minimum count-one degree is `q-1`; (iv) every
length-certification stage that supplies one count-one pattern and applies
the placement-average variance bound of the count-one note's Lemma 1 with
design constants `R >= r`, `eta <= m/L`, has prescribed sufficient count
at least `(t+4) 2^14 (alpha^2)^(q-1) h^4 / L` — i.e.
`Omega((alpha^2)^(q-1) h^4 t/L)` up to the bounded factor `(t+4)/t` —
whereas the same route with the degree-`q-1` witness prescribes
`O((q-1)^2 (alpha^2)^(q-1) h^4 t/L)`. This obstructs only that route.*

**Theorem 3.4 (note 2), repaired composition.** *Let stage 1 and stage 2
use a first block of reads and output `C, C'` with `|C|, |C'| <= M, M'`
containing `S` up to rotation with probability `>= 1 - 2^-t/3` each (AP
case-split as in note 2). Let the selector use a fresh independent block
of `n2` reads, and assume an `O(L)`-per-read likelihood evaluation
interface for each candidate. Define Chernoff separation
`kappa_C = min_T C(q_S, q_T)` over non-rotation candidates in every
possible output `C union C'`. If
`n2 kappa_C >= t ln 2 + ln 3 + ln(M+M')`, the likelihood selector outputs
`S` up to rotation with error `<= 2^-t`. Work is `O(nL)` for the stages
plus `O((M+M') n2 L)` plus candidate preprocessing.*

**Lemma 4.5 (note 2), repaired multiplicity selection.** *With exact
clusters and `size ~ Multinomial(m; uniform_h)`, the test with threshold
`eta0 = (t ln 2 + ln 6 + (h-1) ln(m+1))/m` has null failure `<= 2^-t/6`
(Sanov, `(m+1)^(h-1)` types). Every non-proportional alternative
`(h', r)` has `KL(r/h' || uniform_h) >= 1/(2h) - 1/(2h^2)`, while
proportional alternatives `(ch, c*1)` have `KL = 0`; hence the minimizers
are exactly the proportional family, separated from all others whenever
`m/(2h) >= eta0 + 1/(2h^2)`, which holds at competitive parameters in both
the capped (`m/h >= 20Lt`) and uncapped (`m/h >= Gt h^2/L` up to floor)
cases.*

**Lemma 6.1 (note 2), repaired degree-one separation.** *For bounded
`f` with `|f - E_T f| <= M_T`, Donsker–Varadhan plus Bennett's mgf bound
gives the true inequality `(CR')`
`KL(P||Q) >= (E_P f - E_Q f)^2 / (2 (Var_Q(f) + M_Q |E_P f - E_Q f|/3))`.
Applying `(CR')` with `Q = q_T`, the choice `u ~ K(pi-pi')` as in note 2,
and `(MIX_T): Var_T(f_u) <= C_T L ||u||_inf^2` yields, whenever
`pi != pi'`, `KL(q_S||q_T) >= 49 L / ((450 C_T + 70) B^4)`. At `C_T = 2`
this is `49L/(970 B^4)`, comparable to note 2's conditional `49/900`.
`(CR')` is proved by the displayed variational argument
(`sup_lambda [lambda Delta - (Var/M^2)(e^(lambda M) - 1 - lambda M)]`
inverts to the stated form); `(MIX_T)` for arbitrary `T` is false (§B.6)
and is the remaining hypothesis.*

**Clustering (open repaired problem O0).** *Prove or refute: for absolute
`L0`, `G`, every `WinSep` truth (`Hamming(W_x,W_y) >= 2L/5 - 1`,
`x != y`) with `h < K`, `n >= G B^4 t/L`, `m` as in Lemma 4.3, the
two-pass procedure — leader pass (create iff distance `> 3L/10` from all
leaders), discard clusters with `< m/(2U)` reads, reassign all `m` reads
to the nearest surviving leader, output per-cluster majorities — recovers
the exact window set with probability `>= 1 - 2^-t/6` for all `t >= 3`.
The single-pass online version without discarding is false (§B.3).*

## D. Verifiers

Both audited verifiers pass unchanged:

    # python3 verify_506_middle_band.py (at c0ae234)
    band_arithmetic=199;band_empty_L=2..8;band_nonempty_from_L=9
    m_sequence_family=7
    count_one_exhaustive_no_one=19938;count_one_rank_samples_no_one=666;count_one_degree_q_minus_1_witness=2
    cost_factor_q12=3.152156
    explicit_L30_h60_witness=1
    spectrum_stage_within_band_budget=1
    OK: middle-band checks passed

    # python3 verify_506_three_stage.py (at 98b4829)
    band: band_arithmetic=199;band_empty_L=2..8;band_nonempty_from_L=9
    ceiling: ceiling_cases=84;U4_affordable=1;U4L_only_if_L_le_Gt=1
    m-sequence: m_sequence_family=7;shift_add=1;WinSep_2over5=1;single_cycle=1
    proportional: proportional_cases=6;c_fold_spectrum=1;non_primitive=1
    constants: kl=3.774;chernoff=1.255;min_exponent_margin=160.0
    autocorrelation: autocorrelation_cases=12;rho_d=-rho_0/(h-1);Var=LV+L*rho0*(h-L)/(h-1);Cmix_le_2
    selector: kappa_ratio=0.0544;mult_M1_t3=12.73;mult_MU_t3=77.7
    multiplicity: sanov_multiplicity_margin=1
    OK: three-stage middle-band checks passed

This audit's verifier (`python3 docs/research/verify_506_middle_band_audit.py`,
recorded output):

    band_repair: V5_gt_19over15=1;h_over_L_le_19over15_all_h_ge_15=1;empty_L=2..8
    family_q4_10=7;exhaustive_no_one=19938;rank_samples_no_one=1250;witness_rank_qminus1=7
    cq_crossing: first_tau_le_mindist_Q1_6=22,23,24,25,26,26;tau1_gt_maxdist_through_q=20
    cost_formula: claimed_over_correct=t;asymptotic_constant=1/alpha2
    explicit_witness_L30_h60=1;radius_gt_L_Q1_6=1
    selector_bound_counterexample: max_ratio=566.0
    clustering: bernstein_M1=2.525;bernstein_corr=0.625;chernoff=1.2553;pair_rates=(0.138,0.064)
    sanov_repair: proportional_KL0=1;corrected_eta0_works=4;capped_bound_failures=2
    cr_counterexample_L4_200=1;mix_block_VarMu_over_L_unbounded=1
    lemma62_direct_enumeration_q4_L3=3_cases
    ceiling_cases=24;kappa_49over900=1;mult_M1=12.73;mult_MK200=77.7
    OK: middle-band audit checks passed

Finite checks are evidence for the finite instances and rate comparisons
named; the universal statements above are analytic (proofs, proof repairs,
and counterexamples for all parameters in the stated ranges), not finite
checks.

## Ledger

* **Question.** Independently audit note 1 (Theorem 3 m-sequence
  count-one obstruction, its band/fibre/count claims, cost factor, and
  restricted-model framing) and note 2 (budget ceiling
  `U = floor((nL/(Gt))^(1/4))`, three-stage composition, m-sequence
  Stage 1 conditional on the clustering sketch, autocorrelation identity
  and `(MIX)` with `C_mix <= 2`, conditional
  `KL >= (49/900) L/B^4` from `(MIX)+(CR)`, and whether
  `(O1), (O1''), (O2), (O3), (O4)` are exactly what remains), with a
  verdict per claim.
* **Result.** Note 1 Theorem 3(1)–(3) PASS (with minor proof repairs);
  item (4) PASS with repairs (spurious factor `t` removed; template
  reading made explicit); restricted-model framing PASS; target-region
  placement for all `q >= 5` FAIL (holds via `(C_Q)` only for large `q`;
  repair `q <= 20`). Note 2: ceiling PASS; shift-and-add separation and
  autocorrelation identity/`(MIX)`-for-m-sequences PASS; composition
  theorem FAIL as stated (Chernoff vs KL exponent, error budget, sample
  splitting); clustering Lemma 4.3 FAIL as stated (underspecified, wrong
  Bernstein constant, `t >> L` accounting, stranded-cluster
  counterexample); Lemma 4.5 FAIL as stated (Sanov factor, proportional
  minimizer, capped case) with repaired form proved; Theorem 4.6 FAIL
  unconditional (depends on Lemma 4.3); Stage-2 branches FAIL scope for
  the band; `(CR)` and general `(MIX)` FAIL (explicit primitive/block
  counterexamples), with a true Bernstein repair `(CR')` giving
  `KL >= 49L/((450 C_T+70) B^4)` under `(MIX_T)`; open list FAIL —
  corrected list (O0)–(O4) in §B.7.
* **Epistemic class.** Independent analytical audit with exact finite
  checks. Counterexamples are analytic for all parameters in the stated
  ranges (Bernoulli selector bound; `(CR)` pair `A^(L-1)C` vs
  `C^(L-1)A` for all `L >= 4`; block-word `(MIX)` family; `(C_Q)` crossing
  computation; stranded-cluster argument for the specified threshold
  completion of Lemma 4.3). No Lean, no minimax theorem, no milestone claim.
* **Assumptions.** #506 benchmark and scope lock from
  `docs/research/joint-input-linear-goal-506.md`; exactly `eps = 1/20`;
  `t >= 3`; audited heads `c0ae234` and `98b4829`; imported results only
  at their stated scopes on `main`.
* **Evidence.** Re-derivations in §§A–B; both audited verifiers re-run
  unchanged (pass); `verify_506_middle_band_audit.py` recorded output in
  §D (band repair, exhaustive/sampled count-one degrees, `(C_Q)` crossing
  `22,23,24,25,26,26`, cost-formula ratio `t`, selector counterexample
  ratio `566`, Bernstein/Chernoff constants, Sanov repair at competitive
  parameters, `(CR)`/`(MIX)` counterexamples, direct Lemma 6.2
  enumeration).
* **Failed approaches.** The audited routes that fail: KL-exponent
  selector union bound; single-pass online leader clustering without
  pruning (both as proved in the sketch — `M=1` Bernstein, `t`-free
  union bound — and as an algorithm — stranded late clusters);
  `(m+1)^4` Sanov factor and unique-minimizer multiplicity test;
  `max`-variance `(CR)` for all `u`; absolute `(MIX)` for arbitrary
  competitors; near-full `(C)`/`(A)` branches used as middle-band
  branches. Approaches in this audit that were checked and discarded:
  a `V^5 > 5/4` band repair (false ingredient bound `h/L <= 5/4` fails at
  `h=19`; replaced by `19/15`), and a `tau > (h+1)/2` reading of `(C_Q)`
  for all `q` (fails from `q=21`).
* **Recommended next packet.** Prove or refute repaired clustering
  (O0) for `WinSep` truths (two-pass with pruning), starting with the
  m-sequence family; in parallel, prove a Chernoff-information
  separation `C(q_S,q_T) >= c' L/B^4` for composition-mismatched pairs
  under `(MIX)`-type hypotheses via the Bernstein form `(CR')` plus a
  KL-to-Chernoff transfer, and settle (O2') middle-band `(C)`/`(A)`
  length discovery. Do not reuse Theorem 3.4, Lemma 4.3, Lemma 4.5, or
  Lemma 6.1 in their audited forms; use §C.
* **Branch and commit.** `research/506-s49-mbaudit-20261211`; this note
  and `verify_506_middle_band_audit.py` committed and pushed on that
  branch (not merged).

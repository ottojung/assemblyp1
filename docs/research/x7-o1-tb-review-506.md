# Independent audit of the general degree-`r` tag-0 arm for the triple-balanced remainder: `(P-sound)` everywhere, `(P-complete)` on `Ar*` (#506, milestone 2, leaf O1)

Status: **independent audit; PASS with repairs R-TB1-R-TB6, applied on
this branch to [x7-o1-tb-506.md](x7-o1-tb-506.md); no Lean; no manuscript
change.** Session 50, 2026-12-15, branch
`research/506-s50-o1tbaudit-20261215`, based on
`origin/research/506-s50-o1tb-20261215` at `38c4937b` with
`origin/optimal-noisy` at `70728e53` merged first. Audited object:
[x7-o1-tb-506.md](x7-o1-tb-506.md) with
[verify_506_x7_o1_tb.py](verify_506_x7_o1_tb.py), against leaf O1 of
[m2-gap-map-506.md](m2-gap-map-506.md),
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
[m2-plan-506.md](m2-plan-506.md) §3.3 (with its dated Correction), and
the audited notes [x7-o1-tag0-506.md](x7-o1-tag0-506.md) with
[x7-o1-tag0-review-506.md](x7-o1-tag0-review-506.md) (PASS with repairs
R1-R5), [x7-o1-arm-506.md](x7-o1-arm-506.md) with
[x7-o1-arm-review-506.md](x7-o1-arm-review-506.md) (PASS with repairs
R1-R4), [x7-multi-506.md](x7-multi-506.md),
[x7-tail-506.md](x7-tail-506.md), [x7-balance-506.md](x7-balance-506.md)
and [x7-sparse-506.md](x7-sparse-506.md) with their audits
(PASS with repairs XA1-XA4, RA1-RA6 and R1-R3 respectively; sparse
PASS with R1-R3/F1). Exactly `epsilon = 1/20`; milestone 2 is **not**
claimed and O1 stays **OPEN**.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion independent verifier (own code, standard library only; exact
integers and `Fraction`s; no floating point in any decision; shares no
function with the author's verifier and does not import it):
[`verify_506_x7_o1_tb_audit.py`](verify_506_x7_o1_tb_audit.py) (50 exact
checks, passes in about three seconds). It re-derives the degree-`r`
constants, guard algebra and exact majority tail, the search-cost
ratios and crude boundaries, the `L = 6`/`L = 7` two-cycle mechanisms
(including word-level fibre rotation classes), the degree-4 marginal
collision, the insertion identity at degrees 3 and 4, the
number-theoretic step of Lemma 4.1, Theorem 4.2 under its full
hypotheses on an exhaustive binary range plus the necessity example
for vertex-distinctness, and the `p = 401` audit-family data. It does
not check any analytical proof.

Labels: **proved here** (my own argument), **imported audited**,
**verified finite** (exact bounded computation), **open**, **refuted**
(for the named object only).

## 0. Verdicts

| # | Packet item | Verdict | Where |
|---|---|---|---|
| 1 | Arm definition, general-`r` variance bound, guard; degree-3 audit repair R1 (firing pattern need not be the witness) handled | **PASS** | Sec. 1 |
| 2 | `(P-sound)` for every truth at the unchanged `52500 C_eff` scale (budget under arms/patterns) | **PASS** | Sec. 2 |
| 3 | Work: `O(nL)` on every input for `r = 4`; home-slice claim for `r = 5, 6`; status of `r = 5, 6` | **PASS with repairs** R-TB2, R-TB3, R-TB6 | Sec. 3 |
| 4 | `(P-complete)` on `A4*`; `A4_ann`; light circulation; `p' \| e_P`; gcd bound; no `PB1` truth `L`-balanced; `r0 in [4,L]` | **PASS with repairs** R-TB1, R-TB4, R-TB5 | Sec. 4 |
| 5 | Scope: O1 OPEN, remainder `TB \ A4*` stated exactly, nothing upgraded | **PASS with repairs** R-TB1, R-TB7 | Sec. 5 |

Overall: PASS with repairs R-TB1-R-TB7; the degree-`r` arm is
`(P-sound)` everywhere at the unchanged scale and `(P-complete)` on
`Ar*` (headline `r = 4`, `O(nL)` on every input), and O1 stays OPEN.

The repairs, all applied on this branch:

* **R-TB1 (Corollary 4.3, Secs. 4.1-4.2).** The note called `TB`
  "triple-balanced" and concluded every `TB` truth has minimal
  separating degree `r0 >= 4`. By Definition 1.1, `TB = PB1 \ A3*`
  contains, at larger `L`, truths with nonzero but sub-threshold triple
  numerators, whose minimal separating degree can be `3`. The claim is
  now restricted to triple-balanced truths (all of `TB` at `L = 400`),
  and the `TB \ A4*` stratification is qualified accordingly.
* **R-TB2 (Theorem 2.4(3)).** The crude `r = 6` counting bound was
  mis-derived as `U <= 2804` (a misplaced factor `4^6`; the author's
  verifier [B4] checks that weaker inequality). The sharp substitution
  bound is `U^2 <= 120 * 2^28`, i.e. `U <= 179477`. `2804` remains
  sufficient; the note now states the sharp bound.
* **R-TB3 (Theorem 2.4(2)).** The home-slice substitution `U >= K`
  requires the passing path at scale, where the imported absorption
  gives `U >= h`. Stated explicitly.
* **R-TB4 (Theorem 3.3 parenthetical, Sec. 5.1).** The light mass in
  the audited family is the window-count vector of the bouquet
  `Y`-cycle, not of the inserted word `W`; and the "exactly one shared
  vertex" sentence is now marked as the unproved direction it is
  (the bouquet direction at one shared vertex is the audited import).
* **R-TB5 (Sec. 5.1, verdict 7, Sec. 5.2).** The parity pair is binary,
  not ternary (alphabet `{A,C}`, my verifier [D6]); the
  marginal-collision conclusion is downgraded from "no marginal-only
  proof exists" to the proved statement (the marginal map does not
  separate all words) plus evidence wording.
* **R-TB6 (Sec. 1.3, Sec. 3.4 remark).** Plain statement added: the
  `r = 5, 6` arms are home-slice variants (defined, `(P-sound)`, costed
  only on the home slice); the headline all-input algorithm is the
  single `r = 4` arm. The consecutive-subfamily remark now says
  "separates (nonzero numerator)", with no threshold pass at `r = L`
  claimed.
* **R-TB7 (gap map).** The O1 progress entry listed the author's
  verifier as 48 checks; it is 60. `AUDIT-STATUS` added (Sec. 5).

## 1. The arm: definition, variance, guard

### 1.1 Definition

Inside the audited tag-0 branch (whose last fine method after the
degree-3 arm repair is the triple arm), on the training block, when
the difference graph is a single cycle `C` of length `p` (guard (G1)
of [x7-tail-506.md](x7-tail-506.md) Sec. 3.3), the note searches every
degree-`r` pattern with normalized offsets
`(0, o_1, ..., o_{r-1})`, `1 <= o_1 < ... < o_{r-1} <= L-1`, letters in
`{A,C,G,T}` (`4^r C(L-1, r-1) <= 4^r L^{r-1}/(r-1)!` patterns; empty
for `L < r`). With `d_H(P)`, `e_P` as in Sec. 3.1 of the tail note and
`N_P = |p d_{H-}(P) - e_P H_-|`, it fires only if (T1) (G1) holds,
(T2) `N_P > 0`, and (T3) `m N_P^2 >= 60 Var_r(P) U^4` with
`Var_r(P) = r^2 alpha^{2r}/q + 1/4`, `q = L - o_{r-1}` (exact rational).
The selected pattern is the first passing in the fixed order. For a
fresh read `Y`, `Z_P(Y) = (1/q) sum_{j<q} prod_i M(a_i, Y_{j+o_i})`;
each group outputs the eligible `H` minimizing `|d_H(P)/H - zbar|`
and a majority over `g = u+4` groups is taken, else abstain.

`p`, `H_-`, the counters and the selected pattern are functions of
the training block only; `U` is the estimator ceiling and `m` the
group size. Neither `h` nor `B` enters. Appended last before
`ABSTAIN`, with the degree-3 arm as predecessor. The numerator
identity `p d_h - e_P h = p d_{H-} - e_P H_-` (Lemma 2.1) is the
audited Sec. 3.1 identity of the tail note at degree `r`; my verifier
checks it directly on the mechanism family at degree 4 for every
pattern [F2]. The mean `E[Z_P] = d_h(P)/h` is the audited `q`-fold
coverage count (each cyclic occurrence is counted exactly `q` times
over uniform starts and placements).

### 1.2 Variance bound at general `r`

I re-derived Lemma 2.2. Condition on the clean window `W`. A placement
summand is a product of `r` inverse-channel weights bounded by
`alpha = 59/56`, hence `|X_j| <= alpha^r` and `Var(X_j|W) <= alpha^{2r}`.
Two summands share a read coordinate only if their placement indices
differ by `o_i - o_{i'}` for pattern offsets: at most `r^2` values per
index including itself. Non-sharing summands are conditionally
independent given `W` (disjoint sets of independent noise
coordinates). Hence `Var(sum_j X_j | W) <= q r^2 alpha^{2r}` (diagonal
plus sharing-pair covariances, each `|Cov| <= alpha^{2r}`), and
`Var(Z_P | W) <= r^2 alpha^{2r}/q`. The conditional mean is an average
of clean-window match indicators, hence `[0,1]`-valued with variance
at most `1/4`. Total variance is the sum. This is Lemma 4.1 of
[x7-balance-506.md](x7-balance-506.md) at general `r` (there stated for
every pattern degree `r`, audited) with the placement-overlap count
spelled out; the author's proof is correct. In particular
`Var_r(P) <= Vrmax := r^2 alpha^{2r} + 1/4` (exact at `r = 4`: my
verifier [A1]).

### 1.3 Guard and the R1 repair

The Chebyshev step is exact: adjacent candidate means differ by
`N_P/(H(H+p)) >= N_P/U^2` (both eligible lengths at most `U`, imported;
strict monotonicity from `mu_H = e_P/p + A/H`, `A != 0` iff `N_P > 0`),
so a wrong group output needs `|zbar - d_h/h| >= N_P/(2U^2)`, and (T3)
gives per-group failure `<= 4 Var_r U^4/(m N_P^2) <= 4/60 = 1/15`.
The majority bound `(56/225)^{g/2} <= 2^{-g}` is the audited lemma;
my verifier checks the exact integer-form binomial tail for
`g = 7..200` [A6] and the algebra `3*560/28 = 60` [A4].

Repair R1 of the degree-3 audit was that the firing pattern need not
be the Definition-4.1 witness, so the per-group `1/15` must come from
(T3) for the firing pattern, with the pure threshold used only to show
the witness passes (T3). Theorem 3.1 of the audited note (lines
362-365) makes exactly this split at general `r` ("the first passing
pattern may differ from the Definition 1.2 witness, but every firing
pattern satisfies (T3); per-group failure ... `<= 1/15` by (T3)"), and
the absorption computation `m N_P^2 >= 60 (C_eff/C') Var_r U^4` is
used only for the witness. **R1 is handled. PASS.**

## 2. `(P-sound)` for every truth

The branch is the audited branch plus one method appended last. On
the training event `E` (failure `<= 2^{-u-7}`) the previously present
methods are sound by the audited assembly, each with per-run failure
`<= 2^{-u-4}`. Given the training block and `E`, the first firing
method — and, inside the new arm, the selected pattern — are
deterministic functions of the training block, while the certification
groups are fresh. Hence

```
Pr[E^c] + 2^{-u-4} <= 2^{-u-7} + 2^{-u-4} < 2^-u,
```

with **no union bound over methods and none over patterns taken or
needed**: the per-group `1/15` bound holds uniformly for every
pattern satisfying (T3) (Sec. 1.3), so conditioning on the
training-measurable selection costs nothing. The same argument
accommodates any finite sequence of further arms (e.g. one per fixed
`r`); the budget at the unchanged `52500 C_eff` scale is unaffected,
and no new selector call is added (`Q <= 1021`, `C = 2^4149`
verbatim, imported). For the new arm itself: off `E` everything is
charged there; on `E`, if (T1)-(T3) fail it abstains (family empty
for `L < r`); if they pass, `h` is eligible and Sec. 1.3 gives
majority failure `<= 2^{-u-4}`. No truth property beyond `h` eligible
on `E` is used. Appending the arm (or one arm per fixed `r`, for
soundness) does not break the `52500 C_eff` budget. **PASS.**

## 3. Work

### 3.1 The count, exactly

The searched family is all offset patterns: `4^r C(L-1, r-1)` patterns,
`Theta(L^{r-1})` offset tuples. The note does not evaluate patterns
per read (only the single selected pattern is evaluated per
certification read, `O(rL)`); the `Theta(L^{r-1})` cost is a one-time
training pass over the support:

* Counting pass: `s C(L-1, r-1) <= U L^{r-1}/(r-1)!` increments
  (one per support window and offset tuple; the `e`-counter on cycle
  windows is the same pass). On the passing path the group guard
  gives `nL >= mL >= 2^28 U^4` (`m >= 2^14 * 2^14 U^4/L`), so the ratio
  is `<= L^{r-1}/((r-1)! 2^28 U^3)`.
* Table and guards: `4^r C(L-1, r-1) <= 4^r L^{r-1}/(r-1)!` patterns,
  ratio `<= 4^r L^{r-1}/((r-1)! 2^28 U^4)`.

For `r = 4` both ratios are at most `1/(6 * 2^28)` and
`256/(6 * 2^28)` using `L <= U` — tiny constants, on every input
reaching the pass. `L <= U` and `s <= U` are discharged by the
imported guards exactly as in the degree-3 audit: the dense stage
falls back when `U < L` ([monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
Sec. 2), caps `s <= U` on `E`, and off the passing path the saturated
guards abstain within the imported `O(nL)` accounting; the search
never runs there. Counters are `O(log U)`-bit integers and exact
guard rationals have `O(log n)`-bit denominators at fixed `r`, so each
operation is `O(1)` words (imported accounting). The `r = 4` claim
`O(nL)` on every input is correct as costed. (The table has
`Theta(L^3)` entries; allocating and zeroing it is the table cost
above, which the `2^28 U^4` budget absorbs.)

### 3.2 Home slice for `r = 5, 6`, and their status

On the passing path at scale in `R3`, `U >= h >= K >= L V^{L/2}`
(imported; R-TB3 makes the scope explicit), giving counting/table
ratios `L^{r-4}/((r-1)! 2^28 V^{3L/2})` and
`4^r L^{r-5}/((r-1)! 2^28 V^{2L})`. At `L = 400` all four are `< 1`
exactly (my verifier [B7a-d], integer/Fraction arithmetic, no
floating-point powers), and decreasing for `L >= 400` by the exact
consecutive-ratio inequalities `(401/400)^4 < V^3` and
`(401/400) < V^2` [B8-B9] (the author's [B5e-g] used fractional
powers, i.e. floating point; the inequalities themselves are true and
are now checked exactly). So the `r = 5` and `r = 6` arms are
`O(nL)` on the home slice.

Plainly: **the `r = 5, 6` arms are defined constructions (Sec. 2 at
fixed `r`), not mere remarks, but they are not part of the headline
all-input algorithm.** Their soundness holds wherever appended
(Sec. 2), and on the home slice their work is `O(nL)`; off the home
slice the crude all-input conditions are `U <= 24 * 2^28` (counting,
`r = 5`), `U^2 <= 120 * 2^28` i.e. `U <= 179477` (counting, `r = 6`,
R-TB2), and `U <= 7864320` (table, `r = 6`) [B2-B5], so as standalone
all-input arms they are not `O(nL)` uniformly in `L` (e.g. `L = U`
beyond the crude bound makes the counting ratio exceed any constant).
The note's verdicts already scope them correctly; R-TB6 states it in
Sec. 1.3. **PASS with repairs R-TB2, R-TB3, R-TB6.**

## 4. Completeness on `A4*` and the structural claims

### 4.1 Theorem 3.1 (`(P-complete)` on `Ar*`)

On `E` the chain contains `h`. If an earlier arm fires, its audited
firing correctness returns `h` except with probability
`<= 2^{-u-4}`. Otherwise (T1) holds (`J = 1`, cycle length `p`, by the
`PB1` definition on `E`), the witness numerator equals `N_P(S)`
(Lemma 2.1), and (T3) follows from the imported absorption
`m >= 3 C_eff U^4/(28L)` and `C_eff >= C'`:
`m N_P^2 >= 60 (C_eff/C') Var_r U^4`. The arm fires (some pattern;
R1 split as in Sec. 1.3), per-group `<= 1/15` by (T3), majority
`<= 2^{-u-4}`, Euler spelling a rotation of `S` by singleton fibre
(imported). Total `< 2^-u` at `n >= N_7 <= c_eff N*`, no new selector
call. Correct. (As noted in the degree-3 audit R2, `PB1`'s
`S = C^m W` is the structural form of the audited pair-balance notes;
the theorem is conditional on `PB1`.)

### 4.2 Annihilating patterns (`A4_ann` covered)

Corollary 3.2: `e_P = 0`, `d_h >= 1` give `N_P = p d_h >= p >= L`, so
the pure threshold follows from `L >= 560 Var_r(P)/C'`, hence from
`L >= 400` and `560 Vrmax <= 400 C'`. The constant inequalities are
exact at `r = 4, 5` (my verifier [A2-A2b]); the general-`r` statement
carries its hypothesis explicitly. Every annihilating quadruple (and
quintuple) on a `PB1` truth is in `A4*`. **PASS.**

### 4.3 Light circulation (Theorem 3.3)

In the assumed form `c_S = m 1_C + mu`, `|mu| = k p`, the proof is
exact algebra: `N_P = p |e_mu(P) - k e_P|`, so differing degree-4
marginals give `N_P >= p >= L` and the threshold by Sec. 4.2's
constant. My verifier checks the identity numerically on the `L = 6`
mechanism (`k = 1`): for every quadruple letter tuple at
`(0,1,2,4)`, `N_P = p |e_mu - e_P|` [C5]. Scope is exactly as assumed:
the `|mu| = kp` form is a hypothesis (the general `PB1` light mass has
`|mu| = w`, not necessarily a multiple of `p`); within it, any
triple-balanced truth whose light circulation differs from `k 1_C`
at degree 4 is in `A4*`. R-TB4 fixes the `mu = 1_W` wording (the light
cycle is the bouquet `Y`-cycle, not the inserted word). **PASS with
repair R-TB4.**

### 4.4 Divisibility (Lemma 4.1) and the gcd bound

Triple balance gives `p d^{(m)} = (mp + w) e_P`; the insertion
identity `d^{(m)} = d^{(1)} + (m-1) e_P` (audited Lemma 5.1 of the
tag-0 note at span `<= L <= p`; checked at degrees 3 and 4 on the
mechanism family, my verifier [F1]) then yields
`p d^{(1)} = (p + w) e_P` by subtraction — no balance assumption on
`S_1` is used. Integrality gives `p' | w' e_P`, and
`gcd(p',w') = 1` gives `p' | e_P` (checked on an exact grid [G1]).
At fixed `(s,t)`, `sum_P e_P = p = g p'` with each positive term
`>= p'`, so at most `g` distinct triples occur. Both claims correct;
the closing sentence is repaired to the triple-balanced part of `TB`
(R-TB1). **PASS with repair R-TB1.**

### 4.5 Full balance, `r0`, and the TB wording

Theorem 4.2 is correct under its stated hypotheses (distinct windows
**and** distinct `(L-1)`-mers): `c_S = k c_C` forces the spectrum
graph to be `k` parallel copies of the simple cycle, every Euler
circuit is the forced repetition, and `S` is a rotation of `C^k`. I
checked exhaustively over binary words with `p <= 5` under the full
hypotheses: no counterexample [H1]. The vertex-distinctness
hypothesis is essential and is present in the statement: with
`C = AAC`, `L = 2` (windows `AA, AC, CA` distinct, 1-mers `A,A,C` not
distinct), `S = AAACAC` satisfies `c_S = 2 c_C` but is not a rotation
of `C^2` [H2] — this bounds the theorem if the hypothesis were
dropped, and does not touch the stated theorem. Its application to
`PB1` is justified: the varying cycle is a simple directed cycle of
the spectrum graph by the imported monotone decomposition (disjoint
simple heavy cycles with constant flow; at most one heavy outgoing
edge type per vertex), which gives distinct vertices and hence
distinct windows, as the note's Sec. 1.1/4.2 assert.

Corollary 4.3 as originally written ("`TB` is triple-balanced
(`r0 >= 4`)") is **false as a justification at general `L`**:
Definition 1.1 makes `TB` the sub-threshold remainder, which at large
`L` includes truths with `0 < N_P^2 < 560 Var_P L/C'` at degree 3
(e.g. a nonzero triple numerator of `1` once the right side exceeds
`1`); for such a truth the minimal separating degree is `3`, not
`>= 4`. (Whether such a `PB1` truth exists is open; the defect is
that the proof step contradicts the note's own definition.) The
repair R-TB1 restricts the `r0 >= 4` conclusion to triple-balanced
truths — all of `TB` at `L = 400`, where the triple threshold is
`< 1` (my verifier [A3b]) — and qualifies the stratification.
With that repair, and the `p >= L` / primitivity argument as written,
the minimal-separating-degree statements are correct: every
pair-balanced truth has `r0 in [3, L]`, every triple-balanced truth
`r0 in [4, L]`, numerator at `r0` at least `1`. **PASS with repair
R-TB1.**

### 4.6 Finite evidence (Sec. 5)

Recomputed independently: the `L = 6` pair (primitive, disjoint
windows, `c_{CW} = 1_C + 1_W`, 4 shared vertices, equal degree-2/3
marginals, quadruple separation, pair/triple balance of `S_m` for
`m = 1,2,3`, fibre 4 rotation classes; each word alone singleton
fibre, consistent with the cited psound-triple pair) [C1-C8]; the
`L = 7` pair (2 shared vertices, fibre 2) [D1-D5]; the degree-4
collision pair (equal marginals at degrees 2,3,4, offsets `< 6`)
[E1-E2]; the `p = 401` audit family (distinct windows/vertices,
`e = 0`, `d^(m) = 1`, numerator `401`, hence in `A3_ann`, not in
`TB`) [I1-I6]. The parity pair is binary with 7 shared vertices
[D6-D7] (R-TB5). No counterexample to any stated theorem was found;
the only failures found in this audit were the wording/scope defects
of R-TB1-R-TB6.

## 5. Scope

The note claims no milestone completion, no Lean result and no
manuscript change, and leaves O1 **OPEN**. The remainder is stated
exactly in Sec. 4.3: `TB \ A4*` (every quadruple numerator
sub-threshold, containing all degree-4-balanced truths), with both
its emptiness and the nonemptiness of `A4* \ A3*` open, and with the
sufficient-threshold convention (the runtime remainder can be
smaller than the pure-threshold remainder, as in the audited tail
note). As repaired by R-TB1, no stratification claim exceeds this.
Nothing is upgraded: `Ar*` completeness is proved at fixed `r` with
the stated work scopes, and no fixed degree is proved complete on
`TB`. **PASS with repairs R-TB1, R-TB7** (gap-map verifier count
corrected 48 → 60; `AUDIT-STATUS` quote added to the O1 entry).

## 6. Evidence and limits

* The analytical imports (dense coarse stage, monotone chain and
  simple varying cycles, absorption, branch assembly and constants,
  earlier arms, majority lemma, pair-balance gcd/divisibility,
  degree-3 arm with its R1-R5 repairs) are audited in the notes named
  above and used at their stated scopes; I re-read the exact
  statements used here, including the `U < L` fallback and the
  `s <= U` caps behind Sec. 3.
* The finite checks are evidence for the named instances only. The
  `forall L >= 400` steps are the monotonicity arguments of
  Secs. 3.2/4.2, now checked with exact integer inequalities.
* Whether `TB` is nonempty in `C_506`, whether `TB \ A4*` is empty,
  and whether `A4* \ A3*` is nonempty all remain open; the collision
  pair of Sec. 5.2 is not a truth and proves no impossibility
  (R-TB5).
* No Lean, no kernel check, no manuscript change.

## 7. Verifier

[`verify_506_x7_o1_tb_audit.py`](verify_506_x7_o1_tb_audit.py), 50
exact checks, passes in about three seconds: [A] constants (exact
`V4max/V5max`, endpoints `560 Vmax <= 400 C'`, `L = 400` thresholds
`< 1` at degrees 3 and 4, guard algebra, integer-form majority tail
`g = 7..200`); [B] costs (`r = 4` constants, crude boundaries
including the sharp `179477`, `K(400)`, home-slice ratios at `L = 400`
for `r = 5, 6`, exact monotonicity inequalities); [C] the `L = 6`
mechanism (marginals, balance for `m = 1,2,3`, numeric
`N_P = p|e_mu - e_P|`, fibre 4 classes, each word alone 1 class);
[D] the `L = 7` pair and the binary parity pair; [E] the degree-4
collision; [F] insertion and numerator identities at degrees 3/4;
[G] Lemma 4.1 arithmetic grid; [H] Theorem 4.2 exhaustive under full
hypotheses plus the `AAC` necessity example; [I] the `p = 401`
audit-family data. The author's verifier
([verify_506_x7_o1_tb.py](verify_506_x7_o1_tb.py), 60 checks) was
also rerun and passes; its [B4] check verifies the weaker sufficient
bound of R-TB2 and its [B5e-g] monotonicity checks use fractional
powers (floating point) — both superseded by [B3]/[B8-B9] here.

## Ledger

**Question.** Independently audit the degree-`r` tag-0 arm of
[x7-o1-tb-506.md](x7-o1-tb-506.md) at exactly `epsilon = 1/20`: its
definition, general-`r` variance bound and guard (including repair
R1 of the degree-3 audit); `(P-sound)` at the unchanged
`52500 C_eff` scale under appended arms/patterns; the work claim
(`O(nL)` for `r = 4` on every input — counting all offset patterns —
and the home-slice claim for `r = 5, 6`, with their status);
`(P-complete)` on `A4*` with `A4_ann`, the light-circulation form,
`p' | e_P`, the gcd bound, no `L`-balanced `PB1` truth and
`r0 in [4, L]`; and the scope (O1 OPEN, remainder exactly
`TB \ A4*`).

**Result.** All five items pass; repairs R-TB1-R-TB7 are applied.
The variance bound `r^2 alpha^{2r}/q + 1/4`, the guard
`m N_P^2 >= 60 Var_r U^4` and the R1 firing-pattern split are
correct at general `r`. Soundness needs no union bound over arms or
patterns (training-measurable first firing), so the `52500 C_eff`
budget and `C = 2^4149` scheduling are unchanged. Work: the `r = 4`
search is `Theta(L^3)` patterns once over `<= U` support windows, and
the passing-path budget `nL >= 2^28 U^4` makes both ratios
`<= 256/(6 * 2^28)` — `O(nL)` on every input. The `r = 5, 6` arms are
defined and `(P-sound)`, costed only on the home slice (exact and
decreasing); they are not all-input arms and not part of the headline
claim. `(P-complete)` on `Ar*` holds, `A4_ann` is covered, the
two-cycle/light-circulation and divisibility/gcd claims hold as
scoped, and Theorem 4.2 holds under its (satisfied) hypotheses —
vertex-distinctness is essential (`AAC` counterexample without it).
The one substantive defect was Corollary 4.3's identification of
`TB` with triple-balanced truths at general `L`, repaired to the
triple-balanced subset. `TB \ A4*` emptiness and `A4* \ A3*`
nonemptiness remain open; O1 stays OPEN.

**Epistemic class.** Independent audit with exact finite computation
(my verifier) over the note's analytical proofs; no Lean; no
manuscript change. The variance, coverage, guard, cost and
structural arguments are re-derived here, not merely re-run.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; the audited imports at their stated scopes; fixed
`Q <= 1021` with `C = 2^4149`.

**Evidence.** This note; `verify_506_x7_o1_tb_audit.py` (50 checks,
passes); rerun of the author's `verify_506_x7_o1_tb.py` (60 checks,
passes); `verify_506_m2_gap_map.py` (OK); `scripts/check-research-docs.py`
(passes).

**Failed approaches.** Searching for a counterexample to Theorem 4.2
under its full hypotheses over binary words with `p <= 5`: none
(the `AAC` example shows only that vertex-distinctness cannot be
dropped). Treating `TB` as triple-balanced at general `L`: refuted
by Definition 1.1 itself (sub-threshold nonzero triple numerators).
Treating `r = 5, 6` as all-input `O(nL)` arms: the crude counting
ratio is unbounded in `U` (conditions in Sec. 3.2), so only the
home-slice claim stands. The author's [B5e-g] floating-point
monotonicity checks were replaced by exact integer inequalities.

**Recommended next packet.** As in the note: either (a) prove a
triple-balanced truth must have `r0 = 4`, or exhibit one with
`r0 >= 5`, using the two-cycle form and Lemma 4.1; or (b) a costed
subfamily of degree-5 patterns (consecutive offsets or an `O(L)`
subfamily) with a proved active part; or (c) an explicit
triple-balanced `PB1` truth in `C_506` at `L >= 400`; or (d) a proof
that no triple-balanced pair-balanced singleton-fibre truth exists
at `L >= 400`, necessarily using more than marginals (Sec. 5.2
evidence). Part (iv) (`not (D)`, `D > n/4`) remains the separate
coarse-stage obligation.

**Branch and commit.** `research/506-s50-o1tbaudit-20261215`, based
on `origin/research/506-s50-o1tb-20261215` at `38c4937b` with
`origin/optimal-noisy` at `70728e53` merged; this note, the
independent verifier, the R-TB1-R-TB6 repairs to
[x7-o1-tb-506.md](x7-o1-tb-506.md) and the O1 `AUDIT-STATUS` update
of [m2-gap-map-506.md](m2-gap-map-506.md) are committed on it
(signed).

Overall for merge into `optimal-noisy`: **PASS with repairs**

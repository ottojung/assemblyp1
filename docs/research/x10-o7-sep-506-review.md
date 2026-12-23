# X10 O7 sep: independent audit of the Lemma SEP refutation, the projection-equality implication and the `(O3)` reduction

Status: **audit review; independent.** Session 50, 2026-12-20, branch
`research/506-s50-o7sepaudit-20261220`, based on
`origin/research/506-s50-o7sep-20261220` (tip `82ab5d23`) with
`origin/optimal-noisy` (`c96c3768`) merged in first. Exactly
`epsilon = 1/20`; no Lean.

Target: [x10-o7-sep-506.md](x10-o7-sep-506.md) with its verifier
[verify_506_x10_o7_sep.py](verify_506_x10_o7_sep.py), and the O7 leaf entry
of [m2-gap-map-506.md](m2-gap-map-506.md). The `BTAG` note reviewed there
([x10-o7-btag-506.md] on its unmerged branch
`research/506-s50-o7btag-20261219`, commit `b549b29f`) and its merged review
[x10-o7-btag-506-review.md](x10-o7-btag-506-review.md) (R-O7BT-1--8 in
force) are read as context: BTAG is proved as a tag, and Lemma SEP was
stated exactly and left **OPEN**.

Independent audit verifier:
[verify_506_x10_o7_sep_audit.py](verify_506_x10_o7_sep_audit.py), written
from scratch for this audit (no code shared with any other 506 verifier;
standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; no substring tests). Default run
`OK (145232 exact checks)` in about 23 s at a few MB; `--mutate` adds five
mutation checks; `--long` extends the `L = 2` projection census to
`m <= 8` (`OK (176480 exact checks)`, about 6 minutes). Peak memory is far
below 1.5 GB.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).

## 0. Verdicts

AUDIT-STATUS: <<overall **PASS with repairs** (R-O7SEP-1--R-O7SEP-4; O7 remains **OPEN**, E27 keeps its label, no leaf is upgraded, milestone 2 is not claimed complete): item 1 **PASS with repairs** (Theorem ZC, the envelope passage and the threshold `L = 19362` recomputed independently; R-O7SEP-1: the monotonicity pin of Remark ZC-1 used `(m+4)` while the needed inequality has `(m+5)`); item 2 **PASS** (the refutation is airtight: the band predicate, the all-zero event, `Pr_S[E] >= 3/4`, the Bernstein bound and the failure of (GAP) at every coordinate and at the total all rechecked; the first (GAP) side also fails directly at the scale); item 3 **PASS with repairs** (`L = 19362` suffices for every `C_0 <= 10^12`, exact; R-O7SEP-2: `--C0` searches only `L >= 19362`, so it is not the global least for large `C_0`); item 4 **PASS** (the Theorem E instance is exact; the finite census at `L = 2, m <= 4` is independently confirmed by a cone/ray argument and extended to `m <= 8`; the open scope is correct); item 5 **PASS with repairs** (O3-CONV exact on 24,320 instances; R-O7SEP-3: the `O(n m log m)` count does not charge the `O(L)`-bit powers, and `m >= L` makes `m log m = O(L)` non-generic; the `O(L)`-per-read interface stays open); item 6 **PASS** (every proved lemma and import is used at its audited scope and every finite item is labelled verified finite; the unaudited DEN(1) citation is inlined in Lemma ROT); item 7 **PASS** (O7 stays OPEN, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no axiom/sorry/admit); item 8 **PASS with repairs** (the packet verifier reruns `OK (137565 exact checks)` in 41 s under a 1.5 GB limit; `137569` is the `--mutate` count; 15 further mutations tried, 9 killed and 6 recorded as weakened pins); item 9 **PASS with repairs** (the O7 entry text is accurate apart from the check count, labelled unaudited, and upgrades no label; this AUDIT-STATUS added)>>

## 1. Item 1: Theorem ZC and the threshold

**PASS with repairs.**

Theorem ZC is the statement that at `B = m = 2L+12`, `n = C_0 4 m^4 (m+3)`
and `u = 3`, conditions (1)-(3) give every hypothesis of Lemma SEP and
make (GAP) fail. I recomputed all the arithmetic from scratch:

- (1) `3G <= 4 C_0 (m+3) L` at `L = 19362` holds for `C_0 = 1` with
  margin `258072` and fails at `L = 19361` with margin `-51772`; it is
  monotone in `L` and `C_0`.
- (2) `4 C_0 m^5 (m+3)(19/20)^L <= 1/4` and (3)
  `12 C_0 m^5 (m+3)(19/20)^L <= 2E_u` (checked through the sufficient
  `2E_u >= 20/3`) hold at `L = 19362` for `C_0 = 1` and `C_0 = 10^12`, and
  are monotone in `C_0`.
- The global least feasible `L` for `C_0 = 1` is `19362` (scan from
  `L = 2`, not just from `19362`).
- The envelope passage is correct: (1) is exactly `m^4 * 3G <= nL`, so
  `m^4 <= floor(nL/(3G))` and `m <= U` (with `ti = 3` at `u = 3`), and
  `m <= n+L+1` is immediate; the gate passage is item 2(d).

**Repair R-O7SEP-1 (applied, 2026-12-20).** Remark ZC-1 justified the
decrease of `m^5(m+3)(19/20)^L` with the ratio
`(m+2)^5(m+4)/(m^5(m+3))` and the pin
`19 (m+2)^5(m+4) < 20 m^5(m+3)` at `m = 38736`. The pin needed for the
decrease has `(m+5)`, not `(m+4)`, so the displayed pin, although true,
does not prove the claim. The corrected pin
`19 (m+2)^5(m+5) < 20 m^5(m+3)` also holds exactly at `m = 38736`, and the
derivative of the corrected ratio is the exact polynomial
`-12 m^2 - 84 m - 150 < 0`, so the conclusion stands. The note is
narrowed accordingly.

## 2. Item 2: the refutation of Lemma SEP (main deliverable)

**PASS.** I checked every step independently; the argument is airtight.

**The instance.** `S = S_L = A^(L+5)C` (`h = L+6`), `g = g_L =
A^(L+12) C A^(L-2) C` (`m = 2L+12`), `B = m`, `n = C_0 4 m^4 (m+3)`,
`u = 3`, `L >= 19362`.

- (a) *Class membership and non-rotation.* (J5) of
  [psound-wide-506.md](psound-wide-506.md) §4.2, audited, gives
  `S, g in C_506(L)` for `L >= 10` and `g` not a rotation of `S`. The
  source is used only at this audited scope. `h = L+6 <= B`.
- (b) *Sample size.* Lemma Upoly, audited in
  [psound-wide-audit-506.md](psound-wide-audit-506.md) §1, gives
  `N*(B,L,2^-u) <= 4 B^4 (B+u)` for all `B >= L >= 2`, `u >= 3`; at
  `u = 3`, `B = m`, this is `4 m^4 (m+3)`, so
  `n = C_0 4 m^4 (m+3) >= C_0 N*(B,L,1/8)`.
- (c) *Envelope.* As in item 1: `L <= m <= n+L+1` and `m <= U`.
- (d) *Gate.* In `g_L = A^{L+12} C A^{L-2} C` (length `m = 2L+12`),
  `A^L` occurs 13 times, the middle windows `A^j C A^{L-1-j}` twice for
  `1 <= j <= L-2`, and `C A^(L-1)`, `A^(L-1) C`, `C A^(L-2) C` once each;
  the multiplicities sum to `13 + 2(L-2) + 3 = m`. A count-1 window forces
  `m | h_min(p_g)`, and `h_min` divides `m`, so `h_min(p_g) = m`. Checked by
  window enumeration for `L = 2..40` and by the uniform count at `L = 19362`.
  (R-O7SEP-4, 2026-12-23: the earlier review text said `1 <= j <= L-1`,
  which double-counts the endpoint windows already listed as count-1; the
  note's own claim named only the three count-1 windows and was correct.)
- (e) *The all-zero event.*
  `E = {N_w = 0 for all w in T(g), N_T = 0}` has
  `Pr_S[E] = (1 - mu(S,g))^n >= 1 - n mu(S,g)`, and Lemma Z-1
  (`q_x(w) = sum_v p_x(v) prod_i K(v_i,w_i) <= (19/20)^L`, elementary and
  correct) gives `mu(S,g) <= m (19/20)^L`. Condition (2) is exactly
  `n m (19/20)^L <= 1/4`, so `Pr_S[E] >= 3/4`.
- (f) *Acceptance on E.* On `E`, `N_w/n = 0` for every `w in T(g)` and
  `N_T/n = 0`. Since `q_g(w) <= (19/20)^L` and `m (19/20)^L <=
  2E_u/(3n) <= tau_w` (condition (3); `tau_w >= 2E_u/(3n)` is trivial),
  the coordinate bands accept; the total coordinate is the same with
  `rho_g <= m (19/20)^L <= 2E_u/(3n) <= tau_0`. `n >= E_u` is immediate.
  Hence `Pr_S[BTAG accepts g] >= 3/4 > 2^-3`.
- (g) *Bernstein.* Lemma SND: if (GAP) holds at `w`, acceptance forces
  `|N_w/n - q_S(w)| >= tau_w`, and Bernstein for a mean of `n` iid
  `[0,1]` variables with variance `<= q_S(w)` gives
  `Pr <= 2 exp(-n tau_w^2/(2 q_S(w) + 2 tau_w/3))`, which (GAP)'s second
  half bounds by `2 exp(-(u+2) ln 2) = 2^-(u+1) <= 2^-u`. The total
  coordinate is the same with the binomial `N_T` of mean `n mu(S,g)`.
  The exponent chain is exact: for `tau = sqrt(2qE/n) + 2E/(3n)` one has
  `n tau^2 - E(2q + 2tau/3) = (2/3) E sqrt(2qE/n) >= 0`. Lemma SND is
  correct.

Since `Pr_S[accept] >= 3/4 > 2^-3`, (GAP) cannot hold at any coordinate
or at the total, i.e. Lemma SEP's conclusion fails at an instance that
satisfies all of its hypotheses. An additional exact observation of the
audit: at this scale the *first* (GAP) side already fails directly, since
`|q_S(w) - q_g(w)| <= max(q_S,q_g) <= (19/20)^L <= 20/(9n)` while
`2 tau_w >= 40/(9n)` (and likewise at the total); the probabilistic
argument is what also proves the band unsound, and both are checked.

**Every real C_0.** Theorem ZC is stated for integer `C_0`. The property
"For all instances with `n >= C N*`, (GAP) holds" is monotone decreasing in
`C`, so the counterexample at the integer `ceil(C_0)` is a counterexample
for every real `C_0 >= 1`. The note states this monotonicity correctly.

## 3. Item 3: `L(C_0)`

**PASS with repairs.** `L = 19362` satisfies (1)-(3) for every
`C_0 <= 10^12`, because (2) and (3) are monotone in `C_0` and hold exactly
at `10^12` (checked), and (1) holds at `C_0 = 1`. That is the claim used.

**Repair R-O7SEP-2 (applied, 2026-12-20).** The note said that `--C0`
computes the exact least `L(C_0)`. The verifier's `least_L` starts at
`lo = 19362`, so it computes the least feasible `L >= 19362` only. For
example `C_0 = 10^12` is already feasible at `L = 1533` under the
sufficient form of (3) the verifier uses (and certainly below `19362`),
while `--C0 1000000000000` prints `19362`. The note and the verifier's
label are narrowed to "least `L >= 19362`". This does not affect the
refutation: `L = 19362` is only claimed as a sufficient threshold.

## 4. Item 4: the projection-equality implication

**PASS.**

- *Without the gate (refuted).* The Theorem E instance of
  [psound-noncentral-506.md](psound-noncentral-506.md) §3, audited:
  `S = AACCC` (`h = 5`) and `g = AAACCACCCC` (`m = 10`). At `L = 2` I
  recomputed `p_S = p_g` exactly (hence `q_S = q_g` everywhere), `g` is
  not a rotation of `S`, the lengths differ, and
  `h_min(p_g) != m` with `h_min(p_g) | m`, so the gate rejects `g`.
- *With the gate (verified finite).* Lemma IMPL-CENSUS: for every
  gate-passing `g` with `|g| <= 4` at `L = 2`, the only non-negative
  probability spectrum `p` with `(Kp)(w) = q_g(w)` on `T(g)` is `p_g`.
  I confirmed this independently with a different method (a cone/ray
  argument: the feasible set is `{p_g}` iff the cone
  `{d : A d = 0, d_offT >= 0}` is `{0}`, and a non-zero cone has an
  extreme ray with `dim-1` active coordinate constraints). All 86
  gate-passing instances pass; the census extends to 948 instances for
  `m <= 6` and 11,364 for `m <= 8` at `L = 2`, all with a trivial cone.
  The mutation "drop the sum-to-one row" is correctly detected as
  non-unique, so the method is not vacuous.
- *Open in general.* No proof and no counterexample is known; the note
  says exactly that. The finite range `L = 2` only is evidence for
  `L = 2`; the reduction to the non-negativity of the affine solution set
  is a correct paraphrase (the affine set is large: nullity 8-10 at
  `L = 2` including the balance rows, which I recomputed; the packet
  verifier's [F] only checks nullity > 0 without balance rows).

## 5. Item 5: `(O3)`

**PASS with repairs.** Lemma O3-CONV is exact:
`q_g(y) = (1/m)(1/60)^L sum_i 57^{M_i}` with
`M_i = sum_a (Y_a star G_a)(i)`, because
`prod_k K(y_k, g_{i+k}) = (1/60)^(L-M_i)(19/20)^{M_i}` and
`19/20 = 57/60`. I checked the identity, the correlation form and the
factor identity on 24,320 instances (all DNA reads `y` with `L <= 3` and
all `g` with `m <= 5`). The four cyclic correlations are correct and an
exact integer transform costs `O((m+L) log(m+L))`.

**Repair R-O7SEP-3 (applied, 2026-12-20).** The corollary's
`O(n m log m)` count covers the convolutions and the match counts but not
the exact powers: each `57^{M_i}` has `O(L)` bits, a one-time table
`57^0..57^L` costs `O(L)` big-integer multiplications and the per-read sum
`O(m)` big-integer additions. Moreover the envelope has `m >= L`, so
`m log m = O(L)` can hold only with `log m = O(1)`; the "`O(nL)` whenever
`m log m = O(L)`" regime is therefore not the general one. The strict
bounded-word accounting of the full evaluation is not established by the
displayed count. The `O(L)`-per-read interface is exactly as the note
says: **not achieved**, and no lower bound is claimed.

## 6. Item 6: proved lemmas and imports

**PASS.**

- Theorem ZC: correct (item 2), with R-O7SEP-1 in Remark ZC-1.
- Lemma Z-1: correct (elementary).
- Lemma SND: correct (Bernstein; exponent chain exact).
- Lemma REF: correct (the shift-product formula is the definition of
  `q_g` re-indexed; verified on 2,560 instances).
- Lemma ROT: correct. The `h_min(p_S) = h` step is now proved inline
  (a proper divisor `d` gives a balanced integer vector `d p_S` with
  connected support, hence an Eulerian word `x`; its primitive root `x'`
  has `|x'| < h` and `q_{x'} = q_S`, contradicting (J2)). The earlier
  text cited the unaudited `x10-o7-btag-506.md` Lemma DEN(1); the
  argument is included in the note after this audit.
- Lemma PROJ-PD: correct; the sum-zero hypothesis is not used but is
  harmless (`K_T` is a principal submatrix of the positive definite `K`).
- Lemma O3-CONV: correct; Corollary O3-COST with R-O7SEP-3.
- Imports: (J1) is [composition3-promise-506.md](composition3-promise-506.md)
  §4 for the lower bounds (not used here) plus Lemma Upoly for the upper
  bound used in Theorem ZC(b), at its audited scope; (J2) is Theorem R of
  [psound-noncentral-506.md](psound-noncentral-506.md) §3, audited with
  repairs R-1--R-4; (J5) is the two-run pair of
  [psound-wide-506.md](psound-wide-506.md) §4.2, audited with R-W1--R-W8.
- Finite items: IMPL-CENSUS, the `h_min` pins and the ZC inequalities are
  labelled "verified finite" and are exact computations at the listed
  instances only.

## 7. Item 7: scope

**PASS.** O7 stays **OPEN**; E27 keeps its label; no leaf is upgraded;
milestone 2 is not claimed complete; exactly `epsilon = 1/20` appears; no
`axiom`, `sorry` or `admit` is introduced. No merged statement is
contradicted.

**What the refutation does to the BTAG route.** BTAG's general
`(P-sound)` rested exactly on Lemma SEP. The refutation shows that above
the dispatch threshold the band cannot be the certificate at the two-run
pair for any constant `C_0`: at `n = C_0 N*` it accepts the wrong candidate
with probability `>= 3/4` while rejecting would need `<= 2^-u`. So the
BTAG band is not a route to the shared `(P-sound)` self-check as stated.
This is a refutation of a specific tag (and of the lemma as stated), not a
benchmark lower bound, and it does not touch Lemma W in general or other
`O(nL)` tags. The merged BTAG audit text said Lemma SEP was not claimed;
the O7 entry's "Lemma SEP is OPEN" is superseded in the negative direction,
which is a strengthening of an open status, not the reintroduction of a
removed claim.

## 8. Item 8: the verifier

**PASS with repairs.**

- *Rerun.* `python3 docs/research/verify_506_x10_o7_sep.py` gives
  `OK (137565 exact checks)` in 41 s under a 1.5 GB address-space limit
  (the gap-map paragraph says 137569: that is the `--mutate` count,
  `137569`; the default run has 137565; the note itself gives no count).
  `--mutate` gives `OK (137569 exact checks)` and rejects its 4 variants.
- *Non-vacuous.* Blocks [A] (86 instances), [B] (`L = 2..40`), [C] (644),
  [D] (exact inequalities), [E], [F], [G] (24,320) all test stated
  claims; the checks are exact integer/Fraction comparisons.
- *Exact parsing.* The verifier parses no document at all; there is no
  substring test, no randomness and no floating point in any decision.
- *Further mutations.* I ran 15 source mutations with a small harness
  (each mutated copy running only the affected blocks): 9 killed, 6
  survived as weakened pins: [A] uniqueness weakened to existence,
  [D] the constant 4 in condition (2) changed to 3 (the margin is
  astronomical), [D] the monotonicity pin `(m+4)` changed to the needed
  `(m+5)` (both true, so the verifier does not distinguish them - this is
  exactly R-O7SEP-1), [G] `corr == M[i]` weakened to `>=`, [F]
  `rank < len(words)` weakened to `<=`, and [A]'s `max_m` guard removed
  (inert at the default range). The killed ones include both `h_min`
  pins, the envelope constant at `C_0 = 1`, both least-`L` pins, the
  reversed monotone pin, the `Z-1` factor, the `57^M` base, the Theorem E
  equality. The verifier is substantive; the surviving mutations are
  weakened assertions, not false claims.

## 9. Item 9: the gap-map update

**PASS with repairs.** The O7 entry paragraph on the `o7sep` packet
describes the refutation, the finite implication census and the `(O3)`
non-resolution accurately, is labelled "unaudited", and upgrades no label
(O7 remains OPEN, E27 keeps its label). The only inaccuracy is the check
count (137569 is the `--mutate` count; default 137565), recorded in the
AUDIT-STATUS below rather than rewritten in the packet's paragraph. The
final sentence on the BTAG paragraph is consistent with the merged audit
text. This AUDIT-STATUS is added to the entry.

## 10. Repairs (R-O7SEP-1--R-O7SEP-3)

All three are applied in [x10-o7-sep-506.md](x10-o7-sep-506.md), dated
2026-12-20, and R-O7SEP-2 also in the `--C0` label of
[verify_506_x10_o7_sep.py](verify_506_x10_o7_sep.py):

- **R-O7SEP-1.** Remark ZC-1: the monotone ratio pin is stated with
  `(m+5)` (the needed inequality) instead of `(m+4)`.
- **R-O7SEP-2.** `--C0` computes the least feasible `L >= 19362`, not the
  global least `L(C_0)`; the note and the verifier label are narrowed.
- **R-O7SEP-3.** Corollary O3-COST: the `O(n m log m)` count does not
  charge the `O(L)`-bit powers and `m >= L` makes the `m log m = O(L)`
  case non-generic; the `O(L)`-per-read interface stays open.

## Ledger

**Question.** Under the #506 scope lock at exactly `epsilon = 1/20`: is
the Lemma SEP refutation of [x10-o7-sep-506.md](x10-o7-sep-506.md)
airtight, does the projection-equality implication hold, is `(O3)`
advanced, and are the labels and the gap-map entry correct?

**Result.** Lemma SEP is **refuted** for every real `C_0 >= 1`: with
`B = 2L+12`, `n = C_0 4B^4(B+3)`, `u = 3` and `L = 19362` (or larger), the
two-run pair passes the envelope and the gate but (GAP) fails at every
coordinate and at the total, because the all-zero read event is accepted
while `Pr_S >= 3/4`, and (GAP) would force `<= 2^-u` by Bernstein. The
projection-equality implication is refuted without the gate (Theorem E
family) and verified finite with the gate at `L = 2` (extended here to
`m <= 8`); it is open in general. `(O3)` is advanced only to the exact
convolution form. `O7` stays **OPEN**; `E27` keeps its label.

**Epistemic class.** Proved or recomputed here by independent exact
computation: the ZC arithmetic, the threshold, the window multiplicities,
the `L = 2` census, the `O3` identity. The refutation itself is a proof
read line by line against audited imports; no new theorem is claimed
beyond the target's. The finite census is evidence at `L = 2` only.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; the repaired forms of the cited O7 notes; Lemma Upoly,
Theorem R and the two-run pair at their audited scopes.

**Evidence.** [verify_506_x10_o7_sep_audit.py](verify_506_x10_o7_sep_audit.py)
`OK (145232 exact checks)` default; the packet verifier
`OK (137565 exact checks)`; the mutation runs above; the imported audited
notes ([psound-wide-506.md](psound-wide-506.md),
[psound-wide-audit-506.md](psound-wide-audit-506.md),
[psound-noncentral-506.md](psound-noncentral-506.md),
[composition3-promise-506.md](composition3-promise-506.md)).

**Failed approaches.** (i) A first census implementation used full
16-dimensional rational vertex enumeration and was killed for memory/time;
it was replaced by the structured cone/ray argument on the allowed
columns (the result agrees, 86 instances). (ii) Printing the ray search
naively produced enormous output; the audit verifier is kept quiet. (iii)
The initial ray-sign test rejected rays whose representative had the
opposite orientation; a ray is unoriented, so both signs are now tested
(the mutation then correctly reports a non-trivial cone). None of these
affects a stated result.

**Recommended next packet.** (a) Decide the census at `L = 3, 4` (the
cone/ray method generalises; `L = 2` is now checked to `m <= 8`).
(b) For `O3`, either a linear-time exact convolution or power-sum identity,
or a word-RAM lower bound for the exact weighted cross-correlation.
(c) For `O7`, drop the `BTAG` band route and look for a projection-free or
off-support certificate; `Lemma W` in general, `(H-cov)`, `(6.1)` for
`L >= 601` and the pair form are untouched.

**Branch and commit.** `research/506-s50-o7sepaudit-20261220`, based on
`origin/research/506-s50-o7sep-20261220` (`82ab5d23`) with
`origin/optimal-noisy` (`c96c3768`) merged in; commits are signed per
`AGENTS.md`.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7SEP-1--R-O7SEP-3; O7 stays OPEN, E27 keeps its label)**

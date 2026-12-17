# Independent audit of `x10-o7-joint-506.md` (#506, milestone 2, O7): PASS with repairs R-J1--R-J4

Status: **audit review.** Session 50, 2026-12-17, branch
`research/506-s50-o7jointaudit-20261217`, based on
`origin/research/506-s50-o7joint-20261217` (tip `55d941ce`) with
`origin/optimal-noisy` merged in. It audits the note
[x10-o7-joint-506.md](x10-o7-joint-506.md) and its finite verifier
`verify_506_x10_o7_joint.py`, re-derives every claim independently, and
repairs the statements that are wrong in the note and the verifier
(listed in Section 8; applied inline with dated repair notes).

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`). Nothing
here changes the goal, claims milestone completion or claims a general
lower bound.

Independent audit verifier:
[verify_506_x10_o7_joint_audit.py](verify_506_x10_o7_joint_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; no code shared with the packet verifier or
any other 506 verifier; `OK (18557 exact checks)` in about 100 s; peak RSS
20.3 MB).

## 0. Verdicts

| # | Claim | Verdict |
|---|---|---|
| 1 | Theorem J1 (exact support, ternary parametrisation) | **PASS** |
| 2 | Theorem J2(b) and Corollary J3 | **PASS** |
| 3 | Exact finite results `L = 4..8` and the `n = 1` box table | **PASS with repairs** (R-J1) |
| 4 | Lemma J5 and the merged-note correction | **PASS with repairs** (R-J3) |
| 5 | Product-comparison conclusion, `(H-cov)`, failed approaches | **PASS with repairs** (R-J2) |
| 6 | Scope, labels and consistency with merged notes | **PASS** |
| 7 | The packet verifier | **PASS with repairs** (R-J1) |

AUDIT-STATUS: <<item 1 **PASS** (the `3^L` support and the injective ternary parametrisation are re-derived by hand and checked for every `t` at `L = 2..7`); item 2 **PASS** (every constant and the `L` threshold of Theorem J2(b) and Corollary J3 are rechecked; the collision bound is checked exactly at `L = 13..60` for both truths); item 3 **PASS with repairs** (all finite values are reproduced with my own exact code, including rigorous `H^2` lower brackets at `L = 4..8` and the exact box sups; R-J1: the packet's `H^2` bracket had the wrong direction - `sqrt_lower` gives an upper bracket of `H^2` - and block [E] covered only `L = 4..6`; the verifier is repaired, 10939 checks); item 4 **PASS with repairs** (Lemma J5 is correct; R-J3: the wrong form also occurs at lemmaw-llt-506.md lines 89 and 324, in its review line 85 and in lemmaw-saddle-506.md line 377, not only at Lemma 4.1 line 310; the LLT note is repaired on this branch and LLT-2's criterion is unaffected); item 5 **PASS with repairs** (R-J2: "not close to any product law" is narrowed to the product of the marginals; `(H-cov)` in general is correctly reported as not reached; the FKG/negative-association and Hellinger/TV failed approaches are correctly stated); item 6 **PASS** (O7 stays OPEN, E27 keeps its label, `(6.1*)` is undecided, no claim removed by the saddle audit is reintroduced); item 7 **PASS with repairs** (the repaired verifier reruns `OK (10939 exact checks)`, block counts recorded, 11 of 12 mutations killed, the survivor a slack-bound mutation; block [G] alone is 9806 of the checks)>>

## 1. Item 1 - the exact support (Theorem J1)

**Statement checked.** For every `L >= 2` and both truths, the count
vector `(k(Y,w))_{w in T(g_L)}` takes exactly `3^L` values, parametrised
injectively by `t in {1,0,-1}^L` through
`(D, D+t_a, D+t_0+t_{L-1})`.

**Re-derivation (from scratch).** Write `t_i = 1` if `Y_i = A`, `-1` if
`Y_i = C`, `0` otherwise, and `D = #{i : Y_i != A}`.
- For `w_a = A^a C A^{L-1-a}`:
  `k(Y,w_a) = (D - [Y_a != A]) + [Y_a != C]`. The three cases give
  `Y_a = A`: `0 + 1 = 1 = t_a`; `Y_a = C`: `1 + 0 = -1 = t_a`; else
  `1 + 1 = 0 = t_a`; hence `k = D + t_a`.
- For `w' = C A^{L-2} C`:
  `k = D - [Y_0 != A] - [Y_{L-1} != A] + [Y_0 != C] + [Y_{L-1} != C]
   = D + t_0 + t_{L-1}`.
- Injectivity: the first coordinate is `D` and coordinates `2..L+1` are
  `D + t_a`, so `t` is recovered. Surjectivity: `Y` with
  `(A,C,G)` for `(1,-1,0)` realises every `t`.
- The windows are distinct (different letter counts, or the position of
  the `C`), so `|T(g_L)| = L+2`; and every read has positive probability
  under the substitution channel, so the image is the full support.

**Independent check.** Block [2] of the audit verifier checks the formula
and the reconstruction for every `t` at `L = 2..7` (3276 instances), that
the image has `3^L` elements, and block [1] checks `|T(g_L)| = L+2` and
the explicit window shape at `L = 2..10`. Block [3] checks that the
support of the exact law is the ternary image at `L = 4` for both truths.

**Remark.** The note restricts the same statement for `(F_w)` to
`K_L = 0` (i.e. `L <= 24`): for `L >= 25` the map `k -> F` collapses
`k <= K_L` to one atom and the support of the `F` vector is smaller.
The restriction is correct and no stronger claim is made.

## 2. Item 2 - Theorem J2(b) and Corollary J3

**Collision bound (Lemma 3.1).** For a start window `v` the mismatch
indicators at `A^L` are independent Bernoullis with `r_i = 1/20` at `A`
positions and `59/60` elsewhere (checked: `P[Y_i != A | v_i = C] =
1 - 1/60`). The Fourier inversion
`sum_k P_D(k)^2 = (1/2pi) int prod_i |1-r_i+r_i e^{it}|^2 dt` with
`|1-r+re^{it}|^2 = 1 - 2r(1-r)(1-cos t)` is correct, and
`sum_i r_i(1-r_i) >= (L-2)(19/400) >= L/25` for `L >= 13` (at `L = 13`:
`209/400 >= 13/25`). The Gaussian integral evaluates to
`5 sqrt(pi)/(4 sqrt L) <= 5/(2 sqrt L)` using `sqrt(pi) <= 2`. The
60 instances `L = 13..60` (both truths) satisfy the bound exactly.

**Band and product bound.** For every read
`k(Y,w') - k(Y,w) = t_0 + t_{L-1} in [-2,2]` (checked for every `t` at
`L = 2..8`, 9840 instances). In the product law the two coordinates are
independent copies of `D` and of `D+s`, so
`Q_x(band) <= Pr[|D-D'| <= 4] <= 9 sum P_D^2 <= 45/(2 sqrt L)`, using
Cauchy-Schwarz on the shift. `45/(2 sqrt L) <= 9/100` iff `sqrt L >= 250`
(`L >= 62500`), so the stated `L >= 10^5` is sufficient; the verifier's
weaker exact form `23/sqrt(L) <= 9/100` at `L = 10^5` is
`2300^2 <= 81*10^5` (checked).

**Conclusion.** `TV >= 1 - Q_x(supp P_x) >= 91/100` and, with
Cauchy-Schwarz for the affinity,
`H^2 >= 2 - 2 sqrt(Q_x(supp P_x)) >= 2 - 2*(3/10) = 7/5`. The step from
the two coordinates to the full vector is pushforward monotonicity in the
correct direction (coarse distance is a lower bound). One wording detail:
the computation is done with the marginals of the *counts*, while `Q_x`
is the product of the `F`-marginals; since `F` is a function of `k`
coordinatewise, the product of the `F`-marginals is the pushforward of the
product of the `k`-marginals, so the bound transfers. This is correct as
written, only terse.

**Corollary J3.** With `H_n^2 = 2-2(1-H^2/2)^n` and `TV >= H^2/2`,
`TV_n >= 1-(1-H^2/2)^n`, giving `1-(1/5)^n` at `H^2 >= 8/5` and
`1-(3/10)^n` at `H^2 >= 7/5`. The arithmetic `(3/10)^{128L^5} <=
10^{-100}` from `3^{200} <= 10^{100}` and `128 L^5 >= 200` (`L >= 4`) is
exact, and `(1/5)^n <= 10^{-100}` for `n >= 144` is checked
(`5^{144} > 10^{100}`).

## 3. Item 3 - the exact finite results (R-J1)

Every value was recomputed with independent code (integer-weight
convolution over the circular starts, exact `Fraction`s, `isqrt`
brackets) and agrees with the note:

| `L` | `TV` (truth `g`) | `q_in` | `H^2` bracket | max positive `corr^2` | max negative `corr^2` |
|---|---|---|---|---|---|
| 4 | 0.95244... | 0.047560... | [1.6309356983, 1.6309356984] | 0.75234 | 0.73989 |
| 5 | 0.98481... | 0.015187... | [1.7983096171, 1.7983096172] | 0.76769 | 0.67265 |
| 6 | 0.99370... | 0.006299... | [1.8826547910, 1.8826547911] | 0.77367 | 0.59983 |
| 7 | 0.99659... | 0.003408... | [1.9252012666, 1.9252012667] | 0.77490 | 0.52735 |
| 8 | 0.99801... | 0.001982... | [1.9488071563, 1.9488071564] | 0.77341 | 0.45881 |

`TV >= 19/20`, `q_in <= 1/20`, the domination of the product atom on the
joint support and `TV = 1 - q_in` hold at every `L = 4..8`; the
correlations give a pair `>= 4/5` and a pair `<= -2/3` (the signed
correlations are at least `0.86` in modulus and `-0.86`, `-0.82`,
`-0.77`, `-0.73`, `-0.68`). For truth `S` at `L = 4, 5` the same three
claims hold (`TV = 0.9607...`, `0.9833...`;
`H^2 >= 1.6719...`, `1.8046...`). The `n = 1` box table at `L = 4`
reproduces exactly over all `5^6` threshold vectors: joint sup
`931/12500`, product sup `3635989777/33750000000`, the product exceeding
the joint by more than `1/50`, no box beating the best single coordinate,
and at the joint optimum the product gap equal to the joint gap.

**R-J1 (repair).** The note said `H^2_low` is "a rigorous rational lower
bracket of `H^2`", but the packet's `hellinger2_lower` summed
`sqrt_lower(p q)`: since `aff_lower <= aff`, it returned
`2 - 2 aff_lower >= H^2`, an *upper* bracket. The check `h2 >= 8/5` was
therefore necessary only, not a proof of `H^2 >= 8/5`; and block [E]
looped over `L = 4..6` while the table claims `H^2 >= 8/5` at `L = 4..8`.
This audit verifier uses `sqrt_upper` (a genuine lower bracket) and
covers `L = 4..8`; the packet verifier is repaired the same way and [E]
now reuses the laws already computed in [D] and covers `L = 4..8`
(`OK (10939 exact checks)`). All values are unchanged - the claims were
true, the certification was not.

## 4. Item 4 - the Hellinger product identity (Lemma J5, R-J3)

**The identity.** With `H^2 = 2 - 2 aff`, multiplicativity of the affinity
gives `H_n^2 = 2 - 2 aff^n = 2 - 2(1-H^2/2)^n`, not `1-(1-H^2)^n` (the
latter is the identity for `H^2 = 1-aff`). The two-atom witness
`P = (1/2,1/2)`, `Q = (1,0)`: `H_2^2 = 1` exactly (affinity `1/2`),
while `1-(1-H^2)^2 = 0.8284...`; the difference exceeds `1/10` and is
checked with exact brackets. The Lean library uses the standard
normalisation (`hellinger` is the affinity and
`hellinger_sq_identity` states `sum (sqrt p - sqrt q)^2 = 2 - 2 hellinger`),
so no Lean statement is affected.

**Where the wrong form occurs (exact locations).**
- [lemmaw-llt-506.md](lemmaw-llt-506.md) line 89 (Theorem LLT-2
  statement), line 310 (Lemma 4.1) and line 324 (the proof of LLT-2).
- [lemmaw-llt-506-review.md](lemmaw-llt-506-review.md) line 85 (the audit
  of LLT-2).
- [lemmaw-saddle-506.md](lemmaw-saddle-506.md) line 377 ("hence
  `H_n^2 = 1-(1-h^2)^n -> 1`").

**Effects.**
- LLT-2 is unaffected: its proof only uses `TV <= H_n` (true for the
  correct `H_n`) and `H_n^2 <= n H^2`, which Bernoulli gives for the
  correct formula as well. The criterion `n H^2 < 9/16 => (6.1) false`
  and the sharpness remark `H_n <= sqrt(n H^2)` stand.
- The saddle note's displayed limit is wrong: with the correct formula
  `H_n^2 -> 2`, not `1`. Its conclusion `TV_n -> 1` is unaffected: the
  same bullet proves it from the affinity product
  (`1 - TV_n <= prod (1-H_i^2/2) <= exp(-n h^2/2) -> 0`, R-SAD-7), which
  does not use the displayed limit. The R-SAD-7 phrase "`H_n -> 1` forces
  `TV_n -> 1`" is likewise misworded (the implication is not via
  `TV <= H`), with the same conclusion.
- The LLT review's verdict is unaffected.

**Repair.** The LLT note is repaired on this branch: lines 89, 310 and
324 now state the correct identity, and its Section 10 records **R-J5**
(2026-12-17). The saddle note and the LLT review are left as merged
records and listed here.

## 5. Item 5 - the product comparison, `(H-cov)`, failed approaches (R-J2)

**What is proved and what is claimed.** Theorem J2 bounds the distance
between `P_x` and `Q_x = tensor_w P_{x,w}`. The prose said the joint law
"is not close to any product law" and that "no product law can track the
lower orthants". This is more than what is proved, and it is false
literally: a point mass is a product law, and at `L = 4` under `g` the
point mass at the most likely atom is at exact TV
`671431/1440000 = 0.46627...` from the joint law, far below `91/100`.
The same holds at `L = 5..8` (`TV = 0.54...` to `0.69...`). The proved
obstruction is exactly the one for the product of the marginals, which is
the law the box functional would use. R-J2 narrows the two sentences;
the methodological conclusion (this product comparison cannot settle
`(6.1*)`) stands for `Q_x`.

**(H-cov).** The note says `(H-cov)` in general was not reached and
remains open. Correct: (H-cov) is the normalised
`lambda_min(M_g/eta_L^2) >= 1/(24L)` of [lemmaw-multi-506.md](lemmaw-multi-506.md)
Section 0 (M4), verified finite only, and
[lemmaw-llt-506.md](lemmaw-llt-506.md) LLT-4 leaves it open. Nothing in the
target claims it.

**Failed approaches.** The FKG/negative-association sentence is correct
as a pairwise statement: the exact correlations are mixed in sign, so
the vector is neither positively nor negatively associated in the
pairwise sense (neither property allows both signs). The Hellinger/TV
certificate is correctly recorded as already closed by Corollary S4 of
the saddle note; the corrected identity makes `H_n^2` larger, so the
closure only gets stronger. No failed approach is overstated as an
impossibility proof.

## 6. Item 6 - scope and labels

- `(6.1*)` is stated as undecided (neither `sup_ell Gap >= 1/2` nor
  `< 1/2` proved); O7 stays **OPEN** and E27 keeps its label in the note
  and in the gap map. No leaf is upgraded and no milestone completion is
  claimed.
- No claim removed by the saddle audit is reintroduced: the note does not
  use `Gap >= 3/4 => (6.1)` (R-SAD-6) and names the `(7/8,1/8)` witness as
  the sufficient condition; it does not use the Gaussian comparison
  (R-SAD-7) and it labels M5-type finite tables as verified finite.
- No merged theorem is contradicted beyond item 4. In particular
  LLT-1--LLT-4 are used as audited (the `(6.1*)` reformulation is
  R-SAD-6's repaired form), and `TV <= H`, `H^2/2 <= TV` are the repaired
  LLT-2 forms.

## 7. Item 7 - the packet verifier

`python3 docs/research/verify_506_x10_o7_joint.py` reruns `OK (10937
exact checks)` in about 40 s before the repairs and `OK (10939 exact
checks)` after R-J1.

**Block counts** (instrumented copy, before the repairs):
[A] 15, [B] 1056, [C] 10, [D] 15, [E] 3, [F] 5, [G] 9806, [H] 12,
[I] 10, [J] 5 (sum 10937). Block [G] (the band, a one-line inequality per
ternary `t`) is 90% of the count; the substantive blocks are
[B] (support), [C] (two methods for the exact law), [D]/[E] (product
comparison) and [J] (box table). [E] had only 3 checks and, before
R-J1, the wrong direction.

**Mutations** (copies outside the repository, one-line changes):

| mutation | result |
|---|---|
| [A] `|T| = L+2 -> L+3` | killed |
| [B] `3^L -> 3^L+1` distinct vectors | killed |
| [C] match probability `19/20 -> 18/20` | killed |
| [D] `TV >= 19/20 -> 24/25` | killed |
| [D] `q_in <= 1/20 -> 1/50` | killed |
| [E] `H^2 >= 8/5 -> 9/5` | killed |
| [F] two-fold witness `== 1 -> == 2` | killed |
| [G] band `<= 2 -> <= 1` | killed |
| [H] `2300^2 <= 81*10^5 -> 81*10^4` | killed |
| [I] correlation `>= 16/25 -> 76/100` | killed |
| [I] correlation `>= 16/25 -> 3/4` | **survived** (slack: observed `0.7523`) |
| [J] joint sup `931/12500 -> 931/12501` | killed |

Eleven of twelve mutations are killed; the survivor is a slack-bound
threshold, expected for a lower-bound check with margin. The verifier is
substantive and not vacuous overall.

## 8. Repairs applied

- **R-J1** (Theorem J2(a) table, Section 7 [E]; packet verifier): fixed
  the Hellinger bracket direction (`sqrt_lower -> sqrt_upper`, a genuine
  lower bracket) and extended [E] from `L = 4..6` to `L = 4..8` by
  reusing the laws of [D]; the count is 10939 and the note/gap-map counts
  are updated.
- **R-J2** (Section 0, Section 4): "any product law" / "no product law"
  narrowed to the product of the marginals.
- **R-J3** (Lemma J5, Section 5): the exact locations of the wrong form
  are recorded (LLT note lines 89, 310, 324; LLT review line 85; saddle
  note line 377), with the effects.
- **R-J5** (in [lemmaw-llt-506.md](lemmaw-llt-506.md), Section 10): the
  merged LLT note is corrected at lines 89, 310 and 324.
- **R-J4** (Status): the target note records this audit.

No O7 status, label or imported theorem changed. Lemma W and O7 stay
**OPEN**; E27 keeps its label.

## 9. Ledger

**Question.** Is the note `x10-o7-joint-506.md` (exact support, product-law
obstruction at the two-run pair, corrected Hellinger product identity)
correct, in scope and adequately verified?

**Result.** Yes, with four repairs. Items 1 and 2 PASS (the support theorem
and the `TV >= 91/100`, `H^2 >= 7/5` product obstruction re-derived), item 6
PASS; items 3, 4, 5 and 7 PASS with repairs: the Hellinger bracket in the
packet verifier had the wrong direction and covered only `L = 4..6`
(R-J1), "any product law" is narrowed to the product of the marginals
(R-J2), and the merged-note formula repair is completed with the exact
locations (R-J3, applied as R-J5 in the LLT note). Every finite value of
the note reproduces exactly. The mathematical content is correct; the
repairs change no conclusion.

**Epistemic class.** Independent audit (third-party recomputation, exact
where exact); verdicts proved-by-recomputation or proof-read for the
mathematical items.

**Assumptions.** Scope lock; exactly `epsilon = 1/20`; the two-run pair
`S_L = A^{L+5}C`, `g_L = A^{L+12}CA^{L-2}C`; `B_L = 2L+12` and `n_L` of
the audited (JNEAR); the audited imports (JLLT), (JSAD), (JMULTI),
(JNEAR) at their scopes.

**Evidence.** The audit verifier (18557 exact checks, blocks [1]--[10]);
the mutation table and block counts of Section 7; the per-item
re-derivations of Sections 1--5.

**Failed approaches.** None of the audit's own attempts failed except two
bugs in the audit verifier itself (a lexicographic window order and a
`k = 0` convolution term), both fixed before the final run; they are not
claims about the target.

**Recommended next packet.** The joint-law lower-orthant
anti-concentration bound or an explicit `(7/8,1/8)` box for `(6.1*)` at
the two-run pair (unchanged from the target), and `(H-cov)` in general via
the middle-block formula.

**Branch and commit.** `research/506-s50-o7jointaudit-20261217`, based on
`origin/research/506-s50-o7joint-20261217` with `origin/optimal-noisy`
merged; this review, the independent verifier, the repairs and the
gap-map AUDIT-STATUS are committed there (signed; see branch history).

Overall for merge into `optimal-noisy`: **PASS with repairs**

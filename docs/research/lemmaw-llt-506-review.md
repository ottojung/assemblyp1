# Independent audit of `lemmaw-llt-506.md` (#506, milestone 2, O7): PASS with repairs R-LLT-1--R-LLT-7

Status: **audit review.** Session 50, 2026-12-16, branch
`research/506-s50-o7lltaudit-20261216`, based on
`origin/research/506-s50-o7llt-20261216` (tip `0134edb1`) with
`origin/optimal-noisy` merged in. It audits the note
[lemmaw-llt-506.md](lemmaw-llt-506.md) and its finite verifier
`verify_506_lemmaw_llt.py`, independently re-derives every finite claim
with new code, and repairs the statements that are wrong in the note.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2: exactly `epsilon = 1/20`; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`). Nothing here changes the goal,
claims milestone completion or claims a general lower bound.

Independent audit verifier:
[`verify_506_lemmaw_llt_audit.py`](verify_506_lemmaw_llt_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; no code shared with the packet verifier
or any other 506 verifier).

## 0. Verdicts

| # | Claim | Verdict |
|---|---|---|
| 1 | LLT-1 box normal form | **PASS with repairs** (R-LLT-1) |
| 2 | LLT-2 Hellinger criterion `n H^2 < 9/16` | **PASS with repairs** (R-LLT-2) |
| 3 | LLT-3 per-read law and (SD) collapse | **PASS with repairs** (R-LLT-3) |
| 4 | LLT-4 (H-cov) middle-block formula and finite range | **PASS with repairs** (R-LLT-4) |
| 5 | Exact Hellinger brackets `L = 4..24`, too weak at `n = n_L` | **PASS with repairs** (R-LLT-5) |
| 6 | Float `H^2` to `L = 10^4` | **PASS with repairs** (R-LLT-6, evidence only) |
| 7 | Imports at audited scopes | **PASS** |
| 8 | Failed approaches and scope | **PASS** |
| 9 | The packet verifier (955 checks) | **PASS with repairs** (R-LLT-7) |

AUDIT-STATUS: <<item 1 **PASS with repairs** (both directions of LLT-1 are correct and the `1/8` slack is spent exactly in the two far-event terms; R-LLT-1: `L_D(C0)` is not defined in lemmaw-near, part (ii) has a confused sentence, and `max A = eta_L` is only `A <= eta_L`); item 2 **PASS with repairs** (the criterion is correct: box gives TV >= 3/4, TV <= H_n, H_n^2 <= n H^2, and 9/16 = (3/4)^2; R-LLT-2: Lemma 4.2's `H^2 <= TV` is false - exact two-atom witness H^2 = 2-sqrt2 > TV = 1/2 - the correct left half is H^2 <= 2TV, and only TV <= H is used); item 3 **PASS with repairs** (the profile formula, mean identity, alternating sum and (SD) are correct, (SD) verified exactly for L = 2..40 and symbolically for all L; R-LLT-3: the atom formula is `F_w/eta_L = (-1)^k 59^(K+1-k)`, not `(-1)^k 59^-k`, the displayed `law_x(F_w) = sum p_x(d) P_d` is the law of k, the `wait` aside and the self-contradictory `d`-profile sentence are cleaned); item 4 **PASS with repairs** (LDL^T pivots >= 1/40 at L = 4..10 and `d-c >= 1/(24L)` at L = 4..16 reproduce independently; R-LLT-4: the distance-profile sentence is false (vectors differ), the constancy of d and c is verified finite only (all pairs L = 4..10, sampled L = 11..16) since the `(d1,d2)` argument is insufficient, `d-c >= thr` is necessary but not sufficient for (H-cov), and the values 0.0324/0.0257 are not this verifier's units); item 5 **PASS with repairs** (all displayed brackets reproduce to 7 digits, `L^2 hi <= 6/5`, and the too-weak arithmetic is correct; R-LLT-5: the table is the conditional far law, not the law of F_w, and 6145 L^3 should be 6145.2 L^3 = 30726/5 L^3 with n = 5121 max(C0,1) L^5); item 6 **PASS with repairs** (labelled evidence only and used in no proof; R-LLT-6: the L = 100 value 1.4e-7 is contradicted by the exact bracket [1.864029e-07, 7.462771e-07], the L = 1000 value 2.2e-11 is consistent with [2.241029e-11, 8.964234e-11], and L = 10^4 could not be reproduced in the audit's memory limit); item 7 **PASS** (DF0, u = 3, n_L, B_L, m' <= 2L+12 (R-CH-7) and R-AUD3/R-AUD4 are used at their audited scopes); item 8 **PASS** (O7 stays OPEN, E27 unchanged, no general lower bound, no milestone claim); item 9 **PASS with repairs** (955 checks rerun OK; R-LLT-7: the [B] profile check is a regrouping tautology, the [E] loop is a guarded tautology and the [F] `p_g >= 1/m'` instance is `1/h >= 1/h`; independent audit verifier 5621 exact checks, no shared code)>>

No item is a FAIL. Lemma W and O7 stay **OPEN**; E27 keeps its label.

## 1. Item 1 - LLT-1, the box normal form

**Statement checked.** At `n = n_L`, `B_L = 2L+12`, `L >= L_D(C0)` and a
candidate `m' = |g| <= 2L+12`: (i) a box (6.1) gives a lower conjunction with
`(3/4, 1/4)`; (ii) a lower conjunction with `(7/8, 1/8)` gives a box.

**Proof checked line by line.** Lemma 2.2 (completeness forces
`tau_w >= p_g(w) - eps_L`): on `Z_w`, `|Pdec(w)| <= eps_L`; if
`tau_w < p_g(w) - eps_L` then `|Pdec(w) - p_g(w)| >= p_g(w) - eps_L > tau_w`,
so the coordinate rejects and `Pr_g[accept] <= Pr_g[Z_w^c] <= 1/16 < 7/8`.
The inequality direction is correct. Lemma 2.3 (`U_w >= eta_L`):
`U_w >= 2p_g(w) - eps_L >= 2/m' - eps_L >= eta_L` using
`p_g(w) >= 1/m'` and `eps_L + eta_L <= 2/(2L+12) <= 2/m'`. Correct.
In (i), on `Z` the upper side is inert (`|A| <= eta_L <= U_w`), so
`box cap Z = {A >= ell} cap Z` and
`Pr_g[A >= ell] >= Pr_g[box] - Pr_g[Z^c] >= 7/8 - 1/8 = 3/4`,
`Pr_S[A >= ell] <= Pr_S[box] + Pr_S[Z^c] <= 1/8 + 1/8 = 1/4`.
In (ii), `tau_w = p_g(w) - ell_w >= 0` and
`p_g + tau_w = 2p_g - ell_w >= p_g >= eta_L >= A` give `box = {A >= ell}`.

**Where the 1/8 slack is spent.** Exactly twice: in (i) the `g` side loses
`Pr_g[Z^c]` (`7/8 -> 3/4`) and the `S` side gains `Pr_S[Z^c]`
(`1/8 -> 1/4`). So the two directions are not an equivalence at equal
constants; the note says so ("up to the explicit `1/8` far-event slack").

**Repairs (R-LLT-1).** (a) `L_D(C0)` does not occur in
[lemmaw-near-506.md](lemmaw-near-506.md); the value used by the earlier
audit is `L_D(C0) = 163872*5040*1250^7 max(C0,1)` (the sufficient (T-D)
threshold, `8*20484 = 163872` exact). The note now defines it. (b) Part (ii)
says "raising a coordinate above `eta_L` only decreases both probabilities":
under the hypothesis `Pr_g[A >= ell] >= 7/8 > 0` one must already have
`ell_w <= eta_L` (otherwise the event is empty, since `A <= eta_L`
pointwise); the sentence is replaced by that argument. (c) "above
`max A = eta_L`" is narrowed to "above `A`": `A <= eta_L` always, but
`max A = eta_L` is not exact when `K_L+1` is odd (e.g. `L = 100`), where the
largest atom is `eta_L/59`.

## 2. Item 2 - LLT-2, the Hellinger criterion

**Proof checked.** A box `I` is an event of the sigma-field of `A` with
`Pr_g[I] - Pr_S[I] >= 3/4`, hence `TV(law_g(A), law_S(A)) >= 3/4`. Hellinger
is multiplicative over the `n` iid reads (`H_n^2 = 1-(1-H^2)^n`), and
`TV <= H` for any two laws, so `TV <= H_n`. Bernoulli gives
`H_n^2 <= n H^2`; with `n H^2 < 9/16 = (3/4)^2` we get `H_n < 3/4`,
contradiction. The `n` is the read count, the product structure is the iid
product of the per-read law of `(F_w)`, and `9/16` is exactly `(3/4)^2`.
Correct.

**Repair (R-LLT-2).** Lemma 4.2 states `H^2 <= TV <= H`; the left half is
false. Exact witness `P = (1/2,1/2)`, `Q = (1,0)`: `H^2 = 2 - sqrt 2` and
`TV = 1/2`, and `2 - sqrt 2 > 1/2` because `sqrt 2 < 3/2` (`2 < 9/4`). The
correct left half is `H^2 <= 2 TV` (`(sqrt p - sqrt q)^2 <= |p - q|`). Only
`TV <= H` is used in the proof of LLT-2, so the theorem is unaffected; the
lemma is corrected.

## 3. Item 3 - LLT-3, the exact per-read law and (SD)

**Checked.** Lemma 3.1: given the start window `v`, the mismatch count is
`Bin(L-d,1/20) + Bin(d,59/60)`, generating function
`(19+z)^{L-d}(1+59z)^d/(20^{L-d}60^d)`. Lemma 3.3:
`E_x[T_w] = prod_i (KM)_{v_i,w_i} = 1[v = w]` averaged, i.e. `p_x(w)`, and
`phi_x(w) = E_x[F_w] = p_x(w) - E_x[T_w 1[k <= K_L]]`. Lemma 3.4:
`E[(-1/59)^k] = (56/59)^{L-d} 0^d`. (SD): with `P_d = P_0 R^d`,
`R = (1+59z)/(3(19+z))` and `1-R = 56(1-z)/(3(19+z))`,
`P_0 - 2P_1 + P_2 = P_0(1-R)^2 = 20^{-L}(56^2/9)(19+z)^{L-2}(1-z)^2`.

**Finite check of (SD).** The audit verifier checks the integer polynomial
identity for `L = 2..40` (all 39 instances) with its own binomial
convolution, and additionally checks the symbolic identity
`(3(19+z) - (1+59z))^2 = 56^2(1-z)^2`, which proves it for every `L` (the
note's claim "proved for all `L` by the identity itself" is correct).

**Repairs (R-LLT-3).** (a) Lemma 3.2's formula
`F_w/eta_L = (-1)^k 59^{-k}` is wrong: from the note's own definitions
`F_w/eta_L = (-1)^k 59^{K_L+1-k}` on `{k > K_L}`; the two agree only up to
the common factor `59^{K_L+1}` (harmless for the conditional laws and for
the covariance after the explicit rescaling, which the packet verifier does
apply in block [D]). The note's proof even contains a "wait" aside. Now
stated correctly. (b) `law_x(F_w) = sum_d p_x(d) P_d` is the law of `k`;
`F_w` is its pushforward under `k -> eta_L (-1)^k 59^{K+1-k} 1[k > K]`.
(c) The "Consequence (collected, exact)" paragraph contradicts itself on
the `d`-profile; the correct profile difference at `w = A^L` is `+u_L` at
`d = 0`, `-2u_L` at `d = 1`, `+u_L` at `d = 2` (checked exactly for
`L = 4..24`).

## 4. Item 4 - LLT-4, (H-cov)

**Proof checked.** The middle windows are `A^a C A^{L-1-a}`, `1 <= a <= L-2`
(`L-2` of them); they are pairwise at distance 2. The eigenvalue part is
proved: `(d-c)I + cJ` has eigenvalues `d-c` (`L-3` times, on `e_i-e_{i+1}`)
and `d+(L-3)c` (on the all-ones vector). The **constancy** of `d` and `c`
is not proved by the note's argument: it claims that the joint law of
`(k(Y,w), k(Y,w'))` given the start window `v` depends on `v` only through
`(d(v,w), d(v,w'))`, but at the two positions with `w_i != w'_i` the joint
cell depends on the counts of `v_i = w_i`, `v_i = w'_i` and the remaining
case, which `(d1,d2)` does not determine. Rotation invariance only shows
that the covariance depends on the cyclic separation of the two windows,
not that it is independent of it. The constancy is therefore verified
finite: all pairs at `L = 4..10` and sampled pairs at `L = 11..16` give
one diagonal value and one off-diagonal value (audit verifier block [D]).

**Repairs (R-LLT-4).** (a) The constancy of `d` and `c` is relabelled
verified finite, and the sentence "all middle windows have the same distance
profile to every window of `T(g)`" is corrected: it is false as a vector
statement (at `L = 4` the row of `ACAA` and the row of `AACA` over `T`
differ, e.g. `d(ACAA,AACA) = 2` but `d(AACA,AACA) = 0`). (b) "`lambda_min <= d-c`
and (H-cov) on the middle block is `d-c >= 1/(24L)`" is narrowed: since
`lambda_min(M) <= lambda_min(block)`, the block inequality is a necessary
condition for (H-cov), not equivalent to it; (H-cov) itself is the LDL^T
check. (c) The values `0.0324` at `L = 4` and `0.0257` at `L = 15` are not
the values of this packet's verifier: independently, `d-c` is `0.036699`
at `L = 4`, `0.037145` at `L = 5` and `0.027659` at `L = 16` (not monotone
at the start), and the minimum full pivot is `0.031965` at `L = 4`.

**Finite verification reproduced.** Exact `LDL^T` pivots of
`M_g/eta_L^2 - I/(24L)` are all `>= 1/40` at `L = 4..10`
(minima `0.031965, 0.035713, 0.036753, 0.036570, 0.035759, 0.034611,
0.033286`), and `d - c >= 1/(24L)` at `L = 4..16` (from `0.036699` down to
`0.027659` against `1/(24L)` from `0.010417` down to `0.002604`). The
packet checks the pivots only against `1/100`; the note's `1/40` holds.

## 5. Item 5 - the exact Hellinger brackets

**Reproduced.** All eleven displayed rows (`L = 4,6,...,24`) match the
audit's exact rational brackets to the displayed seven digits, the bracket
order and monotonicity hold, `L^2 hi <= 6/5` holds at every `L = 4..24`,
and the displayed far-mass differences (`-0.0393089` at `L = 4`,
`-0.0046972` at `L = 24`) match.

**Too weak at `n = n_L`.** `5121 * 6/5 = 30726/5 = 6145.2`, so at
`n = 5121 L^5` the bracket gives `n H^2 <= 6145.2 L^3`, and
`6145.2 L^3 > 9/16` already at `L = 1`. The conclusion is correct (the
note writes `6145`, a truncation).

**Repairs (R-LLT-5).** (a) The table is the law of `k` conditioned on the
far event `k > K_L` and renormalised, not the law of `F_w`: the exact
bracket of the actual law of `F_w` is `[0.008124, 0.036694]` at `L = 4` and
`[0.000972, 0.003959]` at `L = 10` - all still `<= (6/5)/L^2`, so the
conclusion is unchanged, but the heading must say "conditional far law".
(b) `6145 L^3` is replaced by `6145.2 L^3 = 30726/5 L^3`, with
`n = 5121 max(C0,1) L^5`.

## 6. Item 6 - the float evidence

The values are labelled **evidence only** in the note, are not part of the
verifier, and are used in no proof; the ledger keeps them in the
"evidence only (float)" class. Spot check by an independent exact-coefficient
computation (`Decimal`, 60 digits, exact integer profile coefficients from
the log-derivative recurrence) and by exact rational brackets:

- `L = 100`: the note says `1.4e-7`; the exact bracket is
  `[1.864029e-07, 7.462771e-07]`, so `1.4e-7` is provably impossible. The
  independent value is `1.86e-7` (conditional) / `1.63e-7` (actual law).
- `L = 1000`: the note says `2.2e-11`; the exact bracket is
  `[2.241029e-11, 8.964234e-11]`, so `2.2e-11` is the two-digit rounding of
  the lower end and is consistent.
- `L = 10^4`: not reproduced (the exact-coefficient computation exceeded
  the audit's memory limit); recorded as unreproduced, evidence only.

**Repair (R-LLT-6).** The `L = 100` entry is corrected (or marked
unreproduced) with a pointer to the exact bracket; the sentence "No
asymptotic rate is claimed" is correct and stays.

## 7. Item 7 - imports at audited scopes

- DF0 is class DF of [lemmaw-near-506.md](lemmaw-near-506.md) Section 1.1
  (read-independent thresholds, candidate-only `T(g)`, `u = 3`,
  `B_L = 2L+12`, `n_L >= C0 N*(B_L,L,1/8)`); the note uses exactly these.
- `u = 3`, `B_L = 2L+12`, `n_L = ceil(4C0 B_L^4(B_L+3))`: `B_L <= 4L`,
  `B_L + 3 <= 5L`, `n_L >= C0 * 4B^4(B+3)` from (J5) `N* <= 4B^4(B+u)`,
  and `n_L <= 5121 max(C0,1) L^5` for `L >= 10` (all rechecked exactly).
- The witness `m' = |g| <= 2L+12` is the fixed in-class two-run candidate
  scope of R-CH-7; `|g| = 2L+12 = B_L` and `|S| = L+6 <= B_L`.
- R-AUD3 is used exactly as narrowed: the `29/32`-vs-`0` two-atom example
  shows that `n Delta^2/Var < 1` alone never rules out a threshold test;
  the note says so in §4 remark (iii) and in the failed approaches, and
  does not use the mean-variance route as a positive result.
- R-AUD4 is used as the normalised `(H-cov) lambda_min(M_g/eta_L^2) >=
  1/(24L)`.

No import is used outside its audited scope.

## 8. Item 8 - failed approaches and scope

The four failed approaches (TV bound from the exact per-read law;
Bernoulli-exponent LLT; pure mean-variance; single-window variance for
(H-cov)) are consistent with what the audit found: the exact brackets do
decay only polynomially on the computed range, the mean-variance route is
excluded at the scale by R-AUD3, and the middle block is nearly singular in
the relevant direction. O7 is stated **OPEN**, E27 keeps its label, no other
leaf is upgraded, and no general lower bound is claimed - checked in the
gap-map entry and in the note.

## 9. Item 9 - the packet verifier

`python3 docs/research/verify_506_lemmaw_llt.py` reruns in about 13 s and
prints `OK (955 exact checks)`. The checks are mostly substantive
([A] channel inverse, `eta` algebra, (SD) at `L = 2..40`; [B] mean identity
and alternating sums; [C] exact rational brackets; [D] exact joint DP,
pivots and middle block; [F] the exponential arithmetic).

**Repair (R-LLT-7).** Three spots do not test their claim:
- [B] "profile formula": both sides are sums of `mismatch_law(d)` over the
  same multiset of distances, so the check is a regrouping tautology; it
  cannot fail. (The audit verifier replaces it by complete enumeration of
  every read at `L = 2..5`, which does test the read law.)
- [E]: `if n*x <= 1/4: check(n*x <= 1/4, ...)` is a guarded tautology.
- [F]: the `p_g(w) >= 1/m'` instance computes `profile(g,w)[0] = 1/h` and
  compares `min(1/h, 1/h) >= 1/h`.
Also the [F] surrogate sets `eta` equal to `eps` instead of `eps/2` (a
stronger but mislabelled bound). None of these affects a theorem of the
note, since the corresponding claims are proved analytically there.

## 10. Repairs applied to `lemmaw-llt-506.md`

Dated 2026-12-16, applied inline with a repair log in Section 10 of the note:

- **R-LLT-1**: `L_D(C0)` defined; part (ii) sentence replaced by
  `ell_w <= eta_L` under the hypothesis; `max A = eta_L` narrowed to
  `A <= eta_L`.
- **R-LLT-2**: Lemma 4.2 corrected to `H^2 <= 2 TV <= 2 H` (the exact
  two-atom witness recorded); the theorem is unchanged.
- **R-LLT-3**: atom formula corrected to `(-1)^k 59^{K+1-k}`; the law
  display identified as the law of `k`; the `wait` aside and the
  `d`-profile sentence cleaned.
- **R-LLT-4**: distance-profile sentence corrected (multiset, rotation
  invariance); the middle-block check labelled necessary only; the
  `0.0324`/`0.0257` values replaced by the exact ones.
- **R-LLT-5**: table heading "conditional far law"; actual-law brackets
  recorded; `6145` corrected to `6145.2 = 30726/5`.
- **R-LLT-6**: the `L = 100` float value corrected against the exact
  bracket; `L = 10^4` marked unreproduced.
- **R-LLT-7**: the packet verifier's tautological spots recorded in the
  note's Section 8 (the verifier itself is left unchanged; the audit
  verifier is separate).

## 11. The independent audit verifier

`python3 docs/research/verify_506_lemmaw_llt_audit.py` prints
`OK (5621 exact checks)` in about 10 s. It enumerates every read at
`L = 2..5` for the per-read law and the law of `F_w`, validates its own
coefficient recurrence against the direct binomial convolution, recomputes
the Hellinger brackets and every displayed decimal of the note exactly,
checks the actual-law brackets, decides the `L = 100` float value against
the exact bracket, reproduces the `LDL^T` pivots (`>= 1/40`) and the
middle-block values (`L = 4..16`) with an integer-scaled joint DP validated
against complete enumeration, and checks the `n`-fold and exponential
arithmetic.

## 12. Ledger

**Question.** Is `lemmaw-llt-506.md` correct at its stated scope: LLT-1,
LLT-2, LLT-3, LLT-4 and the finite tables, with the Hellinger criterion
`n H^2 < 9/16` and the imports used only at audited scopes?

**Result.** PASS with repairs R-LLT-1--R-LLT-7. The four theorem statements
are correct as to their mathematical content (LLT-1 both directions with the
`1/8` slack, LLT-2 with the exact constant `9/16`, LLT-3 including (SD), and
the (H-cov) middle-block formula); the repairs concern wrong side
statements, a false Hellinger/TV inequality, the atom normalisation, the
identification of a conditional law, a necessary-only (H-cov) block check,
one float value, and three tautological checks of the packet verifier.

**Epistemic class.** Proved in the audited note: LLT-1, LLT-2 (with the
corrected Lemma 4.2), the profile formula, the mean identity, the
alternating sum and (SD). Verified finite (independently): (SD) at
`L = 2..40`, the Hellinger table at `L = 4..24`, the actual-law brackets at
`L = 4..10`, the exact bracket at `L = 100`, the pivots at `L = 4..10` and
the middle block at `L = 4..16`. Evidence only: the float values
(`L = 1000` consistent, `L = 100` corrected, `L = 10^4` unreproduced).

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon = 1/20`; DF0 as in lemmaw-near Section 1.1; the audited imports at
their scopes; `L >= L_D(C0)` for LLT-1.

**Evidence.** This review, `verify_506_lemmaw_llt_audit.py`
(`OK (5621 exact checks)`), and the corrected note.

**Failed approaches.** None new; the note's four remain valid.

**Recommended next packet.** (i) The coefficient-saddle bound for
`sum_k R(k)^2/Q(k)` of Lemma 3.5 (the LLT in explicit form); (ii) the vector
Hellinger via the exact covariance; (iii) `(H-cov)` in general via the
middle-block formula and a per-window variance lower bound.

**Branch and commit.** `research/506-s50-o7lltaudit-20261216`, based on
`origin/research/506-s50-o7llt-20261216` (`0134edb1`) with
`origin/optimal-noisy` merged in; this review, the audit verifier, the
repaired note and the O7 gap-map entry are committed on it.

Overall for merge into `optimal-noisy`: **PASS with repairs R-LLT-1--R-LLT-7 (O7 OPEN, E27 unchanged)**

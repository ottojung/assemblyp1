# Independent audit of `lemmaw-multi-506.md` (#506, milestone 2, O7): PASS with repairs R-AUD1--R-AUD7

Status: **audit review**. Session 50, 2026-12-16, branch
`research/506-s50-o7multiaudit-20261216`, based on
`origin/research/506-s50-o7multi-20261216` (tip `c1e4400a`) with
`origin/optimal-noisy` merged in. Audited: the note
[lemmaw-multi-506.md](lemmaw-multi-506.md), its finite verifier
[verify_506_lemmaw_multi.py](verify_506_lemmaw_multi.py), and the O7
gap-map entry in [m2-gap-map-506.md](m2-gap-map-506.md).

Scope of this audit: exactly `epsilon = 1/20`, the #506 milestone-2 scope
lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Nothing here closes O7, upgrades a leaf or proves a general lower bound;
E27 keeps its `OPEN` label.

Method: line-by-line proof reading; the audited imports (JMU), (JC),
(JNEAR) read at their recorded scopes in
[lemmaw-mu-506.md](lemmaw-mu-506.md),
[lemmaw-chern-506.md](lemmaw-chern-506.md) with repairs R-CH-1--R-CH-9
[lemmaw-chern-506-review.md](lemmaw-chern-506-review.md), and
[lemmaw-near-506.md](lemmaw-near-506.md); (JPHI)
[lemmaw-phi-margin-506.md](lemmaw-phi-margin-506.md) checked for
context-only use; every finite and numerical claim recomputed from
scratch in
[verify_506_lemmaw_multi_audit.py](verify_506_lemmaw_multi_audit.py)
(standard library only, exact integers and `Fraction`s, no code shared
with the packet verifier, no floating point in any decision; a
double-binomial point pmf instead of convolved pmf lists, integer-count
joint DP with explicit per-case weights instead of `Fraction`
polynomial dicts, independent elimination/`LDL^T` routines). The
transcendental constants are bounded by explicit rational intervals
(`e <= 1631/600`, `e >= 65/24`, both exact).

## 0. Verdicts

| item | claim | verdict |
| --- | --- | --- |
| 1 | M1: every step and constant of the 25-step ratio induction; tested exactly on small `L` | **PASS with repairs** (R-AUD1) |
| 2 | M2: `m_0 >= e^{-L/550}`, `Var_g` bound | **PASS with repairs** (R-AUD2) |
| 3 | M3: `Delta^2/Var <= 256 L e^{-L/5500}`, SNR `< 1`, optimal-threshold framing, sample-size range | **PASS with repairs** (R-AUD3) |
| 4 | M4: conditional linear bound, (H-cov) status and plausibility | **PASS with repairs** (R-AUD4) |
| 5 | Finite tables `L = 4..10`: covariances, oracle gain, participation ratios, far-average comparison | **PASS with repairs** (R-AUD5, R-AUD6) |
| 6 | Scope: Blind, nonlinear route, O7/E27, imports at audited scopes | **PASS** |
| 7 | The packet verifier: rerun, 1050 checks substantive and non-tautological | **PASS with repairs** (R-AUD6, R-AUD7) |

AUDIT-STATUS: <<item 1 **PASS with repairs** (the ratio bound Lemma 2.1, the alternating bound Lemma 2.2 and the 25-step upper ratio certificate Lemma 2.3 rechecked step by step and re-implemented independently; the M1 bound holds with large margins on exact small-L scans; R-AUD1: the sentence `P_d(K+1) <= P_0(K+1)` from stochastic dominance is false as stated - exact counterexample `P_1(3) = 0.263 > 0.220 = P_0(3)` at `L = 50, d = 1` - and is replaced by a likelihood-ratio-order argument valid for `L >= 106, d <= L/50` with the exact boundary check, the `L <= 693` paragraph covering the rest; unimodality now via log-concavity of `P_d`; the mean constant is `103/1500`, not `0.0687`; `|a_d| <= 1` is direct, not via Theorem MU); item 2 **PASS with repairs** (Lemmas 3.1-3.2 and the M2 variance chain rechecked; the conclusion holds with large margins; R-AUD2: the lower-bound exponential conversion via `600/1631` is invalid since `e = 2.71828... < 1631/600 = 2.71833...`, so `e^{-1/22} <= (600/1631)^{1/22}` is false; replaced by the `e >= 65/24` chain with `(500/483)^{22} <= 65/24` and the `(24/65)` base at `L = 10000..10024`, all exact); item 3 **PASS with repairs** (the inequality `Delta^2/Var_g <= 256 L e^{-L/5500}` and `SNR^2 < 1` at `L = 600000, n <= 5121 L^5` recomputed exactly with huge margins; R-AUD3: the sentence `So no single-coordinate far test separates there, even at the exact optimal threshold` is narrowed - an exact two-atom counterexample with equal means, equal variances and a 29/32-vs-0 interval separation proves `n Delta^2/Var < 1` alone never rules out a threshold test, so the mean-shift route is obstructed at the exact scale but separation is not disproved without shape (LLT) input; and the sample range is labelled as the `C0 = 1` slice of (JNEAR)); item 4 **PASS with repairs** (the conditional inequality recomputed; R-AUD4: (H-cov) is the normalised `lambda_min(M_g/eta_L^2) >= 1/(24L)`, without which the stated form is dimensionally inconsistent; the `no linear test separates` gloss is narrowed as in R-AUD3; the bound is stated for the two-run witness family with `K <= L+2`; (H-cov) verified finite at `L = 4..12` exact, open in general, not refuted); item 5 **PASS with repairs** (every display recomputed from the corrected joint law; R-AUD5/R-AUD6: the packet's mixed-case joint weights summed to `31/30`, the correct `(1,1)` weight is `1/30`; corrected gains `1.341, 1.352, 1.353, 1.348, 1.339, 1.328, 1.316`, peaking at `L = 6`, all `<= 1.36`; participation in `[1.57, 1.65]`; `L = 10` oracle `0.019442` vs far average `0.001436`, `13.5x`; corrected prefix growth and order-2 gains `2.399, 4.981`; diagonals and `Delta` unchanged; the no-amplification thesis stands); item 6 **PASS** (Blind inapplicable at `B ~ L` and open at own `B = h`; (6.1) left open; O7 OPEN, E27 unchanged; no general lower bound; no milestone claim; imports at audited scopes; (JPHI) context-only); item 7 **PASS with repairs** (packet verifier reruns `OK (1050 exact checks)`; all checks substantive, no tautologies found, but the joint-law bug and uncovered display values required R-AUD6 (verifier fixed in place, count unchanged) and R-AUD7 (note Status/`§7` pointer); independent audit verifier `OK (5959 exact checks)`, no shared code)>>

No item is a FAIL after repair. Lemma W in general and O7 stay **OPEN**;
E27 keeps its label.

## 1. Item 1 - M1: the sharpened universal far-mean bound

**Rechecked proof chain.** Lemma 2.1 (pmf ratio): the counting
identities `(L-k)P_d(k) = sum_i (1-r_i)Q_i(k)` and
`(k+1)P_d(k+1) = sum_i r_i Q_i(k)` are standard; the per-position
conversions `r_i = (1-r_i)/19` (match) and `r_i = 59(1-r_i)`
(mismatch) are exact; the final crude bound
`sum_{mism}(1-r_i)Q_i(k) <= d P_d(k)` is valid. Lemma 2.2
(alternating unimodal, factor 2): standard; the pairing argument is
sound. Lemma 2.3 (upper 25-step ratio): the rational function
`R_L` matches `p_L/p_{L-25}` exactly (re-derived: the `(19/20)`
exponent difference is `+24`, as coded); the coefficient-certificate
method is re-implemented independently and passes on all 25 residues;
`0.975 <= e^{-1/40}` via `0.975^240 <= (600/1631)^6` uses
`e <= 1631/600`, which is true (`e = 2.71828... <= 2.71833...`,
exact via `65/24 + 1/100 = 1631/600`); the base `L = 2..74` and the
25-step induction are valid.

**Constants.** `(L/19)/(59(K+1)) < 25/1121` (uses `K+1 > L/25`) and
`(59L/50)/(59(K+1)) <= 1/2` (uses `K+1 >= L/25`); sum `< 1`, so `Q`
decreases from `K+1` in case `d <= L/50` for every `L >= 2`. The
`Q`-ratio bound is monotone decreasing in `k`, so the one-point bound
suffices. The `4` in `|Delta| <= 4 eta_L e^{-L/1000}` is two convex
combinations: valid.

**R-AUD1 (repairs applied to the note, dated 2026-12-16).**

- (a) The sentence `Since S_d >= Bin(L,1/20) stochastically
  (59/60 >= 1/20), P_d(K_L+1) <= P_0(K_L+1)` is wrong twice over:
  stochastic dominance orders CDFs, not point masses, and the point
  inequality is in fact false (exact: at `L = 50, d = 1`,
  `P_1(3) = 0.2631 > 0.2199 = P_0(3)`; it already fails at
  `L = 2..19, 25..59`, all with `d = 1`). The audit verifier pins
  both the failure and the repaired range. Replacement, valid for
  `L >= 106, d <= L/50`: `Bin(d,59/60)` dominates `Bin(d,1/20)` in
  likelihood-ratio order (ratio `(1121/3)^j 57^{-d}`, increasing in
  `j`), and `b(i) = Bin(L-d,1/20)(i)` is nondecreasing for
  `i <= K+1` because `K+1 <= L/25+1 <= (L-d+1)/20`
  (exact anchor `950 <= 9*106`; the chain
  `d <= L/50 = 0.02L`, `0.02L <= 0.2L-19 iff L >= 106` is in the
  note). With `h(j) = b(K+1-j)` decreasing, the one-crossing
  identity gives `E_q[h] <= E_{q'}[h]`, i.e.
  `P_d(K+1) <= P_0(K+1)`. The note's `L <= 693` trivial paragraph
  (`|a_d| <= 1 <= 2e^{-693/1000} <= 2e^{-L/1000}`, exact via
  `1631^693 <= 2^1000 600^693`) now explicitly covers all `L <= 693`
  first, so the two analytic cases assume `L >= 694`.
- (b) `Q` unimodal `by Lemma 2.1 and Q's ratio being (P ratio)/59`
  is a non sequitur (an upper bound on a ratio is not monotonicity).
  Replacement: `P_d` is log-concave (convolution of log-concave
  Bernoulli laws), hence so is `Q(k) = P_d(k)59^{-(k-K-1)}`, hence
  `Q` is unimodal. The audit checks log-concavity exactly for
  `L = 2..24` (all `d, k`).
- (c) `E S_d = L/20 + (14/15)d >= 0.0687 L` is false:
  `1/20 + 14/750 = 103/1500 = 0.068666... < 0.0687`. The constant
  is now `m = 103/1500`; the Chernoff constant
  `(m-x)^2/(2m) >= 1/250` with `x = 403/10000+1/600` is re-verified
  exactly (`0.00519 >= 0.004`).
- (d) `|a_d| <= 1 by (JMU) Theorem MU` repeats the R-P2 flaw class:
  Theorem MU bounds the eta-normalised mean (giving only 59), not
  `|a_d|`. Replacement: `|a_d| <= sum_{k>K} P_d(k) <= 1` directly,
  since `59^{K+1-k} <= 1` for `k >= K+1`.

The M1 bound itself was also tested exactly on small `L`
(`|a_d|^1000 <= 2^1000(600/1631)^L` for `L = 2..24`, all `d`) and
scans far below the bound at larger `L` (ratio `< 0.14` at `L = 50`
through `< 0.01` at `L = 5000`).

## 2. Item 2 - M2: far-average anti-concentration

Lemma 3.1 (`m_d >= P_d(K+1)`) is the `k = K+1` term: exact. The M2
variance chain is rechecked: `Var_g = eta_L^2(sum p m - (sum p a)^2)
>= eta_L^2(p_g(w)m_0 - phi_g(w)^2)` with `p_g(w) >= 1/m'` and
`phi_g(w)^2 <= 16e^{-L/500}eta_L^2` (conservative; `4` would do, from
M1); the reduction to `e^{L/5500} >= 128L(2L+12)/(7L-6)` is exact,
and the note's stronger `3(L-2)` denominator is valid since
`7L-6 >= 3L-6`. The propagation `e^{L/5500} >= 86L` from `L = 10^5`
via `e^{1/5500} >= 1+1/L` is valid (step ratio decreasing in `L`).

**R-AUD2.** The lower-bound exponential conversion is invalid:
`0.966^{22} >= 600/1631` is true, but the inference
`e^{-25/550} = e^{-1/22} <= (600/1631)^{1/22}` is false, because it
needs `e >= 1631/600` while `e = 2.7182818... < 2.7183333... =
1631/600`. (The `1631/600` constant is a valid *upper* bound on
`e`, used correctly on the upper side; it cannot serve as a lower
bound.) Replacement, all exact in the audit verifier:
`0.966 = 483/500 >= e^{-1/22}` via
`(500/483)^{22} <= 65/24 <= e`
(`500^{22}*24 <= 65*483^{22}` integers;
`e >= 1+1+1/2+1/6+1/24 = 65/24`), and the base
`P_0(401, L)^{11} >= (24/65)^{floor(L/50)}` for `L = 10000..10024`
(25 exact checks; margin `~26x` at `L = 10000`), which implies
`P_0 >= e^{-L/550}` since `(24/65)^{L/50} >= e^{-L/50}`. The `25`-step
lower ratio certificate itself (`>= 0.966` for `L >= 3000`) is
re-implemented independently and passes.

## 3. Item 3 - M3: single-coordinate exact-scale obstruction

The algebra is exact: `Delta^2 <= 16e^{-L/500}eta_L^2` (M1) over
`Var_g >= (16L)^{-1}e^{-L/550}eta_L^2` (M2) gives
`256Le^{-L(2/1000-1/550)} = 256Le^{-L/5500}` (since
`2/1000-1/550 = 1/5500`). With `n <= 5121L^5`,
`5121*256 = 1310976`, so the note's `5.24*10^6` is valid but loose
(`4x`); both the tight (`1310976`) and stated (`5242880`) thresholds
are certified exactly at `L_1 = 600000` with huge margins
(`~10^{-6}`), plus the monotone step and the `L >= 33000`
hand-proof (`(1+1/L)^6 <= e^{6/L} <= e^{1/5500}`).

**R-AUD3.** Two narrowings. First, the sample range: `n <= 5121L^5`
is the (JNEAR) envelope at `max(C0,1) = 1`; for general `C0` the
threshold moves by `O(log max(C0,1))`. The note now labels M3 as the
`C0 = 1` slice. Second, and substantive: the sentence `So no
single-coordinate far test separates there, even at the exact
optimal threshold (not only at the Bernstein proxy s_H ...)` does
not follow from `nDelta^2/Var < 1` and is narrowed to what is
proved: the exact-scale standardised mean gap is `< 1`. Proof that
the inference is invalid in general (exact, audit block [G]): the
laws `g: 29/32 @ +1, 3/32 @ -29/3` and
`S: 29/32 @ -1, 3/32 @ +29/3` have equal means (`0`), equal nonzero
variances (`29/3`), hence `SNR = 0`, yet the interval `[0,1]`
captures `29/32` of `g` and `0` of `S`. So a mean-vs-spread
comparison, even with the true spread, cannot by itself rule out a
threshold test; that needs shape (local-limit) input, which is
exactly the open (6.1) program of `§6`. The comparison *is*
stronger than the phi-margin note in the precise sense that the
denominator is the exact second moment rather than the Bernstein
proxy: R-P6's optimised `~0.77 s_H` threshold form is a different
(one-sided Bernstein) optimisation and is unaffected.

## 4. Item 4 - M4: multi-coordinate linear obstruction

The conditional algebra is exact:
`(c.Delta)^2 <= ||c||^2 K 16e^{-L/500}eta_L^2` with
`K <= L+2`, over `c^T M_g c >= ||c||^2 lambda_min`. With the
normalised hypothesis this gives `384nKLe^{-L/500}`, and with
`n <= 5121L^5`, `K <= L+2 <= 2L`: `384*5121*2 = 3932928`, certified
`< 1` at `L = 10^5` with enormous margin (`~10^{-46}`) plus the
monotone step (`L >= 3500` hand-proof).

**R-AUD4.** (a) (H-cov) as stated
(`lambda_min(M_g) >= 1/(24L)`) is dimensionally inconsistent with
`§1.1`'s unnormalised `M_x`: diagonal entries are `O(eta_L^2) <<
1/(24L)`. It is the *normalised* matrix
`lambda_min(M_g/eta_L^2) >= 1/(24L)` that the verifier checks and
that the proof uses (the `eta_L^2` cancels). The note now says so.
(b) `Hence no linear multi-coordinate far-average test separates
either` is narrowed exactly as in R-AUD3 (the 1-D projection `S_c`
is subject to the same counterexample). (c) The bound is stated for
the two-run witness family (`T(g) = supp(p_g)`, `K = L+2`; any pair
with `|T| <= L+2` satisfying (H-cov) qualifies).

**Plausibility of (H-cov).** Exact rational `LDL^T` of the
normalised `M_g - (1/(24L))I` has all pivots `> 0` at `L = 4..12`
(`4..10` as claimed, plus `11, 12` as extra evidence; smallest
shifted pivots `~0.03`, far from zero). Not refuted; open in
general, exactly as labelled. No proof is claimed.

## 5. Item 5 - exact finite multi-coordinate tables

**R-AUD6 (the joint-law bug).** The packet's `joint_second` mixed
cases (`vi == wi` resp. `vi == wpi` with `wi != wpi`) use
`(1,1): 1/15`; the four letter-probabilities then sum to
`19/20+1/60+1/15 = 31/30 != 1`. The correct weight is the two
remaining letters at `1/60` each: `(1,1): 1/30`
(`19/20+1/60+1/30 = 1`). The audit re-implements the joint law by
integer-count DP with explicit per-case weights, asserts every
case sums to 60, and asserts joint-vs-single-marginal consistency
(which the buggy weights fail). All joint-derived numbers change;
diagonals (`Var`) and `Delta` (single-window) are unaffected. The
packet verifier is fixed in place (`1/15 -> 1/30` twice, `shown`
table, peak/monotone checks, `14 -> 13`); check count unchanged at
1050 and it re-runs `OK (1050 exact checks)`.

| quantity | packet/note (buggy) | corrected (exact) |
|---|---|---|
| gains `L=4..10` | 1.387, 1.396, 1.395, 1.388, 1.377, 1.364, 1.350 | 1.341, 1.352, 1.353, 1.348, 1.339, 1.328, 1.316 |
| shape | decreasing from `L=5` | peak at `L=6`, `<= 1.36`, nonincreasing from `L=6` |
| participation | 1.62--1.67 | 1.57--1.65 (exact in `[1.57,1.65]`) |
| `L=10` oracle / avg | 0.019944 / 0.001414, 14.1x | 0.019442 / 0.001436, 13.5x (`13.539... >= 13` exact) |
| prefix `j=1..12` | 0.003228, 0.004818, 0.004951, ... | 0.003228, 0.004692, 0.004823, 0.017773, 0.018628, 0.018959, 0.019134, 0.019242, 0.019316, 0.019369, 0.019410, 0.019442 |
| order-2 gains | 2.363, 4.835 | 2.399, 4.981 (both `<= 5` exact) |

**R-AUD5.** The note's `§0` M5 table, `§5` display values, `§7`
verifier description and `§8` ledger are updated to the corrected
numbers; `§7` now points at the audit verifier for the display
decimals, participation range, prefix values and order-2 values,
which the packet verifier never checked (it checked only
`gain <= 1.4`, `participation <= 2`, positivity/monotonicity).

The qualitative thesis is unchanged and now verified on the true
model: combining all `L+2` windows buys at most `1.36`, not
`sqrt(K)`; the uniform far average is an order of magnitude worse
than the oracle (`13.5x`); the effective rank is `O(1)`. The `L=10`
`Delta/eta`, `Var/eta^2` display rows and the middle/extreme ratio
`0.65--0.66` are confirmed unchanged (diagonal/`Delta`-only).

## 6. Item 6 - scope

**PASS.** Blind prime-`h`: inapplicable at `B ~ L`
(`h > 2^{L-2} > B_L = 2L+12` for `L >= 8`: `64 > 28` at `L = 8`,
doubling beats `+2`; rechecked) and open at its own `B = h`
(phi-margin `§5`: far-average vacuous since
`n e^{-L/1250} >> 1`; (UB) does not decide (THREAD) there). The
order-2 pair is clearly labelled a small-`L` surrogate, not the
Blind family. The nonlinear route is reduced to the explicit
criterion (6.1) and left open; no TV bound is claimed. O7 stays
**OPEN**, E27 keeps its label (gap-map entry untouched apart from
the appended audit paragraph). No general lower bound, no
milestone completion, no other leaf touched. Imports: (JMU), (JC),
(JNEAR) used at their audited scopes (Theorem A regroups audited
Theorem 2.5; no step uses (JPHI) beyond context, as stated). Only
`epsilon = 1/20`; DF0/`n_L`/`B_L` per the scope lock.

## 7. Item 7 - the packet verifier

**Rerun:** `OK (1050 exact checks)` after the R-AUD6 fix (also
before it). **Tautology scan:** every check is substantive - no
`or True`, no vacuous guards; `cmp_exp_le`/`cmp_exp_ge` are used in
the safe direction only (upper bounds via `e <= 1631/600`, lower
bounds via `e >= 65/24`; `cmp_exp_ge` is defined but its only
would-be use, the Lemma 3.2 prose link, was false and is repaired
in prose, not relied upon). Two coverage gaps, both repaired:
(i) the `1/15` joint-law bug (R-AUD6, fixed in place); (ii) the
`§5` display decimals, participation range, prefix values and
order-2 gain values were never checked by the packet verifier
(only weaker forms); they are now checked exactly by the audit
verifier (R-AUD5/R-AUD7). Independent audit verifier: `OK (5959
exact checks)`, no shared code.

## Ledger

**Question.** At exactly `epsilon = 1/20` near `B ~ L`, do the
multi-coordinate far averages rescue the DF route, and are the M1-M4
proofs, the exact small-`L` tables and the scope labels of the
`o7multi` packet correct?

**Result.** The packet's thesis stands after repair: the sharpened
mean bound (M1), the variance lower bound (M2), the exact-scale
single-coordinate obstruction (M3) and the conditional linear
obstruction (M4) are correct; the finite tables show oracle gains
`<= 1.36` with `O(1)` effective rank. Seven repairs: false
stochastic-dominance sentence -> lr-order (R-AUD1); false
`600/1631` lower-bound conversion -> `65/24` chain (R-AUD2);
`no test separates` glosses -> SNR-inequality narrowing + `C0 = 1`
slice (R-AUD3, R-AUD4); normalised (H-cov) (R-AUD4); corrected
joint law and all joint-derived numbers (R-AUD5, R-AUD6); note
Status/`§7` pointer and `§9` log (R-AUD7). O7 stays **OPEN**; E27
keeps its label.

**Epistemic class.** Proved here modulo audited imports: the
R-AUD1 lr-order lemma, the R-AUD2 exponential chain, the R-AUD3/R-AUD4
narrowings (with the exact indistinguishability counterexample),
the R-AUD6 joint-law correction. Verified finite: audit blocks
[A]-[G] (5959 exact checks); packet blocks [A]-[F] after fix (1050).
Imported audited: (JMU), (JC), (JNEAR), (JPHI)-as-context.
Imported standard: log-concavity preservation under convolution,
Chebyshev/Cantelli (review only), one-crossing lr-order identity
(proved inline). Open: (H-cov) in general; (6.1); Blind at own `B`.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon = 1/20`; DF0/`u = 3`/`n_L`/`B_L` as imported;
(H-cov) explicitly where used; corrected joint law of `§5`.

**Evidence.** Sections 1-7 above; `verify_506_lemmaw_multi_audit.py`
blocks [A]-[G] (5959 exact checks); rerun of the fixed
`verify_506_lemmaw_multi.py` (1050 exact checks).

**Failed approaches.**
- *Proving `P_d(K+1) <= P_0(K+1)` from stochastic dominance.* False
  in general (exact small-`L` counterexamples); the true statement
  needs the lr order plus the mode condition (`L >= 106`).
- *Using `e <= 1631/600` both ways.* Valid only upward; the lower
  bound needs `e >= 65/24`.
- *Reading `SNR^2 < 1` as no-separation.* Refuted by the exact
  equal-mean/equal-variance 29/32-vs-0 example; separation needs
  shape input.
- *Fixing the tables without fixing the law.* The note's numbers
  and the packet verifier agreed with each other but not with the
  model; both had to change (the `31/30` weights).

**Recommended next packet.** (i) Local limit theorem for `A(w)`
(unchanged). (ii) (H-cov) in general (unchanged; now against the
corrected law). (iii) Blind at own `B = h` (unchanged). (iv) The
`lcm` residual and out-of-class gate (unchanged).

**Branch and commit.** `research/506-s50-o7multiaudit-20261216`, based
on `origin/research/506-s50-o7multi-20261216` with
`origin/optimal-noisy` merged in; this review,
`verify_506_lemmaw_multi_audit.py`, the note repairs R-AUD1--R-AUD7
and the O7 gap-map audit paragraph are committed on it (signed; see
branch history). Not merged into `optimal-noisy` or `main` by this
packet.

Overall for merge into `optimal-noisy`: **PASS with repairs R-AUD1--R-AUD7 (O7 OPEN, E27 unchanged)**

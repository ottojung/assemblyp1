# Independent audit of [x7-balance-506.md](x7-balance-506.md) (#506, milestone 2, leaf O1 parts (iii)/(iv))

Status: **independent audit; PASS with repairs R1-R3, all applied to the
note.** I wrote none of the audited material. No Lean, no manuscript
change, no milestone completion, no general lower bound.
Session 50, 2026-12-14, branch `research/506-s50-x7balaudit-20261214`,
based on `origin/research/506-s50-x7bal-20261213` at `32431113`
with the current `origin/optimal-noisy` (`625873e1`) merged first (the
packet's stated base `17617c73` is an ancestor of both). Exactly
`epsilon = 1/20` symmetric substitution; no other noise rate.

The audited note addresses the open list for leaf O1
([m2-gap-map-506.md](m2-gap-map-506.md) Sec. O1, [x7-multi-audit-506.md](x7-multi-audit-506.md)
Sec. 8): (a) `J = 1`, `p >= L`, pair-balanced truths with `gcd(p, h-mp) > 1`;
(b) at `L > 87381`, sub-threshold truths with a nonzero numerator;
(c) part (iv) `not-(D)` with `D > n/4`.

My own exact verifier is
[`verify_506_x7_balance_audit.py`](verify_506_x7_balance_audit.py)
(standard library only, integers and `Fraction`s only; blocks `[A]`-`[F]`,
all checks pass). It re-derives the constants, re-implements the census
with explicit counters, enumerates the template class exhaustively in
several ranges, and redoes the finite instances. It is evidence for the
exhaustive claims, not a proof of the all-parameter theorems.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem 2.1: `p' \| M_t(C)`, exact proportionality, support `<= g`, `t = 0` letter split | **PASS** |
| 2 | Proposition 2.2: length-14 obstruction (all-even lag counts, not `+7`-invariant, 352 vs 128 exhaustive) | **PASS** |
| 3 | Lemma 2.3, Lemma 2.4 (flower graph) and Theorem 2.5 (template singleton-fibre exclusion), every case | **PASS** |
| 4 | Sec. 2.4: the explicit `L = 400` pair-balanced word, `Lambda = 3`, and the explicit second fibre element | **PASS** |
| 5 | Sec. 2.5: extended census (697690, 216, 156 template, 0 singleton) | **PASS with R3** |
| 6 | Lemma 4.1, the guard `m N_P^2 >= 60 Var U^4`, Theorem 4.2 `(P-sound)` at `52500 C_eff` for every truth | **PASS** |
| 7 | Theorem 4.3 `(P-complete)` at `N_P^2 >= 560 Var L/C'`, Corollary 4.4 cutoffs `431969 / 8947844 / 8947809` | **PASS** |
| 8 | Propositions 4.5-4.6 (majority shape, triangle-bound joint patterns), as scoped | **PASS** |
| 9 | Proposition 5.1: the direct sparse-inversion cost bound and its quantifiers | **PASS with R1, R2** |
| 10 | Scheduling: tag 0, no new selector call, `Q <= 1021`, `C = 2^4149` | **PASS** |
| 11 | Every obstruction stated at method level, no general lower bound claimed | **PASS** |
| 12 | Consistency with the merged x7 notes and their audits | **PASS with R2** |
| 13 | Milestone 2 / Lean / manuscript claims | **PASS** (none claimed) |

The three repairs are in Sec. 2 below. R1 and R2 concern only Sec. 5
(case (c)); R3 is a wording correction in Sec. 2.5. No repair touches
(a)'s theorem or (b)'s arm.

## 1. What I checked

### 1.1 The template-class exclusion (Theorem 2.5), checked hardest

**Definitions are not vacuous or circular.** An `A`-template is a circular
word whose consecutive markers (letters `!= A`) are at circular distance
`>= L`. The class is nonempty: Sec. 2.4's `L = 400` word is one (gaps
`400, 401, 402` in `S`, `400, 402` in `C`), the census finds 156 binary
template pair-balanced words at `L = 3`, and my exhaustive search below
finds 1726. The proof of Theorem 2.5 never assumes what it proves:
it uses pair balance only through the marker-density equality (Lemma 2.3),
then counts Euler circuits of the flower graph (Lemma 2.4) and exhibits a
*second* rotation class with the same spectrum in each case of
`Lambda = sum_j (ell_j - (L-1))`.

**Lemma 2.3.** For an `A`-template `X` and lag `1 <= t < L`, a window of
length `t` cannot contain two markers, so `M_t(X)(A,v) = M_t(X)(v,A) =
count_X(v)` for a marker `v`, `M_t(u,v) = 0` for markers `u,v`, and
`M_t(X)(A,A) = |X| - 2(#markers)`; at `t = 0` these are the letter counts.
Hence all normalized lag matrices agree iff the marker-type densities do.
Checked by hand and by the full lag matrices in blocks `[C]`, `[D]`.

**Lemma 2.4 (flower graph).** Windows contain at most one marker, so the
vertices are `v = A^{L-1}` and the one-marker mers
`A^i U A^{L-2-i}`; all-`A` windows are `Lambda` loops at `v`; each marker
contributes one excursion `v -> A^{L-2}U -> ... -> U A^{L-2} -> v`. Every
intermediate vertex has a unique outgoing edge type (the next letter is
`A`: it is at distance `<= L-1` after the marker, before the next marker),
so an Euler circuit entering an excursion returns to `v` before doing
anything else; loops stay at `v`. Hence circuits are exactly the cyclic
arrangements of the labelled excursions with a loop distribution
`(a_j)`, `sum a_j = Lambda`, and the `j`-th `A`-run has length
`L-1+a_j`. I verified this description constructively: for every template
pair-balanced `S` in the exhaustive ranges of `[D]`, I rebuilt the two
arrangements of the applicable case from the run/label data alone and
checked that each has `S`'s length-`L` window multiset and that the two
are different rotation classes.

**Theorem 2.5, every case.**
- Density: `r/h = k/p`, `h = rp/k`, `r > k` (from `h > p`), every type
  occurring in `S` occurs in `C` with `r_v = (r/k) k_v >= 2`.
- `Lambda = sum_j (ell_j - (L-1)) = r(p/k - L) = (r/k)(p - kL)`, `p >= kL`.
- `Lambda >= 2`: the distributions `(Lambda,0,...)` and
  `(Lambda-1,1,0,...)` give run-length multisets with maxima
  `L-1+Lambda` and `L-2+Lambda`; rotation invariants, so distinct.
- `Lambda = 1`: `p - kL = k/r in (0,1)`, not an integer: impossible.
- `Lambda = 0`: `p = kL`, all runs `L-1`. One type gives
  `S = (A^{L-1}U)^r` with `r >= 2`, imprimitive. At least two types:
  the grouped and the boundary-swapped arrangements have cyclic
  adjacency multisets differing by one `(a,a)` pair, so they are
  different rotation classes with the same spectrum.

**Independent break attempt.** My verifier's `[D]` enumerates *all*
template pair-balanced `S = C^m W` with `h > p` and `S` primitive over
five exhaustive configurations: binary (`L <= 3, p <= 9` and
`L <= 4, p <= 11`, both `w <= 4, m <= 3`), ternary
(`L <= 2, p <= 7` and `L <= 3, p <= 8`, both `w <= 3`/`4`, `m <= 3`/`2`)
and 4-letter DNA (`L <= 3, p <= 8, w <= 3, m <= 2`). This covers
`Lambda = 0` (40 ternary instances) and many `Lambda >= 2`; `Lambda = 1`
never occurs, as proved. All 1726 instances have fibre `>= 2` (capped
Euler-circuit count), and all case analyses succeed. I found no gap and no counterexample.

### 1.2 The `L = 400` word (Sec. 2.4), re-derived

With `X = A^400 T`, `C = X rot_1(X)`, `W = rot_1(X)`, `S = CW`:
`p = 802`, `w = 401`, `h = 1203`, `gcd(p,w) = 401`, `p' = 2`, and `C` and
`S` are primitive. Marker gaps are `400, 402` in `C` and `402, 400, 401`
in `S`; marker density is `1/401` in both. Pair balance holds at every
lag `t < 400` (checked with full 2x2 matrices, not just the note's
implementation). The `A`-run lengths of `S` are `401, 399, 400` in cyclic
order, so `Lambda = 2 + 0 + 1 = 3`, matching `r(p/k - L) = 3(401-400)`.
Theorem 2.1 holds on `C`: `p' = 2` divides every lag entry and each lag
matrix has at most `401` positive entries. The explicit second fibre
element `(A^400 T)^3` has the same 400-window multiset as `S`, is
401-periodic, while `S` is not. So `S` is pair-balanced at `L = 400` and
not in `C_506`. The same construction is pair-balanced and template for
`L = 2..8` (checked), so this is a family, not an accident.

### 1.3 The strengthened arm (case (b))

**Lemma 4.1 is correct.** In the tail note's notation,
`Z_P(Y) = (1/q) sum_j prod_{(i,a) in P} M(a, Y[j+i])` with
`M = K^{-1}`, `M(a,a) = 59/56`, `M(a,b) = -1/56`; conditionally on the
clean window each placement summand has conditional expectation the
indicator that the clean window matches `P` at that placement, so
`E[Z_P | W]` is an average of indicators in `[0,1]`. The conditional
variance is the audited `r^2 alpha^{2r}/q`; `Var(X) <= 1/4` for
`X in [0,1]` gives the improvement over the audited `+1`. So
`Var(Z_P) <= r^2 alpha^{2r}/q + 1/4 =: Var_P^{new}`, and
`Var_P^{new} <= 4 alpha^4 + 1/4 = 12732017/2458624 < 5.18` for `r <= 2`.

**Guard constants.** `4 Var U^4/(m N^2) <= 1/15` is exactly
`m N^2 >= 60 Var U^4` (`60 = 4*15`); the absorption `m >= 3 C_eff U^4/(28L)`
turns the pure threshold into `60*28/3 = 560`, and
`112/(3*560) = 1/15`. All three identities are exact.

**`(P-sound)` for every truth.** The proof uses no truth property except
that `h` is an eligible length on `E`: the adjacent-mean identity
`mu_H - mu_{H+p} = N_P/(H(H+p))` (verified exactly for all `k`), the
spacing `>= N_P/U^2`, hence a wrong group output (some `H != h`) forces
`|zbar - d_h/h| >= N_P/(2U^2)`; Chebyshev with the guard gives `1/15` per
group, the majority lemma at `g = u+4` groups gives
`(56/225)^{g/2} < 2^{-g} = 2^{-u-4}`, and
`2^{-u-7} + 2^{-u-4} < 2^{-u}` (`9/128 < 1`). No union bound over methods
is needed because, conditioned on training and `E`, the first firing
method is deterministic.

**`(P-complete)`.** From `n >= N_7`, absorption gives
`m N^2 >= 60 Var U^4` under the stated threshold, so `(G3new)` holds and
the arm fires after the earlier methods abstain; the per-group failure is
`<= 1/15` and the majority bound applies. The threshold is a sufficient
condition, exactly as stated, and the conclusion inherits the tail
theorem's `unique heavy cycle` hypothesis (and the audited `J = 1` repair
of [x7-multi-audit-506.md](x7-multi-audit-506.md) XA3).

**Cutoffs, exact.** `560*Vmax = 63660085/21952`; the largest `L` with the
threshold `< 1` is `431969` (general), `8947844` (letters,
`Var <= alpha^2/L + 1/4`) and `8947809` (pairs with `t <= L/2`,
`Var <= 8 alpha^4/L + 1/4`), each checked on both sides by exact bisection
in `[A]`, not by the note's closed form. The old `14336 L/C'` cutoff is
`87381`. Since `N_P` is an integer, `N_P >= 1` exceeds a threshold `< 1`.

**Propositions 4.5-4.6.** The central binomial term bound is correct; at
`q = 1/15`, `4q(1-q) = 56/225 < 1/4` and `1/15 < q* = (2-sqrt 3)/4`
(the smaller root of `16q^2-16q+1=0`, bracketed exactly in `[A]`). The
joint-pattern reduction is Cauchy-Schwarz: a triangle-bound certificate
forces the average `N_i^2/Var_i` to meet the single-pattern threshold, so
it buys nothing. Both are correctly scoped as obstructions to those
methods only; neither proves the actual per-group failure is above
threshold.

### 1.4 Case (c): the cost bound and its quantifiers

The ring family (`B = A^{p-1}C`, `p = floor(L/2)+1`, `W = G^{L-1}`,
`m = m_K`, `h = mp+L-1 >= K`) has: `p` distinct heavy `B`-windows each
with multiplicity `m - occ[s] >= 2` (`occ[s] <= 2` because `L-1 < 2p`),
`2L-2` distinct count-one junction windows containing `G`, disjoint from
the `B` windows, hence `p + 2L - 2 >= 2L-1` distinct clean windows. I
redid the `L = 400` instance independently: `K = 16356417`, `m_K = 81374`,
`h = 16356573`, `h in R3`, `h^4 < L 4^L`, `201 + 798 = 999` distinct clean
windows, heavy counts `>= 2`. A window with count `c` is seen in one read
with probability `>= (c/h)(19/20)^L`; `n * (1/h)(19/20)^L >= 300L` gives
the claimed union bound. Each candidate costs `n1` sums of `L` nonzero
factors, so `>= (2L-1) n1 L` operations, and the ratio to `nL` is
`>= (2L-1)/3`, unbounded in `L`. The inequality chain
`rho = V^3(19/20)^2 > 1`, the `L = 400` base and the monotonicity in `L`
are exact. The bound is correctly scoped to this direct-summation
implementation; it is not a lower bound for sparse stages in general.

Two quantifier repairs were needed (R1, R2).

### 1.5 Census (Sec. 2.5)

My independent implementation (explicit counters, early exit at `t = 0`,
no bitmasks) reproduces the census exactly: 697690 primitive `(C,W,m)`
tuples (148058 distinct `S`), exactly 216 pair-balanced entries, all at
`L = 3`, `(p,w)` distribution `(4,4): 36` and `(8,4): 180`, `gcd = 4` for
all, 156 template and 60 non-template, and 0 with singleton fibre (capped
Euler-circuit count). Theorem 2.1's conclusions hold on every one. The
template classification is equivalent to Definition 2.3 only because the
census alphabet is binary (there is a single marker letter); it is not a
claim about the general template class, and the note does not make one.

### 1.6 Scheduling and consistency

The arm is appended inside the existing tag-0 branch, after the strip,
general single-cycle and multi-cycle methods; it adds no selector call, so
`k`, `C_eff = max(C_Q(Q), C')`, `C_{0,7}^{eff} = 52500 C_eff` and
`c_eff = 105000 C_eff` are unchanged. Exact recomputation: `C_Q(2) =
626502316 < C'`, `125*105000*C' < 2^4148`, and `125*105000*C_eff <= 2^4148`
holds exactly for `Q <= 1021` (and fails at `Q = 1022`), so `C = 2^4149`
is unchanged. This matches [x7-q3-506.md](x7-q3-506.md) Sec. 5,
[x7-multi-506.md](x7-multi-506.md) Sec. 1.3 and
[x7-multi-audit-506.md](x7-multi-audit-506.md) Sec. 10.

### 1.7 Scope of the obstructions

Every negative result is labelled as an obstruction to a named method:
the `+7` descent (Prop. 2.2), the majority-of-`(u+4)`-groups shape
(Prop. 4.5), the triangle variance bound for joint patterns (Prop. 4.6),
and the direct per-candidate sparse inversion (Prop. 5.1). The note states
"no general lower bound" and "milestone 2 is not claimed" in the header
and the ledger, and the positive results are all scoped (template class,
`J = 1` single-cycle arm, pure threshold). Nothing contradicts the merged
x7 notes; the only interaction with them is the `Q`-scale remark R2
(Sec. 2).

## 2. Repairs applied

**R1 (Sec. 5(ii), case (c)): the union bound is over the `n1` training
reads.** `Cobs` is formed from the training block, and `n1 >= n/3`
(imported training split), so `n Pr >= 300L` does not give the claimed
`99/100`; it gives `1 - 3/100 = 97/100`. The base check is in fact
`3 C' 400 rho^199 > 900` (exact), which yields `n1 Pr >= 300L` and the
claimed `99/100`. The note now carries the `900` constant and names the
`n1` reads. The proposition's conclusion is unchanged.

**R2 (Sec. 5, case (c)): the `Q` scale of the part-(iv) instance.** The
`L = 400` checks (`n0 < 4^L`) are at the `C'` scale, i.e. at a fixed `Q`
with `C_eff = C'` (e.g. `Q <= 2`). At a general fixed `Q`, `N_7` uses
`C_eff`, and the part-(iv) range `N_7 <= n < 4D` is nonempty only for
`L` above a `Q`-dependent threshold; at `Q = 1021` and `L = 400`,
`N_7 > 4^L` already (exact). The note now states this scope. The cost
bound itself is unaffected.

**R3 (Sec. 2.5): the census counts `(C,W,m)` tuples.** `697690` is the
number of tuples with `S` primitive (148058 distinct `S`), not the number
of distinct words. The note now says so.

Nothing else needed repair.

## 3. Break attempts that failed

- Looking for a template pair-balanced `S` with `h > p` and singleton
  fibre over five exhaustive configurations (1281 instances, including
  `Lambda = 0`): none; every case analysis reconstructs two distinct
  fibre elements.
- Looking for `Lambda = 1`: never occurs, consistent with the proof.
- Re-deriving `Lambda` for the `L = 400` word from its runs: `3` (a
  first count that assigns the cyclic run before `T` at position 400 to
  the wrong side gives `2`; the run crossing the origin has length `401`,
  which is the note's value).
- Re-running the census with a different implementation: identical.
- Trying the `2^-u` budget with `1/15` per group: `9/128 < 1` holds with
  room; the majority constant `56/225 < 1/4` is tight only in the sense of
  Prop. 4.5.
- Trying to make `n0 < 4D` at `Q = 1021`, `L = 400`: fails
  (`N_7 > 4^L`), hence R2; at `Q = 2` it holds (`n0 = 672476617880323281226088873660308874 < 4^400`).

## Verifier

`python3 docs/research/verify_506_x7_balance_audit.py` (all checks pass;
exact integers and `Fraction`s only) checks: `[A]` the case-(b) constants
from definitions (`C'`, `Vmax`, `560 Vmax`, the three cutoffs by bisection
on both sides, the old `87381`, the majority threshold `q*`, the guard
algebra, `112/(3*560) = 1/15`, the `(P-sound)` budget, the adjacent-mean
identity, `Qmax = 1021`); `[B]` the length-14 word and the exhaustive
`352` vs `128`; `[C]` the `L = 400` word (full lag matrices, template
gaps, densities, runs and `Lambda`, Theorem 2.1, spectrum equality,
periodicity of the second element), and the family for `L = 2..8`;
`[D]` the flower-graph case analysis and the exhaustive template search
over five configurations; `[E]` the independent census with all its
refinements; `[F]` the case-(c) ingredients at `L = 400`, the `300`/`900`
base constants, `n0 < 4^L` at the `C'` scale and `N_7 > 4^L` at
`Q = 1021`.

## Ledger

**Question.** Independently audit the unmerged `x7-balance` packet for
leaf O1 of #506 at exactly `epsilon = 1/20`: the template-class
singleton-fibre exclusion at every `L >= 2` (every flower-graph case, and
that the class is neither vacuous nor circular), the explicit `L = 400`
word and its second fibre element, the census, the strengthened
single-cycle arm (variance, guard constants, `(P-sound)` at
`52500 C_eff` for every truth, `(P-complete)` at the stated threshold, the
two exact `L` cutoffs), the scheduling claims (tag 0, no new call, `Q`,
`C`), and case (c)'s cost bound and quantifiers; and to state every
obstruction no broader than proved.

**Result.** PASS with repairs R1-R3, all applied. Theorem 2.5 survived
every attempt: the class is nonempty, not circular, and 1281 exhaustive
instances over 2-, 3- and 4-letter alphabets, including all `Lambda = 0`
cases, have fibre `>= 2` by explicit reconstruction; `Lambda = 1` never
occurs. The `L = 400` word re-derives exactly (`p = 802`, `w = 401`,
`h = 1203`, `gcd = 401`, runs `401, 399, 400`, `Lambda = 3`,
pair-balanced at all 400 lags, `(A^400 T)^3` a 401-periodic second fibre
element). The census reproduces exactly (697690 tuples, 216 balanced, all
`L = 3`, 156 template, 0 singleton). The case-(b) arm's constants,
guard, soundness argument, completeness threshold and cutoffs
(`431969 / 8947844 / 8947809`) all recompute exactly, and the scheduling
claims hold (`Qmax = 1021`, `C = 2^4149`). Case (c)'s cost bound is
correct but its probability needs `n1 >= n/3` (R1: base `900`, still
`99/100`) and its part-(iv) instance is at the `C'` scale (R2). O1 stays
OPEN: general non-template pair-balanced existence at `L >= 400`,
sub-threshold truths beyond the cutoffs, and the sparse coarse stage are
all still open. No milestone completion, no general lower bound.

**Epistemic class.** Independent audit of analytical proofs modulo named
audited imports; independent exact finite computations (my verifier) as
evidence for the finite and exhaustive claims only; the functional
census is finite evidence. Repairs applied to the note are covered by my
verifier's checks of the repaired numerals, not re-audited line by line.

**Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`;
Definition P/V as in the imports; the audited imports of the note's
Sec. 1.2 at their audited scopes; `C_eff = max(C_Q(Q), C')`.

**Evidence.** This note; `verify_506_x7_balance_audit.py` (all checks
pass); reruns of `verify_506_x7_balance.py`, `verify_506_x7_multi.py`,
`verify_506_x7_multi_audit.py`, `verify_506_x7_tail.py`,
`verify_506_x7_tail_audit.py`, `verify_506_x7_q3.py` and
`verify_506_x7_q3_audit.py` (all pass on the merged branch).

**Failed approaches.** Trying to break Theorem 2.5 by exhaustive search
(no counterexample), by checking whether the two arrangements could be
rotations (the run-length multiset or the cyclic adjacency multiset
separates them), or by finding `Lambda = 1` (impossible). Trying to make
the case-(c) instance part-(iv) at `Q = 1021` (fails; R2). Trying to keep
the note's `99/100` with `n` reads while `Cobs` comes from `n1` reads
(fails without the stronger base; R1).

**Recommended next packet.** (a) A non-template pair-balanced
singleton-fibre instance at mechanism scale, or a proof beyond the
template class (e.g. flower analysis at the most frequent `(L-1)`-mer, or
a use of the support bound of Theorem 2.1 at `t = g`); (b) sub-threshold
truths at `L > 8947844`, or a training-computed exact-covariance joint
arm with an `O(nL)` variance computation; (c) a `k`-mer sketch coarse
stage with a proved eligible-list theory in the `k`-spectrum.

**Branch and commit.** `research/506-s50-x7balaudit-20261214`, based on
`origin/research/506-s50-x7bal-20261213` at `32431113` with
`origin/optimal-noisy` (`625873e1`) merged first; this note, the audit
verifier and the R1-R3 repairs to [x7-balance-506.md](x7-balance-506.md)
are committed on it (signed).

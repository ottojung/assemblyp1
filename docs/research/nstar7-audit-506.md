# Independent audit of the proportional k* >= 3 cross-length note (nstar7) (#506)

Status: **independent audit**, session 49. The auditor wrote neither the
audited note nor its verifier. Audited source, fetched from
`origin/research/506-s49-nstar7-20261211` at `d1edacd` (merge-base with
`origin/optimal-noisy` is `af312f8`; relative to it the branch adds
exactly the two files below):

* `docs/research/nstar7-cross-length-kstar3-506.md`, with
  `docs/research/verify_506_nstar7_kstar3.py`.

Context read first: the accepted notes on `main`
(`docs/research/*-506.md`), the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), and on
`origin/optimal-noisy`:
[nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md)
with [nstar5-audit-506.md](nstar5-audit-506.md),
[nstar4-audit-506.md](nstar4-audit-506.md),
`nstar3-uniform-separation-506.md` with `nstar3-audit-506.md`, and
`nstar2-separation-506.md`. Claims from those branches are cited by
branch and commit only, and re-derived where relied on.

Scope is exactly the #506 lock: `epsilon = 1/20` symmetric substitution
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`; primitive circular truths
with singleton own-length `L`-spectrum fibre, unknown length
`L <= h <= B`, `L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator receives neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, with worst-case word-RAM `O(nL)`. No other noise rate
is considered, no Lean formalization is claimed, and no milestone
completion is asserted.

Finite verifier (independent code; it imports neither shipped verifier):

    python3 docs/research/verify_506_nstar7_audit.py

It ends with `OK (76 checks)` (about six seconds). Exact rational/integer
arithmetic is used for every load-bearing comparison; the read-law KL
values are recomputed with exact integer weights and floating-point logs
and are labelled numeric evidence.

## 0. Verdict summary

Notation: `lambda = 14/15`, `h < h'`, `g = gcd(h,h')`, `h = g a`,
`h' = g b`, `gcd(a,b) = 1`, `m = h'/h = b/a`; `P_W^{(k)}` is the
length-`k` window law of `W`, `D_k = P_T^{(k)} - P_S^{(k)}`, and
`k* = min{k <= L : P_S^{(k)} != P_T^{(k)}}`.

| # | Claim (nstar7) | Verdict |
| --- | --- | --- |
| 1 | Lemma 3.1: for `k* >= 2`, `D_{k*}` has at least four nonzero entries, each of modulus `>= g/(hh')`, so `\|\|D_{k*}\|\|_1 >= 4g/(hh')` | **PASS** (Sec. 1) |
| 2 | Theorem 1: `KL(q_S\|\|q_T) >= 8 lambda^4 (28/31)^{2k*-4} g^2/(h^2 h'^2)` for proportional pairs, `k* >= 2` | **PASS** (Sec. 2) |
| 3 | Normalized form: `KL >= 32 lambda^4 (28/31)^{2k*-4}/B^4` for primitive pairs | **PASS** (Sec. 2.4) |
| 4 | Theorem 2: `g = 3`, `d = (2,1)` primitive pairs have `k* = 3` exactly and `\|\|D_3\|\|_1 = (4/3)\|c1(S)/a - c1(T)/b\| >= 4/(3ab)` | **PASS with stated repairs** (Sec. 3): add the equal-2-window-law hypothesis and `L >= 3`; the divisibility sentence must read `a \| c1(S)`, with the boundary `c1(S) = a` excluded separately |
| 5 | Sec. 5: the exact class the bound misses | **PASS** as an inequality-level classification (Sec. 4); one wording repair (`Theta(1/(a^2b^2)) = Theta(1/B^4)`) |
| 6 | Sec. 7: the sum-of-triples statistic has `Var = Omega(L^2)` on the clustered family | **PASS** for the variance bound (re-derived and re-checked, Sec. 5); the random-sign and Azuma sentences are heuristic, not proved |
| 7 | Sec. 8: numeric KL table | **PASS as labelled numeric evidence** (independently reproduced, Sec. 6); no uniform claim is made |
| 8 | Shipped verifier | **PASS** (55 checks) with the observations of Sec. 7 |

## 1. Lemma 3.1: support at the first differing level

Setup: `D = D_{k*} != 0`, and the `(k*-1)`-window laws agree. Two facts are
used.

* *Both end marginals vanish.* Summing `D` over the last coordinate gives
  `P_T^{(k*-1)} - P_S^{(k*-1)} = 0`; summing over the first coordinate
  gives the same for the last `(k*-1)` letters, which is again the
  `(k*-1)`-window law because the truths are circular.
* *Entries are multiples of `g/(hh')`.* An entry is
  `(h N_T(w) - h' N_S(w))/(h h')` with integer counts `N`;
  `h = ga`, `h' = gb`, so the entry is `(a N_T - b N_S)/(g a b)`, and
  `g/(hh') = 1/(g a b)`.

The four-entry argument is then valid: a nonzero entry `(p0,z1)` lies in a
prefix row whose sum is zero, so the row has a second nonzero entry
`(p0,z2)`; the suffix of `(p0,z1)` has zero sum over the first coordinate,
so some entry `(x',s1)` with `x' != first(p0)` is nonzero; its prefix row
has a second nonzero entry `(x',z3)`. The four entries are distinct
(different rows or different last coordinates), all nonzero, hence each
has modulus at least `g/(hh')`.

This is the step the nstar5 audit rejected at level `L`: there only the
zero one-coordinate marginals are available, and `e_{0...0} - e_{10...0}`
is a two-entry counterexample. At level `k*` the hypothesis is genuinely
stronger. For that two-entry tensor at `k = 3`, the last 2-marginal
vanishes but the first does not (checked exactly in the audit verifier),
so it is outside Lemma 3.1. The lemma is alphabet-general and needs no
singleton-fibre hypothesis.

## 2. Theorem 1: the k*-level bound

### 2.1 The exact level-k* form

Expand `K^{tensor k} = sum_J lambda^{k-|J|} (1-lambda)^{|J|} Pi_J`, where
`Pi_J` averages the coordinates in `J` (this is the same expansion as
`Pi = 11^T/4`; checked exactly in the verifier that
`K = lambda I + (1-lambda)Pi`). The term `Pi_J D` is
`(1/4)^{|J|}` times the marginal of `D` on the complement of `J`.

The complement is contained in `{1,...,k-1}` exactly when `k in J`, and
in `{2,...,k}` exactly when `1 in J`. Both marginals of `D` vanish, and
marginalizing a vanishing marginal keeps it zero, so those terms vanish.
Conversely, if `1, k not in J`, the complement contains both `1` and `k`
and no vanishing statement applies. Hence

    K^{tensor k*} D_{k*} = lambda^{k*} A^{tensor (k*-2)} D_{k*},
    A = I + (1/56) 11^T,

with the tensor on the middle coordinates and `A^{tensor 0} = 1` at
`k* = 2`. This is exact linear algebra, independently re-checked for
`k* = 3` on all four displayed families.

### 2.2 The inverse norm

`A^{-1} = I - (1/60)11^T`, since
`(I + aJ)(I + bJ) = I + (a+b+4ab)J` and `1/56 - 1/60 - 4/(56*60) = 0`.
The absolute column sums of `A^{-1}` are `59/60 + 3/60 = 31/30`. The
`l1` operator norm of a matrix is the maximum absolute column sum, and
`\|\|A^{tensor m}\|\|_{1->1} = \|\|A\|\|_{1->1}^m` (equality is attained on
a product vector). Since `v = A^{-tensor m} A^{tensor m} v`,

    \|\|A^{tensor m} v\|\|_1 >= (30/31)^m \|\|v\|\|_1.

### 2.3 Data processing and Pinsker

The first `k*` letters of the read have law `K^{tensor k*} P_W^{(k*)}`
(the channel is a product and memoryless), so their difference is
`K^{tensor k*} D_{k*}`. Marginalization is a channel, so data processing
gives `KL(q_S||q_T) >= KL(noisy k*-marginals)`, and Pinsker gives
`KL >= (1/2)\|\|.\|\|_1^2`. Combining with Lemma 3.1,

    KL >= (1/2) lambda^{2k*} (30/31)^{2k*-4} (4g/(hh'))^2
       = 8 lambda^4 (28/31)^{2k*-4} g^2/(h^2 h'^2),

using `lambda * 30/31 = 28/31`.

Every inequality points from the read law to a marginal, never the other
way. There is **no mixture-convexity step**: no `1 - rho` of a mixture is
bounded, and the affinity bridge refuted in the nstar4 audit is not used.
There is **no hidden four-nonzero-entries step** either: the only such
step is Lemma 3.1, stated and proved explicitly (and valid, Sec. 1).
The proof does not use singleton fibres, `h < h'`, or `k* >= 3`: it uses
only that both end marginals of `D_{k*}` vanish (true by minimality of
`k*` for `k* >= 2`), the `(g/(hh'))Z` lattice (true for any two circular
words of lengths `h, h'`), and `k* <= L`.

### 2.4 Normalized form and comparison

For primitive proportional survivors `g >= 2` (nstar5 Lemma 3.1, audited)
and `h h' <= B^2`, so `g^2/(h^2h'^2) >= 4/B^4` and
`KL >= 32 lambda^4 (28/31)^{2k*-4}/B^4`.

At `k* = 2` this is `8 lambda^4 g^2/(h^2h'^2)`, exactly nstar5
Proposition 5.2. Against the audited general bound
`2 (28/31)^{2L} g^2/(h^2h'^2)`, the ratio is
`4 lambda^4 (28/31)^{2k*-4-2L} >= 4 lambda^4 (28/31)^{-4} ~= 4.56`,
so it is stronger for every pair (and exponentially stronger when
`k* << L`). The arithmetic `8 lambda^4 = 307328/50625`,
`32 lambda^4 = 1229312/50625`, `4 lambda^4 (28/31)^{-4} ~= 4.56`,
`32 lambda^4 (28/31)^2 ~= 19.81`, `72 lambda^4 (28/31)^2 ~= 44.57` and
the Theorem 2 constant `8 lambda^4 (28/31)^2/9 ~= 0.550` is checked
with exact rational brackets in the audit verifier.

## 3. Theorem 2: the `g = 3`, `d = (2,1)` structure

### 3.1 What is correct

Assume `P_S^{(2)} = P_T^{(2)}` (see the repair below) and
`c_S = a d`, `c_T = b d`, `d = (2,1)`. Then `b n_S(xy) = a n_T(xy)`,
`gcd(a,b) = 1`, so `n_S = a e`, `n_T = b e` with `e` a nonnegative integer
matrix of row and column sums `(2,1)`. Writing `e_XX = t` gives
`e = [[t,2-t],[2-t,t-1]]`, nonnegativity forces `t in {1,2}`, and since both
letters occur in a circular word both off-diagonal transitions occur, so
`t = 1` and `e = [[1,1],[1,0]]` (loop at `X` plus the two-cycle
`X -> Y -> X`; no `YY`). This is re-derived and re-checked.

The length-3 counts with `c1 = #{YX-gaps of size 1}` are
`YXY = XXX = c1`, `XXY = YXX = a - c1`, `XYX = a`, all others zero
(one checks each gap type: a gap of size `j` contributes `max(j-2,0)`
`XXX`, one `XXY` and one `YXX` iff `j >= 2`, one `YXY` iff `j = 1`, and
one `XYX` per `Y`). Hence the 3-window laws agree iff
`c1(S)/a = c1(T)/b`, and `||D_3||_1 = (4/3)|c1(S)/a - c1(T)/b|`
(the four differing patterns each contribute `(1/3)|\Delta|`).

### 3.2 The three repairs

**(R1) Hypothesis.** The statement must assume `P_S^{(2)} = P_T^{(2)}`.
Without it `k* = 2` (the one-window laws already agree by proportional
compositions), so "`k* = 3` exactly" is false as literally stated. In the
#506 context `d = (2,1)` is the structure of the `k* >= 3` case (the
nstar5 note derives it under equal 2-spectra), so this is a statement
gap, not a new mathematical obstruction.

**(R2) Range.** `k* = 3` requires `L >= 3`. If `L = 2` and the 2-window
laws agree then `q_S = q_T`. Exhaustive binary search for `h <= 12` finds
no cross-length pair of primitive singleton-fibre words with equal
2-window laws, and `S = 100`, `T = 101000` shows the equal-2-law
`d = (2,1)` structure exists at `L = 2` but `T` is not singleton-fibre
(checked in the audit verifier). This is finite evidence that `L = 2` is
empty in the class, not a proof; the theorem should state `L >= 3`.

**(R3) Divisibility.** From `c1(S)/a = c1(T)/b`, i.e.
`b c1(S) = a c1(T)`, and `gcd(a,b) = 1`, one gets `a | c1(S)` and
`b | c1(T)`, **not** `b | c1(S)` as the note says (arithmetic
counterexample: `a = 3`, `b = 4`, `c1(S) = 3`, `c1(T) = 4` satisfies the
equation but `4` does not divide `3`). The conclusion still follows:
`0 <= c1(S) <= a`, so `a | c1(S)` gives `c1(S) in {0,a}`; `c1(S) = a`
would make all `a` gaps equal to `1`, summing to `a != 2a`, so
`c1(S) = 0`. Then all gaps are at least `2` and sum to `2a`, so all are
`2` and `S = (YXX)^a`; likewise `T = (YXX)^b` with `b >= 2` is
imprimitive, a contradiction. Thus the 3-window laws differ and
`k* = 3`.

The lower bound `||D_3||_1 >= 4/(3ab)` from integrality
(`b c1(S) - a c1(T)` is a nonzero integer) is correct.

### 3.3 A precision remark

The closing sentence "the bound is `Theta(1/(a^2b^2)) = Theta(1/B^4)`"
is loose: `B` is only an upper bound and may be much larger than
`h' = 3b`, so `1/(a^2b^2)` is at least a constant times `1/B^4`, with an
extra `(b/a)^2` factor. That is exactly why the note's Sec. 6 exact
reading allows larger `L` when `b >> a`; the factor `L` is genuinely the
only missing ingredient only in the regime `L >> (b/a)^2` (up to the
constant `c`).

## 4. Section 5: the exact missed class

The condition

    L <= (8 lambda^4/c) (28/31)^{2k*-4} g^2 B^4/(h^2 h'^2)      (*)

is exactly "Theorem 1 implies `KL >= c L/B^4`", by rearrangement of the
proved inequality. It is not a condition on the true `KL`, and the note
says so explicitly: a "missed" pair is one for which Theorem 1 does not
prove the target, not one that violates it. The normalized reading uses
`g >= 2`, `hh' <= B^2` and gives the threshold
`(32 lambda^4/c)(28/31)^{2k*-4}` (`19.81/c` at `k* = 3`); the
`g = 3` family reading gives `(44.57/c)(b/a)^2` since
`g^2 B^4/(h^2h'^2) = 9 b^2/a^2` at `B = 3b`. All these numbers are
reproduced exactly.

## 5. Section 7: the variance obstruction

For the clustered family (`b = a + 2`, `a` odd, `x = (a+1)/2` gaps of
size 1 in `S`, `y = (a+3)/2` in `T`), `b x - a y = 1`, so
`Delta = 1/(ab)` (checked exactly). `F` counts `YXY` triples in the noisy
read. The conditional mean `E[F|X]` over a uniform clean start `X` is a
sum of per-position probabilities `P(noisy YXY | clean triple)`, which
are exact products of channel entries.

Re-derived:

* alternating starts: a clean `YXY` triple contributes at least
  `(19/20)^3`, and `L-2` positions contain at least `(L-3)/2` `Y`-starts,
  so `E[F|X] >= (19/20)^3 (L-3)/2`;
* sparse starts: every clean triple has at most one `Y` (consecutive `Y`s
  are at least `4` apart), so
  `P(noisy YXY) <= (1/60)(19/20)^2 = 361/24000 < 0.016`
  (the maximum is attained on `YXX`/`XXY`);
* each start class has probability at least `1/4` when `a >= 8L`, and the
  two conditional means differ by at least `L/4` for `L >= 8`;
* hence `Var_{q_T}(F) >= Var(E[F|X]) >= L^2/256` (law of total variance;
  two-point bound with mass `1/4` each).

At `a = 81`, `b = 83`, `L = 9` the exact values are a conditional-mean gap
of `2.51 >= 9/4` and `Var(E[F|X]) = 1.925 >= 81/256`, consistent with the
note's `Var(F)/L^2 ~= 0.025 > 0.02` at `L = 9`. The mean difference is
`(L-2) O(Delta) = O(L/(ab))`, so the mean-to-standard-deviation ratio is
`O(1/(ab))`: the first two moments of `F` lose the factor `L`. That much
is proved.

The sentences about random signs (`O(L)` expected variance, `sqrt(L)`
mean) and about the Azuma variance proxy ("one revealed letter can move
the posterior by `O(L)`") are informal explanations of why those repairs
do not obviously work. They are not proved and should be read as
heuristics; the note's verdict does not rest on them.

## 6. Numeric evidence and the absence of a uniform claim

The four read-law `KL` values (`0.00140740985`, `0.000206305267`,
`0.000499905804`, `0.000654076107`) and the ratios
(`238.44`, `361.10`, `1618.8`, `1647.3`) were independently recomputed by
the auditor's own grouped-pattern code (exact integer weights
`sum_x 57^{matches}`, floating-point logs) and agree with the note's
table. They are labelled numeric evidence in both the note and the
verifier: no certified brackets are claimed for them, while the Pinsker
bound from the exact noisy 3-marginal is exact and exceeds Theorem 1's
bound in every row.

The note makes no uniform claim. Its status line, table, Sec. 9 and
ledger all say `(US)` is open, no counterexample was found, and the
`(US)`-might-hold statement is an explicitly labelled unproved
conjecture. The four tested families are not claimed to be exhaustive,
and class membership at the displayed parameters is a finite check.

## 7. The shipped verifier

`verify_506_nstar7_kstar3.py` runs to `OK (55 checks)` and checks the
support/lattice, the exact identity `K^3 D_3 = lambda^3 A_2 D_3`, the
inverse norm, the Pinsker bound, `k* = 3`, `Delta = 1/(ab)`, the
`e`-enumeration, singleton fibres by Eulerian DFS, and the numeric KL
table. Observations:

* The DFS counts Eulerian circuits of the order-`(L-1)` de Bruijn graph
  starting at a rarest `L`-mer, capped at `mp+1`; each rotation class
  contributes exactly `mp`, so `count == mp` is the correct singleton
  test. An independent memoised count (different algorithm) reproduces
  `1/1` for the three displayed families.
* The `D_3` tensor is filled only on binary patterns. This is complete for
  the displayed binary words: every position lies in some window, so any
  DNA word with the same spectrum is binary.
* The KL values use exact integer weights but floating logs; the
  verifier's `KL > Pinsker` assertion is a consistency check, not a
  proof.
* The DFS self-test is a single case; it is not a proof of the DFS, but
  the independent count above covers the displayed instances.

## 8. Dependencies and scope

All statements here are pure pair statements about `KL` and need no
pre-filter event. Where the note speaks of survivors, proportionality is
the imported pre-filter conclusion; this audit does not re-open that
dependency. No claim here changes the #506 goal, considers another noise
rate, or asserts milestone 2 completion. The audited branch was not
edited.

## 9. Evidence

`python3 docs/research/verify_506_nstar7_audit.py` checks, independently
of the shipped verifier:

* the channel algebra, `A A^{-1} = I`, `||A^{-1}||_1 = 31/30`,
  `lambda * 30/31 = 28/31`, and the constants `8 lambda^4`,
  `32 lambda^4`;
* Lemma 3.1 on four explicit `k* = 3` pairs: both end marginals, at least
  four support points, the `(g/(hh'))Z` lattice, and
  `||D_3||_1 = 4g/(hh')`; the contrast two-entry tensor `e_{000}-e_{100}`
  (last 2-marginal zero, first not);
* the exact identity `K^3 D_3 = lambda^3 A_2 D_3`,
  `||A_2D_3||_1 >= (30/31)||D_3||_1`, and
  `Pinsker(noisy 3-marginal) >=` Theorem 1's bound on all four pairs;
* the `e`-matrix enumeration, the divisibility repair
  (`a | c1(S)`, `b | c1(T)`; the note's `b | c1(S)` disproved
  arithmetically), and 5442 small primitive `g = 3` equal-2-spectrum
  pairs with `k* = 3`, `Delta >= 1/(ab)` and
  `||D_3||_1 = (4/3)Delta`;
* the `L = 2` finite exclusion (no cross-length equal-2-law primitive
  singleton-fibre binary pair with `h <= 12`) and the `100`/`101000`
  example where the longer word is not singleton-fibre;
* the variance obstruction at `a = 81`, `b = 83`, `L = 9`: start-class
  probabilities, the alternating lower and sparse upper conditional-mean
  bounds, the gap `>= L/4`, `Var(E[F|X]) >= L^2/256`, and the sparse
  maximum `361/24000 < 0.016`;
* the independent recomputation of the four numeric KL values and
  ratios.

All-parameter statements rest on the analytic re-derivations of
Secs. 1-5; finite checks are labelled as such.

## Ledger

* **Question.** Independently audit the nstar7 proportional `k* >= 3`
  cross-length note: the bound
  `KL >= 8 lambda^4 (28/31)^{2k*-4} g^2/(h^2h'^2)`, the `g = 3`,
  `d = (2,1)` structure with `k* = 3`, the exact missed class, the
  `Theta(L^2)` variance obstruction, and the numeric evidence labels.
* **Result.** Theorem 1 and Lemma 3.1 pass by an independent
  re-derivation: the exact `k*`-level form, the `31/30` inverse norm,
  data processing in the correct direction, and Pinsker, with no
  mixture-convexity or hidden four-entry step (the four-entry step is
  explicit and valid because both end marginals vanish at level `k*`).
  Theorem 2 passes after repairs: the equal-2-window-law hypothesis and
  `L >= 3` must be stated, and the divisibility reads `a | c1(S)`
  (with `c1(S) = a` excluded by the gap sum), not `b | c1(S)`. The
  missed-class classification is exact at the inequality level and is
  not a counterexample claim. The variance obstruction is re-derived and
  re-checked at `a = 81`, `L = 9`; its random-sign/Azuma remarks are
  heuristic. The numeric KL table is reproduced independently and is
  evidence only; `(US)` remains open with no uniform claim.
* **Epistemic class.** Independent analytical audit with exact finite
  verification; two proved analytical bounds re-derived; one theorem
  repaired at the statement/proof level; one heuristic subsection
  relabelled; the uniform question explicitly open.
* **Assumptions.** Exactly `epsilon = 1/20` as above; primitive
  circular singleton-fibre truths; `L <= h < h' <= B`, `L >= 2`;
  common read length `L`; proportional compositions; `k* >= 3` context
  (Theorem 1 is proved for `k* >= 2`).
* **Evidence.** `verify_506_nstar7_audit.py` (ends `OK (76 checks)`);
  the shipped `verify_506_nstar7_kstar3.py` (`OK (55 checks)`); exact
  rational read laws and the numeric-log KL table.
* **Failed approaches.** Refuting Theorem 1 (no counterexample; every
  step valid); finding a singleton-fibre `L = 2` pair with equal
  2-window laws (none for binary `h <= 12`, no proof); validating the
  note's `b | c1(S)` step (it is false); extending the sum-of-triples
  statistic (variance `Theta(L^2)`); giving a uniform `L/B^4` proof
  (none found).
* **Recommended next packet.** Prove a singleton-fibre stability
  statement at level `L` usable for a component argument (as the note
  proposes), or exhibit a class pair with `KL = o(L/B^4)`; in parallel,
  settle whether equal 2-window laws are possible for singleton-fibre
  cross-length pairs at `L = 2`.
* **Branch and commit.** `research/506-s49-ns7audit-20261211`; commit
  recorded in the branch history. The audited branch
  `research/506-s49-nstar7-20261211` at `d1edacd` was not edited.

# Count-one witness profiles at exactly 5% noise: a placement criterion and a de Bruijn obstruction (#506)

Status: **independently audited analytical note with finite exact checks**
(audit of `50036d6`, report and repairs in commit `c43083c`, 2026-12-11:
Lemma 1, Theorem 1's accounting and Theorem 2 confirmed; Theorem 1 made
length-blind, the profile search replaced by a scale scan, and the dense
remark corrected: the de Bruijn truth is dense-covered for `L >= 6`. Theorem 1
certifies the length only; genome recovery for general `B > L` is not
supplied). SubQ Savant
1.4 Free (managed agent identity), 2026-12-11 UTC. Issue #506, milestone 2,
at exactly 5% symmetric substitution noise.

This note is complementary to the near-full coverage and dense-prefix
audits: it studies the general branching regime `B > L` well outside the
near-full band. A dense `4^L` table is affordable there once `4^L <= n`;
the dense-table certificate's sample bound still carries `V^L`, but the
de Bruijn truth of Theorem 2 does satisfy the dense conditions of the
dense-prefix candidate for `L >= 6` (Section 5). This note therefore
studies the count-one witness route, not the claim that no other route
applies. It does **not** assume a short-marker existence premise. It
proves a precise sufficient criterion for a low-variance count-one
witness and gives a de Bruijn obstruction showing that the criterion
cannot be made uniform from the benchmark promises alone. It is **not** a
uniform minimax theorem, **not** a solution of the 5% milestone, and
includes **no Lean formalization**.

## 1. Summary

Use the benchmark of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
primitive circular DNA genomes of unknown length `G >= L >= 2` with a
singleton own-length `L`-spectrum fibre, observed through `n` oriented iid
uniform-start reads of common length `L` with independent 5%
substitutions. The estimator is length-blind.

* **Sufficient criterion (Theorem 1).** If some labelled pattern `P` on
  `r` distinct positions of a read has cyclic count one, span `d`, and
  `m = L - d` placements, then the placement-averaged inverse statistic
  is unbiased for `1/G` with variance at most
  `r^2 alpha^(2r)/m + 1/m^2`. For fixed `r` and `m = Omega(L)` this yields
  a deterministic guarded length estimator with `O(G^4 t/L)` reads and
  `O(nL)` work, namely the benchmark scale `B^4 t/L` when `B >= G`.
* **Obstruction (Theorem 2).** For every `L >= 11` there is a truth in the
  target class, a de Bruijn sequence of order `L-1` with `G = 4^(L-1)`,
  that is primitive, singleton-fibre, balanced, and has every `L`-mer of
  count one, yet every count-one pattern with span at most `L-2` has
  degree at least `L-1`. Thus a bounded-degree count-one witness must
  have `m = 1` (no placement averaging), for which the sufficient count
  is `O(G^4 t)`, a factor `L` above `B^4 t/L`. For `L >= 11` no member
  of the degree-at-most-three, span-`9L/10` marker family of
  [gap-elimination-markers-506.md](gap-elimination-markers-506.md) is
  count one on this truth.

The de Bruijn obstruction is a counterexample to the *route*, not to the
kernel count-one theorem: on that truth every `L`-mer is count one. It
does not show that `N*` is larger than the known lower bound; it shows
that this witness route does not certify constant competitiveness from
that bound.

## 2. Model and inverse statistics

The 5% channel is `K(a,a)=19/20` and `K(a,b)=1/60` for `a != b`. Its
inverse is `M(a,a)=59/56 = alpha` and `M(a,b)=-1/56`. Put

    V = E[M(a,Y)^2 | clean a] = 3307/3136,
    U = E[M(a,Y)^2 | clean b, b != a] = 59/3136,

so `alpha^2 = 3481/3136 > V > 1 > U`. These are the constants of
[dense-split-certificate-506.md](dense-split-certificate-506.md) §2, and
the identity `K M = I` is exact.

A **pattern** is a labelled partial window
`P = ((d_1,a_1),...,(d_r,a_r))` with distinct offsets
`0 <= d_1 < ... < d_r <= L-1`. Its **degree** is `r`, its **span** is
`d_r - d_1`, and its **cyclic count** is

    c(P) = #{ x in Z_G : S[x+d_i] = a_i for all i }.

Define the inverse statistic

    X_P(Y) = prod_i M(a_i, Y[d_i]),        |X_P| <= alpha^r.

Unconditionally on the latent start, `E X_P = c(P)/G`.

Write offsets modulo a common shift so that `d_1 = 0` and `d = d_r`.
There are `m = L - d` shifts `j` with `j+d_i` in `[0,L-1]` for every `i`.
The **placement average** is

    Z_P(Y) = (1/m) sum_{j=0}^{m-1} X_{P+j}(Y),

where `P+j` is the pattern with offsets `d_i+j` and the same letters.
Cyclic stationarity gives `c(P+j) = c(P)`, hence `E Z_P = c(P)/G`.

## 3. Sufficient structural criterion

**Lemma 1 (placement moments).** If `c(P) = 1`, then

    Var(Z_P) <= r^2 alpha^(2r)/m + 1/m^2.                      (1)

*Proof.* Condition on the latent start `s`. For a shift `j`, the
conditional mean of `X_{P+j}` is one if the clean length-`L` window `W_s`
matches `P+j`, and zero otherwise. Since `P` has count one, at most one of
the `m` shifts can match for a fixed `s`; hence the conditional mean of
`Z_P` lies in `{0,1/m}` and its variance is at most `1/m^2`.

For the noise part, two summands at shifts `j,j'` share a coordinate only
when `j+d_i = j'+d_{i'}` for some `i,i'`. For fixed `j` there are at most
`r^2` such `j'` including `j=j'`. Each summand is bounded by `alpha^r`,
so each covariance is at most `alpha^(2r)`. Thus the conditional variance
of the average is at most `r^2 alpha^(2r)/m`. The law of total variance
adds the variance of the conditional mean, giving (1). `square`

**Theorem 1 (low-variance witness implies benchmark-scale length).**
Suppose an independent block fixes a pattern `P` with `c(P)=1`, degree
`r <= R`, and placement count `m >= eta L`, where `R` and `eta > 0` are
fixed design constants. Let `U` be the largest integer in `[L, n]` with
`C0 U^4 t <= nL`, where `C0` is a fixed sufficiently large constant
depending only on `R`, `eta` and the fixed channel (this is computable
from `n, L, t`, as in
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §2).
Then there is a deterministic guarded length-blind estimator with
`O(nL)` bounded-word work on every input that returns `G` with
probability at least `1 - 2^(-t)` whenever

    n >= C_R,eta  G^4 t / L,                                        (2)

and in particular under the benchmark scale `n >= C B^4 t / L` when
`B >= G`. No length ceiling is supplied to the estimator: `U >= G`
follows from (2) once `C_R,eta >= C0`.

*Proof sketch.* By (1),
`Var(Z_P) <= W/L` with `W = R^2 alpha^(2R)/eta + 1/eta^2`.
Choose `C0 >= (t+4) 2^14 W / t`, so `g = t+4` disjoint groups of
`N = 2^14 W U^4 / L` reads fit in `n` by the definition of `U`; if no
such `U >= L` exists, return `A^L`. Chebyshev at tolerance
`1/(16U^2)` gives per-group failure at most `1/64`, because
`Var(Z_P)/(N/(256U^4)) <= 256 W/(2^14 W) = 1/64`. On a successful group,
`|z - 1/G| < 1/(16U^2) <= 1/(16G^2)` (using `U >= G`), so

    |1/z - G| = G^2 |z-1/G| / (|z| G)
             <= (1/16) / (1 - 1/(16G)) < 1/8 < 1/2.

Hence rounding `1/z` to the nearest integer returns `G`. Majority over
the `g` independent group outputs fails with probability at most
`2^g (1/64)^(g/2) = 2^(-2g) <= 2^(-t-4)`. Evaluating `Z_P` costs `O(rL)`
per read, hence `O(nL)` total for fixed `R`. `square`

**Corollary 1 (profile form).** If a count-one `L`-mer `w` has a labelled
subpattern `P` of degree `r <= R` and span `d <= (1-eta)L` with `c(P)=1`,
then Theorem 1 applies. The span condition is exactly `m >= eta L`.

This is the precise structural criterion: a count-one pattern of
**bounded degree** and **linear placement count**. Neither condition is
supplied by the kernel count-one theorem, which guarantees only a
count-one `L`-mer (degree `L`, span `L-1`, `m=1`).

## 4. Witness profiles and profile search

For `eta in (0,1)` define the **witness profile**

    r_eta(S,L) = min { r : some pattern of degree r, span <= (1-eta)L
                         has cyclic count one },

with value `infinity` if there is none. Corollary 1 says that a bounded
`r_eta` gives the benchmark-scale witness. In the other direction, if the
profile is large, a search over patterns must pay for it.

A length-blind profile search enumerates patterns in increasing degree.
At degree `r` and span cap `s = floor((1-eta)L)` there are at most

    K_r <= sum_{j<=r} binom(L,j) 4^j <= (4eL/r)^r

patterns. To select one without knowing `G`, take `U` as in Theorem 1
(so `U >= G` under (2)) and scan the scales `V = L (5/4)^j <= U`
downward from the largest, using fresh reads at each scale. At scale `V`
run one halving round of
[gap-elimination-markers-506.md](gap-elimination-markers-506.md) §2 with
`u = 1/(16V)` and test an empirical mass `z` by
`11/(16V) <= z <= 5/(4V)`; at the first scale with a passer, keep the
passers (capped at `ceil(k/2)` in a fixed order) and finish the remaining
halving rounds there. A count-one arm has mass `1/G` and passes exactly
for `V` in `[11G/16, 5G/4]`; an arm of count `c >= 2` has mass `c/G` and
passes only for `V` in `[11G/(16c), 5G/(4c)]`, which lies below `5G/8`;
a zero arm never passes. The grid has a point in `[G, 5G/4]`, and nothing
passes above `5G/4`, so the first passer scale is in `[G, 5G/4]`, where
every passer is count-one. The scan costs `O(R^2 U^2 t)` reads in total
(a geometric sum) and `K_r R^2 U^2 t` statistic evaluations, which is
`O(nL)` whenever `K_r R^2 <= U^2` (for example the degree-two family
`K_r = O(L^2)`); larger profiles pay the exponential search cost. Once a
candidate is selected, Theorem 1 certifies it on fresh reads. Thus the
route is complete but its work is exponential in the profile:
`K_{r_eta}` can be as large as `L^(L-1)`.

No short-marker existence is assumed anywhere. The profile is an exact
property of the truth; the open question is whether the benchmark
promises force it to be bounded.

## 5. De Bruijn obstruction

Let `sigma >= 2` and `k >= 1`. A cyclic de Bruijn sequence of order `k`
over a `sigma`-letter alphabet is a circular word `S` of length
`G = sigma^k` in which every `k`-mer occurs exactly once.

**Theorem 2.** Fix `sigma >= 2`, `k >= 1`, `L = k+1`, and let `S` be a
de Bruijn sequence of order `k`. Then:

1. `S` is primitive, and its own-length `L`-spectrum fibre is a
   singleton (up to rotation).
2. Every letter occurs `sigma^(k-1)` times.
3. For every pattern `P` with degree `r` and span at most `k-1`, the
   cyclic count is exactly `sigma^(k-r)`.
4. Consequently every count-one pattern of degree at most `k-1` has
   span exactly `k = L-1`, hence `m = 1`.

*Proof.* (1) Every `k`-mer occurs once, so no nonzero period can be
proper: a period `p` would make the `k`-mer at `x` equal the one at
`x+p`. The `L`-spectrum consists of `G` distinct words, each of count
one. Its de Bruijn graph on `(L-1)=k`-mers is exactly the Hamiltonian
cycle traced by `S`: every vertex has outdegree one and indegree one, and
the cycle covers all vertices. A directed cycle has a unique Euler
circuit up to rotation, so any length-`G` word with the same `L`-spectrum
is a rotation of `S`.

(2) The `G` `k`-mers of `S` are exactly the `G` possible `k`-mers, so
at any fixed coordinate each letter occurs in `sigma^(k-1)` of them.
Summing over the `G` start positions counts each letter of `S` exactly
`sigma^(k-1)` times.

(3) Since the span is at most `k-1`, all offsets fit in some `k`-window
`[u,u+k-1]`. Occurrences of `P` are in bijection with `k`-mers matching
`P` at its `r` fixed coordinates. Exactly `sigma^(k-r)` `k`-mers do, and
each occurs once.

(4) A pattern of degree `r <= k-1` and span at most `k-1` has count
`sigma^(k-r) >= sigma > 1`. Hence a count-one pattern of degree at most
`k-1` cannot have span at most `k-1`; since the span is at most `L-1=k`,
it equals `k`, giving `m = L-k = 1`. `square`

**Corollary 2.** Take the DNA alphabet `sigma = 4`, so `G = 4^(L-1)` and
`B = G > L`.

* For `L >= 11`, `floor(9L/10) <= L-2 < L-1 = k`, so every pattern in the span cap of
  [gap-elimination-markers-506.md](gap-elimination-markers-506.md) has
  span below `k`. Hence every count-one pattern in that cap has degree at
  least `L-1`; in particular the degree-at-most-three marker family of
  that note contains no count-one pattern on this truth.
* Every count-one pattern of degree below `L-1` has `m = 1`. For such a
  pattern, Theorem 1 gives no `1/L` averaging: its sufficient count is
  `O(alpha^(2r) G^4 t)` (using the trivial bound `Var(X_P) <= V^r`), and
  for bounded `r` this is `O(G^4 t) = O(B^4 t)`.
* Any count-one pattern with span at most `L-2` has degree at least
  `L-1`; when `L <= 20`, the length-`k` prefix attains degree `L-1` with
  `m = 2`, and its variance bound is
  `(L-1)^2 alpha^(2(L-1))/2 + 1/4`, exponential in `L`.

The truth is balanced, so the bounded-defect route
([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md))
does not apply. It is far outside the near-full band, and the all-length
filtered route's separation condition fails (every one-letter variant of
a window is again a window of a de Bruijn sequence). The dense-table
certificate of [dense-split-certificate-506.md](dense-split-certificate-506.md)
does apply, but its sample bound is `C[4^L + t G^4 V^L]`: the `4^L`
table term is negligible for this `G`, while the `V^L` factor is
exponentially worse than `G^4`. However, this truth is in the dense
regime of the dense-prefix candidate: with `K = ceil(L sqrt(V^L))` one
has `G >= 64K` for every `L >= 6` and `G^4 >= 4^L K^2` (indeed
`G^4 >= 4^L K L`) for every `L >= 2`, because `G = 4^(L-1)` and
`K <= L V^(L/2) + 1`. That route therefore covers this truth at
benchmark scale. The de Bruijn obstruction rules out the count-one
witness route, not every dense route.

## 6. Accounting against the `B^4 t/L` benchmark

The known unrestricted lower bound (for the adjacent one-`C` truths) is

    N*(B,L,delta) >= c B^4 t / L,   delta = 2^(-t),

as re-derived in
[gap-elimination-markers-506.md](gap-elimination-markers-506.md) §6 and
[sparse-dense-audit-506.md](sparse-dense-audit-506.md) §5.2. On the de
Bruijn truth `B = G = 4^(L-1)`.

| route | witness degree | placements `m` | sufficient reads |
|---|---|---|---|
| Theorem 1, bounded degree and `m = Omega(L)` | `O(1)` | `Omega(L)` | `O(G^4 t/L)` |
| de Bruijn, any bounded-degree count-one pattern | `O(1)` | `1` | `O(G^4 t)` |
| de Bruijn, short-span count-one pattern (exists for `L <= 20`) | `>= L-1` | `2` | `exp(Theta(L)) G^4 t/L` |
| dense certificate | `L` | `1` | `C[4^L + t G^4 V^L]` |

Thus on this truth the count-one witness route can certify at best the
fourth row's `G^4 t`, a factor `L` above the benchmark scale. The table is
a statement about these sufficient bounds, not about the true minimax
threshold: the lower bound `c B^4 t/L` may be loose for this truth, and no
claim is made that `N*` equals either entry.

## 7. Finite exact checks

Run

    python3 docs/research/verify_506_count_one_witness.py

The verifier uses exact integer and `Fraction` arithmetic only. It checks:

* `K M = I` and the exact constants `V=3307/3136`, `U=59/3136`,
  `alpha=59/56`;
* for de Bruijn sequences with `(sigma,k) = (2,3),(2,4),(3,2),(4,2)`: the
  length `sigma^k`, uniqueness of every `k`-mer and `L`-mer, primitivity,
  balanced letter counts, and the count identity `c(P)=sigma^(k-r)` for
  all patterns of degree at most `min(k,4)` with span below `k` (145
  exact pattern cases), as well as absence of short count-one patterns of
  lower degree (96 cases);
* singleton spectra exhaustively for all `2^8`, `2^16` and `3^9` words in
  the three small de Bruijn cases (85,475 words total), and the directed
  cycle graph for `(sigma,k)=(4,2)`;
* the placement variance bound (1) on a full noisy enumeration of the
  exact DNA 5% channel for `G=4`, `L=2` (24 pattern cases);
* reciprocal rounding `round(1/z)=G` for `2 <= G < 400` at both signs of
  the error `1/(16G^2)` (398 cases);
* the cost arithmetic `m=L-d`, including `m=1` at span `L-1`.

Recorded output:

    count-one witness checks: channel_constants=1, channel_inverse=16,
    cost_arithmetic=37, debruijn_cycle_graph=1,
    debruijn_no_short_count_one=96, debruijn_pattern_counts=145,
    debruijn_structure=4, reciprocal_rounding=398,
    singleton_exhaustive_cases=3, singleton_exhaustive_words=85475,
    variance_bound=24
    ALL CHECKS PASSED

The verifier does **not** check the Chebyshev union constants, the
selection lemma, or any asymptotic guard; those are analytical steps in
this note and in the cited gap-elimination note. It is finite evidence,
not an independent proof and not an end-to-end noisy simulation.

## 8. Independent audit record

Auditor: SubQ Savant 1.4 Free (managed agent identity), independent of the
note's author. Audited head `50036d6` on
`research/506-count-one-witness-profiles-20261211`, 2026-12-11 UTC.

**Re-derived.** Lemma 1 (the conditional mean lies in `{0,1/m}`, at most
`r^2` overlapping placements per summand, each covariance at most
`alpha^(2r)`, law of total variance); the Chebyshev constant
`256/2^14 = 1/64`; the reciprocal rounding margin
`(1/16)/(1-1/(16G)) < 1/2`; the majority bound `2^(-2(t+4))`; and all
parts of Theorem 2 (primitivity from uniqueness of the `k`-mers, the
single Hamiltonian de Bruijn cycle and its unique Euler circuit,
balancedness, `c(P)=sigma^(k-r)` for span below `k`, and the resulting
`m=1` conclusion).

**Corrections applied.**

1. Theorem 1 assumed a supplied ceiling `U >= G` (for example `U = B`),
   which contradicts the length-blind benchmark (the estimator receives
   neither `G` nor `B`). It now derives `U` from `n, L, t` as in
   [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
   §2.
2. Section 4's "minimum positive mass" selection was not well defined
   without a mass scale: a true zero arm has a positive empirical mean.
   It is replaced by a downward scale scan that finds a count-one arm
   without knowing `G`.
3. Section 5 said the dense-table cost is exponentially worse than
   `G^4` in both `4^L` and `V^L`; `4^L` is in fact exponentially smaller
   than `G^4 = 4^(4L-4)`, only `V^L` is worse. It also implied no dense
   route applies to the de Bruijn truth; that truth satisfies the
   dense-prefix conditions for `L >= 6` (Section 5).

**Independent finite checks.**
`verify_506_count_one_witness_audit.py` rechecks, with independently
written code and exact arithmetic: the channel constants; the placement
variance bound on small full noisy enumerations; de Bruijn structure and
pattern counts on independently constructed cycles (including cases not
in the note's verifier); exhaustive singleton spectra; the dense-prefix
inequalities for `L <= 120`; the scale-scan separation; finite evidence
for degree-2 count-one pairs in the near-full sparse Bernoulli family;
and reciprocal rounding. The note's own
`verify_506_count_one_witness.py` passes unchanged.

**Not checked.** The Chebyshev union constants are re-derived by hand,
not machine-checked; the scale-scan work accounting is asymptotic; and
the note certifies only the length `G`, not the genome.

## 9. Limitations and open work

* This note is not independently reviewed. It proves analytical statements
  with finite exact supplements, not Lean theorems.
* The de Bruijn obstruction refutes only the uniform derivability of a
  bounded-degree, linear-placement count-one witness from the benchmark
  promises. It does not classify all singleton-fibre truths, and it does
  not show that every such truth has a bad witness profile.
* The profile search of §4 is specified at the level of its pattern
  family, scale scan and cost; its detailed selection constants and
  word-RAM guards are inherited from the gap-elimination schedule.
* No lower bound on `N*` beyond the cited `B^4 t/L` is claimed. Whether the
  de Bruijn family is actually harder than that bound, or whether another
  witness (not a partial pattern) achieves `1/L` averaging, remains open.
* Theorem 1 certifies the length `G` only; genome recovery at general
  `B > L` is not supplied by this note.
* No Lean result, manuscript claim, or uniform 5% competitiveness theorem
  is proposed.

## 10. Related records

* [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) --
  controlling benchmark and scope lock.
* [gap-elimination-markers-506.md](gap-elimination-markers-506.md) --
  short count-one markers, the shared-block selection lemma, and the
  adjacent-length lower bound.
* [dense-split-certificate-506.md](dense-split-certificate-506.md) --
  inverse-channel constants and dense-table certification.
* [sparse-dense-audit-506.md](sparse-dense-audit-506.md) -- dense-rate
  comparison and the `B^4 t/L` lower-bound accounting.
* [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
  -- arbitrary-length sparse-defect route.
* [filtered-all-lengths-506.md](filtered-all-lengths-506.md) -- all-length
  rare-filter route under a bounded local ambiguity premise.
* [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md) --
  near-full rotation-ambiguity companion.

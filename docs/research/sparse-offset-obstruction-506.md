# Sparse-offset obstructions for full-length 5% noisy assembly

Issue #506, milestone 2. Analytical candidate note, 2026-12-10. No Lean
formalization accompanies this note.

**Status.** This is a reviewed analytical partial result. Every section has
now been reviewed as itemized under "Review status by section" below (with
the remaining gaps stated there); it is not a Lean-formalized proof and no
independent formal proof is claimed. It studies
deliberately restricted access models and one raw-coordinate accounting
model. It does **not** solve the 5% noisy assembly milestone, does **not**
prove a superlinear-time impossibility, and does **not** establish an
optimal estimator. Its purpose is to discriminate sparse low-order moment
schemes from genuinely simultaneous processing of a full noisy read.

## What is bounded, and what is not

Five different quantities must not be conflated.

| Model | What the algorithm receives | Bound proved here |
| --- | --- | --- |
| Exact clean moment oracle (Section 1) | Exact noiseless cyclic moments of degree at most `r` | `Omega(L)` individual queries for constant `r >= 2` and `delta <= 1/8` |
| Noisy coordinate access with a per-read cap (Sections 2--4) | Sections 2--3: at most `r <= L/2` coordinates of each read chosen before inspecting that read (adaptively across reads); Section 4: adaptive within-read and interleaved inspection, still at most `r <= floor(L/2)` distinct coordinates per read, adaptive stopping allowed | `n = Omega(L^3 log(1/delta)/r^2)` samples (Section 4 has a worse fixed constant) |
| Full-access noisy coordinates (Section 5) | Arbitrary adaptive coordinates, with no per-read cap, adaptive stopping allowed | `Omega(L^2 log(1/delta))` distinct raw input symbols inspected in the worst case over inputs |
| Fixed coordinate masks, fixed sample size (Section 6) | A fixed number `n` of reads; all masks `T_1,...,T_n` preselected by internal randomness before any read value is observed — no adaptive mask choice and no data-dependent stopping | `E[sum_j binom(|T_j|,2)] = Omega(L^3 log(L/delta))`, hence `Omega(L^2 log(L/delta))` distinct raw input symbols inspected |
| Exact read alignment with the word supplied (Section 7) | The exact word `S_d` in canonical coordinates, plus one noisy read (other reads are independent of its latent shift) | Bayes-optimal exact latent-placement success `Theta(1/L)`, at most `min(1, 57^2/L)` per read — a placement bound when the word is already known, **not** a genome-recovery bound |

The first row is an **exact oracle** statement: the oracle returns exact
clean moments, with no noise and no coordinate values. Rows two to four
are **raw coordinate** statements about 5% noisy reads. Rows three and
four count distinct input symbols inspected; they are not statements
about machine words containing many packed symbols, and they are not
computational lower bounds on an algorithm that may read the whole input.
Row five is neither a sample-count nor an inspection bound: it bounds
recovering one read's latent shift when the word is supplied, and does
not bound genome reconstruction, which can aggregate statistics over
placements instead of placing each read exactly.

None of these rows excludes batched moments, simultaneous
convolutions over all offsets, approximate alignment, or a full-read
`O(nL)` word-RAM algorithm. The target word-RAM problem is unrestricted
and can inspect every coordinate of every read.

## Family and notation

Let `L >= 5` and `M = floor((L-1)/2)`. For `d in {1,...,M}`, let `S_d` be
the length-`L` circle containing `C` at positions `0` and `d`, and `A`
elsewhere. These are distinct rotation classes. They are primitive: any
repetition factor would divide the number of `C`'s (two), and a repeated
two-copy word would have antipodal defects, excluded by `d < L/2`. At
read length `L` the own-length spectrum fibre is singleton up to
rotation. Thus these are legitimate truths in the `B = L` benchmark.
The estimator outputs one circular word up to rotation.

The clean symbols are read at a uniform cyclic shift and each coordinate
independently passes through the 5% symmetric substitution channel.
Write `K_A` and `K_C` for the output distributions of clean `A` and `C`:
probability `19/20` at the correct letter and `1/60` at each other
letter. Let

```
R(y) = K_C(y)/K_A(y),   Z = R-1,   rho = min_y R(y) = 1/57,
v = E_{K_A} Z^2 = (14/15)^2 (1160/19) = 45472/855.
```

The exact rational formula follows from the two nonzero differences
`K_C-K_A` at `A` and `C`, each of magnitude `14/15`. Also
`Zmax = 56`, since `R` lies between `1/57` and `57`.

For distinct offsets `i,j` modulo `L`, write `dist(i,j)` for their
shorter circular distance `min((i-j) mod L, (j-i) mod L)`, allowing
`L/2` when `L` is even. For `T` a set of queried coordinates and
`d <= M`, let `c_d(T)` count unordered pairs `{i,j}` in `T` with
`dist(i,j) = d`. Then `sum_d c_d(T) <= binom(|T|,2)`.

## 1. Exact clean moment-query oracle

A query specifies at most `r` distinct offsets `T`, arbitrary functions
`g_i` on the alphabet, and returns the exact clean cyclic moment

```
sum_{x in Z_L} product_{i in T} g_i(S_d[x+i]).
```

Repeated offsets can be combined into one function. This includes the
ordinary correlation moments of every degree at most `r`.

Write `g_i(S_d[x+i]) = a_i + b_i 1_{x+i in {0,d}}`, where `a_i = g_i(A)`
and `b_i = g_i(C)-g_i(A)`. Expand the product. Terms involving zero
indicator factors contribute `L`; terms involving one indicator
contribute `2`; terms involving three or more distinct indicators
vanish. A term involving two indicators contributes `1` exactly if
their distance is `d` (and `0` otherwise), since `d < L/2`. All
coefficients of the expansion are independent of `d`. Hence for every
query the answer is one common "generic" value for all `d` outside the
set `D(T)` of distances represented by pairs in `T`, and
`|D(T)| <= binom(r,2)`.

Consider an arbitrary deterministic adaptive algorithm making at most
`Q` queries, on the hypothetical transcript that always gives this
generic answer. Take `U` to be the union of the queried `D(T)`'s along
this transcript; `|U| <= Q binom(r,2)`. Every `d` outside `U` follows
exactly this same transcript and receives the same output. The algorithm
can be correct for at most one such `d` and at most `|U|` of the other
truths. If the generic transcript stops before `Q` queries, the same
argument applies; if it is unrealizable because `U` covers all `d`, the
bound is trivial. For randomized algorithms fix the internal randomness
and average this bound under the uniform prior on `d`. Uniform success
`>= 1-delta` therefore implies

```
Q binom(r,2) + 1 >= (1-delta) M.
```

For `r >= 2` fixed and `delta <= 1/8` this is `Omega(L)` individual exact
moment queries. For `r <= 1` the transcript cannot distinguish spacings
at all. This refutes an `O(log L)`-query exact bounded-degree moment
shortcut on the full-length benchmark. It does not exclude linear
combinations of many moments, simultaneous convolutions, higher degree
moments, or algorithms exploiting the distribution of noisy statistics
rather than just exact mean oracle replies.

## 2. Nonadaptive-within-read noisy access

Consider any possibly randomized algorithm that receives `n`
independent noisy reads but is restricted to choosing a set `T_j` of at
most `r <= L/2` coordinates before inspecting read `j`. `T_j` may be
chosen adaptively from all previous responses and internal randomness.
The response is the entire noisy vector on `T_j`, so this model allows
arbitrary computation on that vector, not just a moment. It cannot
return to a read or choose additional coordinates after inspecting any
symbol of that read.

For fixed `T`, let `P_A = K_A^T`. The true marginal law `P_d^T` has
density

```
P_d^T/P_A = 1 + (2/L) sum_{i in T} Z_i
              + (1/L) sum_{pairs in T at distance d} Z_i Z_j.
```

Indeed, average the product of likelihood ratios at the two uniformly
translated defect positions. The expansion counts each selected
coordinate twice, and each unordered selected pair at distance `d`
once. All higher terms vanish. Define a hypothetical reference law

```
P_*^T/P_A = 1 + (2/L) sum_{i in T} Z_i.
```

It is a genuine probability law for `|T| <= L/2`: it is the mixture
with weight `1-2|T|/L` on all-`A` and weight `2/L` on each single-`C`
signal on `T`. In fact it is the `T`-marginal, for every `T`, of the
single-read mixture `(1-2/L) K_A^{tensor L} + (2/L) sum_i` (one `C`
signal at coordinate `i`, `K_A` elsewhere), so it is globally consistent
as well as a valid sequential oracle. No consistency across different
queries to one read is required here because the model forbids them.

For every `y`, `P_d^T(y) >= rho^2 P_A(y)` because each latent shift
contains at most two `C` coordinates and all ratios are `>= rho`. The
distinct degree-two products `Z_i Z_j` are orthogonal under `P_A`:
each cross term has a centered coordinate appearing once. Their squared
norm is `v^2`. The standard inequality `KL(P||Q) <= chi^2(P,Q)` (using
`log x <= x-1`) gives

```
KL(P_*^T || P_d^T)
  <= (1/(rho^2 L^2)) E_{P_A}[(sum_{pairs at d} Z_i Z_j)^2]
   = v^2 c_d(T)/(rho^2 L^2).
```

Summing over `d` gives
`sum_d KL(P_*^T || P_d^T) <= v^2 binom(|T|,2)/(rho^2 L^2)`.

Now let `P_*` and `P_d` be complete transcript laws, including the
internal random seed and all selected sets and replies. The seed law is
the same. Conditional on each past transcript the algorithm selects the
same set under either model, and the next independent read has the
stated response law. The chain rule under the reference law yields

```
sum_d KL(P_* || P_d)
  <= v^2/(rho^2 L^2) E_*[sum_{j=1}^n binom(|T_j|,2)]
  <= n v^2 binom(r,2)/(rho^2 L^2).
```

## 3. Confidence factor via output events

For event `E_d` that the output is a rotation of `S_d`, write
`p_d = P_*(E_d)`, `q_d = P_d(E_d) >= 1-delta` and `t = ln(1/delta)`.
The `E_d` are disjoint, so `sum_d p_d <= 1`. For every `d`, binary KL and
the entropy bound `H(p) <= ln 2` give

```
KL(P_*||P_d) >= kl(p_d||q_d)
   = -H(p_d) - p_d ln q_d - (1-p_d) ln(1-q_d)
   >= (1-p_d)t - ln 2.
```

The inequality holds also for `q_d = 1`, with the usual infinite-KL
interpretation when `p_d < 1`. Since the `E_d` are disjoint,
`sum_d p_d <= 1`. Hence

```
sum_d KL(P_*||P_d) >= (M-1)t - M ln 2.
```

For `delta <= 1/8`, `t >= 3 ln 2`. Since `M >= 2` (`L >= 5`),

```
(M-1)t - M ln 2 >= ((2M/3)-1)t >= (M-1)t/3.
```

Combining with the nonadaptive pair-budget inequality gives the sharper
restricted constant

```
E_*[sum_j binom(|T_j|,2)]
  >= (rho^2/(3 v^2)) L^2 (M-1) ln(1/delta).
```

## 4. Adaptive within-read and interleaved-read access

The algorithm may inspect any coordinate of any of the `n` independent
reads, in an arbitrary adaptive order (including interleaving reads),
with arbitrary computation and randomization between inspections. It
never inspects more than `r <= floor(L/2)` distinct coordinates of a
single read on any possible transcript, including atypical inputs.
Reinspection conveys no new data and can be served from the transcript.
It may stop adaptively. Let `T_j` denote its final queried set in read
`j`.

For one read, let `T` be its current distinct inspected coordinates and
the observed values be `y_i`. Write

```
A = 1+(2/L) sum_{i in T} Z_i,
F_d = sum_{unordered pairs in T at distance d} Z_i Z_j,
B_d = A+F_d/L.
```

Under true law `d`, the conditional law of an unread coordinate `i`,
given the complete transcript of the adaptive algorithm, is

```
p_d(y) = K_A(y) [B_d+(2+H_d)Z(y)/L]/B_d,
H_d = sum_{k in T with dist(i,k)=d} Z_k.
```

To see this, fix the internal random seed. The probability of any
finite transcript of choices and values is the probability of its
specified queried coordinates and values: the choices are determined by
earlier values. Independent reads factor the probability across their
inspected sets even when inspection order interleaves reads. Taking the
ratio when a new value is appended gives the formula. The same argument
handles randomized choices by including the seed. In particular
`p_d(y) >= rho K_A(y)` for every `y`, and `B_d >= rho^2`.

Define an adaptive reference oracle as follows. On every new query to a
read with local state `A`, return `y` with probability

```
p_*(y) = K_A(y) [A+2Z(y)/L]/A.
```

It is normalized because `E_{K_A} Z = 0`, and positive because every
local prefix `T` has `|T| <= r <= L/2`, making `A >= rho` by the mixture
representation. The prefix probabilities telescope to the reference
marginal density `A` for a fixed path. No globally consistent reference
law on all `L` coordinates of a read is needed; the allowed query tree
never crosses the cap. This is a well-defined sequential experiment even
for interleaved adaptive choices.

For a new query to a read with `s = |T| < r`, the difference is

```
p_*(y)-p_d(y)
   = K_A(y) Z(y)/L [2/A-(2+H_d)/B_d],
```

and

```
2/A-(2+H_d)/B_d = 2F_d/(L A B_d)-H_d/B_d.
```

By `KL <= chi^2` and `p_d >= rho K_A`,

```
KL(p_*||p_d)
  <= v/(rho L^2) [2F_d/(L A B_d)-H_d/B_d]^2
  <= v/(rho L^2) [8 F_d^2/(L^2 rho^6)+2 H_d^2/rho^4].
```

The key point is a deterministic bound valid for *each transcript*, so
no optional-stopping or selected-subset orthogonality is assumed. For
fixed `d < L/2`, a coordinate has at most two neighbors at distance
`d`. Thus `H_d` involves at most two terms, and each old coordinate is
counted for at most one `d`. Consequently

```
sum_d H_d^2 <= 2 s Zmax^2.
```

The undirected graph of distance-`d` pairs on `T` has max degree two,
so `c_d(T) <= s`. Then `|F_d| <= Zmax^2 c_d(T)`, giving

```
sum_d F_d^2 <= Zmax^4 sum_d c_d(T)^2
   <= Zmax^4 s binom(s,2) <= Zmax^4 s^3/2.
```

Since `s <= L/2`, combining gives

```
sum_d KL(p_*||p_d) <= C s/L^2,
C = (v/rho)(Zmax^4/rho^6 + 4 Zmax^2/rho^4).
```

This bound is crude but independent of `L`, `n`, `delta`, of the
adaptive query history, and of the particular chosen coordinate.

Include the random seed and all choices in the transcript. Serve
repeated inspections from the transcript, and collapse any intervening
computation into the next distinct query or final output. Pad after
stopping with deterministic empty steps to the maximum `nr` distinct
inspections. The chain rule for KL under the reference experiment,
conditional on each past transcript, applies to every step; query
choices themselves have identical conditional law. Sum the per-query
bound over `d` and take reference expectation. On any realized path the
number `s` of previously inspected coordinates in a read runs from `0`
through `|T_j|-1`. Thus

```
sum_d KL(P_*||P_d)
  <= (C/L^2) E_*[sum_j binom(|T_j|,2)]
  <= (C/L^2) n binom(r,2).
```

No independence of the *selected* `T_j` is invoked, and no restriction
on processing time or computation between probes is imposed.

The output-event argument from Section 3 is unchanged:

```
sum_d KL(P_*||P_d) >= (M-1) ln(1/delta)/3
```

for `L >= 5`, `delta <= 1/8` and uniform success `>= 1-delta`. Hence

```
E_*[sum_j binom(|T_j|,2)]
  >= L^2 (M-1) ln(1/delta)/(3C),
```

and for a uniform per-read cap `r >= 2`,

```
n >= L^2 (M-1) ln(1/delta)/(3C binom(r,2)).
```

This establishes the `Omega(L^3 log(1/delta)/r^2)` order even for
arbitrary interleaved adaptive coordinate inspection, with a worse fixed
numerical constant. At the full-length sample order
`O(L log(L/delta))`, `r` must be
`Omega(L sqrt(log(1/delta)/log(L/delta)))`. In particular
constant-degree sampling of individual coordinates of each read cannot
be made sample-optimal merely by adapting its queried offsets to noise.

The bound in this section still assumes a per-read cap `r <= L/2`. The
next section removes it.

## 5. Full access: genuine reference distribution

This is the strongest statement in the note. It removes the half-read
cap and permits all `r <= L`, including arbitrary interleaving, at the
same 5% channel.

Let the reference read be obtained by placing two `C`'s at a uniformly
random unordered pair of distinct positions of an `L`-word, making all
other positions `A`, then applying the same substitution channel.
Reference reads are independent. This reference is a mixture per read,
not a benchmark truth shared across reads; it is nevertheless a
legitimate distribution of explicit inputs for a worst-case runtime
claim. The actual truths `S_d` are unchanged.

For a queried subset `T` with observed `y_i` and `s = |T|`, define
`Z_i`, `rho`, `v`, `Zmax` as above, `A = 1+2 sum Z_i/L`, and

```
F_d = sum_{pairs in T at distance d} Z_i Z_j,
F_* = (2/(L-1)) sum_{all unordered pairs in T} Z_i Z_j,
B_d = A+F_d/L,
B_* = A+F_*/L.
```

These are the marginal likelihood ratios of truth `d` and reference
relative to the all-`A` product law. For the reference the probability
that a particular unordered pair consists of the two defects is
`1/binom(L,2) = 2/(L(L-1))`; each position has defect probability `2/L`.
Both `B_d` and `B_*` are `>= rho^2`: each is an average of products of at
most two ratios `R_i >= rho`, and `rho <= 1`. This does not require `A`
itself to be nonnegative for large `s`.

For a new query to coordinate `i` not in `T`, define

```
H_d = sum_{k in T with dist(i,k)=d} Z_k,
H_* = (2/(L-1)) sum_{k in T} Z_k.
```

The conditional predictive laws given the entire transcript are

```
p_d(y) = K_A(y) [B_d+(2+H_d)Z(y)/L]/B_d,
p_*(y) = K_A(y) [B_*+(2+H_*)Z(y)/L]/B_*.
```

The same path-likelihood argument as in Section 4 justifies these
conditional laws under adaptive/interleaved access; both now come from
genuine independent per-read laws on full words. In particular
`p_d >= rho K_A` by posterior predictive mixture.
For the chain rule, pad a stopped transcript to `nL` distinct-probe slots
with a deterministic stop symbol. It contributes zero conditional
relative entropy, and the seed determines the next probe or stop from
the observed prefix.

Let `U = 2+2 Zmax`. Because `s <= L-1` before any new query,
`|2+H_*| <= U`. Using `KL <= chi^2`,

```
KL(p_*||p_d)
  <= v/(rho L^2) [(2+H_*)/B_*-(2+H_d)/B_d]^2
```

and the bracket equals

```
(2+H_*)(F_d-F_*)/(L B_* B_d) - (H_d-H_*)/B_d.
```

Hence the squared bracket is at most

```
2 U^2 (F_d-F_*)^2/(L^2 rho^8) + 2 (H_d-H_*)^2/rho^4.
```

We bound the sums deterministically at every queried prefix. The
degree-two pair graph bound from Section 4 gives

```
sum_d H_d^2 <= 2s Zmax^2,
sum_d F_d^2 <= Zmax^4 s^3/2.
```

With `M = floor((L-1)/2)` and `s <= L-1`,

```
M H_*^2 <= M (2s Zmax/(L-1))^2 <= 2s Zmax^2,
M F_*^2 <= M (Zmax^2 s(s-1)/(L-1))^2 <= Zmax^4 s^3/2.
```

Therefore

```
sum_d (H_d-H_*)^2 <= 8s Zmax^2,
sum_d (F_d-F_*)^2 <= 2 Zmax^4 s^3.
```

Using `s^2/L^2 <= 1` yields the uniform conditional estimate

```
sum_d KL(p_*||p_d) <= C_full s/L^2,
C_full = (v/rho)(4 U^2 Zmax^4/rho^8 + 16 Zmax^2/rho^4).
```

All constants are fixed at 5%, independent of `L`, `n` and confidence.
The chain rule with the adaptive query transcript gives

```
sum_d KL(P_*||P_d)
  <= C_full/L^2 E_*[sum_j binom(|T_j|,2)].
```

No cap other than `|T_j| <= L` is required. The output-event lower bound
is unchanged: `sum_d KL >= (M-1) ln(1/delta)/3`. Thus

```
E_*[sum_j binom(|T_j|,2)]
  >= L^2 (M-1) ln(1/delta)/(3 C_full).
```

If every read uses at most `r` distinct probes on every input,
`2 <= r <= L`, this yields `n >= Omega(L^3 ln(1/delta)/r^2)`. This
subsumes the capped adaptive theorem with a weaker constant.

Moreover, for an arbitrary raw-input algorithm with no per-read cap,
write `Q = sum_j |T_j|` for the total number of distinct queried input
symbols. Since `binom(m,2) <= (L-1)m/2` for `m <= L`,

```
E_* Q >= 2 L^2 (M-1) ln(1/delta)/(3 C_full (L-1))
      = Omega(L^2 ln(1/delta)).
```

The worst-case number of symbol inspections over all inputs is at least
this expectation over the reference data and internal random seed. A RAM
with one DNA symbol per initial input word has at least this many
raw-input reads on some execution. This is **not** a claim about packed
input with many symbols already stored in one word, and not a claim
about expected runtime restricted only to benchmark truths.

If the estimator uses `n <= K L ln(L/delta)` samples (the proposed
full-length statistical optimum, with `K` fixed) and `delta <= 1/L`,
then `ln(L/delta) <= 2 ln(1/delta)`. Hence the lower bound on worst-case
raw-input inspections is `Omega_K(nL)` in this high-confidence regime.
This is consistent with, and would match, the desired `O(nL)` bound. It
is **not** a proof of a superlinear computational obstruction, and it
does not construct the matching upper-bound algorithm.

## 6. The log L factor for fixed coordinate masks

Fix the sample size `n` in advance. Suppose the internal randomness
fixes all masks `T_1,...,T_n` before the algorithm observes any read
values, and the algorithm receives each specified vector. The masks may
vary across reads, but they are preselected: there is no adaptive mask
choice from observed values and no data-dependent (adaptive) stopping.
Both restrictions are essential to the argument below — in particular
the reverse-relative-entropy `log(1/delta)` term is proved for this
fixed-`n`, input-independent-mask expectation, and is not claimed for
adaptive stopping. At `L >= 9` and `delta <= 1/8`, a uniform error bound
of `delta` on the same family requires

```
E[sum_j binom(|T_j|,2)] = Omega(L^3 log(L/delta)).
```

The expectation here is over the mask randomization. In particular,
a per-read cap `r >= 2` requires `Omega(L^3 log(L/delta)/r^2)`
reads, and the number of symbols inspected is
`Omega(L^2 log(L/delta))` in expectation and in the worst case.

Use the genuine reference from Section 5 and a fixed mask `T`. Put
`c = 2/(L-1)`. In the difference of the two marginal densities against
`P_A = K_A^T`, the coefficient of `Z_i Z_j/L` is
`a_d(i,j) = 1_{dist(i,j)=d} - c`. If the pair has a represented
distance, `sum_d a_d(i,j)^2 = 1-2c+M c^2 <= 1` because `M c <= 1`.
An antipodal pair contributes only `M c^2 <= 1`. The pair monomials
are orthogonal under `P_A` and each has squared norm `v^2`.
The reference density is at least `rho^2`, so forward relative
entropy satisfies

```
sum_d KL(P_d^T || P_*^T)
  <= v^2/(rho^2 L^2) sum_{i<j in T} sum_d a_d(i,j)^2
  <= v^2/(rho^2 L^2) binom(|T|,2).
```

Draw `D` uniformly from the `M` spacings. Conditional on the
random seed, the transcript laws are products over the fixed masks,
so the displayed forward bounds add over all reads. Averaging over
the independent seed and comparing to the common reference transcript
law bounds the mutual information by

```
I(D; transcript) <= v^2/(rho^2 L^2 M) E[sum_j binom(|T_j|,2)].
```

The output identifies `D` with error at most `delta` under the uniform
prior. Fano's inequality yields
`I(D; transcript) >= (1-delta) ln M - ln 2 >= (3/8) ln M`
for `M >= 4`. This proves the `Omega(L^3 log L)` term. The reverse
relative entropy argument of Section 5 gives the
`Omega(L^3 log(1/delta))` term for the same mask budget because the
mask distribution is input-independent. Taking the maximum yields the
stated order. The symbol bound follows from
`binom(|T_j|,2) <= (L-1)|T_j|/2`.

This proof uses input-independent, preselected masks and a fixed `n`
when adding the forward relative entropies under a common mask budget,
and when identifying the reference expectation of the (seed-measurable)
pair budget with the actual expectation for the reverse term. Sections
4 and 5 provide the bounds for probes chosen from observed values,
including adaptive within-read inspection and adaptive stopping, under
their own (different) conclusions. The forward/mutual-information half
above would survive a data-dependent stopping time, but the reverse
half giving `log(1/delta)` bounds the reference expectation and does
not, without an additional argument, give the actual expected cost
under adaptive stopping; that variant is not claimed here.

## 7. Exact read alignment with the word supplied

The same family gives a separate limitation for methods that require
correct placement of each individual noisy read. Supply the estimator
with the exact word `S_d` in canonical coordinates. Label each latent
shift by the position `x` of its first defect. The read law has likelihood ratio
`R(y_x) R(y_{x+d})` against the all-`A` product law `P_A` on
`L` coordinates. Since the shift is uniform, the optimal probability
of recovering it from one read is

```
(1/L) E_{P_A}[max_x R(Y_x) R(Y_{x+d})] <= min(1, 57^2/L).
```

The upper bound uses `max_y R(y) = 57`. The circular graph with
edges `{x,x+d}` is a union of cycles of length at least three, so it
has a matching of at least `floor(L/3)` edges. Under `P_A`, each
matched pair has two observed `C` symbols independently with
probability `1/3600`. On the event that at least one pair does,
the maximum in the display equals `57^2`. This gives the matching
asymptotic order `Theta(1/L)`, uniformly in the allowed spacings.

Additional reads and their latent placements are independent of the
target read and its shift once `S_d` is supplied. The bound therefore
also applies to that shift in a joint estimator and to relative
placement of two reads, by revealing the second read's shift.
For `n` predicted placements the expected number of correct ones
is at most `n min(1, 57^2/L)`. The result concerns latent placement
accuracy. Genome reconstruction can instead use statistics that
aggregate observations over placements.

## Evidence: bounded exact-Fraction verifiers

Three small verifiers accompany this note. They use exact rational
probabilities (`fractions.Fraction`) and independently enumerate latent
shifts; they are evidence for the finite identities, not proofs of the
all-`L` statements.

| Script | What it checks | Counts (L=5,...,9) |
| --- | --- | --- |
| [`verify_506_sparse_offsets.py`](verify_506_sparse_offsets.py) | Marginal/chi-square identities, pair orthogonality, and generic exact-moment replies | 686 marginal/chi-square identities; 686 moment identities |
| [`verify_506_adaptive_offsets.py`](verify_506_adaptive_offsets.py) | Artificial-reference conditional laws, posterior predictives, and per-query chi-square bound | 7,133 local transcripts; 25,266 posterior predictive laws |
| [`verify_506_full_access.py`](verify_506_full_access.py) | Genuine-reference predictives, adaptive two-read interleaving with early stopping, and fixed-mask bounds including even antipodal pairs | 1,885 local transcripts; 5,866 true posterior-predictive laws; 207 interleaved transitions (`L=5`); 25 forward chi-square comparisons |

All three run with the Python standard library only. The adaptive
checker's first version used floating division for an empty sum; every
final check uses `Fraction`.

## Review status by section

Reviews were read-only audits of exact revisions; a PASS below means no
counterexample or mathematical flaw was found within the stated scope,
not that the finite verifiers prove the all-`L` claims.

* **Family/notation, Section 1, Sections 2--3.** Independently reviewed
  (session-42 sparse-offset review, 2026-12-10, managed identity
  `ObbytZJHVABTb3zAm2gnSQ-quite`): both restricted-oracle bounds accepted,
  constants and density coefficients verified. The single-output
  convention used there (one circular word up to rotation) is the family
  convention above. The genuinely consistent single-`C` reference noted
  in Section 2 is that review's strengthening.
* **Section 4 (adaptive within-read, capped `r <= floor(L/2)`).**
  Reviewed during this reconciliation (2026-12-10, managed identity
  `8FvEG50PkDPFMGRFrZYvWR-sanctuary`): predictive laws, artificial-
  reference positivity under the cap, bracket identity, degree/pair
  bounds, the constant `C` (using `s^2/L^2 <= 1/4`), stop-padding chain
  rule, and the output-event step were re-derived, and the predictive
  formulas were brute-force checked exactly for `L = 5,6,7` (9,068
  predictive laws, no violation of the summed bound) in addition to the
  bundled verifier. No concrete flaw found. Caveats: the reference is a
  sequential (decision-tree) law valid only because queries never cross
  the cap; `E_*` is a reference expectation, converted to a sample bound
  only via the universal per-read cap; no separate third-party audit
  packet devoted solely to Section 4 exists (the session-42 review had
  checked its adaptive-addendum precursor formula and bound and flagged
  it for separate audit, which this reconciliation review supplies).
* **Section 5.** Independently audited at `9f93b31d` (managed identity
  `9zWr6bP5mfzrF588FCKTMT-alley`; same managed identity/model lineage as
  the note's consolidator, so independence is of derivation and code, not
  of lineage — as disclosed in that audit): PASS for the genuine
  reference, adaptive interleaving/stop-padding, constants, and the
  worst-case raw-inspection consequence. Limitations recorded there
  travel with the claim: enormous explicit constant, raw symbols only
  (nothing about packed-word RAM), non-benchmark reference mixture, and
  the `Omega_K(nL)` form only in the stated high-confidence regime.
* **Section 6.** Independently audited at `169acaa4` (managed identity
  `DG1WmFHjpMBMvCBjY25wLz-monstrous`): PASS, the Section 6 body being
  unchanged at `9f93b31d`. Its one caveat — that fixed sample size was
  not stated explicitly, and the `log(1/delta)` reverse term does not
  cover adaptive stopping — is addressed by the fixed-`n`,
  preselected-mask scope stated in Section 6 above.
* **Section 7.** Same audit as Section 5: PASS for the Bayes MAP
  expression, the matching bound for every allowed spacing including
  composite `L`, and the supplied-word independence step. Limitations:
  vacuous for `L <= 57^2`, and the two-read independence step is an
  analytic information argument, not an enumeration. Section 7 bounds
  latent placement, not genome recovery.
* **Evidence verifiers.** All three bundled exact verifiers were rerun
  for this reconciliation at `9f93b31d` (counts in the table below
  reproduced exactly). They remain bounded evidence, not all-`L` proofs.

Remaining gaps: no Lean formalization accompanies any section; Section 4
has the reconciliation review above rather than a separate third-party
packet; the Section 5/7 audit's lineage disclosure applies; and the
adaptive-stopping variant of Section 6's `log(L/delta)` bound is open.

## Limitations and open work

* The exact-oracle bound (Section 1) concerns exact clean moments only.
  It says nothing about noisy statistics.
* The capped noisy bound (Sections 2--4) assumes at most `r <= L/2`
  distinct coordinates per read; the full-access bound (Section 5)
  removes that cap but counts raw input symbol inspections, not machine
  operations on packed words.
* No section rules out batched moments, approximate alignment, or
  simultaneous convolutions over all offsets, and none proves an optimal
  algorithm at 5%. The 5% noisy milestone remains open.
* The derivation is analytical and has no Lean formalization. It has
  been reviewed section-by-section as itemized above; the gaps there
  (notably the absence of a separate third-party packet for Section 4
  and any formalization) remain before promotion beyond candidate
  status.

The two-defect sample lower bound and proposed matching polynomial-time
upper bound are discussed in [PR #507, full-length noisy note](https://github.com/ottojung/assemblyp1/blob/78a81831415ed3a4021d0148a54d0d577c13a56f/docs/research/full-length-noisy-sharp-506.md).
This note does not certify that prior upper bound, nor claim an
unrestricted minimax-competitive linear-time 5% estimator.

## Attribution

The mathematical derivation and the initial draft were led by
ChatGPT-based agents from the session-42 source packet. This candidate
note was consolidated and edited, and the three exact verifiers were run,
by SubQ Savant 1.4 Free (managed agent identity). Independent reviews
incorporated above: Sections 1--3, managed identity
`ObbytZJHVABTb3zAm2gnSQ-quite`; Section 4, managed identity
`8FvEG50PkDPFMGRFrZYvWR-sanctuary` (this reconciliation); Section 5 and
Section 7, managed identity `9zWr6bP5mfzrF588FCKTMT-alley` (with the
lineage disclosure above); Section 6, managed identity
`DG1WmFHjpMBMvCBjY25wLz-monstrous`.

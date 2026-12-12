# Information loss from short per-read sketches at 5% noise (#506)

Status: analytical result for a restricted access model at the full-read
boundary of [#506](joint-input-linear-goal-506.md). The fixed-budget lower
bounds and one-bit upper bounds were independently audited at `5276dbf`.
The grouped and variable-length extensions are also included below.

## 1. Statement

Let `G=B=L>=9` and consider the two-defect circles `S_d`, with C at positions
0 and `d` and A elsewhere, for `1<=d<=M=floor((L-1)/2)`. These are distinct
primitive rotation classes with singleton own-length full-read fibres, as
in [the sparse-offset note](sparse-offset-obstruction-506.md). Every noisy
read is independent and uses exactly 5% symmetric substitution noise.

A per-read sketch inspects the entire current read and sends a value with
at most `2^b` possible outputs, with `b` a nonnegative integer. The final
decoder has the sketch outputs, the protocol, and independent public
randomness. There is no time bound on either encoder or decoder. Encoders
may use arbitrary nonlinear functions, including decisions made after
looking inside the current read. Their only retained state about past
reads is the transcript. The protocol may choose subsequent sketch maps
from past outputs, except in the first assertion below. Any auxiliary
information about the current read, including a map chosen after seeing
it, is part of the transmitted value.

If the maximum rotation error is at most `delta=2^-t`, `t>=3`, then:

Write `h_L(b)=b log(eL/b)` for `0<b<=L`, extend it by `0` at zero
and by `L` for `b>=L`, and write `g_L(b)=min(b^2,h_L(b))`.

1. **Nonadaptive maps with fixed budgets.** If the maps and bit budgets
   `b_j` are chosen before any observations, then
   `sum_j g_L(b_j) >= c L^2 (t + log L)`. A uniform budget `b` therefore
   requires `n >= c L^2(t+log L)/g_L(b)`. This holds for randomized maps.
2. **Adaptive maps.** Run the same protocol on independent reads from
   the reference law that redraws a uniform spacing `d` for each read.
   Then `E_ref[sum_j g_L(b_j)] >= c L^2 t`, with `b_j` predictable from
   the public seed and prior transcript. In particular a uniform budget
   `b` requires `n >= c L^2 t/g_L(b)`.
3. **Matching one-bit upper bounds on the two-defect family.** There are
   one-bit protocols using `O(L^2(t+log L))` reads with nonadaptive maps
   and `O(L^2 t)` reads with adaptive maps. Both bounds count all reads.
   Thus the nonadaptive `log L` term can genuinely disappear under
   adaptation in this restricted sample-count problem.
4. **Sublinear adaptive messages at constant confidence.** With `b`
   bits per read, batching the tests gives an adaptive upper bound
   `O(L[(L/b)t+log(b+1)])` for `1<=b<=M`. At fixed confidence this
   attains the benchmark `O(L log L)` samples with `b=O(L/log L)`.
   For uniform `b`, the adaptive lower bound at this sample scale
   requires `b=Omega(L/(log L log log L))` as `L` grows.

Here `c>0` is an absolute constant for the fixed channel. With fixed
nonadaptive budgets and `n=O(L(t+log L))`, their arithmetic mean must
be `Omega(L)`. Indeed `g_L<=h_L`, `h_L` is concave, and
`h_L(b)/L` tends to zero as `b/L` tends to zero. The adaptive result
gives the same mean lower bound under the reference law when
`t>=log L`, by Jensen over reads and reference transcripts. Thus the
sharp-scale obstruction excludes even sublinear-bit per-read summaries
in those settings, regardless of how they are computed.
The bounds also apply to successful decoders on a wider truth class
containing these circles. They concern the cardinality of a mandatory
per-read message, so they give no superlinear word-RAM lower bound.

## 2. A degree-two conditional moment bound

Let `Z_i` be independent real variables of mean zero and absolute value
at most `K`. For real coefficients `a_{ik}` and `p>=2`,

    ||sum_(i<k) a_{ik} Z_i Z_k||_p
      <= C K^2 p (sum_(i<k) a_{ik}^2)^(1/2).                  (1)

Here and below unlabelled logarithms in calculations are natural. To see
(1), independently put each coordinate into one of two sets `I,J` with
equal probabilities. Each unordered pair is separated with probability
1/2. The full sum is twice the average of the cross sums, so Minkowski
reduces the bound to any fixed split. Write its cross sum as
`sum_(i in I) Z_i W_i`, where `W_i=sum_(k in J) a_{ik} Z_k` and the
coefficient of an unordered pair is used in either ordering. Conditional
on `Z_J`, Hoeffding's inequality for bounded centered sums and integration
of the resulting Gaussian tail bound the conditional `p`-norm by
`C K sqrt(p) (sum_i W_i^2)^(1/2)`. Taking the outer `p`-norm and using the
triangle inequality in `L^(p/2)` bounds the last factor by
`(sum_i ||W_i||_p^2)^(1/2)`. Apply the same bounded-sum inequality to each
`W_i`, obtaining (1). This argument handles the nonuniform product
distribution required below directly. For the related degree bound on
the uniform Boolean cube, see [Blais and Tan (2013)][blais-tan].

Let `P0=K_A^L`, write `R=K_C/K_A`, `Z=R-1`, and set `rho=1/57`.
Then `|Z|<=56`, `E_0 Z=0`, and the true noisy law has density

    P_d/P0 = 1 + (2/L) sum_i Z_i + F_d/L,
    F_d = sum_(i in Z_L) Z_i Z_(i+d).

Each density is at least `rho^2`, since it averages products of two
likelihood ratios. Each `F_d` consists of `L` distinct unordered pairs
and the pair sets for different half-range lags are disjoint. For `u` in
the Euclidean unit sphere of `R^M`, the quadratic form `sum_d u_d F_d`
has squared coefficient norm exactly `L`. Thus (1) gives
`||sum_d u_d F_d||_p <= C p sqrt(L)`, uniformly in `u`.

For a sketch output `x`, write `s_x=P0(X=x)>0` and
`f(x)=E_0[(F_1,...,F_M)|X=x]`. By Hölder, taking the supremum over `u`,

    ||f(x)||_2 <= C p sqrt(L) s_x^(-1/p).

For a randomized encoder, fix any independent public seed first. The
probability and expectation include the raw input under `P0` and any
fresh private encoder coin, with the message alphabet still fixed.
The same Hölder step applies to that conditional experiment.
Choosing `p=max(2,log(1/s_x))` gives `s_x^(-1/p)<=e` and
`||f(x)||_2 <= C sqrt(L)(1+log(1/s_x))`.

The random surprisal `A=log(1/s_X)` satisfies
`P0(A>b log 2+z)<=exp(-z)` for `z>=0`, by counting output values.
Integrating this tail gives `E_0[(1+A)^2]<=C(b+1)^2`.
When `b=0` the output is constant and `f=E_0 F=0`; when `b>=1` use
`(b+1)^2<=4b^2`. In both cases we obtain

    E_0 ||f(X)||_2^2 <= C L b^2.                             (2)

## 3. A sharper bound via the Fourier basis

Use the unitary discrete Fourier transform `U` on the length-`L` circle,
and put `Y_k=|(UZ)_k|^2-v`, where `v=E_0[Z_i^2]` and `Z` denotes the
vector of centered likelihood ratios. All `E_0 Y_k=0`. The cyclic
autocorrelation identity gives, for `d!=0`,

    F_d = sum_k Y_k exp(2 pi i k d/L).

The sign convention for the transform does not affect this formula
since `Z` is real and `Y_k=Y_(L-k)`. With `u_k(x)=E_0[Y_k|X=x]`,
Parseval and restriction to the `M` lags give
`||f(x)||_2^2 <= L sum_k u_k(x)^2`.

For any real `lambda` with `||lambda||_infty<=1`, we use the bound

    log E_0 exp(s sum_k lambda_k Y_k) <= C s^2 ||lambda||_2^2
    for |s|<=c.                                            (3)

The constants here and in the rest of this section depend only on the
fixed channel. To obtain (3), write the sum as `Z^T A Z-v tr(A)`, where
`A=Re(U^* diag(lambda) U)` is real symmetric,
`||A||_op<=||lambda||_infty` and `||A||_F<=||lambda||_2`. The norm
inequalities follow from the unitary similarity and taking the real
part. Here is the needed bounded-variable form of the
[Hanson–Wright moment bound][rv]. The centered diagonal part has
log moment generating function at most `C K^4 s^2 ||A||_F^2` by
Hoeffding's lemma. For the off-diagonal part, the same random split
as in (1) and Jensen bound its moment generating function by the
average over splits of `E exp(4s Z_I^T B Z_J)`, where `B=A[I,J]`.
Condition on `Z_J` and apply Hoeffding's lemma to obtain
`E exp(C K^2 s^2 ||B Z_J||_2^2)`. A standard Gaussian vector `G`
on the `I` coordinates writes that expression as an iterated
expectation of the exponential of a linear form in `Z_J`. A second
application of Hoeffding's lemma bounds it by
`E_G exp(C' K^4 s^2 ||B^T G||_2^2)`. In the singular value basis of
`B`, the log of this last expectation is a sum of
`-log(1-2C'K^4 s^2 sigma_i^2)/2`, at most
`C'' K^4 s^2 ||B||_F^2` if `|s|<=c/(K^2 ||B||_op)`. This condition
holds for sufficiently small absolute `|s|` since `||B||_op<=1`.
Cauchy–Schwarz combines the diagonal and off-diagonal bounds with
doubled `s`, proving (3) for the stated fixed range.

Condition on an output `x` of probability `s_x>0`. By Jensen and
then (3), for fixed small `s>0`,

    s sum_k lambda_k u_k(x) <= log(1/s_x) + C s^2 ||lambda||_2^2.

Choose `lambda_k` to be `u_k(x)` clipped to `[-1,1]`. The left inner
product equals `sum_k min(u_k(x)^2,|u_k(x)|)` and is at least
`||lambda||_2^2`. Taking `s` small enough to absorb the quadratic term
therefore gives

    sum_k min(u_k(x)^2,|u_k(x)|) <= C log(1/s_x).            (4)

For `R>=1`, the terms with `|u_k(x)|<=R` contribute at most `R` times
the sum in (4) to the squared norm. When `|u_k(x)|>R`, their square
is at most `4(|u_k(x)|-R/2)_+^2`. The convexity of
`y -> (|y|-R/2)_+^2` bounds the expectation of the latter terms by
`4 sum_k E_0[(|Y_k|-R/2)_+^2]`. Each `Y_k` has an exponential tail
with absolute constants, by (3) with `lambda` a signed coordinate
vector. Integrating the tail makes the sum at most `C L exp(-c R)`.
As `E_0[log(1/s_X)]<=b log 2`, we obtain

    E_0 sum_k u_k(X)^2 <= C (Rb + L exp(-c R)).

For `1<=b<=L`, choose `R=C_0 log(eL/b)` with a sufficiently large
absolute `C_0`. The second term is at most `b`, giving an energy
bound `C h_L(b)`. For `b>=L`, use Jensen and the bounded second
moments of `Y_k` to bound the energy by `C L`. At `b=0` it is zero.
Combining this with Parseval and (2) yields

    E_0 ||f(X)||_2^2 <= C L g_L(b).                         (5)

## 4. Pairwise and reference information after one sketch

Let `Q_d`, `Q0` be the output laws under `P_d`, `P0`, and let
`Qbar=(1/M)sum_d Q_d`. Write `fbar=(1/M)sum_d f_d`. The differences
of their densities relative to `Q0` are `(f_d-f_e)/L` or
`(f_d-fbar)/L`, since the common linear term cancels. Each density
for a truth or the reference is at least `rho^2`. Bounding KL by
chi-square and using `M>=L/3` for `L>=9` gives

    (1/M^2) sum_(d,e) KL(Q_d||Q_e)
      <= (2 rho^(-2)/(M L^2)) E_0 sum_d (f_d-fbar)^2
      <= C g_L(b)/L^2;

    (1/M) sum_d KL(Qbar||Q_d) <= C g_L(b)/L^2.               (6)

The pairwise factor two follows by expanding the squared differences.
The second bound uses the centered sum once. Both use (5). The bound
averages over all spacings because a short sketch can preserve
information about a preferred lag.

## 5. Transcript and minimax consequences

For nonadaptive maps, condition on the public seed and use independence
to add the one-read KL bounds for each fixed pair. Integrating the seed
and averaging pairs gives

    (1/M^2) sum_(d,e) KL(T_d||T_e) <= (C/L^2) sum_j g_L(b_j).

The same bound with `E_seed[sum_j g_L(b_j)]` applies if the budgets are
selected from the public seed before seeing the data. By convexity of
KL in its second argument the left side bounds the mutual information
between the uniform spacing and the transcript from above. Fano gives
a lower bound `(1-delta) log M - log 2 >= (3/8) log M` for `M>=4`.
For every `d!=e`, the two disjoint correct output sets give a binary
test with both errors at most `delta`. Bretagnolle–Huber yields
`KL(T_d||T_e)>=(t-2)log 2`; averaging over distinct pairs contributes
a factor `(M-1)/M`. The same averaged divergence bounds both terms
from above, and the maximum of the two lower bounds is at least half
their sum. This proves part 1.

For adaptive maps use `T_ref`, the transcript law when the raw input is
iid from `Pbar=(1/M)sum_d P_d`. Under the fixed-spacing experiment raw
input is iid from `P_d`. Conditional on the same transcript and seed
both protocols choose the same current encoder, and the next raw read is
independent of the past. The directed chain rule with reference first
uses a single history distribution for every spacing. Thus (6) gives

    (1/M) sum_d KL(T_ref||T_d) <= (C/L^2) E_ref[sum_j g_L(b_j)].

Map any out-of-family answer to a fixed spacing, so that the decision
`Dhat` takes values in `{1,...,M}` and retains the error guarantee.
Let `a_d=Pr_ref(Dhat!=d)` and `z_d=Pr_d(Dhat!=d)<=delta`. Data processing
with the binary event `Dhat!=d` gives
`KL(T_ref||T_d) >= a_d log(1/z_d)-log 2 >= a_d t log 2-log 2`.
Since `(1/M)sum_d a_d=1-1/M`, the average is at least
`((1-1/M)t-1)log 2 >= (5/12)t log 2` for `M>=4` and `t>=3`.
This proves part 2. A transcript-dependent stop within a fixed cap `n`
can be padded with constant outputs at zero bit cost. An adaptive
`log L` term at constant confidence does not follow from this directed
chain rule. A mixture with one spacing drawn once for the whole input
would also be a different reference experiment.

## 6. One-bit upper bounds on the two-defect family

Set `v=E_0 Z^2>0`, and normalize the lag statistic to
`U_j=F_j/(v sqrt(L))`. The `U_j` have zero mean and are orthonormal in
`L^2(P0)`: products on distinct unordered pairs are orthogonal, and
each statistic has `L` pair products. By (1) at `p=4`, the fourth
moments of all `U_j` are bounded by an absolute constant. Take a
fixed sufficiently large `A` and truncate `U_j` to `[-A,A]`, obtaining
`V_j`. Then

    ||V_j-U_j||_2 <= (E_0 U_j^4)^(1/2)/A <= 1/4.

The encoder for testing lag `j` sends one Bernoulli bit with success
probability `1/2 + V_j/(2A)` after seeing the raw read. Let `mu_j(d)`
be the bit's mean when the truth has lag `d`. The common linear term
of the likelihood cancels, giving for `d!=j`

    mu_j(j)-mu_j(d)
      = (v/(2A sqrt(L))) E_0[V_j(U_j-U_d)]
      >= v/(4A sqrt(L)).                                    (7)

Indeed `E_0[V_j U_j]>=3/4` and `|E_0[V_j U_d]|<=1/4` by
Cauchy–Schwarz. A threshold halfway between `mu_j(j)` and the greatest
`mu_j(d)` for `d!=j` therefore gives false acceptance and false rejection
probability at most `p` with `O(L log(1/p))` fresh encoded observations
of this lag, by Hoeffding. In this model thresholds can be precomputed
by finite enumeration of the laws. Alternatively approximate the
means to a fixed fraction of the known separation in (7). The bounds
allow fresh independent encoder coins.

**Nonadaptive.** Test all `M` lags with disjoint read batches at
`p=delta/M` and output the sole accepted lag when there is one. All
tests are correct with probability at least `1-delta`, by a union bound.
The total sample count is `O(M L(t+log M))`.

**Adaptive.** Start with all `M` lags. In round `r>=0`, if `m>=2`
lags remain, test every remaining lag with a fresh batch and
`p_r=delta/(8*2^r)`. Keep `ceil(m/2)` lags, giving precedence to
accepted lags, with ties and any fill positions decided deterministically.
Given the previous transcript and survival of the true lag, its test
fails with probability at most `p_r`. The expected number of falsely
accepted lags is at most `(m-1)p_r`. By Markov, the probability of at
least `ceil(m/2)` false acceptances is at most `2p_r`. When neither
event occurs, the true lag survives. Summing the conditional loss
bounds over rounds gives at most `sum_r 3p_r=3delta/4`. The size after
`r` rounds is `ceil(M/2^r)`, regardless of outcomes. While the algorithm
is running this is `O(M/2^r)`. The total sample count is consequently
`O(L M sum_(r>=0) 2^(-r)(t+r+1))=O(L^2 t)`.

These protocols prove the one-bit sample orders on this family.

**Grouping tests into a multi-bit message.** If `b` bits are available,
group up to `b` distinct candidate lags and test that group on the same
fresh reads. Each read contributes one bit for each group member, using
its separate clipped lag statistic and a fresh coin. The bits inside a
message may be correlated because they share the read. The bits testing
a fixed lag are independent across reads, which is the only independence
needed by Hoeffding. Fresh batches for different groups fit the original
protocol. The adaptive proof still bounds the expected number of false
acceptances without assuming independence among tests.

Run the halving rounds until at most `b` lags remain, with the same
`p_r` as above. The worst-case sizes are `m_r=ceil(M/2^r)` and the cost
per halving round is at most `C L ceil(m_r/b)(t+r+1)` reads. In those
rounds `m_r>b`, so `ceil(m_r/b)<=2m_r/b`; the sum is
`O(L (M/b)t)`. On the remaining group test all lags using one batch
with individual error at most `delta/(4b)`, at cost `O(L(t+log(b+1)))`.
This adds at most `delta/4` error. For one remaining lag no final test
is needed. Since `b<=M`, the resulting bound is
`O(L[(L/b)t+log(b+1)])`.

For fixed `t`, choose `b=ceil(L/log L)` (or `M` if smaller). The
grouped adaptive protocol uses `O(L log L)` reads, whereas the fixed-map
lower bound requires average budget `Omega(L)` at this sample scale.
Conversely, in an adaptive protocol with uniform budget `b<=M` and
`n<=C L log L` at fixed `t`, part 2 implies
`b log(eL/b) >= c' L/log L`. For any fixed small `a>0`, setting
`b_0=a L/(log L log log L)` gives
`b_0 log(eL/b_0)=(a+o(1)) L/log L` as `L` tends to infinity.
Monotonicity of `h_L` for `b<=L` gives the asserted lower order
by choosing `a<c'`. These comparisons concern bit and sample budgets.
No threshold preprocessing or word-RAM guarantee is required for the
test encoders.

## 7. Scope

This extends the range of compressors considered relative to the
block-histogram model, which can give stronger bounds for its own
restricted statistics. The benchmark-scale two-defect full-read upper
bound uses a cyclic autocorrelation calculation. See the archived
[full-read statistical bound][full-read] for comparison. The present
argument allows arbitrary short messages after processing each read,
and leaves open an algorithm that updates a large shared state directly
from raw reads, aggregates across reads before compressing, or uses
messages above the stated threshold. No result for the full computational
milestone or Lean proof is claimed.

The [bounded-block extension](block-sketch-information-506.md) covers
arbitrary compression after processing a small disjoint block of reads.

### Variable-length messages

The Fourier argument in section 3 also bounds variable-length
prefix-free messages. Use `b_0=H_0(X)/log 2`, the entropy in bits of
one encoder output when its current raw input has law `P0`. Equation
(4) is pointwise in the message. Its expected right side is exactly
`C H_0(X)`. The same choice `R=C_0 log(eL/b_0)` works for any real
`0<b_0<=L`, including `b_0<1`, and Jensen still gives the `C L` bound
for larger entropy. A zero-entropy message has zero projection.
Thus the bound (5) holds with `h_L(b_0)` in place of `g_L(b)`.
Equation (6) and the transcript lower bounds follow with the same
replacement, even if some of these encoders have very large output
alphabets.

If `ell(X)` denotes the length of a prefix-free binary code for the
encoder output, the entropy bound for prefix codes gives
`E_0 ell(X)>=b_0`. For every truth and for the reference input law,
the current read density relative to `P0` is at least `rho^2`.
It follows that `E_d ell(X)>=rho^2 E_0 ell(X)` and similarly under
the reference. For fixed maps at the optimal sample scale, Jensen
applied to the `h_L(b_0)` lower bound forces the average baseline
entropy to be `Omega(L)`, including averaging over independent seeds.
The expected transmitted length per read, averaged across the reads,
is therefore `Omega(L)` under every fixed two-defect truth. The same
conclusion applies under the reference experiment for adaptive maps
at `t>=log L`, by conditioning on the chosen encoder at each history.
This uses a self-delimiting code or an equivalent accounting for
message length. The bound leaves room for arbitrary rare long messages
while charging their expected cost.

Run `python3 docs/research/verify_506_short_sketch.py` for finite checks
of the projected likelihood identity for position-sensitive nonlinear
sketches, the averaged chi-square bounds, the adaptive chain rule
with the reference experiment specified in section 5, separation
under clipping in the one-bit lag test, and the conditional Fourier
identity and Parseval scaling. These are finite checks.

[blais-tan]: https://theoryofcomputing.org/articles/v009a029/
[rv]: https://doi.org/10.1214/ECP.v18-2865
[full-read]: ../../archive/research/notes/issue-506-20261208/full-length-noisy-sharp-506.md

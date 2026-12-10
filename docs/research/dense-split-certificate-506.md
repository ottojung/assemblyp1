# Dense split-sample count-one certification at exactly 5% noise (#506)

Status: **analytical candidate** for issue #506, milestone 2, at exactly
epsilon = 1/20 (5% symmetric substitutions), 2026-12-10. This is a draft
note for independent mathematical audit. It is based on the session-43
packet `dense-split-certificate/derivation.md` with
`verify_dense_split.py`; that packet named no individual author, and none
is inferred here. Independent inspection of the selection, certification,
centered Bernstein and sample-guard arguments, the note, verifier
integration and test runs are by SubQ Savant 1.4 Free (managed agent
identity).

Scope, repeated at the end: this note records an explicit sample/runtime
upper bound for a guarded dense-table estimator. It is **not** a uniform
minimax competitiveness theorem, it does **not** solve the 5% milestone,
and it includes **no Lean formalization**.

## 1. Claim

Target class: primitive unknown-length circular DNA words S of length
G >= L >= 2 with singleton own-length L-spectrum fibre, observed through n
oriented iid uniform-start reads of common length L with 5% independent
substitutions. The estimator is length-blind: it receives neither G nor B.

The claim is that there is a deterministic guarded estimator with
O(nL+L) bounded-word work on all inputs and error at most delta = 2^-t on
the promised class whenever, for a sufficiently large absolute C,

    n >= C [ D + t (G^4 U V^(L-1) + G^3 V^L) ] = C [ D + t G^4 W_G ],
    D = 4^L,  W_G = U V^(L-1) + V^L/G.                         (1)

This is an upper bound in the dense-table regime only. The derivation does
not claim that either D or V^L is necessary, does not claim equality with
a minimax threshold, and does not address the B=L boundary.

## 2. Exact 5% channel and second moments

The 5% channel has K(a,a) = 19/20 and K(a,b) = 1/60 for a != b; write
lambda = 14/15 so K = (1/60)1 + lambda e_a. Its inverse is M = K^-1 with
alpha = 59/56 on the diagonal and beta = -1/56 off it. Put

    V = 3307/3136,  U = 59/3136,  c = U/V = 59/3307.

Then 0 < U < V, 1 < alpha < V, and V - alpha = 3/3136 > 0.

For a word x of length L and noisy read y, let F_x(y) = prod_i M(x_i,y_i).
Then E F_x = p(x) = count(x)/G. Given a clean read z,

    E[F_x^2 | z] = V^(#matching x,z) U^(#different).

Splitting off z = x gives

    Var(F_x) <= E F_x^2 <= U V^(L-1) + p(x) V^L <= (1+c) V^L,

and averaging the conditional bound V^L gives Var(F_x) <= V^L as well.
For p(x) = 1/G set W_G = U V^(L-1) + V^L/G. Then W_G >= c V^L, and
|F_x| <= alpha^L =: R. These are exact rational identities, not asymptotic
statements.

## 3. Selection and centered Bernstein

Use n1 = floor(n/2) training reads and n2 = n - n1 independent certification
reads. Guard n >= 4, t <= n, D <= n/4 before allocating dense storage;
otherwise fall back. Under (1) with C large these guards hold.

Let p_hat(x) be the exact mean of F_x over the training block, and put
a = t + 2L + 4, Q = V^L, R = alpha^L. Choose an explicit rational radius u
with

    u >= 2 sqrt(Q a/n1) + 4 R a/n1,

for example a dyadic upper square root within factor two, which gives
u <= 4 sqrt(Q a/n1) + 4 R a/n1.

The variables X_i = F_x(Y_i) - p(x) are centered with |X_i| <= 2R and
variance at most Q. The corrected (centered, two-sided) Bernstein bound is

    P(|p_hat(x) - p(x)| >= z)
      <= 2 exp(-n1 z^2 / (2(Q + (2R) z/3))).

At z = 2s + 4v with s = sqrt(Q a/n1) and v = R a/n1, expanding gives
z^2 >= 2s^2 + (4/3) v z, hence the exponent is at least a. The union bound
over D = 4^L words gives

    P(exists x: |p_hat(x) - p(x)| >= u) <= 2D e^-a <= 2^(-t-3).      (2)

Call this uniform training event F.

On F and u <= 1/(8G), the set E = {x : p_hat(x) > 2u} is exactly the true
support: absent coordinates have p_hat <= u, while positive ones have
p_hat >= 1/G - u > 2u. Choose x0 in E minimizing p_hat with a fixed tie
order, and put m = p_hat(x0).

The count-one structural theorem (SingletonBESTDegree, HeavyCycleSpectrum,
and the #507 research record) says the spectrum of S has a coordinate of
count one. Every count-one coordinate has estimate at most 1/G + u, and
every coordinate of count at least two has estimate at least 2/G - u.
Since u <= 1/(8G),

    2/G - u >= 15/(8G) > 9/(8G) >= 1/G + u,

so the minimizer x0 has count one, p(x0) = 1/G, and

    1/G - u <= m <= 1/G + u.                                      (3)

This uses the uniform event F. It is not a concentration statement for the
selected index on the same data; the certification block below is
independent.

## 4. Independent scalar certification

Define the computable quantity

    W = U V^(L-1) + min(1, max(0, m + u)) V^L.

On F, (3) gives m + u >= 1/G, hence W >= W_G; and m + u <= 1/G + 2u, hence,
using u <= 1/(8G),

    W <= U V^(L-1) + (1/G + 2u) V^L <= (5/4) W_G.                  (4)

Condition on the whole training block on F. Then x0 and W are fixed, and
the n2 certification reads are still iid from the true noisy law. Split
them into k = 2(t+3) + 1 odd groups of q = floor(n2/k) reads (ignore the
remainder; fall back if q = 0). Compute each group mean of F_x0 exactly by
scanning the reads.

Each group mean has variance at most W/q. Chebyshev with a dyadic
a2 >= sqrt(8W/q) gives per-group error at least a2 with probability at most
1/8. For the independent median z,

    P(|z - p(x0)| >= a2 | training)
      <= 2^k (1/8)^(k/2) = 2^(-t-7/2) <= 2^(-t-3).                 (5)

Under (1), n2 >= n/2 and q >= n2/(2k) for n2 >= 2k, so q >= C3 G^4 W_G.
Together with (4) this gives a2 <= 1/(10G^2) for C3 (hence C) large.
Then z > 0 and

    |1/z - G| <= G^2 a2/(1 - G a2) <= (1/10)/(1 - 1/(10G)) < 1/2,

so h = round(1/z) = G. The optional interval
[1/(z+a2), 1/(z-a2)] has width at most 2a2/(z^2 - a2^2) < 1 on these
events, but it is not needed if the rounded h is used.

On any input, fall back if z <= 0 or h is outside [L,n]. Under (1), G <= n
automatically, so the guard does not fire on the promised class.

## 5. Spectrum rounding and output

At h = G, set c_hat(x) = round(h p_hat(x)) for x in E and zero outside.
Since h u <= 1/8, the vector is exactly the true integer L-spectrum on F.
Validate nonnegative counts, minimum positive count one, total h, and a
balanced connected positive de Bruijn graph. If validation fails, return
A^L. Otherwise one weighted Euler traversal spells a length-h circular word
in O(D+h) operations. The singleton own-length spectrum fibre ensures that
any valid spelling of the true counts is a rotation of S.

The training error (2) and the conditional certification error (5) sum to
at most 2^(-t-2) < delta = 2^-t.

## 6. Sample guard: D plus G^4 W_G

The bracket in (1) is exactly D + t G^4 W_G, because

    G^4 U V^(L-1) + G^3 V^L = G^3 (G U V^(L-1) + V^L) = G^4 W_G.

For the radius, a <= C0 G t (since G >= L >= 2 and t >= 3), R <= Q, n1 >= n/3
and n >= C c G^4 Q t (from W_G >= c V^L). Hence

    Q a/n1 <= C1/(C c G^3),   R a/n1 <= C1/(C c G^3),

and C large gives u <= 1/(8G) uniformly. Equivalently it suffices to have
n1 >= C2 Q G^2 a and n1 >= C2 R G a; both are absorbed by (1). The same
condition supplies q >= C3 G^4 W_G used in §4.

The dense-table term D is the cost of the D-bin histogram and one inverse
tensor; there is no separate D G candidate-scoring term because the length
is certified by the scalar block instead of a likelihood scan.

## 7. Exact bounded-word arithmetic and runtime

The guard D <= n implies L <= log_4 n. Hence 56^L, alpha^L, U^L and V^L have
bit length O(L) = O(log n). Training numerators are bounded by
n1 (59/56)^L with common denominator n1 56^L; group means use q 56^L.
All signed magnitudes therefore fit O(log n) bits. The dyadic square roots
are found by scanning O(log n) exponents and comparing squared powers with
O(1) word operations each. No transcendental logarithm is needed.

Worst-case work is O(nL+L): histogram O(nL), one inverse tensor O(LD) with
D <= n, one O(D) support scan, scalar block means and linear median O(nL),
then rounding, validation and one spelling O(D+n+L). This is a word-RAM
statement about bounded-word arithmetic; no machine-level implementation is
claimed. The verifier uses exact Python fractions.

## 8. What the verifier checks, and what it does not

`verify_506_dense_split.py` is a finite exact check, not a risk proof. Over
L = 2,3, G = L..L+4, and random words with a count-one coordinate it checks:

- K M = I and K M^2 = V/U coordinatewise;
- the inverse tensor recovers p(x) = count(x)/G exactly;
- the second-moment bounds Var <= U V^(L-1) + p V^L and Var <= V^L;
- support recovery, selected count-one, and the bounds W_G <= W <= (5/4)W_G
  for perturbations in {-u, 0, u} with u = 1/(8G);
- round(1/z) = G and exact spectrum rounding at a2 in
  {-1/(10G^2), 0, 1/(10G^2)};
- the Bernstein algebra z^2 >= 2s^2 + (4/3)vz on sample rationals.

It does **not** check the union-bound constant 2D e^-a <= 2^(-t-3), the
median binomial tail (5), or the asymptotic guard inequalities in §6.
Those are analytic steps checked by hand in this note, not by the verifier.
The perturbation test samples a subset of the uniform event ball, and the
count-one structural theorem is imported rather than re-proved.

## 9. Limits

This is an analytical candidate in the dense-table regime. The sample bound
still carries D = 4^L and an exponential V^L factor; existing 5% lower
bounds do not establish that either factor is necessary in all regimes.
The B=L sharp statistical order is much smaller than this sufficient bound
for large L. The route is useful only as a guarded dense-regime asset inside
a future adaptive estimator. No new rates, unrestricted lower bound,
manuscript claim, or Lean formalization are proposed. Independent
mathematical audit remains required.

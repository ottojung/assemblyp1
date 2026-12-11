# Bounded-ambiguity near-full length certificate at exactly 5% noise (#506)

Status: **draft analytical candidate**, not independently reviewed
(review pending). Issue #506 milestone 2, exactly epsilon = 1/20 (5%
symmetric substitutions), 2026-12-10. This note consolidates the session-44
source packet `derivation.md` and `verify_bounded_ambiguity_length.py` from
`session44-packets/bounded-ambiguity-length-certificate/`.

The result extends the separated near-full length certificate
[separated-length-certificate-506.md](separated-length-certificate-506.md)
to a bounded rotation-ambiguity subgroup of order at most Q, with
1 <= Q <= 6 fixed once as an algorithm-design constant. It uses the
near-full bounded-ambiguity candidate generator developed in **draft PR
#536** (the near-full companion to the bounded-rotation-ambiguity note),
which is **not merged**; this note therefore depends on that draft
generator and cannot be promoted before the generator is independently
reviewed and merged. The dependency is on both its near-full
single-proposed-length path and its full-length (h = L) path.

This is **not a global theorem**: it is a single-output estimator on the
bounded-ambiguity subclass (A) below in the near-full band 5h < 6L, not a
uniform 5% solution, not a minimax-competitiveness statement, and not a
Lean formalization. No selector outside (A) is claimed. Independent review
of both this argument and the #536 generator dependency is pending.

Provenance: the source packet named no individual author, and no author is
inferred here. Consolidation, exact-constant rechecking, verifier
integration and the bounded test run for this publication are by SubQ
Savant 1.4 Free (managed AI agent identity, Subquadratic).

## 0. Bounded evidence

Bounded computational evidence, reproducible from the repository root with
`python3 docs/research/verify_506_bounded_ambiguity_length.py`:

    rational recovery=10680; guard/constants=1068; stable endpoint implications=72000; Q=7 collision verified

The verifier checks, with exact rational arithmetic and for every Q = 1..6:
the threshold-separation coefficient 12(Q+1)lambda^2 - lambda > 8Q + 7; the
Chebyshev union constant 2^17(Q+1)^2/C_Q <= 1/64; for every L = 2..179 the
bounds eta <= e and 4L eta <= 1/64; pairwise separation of all admissible
rationals c/h by more than 1/(4L^2) in the band 5h < 6L; exact recovery of
(c,h) from z perturbed by up to 8e; and the stable endpoint implications for
random admissible threshold configurations. It also records the Q = 7
collision 6/6 = 7/7 that explains the Q <= 6 restriction. These are finite
bounded checks only, not a risk proof and not a substitute for independent
review of the analytical argument.

## 1. Statement

Fix an algorithm-design constant 1 <= Q <= 6. True length h is unknown,
L <= h, 5h < 6L, k = h-L, b = ceil(log2 L),
a = ceil(sqrt(16 L b)). Use A_Q and
a_h = ceil(sqrt(A_Q h ceil(log2 h))) from the partial-rotation-ambiguity
candidate generator of draft PR #536. Suppose there exists a subgroup
H0 <= Z_h of order <= Q and

    D_s(S) >= 2k + 12(Q+1)a_h  for every s outside H0.       (A)

Neither S, h, H0 nor D_s is input. This is a stronger sufficient subclass
premise than the candidate generator needs. There is a length-blind
deterministic guarded estimator with O_Q(nL + L) worst-case bounded-word
work and failure <= 2^-t on (A), using sufficient samples
O_Q(L(t + log L)) when B = L and O_Q(L^3 t) when B > L and h is in the
near-full band. As in the separated-length note, the established full-read
and adjacent-length minimax lower bounds pay these budgets for a
sufficiently large constant factor of N*(B,L,1/20,2^-t), but only the
stated subclass is covered. No claim of uniform minimax optimality, nor of
minimax order within this subclass.

## 2. Good anchor and the finite threshold grid

Take one noisy anchor R, with latent start a0. The good-anchor event is
exactly as in separated-length-certificate:

    |Hamming(R,W_s) - (epsilon L + lambda d_s)| < a
       for every start s,
    d_s = Hamming(W_a0,W_s), epsilon = 1/20, lambda = 14/15.

Hoeffding and union bound give failure <= 4 L 2^(-32b) <= 1/64.
Condition on a fixed good anchor. For a fresh read with start s, the
conditional mean of its direct, UNALIGNED mismatch score is

    mu_s = epsilon L + lambda Hamming(R,W_s).

It is within lambda*a of p0 L + lambda^2 d_s, p0 = 29/300.
For the anchor start mu_a0 <= p0 L + a. For s-a0 outside H0,
d_s >= D_(s-a0) - k >= 12(Q+1)a_h >= 12(Q+1)a, hence

    mu_s >= p0 L + [12(Q+1)lambda^2 - lambda] a
         > p0 L + (8Q+7)a.

The last strict inequality holds for every Q >= 1 by elementary
arithmetic at lambda = 14/15.

For j = 0,...,Q define central thresholds

    T_j = p0 L + (8j+4)a,
    T_j^- = T_j - 2a,  T_j^+ = T_j + 2a.

They are rational, with denominator 300. The expanded closed bands
[T_j - 3a, T_j + 3a] are pairwise disjoint, since centers are spaced by 8a.
None contains a mean from outside the H0 coset. At most Q means from the H0
coset occupy these Q+1 bands, so at least one expanded band contains no
mean. The anchor start is below every T_j (and indeed below every T_j^-).

Given R, a0, s, Hoeffding for the independent noise of a fresh read gives
P(|score - mu_s| >= a) <= 2 exp(-2a^2/L). For a single directional tail at
distance >= a, the bound is eta = exp(-2a^2/L) <= 2^(-32b). Use only
directional tails below.

## 3. Stable threshold selection without knowing the clean means

Let p_j^-, p_j^+ be the conditional acceptance probabilities of the scores
<= T_j^-, <= T_j^+, respectively, given the anchor. For every j let
c_j = #{s : mu_s <= T_j}. Then 1 <= c_j <= Q. For every s with
mu_s <= T_j, high threshold is at least 2a above mu_s, so high acceptance
probability is >= 1 - eta. For every s with mu_s > T_j, low threshold is
more than 2a below mu_s, so low acceptance probability is <= eta. Thus

    p_j^+ >= c_j/h - eta,
    p_j^- <= c_j/h + eta.

Also p_j^- <= p_j^+ <= Q/h + eta <= (Q+1)/h, since every outside-H0 mean
is above T_j^+ + a. For an empty expanded band (exists by Section 2), both
thresholds are at least a from every mean, on the same side for each s.
Consequently both acceptance probabilities are within eta of c_j/h and
their gap <= 2eta.

Set e = 1/(256 L^2), so eta <= e for L >= 2. Use m = C_Q L^3 fresh reads,
C_Q = 2^28 (Q+1)^2, and calculate both empirical frequencies z_j^-, z_j^+
for every j. A read's single mismatch score can be compared to all
2(Q+1) thresholds in O_Q(L) total work. Conditional on the good anchor, the
indicators for a fixed threshold are iid with variance at most (Q+1)/h per
read. By Chebyshev,

    P(|z_j^+ - p_j^+| >= e) <= (Q+1)/(h m e^2)
                       <= 2^16 (Q+1)/C_Q

using h >= L, and the same bound for z_j^-.
A union over 2(Q+1) frequencies yields <= 2^17(Q+1)^2/C_Q <= 1/64.
They need not be independent across thresholds.
Thus with conditional probability >= 1 - 1/64 all empirical errors are < e.

Choose the first threshold pair with z_j^+ - z_j^- <= 4e.
Such a pair exists on the good event, because an empty band has true gap
<= 2eta <= 2e and empirical errors < e. For the chosen pair, its true gap is
<= 6e. Since p_j^+ >= c_j/h - eta and p_j^- <= c_j/h + eta, both endpoints
are within 6e + eta <= 7e of c_j/h. For example
p_j^- = p_j^+ - (p_j^+ - p_j^-) >= c_j/h - eta - 6e. Take z = z_j^- (or the
midpoint); then

    |z - c_j/h| <= 8e.

This handles a data-dependent selected pair. We did not assume that the
selected pair is the empty one, or that the unknown c_j is exactly the size
of H0. On any failure to find a pair, output the length fallback L.

## 4. Exact denominator recovery in the narrow length band

For integers 1 <= c <= Q <= 6 and L <= h with 5h < 6L, the rationals c/h are
all distinct as pairs (c,h). Indeed equality with another (c',h') would
imply h'/h = c'/c. If c != c', after ordering the ratio of the larger
numerator to the smaller is at least 6/5, whereas the ratio of two
admissible lengths is strictly less than 6/5. Thus c = c' and h = h'.

Moreover distinct such rational values differ by at least 1/(h h') >
1/(4L^2), from their nonzero integer cross-difference. Since
16e = 1/(16L^2) < 1/(4L^2), the unique closest rational c/h to z on the
preceding good event is the true pair. Enumerate all O_Q(L) pairs and choose
the least minimizer in a fixed order, using integer cross-multiplication on
the count z = M/m. Output its h. No assumption of a reduced fraction or
coprimality of c and h is needed. The restriction Q <= 6 is essential to
this simple uniqueness argument: for Q >= 7, numerator ratios such as 7/6
lie inside the band.

Group failure probability is <= 1/32 by the anchor and frequency events.
Use g = t+2 independent groups, and Boyer-Moore cancellation on their length
estimates. Probability of no strict true majority is at most
2^g (1/16)^(g/2) = 2^-g <= delta/4. The work per group is O_Q(mL + L); all
thresholds, counts, numerator comparisons, and loops use bounded integer
words on guarded input.

## 5. A joint unknown-length estimator

As in separated-length-certificate split input into halves. If
(m+1)g <= floor(n/2), estimate length from first half, then run the
near-full bounded-ambiguity single-proposed-length generator at that
selected h on the independent second half, with confidence exponent t+2.
Premise (A) implies its separation condition. The certification guard can
be strengthened to also require a conservative sufficient generator budget
for every admissible h (e.g. n2 >= 2(C_gen+1)L(t+2+2b), where C_gen is the
fixed constant from that generator). If either guard fails, run the
full-length bounded-ambiguity generator at h = L on all reads, with
exponent t+2 and its own guard. For B = L and (A), either branch is correct
above C_1(Q)L(t+b) samples. For B > L, C_2(Q)L^3 t pays both certification
and second-block guards. Conditional on true length selection the second
block is still iid; union bound gives error <= delta/2 (or <= delta/4 in
small-sample full-length branch). No length enumeration of expensive
candidates, only the O_Q(L) cheap rational mass enumeration per group.
Overall O_Q(nL + L) on all inputs, with saturating products, normalized
dyadic confidence and explicit output as in earlier notes.

## 6. Limits and verification status

This extends the separated-start length certificate to bounded ambiguity
<= 6 in the near-full band under the stronger separation (A). It does not
solve large ambiguity, arbitrary candidate selection, or the uniform noisy
benchmark. The constants and Q are fixed; no growing-Q claim. At Q >= 7 the
simple rational denominator uniqueness fails; other features might help,
but no such proof is given. Independent mathematical review and exact
bounded checks are required before promotion beyond analytical candidate.

Dependency and non-claims:

- The near-full and full-length bounded-ambiguity generator used in §5 is
  the draft in PR #536, not a merged, independently reviewed result. If that
  generator changes, this certificate's guard constants and premise
  implication must be rechecked.
- Only the bounded-ambiguity subclass (A) with Q <= 6 in the near-full band
  is covered. There is no uniform 5% theorem, no global minimax claim, and
  no claim at Q >= 7.
- No Lean theorem or formalization is included; the verifier is finite
  bounded arithmetic evidence, not the analytical proof.
- Independent review is pending.

The documentation integrity check `python3 scripts/check-research-docs.py`
passes for this change.

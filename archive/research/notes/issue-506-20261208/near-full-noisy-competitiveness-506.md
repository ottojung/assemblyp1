# Near-full-length noisy competitiveness at every positive nonsingular rate

Issue #506, round 3, 2026-12-07. Analytical extension of
full-length-noisy-sharp-506.md and the independently reviewed
finite-list selector. This is a restricted B/L regime, not a
solution of all high-noise lengths.

## Result

Fix rational \(0<\varepsilon<1,\ \varepsilon\ne3/4\).
There is a single randomized polynomial-bit-time length-blind
estimator A such that for every
\[
 L\le B\le \lfloor18L/17\rfloor,\qquad 0<\delta\le1/8,
\]
\[
 n\ge C_\varepsilon N^*(B,L,\varepsilon,\delta)
 \Longrightarrow
 \sup_{S\in\mathcal C(B,L)}P_S[A\not\sim S]\le\delta.
\]
A is given L, n, ε, δ only, not B or G. The constant is independent
of B,L,δ. For B=L the sharp explicit order is
\(\Theta_\varepsilon(L\log(L/\delta))\).
For B>L in this interval the result establishes competitiveness
with the unknown minimax optimum, not an explicit noisy rate.

## 1. Known-proposed-length moment generation from incomplete reads

Suppose the true length is h with L<=h<=18L/17. Let k=h-L
be the number of unobserved positions of an h-circle in one
read. For a tuple of r<=9 cyclic offsets
\(t_1=0,t_2,\ldots,t_r\in\mathbb Z_h\), let V be the set of
translations j modulo h for which all residues
\(j+t_\ell\) lie in the observed interval {0,...,L-1}.
Each offset excludes exactly k translations, so
\[
 |V|\ge h-rk\ge h/2.
\]
For an observed read, use the average over j∈V of the
degree-r inverse-channel statistic from the full-length
note. Group repeated offsets as powers f^m at one site.
The expectation over the uniform latent start and noise is
exactly \(D_r(t_1,\ldots,t_r)/h\), where D_r is the integer
cyclic correlation of the true h-word. This is true even
for wraparound offsets: each accepted j+t_l is reduced
modulo h before indexing the explicit read.

Conditional on the latent start, distinct summands have
independent noise unless their coordinate sets intersect;
each intersects at most r² others. Since |V|>=h/2 and
the statistic is bounded by a fixed noise-dependent constant,
the conditional variance is <=Cε/h.

The conditional expectation is a partial average of the
h clean translated products, all bounded by 4^r. The complete
average is invariant under the latent start. Removing at
most rk terms changes that average by at most
\(2\cdot4^r rk/h\) (using |V|>=h/2, or compare two weighted
averages directly). Therefore the variance of the conditional
mean is <=C k²/h², and the total variance is
\[
 O_\varepsilon(1/h+k^2/h^2).
\]
Median-of-means with Oε(h+k²) reads per block and
O(log(h/δ)) blocks, then integer rounding of h times each
mean, recovers every degree<=9 cyclic count simultaneously.
There are O(h^8) moment queries. With exact counts the
phase-CRT algorithm reconstructs the h-word up to rotation,
in deterministic polynomial bit time. Sufficient first-block
sample count:
\[
 n_1\ge C_\varepsilon(h+k^2)\log(h/\delta).
\]
This is at most \(C_\varepsilon h^2\log(h/\delta)
=O_\varepsilon(h^3\log(1/\delta))\).
No higher-order noise amplification growing with h occurs,
since the degree is at most nine. All constants may depend
strongly on ε, which is fixed.

## 2. Unknown length and minimax comparison

Given L, enumerate proposed h=L,...,floor(18L/17).
For each h run the preceding moment generator on the
first half of the observed reads, computing its offsets
and valid translation sets using h. A wrong guess need
not yield consistent integer moments; use the bounded
guards from the phase reconstruction and discard invalid
or nonprimitive/non-singleton outputs using the exact
membership check in the competitiveness note. At most
one candidate per h, sorted by length.

At the true h=G, the proof of §1 gives truth in the list
with probability >=1-δ/4 when the sufficient bound holds.
The first-half list is independent of the held-out
second half. For B>L the existing adjacent-length lower
bound gives \(N^*\ge c_\varepsilon B^4/L\log(1/\delta)
\ge c_\varepsilon B^3\log(1/\delta)\), which pays
for §1 and the original certified finite-list selector.
The prefix through B contains truth and is a subset
of the benchmark class, even when the list also has
longer guesses up to floor(18L/17). This proof works
at any fixed positive ε<1 except the singular rate,
not just the variance-guided range.

At B=L, use the same hybrid threshold
\(T=K_\varepsilon L^3\lceil\log(16/\delta)\rceil\)
as in the full-length note: for n<T run the sharp
full-length estimator; for n>=T run the above length
enumeration and selector. The latter's generator is paid
for even when true G=L, and the prefix through L has
risk bounded by the actual full-length minimax rule.
At B>L the length-inference lower bound ensures n>=T
whenever n>=Cε N* with sufficiently large Cε.
Therefore one algorithm covers the entire stated range.

For rates below the earlier 52.1% threshold, this generator
may be used for near-full guesses and the variance-guided
generator for the remaining guesses; the all-B theorem is
unchanged. For rates above that threshold, no constant
competitiveness for B>18L/17 is claimed here. The endpoint
ε=1 has the same moment-generation upper bound but the
uniform B>L lower bound used to pay it has not been proved
at that endpoint.

## 3. Verification and scope

This is an analytical proof candidate. The full-length
phase verifier covers the algebraic part. The new variance
bound rests on independent substitutions and uniformly
placed reads, including the between-start term k²/h²;
dropping that term would be unjustified for incomplete
reads. No claim that partial reads are cyclically shifted
full-length observations. A bounded exact marginal test
of the statistic and a separate independent review are
appropriate next checks.

Run `python3 docs/research/verify_506_partial_moments.py`. All 450
bounded placement, overlap and conditional-mean checks passed at
h=18,19,36,53,72, with degrees 1..9. Exact rational channel
enumeration also verified the incomplete-read moment expectation
on a small example (for the individual patterns that fit).
These are finite checks, not a uniform proof.

# Noisy near-length testing by cross-validated periodic templates

Issue #506, 2026-12-07, round 3. Analytical lemma; not a minimax
upper bound, not a kernel-checked result. Extends the common-lag
test in audit-and-noisy-rate-frontier-506.md to multiple periods.

## Statement

Fix an informative symmetric substitution rate \(0<\varepsilon\le1\),
\(\varepsilon\ne3/4\), and let \(\lambda=1-4\varepsilon/3\). For the polynomial-bit-time claim take ε rational; the separation holds for real informative ε.
Let two realizable clean spectra \(c,d\) of comparable lengths
\(g,h=g+\Delta\), \(g,h\asymp G\), \(2\le L\le g\), obey the
close-count conditions in the clean minimax proof: \(d-c=k\ge0\)
is a nonzero balanced circulation supported on heavy edges of a
primitive singleton truth, with at least one unchanged edge.
The support of k is a union of disjoint directed simple cycles
with total number of edges <=Δ. The changed read types are
precisely length-L windows of those periodic cycles.

There is a constant \(C_\varepsilon\) such that, if
\[
 L\ge C_\varepsilon\Delta\log(8G),
\]
then the two noisy read laws can be distinguished with both
errors <=δ by a deterministic polynomial-time test using
\[
 O_\varepsilon\left(\frac{G^4}{L\Delta^2}\log(1/\delta)\right)
\]
iid reads. In particular their squared Hellinger distance is
\(\Omega_\varepsilon(L\Delta^2/G^4)\). Constants in the
comparability of g,h,G must be absolute (e.g. the existing
[0.89G,1.12G] interval). No assumption that all cycle periods
divide one common short lag.

## Proof

Let \(P=c/g\), \(Q=d/h\) and \(J=k/\Delta\) be clean laws.
Thus \(Q=(g/h)P+(\Delta/h)J\). Define \(\mathcal T\) to be the
set of at most Δ distinct L-words in the support of k. Each
is a restriction of a bi-infinite periodic word of period <=Δ.
For any two distinct templates, their bi-infinite words cannot agree
on p+q consecutive positions for their periods p,q: the elementary
agreement lemma from the clean proof would force equality everywhere.
Since p+q<=2Δ, every interval of length 2Δ contains a mismatch.
Hence on either contiguous half I1,I2 of the L coordinates their
Hamming distance is at least floor(min(|I1|,|I2|)/(2Δ)).
The displayed L condition implies this is at least a sufficiently
large noise-dependent multiple of log(8G).

Train a template classifier on one half \(I_b\) of an observed
read by selecting the template maximizing
\(\operatorname{sign}(\lambda)\) times the number of exact matches
with that half (fixed tie rule). When the latent half equals
a template, the expected signed score gap to a different
template is \(|\lambda|\) times their Hamming distance.
The score-gap summands are independent over the positions
where the templates differ and belong to [-1,1].
Hoeffding and a union bound over at most Δ templates show
that either classifier returns the correct template with
probability at least \(1-\eta\), where we can take
\(\eta=1/(100G L)\) by increasing \(C_\varepsilon\).
This applies whenever the latent *half* matches a template
exactly, even if the other half is unrelated. If there is only
one template the error is zero. The sign rule works also at
ε=1 and at ε>3/4.

Define \(Z_a(y)=(1_{y=a}-\varepsilon/3)/\lambda\) and
let \(\widehat t_b\) be the prediction from half \(I_b\).
The cross-validated statistic is
\[
 T(Y)=\frac1L\left(
  \sum_{i\in I_2}(1-Z_{(\widehat t_1)_i}(Y_i))+
  \sum_{i\in I_1}(1-Z_{(\widehat t_2)_i}(Y_i))
 \right).
\]
The noisy score can be negative, but its expectation conditional
on the latent read equals the expected clean cross loss \(D\),
defined by replacing each corrected indicator by the true
mismatch indicator with the predicted letter. Here \(0\le D\le1\).

To justify the variance carefully, write \(T=D+E_1+E_2\),
where \(E_b\) is the difference between noisy and clean
scores on the held-out half (normalized by L). Conditional
on the latent read and the training half, its terms on the
held-out half are independent centered variables, each with
bounded variance depending only on ε. Thus
\(\mathbb E E_b^2\le C_\varepsilon/L\) and \(\mathbb E E_b=0\).
We need no independence between \(E_1,E_2,D\).
Consequently under any latent read law R, with
\(\mu_R=\mathbb E_R T=\mathbb E_R D\),
\[
 \operatorname{Var}_{R K^{\otimes L}}T
 \le \mathbb E T^2
 \le 3(\mu_R+2C_\varepsilon/L).
\]

If the latent read is a template, both classifiers are correct
except with probability <=2η, and the expected loss is <=2η.
Thus \(\mu_J\le2\eta\).
If a clean read x is not a template, there are two cases.
If either of its halves equals no template half, the corresponding
held-out score has at least one mismatch for every prediction.
Otherwise both halves equal unique template restrictions
(the restrictions are distinct by the distance bound), and
these two templates must differ, because x is not a template.
On the event that both classifiers return the templates
matching their own halves (probability >=1-2η), cross prediction
produces at least one mismatch. Thus in either case
\(\mathbb E[D\mid x]\ge (1-2\eta)/L\).

By the earlier periodicity lemma, the smaller spelling contains
at least \(L-2\Delta\ge L/2\) unchanged-edge occurrences (the
displayed L condition ensures Δ<=L/4). None is a template.
Therefore \(\mu_P\ge (1-2\eta)/(2g)\ge c/G\).
Taking the constant in η smaller if necessary, \(\mu_J\le\mu_P/2\).
The expected-score gap is
\[
 \mu_P-\mu_Q=(\Delta/h)(\mu_P-\mu_J)
 \ge c\Delta\mu_P/G,
\]
and both laws have variance <=\(C_\varepsilon(1/L+\mu_P)\).
The Cauchy-Schwarz inequality
\[
 (\mu_P-\mu_Q)^2\le
 4H^2(PK^{\otimes L},QK^{\otimes L})
 (\mathbb E_{PK} T^2+\mathbb E_{QK}T^2)
\]
follows by factoring the difference of two densities into
the difference and sum of their square roots.
The preceding second moment and gap estimates therefore yield
\[
 H^2(PK^{\otimes L},QK^{\otimes L})
 \ge c_\varepsilon
 \frac{\Delta^2\mu_P^2}{G^2(1/L+\mu_P)}
 \ge c'_\varepsilon\frac{L\Delta^2}{G^4},
\]
where the last inequality uses \(\mu_P\ge c/G\), \(L\le G\),
and monotonicity of \(x^2/(1/L+x)\) for x>=0.
For a deterministic polynomial-time test of these two known
explicit candidates, use their exact likelihood ratio with threshold
one (ties fixed). Each of its two errors is at most
\((1-H^2)^n\) by the square-root likelihood bound, hence the
stated n suffices. Evaluating each candidate law sums at most h
product-channel terms; at fixed rational ε all comparisons use
polynomial bit lengths. The proof statistic T establishes separation
without requiring exact summation of its mean over 4^L noisy words,
and the implemented binary test need not compute T at all.

## Significance and limits

This eliminates the common-multiple obstruction of the previous lag
test for all close candidate increments with Δ up to
\(c_\varepsilon L/\log G\), even when the lcm of their periods
exceeds L. It applies at every informative fixed noise rate,
including ε=1. It does not prove that arbitrary noisy candidate
laws satisfy the clean close-count filter; nor does it handle
the entire large-Δ range. No general explicit noisy minimax
formula follows. The test uses independent halves of the *same*
read, which is legitimate only for the independent substitution
model, not arbitrary correlated sequencing errors.

## Subsequent recurrence test

[annihilating-recurrence-noisy-506.md](annihilating-recurrence-noisy-506.md)
uses a degree-two unbiased residual square to handle multiple
periods whenever their distinct-period sum P<L. It needs no
common short lag or logarithmic template-separation condition,
at the cost of a coefficient-dependent constant. Its close-count
scope is unchanged.

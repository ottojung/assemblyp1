# Relative-risk minimax certification with a deterministic final vote

Issue #506, 2026-12-08 UTC, round 5. Analytical improvement of the
moderate-confidence branch in unknown-length-competitiveness-506.md.
No change to the noisy candidate-generation guarantee or minimax
benchmark; the previously audited high-confidence branch remains valid.

## Result

For a length-ordered list of M<=n explicitly evaluable and samplable
candidate laws, independent of m held-out iid observations, suppose
a prefix containing the truth has minimax risk <=δ at s samples.
For m>=C s with an absolute C, δ=2^(-t) in [1/n,1/8], there is
a randomized polynomial-time selector that is not told s or the
good prefix, with error <=3δ/4. The training randomness is synthetic;
the final decision given trained rules and real data is deterministic.

For a queried prefix of size k, the new moderate-confidence routine
uses O(log(k+1)/δ) rounds and O(log(M T_max/δ)/δ) synthetic
datasets per hypothesis per round. This replaces the former
O(log k/δ²) rounds and O(log(M T_max/δ)/δ²) synthetic datasets
per hypothesis per round. Thus the dependence on confidence in the
number of simulated datasets improves from δ^-4 to δ^-2 (apart
from logarithms). With binary prefix search the number of queried
prefixes is O(log(M+1)), not M.

This is still an existence-level polynomial bound; it is not a
practical runtime claim or an end-to-end input-linear noisy theorem.

## 1. Confidence amplification and relative estimation

For any prefix admitting risk δ at s samples, use 15 independent
s-sample applications of that rule followed by majority (fallback
if no strict majority). If the majority is wrong, at least 8 of
15 applications erred. Its max risk is bounded by
\(2^{15}\delta^8\le\delta/64\) for δ<=1/8.
Thus if m>=15s, the prefix's minimax risk \(V\le\delta/64\);
discard excess observations in this existence proof. All smaller
prefixes inherit the same risk bound by redirecting outputs outside
their prefix, preserving every correct decision.

Let \(a=\delta/256\). For a Bernoulli risk r and its estimate
\(\widehat r\) from R independent synthetic datasets,
Bernstein gives
\[
 \Pr(|\widehat r-r|>r/2+a)\le2\exp(-c R a)
\]
for an absolute c>0. Indeed the variance is <=r, and
\(u=r/2+a\) obeys \(r\le2u,\ u\ge a\), so
\(u^2/(2r+2u/3)\ge c a\). The bound applies to every fixed
rule and hypothesis, even when r=0 (then the event is empty).
We need not estimate tiny risks to additive accuracy δ
with a Hoeffding cost δ^-2.

## 2. Small-loss multiplicative weights

For a prefix of k laws, initialize positive rational weights
w_i=1. At each round t, use the exact MAP rule for the current
prior \(\pi_{t,i}=w_i/\sum_j w_j\),
with fixed deterministic tie-breaking. Its true weighted risk
is at most the minimax value V at m observations: any minimax
rule has weighted risk <=V, and MAP is the Bayes best response.
Draw fresh independent synthetic m-read datasets from each hypothesis, independent of prior training history and of held-out real observations,
and estimate its error \(r_{t,i}\), obtaining \(\widehat r_{t,i}\).
Update
\[
 w_i\leftarrow w_i(1+\widehat r_{t,i}).
\]
This is rational arithmetic; record the pre-update weights
and the estimates. Take
\[
 T=\left\lceil 128\,\lceil\log_2(k+1)\rceil/\delta\right\rceil.
\]
Let T_max be this expression with k=M. Use
\(R=\lceil C a^{-1}\lceil\log_2(16M^2T_{\max}/\delta)\rceil\rceil\)
synthetic datasets per hypothesis and round.
With sufficiently large absolute C, conditional Bernstein
and the union bound over all potential queried prefixes/rounds
give probability >=1-δ/8 that every estimate actually computed
satisfies the relative accuracy bound above. This remains true
when queried prefix indices depend on earlier training: condition
on the history fixing each query, then use fresh datasets.
There are at most M² T_max such risk estimates if each prefix
is queried at most once, so the displayed deterministic budget
is conservative.

On this good training event, if \(V\le\delta/64\), then
\[
 \sum_i\pi_{t,i}\widehat r_{t,i}
 \le \tfrac32 V+a\le7\delta/256 .
\]
Let W be the total weight. The growth satisfies
\(\log(W_{t+1}/W_t)=\log(1+\sum_i\pi_{t,i}\widehat r_{t,i})
\le\sum_i\pi_{t,i}\widehat r_{t,i}\).
For any one hypothesis \(i\), since \(0\le\widehat r\le1\),
concavity gives \(\log(1+\widehat r)\ge\widehat r\log2\).
Compare the product growth of w_i to W_T to conclude
\[
 \max_i T^{-1}\sum_{t=1}^T\widehat r_{t,i}
 \le\frac{\log k/T+7\delta/256}{\log2}
 \le\frac{9\delta}{256\log2}<\delta/16.
\]
The last strict inequality uses \(9<16\log2\).

Certify a prefix if its maximum average empirical risk is
<=δ/16. Every prefix with V<=δ/64 certifies on the good event.
Conversely, for **any** certified prefix, the relative lower
accuracy \(\widehat r\ge r/2-a\) implies
\[
 \max_i T^{-1}\sum_t r_{t,i}\le\delta/8+2a=17\delta/128.
\]
This converse does not assume the prefix is inside the evaluation
ceiling or that its minimax risk is small. That is exactly why
it can certify candidates longer than the true benchmark cap.

## 3. Binary search without assuming monotone certificates

Let k* be a prefix containing truth that has risk <=δ at s
samples; all prefixes <=k* certify on the training good event.
Start lo=0, hi=M, query the upper midpoint, increase lo on
certification and otherwise decrease hi to mid-1.
Until lo>=k*, hi>=k* always holds, since no prefix <=k*
can be rejected. Hence termination gives a certified lo>=k*.
The certificates may behave nonmonotonically above k*; the
argument does not assume otherwise. Store the trained priors
of the best certified prefix. If no prefix certifies, return A^L in the genome application (or a fixed label for a nonempty generic list). Under the theorem hypothesis this can occur only on the budgeted bad training event.
At most ceil(log2(M+1)) prefix queries are required.

## 4. Deterministic plurality decision

On the independent held-out m real observations, apply the
recorded T MAP rules of the selected prefix and choose their
plurality label, with fixed ties. If the chosen label is not
the truth i, at most half the rules selected i: otherwise i
would have a strict majority. Consequently, pointwise,
\[
 1_{\{\text{plurality}\ne i\}}
 \le 2T^{-1}\sum_t1_{\{d_t\ne i\}}.
\]
Conditional on the trained certificate, its risk is therefore
<=\(17\delta/64\), uniformly for all labels in that prefix.
Combine the training failure <=δ/8 and the bounded-rational
sampling truncation coupling <=δ/16 to get total selector
error <=\(29\delta/64<3\delta/4\).
The generator's δ/4 failure budget is unchanged.
No synthetic random draw is needed to choose one final rule.

## 5. Bit complexity and sample accounting

For δ>=1/n all round and simulation counts are polynomial
in n. The rational weights have bit length O(T log(R+1))
per coordinate (a product of T factors with denominator R);
no renormalization is necessary for polynomial bit complexity.
All MAP comparisons use exact rational likelihoods with
the same polynomial bit bounds as the original proof.
The total number of single-read synthetic draws is at most
\(m M^2 T_{\max}R\), each requiring polynomially bounded
random choices for sampling a start and its L noisy bases.
Thus one deterministic polynomial cap on random-draw calls
is e.g. \(U= (L+2)mM^2T_{\max}R+1\).
Truncate rational rejection after O(log(U/δ)) independent
attempts and couple to ideal draws, charging at most δ/16.
The selector uses only n,L,δ and its candidate laws, not B or s.
Its m requirement (>=15s) is an analysis condition, not an input.
For very small δ<1/n use the earlier Hellinger branch (with
variance-sensitive certification as in faster-prefix-selector).
Arbitrary confidence can be rounded downward with constant
amplification as in the original note.

All training is independent of the real held-out data.
The new routine therefore composes directly with the existing
length-blind candidate generators wherever their sample costs
are paid by the benchmark lower bounds.

## 6. Limits

A completely deterministic uniform noisy competitor would
still need to remove synthetic-training randomness. The final
plurality is deterministic conditional on that training, not
an unconditional derandomization. A closed-form general noisy
rate and input-linear noisy reconstruction remain open.
The contribution is a smaller-confidence-dependence certified
selector, not a new minimax lower bound or a new MW technique.



## Bounded reference evidence

The companion `verify_506_relative_risk_contrasts.py` uses exact
finite-support risk enumeration (floating arithmetic) for a toy
four-hypothesis Bernoulli problem. The two-hypothesis easy prefix
certifies, the three-hypothesis prefix with a near duplicate does
not, binary search selects the correct prefix, and the plurality
risk satisfies the pointwise-mixture-derived bound. This test
does not simulate the full high-dimensional training procedure or
certify numerical precision for production computation.

# Variance-guided marginal peeling: a stronger noise range for #506

Date: 2026-12-07. Analytical proof candidate; extends the generator in
[unknown-length-competitiveness-506.md](unknown-length-competitiveness-506.md).
The finite-list selector and unknown-length benchmark in that note are unchanged.
No claim about practical speed or uniform linear runtime.

## Result

Replace the restriction \(0<\varepsilon<(33-3\sqrt{21})/50\) in the
previous constant-factor theorem by
\[
 0<\varepsilon<\varepsilon_1=(81-3\sqrt{57})/112
 =0.5209865776\ldots.
\]
The noise rate is fixed rational; B>=L+1 and L>=2; the input includes δ but
neither G nor B; the conclusion is the same uniform
\(N_A\le C_\varepsilon N^*\), with polynomial bit time.

More generally the generator below has known-proposed-length sufficient
sample count
\[
 n_1\ge C_\varepsilon G^{2+\alpha}\log(8GL/\delta),
\]
where any positive rational exponent \(\alpha\) satisfying
\(2^\alpha\ge q_2,\ 3^\alpha\ge q_3,\ 4^\alpha\ge q_4\) works. Define
\[
 \lambda=1-4\varepsilon/3,\quad
 v=1+\varepsilon(1-\varepsilon)/\lambda^2,\quad
 u=(\varepsilon/3)(1-\varepsilon/3)/\lambda^2,
\]
\[
 q_2=\tfrac14+\frac{1-2\varepsilon/3}{4\lambda^2},\quad
 q_3=(v+2u)/3,\quad q_4=(v+3u)/4.
\]
For this statement take \(0\le\varepsilon<3/4\). For the new rate range,
one can choose \(0<\alpha<1\), and then generation costs at most
\(O_\varepsilon(G^3\log(1/\delta))\) samples, absorbed by the existing
length-inference lower bound \(\Omega_\varepsilon(B^4/L\log(1/\delta))\).

## 1. Two inverse statistics

The alphabet is A,C,G,T; \(K\) is the symmetric substitution channel.
For a singleton letter a, the ordinary inverse statistic is
\[
 Z_a(Y)=(1_{\{Y=a\}}-\varepsilon/3)/\lambda.
\]
Conditional on the clean base x, its mean is \(1_{\{x=a\}}\), and
its second moment is v for x=a and u otherwise. Since λ>0, v>u.

For two distinct active letters a,b, use instead the contrast
\[
 Z_{a,b}(Y)=\tfrac12(1+(1_{\{Y=a\}}-1_{\{Y=b\}})/\lambda).
\]
Its conditional mean is 1 for a, 0 for b, and 1/2 for the other
two letters. The complementary statistic \(Z_{b,a}=1-Z_{a,b}\)
has analogous means. Under either a or b, the variance of
\(Z_{a,b}\) equals \((1-2\varepsilon/3-\lambda^2)/(4\lambda^2)\).
Under either inactive letter, it equals
\((2\varepsilon/3)/(4\lambda^2)\). Consequently for every latent x,
\[
 E[Z_{a,b}^2+Z_{b,a}^2\mid x]\le 2q_2.
\]
For x=a or b equality holds; for either other letter use
\(2\varepsilon/3\le1-2\varepsilon/3\).
For a set H of k=3 or 4 active letters, the singleton statistics instead obey
\[
 \sum_{a\in H}E[Z_a^2\mid x]\le v+(k-1)u=kq_k
\]
because at most one singleton matches x and v>=u. Both bounds also
hold after weighting by any nonnegative latent measure.

## 2. Exact-prefix oracle and isolation potential

Fix a proposed length h. Starting with the empty prefix with count h,
recover the length-j prefix counts from the length-(j−1) counts, for
j=1,...,L. For the analysis of the correct guess h=G, the latter prefix
law is already *exactly known* until the first error. Its positive support
P has size at most G; its weights are p(x)=c(x)/G.

At each level maintain U subset P of parents whose four child counts
have not yet been assigned; initially U=P. To recover the children
of one parent, isolate one member of U as follows.

Start with empty product statistic T=1 (empty clean product f=1).
For a clean parent x, E[T|x]=f(x) is a product of single-position
conditional means, and
\(E[T^2|x]\) is the product of the corresponding conditional
second moments (independent substitutions at distinct positions).
The total second moment
\[
 M(T)=\sum_{x\in P}p(x)E[T^2\mid x]
\]
is exactly computable from the already known parent law, not from
unknown child weights. In particular M(T)=1 initially.

While the active set U' has at least two parents, choose any
coordinate on which they differ. Its k>=2 distinct active letters
partition U' into nonempty groups U'_a, with
\(f_a=|U'_a|/|U'|\). If k=2 use the two binary contrasts above;
otherwise the k singleton inverses. These are alternatives Z_a
on this coordinate. For every choice,
\(M_a=M(TZ_a)=\sum_x p(x)E[T^2|x]E[Z_a^2|x]\).
Within the current parent isolation the coordinate is new: any previously selected coordinate is
constant on U'. Thus
\[
 \sum_a M_a\le kq_k M(T)\le k^{1+\alpha}M(T).
\]
By convexity (Jensen),
\(\sum_a f_a^{-\alpha}\ge k^{1+\alpha}\).
It follows that some a obeys
\[
 M_a\le M(T)f_a^{-\alpha}.
\]
Choose the first such a in a fixed order, restrict U' to U'_a,
and multiply T by Z_a. This may not be the smallest group, and
the number of restrictions need not be logarithmic. It terminates
because the active set strictly shrinks and no coordinate repeats.
All comparisons are exact rational power comparisons for
fixed rational \(\alpha=A/D>0\): e.g.
\(M_a^D |U'_a|^A\le M(T)^D |U'|^A\).
No real-number oracle is needed.

When one parent x* remains, the clean product f is 1 on x*, 0
on all other parents in the **original** unassigned set U. For the
binary contrast, a letter absent from the current active set has
mean 1/2, not zero; this causes no difficulty because a member of U
excluded earlier already has a zero factor. Previously assigned
parents in P\\U may have fractional nonzero f, which is handled below.
The telescoping moment bound gives
\[
 M(T)\le |U|^\alpha\le G^\alpha.
\]
All moment computations include the entire P, including previously
assigned parents; no unjustified removal of their sampling noise.

## 3. Recover child counts using the same observations

For each letter c, estimate the mean of \(T Z_c(Y_j)\), where
Z_c is the usual singleton inverse at the new final coordinate.
Its conditional second moment is at most v times that of T,
even though the latent child may depend on the parent. Consequently
the unconditional variance is at most \(vG^\alpha\).
The clean expectation is
\[
 \mu_c = \sum_{x\in P} f(x)c(xc)/G.
\]
Subtract the contributions of all previously assigned parents using
their known child counts **before** rounding. The remaining
expectation is exactly \(c(x^*c)/G\), since all other unassigned
parents have f=0. Thus the estimate
\[
 \operatorname{round}\bigl(
 G\widehat\mu_c-\sum_{x\in P\setminus U} f(x)c(xc)
 \bigr)
\]
recovers the integer count whenever the mean error is strictly
less than \(1/(2G)\). Remove x* from U and repeat.
At j=1 the sole parent is the empty prefix, so T=1.

Use median-of-means with an odd number of blocks
\(r=O(\log(8hL/\delta))\) for each proposed h, partitioning the same
first-half observations deterministically into r equal blocks;
unused trailing observations may be discarded. With
\(m\ge C v h^{2+\alpha}\) reads in each block (take C>=64),
Chebyshev bounds the probability that a block mean differs by
at least \(1/(2h)\) by at most 1/16 when h=G.
Independence of blocks and binomial tails give error probability
at most \(\delta/(16GL)\) for each fixed query.
Median-of-means uses the variance bound only: the pointwise
size of a product statistic can be exponential in L, but its
rational encoding has only O_epsilon(L) bits.

All queries along the exact-count oracle path for h=G are
deterministic functions of the true prefix/child counts and the
fixed choices, independent of observed noisy samples. There
are at most 4GL queries. The empirical execution follows that
oracle path until its first wrong rounding; hence a union
bound over oracle queries establishes probability of any
rounding error <=δ/4, despite reusing the same observations.
One must not condition on a data-selected path and then invoke
unconditional concentration; the first-error argument avoids
this.

For false h, enforce all nonnegativity, parent consistency and
total-count checks after each level, cap support at h, and stop
the attempt on violation or insufficient blocks. Exactly the
same rational potential argument works for its internally
recovered parent distribution (this need not be the actual
law; it is used only for deterministic query choice and
complexity, not a claimed variance guarantee). As in the
companion theorem, enumerate all h=L,...,n, keep balanced
connected gcd-one singleton-fibre spectra, and select using
independent remaining data. Per guess there are O(hL) queries,
each requiring polynomial-time arithmetic, evaluation over
the O(n) reads and moment computations over O(h) parents and
at most L coordinates. All numbers have polynomial bit
length, including fixed rational powers and sums, and output
length <=n. Candidate membership and the finite-list selector
remain exactly as in the previous proof.

## 4. Verify the threshold

For \(0\le\varepsilon<3/4\), the condition q2<2 is equivalent to
\(1-2\varepsilon/3<7(1-4\varepsilon/3)^2\), or
\(112\varepsilon^2-162\varepsilon+54>0\). The smaller root
is \(\varepsilon_1=(81-3\sqrt{57})/112\).
Also \(q_3<3\) throughout this range: equivalently
\(139\varepsilon^2-207\varepsilon+72>0\), whose smaller root
is approximately 0.5537. Since v>=u, \(q_4\le q_3<3<4\).
Thus choose a fixed rational \(\alpha<1\) satisfying all strict
bounds; it depends only on the fixed noise rate. This permits
absorption of log G into \(G^{1-\alpha}\), as before.
The stronger range includes ε=1/2, for which q2=7/4,
q3=23/12 and q4=7/4. One can take e.g. α=5/6 at ε=1/2.

The proof is valid at ε=0 for generation, but the positive-noise
length-inference lower bound used to pay for it does not apply
there. Use the separate clean theorem instead.

## 5. Verification and limitations

The new idea is to exploit the exact previously reconstructed parent law
to choose lower-variance factors; it is not a claim to have invented
inverse-channel or median-of-means methods. Prior sparse population
recovery literature remains relevant (De--Saks--Tang, FOCS 2016).
The new theorem still relies on the companion finite-list selector and
its independent audit; it is not yet kernel-checked or implemented as a
production assembler. No explicit general minimax rate, input-linear
competitive runtime, rates beyond ε1, or B=L noisy guarantee is claimed.



## 6. Reference implementation and finite evidence

Run `python3 docs/research/verify_506_variance_guided_peeling.py`.
The exact Fraction-arithmetic reference implements moment-guided parent
isolation, subtraction before rounding, parent checks and median block
means. It passed 360 population-oracle cases (240 arbitrary sparse
integer distributions and 120 circular genomes) over rates 0, 1/4, 1/2
and 13/25, including 47,372 child queries and 11,843 parent isolations.
It also passed four checks using explicit full tensor noisy laws and
four fixed-seed noisy iid sample regressions at ε=1/2, each with 38,912
reads. The sampler uses floating weights for regression only; all
reconstruction and exact-law tests use rational arithmetic. These are
finite implementation checks, not a verification of the confidence
constants or the full minimax selector.

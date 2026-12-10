# A second all-length competitive noise interval

Issue #506, 2026-12-08 UTC. Analytical extension of variance-guided
peeling to high informative substitution rates. This proves a sufficient
interval, not an exact threshold or information-theoretic limitation.

## Result

Fix rational \(\varepsilon\in[39/40,1)\). In the model and benchmark of
unknown-length-competitiveness-506.md, one randomized polynomial-bit-time
length-blind algorithm attains \(N_A\le C_\varepsilon N^*\) for every
\(B\ge L\ge2,\ 0<\delta\le1/8\). In particular, the all-length positive
result is not confined to rates below approximately 52.1%.

The endpoint \(\varepsilon=1\) is not included in this all-length theorem:
the length-inference lower bound paying for generation was proved using
positive channel entries, which fail at that endpoint.

## 1. Explicit inverse statistics

Put \(p=\varepsilon/3\), \(\lambda=1-4p<0\). At a parent-isolation
step let H be the set of k active letters, \(k=2,3,4\). For each
a in H we need an inverse-channel statistic with conditional mean 1
on a, zero on every other active letter, and arbitrary mean on
inactive letters. For \(k<4\), put
\[
 A=1-(4-k)p,\qquad D=(4-k)p,\qquad
 z=\begin{cases}1/2&k=2,\\1&k=3.\end{cases}
\]
Choose the inactive mean \(t=1/k+\lambda z\). The inverse statistic
is
\[
 Z_a(y)=
 \begin{cases}
 U+(\mathbf1_{y=a}-1/k)/\lambda,&y\in H,\\
 R,&y\notin H,
 \end{cases}
 \quad U=1/k-Dz,\quad R=1/k+Az.
\]
Indeed the desired mean function f_a has total mass
\(1+(4-k)t=4/k+(4-k)\lambda z\), and the inverse of the
symmetric channel is \((f_a(y)-p\sum_x f_a(x))/\lambda\).
Substitution yields the displayed formula. These are exact rational
coefficients at fixed rational epsilon. The inactive mean lies in
[0,1] for the specified range, although the isolation proof only
needs the active-letter constraints.

For any fixed noisy output y in H, the sum of squares over a is
\(kU^2+(k-1)/(k\lambda^2)\); outside H it is \(kR^2\).
Thus for latent x, writing \(w=\Pr(Y\in H\mid x)\), the average
second moment is
\[
 \frac1k\sum_{a\in H}E[Z_a^2\mid x]
 =wU^2+(1-w)R^2+\frac{w(k-1)}{k^2\lambda^2}.
\]
Here w=A for active x and w=kp for inactive x. Since epsilon>3/4,
kp>A. For our choices of z, the expression increases in w
throughout [39/40,1]: for k=2, \(R\le27/40\) and
\(1/(4\lambda^2)\ge9/4\); for k=3, \(R\le121/120\) and
\(2/(9\lambda^2)\ge2\). In either case the positive term in
the w coefficient exceeds \(R^2\). Consequently the uniform
q_k bound is obtained at w=kp.

For k=2, \(U=A/2,\ R=(1+A)/2,\ w=1-A\), and
\[
 q_2=\frac{A(1+3A)}4+\frac{1-A}{4\lambda^2}.
\]
Each term decreases as epsilon increases on this interval
(the second is a constant multiple of epsilon/(4epsilon/3-1)^2).
At epsilon=39/40, \(A=7/20,\lambda=-3/10\), hence
\(q_2=287/1600+65/36<2\).

For k=3, \(U=(1-\varepsilon)/3,\ R=(4-\varepsilon)/3\)
and w=epsilon. Therefore
\[
 q_3=\varepsilon U^2+(1-\varepsilon)R^2+
            2\varepsilon/(9\lambda^2)
 \le 1/120^2+(121/120)^2/40+200/81<3.
\]
For k=4 use \(Z_a(y)=1/4+(\mathbf1_{y=a}-1/4)/\lambda\).
The sum-square bound is constant across all outputs and
\(q_4=1/16+3/(16\lambda^2)\le1/16+25/12<4\).
These bounds hold even at epsilon=1.

## 2. Apply variance-guided peeling

Choose any fixed rational \(\alpha\in(0,1)\) such that
\(k^\alpha\ge q_k\) for k=2,3,4, possible because all q_k<k.
In the variance-guided-peeling-506.md algorithm, replace its
single-letter statistics with the above ones at each isolation step.
The conditional squared-product argument is identical: the weighted
sum of next second moments over active choices is at most
\(kq_k M\le k^{1+\alpha}M\). Jensen on active group cardinalities
selects a factor with moment growth at most the inverse
cardinality fraction to the power alpha. The potential telescopes
to at most G^alpha. The clean product isolates a single unassigned
parent since all active-letter mean constraints hold; inactive means
on previously removed parents are known rational values and their
already assigned child counts are subtracted before rounding.

The final child-count query may use the original singleton inverse
statistic, whose second moment is bounded by a finite constant
depending on epsilon (take the maximum over all latent letters;
the low-noise ordering of the two conditional moments need not
hold here). Thus the same median-of-means and first-error coupling
prove candidate generation with
\[
 n_1=O_\varepsilon(G^{2+\alpha}\log(GL/\delta))
     =O_\varepsilon(G^3\log(1/\delta)).
\]
All coefficient values, conditional means and second moments are
rational and computable. Exact comparison of rational powers with
fixed rational alpha can be done by raising to its denominator.
False guesses use the same consistency, support and arithmetic
guards. This is a uniform polynomial-bit-time generator.

For B>L the positive-entry adjacent-length lower bound
\(N^*\ge c_\varepsilon B^4/L\log(1/\delta)\) pays for this
generator for every true G<=B and for the independent certified
prefix selector. At B=L use the same hybrid threshold as in
full-length-noisy-sharp-506.md. Its full-length upper/lower
proof holds for every fixed 0<epsilon<1 except 3/4, including
this second interval. Hence one algorithm covers all B>=L,
without supplying B or G.

## 3. Scope and audit of the earlier worker report

The previous high-noise worker's numerical second crossing and
one-coordinate optimality claim are not required for this result.
The explicit witness above proves the slightly conservative interval
[0.975,1). We do not claim this interval is maximal; the remaining
middle noise region is open in general. The Fourier coefficient
union bound in that earlier report also incorrectly multiplied
sample size by the number of queries; the correct dependence is
logarithmic in the number of queries, as the subsequent audit
noted. Neither claim is used here.

These are analytical proof candidates pending independent and Lean
verification. At epsilon=1 generation remains valid, but the known
uniform length lower bound is different. All constants can be large;
this is not a practical-runtime claim.

The exact rational reference check passed 26 rates from 0.975 to 1, every active letter subset, 180 population-oracle recovery cases (19,080 count queries), and three explicit tensor-law cases. These checks do not establish finite-sample constants.

# Fixed-read-length minimax at maximal informative substitution

Issue #506, 2026-12-07. Analytical proof candidate. The earlier fixed-L
noisy theorem excluded ε=1 from its lower bound because the single-A
background has zeros in its output law at this endpoint. This note
repairs that endpoint by using a different uniquely spellable family.
Constants depend on L; no uniform-L competitiveness is inferred.

## Theorem

For every fixed read length L>=2 and fixed rational
\(0<\varepsilon\le1\), \(\varepsilon\ne3/4\), there are positive
constants depending only on ε,L such that for B>=L+1, δ<=1/8,
\[
 N^*(B,L,\varepsilon,\delta)
   =\Theta_{\varepsilon,L}(B^4\log(1/\delta)).
\]
The fixed-L length-blind inverse/rounding estimator in
unknown-length-minimax-506.md attains this order, including ε=1.
At B=L, for each fixed L, the positive informative noise order is
\(\Theta_{\varepsilon,L}(\log(1/\delta))\), attained by the same
estimator (with its L-dependent constant).
This is not the uniform-in-L B=L theorem sought in #506.

## 1. A full-support noisy background at ε=1

Use the ternary subalphabet A,C,G, and take a directed de Bruijn
Hamilton cycle on all ternary (L-1)-mer vertices. Let
\(P=3^{L-1}\) be the cycle length. Its successor-letter map f
has the property that for each suffix s of length L-2, the three
values f(As),f(Cs),f(Gs) form a permutation of A,C,G:
their next vertices s f(xs) must be distinct, because the
Hamilton cycle defines a permutation of all vertices.
For L=2 the suffix is empty and the same property holds.

Let q0 be the ε=1 noisy L-read distribution of one lap of this
cycle. Given any output word y in the four-letter alphabet,
choose any ternary suffix s avoiding y at positions 2,...,L-1.
There are at least \(2^{L-2}\) such suffixes. For each such s,
at least two ternary first letters x differ from y_1. Their
successors f(xs) are different, so at least one of them differs
from y_L. Thus for each chosen suffix at least one distinct
cycle edge differs from y at all L positions. At ε=1 each
compatible edge generates y with probability \(3^{-L}\), and
the clean background law is uniform on P distinct edges.
Consequently
\[
 q_0(y)\ge \frac{2^{L-2}}{P\,3^L}>0.
\]
This uniform positivity is why the de Bruijn background
works at ε=1, unlike a single constant-letter background.

## 2. Two uniquely reconstructible unknown lengths

The vertex \(A^{L-1}\) lies on the background cycle, but the
self-loop \(A^L\) is not used (the cycle visits P>1 vertices).
For m>=1, give every background cycle edge multiplicity m
and add one copy of this self-loop. The graph has a unique
Eulerian spelling up to rotation: start just after the only
self-loop, then traverse exactly m complete background laps
until the next loop. No other branch choice is possible.
The single count-one loop also forces primitivity.
The genome has length \(g=mP+1\).
Its noisy law at ε=1 is
\[
 q_g=(1-1/g)q_0+q_1/g,
\]
where \(q_1=K_A^{\otimes L}\) is the noisy law of the loop.
Pointwise \(q_1/q_0\le P/2^{L-2}\le P\), hence
\(\chi^2(q_1\Vert q_0)\le P-1\).

Take \(h=g+P=(m+1)P+1\). Then
\[
 D(q_g\Vert q_h)
 \le\chi^2(q_g,q_h)
 \le \frac{P^2}{g^2h^2(1-1/h)}
       \chi^2(q_1,q_0)
 \le \frac{2P^3}{g^2h^2}.
\]
For B>=4P+1, choose h as the largest value of this form <=B,
so g>=B-2P>=B/2 and both genomes belong to the benchmark.
Binary testing gives
\[
 N^*(B,L,1,\delta)\ge c B^4 P^{-3}\log(1/\delta).
\]
The constant is absolute; P is exponential in L, so this is
only a fixed-L sharp-order lower bound. For L+1<=B<4P+1,
the clean adjacent-length lower bound persists by data
processing; the finite interval of B for fixed L permits
a smaller positive L-dependent constant multiplying B^4.
For 0<ε<1 informative the earlier adjacent one-defect lower
bound already suffices at every B>=L+1.

## 3. Upper and full-length endpoint

At fixed L the channel K has eigenvalues 1,λ,λ,λ with
λ=1-4ε/3. Invertibility at ε=1 is exact (λ=-1/3).
The previous fixed-L estimator estimates all 4^L clean
coordinates at absolute accuracy O(1/G²), thresholds zeros,
takes the reciprocal of the minimum positive coordinate
and rounds to G, then rounds all counts and spells.
The inverse statistic bound is finite at ε=1, so the same
concentration and polynomial (fixed-L linear) runtime
proof applies. It requires no G or B.

At B=L there are at least two primitive rotation classes,
e.g. A^{L-1}C and A^{L-1}G. Their positive-noise read laws
have positive overlap: all-T output has positive probability
under both, even at ε=1. Invertibility makes the laws
distinct. Their Hellinger affinity is therefore strictly
between zero and one, and binary testing implies
\(\Omega_{\varepsilon,L}(\log(1/\delta))\).
The fixed-L estimator supplies a matching upper (L is a
constant). For comparison, at ε=0 one read suffices when B=L.
No assertion of a uniform-in-L constant at B=L is made.

## 4. Scope

The endpoint ε=3/4 is completely uninformative; all noisy
laws coincide and no finite n works on any class with two
distinct truths. Maximal substitution ε=1 is informative
because the channel forbids the true letter and otherwise
chooses uniformly. This mathematical endpoint is distinct
from a biological sequencing model. The new lower bound
is useful for closing a precise gap in the fixed-L theorem,
not claimed as a breakthrough on the main uniform noisy goal.



The companion `verify_506_parity_stretch.py` exhaustively checked all
4^L noisy outputs for L=2,3,4,5. The minimum compatible background
edge count was exactly 1,2,4,8 respectively, matching the bound.
The exact singleton membership and spelling checks passed for
background lap counts m=1,2,5 at each tested L.

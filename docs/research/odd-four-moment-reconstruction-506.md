# Four-moment constructive reconstruction at odd lengths

Issue #506, 2026-12-08 UTC, round 7. Analytical proof candidate.
Improves the degree-five odd-length method of the preceding rational
reconstruction note. The degree-four identifiability of odd cyclic
signals is prior art (Pebody's cyclic deck reconstruction work);
no novelty of that identifiability result is claimed. Here we give
an explicit bounded polynomial-time phase construction and its
partial-read sample implication. Unlike the six-moment rational
algorithm, this alternative uses certified finite precision.

## 1. Result

For any odd h>=3, a nonconstant integer cyclic signal
f:Z_h->{1,2,3,4} is constructively recoverable up to translation
from cyclic moment counts of degree <=4 in polynomial bit time.
Hence at a proposed odd genome length h satisfying 3h<4L,
the uniform-start noisy read model admits the same candidate
generation bound O_epsilon(h² log(h/delta)) at every fixed
rational informative rate, including epsilon=1. For h=L the
full-length upper remains O_epsilon(L log(L/delta)), with
only O(L³) distinct moment counts. This is not a uniform
all-length near-full bound, since even h need not obey the
four-deck identifiability theorem.

## 2. A four-factor difference cocycle on an order subgroup

Use Fourier notation from full-length-noisy-sharp-506.md.
For every supported exact frequency order d|h, identify its
subgroup with Z_d via j -> j h/d. All units U of Z_d are supported
by cyclotomic conjugation. Write z_a for the unknown unit phase
at a in U. For a zero-sum tuple of at most four supported
frequencies its phase product is known from the moments.
Also z_-a=1/z_a. The order-one component is already known.

Put m=3 if 3|d and m=1 otherwise; let H=m Z_d.
Every x in H is a difference of two units. Indeed choose b mod
each prime dividing d to avoid 0 and -x, then use the Chinese
remainder theorem and let a=b+x. Fix a pair (a_x,b_x) for every x
and W(x)=z_{a_x}/z_{b_x}, with W(0)=1.

Given x,y in H, choose u,u+x,u+x+y all units. This is possible:
for every prime p|d with p>=5 at most three residues for u
are forbidden, and at p=3 the multiples x,y of 3 forbid only
zero. CRT combines these choices. Define the known four-factor
ratio
\[
 E(x;b)=W(x)/(z_{b+x}/z_b)
       =z_{a_x}z_{-b_x}z_{-(b+x)}z_b
\]
whenever b,b+x are units. For the chosen u,
\[
 C(x,y)=\frac{W(x)W(y)}{W(x+y)}
       =\frac{E(x;u)E(y;u+x)}{E(x+y;u)}.
\]
The latter uses three degree-four invariants, not a degree-six
invariant. This identity holds even if some frequencies
coincide; repeated factors in moments are allowed.

Reconstruct W on H up to one character as follows. Let D=d/m
and c_j=C(jm,m), j=0,...,D-1. Choose any D-th unit root of
prod_j c_j for W^0(m), and set W^0(0)=1 and use
W^0((j+1)m)=W^0(jm)W^0(m)/c_j.
For D=1 the subgroup is trivial and no recurrence is needed.
All choices differ from W by a character chi of H, because
the quotient of two recurrences is the geometric progression
in a D-th root of unity. The choice is not a uniqueness claim
for W itself.

## 3. Recover the supported phases on the whole subgroup

For each unit a congruent to 1 modulo m, put
\[
 R^0_a=W^0(a-1)/E(a-1;1).
\]
The true ratio is R_a=z_a/z_1, and R^0_a=R_a chi(a-1).

If m=1 all units are covered. The tuple (1,1,-2) is supported
since d is odd, and J=z_1² z_-2 is a known triple invariant.
Use z_1 z_-1=1 to obtain
\[
 z_1=J R_{-1}/R_{-2}.
\]
With the reconstructed ratios the RHS differs from z_1 by
chi(1); define z^0_a=z^0_1 R^0_a. Then the reconstructed phase
array is the true one times a character on all Z_d.

If m=3, -2 lies in the class 1 mod 3. The same invariant
gives z_1³=J/R_-2. Choose any cube root of J/R^0_-2.
Its ratio to true z_1 is a cube root of chi(3), and hence
extends the character chi from H to Z_d: chi(3) has order
dividing d/3, so every such root has order dividing d, and
all three choices give the possible extensions.
Set z^0_a=z^0_1 R^0_a for a in class +1; for units in class -1
set z^0_a=1/z^0_-a. This is consistent with the same extended
character. At d=3 the subgroup H is trivial and this is just
the known cubic relation on a conjugate pair.

Thus every supported order has been reconstructed up to a local
shift, from only four moments.

## 4. Align the local shifts

Because all d are odd, every element of Z_d is a sum of two units
(by choosing the first unit modulo each prime to avoid zero
and the desired sum). Use representations of length at most two,
allowing an empty representation of zero. For two orders d,e,
the generator x=h/gcd(d,e) of their common subgroup has such a
representation on each side. The ratio of the two true phase
products is a known degree-four invariant. Compare it to the
ratio of the reconstructed products: the quotient determines
the relative shift modulo gcd(d,e). Apply generalized CRT
as in six-moment-near-full-506.md, and reconstruct by inverse
DFT using the magnitudes from the second moments. This is
exactly the true signal up to one global character.

The bounded numerical precision argument from the earlier phase
construction applies: the normalized invariant of each nonzero
tuple through degree four has algebraic numerator bounded
away from zero by (4h)^(-4(h-1)), because it is a product of
nonzero Fourier coefficients of an integer polynomial. Computing
the roots of unity and moment DFT to O(h log h) bits of precision
with a sufficiently large fixed constant permits exact support
detection and normalized phases to inverse polynomial accuracy.
The reconstruction uses only polynomially many unit products,
divisions and roots of degrees <=h, with each recurrence length
<=h. Choose roots by testing a uniform polynomial-size angular
grid to inverse polynomial accuracy, as in the prior note;
the choice of root can alter only a local shift, not correctness.
Nearest-root tests for relative CRT shifts have separation
Omega(1/h); using phase precision h^-30 with ample guard bits
makes these tests exact and inverse DFT error <1/4 per position.
All loops, DFT sums, CRT enumeration and precision are polynomially
bounded; on invalid moment counts guard support and consistency,
and return fallback. No arbitrary exact-real operation is used.
This is a conservative proof-level implementation, not a claim
that the reference double-complex tests certify the precision.

## 5. Consequence for partial reads

Given proposed h with 3h<4L, every tuple of <=4 cyclic offsets
has at least h-4(h-L)=4L-3h>0 valid translations into the
observed L interval. Choose one placement and estimate its
unbiased bounded inverse-channel product. It estimates the
integer cyclic moment divided by h. Median-of-means and
rounding recover all O(h³) moments at failure probability
<=delta/4 using O_epsilon(h² log(h/delta)) reads.
The prior certified selector can use these additional odd-length
candidates, validating exact singleton membership after recovery.
When B>L the established positive-entry lower bound
Omega_epsilon(B^4/L log(1/delta)) pays for this generation
whenever the true length h is odd and 3h<4L. For a promised
all-odd benchmark one may also use the same adjacent-length
argument with length gap two, adjusting constants for small
B and noting whether at least two allowed lengths fit.
We do not make a new claim about the minimax rate of that
restricted class here: the comparison in this paragraph is to
the original all-length benchmark. In particular this extension
does not remove the even-length restriction of the uniform
near-full competitiveness theorem.

## 6. Related literature

Keleti and Kolountzakis, *On the determination of sets by their
triple correlation in finite cyclic groups*,
https://arxiv.org/abs/math/0603415, discusses the exact
reconstruction numbers of rational signals and the work of
Pebody; Radcliffe and Scott, *Reconstructing subsets of Z_n*,
JCTA 83 (1998), develops the algebraic deck approach.
The present use is an explicit constructive phase algorithm
for our partial-read candidate generator. It is not a claim
of a new cyclic-deck uniqueness theorem.



Bounded reference verification: 398 cases passed, including
26 missing-frequency cases, 291 with overlapping supported
orders, and 254 with orders divisible by three. The tests use
complex doubles and an invariant oracle; they do not certify
the general finite-precision implementation.

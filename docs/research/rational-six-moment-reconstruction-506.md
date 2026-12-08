# Exact rational six-moment reconstruction without Fourier phase numerics

Issue #506, 2026-12-08 UTC, round 6. Analytical proof candidate.
This replaces the approximate phase-root and CRT reconstruction in
six-moment-near-full-506.md by a wholly rational algorithm. Fourier
analysis is used only to prove spanning and identifiability, not as a
numerical operation in the algorithm. The six-deck bound for cyclic
rational signals is established prior art; no novelty is claimed for
that identifiability statement. The new point is the explicit rational
algorithm and its interface to our noisy sample-complexity results.

## 1. Result and exact input

Let h>=2 and f:Z_h->{1,2,3,4}. Given the exact integer cyclic moment
counts
\[
 D_r(t_1,\ldots,t_r)=\sum_{x\in\mathbb Z_h}\prod_{i=1}^r f(x+t_i),
 \qquad 1\le r\le6,
\]
there is a deterministic polynomial-bit-time algorithm returning a
translate of f, with rational arithmetic only. It also works for
rational signals with a supplied polynomial-size finite set of possible
numerators over a common known denominator; here we prove the stated
DNA case. No assumption of primitivity is necessary for this algebraic
reconstruction. At odd h, moments through degree five suffice for this
particular algorithm.

For arbitrary (possibly inconsistent) integer moment tables, restrict
every loop and linear algebra dimension to the stated polynomial bounds,
reject out-of-range input entries and failed consistency checks, and
return fallback if necessary. No claim of recovery on invalid tables.
In the statistical application, the event of exact moment counts
already has the required high probability.

## 2. Rational projections onto exact-order frequency components

For each divisor d|h let
\[
 c_d(t)=\sum_{u\in\mathbb Z_d^\times}e^{2\pi i u t/d}
       =\sum_{a\mid\gcd(d,t)}a\,\mu(d/a)
\]
be the integer Ramanujan sum. The equality follows by inserting
\(\mathbf1_{\gcd(u,d)=1}=\sum_{m\mid\gcd(u,d)}\mu(m)\)
and summing the resulting geometric series; it also holds at d=1.
Compute the sums by integer divisibility and Möbius inversion (trial
division suffices, since h is an explicit genome-length parameter,
not merely its bit length).

Define the rational convolution
\[
 f_d(x)=(P_d f)(x)=h^{-1}\sum_{t=0}^{h-1} c_d(t) f(x+t).
\]
Orthogonality of cyclic characters shows P_d retains exactly the
Fourier frequencies of additive order d in Z_h. The sign of t
does not matter because c_d(-t)=c_d(t). Thus f=sum_{d|h} f_d,
and f_d is d-periodic. For d=1 it is the known constant D_1/h.
For d>1 we detect f_d=0 by its squared norm, computed from D_2.
If nonzero, f_d has **all** frequencies of exact order d: the integer
polynomial of f takes either zero at every primitive d-th root or
nonzero at every such root, by irreducibility of the cyclotomic
polynomial. In particular its minimal period is exactly d.

We use the following properties throughout:
- h f_d(x) is an integer, of magnitude at most 4h², because
  |c_d(t)|<=d<=h and there are h terms with |f|<=4.
- Any inner product \(\langle a,b\rangle=h^{-1}\sum_x a(x)b(x)\)
  of products of shifts of these components whose total degree is
  at most six is exactly computable by expansion into D_r.
  Each projected factor is a rational linear combination of h
  shifts of f. There are at most h^6 terms in one such expansion.
- Products with a constant factor have the obvious lower degree,
  and the constant moment D_0=h is known.
- Translates of a nonzero f_d span, after complexification, all
  pure characters of order d. Indeed applying the finite Fourier
  projection to its shifts isolates each nonzero coefficient.
  No complex arithmetic is required in any of the algorithmic steps.

## 3. Rational feature spaces and multiplication operators

Fix a nonzero component f_d for d>1. Work in the real vector space
of d-periodic functions on Z_h, identified with functions on Z_d.
For any finite list of rational-valued features whose linear span is
under consideration, their Gram matrix is computable from moments.
A maximal independent sublist can be found by exact Gaussian
elimination or greedy nonsingularity of principal Gram submatrices.
This is legitimate because the uniform inner product is positive
definite on functions, and rational and real ranks agree.

### 3.1 Odd d

Every residue modulo odd d is a sum of two units (zero may use
u,-u). For each prime divisor p>=3 choose the first unit residue
avoiding 0 and the desired sum modulo p, and combine by CRT.
The second residue is then a unit as well. Products of two shifts of
f_d therefore span the entire d-periodic function space: their complex
span contains every character, by multiplying the corresponding
pure characters from the shift span. Hence their rational span has
dimension d. We may also include the constant and degree-one shifts
in the feature list.

Take a rational basis \(\phi_1,\ldots,\phi_d\) from that list,
each degree <=2. Define
\[
 G_{ij}=\langle\phi_i,\phi_j\rangle,\qquad
 C^{(t)}_{ij}=\langle\phi_i,f_d(\cdot+t)\phi_j\rangle.
\]
The former uses degree <=4 and the latter degree <=5. Since the
basis spans the full function space, the matrix of multiplication
by f_d(\cdot+t) in this basis is \(M_t=G^{-1}C^{(t)}\).
This is an exact rational matrix.

### 3.2 Even d

All units modulo even d are odd. The same CRT argument, taking
the first unit odd modulo 2, expresses every even residue as a
sum of two units. Every odd residue is a sum of three units, by
subtracting unit 1 first. This includes d=2.

Consequently the rational span of degree-two products of shifts
of f_d is the entire even-frequency subspace E (dimension d/2);
the degree-three products span the entire odd-frequency subspace O
(dimension d/2). Include constant in E and degree-one shifts in O
if desired. More concretely E consists of functions invariant under
shift d/2, O of functions negated by that shift. The two subspaces
are orthogonal under the uniform inner product.

Choose bases from these two feature lists separately and concatenate.
The even-even Gram block needs degree at most four, the odd-odd
block degree at most six, and the cross block is zero. The function
f_d(\cdot+t) is odd under shift d/2. Therefore the even-even and
odd-odd blocks of C^{(t)} are exactly zero: their integrands are
odd. **Only the cross blocks need evaluation**, of total degree at
most 2+1+3=6. This is why no seventh moment is needed.
The matrix \(M_t=G^{-1}C^{(t)}\) is again the exact multiplication
operator on the full space. This avoids root extraction entirely.

The feature lists have O(d²) and O(d³) entries, respectively,
and each basis has at most d entries. All shifts can be taken
modulo d. For invalid inputs, abort if the prescribed dimensions
are not obtained or a required inverse does not exist.

## 4. Recover the component exactly by simultaneous eigenspaces

In the actual function-value coordinates on Z_d, the matrices M_t
are diagonal: they multiply the value at x by f_d(x+t). This fact,
not an eigenvalue approximation routine, is the basis for recovery.

Every possible eigenvalue is in the known finite grid
\[
 \mathcal V_h=\{j/h: j\in\mathbb Z,\ |j|\le4h^2\}.
\]
Start with the full coefficient vector space Q^d. For t=0,...,d-1,
enumerate grid values v in fixed order and choose the first for
which intersecting the current subspace with ker(M_t-v I) is
nonzero. Replace the subspace by that intersection, record v_t.
All tests are rational rank/nullspace computations. Such a value
exists: in function coordinates the current subspace consists
exactly of functions supported at positions satisfying the earlier
value equalities; it is nonzero and is preserved by every M_t.
After all d shifts there is at least one position x satisfying
all recorded equalities. Hence
\[
 f_d^0(t):=v_t=f_d(x+t)
\]
is the desired component up to an unknown local shift x mod d.
Minimal period d in fact makes the remaining subspace
one-dimensional, though this is not needed for correctness.
No need to compute eigenvalues of an arbitrary polynomial or
factor over a number field.

For bit complexity, avoid repeated growth of nullspace basis
coefficients by retaining the original equations
\((M_t-v_t I)u=0\) and recomputing a rank test when extending
the list. This uses at most d² rows and d columns, with entries
of polynomial bit length. Exact determinant bounds or fraction-free
Gaussian elimination give polynomial bit complexity. The Gram
entries also have polynomial bit length: at most six rational
factors of denominator h, a sum of at most h^6 products of
polynomial-size integers, and normalization by h. Inverting G
and multiplying by C have polynomial bit complexity by the same
bounds. The grid has O(h²) entries, and all operations run over
polynomial-size feature lists. For invalid input, failure to find
a grid value causes bounded fallback.

## 5. Align all component shifts by rational mixed correlations

Now for each present order d>1 we know the rational periodic word
\(f_d^0(t)=f_d(t+x_d)\), for unknown residue x_d mod d.
For two present orders d,e let r=gcd(d,e). If r=1 no relative
constraint is needed. Otherwise choose a feature A from the degree
<=3 shift-product list of f_d such that \(P_r A\ne0\).
Such a feature exists because those lists span the entire
d-periodic space, and r divides d. Similarly choose a feature
B from f_e. We can find these features exactly from the recovered
local components, by testing the nonzero rational vector P_r A^0
on Z_h (or its period), since projection commutes with translations.
The feature description consists only of the selected local shift
offsets; it defines the corresponding unknown true A, B as well.

Put \(a=P_r A\) and \(b=P_r B\). They are nonzero rational
functions with Fourier supports exactly the order-r frequencies:
the same cyclotomic conjugation argument applies after clearing
their rational denominators. Compute the true correlation
\[
 R(t)=h^{-1}\sum_x a(x)b(x+t),\qquad t=0,\ldots,r-1.
\]
It is available from degree<=6 moments: each projection is a
rational sum of h shifted products, each product has at most
three projected-f factors, and expanding those factors requires
only the supplied moments. The extra sums remain polynomial in h
(the degrees are fixed).

The Fourier transform of R on Z_r has a nonzero coefficient at
every primitive frequency, since it is the product of conjugate
coefficients of a and b. In particular R has **minimal period r**.
From the reconstructed components compute the analogous rational
\(R^0(t)\). Projection and feature formation commute with shifts, so
\[
 R^0(t)=R(t+x_e-x_d).
\]
By testing the r cyclic rotations exactly, determine the unique
residue \(k_{de}=x_e-x_d\bmod r\). There is no phase-angle or
finite-precision issue.

Choose correction residues s_d mod d satisfying
\[
 s_d-s_e=k_{de}\pmod{\gcd(d,e)}
\]
for all pairs. They exist because -x_d is a solution. An explicit
polynomial algorithm is incremental generalized CRT (or enumerate
each d<=h possible correction against previous constraints).
For completeness, if previous chosen corrections are consistent,
their differences from true corrections give residues of a single
integer t modulo the lcm of previous orders, by the generalized
CRT compatibility criterion. Extend by choosing
\(s_d=t-x_d\bmod d\). Thus some choice always exists, and every
completed consistent set leaves residual shifts s_d+x_d pairwise
compatible. Generalized CRT then gives one common t modulo the
lcm of all present orders (which divides h).

Finally output
\[
 f_1+\sum_{d>1:\,f_d\ne0} f_d^0(\cdot+s_d).
\]
This is exactly f(\cdot+t). Check every output value lies in
{1,2,3,4}; otherwise return fallback. All computations, including
the divisibility tests, feature enumeration, rank tests, shift
matching and output, use rational numbers and polynomial bit time
in h and the explicit moment table size. The loop bounds do not
depend on hidden numerical conditioning.

If h is odd, all d are odd, and the alignment features can be
chosen from degree-two lists; their cross moments cost <=4.
Local multiplication costs <=5, proving the asserted odd-h bound.

## 6. Statistical and algorithmic consequences

All prior inverse-channel moment estimation and sample arguments
apply unchanged. At full-length G=L, the deterministic polynomial
estimator attains O_epsilon(L log(L/delta)) for every fixed rational
informative substitution rate, and matches the previously proved
lower bound for 0<epsilon<1, epsilon!=3/4.
The estimator is now specified using exact integer/rational
operations only. At epsilon=1 the previously stated lower/upper
gap at constant confidence is not closed by this algorithm.

For incomplete reads, each cyclic tuple of at most six offsets
has a valid placement whenever 5G<6L. Moment rounding at a
proposed length G has the same O_epsilon(G² log(G/delta))
sample cost as in six-moment-near-full-506.md. For odd proposed
lengths the same proof uses degree five and the placement
condition 4G<5L. If the combined four color-indicator shifts
span the full periodic function space, a degree-three *color-indexed*
moment Gram/multiplication construction also works, since its degree-one
feature list is already a basis; in that case 2G<3L suffices.
Use separate inverse-channel indicators for each color, not a claim
that degree-three scalar powers recover arbitrary color indicators.
This last case can be recognized by Gram rank from degree-two
moments at the proposed G. It is a conditional generator result,
not a proof that every DNA word satisfies this rank condition.

Union these generators with the existing length-sorted list and
use the independently reviewed certified selector on disjoint
samples. The unknown-length lower bound pays for the same
near-full regime, and for additional truth-specific odd/full-rank
candidates if the true G satisfies the relevant placement
condition. This does not enlarge the *uniform over all genomes*
5B<6L result without additional rank or odd-length hypotheses.
All-B competitiveness in the middle-noise regime remains open.

## 7. Related literature and verification status

The literature establishes small constant cyclic multiset/deck
reconstruction orders; see Luke Pebody, The Reconstructibility
of Finite Abelian Groups, CPC 13 (2004),
https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/reconstructibility-of-finite-abelian-groups/AC34CE37E4EADC905C023A24E93C9951
and T. Keleti and M. Kolountzakis, On the determination of sets
by their triple correlation in finite cyclic groups,
https://arxiv.org/abs/math/0603415 (the introduction explicitly
describes the rational-valued reconstruction bound <=6).
The present proof is self-contained apart from standard
cyclotomic irreducibility and linear algebra/CRT. A full
algorithmic novelty search is still needed; no novelty claim
about Gram-matrix multiplication operators is made.

The companion verifier uses exact rational Gram matrices,
eigenspace restrictions and projected feature correlations,
not floating-point Fourier phases. Bounded tests are evidence,
not a formal verification of the theorem. Independent audit
and Lean formalization remain outstanding.


Bounded verification: six raw-moment cases (h=2,3,4,5,6,8) and
23 projected-moment cases through h=30 passed exactly, including
8 missing-frequency and 18 overlapping-order cases in the latter set.
The reference uses the characteristic polynomial to enumerate only
the actual integer eigenvalues of the scaled component h f_d before
rank restriction; this is optional and also exact polynomial bit time.

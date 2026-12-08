# Sharp full-length noisy minimax and length-blind adaptation at B=L

Issue #506, 2026-12-07, round 3. Analytical proof candidate, not yet
independently reviewed or kernel checked. Uses the full-length cyclic
read model, not the partial-read model for its moment reconstruction.

## Theorem

For every L>=2 and fixed rational \(0<\varepsilon<1\), ε≠3/4,
\[
 N^*(L,L,\varepsilon,\delta)
 =\Theta_\varepsilon(L\log(L/\delta)),\qquad 0<\delta\le1/8.
\]
The upper bound is attained by a deterministic polynomial-bit-time
algorithm given L (the observed read length) and δ only. Constants
depend on fixed ε, not L or δ.

Moreover for fixed rational
\(0<\varepsilon<(81-3\sqrt{57})/112\), a single length-blind
randomized polynomial-time algorithm is constant-factor competitive
with unrestricted minimax at **every B>=L**, not merely B>L.
The hybrid switching proof is in §5. No practical or input-linear
runtime claim, or uniform ε=1 full-length rate, is made.

## 1. Lower bound: many possible two-defect spacings

The benchmark at B=L contains precisely primitive length-L circular
rotation classes (a full-length clean read fixes its spelling).
For L>=9, consider all binary genomes with exactly two C letters
in an A background, at cyclic separation d in
\(\{1,\ldots,\lfloor(L-1)/2\rfloor\}\).
They are distinct rotation classes and primitive: any repetition
factor divides the number 2 of C letters, so a nonprimitive case
would have the antipodal spacing L/2, excluded here.

Write M=floor((L-1)/2), \(P_0=K_A^{\otimes L}\),
\(R_i(Y)=K_C(Y_i)/K_A(Y_i)\), and \(Z_i=R_i-1\).
Under P0 the Z_i are independent centered variables with second
moment \(v_\varepsilon=\chi^2(K_C,K_A)>0\).
The noisy law at separation d is
\[
 q_d/P_0=1+\frac2L\sum_i Z_i+\frac1L\sum_i Z_i Z_{i+d},
\]
with indices modulo L. For distinct d,e in the chosen range,
the two sets of L unordered pairs \(\{i,i+d\}\) and
\(\{i,i+e\}\) are disjoint, and within each set all pairs are
distinct. Under P0 the distinct products are orthogonal:
the expectation of their product has some centered variable
occurring once. Therefore
\[
 E_{P_0}[(q_d/P_0-q_e/P_0)^2]=2v_\varepsilon^2/L.
\]
As all channel entries are positive, \(R_i\ge r_\varepsilon>0\),
so \(q_e\ge r_\varepsilon^2P_0\) and every directed KL is at most
\(2v_\varepsilon^2/(r_\varepsilon^2 L)\).
For n independent reads, KL is additive. Under the uniform prior
on the M spacings, mutual information is at most the average
pairwise KL, hence at most \(C_\varepsilon n/L\). Fano's inequality
gives error >=\(1-(C_\varepsilon n/L+\log2)/\log M\).
For M>=4 and δ<=1/8 this implies
\(n=\Omega_\varepsilon(L\log L)\).
Binary testing on any two spacings also gives
\(\Omega_\varepsilon(L\log(1/\delta))\).
Taking the maximum proves the asserted lower bound. For the finitely
many L<9, use two primitive classes A^(L-1)C and A^(L-1)G;
their informative positive-noise laws have positive affinity and
are distinct, giving a positive L-dependent logarithmic constant.
The finite set allows one ε-dependent constant for all L.

This lower bound is not just a single-defect count estimate; Fano
explains why the log L factor is required uniformly.

## 2. Estimate all cyclic moments through degree nine

Encode DNA letters as distinct integers 1,2,3,4 and let
\(f:\mathbb Z_L\to\{1,2,3,4\}\) be the full-length latent signal.
For r=1,...,9, define integer correlation counts
\[
 D_r(t_1,\ldots,t_r)=\sum_{j\in\mathbb Z_L}
                       \prod_{\ell=1}^r f(j+t_\ell).
\]
By translation invariance take t1=0, leaving at most
\(\sum_{r=1}^9 L^{r-1}=O(L^8)\) queries.
Repeated offsets are allowed: group the factors at a position
into the power f^m, and use the unbiased inverse-channel statistic
\(\sum_{a} f(a)^m(1_{Y=a}-\varepsilon/3)/\lambda\)
with \(\lambda=1-4\varepsilon/3\).
At distinct positions multiply the corresponding inverse statistics.
On one noisy read, average the product over all L cyclic translations.

Conditional on the uniform latent shift, this average has mean
D_r/L, independent of the shift. Each summand is bounded by a
constant depending only on ε and r<=9. Two summands' conditional
covariance is zero unless their translated coordinate sets intersect.
Each summand intersects at most r² others (offset differences),
so its average has variance at most \(C_\varepsilon/L\).
The law of total variance has no additional term because the mean
does not depend on shift. Median-of-means with Oε(L) reads per block
and O(log(L/δ)) blocks estimates each mean to <1/(2L),
simultaneously for all queries with probability >=1-δ.
Round L times each estimate to the exact integer D_r.
For a dyadic confidence exponent t>n, return fallback before estimating; this guard is inactive in the sufficient-sample regime. For non-dyadic confidence round downward and use the constant-repetition amplification argument from the selector note. All statistics use fixed rational ε; operations and bit lengths
are polynomial in n,L. Incorrect estimates can be handled by
bounded validation/fallback; the proof uses the exact-count event.

This part also works at ε=1, but §1 does not establish the same
lower bound at that endpoint.

## 3. Constructively recover the rational signal from the moments

Constant-order deck identifiability of rational cyclic signals
has substantial prior art: Radcliffe–Scott (1998), Pebody (2004)
and subsequent work. In particular Pebody obtains order at most
six for rational-valued functions on cyclic groups. We do not
claim that bounded-degree identifiability or bispectrum recovery
is new. The following explicit order-nine phase algorithm is
included to ensure a polynomial-time constructive statement, not
merely uniqueness. A novelty audit of this algorithm and the
fixed-noise rate is still required.

Let \(\omega=e^{2\pi i/L}\) and \(F(a)=\sum_x f(x)\omega^{ax}\).
For frequencies with sum zero modulo L the known moments give
\[
 I(a_1,\ldots,a_r)
 =\sum_{t_2,\ldots,t_r}D_r(0,t_2,\ldots,t_r)
            \omega^{\sum_{\ell=2}^r a_\ell t_\ell}
 =\prod_{\ell=1}^r F(a_\ell).
\]
The identity follows by substituting x_l=j+t_l and using the
zero-sum condition. Second moments give |F(a)|²; F(0)>0 is known.
Let A be the support of F. Since f has integer coefficients,
cyclotomic Galois conjugation implies A is a union of entire
sets A_d of frequencies of exact order d in Z_L. Here d|L.
Equivalently, if one root of Φ_d is a zero of the integer
polynomial of f, all its primitive d-th roots are zeros.
Let H_d be the subgroup of order d; for each nonempty A_d it
consists of residues j L/d.

For a in A define the true unknown unit phase \(z_a=F(a)/|F(a)|\).
It satisfies \(z_{-a}=z_a^{-1}\). For a zero-sum tuple of
supported frequencies of degree <=9 its product is known:
\(I/|I|\). The zero-frequency phase equals one.

### 3.1 Short representations by units

Every residue of Z_d is a sum of at most three units, allowing
the empty sum for zero. For odd d, choose the first unit modulo
each prime divisor to avoid residues 0 and x; this is possible
for primes >=3, and CRT supplies a residue modulo d. The
second unit x minus the first is also coprime to d.
For even d and even x the same proof uses odd first unit at
prime 2. For odd x at even d, subtract unit 1 and apply the
even case. d=1 is trivial; d=2 is covered. This is constructive
by enumeration of at most d³ short tuples, polynomial in L.

For every d with A_d nonempty and each x∈H_d choose a short
representation R_d(x) in A_d; choose the singleton for
x∈A_d, empty for zero (d=1 handled separately). Write
\(w_d(x)=\prod_{a\in R_d(x)}z_a\).
It is not assumed to be a character. Nevertheless the cocycle
\[
 C_d(x,y)=w_d(x)w_d(y)/w_d(x+y)
\]
is known from a zero-sum tuple of length at most nine:
concatenate the two representations and the negatives of
the third. This handles any repeated frequencies as well.

### 3.2 Reconstruct local phase functions up to local shifts

For d>1 put e_d=L/d. Let \(c_j=C_d(j e_d,e_d)\), j=0,...,d-1.
The recurrence
\[
 w_d((j+1)e_d)=w_d(je_d)w_d(e_d)/c_j
\]
and \(w_d(0)=1\) give \(w_d(e_d)^d=\prod_{j=0}^{d-1}c_j\).
Choose any d-th unit root of the known right-hand side,
and use the recurrence to construct \(w_d^0\).
All choices differ from the true phase function by a character:
for some unknown t_d modulo d,
\[
 w_d^0(je_d)=w_d(je_d)e^{2\pi i t_d j/d}.
\]
For d=1 no computation is needed.

### 3.3 Align local phase choices by CRT

For two supported orders d,e, let r=gcd(d,e). If r>1,
take x=L/r, the generator of H_d∩H_e.
The ratio \(w_d(x)/w_e(x)\) is known from a zero-sum tuple
of length <=6. Dividing by the currently computed ratio
\(w_d^0(x)/w_e^0(x)\) gives an r-th root of unity, identifying
a residue k_de modulo r. Choose shift corrections s_d so
\[
 s_d-s_e\equiv k_{de}\pmod{\gcd(d,e)}.
\]
The system is consistent because the unknown corrections
-t_d solve it. It can be solved incrementally by generalized
CRT. Indeed any pairwise-compatible previous choices differ
from the true corrections by residues compatible modulo all
pairwise gcds, hence by one common residue modulo the lcm
of the previous orders. Consequently the constraints for
the next s_d are compatible and CRT supplies a choice.
For r=1 the constraint is vacuous.

After correction the residual local phase shifts are
pairwise compatible, so CRT gives one global shift t modulo
the lcm of supported orders, which divides L. Multiplying
each reconstructed phase by the correction's character
therefore yields the true Fourier values up to a single
global character \(a\mapsto\omega^{ta}\). At a∈A_d,
R_d(a) was the singleton, so these give the desired z_a.
At frequencies outside A set F(a)=0; F(0) stays fixed.
Inverse DFT reconstructs f up to translation, hence gives
the genome. Primitivity is not needed by the phase algorithm
itself, only by the benchmark; if f has shorter period the
lcm may be smaller and a global shift still exists.

### 3.4 Polynomial bit precision, no exact-real oracle

All F(a) are algebraic integers, all conjugates have magnitude
<=4L, and a nonzero F(a) has algebraic norm a nonzero integer.
Thus \(|F(a)|\ge(4L)^{-(L-1)}\) when nonzero.
Every nonzero invariant of degree <=9 is bounded below
by \((4L)^{-9(L-1)}\) in magnitude and above by (4L)^9.
Computing Fourier sums of the integer moment tables with
O(L log L) bits of absolute precision plus O(log L) guard
bits therefore suffices to determine support and approximate
each normalized invariant to any prescribed inverse polynomial
accuracy. For example compute ω to absolute error
\((4L)^{-100L} L^{-100}\) using rational fixed-point arithmetic;
the total number of terms and exponents in each invariant
is polynomial in L. Direct triangle inequalities give error
smaller than the stated nonzero lower bounds by a polynomial
factor. Detect zeros by a threshold between these errors and
the lower bounds; on exact moment data classification is correct.

Subsequent local products/recurrences involve at most O(L)
unit factors and powers of exponent <=L. It suffices to
normalize approximate unit factors and use error O(L^-20);
their accumulated errors remain O(L^-15) by the elementary
telescoping product bound. A d-th root of an approximate unit
number can be computed to this precision, up to arbitrary
choice of root, by testing a polynomial grid of angles spaced
O(L^-24) radians and choosing the point whose d-th power is
closest; the exact d roots are separated by Ω(1/d) and
distance of the selected angle to one true root is bounded
by O(L^-20) using the sine chord bound. More efficient
bisection/arithmetic is also possible. A branch cut only
changes the choice of local shift. For the CRT residues
compare the approximate unit ratio with the r roots of
unity; they are separated by Ω(1/L), so the residue is exact.
The correction characters and final inverse DFT require
only inverse polynomial error; since |F(a)|<=4L, the
per-position error is <1/4, and round to integers 1..4.
All fixed-point trigonometric values can be evaluated to
b bits in polynomial time using range reduction and Taylor
series (π via an arctangent series at fixed rational
arguments); b=O(L log L) here. The simple angle grid is
polynomial but intentionally not practical.
On arbitrary invalid moment tables, perform the same bounded
computations with guards on normalization, CRT consistency
and final letter range, returning fallback if invalid.
Thus no hidden exponential search, unbounded precision or
oracle access is required.

## 4. Simpler prime case: exact rational linear algebra

At prime L, choose a nonconstant color indicator f_a.
Its circulant matrix U of all shifts is invertible: each
nonzero Fourier root is primitive, and an indicator
polynomial of degree<L cannot be divisible by Φ_L unless
all coefficients equal. F_a(0)>0.
The second and third color moments give
\(G=U^T U\) and \(C_{b,t}=U^T\operatorname{diag}(f_b(\cdot+t))U\).
Hence \(M_{b,t}=G^{-1}C_{b,t}=U^{-1}\operatorname{diag}(f_b(\cdot+t))U\).
These rational matrices commute and are idempotent. Start
with any nonzero rational vector v. For each t, if M_{a,t}v
is nonzero replace v by it, otherwise keep v. Earlier
eigenvalue conditions persist by commutation; at the end
Uv is supported on a single position because the shifted
anchor rows are all distinct. Each M_{b,t}v then equals
v or zero, revealing the color at that position+t.
This reconstructs the genome using moments of order at most
three, with polynomial rational arithmetic and no numerical
phase extraction. For composite L it works whenever all
shifts of some color indicator span the space, or more
generally choose an invertible basis from the shifts of
all color indicators using their known Gram matrix.
Not every composite signal has this spanning property,
hence §3 is needed for the general result.

## 5. One length-blind algorithm covers the full-length boundary

Fix the rate range of the earlier variance-guided competitiveness
theorem. Its candidate generation cost at true length G is at most
\(C_\varepsilon G^3\log(1/\delta)\), with a constant independent of L.
Its selection lemma is valid whenever the truth is generated and
n is a sufficiently large absolute multiple of the relevant N*,
plus the confidence guard. The B>L restriction was used solely
to pay the generator via the adjacent-length lower bound, not by
the finite-list selector itself.

Choose a fixed sufficiently large ε-dependent K and set a threshold
\(T(L,\delta)=K L^3\lceil\log(16/\delta)\rceil\).
If n<T, run the full-length estimator above, treating reads as
full-length noisy rotations. If n>=T, run the general length-list
generator plus certified selector. Both branches receive L,n,ε,δ
only, and use the same confidence-budget adjustments.

* For B=L, if n<T the full-length estimator attains the sharp
  order proved here; if n>=T the general generator is paid for
  at G=L, and the prefix through length L lies in C(L,L).
  The selector proof applies when n>=Cε N*(L,L,ε,δ).
* For B>L, the lower bound \(N^*\ge c_\varepsilon B^4/L\log(1/\delta)
  \ge c_\varepsilon L^3\log(1/\delta)\) ensures n>=T whenever
  n>=Cε N* with a sufficiently large Cε. Then the original
  competitiveness theorem applies to all G<=B.

Thus one uniform algorithm covers every B>=L, without receiving B
or G, at all rates in the previous variance-guided range.
The full-length proof works at higher 0<ε<1 too; it does not
extend the B>L generator competitiveness range.

## Related work and limits

* J. Radcliffe and A. Scott, *Reconstructing subsets of Z_n*,
  JCTA 83 (1998), https://people.maths.ox.ac.uk/scott/Papers/reconzn.pdf .
* Luke Pebody, *The Reconstructibility of Finite Abelian Groups*,
  CPC 13 (2004), https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/reconstructibility-of-finite-abelian-groups/AC34CE37E4EADC905C023A24E93C9951
  (the article
  establishes a constant deck bound, not our claimed novelty).
* T. Keleti and M. Kolountzakis, *On the determination of sets
  by their triple correlation in finite cyclic groups* (2006),
  https://arxiv.org/abs/math/0603415 .
* E. Abbe, J. Pereira, A. Singer, *Sample Complexity of the
  Boolean Multireference Alignment Problem* (2017/2018),
  https://arxiv.org/abs/1701.07540 . That work analyzes low SNR
  and correlation order; do not conflate the noise-asymptotic
  regime with this fixed-noise, growing-L minimax bound.
No claim of novelty of the general deck-reconstruction method.
The main new use is a constructive fixed-noise rate and its
integration into the genuinely length-blind competitiveness theorem.
Independent review and Lean verification are pending.



## Bounded reference checks

Run `python3 docs/research/verify_506_full_length_phases.py`.
It passed 423 phase-CRT instances at lengths 2..42 (including
36 instances with missing frequencies and 307 with overlapping
supported orders). The solver receives zero-sum Fourier products,
not individual phases; independent small-size checks compare the
products with the discrete transform of integer correlation counts.
The oracle uses direct Fourier products to avoid materializing the
large degree-nine tensor during these tests. This is a bounded
complex-double sanity check, not a precision-certified arbitrary-size
implementation. Exact rational enumeration also verifies unbiased
noisy cyclic moments through degree nine at L=3 and the two-defect
orthogonality identity at L=5,6,7. No end-to-end statistical
sample-depth guarantee is inferred from these finite checks.

## Subsequent exact rational reconstruction

The companion [rational-six-moment-reconstruction-506.md](rational-six-moment-reconstruction-506.md)
gives a fully rational six-moment reconstruction using projected
feature spaces and multiplication operators, replacing the numerical
phase/CRT root implementation obligation. It has its own exact
bounded verifier and awaits independent proof audit.

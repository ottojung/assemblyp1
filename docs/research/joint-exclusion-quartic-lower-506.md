# Uniform quartic unknown-length lower bound at exclusion noise

Issue #506, round 16, 2026-12-08 UTC. Analytical theorem candidate,
with bounded exact census below. This replaces the exponentially
long background in the fixed-L maximal-noise lower-bound proof by a
simple cycle of length 2L-1. Common read length L is variable. This
is a statistical lower bound, not a computational lower bound.

## Result

For every L>=2, B>=L+1 and 0<delta<=1/8, under the epsilon=1
(exclusion) channel and the primitive singleton own-spectrum promise,

    N*(B,L,1,delta) >= c (B^4/L^2) log(1/delta),

with a universal positive c. The previously established adjacent-length
one-defect bound Omega((B^3/L) log(1/delta)) remains valid; it pays
for the near-full boundary in the proof here. At B=L the existing
full-length endpoint bracket is unchanged.

The previous quartic lower bound used a period P=3^(L-1) background
and an exponentially L-dependent coefficient. The new construction
uses P=2L-1 and a constant likelihood-ratio bound, giving an explicit
polynomial coefficient. No exact uniform minimax formula follows.

## 1. A small simple-cycle background

Let

    W = C A^(L-1) G A^(L-2),       P=|W|=2L-1.

Read W circularly. The two distances between its unique marker
letters C and G are L and L-1. Thus every length-(L-1) window
contains at most one marker. Exactly one such window is all A
(the longer A run), while every other window contains a unique
marker at a unique position within the window. All P windows
are therefore distinct. Its directed de Bruijn support is a simple
cycle of length P and contains vertex A^(L-1). The self-loop
A^L does not appear in W.

For each integer m>=1, assign multiplicity m to every background
edge and add one copy of A^L. This is balanced and connected.
There is precisely one circular Euler spelling up to rotation:
cut immediately after the sole light self-loop and follow the
forced nonloop successor around the background cycle until
exactly m laps have been traversed. The single occurrence of
A^L also prevents any nontrivial power, since every read count
of a repeated word is divisible by its repetition factor.
Hence the resulting genome S_m, length g=mP+1, belongs to
the promised class. It can be obtained by inserting an extra A
in the longer A run of W^m.

## 2. The added loop is dominated by the background noisy law

Let q0 be the noisy law of one lap W, and q1 the noisy law of
the single clean word A^L. At epsilon=1, q1(y)=3^-L if y
contains no A, and zero otherwise.

If L>=3, fix y in {C,G,T}^L. For each internal position
j in {1,...,L-2} (zero-based indexing), the background has
both clean L-words consisting of A except for C, respectively
G, at j. Indeed a second marker is at distance at least L-1,
and cannot lie in the same L-window when the first marker
is at an internal position. At least one of these two words
differs from y at j, and all other positions differ because
y contains no A. Such a word emits y with probability 3^-L.
Different j give distinct background read types. Therefore

    q0(y) >= (L-2)/P * 3^-L,
    q1(y)/q0(y) <= P/(L-2) <= 5.

For L=2, W=CAG and its three edges CA, AG, GC have distinct
first letters and distinct last letters. A specified y can exclude
at most one background edge by each coordinate, leaving at least
one compatible edge. Thus q1<=3 q0. For all L>=2,

    q1 <= 5 q0   pointwise,
    chi^2(q1||q0) <= 4.

Only domination on the added loop's support is required. There
is no claim that q0 has full support over all DNA outputs.

For completeness, the domination proof for L>=3 also works
at every fixed positive epsilon<1 with a fixed constant.
Precisely, set rho=min(1,epsilon/[3(1-epsilon)]). For
each internal position choose a marker distinct from y_j; if
y_j is not A its emission probability equals that from A,
and if y_j=A the marker-to-A probability is at least rho
times the A-to-A probability. Hence q1 <= (5/rho) q0 for
L>=3, and a finite adjustment handles L=2 by positivity.
For epsilon>=3/4 the ratio is the same constant 5. The
positive-entry adjacent-length lower bound B^4/L is already
stronger, so the new consequence concerns epsilon=1.

## 3. Two close unknown lengths

The clean spectrum counts yield the mixture identity

    q_g = (1-1/g) q0 + q1/g.

For h=g+P, the corresponding q_h has the same support,
q_h >= (1-1/h) q0, and

    q_g-q_h = P/(g h) (q1-q0).

Consequently

    KL(q_g||q_h)
      <= chi^2(q_g||q_h)
      <= P^2/(g^2 h^2 (1-1/h)) * chi^2(q1||q0)
      <= 8 P^2/(g^2 h^2).

For B>=4P+1, choose h as the largest mP+1 <=B, with
g=h-P. Then g>=B-2P>=B/2, and h>=g. Since P<2L,

    KL(q_g||q_h) <= 512 L^2/B^4.

Both genomes are primitive singleton and have different lengths.
Bretagnolle-Huber binary testing gives the claimed lower bound
for delta<=1/8 (the constant absorbs log(1/(4delta))).
For L+1<=B<4P+1<=8L, the independently established exclusion
adjacent-length lower bound B^3/L is at least B^4/(8L^2).
This closes all B>L with one absolute constant. B=L is excluded.

## 4. Consequence for the variance-guided candidate generator

The earlier short-read noisy competitiveness result at epsilon=1
used the adjacent-length lower B^3/L. Combining its existing
polynomial-time candidate generator (sample upper
C B^2 min(B^alpha,q^L) log(8 min(BL,4^L)/delta)) with the
new stronger lower pays for true candidate inclusion whenever

    L^2 min(B^alpha,q^L) log(8 min(BL,4^L)) <= B^2.          (P1)

This improves the previous sufficient condition
L min(B^alpha,q^L) log(8 min(BL,4^L)) <= B.
In particular alpha can be any fixed rational above
max(log_2(5/3), log_3(2), log_4(7/4)) = log_2(5/3)
and below 1. Thus for fixed slack eta>0,
L<= B^((2-alpha)/2-eta) is covered for sufficiently large B.
The existing certified polynomial-list selector applies without
knowing B; preserve its full-length hybrid and endpoint confidence
limitations. This is a broader uniform statistical region, not
a new input-linear implementation of that selector.

## Status and limitations

The graph and domination proofs are elementary and do not require
a full-support ternary de Bruijn Hamilton background. The exact
census checks all outputs for small L, the unique read support
structure, mixture identity, and count-one singleton certificate.
It is not a proof of the full minimax rate, nor a computational
hardness claim. Independent review and Lean verification remain
appropriate.

The companion script verify_506_joint_exclusion_quartic.py passed
349,520 output-word checks for L=2,...,9, and checked the integer
spectra for one, two and five background laps. The computed
chi-square values range from 0.944444... at L=2 to 0.554601...
at L=9, below the proved bound 4. These numerical values are not
used in the theorem.

## Lean certificates and improved constant

JointExclusionBackground.lean now checks (uniformly for all L>=2):
* background_prefix_injective: all overlap vertices of W are distinct.
* background_mass_lower: at least L-1 distinct compatible starts exist
  for every output y avoiding A. In addition to the L-2 interior
  starts choose one of CA^(L-1), A^(L-1)G, GA^(L-2)C according
  to whether the first output letter differs from C, the last
  differs from G, or neither does.
* loop_dominated: q1 <= 3 q0, improving 5 to 3.
* dominated_mixture_affinity: for 0<=a<=1, 0<=b<1,
  the affinity of (1-a)p+aq and (1-b)p+bq is at least
  1-(a-b)^2/(1-b) whenever q<=3p.
* exclusion_mixture_binary_risk: with n iid samples, arbitrary
  randomized binary tests of these explicit mixtures have worst
  error at least [1-(a-b)^2/(1-b)]^(2n)/4, provided the bracket
  is nonnegative.

The proof uses no full-support assumption and has only standard
Lean axioms. The stronger domination yields chi-square <=2 and
halves the KL constant above. The analytical genome realization
(inserting one A into the longer A run of m laps of W), exact
spectrum identity for arbitrary m, and complete genome-minimax
instantiation are not yet connected in Lean. Do not confuse
the checked mixture testing theorem with that final endpoint.

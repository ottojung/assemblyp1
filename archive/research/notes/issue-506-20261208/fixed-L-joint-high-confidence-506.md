# Joint high-confidence, fixed-read-length minimax constant

Issue #506, 2026-12-08 UTC, round 9. Analytical extension of
fixed-L-exact-minimax-506.md and fixed-L-unified-estimator-506.md.
Fixed L>=2 and fixed informative channel throughout; no growing-L
objective. The prior theorem's structural and local-compactness
lemmas are dependencies, not re-proved here.

## 1. Statement

Write a=3 and I=L in the clean case; a=4 and I=I_{L,epsilon}
as in equation (4) of the exact minimax note for fixed positive
informative noise (including epsilon=1). Let R*(B,n) be the
unrestricted minimax risk on primitive singleton rotation classes
of lengths L through B. Then for EVERY joint sequence
B->infinity, n/B^a->infinity,

    -log R*(B,n) / (n/B^a) -> I/8.                         (1)

In particular for EVERY sequence delta_B->0 (no restriction on
its speed),

    N*(B,delta_B) / (B^a log(1/delta_B)) -> 8/I.            (2)

The same coefficient is attained by the unified deterministic
length-blind input-linear estimator given confidence delta_B
(no G or B). In the clean case it does not even need confidence.
This strengthens the previous iterated limit: it is a joint
limit, even when log(1/delta_B) grows faster than any polynomial
in B. Constants still depend on fixed L and the known channel.

## 2. Minimum local Hellinger distance

Let H²(q,q')=1-sum sqrt(q_y q'_y), and set

    m_B = min_{S in C(B,L), T in C(2B,L), T != S}
              B^a H²(q_S,q_T).

Then m_B -> I/8. For the upper bound, the same adjacent
minimizing-ray pair as in the exact minimax lower bound fits
inside C(B,L), with g/B->1. Writing r=(q'-q)/q on their
common support, we have max |r|->0, E_q r=0 and
B^a E_q r²->I. Taylor expansion gives

    H²(q,q') = (1/8+o(1)) E_q r².                         (3)

For the lower bound consider any sequence attaining the
minimum. Its scaled Hellinger radius is bounded by the
upper bound just established. The exact-minimax local
compactness lemma (section 4) applies: on a subsequence
the pair lies on one primitive integer lap lattice, with
fixed nonzero signed index j, g/B->gamma>0 and one-step
information J>=I. On the common support the relative
increments have max |r_j|->0 and B^a E r_j²->j² J.
Equation (3) yields subsequential limit j² J/8>=I/8.
The subsequence argument excludes every smaller liminf.

For the lower bound on m_B, the competitor ceiling 2B is
important: this is precisely the class containing the
unified estimator's candidates on its good event. The
truth ceiling is still B, so gamma<=1.

## 3. Uniform exponential upper risk bound

Let s=n/B^a. For every true q and competing q' of scaled
radius x=B^(a/2) H(q,q'), the square-root likelihood bound
gives P(log LR>=-eta)<=exp(eta/2-s x²). The polynomial
local-ball count (5) in the exact-minimax note implies

    sum_{T in C(2B,L),T != S} exp(-x_T²) <= K

for a finite K independent of B and S: sum
C(2+j)^(2D) exp(-j²) over integer shells j>=0.
When s>=1, x_T²>=m_B, hence

    P(any wrong competitor beats truth within eta)
       <= K exp(eta/2-(s-1)m_B).                         (4)

This bound requires neither a union bound over all lengths
nor an additional log B penalty. It works for ordinary ML
with eta=0, or for a data-dependent retained list containing
truth, with eta=2/n. No independent sample splitting is
needed. Since m_B->I/8 and s->infinity, bounded-ceiling ML
proves liminf of the exponent in (1) at least I/8.

## 4. Matching lower bound without a moderate-deviation assumption

Use the adjacent pair on the minimizing eligible ray
with g/B->1 and both lengths <=B. In the clean case use
the one-defect ray; in both cases r=(q'-q)/q has the
properties used in (3). They have the same support, also
at epsilon=1 by eligibility. Define affinity rho=sum
sqrt(q q') and the square-root tilted single-read law

    v_y = sqrt(q_y q'_y)/rho.

For the equal-prior binary experiment its Bayes error is
exactly

    R_bin(n) = (rho^n/2) E_{v^n} exp(-|Z_n|/2),          (5)
    Z_n = sum_i log(q'(Y_i)/q(Y_i)).

This follows by writing min(P,Q)=sqrt(PQ) exp(-|log(Q/P)|/2)
pointwise for the product probabilities. Arbitrary
reconstruction risk is at least binary Bayes error:
mapping all outputs other than the first genome to the
second produces a binary test no worse on either truth.

Write z=log(1+r). Uniform Taylor bounds for max |r|<=1/2
give

    sqrt(1+r) log(1+r) = r + O(|r|³),
    sqrt(1+r) log²(1+r) = O(r²).

The quadratic term in the first identity cancels exactly.
Since E_q r=0, rho->1, and E_q r²=(I+o(1))/B^a,

    |E_v z| <= C max|r| E_q r² = o(B^-a),
    Var_v z <= C E_q r² = O(B^-a).

Thus E_{v^n}|Z_n| <= n|E_v z|+sqrt(n Var_v z)
= o(s)+O(sqrt(s)) = o(s) for EVERY s->infinity.
Jensen's inequality for exp(-x/2) in (5) gives

    R_bin(n) >= (rho^n/2) exp(-E|Z_n|/2).

By (3), -B^a log rho -> I/8, so

    -log R*(B,n) <= -log R_bin(n)
                 <= (I/8+o(1)) s.

No CLT, Berry-Esseen bound, assumption on the relative
speed of n and B, or exchange of limits occurs in this
lower bound. This completes (1).

## 5. Inverting risk and attaining the joint constant length-blind

Let ell_B=log(1/delta_B)->infinity. For any fixed
eta>0 take n=ceil((8/I+eta) B^a ell_B).
The previous upper bound yields an error at most
exp(-(1+c_eta) ell_B) for sufficiently large B.
Conversely at n=floor((8/I-eta) B^a ell_B), with
eta<8/I, (1) yields risk >delta_B for sufficiently
large B. Monotonicity gives (2).

To achieve the upper sample bound without B, use the
unified estimator from fixed-L-unified-estimator-506.md.
For positive noise choose confidence exponent
k=ceil(log2(1/delta_B)) and the dyadic support threshold
from its section 2, with the stated fixed constants.
The inverse histogram event fails with probability at
most delta_B/4 and the threshold is o(1/B):

    B² u² <= C B² (k+log(n+2)+C_D)/n
            = O(B^(2-a)(1+log(n+2)/ell_B)) -> 0.

Here log(n+2)=O(log B+log ell_B+1); the ratio bound
holds even for enormous ell_B since log ell_B/ell_B
is bounded and log B/B^(a-2)->0. The cap and the
confidence-exponent guard both include truth under
the sufficient sample condition. On the good event
the candidate list contains truth and lies inside
C(2B,L). By (4) with eta_score=2/n its wrong
selection probability is <=exp(-(1+c_eta) ell_B),
which is <=delta_B/2 for large B. Adding the
candidate-inclusion failure proves the upper bound.

For clean reads use the unified support detector
and length interval with no confidence input (not
the noisy confidence-free all-length cap). Its good
event ||hat p-p||_infty<=1/(10B) fails with probability
<=2D exp(-c n/B²), negligible relative to delta_B
because a=3 and ell_B->infinity. The full-length
shortcut is correct on this event. Equation (4)
then gives the same joint leading coefficient.

An implementation nuance: the previously integrated
Python function uses an all-length cap and exact
observed support in its confidence-free mode.
For the clean channel this is also sufficient, but
the proof of section 5 of the pointwise-reliability
note only gave a coarse bound for far candidates.
If h>2B and clean supports coincide, min-square-root
separation gives H²>=c/B. The empirical-divergence
tail bound is then <=2D exp(-c' n/B), negligible
compared with delta_B. The other candidates satisfy
(4). Thus the existing clean implementation attains
the joint constant too, without changing code.

The required word-RAM input convention for the
confidence parameter is the same as in the unified
note. This theorem does not claim that one
confidence-free noisy estimator attains (2) at
every sequence delta_B; the previously established
accumulation obstruction explains why that stronger
uniform statement is problematic.

## 6. Status

This is an analytical proof conditional on the previously
derived fixed-L structural lemmas and exact-minimax local
compactness. The new part uses affinity, a finite-ball
count and a square-root likelihood tilt, rather than
a Gaussian approximation at diverging thresholds.
The limiting fixed-confidence Gaussian risk and the
joint high-confidence exponent are now complementary:
the former describes n/B^a=O(1), the latter describes
n/B^a->infinity. This closes the explicitly identified
joint-limit gap at fixed L. Independent review and
Lean verification remain outstanding. No variable-read-
length goal is introduced.

## Verification update

The exact finite-experiment tilted bound in section 4 is now
kernel-checked in AssemblyP1/TiltedBinaryRisk.lean (targeted Lake
build passed, pinned Lean 4.34.0, standard axioms only).
The moment and asymptotic arguments are still analytical.
verify_506_joint_high_confidence.py checks 30 explicit ray/length
cases (up to length 10^16) and 90 joint confidence scales, with
180-digit decimal arithmetic, including the exclusion endpoint.
All pass. These are bounded numerical checks, not formal evidence
for a universal asymptotic statement.

## 7. Round 9 kernel-checked dependencies

The following Lean results now verify major dependencies for the entire
primitive singleton-spectrum promise, not just nonbranching genomes:

* BESTLocalFactors.lean: strict local factorial inequality for two heavy
  outgoing edges or three distinct positive outgoing edges, and multiplication
  of these inequalities with the positive arborescence term.
* SingletonBESTDegree.lean: transports the BEST weight-one constraint
  to actual circular genomes. At most one outgoing type is heavy,
  at most two outgoing types are positive, and some read count is one
  (exists_count_one). This replaces the excursion-reordering approach
  for these local conclusions.
* SingletonLengthSeparation.lean: minimum positive clean read mass
  equals 1/G; equal read laws on the promise class imply rotation
  even without supplied length; clean and noisy Hellinger gaps are
  at least 1/(8 B^3) and (1-4 epsilon/3)^(2L)/(2 B^4), respectively.
  The different-length clean gap is at least (h-g)^2/(8h^3) for g<h,
  even without common support. The square-root arithmetic proof uses
  the round-8 formal-length worker's independently checked lemma.
* IidTiltedBinaryRisk.lean: the tilted experiment factorizes over iid
  reads, and its mean/variance correction gives the finite lower bound
  rho^n exp(-(n |mu| + sqrt(n V))/2)/2 for arbitrary randomized tests.
  Zero-probability coordinates are handled on the common support.

Targeted Lake build of SingletonLengthSeparation, SingletonBESTDegree,
and IidTiltedBinaryRisk completed successfully (9136 jobs). Printed
endpoint axiom dependencies are only propext, Classical.choice and
Quot.sound. The local-compactness/ray classification, sharp limiting
information, shell count, Taylor limits and implementation-runtime
argument still require end-to-end formalization. This is not a claim
that the entire minimax theorem or the full repository build is checked.

# Fixed-L finite-sample statistical certificate

Issue #506, round 10, 2026-12-08 UTC. Fixed L>=2, known informative
substitution rate, no G or B given to the algorithm.

## New checked statistical ingredients

Let D=4^L and let p denote an observed read law on the fixed read alphabet
(including distributions with zeros). For a histogram e from n>0 reads,
define the scalar divergence

    d(x,p)=x(log x-log p)-x+p.

Use the expression only as a finite KL term on supported coordinates;
zero empirical mass contributes p. A positive empirical count at zero
true mass is a zero-probability tuple. Summing d(e_y,p_y) over y gives
ordinary categorical KL on all positive-probability observations.

For the count X of one read type of true probability p, the exact iid
moment is (1+p(exp(t)-1))^n, bounded by exp(n p(exp(t)-1)) for all real t.
For x>0 and p>0, set t=log(x/p), with the sign chosen by the side of p.
Exponential Markov gives either one-sided tail at threshold x bounded by
exp(-n d(x,p)). For x=0, the probability of zero hits is (1-p)^n <=exp(-np).
To bound the event d(X/n,p)>=v, choose the least attainable count on the
upper side satisfying the inequality and the greatest on the lower side.
Empty sides have probability zero. No monotonicity or continuity
assumption about attainable empirical frequencies is needed.
Thus

    P[d(e_y,p_y)>=v] <= 2 exp(-nv)
    P[D(e||p)>=x] <= 2D exp(-nx/D).

This is an alternative, elementary proof of (A) in
fixed-L-unified-estimator-506.md, avoiding the complementary-coordinate
log-sum argument. It has no sample-size-dependent counting prefactor.

The inequality d(x,p)>=(sqrt(x)-sqrt(p))^2 follows from
log z <= z-1 applied to z=sqrt(p/x). Hence D(e||p)>=2H²(e,p).
The squared triangle inequality proves

    D(e||q) <= D(e||p)+eta
      ==> H²(p,q) <= 2D(e||p)+eta.

For an arbitrary data-dependent selection q from the same full tuple,
suppose on a good event every wrong output has supported finite log
score, exceeds the truth score up to additive slack s, and has
H²(p,q)>=gap. The empirical score identity gives eta=s/n. If gap>s/n,

    P[wrong] <= P[not good]
       + 2D exp(-n(gap-s/n)/(2D)).

No list-size factor, sample splitting, or independence of generation
and scoring is required. The conditional assumptions refer to actual
selected outputs, not an unspecified population maximizer.

## Genome specialization

SingletonLengthSeparation already certifies a clean ceiling gap
1/(8 B^3) and noisy gap lambda^(2L)/(2 B^4) where lambda=1-4 epsilon/3.
The new clean_far_same_support_gap handles arbitrary-length candidates:
if h>=2g and the candidate support is contained in the truth support,
choose a count-one word of the longer genome. Its candidate mass is 1/h,
while truth mass is >=1/g. Consequently sqrt(candidate mass) is
<=3/4 sqrt(1/g) and H²>=1/(32g).
For g<=B, combine the h<=2B and h>2B cases to get

    H² >= 1/(64 B^3)

for all nonrotational singleton candidates with support contained in
the truth support, without any candidate length ceiling. This is the
separation actually needed by the confidence-free clean reference code,
which searches all capped lengths and enforces observed support equality.

UnknownLengthSelection.lean specializes the generic selection result to
clean bounded-ceiling, clean support-restricted unbounded-ceiling, and
noisy bounded-ceiling outputs, all on actual DNAGenome read laws.
The comparison ceiling is not an argument of the estimator A.

InverseHistogramRecovery.lean defines the length-blind inverse estimate

    phat_x = sum_i inverseRead(epsilon,Y_i,x)/(n lambda^L).

The unscaled inverse statistic has range width at most one and mean
lambda^L p_clean(x), by existing reconstruction lemmas. Two-sided
Hoeffding and coordinate union give, for every u>0,

    P[exists x: |phat_x-p_clean(x)| >= u]
        <= 2D exp(-2n lambda^(2L) u^2).

This works at epsilon=0 and epsilon=1, excluding only epsilon=3/4.

## Verification and boundaries

New files: EmpiricalDivergence.lean, UnknownLengthSelection.lean,
InverseHistogramRecovery.lean. Extended SingletonLengthSeparation.lean.
Targeted Lake build AssemblyP1.InverseHistogramRecovery completed
successfully (9131 jobs), including the actual genome selection theorem.
Printed endpoint axioms are propext, Classical.choice, Quot.sound only.
The implementation proof still needs candidate inclusion, correct
singleton/cactus validation and score approximation/runtime transport.
The above is a verified conditional finite-sample selection theorem,
not an end-to-end machine proof of the Python implementation or of the
exact asymptotic minimax constants.

## Explicit confidence budget (composition)

Write D=4^L and lambda=1-4epsilon/3. Suppose the generated
noisy output on the uniform inverse-estimate good event
(||hat p-p||_infty<u) is a primitive singleton of length <=2B,
has positive mass at every observed read, and its total
log-likelihood is at least the truth score minus s. Only the
wrong-output case requires these hypotheses. Then the checked
histogram and selection inequalities combine to give

P(error) <= 2D exp(-2n lambda^(2L) u^2)
          + 2D exp(-n(lambda^(2L)/(32 B^4)-s/n)/(2D)).

Thus for s/n <= lambda^(2L)/(64 B^4), the second term is
<=delta/2 whenever n >= (128 D B^4/lambda^(2L)) log(4D/delta).
The first term is <=delta/2 if
n u^2 >= log(4D/delta)/(2 lambda^(2L)).
Candidate generation additionally needs u <=1/(10B).
These are simultaneous sufficient conditions, not a prescription
to supply B to the algorithm; the dyadic confidence threshold
and cap in the unified estimator meet them after enlarging the
fixed-L constant.

The clean support-restricted analogue (no output length cap)
has gap 1/(64B^3) and histogram term 2D exp(-2nu^2).
For s/n <=1/(128B^3), the second term is <=delta/2 at
n >=256 D B^3 log(4D/delta). Choosing the analysis radius
u=1/(10B) gives the first term <=delta/2 at
n >=50 B^2 log(4D/delta). No knowledge of this analysis radius
or B is needed by the clean confidence-free implementation.

The constants here are intentionally conservative. This is the
composition of the verified component inequalities, not the
sharp Gaussian minimax constant. Deterministic implementation
certification of generation, validation, score intervals and
spelling remains distinct from the probability argument.

## Round 13: composed exact interval selector

The candidate-certificate worker's FixedLUnifiedCandidate.lean passes the
targeted build. For a histogram within u<=1/(10G) of the clean law, it
verifies the threshold support, min-mass perturbation, the length interval
containing G and contained in lengths below 2G, and exact nearest-integer
rounding at G.

FixedLSelector.lean now defines an exact mathematical selector. Each
finite candidate length has one chosen spelling of the rounded masked
spectrum, if such a primitive singleton spelling exists and gives positive
mass to every observed type. A finite argmax of their log scores selects
the result. At any given length all candidate spellings have the same
law, so their choice does not affect the comparison. On the inverse-good
event the truth belongs to this class and all selected candidates have
length <2G. For cap H>=G, theorem intervalML_bound proves

    P(error) <= 2D exp(-2 n lambda^(2L) u^2)
        + 2D exp(-n lambda^(2L)/(64 D B^4)).

Here D=4^L, G<=B, u>0, u<=1/(10G), and epsilon!=3/4.
The bound uses no candidate-output certificate as a hypothesis.
The selector receives H, not the analysis ceiling B; H can be computed
from n and L as in the reference code. The choice of H and u under
explicit sample-size conditions still needs a formal corollary.

This mathematical selector uses classical choice and exact real
logarithms. The word-RAM algorithm and its numerical-score error
guarantee are distinct implementation obligations. On the good event
the exact interval generator agrees at the truth and has the same
length cap as the reference; the mathematical specification need not
enforce every additional early rejection used in Python. No claim of
an executable Lean runtime is made.

## Round 15: clean selector and explicit confidence

FixedLSelector.cleanML_bound composes full-rounding candidate inclusion
and exact observed-support filtering with the clean support-restricted
selection bound. FixedLConfidence.clean_confidence and noisy_confidence
prove, with D=4^L and k=log(4D/delta), error at most delta whenever

    clean: n >= 128 D B^3 k,
    noisy: n lambda^(2L) >= 64 D B^4 k.

The genome length lies in [L,B], and 0<delta<=1. The selectors use cap
L+floor(sqrt(n)); its inclusion of G is proved from the stated sample
budget (not supplied separately). The clean estimator sees neither B
nor delta, the noisy estimator sees delta but not B. These statements
refer to the noncomputable exact-score mathematical selectors, not a
formal executable implementation or the clean one-read boundary
shortcut. The asymptotic optimal constants are separate obligations.

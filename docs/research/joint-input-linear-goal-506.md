# Research refocus: total-input-linear, statistically optimal assembly

Owner direction, December 8, 2026: "refocus the research on algorithms that
have n*L as the input size, not just n. still, look for statistical optimality."

## Model and objectives

Use the established issue #506 model: an oriented primitive circular DNA genome
of unknown length G>=L>=2 with a singleton own-length complete-spectrum fibre.
Branching is allowed. Observe n independent uniform-start reads, all of the
same length L, under a known fixed rational symmetric substitution rate
epsilon in [0,1], excluding the singular rate 3/4. Clean reads are included.
The algorithm receives reads, L, the channel and, if necessary, confidence
delta; it receives neither G nor a length ceiling.

Treat L as an input parameter, not as a constant hidden in the running time.
The primary computational target is O_epsilon(nL) word-RAM operations,
including preprocessing and output. Account separately for the representation
of the confidence input (e.g. a bounded confidence exponent, or additive
cost for reading its encoding). Define behavior on insufficient data so
runtime is bounded on all inputs. Do not assume an unbounded integer
operation has unit cost.

For each B>=L and 0<delta<=1/8 define N*(B,L,epsilon,delta) as the
unrestricted minimax sample size for the class with L<=G<=B. The comparator
may know B and have unlimited computation; the algorithm may not know B.
Define N_A using uniform worst-case error at most delta for all sufficiently
large n. Proposed strong statistical target: N_A <= C_epsilon N* for all
B,L,delta, with no hidden dependence on L, B or delta. Exact asymptotic
optimality (ratio tending to one in clearly specified regimes) remains a
desirable stronger result. This uniform statistical factor is a proposed
research ambition, not an already established theorem or a claim that the
owner explicitly specified that quantifier.

Intermediate achievements worth pursuing independently: polynomial dependence
on L with linear or near-linear dependence on n; O(nL) time while retaining
fixed-L statistical competitiveness; explicit uniform sample approximation
factors; and matching lower bounds or computational barriers. Do not mistake
these for the full joint target. Avoid mixing the statistical approximation
of sample requirements with approximation of ML objective values.

## Runtime fallback: fastest achievable superlinear time

Owner clarification, December 8, 2026: if linear time is impossible,
aim for the fastest superlinear algorithm while retaining statistical
optimality. The primary goal is still O_epsilon(nL). Establish any
impossibility for the stated input, promise class, computational model,
and statistical guarantee, rather than for a particular algorithm or exact
ML optimization. Distinguish unconditional lower bounds from conditional
ones (state the assumption and quantifiers). If a lower bound rules out
linear time, seek the smallest achievable asymptotic worst-case running
time, ideally matching it with an upper bound. When no matching bound is
known, maintain the best proved upper/lower bounds and their gap; do not
declare the fastest known algorithm optimal. Statistical competitiveness
is not to be sacrificed simply to make an algorithm linear.

## Continuity and limits

The previous fixed-L milestone is preserved in
fixed-L-computational-milestone-506.md (commit 5e58795), and the corresponding
theorems and proof notes must not be discarded. Earlier uniform-in-L research
notes are again relevant where they address this model. Mixed read lengths
within an experiment are still outside the goal. Dense 4^L histogram,
16^L channel matrices and exponential type-tree enumeration cannot be used
as unconditional preprocessing for a total-input-linear claim. Research
should examine sparse recovery, candidate validation and likelihood scoring
with explicit joint complexity; exponential computations may be allowable
only if rigorously amortized by the actual input size, with bounded runtime
even on undersampled inputs.

Maintain the distinction between analytical, tested and kernel-verified
results. Do not promote unverified claims to the manuscript. Issue #506 and
PR #507 remain the active record; the fixed-L milestone remains durable.

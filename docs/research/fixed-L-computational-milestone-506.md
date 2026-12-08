# Computational research milestone: fixed-read-length minimax reconstruction

Owner requested durable preservation on December 8, 2026. This is the
consolidated result inventory for issue #506, not a manuscript promotion.
Retain the results even if future research pursues faster algorithms.

## Problem and benchmark

Oriented circular DNA, iid uniform-start reads of fixed length L>=2,
primitive truth with a singleton own-length complete-spectrum fibre.
Branching is allowed. The genome length G and any upper bound are unknown
to the estimator. The noise channel is known symmetric substitution at a
fixed rational rate epsilon, including clean reads and epsilon=1, excluding
the singular epsilon=3/4. B>=L is an evaluation ceiling only. The minimax
sample size N* compares against every estimator (even computationally
unrestricted estimators given B), at worst-case error at most delta.

## Principal results to preserve

1. Structural identifiability: every primitive singleton spectrum has a
   count-one word. Its smallest positive clean probability is 1/G.
   Equal population read laws identify the rotation class, including
   unknown length and, by channel inversion, informative noise.
2. Statistical minimax orders: at fixed L, epsilon, and B>L, for
   0<delta<=1/8, N* is Theta_L(B^3 log(1/delta)) clean and
   Theta_{L,epsilon}(B^4 log(1/delta)) positive informative noise.
   Clean B=L needs just one read. These are worst-case requirements,
   not individual-genome lower bounds.
3. Length-blind constant-factor competitiveness: there is a deterministic
   reference estimator using at most C_{L,epsilon} times the minimax
   sample size, with a factor independent of B and delta. This is a
   sample-complexity guarantee, not a likelihood approximation.
   The all-confidence positive-noise guarantee uses a confidence input;
   clean reconstruction does not need one.
4. Exact fixed-confidence limiting minimax risk: at n~t B^a, the
   analytical limit is 2 Phi(-sqrt(t I)/2), with a=3,I=L clean and
   a=4,I=I_{L,epsilon} noisy. The noise constant is characterized by
   finite rational ray-information optimization. The confidence-free
   estimator attains the limiting risk, and therefore the leading
   sample-size constant 4[Phi^{-1}(1-delta/2)]^2/I.
5. Joint high-confidence limit: for arbitrary B->infinity, delta->0,
   N*~(8/I)B^a log(1/delta), with the same coefficient attained by
   the confidence-aware estimator (confidence-free in the clean case).
   This uses affinity and tilted testing rather than extrapolating a CLT.
6. Computational result: read histogram, inverse substitution channel,
   candidate integer lengths, round to at most one count vector per
   length, exact factorial-free BEST validation, likelihood comparison,
   Euler spelling of the winner. The reference code is
   algorithms/length_blind_fixed_L.py. The analytical word-RAM running
   time is O_{L,epsilon}(n+1) with fixed rational channel and the stated
   bounded confidence-encoding convention; it does not enumerate all
   genomes. Exact score comparison in the proof is approximated with
   certified fixed-point intervals in the implementation.
7. Confidence-free obstruction: under positive informative noise the
   all-confidence constant-factor guarantee cannot in general be obtained
   by a single universally consistent confidence-free estimator.
   Pointwise exponential reliability is classified by allowed support
   detours; at positive interior noise branching truths are isolated and
   nonbranching truths are accumulation points.

## Important distinction: fixed L versus joint complexity

O_{L,epsilon}(n+1) means f(L,epsilon)(n+1) word operations for
some potentially huge f. It is a fixed-parameter linear dependence on n,
NOT a uniform linear-time bound O(nL) in the total number of input bases.
The dense histogram has 4^L entries; the reference dense channel kernel
has 16^L entries, and direct BEST validation enumerates type arborescences,
whose number can also be enormous as L grows. At L=150 even the dense
histogram is infeasible (4^150=2^300). No practical assembler for typical
read lengths or polynomial dependence on L is established by this
algorithm. The sample-competitive factor can also depend on L and epsilon.
A sparse, uniform-in-L improvement would be a distinct research problem,
not an outstanding obligation under the owner's fixed-L scope.

## Verification boundary

The analytical sharp minimax limits and word-RAM result are not fully
kernel-checked. Independent review found proof omissions and documentation
mismatches, which were reconciled in the research notes, not a certified
literature novelty claim. The exact mathematical selector uses classical
choice and exact real scoring; it is not executable Lean verification of
the Python implementation.

Checked components include count-one existence, unknown-length clean law
identifiability, exact factorial-free validator equivalence, clean/noisy
Hellinger gaps, iid tilted testing, empirical divergence and inverse
histogram concentration, candidate inclusion, exact mathematical selectors
and explicit confidence budgets. In particular FixedLConfidence proves
error <=delta for n>=128 D B^3 log(4D/delta) clean or
n lambda^(2L)>=64 D B^4 log(4D/delta) noisy (D=4^L,
lambda=1-4epsilon/3). The constants are conservative, not the optimal
leading constants. Later checked modules cover local-ball counting,
heavy-cycle exits/runs and finite ray-information coercivity; the
end-to-end asymptotic argument still requires verification.

Reference tests: 11,116 bounded fibre comparisons for the validator,
nine large count cases up to 10^100, 50 exact population-histogram
recovery cases in both modes. These are not real-world benchmarks.

## Source map

- fixed-L-exact-minimax-506.md: sharp risk limit and information constant.
- fixed-L-joint-high-confidence-506.md: joint exponent theorem.
- fixed-L-unified-estimator-506.md: algorithm and runtime.
- fixed-L-finite-sample-certificate-506.md: checked finite-sample proof.
- fixed-L-confidence-free-impossibility-506.md and
  fixed-L-pointwise-reliability-506.md: confidence/reliability distinctions.
- heavy-cycle-runs-506.md and branch-compressed-singleton-506.md:
  structural and lattice dependencies.
- Lean: SingletonBESTDegree, SingletonLengthSeparation,
  SingletonBESTValidation, FixedLUnifiedCandidate, FixedLSelector,
  FixedLConfidence, EmpiricalDivergence, InverseHistogramRecovery,
  IidTiltedBinaryRisk, FixedLGenomeShell, HeavyCycleExit, HeavyCycleRun,
  FixedLRayInformation, CleanFullLength.
- Issue #506 and research PR #507.

Owner scope remains fixed read length. Preserve this milestone rather
than changing the research objective, prematurely merging, or presenting
analytical results as fully formally verified.

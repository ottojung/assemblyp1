# Clean milestone 1: integration status (2026-12-08)

Scope: #506, epsilon=0, variable L, unknown G and B. Do not advance to
the 5% model or paper claims of executable linear-time verification yet.

## Verified mathematical results

* CleanSupportRepresentatives: a common support-only representative scheme,
  count preservation for every genome on that support, sum <= 4(G-L).
* CleanFullEstimator and CleanStatisticalTheorem: exact full-length shortcut,
  dyadic confidence, actual split and guarded generators, conditional on
  certified score only; exact score is a verified specialization.
* CleanLogLoop / CleanIntegerLog / CleanLogPrecision: fused integer atanh
  recurrence, exact rational initialization, normalization, uniform error.
  For H=n+L, use b=log2(max(2,H))+8, scale 2^(4b), 4b terms.
* CleanIntegerArithmetic: roundDiv, length interval, minimum count and length
  cap match the real-number specification. CleanScoreFixed and
  CleanCertifiedScore: bounded integer score has error <= 1/8 on all positive
  likelihood candidates of length <= n+L. The penalty is h log(64), not
  (h-L) log(64), to match the existing score exactly.
* CleanMinimaxResult: finite-output randomized comparator minimum exists,
  equals 1 at B=L, otherwise lies between F(B,L)log(1/delta)/24 and
  ceil(360000000 F(B,L)log(1/delta))+1, F=B^2(B-L)/L.
  Certified integer-scored mathematical estimator succeeds for n >=
  10000000000 Nstar, uniformly L,B and 0<delta<=1/8, and receives no B/G.

## Runtime verification still open

The estimator is a mathematical specification with classical selection and
Euler realization. Its integer score is verified but computed in the
specification via a sum over read positions. The aggregate-histogram
implementation must be connected to this sum. CleanStreamSelection proves
a streaming argmax invariant; link it to actual candidate traversal and
tie handling. CleanWorkAccounting proves the linear operation envelope
under explicit string-primitive cost contracts, charging all attempted
placements and failed shortcut scans. It is not a verified full executable
implementation.

Priority: verify sparse shared dictionary and exact read-count/support
construction (suffix-tree and Aho-Corasick contracts), implement the
support representative traversal in linear time rather than repeated
backtracking, verify large-candidate count-vector scoring without spelling
each candidate, link Euler realization and streaming selection, then
prove the full execution cost and output equivalence. Do not hide expensive
operations behind Finset/univ, classical choice, or exact real arithmetic.
The near placement proof allows harmless extra candidates with a
non-wrapping overlap check; reconcile this with the full circular check
in the algorithm note. Audit word width and the amortized work to create
the integer log table (including normalization); the numerical error
theorem alone is not a cost theorem.

Targeted Lean builds and axiom audits passed on the research branch.
Full clean repository build, CI, main merge and paper update remain pending.

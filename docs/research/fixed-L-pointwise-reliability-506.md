# Pointwise exponential reliability at fixed read length

Issue #506, 2026-12-08 UTC. Analytical proof candidate.
Owner scope: fixed L only. This refines the confidence-free
obstruction by classifying the individual truths at which it occurs,
and gives a simple confidence-free estimator that is simultaneously
consistent and exponentially reliable at all other truths.

## 1. Model and theorem

Fix L>=2 and 0<=epsilon<=1, epsilon!=3/4. Write C for the
primitive singleton-spectrum rotation classes of all lengths >=L.
For a truth S let p_S be its clean law, q_S its observed law, and
E_S the support of its clean spectrum. For an observed law q define
the allowed latent edge set
\[
 A(q)=\{w\in\Sigma^L:\operatorname{supp}K(w,\cdot)
                         \subseteq\operatorname{supp}q\}.
\]
This is finite at fixed L and contains E_S for q=q_S.
A detour for a directed support cycle E_S in A(q_S) is a
nonempty directed path from a vertex of that cycle to a
vertex of the cycle, using an initial edge outside E_S and
having all internal vertices outside the cycle. It may have
length one (including an extra loop). It can be chosen without
repeated internal vertices, since removing any internal closed
walk preserves endpoints and the first departure.

Call S an accumulation truth if distinct T_j in C have
q_{T_j}->q_S and supp q_{T_j} subseteq supp q_S. The equality
of supports is automatic eventually along such a sequence.

**Theorem candidate.** The following conditions are equivalent:
1. S is an accumulation truth.
2. S is nonbranching and its simple support cycle admits a
   detour in A(q_S).
3. No estimator sequence consistent at every T in C can have
   a positive pointwise exponential error rate at S.

More precisely, at accumulation truths every universally
consistent sequence has
limsup_n -log P_S(error)/n=0. There exists one deterministic
confidence-free, length-blind estimator, input-linear at fixed
L and rational epsilon, that is consistent at all truths and
has error <=C_S exp(-c_S n) for some c_S>0 at every
nonaccumulation truth. It also attains the exact fixed-confidence
minimax risk limits of fixed-L-exact-minimax-506.md. At epsilon=0
it has the finite-sample competitiveness guarantee too.

At positive interior noise (0<epsilon<1, epsilon!=3/4),
every edge is allowed, so the accumulation truths are exactly
the nonbranching ones. At clean epsilon=0 no detour is allowed,
so all truths can have exponential pointwise reliability.
At epsilon=1 the detour test on the allowed latent graph gives
the exact condition; no full-support assumption on q_S is needed.

## 2. Accumulation implies nonbranching and an allowed detour

The set of genomes with bounded length is finite. Since the
clean normalized law identifies distinct members of C
(the count-one lemma recovers length and the singleton property
recovers spelling), and K is invertible, distinct T_j
approaching S must have lengths tending to infinity after
passing to a subsequence. Indeed for each fixed ceiling,
there are finitely many other laws and their distances from
q_S are positive.

Invertibility gives p_{T_j}->p_S coordinatewise. For every
edge w in E_S, p_S(w)>0; its T_j count eventually exceeds
one as the genome lengths tend to infinity. Thus all edges
of E_S become heavy. The heavy-degree lemma says at most
one heavy outgoing type at every vertex. It follows that
E_S itself has no branching and, being strongly connected
and balanced, is a directed simple cycle.

For large j the support of T_j contains E_S. It cannot be
exactly E_S: on this simple cycle, balance forces all counts
equal, and primitivity forces them all one, which would give
S. Strong connectivity of T_j gives an edge leaving the
cycle-edge set at some cycle vertex and a path back to the
cycle; take its first return. If the first new edge already
ends on the cycle this is a one-edge detour. Otherwise choose
a simple returning path with no internal cycle vertex.
Every edge in supp T_j belongs to A(q_S), because the
nonnegative channel mixture has observed support contained
in supp q_S. Thus the detour is allowed.

This proves necessity of condition 2 and also shows that
a branching S is isolated even without the observed-support
restriction.

## 3. The detour construction

Suppose S is nonbranching. Its support cycle has count one
on every edge by primitivity. Let P be a detour from vertex
v to vertex w with internally distinct vertices outside the
cycle and with first edge e outside the cycle. Let R be the
unique proper directed path along the cycle from w to v
(the empty path if w=v). Then P followed by R is a closed
directed walk. Set
\[
 c_m=m c_S + c_{P R}.
\]
It is balanced and strongly connected and spells a circular
genome T_m (the standard closed de Bruijn walk spelling).
For all m>=1 it has exactly one occurrence of e. Removing
the edge e from its support leaves a functional graph:
at the departure vertex v only the original cycle edge
remains, every other cycle vertex has its single cycle
successor, and every internal detour vertex has one outgoing
edge. At w=v a return loop causes no exception to this
description.

In every circular Euler spelling, cut at the unique e.
All later steps are forced by the functional graph until
the circuit ends. This proves singleton spelling independently
of any determinant formula, and count-one implies primitivity.
This one-exception criterion is also the target of the Lean
module SingleExceptionalEdge.lean, using the actual ZMod
circular window model.

Each new detour edge is allowed. Thus every q_Tm has support
contained in supp q_S, and the normalized count formula gives
p_Tm->p_S and q_Tm->q_S. Distinctness follows from their
different lengths. This proves 2 implies 1.

For positive interior noise, A(q_S) is the entire de Bruijn
edge set. Every vertex of a simple cycle has unused outgoing
edges (the alphabet has four letters). Choose one, and
use strong connectivity of the full de Bruijn graph to
return to the cycle; stop at the first return. Strong
connectivity follows directly by appending the letters
of any target (L-1)-word. This proves the interior-noise
specialization. For clean reads A(q_S)=E_S, so no detour
exists.

## 4. Statistical necessity

For an accumulation truth the q_Tj are supported inside
supp q_S, a finite set with all q_S values positive there.
Thus sup_{y:q_S(y)>0} q_Tj(y)/q_S(y)->1. For any r>1
choose distinct T with q_T<=r q_S coordinatewise. On n
iid reads, for any randomized output event,
P_T(event)<=r^n P_S(event). In particular for the event
that the estimator outputs T, consistency gives
\[
 P_S(error)\ge r^{-n} P_T(output=T).
\]
Taking limsup of minus log error divided by n yields at
most log r; let r decrease to 1. This proves zero exponential
rate and is the simple likelihood-ratio version of the
KL proof in fixed-L-confidence-free-impossibility-506.md.
The generic finite-iid no-geometric-error theorem is
kernel-checked in ConfidenceFreeObstruction.lean; the
genome detour construction above is an analytical proof.

## 5. A single confidence-free estimator for every truth

Choose the length cap H_n=L+floor(n^(2/5)), computable by
integer powers and binary search (or use a dyadic cap
within constant factors). Compute the entire observed
histogram hat q and its exact inverse clean estimate hat p.
Let E_obs={y:hat q(y)>0}. For every integer h in [L,H_n],
round h hat p(w) on all D=4^L coordinates. Reject negative
counts, incorrect total, disconnected/unbalanced spectra,
or spectra not primitive singleton. The exact noisy law
q_h of each retained spectrum must have support **equal**
to E_obs; otherwise discard it. Among the retained candidates
choose maximal entire-sample log likelihood to total score
accuracy <=1/n, with fixed ties. Output its unique spelling.
In the clean case use the earlier primitive-full-length
rotation shortcut before enumeration (needed at B=L).
For n=0 or empty list use bounded fallback.

This uses neither B, G nor delta. Runtime is O_{L,epsilon}(n+1)
word operations: H_n=O_L(n^(2/5)+1), each validation and law
computation is fixed dimensional, score approximation uses
O(log(n+2)) word operations per length, and only the selected
candidate is spelled. The same bit and numerical guards as
in fixed-L-unified-estimator-506.md apply.

### 5.1 Consistency at every fixed truth

For any fixed S of length G, eventually H_n>=G. The event
that all positive observed read types appear has failure
<=D exp(-n q_min), where q_min is the minimum positive
entry of q_S; there are no false observed types. The event
||hat p-p_S||_infty<1/(3G) has failure <=2D exp(-c_S n)
by Hoeffding on the fixed inverse channel. On these events
the rounded candidate at h=G is exactly S and is retained.
Thus candidate inclusion failure is exponentially small
at every fixed truth, independent of H_n.

Any distinct T of length h<=H_n has clean law at sup
distance >=c_S/H_n (for all sufficiently large n).
If supports differ, some coordinate differs by at least
min(1/G,1/h)>=1/H_n. On common support and h!=G, the
minimum positive values differ by |1/G-1/h|, which is
bounded below by a positive constant for fixed G and
integer h!=G (take h=G+1 for the closest larger length).
At equal lengths distinct spectra differ by at least 1/G.
Invertibility and Hellinger separation therefore give
H²(q_T,q_S)>=c_S'/H_n². If the estimator selects any such
candidate while truth is retained, the empirical-divergence
bound (A) of fixed-L-unified-estimator-506.md implies
\[
 P_S(error)\le C_S e^{-c_S n}+2D e^{-c'_S n/H_n^2}
\]
for large n, allowing the vanishing numerical score slack.
This tends to zero since H_n=o(sqrt n).
The clean shortcut, when all observed types are present,
is correct by the full-length rotation argument. Any wrong shortcut
is contained in the exact-support failure event already included in
the first term. Independently, its probability for G>L is bounded
by D exp(-n/G); for G=L and n>0 it is correct.

### 5.2 Exponential reliability at nonaccumulation truths

By definition, if S is not an accumulation truth, there is
a positive distance in Hellinger metric from q_S to all
distinct T with observed support contained in supp q_S.
Otherwise choose a sequence of such T with Hellinger
distance tending to zero; on this finite alphabet that is
equivalent to coordinatewise convergence, contrary to
nonaccumulation. No computable knowledge of the separation
constant is required by the estimator. On the exact
observed-support event, all retained candidates have
supp q_T=supp q_S, hence are in that separated class.
The same empirical-divergence bound gives exponential
error <=C_S exp(-c_S n), including candidate inclusion
failure. This proves 3 implies 1, and one estimator
achieves the allowable reliability at every truth.

### 5.3 Exact fixed-confidence minimax risk

For n/B^a->t>0 at fixed t (a=3 clean, a=4 noisy),
H_n>=B for all sufficiently large B because (2/5)a>1.
Uniformly in truths G<=B, every positive observed
probability is at least k_min/B, with k_min the smallest
positive entry of the fixed channel. Therefore the exact
observed-support event fails with probability <=D e^{-n k_min/B}.
The inverse-estimate event of accuracy <1/(3B) fails
with probability <=2D exp(-c n/B²), and ensures truth
rounding at h=G. Both are o(1).

Candidates with h>2B cannot affect the limiting risk.
On different clean supports, their clean law differs
by at least 1/H_n in sup norm; on equal supports the
minimum gap |1/G-1/h|>=1/(2B) is larger. Thus their
squared Hellinger separation is >=c/H_n². The empirical
divergence bound shows the probability that any such
candidate beats truth up to 2/n slack is <=2D
exp(-c n/H_n²), which is o(1). This is a deterministic
separation bound, not a union over H_n candidates.

The remaining wrong candidates have lengths <=2B, so
the previous exact lattice minimax upper argument
applies to their full-sample likelihoods without
conditioning on candidate selection. Its matching
lower bound applies to this estimator as well. The
fixed-confidence risk limit is thus exactly the one
from the earlier theorem. This proves the new
confidence-free algorithm retains leading-constant
optimality while improving pointwise reliability at
nonaccumulation truths.

### 5.4 Clean finite-sample guarantee

For epsilon=0, on the exact observed-support event,
retained candidates all have the same clean support
as the truth. If h>2B, the minimum square-root gap is
>= (1-1/sqrt2)/sqrt B, so squared Hellinger separation
is >=c/B, independent of H_n. Other distinct candidates
of lengths <=2B have H²>=c/B³ as in the unified note.
Thus the empirical divergence argument gives error
<=delta once n>=C_L B³ log(1/delta) for B>L.
The cap includes G and all support/rounding events
have the required probabilities at that sample count. A wrong shortcut
can occur only on support failure, already charged above; even charging
it separately by D exp(-n/G) preserves the bound after increasing C_L.
At B=L the shortcut is exact with one read.
This is confidence-free finite-sample competitiveness
for clean reads, not for positive noise.

## 6. Scope and proof status

The pointwise dichotomy uses the heavy-degree/count-one
structure, previously audited analytically but not completely
formalized. The generic statistical obstruction and the
one-exception graph criterion are separate formalization
targets. No claim is made that a positive exponential rate
here is the optimal exponent at isolated truths, nor that
an unknown-length confidence-aware estimator attains the
exact finite-B minimax risk at every n. The input-linear
claim is strictly fixed-L with constants exponential in L
allowed. The owner has dropped variable-L objectives.


## Verification update

The bounded detour census checked 7,025 nonbranching spectra and
28,827 edited detour spectra, including 296 independent BEST-count checks.
The exclusion-channel cases split into 4,441 isolated and 2,584 accumulating
truths. AssemblyP1/ConfidenceFreeObstruction.lean verifies the generic
iid domination obstruction; AssemblyP1/SingleExceptionalEdge.lean verifies
rotation uniqueness and free rotations under the one-exception hypotheses.
Both files passed direct Lean 4.34.0 checks and the targeted Lake build
of both modules (8,930 jobs), with only standard axioms. The full repository
build has not been verified in this round. The genome-level characterization and
minimax limit are still analytical proofs, not fully kernel-checked.

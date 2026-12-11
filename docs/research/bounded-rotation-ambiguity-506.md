# Bounded rotation ambiguity at exactly 5% noise (#506)

Status: **independently reviewed analytical partial result**, independently audited with
no concrete correctness flaw found; two minor non-fatal accounting
issues were raised and are corrected in this revision (audit record in
§7). Not a peer-reviewed publication. Issue #506 milestone 2, exactly
epsilon = 1/20 (5% symmetric substitutions), 2026-12-10. This note
consolidates the session-44
source packet `derivation.md` and `verify_bounded_ambiguity.py` from
`session44-packets/bounded-ambiguity-generator/`.

The near-full extension is
[partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md)
(a separate guarded candidate-list result; the full-length result here
is unchanged).

This is a partial full-length result, **not** the complete uniform 5%
theorem and **not** a uniform solved milestone. It covers only circular
words satisfying the bounded-ambiguity hypothesis (A) below, with Q fixed
once as an algorithm-design constant and never grown with L, n or t. There
is **no selector** for unknown lengths. There is **no Lean formalization**
and no policy change. The full-length component has an independent audit
record in §7; no peer-reviewed-publication status is claimed.

Provenance: the derivation was led by ChatGPT; that contribution is
acknowledged here and no email address is asserted or invented for it.
Consolidation, exact-constant rechecking, verifier integration and the
bounded test run for this publication are by SubQ Savant 1.4 Free (managed
AI agent identity, Subquadratic). The packet named no individual author
beyond that acknowledgement, and no author is inferred.

## 0. Exact constants and bounded evidence

The 5% symmetric substitution channel has per-coordinate law

    K(a,b) = 19/20  if a = b,
             1/60   otherwise.

Its inverse is M = K^{-1}, with

    M(x,y) = 59/56  if x = y,
             -1/56  otherwise.

For two independent noisy copies of the same clean coordinate the
true-alignment mean Hamming score is p0 = 29/300. For two different clean
letters the mean is p0 + lambda^2 with lambda = 14/15, since

    p0 + lambda^2 = 29/300 + 196/225 = 871/900.

The inverse-channel identity is checked exactly by the verifier's `exact
channel expectations` block, using `Fraction` arithmetic and full enumeration
of noisy vectors for small configurations. The Hamming constants follow
by exact arithmetic from K. The proof constants are

    R_Q = 2^(Q^2),
    C_Q = 8 Q^2 R_Q^2 * (Q + 10 + ceil(log2(128 Q^2 4^(Q^2)))),
    A_Q = 16 + ceil(log2(C_Q + 1)).

`C_Q` and `A_Q` are explicit sufficient constants depending only on Q and
the fixed channel, not truth-dependent inputs. The verifier's `union-bound
checks` block rechecks both Hoeffding union bounds below with exact integer
powers (no floating point) for Q = 1..6 and b = 1..23.

Bounded computational evidence, reproducible from the repository root
with `python3 docs/research/verify_506_bounded_ambiguity.py`:

    orbit reconstructions=9504; subgroup alignment cases=2040; exact channel expectations=584; union-bound checks=138

The blocks check, respectively: column-orbit reconstruction on all binary
words L = 2..10 and random quaternary words L = 2..30 for every divisor
q of L; subgroup generation and near-minimum sets under arbitrary bounded
score errors for L = 2..29; the exact invariant conditional expectation
with repeated orbit patterns; and the two union-bound inequalities. This is
finite bounded evidence only, not a risk proof and not a substitute for
independent review of the analytical argument.

## 1. Statement

Fix a positive integer Q as an algorithm-design constant, not a
truth-dependent input. There are constants C_Q,A_Q depending only on Q
and the fixed channel, and a deterministic algorithm receiving n full
length-L noisy reads, L>=2, and dyadic confidence delta=2^-t (t>=3).
It uses O_Q(nL+L) bounded-word operations on all explicit inputs.
Let b=ceil(log2 L) and a=ceil(sqrt(A_Q L b)). Suppose the true
length-L word S satisfies the following condition:

  there exists a subgroup H0 of Z_L of order <=Q such that
  for every s outside H0,
      Hamming(S, rot_s S) >= 5a.                      (A)

The algorithm knows neither H0 nor the truth, and need not know the
actual distances. If n >= (C_Q+1)L(t+b), it returns a rotation of S
with error <=delta. (This particular full-length component does not
even require primitivity; within the target benchmark primitivity
is already required.) If A is vacuous at some small L, the statement
is simply a partial subclass result. The constants are deliberately
large. When Q is fixed they do not depend on L,n,t. It makes no
minimax comparison restricted to the subclass.

The case Q=1 is a separated-rotation route. Q=2 admits a possibly
very close half-turn when L is even, provided other rotations are
well separated. Q bounded is essential to this proof. The sparse
two-defect family in #532 can have all L rotations close, and is
not addressed by a fixed Q as L grows.

## 2. Group budget and noisy alignment

A group contains one anchor read and m=C_Q b additional independent
reads, where C_Q is an integer specified below. Define the noisy
Hamming score of every cyclic rotation of an additional read against
the anchor; let u_j be a minimum-score rotation (fixed tie rule),
and retain the set N_j of all rotations of score <=minimum+2a.

Conditional on all latent starts, the mean score at true alignment
is p0 L, p0=29/300. For a rotation differing from the true one by s,
the mean is p0 L+lambda^2 D_s, where lambda=14/15 and
D_s=Hamming(S,rot_s S). For each fixed score the L comparisons
use disjoint coordinates of the anchor and the other read, hence
are independent conditional on starts. Hoeffding gives
P(|score-mean|>=a)<=2 exp(-2a^2/L).
The union bound for the mL scores is valid even with a shared anchor.

Choose A_Q=16+ceil(log2(C_Q+1)). Since a^2>=A_Q L b and
e>=2, the probability of any bad score is at most
2 C_Q b L 2^(-2 A_Q b) <=1/(64 L^3).
For instance b<=2^b, L<=2^b, C_Q<=2^(A_Q-16),
and substituting these gives a stronger bound for b>=1.
Call the complementary event E_align. The bound is uniform in the
latent starts, so also holds without conditioning.

On E_align the correct rotation is in N_j: its score is at most
p0L+a while every score is at least p0L-a. Also every member
of N_j has true-relative shift in H0. If outside H0, its score
is >p0L+4a-a = p0L+3a because lambda^2*5>4, while
the minimum+2a is at most p0L+3a. This is a strict exclusion.

Generate the subgroup H of Z_L by all differences v-u_j for
v in N_j, across all additional reads j. It can be computed as
H=d Z_L with d=gcd(L, all differences modulo L), using gcd(L,0)=L.
Let q=L/d. On E_align, H is contained in H0 (every difference
of shifts in the same true-relative H0 coset belongs to H0).
Furthermore the actual alignment rotation u_j differs from the
oracle correct rotation by an element of H because the latter
belongs to N_j. Thus q<=Q, and all aligned reads have correct
clean orientation up to H.

If the computed q>Q, return the arbitrary group fallback A^L.
All scores, the near-minimum sets, and gcd can be computed in
O(m L^2) word operations, even on invalid inputs: per read
compute L scores by direct enumeration, then scan the L scores.
Euclid costs O(log L) per gcd, dominated by O(L).
All comparisons use integer Hamming scores. No evaluation of
D_s or assumption of exact latent placement is required.

## 3. Invariant queries for an inferred subgroup

Now suppose q<=Q. Columns of the H action have indices
j=0,...,d-1, with positions j+kd for k=0,...,q-1.
For a tuple C of at most q distinct columns, a pattern p assigns
a DNA letter to each of its q |C| positions. Let M=K^{-1} for
the 5% substitution matrix: M(x,y)=59/56 if x=y, -1/56 otherwise.

For a noisy read Y aligned by the chosen u_j, define

  X_(H,C,p)(Y) = (1/q) sum_{h in H}
                    prod_{x in positions(C)} M(p_x,Y[x+h]).

This statistic is invariant under rotating Y by any element of H:
reindex the summation over h. In particular, on E_align its value
is EXACTLY the value on the oracle-aligned read (shifted by the
true latent start into the anchor's frame), even though actual
u_j and H are chosen from the data. We must not assume independence
after conditioning on successful alignment; instead establish a
uniform event for the hypothetical oracle-aligned reads first.

Conditional on all latent starts, the oracle-aligned additional
reads are independent noisy copies of the same anchor-frame clean
word W=rot_(anchor start) S. For fixed H,C,p, distinct positions
remain distinct after translation by h; inverse-channel unbiasedness
and independent substitutions give

  E X_(H,C,p) = c_(H,C,p)/q,

where c counts the number of h in H for which W[x+h]=p_x at
every specified position. Thus the exact expected value is the
relative orbit multiplicity of the pattern. Repeated h can yield
the same pattern, and stabilizers are allowed.

Use the empirical mean on the m additional reads, multiply by q,
and round to the nearest integer (fixed ties). For a fixed query,
|X| <= R_Q=2^(Q^2) since there are at most Q^2 factors of
magnitude <=59/56<2. Hoeffding implies

  P(|mean-c/q| >= 1/(2q)) <= 2 exp(-m/(8 Q^2 R_Q^2)).

The number of possible subgroups of order <=Q is at most Q
(one per divisor q); the number of ordered nonempty column
tuples of size <=Q is at most Q L^Q; the number of patterns
per query is at most 4^(Q^2). Union bound across all possible
queries is therefore valid even if H,C,p are selected adaptively
using the same reads. Set

  C_Q = 8 Q^2 R_Q^2 *
          (Q+10+ceil(log2(128 Q^2 4^(Q^2)))).

This integer is only an explicit sufficient constant. With
m=C_Q b, e>=2, L<=2^b, the probability of any rounded
oracle query failing is <=1/(64 L^3); call the complementary
event E_mom. Indeed the union bound is at most
2 Q^2 4^(Q^2) 2^(Q b - m/(8Q^2 R_Q^2)).
The estimates are uniform conditional on starts, hence unconditional.
On E_align and E_mom, every actual queried statistic equals
its oracle version and rounds to the correct integer orbit count.
The joint probability is bounded by union, not by conditioning one
event on the other or by assuming independence of adaptive queries.

One query costs O_Q(m) word operations, directly reading q|C|
coordinates per term over q terms. The algorithm can enumerate
all possible patterns for a given tuple C in O_Q(m) total work,
with a constant depending on Q. Denominators of X divide
q 56^(q |C|); the empirical mean has an additional factor m.
All exact numerators/denominators fit O_Q(log(nL+2)) bits,
including signs. This is constant-size arithmetic for fixed Q,
not an arbitrary-degree moment oracle or unbounded real arithmetic.

## 4. Reconstructing the word from column orbit queries

Process the d columns in a fixed order. Maintain a tuple A of anchor
columns, a chosen concrete pattern a_A on A, and their stabilizer
K<=H (the elements rotating every anchor column into itself).
Initially A is empty, a_A empty, K=H. Keep assigned patterns on all
processed columns. The invariant on the good event is:

  (i) some common h_* in H maps W to the stored patterns on all
      processed columns;
  (ii) every stored processed column is fixed by K;
  (iii) the pattern a_A agrees with the stored anchor columns,
        and K is its exact stabilizer.

For a new column j, query all orbit counts for the tuple (A,j).
Choose lexicographically the first pattern p=(a_A,p_j) with positive
rounded count. If none exists, fall back. On the good event, one
exists by (i). Positive count means p is the restriction of
rot_h W for some h in H. Because it agrees with a_A, h differs
from h_* by an element of K (the shifts stabilizing a_A).
By (ii), all previous assignments remain unchanged when changing
the representative from h_* to h. Assign p_j to column j.

If p_j is fixed by K, leave A and K unchanged. Otherwise append j
to A, extend a_A, and set K to its stabilizer, i.e. the proper
subgroup of the old K also fixing p_j. This makes (ii) true for
the new column and preserves it for old columns. Thus all three
invariants persist. The group H is cyclic, but the stabilizer
argument only uses its finite action on columns.

Each append strictly decreases the stabilizer size, so at most
q-1 columns are appended (indeed floor(log2 q) suffices).
All query tuples (A,j) have size <=q; the group cardinality and
pattern operations are bounded by Q. This holds mechanically even
on invalid answers: if needed fall back when the append/tuple
cap would be exceeded, and require chosen p to agree with stored
A. We do not enumerate all possible sets of q columns, only one
tuple per processed column. A query table costs O_Q(m), so the
full reconstruction costs O_Q(m d) <=O_Q(m L) beyond alignment.
After d columns, (i) implies the assigned length-L word is an H
rotation of W, hence a rotation of S. This does not require
recovering a particular latent shift of any read or choosing an
orientation within a nontrivial final stabilizer.

Canonicalize by the lexicographically least cyclic rotation
(direct O(L^2) is sufficient). This is deterministic and independent
of the chosen representative. Group failure probability is at
most 2/(64 L^3) <= 1/(16 L^2). If a fallback occurs under a bad
event, the group output is still a length-L word.

## 5. Confidence amplification and actual work guard

Use g=ceil(t/b) disjoint groups of m+1 reads. Before accessing
them, test (m+1)g L<=n; otherwise return A^L. This follows
from n>=(C_Q+1)L(t+b), since m+1<= (C_Q+1)b.
The extra factor L in this guard is deliberate: it pays for the
quadratic per-group alignment work O((m+1)L^2), so that
g(m+1)L^2 <= nL. The purely statistical read-count requirement
would only be (m+1)g<=n; the sample premise is correspondingly
stronger than necessary, which weakens the theorem but does not
invalidate it.
The group computation is deterministic given its reads and groups
are independent. By the same strict-majority argument as #533,
P(at least half the groups wrong) <= 2^g (1/(16L^2))^(g/2)
<= (1/(2L))^g <= 2^(-bg) <=delta.
Apply Boyer-Moore cancellation to the canonical group words,
using O(g) length-L word comparisons, i.e. O(gL) word operations,
and storing one candidate plus counter. The guard gives gL<=n, so
this fits the O_Q(nL) bound.
No majority verification is necessary for correctness on the good event.

On any explicit input, guard ensures total O_Q(g(m+1)L^2)
<= O_Q(nL). Output and headers add O(L); n=0 handled by fallback.
Compute b, a via bounded integer arithmetic (integer square root
or binary search in O(log(nL+2)) steps), group size, input indices
and products with saturating guard arithmetic. Fixed constants may
be encoded using O_Q(1) words; choose a sufficiently large fixed
multiple of log(nL+L+2) word width to hold all q<=Q statistic
products, denominators, counters and indices. If t is canonical
binary tape, saturate at n as in the clean confidence convention;
for t>n guard fails. No FFT or unbounded precision operation
is charged as one word operation. Computing a may be capped at
L+1 for score thresholds without changing any actual comparisons
or valid separated cases; alternatively its squared argument fits
the enlarged word width when the guard passes.
Non-dyadic delta may use ceil(log2(1/delta)).

## 6. Limitations, next obligation

This extends the full-length subclass to bounded-size rotation
ambiguity, including many almost repeated fixed-number-of-copy
words. It does NOT assert that close rotations always generate
a bounded subgroup. The two-defect family in #532 has a large
ambiguity group and remains a hard case. The constants grow rapidly
with Q (query pattern count and variance), so allowing Q to grow
with L is not justified. The algorithm can identify H adaptively,
but only the bounded-order condition above guarantees success.
It has no unknown-length selector. The independent audit record for the
full-length component is in §7; session-45 audit of both components
is in §8.

Bounded arithmetic/reconstruction checks are attached as
`docs/research/verify_506_bounded_ambiguity.py`; their recorded output
is in §0. They are finite evidence only. The audit in §7 is not a Lean
formalization and does not replace a full proof; no uniform 5%
milestone is claimed.

## 7. Audit record

Independent audit of the full-length component: **SubQ Savant 1.4
Free** (provider `opencode-go`), an AI agent running in OpenCode. The
audit report is `session44-packets/bounded-ambiguity-audit/report.md`
(outside this repository). Verdict: **no concrete correctness flaw** in
the derivation under its stated assumptions, with two minor non-fatal
accounting issues, both addressed in this revision (§5). The audit
checked the near-min-set inference, shared-anchor concentration, the
uniform oracle-query event, inverse-query invariance, stabilizer-based
reconstruction, confidence amplification and the O_Q(nL+L) work
accounting, supplementing the verifier with independent exact checks:
222 feasible alignment configurations / 55,308 score vectors; the union
arithmetic at every L=2..4000 for Q=1..6; 8,868 query cases /
2,475,552 noisy vectors; 52,330 reconstruction cases; 16,986 confidence
cases; and 119,970 work-accounting cases.

Audited source packet files (SHA-256): `derivation.md`
`ae66593f4048cd1e930f5edcad096024f83bc6fd09ff996c0a69c91ecf4e3459`
and `verify_bounded_ambiguity.py`
`e9c1197a0a85e1b8c217f47f4e05011f58456f61e404776acc9717f28d1c9efb`.
The verifier published here is byte-identical to the audited verifier
(same SHA-256). This audit covers only the full-length component; the
near-full companion
[partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md)
is not covered by this earlier verdict; see the session-45 audit in §8. The audit
is mathematical/arithmetic only: no Lean formalization, no uniform 5%
solution, no unknown-length selector and no minimax claim.

## 8. Session-45 independent audit

Auditor SubQ Savant 1.4 Free (managed agent
`a0VwZj49OwaQNb0RKVFqYN-drifted`) reviewed exact PR #536 head
`ec6682b3351bfaed7465c49c1d2bb2ec3151d42e` on 2026-12-11.
Verdict: no concrete correctness flaw under the stated hypotheses;
both full-length and near-full analytical partial results approved.
Reproduced both shipped verifiers and research documentation checks.
Independent exact checks included 127,126 coverage, 36,224 overlap,
7,304 full and 4,088 partial reconstruction, 979,902 amplification,
and 371,814 guard cases. These are finite evidence, not Lean proofs.
The earlier audit's two accounting issues were fixed; a third item
concerned verifier coverage, supplemented by independent checks.
The session-45 audit identified only documentation clarifications,
including Hamming constant evidence attribution and scope wording.
The full report and independent script are preserved in the session-45
workspace. No uniform noisy theorem or selector is claimed.

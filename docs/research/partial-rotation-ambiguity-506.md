# Near-full rotation ambiguity at exactly 5% noise (#506)

Status: **independently reviewed analytical partial result**
(session-45 audit; see §7). Issue #506 milestone 2, exactly epsilon = 1/20 (5%
symmetric substitutions), 2026-12-10. This note consolidates the session-44
source packet `derivation.md` and `verify_partial_ambiguity.py` from
`session44-packets/partial-bounded-ambiguity/`.

This is the near-full companion to
[bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md),
which remains the full-length (B = L) component. The two results are
separate: the full-length path can be included at its smaller sample
threshold, while this note treats L <= h < 6L/5.

This is a partial near-full result, **not** the complete uniform 5%
theorem and **not** a uniform solved milestone. It covers only circular
words satisfying the bounded-ambiguity hypothesis (A) below, with
1 <= Q <= 31 fixed once as an algorithm-design constant and never grown
with L, n or t. The length-blind path outputs a **guarded candidate list**,
one candidate per proposed h; there is **no selector** and no guarantee
that the true length's entry can be identified. There is **no general
minimax claim** over this subclass and **no Lean formalization**. No policy
change is made. Independent review found no concrete correctness flaw under the stated assumptions.

Provenance: the source packet named no individual author, and no author is
inferred here. Consolidation, exact-constant rechecking, verifier
integration and the bounded test run for this publication are by SubQ
Savant 1.4 Free (managed AI agent identity, Subquadratic).

## 0. Exact constants and bounded evidence

The 5% symmetric substitution channel has per-coordinate law

    K(a,b) = 19/20  if a = b,
             1/60   otherwise.

Its inverse is M = K^{-1}, with

    M(x,y) = 59/56  if x = y,
             -1/56  otherwise.

For two independent noisy copies of the same clean coordinate the
true-alignment mean Hamming score is p0 = 29/300. For two different clean
letters the mean is p0 + lambda^2 with lambda = 14/15.

For an algorithm-design bound Q, put

    r_Q = floor(log2 Q) + 1,
    R_Q = 6 * 2^r_Q,
    C_Q = 8 Q^2 R_Q^2 *
            (r_Q + 10 + ceil(log2(128 Q r_Q 4^r_Q))),
    A_Q = 32 + ceil(log2(C_Q + 1)).

These are explicit sufficient constants depending only on Q and the fixed
channel. For Q <= 31, r_Q <= 5, so every query has at most five distinct
coordinates. The verifier's `union constants` block rechecks both
Hoeffding union bounds below with exact integer powers (no floating
point) for Q = 1..31 and b = 1..29, using the slightly stronger floor
exponent 4 A_Q b / 3.

Bounded computational evidence, reproducible from the repository root
with `python3 docs/research/verify_506_partial_ambiguity.py`:

    greedy orbit recovery=4688; coverage checks=37180; exact masked expectation/invariance=370; union constants=899

The blocks check, respectively: greedy anchor reconstruction on all
binary words h = 2..9 and random quaternary words h = 2..40 for every
divisor q <= 31 of h; coverage counts for h = 2..64 throughout
5h < 6L, comparing direct covering-start enumeration with the interval
union algorithm for r <= 5, the bound |covering| >= h - r(h-L) and
6|covering| > h, and translation invariance; the exact masked
inverse-channel expectation and H-invariance of the query statistic on
small configurations; and the two union-bound inequalities. This is
finite bounded evidence only, not a risk proof and not a substitute for
independent review of the analytical argument.

## 1. Statement and scope

Fix Q with 1 <= Q <= 31 as an algorithm-design constant. Let h >= L >= 2
and 5h < 6L; write k = h-L and b_h = ceil(log2 h). For the true proposed
length h, assume there is a subgroup H0 of Z_h of order at most Q such
that for all s not in H0,

    D_s(S) = Hamming(S, rot_s S) >= 2k + 5 a_h,
    a_h = ceil(sqrt(A_Q h b_h)).                       (A)

The algorithm below does not know H0, S or D_s. It is defined on all
inputs and all proposed lengths in the band. With one proposed h, its
worst-case guarded work is O_Q(nL + L). If the proposed h is the true
genome length, (A) holds and n >= C'_Q h (t + b_h) with C'_Q = C_Q + 1,
then it returns a rotation of S with failure at most 2^-t, for t >= 3.
The sufficient threshold may use the proposed h, which is an algorithm
parameter, not true hidden data.

It also gives a length-blind scan over all h in the band, outputting one
candidate per h. Under the explicit global guard
n >= C''_Q L^2 (t + 2 ceil(log2 L)) with C''_Q = 4(C_Q + 1), the scan
has the same O_Q(nL + L) worst-case work. This guard is affordable at a
sufficiently large constant multiple of the cited adjacent-length
sample lower bound Omega(L^3 t) for B > L (archived
variance-guided-peeling-506.md; not re-proved here). The claim is **candidate
inclusion only**: it does not select the correct genome from the list,
and it makes no minimax claim over this subclass. The full-length path in
the companion note can be included separately at its smaller sample
threshold.

The bound Q <= 31 ensures at most five distinct coordinates per query,
hence a uniform positive coverage probability throughout the strict
near-full band. For h = L the same construction works for every fixed Q
(no coverage loss). Large ambiguity groups, including the two-defect
family, remain outside the guarantee.

## 2. Alignment up to an inferred subgroup

Use one anchor read and m = C_Q b_h additional reads per group. Place the
anchor on coordinates 0..L-1. For each additional read, try every
placement j in Z_h in the anchor's frame and compare mismatch fractions
on the overlapping observed coordinates. Every overlap size V satisfies
h - 2k <= V <= h, so V > 2h/3. Choose the least minimizer u_j and retain
N_j, the placements whose fraction is at most minimum + 2a_h/h.

Conditional on the anchor and additional read's latent starts, the mean
mismatch fraction at correct alignment is p0 = 29/300. The mean
mismatch fraction at relative
shift s is at least p0 + lambda^2 max(D_s - 2k, 0)/h, with lambda = 14/15.
At any fixed placement, distinct positions of the two reads are compared,
and their noise is independent under this conditioning. For every score,

    P(|fraction - mean| >= a_h/h)
      <= 2 exp(-2 V a_h^2 / h^2)
      <= 2 exp(-4 A_Q b_h / 3).

The union over m h scores does not require their independence. With
A_Q = 32 + ceil(log2(C_Q + 1)), e >= 2 and b_h >= 1, the probability of
any bad score is at most 1/(64 h^3). Call the good event E_align. The
bound holds unconditionally.

On E_align the true relative placement is in N_j, because its fraction
is at most p0 + a_h/h and every fraction is at least p0 - a_h/h. A
placement with true-relative difference outside H0 has mean at least
p0 + 5 lambda^2 a_h/h > p0 + 4 a_h/h by (A). Its empirical score is
greater than p0 + 3a_h/h, while minimum + 2a_h/h <= p0 + 3a_h/h. Thus N_j
lies in the coset of the true placement modulo H0.

Let H be generated by differences v - u_j of all v in N_j over all j;
compute d = gcd(h, all differences modulo h) and q = h/d. Then on
E_align, H <= H0, q <= Q, and each selected placement differs from the
oracle true placement by an element of H. If q > Q, use the arbitrary
group fallback A^h. All scores and the gcd cost O(m h^2) operations.
Scores and near-minimum inequalities compare integer counts by cross
multiplication; every overlap is positive on all inputs.

## 3. Invariant coordinate-pattern counts with partial coverage

Let H = d Z_h be any subgroup of order q <= Q, W the true word in the
anchor's frame. Let P be a tuple of r distinct coordinates x_1,...,x_r
and c = (c_1,...,c_r) a DNA pattern. Write

    N_(H,P,c) = #{u in H: W[x_i + u] = c_i for all i}.

Only r <= r_Q = floor(log2 Q) + 1 are queried; for Q <= 31, r_Q <= 5.
Define p_P as the fraction of uniformly random read starts whose length-L
observed interval contains every x_i. This is independent of a common
translation of P. Each x_i forbids exactly k starts, so

    p_P >= (h - rk)/h > 1/6

throughout 5h < 6L (k < h/6, r <= 5). It is a rational with denominator h,
computable by a union of at most 2r ordinary intervals: for position x,
the starts a with (x-a) mod h outside [0,L-1] form the cyclic interval
[x-(h-1), x-L] modulo h. Split wraparound intervals, sort and scan their
union (constant work for fixed Q).

For a placed partial noisy read, let B be its observed position set and
Y: B -> DNA its values. Use the exact statistic

    X_(H,P,c)(B,Y)
      = 1/(q p_P) sum_{u in H} 1_{P+u subset B}
                            prod_i M(c_i, Y[x_i + u]).

A term with incomplete coverage is zero and does not access missing
values. Rotating both B and Y by any element of H reindexes the sum, so X
is exactly invariant.

Consider hypothetical oracle-correct placements in the anchor frame.
Conditional on the anchor start alone, their starts are iid uniform in
Z_h and substitution noises independent. For fixed u, coverage
probability is p_P; conditional on a covering start, noise independence
gives expected product 1_{W[x_i+u] = c_i for all i}. Hence

    E X_(H,P,c) = N_(H,P,c)/q.

On E_align the actual placed reads are H-rotations of these oracle
placements, with their masks shifted along with letters, so the actual
statistic equals the oracle one exactly. The concentration estimate is
**not** conditioned on E_align or on the inferred H; a uniform event for
all oracle queries is used instead.

For r <= r_Q, |X| <= R_Q = 6 * 2^r_Q using p_P > 1/6. For full-length
h = L, p_P = 1 and the same R_Q is valid for arbitrary fixed Q without
the degree bound. Use m iid oracle reads, average, and round q times the
average. Hoeffding gives

    P(rounding error) <= 2 exp(-m/(8 Q^2 R_Q^2)).

There are at most Q possible H, at most r_Q h^r_Q ordered coordinate
tuples, and at most 4^r_Q patterns per tuple. With m = C_Q b_h, a union
bound gives at most 1/(64 h^3) failure for all fixed queries at once,
uniformly conditional on the anchor start, hence unconditionally. This
includes all adaptive queries and the data-dependent inferred subgroup.
Call this uniform event E_mom. On E_align intersect E_mom, all actual
queries give exact integer orbit counts.

Each query costs O_Q(m) operations: compute p_P once, inspect at most
q r_Q coordinates per read via explicit indices, and sum exact rational
products. A common denominator for a query is q p_num 56^r where
p_num = h p_P; multiply numerators by h, sum over m reads, and round after
multiplying by q. These are O_Q(log(nL+2))-bit bounded integers. No
real-valued operation or general-degree channel inverse is assumed.
Wrong proposed lengths do not require a valid oracle interpretation; the
query and arithmetic remain bounded.

## 4. Greedy anchor constraints: log2 q positions suffice

Maintain a tuple A of distinct anchor positions and assigned letters a_A.
On the good event they define a nonempty subset T of H of rotations
consistent with those constraints. Initially A is empty, T = H and the
current count is c = q. Process each coordinate x of the h-word in
increasing order, maintaining a stored letter for every processed
coordinate. All rotations in T agree with every stored letter (the
invariant, initially vacuous).

At coordinate x, for each DNA letter z query the count N_(H,(A,x),(a_A,z)).
The four counts partition c on the good event. Choose a letter with the
smallest strictly positive count (fixed tie rule). Store that letter. If
its count equals c, all rotations in T have this letter, so keep A, T, c
unchanged. Otherwise append x and the chosen letter to A, a_A and replace
c by the chosen count. The new T is the corresponding nonempty subset of
the old one. If the old set splits into two or more nonempty buckets, the
smallest has size at most c/2. All previous assigned letters remain
consistent with every remaining rotation, by the invariant.

Thus at most floor(log2 q) anchors are appended. No explicit enumeration
of rotations or candidate subsets is needed for the reconstruction: only
their counts are used. Every query has degree at most
floor(log2 q) + 1 <= r_Q, and x has not been processed before, so it is
distinct from all anchors. When all positions are processed, some
remaining u in T has rot_u W equal to the entire stored word. This is
exact reconstruction up to rotation. Primitivity is not needed for this
argument; indistinguishable rotations may remain in T without ambiguity
about the word.

On inconsistent oracle replies (bad event or wrong h), test that all
rounded counts are integers in [0,q], sum to c, and at least one is
positive; otherwise fall back. Cap the anchor size by floor(log2 q), and
fall back if an update would exceed it. Thus reconstruction costs O_Q(mh)
on every input, performing four bounded-degree queries per position,
never enumerating all possible anchor tuples.

Canonicalize the stored word by direct least rotation in O(h^2). Total
group work is O_Q((m+1) h^2). Group failure is at most
2/(64 h^3) <= 1/(16 h^2). This construction uses logarithmically many
constraints, even for arbitrary fixed Q at h = L.

## 5. Amplification and length-blind work guards

With one proposed length, use g_h = ceil(t/b_h) disjoint groups and
Boyer-Moore cancellation on canonical group outputs. Independent groups
and the preceding bound yield failure at most
2^g_h (1/(16 h^2))^(g_h/2) <= 2^(-b_h g_h) <= 2^-t. Before accessing
reads, test (m+1) g_h h <= n; otherwise fall back. This follows from
n >= (C_Q + 1) h (t + b_h). Since h < 2L, total work is
O_Q((m+1) g_h h^2) <= O_Q(nh) = O_Q(nL).

For a length-blind candidate scan over all h with L <= h and 5h < 6L,
let b = ceil(log2 L). Since b_h <= 2b and the band has at most L lengths,
the sum of group work units satisfies

    sum_h (m_h + 1) g_h h^2 <= 4(C_Q + 1) L^3 (t + 2b).

Use the global guard n >= 4(C_Q + 1) L^2 (t + 2b). It guarantees the work
budget nL and enough reads for every proposed h. Prefixes may be reused
across different h; only the true h's internally disjoint groups need
independence. The candidate inclusion guarantee is that the entry at the
true h is correct with probability at least 1-2^(-t); there is no
correctness promise for entries at wrong lengths and no simultaneous
claim about distinct truths on the same sample. Explicit candidate output O(L^2) is covered by the guard.
If the guard fails, skip the scan and run the separately guarded
full-length component or a bounded fallback. The threshold is affordable
relative to the cited adjacent-length minimax lower bound
Omega(L^3 t) for B > L, since t + 2b <= 2Lt for t >= 3. This does **not**
assert that the lower bound is the true minimax order. At B = L use the
single-proposed-length path.

Saturate header products at n+1; compute gcd, powers, a_h, integer
comparisons and rounding in bounded words. For fixed Q all constants fit
a fixed additive word-width allowance; logarithmic preprocessing and
fallback are O(nL + L). Confidence is the canonical saturating binary
exponent t convention; non-dyadic delta can take ceil(log2(1/delta)).
No dependence on unknown G or B appears in the guards.

## 6. Limitations and relation to the milestone

This is an exact candidate generator for the bounded-ambiguity,
well-separated-outside-a-small-subgroup subclass, now also for near-full
reads. The full-length theorem extends to any fixed Q; the near-full
result takes Q <= 31 for uniform coverage of at most five coordinates.
The true subgroup is not input, but the algorithm-design bound Q is fixed.
The algorithm does not require the anchor column patterns of the
full-length construction or exact read latent placements.

It says nothing about unbounded ambiguity, provides no general selector,
and makes no uniform minimax claim. It does not require primitivity, and
it does not address the two-defect family with a large ambiguity group.
No Lean formalization is included or claimed. The independent audit
in §7 approves this partial analytical result; the bounded checks
attached here are finite evidence only.

The verifier is
[verify_506_partial_ambiguity.py](verify_506_partial_ambiguity.py); its
recorded output is in §0. The full-length companion is
[bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md).

## 7. Independent audit (session 45)

Auditor SubQ Savant 1.4 Free (managed agent
`a0VwZj49OwaQNb0RKVFqYN-drifted`) independently reviewed the exact
PR #536 head `ec6682b3351bfaed7465c49c1d2bb2ec3151d42e` on
2026-12-11. Verdict: no concrete correctness flaw under the stated
assumptions; both components approved as analytical partial results.
Both shipped verifiers and documentation integrity checks passed.
The independent arithmetic and combinatorial checks are summarized
in the full-length companion §8. The documentation-only findings
(mismatch terminology, lower-bound provenance, and true-length
candidate inclusion probability) are clarified in this revision.
No selector, uniform minimax theorem, or Lean result is claimed.

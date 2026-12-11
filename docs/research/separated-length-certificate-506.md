# Separated near-full length certificate at exactly 5% noise (#506)

Status: **independently audited analytical partial result** (session-45
audit of PR #538: no mathematical or accounting defect found; approved as a
draft partial result, not a peer-reviewed publication). Issue #506 milestone 2,
exactly epsilon = 1/20 (5% symmetric substitutions), 2026-12-10. This note
consolidates the session-44 source packet `derivation.md` and
`verify_separated_length.py` from
`session44-packets/separated-length-certificate/`.

The result extends the separated candidate generator in
[separated-alignment-506.md](separated-alignment-506.md) (independently
reviewed, PR #533) from a near-full candidate list to a length-blind
**single-output** estimator on the explicit separated subclass (A). It is
**not** a general solution of the 5% target, **not** a uniform solved
milestone, and **no Lean theorem or formalization** is included or
claimed. There is no selector outside (A), no minimax-competitiveness
claim over the whole benchmark, and no conditional minimax claim within
the separated subclass. The audit reconciliation is recorded in
[audit-reconciliation-538-20261211.md](audit-reconciliation-538-20261211.md).

Provenance: the derivation was led by ChatGPT; that contribution is
acknowledged here and no email address is asserted or invented for it.
Consolidation, exact-constant rechecking, verifier integration and the
bounded test run for this publication are by SubQ Savant 1.4 Free (managed
AI agent identity, Subquadratic). The packet named no individual author
beyond that acknowledgement, and no author is inferred.

Scope, stated once and repeated in §5: this is only a single-output
reconstruction guarantee for a **separated subclass** of circular words in
the near-full band. It does not cover all primitive words, close rotations,
or the full benchmark; it proves no general 5% theorem and no Lean result.

## 0. Exact constants and bounded evidence

The 5% symmetric substitution channel has per-coordinate law

    K(a,b) = 19/20  if a = b,
             1/60   otherwise,

and inverse M with M(x,y) = 59/56 on the diagonal and -1/56 off it. For two
independent noisy copies of the same clean coordinate the true-alignment
mean Hamming score is p0 = 29/300. With lambda = 14/15, since
K(a,b) = 1/60 + lambda * 1_{a=b},

    p0 = epsilon (1 + lambda),   epsilon = 1/20,
    5 lambda^2 - lambda = 154/45 > 3,
    p0 + lambda^2 = 871/900.

For L >= 2 put b = ceil(log2 L), and for L <= h < 2L put k = h-L,
b_h = ceil(log2 h), a = ceil(sqrt(16 L b)), a_h = ceil(sqrt(16 h b_h)).
The certificate uses the group size

    m = 2^18 L^3,    g = t+2,    eta = 2^(-32 b).

The sufficient subclass premise is

    D(S) = min_{1<=s<h} Hamming(S, rot_s S) >= 2k + 5 a_h.       (A)

It implies the two separated-alignment premises used in #533: when h=L,
D^2 >= 25 a^2 >= 64 L b; when h>L, (D-2k)^2 >= 25 a_h^2 >= 96 h b_h.
Premise (A) is a sufficient subclass assumption, not an algorithm input or
a checked parameter.

The verifier checks, with exact rational arithmetic, the channel moments
above and the following bounded arithmetic for every L = 2..99, every
h in the band L <= h < 2L with 5h < 6L, and t in {3,4,16,63,1024}:

- b = ceil(log2 L), b_h = ceil(log2 h), b_h <= 2b, h < 2L, a_h >= a;
- 4L eta <= 1/64, eta <= 1/(16h^2), and 1/h - eta > 0;
- 512h^3/m <= 1/64 (Chebyshev frequency bound);
- reciprocal rounding in the 1/(8h^2) neighbourhood returns h exactly;
- the window sandwich Hamming(W,V)-k <= Hamming(W[:L],V[:L]) <= Hamming(W,V);
- the second-block guard (m+1)g >= 97h(t+2+b_h), and the stronger
  (m+1)g >= 97(2L)(t+2+2b) covering every valid selected h_hat < 2L;
- the Boyer-Moore failure bound 2^g (1/16)^(g/2) <= 2^(-g) = delta/4.

Bounded computational evidence, reproducible from the repository root with
`python3 docs/research/verify_506_separated_length.py`:

    channel moments=16; premise implications=1029; window inequalities=222327; reciprocal cases=3087; guard cases=5145; budget cases=5145; majority bounds=5145; conditional means=4096

The `conditional means` block enumerates all noisy vector pairs for
length-three words and checks the exact identity
E[Hamming(R,Y) | W] = 3 epsilon + lambda Hamming(R,W). These are finite
bounded checks only, not a risk proof and not a substitute for independent
review of the analytical argument.

## 1. Statement

Let the true oriented circular word S have unknown length h, common read
length L >= 2, and L <= h with 5h < 6L. Suppose the true word satisfies
(A). There is one deterministic length-blind estimator receiving n, L, t
(t >= 3, delta = 2^-t), using O(nL+L) bounded-word operations on every
input and outputting one circular word. It knows neither h nor any upper
bound B. On (A) its failure is at most delta under either of the following
sufficient budgets:

- B = L (h = L): n >= C_1 L(t+b).
- B > L and h in the band above: n >= C_2 L^3 t.

The constants are absolute at exactly 5% and deliberately generous. The
second sample budget is paid by the cited adjacent-length lower bound
N*(B,L,1/20,delta) >= c B^4/L * t for B > L (from
[separated-alignment-506.md](separated-alignment-506.md), ultimately the
archived analytical proof candidate `variance-guided-peeling-506.md`; not
re-proved here). The first is paid by the full-read two-defect lower bound
cited through the reviewed #532 sparse-offset note (fixed all-coordinate
masks, hence unrestricted full-read observations) for L >= 9; its archived
source note `full-length-noisy-sharp-506.md` is an analytical proof
candidate, not re-proved here. Finitely many smaller L can be absorbed into
constants using the binary-testing confidence bound, or the separation class
there is vacuous.
Thus this gives benchmark-scale sufficient samples on the stated separated
truths. It is **not** a competitiveness theorem over the entire benchmark;
close rotations are not covered. No conditional claim about the minimax
sample order within the separated subclass is made.

## 2. A length certificate from one unaligned noisy anchor

Use one anchor read R with latent start a0, plus m independent reads.
Compare every additional read Y to R at the SAME linear coordinates,
without any alignment or proposed genome length. Define a success when

    Hamming(R,Y) <= p0 L + 2a,
    p0 = 29/300.

This compares an integer score to a fixed rational threshold and costs
O(L) per read. We analyze success probability conditional on the noisy
anchor. Let W_s be the clean length-L window at start s. Conditional on
a0, for each s the expected anchor distance to W_s is

    E Hamming(R,W_s) = epsilon L + lambda Hamming(W_a0,W_s),
    epsilon = 1/20, lambda = 14/15,

because K_b(y) = 1/60 + lambda * 1_{b=y}. Each distance is a sum of
independent Bernoulli mismatch indicators. Hoeffding and a union over all
h possible starts give the good-anchor event

    |Hamming(R,W_s) - (epsilon L + lambda d_s)| < a  for every s,

with failure at most 2h exp(-2a^2/L) <= 4L 2^(-32b) <= 1/64 since h < 2L
and L <= 2^b. Here d_s = Hamming(W_a0,W_s). Strict and weak endpoints can
be handled by excluding deviations >= a.

For any fixed good anchor and latent start s of Y, the conditional mean
comparison score is

    E[Hamming(R,Y) | R,s] = epsilon L + lambda Hamming(R,W_s).

The independent noise in Y supplies a fresh Hoeffding bound. Since
epsilon(1+lambda) = p0, the mean lies within lambda a of p0 L + lambda^2
d_s. For s = a0, d_s = 0, hence the mean is at most p0 L + a. For s != a0,
deleting the h-L = k unseen positions from the full rotation comparison
gives d_s >= D(S)-k >= 5a by (A) and a_h >= a. Therefore the mean is at
least p0 L + (5 lambda^2 - lambda) a > p0 L + 3a (the exact coefficient is
154/45 > 3). Thus the success test has conditional error at most

    eta = exp(-2a^2/L) <= 2^(-32b)

both when s = a0 (false negative) and s != a0 (false positive). No claim
of independence of different anchor comparisons is made
unconditionally: we condition on the actual good anchor.

Let p be the success probability of one fresh read conditional on R,a0.
Uniform latent starts give

    (1-eta)/h <= p <= 1/h + eta,
    |p - 1/h| <= eta <= 1/(16 h^2),
    p <= 2/h.

The last bounds follow from h < 2L and b >= 1, so
16h^2 eta <= 64 L^2 2^(-32b) <= 64 2^(-30b) < 1. Thus the test estimates
the clean count-one start mass without knowing h or enumerating any shifts
in the extra reads.

## 3. Reciprocal rounding with independent groups

Take m = 2^18 L^3 additional reads per group, and compute their success
frequency z. Conditional on a good anchor, these are iid Bernoulli
variables of mean p, with Var(z) <= 2/(hm). Chebyshev gives

    P(|z-p| >= 1/(16h^2) | R,a0) <= 512 h^3/m
      <= 4096/2^18 = 1/64,

using h < 2L. This group size depends only on observed L. Together with
the good-anchor probability, with probability at least 1 - 1/32 we have
|z - 1/h| <= 1/(8h^2). On that event z > 0 and

    |1/z - h| <= (1/8)/(1 - 1/(8h)) < 1/2.

So rounding 1/z to nearest integer returns h exactly. If z = 0 or the
rounded length is outside [L, 6L/5), output the group fallback L. Exact
arithmetic: if M is the integer success count, z = M/m and rounding 1/z is
rounding m/M. Check the range using integer inequalities 5h < 6L.

Repeat g = t+2 such groups with disjoint reads (fresh anchor each). Groups
are independent. Use Boyer-Moore cancellation on their integer length
estimates. Since each fails with probability at most 1/32 <= 1/16, the
probability of no strict true majority is at most

    2^g (1/16)^(g/2) = 2^(-g) <= delta/4.

Boyer-Moore returns h on the strict majority event, with O(g) word work and
no need to verify a majority on bad events. The algorithm only uses L, t,
m, g and actual reads. The anchor-good event was used in the proof, not
tested or supplied.

## 4. Joint estimator with guarded branching

Split the input into n1 = floor(n/2) training reads and n2 = n-n1
remaining reads. Compute the length-certification guard

    (m+1)g <= n1.                                        (G)

If (G) fails, use the guarded full-length separated estimator from #533 on
all n reads at confidence exponent t+2. This is correct on h=L with (A)
when n >= 32 L(t+2+b), and remains bounded on other inputs.

If (G) passes, run the length certificate on a prefix of the first n1
reads. Let its selected length be h_hat (default L if invalid). On the
independent remaining n2 reads, run the single-proposed-length near-full
separated generator of #533 at h_hat, confidence exponent t+2. That
generator performs quadratic overlap alignment of logarithmically many
reads in each group, then majority consensus; its own guard pays for all
work. At true h, it uses at most 97(t+2+b_h) h^2 work units and enough
reads whenever n2 >= 97 h(t+2+b_h), as in #533. (G) ensures this even for
all valid h_hat: n2 >= n1 >= (2^18 L^3+1)(t+2), h_hat < 2L,
b_h_hat <= 2b <= 2L, and t >= 3. On the correct length event, the premise
of #533 follows from (A), so its error is at most delta/4. Since the second
block is independent, conditioning on the first-block selected length does
not change the noise law of that block.

Thus error in this branch is at most delta/2; the small-sample full-length
branch has error at most delta/4 under its own sufficient threshold. For
B = L, either branch works once n >= C_1 L(t+b) with sufficiently large
C_1. For B > L, n >= C_2 L^3 t with large C_2 ensures (G), then correctness
on (A).

The entire algorithm uses O(nL+L) worst-case bounded-word operations:
guard products saturate at n+1, the first-block comparison scans are
O((m+1)gL) <= O(nL), selected length rounding O(g), second-block
reconstruction guarded by its own O(n2 L+L) bound; the small-sample branch
is guarded. No likelihood evaluation, score over candidate lengths, or
enumeration of the length band is required. All counters, score
cross-multiplication by 300, indices and reciprocal rounding fit a
sufficiently large fixed multiple of log(nL+L+2) bits. Compute b, a by
integer bit-length and integer square root. Canonical binary t can
saturate at n; n = 0 uses bounded fallback. Non-dyadic delta uses
ceil(log2(1/delta)).

## 5. Limitations and verification status

This is a single-output unknown-length result on a separated subclass, not
merely candidate inclusion. It avoids the unknown-length selector for that
subclass by directly certifying the length using a count-one start mass.
It is not a new assumption of the target benchmark. The separated premise
is much stronger than primitive singleton-fibre; near-periodic or
sparse-defect words may have many latent starts accepted by the threshold.
There the success probability need not be close to 1/h and reciprocal
rounding may fail.

Non-claims:

- Only the separated subclass (A) in the near-full band 5h < 6L is
  covered. This is not a uniform solution over all primitive words or
  unknown lengths, and it proves no selector outside (A).
- No general 5% theorem, no impossibility result for close rotations, and
  no minimax-competitiveness statement over the benchmark are claimed.
- No Lean theorem or formalization is included; the verifier is finite
  bounded arithmetic evidence, not the analytical proof.
- The session-45 independent audit of PR #538 found no mathematical or
  accounting defect and approved this as a draft partial result. It is not a
  peer-reviewed publication. The constants, premise implications and
  sample/work guards above were rechecked during consolidation. The shipped
  verifier is finite bounded evidence, not the analytical proof; its exact
  coverage is listed in §0.

A possible next step is a robust version that identifies the number of
close starts (rather than assumes it is one), but it requires additional
structural and statistical proof. The documentation integrity check
`python3 scripts/check-research-docs.py` passes for this change.

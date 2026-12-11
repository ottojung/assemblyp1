# Bounded local window ambiguity: complete length-blind near-full estimator (#506)

Status: **unreviewed analytical proof candidate**, ChatGPT, 2026-12-11 UTC.
This extends the filtered count-one certificate in
[filtered-unique-window-506.md](filtered-unique-window-506.md).
It does not assume the draft generators #536 or #538 as theorems.
No uniform minimax or Lean claim; this is an explicit subclass result.

## 1. The stronger subclass and theorem candidate

Fix any integer Q>=1 as an algorithm-design constant, at exactly 5%
independent symmetric substitutions. Let S be a primitive circular DNA
genome of unknown length h, common read length L>=2, L<=h and 5h<6L,
with singleton own-length L-spectrum fibre. Put

    b=ceil(log2 L), A=Q+32, a=ceil(sqrt(A L b)), R=2^Q.

Write W_s for the clean length-L window at start s in Z_h. Assume

    for every a0 in Z_h,
    #{s : Hamming(W_a0,W_s) < 12(Q+1)a} <= Q.             (C)

The estimator is not given h, B, the windows, or the separation counts.
Unlike the bounded subgroup assumption in #536, (C) concerns only the
cardinality of the close-window set, with no algebraic closure required.
In particular the separated-outside-a-subgroup premise of the earlier
certificate implies (C), because deleting h-L coordinates loses at
most h-L mismatches. The Q<=6 and Q<=31 restrictions of earlier
partial routes do not apply here.

Claim: one deterministic length-blind estimator has O_Q(nL+L)
worst-case bounded-word work, error <=2^-t for t>=3, and sufficient
samples O_Q(L(t+log L)) when B=L, O_Q(L^3 t) when B>L and the true
h is in the band. These budgets match the scale of the existing
analytical full-read and adjacent-length minimax lower bounds for
the whole benchmark (not lower bounds restricted to (C)). The claim
does not cover all promised genomes; e.g. two sparse defects can
have arbitrarily large close-window sets. It does not settle #506.

## 2. A rare-filter window-spectrum recovery subroutine for proposed h

First give a subroutine at a proposed length H in the band. The
probabilistic statement below applies when H=h. All its work/guards
remain defined when H is wrong. Write b_h=ceil(log2 h) in the analysis;
in the actual subroutine use the proposed length H everywhere.

Use the stable threshold filter of the companion certificate, Sections
3–4, replacing "H0 coset" by the set of at most Q close starts in (C).
That derivation uses only the cardinality bound, not a subgroup. With
the same anchor and thresholds, on the good-anchor event every far
mean is above p0 L+(8Q+7)a, and one expanded band is empty. The
failure of the good-anchor event is <=4L 2^(-2Ab)
<=1/(1024 h^4): since h<2L, L<=2^b, it suffices that
2^(16+5b-2Ab)<=1, immediate for A>=33 and b>=1.

For the proposed-length subroutine use the coarser tolerance

    e=1/(1024 R h).

Here eta=exp(-2a^2/L)<=e by the same elementary bound as before.
For every threshold pair its acceptance probabilities satisfy
p^-<=p^+<=(Q+1)/h. If empirical endpoint estimates have errors <e,
select the first pair with empirical gap <=4e. It exists because
some expanded band is empty. The same inequalities give a latent
cluster T of at most Q starts containing the anchor, such that

    P(F(Y) != 1{start(Y) in T}) <= 9e,

conditional on the good anchor and selected training data.
This uses no independence after conditioning on F.

### Rare-event concentration and exact integer counts

Unlike the length certificate, we need not estimate masses at the
h^-2 scale. With h fixed at the true proposed length we only need
accuracy <1/(2h) to round h times a mass to its integer numerator.

For independent bounded variables, use the two-sided Bernstein bound

    P(|mean-E|>=u) <= 2 exp(-m u^2/(2(v+cu/3))),

where v bounds the variance and c bounds the absolute centered
variable. For each endpoint Bernoulli, v<=(Q+1)/h, c=1, and u=e.
Its tail exponent is at least m/[2(Q+2)(1024R)^2 h].
Take m0=C0 h b_h with

    K0=10+ceil(log2(4096(Q+1))),
    C0=2(Q+2)(1024R)^2 K0.

Union over 2(Q+1) endpoints gives failure <=1/(1024 h^4).
Indeed 4(Q+1)2^(-K0 b_h)<=1/(1024 h^4).

For every pattern P of at most Q distinct coordinates, use
X_P=F(Y) prod_i M(P_i,Y_i), with the same exact inverse channel.
Its mean differs from the ideal cluster mass w_P by at most
9Re=9/(1024h). Its variance is <=R^2(Q+1)/h and centered absolute
value <=2R. Bernstein at u=1/(16h) gives exponent at least
m/[512R^2(Q+2)h]. Take m1=C1 h b_h with

    K1=Q+10+ceil(log2(4096(Q+1)4^Q)),
    C1=512 R^2 (Q+2) K1.

Union over <=(Q+1)(4L)^Q patterns of degree <=Q gives failure
<=1/(1024 h^4). Here L<=h<=2^b_h and K1-Q>=4+
ceil(log2(2048(Q+1)4^Q)). The same event controls all adaptive
queries. It implies each actual discovery estimate differs from
its ideal mass by less than

    1/(16h)+9/(1024h) < 1/(8h).

Therefore rounding h times each estimate to the nearest integer
gives the exact count of starts matching the pattern in T.
This is a uniform event before any data-dependent pattern queries.

### Recover complete windows with their global multiplicities

Use the leaf partition algorithm from the companion certificate
(Section 4), now with rounded integer counts. Only split a leaf if
at least two extensions have positive counts. Require counts in
[0,Q], total child count consistent with the parent, positive
children, at most Q leaves, and depth at most Q-1; else fail the
subroutine. At the true length on the good event these guards
never fail, and every leaf corresponds to exactly one distinct
clean window in T.

For each final leaf P, recover the whole window by querying its
extensions at each coordinate not fixed by P. The degree is <=Q.
At each such coordinate exactly one allele has the leaf's entire
count, and the others have zero. All positions are recovered.
The number of calls is O_Q(L), including the partition and final
letter recovery. Return the complete windows and their rounded
leaf counts.

Crucially, the counts are GLOBAL window multiplicities, not just
counts within a truncated cluster: if W_s=W_s', their Hamming
scores against the noisy anchor have identical conditional means,
so either both starts belong to T or neither does. The cluster
contains the anchor's start, so the output includes its true window.

On arbitrary input, cap list size, degree, rounded counts, and
consistency checks; on a failed check output a failure token.
Compute each discovery read's Hamming score once and cache its
filter bit. Then each bounded-degree query costs O_Q(m1) work
rather than O_Q(m1 L). The entire subroutine costs
O_Q((1+m0+m1)L) including explicit returned words, even on bad data.
The anchor, training and discovery events together give subroutine
failure <=3/(1024 h^4).

## 3. Full-length branch at the smaller sample budget

If h=L, every clean full window is a rotation of S, so any
successfully recovered window yields S up to rotation. At proposed
H=L, run the subroutine once per independent group, take a
deterministically chosen output window, canonicalize by least
cyclic rotation (O(L^2) direct enumeration is already affordable),
or return A^L on failure. Each group failure is <=3/(1024 L^4)
<=1/(16 L^2).

Use g=ceil((t+2)/b) disjoint groups. Guard
g(1+m0+m1)<=n before accessing their reads, using saturated
products. The sufficient sample count is O_Q(L(t+b)).
Boyer-Moore cancellation on canonical length-L outputs succeeds
on a strict majority. Its failure is bounded by

    2^g (1/(16 L^2))^(g/2) = (1/(2L))^g <= 2^(-bg)
    <= 2^(-t-2).

Each group costs O_Q((1+m0+m1)L) including canonicalization.
All arithmetic is bounded on bad inputs. Thus the entire full-length
branch is deterministic O_Q(nL+L) with no alignment enumeration,
no subgroup inference, and no dependence on #536.

## 4. Near-full candidate reconstruction at the larger sample budget

At proposed H=h in the near-full band, obtain the entire integer
spectrum with a batch of independent subroutine invocations.
Take J=16 h b_h anchors, each with its own fresh training and
discovery blocks. The probability any of the h starts is missing
among the anchors is <=h exp(-16 b_h)<=h^-15. The union bound for
bad subroutine invocations is

    J * 3/(1024 h^4) <= 3/(64 h^2),

using b_h<=h. Thus with probability >=15/16, all starts have
been covered and every returned count is globally correct.

Maintain a four-way trie keyed by returned clean length-L words.
Insert each distinct word with its count; require every duplicate
to agree. Fail if >H distinct words, if a count lies outside [1,H],
or if the total count of distinct types exceeds H. The total
insertion work is O_Q(J L), even if adversarial words appear.
On the joint good event the trie contains the entire clean spectrum:
every true start has an anchor and its true window is returned.
The integer counts sum to h.

Validate that the trie counts sum to H and that the directed
de Bruijn graph (prefix and suffix length L-1 vertices) has
balanced connected positive support. Build vertices using a
four-way trie, and spell an Euler circuit using explicit edge
multiplicities (total H). This costs O(H L + H) once the spectrum
has been recovered. Reject any failed validation; return A^H on
failure. When H=h and the spectrum is correct, the singleton-fibre
hypothesis guarantees the Euler spelling is a rotation of S.
The explicit output length is H. Canonicalize by least cyclic
rotation, O(H^2), and take majority among t+2 independent
canonical group outputs. Each group fails with probability <=1/16,
so the majority fails with probability <=2^(-t-2).

The group sample budget is

    J (1+m0+m1) = O_Q(h^2 b_h^2).

For h>=2, b_h^2<=4h (use b^2<=2^(b+1) for b>=1 and h>2^(b-1)
when b>=2). Hence the required samples are O_Q(h^3(t+2)),
at most O_Q(L^3(t+2)) in the band. The guard is explicit:
(t+2) J (1+m0+m1)<= available samples, checked before accessing
reads. On passing, total O_Q(nL) work covers all subroutines,
trie construction, graph validation, Euler spelling and majority.
On failure return A^H. No hidden operations on arbitrary huge
genomes, unknown lengths, or dense exponential tables.

## 5. One length-blind algorithm

Use the companion count-one length certificate with the same
A=Q+32 and the direct condition (C); its proof only needs the
cardinality of close starts, and its primitive-circle unique-window
lemma holds throughout the band. Choose the fixed constants of
its sample guard larger if necessary (e.g. increase C2) so that
when the certificate's guard passes on floor(n/2), the second half
can afford the Section 4 candidate guard for every proposed H in
the band. The Section 4 guard is (t+2)J(1+m0+m1) with J=16Hb_H,
m0=C0Hb_H and m1=C1Hb_H, hence at most K_Q H^2 b_H^2(t+2)
<=4K_Q H^3(t+2)<=32K_Q L^3(t+2) for a fixed K_Q (b_H^2<=4H and
H<2L). The certificate guard is 64(t+2)(C2+O_Q(1))L^3. Since
(t+2)/t<=5/3 for t>=3, C2>32K_Q and a sample constant C>2^13K_Q
make both guards pass from n>=C L^3 t.

Split into two halves. If the length certificate guard fails,
use the full-length branch of Section 3 on all reads. If it
passes, estimate H on the first half, then run Section 4 on the
independent second half. Conditional on the first half being
correct the second half remains iid at the true length. The three
failure terms are the fallback branch 2^(-t-2), the certificate
2^(-t-2) and the second-half reconstruction 2^(-t-2); their union
bound is 3*2^(-t-2)<2^(-t). When B=L,
n>=C L(t+b) suffices whichever guarded branch is taken.
When B>L and true h in the band, n>=C' L^3 t suffices to
ensure the certificate guard passes. The confidence input is
canonical binary t=ceil(log2(1/delta)), saturated as a `>n`
sentinel: t>n can never pass a sample guard, and the sufficient
budgets force t<n, so it never fires on the correctness path.
All fixed Q constants, cross-products, sums of signed inverse
numerators with denominator 56^r, and explicit indices fit a
fixed Q-dependent multiple of log(nL+L+2) bits; confidence and
allocation products saturate before use. Square-root and
logarithm preprocessing use bounded integer arithmetic. All
fallbacks are explicit length <=2L, so O_Q(nL+L) on every input.

This covers any fixed Q, with potentially enormous constants, and
does not require the close set to be a subgroup. The full-length
path has the smaller budget because one good anchor cluster is
enough; the near-full path uses coverage of all starts. Both
take advantage of the small filter acceptance probability, not
conditional independence of filtered coordinates.

## 6. Limits and evidence

This is not a uniform theorem for all primitive singleton-fibre
genomes. In particular Q cannot grow with L under these bounds,
and the near-full window-count uniqueness argument does not
establish a useful unique-anchor probability at arbitrary h/L.
The proof is analytical and has not been independently audited.
The bounded verifier checks the arithmetic of the concentration
budgets and the exact reconstruction logic on small circles using
clean-Hamming proxy clusters with q=len(cluster) (not the designed
fixed Q, and no noisy filter). It checks the global multiplicity
property only in that proxy sense. It does not
simulate the enormous sufficient sample constants or substitute
for mathematical review.

Run `python3 docs/research/verify_506_filtered_spectrum.py`.

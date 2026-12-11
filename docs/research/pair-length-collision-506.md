# Cross-length pair-correlation collision families at 5% (#506)

Status: **independently reviewed analytical result (restricted scope)**, ChatGPT, 2026-12-11 UTC.
This refutes a proposed pair-moment-only length certificate inside the
exact primitive singleton-fibre benchmark. It is NOT a general
computational lower bound, a uniform 5% impossibility result, or a
completed milestone. No Lean or manuscript promotion.

## 1. Model and result

Use the benchmark of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
For a circular word S of length h and letters a,b, write

    C_S(a,b,d) = #{i in Z_h : S[i]=a, S[i+d]=b}.

The normalized pair signature of read length L is the collection
C_S(a,b,d)/h for 0<=d<L and every pair of DNA letters. These are exactly
the clean one- and two-coordinate marginals of uniform-start L-reads:
for offsets i<j use d=j-i, and for the reversed order exchange a,b.

**Claim.** For every positive integer k there are two primitive circular
DNA words S_k,T_k, of lengths 7k and 14k, both with singleton own-length
L-spectrum fibre for L=4k+1, having identical normalized pair signatures.
Thus their noisy one- and two-coordinate marginals also agree at exactly
5% symmetric iid substitutions. An algorithm that learns only those
population pair marginals cannot determine the true length, even given
the length ceiling B=14k. This applies to any adaptive sequence of exact
pair queries. It also applies to any read-access algorithm that examines
at most two distinct coordinates of each read, even adaptively and with
interleaving, but not to arbitrary algorithms using more information
per read.

The construction was suggested by an exhaustive binary-necklace census
(searching all rotation classes, including nonprimitive competitors, in
increasing h). The proof below is elementary and unbounded in k; the
census is not the proof.

## 2. Two base genomes at read length five

Embed bits 0,1 as A,C. Take

    S = 0001011            (h=7)
    T = 00001100101011     (h'=14).

Write c(d)=C(1,1,d). Exact base counts:

    d       0  1  2  3  4
    S       3  1  1  1  1
    T       6  2  2  2  2

For a binary word, C(1,0,d)=C(0,1,d)=c(0)-c(d) and
C(0,0,d)=h-2c(0)+c(d). Thus every normalized ordered-pair count
is equal. Other DNA letters have zero counts.

Both spectra contain count-one windows, so both words are primitive:
any repetition factor greater than one would divide every window
multiplicity. To prove singleton own-length fibres, first note that any
competing DNA word with the same spectrum has identical letter counts
(by summing all letter counts in all length-five windows, each base
position is counted five times). Hence it is binary.

Use the directed de Bruijn graph whose vertices are length-four words
and whose edges are length-five words with their spectrum multiplicities.
A same-spectrum circle spells an Euler circuit, and an Euler circuit
spells a circle with that spectrum. Edge copies of the same word are
indistinguishable; only the cyclic edge-type ordering matters.

For S the seven edge words are

    00010 00101 01011 10110 01100 11000 10001.

They form one directed cycle with seven distinct vertices (their
prefixes). Thus there is only one cyclic edge-type ordering.

For T the fourteen edges, listed in the given circular order, are

    00001 00011 00110 01100 11001 10010 00101
    01010 10101 01011 10110 01100 11000 10000.

Only 01100 has multiplicity two; all other edges have count one.
The only vertices with two different outgoing edge types are 1100 and
0101. Rotate any Euler circuit so its first edge is the unique edge
11000 (from 1100 to 1000). Then all next edges are forced until returning
to 1100:

    11000 10000 00001 00011 00110 01100.

At 1100 the only unused outgoing edge type is 11001; follow the forced
path

    11001 10010 00101

to 0101. Taking 01011 immediately would lead along

    01011 10110 01100

back to 1100, where no unused outgoing edge remains, leaving 01010 and
10101 unused. Thus the circuit must first traverse the excursion
01010,10101 returning to 0101 and then take 01011. The remaining
edges are forced. This is exactly the cyclic spelling of T. This proves
singleton fibre without an exhaustive computation.

## 3. Stretching preserves pair equalities

For a positive integer k, let E_k(W) replace every letter of W by k
consecutive copies of that letter. Its circular length is kh.
For d>=0 and 0<=r<k, write the lag t=kd+r. A starting position in
E_k(W) is uniquely ki+j with 0<=j<k. Its letter is W[i]; the letter
at lag t is W[i+d] when j+r<k and W[i+d+1] otherwise (indices
modulo h). Therefore, exactly,

    C_{E_k(W)}(a,b,kd+r)
      = (k-r) C_W(a,b,d) + r C_W(a,b,d+1).

When r=0 the second term is zero and no equality at d+1 is needed.
Divide by kh. For t<4k+1 the right side uses only base lags 0..4
with nonzero weights. Applying this to S,T proves pair equality
at L=4k+1 for all k. Notice that L<=7k<=14k.

## 4. Stretching preserves singleton fibre in this regime

We use a general lemma, not specific to the two example words.

**Lemma.** Suppose W is a nonconstant primitive circular DNA word of
length h>=ell>=2, with singleton own-length ell-spectrum fibre, and
every maximal cyclic constant-letter run has length <=ell-1.
Then E_k(W) is primitive and has singleton own-length
L'=k(ell-1)+1-spectrum fibre for every k>=1.

*Proof.* Let R=k(ell-1). The length-L' spectrum determines the
normalized and integer count of every contiguous pattern of length
at most L': sum the length-L' counts over extensions of the pattern
at offset zero. Let U be any length-kh circle with the same length-L'
spectrum as E_k(W). It is nonconstant, with the same total number of
each letter. In a nonconstant circle, the number of maximal runs of
letter a equals the count of all ordered pairs ba with b != a. For
1<=r<R, the number of maximal a-runs of length r is the sum of counts
of all length-r+2 patterns b a^r c with b,c != a. These lengths
are <=R+1=L', so both numbers are determined by the spectrum.

Consequently for each letter a, the number of its runs of length >=R
and the sum of their lengths are determined: subtract the known short
run counts and lengths from the total number of runs and letters.
Every such long run in E_k(W) has exactly length R because the
original has maximum run length ell-1. Hence the determined total
length of long runs is R times their determined number. Every long
run in U has length at least R, so every one must equal R. All short
runs in U have exactly the same multiplicities by length as in E_k(W);
in particular their lengths are multiples of k. All runs of U thus
have lengths divisible by k.

Rotate U to start at any run boundary. Each maximal run is now
aligned with a multiple of k, so U is E_k(V) for a length-h circle V.
Consider the pattern of ell spaced letters at offsets
0,k,2k,...,(ell-1)k inside a length-L' read. Its distribution and
integer counts are determined by the full L'-spectrum (by summing
over all other read positions). For U=E_k(V), at any starting phase
j within a length-k block these letters are exactly an ell-window
of V. Thus their integer counts are k times the length-ell spectrum
counts of V. Equality of L'-spectra with E_k(W) implies equality of
the length-ell spectra of V and W. By the base singleton premise,
V is a rotation of W and U a rotation of E_k(W).

For primitivity, all cyclic transition positions of E_k(W) lie
in one residue class modulo k and there is at least one transition.
Any rotational period preserves the set of transition positions,
so its shift is divisible by k. Dividing by k would give a period
of W, which is primitive. Thus E_k(W) is primitive. QED.

In the example S has maximal run length three and T has maximal
run length four; both are <=ell-1 for ell=5. The lemma proves the
required properties at every k. It avoids assuming that an
arbitrary stretch of a singleton word has a singleton spectrum;
the maximum-run hypothesis and L'=R+1 are used in the proof.

## 5. Statistical indistinguishability and its limits

At the 5% channel K, each observed two-coordinate distribution is the
image of the corresponding clean pair distribution under K tensor K.
The equal clean pair signatures thus give equal noisy marginals.
Since every channel entry is positive, all one-coordinate outcomes
have positive probabilities. The conditional law of the second
observed coordinate given the first equals the appropriate pair
probability divided by the first-coordinate probability, so is
also the same.

Consider a randomized algorithm with independent seed, observing n
independent reads and adaptively querying at most two distinct
coordinates of each read on every transcript. It may interleave
coordinates of different reads, inspect already queried coordinates,
and stop adaptively. Condition on its seed. For any transcript,
the likelihood factors over reads into the marginal probability of
the observed values in their queried coordinate sets (the query
choices are deterministic functions of previous answers). Every factor
is the same under S_k and T_k because the queried sets have size <=2.
Equivalently, apply the conditional next-answer equality at each
step, with reinspection deterministic. The whole transcript law,
and hence the output law, is the same. The two disjoint sets of
correct outputs (even just correct lengths) cannot each have
probability greater than 1/2. No sample count or computational
budget can fix this restricted access model.

This does NOT refute algorithms that compute empirical pair
statistics from fully observed reads: the joint fluctuations of
many estimates in one read may encode higher-order information.
It refutes length selection from the exact population pair
signature alone, and the specific access model just stated.
It does not even refute degree-three moments: for the base pair,
the pattern of three zeros at offsets (0,1,4) has probabilities
1/7 and 1/14. At stretched offsets (0,k,4k) the same difference
persists. The invertible coordinate channel preserves a distinction
of the complete three-coordinate distributions. This is not a
lower bound on sample complexity or running time of general
full-read algorithms, and no general computational impossibility
is claimed.

## 6. Bounded checks and relevance to #506

Run `python3 docs/research/verify_506_pair_length_collision.py`.
The verifier checks base pair counts and singleton status via complete
binary-necklace enumeration, the exact stretch identity and pair
signature equality over a bounded range, and explicit Euler-spelling
uniqueness for a bounded set of stretched cases. It also tests the
stretch lemma on smaller binary examples. All unbounded claims
above are proved on paper, not inferred from finite evidence.

The length-certificate proposal based on normalized pair-count
matrices arose in the session-46 structured-peeling packet after
a census through length seven found no collisions. The present
construction resolves that particular question negatively, not the
milestone. A viable uniform length certificate must use additional
information beyond pair marginals. Independent review of commit `532ef66` passed: base singleton DNA fibres,
including the branching case, the stretching lemma, marginal equality, and
the adaptive transcript argument were independently checked. The auditor
also reran the verifier, confirmed the degree-three distinction, and
checked the general stretching identity for marginal tuples. This is
analytical review, not Lean verification or uniform milestone completion.

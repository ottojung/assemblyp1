# Input-linear clean reconstruction at the exact unknown-length minimax rate

Issue #506, 2026-12-08 UTC, round 5. Analytical proof candidate.
This replaces the polynomial-bit-time upper in
clean-sharp-all-lengths-506.md with a deterministic word-RAM
input-linear construction for every read-length regime.
The earlier clean lower bound remains unchanged. No Lean or
manuscript claim yet.

## Theorem

In the clean iid uniform-start oriented circular read model, let
\(\mathcal C(B,L)\) be primitive length-\(G\) rotation classes
with singleton own-length L-spectrum fibre, \(L\le G\le B\).
There is one deterministic length-blind estimator \(A(R,L,\delta)\)
which uses \(O(nL+L)\) word operations on **every** input
(and O(nL+L) words of storage), for word size
\(O(\log(nL+L+2))\) with a sufficient constant factor.
It receives neither G nor B. For \(0<\delta\le1/8\), it attains
the exact minimax sample order
\[
 N_A(B,L,0,\delta)\le C N^*(B,L,0,\delta),\qquad
 N^*=
 \begin{cases}
 1&B=L,\\
 \Theta\left(\frac{B^2(B-L)}{L}\log(1/\delta)\right)&B>L.
 \end{cases}
\]
C is absolute. The result assumes standard deterministic linear-time
suffix tree construction for a fixed finite alphabet and bounded-word
integer arithmetic. The proof supplies all other preprocessing and
scoring budgets; no randomized hashing or expected runtime is needed.
The output length is O(n+L) even on unsuccessful inputs.

The statistical ingredients are the earlier reviewed structural
count-one lemma, chain representative bound, same-support Hellinger
separation, and adjacent-length lower bound. This note gives a new
candidate generation and implementation argument, not a new lower bound.

## 1. Length-blind split, confidence and caps

For dyadic confidence \(\delta=2^{-s}\), put t=s+4.
Non-dyadic confidence can be rounded downward with constant-factor
sample overhead. We use the usual confidence exponent input
representation; read only enough of its digits to detect s>n,
and fallback if so (after the shortcut below). The guarantee never
requires s>n when G>L.

If n>=1 and every read is a rotation of the first read, return that
read (check via linear string matching in its doubled word).
This is correct surely when G=L. For primitive G>L, full support
cannot lie in a single length-L rotation class, because equal
compositions of consecutive windows would imply S_i=S_{i+L},
contrary to primitivity. The wrong-shortcut probability is at most
\((1-1/G)^{n-1}\). Analyze the rest of the algorithm without
conditioning on the shortcut; this probability is charged separately.

For n< C_0 L t or insufficient split blocks, return A^L.
Choose C_0 as a fixed positive constant, e.g. 16; in the success
regime the absolute sufficient constant will be much larger.
For G>L write \(r=G-L\ge1\) and \(F(G,L)=G^2r/L\ge G r\).
Then \(n\ge C F(G,L)t\) makes the guard inactive.

Split into three disjoint blocks, n1=n2=floor(n/3), n3=n-2 floor(n/3).
If either of the first two blocks has fewer than two reads, return
the deterministic fallback homopolymer A^L.
Take \(q=\lceil 32t\rceil\) disjoint pairs of sample indices
from the first block (if too few, skip near generator).
Define
\[
 r_{\max}=\min(\lfloor L/2\rfloor,\lfloor n/(Lt)\rfloor).
\]
Near candidates have lengths \(L+1,\ldots,L+r_{\max}\).
If true \(L<G\le3L/2\) and \(n\ge C F(G,L)t\), then
r_max>=r, and q pairs are available. This cap is entirely derived
from input size, not from a supplied true length or evaluation ceiling.

## 2. Shared input-linear preprocessing

Construct deterministic alphabet tries / Aho-Corasick automata for
the distinct length-L reads in blocks two and three, with exact
integer frequency attached to each terminal. Also include the common
first-block anchor read u as a marked dictionary word (possibly a
terminal with zero block frequency). Every word has length L.
Building failure links with a fixed alphabet costs O(nL); on scanning
any text there is at most one length-L output at each end position,
because terminals are distinct and equal-length. Thus matching takes
O(text length), regardless of number of dictionary words.
When scanning a circular candidate h-word, use the first h+L-1
letters of its double, so the h length-L windows are matched exactly.
Dictionary terminal identifiers give the block-two/three frequencies
of each candidate window; absent patterns have frequency zero.
Keep a separate flag whether u occurs. This does not require a new
trie for each candidate.

For the large generator, form observed first-block read types,
their counts and the prefix/suffix vertex identifiers by fixed
alphabet tries in O(nL). Look up their block-two/three frequencies
during this preprocessing; matching/lookup costs O(L) per type.
Check strong connectivity of the positive support once.

Precompute approximate logs \(\ell_j\) for j=1,...,H, where H is
the maximum candidate length allowed by the runtime guards below
(H<=O(n+L)), to absolute error at most \(1/(1024(n+L+2))\).
Only prepare a large log table after its work guard passes;
the near table needs at most floor(3L/2) entries.
Fixed-point word arithmetic with O(log(nL+L+2)) bits suffices.
For completeness, normalize j=2^k y, 1<=y<2, and use
\[
 \log y=2\sum_{i\ge0}\frac{z^{2i+1}}{2i+1},\qquad
 z=(y-1)/(y+1),\quad |z|\le1/3.
\]
Use the same series at z=1/3 for log 2. Truncate after
C_1 ceil(log2(n+L+2)) terms; the tail is at most
\(3(1/3)^{2m+1}\). Evaluate rational division and products in
fixed point with e.g. \(b=40\lceil\log_2(nL+L+2)\rceil\) fractional
bits. Each multiplication by z^2 is contracting (<=1/8 including
rounding), each term error is O(2^-b) (plus the O(2^-b)
error of z and the convergent geometric derivative bound), and
there are O(log(n+L)) terms. Multiplication by k<=log2 H costs
another logarithmic error factor, far below the target.
Integer parts and score sums fit a constant number of words.
Tabulation costs O(H log(n+L+2)) word operations.
The guard below pays for this before it is performed.

## 3. Near generator: full candidates, not candidate supports

For each of the q independent pairs (u',v') and each h in the near
length interval, enumerate displacements \(d\in[h-L,L]\)
(including endpoints). Place u' at 0 and v' at d modulo h.
If they cover all h positions and assignments agree, record the
resulting explicit circular word; otherwise discard.
Check each placement by an O(h) scan of two arrays.
There are O(q L r_max) placements, each costs O(L).
Thus total generation, including the following per-candidate
O(h) validation and scoring, is
\[
 O(t L^2 r_{\max})=O(nL).
\]
Process candidates one at a time; do not store the whole list.
If true L<G<=3L/2, a uniform independent pair covers the circle
with probability \((2L-G+1)/G\ge1/3\).
Hence failure to generate truth is <=(2/3)^q<=δ/16.
The true word is generated exactly, not just its support, even
if first-block observed spectrum is incomplete.

### Per-candidate graph extraction in O(h)

Build a deterministic linear-time suffix tree of the candidate's
doubled word with terminal sentinel (fixed alphabet).
For each length \(\ell=L-1,L\), cut the tree at depth ell:
assign the same identifier to all suffix leaves descended from
the locus of a length-ell prefix, including loci inside compressed
edges. A DFS propagates these identifiers to leaves in O(h);
ignore suffixes shorter than ell and retain starts 0,...,h-1.
This gives exact identifiers for all candidate vertices and edge
types, and lexicographic order from fixed-order DFS, in O(h).
For each start i, its prefix/suffix vertex ids are those of
i and i+1 modulo h. Count each type's occurrences, check graph
degrees and find chains of vertices with one incoming and one
outgoing **type**, as in the previous clean theorem.
Strong connectivity and balance hold automatically for a generated
circular word. A nonbranching cycle is one chain.
Choose the lexicographically smallest edge on each chain as
representative: this choice depends only on the support, not
the candidate rotation or counts. Each chain's counts are equal
by balance. Chain compression is linear in the graph size.
No determinant, gcd test or even primitive-singleton membership
test is required: the promise applies only to the truth.

Scan the doubled candidate in the common Aho-Corasick dictionary
to assign observed frequencies to the edge identifiers and check
that anchor u occurs. The dictionary match is constant-time per
window after the shared preprocessing. A candidate lacking u
is discarded. The total per-candidate cost remains O(h).

### Frequency filter and score

For each representative e, let \(\hat p_e\) be its block-two frequency
divided by n2, \(a_e\) its candidate count, and m the minimum
representative empirical frequency. Retain iff
\[
 m>0,\quad h\in[0.9/m,1.1/m],\quad
 \max_e |a_e/h-\hat p_e|\le m/20.
\]
All comparisons can be integer cross-multiplications on bounded words.
At each fixed h and support, passing forces a_e=round(h hat p_e)
because h m/20<=0.055<1/2. Consequently at most one count vector
per h and support can pass (not necessarily one spelling for a wrong
spectrum; that does not matter). For the true support this is the same
filter as the preceding all-length clean proof.

For each passing candidate, compute its third-block log likelihood
with aggregate frequencies per distinct read type, plus penalty
\(-(h-L)\log64\). If the sum of third-block frequencies over its
support is <n3, likelihood is zero; discard it.
Otherwise approximate score is
\[
 \sum_{e\in E} N_3(e)\ell_{a_e}-n_3\ell_h
                     -6(h-L)\ell_2 .
\]
The logs' error plus fixed-point arithmetic error is <=1/8
uniformly (n3<=n, h=O(n+L), enlarge 1024 if needed).
Each term uses bounded-word multiplication and addition; aggregate
score costs O(|E|). Maintain the best score and its explicit word
(with fixed tie rule). If same candidate law occurs many times,
the error analysis will count it only once, not once per placement.
For a given count vector and h the approximate score is also identical.

## 4. Large generator with a paid runtime guard

Execute this independent generator if min(n1,n2)>=K L² t,
with absolute K sufficiently large for global concentration.
For G>3L/2, F(G,L)>=G²/3 and hence
n>=C F(G,L)t pays this guard by taking C sufficiently large.
When G<=3L/2 and the guard passes, its own sample size suffices
for complete first-block support and the global second-block
sup norm concentration bound.

Use observed first-block support E, after checking strong
connectivity. Choose the same deterministic chain reps.
Let m be min of their empirical frequencies in block two.
If m=0 skip; otherwise enumerate integer h>=L in
[0.9/m,1.1/m], denote hmax=floor(1.1/m)<=1.1n2.
Before enumeration or expensive tabulation, skip this generator if
\[
 h_{\max}(|E|+\lceil\log_2(n+L+2)\rceil)>K' nL
\]
for a generous absolute K'. This is a worst-case work cap, not a statistical stopping criterion.
This guard is computed in O(1)
word operations after the histogram preprocessing.
For each h round h times the chain representative frequencies
and propagate along chains, require positive counts, total h,
balance and the same frequency filter. Reject any vector failing
these checks. Positive integral balanced counts on the connected
support admit a circular Euler spelling. Score exactly as in §3
with aggregated block-three counts. Connectivity and anchor u
are already checked (u belongs to E). This uses O(|E|)
word operations per h, and the log table is paid by the guard.
To output a selected large candidate, store its count vector
and construct one Euler spelling in O(hmax+|E|L) once, after
all comparisons. This is O(nL+L) even on failure.
No repeated explicit spellings are required during large enumeration.

On the good concentration event the observed support equals true
support, representative min m in [0.99,1.01]/G, hmax<=1.12G
and |E|<=G. In the cases where the guard is activated and needed
(or where it passes for a near truth), n>=c G² t. Therefore
G²+G log(n+L+2)=O(nL), with uniform constant, so the runtime
guard cannot suppress the true candidate in the success regime.
Indeed G²=O(n), and G log(n+L+2)=O(n) follows from
G=O(sqrt(n)), L<=G and log(n+L+2)=O(sqrt(n)).
If the statistical guard is not met for a near truth, the near
generator already suffices.

## 5. Statistical proof

Assume G>L, n>=C F(G,L)t, and let r=G-L.
Use H²(p,q)=1-sum_e sqrt(p_e q_e), equivalently half the
squared Euclidean distance between the square-root laws.
The chain representative and separation lemmas are imported from
clean-sharp-all-lengths-506.md §§1,3,4, with the structural
count-one and adjacent-length lower bound from
unknown-length-minimax-506.md. The bound F>=G makes the
wrong-shortcut probability <=exp(-(n-1)/G)<=δ/16.
It also ensures s<=n under the sufficient sample condition;
the confidence guard cannot interfere. At G=L the shortcut
precedes that guard.
For the true support, select representatives deterministically.
The cyclic complexity / chain argument of the previous theorem
gives a count-one representative and sum of representative counts
<=9r (in the nonbranching case the sole representative has count 1).
For a representative of count c, Bernstein gives
\[
 \Pr(|\hat p_e-p_e|>1/(100G))\le2e^{-n_2/(C_2 G c)}.
\]
Using \(x_e=9r/c_e\), sum \(1/x_e\le1\), and
\(e^{-A x_e}\le e^{-A}/x_e\) for A>=1,
all true representative estimates are correct to this accuracy
with failure <=δ/16 at n2>=C G r t. Thus m in
[0.99,1.01]/G and the true candidate passes.
If G<=3L/2 the q pairs generate the true word with failure <=δ/16.
If G>3L/2 the large generator's support and concentration events
hold with total failure <=δ/8, since n1,n2>=cG²t.
Specifically, missing any support type in block one has probability
<=G exp(-n1/G)<=δ/16. The global block-two frequency error
in sup norm exceeds 1/(100G) with probability <=δ/16:
E||p_hat-p||_2²<=1/n2 and changing one read changes the norm
by at most sqrt(2)/n2, so bounded differences gives this
claim with a sufficiently large absolute sample constant.
For G<=3L/2 if the large generator is enabled, the same events
hold by its own guard. These good events involve only the
first two blocks. If a large generator is skipped by a guard,
it introduces no wrong candidates.

On the good events all retained candidates have h<=2G:
near candidates have h<=1.5L, large candidates have h<=1.12G.
Every passing candidate on the true support is within
0.061/G of the true law coordinatewise and h in [0.89G,1.12G],
because counts are constant along chains and its filter
uses the very same representative frequencies.
This holds even for nonprimitive or nonsingleton competitors.
At h=G its counts equal truth, so its spelling must be a rotation
of truth (the true own-length fibre is singleton).

For a different h with the true support, the prior separation proof
uses only coordinate closeness, balance, and the heavy-cycle
structure of the **true** spectrum, not singleton status of
the competing spectrum. Thus with \(\Delta=|h-G|\),
\[
 H^2(p,q)\ge c_3\Delta/F(G,L).
\]
There is at most one passing law at each h on this support,
because the integer counts are uniquely determined by rounding
the common representative estimates. This remains true when
the same support is generated by both generators.

For a different support, a coordinate in the symmetric difference
contributes at least 1/(2 max(G,h)) to H². Since h<=2G,
\(H^2(p,q)\ge1/(4G)\), and every
candidate contains u. There are at most \(4^{h-L}\) circular
rotation classes at length h containing u (rotate to start with u).
Neither this count nor the Hellinger bound requires the
competitor to be singleton or primitive.

Conditional on the good events and independent first two blocks,
a wrong candidate beating the true approximate score has
\[
 \Pr[\mathcal L_q64^{-(h-L)}
      \ge e^{-1/4}\mathcal L_p64^{-(G-L)}]
 \le e^{1/8}8^{G-h}e^{-n_3 H^2(p,q)}.
\]
This is the square-root likelihood Markov inequality.
For same support sum over Delta with at most two laws per Delta,
giving a geometric series <=δ/16 when n3>=C F t.
For different supports, the sum of penalty factors over
rotation classes is <=\(2\cdot8^r\), exactly as in
clean-sharp-all-lengths-506.md. So error <=
\(2e^{1/8}8^r e^{-n_3/(4G)}\le\delta/16\)
at n3>=C G(r+t), paid by C F t.
This covers duplicates without counting repeated placements.
The union of shortcut, representative, near-pair, coverage,
global concentration, and the two selection failure events costs
at most 7δ/16; omit any event irrelevant to the enabled generators.
This proves the pointwise guarantee. The lower bound gives the minimax
statement by monotonicity of F(B,L). At G=L, the shortcut
gives exact recovery from one read.

## 6. Complexity and scope

Shared preprocessing costs O(nL). The near generator costs
O(q L² r_max)=O(nL), with O(L) candidate scratch space.
The large generator, if its work guard passes, costs
O(hmax |E|+hmax log(n+L))=O(nL); its input graph and
stored best count vector fit O(nL) words. Near log table
costs O(L log(n+L)), paid by n>=C_0 L t and n>=L
after the initial guard (log(n+L)<=O(n) for n>=L).
Use fixed-point score comparisons, no unit-cost arbitrary
real operations or exact enormous likelihood products.
All fallback paths and full-length shortcut cost O(nL+L).
This yields uniform input-linear runtime, including for
arbitrarily undersampled or adversarial inputs.
It is a theoretical word-RAM algorithm; its reference
implementation may use simpler slower string routines for
bounded tests and is not a performance benchmark.

Known external ingredient: deterministic linear suffix trees
over a fixed alphabet (e.g. Ukkonen's online construction,
Algorithmica 14, 249–260, 1995), and Aho-Corasick dictionary
matching (CACM 18, 333–340, 1975). The contribution is the
sample-derived candidate-work cap and the statistical proof,
not these standard string algorithms. Independent audit and
Lean verification are still required.



## Bounded reference checks

Run `PYTHONDONTWRITEBYTECODE=1 python3 docs/research/verify_506_clean_linear.py`.
The reference uses explicit strings and exact rational likelihoods,
not the suffix-tree / bounded-word implementation. Eight assembly
regressions passed, including a near-only length-50, read-length-49
case with 1,200,000 reads, and a separate deterministic check with
deliberately incomplete first-block support. The near placement-work
counter remained within its O(nL) budget. An additional bounded test
confirmed that same-support passing candidates at the true length have
the same counts even without membership checking. A 177-point
fixed-point logarithm check passed (floating-point sanity only for
the checked range; the analytic precision argument above is needed).

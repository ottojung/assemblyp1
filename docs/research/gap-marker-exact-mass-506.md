# Held-out gap-marker certificates at 5% noise

Analytical result for [milestone 2 of #506](https://github.com/ottojung/assemblyp1/issues/506). A fresh sample rules out approximate marker-mass aliases at the benchmark sample scale. Anchored neighborhoods can then rule out exact aliases by distinguishing short gaps or by checking a periodic background. This gives a restricted gap-marker branch with global soundness and a sufficient sample bound on its home class.

Use the [gap-marker model and inverse](gap-elimination-markers-506.md). A primitive circular truth $S$ of length $h\ge L\ge2$ produces iid length-$L$ reads from uniform oriented starts with 5% independent symmetric substitutions. Write $g$ for a proposed circular word of length $L\le H<4L/3$ and $u\ge3$ for the integer confidence exponent. The estimator sees neither $h$ nor the benchmark ceiling $B$. Both checks condition on the training data, which fix the candidate and its chosen marker.

## 1. Compare exact marker masses

Let $P$ specify letters at $1\le r\le3$ distinct offsets starting at zero, with span $d\le\lfloor9L/10\rfloor$. Let $c$ be its true cyclic count. For one fresh read, compute the average $Z$ of the inverse-channel product over the $q=L-d$ ordinary translations. Uniform starts and unbiased inversion give $\mu=\mathbb E Z=c/h$.

Each product has absolute value at most 8. Given the start, two products are independent unless their read coordinates intersect. Each product intersects at most $r^2$ products including itself. Thus the conditional variance of $Z$ is at most $576/q\le5760/L$. Its conditional mean is the fraction of the $q$ clean translations that match the marker and lies in $[0,1]$. The variance of that fraction is at most its mean $\mu$. The law of total variance gives

$$
\operatorname{Var}(Z)\le 5760/L+\mu .
$$

This bound allows arbitrarily many marker occurrences per read.

Put $W=5761$. Divide the held-out sample into $k=u+2$ groups of $m$ reads. Let a group pass if its mean $z$ satisfies $Lm(z-1/H)^2\le64W$. Require a strict majority of passing groups. When $\mu=1/H$, Chebyshev bounds the failure probability of each group by $1/64$ for every $m\ge1$.

For $\mu\ne1/H$, the integer numerator of $c/h-1/H$ gives $\Delta=|\mu-1/H|\ge1/(hH)$. The variance is at most $W/L+\Delta$. If $m\ge512W h^2H^2/L$, the acceptance radius is at most $\Delta/2$. Chebyshev bounds group acceptance by

$$
\frac{4W}{mL\Delta^2}+\frac{4}{m\Delta}
\le\frac1{128}+\frac{L}{128W hH}\le\frac1{64}.
$$

In either case, a wrong majority outcome needs at least $k/2$ bad groups. Independence bounds its probability by $2^k(1/64)^{k/2}=2^{-2k}$. The algorithm uses the available group size from a fixed sample split. Since $H<4L/3$ and $h\ge L$, the sufficient total is $O(h^4u/L)$. The [kernel-checked noisy minimax lower bound](noisy5-lower-bound-assembly-lean-506.md) pays for this at $B>L$ and $h\le B$. On the gap-marker home class, appending this test to a count-one proposal preserves its original sample order. The remaining population equality is precisely $h=cH$.

## 2. Check the neighborhoods around the marker

Anchor the proposed word $g$ at its unique occurrence of $P$. Use cyclic indexing for $g$. Write $p=L-1-d$ and $b=L-1$. For each $j\in[-p,b]$ outside the marker offsets, test the clean event
$\{P\text{ matches at }s,\ S[s+j]\ne g[j]\}$.
For $j\ge0$, place the marker at the first legal translation in a read and query $j$. For $j<0$, place it at the last legal translation, with first coordinate $p$, and query $p+j$. In each case all coordinates lie in the read. Multiply the marker's inverse factors by $1-M(g[j],Y[\text{query coordinate}])$, where $M$ is the source inverse-channel entry. Distinct queried positions give the desired mean, a nonnegative integer multiple of $1/h$. The statistic has absolute value at most 16. The two marker products can be reused across all queries in a read.

On $m_{\rm win}$ fresh reads, set $A=u+\lceil\log_2(2L)\rceil+4$ and $e^2=512A/m_{\rm win}$. Accept if every empirical mean is at most $e$. If every population mean is zero, Hoeffding and the union bound over fewer than $2L$ queries bound rejection by $2^{-u-4}$. If a population mean is positive and $m_{\rm win}\ge2048h^2A$, then $e\le1/(2h)$. Hoeffding on that query alone bounds acceptance by $2^{-A}\le2^{-u-4}$. This sufficient size is $O(h^4u/L)$ since $A=O(Lu)$ and $h\ge L$.

### When exact agreement forces the correct word

Call an anchored marker eligible if it satisfies all of these checks.

- The candidate contains the marker exactly once.
- The two observed endpoint placements jointly cover at least one candidate period, so $H\le b+p+1$.
- For each proposed gap $D\in[p+1,H-1]$, there is a coordinate $j\in[D-p,b]$ such that $g[j]\ne g[j-D]$, with both indices interpreted modulo $H$.

The last condition directly compares the overlapping predictions from two marker occurrences spaced $D$ apart. For a one-letter marker it is vacuous at $H=L$. For $L<H<4L/3$ it holds for a one-letter marker if a second symbol occurs exactly once at a phase in $[H-L+1,L-1]$. That phase lies in every overlap for $L\le D<H$, and shifting it by $H-D$ gives a different phase.

**Claim.** If an eligible candidate has exact marker mass and all its neighborhood mismatch means vanish, then the primitive truth is a rotation of the candidate.

**Proof.** Exact marker mass gives $c\ge1$ and mean cyclic gap $h/c=H$ between the true marker starts. Every true occurrence has the prescribed letters at relative positions $[-p,b]$, including the marker offsets. If a consecutive gap satisfies $1\le D\le p$, the whole second marker is visible at offsets $D$ through $D+d$ in the first occurrence's prescribed neighborhood. This would put a second marker at the distinct phase $D$ in the candidate. If $p<D<H$, both neighborhoods prescribe the truth at every coordinate in $[D-p,b]$ relative to the first start. The overlap check supplies a disagreement between those prescriptions. Thus every gap is at least $H$ and their mean forces every gap to be $H$. Since $H\le b+p+1$, the neighborhoods cover every site between consecutive occurrences and prescribe the same period at each occurrence. The truth is a concatenation of $c$ copies of the candidate up to rotation. Primitivity forces $c=1$. The singleton-spectrum-fibre condition is not needed for this implication.

## 3. A one-letter marker on a periodic background

Suppose the candidate has a unique letter $a$ at phase zero and its remaining segment $g[1],\ldots,g[H-1]$ is a prefix of repetitions of a primitive block $U$ of length $1\le \ell\le L-1$. This can be checked by finding its least period in $[1,L-1]$. If the first $\ell$ letters had a shorter circular period dividing $\ell$, the entire segment would have that shorter period.

Alongside the one-letter neighborhood queries of Section 2, estimate the unconditional lag-$\ell$ mismatch mean. The inverse statistic is $1-\sum_{b\in\{A,C,G,T\}}M(b,Y[0])M(b,Y[\ell])$. Its absolute value is at most 16, and the candidate's mean $m_g$ is its cyclic lag-$\ell$ mismatch count divided by $H$. Require that the estimated mean minus $m_g$ is at most $e$. There are still fewer than $2L$ queries. The previous Hoeffding bounds apply with the same threshold and group size.

**Claim.** On the singleton-fibre promise, exact marker mass, zero endpoint mismatch means and a population lag-$\ell$ mean of at most $m_g$ imply that the true word is a rotation of the candidate.

**Proof.** Let $c$ be the true count of $a$. Exact mass gives $h=cH$. Zero endpoint mismatch means prescribe the $L-1$ letters before and after each $a$, and force every gap $D$ between consecutive occurrences to be at least $L$.

A lag-$\ell$ pair whose closed arc meets an $a$ sees exactly one $a$ on that arc. For each occurrence there are $\ell+1$ such pairs. Every pair contributes the same mismatch indicator as the corresponding pair around $a$ in the candidate, because both ends lie within the prescribed neighborhood of the occurrence. Thus the crossing pairs alone contribute exactly $m_g$ to the truth's mean: the candidate has zero mismatch on all other pairs by its periodic background, and the normalization is $c/h=1/H$. The population bound forces zero mismatches on every pair within an unmarked segment of the truth.

Each such segment is therefore $\ell$-periodic, with its first $\ell$ letters equal to $U$ by the left endpoint neighborhood. Its last $\ell$ letters must match the last $\ell$ letters of the candidate's background by the right endpoint neighborhood. Equality of these rotations of the primitive $U$ implies $D\equiv H\pmod\ell$ for each gap length $D$.

For each possible position of $a$ in a length-$L$ window, the truth has $c$ copies of the same window as the candidate, because no window contains two markers. The other windows between successive occurrences start on phases of $U$ with indices $0,\ldots,D-L-1$ relative to the first background letter in the gap. The lengths of these phase lists are all congruent to $H-L$ modulo $\ell$ and sum to $c(H-L)$. For each phase the sum of its counts across lists is exactly $c$ times its count in the candidate's list. Summing over phases gives equality of the unmarked-window multisets, so the complete length-$L$ spectrum of the truth equals that of $g^c$. The singleton-fibre promise makes the two words rotations. Primitivity forces $c=1$.

When the mass equality and endpoint equalities hold, the lag-mismatch excess is a nonnegative integer multiple of $1/h$. Hence a wrong word under these premises has an excess of at least $1/h$ and fails the one-sided test with the same high probability as a positive endpoint mismatch. This option includes a single exceptional letter in a constant background, where the neighborhood overlap test can fail for every short gap.

## 4. A branch that can abstain

Use a fixed three-way split into training, a mass check and a neighborhood check. On the training sample, run the [abstaining gap-marker branch](x9-branch-repair-506.md) at exponent $v=u+4$. Use the source discovery, denominator and recovery stages and abstain on their fallback paths. For the proposed word, enumerate marker patterns with at most three positions and span at most $\lfloor9L/10\rfloor$, in a fixed order. Use the first eligible marker, rotating the candidate to its sole occurrence. If none qualifies, try the one-letter periodic-background case of Section 3 in alphabet order. The validation marker may differ from the marker used to generate the proposal. Abstain if neither case applies or either held-out check at exponent $v$ fails. Otherwise emit the candidate with its literal sparse spectrum for the structural tag.

**Soundness.** For every benchmark truth, a wrong candidate fails at least one population check by the corresponding structural claim. Conditional on training, the corresponding held-out check rejects it with probability at least $1-2^{-u}$ at the stated sample sizes. If $h>L$, the noisy lower bound pays these sizes when $n\ge C N^*(B,L,2^{-u})$ for a universal $C$. Require $n\ge2^{34}L^3u$ before running the branch. For $h=L$ this ensures the sufficient held-out sizes whenever the branch runs, including when $B=L$.

**Completeness.** The home class consists of benchmark truths with $L<h<4L/3$ that have an eligible marker or satisfy the one-letter periodic-background condition. The source gap-marker stages recover the truth with probability at least $1-2^{-v}$ at their count-one sample bound. Candidate enumeration then finds a marker accepted by one of the two structural checks, even when the generator selected another marker. The population tests agree with the true word. The source error and the two validation errors sum to less than $2^{-u}$. The branch guard and all stage sizes are paid by the noisy minimax lower bound because $B\ge h>L$.

For explicit sample accounting, $n\ge 2^{34}h^4u/L$ suffices. Take the first two blocks of size $\lfloor n/3\rfloor$ and give the remaining reads to the third. Each block contains at least $n/4$ reads under this bound. The room required by the source training stages is at most $2^{30}L^3v$ by [the source sample envelope](long-read-branches-shared-verify-506.md#44-gap-elimination-markers-p-complete-only), with $v=u+4\le7u/3$. This bound uses the source block sizes even if discovery stops early. The mass block has $k=v+2\le3u$ groups, so each contains at least $n/(24u)$ reads. This is at least $512W h^2H^2/L$. For the last block, $A=v+\lceil\log_2(2L)\rceil+4\le4Lu$ for $u\ge3$ and $L\ge2$, so $n/4$ also exceeds $2048h^2A$. For $B>L$, one sufficient competitiveness factor is therefore $C=52500\cdot 2^{34}$.

**Work.** Each validation read costs $O(L)$ operations. There are $O(L^2)$ patterns of degree at most three. For each, scanning the proposed word determines its occurrence count in $O(L)$, and the direct overlap check costs at most $O(L^2)$. The periodic-background check uses at most $O(L^2)$ operations. The total deterministic candidate-check cost is $O(L^4)$, paid by the guard $n\ge2^{34}L^3u$. A fixed-alphabet trie forms the sparse literal spectrum in $O(HL)$. All comparisons can clear denominators and compare squares, checking the sign first for the one-sided neighborhood test. Inverse products have fixed denominators and the averaging adds only $q$ and the relevant sample size. The resulting integers require a fixed multiple of the input word width. As in the source, sample and confidence checks can saturate against $n$ before allocation. Overall work is $O(nL)$ on every input with $n\ge1$.

## 5. Certifying some full-read outputs at their original sample order

The same held-out tests can run even when the sample size is below the sufficient rejection threshold. Their true-candidate acceptance guarantees require only nonempty groups, so they can protect a full-read decoder without raising its $h=L$ sample order. The branch's existing fixed-length soundness handles wrong candidates at $h=L$. The larger minimax lower bound for $B>L$ pays for the tests' rejection guarantee when $h>L$.

Use the [R1 Eulerian branch](full-read-dispatch-506.md#32-theorem-a), the [unique-nine-mer alignment branch](full-read-bl-anchor-506.md#3-the-anchor-decoder-theorem-a), or the [balanced ACAG block branch](full-read-blocks-506.md#4-decoder-for-balanced-four-block-words). Run the chosen source at exponent $v=u+4$ on the first third of the data and require a non-fallback length-$L$ candidate. Require a unique contiguous marker of length $r\le9$, with $L\ge400$. Choose the shortest such marker, breaking ties by its letters. Use the next third for the mass test and the remainder for the neighborhood test. The marker is selected from the candidate, independently of the held-out data. If the marker satisfies the overlap condition of Section 2, the structural claim already applies. If it does not, add the tests below.

### A failed overlap supplies an exact lag test

Write $g$ with the unique marker at phase zero. Failure of the overlap test means that for some $s=L-D$ with $1\le s\le r-1$,

$$
g[j]=g[j+s]\qquad(r-s\le j\le L-1).
$$

Put $a=r-s$. Thus all cyclic lag-$s$ mismatches are in $[0,a-1]$, and the interval $[a,L+s-1]$ is $s$-periodic. Let $t$ be the length of the shortest primitive block whose repetitions form the $s$ letters $g[a],\ldots,g[r-1]$, so $t\mid s$. These quantities are determined by the candidate.

Use two additional types of held-out queries.

1. Compare the unconditional lag-$s$ mismatch mean with its candidate value, as in Section 3. The candidate has mismatches only in the marker prefix $[0,a-1]$.
2. Compute the leftmost and rightmost lag-$t$ mismatch phases $l$ and $b$ of the candidate, and put $w=b-l$. These phases lie in $[0,a-1]$ by $t$-periodicity on $[a,L+s-1]$. For each $D\in[L-r+1,L-1]$ with $D\equiv L\pmod t$, check that the population probability of two lag-$t$ mismatches at start distance $D-w$ is zero. This is a four-coordinate query at offsets $0,t,D-w,D-w+t$. Its inverse statistic is the product of the two inverse mismatch statistics from Section 3.

These tests use the same one-sided tolerance as the neighborhood queries. Since $g$ has a unique marker it is primitive, so shift by $t<L$ has at least one mismatch. A circular shift preserves letter counts and therefore cannot create exactly one mismatch. This gives $w\ge1$. The tested $D$ is at most $L-t$, so $D-w+t\le L-1$. Also $D-w>t$ because $L\ge400$ and $r\le9$, so all four coordinates are distinct and their inverse factors are unbiased. The test mean on the candidate is zero: two mismatches within the one cluster can be at start distance at most $w$ or at least $L-w$ cyclically, whereas $w<D-w<L-w$.

**Claim.** If mass and neighborhood equality hold and all these additional population checks pass, then $S$ is a rotation of $g$.

**Proof.** Let $c$ be the true marker count. Exact mass gives $h=cL$. The neighborhood checks make every true marker occurrence match the interval $[-(L-r),L-1]$ of the candidate. In particular no two consecutive occurrences can have gap $D\le L-r$: the entire second marker would be visible inside the first occurrence's right neighborhood. All gaps are therefore at least $L-r+1$.

For every occurrence, the lag-$s$ mismatch indicators on its first $a$ positions are exactly the candidate's indicators, since both coordinates of each comparison are in the marker. Those positions are disjoint across occurrences. The lag-$s$ mean check permits no additional mismatches, because the specified positions alone contribute the candidate mean after normalization by $c/h=1/L$. Between consecutive occurrences the segment at relative positions $a,\ldots,D+s-1$ is therefore $s$-periodic with the same first $s$ letters as the candidate, and hence is $t$-periodic. The $t$ letters immediately before the next occurrence match the candidate's last $t$ letters by the neighborhood checks. Both blocks lie in their respective periodic intervals. Equality of their rotations of the primitive length-$t$ block forces $D\equiv L\pmod t$.

It also follows that every true occurrence of the marker carries exactly the candidate's lag-$t$ mismatch cluster in its first $a$ positions, with no mismatches on the remaining positions before the next occurrence. For a short gap $D<L$, the rightmost mismatch in the first cluster and the leftmost in the next cluster then have start distance $D-w$. The corresponding pair query has mean at least $1/h$, contrary to the zero check. There are no short gaps, so the mean gap $L$ makes all gaps $L$. The right neighborhoods then spell $g$ after every marker. Primitivity gives $c=1$.

Under exact mass the excess in the lag-$s$ mean is either zero or at least $1/h$. The same positive gap holds for the paired mismatch queries. Along with the neighborhood queries there are at most $2L-2r+1+(r-1)<2L$ queries. The new statistics have magnitude at most $2^{10}$, so the neighborhood tail calculations with this bound also apply to them. On a correct length-$L$ proposal every target mean holds.

The following details make both sample regimes explicit.

- For a marker of degree $r\le9$ and span $r-1$, there are $q=L-r+1\ge L/9$ ordinary translations. The proof of Section 1 applies with each product bounded by $2^9$ and at most $9^2$ overlaps per product. Use $W'=729\cdot2^{18}+1$ in the mass test. At $H=L$ its group-size requirement for rejection is $m\ge512W'h^2L$.
- Each neighborhood statistic has magnitude at most $2^{10}$. Use $e^2=2^{21} A/m_{\rm win}$ with $A=v+\lceil\log_2(2L)\rceil+4$. The sufficient neighborhood rejection size is $m_{\rm win}\ge2^{23}h^2A$. No minimum rejection size is checked by the algorithm.
- Require $n\ge 2^{24}L(u+\lceil\log_2(2L)\rceil)$ to run the wrapper. This pays for all three source sample thresholds at exponent $v$ and gives nonempty held-out groups. On a correct full-read candidate, the two population tests hold, so the source and validation guarantees sum to error less than $2^{-u}$. The full-read home class for each wrapper is its entire source home class at $L\ge400$. Every primitive word in the Eulerian R1 class has a unique non-loop 9-mer. The alignment class has a unique 9-mer by definition. The ACAG block class has a unique 2-mer at the transition from the first A block to the C block.
- At true $h=L$, the source's slice soundness bounds wrong outputs before validation. The Eulerian branch has this guarantee because the exact full-read spectrum either has the required rigidity or it causes abstention. Use the audited slice guarantees of the [anchor branch](full-read-bl-anchor-506.md#4-the-anchor--11-tag-theorem-v) and the [block branch](full-read-blocks-506.md#52-what-is-proved-under-definition-p). At true $h>L$, a wrong candidate fails one population check by Section 2 or the lag-test claim, and $n\ge2^{44}h^4u/L$ pays for rejection. In fact the mass groups have at least $n/(24u)$ reads and the neighborhood block at least $n/4$. Use $A\le4Lu$, $k=v+2\le3u$ and $h\ge L$.
- One universal factor $2^{61}$ suffices for both parts of the promise interface. At every $B\ge L$, monotonicity and the full-read lower bound give $N^*(B,L,2^{-u})\ge10^{-8}L(u+\ln L)$. The wrapper's run threshold is at most $2^{25}L(u+\ln L)$. At $h>L$, the $B^4u/(52500 L)$ lower bound gives the required $2^{44}h^4u/L$ reads.

Compute the contiguous marker frequencies through order nine in $O(L)$ work with a fixed alphabet and order. Checking a selected marker requires only the cyclic mismatch lists at lags $1,\ldots,r-1$, also within $O(L)$. There are at most eight additional pair distances and they add constant work per validation read.

Each validation read takes $O(L)$ bounded-word work. Each wrapper can emit the structural tag after its own checks. A literal sparse spectrum takes $O(L^2)$ work, paid by the wrapper's run threshold.

**Examples.** The Eulerian wrapper keeps $A^{L-1}C$ throughout $L\ge400$, selecting the unique one-letter marker. Its [existing doubled wrong-length witness](full-read-length-guard-506.md#44-the-euler-branch-is-not-fully-p-sound) has the same marker mass but a pair of occurrences at distance less than $L$. A neighborhood mismatch rejects it. The existing tag-11 witness emits $A^9 C^{391}$ from the length-401 truth $A^9 C^{392}$. The emitted word has an eligible marker $A^9$: if a short gap corresponds to $s=L-D$ in $1,\ldots,8$, take $j=9-s$, where $g[j]$ is $A$ and $g[j+s]$ is $C$. Under the longer truth that marker's mass is $1/401$, while the candidate requires $1/400$. The ACAG witness from the [block-branch refutation](full-read-bl-guard-506.md) likewise has a unique $AC$ in both the length-1600 proposal and the length-1601 truth, so their masses are unequal. The structural arguments apply regardless of which unique marker the wrapper selects.

These repairs cover all three source home classes at $L\ge400$. The separate R1 alignment check has its home class within the Eulerian class in this range, so it needs no additional call. A full-read class without a unique contiguous marker still needs a separate argument.

## 6. A family outside the current selector's covered union

Let $X$ be a binary de Bruijn circle of order $t\ge8$ over $A,T$, cut at any phase, and put $g=CXGX$, $H=2(2^t+1)$, $L=H-1$. The two unique letters are opposite one another. The one-letter marker $C$ is eligible because $G$ is unique at phase $H/2\in[H-L+1,L-1]$. The word is primitive, and its own-length spectrum fibre is singleton. The spectrum specifies the count of $C$ and its two endpoint windows, whose union covers the circle. In particular this is a family of truths in the branch's home class.

This family lies in $L<h<6L/5$ with $L\ge400$. Of the [currently scheduled home classes](x9-word-soundness-506.md#62-unconditional-composition), only $W_{R1}$ can apply in this band. Opposite-phase windows have Hamming distance at most two, since the shift by $H/2$ exchanges only $C$ and $G$ in the full circle. This violates the $W_{R1}$ threshold $2L/5-1$. The new home class therefore reaches outside that union.

The example also has unbounded defects relative to every choice of background symbol. It escapes any fixed sparse-lag budget: for each $1\le p<t$, the cyclic shifts of $X$ by $p$ disagree at exactly $2^{t-1}$ positions, since the two binary coordinates are uniform on the set of length-$t$ windows. At most $p$ comparisons are lost to the cut in each copy, so the full word's distance at lag $p$ is at least $2(2^{t-1}-p)$. This grows without bound uniformly over any fixed finite lag range.

## 7. Selector accounting

Append the near-full branch and the three full-read wrappers to the five branches in [the current selector](x9-word-soundness-506.md#62-unconditional-composition) for $L\ge400$. These four calls use their own sample guards and the existing structural tag. Their soundness and completeness constants are at most $2^{61}$. The existing confidence conversion costs at most a factor 125, so $125\cdot2^{61}<2^{4148}$. With at most nine scheduled calls, the old exponent shift by four still bounds the sum of at most ten branch-error events by the target error. The composition proof therefore applies at the same sufficient sample factor on the old covered union together with the four new home classes. The branch count stays fixed and the work remains $O(nL)$.

This is an analytical selector extension for independent review. Exact aliases outside the structural cases and general full-read coverage outside the proved classes remain open.

Run [the finite verifier](verify_506_gap_marker_exact_mass.py) with Python 3. It checks the arithmetic and exhaustively tests the structural implication on small circular words. The general claims above are analytical.

# An independent validation step for separated near-copy aliases

Analytical proposal for [#506](https://github.com/ottojung/assemblyp1/issues/506), milestone 2, at exactly 5% symmetric substitutions. This validation step preserves the separated branch's home-class guarantee and rejects the explicit separated alias in [the preceding note](x9-alias-obstructions-506.md), even with arbitrarily many copies and a burst of up to 64 edited sites. The family includes adjacent swaps, which leave the one-symbol law identical to the base word's. The result applies to the family below. It does not establish full branch soundness.

## Validation rule

For a word $g$ returned by the [separated generator](separated-alignment-506.md#2-near-full-partial-reads-at-a-proposed-length), reserve independent validation reads. Use $r=u+4$ independent groups, each with three disjoint trials. A trial uses one anchor $R$ and $k$ test reads. Set $b=\lceil\log_2 L\rceil$ and $a=\lceil\sqrt{16 L b}\rceil$ as in the [length certificate](separated-length-certificate-506.md#2-a-length-certificate-from-one-unaligned-noisy-anchor). Use the same integer threshold $T=\lfloor (29/300)L+2a\rfloor$.

For coordinate $j$ and symbol $z$, use the statistic
\[
U_{j,z}(Y;R)=\mathbf 1\{\mathrm{Ham}_{-j}(R,Y)\le T\}\,M(z,Y_j).
\]
Here $\mathrm{Ham}_{-j}$ counts mismatches at all positions except $j$ and $M(z,y)$ is $59/56$ when $z=y$ and $-1/56$ otherwise. The tested coordinate is left out of the filter, so conditional on a clean start the indicator and $M(z,Y_j)$ concern independent substitutions. The latter has conditional mean $\mathbf 1\{\text{clean symbol at }j=z\}$.

For this fixed anchor compute the exact candidate means $\mu^g_{j,z}(R)=\mathbb E_{Y\sim P_g}U_{j,z}(Y;R)$, where $P_g$ is the uniform-start noisy length-$L$ law of $g$. A trial passes if every empirical mean differs from its candidate mean by at most $e$, where $e^2=8(b+10)/k$. Compare squared rational differences, so the algorithm uses no square-root or logarithm oracle. A group passes if all three trials pass. Emit only on an actual strict majority of passing groups. Likewise retain the generator's group words and verify an actual strict majority before attempting validation. This adds $O(g_H |g|)$ work to the generator, with $g_H$ its number of groups.

### Exact means and work bound

For a clean candidate window at start $s$, let $d$ be the number of clean-to-anchor disagreements with position $j$ omitted. The numerator of its acceptance probability is the sum of coefficients of degrees at most $T$ in
\[
(57+3x)^{L-1-d}(1+59x)^d
\]
over denominator $60^{L-1}$. Precompute this numerator for $0\le d\le L-1$. Build the first polynomial by multiplying by $57+3x$ in $O(L^2)$ small-integer additions and multiplications. Advance to the next polynomial by exact division by $57+3x$ and multiplication by $1+59x$. Descending coefficient division takes $O(L)$ small-integer operations per polynomial and is exact. Entries have $O(L)$ bits. The whole table costs $O(L^3)$ word operations using the conservative bound of $O(L)$ words per coefficient, and is shared across anchors.

For each candidate start $s$, compute its full clean-to-anchor distance once, then get each omitted distance by subtracting one mismatch bit. Add the corresponding acceptance numerator to the accumulator for the clean symbol at $j$. Divide by the common denominator $|g|\cdot60^{L-1}$. The $O(|g|L)$ lookup and addition operations cost $O(L^3)$ word operations per anchor since the generator proposes $|g|<6L/5$. A full noisy mismatch score per read likewise gives all omitted scores in $O(L)$ word operations. Empirical counts use the common factor $1/56$. Each squared comparison has $O(L+\log(nL))$-bit operands, so even grade-school arithmetic over all $4L$ tests per anchor costs $O(L^3)$ word operations. Confidence decoding and reservation products use saturated arithmetic against $n$. The validation guard reserves $n_{\rm val}\ge 3r(L^3+1)$ reads before doing any of this work and uses $k=\lfloor n_{\rm val}/(3r)\rfloor-1$. Together with the guarded generator, the worst-case word-RAM work is $O(nL)$ on every nonempty input.

### Preservation on the home class

Use one half of the reads for the source branch with exponent $v=u+3$ and the other half for validation. On the separated home class the source's completeness event gives an actual strict majority of true words and a correct certificate. Our additional checks keep those outputs. Conditional on a true candidate and any anchor, each statistic is in $[-2,2]$. Hoeffding with $e^2=8(b+10)/k$ gives at most $2\exp(-(b+10))$ error per test. The union bound over $4L$ tests is at most $1/128$ per trial, so a group fails with probability at most $3/128<1/16$. Independent validation groups amplify failure to at most $2^{-r}$, using the bound $2^r(1/16)^{r/2}$. The validation guard costs $O(L^3u)$ reads, which is paid by the same $B>L$ minimax lower bound as the source branch. The total risk is below $2^{-u}$ at the same sample scale up to an absolute constant.

## Rejection of a near-copy family

For any $L\ge16000$ and $L<H<6L/5$, take a word $X$ with minimum nontrivial circular Hamming distance $D(X)\ge2H/3$. Such a word exists at each $H$: in a uniform four-symbol word each shift distance has mean $3H/4$, and changing one symbol changes at most two mismatch indicators. Bounded differences and a union bound give probability at most $H\exp(-H/288)<1$ of missing the separation. The preceding note supplies an explicit $X$ at $L=16000,H=L+1$. For any $c\ge2$ set $S=X^{c-1}X'$, where $X'$ differs from $X$ at one or more sites contained in the first $w\le64$ phases. Write $h=cH$. The edits can include an adjacent swap of different letters, as for the explicit $X$. That preserves the single-coordinate noisy marginals because it preserves the circular symbol counts.

**Singleton fibre.** Affected spectrum vertices are the length-$(L-1)$ windows containing at least one edited site. Their starts form one contiguous interval from the first edited site minus $L-2$ through the last edited site. The intervals of starts covering successive sites overlap, since the sites lie within a span of at most 64. At different residues modulo $H$, all vertices remain distinct by the lower bound on $D(X)$ after truncation and up to 64 edits per window. At a fixed phase the original windows in $S$ are disjoint, as $L-1<H$. An edited coordinate shared at the same offset by two starts would require two edit sites a nonzero multiple of $H$ apart. The burst is shorter than $H$, so two affected vertices at that phase have disjoint nonempty sets of changed coordinates and cannot coincide with each other or the unedited vertex.

Consequently the consecutive affected vertices form one excursion with internal vertices unique across the whole graph. Its entry and exit are unedited vertices. Rotate an Euler tour to start with the excursion's unique entry edge. The excursion is forced, and after taking it only unedited edges remain. From any unedited vertex among those remaining edges, only one successor phase is possible, with parallel copies of identical edges giving the same spelling. This proves that the fibre is a singleton. The unique entry edge proves primitivity.

For length-$L$ reads, the affected start interval has length at most $L+w-1<2H$. Thus at each phase at most two of the $c$ clean windows differ from the unedited $X$ window. For the one-edit and adjacent-swap examples, at most one differs and the exact identity $P_S=(1-1/c)P_X+(1/c)P_{X'}$ holds. The proof below uses the more general bound of two.

### What the source stages can emit

The length test still accepts the $c$ near starts of the anchor's phase with high probability and rejects all other phases. The near distance is at most 128, the far distance is at least $D(X)-(H-L)-128\ge3L/5-128$, and the good-anchor event uses at most $3H$ distinct windows, independent of $c$.

For the numerical bounds, $b/L\le1/1024$: this holds directly at $b=14$, and for $b\ge15$ the ratio is at most $b/2^{b-1}\le15/2^{14}$. Thus $1894\le a\le L/8+1$. The near score margin is $(2-\lambda)a-128\lambda^2-1\ge a$ even with integer flooring. The far score margin, even after one omitted coordinate, satisfies
\[
\lambda^2(3L/5-128)-(2+\lambda)a-1\ge a,
\]
by substituting $a\le L/8+1$ and checking the resulting linear inequality for $L\ge16000$. Consequently either comparison error is at most $\eta=2^{-32b}$. Good-anchor failure is at most $6H\eta$. The acceptance probability differs from $1/H$ by at most $\eta$. The Chebyshev and rounding argument of the preceding note applies, with $128H^3/(2^{18}L^3)<1/1024$. In particular certification error is below $1/512$ per group. The source's $v+2$ groups certify $H$ by strict majority with failure at most $2^{-(v+2)}$.

At the reported length $H$, the oracle placement puts reads at their actual base phases relative to the anchor. The correct placement has at most 128 clean mismatches in its overlap. A wrong placement has at least $D(X)-2(H-L)-128\ge H/3-128$, after omitting the unobserved positions and allowing up to 128 edits between the two windows. The overlap has size at least $2L-H>2H/3$. At threshold $p_0+1/8$ for the mismatch fraction, both margins exceed $1/10$. The within-overlap noisy indicators are independent after fixing the latent starts. The probability of any wrong placement in one group of $m=96b_H$ further reads, where $b_H=\lceil\log_2 H\rceil$ is at most $mH\exp(-H/75)$ by a union bound over comparisons and shifts.

Under oracle placement, at every unedited coordinate the probability of a covered correct letter is at least $19/24$. At an edited coordinate the probability of a covered letter in the allowed pair is at least $29/36$. More than two thirds in the allowed pair forces the plurality to belong to that pair. Hoeffding and a union bound over all tested coordinates give per-group failure at most
\[
mH\exp(-H/75)+H\exp(-2m(19/24-1/2)^2)+64\exp(-2m(29/36-2/3)^2)<2^{-2b_H-2}.
\]
Here $H\ge1024b_H$, so the three terms are bounded by $96b_H\,2^{-12b_H}$, $2^{-15b_H}$ and $64\,2^{-3b_H}$, respectively. Their sum is below $2^{-2b_H-2}$ for $b_H\ge14$. Hence if the generator emits with an actual strict majority, its result belongs to the set of base words with an allowed allele at each edited site, except with probability at most $2^{-(v+2)}$. The union over bad-group subsets is at most $2^{-b_H g_H}$ for the source's $g_H=\lceil(v+2)/b_H\rceil$. This conclusion allows a mixture of alleles from the two words. It requires no assumption about which allele wins at a particular edit.

### A held-out separating moment

Fix any possible candidate $g$ in that set, rotating it to the phases of $X$. If $g$ differs from $X$, pick an edited site where it uses the changed allele $z$. Otherwise pick any edited site and its changed allele. A uniform anchor phase sees that site with probability $L/H$. Condition on such a phase and write $j$ for its index within the anchor. The good-anchor event over the distinct clean windows of $S$, the windows of $X$, and the candidate's windows fails with probability at most $8H\eta$. The number of windows in this union is at most $4H$: at most two edited windows plus the unedited window and the candidate window per phase. Omitting $j$ changes the expected score by at most one and keeps both comparison margins at least $a$. For these clean windows the filter therefore accepts the anchor phase with probability at least $1-\eta$ and other phases with probability at most $\eta$, with the same $\eta=2^{-32b}$.

At the anchor phase, exactly one of the truth's $c$ starts sees the edited symbol $z$ at coordinate $j$. If $g=X$, the contribution to the moment before dividing by $H$ increases from zero under $g$ to at least $(1-\eta)/c$ under the truth. At each other phase, only the at most two affected windows can contribute a difference. Each difference is at most $\eta$ in magnitude, because both comparison probabilities belong to $[0,\eta]$. Hence
\[
\mu^S_{j,z}-\mu^g_{j,z}\ge \frac{1-(2H-1)\eta}{cH}\ge \frac1{2cH}.
\]
If $g$ uses the edited allele, its anchor-phase contribution is at least $1-\eta$ and the truth's is at most $1/c$. Each other phase can reduce the gap by at most $\eta$, so
\[
\mu^g_{j,z}-\mu^S_{j,z}\ge \frac{1-1/c-H\eta}{H}\ge \frac1{2cH}.
\]
The latter inequality uses $c\ge2$ and $H\eta<1/4$.

If $k\ge512(cH)^2(b+10)$ then $e\le1/(8cH)$, so the held-out concentration event makes each good covering anchor reject the candidate. Each trial passes incorrectly with probability at most $1-L/H+8H\eta+1/128<1/4$. The three trials use disjoint data, so a group passes incorrectly with probability at most $1/64$. A strict majority passes with probability at most $2^{-r}$. Together with the source stages' failure bounds, the probability of any wrong verified emission on this family is below $2^{-u}$.

The estimator only uses $n,L,u$ and the reads. The unknown $c$ appears in the sufficient-sample analysis, where $O(u(L^3+h^2(\log L+1)))$ reads suffice. Since $B\ge h>L$ and $\log L=O(L)$, this is $O(B^4u/L)$, and the [uniform noisy lower bound](noisy5-lower-bound-assembly-lean-506.md) pays it. The arbitrary-truth separation of these statistics from every wrong emitted candidate remains an open requirement for a general soundness proof.

The companion checker compares the exact mean calculation with a direct enumeration of small noisy read laws, verifies the adjacent-swap mixture identity and the rooted excursion argument on small circular words, and checks the numerical margins above. No new Lean result is claimed.

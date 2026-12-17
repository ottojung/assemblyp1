# O3 — the exact marked bordered-lag lemma on singleton fibres

Analytical proof, pending independent audit. Under the exact
[bordered lag lemma](x10-o3-words-506.md) hypotheses and the all-words
singleton-fibre promise, the marker multiplicity is one and the truth
is a rotation of the candidate. The proof uses all labelled pair
counts below the read length and works for any finite alphabet.

## 1. A singleton fibre permits at most two marker-to-marker words

Assume `S` satisfies `(a)` and `(b)` with `c` marker starts,
and spectrum fibres consist of all same-length circular words.
List the words read between consecutive marker starts, including the
letter at the first start and excluding the letter of the next start.
Call these the segments. Every marker start has the same
length-`L` prefix by WORDS-ARC and `m >= L`.

Construct the directed graph whose edges are length-`L` windows
from `S`, directed from their length-`(L-1)` prefix to their
length-`(L-1)` suffix. The circular walk splits at marker starts.
All pieces begin and end at the same vertex. Any permutation of the
pieces is a closed walk using the same edges with the same
multiplicities, and spells a same-length circular word with the same
spectrum. The first letters of the edges in each piece spell exactly
its original segment, even if the piece is shorter than `L`.

A marker is a property of the outgoing length-`L` edge because its
span is less than `L`. Thus the new circular word has the marker at
exactly the boundaries of the permuted pieces. If two orders of the
segment words are inequivalent as circular sequences, the resulting
circular words cannot be rotations. Indeed a rotation must send a
marker start to a marker start, where the subsequent segment words
and boundaries determine the circular sequence.

A multiset with three or more distinct types has at least two
different circular orders. To see this, place each type in a
contiguous block and reverse the cyclic orientation of the distinct
blocks. If there are exactly two types and both occur at least
twice, compare the two-block order with an order that has two runs
of each type. Therefore a singleton fibre permits one segment type,
or exactly two types with one occurring once.

The mean segment length is `m`. When all lengths are `m`, all
segments are `w` by WORDS-ARC, so `S=w^c` and primitivity rules
out `c>1`. Otherwise there must be both a short and a long type.
There is no segment of length `m`. Write the two lengths as
`d=m-G` and `m+E`, and their multiplicities as `r` and `t`.
Then `rG=tE` and `min(r,t)=1`. By the
[marker overlap bound](x10-o3-two-arc-closure-506.md#1-marker-uniqueness-bounds-the-overlap),
`G<L` and `w` has linear period `d`. Write `p` for the
periodic extension of `w[:d]`.

## 2. Lag G determines every gap, including unequal lengths

This count applies whenever all overlaps have the common length
`G<L`. Join the chains of starts spaced by `d` into long
prefix blocks `p[:m+kd]`. Let `X=p[:G]` and let a positive
gap have length `E`. At lag `G` the internal mismatches of
the long blocks already account for the entire reference count
of `w^c`. This is the internal count in
[the equal-deviation argument](x10-o3-two-arc-closure-506.md#4-any-number-of-anchors-with-equal-sized-deviations),
which does not use the gap length. All pairs involving gaps, and
all pairs passing across a gap, must therefore match.

If `E >= G`, the incoming pairs fix the first `G` gap letters
to `X`, the internal pairs force linear period `G`, and the
outgoing pairs fix the last `G` letters to `X` again. Hence the
gap is a prefix of repeated `X` and rotation of `X` by `E`
fixes `X`. If `E < G`, the incoming pairs fix the entire gap
to `p[:E]`. The outgoing gap pairs require
`X[i]=X[G-E+i]` for `0 <= i < E`. The pairs crossing the gap
from the preceding long block directly to the next require
`X[i]=X[i-E]` for `E <= i < G`. Together these again assert that
rotation of `X` by `E` fixes `X`.

Thus the gap consists of copies of the least circular-period root
of `X`, and its length is a multiple of that root length. In
particular if `t=1` the gap is `X^r`, because `E=rG`.
If `r=1` then `E=G/t`, `X=(p[:E])^t` and every gap
equals `p[:E]`.

## 3. Gaps whose lengths are multiples of G are excluded

After Section 2, split each gap of length `kG` into `k` blocks
`X`. The resulting circular word is a concatenation of `c`
prefixes of `p`, each of length at least `G` and congruent to
`m` modulo `d`. This includes arbitrarily many adjacent blocks
of length `G`. If `p[i+m]=p[i]` for all `i`, all junctions
preserve phase and the spectrum equals that of `w^c`. Otherwise
let `a,b` be the first visible phase differences to the right
and left as in [the two-arc proof](x10-o3-two-arc-closure-506.md#3-equality-of-all-labelled-lag-counts-forces-spectrum-equality).

Here is the extension of the signed window tally to any number of
junctions. For a fixed window crossing `k` junctions, in order,
write `R_0,...,R_k` for the periodic extensions of the runs it
meets and `W_j` for the single-junction window using `R_{j-1}`
before junction `j` and `R_j` from then on. The tally from
unbroken periodic prefixes and one-junction starts counts
`sum_j f(W_j) - sum_{0<i<k} f(R_i)` for this start. The
subtracted terms are exactly the pure periodic virtual starts on
the intermediate runs; the first run supplies the real start.
A window crossing no junction is counted normally. Over all starts
the tally equals that of `w^c`, since run lengths have the same
residue, sum and count as for `w^c`.

A junction at coordinate `u` first changes the right extension at
`u+a` and most recently changes the left extension at `u-b`.
For a window with left endpoint `x` and right endpoint `y`, call
it left-active if `x<=u-b` and right-active if `y>=u+a`.
Activity refers to each junction separately.

If `y-x<G+a+b`, no left-active junction can precede a right-active
one. Choose a junction such that all earlier ones are left-inactive
and all later ones right-inactive. For each earlier junction,
`W_j=R_j` on the window, and for each later one `W_j=R_{j-1}`.
Those terms cancel in the tally. The actual window equals the single
window at the chosen junction, since each earlier or later change
is invisible on its replaced side. The tally is exact.

For span `G+a+b`, the only failure of that cancellation can come
from a pair of consecutive junctions exactly `G` apart, with
endpoints `u-b` and `u+G+a`. Such a pair is unique for that
start. Earlier junctions are all left-inactive and later ones
right-inactive. After their terms cancel, the two-junction correction
of the two-arc proof remains. The labelled endpoint pair chosen
there gives the same nonzero product at every short block. Since
there is at least one short block, the sum is nonzero.

It follows that the lag equations force `L <= G+a+b`, or else
the separating lag is less than `L`. In that range the tally is
exact for every length-`L` word indicator. The spectrum equals
that of `w^c`, ruling out a primitive singleton fibre. In
particular this closes `t=1` for any `r`, without a bound on
the number of adjacent short blocks.

## 4. The one-overlap family

A possible primitive singleton-fibre counterexample must therefore
have `r=1`, `t=c-1>=2`, `G=tE`, `X=(p[:E])^t`, and,
up to rotation,

```text
S = p[:d] (w p[:E])^t,     T = w^(t+1).
```

Let `q` be the least period of `p`. If `q | m` then the
reference is globally `q`-periodic, and equality at lag `q<L`
forces periodicity of `S`, with the anchored copy fixing the phase.
Here `q <= m/2 < L` since `q | d` and `0<d<m).
If `q ∤ m`, no lag `G+jq<L` with `j>=1` is possible under
the lag equations. To see this, at that lag the internal starts
in long prefix blocks alone give `j A_q` more mismatches than the
entire reference, where
`A_q=sum_{i=0}^{q-1}[p[i]!=p[i+m]]>0`. Indeed, if there are
`c-1` long blocks of total length `cm-G`, the count of internal
starts exceeds the reference internal count by `jq`. All lengths
of internal intervals are divisible by `q`, and reference crossing
pairs match because the lag is congruent to `m` modulo `q`.
So any residual instance has `G < L <= G+q`.

The next section rules out this family without the additional
least-period bounds.

## 5. The two periodic backgrounds in the one-overlap family

Put `z=p[:E]` and let `Z` be its bi-infinite periodic extension.
Thus `p` and `Z` agree at `0,...,G-1`. For `B=G,G+E`,
let `C_B` denote the circular word `p[:d] Z[:B]`. In particular
`C_G=w` and `C_{G+E}=wz`. For any observable `f` on windows of
width `W <= m`, write `F(X)` for its sum over circular starts
in `X`, reading periodically if `W>|X|`. The family in Section 4
satisfies

```text
F(S) - F(T) = F(p[:d]) + t F(C_{G+E}) - (t+1) F(C_G).
```

Indeed `S` is `C_{G+E}^t` with an extra length-`d` period of
`p` before one long `p` block. Relative to `C_{G+E}^t`, every
one-junction tally stays unchanged and the periodic interior grows
by exactly one period. The two-junction corrections also stay
unchanged: the inserted period cannot change the phase of a
junction and, as shown below, the correction across any length-`d`
or longer `p` block is zero for `W<=m`.

For clarity, the signed tally used here first counts each start as
if its block continued periodically. For each junction it adds,
at each of the preceding `W-1` virtual starts, the one-junction
window minus the unbroken window of the left block. A start
crossing one junction is then counted exactly. If it crosses two,
the correction is the true two-junction window minus the two
one-junction windows plus the periodic window of the middle block.
No window of width at most `m=d+G` can cross three junctions in
any of the words here. That would require both a full `p` block
and a full `Z` block plus one letter on each side.

The correction across a full `p` block is zero. The right
junction of such a block compares the continuation `p[i]` with
`Z[i]`, which agree for the first `G` positions. The window would
need one letter before the block, all at least `d` letters of
the block and at least `G+1` letters after it to see a change at
both ends. This exceeds `m`.

For the correction across a `Z` block of length `B`, put its
junctions at 0 and `B`. Write `I_B(f)` for the sum of the
two-junction corrections at those starts. The left exterior
letters are `p[x]`, the middle letters are `Z[x]`, and the
right exterior letters are `p[x-B]`. At the second junction
`Z[x]=Z[x-B]` since `E|B`. Let `J(f)` sum the two
single-junction tally corrections for `p→Z` and `Z→p`.
These depend only on the phases, which are the same for both
values of `B`. Define `I_0(f)` by the same two-junction
formula with both junctions at zero. The true window then is
pure `p`; the pure middle window is `Z`. Term by term the
sum of the two nominal junction additions is `-I_0(f)`, so
`J(f)=-I_0(f)`.

We have proved the following identity, after cancelling the pure
periodic contributions of the `p` blocks and the `Z` blocks:

```text
F(S) - F(T) = I_0(f) + t I_{G+E}(f) - (t+1) I_G(f).
```

If `p=Z` all three corrections vanish. Otherwise let `a_0`
be the first nonnegative position of disagreement of `p,Z`,
and `-b_0` their last negative position of disagreement.
These exist on both sides by periodicity, and `a_0>=G`.
For a correction at length `B` to be nonzero a window must
see a disagreement at or before `-b_0` and at or after
`B+a_0`. Thus `I_B` vanishes at spans below
`B+a_0+b_0`. At span `a_0+b_0`, exactly one start can
contribute to `I_0`. For an indicator of endpoint labels
chosen to distinguish the letters of `p,Z` at the two
endpoints, its contribution is the product of the two
nonzero indicator differences. The other two corrections are
zero at that span because `G>0`.

Consequently, if `a_0+b_0<L`, the labelled lag count at
`a_0+b_0` differs, a contradiction. Otherwise all three
corrections vanish on length-`L` windows, so the spectra
agree. This also excludes the one-overlap family under the
primitive singleton-fibre promise.

## 6. Consequence and finite verification

All cases with `c>1` contradict the primitive singleton-fibre
promise. With `c=1`, WORDS-ARC gives `|S|=m` and `S` is a
rotation of `g`. The proof needs only a unique marker of span
less than `L`. The estimator-level application and independent
audit remain separate obligations on O3.

The [finite scan](verify_506_x10_o3_marker_tiles.py) checks both
single-gap and single-overlap shapes over all binary periods given
by words of length `d<=11`, `1<=G<=2d`, and `3<=c<=6`, plus
a seeded wider sample. It discards phase and span cases excluded
above. For each of 303,522 remaining candidates it tests the lag
conditions through the largest possible qualifying width, reducing
that width to the first differing lag when necessary. There are
17,159 lag-valid candidates and none has a different spectrum at its
largest qualifying width. Equality at that width implies equality
at each smaller width by prefix marginalization. These are finite
checks, not a proof for the family.


## 7. Applying the lemma to the feasible-span verifier

The exact reduction also handles the cyclic representatives in
[VERIFY_ext*](x10-o3-arc-506.md). This requires tracking where the
extension was measured on a truth of length `h`, which may differ
from the candidate length `m`.

Write `a=m-L` and suppose `a+span(P)<L`, as in that verifier.
For extensions at candidate offsets `x<L`, the single-placement
statistic measures the extension at offset `x` from a true marker.
For `x>=L`, the rotated representative instead measures the
letter at offset `x-m` from a true marker. The latter offset is
not interchangeable with `x` on a truth of length `h`.
Together these measured offsets are exactly the interval
`[-a,L)` of length `m`. Move the arc start from the marker to
`-a` relative to it. The new marker has offsets
`a+d_i`, all in `[0,L)`, and the candidate arc is now
`g[L:m] g[:L]` in the original marker-anchored coordinates.
The exact proof above uses only that the marker offsets lie in
`[0,L)`; it does not require a label at offset zero.
The tested extension identities are exactly WORDS-ARC for the
shifted marker, and rotating the candidate leaves its own
lag frequencies unchanged.

For a truth of length `h<=Bcap`, the marker error bound strictly
below `1/(m Bcap)` implies the exact identity: multiply
`|count_S(P)/h-1/m|` by `mh` to bound the integer
`|m count_S(P)-h|` by a number below one. Hence `h=cm`.
Each extension or labelled lag frequency difference, multiplied
by `h`, is then an integer. A true error strictly below
`1/Bcap` makes it zero. Thus, on the simultaneous accuracy event,
the proposed pair tests at all lags below `L`, together with the
existing marker and feasible-span extension tests, imply exact
rotation equality without the anchored-unbordered check.

This is a deterministic soundness implication on an accuracy event.
The branch still needs an end-to-end audit of concentration, sample
competitiveness, runtime and coverage of truths outside the
feasible-span marker class.


The added pair tests themselves fit the existing high-sample gate.
For `1 <= s < L` and each ordered label pair `(alpha,beta)`,
use the fixed placement product
`M(alpha,Y[0]) M(beta,Y[s])`; at lag zero use the single-letter
inverse-channel statistics for diagonal labels and zero for the
others. These are unbiased for the corresponding true frequencies.
Their absolute values are below `9/8` at 5% symmetric
substitution. Hoeffding's inequality and a union bound give
probability at most

```text
32 L exp(-n / (162 Bcap^2))
```

that any one of the at most `16L` means differs by more than
`1/(8Bcap)` from its true value. The bound is independent of the
candidate. From `64 Bcap^4 u <= nL` and the existing gate
`n >= 10^6 L^2 u` we get
`n/Bcap^2 >= 8000 sqrt(L) u`. Hence the probability is below
`2^-u` for `L >= 400, u >= 3`. The pair tests can use the same
`1/(8Bcap)` acceptance tolerance. Combining this event with
the marker and extension events requires the usual confidence split.

Computing the sums costs `O(nL)` with fixed-denominator
inverse-channel scores. Computing candidate frequencies by direct
circular pairs costs `O(mL)`, also `O(nL)` at the stated gate.
This accounts for the added tests, not the sample competitiveness
or coverage of the entire O3 branch.

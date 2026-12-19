# O3 — the exact bordered-lag lemma for two marked occurrences

Analytical proof, pending independent audit. This discharges the `c = 2`
case of the exact [all-words bordered lag lemma](x10-o3-words-506.md) for
every finite alphabet, including the project's four-letter alphabet.
It also covers any number of marker starts when every nonzero spacing
deviation from `m` has the same magnitude. Other spacing patterns and
the full O3 obligation remain open.

## Statement

Let `g` be circular of length `m >= L` and let `P` be a labelled
pattern with offsets `0 = d_1 < ... < d_r = s_P < L`. Suppose
`count_g(P) = 1`. Let `S` be circular of length `2m` and assume the
exact multiplicity, marker-extension and all-labelled-pair lag identities
`(a)`, `(b)` and `(lag)` in
[WORDS-ARC](x10-o3-words-506.md#22-lemma-words-arc-the-arcs-are-full).
Then

```text
spectrum_L(S) = 2 spectrum_L(g).
```

Thus `S` cannot be both primitive and singleton-fibre under the
all-words convention of #506. The proof needs only `s_P < L`; the
project's tighter span and marker-size constraints imply this.

## 1. Marker uniqueness bounds the overlap

By WORDS-ARC the two marker starts anchor full copies of
`w = rot_theta(g)`, where `theta` is the unique marker start in
`g`. Choose the shorter directed distance `d` between those starts
and rotate `S` to put them at 0 and `d`. If `d=m`, the copies tile
and the result follows. Otherwise put `G=m-d>0`. The
[two-arc normal form](x10-o3-twoarc-506.md#21-theorem-two-arc-class-proved-here)
gives the linear period `d` of `w` and the representation
`S = w w[G:m] z`, with gap length `G`. Write `p` for the periodic
extension of `w[:d]`, so `w w[G:m] = p[:m+d]`.

If `G > s_P`, each marker offset `x` has `0 <= x < G), so
`d+x < m` and `w[d+x] = w[x]`. The marker would occur in the
circular word `w` both at 0 and at `d`, contrary to uniqueness.
Thus

```text
1 <= G <= s_P < L.
```

This argument uses an anchored copy of `w` and its unique marker.
A cyclic rotation of `w` with no corresponding rotation of the
arc starts cannot be used in this argument. More generally any
overlap of length `G` between consecutive starts of identical
marker-anchored arcs obeys this bound when the directed separation is
less than `m`. The bound applies without the lag or fibre assumptions.

## 2. The lag equal to the overlap fixes the gap

Let `T = w w`, and let `M_X(s)` count positions in circular `X`
whose letters at distance `s` differ. At `s=G`,

```text
M_S(G) - M_T(G) = 2 Hamming(z, p[:G]).
```

This is the `j=0` case of the
[mismatch identity](x10-o3-rotation-spectrum-506.md#2-a-mismatch-identity-for-arbitrary-gaps).
Here is a direct count. Take `A = sum_{i=0}^{d-1} [p[i] != p[i+G]]`.
In each copy of `w` in `T`, starts `[0,d)` contribute `A`.
Starts `[d,m)` cross the seam and contribute zero because the target
phase is `x-d`. Thus `M_T(G)=2A`. In `S`, starts `[0,2d)`
contribute `2A`. Starts `2d+t` with `0<=t<G` pair `p[t]`
with `z[t]`. Starts `m+d+t` pair `z[t]` back with `p[t]`
after wrapping. These intervals partition all starts and give the
identity. It holds for any gap and does not need `m >= 2d`.

The lag condition gives `M_S(G)=M_T(G)` because `G<L` and
mismatches are the sum of the counts for distinct letters. Hence
`z=p[:G]` for every alphabet. In the binary equal-letter-count case
this is exactly `D_G = -Hamming(z,p[:G])`, settling the proposed
extension in [PREF-EXT](x10-o3-crot-506.md#4-regime-g--l-the-one-lag-identity-and-the-high-lag-equivalence).

## 3. Equality of all labelled lag counts forces spectrum equality

We now have `S = p[:m+d] p[:G]` and `T = p[:m] p[:m]`.
All prefix lengths are congruent modulo the period `d`.
Apply the [two-junction window identity](x10-o3-rotation-spectrum-506.md#3-the-two-matching-phases-and-their-first-visible-interaction)
with `ell=G`, `q=d` and `rho=m mod d`. Its exact signed
window-sum equality is alphabet-independent.

If `p[i+rho] = p[i]` for every `i`, each term in the correction
vanishes. Otherwise let `a` be the least `i>=0` with
`p[i+rho] != p[i]` and `b` the least `i>=1` with
`p[-i+rho] != p[-i]`. Both are finite. When `L <= G+a+b`, no
length-`L` window contributing to the correction reaches both a left
and a right change, so all terms cancel for every word indicator.
Thus the spectra agree.

If `L > G+a+b`, set `s=G+a+b` and use windows of length `s+1`.
Exactly one start, `-b`, reaches both changes. Choose labels
`alpha` and `beta` distinguishing the left and right phases at the
two endpoints. For the indicator of endpoint labels
`(alpha,beta)`, the correction factors as

```text
([p[-b+rho] = alpha] - [p[-b] = alpha])
  * ([p[a] = beta] - [p[a+rho] = beta]).
```

Both factors are nonzero. This contradicts the labelled-pair identity at
`s<L`. This proves spectrum equality, including for alphabets larger
than binary. Since `T` is a legal same-length rival to `S`, a singleton
fibre would make `S` a rotation of `T`, which has period `m`.

## 4. Any number of anchors with equal-sized deviations

Let there be `c >= 2` marker starts in a circle of length `cm`.
Suppose that for some `G>0` every directed spacing between consecutive
starts belongs to `{m-G,m,m+G}`. Then the same conclusion holds with
`c spectrum_L(g)` in place of `2 spectrum_L(g)`.

If all spacings are `m`, the marker arcs tile. Otherwise their sum
implies equal positive numbers `r` of overlaps and gaps. Apply
Section 1 to any overlap. It gives `G <= s_P < L`, and the anchor
word has linear period `d=m-G`. A maximal chain of `k+1` copies
joined at spacing `d` spells `p[:m+kd]`. Cuts at spacings `m` and
`m+G` partition `S` into long prefix blocks, with a gap of length
`G` at each `m+G` spacing. Such a cut exists since `r>0`.
There are no adjacent gap blocks.

At lag `G`, a long block `p[:m+kd]` has `(k+1)d` internal
starts and contributes `(k+1)A` mismatches with the notation of
Section 2. Across a seam with no gap the phase changes by a multiple
of `d`, giving zero mismatches. Each gap contributes two Hamming
distances from its content to `p[:G]` exactly as in Section 2.
Since `sum(k+1)=c` over the long blocks, the reference
`T=w^c` has the same `cA` internal mismatches. Hence the lag identity
forces every gap to equal `p[:G]`.

All blocks of `S` are now prefixes with lengths congruent to `m`
modulo `d`. There are exactly `c` blocks, since joining the
overlaps removes `r` and filling the gaps adds `r`. Use the signed
prefix-and-junction tally from Section 3. Its unbroken prefix sums
and one-junction terms match those of `T`, since the numbers and total
lengths of blocks match. With `W <= L <= m`, the only windows crossing
two junctions straddle an isolated short block of length `G`, because
every other block has length at least `m`. There are `r` identical
copies of the two-junction correction. If `L > G+a+b`, the separating
pair count from Section 3 has that correction multiplied by `r`
and is still nonzero, a contradiction. In every remaining case the
length-`L` spectra agree.

## 5. The unanchored normal form is genuinely weaker

The marker restriction is essential when interpreting a normal-form
census. There is a primitive binary example with equal lag counts
and a different spectrum at `m=34`, `L=29`, `d=4`, `G=30`.
Use `p=(0110)^infinity` and swap the first two letters of the gap
`p[:30]`. Take

```text
S = p[:38] 10 p[2:30]
T = p[:34] p[:34].
```

Direct circular counts verify equal letter counts and
`n11(S,s)=n11(T,s)` at every `1 <= s < 29`, hence all labelled
binary pair counts agree. The count of `0011` in the circular
4-spectrum differs by one. Therefore the length-29 spectra differ as
well, by prefix marginalization. The gap is not a rotation of
`p[:30]`. An explicit same-length fibre rival is
`p[:34] 10 p[2:34]`. Direct counts verify that it has the same
length-29 spectrum as `S` and is not a rotation of `S`.

This refutes spectrum equality from the unanchored two-arc normal
form plus the lag equations alone, including when the long overlap
is present. It does not refute the marked statement. Exhausting all
260 count-one markers of `g=p[:34]` on at most three offsets and
span at most `floor(19*29/20)` finds none that satisfy both `(a)`
and `(b)` for this example.

## Verification and remaining scope

Run [the finite checker](verify_506_x10_o3_two_arc_closure.py) from
the repository root. It checks the alphabet-independent mismatch
and spectrum claims on bounded examples and the complete marker
enumeration for the explicit unanchored witness. The analytical
argument above handles arbitrary sizes.

The remaining cases have at least two distinct nonzero spacing
deviations in magnitude. Every positive overlap is bounded by the
marker span. The common-lag mismatch sum above uses the equal size
of the gaps and overlaps. No estimator, runtime guarantee, or #506
milestone is claimed here.

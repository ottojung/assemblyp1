# Clean length-blind competitiveness across all read-length regimes

Date: 2026-12-07. Issue #506. Analytical extension of the
[clean rate proof](unknown-length-minimax-506.md) and
[finite-list selector](unknown-length-competitiveness-506.md).
**Superseded for the clean problem by the sharper direct analytical proof
in [clean-sharp-all-lengths-506.md](clean-sharp-all-lengths-506.md).**
Retained because the two-read generator and polynomial-size finite-list
selector extension are useful independently. This note alone does not
give a sharp explicit rate in the whole near-full-length interval.

## Result

There is one randomized polynomial-time, length-blind estimator A for
clean reads, taking the observed reads and confidence δ only, such that
for every \(B\ge L\ge2\) and \(0<\delta\le1/8\),
\[
 n\ge C N^*(B,L,0,\delta)
 \Longrightarrow
 \max_{S\in\mathcal C(B,L)}P_S[A\not\sim S]\le\delta,
\]
where C is an absolute constant. The unrestricted benchmark may know B,
while A receives neither B nor G. The cases B=L and B=L+1 have explicit
sharp sample orders 1 and \(\Theta(L\log(1/\delta))\), respectively.
For B>=2L the previous deterministic input-linear algorithm already
attains explicit sharp order \(\Theta((B^3/L)\log(1/\delta))\).
The new universal algorithm is polynomial-time (not claimed linear)
and handles the intermediate interval L<B<2L even though the exact
minimax formula there remains open.

## 1. Lower bound and a safe full-length shortcut

The adjacent one-C pair in the companion clean proof yields, for every
B>=L+1,
\[
 N^*(B,L,0,\delta)\ge c\frac{B^2(B-L)}{L}\log(1/\delta)
 \ge c B\log(1/\delta).
\]
For B>=2L this also gives \(\Omega(B^2\log(1/\delta))\).

On any input with n>=1, check whether all reads are rotations of the
first read. If yes, return that read. If G=L this always succeeds.
If a primitive S has G>L, its full L-read support cannot lie in one
rotation class: otherwise every consecutive L-window has the same
nucleotide composition, forcing S_i=S_{i+L} at all positions, a
nontrivial period gcd(G,L)<G. Hence each positive rotation-class mass
is at least 1/G and the largest is at most 1-1/G. Independence gives
\[
 P_S[\text{all reads are rotations of the first}]
 =\sum_i p_i^n\le(1-1/G)^{n-1}.
\]
So for B>=L+1 and n>=C N*, an incorrect shortcut fires with probability
at most δ/8. This is an unconditional bound: in later proofs analyze
the full candidate algorithm whether or not the shortcut was taken,
then union bound; conditioning on not firing would break independence.
No-input case returns fallback A^L, with L supplied as read-length
metadata in this degenerate case; the guarantee has n>=1.

## 2. Polynomial candidate generation by two reads

For two clean length-L reads u,v, enumerate h=L,...,2L and d=0,...,h-1.
Place u on positions 0,...,L-1 and v on positions d,...,d+L-1 modulo h.
If these assignments are consistent and cover all h positions, record
their explicit circular spelling of length h. Restrict to h<=n+L if
desired; this is not needed for polynomial runtime. For a true
\(L<G\le2L\), condition on the first start. A second uniform start
has relative displacement uniform on {0,...,G-1}. The interval
\([G-L,L]\) contains \(2L-G+1\ge1\) admissible displacements. Each
displacement in it gives two reads whose covered positions together
include the entire circle, so the enumerated h=G,d candidate is exactly
the truth up to rotation. In particular success probability per
independent pair is at least 1/G.

On a first-half block, use successive disjoint pairs of reads; enumerate
all such pair placements (even when multiple produce duplicates).
For n1>=C G log(1/δ), failure to generate the truth is at most δ/8.
There are O(n1 L²) candidate placements, each checked in O(L) time;
the resulting list has polynomial size in the explicit input.
By the lower bound in §1, the available samples at C N* suffice for
this generation step whenever L<G<=2L and B>=L+1. For G=L the
shortcut already guarantees success.

For G>2L, use the first-half empirical spectrum generator from the
previous clean note: on the \(\|\hat p-p\|_\infty\le 1/(100G)\) event,
the observed support is complete, minimum frequency estimates G
within constant relative error, and enumeration/rounding of all
lengths in the specified interval includes G and its exact spectrum.
This event has failure <=δ/8 when n1>=C G² log(1/δ).
The lower bound for B>=G>2L pays for it. The empirical generator is
executed for every input, even when G<=2L, and the two-read generator
is likewise always executed: neither is selected using G or B.

For both methods, validate integer spectra, connectivity, gcd-one
and singleton-fibre membership by the exact weighted matrix-tree /
factorial test from the noisy competitiveness note. Deduplicate by
canonical rotation or full integer spectrum (unique on retained
classes). Sort by increasing length, with fixed tie order; all
candidates of length <=B form a prefix, even with multiple candidates
of the same length. The list has size M bounded by a fixed polynomial
in nL. The first-half list contains the true class with probability
>=1-δ/8 whenever the relevant benchmark guarantee holds.

## 3. Generalize the finite-list selector to polynomial-size lists

The previous selector stated M<=n for its one-per-length generator.
Its proof in fact needs only M<=poly(nL) and evaluable/samplable laws,
as follows. Work with internal dyadic confidence δ'<=δ/4 and
δ'>δ/8 (or δ'=δ/4 for dyadic δ). A fixed absolute number of majority
repetitions implies \(N^*(B,L,0,\delta')\le C_0N^*(B,L,0,\delta)\)
for δ<=1/8, since majority error in seven blocks is at most
64δ^4<=δ/8. The lower bound ensures n>=B and
m=floor(n/2)>=64 log2(1/δ') in the guarantee regime B>=L+1.

After generation, if M=0 return fallback. Otherwise replace the
moderate/high confidence split δ'>=1/n by
\(\delta'\ge1/\max(2,M)\). In the moderate branch
\((\delta')^{-1}\le\max(2,M)\le\mathrm{poly}(nL)\);
all risk-estimation, multiplicative-weights and rational arithmetic
bounds remain polynomial. In the high branch M<1/δ', so the
Hellinger-based union bound \(M\exp(-6t)\le\delta'/8\) with
\(t=\log_2(1/\delta')\ge3\) remains valid. The same guard t<=n applies
outside the guarantee regime. Both arguments use only that the
initial list is independent of the held-out m observations.
If several hypotheses have the same length, define prefixes in
their fixed sorted order; the prefix containing exactly all lengths
<=B still exists, and is a subset of the benchmark class.

The candidate laws are rational clean histograms of explicit words,
so exact likelihood evaluation, iid simulation and membership
checks are polynomial. The benchmark minimax rule restricted to
the prefix containing the truth gives a small risk on that prefix;
the certified longest-prefix rule is therefore at least as long
and contains the truth. The selected prefix may include lengths
larger than B, but its risk certificate makes that harmless. See
the companion note for the complete selector proof and simulation
randomness bounds.

Combining generation failure <=δ/8, shortcut error <=δ/8, and
selector risk at most δ', with adjusted absolute sample constants,
establishes the stated universal competitiveness theorem.
No black-box exact minimax computation or supplied ceiling is used.

## 4. Explicit near-full boundary at B=L+1

There is an even simpler statistical proof for this boundary.
One read u gives at most five candidates of lengths L,L+1:
the circle u itself and the four circles ua, a in {A,C,G,T}.
All candidates of length L+1 have one missing base beyond the
given read. For a primitive circle of length h=L+1, every
length-(h-1) window is distinct: if two agree, the omitted final
letter is also equal by equality of total composition, so the
full h-windows agree, contradicting primitivity. Thus its
read law is uniform on h distinct types.

There is no need to filter the five candidates to the benchmark class. For a true
G=L+1, any different primitive length-L+1 candidate has a different
support of the same size by singleton-fibre uniqueness; a nonprimitive
candidate has fewer distinct types. In either case at least one true
read type is absent from it. A length-L candidate has
at most L distinct read types, so it also omits at least one of
the L+1 true types. With probability >=1-4 exp(-(n-1)/(L+1)),
all incorrect candidates are rejected by testing whether every
remaining observed read belongs to their support. For true G=L,
the rotation shortcut succeeds always. The lower bound from §1
at B=L+1 matches \(\Theta(L\log(1/\delta))\).
This specialized argument is not needed for the universal
competitiveness proof but gives the exact order at that boundary.

If one wants a separate explicit length-blind estimator with
both this boundary guarantee and the previous input-linear
large-B guarantee, use the five-candidate routine only when
\(n<C_2 L^2\log(1/\delta)\), otherwise the previous clean
routine. Choose C2 so that the latter succeeds on G<=L+1.
In the guarantee regime for B>=2L (with a sufficiently large
absolute multiplier), n exceeds that threshold, so no
illicit supplied length is needed for switching. Exact
full-length shortcut can precede both. This gives input-linear
runtime in those two regimes (the five-candidate supports
can be constructed by explicit O(L²) processing; if desired,
string matching in doubled words avoids pre-materializing
them: each observed read is a substring of ua+ua, with
length L and start <L+1, checked in O(L) per candidate/read).
The intermediate interval still uses the polynomial selector.

## 5. Limits

The bound is for iid oriented clean reads, primitive singleton
truths, exact reconstruction modulo rotation, and δ<=1/8.
It does not establish the explicit minimax rate for L+1<B<2L,
a uniform input-linear competitive algorithm there, or the
noisy B=L boundary. The latter has a different connection
to multireference alignment. Proofs here depend on the
analytical selector proof (pending independent review),
and are not kernel-checked.

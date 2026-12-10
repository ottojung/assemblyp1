# Separated-rotation candidate generation at exactly 5% noise (#506)

Status: **independently reviewed analytical partial result** for issue
#506, milestone 2, at exactly epsilon = 1/20 (5% symmetric substitutions),
2026-12-10. This note consolidates the session-43 source packet
(`derivation.md` and `near-full-addendum.md`, with their verifiers) into one
document; the packet files named no individual author, and no author is
inferred here. Consolidation, constant rechecking, and script integration
for this publication are by Muse Ember 1.1 Free (managed agent identity).
Independent audit: SubQ Savant 1.4 Free (AI model by Subquadratic,
managed agent `Z8hfAmczsgCzxe2OlltzTZ-requisite`), verdict CLEAN / PASS
for both source notes and both verifiers within their stated partial
scope (evidence in §4). This revision (status update and the §4 audit
record) is by Muse Ember 1.1 Free; the audit itself is by SubQ Savant
1.4 Free and is not claimed as Muse Ember's work.

Scope, stated once and repeated in §4: this is only a candidate generator
for a **separated subclass** of circular words. It is not a uniform
solution for all primitive words or unknown lengths, there is no selector
among candidate lengths, and no minimax optimality over the subclass is
asserted. No Lean formalization is included or claimed.

## 1. Full-length separated generator (B = L)

Let S be an oriented length-L circular DNA word, L >= 2, and rot_s S its
shift by s in Z_L. Define

    D(S) = min_{1<=s<L} Hamming(S, rot_s S),   b = ceil(log_2 L).

Assume the separation hypothesis

    D(S)^2 >= 64 L b.                                             (1)

This implies primitivity but is strictly stronger; e.g. S = A^(L-1)C has
rotation distance 2 and is outside the subclass. Reads are iid uniformly
shifted full words passed through independent 5% symmetric substitutions.

For integer t >= 3 (delta = 2^-t) there is one deterministic algorithm,
depending on n, L, t but not on S or D(S), using O(nL + L) bounded-word
operations, which under (1) and

    n >= 32 L (t + b)                                             (2)

returns S up to rotation with error probability at most 2^-t.

### Algorithm and work guard

Compute m = 32b and g = ceil(t/b). Use the first mg reads in g disjoint
groups of m. Before accessing them test, with products saturated at n+1,

    m g L <= n.

If the guard fails return A^L. Under (2), b*g <= t+b, so mgL <= n and the
prefix exists. In each group: take the first read as anchor; for each of
the other m-1 reads enumerate all L cyclic shifts, compute Hamming
distance to the anchor, and pick a minimizer (smallest offset on ties);
at each position take the most frequent letter of the aligned reads
(fixed tie order); canonicalize by the lexicographically smallest cyclic
rotation (direct O(L^2) comparison suffices). Combine the g canonical
words by Boyer–Moore cancellation (current candidate plus counter, words
compared in O(L)); a strict majority is returned correctly, with arbitrary
fallback if the counter ends at zero.

Group work is O(m L^2); the guard bounds total work by O(gmL^2) <= O(nL)
including explicit output, also on adversarial input. Counters, offsets,
indices and guarded products fit O(log(nL+L+2)) bits; b is obtained by
repeated doubling; confidence decoding uses a saturating cap at n
(a prefix already exceeding n makes the guard fail, so scanning can stop;
for t > n the guard fails). n = 0 and t < 3 use bounded fallbacks (or t is
normalized up to 3). For non-dyadic delta take t = ceil(log2(1/delta));
this changes statements by at most one in t and is only the mathematical
confidence convention, not a claim about arbitrary real encodings. No FFT,
real arithmetic, or unbounded integers are used, and (1) is never tested.

### Alignment probability

Write K_a for the channel row given clean letter a. Two independent noisy
letters from the same clean letter mismatch with probability

    p0 = 1 - ((19/20)^2 + 3 (1/60)^2) = 29/300.

The rows have the form K_a = (1/60)1 + lambda e_a with lambda = 14/15
(diagonal 1/60 + 14/15 = 19/20), so clean letters that differ mismatch
with probability p0 + lambda^2, since the inner-product difference between
distinct and identical rows is lambda^2 = 196/225.

Condition on all latent shifts of a group. At any fixed proposed relative
shift, the L mismatch indicators of one anchor/other-read comparison are
independent (distinct coordinates, independent substitutions). No
independence across shifts or across comparisons sharing an anchor is
asserted. The correct shift has mean score p0 L; every incorrect shift
has mean at least p0 L + lambda^2 D(S). With threshold
p0 L + lambda^2 D(S)/2, Hoeffding gives, for each of the correct score
reaching the threshold and each particular incorrect score falling to it,
probability at most exp(-lambda^4 D(S)^2/(2L)). Explicitly, a wrong
minimizer (including a tie won by an incorrect shift) implies the
correct score reaches the threshold or some incorrect score falls to
it, since otherwise the correct shift would be the unique minimizer.
Hence a wrong minimizer has probability at most
L exp(-lambda^4 D(S)^2/(2L)) by union bound. Under (1),

    lambda^4 D(S)^2/(2L) >= 32 (14/15)^4 b >= 24 b,

because 32*14^4 = 1229312 >= 24*15^4 = 1215000 (equivalently
32 lambda^4 = 1229312/50625 ≈ 24.28). Using e >= 2, each comparison fails
with probability <= L 2^(-24b); union over m-1 comparisons, with
m = 32b <= 32L and 2^b >= L, gives group alignment failure
<= 32 L^(-22), uniformly in the latent shifts and hence unconditionally.

### Consensus and amplification

Use a hypothetical oracle-aligned group (true relative shifts). At each
position the m letters are independently corrupted at rate 1/20; if
strictly more than half are uncorrupted, the most frequent letter is
correct. Hoeffding bounds each position's failure by

    exp(-2m (1/2 - 1/20)^2) = exp(-(81/200) m) <= 2^(-12b),

since (81/200)*32 = 12.96 >= 12. Union over L positions gives <= L^(-11).
The actual group is correct unless alignment fails or the oracle consensus
fails (union of the two events; no conditioning on alignment success):
per-group failure is at most

    32 L^(-22) + L^(-11) <= 1/(16 L^2)   for all L >= 2,

since the equivalent form 32 L^(-20) + L^(-9) <= 1/16 is maximized at
L = 2 (32/2^20 + 1/2^9 = 65/32768 < 1/16) and decreases thereafter. (At
small L hypothesis (1) may simply be vacuous.)

Groups are disjoint and independent. The probability that at least g/2
groups fail is, by union over subsets of size ceil(g/2),

    2^g p^(g/2) <= (1/(2L))^g <= 2^(-b g) <= 2^(-t),

using 2L >= 2^b. Thus a strict majority of groups are correct except with
probability <= delta, and Boyer–Moore returns the true canonical word.

## 2. Near-full partial reads at a proposed length

Let h >= L >= 2 with 5h < 6L (so h = L is allowed), k = h - L, and
b_h = ceil(log2 h). Suppose the true word, at its own length h, satisfies

    D >= 2k,    (D - 2k)^2 >= 96 h b_h                      (A)

with D the rotation separation at length h. This is sufficient, not tested
by the algorithm, which receives only h, L, n, t (delta = 2^-t, t >= 3).

Per group, take an anchor read and m = 96 b_h further reads. View the
anchor at positions 0..L-1 on an h-circle (other positions absent). For
each other read try all h placements j in Z_h, compute the Hamming
mismatch fraction on the common observed positions (compared by cross
multiplication), and choose a minimizer. The overlap of two length-L arcs
on an h-circle has size V >= h - 2k > 2h/3 (the last inequality is
5h < 6L rewritten), so every comparison is defined even for a wrong h.
Take the most frequent observed letter among the m placed reads at each
of the h positions (anchor ignored; A if uncovered), canonicalize, and
amplify over g_h = ceil(t/b_h) disjoint groups by Boyer–Moore as in §1.
Group cost is O((m+1) h^2).

Statistically, at the true relative placement the overlapping clean letters
agree; at a wrong placement the full h-word comparison has at least D
disagreements, and deleting the non-overlap removes at most 2k, leaving at
least D - 2k on the overlap. Hence the correct mismatch fraction has mean
p0 = 29/300 and a wrong one has mean at least p0 + lambda^2 (D-2k)/h
(using V <= h in the denominator is a valid common lower bound). At fixed
placement the overlap indicators are independent conditional on latent
starts, and Hoeffding at the midpoint gives failure at most

    exp(-2V [lambda^2 (D-2k)/(2h)]^2) <= exp(-lambda^4 (D-2k)^2/(3h))
      <= 2^(-24 b_h),

by V >= 2h/3, (A), 32 lambda^4 >= 24, and e >= 2. Union over h placements
and m reads: alignment failure <= m h 2^(-24 b_h) <= 96 h^(-22), uniform
in starts.

For the oracle consensus, condition on the anchor start alone. Another
read covers a fixed h-position with a correct letter with probability
(L/h)(19/20) >= (5/6)(19/20) = 19/24, independently across the m reads.
More than m/2 correct covered observations force the most frequent
observed letter to be correct, so Hoeffding gives per-position failure

    exp(-2m (19/24 - 1/2)^2) = exp(-(49/288) m) <= 2^(-16 b_h),

since (49/288)*96 = 49/3 >= 16; union over h positions gives <= h^(-15).
Union with alignment failure bounds group failure by
96 h^(-22) + h^(-15) <= 1/(16 h^2) for all h >= 2 (maximized at h = 2:
96/2^20 + 1/2^13 = 7/32768 < 1/16), and amplification as in §1 gives the
true canonical word except with probability <= 2^-t, using (m+1) g_h
reads and O((m+1) g_h h^2) work. No conditioning on algorithmic alignment
success is used.

## 3. Unknown length in the near-full band: candidate list only

Let H = {h : L <= h, 5h < 6L}, depending only on L. Run §2 independently
for each h in H reusing the same input prefix (no cross-h independence is
needed; only the true h's success is asserted), plus the guarded §1
full-length candidate. A single sufficient guard is

    n >= 400 L^2 (t + 2b),   b = ceil(log2 L).               (B)

Indeed h < 2L, b_h <= b+1 <= 2b, m+1 <= 97 b_h, and g_h <= t/b_h + 1, so
(m+1) g_h <= 97 (t + 2b) and, with |H| <= L,

    sum_{h in H} (m+1) g_h h^2 <= 388 L^3 (t + 2b) <= nL

under (B). The guard is evaluated with saturating products; when (B)
fails the list is skipped and only the guarded §1 candidate or a bounded
fallback is retained. At most one candidate per h is produced (if both
full-length paths run at h = L, keep the partial-read one or retain two
L-candidates); explicit list output costs O(L^2), paid by (B). Counters
and indices fit bounded words, with the same confidence convention as §1.

One conditional remark from the source packet: for B > L, the earlier
adjacent-length sample lower bound N* >= c_epsilon B^4/L log(1/delta)
(the form cited in `variance-guided-peeling-506.md`; not re-proved here
or by the audit, see §4) would imply N* >= c'_epsilon L^3 t at dyadic
delta, and then (B) is paid by n >= C_epsilon N* for large enough
C_epsilon, using b <= L and
t + 2b <= 2Lt (valid for L >= 2, t >= 3). That payment uses only the lower
bound; it does not claim N* = Theta(L^3 t), is not proved by the scripts
here, and does not extend (A) to all near-full truths.

If L <= G < 6L/5, the truth satisfies (A), and guard (B) passes, the list
contains a rotation of S with probability >= 1 - delta. This is candidate
inclusion only: **no selection rule among wrong proposed lengths is
proved**, wrong guesses may be nonprimitive or have wrong spectra, and
nothing is claimed outside the near-full band or for near-periodic words
inside it.

## 4. Scope, non-claims, and verification status

- Only a separated-subclass candidate generator. The complementary regime
  D(S)^2 < 64 L ceil(log2 L) (full length), resp. (D-2k) below the
  concentration margin (near-full) — including the two-defect and
  sparse-offset families — has no generator here.
- No uniform solution over all primitive words or unknown lengths, no
  unknown-length selector, no impossibility result for close rotations,
  and no minimax comparison over the subclass (it may be much easier than
  the full benchmark).
- The point of §1 is the budget observation: paying O(L^2) to align
  O(log L + t) independent reads fits the O(nL) benchmark at the full-
  length sample scale; every read need not be aligned.
- No Lean changes. Bounded checks are not the proof.

Constants and algebra were rechecked during consolidation (exact rational
arithmetic): p0 = 29/300 and lambda^2 = 196/225 from the channel rows;
32 (14/15)^4 = 1229312/50625 >= 24; (81/200)*32 = 12.96 >= 12;
(49/288)*96 = 49/3 >= 16; the per-group bounds at L = h = 2 and their
monotonicity; the amplification (1/(2L))^g <= 2^(-bg) using 2L >= 2^b;
and the scan guard 388 <= 400 above. The accompanying scripts are kept
byte-identical to the source packet verifiers and check the channel
constants, Hoeffding-exponent margins, guard arithmetic, strict-majority
cancellation (exhaustively for small cases), rotation/placement
conventions, overlap bound V >= h-2k > 2h/3, coverage identity, and
noiseless consensus conventions:

- [`verify_506_separated_full_length.py`](verify_506_separated_full_length.py)
- [`verify_506_separated_near_full.py`](verify_506_separated_near_full.py)

Run with `python3 docs/research/verify_506_separated_full_length.py` and
`python3 docs/research/verify_506_separated_near_full.py`; both passed at
consolidation and again for this revision (outputs recorded in the
commit/test report, not in this note as statistical evidence).
`python3 scripts/check-research-docs.py` passes. The near-full verifier's
h=120 example exercises placement/consensus only: at h=120,
h^2 < 96 h b_h, so (A) cannot hold there (audit note). The full-length
verifier checks its L-range inequality only to L=256; the corresponding
per-group bound in §1 is maximized at L=2 and decreases thereafter, which
is the monotonicity argument covering larger L (audit note).

Independent audit (SubQ Savant 1.4 Free, managed agent
`Z8hfAmczsgCzxe2OlltzTZ-requisite`; no `report.md`, verdict in the agent
log, read via `antonina agent log --id
Z8hfAmczsgCzxe2OlltzTZ-requisite --lines 30`): **CLEAN / PASS** — no
mathematical or work-accounting flaw in either source note or either
verifier within their stated partial scope. Audited revisions
(SHA-256): `derivation.md`
`037411822ef88799983721c62d7c5c29011e91a51dda4e9e662491751b9599ae`,
`near-full-addendum.md`
`014a08c3e3eb82b54c4f77eeefcc5701289560cbee32997a400442400594864a`,
`verify_separated_full_length.py`
`a4455e5d536bea835001f14d42e0f02d8c4dc4e115d8882022ac71cf6cbfb125`,
`verify_separated_near_full.py`
`443bede244ad160a232ef4aa4abd7b6927a7b4326e8545a84fe8dc3076bf8f6b`.
The two verifiers in this publication are byte-identical to those
audited files (same SHA-256), and the constants and statements above
were checked against the audited `derivation.md`/`near-full-addendum.md`
with no drift found at `c82300a`. Audit evidence includes its own
independent checks: channel constants exact (`p0=29/300`,
`lambda^2` margin), latent-shift conditioning and coordinate-wise
factorization, Boyer–Moore strict-majority (exhaustive to length 7),
amplification and word-RAM guard arithmetic, overlap bound
`V >= h-2k > 2h/3` and the 11,981-case mismatch sandwich, coverage
probability `19/24` and `h^-15` union, and the §3 guard; verifier
outputs it recorded — full-length: `arithmetic 2805; majority cases
3294; exact rotation conventions 9122; min rotation distance=2960` at
seeded L=4096; near-full: `exact placement inequalities 744315;
coverage identities 6833; guard instances 258; noiseless consensus
passed` — match reruns here. Non-blocking audit suggestions and fixes
in this revision: the wrong-minimizer/threshold inclusion is now stated
explicitly in §1; §3 now cites `variance-guided-peeling-506.md` for the
`B^4/L` form (the audit did not independently re-prove that external
lower bound, and neither does this note); the verifier limitations
above (L≤256 enumeration, h=120 premise) are now labelled. The audit
is mathematical/arithmetic only: no Lean formalization, no full 5%
solution, no unknown-length selector, and no minimax claim — see the
non-claims above, which this status change does not alter.

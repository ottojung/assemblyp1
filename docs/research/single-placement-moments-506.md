# Single-placement moment queries at exactly 5% noise (#506)

Status: **independently audited analytical support lemma** for issue
#506, milestone 2, at exactly epsilon = 1/20 (5% symmetric substitutions),
2026-12-10. This reviewed note is based on the session-43 packet
`constant-placement-moments/derivation.md` with
`verify_constant_placement.py`; that packet named no individual author,
and none is inferred here. The independent audit, the qualifications
added in §3–§4, this note, and verifier integration for this publication
are by Muse Ember 1.1 Free (managed agent identity).

Scope, repeated at the end: this note audits a moment-query primitive
and its conditional work arithmetic only. It is **conditional on a
missing exact deck query algorithm**: §3 assumes, but does not prove,
an exact adaptive reconstruction procedure using moment queries. It
supplies **no selector** among proposed lengths and claims **no solved
5% milestone**. It does **not** claim that any minimax lower bound
equals the threshold used here. No Lean formalization is included.

## 1. Deterministic single-placement primitive

Let h >= L >= 2 with 5h < 6L; put k = h-L. At the true proposed length
h the latent genome is S : Z_h -> DNA, f(a) in {1,2,3,4}. A read is a
uniform-start length-L window of S followed by 5% independent
substitutions.

For degree 1 <= r <= 6 and offsets t_1,...,t_r in Z_h (repetitions
allowed), the target is D_r(t) = sum_x prod_i f(S[x+t_i]).

**Placement.** Group repetitions into distinct u_i with powers e_i>=1,
sum e_i = r. For a distinct u, the translations j for which
(j+u) mod h is not in [0,L-1] are j in the cyclic interval of length k
starting at (L-u) mod h. The union over distinct u_i has size at most
(#distinct).k <= rk <= 6k < h, where 6k < h is exactly 5h < 6L
rewritten. Hence a valid j exists; also none of the p_i=(j+u_i) mod h
coincide. Splitting each forbidden cyclic interval into at most two
half-open ordinary intervals, sorting the at most 12 starts (fixed-size
insertion sort), and scanning for the first uncovered integer finds
such a j in O(1) word operations for fixed r <= 6; k=0 gives j=0. The
choice depends only on (h,L,t), never on read values. This is one
valid placement, not a placement average.

**Inverse channel.** With lambda = 14/15 and channel row
K_a = (1/60)1 + lambda e_a (diagonal 19/20, off-diagonal 1/60), set

    W_e(y) = (f(y)^e - (1/60) sum_a f(a)^e) / lambda
           = (60 f(y)^e - sum_a f(a)^e) / 56.              (1)

Direct rational expansion gives E[W_e(Y)|clean=a] = f(a)^e for
1 <= e <= 6. Also |W_e| <= 8^e: even the loose numerator bound
4^e + (1/60).4.4^e divided by lambda is (16/14)4^e <= 8^e, and exact
maxima are far smaller (see §5). Put A = 8^6; then
X(Y) = prod_i W_{e_i}(Y[p_i]) satisfies |X| <= A.

**Repeated offsets.** Because the p_i are distinct, the noise at the
queried coordinates is independent given the latent start, so the
expectation factorizes over distinct positions with powers e_i — this
is where repetitions are absorbed, not sampled. Averaging over the
uniform latent start a,

    E[X(Y)] = (1/h) sum_a prod_i f(S[a+j+u_i])^{e_i} = D_r(t)/h.   (2)

No random translation is needed. Per read the work is O(1): placement,
at most six coordinate reads, fixed rational coefficients. Denominators
divide 56^6 (a fixed constant), so exact sums over m reads have
O(log m) bits; counting additions of such integers as O(1) bounded-word
operations is the word-RAM modelling assumption already used in the
source derivation, and is recorded here as an assumption, not a theorem.

## 2. Uniform accuracy over all queries, adaptive included

Use the first m_h = ceil(C h^2 (t+b_h)) reads for every query at the
proposed h, where b_h = ceil(log2 h), t >= 3, and C >= 80 A^2 is a
sufficient absolute constant. If m_h > n the guarded oracle reports
unavailable. Otherwise average X exactly, multiply by h, and round to
the nearest integer (fixed tie rule; ties cannot occur on the success
event below, where the error is < 1/(2h)).

For one fixed query at the true h, Hoeffding for variables in [-A,A]
(width 2A) gives

    P(|Xbar - D_r/h| >= 1/(2h)) <= 2 exp(-m_h/(8 A^2 h^2))
                                <= 2 exp(-10(t+b_h)),

since m_h/(8A^2 h^2) >= C(t+b_h)/8A^2 >= 10(t+b_h). There are at most
sum_{r=1}^6 h^r <= 6h^6 ordered tuples. Hence, using e^-z <= 2^-z for
z >= 0,

    failure <= 12 h^6 2^-{10(t+b_h)} <= 2^-t,

because 12 h^6 <= 2^{9t+10b_h} for all h>=2, t>=3: indeed
12 <= 2^{9t} (t>=3) and h^6 <= 2^{6b_h} since 2^{b_h} >= h. This last
inequality is analytic and for all h,t; the verifier's confidence
counts are only a finite supplement.

Therefore with probability >= 1-2^-t **every** degree<=6 query at the
true proposed h is answered exactly. The event is uniform over the
finite query family, so it covers adaptively chosen queries and
queries chosen using the same training reads; no conditional
independence of selected queries is asserted or needed. The same
prefix may be reused for all queries and proposed lengths. For a wrong
proposed h the oracle arithmetic and cost are unchanged, but its
answers need not estimate any true cyclic moment; a reconstruction
procedure must bound its behaviour on such transcripts (§3).

## 3. Conditional budget — missing algorithm assumed, not supplied

**Assumption (not proved here).** An exact-moment reconstruction
procedure at proposed h makes at most Q_h queries of the §1 form and
at most W_h further bounded-word operations on *every* answer
transcript, including invalid ones, and is correct at the true h
whenever all its answers are exact. (A budget must in addition be
enforceable: test a saturating budget before the scan or decrement a
counter inside the procedure, so a procedure that would loop on
invalid answers is actually cut off.)

Under that assumption, scanning H = {h : L <= h, 5h < 6L} costs

    O( sum_{h in H} (m_h Q_h + W_h) + L^2 ),                (3)

the L^2 term writing one explicit length-h candidate per h. Only the
true-h uniform event of §2 is needed for the true candidate to be
included; no union bound over wrong lengths is needed, and no
selector among candidates is provided.

Qualification on sample size. The audit makes explicit what the source
derivation phrases as "for sufficiently large constant factor": the
oracle is available only when n >= m_h for every near-full h, i.e.
when the sample budget is at least K L^3 t for a constant K large
enough (depending on C and on the constant in any cited lower bound).
From a lower bound N* >= c L^3 t alone, with an arbitrary fixed small
c, availability does **not** follow. When n does meet that scale:
t+b <= 2Lt (t>=3, L>=2) gives m_h = O(L^2(t+b)) = O(L^3 t), and the
input itself has order L^4 t symbols, so a sufficient total query
target (ignoring W_h, which must also be paid) is

    sum_{h in H} Q_h = O(L^2 t/(t+b)),

i.e. O(L^2/log L) at constant confidence and O(L^2) when t >= b. For
one known proposed h, Q_h = O(h) is affordable at that scale:
m_h Q_h = O(L^3(t+b)) <= O(L^4 t). These are sufficient work
implications of the assumed procedure, **not** necessary conditions on
all algorithms, and not a claim that the minimax sample requirement
is Theta(L^3 t): only a lower-bound scale is used to pay for a
sufficient schedule, and a larger true minimax scale would only make
more schedules affordable. At the sharp B=L scale O(L(t+b)) this
m_h ~ L^2(t+b) schedule is too large and a different generator is
necessary there; nothing here contradicts that.

## 4. Two-defect singleton and the reserved-work obstruction

For 1 <= d < h/2 let S_d have C at 0,d and A elsewhere (h>=3 for the
family to be nonempty). It is aperiodic: a shift leaving the word
invariant would make the two-C set a union of cosets of the generated
subgroup, forcing a coset of size 2, hence shift h/2 and defects
{0,h/2}, excluded by d < h/2.

**Singleton proof (audited, general proof, not only finite check).**
Let L satisfy 5h < 6L, so L > 5h/6 > h/2. (i) Summing letter counts
over all length-L windows of a word counts each position exactly L
times; hence the spectrum determines total counts of every letter —
in particular exactly two C's, and no G/T at all — for any same-length
DNA word with the same spectrum. The published verifier checks the
binary case exhaustively in its bounded range; step (i) is what
extends it to the full alphabet analytically. (ii) A window starting
at one defect contains the other, since d+1 <= L (as d < h/2 < L).
That directed window fixes the cyclic gap d in the observed
orientation; with two defects the gaps are d and h-d, so any word with
the same spectrum is a rotation of S_d (aligning the other defect at
0 gives the h-d representative of the same rotation class). Hence
S_d is a singleton spectrum, in every near-full band.

**Imported premise, not proved here.** The source derivation cites
draft PR #532 for an Omega(h) worst-case lower bound on individual
degree<=6 exact-oracle queries for such singleton instances. That
lower bound is **not** independently proved or audited in this note;
it is used only as a reported premise. If one *reserves* Omega(h)
calls independently for each of the Theta(L) lengths in H and keeps
the fixed schedule m_h = Theta(L^2(t+b)), the reserved work is
Omega(L^4(t+b)), exceeding an O(L^4 t) target by a log L factor at
constant t. This obstructs only that particular fixed reservation
scheme. It is not a lower bound on simultaneous length-shared
processing, adaptive sampling, shared length inference, or any actual
RAM algorithm, and it is not a gap measured from a true minimax
optimum N*: worst cases at different h need not occur together.

## 5. Audit record, verifier, and limitations

Exact verifier: [verify_506_single_placement.py](verify_506_single_placement.py)
(rational arithmetic only, no floats). Run from the repository root
after integration; expected output:

    placement cases=47584; exact grouped moment expectations=1560; two-defect singleton cases=32; confidence arithmetic=630

Independent audit checks performed by the reviewer (Muse Ember 1.1
Free), beyond rerunning the source verifier: exhaustive placement
agreement for all tuples, h <= 8, r <= 6 (955,890 cases) and random
placements up to h=500 with first-valid verification; exact channel
inversion and |W_e| bounds for all e<=6 (maxima 115/28, 465/28, 935/14,
7503/28, 15035/14, 17205/4 respectively, all << 8^e); the §2 union-bound
inequality checked for h <= 200,000 at the worst t=3 (the analytic proof
in §2 covers all h,t); two-defect singleton checked exhaustively over
the full 4-letter alphabet for h <= 7 (in addition to the binary check
in the verifier), consistent with §4(i); and t+b <= 2Lt spot-checked
for L < 5000. The published verifier itself is a bounded finite check:
generality for placement, union bound, and the singleton rests on the
analytic arguments in §1, §2, and §4, not on the finite enumeration.

Limitations, stated plainly: (1) no exact deck-reconstruction query
algorithm is given — §3 is conditional on one; (2) sample/work
affordability in §3 requires the sample budget to clear m_h with a
sufficiently large constant, not merely any N* >= cL^3t; (3) the
Omega(h) oracle lower bound is imported from draft PR #532 and was not
audited here; (4) bounded-word counting of O(log m)-bit exact sums is
a modelling assumption; (5) there is no selector and no solved 5%
claim, and no minimax lower bound is claimed to equal any threshold.

Next obligation (unchanged from the source derivation): an exact
adaptive deck reconstruction using few raw moment queries, with a
length-shared schedule or structural length inference. Fourier
invariant functionals that sum many raw moments cannot be charged as
a single query here. Mathematical derivation, not formal proof.

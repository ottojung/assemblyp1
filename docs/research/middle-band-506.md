# The uncovered middle band at exactly 5%: band-localized positives and a count-one route obstruction (#506)

Status: **independently audited** (`middle-band-audit-506.md`, commit `29df621`,
2026-12-11): Theorem 3 passes with minor repairs and is correctly framed as a
restricted-model obstruction; the claim that the family lies in the target
region for all `q >= 5` fails (`(C_Q)` holds from `q = 22`). Analytical note with
finite exact checks, SubQ Savant
1.4 Free (managed agent identity), 2026-12-11 UTC. Issue #506, milestone 2,
at exactly `eps = 1/20` symmetric substitution noise. It reads the coverage
map `docs/research/coverage-map-506.md` on
`research/506-s49-coverage-20261211` (commits `cb63d9d`, `c2a7d91`) and the
count-one witness profiles note `docs/research/count-one-witness-profiles-506.md`
on `research/506-count-one-witness-profiles-20261211` at `c43083c`, together
with the independent audit report `witnessaudit-report.md` (readable on the
session machine). It contains **no Lean formalization**, **no uniform minimax
theorem**, and **no completed milestone**. It decides the middle band only in
the partial sense stated in §3 and §8.

Companion bounded verifier:
[`verify_506_middle_band.py`](verify_506_middle_band.py) (standard library
only, exact integer/`Fraction` arithmetic; run from the repository root).

## 1. The band, its exact boundaries, and the question

Use the benchmark of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
primitive oriented circular DNA genomes `S` of unknown length `h = |S|`,
common read length `L`, `h >= L >= 2`, singleton own-length `L`-spectrum
fibre, branching permitted; `n` iid oriented uniform-start reads of length
`L` with independent 5% substitutions; the estimator receives neither `h`
nor a length ceiling `B`; worst-case word-RAM work `O(nL)` for `n >= 1`
including preprocessing and explicit output.

Notation, as in the coverage map:

    t = ceil(log2(1/delta)),   delta = 2^-t,   t >= 3
    V = 3307/3136,   U = 59/3136,   c = U/V = 59/3307
    D = 4^L,   K = ceil(L sqrt(V^L))
    N* = N*(B,L,1/20,delta)   (unrestricted minimax sample requirement)

The **middle band** is the set of integer lengths

    B_M = { h : h >= L,  5h >= 6L,  h < K }.

Equivalently `h >= max(L, ceil(6L/5)) = max(L, (6L+4)//5)` and
`h <= K-1`. The boundaries are taken from the coverage map, not from the
packet summary. The band is empty for `L = 2,...,8` (there `ceil(6L/5) >= K`)
and nonempty from `L = 9` on (checked exactly for `L = 2..200`). It is
disjoint from the near-full band `5h < 6L`, from
the dense guard `h >= K`, and from the `#551/#553` guard `h >= 64K`.

The question of the packet, with its quantifiers made explicit:

> Is there a single length-blind estimator `A` such that for every
> `B >= L`, every `0 < delta <= 1/8`, and every benchmark truth with
> `h in B_M`, `A` has worst-case word-RAM work `O(nL)` on every input,
> error at most `delta`, and sample count `n_A <= C N*(B,L,1/20,delta)`
> for an absolute `C`, where `N*` is the unrestricted minimax requirement
> over benchmark truths of length at most `B`?

The accepted adjacent-length argument (re-derived in
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7
from the one-`C` family `A^(g-1) C`, `A^(h'-1) C`) gives the unrestricted
lower bound

    N*(B,L,1/20,2^-t) >= c0 B^4 t / L     for B > L,

so for a band truth with ceiling `B >= h` the benchmark scale to beat is
`h^4 t / L` (up to constants). At `B = L` the band is empty, so only
`B > L` matters here.

## 2. What is already covered inside the band (positive sub-bands)

Ignoring constants and fixed design parameters, the accepted single-output
`O(nL)` rows that intersect `B_M` are:

* **bounded defect** ([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md),
  audited): at most `Q` positions differ from one background letter;
  sufficient `n = C_Q h^4 t/L`, full genome output up to rotation;
* **sparse lag changes** ([sparse-lag-changes-506.md](sparse-lag-changes-506.md),
  audited): some `p <= min(P,L-1)` has `D_p(S) <= Q`; sufficient
  `n = C_{P,Q} h^4 t/L`, full genome output up to rotation.

All other positive rows do not apply in the band: the near-full rows
(`5h < 6L`), the marker row (`3h < 4L` is only the bottom of the band and
needs a count-one labelled pattern of degree at most three), and the dense
rows (`h >= K` or `h >= 64K`). The coverage map's explicit `L = 30`,
`h = 60` witness lies in the band and outside these classes; §6 reproduces
it. The target region of the packet is the band minus these sub-bands and
minus the bounded-close-start and degree-3 marker classes.

## 3. The count-one witness route, and a band subfamily where it is too costly

The count-one witness note proves (Theorem 1 there), for a supplied pattern
`P` of degree `r` with cyclic count one and `m = L - span(P)` placements,

    Var(Z_P) <= r^2 alpha^(2r)/m + 1/m^2,   alpha = 59/56,

and hence a deterministic guarded length estimator with `O(nL)` work when

    n >= C_{R,eta} h^4 t / L,
    r <= R,   m >= eta L,   R and eta fixed design constants.

The independent audit confirms the variance bound and the length-blind
ceiling repair, and records that the note certifies only the length `h`,
not the genome (audit report §3). The genome step needs a separate assembly
argument; this note does not supply one either.

The next theorem is the band-specific obstruction. It is a statement about
this route (one count-one pattern plus the audited placement-average bound),
not a lower bound on `N*` and not a general lower bound on word-RAM
algorithms.

**Theorem 3 (count-one cost on an explicit band subfamily).** For every
`q >= 4`, put

    h = 2^q - 1,     L = floor(5h/6),

and let `S : Z_h -> {A,C}` be the binary m-sequence `S[x] = Tr(alpha^x)`
over `GF(2^q)` (embedded as `0 -> A`, `1 -> C`).

1. `h >= L >= 2`, `h in B_M`, `S` is primitive, and the own-length
   `L`-spectrum fibre of `S` is a singleton.
2. Every pattern `P` of degree `r <= q-2` has cyclic count
   `c(P) != 1`. (Letters outside `{A,C}` give count zero.)
3. For the consecutive all-`A` pattern of degree `q-1` the count is one,
   so the minimum count-one degree is exactly `q-1`.
4. Consequently every length-certification stage that uses one count-one
   pattern through Lemma 1 above with design constants `R >= r` and
   `eta <= m/L` has sufficient sample count at least

       (t+4) 2^14 (alpha^2)^(q-1) h^4 t / L.

   The factor `(alpha^2)^(q-1) = (3481/3136)^(q-1)` tends to infinity with
   `q` (it equals `h^(log2(alpha^2)) (1+o(1))` with
   `log2(alpha^2) = log2(3481/3136) > 0`).

*Proof.* (1) `L = floor(5h/6)` gives `6L/5 <= h`. Also
`L > (h+1)/2` because `5h/6 > (h+1)/2` for `h >= 3`, so `L-1 > h-2^(q-1)`
(no two rotations agree on `L-1` consecutive positions, since distinct
rotations of an m-sequence differ in exactly `2^(q-1)` positions). Hence all
`(L-1)`-mers of `S` are distinct. The `L`-spectrum graph on `(L-1)`-mers then
has each vertex once with out-degree one and in-degree one: one directed
cycle. A directed cycle has a unique Euler circuit up to rotation, so the
own-length `L`-spectrum fibre is a singleton. Primitivity is the period
`h` of the m-sequence. Finally `h < K(L)`: `K >= L V^(L/2)` and
`L >= 5h/6 - 1`, so `V^(L/2) >= V^(5h/12 - 1/2) >= V^(h/3)` for `h >= 6`,
and `V^(h/3) > h/L` for all `h >= 15` (checked exactly for
`h = 15..1000`); hence `K > h`. Also `5h >= 6L` is immediate from
`L = floor(5h/6)`.

(2) Fix offsets `0 <= d_1 < ... < d_r < L` and a target bit vector
`b in {0,1}^r`. The starts `x` with `S[x+d_i] = b_i` correspond
bijectively to `y = alpha^x in GF(2^q)^*` with
`Tr(alpha^(d_i) y) = b_i`. This is a linear system of `r` equations over
`GF(2)`; let its rank be `rho <= r`. If `b` is in the image, the affine
solution space has size `2^(q-rho)`; for `b = 0` it contains `y = 0` and the
number of nonzero solutions is `2^(q-rho) - 1`, for `b != 0` it is
`2^(q-rho)`. If `b` is outside the image the count is zero. Since
`rho <= r <= q-2`, every nonzero count is at least `2^2 - 1 = 3`. Patterns
prescribing a letter outside `{A,C}` have no starts.

(3) The offsets `0,1,...,q-2` give independent functionals: the vectors
`alpha^0,...,alpha^(q-2)` are distinct elements of the basis
`{1,alpha,...,alpha^(q-1)}` of `GF(2^q)` over `GF(2)`, and any subset of a
basis is independent. The all-zero target has exactly
`2^(q-(q-1)) - 1 = 1` solution, the zero pattern.

(4) For any count-one witness of degree `r >= q-1` and placement count
`m <= L`, Lemma 1 gives variance at most `r^2 alpha^(2r)/m + 1/m^2`.
Theorem 1's proof takes groups of `2^14 W U^4/L` reads with
`W = R^2 alpha^(2R)/eta + 1/eta^2`, `U >= h`, and `t+4` groups. For
`R >= r` and `eta <= m/L <= 1`,

    W >= alpha^(2r) >= (alpha^2)^(q-1).

Hence the sufficient count is at least
`(t+4) 2^14 (alpha^2)^(q-1) h^4 t/L`. `square`

The matching upper bound on the same family: the consecutive all-`A`
pattern of degree `q-1` has span `q-2`, `m = L-q+2 = Theta(L)`, hence
`W = O((q-1)^2 (alpha^2)^(q-1))`, and the route certifies `h` from
`O((q-1)^2 (alpha^2)^(q-1) h^4 t/L)` reads. So on this subfamily the
count-one shape costs `Theta((alpha^2)^(q-1) h^4 t/L)` up to the polynomial
`q` factor: the obstruction is tight for the route.

**Scope.** Theorem 3 obstructs only the count-one shape of §3. It says
nothing about `N*`, about other estimators, or about general word-RAM lower
bounds. The m-sequence is balanced, so the bounded-defect rows do not apply;
`D_p(S) = 2^(q-1)` for every `p != 0`, so the sparse-lag rows do not apply
for fixed `P,Q` once `2^(q-1) > Q`. It is *not* a bounded-close-start truth
at the benchmark's radii: at `q = 4..10` the radius `12(Q+1)a` already
exceeds `(h+1)/2` for every `Q = 1..6`, so every start is close and the
condition `(C_Q)` fails for `Q < h` (checked in the verifier). Thus, for
`q >= 5` (when `q-2 >= 3`, so degree-3 markers cannot be count one), this
is an explicit subfamily of the target region on which the count-one route
is provably non-competitive.

## 4. Positive results

**(a) Accepted sub-bands with genome output.** The bounded-defect and
sparse-lag rows of §2 give, for their subclasses, a length-blind
`O_Q(nL)` estimator that outputs the genome up to rotation at
`C_Q h^4 t/L` reads. This is the sharpest fully audited positive result
covering a sub-band of `B_M`, and it is exactly P3/P4 of the coverage map.

**(b) Conditional composition in the lower band.** Suppose a band truth has
`h < 2L`, satisfies `(C_Q)` of
[filtered-spectrum-506.md](filtered-spectrum-506.md) §1, and has a
count-one pattern of degree `r <= R` and span at most `(1-eta)L`. Then:

* the count-one length stage certifies `h` at `O_{R,eta}(h^4 t/L)` reads
  (Theorem 1 of the count-one note, audited);
* at the certified length, the spectrum-recovery subroutine of
  [filtered-spectrum-506.md](filtered-spectrum-506.md) §§2-4 recovers the
  complete integer `L`-spectrum with global multiplicities from
  `O_Q(h^2 b_h^2) <= O_Q(h^3)` further reads (`O_Q(h^3 t)` at confidence
  `2^-t`), and the Euler traversal
  outputs `S` up to rotation from the singleton-fibre promise.

Hence this sub-band is covered at `O_{R,eta,Q}(h^4 t/L)` reads with
worst-case `O(nL)` work. The statement is a composition of two notes, one
audited length stage and one **unreviewed** spectrum stage; it is not an
independently audited result. Its hypotheses are not implied by the
benchmark: `(C_Q)` is the bounded-close-start class excluded from the target
region, and Theorem 3 shows the count-one hypothesis is not uniform over
the band.

**(c) The m-sequence family within the count-one route.** By Theorem 3 and
the matching witness, the m-sequence subfamily is covered by the count-one
route with `Theta((alpha^2)^(q-1) h^4 t/L)` reads and is not covered by it at
the band scale. Since `(C_Q)` fails there and the separated/near-full
certificates do not apply, no accessible route in this note outputs its
genome at `C h^4 t/L`; that remains open.

## 5. Why the middle band is different

Two facts explain why the near-full machinery does not reach into `B_M`:

* The near-full length certificate of
  [filtered-unique-window-506.md](filtered-unique-window-506.md) uses
  `u/h >= (2L+2-h)/h > 2/3`, i.e. `h < (6L+6)/5`. In the band this fraction
  is at most `2/3` and falls to zero by `h = 2L+2`, so the argument no
  longer supplies a constant unique-window probability across `B_M`
  (the coverage map records the near-full band as `5h < 6L`).
* The single-placement moment primitive
  ([single-placement-moments-506.md](single-placement-moments-506.md) §1)
  needs `r(h-L) < h` for a degree-`r` query, i.e. `5h < 6L` at `r = 6`.
  For `h` deep in the band a degree-6 pattern of spread offsets has no
  placement inside one read. Moment-deck scanning is therefore also
  band-limited, independently of its accounting gap.

The band is precisely the regime where the read is short compared with the
genome but the genome is still far below the dense threshold `K`.

## 6. The coverage map's explicit witness

The coverage map's `L = 30`, `h = 60` witness is

    W  = GCTAAAGACAATTACATAACATACACGTCA
    W' = GCTAAAGACTATTACATATCATACACGTCA
    S  = W W'

(the second 30-mer is a two-mutation copy of the first). The verifier checks
directly: `S` is primitive, all `(L-1)`-mers are distinct, every `L`-window
has count one, `5h >= 6L`, `3h >= 4L`, `h < K`, `h < 64K`, more than six
non-background positions for every background letter, `D_p > 6` for every
`1 <= p < L`, and that the `(C*)` radius exceeds `L` for every `Q = 1..6`.
It is in the band and outside the standard subclasses, as the map states.

## 7. Limits, failed approaches, and open work

* The whole-band statement (a) is **not** established. The note gives (b)
  in the restricted count-one model plus positive sub-bands.
* Theorem 3 is not a lower bound on `N*` and does not show the m-sequence
  is hard for every algorithm. The m-sequence has strong algebraic
  structure (pairwise distance `h/2`), and other routes may exploit it.
* The composition in §4(b) depends on an unreviewed spectrum stage and on
  `(C_Q)`, which the target region excludes by definition.
* A natural next step is a length-discovery argument that does not need a
  bounded-degree count-one witness: for example the scale scan of the
  count-one note run on cluster leaves at tolerance `1/(16V)` instead of
  `1/(16L)`, which would extend the `(C_Q)` branch from `h < 2L` to the
  whole band (the anchor Hoeffding bound then uses `b_V = ceil(log2 V)`).
  This is a sketch, not a result here.
* The de Bruijn obstruction of the count-one note does not apply in the
  band: its truth has `h = 4^(L-1) >= K`. The m-sequence obstruction above
  is the band-compatible replacement.

## 8. Decision and epistemic summary

**Decision.** (a) is not proved for the band. (b) is realized on the
explicit m-sequence subfamily for the count-one shape, with the restricted
model stated exactly; the sharpest positives are the accepted
bounded-defect/sparse-lag sub-bands with genome output and the conditional
composition of §4(b).

**Epistemic classes.** Theorem 3 is an analytical proof (not Lean, not
independently audited) with a finite exact supplement. The positive
sub-band statements of §2 are accepted/audited results of other notes.
The composition §4(b) is conditional and unreviewed. The finite checks are
evidence, not proofs of the unbounded claims.

## 9. Verifier

`python3 docs/research/verify_506_middle_band.py` checks, exactly:

1. band arithmetic for `L = 2..200`: `6L/5 <= K`, the band is empty exactly
   for `L = 2..8`, near-full lies below the band, `L < K < 64K`;
2. the m-sequence family for `q = 4..10`: band membership, pairwise
   Hamming distance `2^(q-1)`, primitivity, distinct `(L-1)`-mers, the
   single directed de Bruijn cycle, unit `L`-window counts, balancedness,
   and that the `(C_Q)` radius exceeds `h/2` for `Q = 1..6`;
3. count-one degrees: exhaustive over all binary patterns of degree
   `<= q-2` for `q = 4,5`, rank-formula cross-checks on random patterns for
   `q = 6..9`, and the degree-`q-1` count-one witness;
4. the cost factor `(alpha^2)^(q-1)` is increasing in `q` and exceeds one;
5. the explicit `L = 30`, `h = 60` witness of §6;
6. `h^3 <= h^4/L` for `h >= L`, the sample arithmetic behind the
   spectrum stage being within the band budget.

Recorded output:

    band_arithmetic=199;band_empty_L=2..8;band_nonempty_from_L=9
    m_sequence_family=7
    count_one_exhaustive_no_one=19938;count_one_rank_samples_no_one=666;count_one_degree_q_minus_1_witness=2
    cost_factor_q12=3.152156
    explicit_L30_h60_witness=1
    spectrum_stage_within_band_budget=1
    OK: middle-band checks passed

The verifier does not check the analytical proofs, the infinite family, the
unreviewed spectrum stage, or the minimax statements.

## Ledger

* **Question.** Decide the middle band `6L/5 <= h < K` at exactly 5%
  symmetric substitution noise, with exact quantifiers, either by a
  length-blind `O(nL)` genome estimator at `O(B^4 t/L)` (or `C N*`) reads
  for every primitive singleton-fibre truth, or by an explicit subfamily
  with a restricted-model obstruction plus the sharpest positive result.
* **Result.** Not (a). Theorem 3 exhibits the m-sequence family
  `h = 2^q-1`, `L = floor(5h/6)` in the band: primitive, singleton fibre,
  with minimum count-one degree exactly `q-1`, so the audited count-one
  length route costs at least `(alpha^2)^(q-1) h^4 t/L`, a factor tending
  to infinity. The matching degree-`q-1` witness makes the route cost
  `Theta((alpha^2)^(q-1) h^4 t/L)` up to `poly(q)`. Accepted positive
  sub-bands remain bounded-defect and sparse-lag; a conditional composition
  covers `h < 2L` with `(C_Q)` and a bounded-degree count-one witness.
* **Epistemic class.** Unreviewed analytical note with exact finite checks;
  the positive sub-band rows are audited results of other notes; the
  composition is conditional. No Lean, no minimax theorem.
* **Assumptions.** #506 benchmark and scope lock; exactly `eps = 1/20`;
  `t >= 3`; fixed design constants; the stated restricted model for
  Theorem 3; `(C_Q)` and a count-one witness for the composition.
* **Evidence.** The exact band arithmetic and m-sequence checks in
  `verify_506_middle_band.py`; the audited bounded-defect/sparse-lag notes;
  the count-one witness note and its independent audit; the coverage map.
* **Failed approaches.** The near-full unique-window argument loses its
  constant as `h` grows past `6L/5`; the degree-6 single-placement
  moment primitive fails once `h-L >= L/5`; the de Bruijn count-one
  obstruction is outside the band (`h = 4^(L-1) > K`); the dense and
  `64K`-dense rows do not reach below `K`.
* **Recommended next packet.** Prove or refute the sketched scale-scan
  length discovery at `1/(16V)` tolerance under `(C_Q)` for the whole band;
  independently, seek a length certificate not based on a single count-one
  pattern (e.g. a shared-scale moment certificate) or a restricted-model
  obstruction covering the spectrum stage on the m-sequence family.
* **Branch and commit.** `research/506-s49-midband-20261211`; the note and
  verifier are committed on that branch (commit recorded in its history).

# The O5 anchor-off vote at `B = L`: `A^{L-2}CG` decided by a tail-pattern automaton, and a tail-run class beyond near-constant words (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **research note, proved here modulo the labelled audited imports of
Section 1, plus exact finite verification; unaudited; no general lower
bound is claimed, no milestone completion is claimed, and it is not
Lean-checked. The universal O5 statement stays OPEN.**

Session 50, 2026-12-15, branch `research/506-s50-o5anchor-20261215`, based on
`origin/optimal-noisy` with `origin/research/506-s50-o5massaudit-20261215`
merged first (so that [x10-o5-mass-506.md](x10-o5-mass-506.md) and its audit
[x10-o5-mass-review-506.md](x10-o5-mass-review-506.md) are present). This
packet is the follow-up named by the mass packet: it decides the third
family `A^{L-2}CG`, left undecided there because the 24-block method is
vacuous for its two-letter patterns, and it proves the needed
`(P-sound)` conclusion on an explicit class beyond the near-constant
families. It builds on [x10-o5-vote-506.md](x10-o5-vote-506.md) (audited in
[x10-o5-vote-review-506.md](x10-o5-vote-review-506.md)), on
[x10-anchor-off-506.md](x10-anchor-off-506.md) and
[x10-anchor-su-506.md](x10-anchor-su-506.md) with their audits, and on the
dated correction to Section 3.1 of [m2-plan-506.md](m2-plan-506.md): the
displayed `r_d` reduction is refuted, and nothing here revives it.

Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. No merged note is edited except the O5 progress entry of
Section 6. No Lean, no manuscript or slide change.

Companion exact verifier:
[verify_506_x10_o5_anchor.py](verify_506_x10_o5_anchor.py) (standard library
and `fractions.Fraction` only; no randomness; no floating point in any
decision).

Labels: **proved here** (argument from the literal read law and the labelled
audited imports), **imported audited** (proved in a named note with an
independent audit PASS at that scope), **verified finite** (exact bounded
computation; evidence only for the displayed instances), **open**,
**conjecture** (labelled; none is used).

## 0. Result

* **`A^{L-2}CG` is decided at every `L >= 400` (proved here).** The word
  lies in `SING \ H^(16)` with `R > 1/4` (in fact
  `R >= (L-32)(19/20)^15/60 >= 368(19/20)^15/60 > 2.84`), its hit origins
  are characterised exactly (Lemma 3.2), and a tail-pattern automaton over
  an arc of `L-32` truth-`A` positions gives the one-read located
  probability bound `P <= F(L-32) <= F(368) = 0.203807066594447... <
  0.20381 <= 1/3`, where `F(m)` is the exact automaton probability of
  Section 2. The located bad mass satisfies `B_r <= 1/20` at every counter
  `r`: at `A`-counters `B_r <= 2/60` by multiplicity, and at the two
  singleton counters `B_r = P - P_0 <= F(368) (1 - p_loc)
  = 0.046830447375617... < 0.04684 <= 1/20`, by independence of a central
  block from the tail arc. The imported audited gate theorem therefore
  gives slice `(P-sound)` on this family. No correct-majority claim is
  made from `B_r <= 1/20` (the FKG-free margin need not be positive when
  `P` is this small); soundness is the gate's abstention.
* **A named class beyond near-constant words (proved here).** Let
  `TAIL(292)` be the class of Section 4: slice truths in
  `SING \ H^(16)` with `R > 1/4`, with `A^15` immediately before `c*`, and
  with some arc of `292` consecutive `A` positions. On this class
  `P <= F(292) = 0.331769314270525... < 0.33177 <= 1/3` at every
  `L >= 400`, so the gate theorem gives slice `(P-sound)` (abstention at
  the located gate, hence at every counter including the anchor counter
  `r = 0`), with no `B_r <= 1/20` claim on the class. The length `292` is
  the least for this tail route (`F(291) > 1/3`, exact). The subfamily
  `A^{350} C G^{L-351}` lies in the class at every `L >= 400` with
  `R >= 320 (19/20)^15/60 > 2.47`, so the class is nonempty at every
  `L >= 400` with an unbounded number `L - 350` of non-`A` positions,
  far beyond the near-constant families `A^{L-1}C` and `S1`. The family
  `A^{L-2}CG` itself lies in `TAIL(292)`; Section 3 additionally proves
  its `B_r` bound, which the class argument does not give in general.

The universal vote bound on `{S in SING \ H^(16) : R(S) > 1/4}` stays
**OPEN**; O5 stays **OPEN**. Nothing here exhibits a truth with
`P > 1/3`, and nothing here is a lower bound.

## 1. Setting and imports

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`L >= 400` for the slice statements, `u >= 3`, and `C_506`, `H_10`, `N*`,
Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) (imported
audited). At the slice `B = L`, `C_506(L) = H_10(L)` is the set of primitive
length-`L` words, and one read has law
`q_S(y) = (1/L) sum_x prod_i K(S_{x+i}, y_i)`.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P/V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-SPEC) | at `h = L`, `C_506(L) = H_10(L)` = primitive words | composition3 Section 1.1 | imported audited |
| (I-YARD) | `10^-8 L(t+ln L) <= N*(L,L,delta)` (inside (I-GATE)'s constant) | composition3 `X5(3)` | imported audited |
| (I-DEF) | `ANCHOR` Definition 2.1, `SING`, `H^(16)`, located reads and hit origins | [x10-anchor-506.md](x10-anchor-506.md) Sections 0, 2 + audit | imported audited |
| (I-SU) | `r_d = sum_j K(W_j^(d), W_j)`, `R = sum_{d != 0} r_d`, `P[located at d] <= r_d` | [x10-anchor-su-506.md](x10-anchor-su-506.md) Section 3 + audit | imported audited |
| (I-SINGLE) | singleton-origin bound `P_d <= min(r_d, 1/60)` for `d != 0`, and `B_r <= (L - mult(S[p+r]))/60` | [x10-o5-vote-506.md](x10-o5-vote-506.md) Lemmas 2.1, 4.2 + [audit](x10-o5-vote-review-506.md) | imported audited |
| (I-GATE) | repaired gate theorem: if `P <= 1/3` then `ANCHOR` abstains at the located gate except with probability at most `3 x 2^{-(u+2)} <= 2^-u` at `n = 4L(u+2)`, `L >= 400`, `S in SING`; `(P-sound)` on that class with `C_0 <= 6 x 10^8` | [x10-o5-vote-506.md](x10-o5-vote-506.md) Theorem 4.1 as repaired (R-O5V-1) in [x10-o5-vote-review-506.md](x10-o5-vote-review-506.md) | imported audited |
| (I-Z) | rotated word `Z[t] = Y[t+i0]`, `i0 = p - x`: the conditional law of `Z` given the start is the same product law for every start, so the positions of `Z` are independent with truth letter `S[p+t]`; events in `Z`-coordinates on disjoint position sets are independent | [x10-o5-mass-506.md](x10-o5-mass-506.md) Section 2 + [audit](x10-o5-mass-review-506.md) Section 1 | imported audited |

No unaudited statement is used as a premise.

**Notation.** For `S in SING`, `c*` is the least letter of multiplicity `1`,
at position `p`; `W_j = S[p-j .. p-j+15]` (`j = 0..15`);
`lambda = (19/20)^15/60`, the `j = 15` term of `r_d` at a good shift;
`P_d = P[located at d]`, `P = sum_d P_d`;
`bad(r) = {d != 0 : S[p+r-d] != S[p+r]}` (`r` a counter offset);
`B_r = sum_{d in bad(r)} P_d`. A hit is a pair `(j,t)` with
`Y[t..t+15] = W_j`; its origin is `t+j`; the read is *located* if all hits
share one origin, and *located at `d`* if that origin is `i0 - d` where
`i0 = p - x` is the true origin for start `x`. In `Z`-coordinates the true
origin shift `d = 0` is position `0`, and located at `d` is active origin
`-d`. `D` denotes the set of observed non-`A` positions.

## 2. The tail-pattern automaton

**Lemma 2.1 (tail hits in an `A`-arc; proved here).** *Let `S in SING` with
`W_15 = A^15 c*` (equivalently `S[p-15 .. p-1] = A^15`). Let `I` be a cyclic
interval of `m` consecutive positions, all letter `A` in `S` (in
`Z`-coordinates, an interval of `m` truth-`A` positions). Let `T_I` be the
number of occurrences in `I` of the observed pattern `A^15 c*` wholly
inside `I` (the `c*` at a position `q in I` whose preceding 15 positions,
also in `I`, are observed `A`). Then each counted `q` is a hit origin (a
`W_15` hit ending at `q`), distinct `q` give distinct origins, and a
located read has `T_I <= 1`.*

*Proof.* Rotation by `i0` sends cyclic windows of `Y` to cyclic windows of
`Z` preserving the pattern strings and sending hit origins to hit origins
shifted by `-i0`; this is the imported (I-Z) coordinate change. An
occurrence wholly in `I` is a length-16 window of `Z` equal to
`W_15 = A^15 c*`, i.e. a hit with origin its final (the `c*`) position.
Two occurrences end at distinct positions, hence have distinct origins;
a located read has one origin among all its hits, so `T_I <= 1` on it.
`[]`

**Lemma 2.2 (exact automaton and monotonicity; proved here, values
verified finite).** *For a truth-`A` segment of length `m` the probability
`F(m) := P[T_I <= 1]` is computed exactly by the finite automaton with
state `(run, c)`, `run` the trailing observed-`A` count capped at `15`,
`c` the occurrence count capped at `2`, initial state `(0,0)`, and
per-position weights `A : 57`, `c* : 1`, other letter `: 2` (over `60`):
an `A` increments `run`; a `c*` increments `c` iff `run = 15` and resets
`run` to `0`; any other letter resets `run` to `0`. `F(m)` is
nonincreasing in `m`. Exactly, `F(291) > 1/3 >= F(292)`, with
`F(292) = 0.331769314270525... < 0.33177` and
`F(368) = 0.203807066594447... < 0.20381` (verifier [A]).*

*Proof.* The state is a sufficient statistic for the future evolution of
the count capped at `2`: whether the next position completes an
occurrence depends only on the trailing `A`-run (capped at `15`, beyond
which it stays `15`), and the cap at `2` preserves the event
`{count <= 1}`. Initial `run = 0` at the segment start enforces
"wholly inside `I`". Positions of `Z` on a truth-`A` interval are
independent by (I-Z), with the displayed weights for every letter `c* != A`
(also `c* != A` here since at least the 15 preceding truth letters are
`A`, so `A` is not a singleton). Monotonicity is by coupling: extending
the segment can only add occurrences, so `{T <= 1}` shrinks. The values
are exact integer DP over the `16 x 3` states scaled by `60^m` (verifier
[A], cross-checked against brute-force enumeration at generalised small
pattern length). `[]`

## 3. The family `A^{L-2}CG` decided

**Definition 3.0.** `F_CG`: `S = A^{L-2} C G`, `L >= 400`, cyclically. In
`Z`-coordinates (rotate so `p = 0`): truth `C` at `0`, `G` at `1`, `A`
elsewhere. The patterns are `W_j = A^j C G A^{14-j}` for `j = 0..14` and
`W_15 = A^15 C`.

**Lemma 3.1 (membership and `R`; proved here).** *For every `L >= 400`,
`A^{L-2}CG` is primitive, lies in `SING \ H^(16)`, and has
`R >= (L-32) lambda >= 368 lambda > 2.84 > 1/4`. At `L = 400` the exact
value is `R = 24792334186858730067289/6635520000000000000000`
(verified finite, the audited value), and on the `368` good shifts
`r_d = (19/20)^15/60 + 15 (19/20)^14/60^2`.*

*Proof.* `C` and `G` occur once and `A` occurs `L-2 >= 2` times, so the
least singleton is `C` and `S in SING`. A period shift fixes the unique
`C`, hence is `0`: primitive. The `A`-run has length `L-2 >= 398`, so
`A^16` occurs at least twice and `S notin H^(16)`. Call a centre
`c = p - d` good if the cyclic interval `[c-15, c+15]` contains neither
defect (`p` nor `p+1`); the centres excluded are those within `15` of
`p` (`31` centres), within `15` of `p+1` (`31`), with overlap `30`, so
`32` centres are excluded and `L-32` are good, all with `d != 0`. For a
good centre every `W_j^(d)` is `A^16` (its window lies in the interval),
so by (I-SU) `r_d >= K(A^16, W_15) = lambda` (the `j = 15` term; at
`L = 400` the verifier confirms the full displayed `r_d`, the other
terms being at Hamming distance `2`). Since `R = sum_{d != 0} r_d` and
`(L-32) lambda` increases in `L`, `R >= 368 lambda > 2.84 > 1/4` for
every `L >= 400`. `[]`

**Lemma 3.2 (hit characterisation; proved here).** *For `F_CG`, write
`a(q)` for the cyclic distance from `q` back to the nearest observed
non-`A` position before `q`, and `b(q)` for the cyclic distance from
`q+1` forward to the nearest observed non-`A` position after `q+1`
(lifts around the cycle; both are well defined since `q, q+1` below are
observed non-`A`). The hit origins of `Z` are exactly the positions `q`
with `Z[q] = c*` that are tail-active (`Z[q-15 .. q-1]` all `A`) or
CG-active (`Z[q+1] = G` and `a(q) + b(q) >= 16`). Hence `Z` is located
iff exactly one such `q` exists.*

*Proof.* A length-16 window of `Z` equals `W_15 = A^15 C` iff it ends at
a `C` whose preceding 15 positions are `A`; its origin is that `C`
position (tail-active). For `j <= 14` a window equals `W_j` iff it has
`C` at offset `j`, `G` at offset `j+1`, and `A` elsewhere; with
`q` the `C` position and start `s = q - j in [q-14, q]`, this is
`Z[q] = C`, `Z[q+1] = G`, and no other non-`A` in `[s, s+15]`; the
origin is `s + j = q`. Lift positions to integers around `q`: let
`prev = q - a(q)` and `next = q + 1 + b(q)` be the nearest non-`A`
positions on each side in the lift. A valid start exists iff
`max(q-14, prev+1) <= min(q, next-16)`; the cross inequalities are
`b(q) >= 1` and `a(q) >= 1` (automatic), and `prev+1 <= next-16` iff
`a(q) + b(q) >= 16`. So CG-active is exactly the existence of a
`W_j`-hit (`j <= 14`) with origin `q`, and origins coincide with the
active set by definition of origin in `Z`-coordinates. Located means
one origin among all hits. `[]`

**Lemma 3.3 (activity at `0`; proved here).** *On `F_CG`,
`P[0 is active] = (19/20)^16 * 7/4`, which equals the imported `p_loc`
fraction `2019089894973348173767/2621440000000000000000`
(verified finite equality).*

*Proof.* Position `0` is active iff `Z[0] = C` and (tail:
`Z[-15 .. -1]` all `A`, i.e. `a(0) >= 16`) or (CG: `Z[1] = G`,
`a(0) = k <= 15`, `b(0) >= 16 - k`). The left positions (`<= -1`), `Z[0]`,
`Z[1]`, and the right positions (`>= 2`) are disjoint, hence independent
by (I-Z); every non-site truth there is `A`, observed `A` with
probability `19/20` and non-`A` with probability `1/20`. Partitioning
by `a(0)` (the events for `k = 1..15` and for `a(0) >= 16` are disjoint
and exhaustive),

```
P[0 active] = (19/20) [ (19/20)^15
    + (19/20) sum_{k=1}^{15} (19/20)^{k-1} (1/20) (19/20)^{15-k} ],
```

where `(19/20)^{15-k} = P[b(0) >= 16-k]` is the probability that
positions `2 .. 16-k` are all observed `A`. Each summand is
`(1/20)(19/20)^14`, the sum is `(15/20)(19/20)^14`, and the bracket is
`(19/20)^15 (1 + 15/20)`; with the outer factor this is
`(7/4)(19/20)^16`. `[]`

**Theorem 3.4 (`P` and `B_r` on `F_CG`; proved here modulo (I-SINGLE)).**
*For every `L >= 400` and every counter `r`: `P <= F(368) < 0.20381
<= 1/3` and `B_r <= 1/20`.*

*Proof.* In `Z`-coordinates let `I = {17, ..., L-16}` (representatives
`0..L-1`), an interval of `L-32` truth-`A` positions disjoint from the
central block `{-15, ..., 16}` (`32` positions). By Lemmas 2.1 and 3.2
every tail occurrence wholly in `I` is an active origin in `I`, and a
located read has exactly one active origin, so
`P = P[X = 1] <= P[T_I <= 1] = F(L-32) <= F(368)` by Lemma 2.2
monotonicity (here `X` counts active origins of Lemma 3.2).

For `B_r`, multiplicities of `F_CG` are `A : L-2`, `C : 1`, `G : 1`.
At an `A`-counter `|bad(r)| = L - (L-2) = 2`, so (I-SINGLE) gives
`B_r <= 2/60 = 1/30 <= 1/20`. At the two singleton counters (`r = 0`
the `C` at `p`, and `r = 1` the `G` at `p+1`), `bad(r)` is every nonzero
shift (a singleton letter differs from every other position's letter),
so `B_r = P - P_0 = P[X = 1 and the active origin is not at 0]`. This
event implies `0` not active and `T_I <= 1`. The first event depends
only on positions `-15..15` (Lemma 3.3's partition uses no position
outside `[-15, 15]`; `16` is included in the central block for safety),
the second only on `I`; the sets are disjoint, so by (I-Z) they are
independent and

```
B_r <= P[T_I <= 1] * (1 - P[0 active])
    <= F(368) (1 - p_loc) = 0.046830447375617... < 0.04684 <= 1/20,
```

using Lemma 3.3 and Lemma 2.2 monotonicity. `[]`

**Corollary 3.5 (slice `(P-sound)` on `F_CG`; proved here modulo
(I-GATE)).** *`F_CG` lies in `SING \ H^(16)` with `R > 1/4` and
`P <= 1/3` at every `L >= 400`, so (I-GATE) applies: `ANCHOR`
returns no verified output except with probability at most
`3 x 2^{-(u+2)} <= 2^-u` at `n = 4L(u+2)`, `u >= 3`; slice `(P-sound)`
holds on the family with `C_0 <= 6 x 10^8`.*

*Remark.* No vote-margin conclusion is drawn from `B_r <= 1/20` here:
with `P <= 0.20381` the FKG-free margin `P - 2B_r - 1/10` is not shown
positive, and soundness is by abstention at the located gate.

## 4. A tail-run class beyond near-constant words

**Definition 4.1 (`TAIL(292)`).** `S` at the slice `B = L`, `L >= 400`,
with `S in SING \ H^(16)`, `R(S) > 1/4`, least singleton `c*` at `p`,
`S[p-15 .. p-1] = A^15`, and some `292` consecutive cyclic positions of
`S` all equal to `A`.

**Theorem 4.2 (`(P-sound)` on `TAIL(292)`; proved here modulo (I-GATE)).**
*For every `S in TAIL(292)` and every `L >= 400`, `P <= F(292) <= 1/3`;
hence by (I-GATE) `ANCHOR` returns no verified output except with
probability at most `3 x 2^{-(u+2)} <= 2^-u` at `n = 4L(u+2)`, `u >= 3`,
i.e. slice `(P-sound)` holds on the class with `C_0 <= 6 x 10^8`. The
conclusion is by abstention at the located gate and therefore covers
every counter, including the anchor counter `r = 0`. No bound
`B_r <= 1/20` is claimed on this class.*

*Proof.* `W_15 = A^15 c*` by the preceding-15 condition. Choose an
interval `I` of `292` consecutive `A`-truth positions inside the
hypothesised run. By Lemma 2.1 a located read has `T_I <= 1`, so
`P <= P[T_I <= 1] = F(292) <= 1/3` by Lemma 2.2, for every `L >= 400`
(the bound uses only the fixed arc, uniformly in `L`). (I-GATE)
concludes. `[]`

**Lemma 4.3 (nonvacuity, beyond near-constant; proved here).** *For
every `L >= 400` the word `A^{350} C G^{L-351}` lies in `TAIL(292)`:
it is primitive, in `SING \ H^(16)`, has `R >= 320 lambda > 2.47 > 1/4`,
`A^15` before its `C`, and a run of `350` letters `A`. Its number of
non-`A` positions is `L - 350`, unbounded in `L`.*

*Proof.* Counts are `A : 350`, `C : 1`, `G : L-351 >= 49`; the least
singleton is `C`, at `p`, and the preceding `350` positions are `A`
(so in particular the preceding `15` and a `292`-arc). Primitivity:
a period fixes the unique `C`. Not `H^(16)`: `A^16` repeats in the run.
For `R`, the centres `c` with `[c-15, c+15]` inside the `A`-run are
`p-335, ..., p-16` (`320` centres, all with `d = p-c != 0`), and as in
Lemma 3.1 each contributes `r_d >= lambda` (the `j = 15` term, with
`W_15^(d) = A^16`). Hence `R >= 320 lambda > 2.47 > 1/4`. `[]`

*Remark.* The proof of Theorem 4.2 imposes no condition on the letters
outside the chosen `292`-arc, the `15` positions before `p`, and the
class hypotheses (`SING`, `R > 1/4`, `notin H^(16)`, primitivity at the
slice). `F_CG` itself satisfies Definition 4.1 (its `A`-run before
`p` has length `L-2 >= 398`); Theorem 3.4's `B_r` bound is additional
information specific to that family, not a class-wide claim.

## 5. What remains

* The universal O5 vote bound on `SING \ H^(16)` with `R > 1/4` stays
  **OPEN**. `TAIL(292)` requires a `292`-run of `A` and `A^15` before
  `c*`; truths with `P > 1/3` are neither exhibited nor excluded.
* The located-mass bound `B_r <= 1/20` in general at the anchor
  counter remains open; on `TAIL(292)` it is not claimed (the gate
  route needs no majority), and on `F_CG` it is proved in Theorem 3.4.
* Whether other pattern families (e.g. clean two-sided windows around
  `c*`, where every `W_j` is single-`c*`) lower the required run length
  below `292` is not pursued here; no such claim is used.
* `(P-complete)` on `U \ E_16`, `B > L`, and composition remain open.
  O5 stays **OPEN**.

## 6. Gap-map update

*Gap-map update made by this packet:* a progress paragraph under O5 in
[m2-gap-map-506.md](m2-gap-map-506.md). The O5 label is unchanged (OPEN).

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o5_anchor.py` (exact `Fraction`
and integer arithmetic, no randomness, no floating point in any
decision; 69 exact checks):

* `[A]` the tail DP values `F(291) > 1/3 >= F(292)`, `F(292) < 0.33177`,
  `F(368) < 0.20381`, `F(398)`, strict decrease on samples, and
  generalised small-pattern brute-force cross-checks of the DP;
* `[B]` exhaustive toy characterisations of the CG hit origins from the
  literal pattern definition (cycle/window `(L,k) = (8,3)` and `(9,4)`,
  every letter assignment);
* `[C]` the exact `L = 400` profile of `A^{398}CG`: counts, `c*`, `p`,
  primitivity, failure of `H^(16)`, `W_15`, `W_0`, the exact audited
  `R`, the `368` good centres with their constant `r_d`, every bad-set
  size, and the tail segment disjoint from the central block;
* `[D]` the activity-at-`0` geometric sum, its closed form
  `(19/20)^16 * 7/4` and equality with `p_loc`, the product bound
  `< 0.04684 <= 1/20`, and the `368 lambda`, `368 r_good` arithmetic;
* `[E]` the `A^{350} C G^{L-351}` instances at `L = 400, 401`: counts,
  membership, exact `R > 2.47`, the preceding `350`-run, and the `320`
  good centres with `r_d >= lambda`;
* `[F]` note-text and gap-map checks.

## 8. Honesty

**Proved here (from the literal read law and the labelled audited
imports):** Lemma 2.1 (tail hits in an `A`-arc), Lemma 2.2 (tail
automaton correctness and monotonicity), Lemma 3.1 (`F_CG` membership
and `R` lower bound at every `L >= 400`), Lemma 3.2 (CG hit
characterisation), Lemma 3.3 (activity at `0`), Theorem 3.4 (`P` and
`B_r` bounds on `F_CG`), Theorem 4.2 (`(P-sound)` on `TAIL(292)` modulo
(I-GATE)), Lemma 4.3 (nonvacuity subfamily at every `L >= 400`).
Corollaries additionally use the imported gate theorem.

**Verified finite (exact, bounded):** the values in verifier blocks
[A]-[F]. The DP ranges over all category sequences of a segment via a
finite automaton whose state merging is justified in Lemma 2.2 (not a
sampling argument); the toy characterisation enumerates every letter
assignment; the `R` profiles enumerate every shift and window at
`L = 400` (and `401` for the subfamily instance). Monte Carlo was used
only as a scratch sanity check during preparation and is not relied on
anywhere; no Monte Carlo claim is made in this note.

**Imported audited:** the statements of the Section 1 table at their
scopes.

**Open:** the universal vote bound on `SING \ H^(16)` for `R > 1/4`;
a `B_r` bound beyond `F_CG` (in particular at the anchor counter in
general, and on `TAIL(292)`); the conditional `19/20` inequality in
general; `(P-complete)` on `U \ E_16`; `B > L`; composition into `X10'`.
No general lower bound is claimed and no milestone is completed.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`:
  (a) decide `A^{L-2}CG` exactly: bound its located probability `P`
  and bad-vote mass `B_r` by an exact finite automaton, and either
  prove `(P-sound)` via the conditional gate theorem or show its
  hypothesis fails; (b) prove `B_r <= 1/20` (or the needed
  `(P-sound)` conclusion) on an explicit class beyond near-constant
  words, especially at a general anchor counter, or give an exact
  counterexample in `SING \ H^(16)` with `R > 1/4`.
- **Result.** (a) Decided: `P <= F(368) < 0.20381 <= 1/3` and
  `B_r <= 1/20` at every counter (singleton counters via
  `P - P_0 <= F(368)(1-p_loc) < 0.04684`), so the gate theorem gives
  slice `(P-sound)` on `A^{L-2}CG` at every `L >= 400`. (b) The
  `(P-sound)` conclusion is proved on the explicit class `TAIL(292)`
  (preceding `A^15`, a `292`-arc of `A`, `R > 1/4`) via the same gate,
  covering every counter by abstention; no `B_r` claim is made there.
  The class contains `A^{350} C G^{L-351}` at every `L >= 400` (non-`A`
  count `L-350`, unbounded). No counterexample to the vote bound is
  exhibited; the universal statement stays open.
- **Epistemic class.** Analytical research note with exact finite
  verification: positive theorems on a named family and a named class
  modulo audited imports; unaudited, not Lean-checked, no milestone
  completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400` for the slice statements; Definition P/V;
  imports of Section 1 at their scopes.
- **Evidence.** Sections 2-4; `verify_506_x10_o5_anchor.py` (exact
  checks [A]-[F]).
- **Failed approaches.** The 24-block binomial method on
  `A^{L-2}CG` (recorded in the mass packet: pattern windows have
  probability `O(1/60^2)`, so the block bound is vacuous near `1/3`);
  using block indicators (`>=1` active per block) instead of the full
  tail-pattern count over the arc (the count automaton, not the
  indicators, reaches `<= 1/3` at length `292`); deriving a
  correct-majority claim from `B_r <= 1/20` on `F_CG` (margin not
  positive at this `P`; soundness is abstention).
- **Recommended next packet.** An independent audit of this note; a
  `B_r` bound at the anchor counter beyond `F_CG`, in particular on
  `TAIL(292)` or in general; and a lowering of the `292` run length by
  two-sided pattern automata, with the universal O5 statement left
  OPEN until fully proved.
- **Branch and commit.** `research/506-s50-o5anchor-20261215`, based on
  `origin/optimal-noisy` with the O5 mass audit branch merged first;
  signed commits per `AGENTS.md`, pushed to `origin` by the ssh URL.

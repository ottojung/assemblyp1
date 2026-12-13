# `SUPERLIN` obstruction at `B = L`: a certified homometric pair in `C3neq` (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note, new result (Goal C of the packet).** The packet's
Goals A and B are blocked by the obstacle named in the audited
`x10-decoder-506.md`: there is no known `O(nL)` all-lag statistic or
non-lag statistic that certifies the truth on `SUPERLIN \ COVER`. This
note instead delivers Goal C: an exact certified obstruction (a pair of
genomes) showing that no `O(nL)` estimator of the reversal-invariant lag
type can work on `(SUPERLIN \ COVER) \ (A_dag u H_R1)` at the required
scale, and states the weaker statement the composition could use. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered.
No Lean, no manuscript change, no milestone-completion claim, no general
lower bound. Repaired per the independent audit
`docs/research/x10-superlin-audit-506.md` at `ca668084`
(`origin/research/506-s50-supobaudit-20261213`; PASS with repairs R1-R7,
no FAIL). Session 50, 2026-12-13, branch
`research/506-s50-supobfix-20261213`, based on `origin/optimal-noisy` at
`4f24b359` (packet base `876f1e6a`).

Companion finite verifier:
[`verify_506_x10_superlin.py`](verify_506_x10_superlin.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision). Recorded
output is in Section 8.

Labels: **proved here** (argument in this note), **imported audited**
(proved in a named independently audited note, at that scope),
**verified finite** (exact bounded computation; evidence for the listed
instance only), **open**, **conjecture** (labelled, unproved).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`L >= 2`, `C_506 = C_506(L)` as in
[composition3-promise-506.md](composition3-promise-506.md) Section 1,
and `H_10 = {S in C_506 : |S| = L}`. The slice is `B = L`.

**Definitions (imported audited, as corrected by the anchor reaudit).**

- `COVER_anchor(L) = (H_V u H_ACAG^bal) u NP1-home` [anchor §5.2].
- `SUPERLIN(L) = SING u C2odd u C3neq u REFL` [anchor §5.2]:
  `SING` = {a letter of multiplicity 1}, `C2odd`/`C3neq` the pair-list
  count classes, `REFL` the reflection-mate family.
- `A_dag(L)` = primitive length-`L` words possessing a cyclic 9-mer
  occurring exactly once with total false-match weight `W <= 1/20`,
  defined for `400 <= L <= 4^9`, empty for `L > 4^9` [anchor §2].
- `RES(L) = H_10 \ [ COVER_anchor(L) u SUPERLIN(L) u A_dag(L) ]` [anchor §5.2].
- `H_R1(L)` = `{S in H_10 : L >= 10 and R1mult(G9(D(S)))}` where `R1mult`
  is the multiplicity reading (every vertex has total non-loop out-edge
  multiplicity at most 1) [x10-decoder §2, audited].

**The decoder-half remainder after the `H_R1` branch (tag 12, audited):**
`H_10 \ VC = (RES \ H_R1) u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)) u (NP1-home \ VC)`
[x10-decoder §6.2, audited]. This packet addresses the middle piece:
`(SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)`.

**Definition L1 (lag-type statistic; repair R3).** For a read `w` of
length `L` and lag `d`, let `M_d(w)[(a,b)] = #{j : 0 <= j <= L-1-d,
w[j]=a, w[j+d]=b}` be the linear ordered pair count at lag `d`. A statistic
of the read multiset is of **lag type** if it is a function of the ordered
pair counts at lags `(M_d)_{d=0}^{L-1}` of the reads (letter counts are
`M_0`) and is **invariant under reversing every read**. In particular every
function of the unordered lag profiles `(M_d + M_d^T)_d` is of lag type.

**- Theorem O (obstruction for lag-type statistics, proved here).** *There
exist primitive length-`L` words `S, T in C_506` with `L = 402 >= 400`,
both in `(SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)`, such that:*

1. *(same letter statistics)* `S` and `T` have identical letter counts
   (`A: 399, C: 3, G: 0, T: 0`).
2. *(homometric)* `S` and `T` have identical ordered pair counts at
   **every** lag `d = 0..L-1` (verified finite, all 402 lags).
3. *(different classes)* `S` and `T` are **not** rotations of each other.

*`S = C A^66 C A^200 C A^133` (C at positions `{0, 67, 268}`); `T = C A^66 C A^133 C A^200`, cyclically from the C at 134 (C at positions `{134, 201, 335}`).*

*Consequence.* Every lag-type statistic (Definition L1) has the same
distribution on reads from `S` and from `T`: `T` is a rotation of the
reflection of `S`, the start is uniform, and the substitution channel is
symmetric (`K(a,b) = K(b,a)`), so `q_T(y) = q_S(rev y)` for every read `y`
(the reversal identity; Section 3). Hence any `O(nL)` estimator based on a
lag-type statistic produces identical output distributions on reads from
`S` and from `T`. Since `S` and `T` are different rotation classes, such
an estimator errs on at least one, with worst-case error `>= 1/2`, which
exceeds `delta <= 1/8` at the required scale `n >= C N*`. **No `O(nL)`
lag-type estimator can work on `(SUPERLIN \ COVER) \ (A_dag u H_R1)` at
the required scale.** Verified finite in `verify_506_x10_superlin.py`
(457 checks, all pass).

**Not covered: ordered lag counts (repair R3).** The theorem is **false**
for the larger class of all ordered lag-count statistics. At `L = 402`,
`eps = 1/20`, the single ordered lag count `M_101[(C,A)]` is computable in
`O(L)` per read, hence `O(nL)` total, and its exact distributions under
`S` and under `T` differ: the integers
`V[k] = P(M_101[(C,A)] = k) * (402 * 60^402)` differ for every `k = 0..3`
(verified finite, Section 8 block [K]). Noiselessly the ordered pair-count
distribution at lag 101 already differs. Indeed the full ordered profile
`(M_d)_d` determines the read (induction on `L-1-d`; audit Section 3.3), so
ordered lag counts are not reversal-invariant in general.

**Weaker statement for the composition.** The composition cannot use a
pure reversal-invariant lag-statistic decoder on `SUPERLIN` (in particular
on `C3neq` or `REFL`) words: such statistics are blind to reflection. The
weaker statement the composition could use is that an `O(nL)` decoder
exists on `(SUPERLIN \ COVER) \ (A_dag u H_R1)` **only if it uses
information outside the reversal-invariant lag class** - for instance
oriented (directional) read information, which distinguishes a word from
its reversal at `h = L` (a read is a forward traversal of the genome; the
reversed word gives a backward traversal), or ordered lag counts, which
are already separated at one lag by the counterexample above. A decoder
that restricts itself to reversal-invariant lag statistics cannot close
this piece; the composition must either exclude `C3neq`/`REFL` from the
`X10'` decoder home class (handling them by another route or a separate
case) or use a decoder that exploits oriented read information beyond lag
statistics. This is **not** a general lower bound against arbitrary
algorithms; it is an obstruction for the reversal-invariant lag class
only.

## 1. Scope, sources and imports

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`
symmetric substitution; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching
allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-DEF) | Definitions of `SUPERLIN`, `COVER_anchor`, `A_dag`, `RES`, `H_R1`, `C3neq` | [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) §2, §5.2 (re-audited PASS with repairs, definitions at the corrected scope, at `37e84131`); [x10-decoder-506.md](x10-decoder-506.md) §2 | imported audited (re-audited) |
| (I-DECOMP) | Exact remainder identity `H_10 \ VC = (RES \ H_R1) u ((SUPERLIN \ COVER) \ (A_dag u H_R1)) u (NP1-home \ VC)` | [x10-decoder-506.md](x10-decoder-506.md) §6.2; audit PASS with repairs R-1..R-4 at `2f7a4fd8` | imported audited |
| (I-HR1) | `H_R1` closed on the slice: tag-12 `R1mult` Euler branch `(P-complete)` at `c_R1 = 3x10^12`, slice `(P-sound)` at `C0 = 3x10^12`, `O(nL)` | [x10-decoder-506.md](x10-decoder-506.md) Theorems R12-C/R12-S/V12; audit PASS | imported audited |
| (I-ANCH) | `A_dag` slice decoder (tag 11), `(P-complete)` at `C0 = 3x10^13`, slice `(P-sound)` Corollary V.1 | [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Theorems A, V, Corollary V.1; reaudit PASS | imported audited |
| (I-X5) | `N*` monotone in `B`; `N*(L,L,2^-u) >= 10^-8 L(u+lnL)` | composition3 `X5`(1)(3) | imported audited |
| (I-P) | Definition P ((P-complete), (P-sound)) and Definition V | composition3 §3.2 (audited) | imported audited |

Nothing unaudited is used in a proof. The obstruction pair, its
membership in the target set, its homometricity, and the error
consequence are proved here (Sections 2-4) and checked exactly by the
companion verifier (Section 8, verified finite; evidence for the listed
instances only, the `L = 402` pair and the family lengths).

## 2. The obstruction pair

Fix `m = 67`, `L = 6m = 402 >= 400`. Work over `{A,C,G,T}`, cyclically.

**Definition (repair R1).** `S = C A^66 C A^200 C A^133`, i.e. `C` at
positions `{0, 67, 268}` and `A` elsewhere. `T = C A^66 C A^133 C A^200`,
cyclically from the `C` at position 134, i.e. `C` at positions
`{134, 201, 335}` and `A` elsewhere. In the gap form the exponents are
distances to the next `C`, not literal runs of `A`.

Equivalently, the `C`-positions are the scaled homometric 3-subsets
`{0,1,4}*m = {0, 67, 268}` and `{2,3,5}*m = {134, 201, 335}` of `Z_6`
scaled by `m`. The unscaled pair `{0,1,4} ~ {2,3,5}` in `Z_6` is
homometric: both have pairwise distance multiset `{1,2,3}` (they are
reflections of each other). Scaling by `m` preserves homometricity in
`Z_{6m}`.

**Lemma 1 (S and T are in the target set.)**

*(a) `S, T in C_506`.* Both are primitive: the three `C`'s are at
non-equidistant positions, so no nontrivial rotation preserves the word.
At `h = L` the singleton own-length `L`-spectrum fibre is automatic for
primitive words (the `L` cyclic `L`-windows are the `L` distinct
rotations). Hence `S, T in C_506` with `|S| = |T| = L`. (Verified
finite, Section 8 block [E].)

*(b) `S, T in SUPERLIN` (via `C3neq`).* `C` occurs exactly 3 times in
each word, at cyclic gaps `{67, 201, 134}` (and `{67, 134, 201}` for
`T`), which are not all equal (equilateral would require `134, 134, 134`).
Hence both are count-3 non-equilateral, i.e. in `C3neq subseteq
SUPERLIN`. (Verified finite, Section 8 block [F].)

*(c) `S, T not in COVER_anchor`.* Not in `H_V = ((H) ∩ R1 ∩ {L>=100}) u {L<=9}`:
`R1mult` fails at vertex `A^8`, which has three non-loop out-edges
(`A^8C`, once before each `C`), total non-loop out-multiplicity `3 > 1`.
Not in `H_ACAG^bal`: `G`-count is `0 < ceil(L/8) = 51`. Not in
`NP1-home`: `L = 402 < 2000`, so the class is empty. Hence not in
`COVER_anchor`. (Verified finite, Section 8 blocks [G]-[H].)

*(d) `S, T not in A_dag`.* The gaps between consecutive `C`'s are
`67, 201, 134`, all `> 8`, so no cyclic 9-mer contains two `C`'s. Every
9-mer type containing a `C` is a junction type (`C A^8`, `A C A^7`, …,
`A^8 C`) and appears exactly 3 times (once per `C`); `A^9` appears many
times. No 9-mer is unique, so no unique 9-mer has `W <= 1/20`; `S, T
not in A_dag` (`A_dag` requires a unique 9-mer with `W <= 1/20`).
(Verified finite, Section 8 block [I]: all 10 nine-mer types have count
>= 2; the 9 junction types appear exactly 3 times.)

*(e) `S, T not in H_R1`.* `R1mult` fails at vertex `A^8` (non-loop
out-multiplicity `3 > 1`, verified finite block [G]). Hence `S, T not in
H_R1`.

Together (b)-(e): `S, T in (SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)`,
the target set. ∎

**Lemma 2 (homometricity.)** `S` and `T` have identical ordered pair
counts at every lag `d = 0..L-1`: for all letters `a,b` and all `d`,
`#{j : S[j]=a, S[(j+d) mod L]=b} = #{j : T[j]=a, T[(j+d) mod L]=b}`.

*Proof.* `T` is obtained from `S` by reflection combined with a
rotation: the `C`-position multiset `{0,67,268}` reflects to
`{402-0,402-67,402-268} = {402,335,134} ≡ {0,335,134}`, which rotated
by `201` gives `{201, 134, 335} = {134, 201, 335}` = `T`'s positions
(repair R2; with the linear reverse convention the unique shift is 200).
Reflection preserves
the multiset of pairwise distances between `C`'s (`{67,134,201}` for
both), and pair counts of a binary (`A`/`C`) word at all lags are
determined by the `C`-position distance multiset: `pc(d)[(C,C)]` is the
number of `C`-pairs at distance `d`, and `pc(d)[(C,A)]`,
`pc(d)[(A,C)]`, `pc(d)[(A,A)]` follow from the `C` positions and the
letter counts. Letter counts are identical (`A:399, C:3`). Hence all
pair counts at all lags agree. (Verified finite exactly on all 402
lags, Section 8 block [C].) ∎

**Lemma 3 (different rotation classes.)** `S` and `T` are not rotations
of each other. The cyclic gap sequence of `S` is `(67, 201, 134)` (the
gaps between consecutive `C`'s in forward order). Cyclic shifts are
`(67,201,134)`, `(201,134,67)`, `(134,67,201)`. The gap sequence of `T`
is `(67, 134, 201)`, which is not among them. Hence `T` is not a
rotation of `S`. (Verified finite, Section 8 block [D].) ∎

## 3. The obstruction theorem

**Theorem O (restated; repair R3).** No `O(nL)` estimator based on a
lag-type statistic (Definition L1 in Section 0: a function of the ordered
lag counts that is invariant under reversing every read) can achieve the
target on `(SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)` at the required
scale.

*Proof.* Let `A` be any estimator whose decisions are functions of a
lag-type statistic. `T` is a rotation of the reflection of `S` (Lemma 2),
the read start is uniform, and the channel is symmetric
(`K(a,b) = K(b,a)`); a noisy read from `T` is therefore the reverse of a
noisy read from `S`. Formally `q_T(y) = q_S(rev y)` for every read `y`
(the reversal identity). Any statistic invariant under reversing every
read has the same distribution under `S` and under `T`. Hence `A`
produces identical output distributions on reads from `S` and from `T`.

Since `S` and `T` are different rotation classes (Lemma 3), no single
output can be a rotation of both. Therefore `A` errs on at least one of
`S, T`, with worst-case error `>= 1/2`. The goal requires error
`<= delta <= 1/8` at `n >= C N*(B,L,delta)`. Since `1/2 > 1/8 >=
delta`, `A` fails the target on this pair. The required scale `n >= C
N*` does not help: the indistinguishability is exact (same distribution
of every lag-type statistic), not a concentration gap that more samples
close. ∎

**Scope.** This is an obstruction for the *reversal-invariant lag class*
of estimator only. It is not a general lower bound: an estimator that uses
oriented read information (the forward/backward traversal direction,
which distinguishes a word from its reversal at `h = L`) is not ruled
out, and neither are ordered lag counts (the exact `M_101[(C,A)]`
counterexample in Section 0). Nor is it a lower bound against superlinear
algorithms (all-lag pair statistics, computable in `O(nL log L)` by FFT
or `O(nL^2)` directly, distinguish `S` from `T`).

## 4. Weaker statement for the composition

The composition theorem [composition3-promise-506.md](composition3-promise-506.md)
Theorem 3.1'' requires each branch to be promise-certified on its full
home class. The `X10'` decoder branch must be `(P-complete)` on the full
`H_10` at `c_10 N*` with a slice-sound certificate at `B = L`. After the
`H_R1` branch (tag 12), the decoder half is open exactly on
`(RES \ H_R1) u ((SUPERLIN \ COVER) \ (A_dag u H_R1)) u (NP1-home \ VC)`.
This packet closes none of that (Goal C: obstruction on the `SUPERLIN`
piece; `NP1-home \ VC` is being handled by another helper; `RES \ H_R1`
remains open).

**Weaker statement the composition could use (reversal-invariant form;
repair R3).** On `(SUPERLIN \ COVER) \ (A_dag u H_R1)`, an `O(nL)` decoder
exists **only if it uses information outside the reversal-invariant lag
class**. Concretely:

- A pure reversal-invariant lag-statistic decoder cannot close this piece
  (Theorem O). The composition cannot rely on `O(nL)` reversal-invariant
  lag statistics to decode `C3neq` or `REFL` words in this set.
- Ordered lag counts are already outside that class: the exact
  `M_101[(C,A)]` counterexample at `L = 402` separates `S` from `T` at one
  `O(nL)` lag.
- The oriented read structure at `h = L` *does* distinguish `S` from
  `T` (recall `T` is a rotation of the reflection of `S`): a read is a
  forward traversal of the genome, and the reflected word yields a
  backward traversal, producing different ordered read sequences. A
  decoder that exploits this directional information (beyond
  reversal-invariant lag statistics) could in principle close the piece,
  but no such `O(nL)` decoder is known or proved here.
- Alternatively, the composition could exclude `C3neq`/`REFL` (and more
  broadly `SUPERLIN \ COVER`) from the `X10'` decoder home class and
  treat them as a separate case, accepting that `X10'` is not fully
  closed at `O(nL)` without a non-lag decoder or a superlinear method.

This is the precise content of what remains: the composition's `X10'`
obligation requires either an `O(nL)` decoder on
`(SUPERLIN \ COVER) \ (A_dag u H_R1)` that is not a reversal-invariant lag
statistic, or an explicit exclusion of that piece from the home class with
a separate handling story. No milestone completion is claimed.

## 5. Limitations and failed approaches

- **No general lower bound.** Theorem O rules out only reversal-invariant
  lag-type `O(nL)` estimators. It does not rule out other `O(nL)`
  estimators (oriented-read information is available at `h = L`, and
  ordered lag counts are separated by the counterexample) or superlinear
  estimators (all-lag pair statistics distinguish `S` from `T`).
- **General family (Proposition G; repair R4).** The construction is not
  special to `L = 402`. Let `L >= 30` and let `g1, g2, g3 >= 9` be
  pairwise distinct with `g1+g2+g3 = L`, and put
  `S = C A^(g1-1) C A^(g2-1) C A^(g3-1)`,
  `T = C A^(g1-1) C A^(g3-1) C A^(g2-1)`.
  Then `S` and `T` are primitive members of `C_506` with identical letter
  counts (`A: L-3, C: 3`), identical ordered pair counts at every lag and
  different rotation classes; for `L >= 400` both lie in
  `(SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)`.
  *Proof (reproduced from the independent audit, Section 4).*
  (1) Homometric: both have `C`-distance multiset
  `{+-g1, +-g2, +-g3}`, and for a binary word with three `C`'s the pair
  matrix at each lag is determined by it (Lemma 2).
  (2) Different rotation classes: `(g1,g2,g3)` and `(g1,g3,g2)` are not
  cyclic shifts when the gaps are pairwise distinct.
  (3) Primitive: a rotation fixing the word fixes the 3-element `C`-set,
  which forces an equilateral triple; distinct gaps are not equilateral.
  At `h = L` the fibre is automatic, so `S, T in C_506` and in `H_10`.
  (4) `C3neq`, hence `SUPERLIN`: three `C`'s, non-equilateral.
  (5) Not `H_R1`, not `H_V`: all gaps are `>= 9`, so each `C` is preceded
  by at least eight `A`'s and `A^8 -> A^7 C` occurs exactly three times;
  vertex `A^8` has non-loop out-multiplicity 3.
  (6) Not `H_ACAG^bal`: `G`-count `0 < ceil(L/8)`.
  (7) Not `NP1-home`: the class is empty for `L < 2000`; for `L >= 2000`,
  a `p`-periodic `W`, `p | L`, `p <= sqrt(L/ln L)`, within Hamming
  distance 1 of `S` matches at least two of the three `C`'s in one residue
  class, forcing `L/p - 3 >= sqrt(L ln L) - 3 > 1` defects.
  (8) Not `A_dag`: gaps `>= 9` give at most one `C` per 9-window, so each
  `A^j C A^(8-j)` occurs exactly 3 times and `A^9` occurs `L-27 >= 3`
  times; no unique 9-mer (and `A_dag` is empty for `L > 4^9`). ∎
  The verifier checks the certificates exactly for `L = 30..200` and
  `L in {400, 402, 500, 1000, 1600, 2000, 4000}` (direct pair counts at
  `L in {30, 60, 120, 200, 402}`); the all-`L` statement is the proof
  above. The note's pair is the instance `L = 402`, gaps `(67,201,134)`.
- **Goal A not attempted.** Closing all of
  `(SUPERLIN \ COVER) \ (A_dag u H_R1)` with an `O(nL)` decoder is
  blocked by the audited obstacle: no `O(nL)` all-lag statistic or
  non-lag statistic certifying the truth there is known.
- **Goal B not attempted.** Closing an explicit large subfamily exactly
  would require a new `O(nL)` decoder for some `SUPERLIN` subclass; none
  is known (all pair-list rows are `O(nL log L)` or worse, with no
  verified certificate).

## 6. Relation to the scope lock

Exactly `eps = 1/20`; no other noise rate. The estimator is blind to
`h` and `B`. The obstruction uses neither `h` nor `B`. Time is `O(nL)`
for the verifier side; the obstruction is about what can be computed in
that budget. `N*` is as in composition3 Section 1.2. No Lean, no
manuscript change, no milestone-completion claim.

## 7. Failed approaches

- **Homometric pair over `SING`.** Searched for homometric `SING` pairs
  (a letter of count 1) at small `L`; none found (the singleton letter
  acts as an anchor that breaks homometricity). The successful pair uses
  `C3neq` (count 3) instead.
- **Reversal pair `S` vs `reverse(S)` with ordered pair counts.** Gives
  transposed (not equal) pair counts, so an ordered pair-count
  estimator at the right lag can distinguish them. The scaled homometric
  3-subset construction avoids this by giving exactly equal pair counts
  at all lags.
- **All-lag `O(nL)` estimation.** No construction known; the FFT front
  end is `O(nL log L)`, and the converse convolution reduction is a
  labelled one-way conjecture (pairlist Theorem 6.1 as repaired).

## 8. Finite verifier

`python3 docs/research/verify_506_x10_superlin.py` (standard library
and `fractions.Fraction` only; exact integer/Fraction arithmetic; no
randomness; no floating point in any decision; runs in a few seconds).
It checks: [A] `L = 402 = 6*67 >= 400`, the literal `A`-power forms have
length 405 and the wrong `C` positions, and the corrected run forms equal
the position-set words (repair R1); [B] identical letter counts
`A=399, C=3`; [C] identical ordered pair counts at all 402 lags
(homometric) plus the same cyclic gap multiset, and the reflection shift
201 (linear reverse 200; repair R2); [D] different rotation classes; [E]
both primitive; [F] both in `C3neq` (count-3, gaps `{67,134,201}`,
non-equilateral) hence `SUPERLIN`; [G] `R1mult` fails at `A^8` (non-loop
out-multiplicity 3) hence not in `H_R1`; [H] not in `H_ACAG^bal`
(`G`-count `0 < 51`), `NP1-home` empty (`L<2000`), not in `H_V` (`R1`
fails); [I] no unique 9-mer (all 10 types count >= 2, exactly 9 junction
types count exactly 3) hence not in `A_dag`; [J] both in the target set
`(SUPERLIN \ COVER) \ (A_dag u H_R1)`; [K] the channel is symmetric and
has unit rows, reversal-invariant lag statistics have the same
distribution, and the ordered lag count `M_101[(C,A)]` has different
exact noisy distributions under `S` and `T` (all four entries
`k = 0..3` differ; repair R3); [L] the obstruction conclusion for the
reversal-invariant class; [M] the Proposition G certificates for
`L = 30..200` and `L in {400,402,500,1000,1600,2000,4000}` (repair R4).

Some `ok(...)` lines are restatements of earlier computations or of prose
(e.g. the summary lines in [B]-[J] and all of [J]); the independent
computations are the `require(...)` checks that precede them (repair R6).

Recorded output 2026-12-13, **abridged** (the 402 `[C] pair counts match
at lag d` lines are omitted; every other line is shown verbatim; repair
R7):

```
[ok] [A] L = 402
[ok] [A] L >= 400 (A_dag range)
[ok] [A] literal C A^67 C A^201 C A^134 has length 405, not 402
[ok] [A] literal C A^67 C A^201 C A^134 has C positions {0,68,270}, not {0,67,268}
[ok] [A] correct run form S = C A^66 C A^200 C A^133
[ok] [A] correct run form T = C A^66 C A^133 C A^200 (cyclic, from the C at 134)
[ok] [B] identical letter counts
[ok] [B] counts are A=399, C=3
[ok] [B] letter counts identical: A=399, C=3, G=0, T=0
[ok] [C] identical ordered pair counts at all L=402 lags (homometric)
[ok] [C] same cyclic gap multiset
[ok] [C] same cyclic gap multiset {67, 134, 201} (homometric by reflection)
[ok] [C] note reflection i->L-i gives C positions {0,134,335}
[ok] [C] note reflection plus rotation by 201 gives T
[ok] [C] linear reverse convention: unique shift 200
[ok] [D] S and T are different rotation classes
[ok] [D] S and T are different rotation classes (no shared rotation)
[ok] [E] S is primitive
[ok] [E] T is primitive
[ok] [E] both primitive; at h=L the singleton own-length fibre is automatic
[ok] [F] S has exactly 3 C's
[ok] [F] T has exactly 3 C's
[ok] [F] S gaps non-equilateral
[ok] [F] T gaps non-equilateral
[ok] [F] same gap multiset
[ok] [F] both in C3neq: count-3 non-equilateral, gaps [67, 134, 201]
[ok] [F] C3neq subseteq SUPERLIN, so both in SUPERLIN
[ok] [G] S: R1mult fails (some vertex has non-loop out-multiplicity >1)
[ok] [G] T: R1mult fails
[ok] [G] S: A^8 has non-loop out-multiplicity 3
[ok] [G] T: A^8 has non-loop out-multiplicity 3
[ok] [G] R1mult fails at A^8 (multiplicity 3 > 1): both not in H_R1
[ok] [H] G-count 0 < ceil(L/8)=51: not H_ACAG^bal
[ok] [H] L=402 < 2000: NP1-home empty
[ok] [H] not in H_ACAG^bal (G-count 0 < 51), not in NP1-home (L<2000)
[ok] [H] not in H_V (R1 fails), hence not in COVER_anchor
[ok] [I] S: no unique 9-mer
[ok] [I] T: no unique 9-mer
[ok] [I] no unique 9-mer (all 10 types have count >= 2): not in A_dag
[ok] [I] exactly 9 junction 9-mer types (A^j C A^(8-j), j = 0..8) appear exactly 3 times
[ok] [I] 9 junction 9-mer types each appear exactly 3 times
[ok] [J] both in C_506 (primitive, singleton fibre at h=L)
[ok] [J] both in (SUPERLIN \ COVER_anchor) \ (A_dag u H_R1), the target set
[ok] [K] channel symmetric: K(a,b) = K(b,a)
[ok] [K] channel rows sum to 1
[ok] [K] letter counts identical (B) and pair counts at all lags identical (C)
[ok] [K] reversal-invariant lag statistics have the same distribution on S and T
[ok] [K] noiseless L=402: ordered pair-count distribution at lag 101 differs, S vs T
[ok] [K] exact noisy L=402, eps=1/20: P(M_101[(C,A)] = k), k <= 3, differs, S vs T
[ok] [K] exact noisy L=402: all four entries k = 0..3 differ
[ok] [K] exact noisy L=402: under S, M_101[(C,A)] and M_101[(A,C)] differ at k <= 3
[ok] [L] S and T are different rotation classes but reversal-invariant-lag-indistinguishable
[ok] [L] worst-case error >= 1/2 > delta <= 1/8: obstruction certified for that class
[ok] [M] Proposition G certificates hold for L = 30..200 and L in {400,402,500,1000,1600,2000,4000}
[ok] [M] the L=402 pair (gaps 67,201,134) is an instance of Proposition G
OK: all 457 x10-superlin obstruction checks passed
```

The computations are evidence for the listed instances (`L = 402`, the
toy/single-lag distributions, and the family lengths) only; the
all-parameter obstruction argument is the proof of Theorem O in
Section 3, and the all-`L` family statement is Proposition G in Section 5.

## 9. Ledger

- **Question.** Goal C of the packet: give an exact certified
  obstruction (pair of genomes) showing that no `O(nL)` estimator of
  the reversal-invariant lag type can work on `(SUPERLIN \ COVER) \
  (A_dag u H_R1)` at the required scale (#506 milestone 2, exactly
  `eps = 1/20`, estimator blind to `h` and `B`, time `O(nL)`,
  `N_A <= C N*` uniformly), and state the weaker statement the
  composition could use. Goals A (close all) and B (close a subfamily)
  are blocked by the audited obstacle (no `O(nL)` all-lag or non-lag
  statistic certifying the truth there).
- **Result.** **Goal C delivered, repaired per the independent audit at
  `ca668084`.** Theorem O: an explicit pair
  `S = C A^66 C A^200 C A^133`, `T = C A^66 C A^133 C A^200` at
  `L = 402`, both primitive in `C_506`, both in
  `(SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)` (via `C3neq`; not in
  `H_V`/`H_ACAG^bal`/`NP1-home`/`A_dag`/`H_R1`), homometric (identical
  letter counts and identical ordered pair counts at all 402 lags), but
  different rotation classes. Hence every reversal-invariant lag-type
  `O(nL)` estimator gives identical output on both and errs with
  probability `>= 1/2 > 1/8 >= delta`. The theorem is false for ordered
  lag counts: at `L = 402` the single `O(nL)` count `M_101[(C,A)]` has
  different exact distributions (all `k = 0..3`). Proposition G: the
  same construction works for every `L >= 30` and lies in the target set
  for every `L >= 400`. Weaker statement for the composition: the
  `SUPERLIN` piece cannot be closed by a pure reversal-invariant
  lag-statistic `O(nL)` decoder; it requires information outside that
  class (oriented reads or ordered lag counts), an exclusion from the
  home class, or a superlinear method. No general lower bound claimed.
- **Epistemic class.** Analytical research note with exact finite
  verification. Theorem O is proved here from the labelled audited
  imports (Section 1) plus the explicit construction (Sections 2-3);
  Proposition G is proved in the independent audit and reproduced in
  Section 5. Finite checks (457 checks) are exact computations, evidence
  for the listed instances (`L = 402`, the single-lag counterexample,
  family lengths) only. No Lean result.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`;
  `B = L` slice; primitive circular singleton-fibre truths; `n` iid
  uniform-start oriented reads; `N*` and Definition P/V as in
  composition3; imported audited definitions of `SUPERLIN`, `COVER`,
  `A_dag`, `RES`, `H_R1` at their corrected scopes.
- **Evidence.** Proofs in Sections 2-5; verifier output in Section 8
  (457 exact checks: corrected word forms, membership, homometricity at
  all lags, reflection shift, rotation class separation, primitivity,
  the exact noisy single-lag counterexample, and Proposition G family
  certificates); source notes/audits in Section 1 and the independent
  audit at `ca668084`.
- **Failed approaches.** `SING` homometric pairs (none exist; the
  singleton anchors the word); reversal pairs with ordered pair counts
  (transposed, distinguishable at the right lag); all-lag `O(nL)`
  estimation (no known construction); the original ordered-count reading
  of Theorem O (false: `M_101[(C,A)]` separates `S` from `T`); the
  original literal `A`-power word forms (length 405, wrong `C`
  positions); the original rotation shift 134 (correct shift 201). Goal A
  and Goal B not attempted: both require a new `O(nL)` statistic/decoder
  that is not known to exist.
- **Recommended next packet.** (i) Re-audit this repaired note at the
  audit's R1-R7 list. (ii) If the composition adopts the weaker
  statement, specify the exclusion/separate-handling story for
  `SUPERLIN \ COVER` in `X10'`. (iii) Continue with `RES \ H_R1`
  (candidate generation beyond `R1`) and `NP1-home \ VC` (being handled
  by another helper). (iv) Assess whether oriented-read information or a
  bounded number of ordered lag counts yields an `O(nL)` decoder for
  `C3neq`/`REFL`.
- **Branch and commit.** Branch
  `research/506-s50-supobfix-20261213`, based on `origin/optimal-noisy`
  at `4f24b359` (packet base `876f1e6a`); this note and
  `verify_506_x10_superlin.py` are the only files changed by the packet
  (signed commits, no merge into `main`, no GitHub post).

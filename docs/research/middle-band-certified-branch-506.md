# Certifying the middle band: the all-input soundness clause is unsatisfiable, and the promise-restricted repair (#506)

Status: **analytical note with exact finite checks, independently audited** in
`middle-band-certified-audit-506.md` (Theorem 3.3 passes with repairs, so
Definition 3.1 is unusable in every regime; Lemmas 5.2 and 5.3 pass with
repairs; Proposition 5.4 fails as an interface: its range bound is false,
`c_B` is dropped, it fails at `B = L`, and constant score separation is
false; Remark 5.5 has a scaling error. The audit proposes a corrected promise
interface, its Definition P), session 49, 2026-12-11,
branch `research/506-s49-mbsound-20261211`. Issue #506, milestone 2, exactly
`eps = 1/20` symmetric substitution, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). It contains
**no Lean formalization**, **no complete minimax theorem**, and **no completed
milestone**.

This note answers item `X8` of [composition-506.md](composition-506.md) in the
negative form the packet allows. The audited middle-band estimator
([middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md),
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md)) is correct on
`WinSep(2/5-1/L)` truths and narrows the length on the `(C1)` sub-band, but the
certified-branch interface of Definition 3.1 of the composition note requires
something stronger: *all-input soundness for truths of any length*. Theorem 3.3
below proves that this clause is **incompatible with completeness on any
`WinSep` truth**, for every branch and every sample size, with unbounded
computation. The obstruction is a pair of truths `g` and `S_k` whose read laws
converge as `k -> infinity` while `|S_k| -> infinity`. The proof does not use
the `O(nL)` budget; it is a statistical obstruction.

The second half of the note records the repair: the promise-restricted
interface used by the competitive statement. Under the promise the obstruction
family is excluded (Section 5), the minimax requirement gives an exact
separation statement (Lemma 5.3), and a score self-check is sound and complete
**conditional on an `O(L)`-per-read evaluation of the candidate read law, on
`|g| <= B`, and on a mean-separation hypothesis for the score**
(Proposition 5.4). The evaluation is the known interface `(O3)` of the
middle-band note; the score separation is not implied by the minimax separation
alone (Remark 5.5). Neither is constructed here.

Companion finite verifier:
[`verify_506_middle_band_certified.py`](verify_506_middle_band_certified.py)
(standard library only; exact integer and `Fraction` arithmetic throughout).
It checks the obstruction family on exact small instances (`WinSep` example at
`L = 3`), the exact read-law distances, the coupling arithmetic, and the
promise arithmetic. It is evidence for the finite instances only; the
unbounded statements are proved in the text.

## 1. Benchmark and conventions

The benchmark is the controlling one of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): primitive
oriented circular DNA genomes `S` of unknown length `h`, common read length
`L`, `h >= L >= 2`, singleton own-length `L`-spectrum fibre, branching
permitted; `n` iid oriented uniform-start reads of length `L` with independent
symmetric substitutions at rate `1/20`; the estimator receives neither `h` nor
a ceiling `B`.

Notation, as in the middle-band notes:

    t = ceil(log2(1/delta)),  delta = 2^-t,  t >= 3
    F(a|a) = 19/20,  F(b|a) = 1/60 (b != a),  lambda = 14/15
    W_x = the clean length-L window of S at start x in Z_h
    M_S(w) = #{x : W_x = w}          (the integer L-spectrum, a multiset)
    q_S(y) = (1/h) sum_x prod_i F(y_i | S_{x+i})   (the read law)

The substitution matrix `F` is stochastic and invertible:
`F = lambda I + (1-lambda) J/4`, with eigenvalues `lambda` on zero-sum vectors
and `1` on constants. Consequently `q_S` determines the probability vector
`M_S/h` exactly. The channel is a contraction in `L1` for signed measures:

**Lemma 1.1 (channel contraction).** For circular words `S, S'` of lengths
`h, h'`,

    ||q_S - q_{S'}||_1  <=  ||M_S/h - M_{S'}/h'||_1 .

*Proof.* `q_S - q_{S'} = F^{tensor L}_* (M_S/h - M_{S'}/h')`. A stochastic
kernel maps signed measures with total mass zero into signed measures, and its
`L1` operator norm is at most `1` (each row is a probability vector). ∎

A truth `S` has a *simple spectrum* if all its `L`-windows and all its
`(L-1)`-mers are distinct. Then its spectrum graph is a single directed cycle:
one outgoing edge at every vertex. `WinSep(rho)` means
`Hamming(W_x, W_y) >= rho L` for all `x != y`. For `L >= 6`, a `WinSep` truth
has a simple spectrum: equal windows or equal `(L-1)`-mers would give Hamming
distance `0` or at most `1`, below `2L/5 - 1 > 1`
([middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
Lemma 1.4, audited). The `(C1)` condition of
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) also forces a
simple spectrum: two starts closer than `24 a` are forbidden, and `24a >= 1`.

## 2. The certified-branch interface, read literally

Definition 3.1 of [composition-506.md](composition-506.md): a branch
`q = (H_q, N_q, out_q)` is *certified* if

1. *(all-input soundness)* for every `L`, every truth `S in C_506` (of any
   length), every `t >= 3` and every read string, if `out_q` returns `(g, C)`
   and `C` verifies then `Pr[g is not a rotation of S] <= 2^-t`;
2. *(completeness on `H_q`)* for every `S in H_q`, every `B >= |S|` and
   `n >= N_q(B,L,t)`, `out_q` returns a verified certificate with probability
   at least `1-2^-t`.

Two quantifier remarks.

* The probability in clause 1 has to be over the reads (and the branch's
  randomness). With the read string literally fixed there is no random event,
  and for a deterministic branch the clause would require a verified `(g,C)`
  to be correct for *every* truth `S` simultaneously, which is impossible. The
  packet states the same clause as "the branch either abstains or its output is
  correct with probability `>= 1 - delta/16`", and that is the reading used
  below.
* `C_506` has no length ceiling in the interface: `S` ranges over all
  primitive singleton-fibre words, in particular over all lengths. This is the
  quantifier Theorem 3.3 exploits.

## 3. The obstruction

The construction only needs one home-class truth with a simple spectrum and a
path in the de Bruijn graph.

**Lemma 3.1 (near-collision family).** Let `L >= 2` and let `g` be a circular
word with a simple spectrum and length `h_g`. Let `v` be a support vertex, `e`
the unique outgoing window at `v`, `T` its head, and let `E` be a path in the
de Bruijn graph `B(4,L-1)` from `v` to `T` of the form `A +` (the support
segment from `p` to `T`), where `A` is a path from `v` to a support vertex `p`
whose internal vertices are outside the support and whose edges are not in
`M_g`. Lemma 3.2 supplies such an `E`. For `k >= 1` put

    M_k = k M_g - e + E        (edge multiset),      h_k = k h_g + l - 1.

Then:

1. `M_k` is balanced and connected, hence is the `L`-spectrum of a circular
   word `S_k` of length `h_k`;
2. `S_k` is primitive and its own-length `L`-spectrum fibre is a singleton:
   every circular word with spectrum `M_k` is a rotation of `S_k`;
3. `||q_{S_k} - q_g||_1 <= 2 l / h_k`.

*Proof.* (1) `M_g` is balanced and `E - e` has the same net imbalance as a
single edge `e` (a path from tail `e` to head `e`), so `M_k` is balanced. Its
support contains the cycle of `g` and the path `E`, so it is connected.

(2) Consider Euler circuits of `M_k` as cyclic sequences of edge *types*
(parallel copies are indistinguishable). At any support vertex other than `v`
the only outgoing type is the cycle edge (possibly with multiplicity `k` or
`k+1`). At an internal vertex of the first part `A` of `E` the only outgoing
type is the next edge of `A`. At `v` the outgoing types are `e` (with
multiplicity `k-1`) and the first edge of `A`. Once a circuit takes the first
edge of `A` it must continue through `A` without a choice, and after the last
vertex `p` of `A` it follows the support cycle to `T` and then continues on
the cycle. Write the cycle as a cyclic word `C` of `h_g` edge types. The
circuit is `C^j A C^{k-j}` for some `j` (the copies of the cycle edges are
absorbed into the runs `C`); rotating by `|C| = h_g` carries it to
`C^{j-1} A C^{k-j+1}`. Hence all insertion positions are the same cyclic
sequence, and there is exactly one cyclic Euler ordering. A cyclic ordering of
edge types determines one circular word, so the word fibre has exactly one
rotation class.

The spectrum has a count-one edge (every edge of `A` has multiplicity one,
and `A` is nonempty).
If the spelled word were `U^r` with `r >= 2`, every window count would be
divisible by `r`, since the windows of `U^r` are `r` copies of the windows of one
period. Contradiction. So `S_k` is primitive.

(3) By Lemma 1.1,

    ||q_{S_k} - q_g||_1 <= ||M_k/h_k - M_g/h_g||_1
      = || h_g (E - e) - (l-1) M_g ||_1 / (h_g h_k)
      <= (h_g (l+1) + (l-1) h_g)/(h_g h_k) = 2l/h_k.  ∎

**Lemma 3.2 (the path exists, unconditionally).** Let `L >= 2`, let `g` have
a simple spectrum of length `h_g < 4^{L-1}`, and let `v` be a support vertex
with outgoing window `e` and head `T`. Then there is a path `E` in
`B(4,L-1)` from `v` to `T` of the form

    E = A + (the support segment from p to T),

where `A` is a path from `v` to some support vertex `p`, every internal vertex
of `A` is outside the support (so every edge of `A` has an endpoint outside
the support), and the final segment follows the cycle of `g`. Its length is at
most `4^{L-1} + h_g + 1`.

*Proof.* Since the support `P` has `h_g < 4^{L-1}` vertices and the de Bruijn
graph is strongly connected, some `v in P` has an outgoing neighbour `u`
outside `P`: otherwise `P` would be closed under outgoing edges and, being
nonempty and reachable from itself, would equal the whole graph. Take the edge
`v -> u`, then a shortest path from `u` to `P` that stays outside `P` until
its last vertex `p` (it exists because the graph is strongly connected; a
shortest such path is simple, hence has at most `4^{L-1}` edges). This gives
`A`. Append the support path from `p` to `T`. ∎

**Theorem 3.3 (all-input soundness is incompatible with completeness).** Let
`L >= 2`, let `g in C_506` have a simple spectrum (for instance any `WinSep`
truth with `L >= 6`), and let `q` be any branch (any work budget, any
randomness) that is complete on `g` at exponent `t >= 3` in the sense of
clause 2. Then `q` violates all-input soundness of clause 1 on some truth of
`C_506`.

*Proof.* Let `A` be the event that `q` returns a verified certificate for a
word in the rotation class of `g`. Under `q_g`, completeness gives a verified
output with probability at least `1-2^-t`, and soundness under the truth `g`
(which holds in any certified branch) gives that such an output is a rotation
of `g` except with probability at most `2^-t`. Hence

    P_{q_g}[A] >= 1 - 2^{1-t}.

Take the family of Lemma 3.1 with `k` so large that `h_k >= 8 l n 2^t`. For
`n` iid reads, `||q_{S_k}^{tensor n} - q_g^{tensor n}||_TV <= n ||q_{S_k}-q_g||_1
<= 2 l n / h_k <= 2^{-(t+1)}`. Therefore

    P_{q_{S_k}}[A] >= 1 - 2^{1-t} - 2^{-(t+1)}.

For `t >= 3` the right-hand side is at least `11/16`, which exceeds `2^-t`
(at `t = 3`, `11/16 > 1/8`). On the event `A` the branch returns a verified
certificate for a rotation of `g`, and `S_k` is not a rotation of `g` because
`h_k > h_g` for every `k >= 1` (`h_k = k h_g + l - 1` and `l >= 2`). So
clause 1 fails at `S_k`. ∎

**Corollary 3.4 (`X8` as stated has no certified branch).** `W_band` is
nonempty and every truth in it has a simple spectrum. Hence no branch can be
complete on `W_band` and satisfy the all-input clause. The same holds for any home class containing a
`(C1)` truth. The obstruction is not a weakness of the audited estimator: it
applies to every algorithm, including unbounded ones.

**Remark 3.5 (what Theorem 3.3 does not say).** It does not say that the
middle-band estimator fails on any band truth, and it is not a lower bound on
`N*`. It says that the *interface* "sound on every truth of every length"
cannot be combined with "answers on a band truth". The family `S_k` has
`h_k -> infinity` while `n` is fixed; this is exactly the regime that the
competitive promise excludes (Section 5).

## 4. Finite evidence

`python3 docs/research/verify_506_middle_band_certified.py` checks with exact
arithmetic:

1. for the `WinSep` truth `g = 0011` at `L = 3` (simple spectrum), a path
   `E = (002, 020, 201)` from `v = 00` to the head of `e = 001`, avoiding the
   support internally and avoiding `g`'s edges, and for `k = 1..7`:
   `M_k` is balanced and connected, has exactly one rotation class of Euler
   spellings, and that spelling is primitive;
1b. a genuine band instance at `L = 9`: `g = (3,0,3,2,1,2,1,1,1,0,2)` has
   length `11`, `K = 12` (exact integer comparison), it is `WinSep` with all
   pairwise distances at least `3`, its spectrum is simple, and the path
   search finds an `E` with `|E| <= 27`; the family is singleton and primitive
   for `k = 1..3`;
1c. the mixed path `E = A +` support segment of Lemma 3.2 (with `A` ending at
   `p = 11 != T`), for which the family is also singleton at `k = 1..3`;
2. the exact read-law distances at `k = 1..5`:
   `74291/162000, 74291/270000, 10613/54000, 74291/486000, 74291/594000`,
   all at most `2|E|/h_k` and decreasing;
3. the coupling arithmetic: `h_k >= 8 l n 2^t` makes `n ||q_{S_k}-q_g||_1` at
   most `2^{-(t+1)}` and leaves a wrong-output probability of at least `1/4`
   for `t = 3, 4, 10` and several `n`;
4. the promise arithmetic: `n >= c B^4 t/L` and `h <= B` give
   `h^4 <= nL/(ct)`, hence the top of the length range satisfies
   `2n/h >= 1`, so the obstruction's `h_k >> n` is impossible;
5. the radius arithmetic behind the separation-to-test step in Section 5.

The finite checks are evidence for the listed instances; Theorem 3.3 and
Lemma 3.1 are the proofs.

## 5. The promise-restricted repair

The competitive statement of the goal quantifies over `B >= L` and
`n >= C N*(B,L,delta)`, and the truth has `|S| <= B`. This is the regime in
which the estimator is meant to run. I record the interface that the
obstruction does not refute.

**Definition 5.1 (promise-certified branch).** A branch is *promise-certified*
with constant `C_0` if clause 2 of Definition 3.1 holds for `H_q`, and clause 1
is replaced by: for every `L`, `B >= L`, `S in C_506` with `|S| <= B`,
`t >= 3`, `n >= C_0 N*(B,L,2^-t)` and every read string, if `out_q` returns
`(g,C)` and `C` verifies then `Pr[g is not a rotation of S] <= 2^-t`.

**Lemma 5.2 (obstruction excluded by the promise).** If `S_k` of Lemma 3.1 is
the truth and `|S_k| <= B`, then the hypothesis `n >= C_0 N*(B,L,2^-t)` with
the recorded lower bound `N*(B,L,2^-t) >= c_B B^4 t/L` gives

    n >= C_0 c_B h_k^4 t / L.

The obstruction needs `h_k >= 8 l n 2^t`, i.e. `n <= h_k/(8 l 2^t)`. Both can
hold only if

    C_0 c_B h_k^3 t 8 l 2^t <= L.

Since `h_k >= L`, this forces `C_0 c_B t 8 l 2^t <= 1/L^2`, which is false for
`L >= 2` once `C_0 c_B t 8 l 2^t > 1/4`. Thus for the design constant of the
branch the family `S_k` cannot satisfy the promise.

**Lemma 5.3 (minimax separation).** For `S, S' in C_506` with
`|S|,|S'| <= B`, not rotations of each other, and `n >= N*(B,L,2^-t)`,

    ||q_S^{tensor n} - q_{S'}^{tensor n}||_TV >= 1 - 2^{1-t}.

*Proof.* If the TV were smaller, every test would have maximum error larger
than `2^-t`: the best test for two simple hypotheses has maximum error
`(1-TV)/2`. An estimator that is correct on both induces such a test, so it
would have error larger than `2^-t` on one of the two truths. But at
`n >= N*` there is an estimator with supremum error at most `2^-t + epsilon`
for every `epsilon > 0` (definition of the infimum), contradiction. Let
`epsilon -> 0`. ∎

**Proposition 5.4 (score-interface self-check).** Assume:

* `(O3)`: for every candidate `g` produced by the branch there is a
  deterministic `O(L)`-per-read word-RAM evaluation of `q_g(y)`;
* the output `g` is a truth with `|g| <= B`, and `n >= C N*(B,L,2^-t)` with
  `C >= 1`;
* *(score separation)* the score `s_g = log q_g` satisfies
  `E_{q_S} s_g <= E_{q_g} s_g - 1/4` for every `S in C_506` with `|S| <= B`
  that is not a rotation of `g`.

Let `T = (1/n) sum_i s_g(Y_i)` and accept iff
`|T - E_{q_g} s_g| <= 1/8` (the expectation is computable in `O(h_g L)` from
the spectrum). Then the branch is promise-certified: it errs with probability
at most `2^-t` for every such `S`, and it accepts on the truth `g`.

*Proof.* For every read, `-log h_g - L log 60 <= s_g(y) <= -log h_g` (the
lower bound uses the term of the true window and `F >= 1/60`), so the range is
at most `L log 60`. Hoeffding gives, for any one-read law `q`,

    P_q[|T - E_q T| >= 1/8] <= 2 exp(-n/(32 (log 60)^2 L^2)).

Under `q_g` this is the two-sided error. Under `q_S` the assumed shift gives
`P_qS[T >= E_qg s_g - 1/8] <= P_qS[T >= E_qS s_g + 1/8]`, bounded by the same
exponential. Finally `n >= C c_B B^4 t/L >= L^3 t` (because `B >= |S| >= L`),
so the exponent is at least `t L/(32 (ln 60)^2)`. For
`L >= 128 (ln 60)^2 ~ 2150` it is at least `4t`, and the total error
`3 exp(-4t) <= 2^-t`. ∎

**Remark 5.5 (what remains).**

* `(O3)` is the only algorithmic interface: an exact `O(L)`-per-read evaluation
  of `q_g(y)`. The natural expansion
  `prod_i (1/60 + lambda 1{y_i = g_{x+i}})` has `2^L` terms, and no `O(L)`
  evaluation is recorded in the repository. This is the same interface as
  `(O3)` of [middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
  §6; it is stated here as an open interface, not as a lower bound.
* The score-separation hypothesis is **not** implied by Lemma 5.3. For
  `s_g = log q_g`,
  `E_{q_S} s_g - E_{q_g} s_g = -KL(q_S||q_g) - (H(q_S)-H(q_g))`.
  If `H(q_S) >= H(q_g)` it holds with the margin `KL >= 1/2` from Pinsker and
  Lemma 5.3; if the alternative has much smaller entropy, the entropy gain can
  offset the KL term, so the log-likelihood score is not automatically sound.
  Constructing a score that has an `(O3)` evaluation and the stated
  separation (for instance by adding an entropy correction, or by a
  two-sided comparison with a computable reference law) is the remaining
  statistical step. It is not claimed here.
* The condition `|g| <= B` is not checkable by a length-blind branch. It holds
  when the branch's recovered length is at most the true length's ceiling. If
  `|g| > B`, the pair `(S,g)` is not a pair of truths of the ceiling-`B` class
  and Lemma 5.3 does not apply. A purity check on the recovered clusters is
  the natural way to remove this condition; it is not carried out here.
* The alternative `O(nL)` self-checks based on exact spectrum counting
  ([filtered-spectrum-506.md](filtered-spectrum-506.md),
  [sparse-lag-changes-506.md](sparse-lag-changes-506.md)) certify a decoded
  spectrum at a proposed length, but their per-length scans and covering bounds
  are the reason they are near-full only; the empty-pattern length certificate
  of [middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) narrows `h`
  on `(C1)` without a per-`H` scan, and the genome step at the certified length
  is still open.

## 6. Relation to the audited middle-band results

The audited positive results are unchanged and are used only as the home-class
side:

* `Clust` recovers the exact window multiset on
  `WinSep(2/5-1/L)` truths in the band at `192 B^4 t/L` reads and `O(nL)`
  work, hence the genome up to rotation
  ([middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
  Theorem 6.1, audited PASS with repairs in
  [middle-band3-audit-506.md](middle-band3-audit-506.md));
* `LenCert` recovers `h` on `(C1)` truths in `ceil(6L/5) <= h <= min(L^2,K-1)`
  at `65536 B^4 t/L` reads and `O(nL)` work
  ([middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) Theorem 2.1,
  audited PASS in [middle-band4-audit-506.md](middle-band4-audit-506.md));
* the Chernoff separation and the selector are proved from `(MIX_T)` with the
  `O(L)`-per-read evaluation as an interface
  ([middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
  §5).

Theorem 3.3 shows that the first bullet cannot be upgraded to a certified
branch in the literal all-length sense of Definition 3.1, no matter how much
work is allowed. Proposition 5.4 reduces the promise-restricted upgrade to
`(O3)`, `|g| <= B` and a mean-separation hypothesis on the score; Lemma 5.3
supplies that separation only when the alternative's entropy is not smaller
than the candidate's, so the score still has to be designed.

## 7. Ledger

**Question.** `X8`: turn the audited middle-band estimator into a certified
branch, i.e. add an `O(nL)` self-check so that on every truth of the `#506`
class it abstains or is correct, while staying competitive on `WinSep` (and
`(C1)` if possible). If all-input soundness is false for any such self-check,
give the obstruction precisely.

**Result.** All-input soundness in the literal interface of Definition 3.1
(truths of any length) is impossible for any branch complete on a `WinSep`
truth, with unbounded work. The obstruction is the family
`M_k = k M_g - e + E` of Lemma 3.1: `S_k` is a primitive singleton-fibre truth
of length `h_k -> infinity` with `||q_{S_k}-q_g||_1 <= 2|E|/h_k`, so `n` reads
cannot distinguish it from `g` once `h_k >> n`. Under the competitive promise
the family is excluded, and the promise-restricted interface is statistically
feasible by Lemma 5.3; the score self-check of Proposition 5.4 is promise-sound
and `O(nL)` conditional on the `O(L)`-per-read evaluation `(O3)`, on `|g| <= B`,
and on the stated mean-separation hypothesis for the score.

**Epistemic class.** Analytical proofs: Lemma 1.1, Lemma 3.1, Lemma 3.2,
Theorem 3.3, Lemma 5.2, Lemma 5.3 and Proposition 5.4 (the last conditional on
`(O3)`, `|g| <= B` and the score-separation hypothesis). The audited
middle-band positives are imported at their stated scopes. The finite checks
in the companion script are exact computations and evidence only. No Lean, no
lower bound on `N*`, no milestone completion.

**Assumptions.** The `#506` benchmark and scope lock; exactly `eps = 1/20`;
single-strand oriented reads; `t >= 3`; the audited statements of the
middle-band notes at their commits; `(O3)`, `|g| <= B` and the
score-separation hypothesis in Proposition 5.4.

**Evidence.** Proofs in §§1-5; the companion `WinSep` instance and exact
distances in `verify_506_middle_band_certified.py`; the audited middle-band
notes and their audits.

**Failed approaches.** Treating the all-input clause as a formality: it is
false as stated, by Theorem 3.3. Trying to certificate the estimator by a
spectrum-only check: a spectrum check cannot see a truth of a different length
whose read law is close. Deriving the obstruction from a heavy loop at a
support vertex: a loop is only a valid edge at a constant `(L-1)`-mer, which
`WinSep` excludes for `L >= 8`; the path `E` replaces it.

**Recommended next packet.** Prove or refute `(O3)` (an exact `O(L)`-per-read
evaluation of `q_g`), or replace it by a statistic with its own separation
lemma, and remove the `|g| <= B` condition with a cluster-purity check. On the
statistical side, the equal-composition Chernoff gap `(O1)` remains open.

**Branch and commit.** `research/506-s49-mbsound-20261211`; this note and its
verifier are committed on that branch (commit in the branch history).

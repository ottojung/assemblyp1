# Same-length separation at 5% noise for k* >= 3: a support bound on the first non-vanishing marginal (#506)

Status: **research note, proved analytical result with finite checks,
independently audited** in `nstar6-audit-506.md` (no FAIL: the support lemma,
with its one-slice repair, the collapse, the mass bound and the theorem all
pass; `k* >= 2` suffices for `m >= 2`; the comparison with the `k* = L` family
is reversed in the text: its upper bound is larger, not smaller, than the
proved bound, which does not change the conclusion), session 49,
branch `research/506-s49-nstar6-20261211`. It answers the same-length
`k* >= 3` question left open by the fourth N* separation note
([nstar4-uniform-separation-506.md](nstar4-uniform-separation-506.md)) and its
audit ([nstar4-audit-506.md](nstar4-audit-506.md)), which found the convexity
bridge in the proof of Theorem A invalid. No Lean formalization, no manuscript
claim, and no claim that milestone 2 is complete. The result is proved below
for every finite alphabet; the #506 benchmark is the DNA alphabet.

Built on the accepted and branch notes
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
[nstar2-separation-506.md](nstar2-separation-506.md),
[nstar3-uniform-separation-506.md](nstar3-uniform-separation-506.md) and their
audits [nstar3-audit-506.md](nstar3-audit-506.md),
[nstar4-audit-506.md](nstar4-audit-506.md). Claims from notes that are not on
this branch are cited by file name and are re-derived where used.

## 1. Question and result

At exactly `eps = 1/20` symmetric substitution noise, let `S, T` be primitive
circular singleton-fibre truths of the **same** length `h`, with
`L <= h <= B`, and let `k*` be the first window order at which their
contiguous window laws differ. The packet asks whether, for `k* >= 3`,

    KL(q_S || q_T) >= c L / B^4     (or the stronger  c / h^2)

for an absolute constant `c > 0`, uniformly in `L >= 2`.

**Answer: yes, in the stronger `1/h^2` form.** With
`m = min { |J| : D_J != 0 }` the first order at which *any* coordinate
marginal of `D = p_S - p_T` is non-zero,

    KL(q_S || q_T) >= (1/2) (4 lambda^2)^m / h^2,

where `lambda = 14/15`. Since `k* >= 3` forces the one-letter compositions to
agree, `m >= 2`, and `4 lambda^2 = 784/225 > 1`, hence

    KL(q_S || q_T) >= 8 lambda^4 / h^2 = (307328/50625) / h^2
                    >= 8 lambda^4 L / B^4 = (307328/50625) L / B^4.

So `c = 8 lambda^4 = 307328/50625 = 6.070677...` works. No convexity step is
used; the lossy bridge of the nstar4 Theorem A proof is replaced by an exact
marginal collapse plus a support lower bound.

| Claim | Status |
| --- | --- |
| Support lemma: a non-zero signed measure on `Sigma^m` whose marginals of order `< m` vanish has support at least `2^m` | **PROVED** (Lemma 1, all finite alphabets) |
| Collapse: `K^{tensor m} D_J = lambda^m D_J` for `|J| = m` | **PROVED** (Lemma 2) |
| `||D_J||_1 >= 2^m / h` | **PROVED** (Lemma 3) |
| `KL >= (1/2)(4 lambda^2)^m/h^2`, and `>= 8 lambda^4/h^2` when `m >= 2` | **PROVED** (Theorem) |
| `KL >= 8 lambda^4 L/B^4` for same-length #506 pairs with `k* >= 3` | **PROVED** (Corollary) |
| Cross-length pairs | out of scope (parallel packet); not decided here |
| Exact asymptotic or optimal constant | not addressed |

## 2. Setting and notation

The 5% channel is `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`, with
`lambda = 14/15`:

    K = lambda I + (1-lambda) Pi,   Pi = (1/4) 1 1^T.

`Sigma` is a finite alphabet (`|Sigma| = 4` in #506), and `K` acts on the
`m`-fold tensor power `(R^Sigma)^{tensor m}`. For a circular word `S` of
length `h` and `L <= h`, `p_S(w) = (1/h) #{x : W_x(S) = w}` is its length-`L`
window law and `q_S = K^{tensor L} p_S` its read law. For a signed measure
`D` on `Sigma^L` and `J subseteq {1,...,L}`, `D_J` is the marginal on the
coordinates `J`:

    D_J(v) = sum { D(u) : u|_J = v }.

We use `m = min { |J| : J nonempty, D_J != 0 }`; `m` is well defined when
`D != 0`. All marginals of order `< m` of `D` vanish by definition, and the
total mass `D_empty` is zero because `p_S` and `p_T` are probability laws.

## 3. Two lemmas

**Lemma 1 (support of a higher-order signed measure).** Let `f` be a non-zero
real function on `Sigma^m` with all marginals of order `< m` equal to zero
(the empty marginal is the total mass). Then `|supp f| >= 2^m`.

*Proof.* Identify `Sigma` with a finite abelian group `G` and use the Fourier
basis of characters `chi_S(x) = prod_{i in S} chi_i(x_i)`, where `chi_i` is a
non-trivial character of `G` and `S` is the set of coordinates where the
character is non-trivial. A marginal of order `k` has Fourier coefficients
only at multi-indices `S` with `|S| <= k`, so the hypothesis says that all
Fourier coefficients of `f` with `|S| < m` vanish; say `f` has *degree*
at least `m`.

We prove `|supp f| >= 2^m` by induction on `m` (for `m = 0` it is
`|supp f| >= 1`). Slice on the last coordinate:
`f = sum_{a in G} delta_a tensor f_a` with `f_a` on `G^{m-1}`. Comparing
Fourier coefficients at a multi-index `S subseteq {1,...,m-1}` and a
character `psi` on the last coordinate gives

    hat f(S union {m}, chi_S tensor psi) = (1/|G|) sum_a psi(a) hat f_a(S, chi_S).

For `|S| < m-1` this vanishes for every `psi` (including the trivial one), so
every `f_a` has degree at least `m-1`. For `|S| = m-1` the coefficients with
trivial `psi` vanish (they are coefficients of `f` of order `m-1 < m`).

* If at least two slices `f_a` are non-zero, each has support at least
  `2^{m-1}` by induction, so `|supp f| >= 2^m`.
* If exactly one slice `f_{a_0}` is non-zero, the trivial-`psi` equations at
  `|S| = m-1` say that the sum over `a` of the degree-`(m-1)` coefficients of
  `f_a` vanishes; with only one non-zero slice, all degree-`(m-1)`
  coefficients of `f_{a_0}` vanish. Together with degree at least `m-1` in the
  `m-1` remaining coordinates, every Fourier coefficient of `f_{a_0}` vanishes,
  so `f_{a_0} = 0`, a contradiction. Hence this case cannot occur for a
  non-zero `f`.
* If all slices vanish then `f = 0`, excluded. `[]`

**Lemma 2 (marginal collapse).** Let `D` be a signed measure on `Sigma^L`
with total mass zero, `m >= 1`, and `J subseteq {1,...,L}` with `|J| = m`.
If every marginal of `D` of order `< m` vanishes, then

    K^{tensor m} D_J = lambda^m D_J.

*Proof.* Expand `K^{tensor m} = sum_{T subseteq J} lambda^{m-|T|}
(1-lambda)^{|T|} Pi_T`, where `Pi_T` averages over the coordinates `T`.
`Pi_T D_J` is supported on the marginal of `D_J` over `J \ T`, which is a
marginal of `D` of order `m - |T|`. If `T != J` this order is `< m`, so the
term vanishes; for `T = J`, `Pi_J D_J` is the total mass of `D_J` (zero)
times the uniform law. `[]`

**Lemma 3 (mass of the marginal).** Let `S, T` be circular words of the same
length `h`, `D = p_S - p_T`, and `J` with `|J| = m` and `D_J != 0`. Then

    ||D_J||_1 >= 2^m / h.

*Proof.* The entries of `D_J` are integer multiples of `1/h`. By Lemma 1,
`|supp D_J| >= 2^m`; each non-zero entry has absolute value at least `1/h`.
`[]`

## 4. Main theorem

**Theorem.** Let `S, T` be circular words of the same length `h`, `L <= h`,
with different length-`L` window laws, and let `m` be as above. Then

    KL(q_S || q_T) >= (1/2) (4 lambda^2)^m / h^2.

In particular, if the one-letter compositions agree (equivalently
`P_S^{(1)} = P_T^{(1)}`, which holds when `k* >= 2`), then `m >= 2` and

    KL(q_S || q_T) >= 8 lambda^4 / h^2
                    = (307328/50625) / h^2 = 6.070677... / h^2.

*Proof.* Choose `J` of size `m` with `D_J != 0`. By data processing for the
marginal on `J`,

    KL(q_S || q_T) >= KL((q_S)_J || (q_T)_J).

Now `(q_S)_J - (q_T)_J = K^{tensor m} D_J = lambda^m D_J` by Lemma 2, and
Pinsker's inequality gives

    KL((q_S)_J || (q_T)_J) >= (1/2) ||lambda^m D_J||_1^2
                           >= (1/2) lambda^{2m} (2^m/h)^2
                           = (1/2) (4 lambda^2)^m / h^2,

using Lemma 3. For `m >= 2`, `(4 lambda^2)^m >= (4 lambda^2)^2 = 16 lambda^4`,
so the second display follows. `[]`

**Corollary (the #506 target).** For two #506-class truths of the same
length `h`, `L <= h <= B`, with different read laws and `k* >= 3`,

    KL(q_S || q_T) >= 8 lambda^4 / h^2 >= 8 lambda^4 L / B^4,

because `h <= B` and `L <= B <= B^2` give `1/h^2 >= 1/B^2 >= L/B^4`.
Thus the same-length `k* >= 3` question is answered affirmatively with the
absolute constant `c = 307328/50625`, uniformly in `L >= 2`.

## 5. Relation to the previous same-length bounds

* The nstar4 note claimed `lambda^2/h^2` for all same-length pairs; the audit
  accepted the argument only for `k* <= 2`. This note proves
  `8 lambda^4/h^2` (about `6.07/h^2`) for all pairs with equal composition,
  which is stronger than the claimed `lambda^2/h^2` (about `0.87/h^2`) and
  covers every `k*`.
* For `k* = 2` the audit's repaired bound is `8 lambda^4/h^2`, matching the
  `m = 2` case here.
* For `k* = L` the nstar4 family (Proposition C) has `m = 3`; the bound here
  is `32 lambda^6/h^2`, while its proved upper bound is `(28/15) log 57 / L`.
  The upper bound is smaller, so the family is far from tight for this
  method; it remains a non-counterexample.
* The new ingredient is Lemma 1: a difference of window laws whose first
  non-zero marginal has order `m` must have support at least `2^m`, and
  therefore `m` cannot grow without the word length growing. This is why the
  `lambda^{2m}` loss is harmless for the `L/B^4` target and even for the
  absolute `1/h^2` target.

## 6. What is not proved

* **Cross-length pairs** are outside this packet and are not addressed here.
* No claim is made about the optimal constant, the exact asymptotic of the
  divergence, or a matching upper bound.
* No Lean formalization and no milestone-2 completion claim.

## 7. Evidence

Run `python3 docs/research/verify_506_nstar6_same_length_support.py`
(standard library only). It checks exactly:

* the channel identity `K = lambda I + (1-lambda) Pi` and the constants
  `lambda^2 = 196/225`, `4 lambda^2 = 784/225`, `8 lambda^4 = 307328/50625`;
* Lemma 1 exhaustively over the binary alphabet for `m <= L <= 4` (all
  coefficient vectors of the Fourier basis of degree `>= m`, minimum support
  exactly `2^m`), and the absence of a support `<= 3` function of degree
  `>= 2` over the four-letter alphabet at `L = 2`;
* Lemma 2 exactly with `Fraction` arithmetic on:
  the nstar3 pair `0000101`/`0001001` at `L = 3` (`m = 2`), the nstar4 family
  at `L = 5` (`m = 3`), and the binary pair `000100111011`/`000110111001` at
  `L = 5` (`m = 4`, so `m` is not bounded by 3);
* Lemma 3 (`||D_J||_1 >= 2^m/h`) and the numerical inequality
  `KL >= (1/2)(4 lambda^2)^m/h^2` on a small same-length census
  (`h <= 8`, `L <= 4`, all binary rotation classes, float logarithms for the
  KL values).

These are finite checks of the lemmas and of the constants; the all-parameter
statement rests on the proofs of Secs. 3-4.

## 8. Failed approaches and limitations

* **The mixture/convexity bridge.** The nstar4 proof bounded the KL of a
  mixture below by the average of component bounds; the audit's swap
  counterexample shows the direction is wrong. This note never forms that
  mixture: it works on one exact marginal.
* **The `k*`-marginal identity.** `K^{tensor k*}D = lambda^{k*}D` is false for
  `k* >= 3` (nstar3 counterexample). Lemma 2 avoids it by using `m`, the first
  non-zero marginal of any coordinate set, instead of `k*`.
* **A direct `l1` bound at full length.** `||K^{tensor L}D||_1` can lose
  `lambda^L`; the support lemma replaces this by the fact that `D_J` itself
  has `2^m` non-zero entries, which compensates the noise factor.
* **Bounding `m` by a constant.** `m = 4` occurs (the pair in Sec. 7), so no
  argument is made that `m <= 3`; the theorem does not need such a bound.

## Ledger

* **Question.** For same-length #506 truths with `k* >= 3`, is
  `KL(q_S||q_T) >= c L/B^4` (or `c/h^2`) with an absolute `c > 0`, uniformly
  in `L >= 2`?
* **Result.** Yes: `KL >= (1/2)(4 lambda^2)^m/h^2`, and hence
  `KL >= 8 lambda^4/h^2 >= 8 lambda^4 L/B^4` with
  `8 lambda^4 = 307328/50625`, where `m` is the first non-zero marginal order
  of `D = p_S - p_T`. The proof is valid for every finite alphabet and every
  pair of circular words of the same length with different window laws.
* **Epistemic class.** Proved analytical theorem (Lemmas 1-3 and the
  Theorem), with exact finite checks of the lemmas on small instances. No
  Lean, no manuscript claim.
* **Assumptions.** `eps = 1/20` symmetric substitution; circular truths of
  common length `h`; `L <= h <= B`; DNA alphabet in #506 (the theorem is
  alphabet-general); `k* >= 3` only to ensure equal compositions (`m >= 2`).
* **Evidence.** `verify_506_nstar6_same_length_support.py`; the exhaustive
  binary support check; the exact collapse and mass checks on three pairs.
* **Failed approaches.** The mixture convexity bridge; the `k*`-marginal
  tensor identity; a full-length `l1` bound; bounding `m` by 3.
* **Recommended next packet.** Reconcile with the cross-length packet (the
  same marginal argument applies with `h h'` in place of `h`), and seek the
  optimal constant / a matching upper bound for same-length pairs.
* **Branch and commit.** `research/506-s49-nstar6-20261211`, commit recorded
  in the branch history.

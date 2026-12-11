# Pair spectra, phase ambiguity and the limits of second-order decoding at the full-read boundary (#506)

Status: **research note, independently audited** in
`session49-decoder-pinning-audit-506.md` (Fourier pair characterisation,
Galois phases, `L = 6` collision and two-defect rigidity pass; the odd-order
root bound and its length-blind extension fail as printed, see the audit's
section 6), session 49, 2026-12-11, branch
`research/506-s49-bldecode-20261211`, prepared by SubQ Savant 1.4 Free
(managed agent identity, Subquadratic). No Lean, no merge, no manuscript or
slide change. It is a milestone-2 exploration result at `h = L`: it does
**not** solve milestone 2 and does **not** give a decoder for every primitive
truth.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08, exactly 5% symmetric substitution).

Accepted notes used: [sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md)
(two-defect family, per-read likelihood expansion),
[sparse-dense-audit-506.md](sparse-dense-audit-506.md) (sparse lag statistics),
[bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md) and
[partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md)
(bounded-ambiguity full-length decoding), and the session-49 full-read ledger
`full-read-degeneracy-sharp-rate-506.md` (branch
`research/506-s49-fulllength-20261211`, commit `0099a40`; not on `main`, not
independently audited, re-checked where relied on). The packed aggregation
note `packed-aggregation-obstruction-506.md` (branch
`research/506-packed-aggregation-obstruction-20261211`, commit `f1fbbb8`) is
cited only for its obstruction of the known `O(L)`-per-read aggregation
schemes.

Companion bounded verifier:
[`verify_506_pair_spectrum.py`](verify_506_pair_spectrum.py) (standard library
only, exact integer arithmetic in `Z[x]/(x^L-1)` reduced modulo the
cyclotomic polynomial). Recorded output is in §8.

## 0. Summary

At the full-read boundary `h = L` every read is a noisy copy of the whole
circle at an unknown rotation. This note isolates exactly what the exact
**labelled pair counts** know about such a truth, and what they cannot know.

1. **Pair data is a rank-one Fourier family (§2).** The exact counts
   `Q_delta(a,b)` at all lags are equivalent, by a discrete Fourier
   transform, to the matrices `F(k)F(k)^*`, where
   `F(k) = sum_x e_{S_x} w^{kx}` is the one-hot Fourier vector. Consequently
   two words share pair data exactly when their Fourier vectors differ by one
   unit phase per frequency, `F'(k) = eps_k F(k)`.
2. **Galois equivariance (§2.3).** The phase function is equivariant under
   the Galois action `zeta_L -> zeta_L^g`: `eps_{gk} = sigma_g(eps_k)` for
   every unit `g`. Hence `eps` is determined on an entire frequency-order
   class by one value, and the pair-ambiguity class is a torsor over these
   equivariant phase functions.
3. **Support structure (§3).** The support `Z = {k : F(k) != 0}` is
   Galois invariant, contains `0`, and generates `Z_L` when `S` is primitive.
   The Hamming profile `H_delta = Hamming(S, rot_delta S)` is itself pair
   data: `H_delta = L - sum_a Q_delta(a,a)`.
4. **Bispectrum phase relations (§4).** With full support the bispectrum
   determines the phases up to rotation (standard induction). With missing
   frequencies it need not: for `A^3 C^3` at `L = 6` an explicit
   non-rotation phase family preserves every bispectrum product, so a
   bispectrum-only decoder is not general even at `h = L`. A diagnostic
   "phase graph" is computed in the verifier but is **not** claimed to
   imply determination.
5. **Pair-rigid and triple-separated truths decode at the sharp rate (§5).**
   Every two-defect truth has a singleton pair class (proved directly,
   re-deriving the session-49 corollary), so exact pair statistics solve it
   at `n = O(L(t + log L))` reads. Conditionally: if the pair class has
   `M` elements, can be enumerated in time `T_A`, and its elements are
   pairwise separated by triple moments, then inverse-channel triple
   statistics decode at `n = O(L(t + log N_tests))` reads in
   `O(nL log L + T_A + N_tests * nL)` word operations. The `L = 6` collision
   pair is triple-separated (offsets `1,3`).
6. **The ambiguity is real (§6).** At `L = 6` the binary words
   `(0,0,1,1,0,1)` and `(0,0,1,0,1,1)` share all pair counts, are not
   rotations, and are both primitive. Their phase ratio is an explicit
   root of unity. So no estimator that looks only at second-order data can
   be correct for all primitive truths.

The exact remaining obstruction for a full decoder is stated in §6: it is
the inversion of the pair map (a coloured turnpike/phase-retrieval problem)
together with a bound on the pair-class size. The word-RAM cost proved here
is `O(nL log L)` for the pair-statistics step, inherited from the per-read
FFT; no `O(nL)` algorithm and no lower bound are proved.

## 1. Setting and notation

Exactly `epsilon = 1/20` symmetric substitution:
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`, inverse
`M(a,a) = 59/56`, `M(a,b) = -1/56`. The truth is a primitive circular DNA
word `S` of length `h = L >= 2`. Reads are `n` oriented iid uniform-start
length-`L` windows, so at `h = L` a read is `Y_x = noisy S_{x+r}` with
`r` uniform in `Z_L` and independent per-coordinate noise. The estimator
receives `L`, the confidence parameter and the reads, never `h` or `B`.

For `w = e^{2 pi i / L}` and `e_a` the standard basis of `C^4`:

    F(k) = sum_{x=0}^{L-1} e_{S_x} w^{kx}  in  C^4,
    Q_delta(a,b) = #{x in Z_L : S_x = a, S_{x+delta} = b}  in  N,
    H_delta = #{x in Z_L : S_x != S_{x+delta}}.

Note `F(0) = (n_A,n_C,n_G,n_T)` is the letter-count vector and
`Q_0(a,b) = n_a 1[a=b]`.

The own-length singleton-fibre promise is automatic at `h = L`: the
own-length `L`-spectrum is the multiset of rotations, and a word with the
same multiset is a rotation of `S`. This is Remark 1.1 of the session-49
ledger, re-checked for ternary words `L <= 6` in the companion verifier.
Hence the `h = L` benchmark class is exactly the primitive circular words.

The accepted sharp scale at this boundary is `N* = Theta(L(t + log L))`
(session-49 ledger §1, citing the archived full-length lower-bound context).
It is cited, not re-proved here.

## 2. Pair data is the Fourier rank-one family

### 2.1 The exact equivalence

**Proposition 2.1.** For every word `S`, every `k` and all letters `a,b`,

    sum_{delta in Z_L} Q_delta(a,b) w^{k delta}
      = conj(F_a(k)) F_b(k) =: M_k(a,b).

Conversely

    Q_delta(a,b) = (1/L) sum_k M_k(a,b) w^{-k delta}.

*Proof.* Expand the left side:

    sum_delta Q_delta(a,b) w^{k delta}
      = sum_delta sum_x 1[S_x=a] 1[S_{x+delta}=b] w^{k delta}
      = sum_x 1[S_x=a] w^{-kx} sum_y 1[S_y=b] w^{ky}
      = conj(F_a(k)) F_b(k).

The inverse is the inverse DFT on `Z_L`, and the identity is also an exact
identity in the group algebra `Q[x]/(x^L-1)`. QED

The verifier checks both displays exactly (in `Z[x]/(x^L-1)`, reduced modulo
the cyclotomic polynomial for the inverse) for all 4-letter words `L = 2..5`
and sampled words `L = 6..8`.

### 2.2 The pair-ambiguity class is a phase family

For a fixed `k`, `M_k = F(k)F(k)^*` is a rank-one positive semidefinite
matrix with entries in `Z[w]`. For two vectors `u,v in C^4`,
`uu^* = vv^*` iff `v = eps u` for some unit complex `eps`. Therefore:

**Corollary 2.2.** Two words `S,S'` have `Q = Q'` if and only if there are
phases `eps_k in S^1` (`eps_0 = 1`, `eps_{-k} = conj(eps_k)` for real words,
arbitrary when `F(k) = 0`) with

    F'(k) = eps_k F(k)   for every k in Z_L.

In particular pair data fixes the support `Z`, the magnitudes `|F(k)|`, and
the relative phases of the four components of each `F(k)`; the sole freedom
is one global phase per frequency.

The pair class of `S` is the set of rotation classes `[S']` satisfying
Corollary 2.2. It always contains the rotation class of `S` (take
`eps_k = w^{kr}`), and may be strictly larger (§6).

### 2.3 Galois equivariance

Let `sigma_g` be the automorphism `zeta_L -> zeta_L^g` of `Q(zeta_L)` for
`g in U_L = (Z/L)^*`. Since `F(k)` has entries in `Z[zeta_L]` and
`sigma_g(w^{kx}) = w^{gkx}`, we have `sigma_g(F(k)) = F(gk)`.

**Proposition 2.3.** Let `S'` be pair-equivalent to `S` with phases
`eps_k`. For every unit `g` and every `k` with `F(gk) != 0`,

    eps_{gk} = sigma_g(eps_k).

*Proof.* `eps_{gk} F(gk) = F'(gk) = sigma_g(F'(k)) = sigma_g(eps_k) sigma_g(F(k)) = sigma_g(eps_k) F(gk)`. Divide by the nonzero vector `F(gk)`. QED

Consequences. The support is a union of frequency-order classes
`A_d = {k : order(k) = d}`. For `k` of order `d`, `F(k) in Q(zeta_d)^4`, so
`eps_k in Q(zeta_d)`; by Proposition 2.3 it is determined on all of `A_d` by
its value at the generator `L/d`, and the units act through `U_d`. If in
addition `eps_k` is a root of unity, then it lies in the roots of unity of
`Q(zeta_d)`, so `A_d` carries at most `d` possibilities; the pair class would
then have size at most `prod_{d present} d <= L^{d(L)}` where `d(L)` is the
number of divisors of `L`. Integrality of the ratio
`F'(k)/F(k)` (hence the root-of-unity conclusion by Kronecker) is **not**
proved here; it is the one missing step for a size bound. The verifier
confirms Proposition 2.3 numerically on the `L = 6` collision.

## 3. Support, zeros and the Hamming profile

**Proposition 3.1.** (i) `Z` is Galois invariant. (ii) `0 in Z`.
(iii) If `S` is primitive then `Z` generates `Z_L`.

*Proof.* (i) is `sigma_g(F(k)) = F(gk)`. (ii) `F(0)` is the positive count
vector. (iii) If `Z` were contained in a proper subgroup `m Z_L`, `m > 1`,
then `F(k) = 0` unless `m | k`, and the inverse DFT would be invariant under
translation by `L/m`, so `S` would have period `L/m < L`. QED

The zero set is characterized exactly by the cyclotomic criterion of the
session-49 ledger (Proposition 3.1 there): with `q = L/gcd(k,L)` and class
count vectors `c_r in N^4`, `F(k) = 0` iff `Phi_q` divides
`P(x) = sum_r c_r x^r` componentwise. It is re-derived there and not
repeated here.

**Proposition 3.2 (Hamming profile).** `H_delta = L - sum_a Q_delta(a,a)`.
Hence the full Hamming profile of `S` against its rotations is pair data.
Also `H_delta = H_{L-delta}`, `H_0 = 0`, and `H_delta <= L`.

*Proof.* `sum_a Q_delta(a,a)` counts the positions `x` with
`S_x = S_{x+delta}`, i.e. `L - H_delta`. QED

The verifier checks this for all ternary words `L <= 6`.

Note that the near-period set `{delta : H_delta small}` is thus visible from
pair data. It is the structural handle used by the two-defect readout and by
the bounded-ambiguity notes; it is also why the Hamming-separated case is
easy.

## 4. Bispectrum phase relations: when they do and do not determine the phases

Fix `S`, write `Z` for its support, and let `phi_k` be the vector phase of
`F(k)` (defined up to the intra-vector phase, which pair data fixes). For
`a,b,a+b in Z` the bispectrum product
`F(a)F(b)conj(F(a+b))` gives the known phase relation

    phi_a + phi_b - phi_{a+b} = known.

Call a relation **trivial** if its coefficient functional vanishes
identically (`a = 0` or `b = 0`, or `a+b = 0`, the real-symmetry identity
`phi_{-a} = -phi_a`). The verifier computes a diagnostic graph whose
vertices are `Z \ {0}` and whose edges join the three indices of each
non-trivial relation (with `k ~ -k` identified); this graph is used below
only as a diagnostic, **not** as a claimed sufficient condition.

**Proposition 4.1 (full support).** If `Z = Z_L`, the bispectrum relations
determine all phases up to the rotation gauge `phi_k -> phi_k + theta k`.

*Proof.* Induction on `k`: `phi_k = k phi_1 + sum_{j=2}^k (phi_j + phi_1 - phi_{j+1} + ...)`; directly, the relation with `(j,1)` gives
`phi_{j+1} = phi_j + phi_1 - (known_j)`, so all `phi_k` are affine functions
of the single unknown `phi_1` with slope `k`. Changing `phi_1` by `theta`
changes `phi_k` by `theta k`, the rotation gauge. QED

**Proposition 4.2 (missing frequencies can defeat the bispectrum).**
Let `S = A^3 C^3` at `L = 6`. Then `F(2) = F(4) = 0` and
`Z = {0,1,3,5}`. The phase family `eps_1 = e^{i theta}`, `eps_5 = e^{-i theta}`,
`eps_3 = 1`, `eps_0 = 1` preserves every non-vanishing bispectrum product
`F(a)F(b)conj(F(a+b))`, for every `theta`. Hence the bispectrum does not
determine the phases of `S` up to rotation, although `S` is primitive and
pair-rigid (§5.1, verifier).

*Proof.* Non-vanishing triple products need `a,b,a+b in Z`. Checking the
finite list: the only non-trivial relations are
`phi_1 + phi_5 = phi_0` (i.e. `eps_1 eps_5 = 1`, true) and `2 phi_3 = phi_0`
(`eps_3^2 = 1`, true); all other triples either are trivial or land outside
`Z`, where the product is `0`. The verifier checks
`eps_a eps_b conj(eps_{a+b}) = 1` on all such triples numerically. QED

**Examples and census (finite diagnostics only).**
- Two-defect `S_d = A^{L-2} C^2`, `L` even, `d` odd, `d < L/2`: the diagnostic
  graph is connected for `L = 6..12` (verifier). No determination claim is
  drawn from this; pair-rigidity is proved directly in §5.1.
- `A^3 C^3`: diagnostic graph has two components (`{1,5}` and `{3}`),
  consistent with Proposition 4.2.
- Census (verifier): among primitive ternary words the diagnostic graph is
  disconnected for 0/240 at `L = 5`, 18/696 at `L = 6`, 0/2184 at `L = 7`.
  Connectivity of this graph is **not** proved to imply phase determination
  in general (the relations are ternary, and merging the three indices
  pairwise loses the additive structure); the two proved statements above
  are full-support determination and the explicit `A^3 C^3` insufficiency.

## 5. Pair-rigid truths and sharp-rate decoding

Call `S` **pair-rigid** if its pair class is exactly its rotation class.

### 5.1 The two-defect family is pair-rigid

**Proposition 5.1.** For `L >= 5`, `d in {1,...,floor((L-1)/2)}`, the
two-defect word `S_d = A^{L-2} C^2` (with `C` at `0` and `d`) has a singleton
pair class. Hence exact pair statistics decode it at the sharp rate.

*Proof.* Pair data gives the letter counts `(L-2,2,0,0)` and
`Q_delta(C,C) = 1` exactly for `delta in {d, L-d}` and `0` otherwise
(`delta != 0`), because the two `C` positions are `0` and `d`. So the pair
data determines `{d, L-d}`. But `S_{L-d}` is the rotation of `S_d` by
`-d` (`C` at `-d` and `0`), so `{d,L-d}` is one rotation class. QED

The exact pair counts are obtainable from `n = O(L(t + log L))` reads in
`O(nL log L)` word operations with error `2^-t` (session-49 ledger Theorem
4.1, which is uniform in `h >= L`). The `h = L` branch can first test the
deterministic length condition: a read window has `L` adjacent pairs iff
`h = L` and `L-1` otherwise (session-49 ledger Corollary 4.2). Thus the
two-defect subfamily has a length-blind sharp-rate decoder. This re-derives
Corollary 4.3 of that ledger by a shorter route.

### 5.2 A conditional triple-moment theorem

For distinct offsets `0,t2,t3 in Z_L` and a pattern `c in Sigma^3`, let

    D3(t2,t3,c) = #{x in Z_L : S_x=c_0, S_{x+t2}=c_1, S_{x+t3}=c_2}

be the clean triple count, and on one read `Y` let

    T(Y) = (1/L) sum_x M(c_0,Y_x) M(c_1,Y_{x+t2}) M(c_2,Y_{x+t3}),

with `M = K^{-1}` (`M(a,a)=59/56`, `M(a,b)=-1/56`). Conditional on the
rotation, the three coordinates are distinct and the noise is independent,
so `E[T(Y) | rotation] = D3/L`, independently of the rotation.

**Theorem 5.2 (conditional sharp-rate decoding via triple moments).**
Let `S` be primitive, `A` its pair class, `M = |A|`. Assume:
(i) `A` can be enumerated from the exact pair counts in `T_A` word
operations;
(ii) the elements of `A` are pairwise separated by triple moments: for each
pair of distinct elements some `(t2,t3,c)` with distinct offsets has
different `D3` values (hence expectations differing by at least `1/L`).
Let `N_tests` be the number of triples used (one per pair suffices under
(ii), so `N_tests <= M choose 2` if separators are supplied with the
enumeration). Then for `n >= C L (t + log2(2 N_tests))` with
`C` an absolute constant (explicit from the proof below),
`C = 4 (2 C0 + 2 alpha^3/3)` with `alpha = 59/56`, `C0 = 18 alpha^6`,
the following decoder errs with probability at most `2^-t`:
compute exact pair counts at the sharp rate (§5.1 references), enumerate
`A`, estimate each test count by `L` times the average of `T(Y)` over the
`n` reads rounded to the nearest integer, and output the unique element of
`A` matching all `N_tests` rounded counts. Its word-RAM cost is
`O(nL log L + T_A + N_tests * nL)`.

*Proof.* Fix one test. `|T(Y)| <= alpha^3`. Two summands in `T` are
independent unless their coordinate sets intersect; for fixed `x` this
happens for at most `3*3 = 9` values of `x'-x`. Hence, crudely,
`Var(T(Y)) <= (1/L^2) * L * 9 * 2 alpha^6 = C0/L` with `C0 = 18 alpha^6`
(using `|Cov| <= 2 alpha^6`). Bernstein for the average of `n` iid copies
at deviation `1/(2L)` (half the gap between distinct integer counts
divided by `L`) gives failure probability at most
`2 exp(-n / (4L(2C0 + 2 alpha^3/3)))`. Taking
`n >= 4L(2C0 + 2 alpha^3/3)(t + log2(2 N_tests))` and union-bounding over the
`N_tests` tests makes all rounded counts exact with probability
`>= 1 - 2^-t`; on that event exactly the true element of `A` matches.
Per test and per read, `T(Y)` costs `O(L)` bounded-word operations
(products of three inverse-channel values, denominator `56^3`, words of
`O(log(nL))` bits), giving the stated cost. QED

**Remarks.** (a) With `M = 1` no tests are needed and Theorem 5.2 reduces
to Proposition 5.1. (b) If `M` and `N_tests` are bounded by constants, the
cost is `O(nL log L)` (dominated by the pair-statistics FFT) and the sample
cost is the sharp scale `O(L(t + log L))` once the pair step's
`t + log L` is included. (c) The `L = 6` collision pair of §6 is
triple-separated: offsets `(1,3)`, pattern `(0,0,0)` has counts `0` versus
`1` (verifier), so that pair is resolved at the sharp rate by a single
test. (d) **No bound on `M`, no polynomial enumeration (`T_A`), and no proof
that triple separation always holds are given**; see §2.3 and §7.

### 5.3 Census of pair classes (finite evidence)

For binary primitive words, grouping by pair signature and canonical
rotation class (verifier, exact counts):

| L | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| number of classes | 8 | 16 | 23 | 42 | 66 | 124 | 185 | 372 | 596 | 1134 | 1847 |
| maximum class size | 2 | 2 | 2 | 2 | 4 | 2 | 4 | 4 | 4 | 4 | 8 |

These are finite values only. They neither prove a bound nor exhibit the
worst case.

## 6. The ambiguity is real: exact witnesses

**Binary collision at `L = 6`.** `S = (0,0,1,1,0,1)` and
`S' = (0,0,1,0,1,1)` have identical labelled pair counts at every lag (all
16 letter pairs), are not rotations of each other, and are both primitive.
Their Hamming profile is `(0,4,4,2,4,4)`: both are at Hamming distance 2
from a rotation of themselves (near-period 3). The phase ratio
`eps_k = F'_1(k)/F_1(k)` is

    eps_1 = e^{i pi/3}, eps_2 = e^{-i pi/3}, eps_3 = -1,
    eps_4 = e^{i pi/3}, eps_5 = e^{-i pi/3},

all sixth roots of unity, and it satisfies
`eps_{gk} = sigma_g(eps_k)` (verifier). Since both are primitive truths at
`h = L`, **any decoder using only pair statistics fails on this pair**, and
the phase graph of a bispectrum-only decoder must be checked separately.

**Bispectrum insufficiency.** `A^3 C^3` at `L = 6` is primitive and
pair-rigid, but Proposition 4.2 exhibits a non-rotation phase family
preserving every bispectrum product. So even with exact pair data, the
bispectrum does not always reduce the phases to the rotation gauge.

**Parity-balanced structure.** For `L = 2d` and `d` odd, the two-defect word
has `F(d) = 0` at the order-2 frequency (its even and odd class count
vectors agree), and the deinterleaved even and odd halves are exchanged by
rotation by `d`. This is the structural reduction recorded in the
session-49 ledger §4.5; it is not a decoder.

## 7. What is missing for a general decoder

The pair map is now understood exactly, and the remaining task is the following
**coloured turnpike / phase-retrieval problem**:

> Given `M_k = F(k)F(k)^*` for all `k` (equivalently `Q_delta`), find all
> words `S'` with these pair data, up to rotation, in polynomial time.

The ambiguity is exactly the phase family of Corollary 2.2. Its size is not
bounded in this note (§2.3, §5.3). The backtracking turnpike algorithm solves
it correctly but not provably in polynomial time; the Hamming profile gives
the near-period set as a pruning device. The `L = 6` collision shows the
solution set can have more than one rotation class, and `A^3 C^3` shows that
bispectrum phase relations do not always finish the job.

For the word-RAM cost: the pair-statistics step is a cyclic convolution per
read, proved at `O(nL log L)` by the FFT route. An `O(nL)` algorithm would
need a linear-time per-read statistic that is information-equivalent to the
pair data (or a different sufficient statistic). The packed, sampled and
summed aggregation schemes of the packed-aggregation note do not achieve it
at the two-defect family, but no general lower bound is claimed. In
particular this note does **not** show that `O(nL)` is impossible.

## 8. Verifier

`python3 docs/research/verify_506_pair_spectrum.py` (standard library only,
exact integer arithmetic in `Z[x]/(x^L-1)`, reductions modulo the cyclotomic
polynomial). Recorded output 2026-12-11:

```
[ok] pair data equals F(k)F(k)^* and its inverse DFT, all 4-letter words L=2..5
[ok] pair data equals F(k)F(k)^*, sampled words L=6..8
[ok] Fourier support is Galois invariant (all 4-letter words L<=6)
[ok] primitive word => Fourier support generates Z_L (ternary words L<=6)
[ok] two-defect words with odd spacing have a connected phase graph (L=6..12)
[ok] A^3 C^3 at L=6 has a disconnected phase graph: components=2
[ok] phase-graph component census L=5: disconnected 0/240
[ok] phase-graph component census L=6: disconnected 18/696
[ok] phase-graph component census L=7: disconnected 0/2184
[ok] A^3 C^3: a non-rotation phase family preserves every bispectrum product
[ok] L=6 collision is separated by triple moments (e.g. offsets 1,3, pattern 000: counts 0 vs 1): separating triples=96
[ok] Hamming profile H_delta = L - sum_a Q_delta(a,a) (ternary L<=6)
[ok] L=6 collision: same pair data, not rotations: D=(0, 4, 4, 2, 4, 4)
[ok] collision census L=6..16: L=6: classes=8 max=2; L=7: classes=16 max=2; L=8: classes=23 max=2; L=9: classes=42 max=2; L=10: classes=66 max=4; L=11: classes=124 max=2; L=12: classes=185 max=4; L=13: classes=372 max=4; L=14: classes=596 max=4; L=15: classes=1134 max=4; L=16: classes=1847 max=8
[ok] Galois equivariance eps_{gk} = sigma_g(eps_k) on the L=6 collision: eps_1=0.5000+0.8660j; eps_2=0.5000-0.8660j; eps_3=-1.0000-0.0000j; eps_4=0.5000+0.8660j; eps_5=0.5000-0.8660j
[ok] every two-defect word has a singleton pair class (L=5..12)
[ok] A^3 C^3 is pair rigid
OK: all session-49 pair-spectrum checks passed
```

Finite checks only; they do not prove the all-`L` statements.

## 9. Limitations

- No decoder for every primitive truth is constructed. The pair map is
  characterized, not inverted in polynomial time.
- No bound on the pair-class size is proved. The root-of-unity/integrality
  step in §2.3 is missing.
- Theorem 5.2 is conditional on enumerating the pair class in time `T_A`
  and on triple separation of its elements. Neither polynomial enumeration
  nor universal triple separation is proved; pairs of distinct rotation
  classes sharing all triple moments are not excluded by anything here.
- The `h = L` length test is deterministic from the reads, but the selector
  for `h > L` is outside this note.
- No independent review of this note exists; it is my own analysis. No Lean,
  no uniform 5% theorem, no minimax claim, no `O(nL)` lower bound.

## 10. Ledger

- **Question.** At the full-read boundary `h = L`, what exactly does the
  exact labelled pair data know about a primitive truth, can it be turned
  into a sharp-rate decoder for every truth, and what is the word-RAM cost?
- **Result.** (i) Pair data is exactly the rank-one Fourier family
  `F(k)F(k)^*`; the pair ambiguity is one unit phase per frequency,
  Galois-equivariant. (ii) The support is Galois invariant, contains `0`,
  and generates `Z_L` for primitive truths; the Hamming profile is pair
  data. (iii) The bispectrum determines phases under full support, but not
  in general: `A^3 C^3` (`L = 6`) admits a non-rotation phase family
  preserving every bispectrum product. (iv) Every two-defect truth is
  pair-rigid and hence decodes at `n = O(L(t + log L))` in `O(nL log L)`;
  conditionally, a listable pair class whose elements are triple-separated
  decodes at `n = O(L(t + log N_tests))` in
  `O(nL log L + T_A + N_tests * nL)` (Theorem 5.2). (v) The `L = 6` binary
  collision proves pair data are strictly coarser than rotation, and is
  separated by one triple moment.
- **Epistemic class.** Analytical candidate note with finite exact
  verification; Propositions 2.1, 2.3, 3.1, 3.2, 4.1, 4.2, 5.1 and Theorem 5.2
  are proved by hand (Theorem 5.2 conditional as stated); the census and the
  collision are finite computations;
  the sharp-scale lower bound and the pair-statistics theorem are imported
  from the cited notes.
- **Assumptions.** Exactly 5% symmetric substitution; primitive circular
  truth; `h = L`; common read length `L`; `n` iid uniform-start oriented
  reads.
- **Evidence.** Companion verifier output in §8; exact checks for all
  4-letter words through `L = 5`, ternary words through `L = 6`, binary
  census through `L = 16`.
- **Failed approaches.** Bispectrum-only decoding fails at `A^3 C^3`
  (explicit non-rotation phase family preserving all bispectrum products).
  Pair-statistics-only decoding fails at the
  `L = 6` collision. Bounding the pair class by Galois equivariance alone
  needs the unproved integrality of the phase ratio.
- **Recommended next packet.** Prove the integrality/root-of-unity step (or
  find a non-root-of-unity counterexample), bound the pair-class size, and
  give a polynomial-time coloured-turnpike inversion using the Hamming
  profile as a pruning device; in parallel, decide whether a linear-time
  per-read statistic can be information-equivalent to the pair data at the
  two-defect family.
- **Branch and commit.** `research/506-s49-bldecode-20261211` (this note
  and `verify_506_pair_spectrum.py`; see branch history for the hash).

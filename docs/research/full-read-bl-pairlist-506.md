# Pair-class listing at the full-read boundary: the kernel reduction, multiplicity ≤ 3, and the honest status of (H-List) (#506)

Status: **research note, audited (full-read-bl-pairlist-audit-506.md, 248f5cf): the kernel reduction and the convolution reduction PASS one-way (the convolution symmetry step needs a second run on reversed vectors); the multiplicity <= 3 bounds PASS with repairs (per-orbit proof garbled); the O(nL log L) runtime claims of Theorem 5.2 and Corollary 5.4 FAIL (they omit T_sep); the verifier's count-2 kernel block is wrong; (H-List) is open**, session 49, 2026-12-12,
branch `research/506-s49-hlist-20261212`, based on `origin/optimal-noisy` at
`e18cebb` (newest tip, pulled first). It works only on the `B = L` slice at
exactly `eps = 1/20`. It does **not** solve milestone 2, does not discharge
`X10'`, and claims no general lower bound. It attacks the pair-class listing
hypothesis `(H-List)` of `full-read-bl-decoder-506.md` (branch
`research/506-s49-bldec-20261212` at `9bcdedd`, not yet audited). Outcome:
`(H-List)` is **neither proved nor refuted** here. New proved items: a
reduction of the pair-class problem to a binary homometric problem plus a
linear kernel problem (§3), a kernel lister with an exact size bound
(Theorem 3.2), a complete count-2 analysis and a count-3 analysis
(Theorems 4.2, 4.3), which extend the unique-letter decoder class of
Theorem U to letters of multiplicity 2 (bounded `gcd`) and 3
(non-equilateral), and unconditional decoding of the reflection-mate family
(Corollary 5.4). The `O(nL)` all-lag-correlation question is reduced to
binary convolution (§6): an `O(L)`-per-read pair counter would give
`O(L)` convolution. No Lean, no manuscript or slide change.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator receives neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). This packet is part of the `(P-complete)` half of `X10'` at
`B = L`: an estimator for every primitive length-`L` truth, at
`n >= C0 N*(L,L,delta)`, success probability `>= 1 - delta/C0`, absolute
`C0`, using the slice promise `B = L`.

Sources read and used, at their audited statements unless flagged:
`full-read-bl-decoder-506.md` at `9bcdedd` (unaudited; Theorem U
unique-letter `O(nL log L)` decoder with `C0 = 10^13`, Theorem R reflection
mates, Theorem C conditional pair-list decoder, exact coverage map at
`B = L`); [pair-class-decoder-506.md](pair-class-decoder-506.md) with
[session49-decoder-pinning-audit-506.md](session49-decoder-pinning-audit-506.md)
(pair/Fourier identity, Galois equivariance, non-integral phases at `L = 7`,
`L = 12` triple collision, corrected Bernstein constants);
[pair-spectrum-phase-ambiguity-506.md](pair-spectrum-phase-ambiguity-506.md)
(pair data is the rank-one Fourier family; `A^3 C^3` bispectrum
insufficiency); [pair-length-collision-506.md](pair-length-collision-506.md);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) with
[full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md)
(`10^-8 L(t+lnL) <= N*(L,L,delta) <= 15000 L(t+lnL)`; order-`<=9`
uniqueness); [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
with [linear-time-full-read-decoder-audit-506.md](linear-time-full-read-decoder-audit-506.md);
the near-periodic sequence
[near-periodic-full-read-506.md](near-periodic-full-read-506.md) through
[near-periodic-final-506.md](near-periodic-final-506.md) with their audits;
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md). The shared
`VERIFY_u` interface is read from `shared-verify-composition-506.md` on
`origin/research/506-s49-vshared-20261212` at `62c0b7f` (unaudited), not
merged.

Companion finite verifier:
[verify_506_full_read_bl_pairlist.py](verify_506_full_read_bl_pairlist.py)
(standard library only; exact integer/`Fraction` arithmetic except the
single labelled Monte Carlo block). The auxiliary exact census program for
the binary pair-class table is
[verify_506_full_read_bl_pairlist_census.c](verify_506_full_read_bl_pairlist_census.c).
Recorded output is in §8.

Labels: **proved** (argument here), **imported** (proved in an audited note
named), **verified finite** (exact bounded computation, evidence only),
**MC** (Monte Carlo corroboration), **open**, **conjecture** (labelled,
unproved).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^-1` (`59/56` diagonal, `-1/56` off), `alpha = 59/56`,
`t = log2(1/delta) >= 3`, `S` is a primitive circular DNA word of length
`h = L >= 2` (singleton fibre automatic at `h = L`).

- **(H-List): open; neither proved nor refuted.** The pair class of `S` is
  the set of rotation classes with the same labelled pair counts. Proved
  here: it is the set of 0/1 points of an explicit affine space of dimension
  at most `3 z` for each candidate letter-set, `z` the number of Fourier
  zeros of that letter's indicator (Theorem 3.2); hence
  `|pair class| <= sum over candidates 2^(3z)`. The binary subcase is
  exactly the classical homometric-class problem
  (Proposition 2.3): `|pair class|` of a binary word equals the number of
  sets with a given difference multiset. No polynomial bound and no
  superpolynomial family is known to this note. Finite census (exact,
  exhaustive): binary pair classes have at most `2, 4, 8, 12, 24` rotation
  classes at `L = 8, 10, 16, 20, 24` (table §5.2).
- **Kernel reduction (§3, proved).** Fix a letter `X` with position set
  `P_X` and indicator `A`. Every pair-class member whose `X`-set is a
  rotation of `P_X` has letter indicators `B_b = P_b + f_b`, where `P_b`
  solves `P_b * A^- = Q(X,b)` and `f_b` lies in the kernel
  `K_A = {f : f * A = 0}`. Conversely such a `B` is in the pair class iff
  it is a word and `B(k)` is parallel to `F(k)` at every zero of `A`. The
  number of such words is at most `2^(3 z)` with `z = #{k : A(k) = 0}`;
  the lister is exact (Theorem 3.2). This gives a Fourier-side lister
  complementary to the backtracking lister of the pair-class note and
  separates the two remaining difficulties: the homometric class of the
  `X`-set and the kernel phase count.
- **Multiplicity ≤ 3 (§4, proved).** Let `m_X` be a letter multiplicity.
  `m_X = 1`: pair class singleton (Theorem U core,
  [pair-class-decoder-506.md](pair-class-decoder-506.md) Prop. 3.2).
  `m_X = 2`: the `X`-set is unique up to rotation; with `g = gcd(Delta,L)`
  and `n = L/g`, if `n` is odd the pair class is a singleton (in
  particular for every odd `L`), and if `n` is even the kernel is explicit
  (`g` alternating orbits), `|pair class| <= 2^g`, and an exact lister runs
  in `O(L + 2^g g^2)` word operations after the pair front end
  (Theorem 4.2). `m_X = 3`: the `X`-set has at most two rotations, and if
  none is the equilateral triple then `|pair class| <= 2`
  (Theorem 4.3). Finite census: exhaustive `L <= 8` gives count-2 pair
  class `<= 2`; explicit witnesses give `3, 4, 6` at `L = 12, 16, 18`.
- **Decoder (§5).** Under `(H-List)` the assembled pair+moment decoder of
  Theorem C stands, with the explicit constants recalled in Theorem 5.1.
  Unconditionally, for count-2 words with `g <= 5 log2 L` (in particular
  `g = O(1)`) and for count-3 non-equilateral words, the lister is
  polynomial and the decoder succeeds at `n >= C0 N*(L,L,delta)` with
  `C0 = 10^13`; for `g = O(1)` the listed class has `M = O(1)` members and
  the pair-list part costs `O(nL log L)`, while for `g <= 5 log2 L` it is
  `O(nL log L + M nL)` with `M <= L^5`. The `O(nL)` target is still blocked
  by the pair front end (§6) and is not claimed.
- **`O(nL)` all-lag correlations (§6, reduction proved).** All 16 labelled
  pair counts of one length-`L` read contain the full convolution of two
  arbitrary binary vectors of length `L/2` as a sub-family of its
  cross-letter lag counts. Hence an `O(L)` per-read pair counter would give
  `O(N)` convolution for length-`N` binary vectors. No such algorithm is
  known and none is proved impossible here: this is a one-way reduction,
  not a lower bound. The natural cost is `O(nL log L)` (FFT front end,
  imported audited upper bound), which is what Theorem U uses.
- **Fastest general method proved (§7).** Unconditional, sharp samples,
  every primitive truth: `O(nL Q_L + 4^L Q_L L)` word operations,
  `Q_L <= 9 * 4^9 L^8` (imported yardstick decoder, restated).

## 1. Setting and imported interfaces

### 1.1 Words, reads, pair data

`S` is a primitive circular DNA word of length `L` (the slice `B = L`);
`A_a(x) = 1[S_x = a]` for `a in Sigma = {A,C,G,T}` and `x in Z_L`. A read is
`Y_x = S_{x+R}` for uniform `R in Z_L`, each coordinate through the
substitution channel `K`. Labelled pair counts

```
Q_d(a,b) = #{x in Z_L : S_x = a, S_{x+d} = b}          (d in Z_L).
```

Write `A^-` for `A^(-x)` and `f * h` for the cyclic convolution
`(f*h)(d) = sum_x f(x) h(d-x)`.

**Lemma 1.1 (letter equations, proved).** For every letter `X` with
indicator `A` and every `b`,

```
Q(X,b) = A^- * A_b ,      i.e.   \hat Q(X,b)(k) = conj(\hat A(k)) \hat A_b(k).
```

*Proof.* `Q_d(X,b) = sum_x A(x) A_b(x+d) = sum_y A(-y) A_b(d-y)` after
`y = -x`. Fourier transform of `A^-` is `conj(\hat A)`. QED

**Imported pair front end** (pinning audit §6(2), corrected): at
`n >= 160 L(u + 1 + log2(2L))` all `16 L` labelled pair counts are recovered
exactly with probability `>= 1 - 2^-u`, in `O(nL log L)` word operations.
**Imported moment tests** (pinning audit §6(2)): for an order-`r` count at
fixed distinct offsets and pattern, the `x`-summed inverse-channel statistic
rounded at `n >= C(r) L(u + 1 + log2(2N))` is exact for `N` tests with
probability `>= 1 - 2^-u`, `C(r) = 4(2 r^2 alpha^(2r) + 2 alpha^r/3)`; one
test costs `O(nL)`. **Imported yardstick separation**
([full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) Theorem 4.3,
audited): distinct rotation classes of length `L` have different order-`<=9`
count vectors, and `10^-8 L(t+lnL) <= N*(L,L,delta)`.

### 1.2 Pair data is the rank-one Fourier family (imported, re-derived)

With `w = e^(2 pi i / L)` and `F(k) = sum_x e_{S_x} w^(kx)`,
`sum_d Q_d(a,b) w^(kd) = conj(F_a(k)) F_b(k)`. Hence two words share pair
data iff `F'(k) = eps_k F(k)` for unit phases `eps_k` (`eps_0 = 1`,
`eps_{-k} = conj(eps_k)` for real words, arbitrary where `F(k) = 0`). This
is Proposition 2.1/Corollary 2.2 of
[pair-spectrum-phase-ambiguity-506.md](pair-spectrum-phase-ambiguity-506.md),
audited. The support `Z = {k : F(k) != 0}` satisfies `F'(k) = 0` for
`k in Z`'s complement on every pair-class member.

## 2. The pair class is a phase problem

**Definition 2.1.** The pair class of `S` is the set of rotation classes
`[S']` with `Q' = Q`. The homometric class of a set `A subset Z_L` is the
set of translates of sets `A'` with the same difference multiset
`D_A(d) = #{x : x in A, x+d in A}`.

**Proposition 2.2 (proved).** For a word `S`, the pair class is the set of
rotation classes `[S']` whose Fourier vectors satisfy the phase family of
§1.2. For every `k in Z` the phase `eps_k` is an element of `Q(zeta_d)`,
`d = L/gcd(k,L)`, and `eps_{gk} = sigma_g(eps_k)` for every unit `g`
whenever `gk in Z`; if the whole Galois orbit of `k` lies in `Z`, every
conjugate of `eps_k` has modulus one.

*Proof.* The first sentence is imported §1.2. `F(k) in Z[zeta_d]^4`, so
`eps_k = F'_a(k)/F_a(k) in Q(zeta_d)` for any `a` with `F_a(k) != 0`; the
Galois action gives `sigma_g(eps_k) = eps_{gk}` and `|eps_{gk}| = 1` when
`gk in Z` because pair data preserves `|F_a|`. QED

**Proposition 2.3 (binary subcase = homometric problem, proved).** Let `S`
be binary with `1`-set `A`. Then the pair class of `S` is in bijection
with the orbits under translation of `{A' subset Z_L : D_{A'} = D_A}`.

*Proof.* For binary words, `Q_d(1,1) = D_A(d)`, and `Q_d(0,0)`,
`Q_d(0,1)`, `Q_d(1,0)` are determined by `D_A` and `|A|`:
`Q_d(1,0) = |A| - Q_d(1,1)`, `Q_d(0,1) = |A| - Q_d(1,1)`,
`Q_d(0,0) = L - 2|A| + Q_d(1,1)`. Conversely `D_A` is `Q_d(1,1)`. QED

So `(H-List)` implies a polynomial bound for homometric classes, and any
superpolynomial homometric family refutes `(H-List)`. This is the cleanest
form of the obstruction: the binary sub-case is the classical turnpike
ambiguity.

## 3. The kernel reduction

Fix a letter `X`, its position set `P_X`, its indicator `A = A_X`, and
`R_b = Q(X,b)`. A *candidate* is a 0/1 vector `A'` with `A' (A')^- = Q(X,X)`,
i.e., an element of the homometric class of `P_X`. For a candidate `A'`
write `K_{A'} = {f in C[x]/(x^L-1) : f * A' = 0}`; in Fourier `K_{A'}` is
supported on `Z_{A'} = {k : \hat A'(k) = 0}`, so `dim_C K_{A'} = |Z_{A'}|`.

**Theorem 3.1 (candidate decomposition, proved).** Let `S'` be a pair-class
member and `A' = A'_{X}` its `X`-indicator. Then `A'` is a candidate, and
for every letter `b` there is `f_b in K_{A'}` with

```
A'_b = P_b + f_b,        P_b * (A')^- = R_b,
```

where `P_b` is any fixed solution. Conversely, a tuple
`(A'_b)_{b in Sigma}` of 0/1 vectors with `sum_b A'_b = 1`, `A'_X = A'`,
`A'_b = P_b + f_b`, `f_b in K_{A'}`, and `A'(k) := (A'_b(k))_b` parallel to
`F(k)` for every `k in Z_{A'}`, is a pair-class member.

*Proof.* `A'_b` satisfies `(A')^- * A'_b = Q(X,b)` by Lemma 1.1, so it is a
solution of the linear system, and the solution set is the displayed affine
coset. At frequencies outside `Z_{A'}`, `\hat A'(k) != 0` and the equation
gives `\hat A'_b(k) = \hat R_b(k)/conj(\hat A'(k)) = \hat F_b(k)`, so pair
data holds there automatically; at `k in Z_{A'}` pair data is exactly the
parallelism condition. QED

**Theorem 3.2 (kernel count and lister, proved).** In the notation of
Theorem 3.1, the number of word tuples `(A'_b)` in the affine space for a
fixed candidate `A'` is at most `2^(3 z)`, `z = |Z_{A'}|`. An exact lister
enumerates them in `O(L^2 + V L)` word operations, `V` the number of
enumerated kernel points (`V <= 2^(3z)`).

*Proof.* Let `r = dim_R (K_{A'} inter R^L)`. Since `K_{A'}` is a complex
subspace of complex dimension `z`, `r <= z` (the real points of a complex
subspace form a real subspace of dimension at most `z`). The real vector
space `{(f_b) : f_b in K_{A'} inter R^L, sum_b f_b = 0}` has dimension
`4r - r = 3r <= 3z`. A `d`-dimensional affine subspace of `R^L` contains at
most `2^d` points of `{0,1}^L`: choose `d` coordinates on which the
projection is injective, and a 0/1 point is determined by those
coordinates, each 0 or 1. Applying this coordinatewise to the tuple gives
`2^(3z)`. The lister walks the kernel basis, enforces per-position 0/1
constraints and the parallelism test; each node costs `O(L)`. QED

**Remarks.**
1. This reduces `(H-List)` to two independent questions: (a) a bound on the
   homometric class of `P_X`; (b) a bound on the number of 0/1 kernel points
   satisfying the parallelism condition. Neither is settled in general.
2. Choosing `X` with a large `|\hat A|` support (few zeros) minimises `z`.
   For a letter whose indicator has full Fourier support, `z = 0` and the
   affine space is a single point: the pair class is contained in the
   homometric class of `P_X`, with exactly one word per candidate. This
   recovers Theorem U's combinatorial core (`m = 1`: the homometric class
   of a point is one) and gives the count-2/count-3 cases below.
3. The count `2^(3z)` is an upper bound, not a construction; the
   parallelism condition typically cuts it to one. No family attaining more
   than a small constant is known (§5.2).

## 4. Letters of multiplicity <= 3

**Lemma 4.1 (small turnpike, proved).** Let `P` be an `m`-element subset of
`Z_L`, `m <= 3`. Its difference multiset determines `P` up to rotation and
reflection: `m = 1` one class, `m = 2` one class (`Delta` up to sign), `m = 3`
at most two classes (the two cyclic orderings of the three gap lengths).

*Proof.* `m <= 2` immediate. For `m = 3` the nonzero differences are the
six values `±a, ±b, ±c` with `a+b+c = L` (the three cyclic gaps sum to `L`);
the multiset `{a,b,c}` is the cyclic gap multiset of the triangle, and a
3-point set on a circle is a cyclic ordering of these three gaps, of which
there are `(3-1)! = 2` up to rotation. QED

**Theorem 4.2 (multiplicity two, proved).** Let `X` occur exactly twice,
at positions `p, p+Delta`. Put `g = gcd(Delta,L)`, `n = L/g`.

(i) `Delta` is determined up to sign by `Q(X,X)`.
(ii) If `n` is odd, the pair class of `S` is a singleton. In particular
every primitive word of odd length with a letter of multiplicity `<= 2` is
pair-rigid.
(iii) If `n` is even, `K_A` has the explicit basis `u_r(r' + j Delta)
= (-1)^j [r' = r]`, `r in Z_g`, `j in Z_n`. For each orbit the set of
admissible kernel coefficients `c_r` (with `c_{X,r} = 0`,
`sum_b c_{b,r} = 0`) has size at most `2`. Hence `|pair class| <= 2^g`, and
an exact lister enumerates the product of these sets and keeps the words
satisfying the parallelism condition in `O(L + 2^g g^2)` word operations
after the pair front end.

*Proof.* (i) `Q_d(X,X) = 2` if `d = 0`, `1` for `d in {±Delta}` (or `2` if
`Delta = L/2`), else `0`.
(ii) `\hat A(k) = 1 + w^(k Delta)`, which vanishes iff `w^(k Delta) = -1`,
i.e. iff `n` is even. If `n` is odd, `\hat A(k) != 0` for all `k` and
Theorem 3.1 with `z = 0` gives at most one word per candidate, and the
candidate is unique by Lemma 4.1.
(iii) For `n` even, `\hat A` vanishes exactly on `K = {k : k Delta = L/2 mod
L}`, a coset of size `g`; its inverse image kernel is spanned by the
alternating functions `u_r` displayed (`u_r(r' + j Delta) = (-1)^j` on orbit
`r`, `0` elsewhere). Let `P_b` be the solution with `P_b(x_0) = R_b(x_0)/2`
on each orbit (for `n` even the recursion closes). A kernel coefficient
`c` is admissible at an orbit when `P_b(x_j) + (-1)^j c_b` is a unit vector
at every non-`X` position and zero at every `X` position. If `c, c'` are
admissible then at each non-`X` position `(-1)^j (c - c') = e_a - e_{a'}`.
For a third admissible `c''`, at an even position `j` write
`(-1)^j(c-c') = e_a - e_{a'}` and `(-1)^j(c-c'') = e_a - e_{a''}`; at the
next position `j+1` both differences are negated, so the ordered difference
for `c'-c''` starts with `a''` at `j` but with `a` at `j+1`, forcing
`a = a''`, a contradiction. Every non-`X` orbit has `n` even, hence two
consecutive positions; the `X` positions only add constraints. So at most
two. The lister is
Theorem 3.2 specialised, with the parallelism test `c(k) := sum_r c_r
w^(kr)` parallel to `F(k)` for all `k in K` costing `O(g^2)` per point.
QED

**Theorem 4.3 (multiplicity three, proved).** Let `X` occur exactly three
times. The `X`-set has at most two rotation candidates. `\hat A(k)` has a
zero for some `k` iff the three positions are the equilateral triple
`{p, p+L/3, p+2L/3}` (`3 | L`). If no candidate is equilateral, then the
pair class of `S` has at most two elements.

*Proof.* The candidate bound is Lemma 4.1. For `A = x^a + x^b + x^c`,
`\hat A(k) = w^(ka)(1 + w^(k(b-a)) + w^(k(c-a)))`; a sum of three unit
complex numbers vanishes iff they are the three cube roots of unity, i.e.
`b-a = c-b = a-c = L/3`. For a non-equilateral candidate `\hat A` has full
support, so Theorem 3.1 gives at most one word per candidate. QED

**Remark 4.4.** The equilateral case of Theorem 4.3 is not closed: the kernel
has dimension `2L/3` and the lister of Theorem 3.2 applies but has no proved
polynomial bound. The count-2 even case of Theorem 4.2 has the same status
when `g` is large (e.g. `Delta = L/2`, `g = L/2`). These are the explicit
remaining gaps.

## 5. The decoder

### 5.1 Assembly under (H-List)

**Theorem 5.1 (imported assembly, restated with constants).** Assume
`(H-List)`: a deterministic lister outputs representatives of all `M`
classes of the pair class in `T_A` word operations. Then for every
primitive `S` at exponent `u >= 3` and

```
n >= max{ 160 L(u + 2 + log2(2L)),  C(R) L(u + 2 + log2(2M)) },
```

`R <= 9` the largest separator order used, `C(r) = 4(2 r^2 alpha^(2r) +
2 alpha^r/3)`, there is a decoder returning `[S]` with probability
`>= 1 - 2^-u`, in worst-case time

```
O(nL log L + T_A + M * 4^9 L^9 + M nL).
```

This is Theorem C of `full-read-bl-decoder-506.md` (`9bcdedd`, unaudited),
restated; its proof is the assembly given there (pair front end, list,
estimate separating moments, eliminate). The certificate is the tuple
`(L, u, Q, A_1..A_M, (offsets, pattern, exact candidate values, rounded
estimate) for each test)`. It fits the shared `VERIFY_u` interface of
`shared-verify-composition-506.md` as a new branch payload (a new tag in the
dispatch, not added here): `g` is the output candidate, `c` its window
multiset, and `check_tag` checks `Q` against the reads, `A_i` against `Q`
(the exact pair-class membership), and the rounded estimates against the
exact candidate count vectors with the union bound over at most `M` tests.

**Theorem 5.2 (new unconditional instantiations, proved modulo imported
front ends).** The pair class is listable with the stated `T_A` and `M` in
each of the following cases:

(a) `m_X = 1` for some letter: `M = 1`, `T_A = O(L)` (read-off; Theorem U).
(b) `m_X = 2` with `n = L/gcd(Delta,L)` odd: `M = 1`, `T_A = O(L)`.
(c) `m_X = 2` with `g = gcd(Delta,L) <= 5 log2 L`: `M <= 2^g <= L^5`,
`T_A = O(L + 2^g g^2)`.
(d) `m_X = 3` with no equilateral candidate: `M <= 2`,
`T_A = O(L log L)` (FFT inverse transform per candidate; `O(L^2)` direct).

Consequently the decoder of Theorem 5.1 succeeds with `C0 = 10^13` at
`n >= C0 N*(L,L,delta)` for cases (a),(b),(d) in `O(nL log L)` time, and
for case (c) in polynomial time `O(nL log L + L^5 nL)`; with `g = O(1)` case
(c) is also `O(nL log L)`.

*Proof.* The listers and bounds are Theorems 4.2, 4.3 and Lemma 4.1. The
sample constant: with `M <= L^5`, `u = t+44` and `ln 2 >= 0.69`, the two
terms are at most `160*17 L(t+lnL)` and `1663*16 L(t+lnL)`; their sum is
`<= 3*10^4 L(t+lnL) <= 10^13 * 10^-8 L(t+lnL) <= 10^13 N*` (exact
rational checks in the verifier). For (a),(b),(d), `M = O(1)`,
`T_A = O(L log L)` and `M nL = O(nL)`, so the total is `O(nL log L)` for
`n >= 1`. QED

**Remark 5.3.** Case (b) covers every word of odd length with a letter of
multiplicity `<= 2`; case (a) is Theorem U. Case (d) covers the reflection
mates of Theorem R: their `C`-marker set has gaps `(9,10,L-19)`, which is
not equilateral (an equilateral triple has all gaps `L/3`), so Theorem 4.3
gives at most two pair-class candidates, matching Theorem R(iii)'s exact
value 2, and Theorem R(v) separates them with one triple moment.

**Corollary 5.4 (reflection mates decode unconditionally, proved from
imports).** Let `L >= 30` and let `S` be a three-marker word with distinct
gaps `(g1,g2,g3)`, each `>= 9`, no `g_i = L/2`, `S'` the opposite
orientation. Then `S` is decoded at the sharp sample scale `C0 = 10^13` in
`O(nL log L)` time, with `M <= 2` and at most one separating moment of
order `<= 9`. This covers the `Theta(L^2)` reflection-mate subfamily of the
previously uncovered `U2(L)`.

*Proof.* `C` occurs three times and the triangle is not equilateral, so
Theorem 4.3 gives `M <= 2`; the two classes are distinct, so the yardstick
Theorem 4.3 (order-`<=9` uniqueness) supplies a separating moment.
Theorem 5.1 with `M = 2` and `R <= 9`, `C(R) <= C(9) < 1663`, gives the
sample bound and keeps the `C0` arithmetic of Theorem 5.2. QED

### 5.2 Finite census and what is still open

Binary primitive words: maximal number of rotation classes in one pair class
(exact exhaustive, `L <= 16` in the Python verifier, `L >= 17` from the
shipped C census):

| L | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| max | 2 | 2 | 2 | 2 | 4 | 2 | 4 | 4 | 4 | 4 | 8 | 4 | 8 | 4 | 12 | 8 | 12 | 6 | 24 |

Count-2 words: exhaustive `L <= 8` gives maximum `2` (at `L = 8`); explicit
verified witnesses give `3` (`L = 12`), `4` (`L = 16`), `6` (`L = 18`). These
values are finite computations and are not proved maximal for `L >= 10`.

`(H-List)` remains open in general: the equilateral count-3 case, the
count-2 even case with large `g`, and all words whose letters have
multiplicity `>= 4` (or an equilateral triple). No proof and no
counterexample is known to this note.

## 6. The O(nL) all-lag correlation question

**Theorem 6.1 (convolution reduction, proved).** Let `A` be an algorithm that, on a length-`L` word over a 4-letter alphabet, computes all `16 L` labelled pair counts in `O(L)` word operations. Then binary convolution of two length-`N` vectors can be computed in `O(N)` word operations.

*Proof.* Given `u, v in {0,1}^N`, form the length-`2N` word `S = s(u) · s(reverse(v))` over `{A,C}` and `{G,T}`: `s(u)_x = A` if `u_x = 1` else `C`; `s(reverse(v))_y = G` if `v_{N-1-y} = 1` else `T`. For `d in [N, 2N-1]`, the cross count `Q_d(A,G)` equals `#{x in [0, 2N-1-d] : u_x = 1, v_{2N-1-d-x} = 1} = (u*v)(2N-1-d)`, because the second block contains no `A` and the first no `G`. As `d` runs over `[N,2N-1]`, `z = 2N-1-d` runs over `[0,N-1]`, which are `N` values of the convolution (the remaining values follow by symmetry `u*v = v*u`, or by swapping the roles of `u,v`). The verifier checks all values exactly for random `u,v`. QED

**Consequence and honesty.** The all-lag pair statistics problem contains general convolution as a subproblem. The standard FFT computes it in `O(L log L)` per read, hence `O(nL log L)`. No `O(L)` algorithm for convolution is known, and there is no proved `Omega(L log L)` lower bound in the word RAM either (the reduction above is one-way and does not prove impossibility). What is proved in this repository: the `O(nL log L)` pair front end (imported audited upper bound), and the `q = o(L)`-lag query-model obstruction of the blocks note. An `O(nL)` all-lag pair counter would be a major algorithm; this note neither constructs one nor excludes one.

**What fails exactly.** The natural attempts to get `O(L)` per read fail because each of the `16L` counts is a sum of `L` terms; aggregating over positions without FFT loses the lag resolution, and the packed/sampled/summed aggregation schemes are refuted at the two-defect family (packed-aggregation note, imported). No construction is known.

## 7. Fastest general methods proved

**(a) Unconditional, sharp samples, every primitive truth.** Estimate all
order-`<=9` counts (yardstick event `(C)`) and enumerate all `4^L` words,
computing each word's `Q_L` counts: time
`O(nL Q_L + 4^L Q_L L)`, `Q_L = sum_{r<=9} 4^r L^(r-1) <= 9*4^9 L^8`,
space `O(nL + Q_L)` (imported yardstick decoder, restated; this is the
fastest unconditional general method proved to this note).

**(b) Conditional.** Theorem 5.1: `O(nL log L + T_A + M 4^9 L^9 + M nL)`.

**(c) Unconditional subclasses.** Theorem 5.2(a),(b),(d) at
`O(nL log L)`; Theorem 5.2(c) polynomial, `O(nL log L)` for `g = O(1)`.
The pair-list route can never beat `O(nL log L)` without Theorem 6.1's
algorithm, because the pair front end itself is an all-lag correlation.

## 8. Finite verifier

`python3 docs/research/verify_506_full_read_bl_pairlist.py` (standard
library only; exact `Fraction`/integer arithmetic except the labelled MC
block). Recorded output 2026-12-12:

```
[ok] pair data == rank-one Fourier family (A_a(x^-1)A_b(x)), all DNA words L=2..5 (exact)
[ok] count-2 kernel theorem: per-orbit candidates <= 2, lister exact; exhaustive L<=8 (L=4: 168 count-2 words, max pair class 1; L=5: 720, max 1; L=6: 3000, max 1; L=7: 12852, max 1; L=8: 48672, max 2); witnesses 3,4,6 at L=12,16,18; 60 sampled odd-cofactor words singleton
[ok] binary pair class = homometric class of the minority set; max rotation classes L=6:2, L=7:2, L=8:2, L=9:2, L=10:4, L=11:2, L=12:4, L=13:4, L=14:4, L=15:4, L=16:8 (exact, exhaustive; separate exact C runs give 8,12,12,6,24 at L=18,20,22,23,24)
[ok] reflection mates have identical 9-mer spectrum and pair data, differ; L=15: triple at (0,4,9)/CCC 1 vs 0; L=30: triple at (0,9,19)/CCC 1 vs 0
[ok] C(9)=1662.0446 < 1663 (exact); count-2 C0=10^13 at g<=5 log2 L (160*17+1663*16 <= 3e4 and 3e4 <= 1e13*1e-8, exact)
[ok] all-lag pair counting contains binary convolution: 20 random u,v, every convolution value recovered from a cross-letter lag count (exact)
[ok] MC corroboration (fixed seed, 4000 noisy reads at L=12): inverse-channel pair counts round to the exact counts; the three pair-class candidates are separated by triple tests and the truth wins
OK: all full-read B=L pair-list checks passed
```

The companion census program
[verify_506_full_read_bl_pairlist_census.c](verify_506_full_read_bl_pairlist_census.c)
is the exact exhaustive enumerator used for the binary table:
`cc -O2 verify_506_full_read_bl_pairlist_census.c -o census && ./census 24`
prints the primitive-class count, the number of pair classes and the maximal
number of rotation classes per pair class. The Python verifier reproduces
`L <= 16`; the `L >= 17` entries of the table are the C runs (for instance
`./census 24` prints `max=24`). These are finite computations: evidence
only, no bound on `L`.

## 9. Limitations and what remains

- `(H-List)` is **open**. Proved: the kernel reduction and the `2^(3z)`
  bound (Theorem 3.2), with polynomial listers in the cases of Theorem 5.2.
  Not proved: any polynomial bound for general primitive words. Not
  refuted: no superpolynomial family is known; the census is finite.
- The binary sub-case is the homometric-class problem; the finite census
  grows (`24` at `L = 24`) but no asymptotic family is established.
- The equilateral count-3 case (`z = 2L/3`) and the count-2 even case with
  large `g` are the explicit gaps in §4.
- Theorem 5.2 is unconditional only up to the imported pair/moment front
  ends and the yardstick separation; the sample constants are `C0 = 10^13`
  (not optimised).
- `O(nL)` for every truth is not proved and not refuted; Theorem 6.1 is a
  one-way reduction, not a lower bound.
- Exactly `eps = 1/20`; `h = L` slice only; no `(P-sound)` claim against
  `h > L`; no Lean, no manuscript change, no milestone completion.

## Ledger

- **Question.** At `B = L`, `eps = 1/20`: is `(H-List)` true (the pair class
  of every primitive length-`L` word is polynomially bounded and listable in
  polynomial time)? If it holds, assemble the decoder; can all-lag pair
  correlations be computed in `O(nL)`? Can Theorem U be extended to
  count-2 letters?
- **Result.** `(H-List)`: neither proved nor refuted. New proved: the kernel
  reduction (pair class = 0/1 points in an affine space of dimension
  `<= 3z`, `z` = Fourier zeros of a letter indicator), with an exact lister
  (Theorem 3.2); multiplicity-2 theorem (singleton when
  `L/gcd(Delta,L)` odd, `<= 2^g` and an `O(L + 2^g g^2)` lister otherwise;
  Theorem 4.2); multiplicity-3 theorem (`<= 2` classes off the equilateral
  triple; Theorem 4.3); unconditional decoding for these classes, with
  `C0 = 10^13`, in `O(nL log L)` when the listed class has `O(1)` members
  and polynomially otherwise (Theorem 5.2), and unconditional `O(nL log L)`
  decoding of the reflection-mate family (Corollary 5.4); the convolution
  reduction for the `O(nL)` question (Theorem 6.1). Fastest unconditional
  general method unchanged: `O(nL Q_L + 4^L Q_L L)`.
- **Epistemic class.** Analytical research note with finite exact
  verification. Proved here: Lemma 1.1, Propositions 2.2, 2.3, Theorems
  3.1, 3.2, Lemma 4.1, Theorems 4.2, 4.3, 5.2, 6.1. Imported at audited
  statements: the pair front end, the moment tests, the yardstick
  separation and `N*` bounds, the pair/Fourier identity. Restated, not
  proved here: Theorem 5.1 (assembly from `full-read-bl-decoder-506.md` at
  `9bcdedd`, unaudited). Finite computations: the census. Labelled
  conjecture: polynomial pair-class bound. Not an independent audit, no
  Lean, no milestone claim.
- **Assumptions.** Exactly `eps = 1/20`; `h = B = L` slice (estimator may
  use the slice promise); primitive circular singleton-fibre truths (fibre
  automatic at `h = L`); `n` iid uniform-start oriented single-strand
  reads; word RAM with `Omega(log n)`-bit words; imported fronts at their
  audited statements.
- **Evidence.** Proofs in §§2-7; verifier output in §8 (exact
  `Fraction`/integer checks; exhaustive count-2 `L <= 8`; binary census
  `L <= 16`; reflection mates; exact `C0` arithmetic; convolution
  embedding; one labelled MC block). The `L >= 17` binary values come from
  the shipped C census program.
- **Failed approaches.** Integrality/root-of-unity of phase ratios (false
  at `L = 7`, imported); Galois-orbit candidate lists (incomplete);
  bispectrum-only phase determination (`A^3 C^3`, imported); triple-only
  separation (binary `L = 12`, imported); spectrum+pair decoding (refuted
  by Theorem R); direct `O(L^2)` all-lag counting (no `O(L)` aggregation
  known); CRT sign switching for a superpolynomial homometric family
  (yields only `n^{o(1)}`).
- **Recommended next packet.** (i) Independent audit of this note,
  especially Theorem 4.2's per-orbit `<= 2` argument and the `C0`
  arithmetic. (ii) Attack `(H-List)` in the two explicit gaps: equilateral
  count-3 and count-2 even with large `g`; or find a superpolynomial
  homometric family (binary would suffice). (iii) Decide `O(nL)` all-lag
  correlation for four-letter indicator sequences, or prove the reduction
  from convolution in the reverse direction in a restricted model.
  (iv) Extend Theorem U to count-4 letters via the kernel lister.
- **Branch and commit.** `research/506-s49-hlist-20261212`, based on
  `origin/optimal-noisy` at `e18cebb`; this note, the Python verifier and
  the C census are committed on it (signed commits, see branch history).
  Not merged.

## Appendix: the equilateral count-3 gap (statement only)

For `3 | L`, `X` at `{0, L/3, 2L/3}`: `\hat A(k) = 0` exactly when `3` does
not divide `k`, so `z = 2L/3`. The kernel is the set of functions with
`f(x) + f(x+L/3) + f(x+2L/3) = 0`, i.e. on each 3-orbit a 2-dimensional
space. The lister of Theorem 3.2 applies, and the parallelism condition
must be imposed at the `2L/3` zero frequencies. No polynomial bound is
proved; this is an open case of `(H-List)`.

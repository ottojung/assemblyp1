# Pair classes at the full-read boundary: non-integral phases, a triple-moment collision, and the conditional decoder (#506)

Status: **research note, independently audited** in
`session49-decoder-pinning-audit-506.md` (`L = 7` and `L = 12` examples and
the order-`r` variance bound pass; the Bernstein coefficients must be
replaced by 101.591/197.608 and the integral-phase lister needs a supplied
base lift, see the audit's section 6), session 49, 2026-12-11, branch
`research/506-s49-bldecode2-20261211`, prepared by SubQ Savant 1.4 Free
(managed agent identity, Subquadratic). No Lean, no merge, no manuscript or
slide change. It is a milestone-2 exploration result at `h = L`: it does
**not** solve milestone 2 and does **not** give a decoder for every primitive
truth. Its four questions are answered in §0.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08, exactly 5% symmetric substitution). Scope lock
followed: exactly `epsilon = 1/20`, primitive circular singleton own-length
L-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed,
common read length `L`, estimator gets neither `h` nor `B`.

Accepted notes used (on `main`): [sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md),
[bounded-rotation-ambiguity-506.md](bounded-rotation-ambiguity-506.md),
[moment-reconciliation-506.md](moment-reconciliation-506.md),
[pair-length-collision-506.md](pair-length-collision-506.md).

Fetched, not on `main`, re-checked where relied on: the pair-spectrum note
`docs/research/pair-spectrum-phase-ambiguity-506.md` and
`docs/research/verify_506_pair_spectrum.py` at commit `fc91c56` of
`origin/research/506-s49-bldecode-20261211` (not independently audited), and
the full-read ledger `docs/research/full-read-degeneracy-sharp-rate-506.md`
with its audit `docs/research/full-read-degeneracy-audit-506.md` on
`origin/optimal-noisy` (the audit states that the pair theorem holds at
`h = L`, and that its `h > L` clause and the deterministic length test do not
hold as stated).

Companion bounded verifier:
[`verify_506_pair_decoder.py`](verify_506_pair_decoder.py) (standard library
only; exact `Fraction` arithmetic in `Q(zeta_L) = Q[x]/Phi_L(x)`; exhaustive
small cases). Recorded output is in §7.

## 0. Summary of the four answers

1. **Integrality is false (refuted).** The smallest counterexample is
   `L = 7`: the homometric pair `(0,0,0,1,0,1,1)` and `(0,0,0,1,1,0,1)` has
   `eps_1 = (1 + z - z^2 + z^5)/2` (`z = zeta_7`), which is not an algebraic
   integer, hence not a root of unity. The `L = 6` collision is integral, so
   `L = 7` is the first. The Galois size bound of the pair-spectrum note is
   therefore unavailable in general. A pair-class size bound is still
   **open**; the binary census through `L = 20` has maximum 12 rotation
   classes (and 12, 24 at `L = 22, 24` in a scratch enumeration), while the
   subfamily with integral phases has the proved bound
   `2^tau(L) L^(tau(L)/2)`.
2. **Polynomial-time listing of the pair class is open in general.** What is
   proved: a backtracking lister with exact cost `O(V L)` word operations
   (`V` search nodes), a polynomial lister for the integral-phase subfamily
   (`O(2^tau(L) L^(2+tau(L)/2) phi(L)^2)`, which is `O(L^5)` for prime `L`),
   and an `O(L^2)` reconstruction when a letter has multiplicity one. The
   obstruction to the general case is exactly the non-integral phases of
   item 1: Galois orbits no longer give a finite candidate list.
3. **Universal triple separation is false (refuted); the smallest
   separating order for the first counterexample is 4.** At `L = 12` the
   primitive binary words `(0,0,0,1,0,0,1,1,1,0,1,1)` and
   `(0,0,0,1,1,0,1,1,1,0,0,1)` have identical pair data **and** identical
   triple counts for every ordered offset pair and pattern, but different
   quadruple counts at offsets `(1,2,4)` (pattern `0000`: 1 versus 0). No
   binary pair class collides on triples for `L <= 11`. The 5%-noise
   estimator of an order-`r` moment has variance at most
   `r^2 alpha^(2r) / L` per read (`alpha = 59/56`), proved here for every
   fixed `r`, so the noise side is not the obstruction; the separation side
   is. With full Fourier support, triple moments do separate (proved).
4. **The decoder is assembled conditionally.** If the pair class is listable
   in `T_A` word operations and its elements are separated by moments of
   order `r <= R` (a supplied list of `N_tests` tests), then
   `n = O(L(t + log N_tests))` reads suffice and the word-RAM cost is
   `O(nL log L + T_A + N_tests * nL)`. For `N_tests = O(1)` and
   `T_A = O(nL)` this is the accepted fallback `O(nL log L)` at the target
   sample count `C L(t + log L)`. The missing input is a polynomial bound on
   `T_A` for general truths.

## 1. Setting, notation and what is imported

Exactly `epsilon = 1/20` symmetric substitution:
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`, inverse
`M(a,a) = 59/56`, `M(a,b) = -1/56`. The truth is a primitive circular DNA
word `S` of length `h = L >= 2`; reads are `n` oriented iid uniform-start
length-`L` windows; the estimator receives `L`, the confidence parameter and
the reads, never `h` or `B`.

For `w = e^(2 pi i / L)` and `e_a` the standard basis of `C^4`:

```
F(k) = sum_{x=0}^{L-1} e_{S_x} w^{kx} in C^4,
Q_delta(a,b) = #{x in Z_L : S_x = a, S_{x+delta} = b}.
```

Imported from the fetched notes, with their labels preserved:

- **Pair data is the rank-one Fourier family (re-derived in §2):**
  `sum_delta Q_delta(a,b) w^{k delta} = conj(F_a(k)) F_b(k)`; two words share
  pair data iff `F'(k) = eps_k F(k)` with `eps_k` a unit complex number,
  `eps_0 = 1`, `eps_{-k} = conj(eps_k)`.
- **Galois equivariance:** for `g` a unit mod `L`, `eps_{gk} = sigma_g(eps_k)`
  where `sigma_g(zeta_L) = zeta_L^g`. This is Proposition 2.3 of the
  pair-spectrum note; it is re-derived in §2.3 below.
- **Exact pair counts at the sharp rate (audited only at `h = L`):**
  `n = O(L(t + log L))` reads and `O(nL log L)` word operations recover all
  `16L` labelled pair counts exactly with probability `1 - 2^-t`
  (`n = 160 L (t + log_2(2L))` suffices with the audit's crude constants).
  The audit `full-read-degeneracy-audit-506.md` confirms this at `h = L`
  and rejects the `h > L` clause.
- **At `h = L` the singleton-fibre promise is automatic:** the benchmark
  class is exactly the primitive circular words (Remark 1.1 of the
  session-49 ledger).

## 2. Phase ratios: integrality is false

### 2.1 Definition and basic properties

First re-derive the Fourier identity. Expanding the left side,

```
sum_delta Q_delta(a,b) w^{k delta}
  = sum_x [S_x = a] sum_delta [S_{x+delta} = b] w^{k delta}
  = sum_x [S_x = a] w^{-kx} sum_y [S_y = b] w^{ky}
  = conj(F_a(k)) F_b(k).
```

Now let `S, S'` be two words with the same pair data, and for `k in Z_L` define

```
eps_k = F'_b(k) / F_b(k)      for any b with F_b(k) != 0.
```

This is well defined: `F'_a conj(F'_b) = F_a conj(F_b)` gives
`F'_a/F_a = F'_b/F_b` whenever both denominators are nonzero, and if
`F_b(k) = 0` then `F'_b(k) = 0` as well. Put `d = L/gcd(k,L)`, the order of
`k`; then `w^k = zeta_d^u` and `F_b(k), F'_b(k) in Z[zeta_d]`, hence
`eps_k in Q(zeta_d)`. Pair equality also gives `|F'_b(k)| = |F_b(k)|`, so
`|eps_k| = 1`, and by Galois equivariance every conjugate
`sigma_g(eps_k) = eps_{gk}` also has modulus one.

**Proposition 2.1.** A root of unity is an algebraic integer. Hence if
`eps_k` is not in `Z[zeta_d]` (power-basis coefficients not all integers),
then `eps_k` is not a root of unity.

### 2.2 The smallest counterexample

Take `L = 7`,

```
S  = (0,0,0,1,0,1,1),      A = {3,5,6},
S' = (0,0,0,1,1,0,1),      A' = {3,4,6}.
```

Both are primitive, and after translation by `-3` they are `{0,2,3}` and
`{0,1,3}`, whose difference multisets are both `{1,1,2,2,3,3}`; the labelled
pair counts agree (checked exactly). At `k = 1`,

```
eps_1 = (1 + zeta_7 - zeta_7^2 + zeta_7^5) / 2,
```

whose power-basis coefficients are `(1/2, 1/2, -1/2, 0, 0, 1/2)`. The
denominator 2 proves that `eps_1` is not an algebraic integer, so by
Proposition 2.1 it is not a root of unity (its modulus is one). At `L = 6`
the known collision has `eps_k in {zeta_6^j}`, all integral; the DNA census
for `L = 4,5,6` is entirely integral. Non-integral classes occur at every
`L` from 7 through 14 (maximum power-basis denominator 197 at `L = 14`), so
`L = 7` is the first and the phenomenon is not sporadic.

**Consequence.** The pair-spectrum note's size bound
`|pair class| <= prod_{d present} d` relied on `eps_k` being a root of
unity. It does not apply, and the pair class is not a torsor over a group of
roots of unity in general.

### 2.3 Galois equivariance (re-derived)

`F(k) = sum_x e_{S_x} w^{kx}` has entries in `Z[zeta_L]`, and
`sigma_g(F(k)) = F(gk)`. If `F'(k) = eps_k F(k)`, then
`eps_{gk} F(gk) = F'(gk) = sigma_g(F'(k)) = sigma_g(eps_k) F(gk)`; divide by
the nonzero vector `F(gk)`.

## 3. Pair-class size

### 3.1 Census

Binary primitive words, number of rotation classes per pair class, exact
enumeration (the shipped verifier covers `L <= 20`):

| L | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| max | 2 | 2 | 2 | 2 | 4 | 2 | 4 | 4 | 4 | 4 | 8 | 4 | 8 | 4 | 12 |

A scratch C enumeration (not shipped) gives 12 at `L = 22` and 24 at
`L = 24`. These are finite values only: they neither prove a bound nor
exhibit a super-polynomial family. The `L = 6` collision is
`(0,0,1,1,0,1)` versus `(0,0,1,0,1,1)`; the `L = 16` maximum class has 8
rotation classes.

### 3.2 What is proved

**Proposition 3.1 (integral-phase subfamily).** Suppose every element `S'`
of the pair class of `S` has all phase ratios `eps_k(S')` in the roots of
unity. For each divisor `d` of `L` present in the support let
`alpha_d = eps_{k_d}` at a fixed generator `k_d` of order `d`. Then
`alpha_d` is a root of unity in `Q(zeta_d)` (of order dividing `d` for even
`d`, dividing `2d` for odd `d`), and `S'` is determined by the tuple
`(alpha_d)`. Hence

```
|pair class| <= prod_{d | L} 2d = 2^tau(L) L^(tau(L)/2) = 2^O((log L)^2).
```

*Proof.* Galois equivariance determines `eps_k` on the whole order-`d` orbit
from `alpha_d`; the inverse DFT determines `S'` from `(eps_k)`. The product
is over at most `tau(L)` divisors, and `tau(L) = 2^O(log L / log log L)`
gives the last display. QED

For `L` with `tau(L) = O(1)` (for example prime `L`) this is polynomial in
`L`; in general it is subexponential, `2^O((log L)^2)`.

**Proposition 3.2 (singleton letter).** If some letter occurs exactly once
in `S`, the pair class is a singleton and `S` is recovered from exact pair
counts in `O(L^2)` word operations.

*Proof.* If `S_x = a` is the unique `a`, then for every `delta` there is
exactly one `b` with `Q_delta(a,b) = 1`, namely `b = S_{x+delta}`; scan all
`delta`. QED

### 3.3 The obstruction

The non-integral ratios of §2 mean the phases are not confined to Galois
orbits of torsion values, so no finite root-of-unity candidate list exists.
No pair class larger than the census values is known, and no polynomial
bound is proved. The question whether primitive pair classes are polynomially
bounded is open.

## 4. Moment estimators and separation

### 4.1 Variance of an order-r inverse-channel moment

For distinct offsets `0, t_2, ..., t_r` and a pattern `c in Sigma^r`, let
`D_r(c) = #{x : S_{x+t_i} = c_i for all i}` and on one read `Y`

```
T_r(Y) = (1/L) sum_{x in Z_L} prod_{i=1}^r M(c_i, Y_{x+t_i}).
```

**Lemma 4.1 (variance).** Conditionally on the latent rotation,
`E[T_r(Y) | rotation] = D_r(c)/L`, and unconditionally

```
Var(T_r(Y)) <= r^2 alpha^(2r) / L,      alpha = 59/56.
```

*Proof.* Given the rotation, the read coordinates are independent noisy
copies of distinct clean positions. Write
`Z_x = prod_i M(c_i, Y_{x+t_i})`, so `|Z_x| <= alpha^r` and `T_r = (1/L) sum_x Z_x`.
Two summands are independent when their coordinate sets are disjoint; this
can fail only when `x' - x = t_i - t_j`, at most `r^2` values of `x' - x`.
Using `|Cov| <= alpha^(2r)` (Cauchy-Schwarz),

```
Var(T_r | rotation) = (1/L^2) sum_{x,x'} Cov(Z_x, Z_{x'})
                    <= (1/L^2) * L * r^2 * alpha^(2r) = r^2 alpha^(2r)/L.
```

The conditional mean is `(1/L) sum_x prod_i [S_{x+t_i} = c_i] = D_r(c)/L`,
independent of the rotation, so the conditioning adds no variance. QED

**Bernstein consequence.** `|T_r| <= alpha^r`, so with `delta = 1/(2L)`
(half the minimal gap between distinct integer counts divided by `L`),

```
n >= 4 L (r^2 alpha^(2r) + alpha^r/6) (t + log_2(2 N_tests))
```

makes all `N_tests` rounded counts exact outside an event of probability
`2^-t`. The coefficients are `50.016 L` for `r = 3` and `97.982 L` for
`r = 4` per `(t + log_2(2 N_tests))`.

### 4.2 Full support implies triple separation

**Theorem 4.2.** Let `S` be primitive with full Fourier support `Z = Z_L`,
and let `S'` share the exact pair data and all triple counts with `S`.
Then `S'` is a rotation of `S`.

*Proof.* Equality of all triple counts gives equality of the bispectra
`F_{c0}(a) F_{c1}(b) conj(F_{c2}(a+b))` for all `a,b` and letters. With pair
data `F' = eps F` and full support, for every `a,b` choose letters with
nonzero components; hence `eps_a eps_b = eps_{a+b}` for all `a,b in Z_L`.
Thus `eps_k = theta^k` with `theta = eps_1` and `theta^L = 1`, so
`theta = w^r` for some `r`. Then `F'(k) = w^{rk} F(k)`, which is the Fourier
transform of the rotation by `r`, so `S' = rot_r S`. QED

### 4.3 The first triple-moment counterexample

The binary census gives no pair class colliding on triple counts for
`L = 6..11`, and at `L = 12` the pair

```
S  = (0,0,0,1,0,0,1,1,1,0,1,1),
S' = (0,0,0,1,1,0,1,1,1,0,0,1)
```

has identical pair data and identical triple counts for every ordered
offset pair and pattern. It is separated by the quadruple moment at offsets
`(1,2,4)`: the pattern `0000` has count 1 in `S` and 0 in `S'`. Both words
are primitive and in different rotation classes. Hence:

- **triple-moment separation is false in general** (the first counterexample
  is at `L = 12` in the binary census; no DNA counterexample exists for
  `L <= 7`);
- the **smallest separating order** for this pair is 4 (order 3 fails, order
  4 works);
- this pair also has non-integral phase ratios (at `k = 3, 9`), so the two
  refutations of §2 and §4 are not independent phenomena;
- up to `L = 12` every triple collision in the binary census is already
  separated by order 4; a pair surviving order 4 was not found.

Whether order 4 always separates is open; nothing here excludes a pair
surviving moments of all orders up to a larger `r`.

## 5. Listing the pair class

### 5.1 General backtracking

Input the exact `Q_delta(a,b)`. For each starting letter `a_0`, build a prefix
`S'_0 = a_0, S'_1, ...`; when position `x` is appended, for every
`delta <= x` increment the count of `(S'_{x-delta}, S'_x)` at lag `delta` and
prune if it exceeds `Q_delta`. At `x = L` the counts sum to `L = sum_{a,b}
Q_delta(a,b)` at every lag, so all inequalities are equalities. Keep one
representative per rotation class. Each node costs `O(L)` word operations, so
the total is `O(V L)` for `V` visited nodes, with the trivial `V <= 4^L`. If a
letter has multiplicity one the class is instead recovered directly in
`O(L^2)` by Proposition 3.2, without search. The Hamming profile
`H_delta = L - sum_a Q_delta(a,a)` is
available as an extra pruning device (partial mismatch counts cannot exceed
`H_delta`). No polynomial bound on `V` is proved in general.

### 5.2 The integral-phase lister

Under the hypothesis of Proposition 3.1, enumerate the tuples
`(alpha_d) in prod_{d in D} mu_{2d}` (at most `2^tau(L) L^(tau(L)/2)`
candidates), reconstruct the candidate by inverse DFT from
`F'(k) = eps_k F(k)`, and test that it is a one-hot word with the given pair
data. Each candidate costs `O(L^2 phi(L)^2)` bounded-word operations
(`phi(L)` field coordinates per value), so the lister costs

```
O(2^tau(L) L^(2 + tau(L)/2) phi(L)^2)
```

word operations. For prime `L` (`tau = 2`, `phi = L-1`) this is `O(L^5)`, a
polynomial lister for the integral subfamily; for `L = p^e` it is
`2^O(log L) L^(2+O(log L))`, quasi-polynomial. The obstruction outside the
subfamily is exactly §2: non-integral `eps` are not roots of unity, so this
candidate list is incomplete.

### 5.3 Remark: a univariate route at prime L

At prime `L` and primitive `S` the support is full (the zero-set criterion:
only constant words vanish at `gcd(k,L) = 1`), so by Galois equivariance the
whole phase function is determined by `alpha = eps_1 in Q(zeta_L)`. Then
`S'_x` is a linear combination of the conjugates of `alpha`, i.e. a trace
`Tr(alpha beta_x)/L` with `beta_x in Q(zeta_L)`. The condition that `S'` is
one-hot is a polynomial system in `alpha` over `Q`; common roots of two
such polynomials can in principle be isolated exactly in polynomial time.
This is a plausible polynomial-time route at prime `L`, but it is **not
carried out or verified here**, and exact root isolation in `Q(zeta_L)` is
not implemented.

## 6. The assembled decoder

**Theorem 6.1 (conditional).** Fix `R >= 2` (e.g. `R = 4`). Let `h = L`, `S`
primitive, and let `A` be its pair class. Assume:

(i) `A` can be listed from exact pair data in `T_A` word operations;
(ii) every two distinct elements of `A` are separated by some moment of
order `r <= R`, and `N_tests` such tests are supplied.

Then there is a decoder using

```
n = max( C_pair L (t + log_2(2L)),
         4 L (R^2 alpha^(2R) + alpha^R/6) (t + log_2(2 N_tests)) )
```

reads that returns `S` up to rotation with error at most `2^-t`, at word-RAM
cost

```
O(nL log L + T_A + N_tests * nL).
```

*Proof.* Estimate all pair counts exactly at the sharp rate (`C_pair = 160`
suffices), list `A`, estimate each supplied test by the average of `T_r`
over the `n` reads multiplied by `L` and rounded, and output the unique
element matching all rounded counts. Lemma 4.1 and Bernstein with
`delta = 1/(2L)` give the union bound over `N_tests` tests. The pair step is
`O(nL log L)`, the listing `T_A`, each test `O(L)` per read. QED

**Instantiation.** With `R = 4`, `N_tests = L^{O(1)}` and `T_A = L^{O(1)}`,
the sample count is `O(L(t + log L))`, i.e. the target form
`C L(t + log L)`. With `N_tests = O(1)` and `T_A = O(nL)` the cost is
`O(nL log L)`, the accepted fallback. The target `O(nL)` is not reached:
the pair-statistics step itself is proved at `O(nL log L)` only, and the
moment step multiplies by `N_tests`.

The missing input is a polynomial bound on `T_A` (or a direct polynomial
pair-class lister): §3 and §5 show that non-integral phases defeat the
Galois candidate list, while the census gives no counterexample to small
classes.

## 7. Verifier

`python3 docs/research/verify_506_pair_decoder.py` (standard library only,
exact arithmetic). Recorded output 2026-12-11:

```
[ok] L=7 homometric pair is a genuine pair collision
[ok] L=7 phase ratio eps_1 is non-integral, hence not a root of unity: eps_1=(1/2)z^0+(1/2)z^1+(-1/2)z^2+(1/2)z^5
[ok] L=7 eps_1 has modulus one (numeric): |eps|=1.000000000000
[ok] L=6 collision: every eps_k is integral (a sixth root of unity)
[ok] binary integrality census L=6..14: first non-integral class at L=7: L=6: multi=1 nonint=0 maxden=1; L=7: multi=2 nonint=2 maxden=2; L=8: multi=7 nonint=4 maxden=5; L=9: multi=14 nonint=8 maxden=19; L=10: multi=29 nonint=22 maxden=11; L=11: multi=62 nonint=62 maxden=89; L=12: multi=124 nonint=93 maxden=37; L=13: multi=250 nonint=250 maxden=911; L=14: multi=433 nonint=399 maxden=197
[ok] DNA integrality census L=4..6: every pair class has integral phases
[ok] L=12: the pair is a pair collision, primitive, not rotations
[ok] L=12: the pair has identical triple counts for every offsets/pattern
[ok] L=12: the pair is separated by the quadruple moment at offsets (1,2,4): pattern 0000: 1 vs 0
[ok] L=12: the triple-collision pair also has non-integral phase ratios: k in [3, 9]
[ok] binary census L=6..12: first pair-class triple collision at L=12
[ok] binary census L=6..12: every triple collision is separated by order 4
[ok] DNA census L=4..7: no pair-class triple collision
[ok] binary primitive pair-class census (rotation classes) L=6..20: L=6: max=2; L=7: max=2; L=8: max=2; L=9: max=2; L=10: max=4; L=11: max=2; L=12: max=4; L=13: max=4; L=14: max=4; L=15: max=4; L=16: max=8; L=17: max=4; L=18: max=8; L=19: max=4; L=20: max=12
[ok] L=3 r=3: E[T] = D/L exactly: E[T]=1/3 D/L=1/3
[ok] L=3 r=3: Var(T) <= r^2 alpha^(2r)/L: Var=0.019424 <= 4.103034
[ok] L=4 r=3: E[T] = D/L exactly: E[T]=1/2 D/L=1/2
[ok] L=4 r=3: Var(T) <= r^2 alpha^(2r)/L: Var=0.035588 <= 3.077276
[ok] L=4 r=4: E[T] = D/L exactly: E[T]=1/2 D/L=1/2
[ok] L=4 r=4: Var(T) <= r^2 alpha^(2r)/L: Var=0.059152 <= 6.072561
[ok] Bernstein sample coefficient 4(r^2 alpha^2r + alpha^r/6): r=3: 50.016 L (t+log2(2 N_tests)); r=4: 97.982 L (t+log2(2 N_tests))
[ok] full support => connected bispectrum phase graph (binary primitive L<=10): 1542 words

OK: all pair-class decoder checks passed
```

Finite checks only; they do not prove the all-`L` statements. The `L = 22`
and `L = 24` census values quoted in §3.1 are not part of this script.

## 8. Limitations

- No bound on the pair-class size is proved, and no polynomial-time
  pair-class lister is given for general truths.
- The integrality refutation does not say classes are large; the census is
  finite evidence for the opposite. It only removes the previous argument.
- Triple separation is refuted, but no pair surviving order 4 was found; the
  maximum necessary order is open.
- The decoder of Theorem 6.1 is conditional on `T_A` and on separation; it
  is not a decoder for every primitive truth.
- The pair-statistics theorem is imported at `h = L`; the length selector
  for `h > L` is outside this note. The `h > L` clause of the fetched ledger
  was rejected by its audit and is not used.
- No independent review of this note exists; it is my own analysis. No
  Lean, no uniform 5% theorem, no minimax claim, no `O(nL)` lower bound.

## 9. Ledger

- **Question.** For every primitive truth with `h = L`: are the phase ratios
  `eps_k` roots of unity and is the pair class polynomially bounded; can the
  pair class be listed in polynomial time; are distinct rotation classes
  with the same pair data separated by a triple moment (with an `O(1/L)`
  per-read estimator variance); can the decoder be assembled?
- **Result.** (1) Integrality is **refuted**, first at `L = 7`
  (`eps_1 = (1 + z - z^2 + z^5)/2`). The pair-class bound is open; proved:
  `2^tau(L) L^(tau(L)/2)` in the integral-phase subfamily, singleton in the
  one-occurrence-letter subfamily; census max 12 rotation classes at
  `L = 20` (12, 24 at `L = 22, 24` in scratch). (2) General listing open;
  backtracking in `O(V L)`, the integral-phase lister in
  `O(2^tau L^(2+tau/2) phi^2)` (`O(L^5)` for prime `L`). (3) Triple
  separation is **refuted** at `L = 12`, smallest separating order 4; the
  order-`r` estimator has variance `<= r^2 alpha^(2r)/L` per read; full
  support implies triple separation. (4) Conditional decoder with
  `n = O(L(t + log N_tests))` and cost `O(nL log L + T_A + N_tests nL)`.
- **Epistemic class.** Analytical candidate note with finite exact
  verification. Propositions 2.1, 3.1, 3.2, Lemma 4.1 and Theorems 4.2, 6.1
  (conditional as stated) are proved by hand; the refutations are explicit
  exact witnesses; the census values are finite computations. Imported:
  the pair-statistics theorem at `h = L` (audited), the pair/Fourier identity
  and Galois equivariance (re-derived).
- **Assumptions.** Exactly 5% symmetric substitution; primitive circular
  truth; `h = L`; common read length `L`; `n` iid uniform-start oriented
  reads.
- **Evidence.** `verify_506_pair_decoder.py` output in §7; exact
  `Q(zeta_L)` arithmetic for the phase witnesses; exhaustive binary census
  through `L = 20` and DNA census through `L = 8`.
- **Failed approaches.** The root-of-unity/integrality step fails at
  `L = 7`, so the Galois orbit bound cannot be proved. Universal triple
  separation fails at `L = 12`. A polynomial pair-class lister is not
  obtained; the backtracking has no proved polynomial node bound.
- **Recommended next packet.** Decide whether order 4 always separates (or
  find a surviving pair, e.g. by a C search at `L = 16..20`), and attack the
  pair-class size: either a polynomial bound for primitive classes or an
  explicit family with super-polynomial classes. Then implement the
  prime-`L` univariate lister with exact root isolation, or the
  coloured-turnpike DFS with a proved node bound on a rich subfamily.
- **Branch and commit.** `research/506-s49-bldecode2-20261211`; see the
  branch history for the commit containing this note and the verifier.

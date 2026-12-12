# The `B = L` `(H-List)` gaps: the homometric reduction, the equilateral and count-2 structure, and corrected `U2` at `L = 15,16` (#506)

Status: **research note, partial result, not an audit; independently audited in
[hlist-gaps-audit-506.md](hlist-gaps-audit-506.md)** (the count-2 swap
equality is false as stated: the audit gives an `L = 6` counterexample and
replaces it by a filtered inclusion with the `2^{m-1}` bound, its Theorem 3.4';
the homometric reduction is a size equivalence, not the lister Theorem C needs;
the equilateral reduction and `U2(15) = 43932`, `U2(16) = 168156` are
confirmed). Session 49, 2026-12-12, branch `research/506-s49-hlist2-20261212`,
based on `origin/optimal-noisy` at `d930849`. Exactly `eps = 1/20` symmetric
substitution, `B = L` slice. **`(H-List)` is not proved, no counterexample to it
is found, and Theorem C remains conditional.** What is new here: an exact
reduction of `(H-List)` (up to a factor `L` in the exponent) to the classical
homometric-class problem for subsets of `Z_L`; a proof of the equilateral
count-3 reduction `A'_X = A_X` plus per-orbit multiset preservation; the
explicit swap description of the count-2 case at `Delta = L/2`; and the
corrected `U2` values at `L = 15,16`. No Lean, no manuscript or slide change,
no milestone completion, no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Sources read at their stated statements: the pair-list note
[full-read-bl-pairlist-506.md](full-read-bl-pairlist-506.md) with its audit
[full-read-bl-pairlist-audit-506.md](full-read-bl-pairlist-audit-506.md); the
decoder note [full-read-bl-decoder-506.md](full-read-bl-decoder-506.md) with
[full-read-bl-decoder-audit-506.md](full-read-bl-decoder-audit-506.md) and the
repair note [full-read-bl-decoder-fix-506.md](full-read-bl-decoder-fix-506.md)
with [full-read-bl-decoder-fix-audit-506.md](full-read-bl-decoder-fix-audit-506.md);
[pair-class-decoder-506.md](pair-class-decoder-506.md);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md);
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md).
The second-round repair note `full-read-bl-repairs2-506.md` and its audit
`full-read-bl-repairs2-audit-506.md` are not on `origin/optimal-noisy`; they
were read from their branches at `62462a5` and `79fc217` respectively (not
edited, not merged here).

Companion finite checks:
[verify_506_hlist_gaps.py](verify_506_hlist_gaps.py) (standard library only,
exact integers, no Monte Carlo) and the C census
[verify_506_hlist_gaps_census.c](verify_506_hlist_gaps_census.c) (FKM
primitive-necklace generation; exact integer counts).

Labels: **proved** (argument here), **imported** (proved in an audited note
named), **verified finite** (exact bounded computation, evidence only),
**conjecture** (labelled, unproved), **open**.

## 0. Result

- **Homometric reduction (proved here).** For a word `S` let `P(S)` be its
  pair class (rotation classes with the same labelled pair counts) and for
  `A subset Z_L` let `Hom(A)` be the set of subsets with the same difference
  multiset. Let `M(L) = max_S |P(S)|` and `H(L) = max_A |Hom(A)|`. Then
  (Proposition 2.2, Corollary 2.3)

  ```
  H(L)/L <= M(L) <= H(L)^4 .
  ```

  Hence a polynomial bound for `(H-List)` is equivalent to a polynomial bound
  for homometric classes (the binary subcase was already known, imported
  Proposition 2.3 of the pair-list note; the upper bound by the product over
  the four letter indicators is proved here).
- **`(H-List)` status: open.** No proof and no counterexample. The conjecture
  `H(L) <= L^2` is stated and labelled; it is attained at `L = 24`
  (`H(24) = 576 = 24^2`, from the exact binary census). If it held,
  `(H-List)` would hold with `M(L) <= L^8`.
- **Equilateral count-3 gap (partial, proved reduction).** If `X` occurs at
  `{p,p+L/3,p+2L/3}`, then every pair-class member has, after rotation,
  `A'_X = A_X` and the same multiset of letters on every 3-orbit
  `{x,x+L/3,x+2L/3}` (Theorem 3.3). Hence the pair class is a subset of the
  per-orbit rearrangements, at most `6^(L/3)`, and pair data is an additional
  filter. This is still exponential; it does not close the gap.
- **Count-2 even gap (partial, explicit structure).** For `Delta = L/2` the
  pair-class members with `X` fixed are exactly the words obtained by
  swapping an arbitrary subset of the `L/2 - 1` non-`X` antipodal pairs, and
  the pair class is their set of rotation classes (Theorem 3.4). The bound is
  `<= 2^(L/2-1)`; the audited witnesses have `3,4,6` classes at
  `L = 12,16,18`. No polynomial bound is proved.
- **`U2` (verified finite, corrected).** `U2(15) = 43932` and
  `U2(16) = 168156`, computed with the true `R1` predicate (source `==`
  target) by the C census in this packet. `L = 17..29` is not enumerated:
  the exhaustive census grows by a factor `4` per length and is not cheap.

The decoder consequence is unchanged: Theorem C is still conditional on
`(H-List)`; no list-and-verify step for the two gaps is claimed.

## 1. Setting

`S` is a primitive circular DNA word of length `L` (the slice `B = L`);
`A_b(x) = 1[S_x = b]`, `b in {A,C,G,T}`; a read is a uniform-start length-`L`
window through the substitution channel `K(a,a) = 19/20`,
`K(a,b) = 1/60` (`a != b`). Labelled pair counts and difference multiset:

```
Q_d(a,b) = #{x in Z_L : S_x = a, S_{x+d} = b},
D_A(d)   = #{x in Z_L : x in A, x+d in A}     (A subset Z_L).
```

`D_A` is the autocorrelation of `A`. The pair front end, the moment tests and
the yardstick are imported at the audited statements of the pair-list note
§1.1 and [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md).

**Definition 1.1.** The *pair class* `P(S)` is the set of rotation classes
`[S']` with `Q(S') = Q(S)`. The *homometric class* of `A` is
`Hom(A) = {A' subset Z_L : D_{A'} = D_A}`.

**Imported (pair-list note, proved there).** The pair class is the rank-one
Fourier family `F'(k) = eps_k F(k)`, `|eps_k| = 1` on the support of `F`
(pair-spectrum note, audited). This is used only as context.

## 2. The homometric reduction

### 2.1 Pair class inside a product of homometric classes

**Proposition 2.1 (proved).** Let `S'` be in the pair class of `S`, with letter
indicators `A'_b`. Then `A'_b in Hom(A_b)` for every letter `b`.

*Proof.* `Q_{S'}(b,b) = Q_S(b,b)` because both words have the same labelled
pair counts. But `Q_S(b,b)(d) = #{x : S_x = b, S_{x+d} = b} = D_{A_b}(d)`.
Hence `D_{A'_b} = D_{A_b}`. QED

**Proposition 2.2 (proved).** `|P(S)| <= prod_{b} |Hom(A_b)|`.

*Proof.* `S'` is determined by the four indicators `(A'_b)`, and a rotation
class is a fortiori determined by them. Proposition 2.1 puts each `A'_b` in
the finite set `Hom(A_b)`. The map to the product is injective on classes.
QED

### 2.2 Converse in the binary case (imported)

**Imported (pair-list note Proposition 2.3, audited).** If `S` is binary with
`1`-set `A`, then `P(S)` is in bijection with the translation orbits of
`Hom(A)`.

### 2.3 Equivalence of the polynomial statements

**Corollary 2.3 (proved from Proposition 2.2 and the imported binary case).**
With `M(L) = max_S |P(S)|` and `H(L) = max_{A subset Z_L} |Hom(A)|`,

```
H(L)/L <= M(L) <= H(L)^4 .
```

*Proof.* Upper: Proposition 2.2 and `|Hom(A_b)| <= H(L)`. Lower: choose a
binary word whose `1`-set attains `H(L)`; every translation orbit has size at
most `L`, so `|P(S)| >= H(L)/L`. If the maximizer is imprimitive with period
`p | L`, then every homometric mate is `p`-periodic as well (its Fourier
modulus is supported on multiples of `L/p`), so the class is that of a subset
of `Z_p`; this does not change the polynomial order. QED

**Consequence.** For any fixed `k`, `M(L) <= L^k` for all `L` if and only if
`H(L) <= L^{k'}` for all `L` (with `k' = k+1` in one direction and `k = 4k'`
in the other). Thus the named gaps are not special to pair data: settling
`(H-List)` polynomially is the same problem as bounding homometric classes
polynomially. The product reduction does not itself give a bound.

### 2.4 Product construction and the value at `L = 24`

**Proposition 2.4 (proved).** Let `gcd(L_1,L_2) = 1`, `A_i subset Z_{L_i}`.
Under the CRT identification `Z_{L_1 L_2} = Z_{L_1} x Z_{L_2}`, the set
`A_1 x A_2` has
`D_{A_1 x A_2}(d_1,d_2) = D_{A_1}(d_1) D_{A_2}(d_2)`. Hence
`Hom(A_1 x A_2)` contains `Hom(A_1) x Hom(A_2)` and

```
H(L_1 L_2) >= H(L_1) H(L_2) .
```

*Proof.* A pair of points of the product differs in each coordinate
independently. Distinct pairs of mates give distinct product sets. QED

**Verified finite (census).** The exact binary census gives `H(24) = 576 =
24^2` as sets: the maximum number of rotation classes is `24` at `L = 24`,
all mates of a primitive word are primitive (pair-list audit §5), and each
primitive class has `24` rotations. The values `H(L)` for `L <= 20` from the
exact enumeration in the verifier and the census are

| L | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 24 |
|---|---|---|---|---|---|---|---|---|---|
| `H(L)` (sets) | 12 | 16 | 40 | 48 | 56 | 128 | 144 | 240 | 576 |
| `H(L)/L` (orbits) | 2 | 2 | 4 | 4 | 4 | 8 | 8 | 12 | 24 |

The `L = 6..12` entries are recomputed by the Python verifier; `L = 14..24`
are the exact C enumerations. These are finite computations, not a bound.

**Conjecture 2.5 (labelled, unproved).** `H(L) <= L^2` for every `L >= 2`.

The conjecture is consistent with Proposition 2.4 (a product of extremal
factors again gives `(L_1 L_2)^2`) and is attained at `L = 24`. It is much
stronger than what is proved; only `H(L) <= 2^{O((log L)^2)}` is known in the
integral-phase subfamily (pair-class note Proposition 3.1, imported), and the
`L = 7` non-integral phase shows that subfamily is proper.

**Conditional consequence (labelled).** If Conjecture 2.5 held, then
`M(L) <= L^8` by Corollary 2.3. The repaired `C0` arithmetic of the second
repair note (audit §3) with `M <= L^8` is: `2 N_all <= 9 * 4^9 L^24`, so
`log2(2N_all) < 22 + 24 log2 L`, and with `K = 35`
(`t + 68 + 24(100/69) ln L <= 35(t + ln L)` at `t >= 3`),
`160*17 + 1663*35 = 60925 <= 10^5 = 10^13 * 10^-8`. Thus `C0 = 10^13` would
still suffice. The conditional runtime would contain
`T_sep = O(M 4^9 L^9) = O(L^17)`, polynomial but far from `O(nL)`; the
`O(nL)` list-and-verify target would remain open even then.

## 3. The two named gaps

### 3.1 Count-2 even large `g`

**Imported (pair-list note Theorem 4.2, repaired proof in the second repair
note §2.2, audited §2).** Let `X` occur exactly twice at `p,p+Delta`, put
`g = gcd(Delta,L)`, `n = L/g`. If `n` is even, the kernel is spanned by the
alternating functions on the `g` orbits, at most two coefficient vectors are
admissible per orbit, and `|P(S)| <= 2^g`; the lister costs
`O(L + 2^g g^2)`.

The bound is very loose. For `Delta = L/2` we can describe the class exactly.

**Theorem 3.4 (proved, a specialization of Theorem 4.2).** Let `L = 2m` and
let `X` occur at `p` and `p+m`. For an orbit `{r,r+m}` with letters `a` at `r`
and `a'` at `r+m`, the only two admissible kernel coefficients are `c = 0`
and `c = e_{a'} - e_a`; the second swaps the two letters. Hence, after fixing
the rotation with `X` at `{p,p+m}`, every pair-class member is obtained by
choosing a subset `T` of the `m-1` non-`X` orbits and swapping each pair in
`T`. The pair class is the set of rotation classes of these words, so
`|P(S)| <= 2^(m-1)`.

*Proof.* In the notation of Theorem 4.2 with the particular solution
`P_b = A_b`, the word condition at `r` and `r+m` is
`A(r) + c = e_{a0}`, `A(r+m) - c = e_{a1}` for unit vectors. Subtracting,
`c = e_{a0} - e_a = e_{a'} - e_{a1}`. If `a = a'` then `c = 0`; otherwise
`{a0,a1} = {a,a'}` and `c = e_{a'} - e_a`. The product over the `m-1`
non-`X` orbits is the claimed swap family. QED

**Verified finite.** The witnesses of the audited verifier reproduce pair
classes `3,4,6` at `L = 12,16,18` (Python verifier, exact). The exhaustive
count-2 censuses at `L <= 8` give at most `2` (audit §2), and random words to
`L = 48` have per-orbit at most `2`. These are finite values; the `2^g` bound
is not improved here.

### 3.2 Equilateral count-3

**Theorem 3.3 (proved).** Let `3 | L`, `d = L/3`, and suppose the letter `X`
occurs exactly at `{p,p+d,p+2d}`. Let `S'` be in the pair class of `S`.
Then, after rotating `S'`,

1. the `X`-positions of `S'` are exactly `{p,p+d,p+2d}`;
2. for every `x in Z_d` and every letter `b`, the number of occurrences of
   `b` in `S'` on the 3-orbit `O_x = {x,x+d,x+2d}` equals the number in `S`.

Conversely, a word satisfying 1 and 2 has `A'_{X} - A_X = 0` and
`A'_b - A_b` in the kernel `K_A = {f : f * A_X = 0}` for every `b`; it is in
the pair class exactly when its labelled pair counts equal `Q`.

*Proof.* `A'_{X} in Hom(A_X)` by Proposition 2.1. For three points, Lemma 4.1
of the pair-list note (proved, audited) says the difference multiset determines
the set up to rotation and reflection; the equilateral triple has one gap
multiset `{d,d,d}`, so its homometric class is its rotation class. Rotate
`S'` so `A'_X = A_X`.

For `b != X`, `A^- * A'_b = Q(X,b) = A^- * A_b` (Lemma 1.1), so
`A^- * f_b = 0` with `f_b = A'_b - A_b`. This is
`f_b(x) + f_b(x+d) + f_b(x+2d) = 0` for every `x`. Summing over the positions
of `O_x` gives `0 = sum_{y in O_x} f_b(y) = (# b in S' on O_x) - (# b in S on
O_x)`. That is 2. For `b = X`, `f_X = 0`. The converse is Theorem 3.1 of the
pair-list note: a 0/1 tuple summing to `1` with `f_b` in the kernel and the
parallelism condition is in the pair class, and the exact pair-count check is
equivalent to the parallelism plus the magnitudes. QED

**Consequence (proved).** The number of possible `S'` after the reduction is
at most `prod_x (# distinct permutations of the multiset of S on O_x) <=
6^d = 6^(L/3)`. This improves the kernel count `2^(3z) = 2^(2L)` of the
pair-list note (at `z = 2L/3`) to `2^((log2 6) L/3) = 2^(0.8616... L)`, still
exponential. Pair data is an additional filter; no polynomial bound follows.

**Verified finite.** Exhaustive censuses with `X` at `{0,d,2d}`:

| `L` | alphabet | max rotation classes in a pair class |
|---|---|---|
| 9 | DNA (all fillings) | 1 (Python verifier) |
| 12 | DNA (all fillings) | 2 (C run) |
| 15 | binary | 2 (C run) |
| 18 | binary | 4 (C run) |
| 21 | binary | 3 (C run) |

These are finite computations (exact integer pair counts), not a bound and not
a counterexample. The equilateral case stays open.

## 4. Other open cases

The pair-list note lists multiplicity `>= 4` (and words mixing these cases)
as open. By Corollary 2.3 no separate pair-specific bound can succeed there
unless homometric classes are polynomially bounded. A case with a large
kernel analogous to the equilateral one is `A = (1+x^a)(1+x^b)` (four points
forming a parallelogram, e.g. `{0,b,L/2,L/2+b}`); its kernel is large when
`a = L/2`. No closure is claimed here.

## 5. Corrected `U2` at `L = 15,16`

`U2(L)` is the exact proved remainder `{not R1, no singleton letter}` at
`L < 100` (the classes `(H)`, `H_ACAG^bal`, `NP1-home` are vacuous there), with
the true `R1`: at every vertex of the `k_s`-de Bruijn multigraph
(`k_s = min(9,L)`) at most one non-loop out-edge, counted with multiplicity,
where an edge is a loop iff source `==` target. This is the definition of the
second repair note §1.1 (audited), not the shipped first-symbol helper.

The C census in this packet generates primitive DNA necklaces by FKM, filters
the minimal period, and classifies them. It reproduces the recorded rows
`L = 2..14` of the second repair note exactly (for instance
`U2(14) = 8712`), so the two programs agree on the range where they overlap.
New rows:

```
L  total      R1        sing      nosing     one       nrs     U2
15 71582716   71513968  18444476  53138240   17757804  24816   43932
16 268431360  268156188 55921908  212509452  54449028  107016  168156
```

The Python verifier checks the exact partition `total = R1 + nrs + U2`,
`total = sing + nosing`, and the closed forms for `sing`, `nosing` and `one`
at `L = 14,15,16`. The values `L = 17..29` are **not** enumerated here: FKM
generation at `L = 17` is four times the `L = 16` run (about six minutes) and
each further length multiplies again by four, so `L = 29` is far out of reach
of this exact census; no smarter exact counter for `R1` is implemented.

## 6. Fit with `VERIFY_u` and what remains

The shared certificate interface is Definition V of
[composition3-promise-506.md](composition3-promise-506.md) §3.2: for every
`u >= 3`, `VERIFY_u` is one fixed deterministic `O(nL)` predicate on
`(C, Y_1..Y_n, L)`; a branch returns `ABSTAIN` or `(g,C)` with
`VERIFY_u(C, reads, L) = accept`. A pair-list branch certificate is the tuple
`(L, u, Q, A_1..A_M, (offsets, pattern, exact candidate value, rounded
estimate) for each test)`: `VERIFY_u` checks `Q` against the reads, `A_i`
against `Q` (exact pair-class membership), and the rounded estimates against
the exact candidate count vectors with the union bound over the fixed family
of at most `C(M,2) Q_L` tests. The existing pair-list note §5.1 already
describes this payload. This note does **not** add a new tag or a new
algorithm, because the lister for the two gaps is not proved polynomial.

**What remains, exactly.**

1. A polynomial bound `H(L) <= L^c` for homometric classes (Conjecture 2.5
   would give `c = 2`), or a superpolynomial homometric family (which would
   refute `(H-List)` by Corollary 2.3).
2. A polynomial-time lister for `Hom(A)`, hence for the pair class via the
   product and exact pair-count filter.
3. In the equilateral count-3 case, any polynomial bound on the filtered
   per-orbit rearrangements of Theorem 3.3.
4. In the count-2 even case, any polynomial bound on the swap classes of
   Theorem 3.4.
5. An `O(L log L)` (or `O(L)`) separator search, to restore the `O(nL log L)`
   decoder times; `T_sep = O(M 4^9 L^9)` is the audited obstruction.

No gap is closed, and no counterexample to `(H-List)` is constructed. A failed
construction is not an impossibility proof.

## 7. Finite verifier

`python3 docs/research/verify_506_hlist_gaps.py` (about 8 s, exit 0) prints:

```
[ok] pair class inside the product of the four homometric classes, all DNA words L=5 (max rotation classes 1)
[ok] pair class inside the product of the four homometric classes, all DNA words L=6 (max rotation classes 2)
[ok] binary pair class == translation orbits of the homometric class, all binary words L=6
[ok] binary pair class == translation orbits of the homometric class, all binary words L=7
[ok] binary pair class == translation orbits of the homometric class, all binary words L=8
[ok] equilateral count-3 reduction checked on 65 marked words at L=6
[ok] equilateral census L=9: max pair class is 1 rotation class
[ok] count-2 witness L=12 has 3 rotation classes (per-orbit <= 2)
[ok] count-2 witness L=16 has 4 rotation classes (per-orbit <= 2)
[ok] count-2 witness L=18 has 6 rotation classes (per-orbit <= 2)
[ok] seeded random count-2 samples: per-orbit <= 2, |class| <= 2^g (max class 1)
[ok] homometric census: max class (as sets) at L=6 is 12
[ok] homometric census: max class (as sets) at L=8 is 16
[ok] homometric census: max class (as sets) at L=10 is 40
[ok] homometric census: max class (as sets) at L=12 is 48
[ok] U2 rows L=14,15,16 satisfy the exact partition and closed forms (U2(15)=43932, U2(16)=168156)
OK: all hlist-gaps finite checks passed
```

The C census reproduces `L = 15,16`:

```
cc -O2 docs/research/verify_506_hlist_gaps_census.c -o census
./census 15   # 15 71582716 71513968 18444476 53138240 17757804 24816 43932
./census 16   # 16 268431360 268156188 55921908 212509452 54449028 107016 168156
```

## Ledger

- **Question.** At `B = L`, `eps = 1/20`, can `(H-List)` be proved in the two
  named gaps (equilateral count-3, count-2 even large `g`) and wherever else
  it is open, with an explicit constant and a list-and-verify step fitting
  `VERIFY_u`, so that Theorem C becomes unconditional? And what is `U2` at
  `L = 15..29`?
- **Result.** `(H-List)` is not proved and not refuted. New proved: the
  homometric reduction `H(L)/L <= M(L) <= H(L)^4` (Corollary 2.3), the
  equilateral reduction Theorem 3.3 (same `X`-positions, per-orbit letter
  multisets; at most `6^(L/3)` candidates), the explicit swap description
  Theorem 3.4 for count-2 at `Delta = L/2`, and the CRT product inequality
  Proposition 2.4. Conjecture 2.5 (`H(L) <= L^2`, attained at `L = 24`) is
  labelled. Corrected finite values: `U2(15) = 43932`, `U2(16) = 168156`;
  `L = 17..29` not enumerated (exhaustive cost `4^L`). Theorem C remains
  conditional.
- **Epistemic class.** Analytical research note with exact finite
  verification. Proved here: Propositions 2.1, 2.2, 2.4, Corollary 2.3,
  Theorems 3.3, 3.4. Imported at audited statements: the binary case
  Proposition 2.3, Theorem 4.2 and its repaired proof, Lemma 4.1, the
  `2^{O((log L)^2)}` integral-phase bound. Conjecture: `H(L) <= L^2`.
  Verified finite: the homometric census `L <= 12` (Python), `L = 14..24`
  (C), the equilateral census `L = 9,12,15,18,21`, the count-2 witnesses,
  and `U2` at `L = 15,16`. Open: `(H-List)`, `O(nL)` for every primitive
  truth, `X10'` for `L >= 400`. No Lean, no milestone completion.
- **Assumptions.** Exactly `eps = 1/20`; `B = L` slice with the slice
  promise; primitive circular singleton own-length `L`-spectrum fibre truths;
  `n` iid uniform-start oriented single-strand reads; word RAM; sources at
  their audited statements.
- **Evidence.** §§2-5; `verify_506_hlist_gaps.py` and
  `verify_506_hlist_gaps_census.c`; the exact census tables of the pair-list
  and second repair notes.
- **Failed approaches.** Treating the question as pair-specific: the binary
  subcase is exactly the homometric problem, so no pair-only argument can
  bypass it. Trying to close the equilateral case by the kernel count alone
  (`2^(3z) = 2^(2L)`, or the per-orbit `6^(L/3)` here): both are exponential
  and pair data is the only extra filter. Reading the `2^g` count-2 bound as
  polynomial: `g` can be `L/2` and the witnesses already have class `6` at
  `L = 18`. Reading the `T_sep` worst-case upper bound as a lower bound
  (audited remark).
- **Recommended next packet.** (i) Attack `H(L) <= L^2` (or find a
  superpolynomial homometric family) using the product structure and the
  prime case = cyclic difference sets. (ii) In the equilateral case, bound
  the filtered per-orbit rearrangements, e.g. show that all but `O(1)`
  orbits are forced. (iii) In the count-2 case, bound the swap classes of
  Theorem 3.4. (iv) An `O(L log L)` separator search. (v) If the C census is
  extended, patch `MAXL` and run one length at a time; `L = 17` is about six
  minutes.
- **Branch and commit.** `research/506-s49-hlist2-20261212`, based on
  `origin/optimal-noisy` at `d930849`; this note, the Python verifier and the
  C census are committed here (signed), pushed to origin, not merged.

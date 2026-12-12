# Second repair note for the `B = L` decoder and pair-list notes: the corrected `U2` census, the pair-list proof and runtime repairs, and the `X10'` map at `B = L` (#506)

Status: **research repair note**, not an audit; independently audited in
[full-read-bl-repairs2-audit-506.md](full-read-bl-repairs2-audit-506.md)
(no fatal error; minor remarks: the parenthetical that `R1` forces `h > L`
is false, one recorded-output suffix differs, the phase block's letters are
`C,G`, and the `T_sep` display is an upper bound only). Session 49, 2026-12-12,
branch `research/506-s49-bldrep2-20261212`, based on `origin/optimal-noisy`
at `e9922c3`. It applies exactly the repairs listed by the independent
audits [full-read-bl-decoder-fix-audit-506.md](full-read-bl-decoder-fix-audit-506.md)
and [full-read-bl-pairlist-audit-506.md](full-read-bl-pairlist-audit-506.md),
in one note that supersedes only the statements of §0.2; the audited notes
and their verifiers are **not edited**. It also restates the `X10'`
`(P-complete)` map at `B = L` (§3) after these repairs. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered.
No Lean, no manuscript or slide change, no merge, no GitHub post. It does
**not** complete milestone 2, does not discharge `X10'` for all `L`, and
claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

Sources read at their audited statements: the decoder note
[full-read-bl-decoder-506.md](full-read-bl-decoder-506.md) with
[full-read-bl-decoder-audit-506.md](full-read-bl-decoder-audit-506.md), the
repair note [full-read-bl-decoder-fix-506.md](full-read-bl-decoder-fix-506.md)
with its re-audit, the pair-list note
[full-read-bl-pairlist-506.md](full-read-bl-pairlist-506.md) with its audit,
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md), and
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md).
For the `B = L` map of §3 the accepted branch notes
[short-read-shared-verify-506.md](short-read-shared-verify-506.md) (with
[short-read-shared-verify-audit-506.md](short-read-shared-verify-audit-506.md))
and [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
are also read; §3 says exactly which rows they change.

Companion finite verifier:
[verify_506_full_read_bl_repairs2.py](verify_506_full_read_bl_repairs2.py)
(standard library only; exact integer/`Fraction` arithmetic; no Monte Carlo;
no floating point in any decision). Auxiliary exact census:
[verify_506_full_read_bl_repairs2_census.c](verify_506_full_read_bl_repairs2_census.c)
(two independent enumerations). Recorded outputs are in §4.

Labels: **proved** (argument here), **imported** (proved in an audited note
named), **verified finite** (exact bounded computation, evidence only),
**open**, **conjecture** (labelled, unproved).

## 0. What this note repairs

### 0.1 The audits' verdicts

The re-audit of the decoder repair note
([full-read-bl-decoder-fix-audit-506.md](full-read-bl-decoder-fix-audit-506.md))
passed Theorem U, Theorem C, the title/summary split and the `X10'` map, and
**failed the `U2` values**: the shipped census's `R1` helper is the
first-symbol predicate, not the `R1` of the coverage map, so the displayed
`U2` values are wrong from `L = 10` on.

The audit of the pair-list note
([full-read-bl-pairlist-audit-506.md](full-read-bl-pairlist-audit-506.md))
found: the kernel reduction sound (one-way); the multiplicity `<= 3` bounds
true but the per-orbit proof garbled; the `O(nL log L)` runtime claims of
Theorem 5.2 and Corollary 5.4 overclaimed because `T_sep = O(M 4^9 L^9)` is
omitted; the `C0` check displayed with the unrepaired union bound; the
count-2 kernel block of the verifier not exact; the convolution proof's
symmetry step invalid; and the phase `eps_k` missing from one display.

### 0.2 Superseded statements (the audited notes are not edited)

| Note and statement | Superseded by |
|---|---|
| `full-read-bl-decoder-fix-506.md` §3.2 census table, the consequences `U2 = 0` for `L <= 11` and `U2 = 132,192,1980` at `L = 12,13,14`, and "first nonempty at `L = 12`" | §1 (table §1.3, consequences §1.4) |
| `full-read-bl-decoder-fix-506.md` §5.2 note "`U2` is nonempty ... `U2(12) = 132` ..." and the `U2` references in its §1 summary and §7 | §1.4 and §3 |
| `full-read-bl-decoder-fix-506.md` §6 verifier block B (its `R1` helper) | §1 and the new verifier |
| `full-read-bl-pairlist-506.md` §3 Theorem 3.1 necessity display `\hat A'_b(k) = \hat F_b(k)` | §2.3 |
| `full-read-bl-pairlist-506.md` §4 Theorem 4.2(iii) per-orbit argument | §2.2 |
| `full-read-bl-pairlist-506.md` §5.1 Theorem 5.1 threshold (the `log2(2M)` form) | §2.5 |
| `full-read-bl-pairlist-506.md` §5.2 Theorem 5.2 and Corollary 5.4 runtime sentences | §2.4 |
| `full-read-bl-pairlist-506.md` §6 Theorem 6.1 symmetry step "or by swapping the roles of `u,v`" | §2.6 |
| `full-read-bl-pairlist-506.md` §8 verifier count-2 kernel block | §2.1 |
| `full-read-bl-pairlist-506.md` §0 "equals the number of sets with a given difference multiset" | §2.7 |

Everything else in the audited notes stands as audited, in particular
Theorem U (repaired), Theorem R, the kernel reduction, the exact remainder
formula, and the `C0 = 10^13` statistical constant.

## 1. The `R1` predicate and the corrected `U2` census

### 1.1 `R1` (imported definition)

Let `k_s = min(9,L)` and let `G(S)` be the `k_s`-de Bruijn multigraph of the
circular word `S` (vertices `(k_s-1)`-mers, one edge per position, with
multiplicity). An edge is a **loop** iff its source vertex equals its target
vertex, i.e. iff `v[1:] + a = v` for source `v` and exit letter `a`. `R1` is:
every vertex of `G(S)` has at most one **non-loop** out-edge, counted with
multiplicity ([full-read-dispatch-506.md](full-read-dispatch-506.md) §2,
audited).

**For `L <= 9`, `R1` holds for every primitive truth (proved).** Then
`k_s = L` and the graph of a primitive word is one cycle: every vertex has
out-degree exactly `1`, so there is at most one non-loop edge at every
vertex. (This is also why the whole `U2` discrepancy starts at `L = 10`.)

### 1.2 The shipped census helper is not `R1` (proved)

The helper in `verify_506_full_read_bl_decoder_fix.py` discards an exit `a`
whenever `a == v[0]`. At a vertex `v`, the edge with exit `a = v[0]` has
target `v[1:] + v[0]`. This equals `v` only if `v` is constant (`v = a^{k-1}`);
at every non-constant vertex that edge is **not** a loop, yet the helper
discards it. Hence the helper accepts a strict superset of `R1`.

**Explicit instance (proved, finite).** `S = AAACAACAAC` at `L = 10` is
primitive and has no letter of multiplicity 1 (`A` seven times, `C` three
times). The vertex `v = AACAACAA` has exactly two non-loop exits, `C` (at
position 1) and `A` (at position 4); the helper discards the exit `A`
because `A = v[0]`, and accepts. Since `L < 100` and the `H_ACAG^bal`,
`NP1-home` classes are empty there, `S` lies in the true `U2(10)`. This is
checked exactly by the companion verifier.

### 1.3 Corrected census to `L = 14` (verified finite)

Primitive DNA necklaces, classified by the true `R1` and by letter
multiplicities. Computed by two independent exact C enumerations
(`verify_506_full_read_bl_repairs2_census.c`): FKM/Duval necklace generation
with a minimal-period filter, and enumeration of all `4^L` words with a
period filter (rotation-invariant counts divided by `L`). The two runs agree
at **every** `L <= 14`. The companion Python verifier reproduces every
column exhaustively (FKM) for `L <= 11`.

| `L` | primitive classes | `R1` | has singleton | no singleton | exactly one | not `R1`, singleton | `U2` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 6 | 6 | 6 | 0 | 0 | 0 | 0 |
| 3 | 20 | 20 | 20 | 0 | 12 | 0 | 0 |
| 4 | 60 | 60 | 54 | 6 | 12 | 0 | 0 |
| 5 | 204 | 204 | 180 | 24 | 84 | 0 | 0 |
| 6 | 670 | 670 | 572 | 98 | 252 | 0 | 0 |
| 7 | 2340 | 2340 | 1884 | 456 | 972 | 0 | 0 |
| 8 | 8160 | 8160 | 6228 | 1932 | 3876 | 0 | 0 |
| 9 | 29120 | 29120 | 20324 | 8796 | 14628 | 0 | 0 |
| 10 | 104754 | 104742 | 65196 | 39558 | 51948 | 0 | **12** |
| 11 | 381300 | 381120 | 205836 | 175464 | 175836 | 24 | **156** |
| 12 | 1397740 | 1397224 | 641444 | 756296 | 574740 | 192 | **324** |
| 13 | 5162220 | 5158680 | 1978836 | 3183384 | 1832436 | 1080 | **2460** |
| 14 | 19172790 | 19158654 | 6058428 | 13114362 | 5740188 | 5424 | **8712** |

The columns `total`, `singleton`, `no singleton` and `exactly one` agree
exactly with the closed forms (proved in the decoder repair note and
re-derived in the verifier):

```
primitive classes  = (1/L) sum_{d|L} mu(d) 4^{L/d},
no-singleton       = (h_4(L) - 4^L + sum_{d|L} mu(d) 4^{L/d}) / L,
singleton          = (4^L - h_4(L)) / L,
exactly-one        = 4 h_3(L-1),
```

where `h_q(t)` counts length-`t` words over `q` letters with no letter
occurring exactly once (exact binomial DP). The partition
`total = R1 + (not R1, singleton) + U2` holds in every row; it holds for
*any* `R1` predicate, which is why it did not detect the shipped error.

### 1.4 Consequences and `U2` status (supersedes the old values)

- **Corrected values.** `U2(L) = 0` for `2 <= L <= 9`, and
  `U2(10) = 12`, `U2(11) = 156`, `U2(12) = 324`, `U2(13) = 2460`,
  `U2(14) = 8712`. The exact remainder first becomes nonempty at `L = 10`,
  not `L = 12`.
- **The old values are the first-symbol predicate's.** The shipped column
  `R1 = 1397536, 5161764, 19169130` and `U2 = 132, 192, 1980` at
  `L = 12,13,14` are reproduced by the helper `a == v[0]`; they are not the
  `U2` of the coverage map. (The helper equals the first-symbol predicate on
  every primitive class, checked exhaustively for `L <= 11`.)
- **`U2`'s status.** `U2(L)` is the exact proved remainder of the coverage
  map, *modulo* the alignment work guard and `NP1-home`'s audited restricted
  range (the formula is §3.1 of the decoder repair note, unchanged and
  re-derived). It is nonempty at `L = 10..14` (verified finite, table
  above) and for all large `L` by explicit families (reflection mates
  `L >= 30`, `L != 38`; doubled-marker excursions). No value at
  `L = 15..29` is computed here, and no all-`L` emptiness or nonemptiness
  statement is proved. No `O(nL)` decoder is proved on `U2(L)`; Theorem C
  decodes it conditionally on `(H-List)`.
- **Coverage claims that used the old values.** The summary's "`U2` is
  nonempty" is still true (and stronger); "`U2` is empty for `L <= 11`" is
  false; "`132, 192, 1980`" are superseded; "first nonempty at `L = 12`" is
  superseded. The proper-subclass conclusion for the `h`-correct union is
  only strengthened.

## 2. Pair-list repairs

### 2.1 The count-2 kernel block of the verifier (F1)

**The defect (proved by inspection; the audit found it by comparison with
brute force).** In `verify_506_full_read_bl_pairlist.py`, `kernel_orbits`
builds `R[x][b] = [w_x=b] + [w_{x+Delta}=b]`, which is `Q_{x-p}(X,b)` for
the `X` positions `p, p+Delta`, but the code then treats `0` and `Delta` as
the `X` positions. It also fixes `c_X = 0` while its particular solution
does not satisfy `P_X = A` (the `X`-indicator). Consequently it can return
zero classes for a word with a nonempty pair class: for `w = (0,1,1,2)`,
`X = 1`, `Delta = 1`, it returns `0` against a brute-force `1`; `816/3000`
primitive count-2 words disagree at `L = 6` and `28368/48672` at `L = 8`
(the audit's counts).

**The corrected block (proved).** Fix a particular solution by `P_X = A`
and, for `b != X`, the cyclic recursion `P_b(x + Delta) = R_b(x) - P_b(x)`
(any solution on an even orbit; the kernel coefficient absorbs the
difference). At a position `x_j = r + j Delta` of an orbit,
`A'_b(x_j) = P_b(x_j) + (-1)^j c_b`, so the set of admissible `c` of the
orbit is the intersection over `j` of

```
{ (-1)^j (e_a - P(x_j)) }   with a = X if x_j is an X position,
                                any letter otherwise.
```

Enumerate the product of these sets, rebuild the word, keep the members
whose pair signature equals `Q`, and collect rotation classes. This is the
lister of Theorem 3.1 with the candidate `A' = A`.

**Finite check (verified finite).** Exhaustively for all count-2 words
`L = 4..7` (`180, 720, 3060, 12852` words), the corrected lister equals
brute force; the per-orbit admissible set has size at most `2`; the class
size is at most `2^g` with `g = gcd(Delta,L)`; and it is a singleton when
`L/g` is odd. The witnesses of §5.2 give pair classes `3, 4, 6` at
`L = 12, 16, 18`. On `120` random count-2 words up to `L = 48`: max
per-orbit `2`, every odd-cofactor case a singleton, every fully enumerated
`g <= 6` case at most `2^g`. This replaces the shipped block's evidence.

### 2.2 The per-orbit `<= 2` proof (F3, corrected)

**Theorem 4.2(iii), proof of the per-orbit bound (proved).** Let `X` occur
twice, let `g = gcd(Delta,L)`, `n = L/g` be even, and consider one orbit
`O_r = {r + j Delta : j in Z_n}` with its kernel coefficient
`c = (c_b)_{b in Sigma}`; the word condition at position `j` is
`P(x_j) + (-1)^j c = e_{a_j}` for a letter `a_j` (with the extra requirement
`a_j = X` at an `X` position).

*Case 1: the orbit contains an `X` position.* With `P_X = A`, the
condition at that position is `1 + (-1)^j c_X = 1`, so `c_X = 0`, and for
`b != X` it pins `c_b = -(-1)^j P_b(x_j)`. Hence at most one `c` is
admissible.

*Case 2: the orbit contains no `X` position.* Then every position is
non-`X` and `n >= 2` is even, so two consecutive positions `j, j+1` exist.
Let `c, c', c''` be admissible and let `e_{a_j}, e_{a'_j}, e_{a''_j}` be the
corresponding unit vectors at `j` (and `e_{a_{j+1}}, ...` at `j+1`).
Subtracting two solutions at `j` gives `(-1)^j (c-c') = e_{a_j} - e_{a'_j}`;
at `j+1` the same difference is negated:
`e_{a_{j+1}} - e_{a'_{j+1}} = e_{a'_j} - e_{a_j}`.
If `a_j != a'_j`, matching supports gives `a_{j+1} = a'_j` and
`a'_{j+1} = a_j`; if `a_j = a'_j` then `c = c'`. Suppose three admissible
values are pairwise distinct. Then `a_j, a'_j, a''_j` are pairwise distinct
at every `j` (if two coincided the corresponding `c`'s would coincide), and
the support matching applied to `(c,c')` and to `(c,c'')` gives
`a_{j+1} = a'_j` and `a_{j+1} = a''_j`, so `a'_j = a''_j`, a contradiction.
Hence at most two admissible values per orbit.

The `X` position of Case 1 exists in exactly one orbit (the orbit of `p`,
which contains `p + Delta`). This is the corrected
argument; the audited note's sentence "forcing `a = a''`, a contradiction"
had the signs mixed up. The conclusion `|pair class| <= 2^g` follows by the
product over the `g` orbits, and the lister is the one of §2.1.

### 2.3 The phase in Theorem 3.1 (F8)

**Corrected display (proved).** In the necessity proof of Theorem 3.1, at a
frequency `k` with `\hat A'(k) != 0`, the letter equation
`conj(\hat A'(k)) \hat A'_b(k) = conj(\hat F_X(k)) \hat F_b(k)` gives

```
\hat A'_b(k) = eps_k \hat F_b(k),     eps_k = \hat A'(k) / \hat F_X(k),
```

and `|eps_k| = 1` because `|\hat A'| = |\hat F_X|` (both are the Fourier
modulus of the autocorrelation `Q(X,X)`). The audited display
`\hat A'_b(k) = \hat F_b(k)` omitted `eps_k`. The conclusion ("pair data
holds there automatically") is unchanged, because the pair data is
`conj(\hat A'_a)\hat A'_b = conj(\hat F_a)\hat F_b` either way.

**Finite check (verified finite).** For the `L = 30` reflection mates and
`X = C`: the autocorrelation equality holds exactly;
`A'_b * F_X = A' * F_b` holds in `Z[x]/(x^L-1)` for every letter `b`
(equivalently the corrected display with the unit phase); and the
uncorrected display fails for `b = A, G`.

### 2.4 Theorem 5.2 and Corollary 5.4 restated with `T_sep` (F2)

The audited note's Theorem 5.1 already contains
`T_sep <= M sum_{r=3}^{9} 4^r L^r = O(M 4^9 L^9)` in its time bound, but
Theorem 5.2 and Corollary 5.4 claimed `O(nL log L)` for cases with
`M >= 2`. At the sharp scale `n = Theta(N*) = O(L(t + ln L))`,
`nL log L = O(L^2 (ln L)^2)`, while `T_sep >= 4^9 L^9` for any `M >= 1`
(checked exactly at `L = 1600` in the verifier: `4^9 L^9 = 1.8 x 10^34`
against `nL log2 L <= 5.9 x 10^25` for `n <= C0 * 15000 L(t + ln L)`).
The `O(nL log L)` claims for cases with separator tests are therefore
**withdrawn**.

**Theorem 5.2 (restated).** The pair class is listable with the stated
`T_A` and `M` in each case:

- (a) `m_X = 1` for some letter: `M = 1`, `T_A = O(L)` (read-off; the
  **repaired** Theorem U of
  [full-read-bl-decoder-fix-506.md](full-read-bl-decoder-fix-506.md) §2.2,
  "at least one singleton", not the written one);
- (b) `m_X = 2` with `n = L/gcd(Delta,L)` odd: `M = 1`, `T_A = O(L)`;
- (c) `m_X = 2` with `g = gcd(Delta,L) <= 5 log2 L`: `M <= 2^g <= L^5`,
  `T_A = O(L + 2^g g^2)`;
- (d) `m_X = 3` with no equilateral candidate: `M <= 2`,
  `T_A = O(L log L)` (FFT inverse transform per candidate; `O(L^2)` direct).

Consequently the decoder of Theorem 5.1, with the repaired union bound of
§2.5, succeeds with `C0 = 10^13` at `n >= C0 N*(L,L,delta)`, with worst-case
times

```
(a),(b):  O(nL log L)                    (M = 1, no separator test)
(c):      O(nL log L + 2^g g^2 + M 4^9 L^9 + M nL)   (polynomial)
(d):      O(nL log L + L^9)
```

and not `O(nL log L)` in (c), (d) (nor in (c) for `g = O(1)`).

**Corollary 5.4 (restated).** Let `L >= 30` and let `S` be a three-marker
word with distinct gaps `(g1,g2,g3)`, each `>= 9`, no `g_i = L/2`, `S'` the
opposite orientation. Then `S` is decoded at `C0 = 10^13` with `M <= 2` and
at most one separating moment of order `<= 9`, in worst-case time
`O(nL log L + L^9)` (not `O(nL log L)`). This covers the `Theta(L^2)`
reflection-mate subfamily of `U2(L)`.

### 2.5 The `C0` arithmetic with the repaired union bound (F4)

The audited note's Theorem 5.1 restates the threshold with `log2(2M)`.
The decoder audit's repair replaces it by the fixed family of all possible
tests, `N_all = C(M,2) Q_L`, `Q_L = sum_{r=1}^9 4^r L^{r-1}` (Theorem C of
the decoder repair note, proved). Then, for `M <= L^k`:

```
2 N_all <= 9 * 4^9 L^{2k+8} < 2^22 L^{2k+8},
log2(2N_all) < 22 + (2k+8) log2 L <= 22 + (2k+8)(100/69) ln L.
```

At `k = 5` (`M <= L^5`, case (c)): `log2(2N_all) < 22 + 18 log2 L`. With
`u = t + 44`, `t >= 3`, `ln L >= ln 2 >= 69/100`:

```
68 <= 26 t + (63/69) ln L      (so t + 46 + 22 + 18(100/69) ln L <= 27(t + ln L)),
47 <= 16 t + (16 - 100/69) ln L (so 160(t + 47 + (100/69) ln L) <= 160*17 (t + ln L)),
160*17 + C(9)*27 < 160*17 + 1663*27 = 47621 <= 10^5 = 10^13 * 10^-8.
```

Using `N* >= 10^-8 L(t + ln L)` and `2^44 >= 10^13`, `C0 = 10^13` still
suffices. For Corollary 5.4 (`M <= 2`), `2N_all = 2Q_L <= 18*4^9 L^8 <
2^23 L^8`, so `log2(2N_all) < 23 + 8 log2 L`, the exact analogue at
`K = 25` holds, and `160*17 + 1663*25 = 44295 <= 10^5`. The old displayed
check `160*17 + 1663*16 = 29328 <= 3*10^4` is numerically true but charges
only `log2(2M)`; it is superseded, not wrong arithmetic. For `M = 1` no
test is needed (`N_all = 0`) and the threshold term is read as `0`, as the
decoder re-audit remarks.

### 2.6 The convolution reduction: second run instead of symmetry (F5)

**Theorem 6.1 (proof repaired).** With `S = s(u) * s(reverse(v))` of
length `2N`, `Q_d(A,G) = (u*v)(2N-1-d)` for `d in [N, 2N-1]`, so one run
gives `z = 2N-1-d` in `[0, N-1]` (`d = 2N-1, ..., N`). The audited proof
then said the remaining values follow "by symmetry `u*v = v*u`". That step
is false: `u = v = [1,0]` gives `(u*v)(0) = 1 != (u*v)(2) = 0`. The repair
is a **second run on the reversed vectors**: run the same construction on
`(reverse(u), reverse(v))`. Then

```
(reverse(u) * reverse(v))(w) = (u*v)(2N-2-w),
```

so with `w = 2N-1-d`, `d in [N,2N-1]`, the second run gives
`(u*v)(z)` for `z = d-1` in `[N-1, 2N-2]`. The forward run covers
`[0, N-1]`, so the union is `[0, 2N-2]`: all values, with two runs.

**Finite check (verified finite).** For 20 random pairs `u, v` of length
`N in {3,...,7}`, both runs are performed and every convolution value is
recovered exactly; the symmetry counterexample is checked.

### 2.7 Minor restatements (F6, F7)

- Case (a) of Theorem 5.2 cites the **repaired** Theorem U ("at least one
  letter of multiplicity 1, choose any"), not the written "exactly one".
- §0 of the audited note says a binary pair class "equals the number of
  sets with a given difference multiset"; it is the number of **translation
  orbits** of such sets (Proposition 2.3 of that note already states it
  correctly).

## 3. The `X10'` `(P-complete)` map at `B = L`, restated

### 3.1 The interface (source fact)

`X10'` is Definition P of
[composition3-promise-506.md](composition3-promise-506.md) §3.2 with
`H_10 = {S in C_506 : |S| = L}`. At `B = L`, the condition `B >= |S|`
forces `|S| = L`, and `(P-complete)` asks that one branch `out_10`, for every
`S in H_10`, every integer `u >= 3` and every `n >= N_10(L,L,u)` with
`N_10 <= c_10 N*(L,L,2^-u)`, returns a `VERIFY_u`-accepted certificate for
a rotation of `S` with probability `>= 1 - 2^-u`, in worst-case `O(nL)`
word-RAM work. `(P-sound)` is the separate clause over all truths `|S| <= B`.

### 3.2 The map (each row at its cited status)

"`h`-correct" means the estimator returns `[S]` with the stated probability
but supplies no `VERIFY_u` certificate; it is not `(P-complete)`.

| Class at `B = L` | Method / source | Time | Reads | Verified certificate? | Status |
|---|---|---|---|---|---|
| all truths, `L < 400` | `SHORT` tag 10 of the extended shared verifier ([short-read-shared-verify-506.md](short-read-shared-verify-506.md), audited PASS with local repairs) | `O(nL)` | `c_q N*`, `c_q = 2^4140`; `C_0 = 2^4096` | **yes** (one fixed `VERIFY_u`, tag 10) | imported audited; covers `R0` at `B = L` |
| `H_V union H_ACAG^bal` | shared-verifier selector, `V` tag 9 + ACAG tag 7 ([shared-verify-composition-506.md](shared-verify-composition-506.md) Cor. 4.5, audited) | `O(nL)` | `C_BL N*`, `C_BL = 3 x 10^14` | **yes** (one fixed `VERIFY_u`) | imported audited; proper subclass |
| all primitive, `L <= 9` | `L`-mer spectrum | `O(nL)` | `14000 L(t+ln L)` | no | imported audited (`h`-correct); subsumed by the `L < 400` row at `B = L` |
| `R1` | Euler | `O(nL)` | `14000 L(u+ln L)` | no | imported audited (`h`-correct) |
| `(H)`, `L >= 100` | alignment | `O(nL)`* | `500(t+ln L)` | no | imported audited; *work guard needs the sum hypothesis; not `(P-sound)` as used |
| `H_ACAG^bal`, `L >= 1600` | blocks | `O(nL)` | `24000 L(t+ln L)` | yes in the shared composition | imported audited |
| `NP1-home`, `L >= 2000` | folding | `O(nL)` | `350 L(u+ln L)`, `C0 = 7000`, `c_q = 3.5 x 10^10` | no | imported audited at `s <= 16L-3`; `(P-sound)` outside open |
| letter of multiplicity 1, any `L` | pair read-off (repaired Theorem U, [full-read-bl-decoder-fix-506.md](full-read-bl-decoder-fix-506.md) §2.2) | `O(nL log L)` | `160 L(u+1+log2(2L))`; `C0 = 10^13` | no | proved (decoder repair note); covers all multi-singleton words |
| pair-list (a),(b) | Theorem 5.2 restated | `O(nL log L)` | `C0 N*`, `C0 = 10^13` | no | proved modulo imports |
| pair-list (c),(d) | Theorem 5.2 restated | `O(nL log L + T_A + M 4^9 L^9 + M nL)` | `C0 = 10^13` | no | proved modulo imports; not `O(nL log L)` |
| full pair list | Theorem C, conditional | `O(nL log L + T_A + T_sep + M nL)` | `C0(k,R) N*` under `M <= L^k` | no | conditional on `(H-List)` |
| all of `H_10`, `L >= 400` outside the rows above | — | `O(nL)` not known | `c_10 N*` not known | **not supplied** | **open** |

Notes, each at its stated level:

- **`(P-sound)` at `B = L`.** It is available from the dense branch `G*`
  with `C0 = 2^42` ([full-read-bl-certificate-506.md](full-read-bl-certificate-506.md)
  Theorem 3.3, audited; the `G*` soundness clause is over all truths). So
  the missing half of `X10'` for `L >= 400` is completeness at the sharp
  scale, not soundness.
- **`H_V` at `B = L`.** The shared-verify audit's parenthetical that only the
  `{L <= 9}` part of `H_V` contributes at `B = L` rests on "`R1` forces
  `h > L`". That implication is false: at `L = 10`, `104742` of the `104754`
  primitive classes are `R1` (§1.3), and an explicit primitive `L = 100`
  truth with `R1` and `(H)` is checked in the verifier (at `h = L` the
  singleton spectrum fibre is automatic, so it is in `C_506`). The `V` row
  at `B = L` is `H_V cap {|S| = L}` at its audited scope; `C_BL` is
  unaffected.
- **Integer ceiling.** `N*` is an infimum over real `n` while `N_A` is an
  integer read count, so the composition proves `N_A <= ceil(C N*) <=
  (C+1) N*` because `N* >= 1` (shared-verify audit; the constants are
  absolute either way).
- **Constants.** `4 G_=/c_= = 4 x 10^13 <= 3 x 10^14 = C_BL`,
  `125 * 2.4 x 10^12 = 3 x 10^14`, `125 * 2 x 10^12 = 2.5 x 10^14 <= C_BL`,
  and `350/10^-8 = 3.5 x 10^10 = c_q` are checked exactly. (The `V` branch's
  source display `u+1+ln L <= (5/4)(u+ln L)` is loose at `u = 3, L = 2`, but
  `c_V = 2 x 10^12` is true: `14000(u+1+ln L) <= 20000(u+ln L)` because
  `u+ln L >= 7/3`; shared-verify audit.)
- **Not used from the composition audits.** The composition3 audit's
  corrections (same-length `(US)` at `k* = 1` is `2 lambda^2/h^2`; a `4^B`
  union bound costs `2B` in the exponent) concern the yardstick routes,
  which Theorem 3.1'' does not use (only `X5` items 1-4; Proposition
  5.1''). They do not change the `B = L` map.
- **Near-periodic.** `C = 350`, `C_0 = 7000`, `c_q = 3.5 x 10^10` are the
  values of [near-periodic-final-506.md](near-periodic-final-506.md) at
  its audited restricted range; the `R2` concentration/bias control under
  selection stays an open obligation of that route
  ([near-periodic-decline-506.md](near-periodic-decline-506.md) §4).
- **`U2`.** With the corrected census, `U2` is nonempty from `L = 10`, so
  the `h`-correct union is a proper subclass of `H_10` by an even wider
  margin than recorded (§1.4).

### 3.3 What the repairs changed in the map

1. The `U2` row and every consequence: true values `12, 156, 324, 2460,
   8712` at `L = 10..14`, nonempty from `L = 10` (§1).
2. The unique-letter row: it covers every word with **at least one**
   singleton letter, including the multi-singleton words (§2.4, citing the
   repaired Theorem U).
3. The pair-list rows: `T_sep = O(M 4^9 L^9)` is included, and the `C0`
   arithmetic uses the fixed test family `N_all` (§2.4, §2.5).
4. The `L < 400` row: added from the accepted short-read shared-verify note,
   which proves `(P-complete)` and `(P-sound)` for `R0`-`R3` at `L < 400`
   under tag 10. `X10'` is therefore discharged at `B = L` for `L < 400`,
   and remains open for `L >= 400` outside the subclasses above.
5. The `H_V` slice parenthetical: corrected as above.

### 3.4 Exact reading

**Unconditional, verified certificates at `B = L`:** all truths for
`L < 400` (`SHORT`), and `H_V union H_ACAG^bal` (the `V`/ACAG selector).
**Unconditional, `h`-correct only:** the spectrum, `R1`, `(H)` (work
guard), `H_ACAG^bal`, `NP1-home`, unique-letter and pair-list (a)-(d) rows.
**Conditional on `(H-List)`:** Theorem C for the whole pair class.
**Open:** `X10'` `(P-complete)` for `L >= 400` outside the listed
subclasses, and `(P-sound)` for any branch other than the `G*` soundness
clause. No milestone completion is claimed.

## 4. Finite verifier

`python3 docs/research/verify_506_full_read_bl_repairs2.py` (standard
library only; exact integer/`Fraction` arithmetic; no Monte Carlo, no
floating point in any decision). It checks: the `R1` predicate and the
`AAACAACAAC` instance; the exhaustive FKM census to `L = 11` against the
recorded table; the closed forms and the partition to `L = 14`; the
corrected `U2` values; explicit `U2` members; the corrected count-2 lister
against brute force, the per-orbit bound, `2^g` and the odd-cofactor
singleton property, the witnesses and random words; the phase identity and
the failure of the uncorrected display; the `T_sep`, `N_all` and `C0`
arithmetic for Theorem 5.2 and Corollary 5.4; the `C_BL`, `c_q` and `SHORT`
constants; the `H_V` slice example; and the convolution second run.

Recorded output 2026-12-12, exit 0 (about 36 s):

```
[ok] L=10 word AAACAACAAC is primitive with no singleton (exact)
[ok] AAACAACAAC is NOT R1 by source == target (a vertex has two non-loop exits) (exact)
[ok] the shipped first-symbol predicate accepts AAACAACAAC (exact)
[ok] AAACAACAAC lies in U2(10) (H, H_ACAG, NP1 vacuous at L<100) (exact)
[ok] exhaustive FKM census with the true R1 reproduces the recorded C columns for every L <= 11 (exact)
[ok] L<=14 census: total, singleton, no-singleton and exactly-one columns equal the independent closed forms (exact)
[ok] L<=14 census: total = R1 + (not R1, singleton) + U2 and total = singleton + no singleton (exact partition)
[ok] U2 = 0 at L=2..9 and 12, 156, 324, 2460, 8712 at L=10..14 (not 0,0,132,192,1980) (exact census)
[ok] the shipped first-symbol test accepts every primitive class L<=11 (its R1 column is the total), so its U2 is 0 there (exact)
[ok] recorded shipped R1/U2 at L=12..14 are 1397536/132, 5161764/192, 19169130/1980 (the old values, superseded)
[ok] reflection mate L=30: not R1, no singleton, not (H), so in U2 (exact)
[ok] ceil(ln 100) = 5 exactly (e > 2.7183, e < 2.72)
[ok] explicit primitive L=100 truth with R1 and (H) (h=L gives the singleton spectrum fibre, so it is in C_506): H_V is not confined to the L<=9 part at B=L ("R1 forces h > L" is false) (exact finite)
[ok] corrected count-2 kernel lister == brute force for all count-2 words L=4 (180 words, max class 1, max per-orbit 2; per-orbit <= 2, |class| <= 2^g, odd cofactor singleton) (exact exhaustive)
[ok] corrected count-2 kernel lister == brute force for all count-2 words L=5 (720 words, max class 1, max per-orbit 1; per-orbit <= 2, |class| <= 2^g, odd cofactor singleton) (exact exhaustive)
[ok] corrected count-2 kernel lister == brute force for all count-2 words L=6 (3060 words, max class 1, max per-orbit 2; per-orbit <= 2, |class| <= 2^g, odd cofactor singleton) (exact exhaustive)
[ok] corrected count-2 kernel lister == brute force for all count-2 words L=7 (12852 words, max class 1, max per-orbit 1; per-orbit <= 2, |class| <= 2^g, odd cofactor singleton) (exact exhaustive)
[ok] count-2 witness L=12 has pair class 3 (exact)
[ok] count-2 witness L=16 has pair class 4 (exact)
[ok] count-2 witness L=18 has pair class 6 (exact)
[ok] random count-2 words L<=48: 120 checked, max per-orbit 2, odd-cofactor singletons 69, full enumerations g<=6 48 all <= 2^g (exact)
[ok] L=30 reflection mates have equal pair data and are distinct rotation classes (exact)
[ok] L=30 mates: |hat A'| = |hat F_X| (equal autocorrelation), so every phase eps_k = hat A'/hat F_X has |eps_k| = 1 (exact)
[ok] L=30 mates: hat A'_b = eps_k hat F_b for every letter b, checked exactly as A'_b * F_X = A' * F_b in Z[x]/(x^L-1) (exact)
[ok] L=30 mates: the uncorrected display hat A'_b = hat F_b fails for b=A,G (the phase eps_k is not 1) (exact)
[ok] C(9) = 1662.044615 in (1662,1663) (exact)
[ok] T_sep <= M sum_{r=3}^9 4^r L^r <= (4/3) M 4^9 L^9 = O(M 4^9 L^9) for sample L (exact)
[ok] M <= L^5: 2 N_all <= 9*4^9 L^18 < 2^22 L^18, hence log2(2N_all) < 22 + 18 log2 L (exact integers)
[ok] K=27: 68 <= 26t + (27 - 1800/69) ln L at t=3, ln L >= 69/100, so t+46+22+18(100/69)lnL <= 27(t+lnL) (exact)
[ok] K=17: 47 <= 16t + (16 - 100/69) ln L, so 160(t+47+(100/69)lnL) <= 160*17(t+lnL) (exact)
[ok] 160*17 + 1663*27 = 47621 <= 10^5, and 10^5 = 10^13 * 10^-8, so C0 = 10^13 suffices with T_sep (exact)
[ok] 2^44 >= 10^13 (u = t+44 gives delta/C0)
[ok] M <= 2: 2 N_all = 2 Q_L <= 18*4^9 L^8 < 2^23 L^8, hence log2(2N_all) < 23 + 8 log2 L (exact integers)
[ok] K=25: 69 <= 24t + (25 - 800/69) ln L at t=3, ln L >= 69/100 (exact)
[ok] 160*17 + 1663*25 = 44295 <= 10^5, so C0 = 10^13 also suffices for Corollary 5.4
[ok] the audited note's displayed old check 160*17 + 1663*16 = 29328 <= 3*10^4 is still true but charges only log2(2M), not the fixed test family (superseded)
[ok] at L=1600, T_sep >= 4^9 L^9 = 1.801e+34 > nL log2 L <= 5.914e+25 for n <= C0*15000 L(t+lnL), so O(nL log L) is not the right runtime
[ok] C_BL = 3e14: 4 G_=/c_ = 4e13, 125*2.4e12 = 3e14 and 125*2e12 = 2.5e14 are all <= C_BL (exact)
[ok] near-periodic: 350/1e-8 = 3.5e10 = c_q (exact)
[ok] SHORT tag: 125*2^4140 <= 2^4148 <= 2^4149 = C (exact integers)
[ok] convolution: forward run covers z in [0,N-1], the second run on reversed vectors covers z in [N-1,2N-2]; all values agree for 20 random u,v (exact)
[ok] the "by symmetry u*v = v*u" step is false: u=v=[1,0] gives (u*v)(0)=1 != (u*v)(2)=0 (exact)
OK: all B=L repairs2 checks passed
```

The census program is separate and exact:

```
cc -O2 docs/research/verify_506_full_read_bl_repairs2_census.c -o census
./census fkm 14
./census exhaustive 14
```

Both modes print the same seven-column rows for `L = 2..14` (§1.3); the
`fkm` run takes about 13 s, the `exhaustive` run about 3 min 20 s.

## 5. Limitations

- The census is a finite computation to `L = 14`; it proves no all-`L`
  statement. `U2` at `L >= 15` is not enumerated, and nonemptiness there is
  known only from the explicit families for large `L`.
- `(H-List)` is open; the polynomial pair-class bound is a labelled
  conjecture. The kernel bound `2^(3z)` is exponential in general, and the
  equilateral count-3 case and the count-2 even case with large `g` remain
  the explicit gaps. The general lister is not independently implemented
  here (or in the audited note): only its counting argument and the
  count-2 specialised lister of §2.1 are checked.
- `O(nL)` for every primitive truth (all-lag pair correlation) is open and
  not refuted; Theorem 6.1 is a one-way reduction, not a lower bound.
- `X10'` `(P-complete)` remains open for `L >= 400` outside the listed
  subclasses; `(P-sound)` outside the `G*` clause is open.
- The `H_V` slice correction is a definitional reading plus a finite `L = 100`
  instance; it changes no constant and no audited theorem.
- Theorem U's slice-soundness is only on `|S| = L`; full `(P-sound)` against
  `|S| > L` is open.
- No Lean, no manuscript change, no milestone completion, no general lower
  bound. Exactly `eps = 1/20`.

## Ledger

- **Question.** Do the repairs demanded by the two independent audits of the
  `B = L` decoder repair note and the pair-list note go through, namely: the
  census `R1` by `source == target` with the `U2` values recomputed and the
  `U2` status restated; the count-2 verifier block fixed; the per-orbit
  proof corrected; Theorem 5.2 and Corollary 5.4 restated with
  `T_sep = O(M 4^9 L^9)`; the `C0` arithmetic redone for the repaired union
  bound; the phase `eps_k F_b(k)` corrected; the convolution symmetry step
  replaced by a second run; and the `X10'` `(P-complete)` map at `B = L`
  restated?
- **Result.** Yes. The true `U2` is `0` for `L <= 9` and
  `12, 156, 324, 2460, 8712` at `L = 10..14` (two independent exact C
  enumerations agreeing, Python exhaustive to `L = 11`), so it is nonempty
  from `L = 10`; the old `132, 192, 1980` are the first-symbol predicate's
  values. The corrected count-2 lister matches brute force for all count-2
  words `L = 4..7`, with at most two admissible values per orbit (the
  corrected proof), `|pair class| <= 2^g`, and the odd-cofactor singleton
  property; the `L = 30` reflection mates satisfy the corrected phase
  display and refute the uncorrected one. `T_sep` is included: `C0 = 10^13`
  survives (`160*17 + 1663*27 = 47621 <= 10^5`), but the `O(nL log L)`
  runtime claims of Theorem 5.2(c),(d) and Corollary 5.4 are withdrawn
  (`O(nL log L + T_sep)`); cases (a),(b) keep `O(nL log L)`. The convolution
  values are all recovered by a second run on reversed vectors. The `X10'`
  map at `B = L` now records verified certificates for `L < 400` and
  `H_V union H_ACAG^bal`, `h`-correct rows for the rest, and `X10'` still
  open for `L >= 400` outside them.
- **Epistemic class.** Research repair note with exact finite verification.
  Proofs here: the `R1`-predicate discrepancy, the corrected per-orbit
  argument, the phase display, the convolution second run, the `C0`
  arithmetic, and the `H_V` slice reading. Verified finite: the `L <= 14`
  census (two C algorithms), the count-2 census `L <= 7`, random count-2 to
  `L = 48`, the witnesses, the phase identity at `L = 30`, the convolution
  embedding. Imported audited: the coverage map, the branch statements,
  Theorem C's fixed-family repair, `N*` bounds. Conjecture/imported
  conjecture: `(H-List)` and its polynomial pair-class bound. Open:
  `O(nL)` all-lag, `X10'` for `L >= 400`.
- **Assumptions.** Exactly `eps = 1/20`; the `B = L` slice with the slice
  promise; primitive circular singleton own-length `L`-spectrum fibre
  truths; `n` iid uniform-start oriented single-strand reads; imported
  audited statements at their audited scope; the audited notes read from the
  branch without editing.
- **Evidence.** §§1-3; the census program and the verifier of §4 with its
  recorded output; the two audited notes and their audits.
- **Failed approaches.** Trusting the partition identity to validate the
  census (it holds for any `R1` predicate). Treating `a == v[0]` as the loop
  test. The audited note's per-orbit sign argument. The "by symmetry
  `u*v = v*u`" step. Charging the adaptive tests as `log2(2M)`. Claiming
  `O(nL log L)` for the decoder when `T_sep` dominates. Fixing `c_X = 0`
  while not imposing `P_X = A`. Reading `R1` as forcing `h > L`.
- **Recommended next packet.** (i) Enumerate `U2` at `L = 15..29` (or beyond)
  with the corrected predicate to see whether it stays nonempty. (ii) Attack
  `(H-List)` in the two explicit gaps (equilateral count-3, count-2 even with
  large `g`). (iii) Find an `O(L log L)` separator search, which would
  restore the `O(nL log L)` decoder times. (iv) `X10'` `(P-complete)` for
  `L >= 400`. (v) Re-audit this note's changed statements only.
- **Branch and commit.** `research/506-s49-bldrep2-20261212`, based on
  `origin/optimal-noisy` at `e9922c3`; this note, the verifier and the
  census program are committed on it (signed) and pushed to origin. Not
  merged.

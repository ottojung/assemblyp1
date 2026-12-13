# Ordered whole-read decoding at `h = L`: the `C`-anchor comparison closes the mirror family on the slice (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note, new result proved here; not independently audited.**
Session 50, 2026-12-13, branch `research/506-s50-x10asym-20261213`, based on
`origin/optimal-noisy` at `43f4c811`, with
`origin/research/506-s50-x10whole-20261213` (`c7d88ec3`, **unaudited**) merged
first in a signed merge commit so that it can be cited as unaudited context.
This is **Goal B** of the packet: an explicit `O(nL)` whole-read decoder on an
explicit subfamily, with an explicit constant, `(P-complete)` and slice
`(P-sound)` proved, plus a precise statement of what is left. **Goal A** (all of
one open piece) is **not** achieved. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered. No Lean, no manuscript change,
no milestone completion, no general lower bound.

Companion finite verifier:
[`verify_506_x10_asym_decoder.py`](verify_506_x10_asym_decoder.py) (standard
library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no
randomness; no floating point in any decision; about ten seconds). Recorded
output is in Section 10.

Labels: **proved here** (argument in this note), **imported audited** (proved in
a named independently audited note, at that scope), **verified finite** (exact
bounded computation; evidence for the listed instances only), **context**
(named, not used in a proof), **open**, **conjecture** (labelled).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^{-1}` (`M(a,a) = 59/56`, `M(a,b) = -1/56`), `lambda = 14/15`,
`L >= 2`, `u >= 3` an integer, and `C_506 = C_506(L)`, `H_10`, `N*`,
Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2,
3.2 (imported audited). `[S]` is the rotation class of the circular word `S`,
`rev` is reversal.

**The family.** For `m >= 67`, `L = 6m`, define the two circular words by
their `C`-position sets,

```
S_m :  C at {0, m, 4m}          (gaps m, 3m, 2m)
T_m :  C at {2m, 3m, 5m}        (gaps m, 2m, 3m)
```

and all other positions `A`. `T_m` is a rotation of `rev S_m` (Section 2.3).
Let `H_q` be the union of the rotation classes, `H_q = union_{m >= 67} ([S_m] u [T_m])`.

**The statistic.** For a word `g` with three `C`'s at cyclic gaps `(g1, g2, g3)`
and a read `y` of length `L`, put

```
F_g(y) = #{x in Z_L : y_x = y_{x+g1} = y_{x+g1+g2} = C},
Z(y)   = F_g(y) - F_g'(y),      g' = the other cyclic order (g1, g3, g2).
```

`F_g` is an ordered (orientation-sensitive) fixed-offset statistic, `O(L)` per
read. It is the `C`-position histogram of the packet, reduced to its sharpest
form: an anchored three-point comparison.

**- Theorem 6.1 (`(P-complete)` on `H_q`; proved here).** There is an explicit
deterministic branch `out_A` (Section 3.2), length-blind, worst-case `O(nL)`
word-RAM, such that for every `S in H_q`, every `B >= |S|`, every `u >= 3` and
every

```
n >= N_q(B,L,u) := 10^5 L (u + ln L)
```

`out_A` returns a `VERIFY_u`-accepted certificate for a rotation of `S` with
probability at least `1 - 2^-u`; and `N_q(B,L,u) <= 10^13 N*(B,L,2^-u)`
uniformly in `B >= L`.

**- Theorem 7.2 (slice `(P-sound)`; proved here).** With the verifier
`check_A` of Section 3.3 (fixed, deterministic, worst-case `O(nL)` on every
input, Lemma 3.2), on the slice `B = L`: for every `u >= 3` and every
`n >= 10^13 N*(L,L,2^-u)`, every `S in C_506` with `|S| = L` satisfies

```
Pr[ out_A returns a verified (g,C) with g not a rotation of S ] <= 2^-u.
```

**Consequences.**

1. `H_q` is an explicit infinite subfamily of the middle open piece
   `(SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)` (Section 8; the `NP1-home`
   exclusion is under the reading recorded in the prior notes): the two clauses
   above are the two `X10'` obligations of
   [composition3-promise-506.md](composition3-promise-506.md) Section 4 on that
   subfamily, with constants `c_q = C_0 = 10^13`.
2. The pair `(S_m, T_m)` has **equal exact `9`-mer spectra** for every `m`
   (Lemma 2.3), so the audited spectrum front end alone cannot decode it: the
   decoder above genuinely needs the ordered statistic. This is the concrete
   instance of the orientation point of
   [x10-wholeread-decoder-506.md](x10-wholeread-decoder-506.md) Theorem A /
   Corollary B3 (unaudited context).
3. **Not claimed:** Goal A. Extending the home class from `H_q` to all of
   `A^{L-3}C^3` (or to a whole piece) needs an `O(nL)` **candidate generation**
   step that finds the gap triple from the reads; the pair-distance histogram
   is a plausible route, but its analysis is not proved here (Section 9). The
   other two open pieces are untouched. Full `(P-sound)` for `B > L` is not
   claimed (it would need a length guard; compare `(I-SG)` in
   [x10-decoder-506.md](x10-decoder-506.md) Section 5).

## 1. Scope, sources and imports

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre truths
of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P (`(P-complete)`, `(P-sound)`), Definition V, `C_506`, `N*` | [composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2, 3.2 + [audit](composition3-audit-506.md) | imported audited |
| (I-X5) | `N*` nondecreasing in `B`; `N*(L,L,2^-u) >= 10^-8 L(u+ln L)` | composition3 `X5`(1)(3) | imported audited |
| (I-FE) | exact cyclic `9`-mer spectrum front end: deterministic, `O(nL)`, exact w.p. `>= 1-2^-v` at `n >= 14000 L(v+ln L)` (`k_s = min(9,L) = 9` for `L >= 10`) | [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) Theorem A1 + [audit](linear-time-full-read-decoder-audit-506.md) | imported audited |
| (I-PIECE) | `H_10 \ VC = (RES \ H_R1) u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)) u (NP1-home \ VC)` | [x10-decoder-506.md](x10-decoder-506.md) Section 6.2 + [audit](x10-decoder-audit-506.md) | imported audited |
| (I-DEF) | `A_dag`, `SUPERLIN`, `RES`, `COVER_anchor`, `H_R1`, `NP1-home` | [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Sections 2, 5.2 + [reaudit](full-read-bl-anchor-reaudit-506.md); `NP1-home` as quoted in [x10-decoder-506.md](x10-decoder-506.md) Section 2 | imported audited |
| (I-WR) | mirror family `S_m, T_m`, `L/2` mirror depth, separating ordered statistic | [x10-wholeread-decoder-506.md](x10-wholeread-decoder-506.md) (c7d88ec3) | **context, unaudited**: every fact used here is re-proved from scratch in Sections 2-8 |

Nothing unaudited is used as a premise of a proof. The definition of the
`NP1-home` reading in Section 8 is quoted from the audited composition, with the
elementary consequence `D_p <= 2` re-derived.

## 2. Model, notation and the family

### 2.1 Circular words and the read law

A word of length `h` is read cyclically (`S_i` for `i mod h`); `[S]` is its
rotation class; `S` is primitive if no nontrivial rotation fixes it. For a
truth `S` of length `h` and read length `L`,

```
q_S(y) = (1/h) sum_{s=0}^{h-1} prod_{j=0}^{L-1} K(S_{s+j mod h}, y_j),    |y| = L,
```

and `n` reads are iid with law `q_S`. The estimator sees `(L, n, u, Y_1..Y_n)`
only: never `h`, never `B`.

### 2.2 The slice `B = L`: `H_10` is the set of primitive words

**Lemma 2.1 (proved here; finite census in verifier [H]).** *For `h = L`, a
circular word `S` lies in `C_506(L)` iff it is primitive; hence
`H_10(L) = {S in C_506 : |S| = L}` is exactly the set of primitive words of
length `L`.*

*Proof.* `C_506` is defined as primitive with singleton own-length-`L`-spectrum
fibre, so `C_506` implies primitive. Conversely let `S` be primitive of length
`L`. Its `L` windows are the `L` distinct rotations of `S`. Let `X` be any word
of length `L` with the same window multiset. The window of `X` at position `0`
is `X` itself, so `X` is a rotation of `S`. Hence the fibre is a singleton up to
rotation. `[]`

(The primitivity in the promise is what matters: `a^L` has the singleton fibre
`{a^L}` but is not in `C_506`. Verifier [H] checks the equivalence "window
multiset determines the rotation class" for all binary words of length
`2..9`.)

### 2.3 The mirror family

For `m >= 1` put `L = 6m` and (cyclically)

```
S_m :  C at {0, m, 4m},        T_m :  C at {2m, 3m, 5m},
```

all other positions `A`. Equivalently `S_m = C A^{m-1} C A^{3m-1} C A^{2m-1}`
and `T_m = C A^{2m-1} C A^{m-1} C A^{3m-1}`; the `A`-power forms in some
earlier notes have length `L+3` and the wrong `C` positions (the same
notational repair as in [x10-superlin-506.md](x10-superlin-506.md) Section 8
[A]), so everything here is defined by position sets.

**Lemma 2.2 (proved here; finite instances in verifier [B]).** *For every
`m >= 1`: `S_m` and `T_m` are primitive, `[S_m] != [T_m]`, both have exactly
three `C`'s, the same cyclic gap multiset `{m, 2m, 3m}` and gap cycles
`(m, 3m, 2m)` and `(m, 2m, 3m)`; `T_m` is a rotation of `rev S_m`. For `m >= 3`
every gap is `>= 9`.*

*Proof.* A rotation fixing `S_m` permutes its three `C`'s and preserves the
three gaps; the gaps are distinct, so it fixes each `C`, hence is the identity.
(The same for `T_m`; distinctness is the only property used.) The gap cycles
are `(m,3m,2m)` and `(m,2m,3m)`, whose cyclic shifts are different because
`3m != 2m`. `rev S_m` has `C` at `{-c mod L : c in {0,m,4m}} = {0, 5m, 2m}`;
rotating by `3m` gives `{3m, 2m, 5m} = {2m, 3m, 5m}`, the `C` set of `T_m`. `[]`

**Lemma 2.3 (proved here; finite instances in verifier [B]).** *For every
`m >= 3` the cyclic `9`-mer spectra agree:*

```
D(S_m) = D(T_m) = D_3(L) := { A^9 : L-27 } u { A^j C A^{8-j} : 3,  j = 0..8 }.
```

*Proof.* Gaps `>= 9` mean every `9`-window contains at most one `C`. The windows are: `A^9` at the `L - 27` starts whose window avoids all three `C`'s; and for each `C` and each `j in 0..8` the window `A^j C A^{8-j}`: `9` windows per `C`, `27` in total, each type once per `C`, hence `3` times. `[]`

So the exact `9`-mer spectrum cannot distinguish `S_m` from `T_m`: any decoder
for this family must use a statistic of longer range (Section 3).

## 3. The statistic, the branch and the verifier

### 3.1 The anchored triple statistic

Fix `g` with `C`-set of size `3` and pairwise distinct gaps; write `(g1, g2, g3)`
for its cyclic gaps in a fixed order and `g'` for the other order `(g1, g3, g2)`.
For a read `y` (a linear word of length `L`, identified with the cyclic word it
spells) put

```
F_g(y) = #{x in Z_L : y_x = y_{x+g1} = y_{x+g1+g2} = C},     Z = F_g - F_{g'}.
```

`F_g` is a fixed-offset `3`-point ordered statistic: it depends on the offsets
in order, so it is not reversal-invariant in general (Lemma A3 of
[x10-wholeread-decoder-506.md](x10-wholeread-decoder-506.md), context). It is
computed in `O(L)` per read by scanning `x`.

**Notation.** In Sections 3-7, `Z` denotes the **average** over the `n` reads of
the per-read variable `Z(y) = F_g(y) - F_{g'}(y)`; the branch and verifier test
`sum over reads >= n/2` is `Z >= 1/2` in this notation.

### 3.2 Branch `out_A`

Input `n, L, reads`, integer `u >= 3`. It knows neither `h` nor `B`.

1. If `L < 402` or `6` does not divide `L`, or `m = L/6 < 67`, or
   `n < 10^5 L (u + ln L)`: abstain.
2. Run (I-FE) deterministically at exponent `u+1`, obtaining the rounded
   `9`-mer count vector `Dhat`; if `Dhat != D_3(L)` (Lemma 2.3): abstain.
3. Compute `Z = F_{S_m} - F_{T_m}` on the reads (`O(nL)`).
4. If `Z >= n/2`: emit `(S_m, payload)`. If `-Z >= n/2`: emit `(T_m, payload)`.
   Otherwise abstain. Here `payload` is the sparse support list of `Dhat`.

**Lemma 3.1 (work; proved here).** *`out_A` runs in worst-case `O(nL)`
word-RAM for `n >= 1` and `O(L)` at `n = 0`.*

*Proof.* Step 2 is `O(nL)` by (I-FE); step 3 is `O(L)` per read; the comparisons of sparse spectra are `O(L)` entries; all arithmetic is on `O(log(nL))`-bit integers. `[]`

### 3.3 Verifier `check_A`

`check_A(g, payload, reads, L; u)`:

1. Caps first: reject unless `L >= 402`, `6 | L`, `m = L/6 >= 67`, `|g| = L`,
   `g in {S_m, T_m}` (literal representatives), and `payload` is a sparse list
   of distinct `9`-mers, entries `>= 1`, sum `L`, support `<= L`.
2. Recompute `Dhat` from the reads by the same deterministic (I-FE) estimator at
   exponent `u+1`; reject unless `expand(payload) == Dhat`.
3. Compute the cyclic `9`-mer spectrum of `g` (`O(L)`); reject unless it equals
   `expand(payload)` (so an accepted certificate has `D(g) = Dhat`).
4. Compute `Z = F_g - F_{g'}` on the reads; reject unless `Z >= n/2`.

**Lemma 3.2 (Theorem V; proved here).** *`check_A` is fixed, deterministic and
worst-case `O(nL)` word-RAM on every input.*

*Proof.* Step 1 is `O(L)`; step 2 is one (I-FE) run, `O(nL)`; step 3 is `O(L)`; step 4 is `O(L)` per read. `[]`

### 3.4 Constants

`C_q := 10^5` (the sample constant), `c_q := C_0 := 10^13 = C_q 10^8`. All
inequalities involving them are exact rational inequalities, checked in
verifier [D] and in the proofs below.

## 4. Exact means

Throughout let `S` be a length-`L` word over `{A,C}` with `C`-set `C_S`,
`|C_S| = 3`, and let `g` have distinct offsets `(0, u, v)` (`u = g1`,
`v = g1+g2`). Put

```
x0 = 19/20,  y0 = 1/60,  d = x0 - y0 = 14/15,
N_pair(w) = #{(c,c') in C_S^2 : c - c' = w},
P(g)      = N_pair(u) + N_pair(v) + N_pair(v-u),
N_3(g)    = #{c in C_S : c+u in C_S and c+v in C_S}.
```

**Lemma 4.1 (mean formula; proved here; checked against the model sum in verifier [C] and by brute force in [G]).**

```
E[F_g] = L y0^3 + 9 y0^2 d + y0 d^2 P(g) + d^3 N_3(g).
```

*Proof.* For one read from truth `S`, `E[F_g] = sum_x Pr(C at x, x+u, x+v)`, and
by a uniform start `Pr(...) = (1/L) sum_r K(S_{r+x},C) K(S_{r+x+u},C) K(S_{r+x+v},C)`.
Write `K(a,C) = y0 + d 1_{a=C}`. Expanding the product over the three offsets
and summing over `r`:

- the `y0^3` term: `L y0^3`;
- the one-factor terms: for each offset `i`, `sum_r 1_{S_{r+i}=C} = 3`, so
  `3 * 3 * y0^2 d = 9 y0^2 d`;
- the two-factor terms: for offsets `i < j`,
  `sum_r 1_{S_{r+i}=C} 1_{S_{r+j}=C} = N_pair(j-i)`, giving
  `y0 d^2 (N_pair(u) + N_pair(v) + N_pair(v-u))`;
- the three-factor term: `d^3 N_3(g)`.

Summing over the `L` values of `x` and dividing by `L` gives the formula. `[]`

**Lemma 4.2 (anchoring; proved here; finite check in verifier [E]).** *With `S`
as above and `g` of distinct positive gaps: `N_3(g) >= 1` iff `g` is a rotation
of `S`.*

*Proof.* If `c+u, c+v in C_S` for some `c in C_S` then the three `C`'s are
`c, c+u, c+v`, so the cyclic gaps from `c` are `u` and `v-u`, i.e. `g`'s gaps in
order; conversely a rotation has such a `c`. `[]`

**Corollary 4.3 (separation on `H_q`; proved here; verifier [C]).** *For
`S in {S_m, T_m}` and `g = S`, `g'` the other family word:*

```
E[Z] = d^3 = 2744/3375 > 7/10        (since P(g) = P(g') = 4 and N_3(g) - N_3(g') = 1),
E[F_{g'}] = L y0^3 + 9 y0^2 d + 4 y0 d^2      (equal for both family members; at L = 402: 269/4320).
```

*Proof.* Both offset triples come from the same gap multiset, so `P` is the same: it is the sum of `N_pair` over the three pairwise differences of the offset set (`{0,m,4m}` or `{0,m,3m}`), i.e. `1+2+1 = 4` in both cases; Lemma 4.2 gives `N_3(g) = 1`, and `N_3(g') = 0` because `g'` is not a rotation (`[S_m] != [T_m]`). The background terms `L y0^3` cancel in `Z`, and `9 y0^2 d` is common to both. `[]`

(The means depend only on the `C` set of the truth up to rotation, so the statement covers every `S in H_q`, not only the literal representatives.)

The background `L y0^3 = L/216000` grows with `L`, which is why the branch compares `Z` rather than an absolute count.

## 5. Concentration

**Lemma 5.1 (second moment and variance; proved here; constants in verifier
[D]).** *For every word `S` of length `L` and every `g` with distinct positive
offsets, one read satisfies*

```
E[F_g^2] <= L^2/60^6 + 3((19/20)^6 - (1/60)^6) L,
Var(F_g) <= 3((19/20)^6 - (1/60)^6) L <= 500 L.
```

*Proof.* `E[F_g^2] = sum_{x,y} Pr(6 points C)` where the six points are
`x, x+u, x+v, y, y+u, y+v` counted with multiplicity. For fixed `(x,y)`,
`Pr = (1/L) sum_r prod_{i in U} K(S_{r+i}, C)` with `U` the six-point multiset.
Expanding `K(S_{r+i},C) = y0 + d 1_{S_{r+i}=C}` and summing over `r`: the empty
subset contributes `L y0^6`; for a nonempty subset `T` of `U` of size `j`,

```
sum_r 1_{S_{r+i}=C for all i in T} = #( C_S - i  intersected over i in T )
                                    <= |C_S| = 3
```

(the intersection is contained in any one shifted set `C_S - i`, of size three).
Hence

```
sum_r prod_{i in U} K(S_{r+i},C) <= L y0^6 + sum_{j=1}^{6} binom(6,j) y0^{6-j} d^j 3
                                  = L y0^6 + 3((y0+d)^6 - y0^6)
                                  = L y0^6 + 3(x0^6 - y0^6),
```

using `y0 + d = x0`. Summing over the `L^2` pairs `(x,y)` and dividing by `L`
gives the first bound. For the variance use `Var(F_g) = E[F_g^2] - (E F_g)^2`
and `E F_g >= L y0^3` (Lemma 4.1, all terms positive), so
`Var(F_g) <= L^2 y0^6 + 3(x0^6-y0^6)L - L^2 y0^6 = 3(x0^6-y0^6)L`; and
`3(x0^6-y0^6) < 3(19/20)^6 < 500`. `[]`

*Remark.* The `L^2/60^6` term in `E[F_g^2]` is the square of the false-`C`
background `L y0^3` and must be kept: it is why the statement is about the
**variance**, not the second moment (`E[F_g^2]` itself is not `O(L)`).

**Lemma 5.2 (Bernstein consequence; proved here; arithmetic in verifier [D]).**
*Let `L >= 402`, `n >= 1`, and let `Z` be the average over the `n` reads of
`Z(y) = F_g(y) - F_{g'}(y)`. Then*

```
Pr[ |Z - E[Z]| >= 3/10 ] <= 2 exp( - n / (44500 L) ).
```

*Proof.* The per-read variable `phi = F_g - F_{g'}` has
`Var(phi) <= 2Var(F_g) + 2Var(F_{g'}) <= 2000 L` (Lemma 5.1) and
`|phi - E[phi]| <= 2f + 3 <= 3L` for `L >= 3`, where `f <= L` is the number of
`C`'s in the read, `|F_g|, |F_{g'}| <= f`, and `|E phi| <= 3` (Lemma 4.1 with
`N_3 <= 3`, `P <= 6`, `d < 1`). Bernstein's inequality for iid bounded
variables gives, for `delta = 3/10`,

```
Pr[|Z - E Z| >= delta] <= 2 exp(-n delta^2 / (2(2000L + 3L delta/3)))
                        = 2 exp(-n (9/100) / (4000.6 L))
                        <= 2 exp(-n / (44500 L)),
```

since `(9/100) * 44500 = 4005 >= 4000.6`. `[]`

## 6. `(P-complete)` on `H_q`

**Theorem 6.1.** *`out_A` is `(P-complete)` on `H_q` with*
`N_q(B,L,u) = 10^5 L(u+ln L) <= 10^13 N*(B,L,2^-u)` *for every `B >= L`.*

*Proof.* Let `S in H_q`, so `S = S_m` or `T_m`, `L = 6m >= 402`, `B >= L`,
`u >= 3`, `n >= 10^5 L(u+ln L)`.

*Front end.* Since `1e5 (u+lnL) >= 14000 (u+1+lnL)` (exact: `86000u + 86000 lnL >= 14000`), (I-FE) at exponent `u+1` applies: with probability `>= 1-2^{-(u+1)}`, `Dhat = D(S) = D_3(L)` (Lemma 2.3), so step 2 does not abstain.

*Statistic.* Let `g = S` and `g'` the other family word. By Corollary 4.3, `E[Z] = 2744/3375`. By Lemma 5.2 with `n >= 1e5 L(u+lnL)`,

```
Pr[Z < 1/2] <= Pr[|Z - E Z| >= 3/10]
             <= 2 exp(-(1e5/44500)(u+lnL)) = 2 exp(-(400/178)(u+lnL)).
```

Since `ln L >= 5` (verifier [F]: `e^5 < 402`) and `u >= 3`,
`(400/178)(u+lnL) >= (400/178)*8 >= (u+2) ln 2` (the last inequality holds for every `u >= 3` because `400/178 >= ln 2` and `(400/178)(3+5) >= 5 ln 2`; verifier [D]). Hence the probability is at most `2^{-(u+1)}`.

So with probability `>= 1-2^{-(u+1)}` the branch emits the family word `g = S` (up to rotation, and in fact literally), and the verifier accepts: it recomputes the same `Dhat` and the same `Z`, and `Z >= 1/2`. Total failure `<= 2^{-(u+1)} + 2^{-(u+1)} = 2^-u`.

*Scale.* `N* >= 10^-8 L(u+ln L)` by (I-X5)(3), so
`N_q = 1e5 L(u+lnL) <= 1e13 N*`. `[]`

## 7. Slice `(P-sound)`

**Lemma 7.1 (the spectrum forces the letter structure; proved here).** *Let
`g` be `A^{L-3}C^3` with all gaps `>= 9`, and let `S` be a circular word of
length `L` with `D(S) = D(g)` (equal cyclic `9`-mer count vectors). Then
`S = A^{L-3}C^3` and all its gaps are `>= 9`.*

*Proof.* The support of `D(g)` consists of `A^9` and the nine junction types
`A^j C A^{8-j}`, each with at most one `C`. Every position of `S` lies in nine
`9`-windows. If `S` contained a `G` or `T` at position `i`, those nine windows
would contain that letter, but no window in the support of `D(g)` does:
`S in {A,C}^L`. Counting `C`-incidences: each of the `9s` windows containing a
given `C` contributes once, and the total over the multiset `D(g)` is
`9*3 = 27`, so `s = 3`. If two `C`'s were at cyclic distance `<= 8`, some window
would contain both, but no type in `D(g)` has two `C`'s: all gaps are `>= 9`. `[]`

**Theorem 7.2 (slice `(P-sound)`).** *On the slice `B = L`: for every `u >= 3`
and every `n >= 10^13 N*(L,L,2^-u)`, every `S in C_506` with `|S| = L` has*

```
Pr[ out_A returns a verified (g,C) with g not a rotation of S ] <= 2^-u.
```

*Proof.* `n >= 1e13 * 1e-8 L(u+lnL) = 1e5 L(u+lnL) >= 14000 L(u+1+lnL)`. Let
`G` be the front-end good event at exponent `u+1`: `Dhat = D(S)`, of
probability `>= 1-2^{-(u+1)}`. If `out_A` emits a verified `(g,payload)` with
`g` not a rotation of `S`, then either `G` fails, or `G` holds and:

- `D(S) = Dhat = D(g)`, so by Lemma 7.1 `S = A^{L-3}C^3` with gaps `>= 9`;
- the verifier's check `Z = F_g - F_{g'} >= n/2` holds.

But `g` is a family word and is not a rotation of `S`, so by Lemma 4.2
`N_3(g) = 0`, hence

```
E[Z] = y0 d^2 (P(g) - P(g')) + d^3 (N_3(g) - N_3(g')) <= 6 y0 d^2 <= 1/10
```

(the last term is `<= 0` since `N_3(g) = 0`). By Lemma 5.2, since
`n >= 1e5 L(u+lnL)`,

```
Pr[Z >= 1/2] <= Pr[|Z - E Z| >= 3/10] <= 2^{-(u+1)}
```

(the exponent estimate is that of Theorem 6.1). Hence the error probability is
at most `2^{-(u+1)} + 2^{-(u+1)} = 2^-u`. `[]`

## 8. Where the family sits (context)

**Proposition 8.1 (proved here for the elementary parts; verifier [I]).** *For
`m >= 67` both `S_m` and `T_m` lie in `H_10` and in
`(SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)`; hence, by (I-PIECE), in the middle
open piece of `H_10 \ VC`.*

*Proof.* `H_10` is Lemma 2.1. `C3neq` (count-3 non-equilateral: three `C`'s with gaps `m,2m,3m`, not all equal) gives `SUPERLIN`. `H_R1`: `A^8` has the three non-loop out-edges `A^8C`, so `R1mult` fails; this also excludes `H_V` (which needs `R1`). `H_ACAG^bal`: `G`-count `0 < ceil(L/8)`. `A_dag`: gaps `>= 9` give no unique `9`-mer (each junction type occurs `3` times, `A^9` occurs `L-27 >= 3` times), and for `L > 4^9` the class is empty. `NP1-home`: a word in the total-1 class has a divisor period `p | L`, `p <= sqrt(L/ln L)`, and is within total defect `1` of a `p`-periodic word, so `D_p(S) <= 2`; but `D_p(S) = 6 - 2N_pair(p) >= 4` for every divisor `p` with `5p^2 < L` (verifier [I]), and `p <= sqrt(L/lnL)` implies `5p^2 < L` because `ln L > 5` (verifier [F]). `[]`

*The `NP1-home` step uses the reading of the class recorded in
[x10-decoder-506.md](x10-decoder-506.md) Section 2 (imported audited definition
at its scope) and the elementary consequence `D_p <= 2` of total defect `1`
proved here.*

**Relation to prior X10' notes.**
[x10-wholeread-decoder-506.md](x10-wholeread-decoder-506.md) (unaudited)
introduced this mirror family, proved `q_{rev S} = q_S o rev`, the `L/2` mirror
depth (equal `k`-window multisets for `k <= L/2`) and exhibited the separating
ordered statistic. This note keeps the same pair but proves the two interface
clauses for a specific branch: `(P-complete)` at `10^13 N*` and slice
`(P-sound)` at `C_0 = 10^13`, in `O(nL)`. The homometric pair family of
[x10-superlin-506.md](x10-superlin-506.md) Proposition G is the same construction
at another gap triple; the branch here handles its mirror family only (one fixed
gap multiset per `L`), not all triples (Section 9).

## 9. Limitations, failed approaches and what remains

- **Goal A not achieved.** The home class `H_q` is the mirror family, two
  rotation classes per `L`. Extending to all of `A^{L-3}C^3` (or to all of a piece) needs
  **candidate generation**: an `O(nL)` procedure that finds the gap triple from
  the reads. Two concrete obstacles, both exact:
  (i) the consecutive-`C` gap histogram is `O(nL)` (`#C` work per read) but a
  true gap is *chopped* by false `C`'s into pieces summing to it, so for large
  `L` (false-`C` rate `1/60` per position) a long gap is never seen whole;
  (ii) the all-pairs `C`-`C` distance histogram does expose the true gaps
  exactly at any length (a pair of true `C`'s has the exact distance whatever
  lies between them), but evaluating it costs `O(#C^2)` per read, i.e.
  `O(nL^2)` in the worst case, over budget. A peak-detection argument that
  overcomes (i) or (ii) inside `O(nL)` is **the precise gap**; none is proved
  here.
- **Not the other pieces.** `(RES \ H_R1)` is assigned to another helper;
  `(NP1-home \ VC)` is untouched here.
- **Only slice `(P-sound)`.** At `B > L` the front end's statistic is not
  unbiased for `D(S)` and a length guard is required (compare `(I-SG)` in
  [x10-decoder-506.md](x10-decoder-506.md) Section 5). Not claimed.
- **The family is inside a statistic-blind pair.** `D(S_m) = D(T_m)`
  (Lemma 2.3), and `k`-window multisets agree for `k <= L/2`
  ([x10-wholeread-decoder-506.md](x10-wholeread-decoder-506.md) Theorem B2,
  unaudited context). The decoder above is therefore necessarily long-range
  and ordered; it cannot be a `k`-mer-spectrum decoder for `k <= L/2`.
- **Failed approaches recorded.** (i) Reversal-invariant lag statistics: blind
  on `(S_m, T_m)` by the reversal identity (Theorem A of the wholeread note;
  Theorem O of [x10-superlin-506.md](x10-superlin-506.md)). (ii) Exact `k`-mer
  spectra for `k <= L/2`: equal on the pair (the same note). (iii) A pure
  background threshold `F_g >= n/2`: the false-`C` background `L y0^3 =
  L/216000` grows with `L`, so the absolute threshold is replaced by the
  comparison `Z >= n/2` (the background cancels in `Z`).
- **Generalisation (not carried out in full).** The same proof covers any
  fixed finite list of mirror pairs (at most `16`): the decoder enumerates the
  candidates and the verifier checks `F_g >= F_h + n/2` for every other
  candidate `h`; the union bound over `O(1)` comparisons changes no constant.
  It does not cover an unbounded candidate list, because the verifier must
  evaluate `F` on every candidate.

## 10. Finite verifier

`python3 docs/research/verify_506_x10_asym_decoder.py` (standard library and
`fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no
floating point; about ten seconds). It checks:

- [A] channel algebra: rows sum to `1`, symmetry, `K M = I` with
  `M = 59/56` on the diagonal and `-1/56` off it, `lambda = 14/15`.
- [B] the mirror family for `m = 67, 68, 100, 200`: primitivity, distinct
  rotation classes, three `C`'s, gap multiset `{m,2m,3m}`, distinct gaps,
  different gap cycles, gaps `>= 9`, equal `9`-mer spectra equal to the closed
  form `D_3(L)`, `C3neq`.
- [C] exact means `E[F_g]` under both truths and both candidates: the closed
  form of Lemma 4.1 equals the direct model sum, and
  `E[F_S] - E[F_T] = 2744/3375`, `E[F_T] <= 1/10` at the checked instances (and
  symmetrically).
- [D] the variance constant `3((19/20)^6 - (1/60)^6) <= 500`, the exponent
  coefficient `9/400060`, and the Bernstein arithmetic
  `(400/178)(u+lnL) >= (u+2) ln 2` for `u >= 3`, `ln L >= 5`.
- [E] for all gap triples at `L = 30, 60, 120, 402` and all six cyclic orders
  `g` (with `g'` the swap): `N_3(g) = 0` whenever `g` is not a rotation of `S`,
  the mean bounds `<= 1/10` (no signal), `>= 7/10` (signalled) and
  `|.| <= 1/10` (doubly anchored).
- [F] `e^5 < 402` and `69/100 < ln 2 < 7/10` by exact series with tails.
- [G] brute force over all `4^6` reads at `L = 6`: the mean formula of Lemma 4.1
  equals the direct `sum_y q_S(y) F_g(y)`, and the exact second moments satisfy
  `E[F^2] <= L^2/60^6 + 500 L` and `E[Z^2] <= 2000 L` (the Bernstein variance
  input).
- [H] for binary words of length `2..9`: the `L`-window multiset determines the
  rotation class, and every primitive word has a singleton fibre up to rotation.
- [I] `R1mult` fails at `A^8` (multiplicity `3`), no unique `9`-mer, `A^9` count
  `L-27`, `G`-count `0`, and `D_p >= 4` for every divisor `p` with `5p^2 < L`.

Recorded output 2026-12-13:

```
[ok] [A] every K row sums to 1
[ok] [A] K is symmetric
[ok] [A] K M = I with M = 59/56 on the diagonal, -1/56 off it
[ok] [A] lambda = 1 - (4/3) eps = 14/15 = 14/15
[ok] [A] alpha = 59/56
[ok] [B] m=67: L = 6m = 402
[ok] [B] m=67: both words have length L
[ok] [B] m=67: S_m primitive
[ok] [B] m=67: T_m primitive
[ok] [B] m=67: [S_m] != [T_m]
[ok] [B] m=67: exactly 3 C's in each
[ok] [B] m=67: same gap multiset {m,2m,3m}
[ok] [B] m=67: S gaps pairwise distinct
[ok] [B] m=67: gap cycles differ ((m,3m,2m) vs (m,2m,3m))
[ok] [B] m=67: every gap >= 9 (isolated C's)
[ok] [B] m=67: D(S_m) = D(T_m) (9-mer spectrum equal)
[ok] [B] m=67: D = A^9 x (L-27) plus 9 junction types x 3
[ok] [B] m=67: count-3 non-equilateral (C3neq)
[ok] [B] m=68: L = 6m = 408
[ok] [B] m=68: both words have length L
[ok] [B] m=68: S_m primitive
[ok] [B] m=68: T_m primitive
[ok] [B] m=68: [S_m] != [T_m]
[ok] [B] m=68: exactly 3 C's in each
[ok] [B] m=68: same gap multiset {m,2m,3m}
[ok] [B] m=68: S gaps pairwise distinct
[ok] [B] m=68: gap cycles differ ((m,3m,2m) vs (m,2m,3m))
[ok] [B] m=68: every gap >= 9 (isolated C's)
[ok] [B] m=68: D(S_m) = D(T_m) (9-mer spectrum equal)
[ok] [B] m=68: D = A^9 x (L-27) plus 9 junction types x 3
[ok] [B] m=68: count-3 non-equilateral (C3neq)
[ok] [B] m=100: L = 6m = 600
[ok] [B] m=100: both words have length L
[ok] [B] m=100: S_m primitive
[ok] [B] m=100: T_m primitive
[ok] [B] m=100: [S_m] != [T_m]
[ok] [B] m=100: exactly 3 C's in each
[ok] [B] m=100: same gap multiset {m,2m,3m}
[ok] [B] m=100: S gaps pairwise distinct
[ok] [B] m=100: gap cycles differ ((m,3m,2m) vs (m,2m,3m))
[ok] [B] m=100: every gap >= 9 (isolated C's)
[ok] [B] m=100: D(S_m) = D(T_m) (9-mer spectrum equal)
[ok] [B] m=100: D = A^9 x (L-27) plus 9 junction types x 3
[ok] [B] m=100: count-3 non-equilateral (C3neq)
[ok] [B] m=200: L = 6m = 1200
[ok] [B] m=200: both words have length L
[ok] [B] m=200: S_m primitive
[ok] [B] m=200: T_m primitive
[ok] [B] m=200: [S_m] != [T_m]
[ok] [B] m=200: exactly 3 C's in each
[ok] [B] m=200: same gap multiset {m,2m,3m}
[ok] [B] m=200: S gaps pairwise distinct
[ok] [B] m=200: gap cycles differ ((m,3m,2m) vs (m,2m,3m))
[ok] [B] m=200: every gap >= 9 (isolated C's)
[ok] [B] m=200: D(S_m) = D(T_m) (9-mer spectrum equal)
[ok] [B] m=200: D = A^9 x (L-27) plus 9 junction types x 3
[ok] [B] m=200: count-3 non-equilateral (C3neq)
[ok] [C] m=67 truth S: closed form for E[F_S] matches the model sum
[ok] [C] m=67 truth S: closed form for E[F_T] matches the model sum
[ok] [C] m=67 truth S: E[F_S] - E[F_T] = 2744/3375 >= 7/10
[ok] [C] m=67 truth S: E[F_T] = 269/4320 <= 1/10
[ok] [C] m=67 truth T: closed form for E[F_S] matches the model sum
[ok] [C] m=67 truth T: closed form for E[F_T] matches the model sum
[ok] [C] m=67 truth T: E[F_T] - E[F_S] = 2744/3375 >= 7/10
[ok] [C] m=67 truth T: E[F_S] = 269/4320 <= 1/10
[ok] [C] m=100 truth S: closed form for E[F_S] matches the model sum
[ok] [C] m=100 truth S: closed form for E[F_T] matches the model sum
[ok] [C] m=100 truth S: E[F_S] - E[F_T] = 2744/3375 >= 7/10
[ok] [C] m=100 truth S: E[F_T] = 853/13500 <= 1/10
[ok] [C] m=100 truth T: closed form for E[F_S] matches the model sum
[ok] [C] m=100 truth T: closed form for E[F_T] matches the model sum
[ok] [C] m=100 truth T: E[F_T] - E[F_S] = 2744/3375 >= 7/10
[ok] [C] m=100 truth T: E[F_S] = 853/13500 <= 1/10
[ok] [D] Var(F) <= 3((19/20)^6 - (1/60)^6) L <= 500 L (exact Fraction)
[ok] [D] exponent coefficient = 9/400060 per (n/L)
[ok] [D] 400/178 <= coef*C (the note's exponent form)
[ok] [D] u=3: (400/178)*(u+5) >= (u+2) ln 2
[ok] [D] u=4: (400/178)*(u+5) >= (u+2) ln 2
[ok] [D] u=199: (400/178)*(u+5) >= (u+2) ln 2
[ok] [D] slope: 400/178 >= ln 2 (so the linear inequality holds for all u >= 3)
[ok] [D] endpoint u=3, ln L >= 5: exponent >= 5 ln 2
[ok] [E] L=30: 10 triples x 6 orders: N3(g)=0 when g is not a rotation (18 noise cases, mean <= 1/10), 18 signalled cases (mean >= 7/10), 24 doubly-anchored cases (|mean| <= 1/10)
[ok] [E] L=60: 595 triples x 6 orders: N3(g)=0 when g is not a rotation (1638 noise cases, mean <= 1/10), 1638 signalled cases (mean >= 7/10), 294 doubly-anchored cases (|mean| <= 1/10)
[ok] [E] L=120: 4465 triples x 6 orders: N3(g)=0 when g is not a rotation (12978 noise cases, mean <= 1/10), 12978 signalled cases (mean >= 7/10), 834 doubly-anchored cases (|mean| <= 1/10)
[ok] [E] L=402: 70876 triples x 6 orders: N3(g)=0 when g is not a rotation (210942 noise cases, mean <= 1/10), 210942 signalled cases (mean >= 7/10), 3372 doubly-anchored cases (|mean| <= 1/10)
[ok] [F] e^5 < 402 (exact partial sum + geometric tail)
[ok] [F] e^5 partial sum < 402
[ok] [F] 69/100 < ln 2 < 7/10 (atanh(1/3) partial sum + tail)
[ok] [G] L=6 w=CACAAC: brute-force E[F] equals the model sum
[ok] [G] L=6 w=CACAAC: brute-force E[F^2] = 76399/84375 <= L^2/60^6 + 500 L
[ok] [G] L=6 w=CACAAC: brute-force E[Z^2] = 766640177/864000000 <= 2000 L (Bernstein variance)
[ok] [G] L=6 w=ACACCA: brute-force E[F] equals the model sum
[ok] [G] L=6 w=ACACCA: brute-force E[F^2] = 76399/84375 <= L^2/60^6 + 500 L
[ok] [G] L=6 w=ACACCA: brute-force E[Z^2] = 117915281/144000000 <= 2000 L (Bernstein variance)
[ok] [H] L=2: window multiset determines the rotation class (binary)
[ok] [H] L=2: all 2 primitive binary words have a singleton fibre up to rotation
[ok] [H] L=3: window multiset determines the rotation class (binary)
[ok] [H] L=3: all 6 primitive binary words have a singleton fibre up to rotation
[ok] [H] L=4: window multiset determines the rotation class (binary)
[ok] [H] L=4: all 12 primitive binary words have a singleton fibre up to rotation
[ok] [H] L=5: window multiset determines the rotation class (binary)
[ok] [H] L=5: all 30 primitive binary words have a singleton fibre up to rotation
[ok] [H] L=6: window multiset determines the rotation class (binary)
[ok] [H] L=6: all 54 primitive binary words have a singleton fibre up to rotation
[ok] [H] L=7: window multiset determines the rotation class (binary)
[ok] [H] L=7: all 126 primitive binary words have a singleton fibre up to rotation
[ok] [H] L=8: window multiset determines the rotation class (binary)
[ok] [H] L=8: all 240 primitive binary words have a singleton fibre up to rotation
[ok] [H] L=9: window multiset determines the rotation class (binary)
[ok] [H] L=9: all 504 primitive binary words have a singleton fibre up to rotation
[ok] [I] m=67 S: A^8 has non-loop out-multiplicity 3 (not R1)
[ok] [I] m=67 S: no unique 9-mer (not A_dag)
[ok] [I] m=67 S: A^9 count L-27
[ok] [I] m=67 S: G-count 0 (not H_ACAG^bal)
[ok] [I] m=67 S: D_p >= 6 >= 4 for every divisor p with 5p^2 < L (not NP1-home)
[ok] [I] m=67 T: A^8 has non-loop out-multiplicity 3 (not R1)
[ok] [I] m=67 T: no unique 9-mer (not A_dag)
[ok] [I] m=67 T: A^9 count L-27
[ok] [I] m=67 T: G-count 0 (not H_ACAG^bal)
[ok] [I] m=67 T: D_p >= 6 >= 4 for every divisor p with 5p^2 < L (not NP1-home)
[ok] [I] m=100 S: A^8 has non-loop out-multiplicity 3 (not R1)
[ok] [I] m=100 S: no unique 9-mer (not A_dag)
[ok] [I] m=100 S: A^9 count L-27
[ok] [I] m=100 S: G-count 0 (not H_ACAG^bal)
[ok] [I] m=100 S: D_p >= 6 >= 4 for every divisor p with 5p^2 < L (not NP1-home)
[ok] [I] m=100 T: A^8 has non-loop out-multiplicity 3 (not R1)
[ok] [I] m=100 T: no unique 9-mer (not A_dag)
[ok] [I] m=100 T: A^9 count L-27
[ok] [I] m=100 T: G-count 0 (not H_ACAG^bal)
[ok] [I] m=100 T: D_p >= 6 >= 4 for every divisor p with 5p^2 < L (not NP1-home)
OK: all x10-asym checks passed (130 checks)
`````````

The computations are evidence for the listed instances and exact constant
identities; the all-parameter statements are the lemmas and theorems of
Sections 2-7.

## Ledger

- **Question.** #506 milestone 2, exactly `eps = 1/20`, `B = L`, on the open
  `X10'` pieces: Goal A, an explicit `O(nL)` whole-read decoder using ordered
  orientation-sensitive statistics with `(P-complete)` at `n >= C N*` (one
  explicit `C`) on `(SUPERLIN \ COVER) \ (A_dag u H_R1)` and/or
  `NP1-home \ VC`, with slice `(P-sound)`; Goal B, the same on an explicit
  large subfamily with constants and a precise statement of what is left;
  Goal C, an exact obstruction if B fails.
- **Result.** **Goal B.** On the mirror family
  `H_q = union_{m >= 67} ([S_m] u [T_m])` (`L = 6m`, `S_m`: `C` at `{0,m,4m}`, `T_m`: `C`
  at `{2m,3m,5m}`), the explicit `O(nL)` branch `out_A` (audited `9`-mer front
  end + the anchored ordered statistic `Z = F_{S_m} - F_{T_m}`) is
  `(P-complete)` at `N_q = 10^5 L(u+ln L) <= 10^13 N*` and slice `(P-sound)`
  at `C_0 = 10^13`, with the fixed `O(nL)` verifier `check_A`. The pair is
  spectrum-blind (`D(S_m) = D(T_m)`), so the ordered statistic is essential.
  Goal A is not achieved: candidate generation for the full
  `A^{L-3}C^3` class (or a whole piece) is the precise remaining gap. No
  general lower bound, no milestone completion.
- **Epistemic class.** Analytical research note with exact finite
  verification. Lemmas 2.1, 2.2, 2.3, 3.1, 3.2, 4.1, 4.2, 5.1, 5.2, 7.1,
  Theorem 6.1, Theorem 7.2, Corollary 4.3 and Proposition 8.1 are proved here
  from the labelled audited imports of Section 1. Finite checks are exact
  computations, evidence only. Not independently audited. No Lean result.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the `B = L`
  slice for `(P-sound)`; primitive circular singleton-fibre truths; `n` iid
  uniform-start oriented reads; `N*`, Definition P and V as in composition3;
  imported audited statements at their audited scopes only.
- **Evidence.** Proofs in Sections 2-7; verifier output in Section 10
  (blocks [A]-[I]: 130 exact checks); sources in Section 1.
- **Failed approaches.** Reversal-invariant lag statistics (blind on the
  pair); exact `k`-mer spectra for `k <= L/2` (equal on the pair); an absolute
  background threshold on `F_g` (the false-`C` background grows with `L`;
  replaced by the pairwise comparison `Z`); the consecutive-`C` gap histogram
  and the all-pairs `C`-`C` histogram as candidate generators (chopping at
  `O(nL)`, resp. `O(nL^2)` cost; Section 9).
- **Recommended next packet.** (i) Independent audit of this note (the mean
  formula, the second-moment constant, the Bernstein application and the
  verifier block [E] enumeration). (ii) Candidate generation for all
  `A^{L-3}C^3`: an `O(nL)` procedure that finds the gap triple, by beating
  obstacle (i) (a chopping-robust statistic computable in `O(L)` per read) or
  obstacle (ii) (an `O(nL)` all-pairs `C`-`C` distance histogram, e.g. via a
  convolution trick or an aggregate formula); that would close the whole
  count-3 non-equilateral subfamily of the middle piece.
  (iii) The same branch/verifier template for other low-complexity families
  (e.g. `A^{L-s}C^s`) and the `NP1-home \ VC` piece. (iv) Full `(P-sound)` at
  `B > L` via a length guard.
- **Branch and commit.** Branch `research/506-s50-x10asym-20261213`, based on
  `origin/optimal-noisy` at `43f4c811` with `origin/research/506-s50-x10whole-20261213`
  (`c7d88ec3`, unaudited) merged first (signed merge commit). This note and
  `verify_506_x10_asym_decoder.py` are the only files added by the packet;
  signed commits; no merge into `main`; no GitHub post.

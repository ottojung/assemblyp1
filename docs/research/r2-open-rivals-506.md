# R2_open rivals at `L >= 400`: the unequal-length worst case in the adjacent same-`gcd` slice, and the `X8'` residual (#506 milestone 2)

Status: **research note, partial result**; independently audited in
[r2-open-rivals-audit-506.md](r2-open-rivals-audit-506.md) (all items pass;
minor findings: the displayed `chi2` has `Rbar^2` where the exact identity has
`Rbar`, the `R2_open'` threshold numeral `127` is wrong for the middle tier,
the lcm step needs `p_S != p_T` from `nstar8-cross-length-us-506.md`
Prop. 4.1, and one parenthetical in Reduction 6.1 swaps its two sides).
Session 49, 2026-12-12, branch
`research/506-s49-r2open-20261212`, based on `origin/optimal-noisy` at
`704ed1f` (newest tip; it already contains the unequal-length low-distance
note, its independent audit, the closure note and audit, and the tag-5
tier-B retune). Exactly `epsilon = 1/20` throughout; no other noise rate is
considered. No Lean formalization, no manuscript change, no milestone
completion. **Full `X8'` and milestone 2 remain open.** This note is not
independently audited.

Short answers, in packet order:

* **(a) Decoder plus `(P-sound)`/`(P-complete)` certificates: not
  constructed.** No `O(nL)` promise-certified branch on `R2_open'` is
  produced or refuted. What is proved is a precise reduction (Sec. 6): a
  candidate-list branch at a separation threshold `tau` works iff `tau` is
  within a constant factor of the true worst-case rival separation `W*`.
  The rival analysis below pins `W*` only up to a factor `L`, so the list
  route is blocked by exactly that gap. A failed construction is not an
  impossibility proof.
* **(b) Worst-case separation order: settled in the adjacent same-`gcd`
  slice for letter-mismatch rivals.** For `L >= 400`, `h >= 2L`, `g | h`,
  `h+g < K`, with `S_h = A^{h-L-1}CGT A^{L-3}C` and
  `T_{h,g} = A^{h+g-L-1}CGT A^{L-3}C`, both are in `C_506 cap R2_open'`,
  `gcd(h,h+g) = g`, and
  `C(q_{S_h},q_{T_{h,g}}) <= C_1 L g^2/h^4` (Theorem 3.1). Every
  letter-mismatch rival `T` of the family truth `S_h` with `gcd(h,|T|) = g`
  satisfies `C >= (lambda^2/192) L g^2/H^4` (Theorem 4.3(ii),
  `H = max(h,|T|)`); and every unequal-length pair satisfies
  `C >= (98/225) g^2/h^4` (Theorem 4.3(i), the audited lcm bound). Hence the
  worst case over mismatch rivals in the slice is `Theta(L g^2/h^4)`, and
  over all rivals it is between `Omega(g^2/h^4)` and
  `O(L g^2/h^4)`. The `L` factor is settled for mismatch rivals in the
  slice and open in general (in particular for letter-matching pairs,
  which are covered only by the lcm bound).
* **(c) N* consequence: no change of target.** The family gives
  `N*(B,L,delta) >= c t h^4/(L g^2)` for `B >= h+g`, the same order as
  `X5(2)`'s `c_B B^4 t/L` at `g = 1`; it does not force `N*` beyond the
  known order. A pair at the lcm scale `Theta(1/h^4)` (if one existed)
  would enlarge `N*` by a factor `L`; the family does not exhibit one and
  the question stays open (Sec. 5).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | (a) `O(nL)` decoder with `(P-sound)` and `(P-complete)` on `R2_open'` | **NOT CONSTRUCTED, NOT REFUTED**; exact blocking gap identified (Sec. 6) |
| 2 | (b) Worst-case separation over unequal-length pairs in `(L,h_S,h_T,gcd)` | **PROVED** `Theta(L g^2/h^4)` for mismatch pairs in the adjacent same-`gcd` slice (Thms 3.1, 4.3); general slice between `Omega(g^2/h^4)` and `O(L g^2/h^4)` |
| 3 | Matching `N*` consequences | **No target change proved**: family gives `N* >= c t h^4/(L g^2)`, same order as `X5(2)` at `g=1`; lcm-scale enlargement of `N*` remains **OPEN** |
| 4 | `X8'` / milestone 2 | **OPEN**; `R2_open'` not discharged |

## 1. Setting and imports

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
`eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`; `C_506 = C_506(L)` is the class of primitive circular DNA
words with `h = |S| >= L >= 2` and singleton own-length `L`-spectrum fibre;
`q_S` is the law of one oriented read of length `L` at a uniform start;
`n` reads are iid; the estimator gets neither `h` nor `B`.

```
R2(L)       = {S in C_506 : ceil(6L/5) <= |S| < K},  K = ceil(L sqrt(V^L)),  V = 3307/3136
R2_open'    = {400<=L<410, dmin<8L/25-1} u {410<=L<4000, dmin<29L/100-1}
              u {L>=4000, dmin<13L/50-1}
C(P,Q)      = sup_{0<s<1} -log BC_s(P,Q),   BC_s(P,Q) = sum_y P(y)^{1-s} Q(y)^s
lcm         = lcm(h_S,h_T),   g = gcd(h_S,h_T)
Rbar_W      = (1/h_W) sum_x R_{W_x},   R_w(y) = prod_{i: w_i != A} K(y_i|w_i)/K(y_i|A)
q0          = K(.|A)^{tensor L}
r^a_i(y)    = K(y_i|a)/K(y_i|A)
```

`R2_open'` is the remaining set of the final note
([r2-low-distance-final-506.md](r2-low-distance-final-506.md) Sec. 3.2,
quoted in the shared verifier note). `dmin` is the minimum pairwise Hamming
distance of the `L`-windows.

Imported at audited scopes: the support/TV theorem
`C >= (98/225)/lcm^2` for `p_S != p_T`
([r2-low-distance-closure-506.md](r2-low-distance-closure-506.md)
Theorem 3.1, audited); the Bernstein/Chernoff machinery of the
unequal-length note Lemmas 4.1-4.3
([r2-low-distance-unequal-506.md](r2-low-distance-unequal-506.md), audited
in [r2-low-distance-unequal-audit-506.md](r2-low-distance-unequal-audit-506.md),
which repairs the Lemma 4.3 proof and keeps its constant); Definition P/V,
`X5(2)` and the `N*` yardstick
([composition3-promise-506.md](composition3-promise-506.md) Sec. 1.2 and
`X5`); the shared `VERIFY_u`
([shared-verify-composition-506.md](shared-verify-composition-506.md)
Sec. 2.2); and the tier branches with the tag-5 retune. Where a note and
its audit disagree, the audit's corrected statement is used.

Two elementary facts used repeatedly (proved in the unequal note Sec. 1 and
reused): `C(P,Q) <= KL(P||Q) <= chi2(P||Q)`, and for `q0`-products of the
factors `r^a_i`, independence across positions.

Companion finite verifier:
[verify_506_r2_open_rivals.py](verify_506_r2_open_rivals.py) (standard
library only; exact `int`/`Fraction`; no Monte Carlo; 189 exact checks).

## 2. The generalised run-insert family

Fix `L >= 400`, `h >= 2L` and `g >= 1` with `g | h`. Put

```
S_h    = A^{h-L-1} C G T A^{L-3} C        (length h)
T_{h,g}= A^{h+g-L-1} C G T A^{L-3} C      (length h+g)
```

so `S_{2L} = F_L` and `T_{2L,1} = T_L` are the audited counterexample pair of
the unequal note. Write `r1 = h-L-1` for the first `A`-run of `S_h`.

### 2.1 Membership and the singleton fibre

**Lemma 2.1 (proved here).** For `L >= 400`, `h >= 2L`, `g | h` and
`h+g < K`: `S_h, T_{h,g} in C_506 cap R2_open'`, `gcd(h,h+g) = g`, and the
two words are not rotations of one another.

*Proof.* Lengths differ (`g >= 1`), so no rotation identifies them.
Primitivity: each word has a unique `G`; a nontrivial period would write the
word as `U^k`, `k >= 2`, forcing the `G`-count to be a multiple of `k`.

`R2`: `h, h+g >= 2L >= ceil(6L/5)`; and `h+g < K` gives
`h+g < L sqrt(V^L)` because `K = ceil(L sqrt(V^L)) < L sqrt(V^L)+1`.
`R2_open'`: `dmin <= 2`. For `T_{h,g}` the windows `A^L` and `A^{L-1}C`
both occur and differ in one position. For `S_h` the windows `A^{L-1}C`
and `A^{L-2}CG` both occur and differ in exactly two positions. Every
threshold in `R2_open'` is at least `8L/25-1 >= 127` at `L >= 400`. Hence
`dmin <` threshold.

`gcd`: `gcd(h,h+g) = gcd(h,g) = g` because `g | h`.

Singleton fibre. Vertices of the de Bruijn graph are the `(L-1)`-mers,
edges the `L`-windows with multiplicity. For either word the vertex
`A^{L-1}` has in-degree and out-degree `k+1`, where `k = h_W-2L` is the
number of `A^L` windows (`k = h-2L` for `S_h`, `h+g-2L` for `T_{h,g}`);
every other vertex has in-degree and out-degree `1`. Indeed the starts at
distance `d` from the first `C` give `A^{L-1}C` at `d = L-1`, `A^L` for
each `d >= L` (there are `k` of them) and the loop is the only way to enter
or leave `A^{L-1}` more than once; the remaining windows are distinct by
the `G`-position and by the second-`C` position exactly as in the unequal
note Lemma 2.1. Deleting the `k` loop edges leaves in-degree = out-degree
`= 1` everywhere, i.e. one directed cycle. Every Euler circuit is that
cycle with all `k` identical loops inserted at the unique visit to
`A^{L-1}`, so the cyclic word, hence the truth, is unique. `[]`

Finite corroboration: verifier block B brute-forces the full `L`-spectrum
fibre over all `4^h` words at `(L,h) = (4,8)`, for both words: the fibre is
exactly one rotation class. Block C checks the degree/loop counts at
`L = 400` for `(h,g) = (800,1), (1000,5), (1200,4)`.

### 2.2 Window identity

**Lemma 2.2 (proved here).** For `h >= 2L`, `Sum_{T_{h,g}} = Sum_{S_h} + g`
as multisets of window terms, where `Sum_W(y) = sum_{x} R_{W_x}(y)` over
the `h_W` starts.

*Proof.* Since `r1 = h-L-1 >= L-1`, the starts in the first `A`-run with
distance `d >= L` are exactly the pure `A^L` windows. `T_{h,g}` has first
run `r1+g`, so it has `g` more such starts than `S_h`; every other start
gives literally the same window (the rest of the word is unchanged and the
run is long enough that no window reaches past the neighbouring block).
`[]`

Finite corroboration: block B/C compare the full window multisets at small
`L` and at `L = 400`.

### 2.3 Variance and the separation upper bound

**Lemma 2.3 (proved here).** For `h >= 2L`, with `h_T = h+g`,

```
Var_{q0}(Rbar_{S_h}) <= 4991250 L / h^2,      Rbar_{S_h} >= 1/115.
```

*Proof.* `Sum_{S_h}` is a sum of `h` terms. The `h-2L` pure terms are the
constant `1`; the other `2L` terms are products of at most three independent
factors `r^a_i` at distinct read positions, with second moment at most
`55^3 = 166375` (`E[r^2] = 46327/855 <= 55`, verifier block A). Every read
position lies in at most `5` of the `2L` nonconstant terms, so a term
overlaps at most `15` terms and the number of ordered overlapping pairs is
at most `30L`; Cauchy-Schwarz gives
`Var(Sum) <= 30L * 166375 = 4991250 L`, hence
`Var(Rbar) = Var(Sum)/h^2 <= 4991250 L/h^2`. For the minimum,
`Sum >= (h-2L) + sum_{t=0}^{L-3} s_t >= (h-2L) + (L-2)/57` (each `s_t >=
1/57`), so `Rbar >= 1 - 2L/h + (L-2)/(57h) >= (L-2)/(57h)`, and at
`h >= 2L` this is `>= (L-2)/(114L) >= 1/115` (`45600 <= 115*398`). `[]`

Finite corroboration: block D recomputes the incidence bound at
`L = 400` and the exact `Var(Rbar)` at `L = 7`, `h = 14, 20`.

**Theorem 3.1 (family upper bound; proved here).** In the setting of
Lemma 2.1,

```
C(q_{S_h}, q_{T_{h,g}}) <= C_1 L g^2 / h^4,      C_1 = 115^2 * 4991250 = 66009281250.
```

*Proof.* By Lemma 2.2, with `Rbar = Rbar_{S_h}`,

```
q_T/q_S - 1 = g (1 - Rbar) / (h_T Rbar),
chi2(q_T||q_S) = E_{q0}[ g^2 (1-Rbar)^2 / (h_T^2 Rbar^2) ]
              <= g^2 * 115^2 * Var(Rbar) / h_T^2
              <= 115^2 * 4991250 * L g^2 / (h_T^2 h^2)
              <= C_1 L g^2 / h^4,
```

using `E Rbar = 1`, `Rbar >= 1/115`, `h_T >= h`, and
`C <= KL <= chi2`. `[]`

## 3. Lower bounds for every unequal-length pair

Let `S,T in C_506`, `h_S != h_T`, `h = max(h_S,h_T)`, `g = gcd(h_S,h_T)`,
`d = max_a |freq_a(S) - freq_a(T)|`.

**Lemma 4.1 (quantisation; as in the unequal note Sec. 4, reused).** Each
nonzero difference `freq_a(S)-freq_a(T)` is a multiple of
`g/(h_S h_T) = 1/lcm`; at least two are nonzero and they sum to zero, so
`sum_a |...| >= 2/lcm` and `d >= g/(2 h_S h_T) >= g/(2h^2)`.

**Lemma 4.2 (Bernstein; imported, audited).** The letter-count statistic of
the unequal note Lemma 4.2 satisfies, under both `q_S` and `q_T`, a
Bernstein mgf bound with common `B = L` and variance proxy `V`, and
Lemma 4.3 (audit-repaired) gives
`C(q_S,q_T) >= (1/8) Delta^2/(V + L Delta)` with `Delta = lambda L d`.

**Theorem 4.3 (lower bounds; proved here from the audited lemmas).**

```
(i)  for every S,T in C_506 with h_S != h_T:
         C(q_S,q_T) >= (98/225) g^2/h^4,   h = max(h_S,h_T), g = gcd(h_S,h_T);
(ii) for the family truth S_h of Sec. 2 (L >= 400, h >= 2L) and every
     T in C_506 with |T| != h, T not a rotation of S_h, and letter
     frequencies different from S_h's:
         C(q_{S_h},q_T) >= (lambda^2/192) L g^2/H^4,
     where g = gcd(h,|T|) and H = max(h,|T|).
```

*Proof.* (i) is the audited support/TV theorem:
`C >= (98/225)/lcm^2 = (98/225) g^2/(h_S^2 h_T^2) >= (98/225) g^2/h^4`.

(ii) This is the audited Lemma 4.2/4.3 ledger of the unequal note applied
to the truth `S_h`, whose whole word has only four non-`A` letters. For the
maximising letter `a`, `V_S <= L`: every window of `S_h` contains at most
four non-`A` letters, so for `a = A`, `Var(N_A) = Var(N_nonA) <=
E[N_nonA^2] <= 16`, and for `a != A`, `N_a in [0,2]` gives `Var <= 1`.
Under `T`, `Var(N_a) <= L^2 freq_a(T) <= L^2(freq_a(S_h)+d)` (and
`Var(N_A) <= L^2(freq_{nonA}(S_h)+d) = L^2(4/h+d)`); with
`freq_C(S_h) = 2/h`, `freq_G(S_h) = freq_T(S_h) = 1/h`, `h >= 2L`, this
gives `V_T <= L/4 + lambda^2(2L + L^2 d) <= 3L + L^2 d`. So
`V = max(V_S,V_T) <= 3L + L^2 d`, the same ledger as the unequal note.

*Case 1, `2L^2 d <= 3L`:* `V + L Delta <= 3L + (3/2)L + (3/2)L = 6L`, so
`C >= (1/8) Delta^2/(6L) = lambda^2 L d^2/48 >= lambda^2 L g^2/(192 h^4)`
(using `d >= g/(2h^2)`).
*Case 2, `2L^2 d > 3L`:* `V + L Delta <= 3L + 2L^2 d <= 4L^2 d`, so
`C >= (1/8) lambda^2 L^2 d^2/(4L^2 d) = lambda^2 d/32
>= (lambda^2/64) L g^2/h^4` (`d >= g/(2h^2)` and `h^2 >= L g`).
The weaker constant is `lambda^2/192`. `[]`

**Corollary 4.4 (the slice is pinned).** For `L >= 400`, `h >= 2L`,
`g | h`, `h+g < K`, the worst-case separation over letter-mismatch rivals
in the slice `(h_S,h_T,gcd) = (h,h+g,g)` satisfies

```
(lambda^2/3072) L g^2/h^4  <=  W  <=  C_1 L g^2/h^4,
```

so `W = Theta(L g^2/h^4)` (the lower constant uses `H = h+g <= 2h` in
Theorem 4.3(ii)). Over all rivals (including letter-matching ones) the
uniform lower bound is the lcm scale `(98/225) g^2/h^4`.

*Proof.* Upper: Theorem 3.1 (the explicit rival `T_{h,g}` is a
letter-mismatch rival). Lower: Theorem 4.3(ii) applied to every
letter-mismatch rival of `S_h` of length `h+g`. Theorem 4.3(i) is uniform
over all rivals. `[]`

## 4. Where the `L` gap is

The two bounds of Corollary 4.4 agree in order. The remaining uncertainty is
only in the general slice (not necessarily adjacent lengths, and
letter-matching pairs): there the best uniform lower bound is `g^2/h^4`
(Theorem 4.3(i)) while the family only shows `W <= C_1 L g^2/h^4`. A pair at
the lcm scale `Theta(1/h^4)` would close the gap from below; the family
`T_{h,g}` is a factor `L` above it. The audited `F_L` counterexample and its
matching `F_L` lower bound show that the factor `L` is real for the `F_L`
home class, so the gap is not an artefact of the lcm method.

## 5. Consequences for `N*`

Use the standard two-point bound (proved, e.g., by Le Cam: for two truths
`S,T` with `|S|,|T| <= B`, the minimax error at `n` reads is at least
`(1/2)(1-TV(q_S^n,q_T^n))`, and `TV(P^n,Q^n) <= sqrt(1 - e^{-2nC(P,Q)})`,
so `N*(B,L,delta) >= c t / C(S,T)` with `t = log2(1/delta)`).

**Proposition 5.1 (proved here).** In the setting of Theorem 3.1, for
`B >= h+g`,

```
N*(B,L,delta) >= c t h^4 / (L g^2).
```

In particular at `g = 1` this is `c t h^4/L`, the same order as `X5(2)`'s
`N* >= c_B B^4 t/L`. Hence the exhibited `R2_open'` rival does not force
`N*` beyond the already-known `X5(2)` order.

*Proof.* Combine the two-point bound with `C(S,T) <= C_1 L g^2/h^4`. `[]`

What this does and does not say. It gives the lower-bound consequence of
the close pair, of the same order as `X5(2)`. It does **not** prove
`X5(2)` is tight: that needs an estimator (an upper bound on `N*`). It does
**not** exclude a pair at the lcm scale: if `W* = Theta(1/h^4)` at `g=1`
existed, then `N* = Omega(h^4 t)`, a factor `L` above `X5(2)`'s order and a
genuine change of the yardstick. The family does not settle which
alternative holds. The target `N_A <= C N*` itself is unchanged; it is stated against
whatever `N*` is.

## 6. `X8'` on `R2_open'`: exact remaining obligations

The status is the final note's, quoted: `L < 400` is `SHORT`; `H_gamma3` is
tag 5; `R2_open'` is not discharged. No branch on `R2_open'` has both
`(P-complete)` on its home class and `(P-sound)` over all truths
`|S| <= B` (Definition P of [composition3-promise-506.md](composition3-promise-506.md)),
and the shared `VERIFY_u` is not sound by itself.

The rival analysis gives the following exact reduction of the list route
suggested by the packet.

**Reduction 6.1 (candidate-list branch; conditional, stated here).** Fix
`L`, `B`, and a threshold `tau > 0`. Suppose an `O(nL)` procedure, on reads
`Y`, outputs a list `List(Y) subset C_506 cap R2_open'` such that

1. `S in List(Y)` whenever `|S| <= B` (containment of the truth), and
2. every `T in C_506 cap R2_open'` with `C(q_S,q_T) <= tau` and
   `|T| <= B` lies in `List(Y)` (containment of near rivals), and
3. `|List(Y)| <= 2^{c' u}` for the confidence exponent `u`.

Then maximum likelihood on `List(Y)` is a promise-certified branch with
`N_q = O(u/tau)`: `(P-complete)` and `(P-sound)` both hold at
`n >= C u/tau`, since for `T != S` in the list `C(q_S,q_T) >= W*` and the
union bound over at most `2^{c'u}` rivals gives error
`2^{c'u} e^{-n W*}`.

The branch is within a constant of `N*` iff `tau = Theta(W*)`: `(P-sound)`
needs `tau <= W*` (the closest rival is the hardest), containment needs
`tau >= W*`, and `N* = Omega(u/W*)` by two-point. The rival bounds give, in
the slice,

```
(98/225) g^2/h^4 <= W* <= C_1 L g^2/h^4,
```

a factor `L` uncertainty. If `tau` is chosen at the upper end (safe for
containment), then the union bound is `2^{c'u} e^{-u W*/tau}` with
`W*/tau` as small as `1/L`, which is not `2^{-u}`: the error bound fails
when `W*` is at the lcm end. Conversely, choosing `tau` at the lower end
risks missing near rivals. Thus **the list route closes exactly when the
worst-case separation is pinned within a constant**, which is the open
piece of Sec. 4.

What remains, precisely:

1. Pin `W*` within a constant in each `R2_open'` slice (or prove a direct
   lower bound `W* >= c L g^2/h^4` for all unequal pairs, which the family
   would match). The `F_L` slice is pinned by the audited unequal note;
   adjacent same-`gcd` mismatch slices are pinned here; general slices are
   open.
2. Construct the `O(nL)` candidate list of Reduction 6.1 (or an equivalent
   direct decoder) and bound its size. Nothing in the present notes does
   this; no lower bound against `O(nL)` algorithms is claimed.
3. Prove `(P-complete)` on the full `R2_open'` home class and `(P-sound)`
   for every truth `|S| <= B` under the shared `VERIFY_u`.

A negative finding for the "few near rivals" heuristic: the family gives a
near rival `T_{h,g}` for every divisor `g | h` with
`C <= C_1 L g^2/h^4`. At the crude threshold `tau = c/h^2` every divisor
`g <= c' h/sqrt(L)` qualifies, so a constant bound on the number of near
rivals does not follow from the present separation bounds; any "few"
statement must use more structure than separation alone.

## 7. What is proved, what is imported, what is open

**Proved here:** Lemma 2.1 (membership, primitive, singleton fibre),
Lemma 2.2 (window identity), Lemma 2.3 (variance and minimum), Theorem 3.1
(family upper bound), Theorem 4.3(i) (from the audited lcm theorem),
Theorem 4.3(ii) (variance ledger for the family truth), Corollary 4.4
(slice order), Proposition 5.1.

**Imported (audited):** the support/TV theorem and equal-length `(LOW-D)`;
the Bernstein/Chernoff lemmas of the unequal note with the audit's repair;
Definition P/V, `X5(2)`, the shared `VERIFY_u`, and the tier branches.

**Finite computations (evidence only):** the 189 checks of
[verify_506_r2_open_rivals.py](verify_506_r2_open_rivals.py): channel
moments, the variance ledger constants, the full-fibre brute force at
`L=4, h=8`, the window identity, the de Bruijn degrees/loops at `L=400`,
the incidence count at `L=400`, the exact variance at `L=7`, the lower-bound
arithmetic and the `N*` order comparison. Universal statements (`L >= 400`,
all pairs) are the arguments in the text.

**Open:** the constant-factor value of `W*` in general slices; the lcm-scale
pair question; the list construction and its size; `(P-sound)` and
`(P-complete)` on `R2_open'`; full `X8'` and milestone 2.

**Failed approaches (recorded, not evidence).** The clean identity
`Sum_T = Sum_S + g` fails when `h < 2L` (first or second `A`-run shorter
than `L`), so the family argument is restricted to `h >= 2L`. The variance
ledger `V <= 3L + L^2 d` uses that the family truth has only four non-`A`
letters; for an arbitrary `S` the maximising letter can be abundant in both
words and the same ledger gives no `L` factor, which is why Theorem 4.3(ii)
is stated for `S_h` and the general lower bound is only the lcm scale. The
"few near rivals" count at threshold `c/h^2` is not small by separation
alone.

## Ledger

* **Question.** Settle `X8'` on `R2_open'` at `L >= 400`, `eps = 1/20`:
  (a) an `O(nL)` decoder with `(P-sound)`/`(P-complete)` certificates at
  `N*` scale via few near rivals; (b) the worst-case separation order over
  unequal-length pairs in `(L,h_S,h_T,gcd)` and its `N*` consequences;
  (c) otherwise the largest self-contained piece.
* **Result.** (a) **not constructed, not refuted**; exact blocking gap:
  the list route needs `tau = Theta(W*)` and `W*` is known only up to a
  factor `L` (Reduction 6.1). (b) **proved** `Theta(L g^2/h^4)` for
  letter-mismatch rivals in the adjacent same-`gcd` slice
  (`(lambda^2/3072) L g^2/h^4 <= W <= C_1 L g^2/h^4`, Thm 3.1 + Thm 4.3(ii)),
  and `Omega(g^2/h^4)` in general (Thm 4.3(i)); the `L` factor is settled
  for mismatch rivals in the slice and open in general. (c) The `N*` consequence is
  `N* >= c t h^4/(L g^2)`, the same order as `X5(2)` at `g=1`; no target
  change is forced, and an lcm-scale pair would enlarge `N*` by `L` but is
  neither exhibited nor excluded. `X8'` and milestone 2 remain **open**.
* **Epistemic class.** Proved analytic results (Lemmas 2.1-2.3, Thm 3.1,
  Thm 4.3(i)-(ii), Cor. 4.4, Prop. 5.1), exact finite computations (189
  checks), and explicit open statements. No Lean, no general lower bound
  against `O(nL)` algorithms, no milestone completion.
* **Assumptions.** `#506` scope lock; exactly `eps = 1/20`; `C_506`,
  `R2`, `R2_open'` as quoted; Definition P/V, shared `VERIFY_u`, `X5(2)`;
  the audited support/TV theorem and Bernstein lemmas at their scopes.
* **Evidence.** Proofs in Secs. 2-5; the reduction and obligations in
  Sec. 6; [verify_506_r2_open_rivals.py](verify_506_r2_open_rivals.py);
  the unequal note and audit, the closure note and audit, the final note,
  [composition3-promise-506.md](composition3-promise-506.md) and
  [shared-verify-composition-506.md](shared-verify-composition-506.md)
  with their audits, at `origin/optimal-noisy` `704ed1f`.
* **Failed approaches.** As listed in Sec. 7.
* **Recommended next packet.** (i) Extend the variance ledger of
  Theorem 4.3(ii) past the family truth, or decide `W*` within a constant
  for general slices (the lcm-scale pair question). (ii) Build the `O(nL)`
  candidate list of Reduction 6.1 for the `F_L` slice (where `W*` is
  pinned) and test it against the shared `VERIFY_u`; this is the smallest
  concrete `X8'` target. (iii) Audit this note's Secs. 2-4 independently.
* **Branch and commit.** `research/506-s49-r2open-20261212`, based on
  `origin/optimal-noisy` at `704ed1f`; verifier and note committed on the
  branch (signed). Not merged.

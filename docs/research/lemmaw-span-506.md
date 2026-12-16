# Lemma W by span-`L` statistics outside `F_A`: a proved same-length
# separation at exponential `B` (covering the Theorem Blind pair), and a
# precise obstruction for studentised width-`L` coordinate checks near
# `B ~ L` (#506, milestone 2, leaf O7)

Status: **research note, one proved positive theorem on a named class
(Theorem SpanPos: same-length Lemma W, read-dependent candidates, for
`L >= 32` and `B > 2^{L-2}`, by a subsampled deconvolved width-`L`
coordinate check with a fixed threshold) and one proved obstruction for a
precisely defined studentised width-`L` coordinatewise class
(Theorem SpanObs: at `B = 2L+12` those checks accept a wrong in-class
candidate with probability `>= 7/8` at `n >= C N*` for every fixed `C`),
both modulo the audited imports of §1; independently audited in
[lemmaw-span-506-review.md](lemmaw-span-506-review.md) §0 (PASS with
repairs R-SPAN-1–R-SPAN-6, 2026-12-16, applied inline).**
Session 50, 2026-12-16, branch `research/506-s50-o7span-20261215`, based
on `origin/optimal-noisy` at `33ea2364` (which contains the audited
`o7select` packet: Theorem Blind, Theorem Imp-F, Theorem QL, with
repairs R1–R4). It attacks gap-map leaf O7 (Lemma W outside `F_A`, by
span-`L` / width-`L` or growing-order statistics). It does **not** prove
Lemma W in general, does not close O7 (O7 stays **OPEN**, E27 keeps its
label), proves no general lower bound, and claims no milestone
completion. Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); Lemma W
in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0; Theorem Blind /
Theorem Imp-F / Theorem QL in [lemmaw-select-506.md](lemmaw-select-506.md)
(audited PASS with repairs R1–R4 in
[lemmaw-select-506-review.md](lemmaw-select-506-review.md)); the exact
width-`L` second moment (base `V = 3307/3136`) and the `Psi_W`/`Psi_N`
obstruction (Theorem P3 item 4) in [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md)
(audited); the restricted shared check `Psi^sharp` in
[psound-selfcheck-506.md](psound-selfcheck-506.md) (audited, no FAIL).

Companion finite verifier:
[`verify_506_lemmaw_span.py`](verify_506_lemmaw_span.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point; 2,552 exact checks, about 6 s).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **verified finite** (exact bounded
computation; listed instances only), **evidence**, conjectures labelled
**open**.

## 0. Result

Fix `L >= 2`, `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^{-1}` (diagonal `59/56`, off-diagonal `-1/56`), `b_L = (31/28)^L`,
`u >= 3` an integer, `delta = 2^{-u}`, `G = 10^9`, and the dispatch
ceiling `U = max{u0 in [0,n+L+1] : G u0^4 u <= nL}` (width9 §0, at
`ti = u`). For a width-`L` word `w` and one read `Y` put
`T_w(Y) = prod_{i=0}^{L-1} M(w_i, Y_i)` (the deconvolved width-`L`
coordinate of [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §2); for a
circular word `x` of length `>= L`, `p_x(w) = D_w(x)/|x|` is its
normalised width-`L` spectrum and `E_x[T_w] = p_x(w)`.

### Theorem SpanPos (same-length Lemma W at exponential `B`; proved here modulo §1 imports)

*Let `L >= 32`, `B > 2^{L-2}`, `u >= 3`, `delta = 2^{-u}`, and
`C_1 = 10^15`. The deterministic length-blind predicate `Psi_span` of §2
(header `L <= m <= U`; subsampled deconvolved width-`L` frequencies over
the first `n_1 = floor(n/(2m))` reads, `m = |g|`; accept iff
`|Pdec(w) - p_g(w)| <= 1/(4U)` for every `w` in the support of `p_g`) has
worst-case `O(nL)` word-RAM work for every `n >= 1`, and for every truth
`S in C_506(L)` with `h = |S| <= B`, every `n >= C_1 N*(B,L,2^{-u})`, and
every candidate `g` of length `m` (read-dependent allowed):*

- *(complete) if `g` is a rotation of `S` (so `m = h`),
  `Pr[Psi_span accepts g] >= 1 - 2^{-u}`;*
- *(sound, same length) if `m = h` and `g` is not a rotation of `S`,
  `Pr[Psi_span accepts g] <= 2^{-u}`.*

*(Arbitrary `delta`; audit repair R-SPAN-3, 2026-12-16.)* For every
`0 < delta <= 1/8`, put `u = ceil(log2(1/delta)) >= 3` and run
`Psi_span(..., u)`. Then `2^{-u} <= delta < 2^{-(u-1)}`, the same
worst-case `O(nL)` bound holds, and for every `n >= 5 C_1 N*(B,L,delta)`
the completeness and same-length soundness conclusions hold with
`2^{-u}` replaced by `delta`: indeed (J8) at `s' = u - log2(1/delta) in
[0,1)` gives `N*(B,L,2^{-u}) <= 5^{ceil(s'/2)} N*(B,L,delta) <=
5 N*(B,L,delta)`, so `n >= C_1 N*(B,L,2^{-u})` and the dyadic theorem
applies (the factor `5` is the absolute constant absorbed into `C_1`).

*In particular `Psi_span` satisfies the same-length clause of Lemma W
([b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0) on the named class
`L >= 32`, `B > 2^{L-2}`. The Theorem Blind pair of
[lemmaw-select-506.md](lemmaw-select-506.md) (`L >= 32`, prime
`h in (2^{L-2}, 2^{L-1})`, `B = h`, both words in `C_506(L)`, identical
order-`<=4` profiles) is a test instance: at some `w` in the support of
`p_g` the exact rational gap satisfies `|p_S(w) - p_g(w)| >= 1/h`, the
threshold is `1/(4U) <= 1/(4h)`, and `Psi_span` rejects `g` under `S`
with probability `>= 1 - 2^{-u}` at `n >= C_1 N*(h,L,2^{-u})` (§2). The
mechanism is that at `B = Theta(2^L)` the promise `n >= C_1 N*` is
exponential in `L` with base `16^L` in `B^4`, which dominates the
deconvolved variance bases `b_L^2 = (961/784)^L < (5/4)^L` and
`V^L` below; near `B ~ L` it does not (Theorem SpanObs).*

### Theorem SpanObs (studentised width-`L` coordinate checks fail near `B ~ L`; proved here modulo §1 imports)

*Fix `L >= 2`, `u = 3` (`eps = 1/8`), `z = ln(4m/eps) = ln(32m)`,
`q_g(w) = sum_{v in Sigma^L} p_g(v) prod_{i=0}^{L-1} K(v_i,w_i)`,
`qhat(w) = (1/n) sum_{i=1}^n 1[Y_i = w]`,
`Pdec(w) = (1/n) sum_{i=1}^n T_w(Y_i)` (all `n` reads), and header
`L <= m <= U'` where
`U' = max{u0 in [0,n+L+1] : 3*2^23*u0^4 <= nL}` is the `G' = 2^23`
dispatch ceiling of `Psi_W` at `u = 3`. A width-`L` coordinatewise check
is specified by a subset `T(g) subset supp(p_g)` (possibly empty or
read-dependent) and deterministic read-dependent thresholds `tau_w`
satisfying the class lower bound below on every input; it accepts iff
the header passes and its acceptance condition holds for every
`w in T(g)`. The four classes of §4 are:*
- *SD (deconvolved): acceptance `|Pdec(w)-p_g(w)| <= tau_w` with
  `tau_w >= 3 b_L z/n`; contains `Psi_W` on the Lemma W candidate domain
  `L <= m <= U'` (take `T(g)=supp(p_g)` and its empirical-variance
  threshold);*
- *PD_c (deconvolved population-studentised, fixed `c > 0`): same
  acceptance condition with `tau_w >= c sqrt(Var_g(T_w) z/n)` (`Var_g`
  under the candidate read law);*
- *SN (noisy): acceptance `|qhat(w)-q_g(w)| <= tau_w` with
  `tau_w >= 3 z/n`; contains `Psi_N` on `L <= m <= U'`
  (`T(g)=supp(p_g)`);*
- *PN_c (noisy population-studentised, fixed `c > 0`): same acceptance
  with `tau_w >= c sqrt(q_g(w)(1-q_g(w)) z/n)`.*

*For every fixed `C > 0` and `c > 0` there are `L >= 10`, `B = 2L+12`
and `n >= C N*(B,L,1/8)` at which every check in these classes accepts
each of the wrong in-class candidates separately with probability
`>= 7/8`: for the cross-length two-run pair
`S_L = A^(L+5)C`, `g_L = A^(L+12)CA^(L-2)C` and for the same-length pair
`S_L`, `g'_L = A^(L+5)G` (both candidates in `C_506(L)`; the `>= 7/8`
bound is per candidate). Hence no check in classes SD/PD_c/SN/PN_c
satisfies Lemma W (same-length or cross-length) uniformly near `B ~ L`.*

The proof (§§3–4) is a typicality argument: at `n = poly(L)` reads, with
probability `>= 7/8` every deconvolved coordinate value on every read has
Hamming distance `> L/25` from its pattern, so `|T_w| <= e^{-L/10}` and
`|Pdec(w)| <= e^{-L/10}` for all `w` simultaneously, while the
studentised thresholds are `>= 2` (deconvolved; for PD_c via the exact
lower bound `Var_g(T_w) >= V^L/m - 1` with `V = 3307/3136`, verifier
blocks [A]/[D]) resp. dominate the exponentially small noisy gaps
(noisy classes). This reproves the audited `Psi_W`/`Psi_N` obstruction
(Theorem P3 item 4 of [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md),
imported audited) by an independent route and extends it to the
population-studentised forms and arbitrary coordinate subsets. It does
not cover fixed-threshold width-`L` checks (Theorem SpanPos is one, and
works only at exponential `B`), non-coordinatewise functionals, or
likelihood-ratio statistics (§5).

**Cross-length, honestly.** Theorem SpanPos is same-length only
(`m = h` is used for the gap `>= 1/m` and the threshold `1/(4U)`); the
cross-length integrality gap `1/lcm(h,m)` and the audited factor-`L`
`lcm` obstruction ([lemmaw4-506.md](lemmaw4-506.md) §4.4, audited) are
unchanged. Theorem SpanObs includes a cross-length pair. Lemma W in
general (near `B ~ L`, any statistic kind) and O7 remain **OPEN**;
E27 keeps its label; no other leaf is upgraded.

## 1. Setting and imports (audited scopes)

Benchmark, read law, `C_506`, `N*`, `U`, Definition P/V and Lemma W are
as in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0/§1 and
[composition3-promise-506.md](composition3-promise-506.md) §1–§3
(imported, audited). Exactly `eps = 1/20` throughout.

Imported audited inputs used, at their stated scopes:

- (J1) Bernstein form of [lemmaw4-506.md](lemmaw4-506.md) §4.3
  (audited PASS with repairs R1–R6): for iid summands in `[-1,1]` with
  variance `<= 1`, `Pr[|mean - E| >= tau] <= 2 exp(-3 n tau^2/10)` for
  `tau <= 1`. Used in §2 for the scaled summands
  `Z_i = (T_w(Y_i) - p_S(w))/b_L in [-1,1]`.
- (J2) Lemma W1 of [psound-wide-506.md](psound-wide-506.md) §2.2
  (audited PASS with repairs R-W1–R-W8): `|T_w - p_S(w)| <= b_L` and
  `Var_S(T_w) <= (16549/15680)^L <= b_L^2` for every `w, S` (the scaled
  variance is `<= 1`, as (J1) needs; exact constants in verifier [A]).
- (J3) Lower bound `N*(B,L,2^{-u}) >= c_B B^4 u/L` for `B > L`, `u >= 3`,
  with `c_B = (ln 2)/(684 v_5) > 1/60000`,
  `v_5 = 45472/855` ([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
  §7; audited context in [nstar-audit-506.md](nstar-audit-506.md) §1b;
  used identically in [lemmaw4-506.md](lemmaw4-506.md) §1(ii) and
  [lemmaw-adaptive-506.md](lemmaw-adaptive-506.md) §1 (I1), audited).
- (J4) Dispatch fact ([b-gt-l-width9-506.md](b-gt-l-width9-506.md) §1,
  from composition3 §X1' item 3, audited): if `n >= C N*(B,L,delta)` with
  `C c_B >= (4/3)G` and `B > L`, then `U >= B` (with `ti` as in §0).
- (J5) Lemma Upoly of [psound-wide-506.md](psound-wide-506.md) §4.1
  (audited, modulo the audited nstar8 lemmas there):
  `N*(B,L,2^{-u}) <= 4 B^4 (B+u)` for all `B >= L >= 2`, `u >= 3`.
- (J6) Two-run family membership (Proposition 4.1 of
  [psound-wide-506.md](psound-wide-506.md) §4.2, audited PASS with
  repairs R-W1–R-W8): for `L >= 10`, `S_L = A^(L+5)C` and
  `g_L = A^(L+12)CA^(L-2)C` are primitive, both in `C_506(L)`, with
  `D_9(g_L) = 2 D_9(S_L)` and width-`L` gap `1/m` at `A^L`.
- (J7) Theorem Blind of [lemmaw-select-506.md](lemmaw-select-506.md)
  (audited PASS with repairs R1–R4): blind pairs at `L >= 32` with
  prime `h in (2^{L-2}, 2^{L-1})`, used in §2 only as the test instance.
- (J8) `N*` exponent-shift stability (`X2'(c)` of
  [composition3-promise-506.md](composition3-promise-506.md) §X2';
  PROVED and audited): for every `s' >= 0`,
  `N*(B,L,t+s') <= 5^{ceil(s'/2)} N*(B,L,t)` uniformly in `B,L`. Used
  in §2 to extend the dyadic failure `2^{-u}` to all
  `0 < delta <= 1/8` with factor `5`.

Everything else is proved here or is finite (verifier). The elementary
bounds `ln(1+x) <= x`, `ln x <= 2(sqrt(x)-1)`, `e^x >= x^k/k!`, and the
standard Chernoff bound `Pr[Bin(L,p) <= aL] <= exp(-L D(a||p))`
(`a < p`) are used in §3; their rational constant forms are verifier
block [B].

## 2. Theorem SpanPos: the subsampled fixed-threshold width-`L` check

**The check.** `Psi_span(g, reads, u)`: compute `m = |g|` and `U`
(integer binary search; `O(log(n+L+1))` word operations, absorbed in
`O(nL)`). Reject if `m < L` or `m > U`. Otherwise list the distinct
cyclic `L`-windows `W_g` of `g` (`O(mL)` time), set
`n_1 = floor(n/(2m))` (reject if `n_1 = 0`), compute for the first `n_1`
reads and each `w in W_g`

```
Pdec(w) = (1/n_1) sum_{i<=n_1} prod_{j=0}^{L-1} M(w_j, Y_{i,j}),
```

and accept iff `|Pdec(w) - p_g(w)| <= 1/(4U)` for all `w in W_g`.
It is deterministic and length-blind (uses only `n, L, u, g`, the reads).

**Runtime (all `n >= 1`; audit repair R-SPAN-5, 2026-12-16).** On
header-passing inputs `L <= m <= U`, so `m^4 <= U^4 <= nL/(Gu)` and,
since `U >= m >= L`, `Gu L^3 <= n`; in particular `L <= n` and
`m^2 <= sqrt(nL/(Gu)) <= n`. The `m` cyclic `L`-windows of `g` are
listed and deduplicated deterministically (for example by sorting or
pairwise comparison of length-`L` strings) in `O(m^2 L) <= O(nL)` word
operations. For the exact deconvolved frequencies, each factor is
`M(w_j,Y_{i,j}) = 59/56` on a match and `-1/56` on a mismatch, so with
`k_{i,w} = #{j : w_j != Y_{i,j}}`,

```
T_w(Y_i) = (-1)^{k_{i,w}} 59^{L-k_{i,w}} / 56^L.
```

Precompute the integer numerators `c_k = (-1)^k 59^{L-k}`
(`0 <= k <= L`) and `56^L` by repeated multiplication by one-word
constants (`O(L^2)` word operations, dominated by `O(nL)` since
`L^2 <= L^3 <= n <= nL` here); scan each pair `(i,w)` once to count
`k_{i,w}` (`O(L)` word operations), accumulate
`S_w = sum_i c_{k_{i,w}}` as an `O(L + log n)`-bit integer (the
addition costs `O((L + log n)/word + 1) <= O(L)` word operations under
the `Theta(log(nL+2))`-bit word-RAM model, subsumed by the scan), and
test `|S_w m - n_1 56^L D_w(g)| * 4U <= n_1 56^L m` exactly. The
frequencies cost `O(n_1 * |W_g| * L) <= O(n_1 m L) <= O(nL/2)` by
`n_1 <= n/(2m)`; the final `|W_g| <= m <= n` comparisons cost
`O(mL) <= O(nL)`. Header-failing inputs cost `O(log(n+L+1))`. Total
worst-case `O(nL)` (verifier block [G] instances).

**Uniform event.** Fix the truth `S` (`h <= B`). For each candidate
length `m' in [L,U]` let `n_1' = floor(n/(2m'))` and `Pdec_{n_1'}(w)`
the frequency over the first `n_1'` reads. By (J1)–(J2) applied to
`Z_i = (T_w(Y_i)-p_S(w))/b_L` at `tau = 1/(4U)` (note
`tau/b_L <= 1/(4U) <= 1` since `U >= 1`, `b_L >= 1`),

```
Pr[|Pdec_{n_1'}(w) - p_S(w)| > 1/(4U)]
  <= 2 exp(-3 n_1' / (160 b_L^2 U^2)),   b_L^2 = (961/784)^L.     (1)
```

There are at most `U` values of `n_1'` and `4^L` words `w`; at the
promise below every `n_1' >= 1` (from `n/(2U) >= 3`, proved next), so the
uniform event `max_{m',w} |Pdec_{n_1'}(w)-p_S(w)| <= 1/(4U)` has
probability `>= 1 - 2^{-u}` as soon as

```
3 n_1' / (160 b_L^2 U^2) >= (u+1) ln 2 + ln U + L ln 4 =: E'.     (2)
```

Since `ln 2 < 1` and `ln 4 < 2`, `E' <= (u+1) + 2L + ln U`. Also
`n_1' >= n/(2m') - 1 >= n/(2U) - 1`. It suffices that

```
n/(2U) >= 3*(160/3) b_L^2 U^2 (u+1),   (a)
n/(2U) >= 3*(160/3) b_L^2 U^2 (2L + ln U),  (b)
n/(2U) >= 3,                              (c)
```

for then `n_1' >= (160/3)b_L^2U^2 E'`: indeed, writing
`A = (160/3)b_L^2U^2(u+1)`, `B_0 = (160/3)b_L^2U^2(2L+lnU)` (both `> 1`
since `b_L >= 1`, `U >= 2`, `u >= 3`, `L >= 32`), (a)–(c) give
`n/(2U) >= 3 max(A,B_0)` and `>= 3`, hence
`n_1' >= n/(2U)-1 >= 3max(A,B_0)-1 >= A+B_0 >= (160/3)b_L^2U^2 E'`.

Now assume `L >= 32`, `B > 2^{L-2}`, `n >= C_1 N*(B,L,2^{-u})` with
`C_1 = 10^15`. By (J3)–(J4) (`C_1 c_B > 10^15/60000 = 5/3*10^10 >
(4/3)*10^9 = (4/3)G`, equivalently
`C_1 >= (4/3)G*60000 = 8*10^13` — audit repair R-SPAN-2, 2026-12-16;
verifier [H]) and `B > 2^{L-2} > L`, we have `U >= B > 2^{L-2}`. Also
`n >= G u U^4/L` by definition of `U`, so `n/(2U) >= G u U^3/(2L)`.

- (a) `G u U^3/(2L) >= 160 b_L^2 U^2 (u+1)` follows from
  `G u U/(4L) >= 160 b_L^2 u` (using `u+1 <= 2u`), i.e.
  `U >= 640 L b_L^2/G`. Since `b_L^2 = (961/784)^L < (5/4)^L`
  (`961*4 = 3844 < 3920 = 784*5`, verifier [A]) and
  `U > 2^{L-2} = 4^L/4`, it suffices that
  `(16/5)^L >= 2560 L/G`. Now `(16/5)^L >= binom(L,3)(11/5)^3` and
  `binom(L,3) = L(L-1)(L-2)/6 >= 155 L` for `L >= 32`; and
  `(16/5)^L/(2560L/G)` grows by the ratio `(16/5)L/(L+1) > 1`, so the
  inequality at `L = 32` (verifier [E]) implies it for all `L >= 32`.
- (b) With `u >= 3`, `G u U^3/(2L) >= 3G U^3/(2L)`; it suffices that
  `3G U/(2L) >= 160 b_L^2 (2L + ln U)`, i.e.
  `G U/L >= (320/3) b_L^2 (2L + ln U)`. Using `ln U <= 2 sqrt(U)`, split
  into `G U/(2L) >= (640/3) b_L^2 L` (b1) and
  `G U/(2L) >= (640/3) b_L^2 sqrt(U)` (b2). (b1) is
  `U >= 1280 L^2 b_L^2/(3G)`, implied by
  `(16/5)^L >= 5120 L^2/(3G)` (same binom/ratio argument; `binom(L,3)`
  is cubic in `L`). (b2) is `sqrt(U) >= 1280 L b_L^2/(3G)`; with
  `sqrt(U) > 2^{L/2-1} = (sqrt(2)^L)/2 >= (7/5)^L/2` (`sqrt(2) >= 7/5`
  since `49/25 < 2`, verifier [B]) it suffices that
  `(1/2)(28/25)^L >= 1280 L/(3G)`, again binom (`(28/25)^L >=
  binom(L,2)(3/25)^2`) plus ratio `(28/25)L/(L+1) > 1` for `L >= 9`
  (verifier [E] for `L = 32..300` and the ratio steps).
- (c) `G u U^3/(2L) >= 3` follows from `G*2^{3L-6} >= 2L` (using
  `U > 2^{L-2}`): `2^{3L-6}/L` grows by ratio `8L/(L+1) > 1` and holds
  at `L = 32` (verifier [E]).

**Decision.** On the uniform event (probability `>= 1 - 2^{-u}`),
completeness is immediate: if `g in [S]` then `p_g = p_S` and
`|Pdec(w)-p_g(w)| <= 1/(4U)` for every `w`, so `Psi_span` accepts
(the header passes since `m = h <= B <= U`).

Soundness (same length): suppose `m = h` and `g notin [S]`. Then some
`w in supp(p_g)` has `D_w(S) != D_w(g)`: otherwise
`sum_{supp(p_g)} D_w(S) = h = sum_{supp(p_g)} D_w(g)` forces
`D_L(S) = D_L(g)` everywhere, i.e. `g` in the own-length fibre of `S`,
which is `[S]`. Counts are integers, so
`|p_S(w)-p_g(w)| >= 1/h = 1/m >= 1/U`. On the uniform event,

```
|Pdec(w)-p_g(w)| >= 1/U - 1/(4U) = 3/(4U) > 1/(4U),
```

so `Psi_span` rejects. The candidate may be read-dependent: the uniform
event covers all `w in Sigma^L` and all `n_1'` values, hence the realised
`m` and its support (verifier block [F] is a finite instance of the
threshold arithmetic). []

*Blind pair.* For a Theorem Blind pair (`L >= 32`, `B = h in
(2^{L-2}, 2^{L-1})`), the class hypotheses hold (`B > 2^{L-2}`), the
exact gap at a separating `w in supp(p_g)` is `>= 1/h` (rational,
counts differ by `>= 1`), and the conclusion above is the claimed
rejection with probability `>= 1 - 2^{-u}`. The pair is separated by
`Psi_span` at `n >= C_1 N*(h,L,2^{-u})`, despite `gamma = 0` at every
order-`<=4` shape: `Psi_span` is outside `F_A` (it tests width-`L`
deconvolved coordinates in the support of `p_g`, with a fixed threshold
`1/(4U)` and a subsample cap, not batch-2 per-coordinate studentised
thresholds at order `<= 4`).

## 3. Typicality of width-`L` coordinates at polynomial `n`, and the exact factor `V`

**Lemma F2 (second-moment factor; proved here).** *For one read `Y`
from clean window `v` and pattern `w`, with
`T_w(Y) = prod_i M(w_i,Y_i)`,*
`E[T_w(Y)^2 | v] = prod_i f(v_i,w_i)` *where `f = V = 3307/3136` if
`v_i = w_i` and `f = U0 = 59/3136` otherwise. Hence for a truth `x`
and `w in supp(p_x)`,*
`E_x[T_w^2] >= p_x(w) V^L` *and*
`Var_x(T_w) >= p_x(w) V^L - p_x(w)^2 >= V^L/|x| - 1`;
*the final lower bound is asserted only for `w in supp(p_x)` (audit
repair R-SPAN-1, 2026-12-16).*

*Proof.* Given `v`, the `Y_i` are independent, so
`E[T_w^2|v] = prod_i sum_a M(w_i,a)^2 K(v_i,a)`. The per-position sums
are `V`/`U0` by direct `Fraction` computation over the four letters
(verifier block [A]; the identity is also the audited Lemma F of
[b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §2, imported audited at
that scope). Terms with `v = w` contribute `p_x(w) V^L`; all terms are
positive. `Var = E[T^2] - p_x(w)^2`, `p_x(w)^2 <= 1`, and for
`w in supp(p_x)` we have `p_x(w) >= 1/|x|`; this is where the support
restriction is used. Outside the support `p_x(w)=0`, `E_x[T_w]=0`, and
the displayed lower bound can fail: at `L = |x| = 100`,
`x = A^99 C`, `w = G^100`, `Var_x(T_w) = U0^100` while
`V^100/100 - 1 > 0` (verifier block [A]). []
(Finite exhaustive instance at `L = 3`: verifier [A].)*

**Lemma Typ (typicality; proved here).** *Let `x` be any circular word
of length `>= L`, `Y` one read from `x`, `w in Sigma^L`, and
`k = #{i : Y_i != w_i}`. Then*

```
Pr[k <= L/25] <= exp(-L/1250),   and on {k > L/25}, |T_w(Y)| <= exp(-L/10).
```

*Hence for `n` reads and any set `W` of patterns with `|W| <= m'`,*
`Pr[exists i, w in W : k_{i,w} <= L/25] <= n m' exp(-L/1250)`, *and on
the complementary event `|Pdec(w)| <= exp(-L/10)` for all `w in W`.
Also `q_x(w) := Pr[Y = w] <= (19/20)^L` for every `w`, so*
`Pr[exists i, w in W : Y_i = w] <= n m' (19/20)^L`.

*Proof.* Condition on the start `r`, `v_i = x_{r+i}`. The indicators
`1[Y_i != w_i]` are independent with
`Pr[Y_i != w_i] = 1/20` if `v_i = w_i` and `59/60` otherwise; both are
`>= 1/20`, so `k` stochastically dominates `Bin(L,1/20)` (couple
coordinatewise). Chernoff:
`Pr[k <= L/25] <= Pr[Bin(L,1/20) <= L/25] <= exp(-L D(1/25||1/20))`,
and `D(1/25||1/20) = (1/25)ln(4/5) + (24/25)ln(96/95)
>= (24/25)(1/96) - (1/25)(23/100) = 1/1250`, using
`ln(1+t) >= t/(1+t)` at `t = 1/95` and `ln(5/4) <= 23/100`
(`(5/4)^100 <= (65/24)^23 < e^23`; verifier [B]). On `{k > L/25}`,
`|T_w(Y)| = (59/56)^{L-k} (1/56)^k`, whose logarithm is
`L ln(59/56) - k ln 59 <= L(3/56) - (L/25)*4 = -149L/1400 <= -L/10`,
using `ln(1+t) <= t` at `t = 3/56` and `ln 59 >= 4`
(`e^4 < (87/32)^4 < 59`; verifier [B]). The union bounds are immediate.
For the noisy statement,
`q_x(w) = sum_v p_x(v) prod_i K(v_i,w_i) <= (19/20)^L`. []*

## 4. Theorem SpanObs: studentised width-`L` checks fail near `B ~ L`

**Classes (precise; audit repair R-SPAN-4, 2026-12-16).** Run at
`u = 3` (`eps = 1/8`), `z = ln(4m/eps) = ln(32m)`, header
`L <= m <= U'` where
`U' = max{u0 in [0,n+L+1] : 3*2^23*u0^4 <= nL}`. For a candidate word
`g` of length `m >= L`, let `p_g(w)=D_w(g)/m`,
`q_g(w) = sum_{v in Sigma^L} p_g(v) prod_{i=0}^{L-1} K(v_i,w_i)`,
`Pdec(w) = (1/n) sum_{i=1}^n T_w(Y_i)` (all `n` reads), and
`qhat(w) = (1/n) sum_{i=1}^n 1[Y_i = w]`; let
`supp(p_g) = {w : p_g(w) > 0}`. A width-`L` coordinatewise check is
specified by a subset `T(g) subset supp(p_g)` (possibly empty or
read-dependent) and deterministic read-dependent thresholds `tau_w`
satisfying the class lower bound below on every input. It accepts iff
the header passes and its acceptance condition holds for every
`w in T(g)`. Deconvolved acceptance is
`|Pdec(w)-p_g(w)| <= tau_w`; noisy acceptance is
`|qhat(w)-q_g(w)| <= tau_w`. Thus:
- class **SD**: deconvolved acceptance with `tau_w >= 3 b_L z/n`;
- class **PD_c** (fixed `c > 0`): deconvolved acceptance with
  `tau_w >= c sqrt(Var_g(T_w) z/n)`, where `Var_g` is the variance
  under the read law of `g`;
- class **SN**: noisy acceptance with `tau_w >= 3 z/n`;
- class **PN_c** (fixed `c > 0`): noisy acceptance with
  `tau_w >= c sqrt(q_g(w)(1-q_g(w)) z/n)`.

On the Lemma W candidate domain `L <= m <= U'`, `Psi_W` belongs to SD
(take `T(g)=supp(p_g)`; its empirical-variance threshold
`sqrt(24(s_x^2+2b_L^2 z/n)z/n)+3b_L z/n >= 3b_L z/n`) and `Psi_N`
belongs to SN (same support and
`sqrt(24(sN_x^2+2z/n)z/n)+3z/n >= 3z/n`), by their definitions
([psound-wide-506.md](psound-wide-506.md) §2.1).

**Theorem SpanObs.** *For every fixed `C > 0`, `c > 0` there exist
`L >= 10`, `B = 2L+12`, and `n >= C N*(B,L,1/8)` such that every check
in SD ∪ PD_c ∪ SN ∪ PN_c accepts `g_L` under `S_L`, and accepts
`g'_L = A^(L+5)G` under `S_L`, with probability `>= 7/8` (checks run at
`u = 3`).*

*Proof.* Let `B_L = 2L+12`, `n_L = ceil(4 C B_L^4 (B_L+3))`. By (J5),
`n_L >= C N*(B_L,L,1/8)`. For `L >= 10`, `B_L <= 4L` and `B_L+3 <= 5L`,
so `n_L <= 5121 max(C,1) L^5 =: nbound(L)` (verifier [D] grid).
Candidates have `m in {L+6, 2L+12} <= 4L`; `z = ln(32m) >= ln 64 > 4`
(`e^4 < 64`, verifier [B]). The header passes for large `L`:
`3*2^23*m^4 <= n_L L` follows from `m <= B_L` and
`4 C L (B_L+3) >= 3*2^23` eventually (verifier [D] instances).

Choose `L` large (depending on `C, c`) so that all of the following
hold; each is an exponential-beats-polynomial bound via
`binom(L,k) >= (L/2)^k/k!` (`L >= 2k`), with explicit thresholds and
finite instances at `(C,c) in {(1,1), (10^6,1), (1,1/10), (1,10)}` in
verifier [D]:

- (T1) `20484 max(C,1) L^6 e^{-L/1250} <= 1/8`: since
  `e^{L/1250} >= (L/1250)^7/5040`, it suffices
  `L >= 163872*5040*1250^7*max(C,1)`.
- (T2) `20484 max(C,1) L^6 (19/20)^L <= 1/8`: since
  `(20/19)^L >= binom(L,9)(1/19)^9`, it suffices
  `binom(L,9) >= 163872 max(C,1) L^6 19^9`.
- (A1) `12 b_L/n_L >= 2`: since `b_L = (1+3/28)^L >=
  binom(L,9)(3/28)^9`, it suffices
  `binom(L,9)(3/28)^9 >= nbound(L)/6`.
- (A2/V) `V^L >= 2m` and `c^2 V^L >= 2 m n_L`: since
  `V >= 21/20` (`3307/3136 >= 21/20`), `V^L >= binom(L,4)(1/20)^4`
  resp. `>= binom(L,10)(1/20)^{10}`; it suffices
  `binom(L,4)(1/20)^4 >= 8L` and
  `c^2 binom(L,10)(1/20)^{10} >= 2*(4L)*nbound(L)`.
- (B1) `12/n_L >= (19/20)^L`: suffices
  `binom(L,8)(1/19)^8 >= nbound(L)/12`.
- (B2) `(20/19)^L >= mn_L/(2c^2)`: suffices
  `binom(L,9)(1/19)^9 >= (4L*nbound(L))/(2c^2)`. (Also
  `q_g(w) <= (19/20)^L <= 1/2` for `L >= 14`, verifier [B].)

Membership (audit repair R-SPAN-6, 2026-12-16): `S_L, g_L in C_506(L)`
by (J6). For `g'_L = A^(L+5)G` of length `m=L+6`: the width-`L`
spectrum of a circular word determines its letter multiplicities, since
each position lies in exactly `L` cyclic `L`-windows, so summing letter
counts over the `m` windows gives `L` times the Parikh vector; hence any
word in the own-length width-`L` fibre of `g'_L` has Parikh vector
`(L+5,0,1,0)`, i.e. it is `A^(L+5)G` up to rotation. Thus the fibre is
the singleton `[g'_L]`; `g'_L` is primitive (its unique `G` rules out a
nontrivial rotational period), so `g'_L in C_506(L)`, and
`[g'_L] != [S_L]` (different Parikh vector; verifier [C] finite
spectra). Both candidates are wrong for `S_L`.

Acceptance on typical events. Deconvolved: by Lemma Typ with
`W = supp(p_g)` (`m <= 4L`), with probability `>= 7/8` (T1)
`|Pdec(w)| <= e^{-L/10}` for all `w`, hence
`|Pdec(w)-p_g(w)| <= 1 + e^{-L/10} <= 2`. Class SD: `tau_w >=
3b_Lz/n_L >= 12 b_L/n_L >= 2` by (A1) — accept. Class PD_c: by Lemma F2
under the candidate law, `Var_g(T_w) >= V^L/m - 1 >= V^L/(2m)` (A2/V),
so `tau_w >= c sqrt(Var_g z/n_L) >= c sqrt(2V^L/(m n_L)) >= 2` by (A2)
— accept. Noisy: by Lemma Typ, with probability `>= 7/8` (T2)
`qhat(w) = 0` for all `w in supp(p_g)`, so the deviation is `q_g(w) <=
(19/20)^L`. Class SN: `tau_w >= 3z/n_L >= 12/n_L >= (19/20)^L` by (B1)
— accept. Class PN_c: `Var_{N,g}(w) = q_g(w)(1-q_g(w)) >= q_g(w)/2 >=
(19/20)^L/(2m)` (using `q_g(w) >= p_g(w)(19/20)^L >= (19/20)^L/m` and
`q_g <= 1/2`), so `tau_w >= c sqrt(2(19/20)^L/(m n_L)) >= (19/20)^L`
by (B2) — accept. All statements are for the conjunction over
`T(g) subset supp(p_g)`, a fortiori over any subset. []
The `V = 3307/3136` base enters exactly through (A2/V): the
population-studentised deconvolved thresholds are exponential in `L`
(`sqrt(V^L)`) at `n = poly(L)`, hence `>= 2`, while the typical
empirical deviations are `<= 1 + e^{-L/10}`. The SD padding base is
`b_L = (31/28)^L` (the Lemma W1 range bound (J2)), not `V`.

*Relation to the audited obstruction.* Theorem SpanObs reproves, for
the two-run pair, the audited Theorem Obstruction for `Psi_W`/`Psi_N`
([psound-wide-506.md](psound-wide-506.md) §4.3; Theorem P3 item 4 of
[b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md)) — SD/SN above contain
both checks — by the independent typicality route, and extends
it to PD_c/PN_c, arbitrary coordinate subsets, and the same-length pair
(`S_L`, `g'_L`). It is not a benchmark lower bound: the read laws
differ (`TV >= 14/(15B^2)` by (J5)'s proof), pair/triple span-`L`
marginals separate the two-run pair
([b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §3, Theorem P2), and
Theorem SpanPos separates at exponential `B`.

## 5. Cross-length situation and what remains

Theorem SpanPos is same-length only. For `h != m` the normalised gap
can be as small as `1/lcm(h,m)` (audited Lemma G form, §1 of
[b-gt-l-width9-506.md](b-gt-l-width9-506.md)), the threshold `1/(4U)`
need not lie below it, and the audited factor-`L` obstruction applies
unchanged: no uniform-`C` cross-length statement at general `L` is
proved here, and the two-run pair (attaining gap `1/m` at width `L`)
remains cross-length. Theorem SpanObs's cross-length pair is the same
two-run family.

What remains open for Lemma W (and hence O7), precisely:

1. Near `B ~ L` (same or cross length), any statistic outside the
   obstructed classes SD/PD_c/SN/PN_c and outside `F_A`: e.g. a
   fixed-threshold width-`L` check whose threshold adapts to `p_g(w)`
   (Theorem SpanPos's fixed threshold needs `n` exponential in `L` at
   `B ~ L`, exceeding `C N* = poly(L)` there — but no impossibility for
   adaptive fixed thresholds is proved here; Lemma Typ shows
   `Pdec(w) ≈ 0` typically at `n = poly(L)` for every truth, so any
   successful near-`B` statistic must extract its signal from the
   exponentially rare small-Hamming reads or from non-deconvolved
   functionals), growing-order marginals with an `O(nL)` selector
   (Theorem QL/Imp-F rule out the order-`<=4` route), or a global
   `O(nL)` likelihood-ratio computation (subsampled LLR fits the
   promise budget at exponential `B` as in §2, but the best-competitor
   maximisation and the near-`B` budget are open).
2. Injectivity of the order-`<=4` profile map for `5 <= L <= 31`
   (unchanged from [lemmaw-select-506.md](lemmaw-select-506.md) §5).
3. Out-of-class candidates (candidate-side gate), `U < L` completeness,
   KEY-L positivity at `|g| > L`, and the general Chernoff conversion
   (unchanged; cf. gap-map O7 residues).

No general lower bound is claimed: Theorems SpanObs's quantifiers are
`forall C,c exists L,B,n` inside the defined classes only.

## 6. Finite verifier

`python3 docs/research/verify_506_lemmaw_span.py` (2,552 exact checks;
integers/`Fraction`s only):

- [A] `M = K^{-1}` entries; per-position second moments
  `V = 3307/3136`, `U0 = 59/3136` (direct sums over `A,C,G,T`);
  Lemma F2 exhaustive at `L = 3` (all `v,w in Sigma^3`, all reads);
  `Vd = 16549/15680`, `Vd <= (961/784)`, `V >= 21/20`,
  `961/784 < 5/4`.
- [B] `e` bounds (`65/24`, `1631/600 <= 87/32`); `(87/32)^4 < 59, 64`;
  `(5/4)^100 <= (65/24)^23`; Chernoff constant
  `(24/25)(1/96) - (1/25)(23/100) = 1/1250`; `149/1400 > 1/10`;
  `sqrt(2) >= 7/5`; `(20/19)^14 >= 2`; `2^k >= k^2` (`k < 60`).
- [C] Two-run spectra at `L = 10..20` (`A^L`: `6` vs `13`; ends `1`;
  both-`C` `0` vs `1`; normalised gap `1/m`; `D_9(g) = 2D_9(S)`);
  primitivity by rotation counting; same-length partner
  `A^(L+5)G` spectra with a separating support coordinate of gap
  `>= 1/(L+6)`; singleton `D_L` fibres by Parikh enumeration at
  `L = 10,11,12` for both two-run words.
- [D] Obstruction instances at `(C,c) in {(1,1), (10^6,1), (1,1/10),
  (1,10)}`: explicit thresholds from the `(L/2)^k/k!` sufficient forms
  (binary-searched), then every condition (T1),(T2),(A1),(A2/V),(B1),
  (B2), header, rechecked at the common `L*` with exact
  `math.comb` binomials; `n_L <= 5121 max(C,1) L^5` ingredients
  (`B <= 4L`, `B+3 <= 5L`) on a grid.
- [E] Positive inequalities at `L = 32..300`:
  `(16/5)^L >= 2560L/G`, `(16/5)^L >= 5120L^2/(3G)`,
  `(1/2)(28/25)^L >= 1280L/(3G)`, `G*2^{3L-6} >= 2L`,
  `2^{L-2} > L`; ratio-monotonicity integer forms; Bernstein constant
  `3/160`; binom ingredients at `L = 32`.
- [F] Finite same-length instance (`L = 10`, `S = A^15C`,
  `g' = A^15G`): separating coordinate `A^9G` with exact gap `1/16`;
  threshold arithmetic `gap - 1/(4U) > 1/(4U)` for `U > 8`; integer
  fourth-root computation of `U`.
- [G] Runtime instances: header-passing tuples give `m^2 <= nL`,
  `n_1 m L <= nL/2`, `mL <= m^2`.
- [H] Dispatch constant: `(4/3)*10^9*60000 = 8*10^13 <= 10^15 = C_1`.

The computations are the finite instances and exact constants listed;
the all-parameter statements are Theorems SpanPos/SpanObs and Lemmas
F2/Typ above.

## 7. Ledger

**Question.** At exactly `epsilon = 1/20`, for Lemma W outside `F_A`:
is there a same-length separation statistic of span about `L`
(width-`L` windows or growing orders), with worst-case `O(nL)` work,
separating every in-class pair at the `B`-scaled rate
`C N*` uniformly in `B > L` near `B ~ L` and `0 < delta <= 1/8` — and
separating the Theorem Blind pair — or is the span-`L` kind obstructed
in a precise class (via the width-`L` variance base `V = 3307/3136`)?

**Result.** Both horns, on named classes. (i) Theorem SpanPos (proved
here modulo §1 imports): same-length Lemma W with read-dependent
candidates for `L >= 32`, `B > 2^{L-2}`, uniformly for `0 < delta <= 1/8`
(dyadic `2^{-u}` at `C_1 N*`; arbitrary `delta` at `5 C_1 N*` via (J8)),
by the subsampled fixed-threshold deconvolved width-`L` check `Psi_span`
(`O(nL)` for all `n >= 1`); the Theorem Blind pair is separated exactly
(population gap `>= 1/h` at a support coordinate, threshold `1/(4U)`).
(ii) Theorem
SpanObs (proved here modulo §1 imports): the studentised width-`L`
coordinatewise classes SD/PD_c/SN/PN_c (§4; SD ⊃ `Psi_W`, SN ⊃ `Psi_N`;
PD_c via the exact `V = 3307/3136` lower bound
`Var_g(T_w) >= V^L/m - 1`) all fail near `B ~ L` (`B = 2L+12`) at
`n >= C N*` for every fixed `C, c`, same-length and cross-length, by
the typicality Lemma Typ. Cross-length Lemma W at general `L` is not
proved (same-length only in (i); audited `lcm` obstruction unchanged).
Lemma W in general and O7 remain **OPEN**; E27 keeps its label; no
other leaf is upgraded.

**Epistemic class.** Theorems SpanPos, SpanObs, Lemmas F2 and Typ:
proved here (exact rational/integer arithmetic; constants and
thresholds in verifier blocks [A]–[H]). Imports (J1)–(J8): audited at
the scopes cited. Finite instances (spectra, fibres, thresholds,
runtime tuples): verified finite. Near-`B` non-studentised span-`L`
functionals, growing-order `O(nL)` selectors, `O(nL)` LLR, injectivity
for `5 <= L <= 31`, cross-length uniformity: **open**. Not Lean. No
general word-RAM or benchmark lower bound is claimed.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon = 1/20`; Lemma W quantifiers of
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0 (`B > L`,
`L <= |g| <= U`, failure `2^{-u}`); Theorem SpanPos restricted to
`L >= 32`, `B > 2^{L-2}`, same length; Theorem SpanObs restricted to
the classes SD/PD_c/SN/PN_c as defined in §4 (studentised thresholds,
support-restricted conjunctions, `u = 3`).

**Evidence.** §§2–4 proofs; `verify_506_lemmaw_span.py` (2,552 exact
checks): [A] channel/second-moment constants, [B] ln/exp bounds,
[C] two-run and same-length spectra/fibres, [D] obstruction
thresholds, [E] positive exponential-vs-polynomial inequalities,
[F] finite separation instance, [G] runtime instances, [H] dispatch
constant.

**Failed approaches.**
- Width-`L` studentised coordinate checks near `B ~ L` (`Psi_W`/`Psi_N`
  forms and population forms): obstructed (Theorem SpanObs); the
  deconvolved empirical frequencies are typically `<= e^{-L/10}` at
  `n = poly(L)` (Lemma Typ), so studentised thresholds — exponential
  via `b_L` padding or via `sqrt(V^L)` population variance — accept
  every candidate on the typical event.
- The fixed threshold `1/(4U)` of Theorem SpanPos near `B ~ L`: the
  uniform Bernstein bound needs `n_1` exponential in `L`
  (`b_L^2 U^2` scale), exceeding the `C N* = poly(L)` budget there; it
  works only because at `B > 2^{L-2}` the promise `n` is exponential
  with a larger base. Whether an adaptive threshold (depending on
  `p_g(w)`) can work near `B ~ L` is open (§5), not refuted here.
- Extending Theorem SpanObs to non-studentised or non-coordinatewise
  functionals (LLR, aggregated marginals, full-window likelihood):
  not proved; Lemma Typ constrains only the deconvolved/noisy
  coordinate values at polynomial `n`, and the two-run pair is
  separated by order-2/order-3 span-`L` marginals (audited P2).
- Cross-length extension of Theorem SpanPos: blocked by the
  `1/lcm(h,m)` integrality gap against the `1/(4U)` threshold; the
  audited factor-`L` obstruction is unchanged (§5).

**Recommended next packet.** (i) Near-`B ~ L` same-length: a span-`L`
functional outside SD/PD/SN/PN (e.g. adaptive fixed thresholds scaled
by `p_g(w)`, or aggregated order-`>=5` marginals at span `L` with an
`O(nL)` selector beating Theorem QL's model-Q bound) with uniform
`C N*` bounds — must confront Lemma Typ (`Pdec ≈ 0` typically at
`n = poly(L)`). (ii) Cross-length uniformity (the `lcm`/`h_min`
problem) for any growing-order statistic. (iii) Injectivity for
`5 <= L <= 31`. (iv) Out-of-class candidates (`Phi_L` decision in
`O(mL)`), unchanged.

**Branch and commit.** `research/506-s50-o7span-20261215`, based on
`origin/optimal-noisy` at `33ea2364`; this note,
`verify_506_lemmaw_span.py`, and the §O7 progress entry are committed
on it (signed; see branch history). Not merged into `optimal-noisy` or
`main` by this packet.

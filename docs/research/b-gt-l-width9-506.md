# A length-`h` accepting certificate at `B > L`: the width-`k` spectrum is exactly decidable, and the exact residual obstruction (#506, milestone 2)

Status: **research note, new partial result; not independently audited.**
Session 50, 2026-12-15, branch `research/506-s50-bgtl-20261215`, based on
`origin/optimal-noisy` at `d7d7dae8`. It attacks the `B > L` part of gap-map
leaf O7 (shared `(P-sound)` certificate self-check) in the form the packet
names: a **length-`h` accepting certificate**, i.e. a fixed `O(nL)`
certificate predicate that accepts candidates `g` of any length
`L <= |g| <= U`, not only `|g| = L`. It proves Lemma A, Corollary B and
Theorem C below, and it reduces what remains to the sharply stated Lemma W.
It does **not** close O7, does not prove `(P-complete)` for any branch, and
claims no milestone completion. Exactly `epsilon = 1/20` symmetric
substitution; no other noise rate; no Lean; no manuscript change.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2). The companion map of the `B > L` case is
[b-gt-l-map-506.md](b-gt-l-map-506.md).

Companion finite verifier:
[`verify_506_b_gt_l_width9.py`](verify_506_b_gt_l_width9.py) (standard
library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no
randomness; no floating point in any decision).

Labels: **proved here** (argument in this note from the Section 1 imports),
**imported audited** (proved in a named note with an independent PASS audit,
at that scope), **verified finite** (exact bounded computation; listed
instances only), **open**.

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`M = K^{-1}` (diagonal `59/56`, off-diagonal `-1/56`), `alpha = 59/56`,
`t = log2(1/delta)`, `ti = ceil(max(3,t))`, `u >= 3` an integer with
`delta <= 2^-u`, `L >= 2`, `k = min(9,L)`, `h = |S|`, `B >= h`, `m = |g|`,
`D_w(S)` the number of cyclic length-`k` windows of `S` equal to `w`,
`p_w(S) = D_w(S)/h`, and

```
U = max{u0 in [0,n+L+1] : G u0^4 ti <= nL},   G = 10^9
```

the dispatch ceiling of composition3 §2.2. `C_506`, `N*` and Definition P/V
are imported from composition3 §1-3.

**Lemma A (order-`k` spectrum: exact normalized recovery, uniform in `h`;
proved here).** *Let `L >= 2`, `h >= L`, `S` a primitive circular DNA word,
`u >= 3`, and `n >= 1` with `U >= h`. Define, from the reads,*

```
N_v = #{(read i, offset j) : 0 <= j <= L-k, Y_i[j..j+k-1] = v},
p_hat = M^{tensor k} N / (n (L-k+1)).
```

*Then `E[p_hat_w] = D_w(S)/h` for every `w in {A,C,G,T}^k`, and*

```
Pr[ max_w |p_hat_w - D_w(S)/h| <= 1/(4 U^2) ] >= 1 - 2^-u
```

*whenever `U >= h`. The variance is
`Var(p_hat_w) <= (1/n) ( (2k-1) alpha^{2k}/(L-k+1) + D_w/h )`, and the proof
uses no property of `S` except `h >= L` (not even primitivity); the same
bound holds for every `h in [L,U]` with the same constants.* The explicit
condition is

```
G ti / (32 (9 beta_k + L + b_k/12)) >= k ln 4 + (u+1) ln 2,
beta_k = (2k-1) alpha^{2k},  b_k = alpha^k,
```

which holds for `G = 10^9`, `ti >= 3`, `k <= 9`, `u <= 64` and every
`L <= 1.6 x 10^6` (§2, verifier block C).

**Corollary B (the exact rational spectrum, its support and its minimal
denominator; proved here).** *On the event of Lemma A, and for `h <= U`,
each rational `p_w(S) = D_w(S)/h` is recovered exactly from `p_hat_w` (it is
the unique rational with denominator `<= U` within `1/(2U^2)`, and Lemma A
gives `1/(4U^2) < 1/(2U^2)`). Consequently the support `{w : D_w(S) > 0}` is exact,
`h_min := lcm_w den(p_w(S))` is exact, `h = b h_min` for some integer
`b >= 1`, and `L <= h <= U`.*

**Theorem C (the width-`k` certificate decides the cross-length gap at
`B > L`; proved here).** *Let `C_0 >= (4/3) G / c_B`, `B > L`, `u <= 64`, `L <= 1.6 x 10^6` (so
that Lemma A's displayed condition holds, §2),
`0 < delta <= 1/8`, `u >= max(3, ceil(log2(1/delta)))`, `n >= C_0 N*(B,L,2^-u)`,
`S in C_506` with `h <= B`, and let `g` be any candidate with
`L <= m <= U` (read-dependent allowed). Consider the deterministic predicate*

```
Psi_k(g, reads):  reject if some cyclic window w of g has
                  |p_hat_w - D_w(g)/m| > 1/(4 U^2);  accept otherwise.
```

*Then `Psi_k` is length-blind (it uses `n, L, g`, the reads and `U`, never `h`
or `B`), runs in worst-case `O(nL)` word-RAM work on every input, accepts
every rotation of `S` on the Lemma A event, and on that event, for every
`g`,*

```
Psi_k rejects g  =>  p_k(g) != p_k(S),
Psi_k accepts g  =>  p_k(g) = p_k(S),
```

*i.e. it decides exactly whether the normalized width-`k` spectra agree.
Here `p_k(g) = D_k(g)/m`; acceptance gives only `D_k(g)/m = D_k(S)/h`, not
`D_k(g) = D_k(S)` unless `m = h`.*

**Proposition D (the residual is nonempty: in-class pairs with equal
normalized width-`k` spectra; imported audited and verified finite).** *For
every `L >= 10`, `S_L = A^(L+5) C` and `g_L = A^(L+12) C A^(L-2) C` are
primitive, both lie in `C_506(L)`, `g_L` is not a rotation of `S_L`, and
`D_k(g_L) = 2 D_k(S_L)` for every `1 <= k <= L-1`. Hence `p_k(g_L) = p_k(S_L)`
for every `k <= L-1`, Theorem C's `Psi_k` accepts `g_L` on its Lemma A event,
and no width-`k` certificate with `k <= L-1` can be both complete for `S_L`
and sound against `g_L`.* The width equality for every `k <= L-1` is
verified exactly here at `L = 4..16`, and the width-`9` equality at
`L = 10..40`; membership and primitivity are imported from psound-wide §4.2
(audited).

**Proposition E (span blindness; imported audited).** *For the same pair,
every statistic of the reads that depends only on marginals of span
`<= L-1` has the same law under `S_L` and `g_L` at every `n`*
(psound-lag §0 Lemma Blind, audited). So the first separating span is
exactly `L`, and Theorem C at `k = 9 < L` sits strictly below it.

**Lemma W (what remains; not proved).** *There are an absolute `C` and a
fixed deterministic predicate `W(g, reads, L, u)` with worst-case `O(nL)`
word-RAM work such that for every `B > L`, every `S in C_506` with `h <= B`,
every `n >= C N*(B,L,2^-u)` and every read-dependent `g` with
`L <= |g| <= U`: (i) if `g` is a rotation of `S` then
`Pr[W accepts g] >= 1 - 2^-u`; (ii) if `g` is not a rotation of `S` then
`Pr[W accepts g] <= 2^-u`.*

Lemma W is exactly a length-`h` accepting certificate at `B > L`, i.e. the
`(P-sound)` half of every `B > L` branch together with a per-instance
acceptance of the truth. Theorem C proves its width-`k` shadow (with
`p_k(g) = p_k(S)` in place of `g in [S]`), and Propositions D-E show that the
shadow at every `k <= L-1` is strictly weaker. The gap between Theorem C and
Lemma W is exactly the width-`L` layer, where the deconvolved variance grows
like `alpha^{2L}` (§5).

## 1. Setting and imports

Benchmark, read law, `C_506`, `N*`, Definition P (promise-certified branch)
and Definition V (certificate verifier) are imported from
[composition3-promise-506.md](composition3-promise-506.md) §1-3 at their
audited statements. The dispatch ceiling `U` and `X1'` are composition3
§2.2 and §X1' (audited). The exact gap lemma is imported from
[psound-crosslength-506.md](psound-crosslength-506.md) (audited in
[psound-crosslength-audit-506.md](psound-crosslength-audit-506.md)):

**Lemma G (exact gap; imported audited, applied at width `k`).** *For circular
words `S`, `g` and every `k >= 1`, every `w in {A,C,G,T}^k`:*

```
D_w(S)/h - D_w(g)/m  in  {0}  union  [1/lcm(h,m), 1]  in absolute value.
```

The proof is arithmetic: `D_w(S)/h - D_w(g)/m = (m D_w(S) - h D_w(g))/(h m)`,
and the numerator is divisible by `gcd(h,m)` because `m` and `h` are. The
note states it at `k = L`; nothing in the arithmetic uses `k`, so the width-`k`
form is the same statement (a `MAP`).

The length ceiling is the `B > L` dispatch fact (composition3 §X1' item 3,
audited): under `n >= C N*(B,L,delta)` with `C c_B >= (4/3) G`, `B > L`
implies `U >= B`. With `B >= h` this gives `U >= h`, which is the hypothesis
of Lemma A that the promise supplies.

## 2. Lemma A: exact normalized spectrum, uniformly in `h`

Every import used here is elementary; the one structural input is that the
number of complete `k`-mers in a read is `L-k+1` and that a read is a
uniform-start window.

**Proof of Lemma A.** For one read `Y` put
`T_w(Y) = (1/(L-k+1)) sum_{j=0}^{L-k} prod_{i=1}^k M(w_i, Y_{j+i})`, so
`p_hat_w = (1/n) sum_{reads} T_w`. Conditioned on the latent start `r`,
`E[M(w_i,Y_{j+i}) | r] = 1[S_{r+j+i} = w_i]` because
`M K = (K^{-1}) K = I` (the same identity as full-read-nstar-sharp §4.1).
Hence `E[T_w | r] = c_w(r)/(L-k+1)`, where `c_w(r)` is the number of
occurrences of `w` in the length-`L` window of `S` starting at `r` (each `j`
gives a contiguous `k`-window), and `(1/h) sum_r c_w(r) = (L-k+1) D_w(S)/h`,
so `E[p_hat_w] = D_w(S)/h`, and `Var(p_hat_w) = Var(T_w)/n`.

Two variance terms (this is where the reader should not skip the second).
`Var(p_hat_w) = Var(T_w)/n` and

```
Var(T_w) = E_r[Var(T_w | r)] + Var_r(E[T_w | r]).
```

The first term is `<= beta_k/(L-k+1)`: given `r`, at most `(L-k+1)(2k-1)`
pairs `(j,j')` have dependent summands and each covariance is `<= alpha^{2k}`.
The second term is not zero, because `E[T_w | r]` is the number of occurrences
of `w` in the length-`L` window of `S` starting at `r`, divided by `L-k+1`;
that count has mean `(L-k+1) D_w/h` and second moment at most
`(L-k+1)^2 D_w/h` (each occurrence pair is bounded by the number of
occurrences), so the second term is at most `D_w/h`. Hence
`Var(T_w) <= beta_k/(L-k+1) + D_w/h <= 9 beta_k/L + 1`.

Bernstein for the average of `n` iid copies at deviation `eps = 1/(4U^2)`,
with `|T_w| <= b_k = alpha^k`:

```
Pr[|p_hat_w - D_w/h| > eps] <=
  2 exp( -n eps^2 / (2 (9 beta_k/L + 1 + b_k eps/3)) ).
```

Using `G U^4 ti <= nL` (definition of `U`) and `U >= L`, the exponent is at
least

```
(G U^4 ti/L) (1/(16 U^4)) / (2 (9 beta_k/L + 1 + b_k/(12 U^2)))
  = G ti / (32 (9 beta_k + L + b_k L/(12 U^2)))
  >= G ti / (32 (9 beta_k + L + b_k/12)).
```

A union bound over the `4^k` coordinates needs this
`>= k ln 4 + (u+1) ln 2` (the leading factor `2` in Bernstein). The
exact `Fraction` check of the condition for `k = 1..9`, `u` up to `64` and
`L = 2..10^6` (sampled at `2, 10, 100, 10^3, 10^4, 10^5, 10^6` and the worst
`L = 1.6*10^6`) is verifier block C. []

Two remarks. First, the statement is about the **normalized** spectrum: the
raw integer `D_w(S)` is not recovered by this estimator, because it does not
know `h` (the width-`k` normalized spectrum determines only `D_w/h` and
`h_min`; `h` itself is determined by the full read law on `C_506` by
Theorem R of [psound-noncentral-506.md](psound-noncentral-506.md) §3
(modulo the audited unique-mer import `(LA-L)`), but
not by width-`k` marginals — see the scoped statement in §5 of the map
note). Second, the variance bound `beta_k/(L-k+1)` is uniform in `h`;
this is the technical content that makes the whole note work at `B > L`,
where `n` is large enough for the precision `1/(4U^2)` but the truth length is
unknown.

## 3. Corollary B: exact rationals, exact support, exact `h_min`

**Proof of Corollary B.** Lemma A gives `|p_hat_w - p_w| <= 1/(4U^2)` and
`p_w = D_w/h` has denominator at most `h <= U`. If `a/b` and `a'/b'` are
distinct rationals with `b, b' <= U`, then `|a/b - a'/b'| >= 1/(b b') >= 1/U^2
> 2/(4U^2)`, so `p_hat_w` is within `1/(4U^2)` of at most one of them: `p_w` is
the unique candidate and is found by continued fractions. Support: `p_w = 0`
iff `D_w = 0`, and the recovered rationals are exact, so the support is
exact. `h_min` is the lcm of the exact denominators in lowest terms, and
`h p_w = D_w` integral gives `h_min | h`. []

Remark. `h = b h_min` is the exact amount of length information a
length-blind certificate can have from the width-`k` spectrum. The pair of
Proposition D has identical normalized `9`-spectra, hence identical
denominators and `h_min(S_L) = h_min(g_L) = L+6` (at `L = 10`: `b = 1` for
`S_L`, `b = 2` for `g_L`), so `h_min` does not separate them either.

## 4. Theorem C: the certified decision at `B > L`

**Proof of Theorem C.** Work: first reject in `O(1)` from the length header
if `m < L` or `m > U` (so the bound holds on every input, Definition V);
counting all `k`-mers of all reads into the `4^k` array is deterministic
`O(nL)`; the inversion is `O(k 4^k) = O(1)` for `k <= 9`; for each of the at
most `m` cyclic windows `w` of `g` compute `D_w(g)` by naive rescan in
deterministic `O(m^2)`, and `m <= U` with `G U^4 ti <= nL` gives
`m^2 <= sqrt(nL/(G ti)) <= nL` for `n >= 1`; then compare with `p_hat_w`.
Length-blindness: `U` is a function of `n, L` only, and `g`'s own windows
are used.

Acceptance of the truth: if `g` is a rotation of `S` then `D_w(g) = D_w(S)`
for every `w`, so `D_w(g)/m = p_w` and no coordinate exceeds
`|p_hat_w - p_w| <= 1/(4U^2)`; `Psi_k` accepts.

The two implications: if `Psi_k` rejects on `w` then
`|p_w - D_w(g)/m| >= |p_hat_w - D_w(g)/m| - |p_hat_w - p_w| > 0`, so the two
normalized spectra differ at `w`. If `Psi_k` accepts, then
`|p_w - D_w(g)/m| <= 1/(2U^2)` for every window `w` of `g`; Lemma G says the
difference there is `0` or at least `1/lcm(h,m) >= 1/(hm) >= 1/U^2 >
1/(2U^2)`, so it is `0` on every window of `g`. For `w` not occurring in
`g`, `D_w(g) = 0`, and `sum_w p_w(S) = 1 = sum_w D_w(g)/m` with equality
already on the support of `g` forces `p_w(S) = 0` there too. Hence
`p_k(g) = p_k(S)` for every `w`. The
last sentence: `D_k(g) = D_k(S)` with `p_k(g) = p_k(S)` gives `m = h` because
`sum_w D_k(g) = m` and `sum_w D_k(S) = h`. []

Theorem C is the `B > L` version of the `(P-sound)` decision layer: it is
exact rather than studentised, it has no spread or noncentrality hypothesis,
and it carries no length gate. This is what the `CHI` obstruction of
[x10-r1-sound-506.md](x10-r1-sound-506.md) §0 asks for ("`B > L` completeness
needs a verifier that accepts length-`h` candidates"): `Psi_k` accepts length-`h`
candidates. What it does not do is conclude `g in [S]` from `p_k(g) = p_k(S)`.

## 5. The residual: what is left is exactly the width-`L` layer

**Proposition D.** Imported audited: psound-wide §4.2 proves that
`S_L, g_L` are primitive with both in `C_506(L)`, that `D_9(g_L) = 2 D_9(S_L)`,
and that at width `L` the counts differ at `A^L` (`6` versus `13`), so
`|p_L(S_L) - p_L(g_L)| = 1/m` at that coordinate. psound-lag §0 Lemma Blind
(imported audited) strengthens `D_k(g_L) = 2 D_k(S_L)` to every
`1 <= k <= L-1`. Verified finite here: the width equality for
`k = 1..L-1` at `L = 4..16`, the width-`9` equality at `L = 10..40`, and the
`A^L` counts `6`/`13` (verifier block D). Soundness of any width-`k <= L-1`
certificate is therefore impossible together with completeness at `S_L`,
because the pair is in-class and the two read laws have the same
span-`<= L-1` marginals, so no statistic at those spans can tell them apart at
any `n` (Proposition E).

The width-`L` layer. At `w = A^L` there is one offset, so the one-hot
statistic is `T = prod_{i=1}^L M(A, Y_i)`, with `E[T] = D_{A^L}(S)/h` and, by
the conditioning argument of Lemma A,

```
E[T^2] = (1/h) sum_{x in Z_h} prod_{i=1}^L ( sum_a M(A,a)^2 K(S_{x+i},a) ).
```

The inner factor is `V = 3307/3136` at an `A` and `U_0 = 59/3136` otherwise
(exact, verifier block E). The `6` windows of `S_L` that are all `A`
contribute `V^L` each, so

```
E[T^2] >= 6 V^L/h,   Var(T) >= 6 V^L/h - 36/h^2,
sqrt(V) = 1.02690...
```

The average over `n` reads has standard deviation `sqrt(Var(T)/n)`, and the
separating gap at `A^L` is `1/m`. A necessary condition for the coordinate to
separate at `2` standard deviations is therefore
`6 V^L/h - 36/h^2 <= n/(4 m^2)`, i.e.
`V^L <= n h / (24 m^2) + 6/h`; at the threshold below the additive `6/h` is
negligible against the exponential margin, and the clean condition recorded
is

```
V^L <= n h / (24 m^2),
```

and with `n >= C N* >= C c_B B^4 t/L`, `B = m = 2L+12`, `h = L+6`, this
fails for every `L > L_0(C)`: the exact threshold is `L_0 = 695` at
`C = 2 x 10^15`, `t = 3`, `c_B = 1/52500` (verifier block E, exact
`Fraction` comparison `3307^L / 3136^L` against the rational right-hand
side). So at `B = 2L+12` this width-`L` coordinate cannot separate the pair
by the `2`-standard-deviation criterion at `C N*` for `L > 695`
(at `C = 2 x 10^15`). This is an obstruction for that coordinate
only: it is not a minimax lower bound and it does not rule out another
span-`L` statistic. Lemma A's upper bound there is `(2L-1) alpha^{2L}`
(`alpha^2 = 1.109...`), so the exact width-`L` variance lies between the two
bounds and is not pinned here.

## 6. What remains, sharply

The exact statement left is Lemma W (§0). The route the notes have already
ruled out, restated for `B > L`:

* width `<= L-1` marginals: impossible for the pair (Prop. D/E);
* the deconvolved width-`L` statistic: its variance has the exponential factor
  `alpha^{2L}` in Lemma A's upper bound, and the exact second moment is not
  pinned (§5);
* membership `g in C_506`: the width-`L` fibre gate `Phi_L` is not known to be
  decidable in `O(mL)` (gap map O7, "`O(mL)` for `Phi_L`" open), and the
  width-`9` gate is not enough (the pair is both-in-class).

A proof of Lemma W would need a span-`L` statistic whose variance stays
`o(lcm(h,m)^{-2})` at `C N*` - the same "variance-efficient beyond-width-9
check" the gap map records as open - plus an argument that `p_L(g) = p_L(S)`
with `g in C_506` forces `g in [S]`. That last implication **is** proved:
`p_L(g) = p_L(S)` is `q_g = q_S` (`q = K^{tensor L} p` and `K^{tensor L}` is
invertible), so by Theorem R of [psound-noncentral-506.md](psound-noncentral-506.md)
§3 (imported audited, modulo `(LA-L)`) the two lengths satisfy `m = h`
(neither word can be the longer one in `C_506`), and then
`D_L(g) = D_L(S)` while `g in C_506` says the width-`L` fibre of `g` is the
singleton `{[g]}`, so `[S] = [g]`. The missing ingredient is the width-`L`
decision, and it is missing because of the variance, not the logic.

## 7. Citation index (checked by the companion verifier)

Every line is machine-checked by
[`verify_506_b_gt_l_width9.py`](verify_506_b_gt_l_width9.py): the note
exists, the section heading exists, and the quoted text occurs verbatim in
that section (markdown line wrapping treated as one space).

```
CITE composition3-promise-506.md §1.2 The minimax requirement `N*` (comparator knows `B`, not `h`) :: <<N*(B,L,delta) = inf { n >= 0 : there is a (possibly randomized,>>
CITE composition3-promise-506.md §X5. Yardstick `N*` :: <<2. `N*(B,L,delta) >= c_B B^4 t/L` for every `B > L`, with absolute `c_B > 0`;>>
CITE composition3-promise-506.md §X1'. Dispatch at the integer exponent :: <<if `B > L` then `U >= B`; hence `U < L` implies `B = L` and `h = L`>>
CITE psound-wide-506.md §4.2 The family :: <<S_L = A^(L+5) C                    (h = L+6)>>
CITE psound-wide-506.md §4.2 The family :: <<For every `L >= 10`: (i) `S_L, g_L` are primitive with `S_L, g_L in C_506(L)`;>>
CITE psound-lag-506.md §0. Verdicts :: <<Two-run family blindness (§3): `D_k(g_L) = 2 D_k(S_L)` for **every** `1 <= k <= L-1`>>
CITE x10-r1-sound-506.md §0. Result :: <<and `B > L` completeness for bounded branches remains open.>>
CITE x10-r1-sound-506.md §Status :: <<`B > L` completeness needs a verifier that accepts length-`h` candidates and remains open.>>
CITE m2-gap-map-506.md §O7. Shared `(P-sound)` certificate self-check (E27) :: <<What remains open is exactly: a beyond-width-9 check with uniform `C·N*` noncentrality>>
CITE psound-noncentral-506.md §3. Goal (2): identical-read-law pairs in general :: <<*(no class pair)* consequently no two distinct-length words both in `C_506(L)` have identical read laws.>>
```

## 8. Ledger

**Question.** At exactly `epsilon = 1/20` and `B > L`, can a fixed
length-blind `O(nL)` certificate accept the truth at every length `h >= L`
and reject every wrong candidate at the `N*` scale - and, if not, what is the
exact residual?

**Result.** Three things are proved at `B > L` with explicit constants and
no length gate. (Lemma A) The normalized order-`k` spectrum `D_w(S)/h`,
`k = min(9,L)`, is recovered to within `1/(4U^2)` uniformly in the truth
length `h in [L,U]`, with the variance upper bound
`(1/n) ((2k-1) alpha^{2k}/(L-k+1) + D_w/h)` (an upper bound, not an
equality; §2);
this is the `h`-uniform form of the full-read exact-recovery argument and it
needs only `G U^4 ti <= nL` and `U >= h`. (Corollary B) The exact rationals
`p_w = D_w/h`, their support and `h_min = lcm` denominators are recovered
exactly, so `h = b h_min`. (Theorem C) The width-`k` certificate `Psi_k`
accepts any-length candidates `L <= m <= U`, is `O(nL)` on every input, and
exactly decides `p_k(g) = p_k(S)` versus `p_k(g) != p_k(S)` at
`C_0 N*(B,L,2^-u)`, `C_0 = (4/3)G/c_B`, in Theorem C's stated range
`u <= 64`, `L <= 1.6 x 10^6`. What remains is Lemma W, which is
exactly the width-`L` decision: span `<= L-1` marginals are blind on the
audited in-class pair `S_L`, `g_L` (Propositions D-E), so `span L` is needed,
and the deconvolved width-`L` variance carries the factor `alpha^{2L}`.
O7 stays **OPEN**; no milestone is claimed.

**Epistemic class.** New analytical proofs (Lemma A, Corollary B, Theorem C,
the width-`k` form of Lemma G) conditional on audited imports (the gap
lemma, the dispatch ceiling, the pair's membership), plus exact finite
computations in the companion verifier. Not independently audited. Not
Lean. Not a lower bound.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented uniform-start reads; `N*` with a
comparator that knows `B` but not `h`; Definition P with Definition V;
`t >= 3`; `k = min(9,L)`; word-RAM with `Theta(log(nL+2))`-bit words.

**Evidence.** The proofs of §§2-6; the audited imports of §1; the exact
checks of `verify_506_b_gt_l_width9.py` (channel inverse, variance and union
constants, the gap-lemma arithmetic, the two-run pair's width equality).

**Failed approaches.**
- Recovering the raw integer `D_w(S)` from the width-`k` normalized
  spectrum: this estimator recovers only `D_w/h` and `h_min` (`h` is
  determined by the full read law on `C_506`, Theorem R modulo `(LA-L)`,
  but not by width-`k` marginals).
- Rounding `h p_hat` to integers: `h` is not known; `U` does not identify it
  (`h_min` is the exact amount of length information).
- Concluding `g in [S]` from `p_9(g) = p_9(S)`: refuted by the in-class pair
  (Prop. D).
- Using `C_506` membership as a gate: `Phi_L` is not known to be `O(mL)` and
  the pair is both-in-class anyway.
- A studentised width-`L` test: variance `alpha^{2L}` at the `B > L` promise
  (the exact second moment is not pinned).

**Recommended next packet.** Prove or refute Lemma W's width-`L` piece:
(a) pin `E[T^2]` for the pair exactly (the sum-of-`V^{#A}` formula above) and
decide the variance asymptotics; (b) find a span-`L` statistic whose variance
at `C N*` is below `lcm(h,m)^{-2}` - the aggregated triple marginals are the
first untested order (psound-triple), and a likelihood-ratio test against a
best competitor of another length is the natural candidate; or (c) prove
that no such statistic exists in an explicit restricted model and record the
obstruction.

**Branch and commit.** `research/506-s50-bgtl-20261215`, based on
`origin/optimal-noisy` at `d7d7dae8`; this note and
`verify_506_b_gt_l_width9.py` are committed on it.

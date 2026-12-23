# O8 / X5(5): the explicit piecewise yardstick `N~` and the two-sided proxy at `B > L`

Status: **research note, unaudited, no new estimator, no lower bound, no
milestone completion.** Session 51, 2026-12-23, branch
`research/506-s51-o8upper-20261223`, based on `origin/optimal-noisy` at
`3ec11a48` (the tip after merging `origin/optimal-noisy` before the push). Exactly `epsilon = 1/20` under the scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
benchmark, the class `C_506(L)` and the yardstick `N*` are those of
[composition3-promise-506.md](composition3-promise-506.md) §1.2. This note
serves gap-map entry E08 (leaf O8, `X5(5)`) and the two repairs R-M2PL-2 and
R-M2PL-3 of [m2-plugin-506-review.md](m2-plugin-506-review.md).

**`X5(5)` is not proved here and O8/E08 keep their `OPEN` label.** What is
proved here is the explicit two-sided envelope around `N*` at `B > L`, the
exact junction monotonicity of the piecewise `N~` with its least integer
constant, and the explicit `O(log(nL))` computation of `B_hat`. The sharp
upper bound is exactly the cross-length aggregation problem, stated
precisely in §6.

## 0. Verdicts

| Item | Verdict |
| --- | --- |
| `X5(5)`: `N*(B,L,delta) <= C B^4 t/L` uniformly in `B > L` | **OPEN**, unchanged; not proved here |
| Gap-map `O8` / `E08` label | unchanged (`OPEN`); no `NOTE` line added |
| Explicit envelope at `B > L`: `c_B B^4 (s-1)/L <= N* <= 4 B^4 (B+s)` | **PROVED** from the audited `X5(2)` and Lemma Upoly (imported) |
| Piecewise `N~` (§2) with `A_= = 15000`, `A_+ = 912` | **PROVED** (elementary) |
| Junction monotonicity `N~(L,L,s) <= N~(L+1,L,s)`; `912` is the least integer | **PROVED**; the constant is **computed-exact** |
| `N~ <= K N*(B,L,2^-s)` with `K = 3/2 x 10^12`; hence `N~ <= 3K N*(B,L,delta)` | **PROVED** from the audited `X5(2)`/`X5(3)` and `m2-plugin` Lemma 2 |
| `N* <= N~` at `B = L` | **PROVED** from the audited `X5(3)` |
| `N* <= N~` at `B > L` for all `s >= 3` | **OPEN**; exactly `X5(5)` modulo the factor `4/3` |
| `B_hat` in `O(log(nL))` word operations | **PROVED** |
| Known-length upper bound: `N*_h <= 2 h^4 s/L` (Theorem 2) | **PROVED** here |

Labels used: **PROVED** (elementary mathematics in this note),
**IMPORTED-AUDITED** (`X5(2)`, `X5(3)`, Lemma Upoly, taken at their merged and
audited scopes), **COMPUTED-EXACT** (certified rational arithmetic in
[verify_506_o8_upper.py](verify_506_o8_upper.py)), **OPEN**, **JUDGEMENT**.
No `axiom`, `sorry` or `admit` is introduced; there is no Lean in this note.

## 1. Setting and notation

Fix `L >= 2`. `C_506(L)` is the class of primitive circular DNA words `S` of
length `h = |S| >= L` with singleton own-length `L`-spectrum fibre; `C_B` is
its slice `|S| <= B`. Reads are `n` iid uniform-start oriented length-`L`
windows with symmetric substitution probability `epsilon = 1/20`, and
`q_S` denotes the read law of `S`. `N*(B,L,delta)` is the least `m` at which
a comparator that may depend on `B,L,m,delta` (but never on `h`) has
supremum rotation error at most `delta` over `C_B`
([composition3-promise-506.md](composition3-promise-506.md) §1.2). `N*` is
nonincreasing in `delta` and nondecreasing in `B`.

The confidence input is `s = ceil(log2(1/delta))`, as in the clean
milestone's operational model
([clean-operational-minimax-506.md](clean-operational-minimax-506.md),
"Operational model"). Write `t = log2(1/delta)` and `delta_s = 2^{-s}`.

**Lemma 1 (confidence encoding).** For `0 < delta <= 1/8` and
`s = ceil(log2(1/delta))`:

```
s >= 3,        s - 1 < t <= s,        s <= (4/3) t.
```

*Proof.* `t >= 3` because `delta <= 1/8`. `ceil(t) - 1 < t <= ceil(t)` is the
definition of the ceiling, and `s <= t + 1 <= (4/3) t` because `t >= 3`. ∎

The merged constants are `c_B = 1/52500` (`X5(2)`), `c_= = 10^-8` and
`15000` (`X5(3)`) in the bookkeeping of
[composition3-promise-506.md](composition3-promise-506.md) §X5. This note
adds `A_= = 15000` and `A_+ = 912`.

## 2. The proxy quantities

For `L >= 2`, `B >= L` and `s >= 3` define three explicit functions.

```
N_low(B,L,s)  = c_= L (s - 1 + ln L)        if B = L
              = c_B B^4 (s - 1) / L        if B > L
N_mid(B,L,s)  = A_= L (s + ln L)            if B = L
              = A_+ B^4 s / L             if B > L
N_high(B,L,s) = 15000 L (s + ln L)          if B = L
              = 4 B^4 (B + s)             if B > L
```

`N_mid` is the candidate yardstick of Proposition R; `N_low` and `N_high` are
the proved envelope. `N_mid` and `N_low` are nondecreasing in `B` for fixed
`L, s`: `N_mid` at the junction is Lemma 2, `N_low` jumps up there
(`10^-8 L(s-1+ln L) <= (1/52500)(L+1)^4(s-1)/L`), and inside `B > L` both are
strictly increasing in `B`. `N_high` is strictly increasing inside `B > L`,
but at the junction it is **not** monotone (R-O8U-1): for `L = 2`, `s = 3`,
`15000*2*(3+ln 2) > 4*3^4*6`, and for `L = 10`, `s = 4`,
`15000*10*(4+ln 10) > 4*11^4*15`. Its monotonicity is not used anywhere.

## 3. Junction monotonicity

**Lemma 2 (junction).** For all integers `L >= 2` and `s >= 3`,

```
A_= L (s + ln L) <= A_+ (L+1)^4 s / L,       A_= = 15000,  A_+ = 912,
```

and `912` is the least integer for which this holds with `A_= = 15000`.

*Proof.* Divide by `15000 L s`; the inequality is

```
(1 + ln L / s) L^2 / (L+1)^4 <= 912/15000 = 38/625.
```

Since `s >= 3`, it suffices to prove
`f(L) := (1 + ln L / 3) L^2/(L+1)^4 <= 38/625` for every `L >= 2`. For
`L >= 8`, `ln L <= L - 1` gives

```
f(L) <= (L+2)/3 * L^2/(L+1)^4 <= (L+2)/(3L^2) <= 10/192 < 38/625,
```

because `L^2/(L+1)^4 <= 1/L^2` and `(L+2)/L^2` is decreasing for `L >= 2`.
For `2 <= L <= 7` the values are

```
f(2) = 0.06079254...,  f(3) = 0.04803061...,  f(4) = 0.03742971...,
f(5) = 0.02963887...,  f(6) = 0.02394881...,  f(7) = 0.01972246...,
```

all below `38/625 = 0.0608`; the largest is `f(2)`, with margin
`38/625 - f(2) > 7.4 x 10^{-6}`. These are certified by rational enclosures
of `ln L` in the verifier (block `[A]`), not by floating point in any
decision. Finally at `L = 2`, `s = 3`,

```
15000 * 2 * (3 + ln 2) = 110794.42...  >  911 * 81 * 3 / 2 = 110686.5,
```

so `911` fails. ∎

So `N_mid` is nondecreasing at the junction, and `B -> B^4 s/L` is strictly
increasing inside `B > L`. This is the monotonicity Proposition R needs for
the binary search (R-M2PL-2), and it holds with the least integer constant.

## 4. The two-sided sandwich

**Theorem 1.** Let `L >= 2`, `B >= L`, `0 < delta <= 1/8`, `s = ceil(log2(1/delta))`.

```
(a)  N_low(B,L,s)  <= N*(B,L,delta)                       [PROVED]
(b)  N*(B,L,delta) <= N_high(B,L,s)                       [PROVED]
(c)  N_mid(B,L,s)  <= K N*(B,L,delta_s),  K = 3/2 x 10^12  [PROVED]
     (hence N_mid(B,L,s) <= 3K N*(B,L,delta) by m2-plugin Lemma 2)
(d)  N*(L,L,delta) <= N_mid(L,L,s)                        [PROVED]
(e)  "N*(B,L,delta) <= N_mid(B,L,s) for every B > L and s >= 3"
     is equivalent to X5(5) up to the factor 4/3:
     it implies X5(5) with C = 1216, and X5(5) with C <= 912 implies it.
                                                          [PROVED reduction]
```

*Proof.* (a) At `B > L`, `c_B B^4 (s-1)/L <= c_B B^4 t/L <= N*` by `X5(2)`
(IMPORTED-AUDITED). At `B = L`, `c_= L(s-1+ln L) <= c_= L(t+ln L) <= N*` by
`X5(3)` (IMPORTED-AUDITED) and `s-1 < t`.

(b) `delta_s <= delta`, so `N*(B,L,delta) <= N*(B,L,delta_s)`. At `B > L`,
Lemma Upoly ([psound-wide-506.md](psound-wide-506.md) §4.1, audited with
repairs R-W1..R-W8) gives `N*(B,L,2^{-s}) <= 4 B^4 (B+s)`. At `B = L`,
`X5(3)` gives `N*(L,L,delta) <= 15000 L(t+ln L) <= 15000 L(s+ln L)`.

(c) At `B = L`, `X5(3)` at `delta_s` gives
`N*(L,L,delta_s) >= 10^-8 L(s + ln L)`, hence
`N_mid = 15000 L(s+ln L) = (3/2 x 10^12) 10^-8 L(s+ln L) <= K N*(L,L,delta_s)`.
At `B > L`, `X5(2)` at `delta_s` gives `N*(B,L,delta_s) >= c_B B^4 s/L`, hence
`N_mid = 912 B^4 s/L = 912 * 52500 * c_B B^4 s/L <= 4.788 x 10^7 N*(B,L,delta_s) <= K N*(B,L,delta_s)`.
The `delta` form follows from `N*(B,L,delta_s) <= 3 N*(B,L,delta)`
(`m2-plugin` Lemma 2), so `N_mid <= 3K N*(B,L,delta)`.

(d) `N*(L,L,delta) <= 15000 L(t+ln L) <= 15000 L(s+ln L)` by `X5(3)`.

(e) If `N* <= N_mid` for all `B > L`, then by Lemma 1
`N* <= 912 B^4 s/L <= 912 (4/3) B^4 t/L = 1216 B^4 t/L`, which is `X5(5)`.
Conversely if `X5(5)` holds with `C <= 912`, then
`N* <= C B^4 t/L <= 912 B^4 s/L = N_mid` because `t <= s`. ∎

Part (e) is the precise sense in which `N_mid` is a proxy for the open
inequality: the only loss is the confidence-encoding factor `s/t in [1, 4/3]`.
The proved envelope in (a)-(b) has ratio

```
N_high/N_low <= 4(B+s) L / (c_B (s-1)) = 210000 L (B+s)/(s-1)
             <= 210000 L B        (B >= 3, s >= 3),
```

so the explicit two-sided proxy at `B > L` is

```
c_B B^4 t/L  <=  N*  <=  4 B^4 (B+s),
```

i.e. polynomial in `B` on both sides, with the gap `O(LB)`. `X5(5)` asks
whether the upper side can be replaced by an absolute multiple of the lower
side. The best uniform upper bound recorded on `origin/optimal-noisy` is
`N_high`; the dense-split bound (see §6) is `O_L(B^4 t)` with an unpinned
`L`-dependent constant and does not improve the uniform statement.

## 5. The `B_hat` computation

Proposition R needs
`B_hat = max{B >= L : K' N_mid(B,L,s) <= n}` computable in `O(nL + L)` word
operations, where `K' >= 1` is the constant of Proposition R(b). Because
`N_mid` is nondecreasing in `B` (Lemma 2), the set is an initial segment and
`B_hat` has a closed form.

**Lemma 3.** Let `n >= 1`, `L >= 2`, `s >= 3`, `K' >= 1`, and let
`r4(y)` be the largest integer `r >= 0` with `r^4 <= y`. If `[lo, hi]` is a
certified rational bracket of `ln L` (`lo <= ln L <= hi`, `hi - lo <= 1`),
define

```
qual_L   :=  n >= K' A_= L (s + hi)          (conservatively: hi, not lo)
B_max    :=  r4( n L / (K' A_+ s) )          if n >= K' A_+ (L+1)^4 s / L
             none                           otherwise
B_hat    :=  B_max                          if B_max >= L+1
             L                            if B_max < L+1 and qual_L
             none                         otherwise.
```

Then the following hold.

1. `B_hat` is computed in `O(log(nL) + log L)` word operations on
   `Theta(log(nL+2))`-bit words, hence in `O(nL)` for `n >= 1`, `L >= 2`.
2. If `n >= 3 K K' N*(B,L,delta)` for some `B >= L` -- the hypothesis under
   which Proposition R is applied -- then `B <= B_hat`.
3. If `B_hat = L` then `n >= K' N*(L,L,delta_s)`; if `B_hat > L` then
   `n >= K' N_mid(B_hat,L,s)`, and `n >= K' N*(B_hat,L,delta_s)` follows
   from `N* <= N_mid` at `B_hat` (Theorem 1(e); in particular from `X5(5)`
   with `C <= 912`).

*Proof.* 1. `r4` is a binary search on `[0, nL+1]` with `O(1)` word
operations per step (`O(log(nL))` steps); the `L` test uses `hi`;
`log(nL) <= nL` for `nL >= 2`.

2. Under the hypothesis, `N* >= 10^-8 L(s - 1 + ln L)`: at `B = L` this is
`X5(3)`, and at `B > L` it follows from `X5(2)`,
`N* >= c_B B^4 t/L >= c_B L^3 t >= 10^-8 L(s-1+ln L)` (with `t >= s-1`).
Hence

```
n >= 3 K K' N* >= 45000 K' L (s - 1 + ln L) > K' 15000 L (s + hi),
```

because
`45000(s-1+lnL) - 15000(s+hi) = 15000 [2s - 3 + 3 lnL - hi] > 0`
for `s >= 3` and `hi <= ln L + 1`. So `qual_L` holds and `B_hat >= L`. If
`B = L` this is all we need. If `B > L` then
`N_mid(B,L,s) <= K N*(B,L,delta_s)` (Theorem 1(c)) and
`N*(B,L,delta_s) <= 3 N*(B,L,delta)` give
`K' N_mid(B,L,s) <= 3 K K' N*(B,L,delta) <= n`, so the first branch
fires and `B_max >= B`, i.e. `B_hat = B_max >= B`.

3. If `B_hat = B_max >= L+1`, then
`n >= K' A_+ B_hat^4 s/L = K' N_mid(B_hat,L,s)`. If `B_hat = L`, `qual_L`
gives `n >= K' 15000 L(s + hi) >= K' 15000 L(s + ln L) >= K' N*(L,L,delta_s)`
by `X5(3)`. ∎

The bracket `[lo,hi]` can be a certified `atanh` series bracket of width at
most `1` (the verifier computes it exactly). The conservative choice `hi` in
`qual_L` is the safe direction for applying `A_{B_hat}`; item 2 shows that
under Proposition R's own hypothesis this never excludes the true `B`.

## 6. Cross-length aggregation: the exact residual

`X5(5)` stays **OPEN**. This section separates what is now proved from what is
missing, so that the leaf's remaining content is not confused with the pieces
above.

### 6.1 With the length known, the `B^4/L` upper scale is reached

Define `N*_h = N*_h(L,delta)` as the least `m` at which a comparator that may
depend on `h, L, m, delta` (but not on other lengths) has supremum rotation
error at most `delta` over `{S in C_506(L) : |S| = h}`.

**Theorem 2 (known length).** For `L >= 2`, `h >= L`, `s >= 3` and
`delta = 2^{-s}`,

```
N*_h(L,delta) <= 2 h^4 s / L.
```

*Proof.* Run maximum likelihood over all words of length `h` (at most `4^h`
rotation classes). For distinct classes `S, T` of length `h` let
`D = p_S - p_T` and let `J` be a coordinate set with `D_J != 0` and `m = |J|`
minimal. By minimality every marginal of `D_J` of order below `m` vanishes,
so the support lemma gives at least `2^m` nonzero entries
([nstar6-same-length-support-506.md](nstar6-same-length-support-506.md)
Lemma 1); each is a multiple of `1/h`, hence `||D_J||_1 >= 2^m/h`
(Lemma 3 there). Since `(q_S)_J - (q_T)_J = K^{tensor m} D_J` and `K` has
eigenvalue `lambda = 14/15` on the orthogonal complement of the constants
while preserving marginals of lower order,
`(q_S)_J - (q_T)_J = lambda^m D_J` (Lemma 2 there). Hence, with
`2 lambda = 28/15 >= 1`,

```
TV(q_S,q_T) >= (1/2) lambda^m ||D_J||_1 >= (2 lambda)^m/(2h) >= lambda/h,
H^2(q_S,q_T) >= TV^2 >= lambda^2/h^2.
```

For the likelihood-ratio test, `Pr_S[LR >= 1] <= E_S[sqrt(LR)] = BC^n` with
`BC = 1 - H^2/2 <= exp(-H^2/2)`. At `n = 2 h^4 s/L` the exponent is
`n H^2/2 >= lambda^2 h^2 s/L >= lambda^2 h s`, and
`lambda^2 h s >= h ln 4 + s ln 2` holds at `h = 2, s = 3` (it is
`5.226 >= 4.852`) and its difference from the right side is increasing in
both variables. So the error is at most `4^h exp(-h ln4 - s ln2) = 2^{-s}`. ∎

Consequently `N*_h <= 2 h^4 s/L <= 2 B^4 s/L` for every `h <= B`: **the known-length
problem is not the obstruction**. `X5(5)` is exactly the statement that the
length-blind comparator loses no more than a constant factor over this.
Theorem 2 is an upper bound only (R-O8U-4): no matching lower bound for
`N*_h` is proved here.

### 6.2 Why the class union bound fails

**The ratio form.** `X5(5)` is equivalent to
`sup_{B > L} N*(B,L,delta) L/(B^4 t) < infinity` with an absolute bound. By
`X5(2)` the ratio is at least `c_B`; by Lemma Upoly it is at most `4L(B+s)/t`;
by the dense-split bound it is at most `O_L(1)`. `X5(5)` is the uniform
version.

A sufficient condition for `N* <= n` is that the maximum-likelihood
comparator over all of `C_B` errs with probability at most `delta`. For a
truth `S` of length `h` and a candidate `T` of length `h'`, the pair error is
at most `BC(q_S,q_T)^n` as above. For cross-length pairs `D_J` has at least
`2^m` nonzero entries, each a multiple of `g0/(h h')` with `g0 = gcd(h,h')`
(nstar7 §2), so `||D_J||_1 >= 2^m g0/(h h') >= 2^m/(h h')` and, since
`2 lambda >= 1`,

```
TV >= (2 lambda)^m/(2 h h') >= lambda/(h h'),
H^2 >= lambda^2/(h^2 h'^2).
```

At `n = K B^4 s/L` the exponent for `h, h' = B` is only
`K lambda^2 s/(2L)`, while the union over at least `4^B/B` candidate rotation
classes needs `B ln 4`; hence `K` would have to grow like
`2 L B ln4/(lambda^2 s)`. The exact one-C adjacent pair is far more separated
than the crude bound: `KL = L v5/(2 h^4)(1 + o(1))` for `h >= 1000 L`,
`v5 = 45472/855`
([nstar-scale-506.md](nstar-scale-506.md) §2 Theorem A), and for close pairs
`-log BC = KL/4 + O(KL^2)`, i.e. a factor of order `L` above
`lambda^2/(h h')^2`.

A proof of `X5(5)` needs a **local cross-length packing bound**: a bound on
the number of truth classes `T` with `KL(q_S||q_T)` (or the Chernoff
information) below a given threshold at the scale `1/(h h')^2`, better than
the trivial `4^{h'}`. No merged note proves one; `(US)` cross-length
([nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md) §1)
is itself open and would not suffice (a union bound over `4^B` truths still
costs `t + 2B` in the exponent,
[composition3-promise-506.md](composition3-promise-506.md) §5.3).

**The recorded upper bounds.** They are, at exactly `epsilon = 1/20`,

| Bound | Statement | Status |
| --- | --- | --- |
| Lemma Upoly | `N*(B,L,2^-u) <= 4 B^4 (B+u)` | PROVED-AUDITED (R-W1..R-W8; imports nstar8 5.1/5.2/4.1) |
| dense split | `N* <= C[4^L + t(B^4 U V^{L-1} + B^3 V^L)]`, `V = 3307/3136`, `U = 59/3136` | PROVED-AUDITED, `C` not pinned; L-dependent |

([psound-wide-506.md](psound-wide-506.md) §4.1;
[dense-split-certificate-506.md](dense-split-certificate-506.md) §1 Eq. (1),
audited PASS as row P1 of the coverage selector). Since `V^L` and `4^L` are
exponential in `L`, neither gives `X5(5)` uniformly.

**A method class already excluded.** Folding a read into `o(L)` positive
block histograms cannot work at the full-read scale in the restricted model
of [block-histogram-barrier-506.md](block-histogram-barrier-506.md) §1: any
such scheme at error `2^-t` has `n >= c L^2 (t + log L)/b` for `b` blocks
(independent audit). This is not a word-RAM lower bound and does not refute
`X5(5)`.

**Failed routes tried in this session (recorded, not used).**

1. *Deconvolve the empirical read distribution.* `p_hat = q_hat K^{-tensor L}`
   has `l_1` error `2^L (15/14)^L ||q_hat - q||_2 = (15/7)^L ||q_hat - q||_2`,
   and reaching the lattice spacing `1/B^2` needs
   `n ~ B^4 2^s (225/49)^L`. The exponential in `L` survives at every `B`.
2. *Union bound over candidates with pairwise KL only.* Fails by the factor
   `L` computed above: the cruellest term is `h' = B`, where the crude
   exponent is `K lambda^2 s/(2L)` against `B ln 4`. A Chernoff-information
   lower bound from the two KL values would repair this, but it is false in
   general: the log-mgf is convex, so its tangents give upper, not lower,
   bounds on the Chernoff information (at `q = (9/10,1/10)`,
   `p = (1/2,1/2)` the Chernoff information is at most
   `(1/2) ln(5/4) = 0.1116`, below the harmonic mean of the two KL values,
   `0.2138`).
3. *Frequency pre-filter.* It collapses the candidate lengths to multiples
   of `d` at cost `B^4 t/L` ([nstar-scale-506.md](nstar-scale-506.md) §4.4),
   but leaves `B/d` lengths each with `4^{h'}` candidates; the count is not
   reduced.

## 7. Evidence

[verify_506_o8_upper.py](verify_506_o8_upper.py), standard library only,
exact `Fraction` arithmetic with certified rational enclosures of `ln L`
(no floating point in any decision), prints
`OK: 5013 exact checks passed` (`OK: 5023 exact checks passed` with
`--mutate`), about `12` MB peak and under one second:

* `[A]` (2408 checks) junction: `15000 L(s+ln L) <= 912(L+1)^4 s/L` for
  `L = 2..300`, `s = 3..10`, with certified `ln` bounds; the rational tail
  for `L >= 8`; the exact values `f(2)..f(7)`; the failure at `A_+ = 911`;
  the pinned minimum `912`.
* `[B]` (1586 checks) proxy algebra: `N_low <= N_high`, `N_mid <= K N_low`
  with `K = 3/2 x 10^12`, the `B = L` comparisons against `X5(3)`'s
  constants, the `s/t` conversion `s <= (4/3)t`, and the equivalence
  `N_mid >= C B^4 t/L <=> C <= 912 s/t` on a grid.
* `[C]` (1019 checks) `B_hat`: the closed form of Lemma 3 against a
  brute-force search over `B` on a grid of `(n,L,s,K')` (all three cases
  none / `B_hat = L` / `B_hat > L` occur), and the exact fourth root.
* `[D]` (`--mutate` only, 10 checks) semantic mutations, each recomputed
  and required to fail: `A_+ = 911`, `s = floor(t)`, `K = 1.4 x 10^12`,
  `c_B = 1/50000`, `c_= = 10^-7`, a rounded fourth root, a `B_hat` that
  ignores the `L` test, and `A_= = 14999`.

## 8. Ledger

**Question.** Prove `X5(5)`, `N*(B,L,delta) <= K F log(1/delta)` with
`F = B^4/L` and an absolute `K`, for `B > L`; equivalently close leaf O8 /
E08. Deliver the explicit piecewise `N~` of Proposition R with junction
monotonicity.

**Result.** `X5(5)` is **not proved**; O8/E08 stay `OPEN`. Delivered: the
explicit two-sided envelope `c_B B^4 t/L <= N* <= 4 B^4 (B+s)` at `B > L`;
the piecewise `N~` with `A_= = 15000`, `A_+ = 912`, junction monotone with
`912` the least integer; `N~ <= (3/2 x 10^12) N*(B,L,2^-s)` (hence
`<= (9/2 x 10^12) N*(B,L,delta)`) and `N* <= N~` at `B = L`;
the equivalence of `N* <= N~` at `B > L` with `X5(5)` up to the factor
`4/3`; the explicit `O(log(nL))` `B_hat` computation; and Theorem 2, the
known-length upper bound `N*_h <= 2 h^4 s/L`, which isolates the residual as
cross-length aggregation only.

**Epistemic class.** Proved elementary mathematics plus imported audited
bounds (`X5(2)`, `X5(3)`, Lemma Upoly), one computed-exact constant (`912`),
and one open statement (`X5(5)`). No Lean, no estimator, no lower bound, no
milestone claim.

**Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`; `N*` and
`C_506(L)` as in composition3 §1.2; `delta = 2^-s` (or `s = ceil(log2 1/delta)`)
as the confidence encoding; `c_B = 1/52500`, `c_= = 10^-8` in the merged
bookkeeping.

**Evidence.** The proofs of §§3-6; [verify_506_o8_upper.py](verify_506_o8_upper.py)
with pinned counts and semantic mutations; `python3
docs/research/verify_506_m2_gap_map.py` and
`python3 scripts/check-research-docs.py` pass unchanged (no gap-map edit).

**Failed approaches.** Full deconvolution of the read law; pairwise-KL union
bounds (a Chernoff lower bound from the two KL values is false in general);
the frequency pre-filter; each fails at the cross-length aggregation step
(§6.2).

**Recommended next packet.** Prove a local cross-length packing bound at the
scale `1/(h h')^2` (or a sharper cross-length separation at the `(US)` scale
together with a packing argument that pays `t`, not `t + 2B`); that is the
exact residual of `X5(5)` after this note. An independent audit of this
note's constant `912` and of Lemma 3 is the cheaper next step.

**Branch and commit.** `research/506-s51-o8upper-20261223`, based on
`origin/optimal-noisy` at `3ec11a48`; the commit is recorded in the branch
history.

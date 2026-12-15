# Lemma W at fixed order 4: no both-in-class blind pair at `L <= 4` in general
(Walsh inversion) or on the exhausted binary range for `L >= 5`; conditional
same-length quantitative separation at `C N*` with explicit `C`, cross-length
and runtime obstructions named (#506, milestone 2)

Status: **research note, one general theorem (`L <= 4`), one conditional
quantitative separation on a stated class, and exact finite censuses;
independently audited with repairs R1-R6 in
[lemmaw4-audit-506.md](lemmaw4-audit-506.md).** Session 50, 2026-12-15, branch
`research/506-s50-lemmaw4-20261215`, based on `origin/optimal-noisy` at
`8142e481`. It attacks packet steps (1) and (2): close the repeated-window
gap of the order-4 census of [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md),
and, if no blind pair exists, attempt a quantitative order-4 separation.
It does **not** prove Lemma W, does not close O7, proves no general lower
bound and claims no milestone completion. Exactly `epsilon = 1/20`; no Lean.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length
`L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`).
Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md), Lemma W in
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0, the span-`L` attack and
order-2/order-3 obstructions in
[b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §5, and the reflection identity
with the distinct-window order-4 census in
[b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md).

Companion finite verifiers:
[`verify_506_lemmaw4.py`](verify_506_lemmaw4.py) (standard library only;
exact integer/Fraction arithmetic; no randomness; no floating point in any
decision; runs in about a minute) and the separate long search
[`search_506_lemmaw4.py`](search_506_lemmaw4.py) (same exact components;
extends the census to `h <= 20`; recorded output summarised in §3; not part
of the few-minute verifier).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **verified finite** (exact bounded computation;
listed instances only), **evidence**, **open**, **conjecture**.

## 0. Result

Throughout, fix `L >= 2` and work on the binary sub-alphabet `{A,C}` (the
census scope of [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md); §1 shows the
binary fibre equals the DNA fibre for binary words, so class membership is
exact). For a circular binary word `w` of length `h`, `x_t = +1` (`A`) or
`-1` (`C`), and `J subset [0,L-1]` with `0 in J`, `1 <= |J| <= 4`, let

```
mu_J(w) = sum_t prod_{j in J} x_{t+j}        (integer, = h mod 2)
```

be the unnormalised order-`<=4` moment, and let the *normalised order-4
moment vector* be `(mu_J(w)/h)_J`. Two words are *order-4 moment-blind* if
their normalised moment vectors agree. A check is an *order-`<=4` marginal
check* in the sense of [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §5 (its
acceptance event depends on the reads only through empirical marginals of
order `<= 4` at a fixed family of shapes and on the candidate only through
its header and predicted marginals); equal normalised order-`<=4` marginals
make any such check accept a wrong candidate with exactly its completeness
probability, at every `n`. Moment equality is necessary for marginal
equality, so it is the right search key: a pair with distinct moment vectors
has distinct profiles somewhere.

**Theorem L4 (no both-in-class order-4-blind pair at `L <= 4`, every length;
proved here).** *Let `L in {2,3,4}`. There are no distinct rotation classes
`[S] != [g]` of primitive binary words, both in `C_506(L)` (any lengths
`h, m >= L`), with equal normalised order-`<=4` moment vectors.*

*Proof.* At `L <= 4` the shapes of size `<= 4` are all subsets of `[0,L-1]`
(up to translation, under which `mu` is invariant), so the moment vector is
the full Walsh transform of the normalised window law: for every pattern
`p`, `D_L(w)[p]/h = 2^{-L} sum_K sigma_K(p) mu_K(w)/h` with
`sigma_K(p) = prod_{j in K} (+1 if p_j = A else -1)` (the indicator identity
`1[(w_{t+j})_j = p] = 2^{-L} prod_j (1 + sigma_j x_{t+j})` summed over `t`).
Hence equal normalised moment vectors give equal normalised `D_L` laws.
If `h = m` the unnormalised window multisets agree, so `g` lies in the
own-length `L`-fibre of `S`, which is `[S]` since `S in C_506(L)`,
contradiction. If `h != m` the noisy read laws agree, because
`q_w(y) = sum_v (D_L(w)[v]/h) prod_i K(v_i, y_i)`; by the imported audited
Theorem R of [psound-noncentral-506.md](psound-noncentral-506.md) §3
(proved there modulo the unique-mer import `(LA-L)` — nstar8 Lemma A
item 3, audited PASS with repair R1, the `u_S >= 1` conclusion used there
standing; distinct-length words with identical read laws have the longer word outside
`C_506(L)`), the longer of `S, g` is not in `C_506(L)`, contradiction. `[]`

So at `L <= 4` the repeated-window question is closed in general, at every
`h`: no order-`<=4` marginal check is blind on a both-in-class pair. (The
finite instances of both proof steps are rechecked in verifier block E.)

**Census (verified finite here).** *Over all primitive binary necklaces of
length `h <= 18` (including every word with repeated `(L-1)`-windows) and
`L = 5..12`, and over lengths `h <= 20` in the separate long search
(`L = 5..12`, §3), no normalised order-4 moment class — same length or cross
length — contains two distinct members of `C_506(L)`.* That is, combined
with Theorem L4: on the stated range (`L <= 4` at every length by
Theorem L4; `5 <= L <= 12` with `h <= 20` by the census and long search;
`13 <= L <= 20` with `h <= 20` by the independent audit, which found no
collision at all there — [lemmaw4-audit-506.md](lemmaw4-audit-506.md); for
`L > 20` the condition `h >= L` already excludes `h <= 20`) there is **no
both-in-class order-4-blind pair at any `L >= 2`**, binary alphabet. In particular the
restricted class of checks defeated by the order-2 and order-3 obstruction
pairs (every order-`<=r` marginal check, [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md)
§5.2) is **not** defeated at `r = 4` by any pair in this range; whether it is
defeated outside the range (larger `h`, or quaternary words) is **open**
(§5). The census is a finite statement; it does not prove Lemma W.

**Step (2): quantitative separation (proved here, conditional).** On the
binary same-length class the separation is quantitative with explicit
constants. Write `lam = 14/15` (the eigenvalue of the 5% channel on the
binary statistic `f(A)=+1, f(C)=-1, f(G)=f(T)=0`: `E[f(Y)|X] = lam f(X)` for
`X in {A,C}`, §4, verifier block G(i)-(ii)), so a clean normalised moment gap
`gamma` becomes a noisy gap `lam^{|J|} gamma`, and `lam^{-8} = (15/14)^8 < 2`.

**Theorem S (same-length separation at `C N*`, conditional on injectivity;
proved here modulo the stated hypothesis).** *Let `L >= 2`, `B > L`,
`u >= 3`, `delta = 2^{-u}`, `S, g` binary words in `C_506(L)` with
`|S| = |g| = m <= B` and distinct normalised order-`<=4` moment vectors.
Consider the length-blind order-4 check `Psi_4(g)` that rejects iff for some
shape `J` (`0 in J`, `1 <= |J| <= 4`) the empirical noisy moment deviates
from `(14/15)^{|J|} mu_J(g)/m` by more than `(14/15)^{|J|}/m`. Then at
`n >= C N*(B,L,2^{-u})` with `C = 3 x 10^6`, `Psi_4` accepts rotations of the
truth and rejects `g`, each except with probability `<= 2^{-u}`.*

The mechanism is integrality plus parity: distinct same-length moment
vectors differ by `>= 2/h` at some shape (`mu_J = h mod 2`), the noisy gap is
twice the threshold, per-read variance is `<= 1`, and Bernstein plus a union
bound over `<= 4L^3` shapes needs
`n >= (20/3) B^2 ((u+4) ln 2 + 3 ln L)`, which `C N*` dominates via the
imported audited lower bound `N*(B,L,2^{-u}) >= c_B B^4 u / L` with
`c_B = (ln 2)/(684 v_5) > 1/60000`, `v_5 = 45472/855`
([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7,
audited context in [nstar-audit-506.md](nstar-audit-506.md) §1b) and
`B^4/L >= B^2 (L+2)` for `B >= L+1`; the arithmetic chain is checked in
verifier block G(vii). Two qualifications are part of the result, not footnotes:

* *Injectivity is a hypothesis.* Theorem S needs the moment vectors to
  differ. That is verified finite on the §3 range and open in general
  (§5); Theorem S is vacuous where a blind pair exists.
* *`Psi_4` is not `O(nL)`.* The full shape family has
  `sum_{s<=4} C(L-1,s-1) = Theta(L^3)` shapes (verifier [H]); forming all
  empirical moments costs `Omega(#shapes)` words already at `n = 1`, against
  an `O(nL) = O(L)` budget, and the naive empirical computation is
  `Theta(n L^4)`. So Theorem S is a statistical separation, **not** Lemma W.
  An `O(nL)` version needs `O(1)` candidate-chosen shapes — exactly the
  adaptive-order route (a) of [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §6,
  which remains open.

**Cross-length obstruction (proved here as bound analysis).** For `h != m`
the only general gap bound is integrality, `>= 1/lcm(h,m) >= 1/(hm)`, and a
computable threshold must majorise `lcm(h,m)` by `hm <= Bm` (the estimator
knows neither `h` nor `lcm`; `h_min` from width-9 recovery does not determine
`lcm(h,m)` — §4). At `C N*` the soundness requirement
`n ≳ (u + log L) B^2 m^2 lam^{-8}` against `C N* ≳ B^4 u/L` loses a factor
`≍ L` (times `m^2/B^2`): **no uniform `C` is certified by the integrality
bound**, and the bound is tight in scale — the two-run class family attains
max order-4 normalised gap exactly `4/lcm(h,m)` at `L = 6..11` (verifier
block G(iii); there `lcm = Theta(B)`, so that family itself separates).
Whether both-in-class cross-length pairs with `lcm(h,m) ≍ B^2` attaining
`Theta(1/lcm)` at order `<= 4` exist is **open**; the named obstruction for
the order-4 route is the pair (integrality `1/lcm` vs the `B^4/L` scale of
`N*`, estimator-blind `lcm`). The `B = L` slice is excluded throughout:
the recorded `N*` lower bound needs `B > L`, and at `B = L` the imported
scale `N*(L,L,delta) = Theta(L(t + ln L))`
([composition3-promise-506.md](composition3-promise-506.md) X5 item 3) is below
the order-4 requirement `≍ L^2 (u + log L)` by a factor `≍ L`. This matches
Lemma W's `B > L` slice ([b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0).

**Consequence for Lemma W / O7.** Fixed order 4 is not obstructed by any
explicit pair on the exhausted range (contrast orders 2 and 3), and at
`L <= 4` it is not obstructed at all. Lemma W itself stays **OPEN**: the
remaining gaps are injectivity beyond the range, quaternary words, the
`O(nL)` shape-selection problem, and cross-length uniformity. O7 is
unchanged.

## 1. Setting and imports

Benchmark, read law, `C_506`, `N*`, `U`, Definition P/V, and Lemma W are as in
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0/§1 and
[composition3-promise-506.md](composition3-promise-506.md) §1-3 (imported,
audited). The truth class: primitive circular DNA words of length
`h >= L >= 2` whose own-length `L`-spectrum fibre is a singleton (the
multiset of the `h` length-`L` windows determines the word up to rotation);
branching allowed. Reads: `n` iid oriented uniform-start length-`L` windows
under exactly `epsilon = 1/20` symmetric substitution
(`K(a,a) = 19/20`, `K(a,b) = 1/60`).

*Binary fibre equals DNA fibre (proved here).* If `w` uses only `{A,C}` and
`x` is a DNA word with `D_L(x) = D_L(w)`, every window of `x` is a window of
`w`, hence an `{A,C}`-word, so `x` uses only `{A,C}`. Therefore the
`C_506(L)` fibre of a binary word is its binary fibre, and the census's
binary Parikh enumeration is exhaustive over the DNA fibre. (This is also
why `D_L` forcing the Parikh vector, used by both fibre tests below, is
sound: summing window letter-counts gives `L` times the word's counts.)

Imported audited inputs used: (i) Theorem R of
[psound-noncentral-506.md](psound-noncentral-506.md) §3 (audited in
[psound-noncentral-audit-506.md](psound-noncentral-audit-506.md), proved there
modulo `(LA-L)` — [nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md)
Lemma A item 3, audited PASS with repair R1 in
[nstar8-audit-506.md](nstar8-audit-506.md), at the `u_S >= 1` conclusion):
distinct-
length words with identical read laws have the longer word outside
`C_506(L)`; both-in-class distinct-length pairs therefore have distinct read
laws, and `N*` is finite. (ii) The recorded adjacent-length bound
`N*(B,L,2^{-t}) >= (ln 2)/(684 v_5) B^4 t / L` for `B > L`, `t >= 3`,
`v_5 = 45472/855` ([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
§7; the `g = B-1` form audited in [nstar-audit-506.md](nstar-audit-506.md)
§1b). (iii) The `B = L` scale `N*(L,L,delta) = Theta(L(t + ln L))`
([composition3-promise-506.md](composition3-promise-506.md) X5 item 3). (iv) The
order-`r` marginal-check model and the order-2/order-3 obstruction pairs of
[b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §5.2 (recomputed in verifier
block D). (v) Theorem R / Corollary R1 of
[b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) (reflection-blindness of
reversal-invariant statistics): the census below tests the full moment
vector, which is reflection-closed, so any collision it rules out includes
reversal pairs; the distinct-window restriction of that census is dropped
here.

## 2. The `L <= 4` theorem

Proof in §0. Remarks on scope: the argument uses only that order `<= 4`
moments exhaust all shapes when `L <= 4`; it is therefore a statement about
the fixed order 4, not about growing order. The same proof shows the
stronger finite statement recorded without the class hypothesis: at
`L <= 4`, equality of normalised order-`<=4` moment vectors implies equality
of normalised `D_L` laws (verifier block E checks the grouping equality on
all binary necklaces `h <= 8`). Cross-length pairs with equal normalised
`D_L` exist outside the class (e.g. scaled repetitions `g = S^b`,
`D(g) = b D(S)`), which is exactly why the imported Theorem R — the longer
word out of class — is needed and sufficient.

## 3. The repeated-window census (`L >= 5`)

### 3.1 Method

Enumerate primitive binary necklaces by length (FKM generation; verified
against brute-force canonical representatives for `h <= 12`, block A). For
each, compute the normalised order-`<=4` moment vector exactly (integer
bit-trick moments, cross-checked against the naive product-sum definition
on every binary word `h <= 8`, block B). Group all lengths `L <= h <= H`
together by the normalised vector (exact tuple keys; the long search groups
by a cryptographic hash and re-verifies groups exactly). For every word in
a collision group, decide `C_506(L)` membership by an exact singleton-fibre
test: enumerate the Parikh class (words with the forced letter counts) and
check no non-rotation has the same `D_L`. Two independent implementations
(integer submask iteration and string/Parikh enumeration) agree on every
binary necklace `h <= 10`, `L <= h` (block C), and the known values are
reproduced (order-2 pair in class; the `h = 8, L = 4` moment-collision words
`AAACAACC`/`AAACCAAC` and `AACCACCC`/`AACCCACC` not in class; `AAC` at
`L = 2` in class).

### 3.2 Results

Shipped verifier range (`h <= 18`, `L = 5..12`; pool = primitive binary
necklaces of lengths `[L,18]`):

```
L=5 : pool=31034 coll_groups=8107 cross_groups=70  words_in_coll=22422 class_words_in_coll=68 blind=0
L=6 : pool=31028 coll_groups=4248 cross_groups=40  words_in_coll=9100  class_words_in_coll=40 blind=0
L=7 : pool=31019 coll_groups=1227 cross_groups=14  words_in_coll=2507  class_words_in_coll=14 blind=0
L=8 : pool=31001 coll_groups=279  cross_groups=6   words_in_coll=560   class_words_in_coll=6  blind=0
L=9 : pool=30971 coll_groups=79   cross_groups=0   words_in_coll=158   class_words_in_coll=0  blind=0
L=10: pool=30915 coll_groups=14   cross_groups=0   words_in_coll=28    class_words_in_coll=0  blind=0
L=11: pool=30816 coll_groups=2    cross_groups=0   words_in_coll=4     class_words_in_coll=0  blind=0
L=12: pool=30630 coll_groups=0    cross_groups=0   words_in_coll=0     class_words_in_coll=0  blind=0
```

Long search (`h <= 20`, `L = 5..12`, separate script
[`search_506_lemmaw4.py`](search_506_lemmaw4.py); recorded output):

```
L=5 : pool=111005 coll_groups=27563 cross_groups=146 words_in_coll=93806 class_words_in_coll=138 blind=0 (438s)
L=6 : pool=110999 coll_groups=20591 cross_groups=82  words_in_coll=47366 class_words_in_coll=82  blind=0 (218s)
L=7 : pool=110990 coll_groups=7254  cross_groups=40  words_in_coll=15060 class_words_in_coll=40  blind=0 (78s)
L=8 : pool=110972 coll_groups=1708  cross_groups=20  words_in_coll=3461  class_words_in_coll=20  blind=0 (18s)
L=9 : pool=110942 coll_groups=422   cross_groups=4   words_in_coll=849   class_words_in_coll=4   blind=0 (13s)
L=10: pool=110886 coll_groups=112   cross_groups=0   words_in_coll=224   class_words_in_coll=0   blind=0 (13s)
L=11: pool=110787 coll_groups=22    cross_groups=0   words_in_coll=44    class_words_in_coll=0   blind=0 (18s)
L=12: pool=110601 coll_groups=2     cross_groups=0   words_in_coll=4     class_words_in_coll=0   blind=0 (19s)
```

Reading: collisions of the normalised moment vector are abundant without
the class restriction (the `h = 8, L = 4` pairs above are the smallest), but
on this range a collision group never contains two `C_506(L)` members —
same length or cross length. At `L = 5` only 68 of the 22,422 collided
words are class members, and no two share a group. Combined with Theorem
L4, there is no both-in-class order-4-blind pair for binary words with
`h <= 18` (verifier) / `h <= 20` (long search) and `L <= 12`; the
independent audit extends the finite range to `13 <= L <= 20` with
`h <= 20`, where it found no normalised-moment collision at all
([lemmaw4-audit-506.md](lemmaw4-audit-506.md)), and for `L > 20` the
condition `h >= L` excludes `h <= 20` vacuously. The alphabet
restriction is explicit: quaternary injectivity beyond the
[b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) screen is not covered here.

## 4. Step (2): quantitative separation and the exact obstructions

### 4.1 The noisy statistic

For binary truths/candidates define `f(A)=+1`, `f(C)=-1`, `f(G)=f(T)=0`.
Under one 5%-channel use, `E[f(Y)|X=A] = 19/20 - 1/60 = 14/15` and
`E[f(Y)|X=C] = 1/60 - 19/20 = -14/15` (verifier block G(i), exact); hence for a
shape `J` and a uniform-start read from `w`,

```
E[ prod_{j in J} f(Y_{t+j}) ] = (14/15)^{|J|} mu_J(w)/h,
```

(the start average is exact by circular translation invariance; verified by
literal enumeration over all `4^L` reads at `L = 3,4`, block G(ii)). The
empirical moment `Zhat_J` averages this per-read quantity (itself an average
over the `L - max J` internal starts, valued in `[-1,1]`, so per-read
variance `<= 1`) over `n` reads.

### 4.2 Gaps

Normalised moment differences are rationals with denominators `h, m`, so a
nonzero difference is `>= 1/lcm(h,m)` in absolute value (the moment form of
the exact gap lemma of [psound-crosslength-506.md](psound-crosslength-506.md),
audited). Same length improves this by parity: `mu_J(w)` is a sum of `h`
signs, so `mu_J(w) = h (mod 2)` for every `J`, and two same-length words have
even difference; a nonzero normalised gap is `>= 2/h`. Noisy gaps multiply
by `(14/15)^{|J|} >= (14/15)^4`. In particular the same-length noisy gap at
a separating shape is at least `2 (14/15)^4 / B` (for `h = m <= B`), twice the
`Psi_4` threshold `(14/15)^{|J|}/m` at that shape.

### 4.3 Same-length separation (Theorem S)

Bernstein for bounded iid summands (`|Z| <= 1`, `Var <= 1`):
`Pr[|Zhat - EZ| >= tau] <= 2 exp(- n tau^2 / (2 + 4 tau/3))`, and for the
thresholds above (`tau <= 1`) this is `<= 2 exp(-3 n tau^2/10)`. A union bound
over the `N_sh <= 4 L^3` shapes (two-sided candidates absorbed below) shows
`Psi_4` is complete and same-length-sound with error `<= 2^{-u}` whenever

```
n >= (10 / (3 (14/15)^8)) B^2 ((u+4) ln 2 + 3 ln L)
   <= (20/3) B^2 ((u+4) ln 2 + 3 ln L)        ((15/14)^8 < 2, block G(vi)).
```

With the imported bound §1(ii), `C N*(B,L,2^{-u}) >= C c_B B^4 u/L`, and
`B^4/L >= B^2 (L+2)` for `B >= L+1`, the choice `C = 3 x 10^6`
(`C c_B > 50` since `c_B > 1/60000`, block G(v)) dominates: it suffices that
`50 (L+2) u >= (20/3)((7/10)(u+4) + 3L/2)`, using `ln 2 < 7/10` and
`ln L <= L/2` (both from `e > 65/24`, block G(iv),(viii)); indeed, moving
the `u`- and `L`-terms across, the required inequality is
`u (50L + 100 - 14/3) >= 10L + 56/3`, and for `u >= 3` the left side is at
least `3 (50L + 100 - 14/3) = 150L + 286 > 10L + 56/3` (chain checked on a
finite grid in block G(vii); the inequality itself is the two-line display
above, and the audit checker block F verifies the linearity step for all
`L >= 2`, `u >= 3`). At general `0 < delta <= 1/8` run at
`u = ceil(max(3, log2(1/delta)))` as in
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0; the constant changes by the
usual factor only. This proves Theorem S. The runtime obstruction is
separate (§4.5); Theorem S is not Lemma W.

### 4.4 Cross-length: the factor-`L` obstruction

For `h != m` the gap is only `>= (14/15)^4 / lcm(h,m)`. A length-blind check
cannot use `lcm(h,m)` as a threshold scale: it does not know `h`. Width-9
recovery determines `h_min` exactly at the promise scale
([b-gt-l-width9-506.md](b-gt-l-width9-506.md) Corollary B — an unaudited
import; only the algebra `h_min | h` from its definition is used here, not
its recovery-event hypotheses), and
`h = b h_min`, but `lcm(b h_min, m)` still depends on the unknown `b`; the
best computable majorant is `h m <= U m` (resp. `B m` for `m <= B`
candidates). Soundness at `C N*` would need (Bernstein, §4.3 form)
`n ≳ (u + log L) B^2 m^2 (15/14)^8`, while
`C N* ≳ C c_B B^4 u/L`; the ratio is `≍ L m^2/B^2 · (u + log L)/(C c_B u)`,
which is `≳ L` already for `m ≍ B` and grows with `m/B` for `m <= U`
candidates. Hence **no uniform `C` follows from the integrality bound**, for
either the `m <= B` or the `m <= U` candidate range. This is a statement
about the bound, and the bound cannot be improved as a rational statement:
the two-run family `S_L = A^{L+5}C`, `g_L = A^{L+12} C A^{L-2} C` (both in
`C_506(L)` for `L >= 10`, imported audited via
[psound-wide-506.md](psound-wide-506.md) Proposition 4.1; membership at
`6 <= L <= 9` is verified finite in the audit checker, block F) has max order-4 normalised moment gap exactly
`4/lcm(h,m)` for `L = 6..11` (verifier block G(iii); `lcm = m` there, so the
scale is `Theta(1/B)` and that family is not a counterexample — it shows the
`1/lcm` scale is attained). What is **open**: both-in-class cross-length
pairs with `lcm(h,m) ≍ B^2` and order-`<=4` gap `Theta(1/lcm)`. Proving
their nonexistence (or a min-gap bound `≳ sqrt(L)/B^2`, which is what
uniform `C` needs) is at least as hard as the injectivity question itself;
we name this as the exact obstruction for the uniform cross-length
order-4 route. (A variance-efficient per-read bound `o(1)` would repair
completeness-side estimates at the price of the open route 3 of
[b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §6, but the soundness
factor-`L` loss above is independent of the variance bound: it is
`gamma^2 N*` with `gamma = Theta(1/lcm)`.)

### 4.5 Runtime obstruction for the full order-4 family

The shape family `{J : 0 in J, 1 <= |J| <= 4}` has
`N_sh = sum_{s=1}^4 C(L-1,s-1) = Theta(L^3)` elements (verifier [H]; e.g.
`N_sh(20) = 1160`). Any check that forms all empirical order-4 moments must
write `Omega(N_sh)` words; at `n = 1` the worst-case `O(nL)` budget is
`O(L) < N_sh` for `L >= 5`, and the straightforward computation is
`Theta(n L^4)` (per read, per shape, `Theta(L)` starts). Candidate-side
moments for all shapes cost `Theta(m L^3)` by the straightforward per-start
computation (whether that fits the `O(nL)` budget at the promise scale is
not asserted here and is not needed: the empirical-side obstruction above
is the binding one). Conclusion:
**the full-family order-4 check is not an `O(nL)` Lemma W predicate.**
An `O(nL)` order-4 check must select `O(1)` shapes from the candidate (and
read length) alone; that no such selection is known to separate every
wrong candidate is precisely the adaptive-order route (a) left open in
[b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §6. We do not claim an
`Omega(nL)` lower bound for every conceivable aggregate statistic; the
obstruction proved here is for checks that materialise the full empirical
shape vector.

## 5. What remains

* Injectivity of the normalised order-4 moment map on `C_506(L)` beyond the
  exhausted range (`h > 20`, or quaternary words): **open** (conjecture:
  injective on the whole binary class; labelled, unproved — the
  distinct-window census of [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md)
  and §3 here are evidence only).
* A both-in-class cross-length pair attaining `Theta(1/lcm)` at order `<= 4`
  with `lcm ≍ B^2`, or a min-gap theorem excluding it: **open** (§4.4).
* An `O(1)`-shape candidate-adaptive order-4 (or growing-order) selection
  with uniform `C N*` separation, i.e. Lemma W route (a): **open**.
* The `B = L` slice and the general `delta` conversion beyond §4.3's
  reduction: unchanged from the width-9 packet.

Either a blind pair (§5 first bullet, negation) or a determination theorem
would close the fixed-order-4 question; neither is claimed here. O7 remains
**OPEN**; E27 keeps its label.

## 6. Finite verifiers

`python3 docs/research/verify_506_lemmaw4.py` (68,993 exact checks, ~1 min):
[A] generator vs brute force, `h <= 12`; [B] moments bit-trick vs naive +
parity, `h <= 8`; [C] fibre-test cross-validation, `h <= 10`, + known values;
[D] order-2/order-3 pairs recomputed (profiles, first differences, class
membership); [E] `L <= 4` Walsh inversion and grouping equality, `h <= 8`;
[F] census core `h <= 18`, `L = 5..12` (table in §3.2); [G] eigenvalue
`14/15`, literal noisy-moment factorisation, two-run gaps `4/lcm`
(`L = 6..11`), rational bounds (`e > 65/24`, `ln 2 in (2/3, 7/10)`,
`c_B > 1/60000`, `(15/14)^8 < 2`), shape-count bounds, Bernstein-chain grid;
[H] shape-count formula. It checks no asymptotic step beyond the listed
rational inequalities and finite instances.

`python3 docs/research/search_506_lemmaw4.py 20 L` (per `L = 5..12`):
the `h <= 20` extension of [F] with hash grouping and exact regrouping;
recorded output summarised in §3.2. Single searches were run one `L` at a
time, memory well under 3 GB.

## 7. Ledger

**Question.** At exactly `epsilon = 1/20`, `B > L`, Lemma W at fixed order 4:
(1) does a both-in-class pair of primitive necklaces with repeated windows
share the full normalised order-`<=4` moment vector (assistant's census gap
from [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md))? (2) If not, is there a
quantitative order-4 separation at `C N*` with an `O(nL)` check and explicit
constants?

**Result.** (1) No such pair at `L <= 4` at any length (Theorem L4, proved
here via Walsh inversion + imported audited Theorem R), and none for
`L = 5..12` on the exhausted binary range `h <= 18` (verifier) / `h <= 20`
(long search), same or cross length — so no order-`<=4` marginal check is
obstructed by an explicit pair there, in contrast to orders 2 and 3.
(2) Same-length binary pairs separate quantitatively at `C N*` with
`C = 3 x 10^6` (Theorem S), conditional on injectivity at the instance;
but the full-family check is not `O(nL)` (`Theta(L^3)` shapes), and
cross-length uniformity is obstructed by exactly the factor `L` separating
the integrality gap `1/lcm(h,m)` from the `B^4/L` scale of `N*` (with
`Theta(1/lcm)` attained by the two-run family). Lemma W is not proved and
O7 is unchanged.

**Epistemic class.** Theorem L4 and the gap/parity/runtime bounds: proved
here. Theorem S: proved here conditional on the stated injectivity
hypothesis and the imported audited `N*` lower bound. Census: verified
finite on the stated ranges. Not independently audited. Not Lean. Not a
general lower bound.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon = 1/20`; circular words; binary sub-alphabet for the census and
Theorem S (class membership exact by §1); imports (i)-(v) of §1 at their
audited scopes.

**Evidence.** §2/§4 proofs; §3 exact censuses;
`verify_506_lemmaw4.py` (68,993 checks);
`search_506_lemmaw4.py` recorded lines in §3.2.

**Failed approaches.**
- A first long-search implementation grouped normalised keys with the word
  length included in the hash (splitting every cross-length group) and had
  an FKM loop typo; the `L = 4, h <= 8` sanity run (expected: exactly the
  two known non-class collisions) exposed both before any claim was taken.
- A first census implementation storing all words and full tuple keys for
  `h <= 20` was killed by memory under machine load; the shipped long
  search streams by length and groups by hash with exact regrouping.
- Quaternary exhaustive search was not attempted (cost); quaternary
  injectivity remains at the previous packet's screen level (evidence).

**Recommended next packet.** Either (a) prove/disprove binary order-4
injectivity in general (e.g. min-gap structure from singleton fibres, or a
larger targeted search guided by the `L = 5,6` near-miss class words), or
(b) attack Lemma W route (a) directly: `O(1)` candidate-chosen order-4
shapes with a uniform separation proof, including the cross-length
`lcm` threshold problem of §4.4 via `h_min` information.

**Branch and commit.** `research/506-s50-lemmaw4-20261215`, based on
`origin/optimal-noisy` at `8142e481`; this note,
`verify_506_lemmaw4.py`, `search_506_lemmaw4.py`, and the §O7 progress
entry are committed on it (signed; see branch history). Not merged into
`optimal-noisy` or `main` by this packet.

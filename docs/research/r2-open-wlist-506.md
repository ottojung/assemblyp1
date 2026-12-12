# `R2_open'` at `L >= 400`: the `W*` list packet (#506 milestone 2, `X8'`)

Status: **research note, partial result, independently audited** in
`r2-open-wlist-audit-506.md` (`7dab4db`): the repairs R1-R4, the lag-pair
projection lemma, the two-block consequence and the exhaustive `L = 2..7`
ratios pass; nothing open is called proved. The audit's wording repair is
applied and corrected after the `X8'` audit at `4967171e`: "every true
window is observed Omega(B^3) times" now reads "is the underlying window of
Omega(B^3/L) reads" (Omega(B^3) is the coverage nL/h of a position, not the
per-window count; exact-window observation is not proved; noise correction
is the missing step). The repairs R1-R4 have since
been folded into the body of `r2-open-wstar-506.md` as well (this branch),
so both notes carry the repaired sentences; the `W*` note and its re-audit
are on `origin/optimal-noisy` now, and the earlier premise saying they were
not is superseded. Earlier status: **research note, partial result**.
Session 49, 2026-12-12, branch `research/506-s49-r2wlist-20261212`, based on
`origin/optimal-noisy` at `55a9e051`. Exactly `epsilon = 1/20` throughout;
no other noise rate is considered. No Lean formalization, no manuscript
change, no milestone completion. **Full `X8'` and milestone 2 remain
open.**

This packet continues the repaired `W*` note. At the packet's base
`55a9e051` that note and its re-audit were not yet on `origin/optimal-noisy`;
they are on the newest tip now (`docs/research/r2-open-wstar-506.md`,
`docs/research/r2-open-wstar-reaudit-506.md`). I read both in full (the
originals at `a17d8102` on `research/506-s49-r2wfix-20261212` and `a80efda`
on `research/506-s49-r2wreaudit-20261212`) and did not merge either branch.
The four repairs below are the re-audit's residual findings ([re-audit]
Sec. 4.1-4.3 and Sec. 6).

Short answers, in packet order:

* **(1) Small repairs: DONE.** Sec. 5.1 is requalified to comparable
  reduced lengths (the general closure bound forces
  `max(a,b)/min(a,b) = O(1)`, not bounded `a,b`); Proposition 6.1 is
  restated on rotation classes and its union bound no longer charges
  rotations; the Block G label is the full `l1 = 8/lcm` (the checked
  `4/lcm` is `C+G+T`, and `A` contributes the other `4/lcm`); Remark 4.1
  is requalified to non-rotation pairs. Each is an exact statement below,
  checked in the verifier.
* **(2) The lcm-scale pair question: two-block family DECIDED (not at the
  lcm scale), general case NOT DECIDED.** Exact exhaustive search at
  `L = 2..7` on the two-block family `a = L`, `b = 2L-1` gives a growing
  ratio `C/(L/lcm^2)` (`0.84, 2.87, 6.07, 10.48, 16.08, 22.88` at
  `L = 2..7`), and Corollary 3.3 proves `C >= (lambda^4 L/72) L/lcm^2`, so
  this family is not at the lcm scale. The equal-frequency family
  `a = 1`, `b = 2` is at a roughly constant `3.4 L/lcm^2`. For a general
  comparable-length pair the exact missing step is an asymptotic bound on
  `C` (Sec. 3).
* **(3) A general matching upper bound for `W*` / an estimator: NOT
  PROVED.** The precise obstruction: the only general upper-bound
  construction is insertion in a long `A`-run, and its `chi2` is a factor
  `L` above the target on clustered truths because the window-count
  variance is `Theta(L^2)` (Sec. 4). Count matching is refuted at
  `L = 12`; what replaces it is the full `L`-spectrum (which determines
  every `C_506` truth by the singleton fibre) or the full likelihood, not
  a fixed finite statistic set.
* **(4) The candidate list `H-List`: NOT CONSTRUCTED.** A conditional
  construction is recorded: if the exact `L`-spectrum of the truth were
  known, the list is a **singleton**, because the spectrum determines
  `h` and the truth is the unique rotation class in its fibre. With
  `n >= C N*` every true window is the underlying window of `Omega(B^3/L)`
  reads (the coverage of a position is `Omega(B^3)`), so the spectrum has
  abundant signal; what is missing is a
  scale-free estimator of the multiplicity vector (`h` is not observed), a
  proved noise-correction step, and a `(P-sound)` certificate accepted by
  `VERIFY_u` (Sec. 5).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Four small repairs requested by the re-audit | **REPAIRED** (R1-R4 in Sec. 2; exact checks in the verifier) |
| 2 | lcm-scale pair for letter-matching pairs with comparable reduced lengths (two-block `a=L`, `b=2L-1` first) | **TWO-BLOCK DECIDED, GENERAL OPEN**: Corollary 3.3 proves `C = Omega(L^2/lcm^2)` (so not `O(L/lcm^2)`) for the two-block family; exact search at `L = 2..7` agrees; the general comparable-length case and its exact missing step are in Sec. 3 |
| 3 | General matching upper bound for `W*` / estimator reaching `C N*` on all of `X8'` | **NOT PROVED**: precise `chi2`/variance obstruction in Sec. 4; count matching replaced by the full spectrum or likelihood, no estimator constructed |
| 4 | `H-List` of `poly(L)` candidates in `O(nL)` containing the truth w.p. `1-delta/4` at `n >= C N*`, then `(P-sound)`/`(P-complete)` with a `VERIFY_u` certificate | **NOT CONSTRUCTED**: conditional singleton-list construction from the exact spectrum; the missing pieces are the scale `h`, noise correction and `(P-sound)` (Sec. 5) |
| 5 | `X8'` / milestone 2 | **OPEN** |

## 1. Setting and imports

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): `eps = 1/20`,
`K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `lambda = 14/15`;
`C_506 = C_506(L)` is the class of primitive circular DNA words with
`h = |S| >= L >= 2` and singleton own-length `L`-spectrum fibre; `q_S` is
the law of one oriented read of length `L` at a uniform start; `n` reads are
iid; the estimator gets neither `h` nor `B`.

```
R2(L)     = {S in C_506 : ceil(6L/5) <= |S| < K},  K = ceil(L sqrt(V^L)),  V = 3307/3136
R2_open'  = {400<=L<410, dmin<8L/25-1} u {410<=L<4000, dmin<29L/100-1}
            u {L>=4000, dmin<13L/50-1}
C(P,Q)    = sup_{0<s<1} -log BC_s(P,Q),   BC_s(P,Q) = sum_y P(y)^{1-s} Q(y)^s
lcm       = lcm(h_S,h_T),   g = gcd(h_S,h_T),   H = max(h_S,h_T),   h = H
p_W       = length-L window law of W;  q_W = K^{tensor L} p_W
Rbar_W    = (1/h_W) sum_x R_{W_x},   R_w(y) = prod_{i: w_i != A} K(y_i|w_i)/K(y_i|A)
q0        = K(.|A)^{tensor L}
W*(S; R)  = inf { C(q_S,q_T) : T in R cap C_506, h_T != h_S, T not a rotation of S }
p_b(W)    = circular bigram frequency of b in W
N_b(y)    = sum_{i=1}^{L-1} 1[y_i y_{i+1} = b]   (bigram count of a read)
```

Imported at audited scopes: the support/TV theorem
`C >= (98/225)/lcm^2` for `p_S != p_T`
([r2-low-distance-closure-506.md](r2-low-distance-closure-506.md) Theorem 3.1,
audited; equal-length Corollary 3.2 requires `T` not a rotation of `S`); the
Bernstein/Chernoff machinery of
[r2-low-distance-unequal-506.md](r2-low-distance-unequal-506.md) (Lemmas
4.1-4.3, audited); the `F_L` slice bounds (Theorems 3.4 and 4.4 there); the
cross-length support and quantisation lemmas of
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) (Proposition
4.1) and [r2-open-rivals-506.md](r2-open-rivals-506.md) (Lemma 4.1); the
family upper bound of [r2-open-rivals-506.md](r2-open-rivals-506.md)
Theorem 3.1; Definition P/V, `X5(2)` with `c_B = 1/52500` and `X5(3)` from
[composition3-promise-506.md](composition3-promise-506.md); and the shared
`VERIFY_u` of [shared-verify-composition-506.md](shared-verify-composition-506.md)
Sec. 2.2. Two elementary facts are reused: `C(P,Q) <= KL(P||Q) <= chi2(P||Q)`,
and independence across read positions for `q0`-products.

Finite verifier: [verify_506_r2_open_wlist.py](verify_506_r2_open_wlist.py)
(standard library only; exact `int`/`Fraction` in Blocks A-F and H; Block G
is an exhaustive enumeration over all `4^L` reads with exact rational window
sums and a 60-digit `Decimal` Chernoff exponent, no sampling; 165 checks,
under a minute).

## 2. The four repairs

### R1. Sec. 5.1: comparable reduced lengths, not bounded ones

Let `S,T` be a **letter-matching** pair (`p_a(S) = p_a(T)` for every letter,
`m >= 2` first differing marginal order), `g = gcd(h_S,h_T)`,
`a = h_S/g`, `b = h_T/g` (coprime), `H = g max(a,b)`, `lcm = g a b`.

**Corrected statement (proved here).** The audited closure bound is
`C >= 2lambda^4/lcm^2` (closure Theorem 3.1 at `m >= 2`; the `F_L`-specific
`2lambda^4/h_T^2` of closure Sec. 4.2 is the case `a = 1`). Its ratio to the
lcm scale `g^2/H^4` is

```
(2lambda^4/lcm^2) / (g^2/H^4) = 2lambda^4 max(a,b)^4/(a^2 b^2)
                             = 2lambda^4 (max(a,b)/min(a,b))^2.
```

Hence a necessary condition for an lcm-scale pair is
`max(a,b)/min(a,b) = O(1)` (**comparable** reduced lengths), not
`a,b = O(1)` (bounded). For `F_L`, `a = 1`, so comparable is bounded there
and the repaired note's `F_L` sentence stands. For the two-block family
`a = L`, `b = 2L-1` the reduced lengths are coprime, comparable
(`max/min -> 2`), and the ratio tends to `8lambda^4`.

*Proof.* Substitute `lcm = g a b` and `H = g max(a,b)`; the algebra is
exact. `[]`

The re-audit's scope correction is therefore accepted: the general
letter-matching reduction says **comparable**, and only the `F_L`
specialization says **bounded**. This does not decide the lcm-scale
question (Sec. 3).

### R2. Proposition 6.1: quotient rotations in the union bound

The re-audit's rotation caveat is real: if `T` is a rotation of `S`, then
`q_T = q_S` (the window multiset is unchanged) and `C(q_S,q_T) = 0`, while
`Pr[log(q_T/q_S) >= 0] = 1`; the Chernoff step `e^{-nC} = 1` gives no decay,
and closure Corollary 3.2 is stated only for `T` not a rotation of `S`.
The corrected reduction is stated on **rotation classes**.

**Proposition 6.1' (conditional statistical reduction on `{F_L}`; proved
here).** Fix `L >= 400`, `B >= 2L`, `u >= 3`, and `tau = c_tau/(L B^2)` with
an absolute `c_tau > 0`. Suppose an `O(nL)` procedure on reads `Y` outputs a
set `List(Y)` of rotation classes in `C_506 cap R2_open' cap {|T| <= B}`
such that

1. `[F_L] in List(Y)`;
2. every rotation class `[T]` with `|T| <= B` and
   `C(q_{F_L},q_T) <= tau` lies in `List(Y)`;
3. `|List(Y)| <= 2^{c' u}`.

Then for the truth `F_L`, maximum likelihood over the classes in `List(Y)`
errs with probability at most `2^{c'u} e^{-n c_W/(L B^2)}`; at
`n >= (c'+1)(ln 2) u L B^2/c_W` the error is at most `2^{-u}`.

*Proof.* Let `T` be a class in the list with `T != F_L` (not a rotation of
`F_L`, by the quotient). If `|T| != 2L`, then `|T| <= B`. If `T` is a
letter-mismatch rival, the `F_L` lower bound (unequal Theorem 4.4 with
`h_T <= B`) gives `C >= c_W/(L B^2)`. If `T` is letter-matching, the closure
bound `2lambda^4/h_T^2 >= 2lambda^4/B^2` is at least `c_W/(L B^2)` as
`2lambda^4 L >= c_W`. If `|T| = 2L`, closure Corollary 3.2 applies **because
`T` is not a rotation of `F_L`**, and gives `98/(225(2L)^2) >= c_W/(L B^2)`
for `B >= 2L`. The union bound now ranges over the at most `2^{c'u}-1`
non-truth classes, and the Chernoff bound
`Pr[log(q_T/q_{F_L}) >= 0] <= e^{-n C(q_{F_L},q_T)}` gives the display. `[]`

This is still conditional and is **not** Definition P: the list's existence
is assumed, `(P-sound)` over all truths is not proved, and no `VERIFY_u`
certificate is produced.

### R3. Block G: the full letter `l1` is `8/lcm`

For `F_L = A^{L-1} C G T A^{L-3} C` and `T_L = A^L C G T A^{L-3} C`,
`lcm = 2L(2L+1)`. The exact letter-frequency differences are

```
A: (2L-4)/(2L) - (2L-3)/(2L+1) = -4/lcm
C: 2/(2L) - 2/(2L+1)           =  2/lcm
G: 1/(2L) - 1/(2L+1)           =  1/lcm
T: 1/(2L) - 1/(2L+1)           =  1/lcm
```

so the full `l1` is `8/lcm = 4/lcm (A) + 4/lcm (C+G+T)`. The old Block G
label `4/lcm` checked only `C+G+T`; the exact check was correct but the
label understated the distance. **Repaired:** the label is the full
`8/lcm`, with the `A` part displayed separately.

### R4. Remark 4.1: non-rotation pairs

Remark 4.1 said "for every pair of length-`L` truths". For a rotation pair
`T = S_x`, `q_T = q_S`, so `C = 0`, while the displayed lower bound
`(ln 2/30000)/(L(3+ln L))` is positive; the two-point bound is vacuous for
indistinguishable pairs. **Repaired:** "for every **non-rotation** pair of
length-`L` truths". The algebra `t/(t+ln L) >= 3/(3+ln L)` for `t >= 3` is
unchanged and is checked exactly in the verifier (Block F).

## 3. The lcm-scale pair question

### 3.1 Families and exact search

Three comparable or near-comparable families are tested, with `S` and `T`
as circular words:

| family | `S` | `T` | `(h_S,h_T)` | `(a,b)` | `g` |
|---|---|---|---|---|---|
| two-block | `A^L C^L` | `A^L C^L A^{L-1} C^{L-1}` | `(2L,4L-2)` | `(L,2L-1)` | 2 |
| equal-frequency | `A^L C^L` | `A^{L+2} C^{L-2} A^{L-2} C^{L+2}` | `(2L,4L)` | `(1,2)` | `2L` |
| `F_L`/`T_L` | `F_L` | `T_L` | `(2L,2L+1)` | `(2L,2L+1)` | 1 |

The search is exhaustive over all `4^L` reads: `S_W(y)` is computed in
exact `Fraction` arithmetic from the true read law
`R_w(y) = prod_i K(y_i|w_i)/K(y_i|A)`, reads are grouped by
`(#A, S_S, S_T)`, and `-log BC_s` is maximized over `s` in 60-digit
`Decimal` (the function is concave in `s` because `BC_s` is log-convex).
This is an exhaustive numerical evaluation, not a proof and not a sample.

**Two-block family `a = L`, `b = 2L-1`** (`L` in the first column):

| `L` | `C` | `C/(L g^2/H^4)` | `C/(L/lcm^2)` | `C L` |
|---|---|---|---|---|
| 2 | 0.011706570 | 1.896 | 0.8429 | 0.023413 |
| 3 | 0.009577336 | 7.981 | 2.873 | 0.028732 |
| 4 | 0.007744766 | 18.595 | 6.072 | 0.030979 |
| 5 | 0.006468358 | 33.951 | 10.479 | 0.032342 |
| 6 | 0.005537577 | 54.050 | 16.081 | 0.033225 |
| 7 | 0.004834158 | 78.896 | 22.875 | 0.033839 |

The values at `L = 2..6` are recomputed by the verifier; `L = 7` uses the
same exhaustive script (slower, not in the fast verifier). The ratio to
`L/lcm^2` **grows** with `L` (roughly like `L^2`). Corollary 3.3 below proves
this is not a small-`L` accident: `C = Omega(L^2/lcm^2)` for this family. The
data is consistent with `C = Theta(1/L)`.

**Equal-frequency family `a = 1`, `b = 2`:**

| `L` | `C` | `C/(L g^2/H^4)` | `C/(L/lcm^2)` |
|---|---|---|---|
| 2 | 0.027720891 | 3.548 | 0.8871 |
| 3 | 0.070296227 | 13.497 | 3.374 |
| 4 | 0.054064584 | 13.841 | 3.460 |
| 5 | 0.042825409 | 13.704 | 3.426 |

Here the ratio to `L/lcm^2` is roughly constant (`3.4`) for `L >= 3`, and
`C L` is roughly `0.213`: the finite data is consistent with
`C = Theta(L/lcm^2)` for this family. This is the closest tested family to
the lcm-scale alternative, but it is still a factor `~3.4` above `L/lcm^2`
and a factor `~13.7` above `L g^2/H^4`; it is nowhere near the bare lcm
scale `g^2/H^4`.

`F_L`/`T_L` ratios to `L/lcm^2` are `41.8, 56.4, 71.7` at `L = 4,5,6`
(growing), as already recorded in the repaired note's Block J.

### 3.2 What a proof would need, and the bigram obstruction

**Lemma 3.1 (bigram statistic; proved here).** Let `S,T` be circular words
of lengths `h_S,h_T >= L`, and let `b` be a bigram with
`delta = |p_b(S) - p_b(T)| > 0`. Let `N_b` be the bigram count of a read.
If `Var_{q_S}(N_b) <= V_S L` and `Var_{q_T}(N_b) <= V_T L`, then

```
C(q_S,q_T) >= c_K min( L delta^2 / V,  L delta )
```

for an absolute `c_K > 0` and `V = max(V_S,V_T)`. Since a nonzero bigram
difference is a multiple of `1/lcm`, `delta >= 1/lcm`, so `V = O(1)`
gives `C = Omega(L/lcm^2)`.

*Proof.* Under `q_W` the observed bigram probability at a fixed adjacent
position is `p~_b(W) = ((K tensor K) p_b(W))_b`. The difference
`d = p_b(S) - p_b(T)` has coordinate sum zero and `l1 >= 2 delta`; since
`K = lambda I + (1-lambda)J/4`, the smallest eigenvalue of `K tensor K` on
the mean-zero subspace is `lambda^2`, so `l1((K tensor K)d) >=
lambda^2 l1(d)/4` and, since the space has dimension 16, some observed
coordinate differs by `kappa delta` with `kappa = lambda^2/32 > 0`. Hence
`Delta = |E_S N_b - E_T N_b| >= (L-1) kappa delta >= kappa L delta/2`.
The Bernstein two-point bound (the audited Lemma 4.3 of the unequal note)
applied to the bounded indicators gives the Chernoff exponent of the count
statistic at least `Delta^2/(2(VL + Delta/3))`; data processing gives the
same bound for `C(q_S,q_T)`. Taking the worse of the two regimes
`Delta <= 3VL` and `Delta > 3VL` gives the display. `[]`

**Obstruction for the two-block truth.** For `S = A^L C^L`, the exact
window-variance identity gives
`Var_X(N_A(X)) = (L^2+2)/12` (verifier Block H), and the read law adds
only `O(L)` from the noise. Hence
`V = Theta(L)` for the bigram count, and Lemma 3.1 yields only the bare
lcm scale `c/lcm^2`, not `L/lcm^2`. So the *summed* bigram count does not
decide the two-block family; the single lag-pair projection of Sec. 3.3
does, and the exact search shows the true separation is far above what the
summed statistic proves.

### 3.3 A decided family: the two-block separation is not at `L/lcm^2`

**Lemma 3.2 (lag-pair projection; proved here).** Let `S,T` be
letter-matching, `1 <= d <= L-1`, `a` a letter,
`p_d^W(a,a) = Pr_{x uniform}(W_x = W_{x+d} = a)` and
`D_d(a) = p_d^S(a,a) - p_d^T(a,a)`. Then

```
Pr_{q_S}(y_0 = a, y_d = a) - Pr_{q_T}(y_0 = a, y_d = a) = lambda^2 D_d(a),
C(q_S,q_T) >= lambda^4 D_d(a)^2 / 8.
```

*Proof.* `K(a|c) = 1/60 + lambda 1[c=a]`, and both row and column sums of
`p_d^S - p_d^T` vanish because the letter frequencies agree. Expanding the
product gives the first display (the cross terms cancel). The two events
are Bernoulli variables with parameters `p,q`; at `s = 1/2`,
`-log BC_{1/2} >= H^2/2` and
`H^2 >= (sqrt p - sqrt q)^2 = (p-q)^2/(sqrt p + sqrt q)^2 >= (p-q)^2/4`,
so `C >= H^2/2 >= (p-q)^2/8`. `[]`

**Corollary 3.3 (the two-block family is not at the lcm scale; proved
here).** For `S_L = A^L C^L`, `T_L = A^L C^L A^{L-1} C^{L-1}`, `g = 2`,
`lcm = 2L(2L-1)`, and every `1 <= d <= L-1`,

```
p_d^S(A,A) - p_d^T(A,A) = d/lcm,
C(q_S,q_T) >= lambda^4 d^2/(8 lcm^2).
```

At `d = floor(L/2) >= L/3` this is
`C >= (lambda^4 L/72) (L/lcm^2)`, so the separation is a factor
`Omega(L)` above `L/lcm^2`; since `L/lcm^2 >= L g^2/H^4`, it is also
`C = Omega(L g^2/H^4)`. In particular the separation of this family
**cannot be as small as order `L/lcm^2`** for `L >= 400`.

*Proof.* The pair-frequency difference is the displayed exact value
(verifier Block I; it follows from the run structure of the two words).
Plug into Lemma 3.2 with `d = floor(L/2)` and `d^2 >= L^2/9`. Finally
`L/lcm^2 = ((2L-1)/L)^2 L g^2/H^4 >= L g^2/H^4`. `[]`

This supplies the "proof" half of the packet's "exact search plus a proof or
a counterexample family" for the two-block family only. The general
comparable-length question stays open: Lemma 3.2 needs a pair-frequency
difference at the `Omega(L/lcm)` scale, and nothing in the accepted notes
forces that for an arbitrary letter-matching pair.

**Verdict (item 2): two-block family DECIDED (not at the lcm scale);
general question OPEN.** For the two-block family the separation is at
least `Omega(L^2/lcm^2) = Omega(L g^2/H^4)`, so it is not `O(L/lcm^2)`;
the exact search is consistent with this. For a general letter-matching
pair with comparable reduced lengths the exact missing step is an
asymptotic lower bound `C = Omega(L/lcm^2)` (a statistic with
`Delta = Omega(1/L)` and `V = O(1)` would give it by Lemma 3.1, but the
window-variance obstruction above blocks the bigram sum on clustered
truths) or a counterexample family with `C = O(L/lcm^2)`.

## 4. A general matching upper bound for `W*` and an estimator

### 4.1 What is missing

`W*` is pinned within a constant only on the adjacent same-`gcd` mismatch
slice and on `F_L` at `h_T = 2L+1`. A general matching upper bound needs,
for every truth `S` and every rival class, a rival with
`C <= C L g^2/H^4`, or a direct estimator. The only general construction
is the run-insert family: for `S_h = A^{h-L-1} C G T A^{L-3} C` and
`T_{h,g} = A^{h+g-L-1} C G T A^{L-3} C` the window identity
`Sum_T = Sum_S + g` gives

```
q_T/q_S - 1 = g (1 - Rbar_S)/(h_T Rbar_S),
chi2(q_T||q_S) = g^2 E[(1-Rbar_S)^2]/(h_T^2 Rbar_S^2).
```

For the family truth `S_h`, `Var(Rbar_S) = O(L/h^2)` and
`Rbar_S >= 1/115`, which is the proved `C_1 L g^2/h^4`. For an arbitrary
clustered truth the variance proxy in the ledger is `Theta(L^2)` rather
than `O(L)` (Lemma 3.1; e.g. `S = A^{h/2} C^{h/2}`), so the same chain
gives only `g^2/H^4`-scale bounds: the insertion rival is a factor `L`
short of the target. A different rival, or a stability argument showing
that a near-minimal pair forces a sparse/structured truth, is needed. No
such argument exists in the accepted notes.

**Verdict (item 3): NOT PROVED.** The obstruction is the `Theta(L^2)`
window-count variance on clustered truths; the exact missing step is a
rival or statistic with `O(L)` variance at mean gap `Omega(g/H^2)`, or the
stability argument.

### 4.2 What replaces count matching

The exact `L = 12` survivor (repaired note, Block I) is a primitive
singleton-fibre word with exactly twice `F_L`'s letter and adjacency counts
and equal lag-`(L-1)`, lag-`(L-2)` pair frequencies. Hence no theorem of
the form "these statistics determine the word" can hold, and a list built
by matching a fixed finite statistic set has no proved `poly(L)` size
bound. What replaces it:

* the **full `L`-spectrum**: by the singleton-fibre definition, a truth in
  `C_506` is the unique rotation class with its own `L`-spectrum, so the
  exact spectrum determines the truth;
* or the **full likelihood**: a list of all classes with
  `C(q_S,q_T) <= tau`, whose size is a packing number, not a count-matching
  number.

Neither gives a proved size bound: the packing number of the `C`-ball at
`tau = Theta(W*)` is not bounded by `poly(L)` in the accepted notes, and
`W*` itself is not pinned in general.

## 5. The candidate list `H-List`

### 5.1 A conditional singleton construction

**Lemma 5.1 (exact spectrum gives a singleton; proved here).** Let
`S in C_506` have length `h` and `L`-spectrum `M_S` (the multiset of its
`h` length-`L` windows). If `M_S` is known exactly, then:
(a) `h = |M_S|` (total multiplicity); (b) every `T in C_506` with
`M_T = M_S` is a rotation of `S`; (c) the rotation class can be recovered
from `M_S` in `O(h)` word-RAM work by Hierholzer's Eulerian-circuit
algorithm on the de Bruijn graph whose edges are the windows of `M_S`.

*Proof.* (a) is the definition of the spectrum. (b) is the singleton
own-length `L`-spectrum fibre. (c) The windows are the edges of a balanced
directed multigraph with `h` edges; Hierholzer traverses each edge once in
`O(h)` with a dictionary keyed by the observed `(L-1)`-mers. `[]`

This is the construction that *would* give a list of size one. The
remaining problem is to obtain `M_S` from the reads.

### 5.2 What is missing: the scale `h`, noise correction, and `(P-sound)`

For `B = L` we have `h = L` and the spectrum is the `L` rotations of the
single read length, so the scale is known; assume `B > L`. With
`n >= C N*` and `N* >= c_B B^4 t/L` (`X5(2)`), each of the `h <= B` windows
of a truth is the underlying window of `n m_w/h >= n/h >= C c_B t B^3/L`
reads in expectation (each read is one window and `m_w >= 1`), and a
position is covered `nL/h >= C c_B B^3 t` times. So the
support and the relative multiplicities have abundant signal. The exact
missing steps are:

1. **The scale.** The observed multiplicity vector is `(n/h) m`, not
   `m`; `h` is not observed. Recovering integer `m` and `h` needs a
   scale-free estimator and a proof that the primitive scale is selected.
   A scaled spectrum `c m` corresponds to the imprimitive `S^c`, but
   other Eulerian circuits at scale `c` are not excluded by the singleton
   fibre at the true scale.
2. **Noise correction.** Reads are not exact windows; each read must be
   corrected to its true window and charged in a union bound over the `h`
   candidates. The per-read error is exponentially small in `L` at
   `eps = 1/20`, but the constants are not worked out here.
3. **`(P-sound)`, hence Definition P.** Even with a singleton list, the
   branch is only `(P-complete)`. `(P-sound)` needs a `VERIFY_u`-accepted
   certificate proving the output is a rotation of the truth. On the
   `F_L` slice the structural tag `0` accepts `(g, spectrum(g))` but
   carries no `(P-sound)` proof, and tags `1`-`5` belong to the block
   branches whose home classes do not contain `F_L`
   ([shared-verify-composition-506.md](shared-verify-composition-506.md)
   Sec. 3.1). The shared `VERIFY_u` is not sound by itself
   ([composition3-promise-506.md](composition3-promise-506.md)
   Definition V).

**Verdict (item 4): NOT CONSTRUCTED.** The branch is not Definition P:
`(P-complete)` would follow from a singleton list containing the truth,
but the spectrum recovery (steps 1-2) and `(P-sound)` with a `VERIFY_u`
certificate (step 3) are unproved. This is an obstruction, not an
impossibility proof.

## 6. The finite verifier

[verify_506_r2_open_wlist.py](verify_506_r2_open_wlist.py) runs 165 checks
in under a minute:

* **A** channel constants: row sums, `K = lambda I + (1-lambda)J/4`,
  `E_{q0} r^a = 1`, `E_{q0} (r^a)^2 = 46327/855 <= 55` for `a != A`.
* **B** the exact read law: normalization `sum_y q0(y) S_W(y) = h_W` and
  invariance under rotation of `W`.
* **C** R1: the ratio `2lambda^4 (max/min)^2` for reduced lengths,
  `(1000,1001)` below `1.02 * 2lambda^4`, `(1,1000)` above `10^6`, the
  two-block ratio below `8lambda^4`, and coprimality of `(L,2L-1)`.
* **D** R2: a rotation pair has identical read laws, the equal-length lcm
  and letter-matching bounds cover `c_W`, and read laws are positive.
* **E** R3: at `L = 12,400`, full `l1 = 8/lcm`, `A` part `4/lcm`,
  `C+G+T` part `4/lcm`.
* **F** R4: the displayed lower bound is positive while a rotation pair
  has `C = 0`, and `t/(t+ln L) >= 3/(3+ln L)` for `t >= 3`.
* **G** the exhaustive two-block search at `L = 2..6` and the
  equal-frequency family at `L = 2..5` (all `4^L` reads, exact rational
  window sums, 60-digit Chernoff exponent); the recorded values and the
  monotonicity of the two-block ratio are recomputed.
* **H** the two-block window variance `Var_X(N_A(X)) >= L^2/24` and the
  `AA`-pair variance `>= L^2/24` at `L = 4..64`.
* **I** the lag-pair projection: the exact identity
  `Pr_{q_W}(y_0=a,y_d=a) = 1/3600 + 2lambda freq_a(W)/60 + lambda^2 p_d(a,a)`
  on a small instance, the two-block difference `p_d(A,A) = d/lcm` for
  several `L,d`, and `lambda^4 L/72 >= 1` at `L = 400`.

Block G is exhaustive but numeric (the exponent is a transcendental
function of exact rationals); it is evidence for the finite instances, not
a proof of any asymptotic statement. Blocks A-F, H and I are exact.

## 7. What is proved, imported, finite, open

**Proved here:** R1 (the ratio formula and the comparable-length
conclusion), Proposition 6.1' (rotation-quotiented conditional reduction),
R3 (the `8/lcm` letter decomposition), R4 (the non-rotation quantifier),
Lemma 3.1 (bigram statistic), Lemma 3.2 (lag-pair projection), Corollary
3.3 (the two-block family is not at the lcm scale), and Lemma 5.1 (exact
spectrum gives a singleton).

**Imported (audited):** the lcm theorem and equal-length Corollary 3.2;
the Bernstein/Chernoff lemmas; the `F_L` slice bounds; the family upper
bound; the cross-length quantisation; Definition P/V, `X5(2)`-`X5(3)`; the
shared `VERIFY_u`.

**Finite computations (evidence only):** the 165 checks of the verifier,
including the exhaustive two-block and equal-frequency Chernoff exponents
at `L <= 6`/`5` and the `L = 7` two-block value quoted in Sec. 3.

**Open:** deciding the lcm-scale question; a general matching upper bound
for `W*`; the `O(nL)` list and its `poly(L)` size; `(P-sound)` and
`(P-complete)` on `R2_open'`; full `X8'` and milestone 2.

**Failed approaches (recorded, not evidence).** (i) The bigram statistic
for the L-scale separation: mean gap `Omega(1/L)` is available by
quantisation, but the window-count variance is `Theta(L^2)` on clustered
truths, so Lemma 3.1 gives only the lcm scale. (ii) The insertion rival
for a general truth: with variance proxy `Theta(L^2)` its `chi2` is of
order `g^2 L^2/H^4` on clustered truths, a factor `L` above the target. (iii) Count matching for the list:
refuted at `L = 12`. (iv) The two-block family as an lcm-scale witness:
the exact ratio to `L/lcm^2` grows with `L`.

## Ledger

* **Question.** At exactly `epsilon = 1/20`, on `X8'` (`R2_open'`,
  `L >= 400`): (1) perform the re-audit's small repairs; (2) decide
  whether a letter-matching pair with comparable reduced lengths can have
  separation of order `L/lcm^2` or smaller (two-block `a=L`, `b=2L-1`
  first); (3) a general matching upper bound for `W*` / an estimator
  reaching `C N*` on all of `X8'`; (4) an `H-List` of `poly(L)` candidates
  in `O(nL)` containing the truth w.p. `1-delta/4` at `n >= C N*`, with
  `(P-sound)`/`(P-complete)` and a `VERIFY_u` certificate.
* **Result.** (1) **Repaired**: comparable reduced lengths (ratio
  `2lambda^4 (max/min)^2`), rotation-quotiented Proposition 6.1',
  full `l1 = 8/lcm`, non-rotation Remark 4.1. (2) **Two-block decided, general open**:
  Corollary 3.3 proves `C = Omega(L^2/lcm^2)` for the two-block family, so
  it is not at the lcm scale; the exact search at `L = 2..7` agrees; the
  equal-frequency family is at a constant `~3.4 L/lcm^2`; for a general
  pair the bigram statistic is blocked by `Theta(L^2)` variance. (3) **Not proved**: the insertion rival is a factor `L` short
  on clustered truths; count matching is replaced by the full spectrum or
  likelihood but neither has a size bound. (4) **Not constructed**: the
  exact spectrum would give a singleton list (Lemma 5.1); the scale `h`,
  noise correction and `(P-sound)` certificate are missing. `X8'` and
  milestone 2 remain **open**.
* **Epistemic class.** Proved analytic statements (R1-R4, Prop. 6.1',
  Lemmas 3.1, 3.2, Corollary 3.3 and Lemma 5.1) conditional on audited
  imports; exact finite computations (Blocks A-F, H and I); exhaustive
  numeric Chernoff evaluations
  (Block G, clearly labelled); explicit open statements. No Lean, no
  impossibility proof, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; `C_506`,
  `R2`, `R2_open'` as quoted; Definition P/V and the shared `VERIFY_u`;
  the audited lcm, Bernstein/Chernoff, `F_L` and quantisation lemmas;
  `X5(2)` with `c_B = 1/52500` and `X5(3)`.
* **Evidence.** Secs. 2-5;
  [verify_506_r2_open_wlist.py](verify_506_r2_open_wlist.py) (165 checks);
  the repaired `W*` note at `a17d8102` and its re-audit at `a80efda`.
* **Failed approaches.** As listed in Sec. 7.
* **Recommended next packet.** (i) Decide the lcm-scale question on the
  equal-frequency family: prove `C = Theta(L/lcm^2)` (a matching lower
  bound needs a statistic with `O(L)` variance; an upper bound could come
  from an exact `chi2`/KL computation). (ii) Seek a stability argument
  turning a near-minimal pair into a sparse/structured truth, to close
  the `W*` gap. (iii) Work out the scale-free spectrum estimator and the
  `(P-sound)` certificate for the singleton list.
* **Branch and commit.** `research/506-s49-r2wlist-20261212`, based on
  `origin/optimal-noisy` at `55a9e051`; the verifier and this note are
  committed on the branch (signed), not merged.

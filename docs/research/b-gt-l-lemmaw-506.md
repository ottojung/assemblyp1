# Lemma W's span-`L` piece at `B > L`: the deconvolved width-`L` second moment is pinned (exponential), the pair is separated by noisy order-2/order-3 span-`L` marginals, and fixed-order/coordinatewise checks are obstructed in general (#506, milestone 2)

Status: **research note, new partial result plus exact restricted-model
obstructions; not independently audited.** Session 50, 2026-12-15, branch
`research/506-s50-bgtlw-20261215`, based on `origin/optimal-noisy` at
`6e26fab9` (which includes the merged `B > L` map, width-9 attack, audit and
re-audit at `cfed26a9`). It attacks Lemma W of
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0/§8: the span-`L` decision that
Theorem C there reduces to. It does **not** close Lemma W, does not close O7,
proves no general lower bound, and claims no milestone completion. Exactly
`epsilon = 1/20` symmetric substitution; no other noise rate; no Lean.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length
`L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`).

Companion finite verifier:
[`verify_506_b_gt_l_lemmaw.py`](verify_506_b_gt_l_lemmaw.py) (standard
library and `fractions.Fraction` only; 19,870 exact checks; no randomness;
no floating point in any decision). Every mean and variance below is derived
by enumeration under the literal read law
`q_W(y) = (1/|W|) sum_r prod_i K(W_{r+i}, y_i)`, `K(a,a) = 19/20`,
`K(a,b) = 1/60` (`a != b`), or by the start-conditioned factorisation of that
law (Lemma F in §2), cross-checked against literal enumeration over all
`4^L` reads at `L = 3,4,5` (verifier block B).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **verified finite** (exact bounded computation;
listed instances only), **open**, **conjecture**.

## 0. Result

Notation as in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0:
`M = K^{-1}` (diagonal `59/56`, off-diagonal `-1/56`), `t = log2(1/delta)`,
`u >= 3` with `delta <= 2^{-u}`, `C_506`, `N*`, Definition P/V imported from
composition3. The residual pair is, for `L >= 10`,

```
S_L = A^(L+5) C            (h = L+6)
g_L = A^(L+12) C A^(L-2) C (m = 2L+12 = 2h)
```

both primitive and in `C_506(L)` (**imported audited**,
[psound-wide-506.md](psound-wide-506.md) Proposition 4.1), with
`D_k(g_L) = 2 D_k(S_L)` for every `1 <= k <= L-1` (reproved in §2/§5 of this
note), so span `L` is the first separating span; `h_min(g_L) = L+6` at width
`9` (at width `L`, `h_min(g_L) = m = 2L+12`), and
`lcm(h,m) = m = 2L+12`. The packet asks: pin `E[T^2]` for the deconvolved
width-`L` statistic there, decide the variance asymptotics, and decide
whether any worst-case `O(nL)` length-blind span-`L` statistic (triple
aggregates, likelihood ratio) separates the pair *and* every agreeing pair.
The answers are mixed, and the split is the content of this note.

**Theorem P1 (exact pinning; proved here).** *For a width-`L` word `w` let
`T_w(Y) = prod_i M(w_i, Y_i)` on one read. Then `E[T_w] = D_w(S)/h` and*

```
E[T_w^2] = (1/h) sum_{r in Z_h} V^{match(r,w)} U0^{L-match(r,w)},
V = 3307/3136,  U0 = 59/3136,
```

*where `match(r,w)` is the number of positions at which the clean window at
`r` agrees with `w` (Lemma F, §2; the per-position factor is `V` on a match
and `U0` off it, by symmetry of `K`). For the pair above the width-`L`
spectra differ at exactly four coordinates, each by exactly `1/m = 1/lcm`:*

```
w = A^L:          D: 6 vs 13
w = C A^(L-1):    D: 1 vs 1      (normalised 1/h vs 1/m)
w = A^(L-1) C:    D: 1 vs 1
w = C A^(L-2) C:  D: 0 vs 1
```

*and the match-count distributions give the closed forms of §2; in
particular*

```
E_S[T_{A^L}^2] = [6 V^L + L U0 V^(L-1)]/(L+6),
Var_S(T_{A^L}) ~ (U0/V) V^L,
```

*and likewise `Var_S(T_w) ~ c_w V^L` with `c_w = (U0/V)^2` (end words) and
`c_w = (U0/V)^3` (both-`C` word), under either truth. Hence every separating
deconvolved width-`L` coordinate has per-read variance `Theta(V^L)`,
`V = 3307/3136 = 1.0545...`, while its gap is `1/m = Theta(1/L)`: at any
`n = O_C(L^5)` the ratio `Var(T_w)/(n * gap^2)` grows exponentially in `L`.
This pins the quantity left unpinned in width9 §5 (whose lower bound
`6 V^L/h` omitted the `L U0 V^(L-1)/h` term, larger by a factor `Theta(L)`);
the width9 `2`-sigma threshold (`V^L <= n h/(24 m^2)` holds iff `L <= 695`)
improves to `L <= 670` with the exact variance, i.e. the first failing `L`
moves from `696` to `671` (§2, verifier block G).*

**Theorem P2 (the pair IS separated at `C N*` by noisy span-`L` order-2
(and order-3) marginals; proved here).** *At the absolute positions
`(0, L-1)` of each read (span `L`, order 2), cell `(C,C)`:*

```
q_S = (L+118)/(3600(L+6)) -> 1/3600,
q_g = (L+1686)/(3600(L+6)),
q_g - q_S = 98/(225(L+6)) = Theta(1/L),
Var_S(indicator) = q_S(1-q_S) -> 3599/12960000 = Theta(1).
```

*At the triple `(0,1,L-1)`, cell `(C,A,C)` (span `L`, order 3):*

```
q_S = (57L+6670)/(216000(L+6)),  q_g - q_S = 931/(2250(L+6)) = Theta(1/L),
Var_S(indicator) -> (19/72000)(1-19/72000) = Theta(1).
```

*In both cases the per-read signal-to-noise ratio `gap^2/Var` is
`Theta(L^{-2})`, so `n = Theta(L^2 u)` reads suffice (Bernstein), whereas
`C N* >= C c_B B^4 u/L = Theta(C L^3 u)` at `B = 2L+12`: the simple-vs-simple
midpoint tests for both cells separate the pair in both directions at
`n >= 2^20 N*(B,L,2^-u)` (explicit Bernstein constants, §3, verifier block
E; the pair cell alone needs only the same order of constant). The
length-blind studentised certificates `Psi_lag` (`K = {L-1}`) and `Psi_tri`
(`T = {(0,1,L-1)}`), complete for every truth with `h <= U` and `O(nL)`, are
the audited forms of this separation: rejection of `g_L` under `S_L` at
`2^43 N*` (pair) resp. `2^15 N*` (triple), completeness at `2^60 N*`
(**imported audited**, [psound-lag-506.md](psound-lag-506.md) Theorem
TopLag, [psound-triple-506.md](psound-triple-506.md) Theorem TriLag; the
`q`, gap and variance inputs are re-derived here in §3). The
likelihood-ratio test between the two simple hypotheses separates at the
same scale by Neyman–Pearson dominance over the pair test (equivalently
per-read `KL >= kl(Bernoulli) >= 2 gap^2 = Theta(L^{-2})` by Pinsker and
data processing); see §4 for why this does not give an `O(nL)` certificate.*

**Theorem P3 (exact restricted-model obstruction in general; proved here
modulo the named audited imports).** *No check in any of the following
families can be Lemma W (complete for every truth and sound against every
wrong candidate at `C N*`):*

1. *Span `<= L-1` statistics (any fixed family of subsets of span
   `<= L-1`, candidate entering only through its predicted marginals and
   the length header): identical law on the pair at every `n` (headers
   passing).*
2. *Order `<= 2` marginal checks (all coordinate pairs, any aggregation
   through the empirical pair marginals and candidate predicted pair
   marginals): blind on the both-in-`C_506` pair `AACACC` vs `AACCAC` at
   `L = 4,5` (verified finite here, including class membership).*
3. *Order `<= 3` marginal checks (incl. every aggregate of triple
   marginals): blind on the both-in-`C_506` pair `AAACAACCCACC` vs
   `AAACCACCCAAC` at `L = 6,7` (marginals and membership verified finite
   here; first difference at order 4).*
4. *Studentised deconvolved/noisy width-`L` coordinatewise checks
   (`Psi_W`/`Psi_N` forms): for every fixed `C` there are `L`, `B`, and
   `n >= C N*` with acceptance of `g_L` under `S_L` of probability
   `>= 7/8` (**imported audited**,
   [psound-wide-506.md](psound-wide-506.md) Theorem Obstruction; Theorem P1
   supplies the exact per-coordinate variance behind it).*

*Consequently Lemma W remains **OPEN**, and with it O7: what is proved is
that the span-`L` piece separates this pair (Theorem P2) but that every
named restricted family fails on some in-class pair (Theorem P3). An exact
likelihood-ratio statistic against a best cross-length competitor separates
statistically (it is the ML test, and `N* <= 4B^4(B+u)` is the audited
polynomial upper bound) but no worst-case `O(nL)` implementation is proved:
the naive exact cost is `O(nmL)` for candidate length `m`, and the
convolution form is `O(n(m+L) log(m+L))`, neither `O(nL)` when `m >> L`.
Section 6 states precisely what a successful packet must supply.*

## 1. Imports (each at its audited scope)

* (Fam) Both-in-class pair for every `L >= 10`:
  [psound-wide-506.md](psound-wide-506.md) Proposition 4.1, audited PASS in
  [psound-wide-audit-506.md](psound-wide-audit-506.md).
* (X5-2) `N*(B,L,2^-u) >= B^4 u/(52500 L)` for `B > L`
  ([composition3-promise-506.md](composition3-promise-506.md) §X5 item 2,
  audited; `c_B = 1/52500`).
* (Upoly) `N*(B,L,2^-u) <= 4 B^4 (B+u)` for all `B >= L >= 2`, `u >= 3`
  ([psound-wide-506.md](psound-wide-506.md) §4.1 Lemma Upoly, audited).
* (Z1/W1) Bernstein mean/empirical-variance bounds for bounded iid
  variables, and the width-`L` form Lemma W1
  ([psound-nonspread-506.md](psound-nonspread-506.md) §2.3;
  [psound-wide-506.md](psound-wide-506.md) §2.2, audited).
* (U-disp) At `n >= C_0 N*` with the dispatch constant and `U >= L`,
  `B <= U` ([composition3-promise-506.md](composition3-promise-506.md)
  §X1', audited).
* (Lag/Tri) Completeness (Theorems Lag-a/Tri-a) and the constants
  `2^43`/`2^15`/`2^60` of the studentised pair/triple checks
  ([psound-lag-506.md](psound-lag-506.md) §2/§4;
  [psound-triple-506.md](psound-triple-506.md) §2/§3, audited).
* (ThmR) Distinct-length class words have distinct read laws, modulo
  `(LA-L)` ([psound-noncentral-506.md](psound-noncentral-506.md) §3,
  audited). Used only for the statistical (non-runtime) LLR remark.

The repaired statements of the re-audit are used throughout:
[b-gt-l-reaudit-506.md](b-gt-l-reaudit-506.md) (`h` is determined by the full
read law on `C_506` by Theorem R(3) modulo `(LA-L)`, but not by the width-`k`
spectrum; Lemma A's variance is an upper bound; Theorem C's range
`L <= 1.6 x 10^6`, `u <= 64`, union bound `(2k+u+1) ln 2`).

## 2. Exact pinning of `E[T_w^2]` for the pair (Theorem P1)

### 2.1 The factor lemma

**Lemma F (proved here).** *For clean letters `s, t` and one coordinate,*

```
sum_a M(t,a) K(s,a) = 1[s=t],     sum_a M(t,a)^2 K(s,a) = V if s=t, U0 if s!=t,
V = 3307/3136,  U0 = 59/3136.
```

*Proof.* Direct rational arithmetic (verifier block A, all 16 pairs):
`M(t,a)` is `59/56` for `a=t` and `-1/56` otherwise; `K(s,a)` is `19/20` for
`a=s` and `1/60` otherwise. For `s=t`: `(59/56)^2 (19/20) + 3 (1/56)^2 (1/60)
= 3307/3136`. For `s!=t`: `(59/56)^2 (1/60) + (1/56)^2 (19/20) + 2 (1/56)^2
(1/60) = 59/3136`. The first identity is `M K = I`. `[]`

Condition on the latent start `r` of one read. The coordinates are
independent, so with `T_w = prod_i M(w_i, Y_i)` (one width-`L` window per
read: the read itself),

```
E[T_w | r] = prod_i 1[S_{r+i} = w_i],
E[T_w^2 | r] = prod_i ( V if S_{r+i}=w_i else U0 ).
```

Averaging over the uniform start gives `E[T_w] = D_w(S)/h` and the
`E[T_w^2]` formula of Theorem P1. Block B cross-checks both identities by
literal summation over all `4^L` reads at `L = 3,4,5` for both truths and
all four separating words plus a middle single-`C` word.

### 2.2 Classification of the pair's width-`L` windows

Every clean window of `S_L` or `g_L` has at most two `C`s. Counting windows
by the positions of their `C`s (verifier block C):

* `S_L` (one `C`, `A`-run `L+5`): `6` all-`A` windows; for each
  `j = 0..L-1` exactly one window with a single `C` at position `j`; no
  other windows.
* `g_L` (two `C`s at cyclic step distance `L-1` through the short run and
  `L+13` through the long run): `13` all-`A` windows; exactly one window
  containing both `C`s (the start at the first `C` through the short run:
  `C` at positions `0` and `L-1`); single-`C` windows: for the first `C`,
  positions `j = 1..L-1`; for the second `C`, positions `j = 0..L-2`
  (position `0` for the first and `L-1` for the second would be the
  both-`C` window). Hence single-`C` counts per position are `1` at
  `j = 0, L-1` and `2` for `1 <= j <= L-2`; total `2L-2`. Check:
  `13 + (2L-2) + 1 = 2L+12 = m`.

Therefore `D_L` differs exactly at the four words of §0, with normalised
gaps `|6/h - 13/m| = |1/h - 1/m| = |0 - 1/m| = 1/m` (using `m = 2h`), and
agrees (normalised) everywhere else: middle single-`C` words have
`2/m = 1/h` in `g_L` and `1/h` in `S_L`. The same classification at width
`k <= L-1` gives Lemma Blind (`D_k(g_L) = 2 D_k(S_L)`: all-`A` counts
`L+6-k` vs `(L+13-k) + (L-1-k)`, single-`C` counts `1` vs `2` per pattern,
both-`C` impossible since the two `C`s are `L-1` apart), reproved here and
checked at `L = 4..30`, all `k <= L-1` (block C). Membership of both words
in `C_506(L)` is (Fam), imported.

### 2.3 Match counts, closed forms, asymptotics

Counting, for each separating `w`, the windows of each truth by their match
count with `w` (same classification; verifier block C, `L = 4..30`):

```
under S_L (h = L+6):
  A^L:          match L: 6,        L-1: L
  C A^(L-1) (= A^(L-1) C):
                match L: 1,        L-1: 6,       L-2: L-1
  C A^(L-2) C:  match L-1: 2,      L-2: 6,       L-3: L-2
under g_L (m = 2L+12):
  A^L:          match L: 13,       L-1: 2L-2,    L-2: 1
  end words:    match L: 1,        L-1: 14,      L-2: 2L-3
  C A^(L-2) C:  match L: 1,        L-1: 2,       L-2: 13,  L-3: 2L-4
```

For example, for `w = C A^(L-2) C` under `S_L`: the two windows with the
single `C` at an end match in `L-1` positions; the `6` all-`A` windows
match in the `L-2` middle positions; a window with its `C` in the middle
mismatches at both ends and at the `C`, matching `L-3`. The end-word count
`14` under `g_L` is the `13` all-`A` windows plus the both-`C` window.

Hence, with `p_w = D_w/h`, `Var(T_w) = E[T_w^2] - p_w^2`:

```
E_S[T_{A^L}^2]   = [6V^L + L U0 V^(L-1)]/h
E_S[T_end^2]     = [V^L + 6 U0 V^(L-1) + (L-1) U0^2 V^(L-2)]/h
E_S[T_both^2]    = [2 U0 V^(L-1) + 6 U0^2 V^(L-2) + (L-2) U0^3 V^(L-3)]/h
E_g[T_{A^L}^2]   = [13V^L + (2L-2) U0 V^(L-1) + U0^2 V^(L-2)]/m
E_g[T_end^2]     = [V^L + 14 U0 V^(L-1) + (2L-3) U0^2 V^(L-2)]/m
E_g[T_both^2]    = [V^L + 2 U0 V^(L-1) + 13 U0^2 V^(L-2) + (2L-4) U0^3 V^(L-3)]/m
```

Dividing by `V^L` and letting `L -> infinity` (each bracket is a finite sum
of terms `poly(L) (U0/V)^j / h or /m`): under either truth

```
Var(T_{A^L}) ~ (U0/V) V^L,   Var(T_end) ~ (U0/V)^2 V^L,
Var(T_both)  ~ (U0/V)^3 V^L,
```

the `p_w^2 = O(L^{-2})` terms being negligible against `Theta(V^L)`. So
`log Var(T_w)/L -> log V` for every separating coordinate: **the variance
asymptotics are exponential with base `V = 3307/3136`**, strictly below the
crude Lemma-A upper-bound base `alpha^2 = (59/56)^2` (width9 §5) but still
exponential. For the `2`-sigma criterion of width9 §5 at its constants
(`C = 2 x 10^15`, `t = 3`, `c_B = 1/52500`, `B = m`): the necessary condition
`Var_S(T_{A^L}) <= n_0 gap^2/4` with `n_0 = C c_B B^4 t/L` holds iff
`L <= 670` (exactly checked for `L <= 800`; for `L >= 800` it follows from
`Var >= (1/2) L U0 V^{L-1}/h` and monotonicity of the ratio), so the first
failing `L` is `671`, versus `696` for width9's simplified condition
`V^L <= n h/(24 m^2)` (which holds iff `L <= 695`). The rigorous form of the obstruction for
the studentised checks `Psi_W`/`Psi_N` is the audited Theorem Obstruction
(import (Z1/W1) + (Upoly)), item 4 of Theorem P3; the pinning shows the
variance term itself, not only the range padding `b_L`, is exponential at
every separating coordinate.

The noisy exact-match coordinate `A^L` is pinned as well (block F):
`q_S(A^L) = [6a + L b]/h`, `q_g(A^L) = [13a + (2L-2)b + c]/m` with
`a = (19/20)^L`, `b = (19/20)^(L-1)/60`, `c = (19/20)^(L-2)/3600`; the gap is
`(a - 2b + c)/(2h) = Theta((19/20)^L/L)` and `gap^2/q_S =
Theta((19/20)^L/L^2)` decays exponentially: the noisy width-`L` coordinate
has exponentially small per-read SNR, matching item 4 for `Psi_N`.

## 3. The pair separated by noisy order-2 / order-3 span-`L` marginals (Theorem P2)

### 3.1 Exact cells

Clean pair table at lag `L-1` (positions `0, L-1`), by the §2.2
classification: `S_L`: `(A,A) = L+4`, `(C,A) = (A,C) = 1`, `(C,C) = 0`;
`g_L`: `(A,A) = 2L+9`, `(C,C) = (C,A) = (A,C) = 1`. Applying `K` to both
coordinates,

```
q_W(CC) = sum_{c,d} P_W(c,d) K(c,C) K(d,C)
```

gives the displayed `q_S, q_g` (block D, `L = 10..120`, by direct
enumeration of the clean tables through the channel; block B by literal
summation over all reads at `L = 3,4,5`). Clean triple table at
`J = (0,1,L-1)`: `S_L`: `(A,A,A) = L+3`, `(C,A,A) = (A,C,A) = (A,A,C) = 1`;
`g_L`: `(A,A,A) = 2L+7`, `(C,A,A) = 1`, `(A,C,A) = 2`, `(A,A,C) = 1`,
`(C,A,C) = 1` (the both-`C` window). The channel factors to cell `(C,A,C)`
are `19/72000` (from `(A,A,A)`), `361/24000` (from `(C,A,A)` and
`(A,A,C)`), `1/216000` (from `(A,C,A)`), `6859/8000` (from `(C,A,C)`);
substitution gives the displayed triple values (block D). The per-read
variables are single indicators (one absolute position-set per read), hence
Bernoulli with variance `q(1-q)`: `Theta(1)`, *not* deconvolved — no
`V^L` factor enters because only 2 (resp. 3) coordinates are involved,
while the *span* is `L`. This is the mechanism width9 §5 lacked: span `L`
does not force order `L`.

Bounds used below (monotone in `L`, checked in block D): pair
`q_S <= 1/450`, `q_g <= 53/1800`; triple `q_S <= 181/86400`,
`q_g <= 12077/432000` for `L >= 10`.

### 3.2 Explicit midpoint separation and the audited studentised forms

For a Bernoulli per-read variable with mean `q` and variance `q(1-q)`,
Bernstein gives, at deviation `gap/2`, error `<= 2^{-u}` once
`(7/10) u (2q(1-q) + gap/3)/(gap/2)^2 <= n` (one-sided Bernstein at the
midpoint threshold, using `ln 2 < 7/10`, block A).
Both cells, in both directions (truth `S_L` and truth `g_L`), satisfy this
with `n >= 2^20 N*(B,L,2^-u)`, `B = 2L+12`, `L >= 10`, `u >= 3`, via (X5-2):
the required `n` is `O(L^2 u)` (exact rational check for `L = 10..2000`,
block E). For all `L` the same bound is analytic: the required `n/u` is
`(28/5)(sigma^2/gap^2) + (14/15)(1/gap)` with `sigma^2/gap^2 <= 0.156 (L+6)^2`
(pair, truth `g_L`, the worst of the four: `q_g <= 53/1800`) resp.
`<= 0.164 (L+6)^2` (triple), and `1/gap = O(L+6)`, totalling
`<= 1.06 (L+6)^2` per unit `u`, while `2^20 B^4/(52500 L) >= 319 L^3`. This is a simple-vs-simple statement (the midpoint
uses both `q_S` and `q_g`): it proves the two *laws* are separable at that
scale by an `O(n)`-per-cell statistic, and it is the input to the
Neyman–Pearson remark in §4. The certificate forms that are length-blind
and complete for *every* truth are the studentised `Psi_lag`/`Psi_tri` of
the audited notes (imports (Lag/Tri)): both are `O(nL)` (one absolute
position-set per read, candidate predicted marginal in `O(m)` after the
`m <= U` header), complete for every truth with `h <= U`
(Theorems Lag-a/Tri-a), and reject `g_L` under `S_L` at `2^43 N*` resp.
`2^15 N*` by exactly the cells above. Theorem P2 is the conjunction: the
cells/gaps/variances are re-derived here; the studentised completeness and
header machinery is imported audited, not reproved.

Remark (what Theorem P2 does not give). It gives no uniform `(P-sound)`:
§5/§6 exhibit pairs invisible to all pair (resp. triple) marginals. And
the midpoint constant `2^20` is not a certificate constant: a
candidate-only radius must also serve completeness for every truth, which
is exactly what studentisation buys at `2^60`.

## 4. Likelihood ratio: statistical yes, `O(nL)` not proved

For the pair, flatten the read law to the pair-cell Bernoulli event
`E = {Y_0 = Y_{L-1} = C}`. By data processing and Pinsker,
per-read `KL(q_{S_L} || q_{g_L}) >= kl(q_S || q_g) >= 2 gap^2
= Theta(L^{-2})` (block D checks the Bernoulli sandwich inputs; the upper
side `kl <= gap^2/(q_g(1-q_g))` via `kl <= log(1+chi^2) <= chi^2` gives
`kl = Theta(L^{-2})`, not needed for separation). Hence at
`n >= C N* = Theta(C L^3 u)` the total KL is `Theta(C L u) -> infinity`,
and by Neyman–Pearson the LLR test between the simple hypotheses has both
errors `<= 2^{-u}` at the scale of §3.2 (it is most powerful at its level,
and the pair test already achieves it). In general, LLR against the best
competitor is ML decoding, which is statistically sound at the `N*` scale
by (Upoly) and admissibility of class pairs (ThmR). But the exact LLR for
candidate `g` (length `m`) on one read is
`q_g(y) = (1/m) sum_r prod_i K(g_{r+i}, y_i)`, a sum over `m` starts of
`L`-products: `O(mL)` per read naive, `O(nmL)` total; via match-count
convolution (the product is `(1/60)^L 57^{match}`) it is
`O((m+L) log(m+L))` per read by FFT, still not `O(nL)` total when
`m >> L` (at the promise `m` can be as large as `U ~ (nL)^{1/4} >> L`).
No worst-case `O(nL)` word-RAM algorithm for the exact LLR (or for ML over
all competitors) is proved here or known to this note; this is a runtime
gap, **not** an impossibility claim. The LLR therefore does not supply
Lemma W's `O(nL)` certificate.

## 5. Restricted-model obstruction (Theorem P3)

Call a check an *order-`r` marginal check* if its acceptance event depends
on the reads only through the empirical marginals at a fixed finite family
of coordinate sets of size `<= r` (fixed independently of the candidate),
and on the candidate only through the header `L <= m <= U` and its
predicted noisy marginals at those sets. Call it a *span-`<L` check* if
every set in the family has span `<= L-1`. (These are the `Psi_lag`/
`Psi_tri`/`Psi_k` shapes; candidate-adaptive choice of a *single* set is
discussed at the end of §5.2.)

### 5.1 Span `< L`

By §2.2 (Lemma Blind), `D_k(g_L) = 2 D_k(S_L)` for `k <= L-1`, i.e. the
normalised clean marginals of the two read laws agree on every set of span
`<= L-1`, hence so do the noisy marginals (`K` invertible coordinatewise).
For a span-`<L` check with both headers passing (`h <= U`, `m <= U`, which
holds at the promise for the dispatch constants, (U-disp)), the predicted
marginals of `S_L` and `g_L` coincide, so under truth `S_L` the acceptance
events for the two candidates are the *same event* on every read tuple;
its probability is `>= 1 - 2^-u` by completeness for the truth itself. So
no span-`<L` check is sound against `g_L`, at any `n`. The minimal
separating span is exactly `L`, attained already at order 2 (pair
`(0,L-1)`) — "order" in the span sense, not subset size.

### 5.2 Order 2 and order 3

The same acceptance-event argument applies whenever all normalised
order-`<=r` marginals of the two words agree. Verified finite here
(block H; class membership by exhaustive fibre search — `D_L` forces the
Parikh vector, and every word with that vector was enumerated):

* `r = 2`: `S = AACACC`, `g = AACCAC`, `L = 4` and `L = 5`: both primitive,
  both in `C_506(L)` (fibre = rotations), `g` a rotation of `reverse(S)`,
  all order-`<=2` marginals equal, some order-3 marginal different.
  Cross-length variants (`g = AACAACCACACC` at `L = 4`,
  `g = AACACCAACCAC` at `L = 5`, primitive) have the same property
  (candidate need not be in class for Lemma W).
* `r = 3`: `S = AAACAACCCACC`, `g = AAACCACCCAAC` (both length 12),
  `L = 6` and `L = 7`: both primitive, both in `C_506(L)` (block H fibre
  search over the `924` words with Parikh vector `(6,6,0,0)`), all
  order-`<=3` marginals equal, and at `J = (0,1,2,4)` the `(C,C,A,C)` cell
  is `1/12` vs `1/6`.

For each pair, every order-`<=r` check (both headers pass at the promise:
`m = h <= U` resp. `12 <= U`) accepts the wrong candidate with exactly the
probability with which it accepts the truth, `>= 1 - 2^-u`, at every `n`.
In particular every aggregate of triple marginals (any function of the
empirical triple frequencies and predicted triple marginals) fails on the
`r = 3` pair, although triples separate the two-run pair (§3). The same
argument covers a check that adaptively selects a *single* subset
`J(g)` (size `<= r`) from the candidate and decides from the empirical
`J(g)`-marginal alone: under truth `S` with candidate `g` that empirical
law equals its law under truth `g` (single-set marginals agree), so
acceptance equals the completeness probability for `g` as truth. It does
not cover checks that mix full-candidate features with multi-set empirical
joint laws; those are outside the restricted model, and §6 is about them.

### 5.3 Width-`L` coordinatewise studentised checks

Imported audited (item 4 of Theorem P3): `Psi_W` and `Psi_N` of
[psound-wide-506.md](psound-wide-506.md) §2/§4.3 accept `g_L` under `S_L`
with probability `>= 7/8` at some `n >= C N*` for every fixed `C`. Theorem
P1 adds the exact reason at the level of §2: every separating coordinate
has `Var = Theta(V^L)` (deconvolved) resp. exponentially small SNR (noisy
exact match), so no coordinatewise studentisation based on those
coordinates restores a polynomial threshold. This item is not a benchmark
lower bound: §3 is a statistic outside this family.

## 6. What remains, and what a successful packet must supply

Lemma W is **not** proved and **not** refuted. The proved frontier is:

* span `< L`: blind on the pair (§5.1);
* order `<= 2`, resp. `<= 3`: blind on explicit both-in-class pairs (§5.2);
* deconvolved/noisy width-`L` coordinates: exponential variance/SNR loss
  (§2, item 4);
* LLR/ML: statistically sufficient, no `O(nL)` implementation (§4).

A proof of Lemma W therefore needs a length-blind worst-case `O(nL)`
predicate outside these families. Concretely, at least one of:

1. an adaptive-order marginal statistic: candidate-dependent selection of
   `O(1)` coordinate sets of size `r >= 4` (necessarily `r` growing with
   the instance in general — see the conjecture below) whose noisy cells
   have gap `Omega(1/L)` at variance `O(1)` *uniformly over all agreeing
   pairs*, with an `O(nL)` exact computation of all empiricals used; or
2. a global `O(nL)` word-RAM computation of an LLR-type sufficient
   statistic (exact string/convolution algorithm beating the naive
   `O(nmL)` and FFT `O(nL log L)` costs); or
3. a variance-efficient width-`L` estimator whose per-read variance is
   `o(V^L)` at the separating coordinates — Theorem P1 shows the plain
   deconvolved coordinate is `Theta(V^L)`, and naive clipping at any
   polynomial threshold does not fix this (the tail beyond every such
   threshold carries essentially the whole mean `p_w >> gap`: on the event
   that every read has at least `0.02L` non-`A` symbols, which holds with
   probability `1 - exp(-Theta(L))` per read, the truncated mean is
   exponentially small), so this must be a genuinely different functional
   of the read.

**Conjecture (labelled, unproved).** For every fixed `r` there is a
both-in-class pair with identical order-`<=r` marginals and different read
laws (verified here for `r = 2, 3`; the reversal mechanism of
[psound-lag-506.md](psound-lag-506.md) §5 suggests candidates for general
`r`). If true, no fixed-order marginal check closes Lemma W and the order
must grow. This note proves only `r = 2, 3`.

O7 remains **OPEN**; E27 keeps its label. This packet closes the
*pair-specific* span-`L` question of Lemma W (separation: yes, §3) and
sharpens the general obstruction to the four named families (Theorem P3);
it closes no leaf.

## 7. Finite verifier

`python3 docs/research/verify_506_b_gt_l_lemmaw.py` (19,870 exact checks):
[A] channel inverse, second-moment factors `V/U0`, `ln 2 < 7/10` by rational
`atanh` tail bound; [B] literal `E[T_w]`, `E[T_w^2]`, pair/triple cells over
all `4^L` reads at `L = 3,4,5`; [C] Lemma Blind (`L = 4..30`), the four
`D_L` differences, single-`C` counts, match counters and closed forms;
[D] pair/triple `q` formulas, bounds, clean tables (`L = 10..120`);
[E] Bernstein-required `n` vs `2^20` lower-bound scale (`L = 10..2000`);
[F] noisy `A^L` formulas and SNR decay (`L = 10..60`); [G] exact `2`-sigma
threshold `671` at `C = 2 x 10^15` (holds at 670, fails 671..800) and the
binomial ingredient; [H] order-2/order-3 obstruction pairs: marginals,
primitivity, exhaustive `C_506` fibres. It checks no analytical step
(Bernstein/Pinsker/dispatch/studentisation are imports labelled in §1).

## 8. Ledger

**Question.** At exactly `epsilon = 1/20`, `B > L`: pin `E[T^2]` for the
deconvolved width-`L` statistic on the residual pair `S_L, g_L` and decide
the variance asymptotics; is there a worst-case `O(nL)` length-blind span-`L`
statistic (triple aggregate or LLR) separating the pair at `C N*`, and every
truth from every wrong candidate agreeing up to order `L-1`, with proved gap
and variance below `lcm(h,m)^{-2}`? If yes prove it and say what it closes;
if no, give the exact restricted-model obstruction and what would be needed.

**Result.** `E[T_w^2]` is pinned exactly for all four separating coordinates
under both truths (§2.3 closed forms): `Var(T_w) = Theta(V^L)`,
`V = 3307/3136`, gaps exactly `1/m`; the width9 `2`-sigma threshold improves
from last holding `695` to last holding `670` (`696 -> 671` as first failing
`L`). The pair **is** separated at `C N*` by noisy span-`L` order-2
(pair `(0,L-1)`, gap `98/(225(L+6))`, variance `Theta(1)`) and order-3
(triple `(0,1,L-1)`, gap `931/(2250(L+6))`) marginals — simple-vs-simple at
`2^20 N*` by explicit Bernstein constants proved here, and as length-blind
studentised certificates at the audited `2^43`/`2^15` (rejection) and
`2^60` (completeness) constants. LLR separates the pair statistically
(`KL = Theta(L^{-2})` per read lower-bounded via the pair event) but has no
proved `O(nL)` implementation (`O(nmL)` naive). In general, Lemma W is
obstructed for span-`<L`, order-`<=2`, order-`<=3` (incl. all triple
aggregates) and studentised width-`L` coordinatewise families, by exact
in-class pairs / the audited width-`L` obstruction. Lemma W and O7 remain
**OPEN**; nothing is closed.

**Epistemic class.** New exact computations and proofs (factor lemma,
classification, match counts, closed forms, asymptotics, pair/triple cells
with explicit Bernstein constants, finite obstruction pairs with exhaustive
fibres), conditional on audited imports listed in §1. Not independently
audited. Not Lean. Not a general lower bound.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon = 1/20`; single-strand oriented uniform-start reads; `C_506`,
`N*`, Definition P/V as in composition3; word-RAM `Theta(log(nL+2))`-bit
words; repaired statements of [b-gt-l-reaudit-506.md](b-gt-l-reaudit-506.md).

**Evidence.** §§2-6; `verify_506_b_gt_l_lemmaw.py` (19,870 checks, blocks
A-H); audited imports of §1.

**Failed approaches.**
- The deconvolved width-`L` coordinate (Theorem C at `k = L`): variance
  `Theta(V^L)` at every separating coordinate (pinned, §2) — the `alpha^{2L}`
  upper bound was pessimistic in base but right in kind.
- The noisy exact-match width-`L` coordinate: SNR decays like
  `(19/20)^L` (§2.3).
- Fixed order-2 and order-3 span-`L` checks as *uniform* certificates:
  exact both-in-class blind pairs (§5.2), although both separate this pair.
- LLR as an `O(nL)` certificate: no implementation proved; naive/FFT costs
  exceed `O(nL)` (§4).
- Clipping/truncating `T_w` to cut variance: bias `Theta(p_w)` from the
  rare large values that carry the mean (§6 item 3).

**Recommended next packet.** Attack Lemma W outside the obstructed families:
either prove the fixed-order conjecture for `r = 4` (both-in-class
order-4-blind pair) and design an adaptive-order `O(nL)` statistic, or find
an exact `O(nL)` word-RAM algorithm for a global LLR-type statistic, or
prove a variance-efficient span-`L` functional beating `Theta(V^L)` at the
separating coordinates. Separately: extend Theorem C's range
(`L <= 1.6 x 10^6`, `u <= 64`) or record the large-`L` limitation.

**Branch and commit.** `research/506-s50-bgtlw-20261215`, based on
`origin/optimal-noisy` at `6e26fab9`; this note and
`verify_506_b_gt_l_lemmaw.py` are committed on it (signed; see branch
history). Not merged into `optimal-noisy` or `main` by this packet.

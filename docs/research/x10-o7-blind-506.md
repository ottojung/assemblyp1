# Fixed-order blindness is general: order-`R` profile collisions for every `R <= floor(L/8)`, span-blind checks, and the fixed-order route retired for the shared check (#506, milestone 2, leaf O7)

Status: **research note; independently audited in
[x10-o7-blind-506-review.md](x10-o7-blind-506-review.md) (2026-12-20: PASS
with repairs R-O7BL-1--R-O7BL-3; O7 stays OPEN).** Session 50, 2026-12-20, branch
`research/506-s50-o7blind-20261220`, based on `origin/optimal-noisy` at
`0ada5dab`. It serves rank 1 of
[m2-route-review2-506.md](m2-route-review2-506.md) §3.2 (general
fixed-order blindness, refutation-leaning) and attacks gap-map leaf O7
with E27 in [m2-gap-map-506.md](m2-gap-map-506.md). It proves that the
order-`R` profile map is non-injective on the in-class words for every
`R <= floor(L/8)` at `L >= 128` (extending the order-4 counting of
[lemmaw-select-506.md](lemmaw-select-506.md) to general order), and that
every check whose queried coordinates have union of at most `R` offsets
is blind on the resulting pair. It does **not** prove Lemma W, does not
close O7 (O7 stays **OPEN**, E27 keeps its label), proves no general
lower bound, and claims no milestone completion. Exactly
`epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output). No other noise rate is considered.

Open-leaf context: O7 and E27 in [m2-gap-map-506.md](m2-gap-map-506.md);
the promise interface Definition P in
[composition3-promise-506.md](composition3-promise-506.md) §3.2;
Lemma W in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0; Theorem
Blind, Theorem Imp-F and Lemma Simple in
[lemmaw-select-506.md](lemmaw-select-506.md) (audited PASS with repairs
R1-R4 in [lemmaw-select-506-review.md](lemmaw-select-506-review.md));
Corollary R1 (reversal-invariant statistics) in
[b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) as repaired in
[b-gt-l-lemmaw2-reaudit-506.md](b-gt-l-lemmaw2-reaudit-506.md); the
order-2 and order-3 explicit pairs in
[b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) §0; the order-4 census
range in [lemmaw4-506.md](lemmaw4-506.md) §3; the two-run pair context
in [x10-o7-w-506.md](x10-o7-w-506.md),
[x10-o7-sparse-506.md](x10-o7-sparse-506.md),
[x10-o7-anti-506.md](x10-o7-anti-506.md) and
[x10-o7-anti7-506.md](x10-o7-anti7-506.md); `(H-cov)` in
[lemmaw-multi-506.md](lemmaw-multi-506.md); the box normal form in
[lemmaw-llt-506.md](lemmaw-llt-506.md) and
[lemmaw-saddle-506.md](lemmaw-saddle-506.md); `B_L`, `n_L` in
[lemmaw-near-506.md](lemmaw-near-506.md) §1.2.

Companion finite verifier:
[`verify_506_x10_o7_blind.py`](verify_506_x10_o7_blind.py) (standard
library only; integers and `Fraction`s only; no randomness; no floating
point in any decision; own code, no code shared with any other 506
verifier; exact checks of every computed claim below).

Labels: **proved here**, **imported audited** (named note with an
independent PASS audit, at that scope), **imported standard** (textbook
inequality in explicit form), **verified finite** (exact bounded
computation; listed instances only), **computed exact** (exact rational
or integer value), **evidence** (non-exact or non-uniform computation),
conjectures labelled **open**.

## 0. Result

Setting: alphabet `A = {A,C,G,T}`, `|A| = 4`, `epsilon = 1/20`,
`K(a,a) = 19/20` and `K(a,b) = 1/60` for `a != b`. For a circular DNA word
`x` of length `h >= L`, a read is a uniformly random start `i in Z_h`
followed by `K` applied independently at each of the `L` positions; the
`n` reads are iid. `C_506(L)` is the class of primitive circular DNA
words of length `h >= L` whose own-length `L`-spectrum fibre is a
singleton (its rotation class). For a shape `J subset [0,L-1]` (always
normalised by `0 in J`; the profile is shift-invariant) and a pattern
`p in A^J`, `counts_J(x)[p] = #{t in Z_h : (x_{t+j})_{j in J} = p}` and
`P^J_x[p] = counts_J(x)[p]/h`. Put
`N_tot(R,L) = sum_{s=1}^{R} C(L-1,s-1) 4^s` (the number of DNA
coordinates `(J,p)` at shapes of order `<= R`) and
`gamma_R(S,g) = max_{|J|<=R, p} |P^J_S[p] - P^J_g[p]|`.

**Theorem FO-R (order-`R` profile collisions; proved here).** *For every
`L >= 32` and every integer `R` with `1 <= R <= L` and*

```
2^{L-1}  >=  L + (L-1) N_tot(R,L),
```

*there are a prime `h` with `2^{L-2} < h < 2^{L-1}` and DNA words `S, g`
of length `h`, both in `C_506(L)`, in distinct rotation classes, with
`P^J_S = P^J_g` for every shape `J` with `|J| <= R` and every pattern.
Hence `gamma_R(S,g) = 0` (every order-`<= R` clean profile agrees, so
every order-`<= R` noisy profile agrees) and the read laws differ,
`q_S != q_g`. The pair is nonconstructive: it is produced by a
pigeonhole over rotation classes and is not exhibited.*

This strictly generalises Theorem Blind of
[lemmaw-select-506.md](lemmaw-select-506.md) (the case `R = 4`,
`L >= 32`): the argument there is the `R = 4` instance of the count
below, and no general-order version is in the merged notes.

**Corollary FO-L/8 (proved here).** *For every `L >= 128` the hypothesis
holds with `R = floor(L/8)`. Hence for every fixed `r >= 1` and every
`L >= max(128, 8r)` there is an in-class same-length pair with identical
order-`<= r` profiles but different read laws.* In words: **no fixed order
is blind-free**, and the order that escapes the counting must grow at
least linearly in `L`; the explicit family is `(L, R) = (L, floor(L/8))`,
`L >= 128`.

**Theorem Span-R (span-blind checks; proved here).** *Let `(S,g)` be a
Theorem FO-R pair, fix `u >= 3` and `n`, and let `Psi` be any check
(deterministic, or randomised with private coins) that receives
`(g, u, L, n, Y_1..Y_n)` and queries coordinates `(J,p)` adaptively, and
whose queried shapes always have union `U` of at most `R` offsets,
`|U| <= R`. Then the law of the whole transcript (queries, observed
counts, output) is the same under `S`-reads and under `g`-reads. In
particular `Pr_S[Psi accepts] = Pr_g[Psi accepts]`, and for every fixed
candidate `g` and certificate `C` the check accepts `(g,C)` with the same
probability under the two truths: a check that is complete at `g` is not
sound against `g` at truth `S`.*
Consequences (all proved here):

- every function of the empirical profile at a single shape `J`,
  `|J| <= R`, is blind (the union is `J` itself);
- every function of `<= q` coordinates of order `<= r` is blind whenever
  `q(r-1)+1 <= R` (the whole joint law, not only per-coordinate
  thresholds);
- **Corollary Span-Cert:** if a branch `q` runs in span `R` and is
  `(P-complete)` at `g` for some `B >= h` and `u` (Definition P of
  [composition3-promise-506.md](composition3-promise-506.md) §3.2), then
  `(P-sound)` fails at the truth `S`: at `n >= max(N_q(B,L,u),
  C_0 N*(B,L,2^{-u}))` the branch returns, with probability
  `>= 1 - 2^{-u} > 2^{-u}`, a verified word that is a rotation of `g` and
  not of `S`.

**Theorem Marginal-q (general-order per-coordinate blindness; proved
here, §3.3).** *With `n = n1 + n2` independent batches, a check that
selects `<= q` coordinates from batch 1 by an arbitrary rule and tests
each with a per-coordinate threshold complete for its Bernoulli average
cannot be both complete at `S` and sound against `g`: in fact
`Pr_S[accept] >= 1 - 2^{-u-1}` and `Pr_g[accept] >= 1 - 2^{-u-1}`, while
soundness against `g` at truth `S` needs `Pr_S[accept] <= 2^{-u-1}`
(R-O7BL-2, 2026-12-20: the statement first displayed `Pr_g[accept] <=
2^{-u-1}`, which the proof does not give).* This is Theorem
Imp-F's proof with `R = 4` replaced by general `r`; nothing in it uses
`R = 4`. It contains `F_A(q)` in threshold form.

**What is refuted for the fixed-order route (RECORD).** Every fixed-order
family whose span is bounded by `R = floor(L/8)` is retired as a supplier
of `(P-sound)`: for every fixed `(r,q)` there are `L` (all
`L >= max(128, 8(q(r-1)+1))`) and an in-class truth/candidate pair on
which the whole class is blind. Since the dense home class `H_6 = {h >= K4}` contains both words of the
pair once `2^{L-2} >= K4` (R-O7BL-1, 2026-12-20: `K4` is not polynomial in
`L` - since `1 < V < 2`, `K = ceil(L sqrt(V^L)) = 2^{Theta(L)}`, hence so
is `K4 = max(64K, ceil((D K L)^{1/4}))`; but `K <= L 2^{L/2}+1` gives
`K4 <= 2^{5L/8} L` for every `L >= 56`, and `2^{5L/8} L < 2^{L-2}` for
every `L >= 40`, so the containment holds for all sufficiently large `L`),
a span-`R` shared check cannot discharge `(P-sound)` of the dense branch
`X6'` either.

**What remains (OPEN).** Checks whose query union exceeds `R`: the
aggregated `r`-mer spectrum over all positions (union `L`), the width-`L`
studentised checks, likelihood ratios on the full window, and joint
statistics across more than `L/8` offsets. For these nothing is proved
here; the exact boundary is Section 4. The reversal-invariant joint class
at every order is already covered by the imported audited Corollary R1,
not by this note. O7 stays **OPEN**; E27 keeps its label.

## 1. Setting and imports

### 1.1 Benchmark and notation

The benchmark and target are the scope lock's. The read law, `C_506`,
Definition P and Lemma W are as in
[composition3-promise-506.md](composition3-promise-506.md) §1-§3.2 and
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0/§1 (imported, audited).
`K` is symmetric and invertible; the exact inverse is used in the verifier
block `[I]`.

### 1.2 Imported audited results

| Result | Where | Scope | Audit |
|---|---|---|---|
| Lemma Simple: pairwise distinct cyclic `(L-1)`-windows imply primitive and singleton own-length fibre | [lemmaw-select-506.md](lemmaw-select-506.md) §2 | `h >= L >= 2`, DNA alphabet | PASS, item 1 |
| Theorem Blind: order-`<=4` in-class pair for every `L >= 32` | [lemmaw-select-506.md](lemmaw-select-506.md) §2 | `R = 4` only | PASS, item 1 |
| Theorem Imp-F: no `F_A(q)` selector for Lemma W at general `L` | [lemmaw-select-506.md](lemmaw-select-506.md) §3 | threshold-bounded tests | PASS, repair R2 |
| Corollary R1: reversal-invariant statistics are blind on `(w, rev w)` at every order | [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) §0 | reflection-closed families, invariant statistics | PASS on the repaired statement ([b-gt-l-lemmaw2-reaudit-506.md](b-gt-l-lemmaw2-reaudit-506.md) §0, item 1) |
| Order-2 pair `AACACC`/`AACCAC` at `L = 4,5`; order-3 pair `AAACAACCCACC`/`AAACCACCCAAC` at `L = 6,7` | [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) §0 | listed instances | audited in [b-gt-l-lemmaw2-audit-506.md](b-gt-l-lemmaw2-audit-506.md); the `L = 4` order-2 instance is rechecked exactly here, block `[F]` |
| `K` invertible and `q_x` determines `D_L(x)` | [b-gt-l-lemmaw2-reaudit-506.md](b-gt-l-lemmaw2-reaudit-506.md) §5 | all | PASS, item 4; `K M = I` rechecked here, block `[I]` |
| Bertrand's postulate | [lemmaw-select-506.md](lemmaw-select-506.md) §2 (J5) | standard | imported standard |

The two pairs are explicit in-class obstructions at order 2 and order 3;
the order-4 pair of Theorem Blind is nonconstructive, and no explicit
order-`>= 4` pair is known in these notes.

### 1.2.1 What is new here

1. Theorem FO-R: the counting of Theorem Blind with `R` in place of `4`,
   valid at every `R` satisfying the displayed inequality, and the
   `R = floor(L/8)` corollary for all `L >= 128`.
2. Theorem Span-R: the blindness statement for adaptive checks with
   query union at most `R`, which contains every single-shape statistic
   and every function of `q` coordinates with `q(r-1)+1 <= R`; and
   Theorem Marginal-q, the `F_A(q)` threshold argument at general order.
3. The span boundary and the exact boundary example of Section 4.

## 2. Theorem FO-R: counting simple words at general order

**Lemma Simple (DNA; imported audited).** *Let `w` be a circular DNA word
of length `h >= L >= 2` whose `h` cyclic length-`(L-1)` windows are
pairwise distinct. Then `w` is primitive and lies in `C_506(L)`.*
(Proved in [lemmaw-select-506.md](lemmaw-select-506.md) §2; the proof is
the de Bruijn Eulerian-circuit argument: any `x` with `D_L(x) = D_L(w)`
traverses each support edge once, hence is a rotation.)

**Lemma Prime-col (proved here, the argument of
[lemmaw-select-506.md](lemmaw-select-506.md) §2 restated for citation).**
*Let `h` be prime, `h > L-1`, and `X` a uniform random linear DNA word of
length `h`. For starts `i != j` in `Z_h` let `W_i` be the cyclic
length-`(L-1)` window at `i`. Then `Pr[W_i = W_j] = 4^{-(L-1)}`.*

*Proof.* Put `d = j-i != 0`. The equality is the `L-1` equations
`X_{i+k} = X_{j+k}`, `k = 0..L-2`. Since `h` is prime, `d` generates
`Z_h`; in the cycle order `t -> t+1` (i.e. `i + t d`), equation `k` is
the edge between cycle positions `t_k = k d^{-1}` and `t_k + 1`, and the
`t_k` are pairwise distinct because `k < L-1 < h` and `d^{-1}` is
invertible mod `h`. So the equality graph is `L-1` distinct edges of one
`h`-cycle, a forest of rank `L-1`, and exactly `4^{h-(L-1)}` words
satisfy it. `[]`

**Counting and pigeonhole.** By the union bound over the `C(h,2)` pairs,
the fraction of length-`h` words with a repeated `(L-1)`-window is at most
`C(h,2) 4^{-(L-1)}`. If `h < 2^{L-1}` then `2 C(h,2) = h(h-1) < h^2 <
4^{L-1}`, so this fraction is `< 1/2` and more than `4^h/2` words have
distinct windows. Each such word is primitive (Lemma Simple), so its
rotation class has exactly `h` linear representatives and there are more
than `4^h/(2h)` favourable classes, all in `C_506(L)`.

Map each favourable class to its normalised profile vector
`(P^J_w)_{J,p}`, `|J| <= R`, an element of `({0,1/h,...,1})^{N_tot(R,L)}`:
at most `(h+1)^{N_tot(R,L)}` vectors. This is the only place where `R`
enters. Since `h < 2^{L-1}` gives `h+1 <= 2^{L-1}` and `2h < 2^L`, and
`h > 2^{L-2}` gives `h >= 2^{L-2}+1`, hence `4^h = 2^{2h} >=
2^{2^{L-1}+2}`:

```
2h (h+1)^{N_tot} < 2^{L+(L-1)N_tot}  <=  2^{2^{L-1}+2}  <=  4^h
```

whenever `2^{L-1} >= L + (L-1) N_tot`: the first inequality is strict,
the middle one is the hypothesis (`L+(L-1)N_tot <= 2^{L-1}`), and the last
one is `2^{L-1}+2 <= 2h` (from `h >= 2^{L-2}+1`), i.e.
`2^{2^{L-1}+2} <= 2^{2h} = 4^h`. So more classes than vectors, and two
distinct classes have the same vector. Bertrand (imported standard) with
`n = 2^{L-2}` supplies the prime `h in (2^{L-2}, 2^{L-1})` (and `h > L-1`
for `L >= 32`). Taking representatives `S, g` proves the profile
statement.

**Different read laws.** `S, g` are distinct classes, both in `C_506(L)`,
so `D_L(S) != D_L(g)` (the fibre is a singleton, the rotation class). The
read law is `q_x = (1/h) sum_W D_L(x)[W] K^{tensor L}(.|W)`, and
`K^{tensor L}` is invertible (block `[I]`): `q_S = q_g` would force
`D_L(S) = D_L(g)`, a contradiction. So `q_S != q_g`. `[]` (Theorem FO-R)

### 2.1 The `R = floor(L/8)` corollary

**Lemma N (proved here).** *For `L >= 128` and `R = floor(L/8)`,
`N_tot(R,L) <= R 93^R`.*

*Proof.* Since `R <= (L-1)/2`, `sum_{s=0}^{R-1} C(L-1,s) <=
R C(L-1,R-1)` (unimodality of binomial coefficients), so
`N_tot <= 4^R R C(L-1,R-1) <= R 4^R C(L,R) <= R 4^R (eL/R)^R`
(`C(L,R) <= (eL/R)^R`, imported standard). Here `L <= 8R+7`, so
`L/R <= 8 + 7/R <= 8 + 7/16 = 135/16` (`R >= 16`), and with
`e < 11/4`: `4 e L/R < 11 * 135/16 = 1485/16 = 92.8125 < 93`. `[]`

**Lemma T (proved here).** *For `L >= 128`, `2^{L-1} >=
L + (L-1) (L/8) 93^{L/8}`.*

*Proof.* `93^8 < 2^53` (block `[B]`), so `log2 93 < 53/8`. It suffices to
show `2^{L-1} >= (L^2/4) 93^{L/8}` (since `L <= L^2/8` for `L >= 8` and
`(L-1) R <= L^2/8`), i.e. `2^{L} >= (L^2/2) 93^{L/8}`, for which it
suffices that `L >= 2 log2 L - 1 + (53/64)L`, i.e.
`(11/64) L >= 2 log2 L - 1`, i.e. `2^{11L+64} >= L^{128}`. At `L = 128`
this is `2^{1472} >= 2^{896}`; the function `2^{11L+64}/L^{128}` is
increasing for `L >= 128` because `2^{11} (L/(L+1))^{128} >=
2^{11} (128/129)^{128} > 1` (block `[B]` checks `2^{11} * 128^{128} >=
129^{128}` exactly, and `(L/(L+1))^{128}` increases with `L`). `[]`

*Proof of Corollary FO-L/8.* Combine Lemma N (`N_tot <= R 93^R`), Lemma
T (`2^{L-1} >= L + (L-1) R 93^{L/8}` and `93^R <= 93^{L/8}` since
`8R <= L`) with Theorem FO-R. `[]`

The threshold `L >= 128` is what this chain proves; the exact hypothesis
`2^{L-1} >= L+(L-1)N_tot(floor(L/8),L)` is verified exactly for every `L`
in `[128, 4000]` (block `[B]`), and it happens to hold already at `L = 8`
(exact, block `[B]`); no minimality is claimed and no proof for
`L < 128` is given here. Computed exact only (block `[B]`): the largest
`R` satisfying the exact hypothesis is `10, 21, 43, 86, 173` at
`L = 64, 128, 256, 512, 1024`, so the true order edge is near `0.169 L`;
that is evidence, not a proof beyond `R = floor(L/8)`.

## 3. Theorem Span-R: checks with small query union are blind

### 3.1 Coordinates and the joint-law lemma

A **coordinate** is `x = (J,p)` with `J subset [0,L-1]`, `p in A^J`; its
empirical count in `n` reads is `N_x = sum_{t=1}^{n} 1[(Y_t at J) = p]`,
where `Y_t at J` is the length-`L` read `Y_t` restricted to the positions
`J`. For a set `X` of coordinates let `U(X) = union_{(J,p) in X} J`.

**Lemma Joint (proved here).** *For every truth `x` and every finite set
`X` of coordinates, the joint law of `(N_x')_{x' in X}` is determined by
the profile `P^{U(X)}_x`.*

*Proof.* In one read, the vector of pattern indicators at the coordinates
of `X` is a function of `Y` restricted to `U = U(X)`. Under the truth, the
clean joint law of `Y|_U` is the uniform-start law `counts_U(x)/h` on
`A^U`, and the noise acts independently per position, so the noisy joint
law is `K^{tensor |U|}` applied to it. This depends on `x` only through
`P^U_x`. The `n` reads are iid and `N` is their sum. `[]`

### 3.2 The theorem

**Theorem Span-R (restated precisely).** *Let `(S,g)` be a Theorem FO-R
pair (`|S| = |g| = h`, both in `C_506(L)`, distinct classes). Fix `u`,
`n`. Let `Psi` be a check that runs on `(g, u, L, n, Y_1..Y_n)`, may use
private coins, queries coordinates one at a time with the next query a
function of `(g, u, L, n)` and the counts seen so far, and on every run
has `|U(X_t)| <= R` for the set `X_t` of queries up to every time `t`.
Then for every event `E` of the transcript, `Pr_S[E] = Pr_g[E]`; in
particular the acceptance probabilities agree.*

*Proof.* Condition on the coins. By induction on `t` the law of the
transcript `(x_1, N_{x_1}, ..., x_t, N_{x_t})` is the same under `S` and
`g`. Base `t = 1`: `x_1` is fixed by the input and the law of `N_{x_1}`
is determined by `P^{J_1}` (Lemma Joint), which agrees. Step: `x_{t+1}`
is a function of the transcript so far; given it, the conditional law of
`N_{x_{t+1}}` is a function of the joint law of `(N_{x_1}, ..., N_{x_{t+1}})`
(Lemma Joint with `U_{t+1}`, `|U_{t+1}| <= R`, profile agreeing) and of
the past law (equal by induction). `[]`

### 3.3 Consequences

**Corollary S1 (single shape).** Every statistic of the empirical profile
at one shape `J`, `|J| <= R`, is blind: the union is `J`. This includes
the joint multinomial law of all `4^{|J|}` pattern counts, not only
single coordinates.

**Corollary S2 (bounded number of coordinates).** For `<= q`
coordinates of order `<= r` the union has at most `1 + q(r-1)` offsets
(Section 3.4), so for `1+q(r-1) <= R` every function of them is blind:
the whole joint law, with no restriction on the thresholds.

**Theorem Marginal-q (general-order per-coordinate blindness).** *Let
`(S,g)` be a Theorem FO-R pair, split `n = n1 + n2` into independent
batches, and let `Psi` be a check that selects at most `q` coordinates
`x_1..x_q` by an arbitrary rule from `(g, batch 1, L, u, n)` and accepts
only if `|avg^{(2)}_{x_r} - pred_{x_r}(g)| <= tau_{x_r}` for every `r`,
where `avg^{(2)}` is the batch-2 average, `pred_x(g) = (K^{tensor
|J|} P^J_g)[p]`, and each threshold satisfies
`Pr_{Bernoulli(pred_x)}[|avg - pred_x| > tau_x] <= 2^{-u-1}/q`. Then
`Pr_S[Psi accepts] >= 1 - 2^{-u-1}` and `Pr_g[Psi accepts] >=
1 - 2^{-u-1}`; in particular `Psi` is not sound against `g` at truth
`S`, which needs `Pr_S[Psi accepts] <= 2^{-u-1}`. (R-O7BL-2, 2026-12-20:
the statement first said `Pr_g[accept] <= 2^{-u-1}`; the proof below
gives the lower bound under each truth.)*

*Proof.* Condition on batch 1, hence on the selection. At every selected
coordinate the batch-2 average is a mean of iid Bernoullis with mean
`pred_x(g)` under `S` (because `P^{J}_S = P^{J}_g`) and under `g`, so the
threshold bound applies to both. The union bound over `q` coordinates
gives rejection probability `<= 2^{-u-1}` under each; the acceptance
lower bound is `1 - q (2^{-u-1}/q)`. (R-O7BL-2: this is a lower bound on
acceptance under each truth; an upper bound under `g` does not follow.) `[]`

Nothing in the proof uses `R = 4`; Theorem FO-R supplies the profile
equality at every order `r`. This contains `F_A(q)` of
[lemmaw-select-506.md](lemmaw-select-506.md) §3 with arbitrary
per-coordinate acceptance regions in this threshold form (the earlier
theorem needed the per-coordinate completeness threshold; the selection
rule is arbitrary in both). It does not contain joint thresholds
`|sum_r (avg_{x_r} - pred_{x_r})| <= tau`, which Theorem Span-R covers
when `q(r-1)+1 <= R`.

**Corollary Span-Cert (certificate failure).** Let a branch `q` be
span-`R` and `(P-complete)` at a truth `g in H_q` (Definition P): for
`B >= h`, `u >= 3`, `n >= N_q(B,L,u)`,
`Pr_{g}[out_q returns a verified rotation of g] >= 1 - 2^{-u}`. Take
`n >= max(N_q(B,L,u), C0 N*(B,L,2^{-u}))` (possible since `N*` is finite,
imported audited (J4) in [lemmaw-select-506.md](lemmaw-select-506.md) §1
and monotone in `n`). By Theorem Span-R the same probability holds under
`S`-reads, and every word it returns is a rotation of `g`, not of `S`.
That is exactly the complement of `(P-sound)` at truth `S`, `B >= h`, with
probability `>= 1-2^{-u} > 2^{-u}` (`u >= 1`). So `q` is not
promise-certified. `[]`

Since blind-pair words have length `h = Theta(2^L)`, above `K4` for all
sufficiently large `L` (`K4 <= 2^{5L/8} L < 2^{L-2}` for `L >= 56`, R-O7BL-1), both lie in the
dense home class `H_6 = {h >= K4}` of `X6'`
([composition3-promise-506.md](composition3-promise-506.md) §6.4): at
those `L` a span-`R` shared check cannot supply `(P-sound)` to the dense
branch.

### 3.4 The union bound

For `q` shapes each of size `<= r` and containing `0`, `|union| <=
1 + q(r-1)`: each new shape adds at most its `r-1` non-zero offsets. The
bound is attained whenever `1+q(r-1) <= L` (choose disjoint non-zero
blocks). Block `[E]` verifies this exhaustively for small `L`.

## 4. The boundary is span, not order

Profile equality at order `R` does **not** make every function of the order-`R` vector blind; the union hypothesis in Theorem Span-R cannot be dropped, and this is why.

**Exact example (computed exact, block `[G]`).** `L = 3`, `S = AACC`,
`g = ACAC`. The order-1 profiles agree: both have composition `2A2C`,
`P^{{0}} = (1/2, 1/2)` on `{A,C}`. But the two-coordinate statistic at
`U = {0,2}` has different law: with the noisy read of length 3,
`Pr[A at 0 and A at 2] = 19/1200` under `S` and `65/144` under `g`
(`TV = 196/225` for the joint at `U`). The union has size `2 > R = 1`, so
Theorem Span-R does not apply; at `R = 1` only single coordinates are
blind. (`S = AACC` is in `C_506(3)`; `g = ACAC` is not, its 3-spectrum
having repeated windows; this example is about the proof boundary, not an
O7 obstruction.)

**In-class instance (imported audited, rechecked exactly).** The order-2
pair `S = AACACC`, `g = AACCAC` at `L = 4` has all order-`<=2` profiles
equal, both words in `C_506(4)` (distinct 3-windows), distinct 4-spectra,
and exact read-law `TV = 85064/151875` (block `[F]`). Its queries span
the whole window, so it is not a span-2 obstruction; it shows that the
order-2 profile data themselves do not determine the read law.

**What is known beyond span-`R`.**

- Reversal-invariant statistics: imported audited Corollary R1
  ([b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) §0) proves that
  reversal-invariant statistics over reflection-closed shape families are
  blind on `(w, rev w)` at every order and sample size. That is a joint
  class, but only for invariant statistics.
- The aggregated `r`-mer spectrum over all positions, the width-`L`
  studentised statistics, full-window likelihood ratios and joint
  statistics across more than `L/8` offsets are **not** covered by
  Theorem Span-R. Nothing here refutes them.

## 5. Injectivity of the order-`R` profile map: exact status

| `L` / `R` | Status |
|---|---|
| `L <= 4`, any `R` | injective on in-class pairs, same and cross length (Theorem L4D, imported audited, [lemmaw4-506.md](lemmaw4-506.md)) |
| `5 <= L <= 31`, general `h` | **open**; finite evidence only (binary census `h <= 20`, `L = 5..12`, audited) |
| `L >= 32`, `R = 4` | **not injective** (Theorem Blind, imported audited) |
| `L >= 128`, `R = floor(L/8)` | **not injective** (Corollary FO-L/8, proved here) |
| every fixed `r`, `L >= max(128,8r)` | **not injective** at order `r` (Corollary FO-L/8, proved here) |
| `R = L`, all `L` | injective on `C_506(L)` by definition (the full profile is `D_L`, singleton fibre) |

The non-injective pairs are same-length, both in class, at prime `h =
Theta(2^L)`. They say nothing about the `5 <= L <= 31` range, where the
census is small-`h` evidence only.

## 6. What changes for O7 and E27

O7 stays **OPEN** and E27 keeps its label. This note retires one family,
not the leaf:

- **Retired:** fixed-order checks whose queried coordinate union is at
  most `floor(L/8)` offsets, at every `L >= 128`. For every fixed `(r,q)`
  there are `L` where such a check is blind on an in-class pair, so no
  fixed `(r,q)` check works uniformly in `L`. This is a family
  obstruction, not a lower bound for O7.
- **Not retired:** everything with union `> L/8`: the aggregated `r`-mer
  spectrum, width-`L` statistics, full-window likelihood ratios, joint
  statistics over many offsets. A genuinely different tag for O7 must at
  least exceed this span, i.e. it must use essentially the `L`-window
  joint law; whether any such `O(nL)` check exists is open.
- **Not a claim:** no general word-RAM lower bound, no impossibility for
  O7, no milestone completion. The pair is nonconstructive, so it is not
  a test instance that a proposed algorithm could be run on directly;
  its role is to refute the profile-injectivity and span families.

**Recommended next packet.** (i) Audit this note. (ii) Decide whether an
aggregate spectrum statistic separates the Theorem FO-R pair: if it does,
the fixed-order route survives in that narrowed form; if the sketch law
of the pair can be matched, the whole order-`R` class is retired. (iii) An
explicit construction of blind pairs (de Bruijn / BEST counting instead
of pigeonhole) would make the pair a usable test instance. (iv) The
`5 <= L <= 31` injectivity range stays as in
[lemmaw-select-506.md](lemmaw-select-506.md) §6.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o7_blind.py` (exact checks;
integers and `Fraction`s only; no floating point in any decision;
own code):

- `[A]` `N_tot(R,L)` against brute-force shape enumeration for
  `L = 2..9`, all `R`.
- `[B]` the exact hypothesis for every `L` in `[128,4000]`; the chain
  bounds `N_tot <= R 93^R`, `93^8 < 2^53`, `2^{11L+64} >= L^{128}` and
  `2^{11} L^{128} >= (L+1)^{128}` on a grid; the `L = 8`, `L = 16`
  instances; and the exact order edge `max R = 10, 21, 43, 86, 173` at
  `L = 64, 128, 256, 512, 1024` (computed only).
- `[C]` prime `h in (2^{L-2},2^{L-1})` exists for `L = 8..32`
  (trial division) and the window-collision union bound `2 C(h,2) <
  4^{L-1}`, checked at the smallest and largest prime of each interval.
- `[D]` the pigeonhole implication `2^{L-1} >= L+(L-1)N_tot` for the
  toy `L = 16, R = 2` with the exact integer `4^h` comparison at the
  interval endpoints `h_min = 2^{L-2}+1`, `h_max = 2^{L-1}-1`.
- `[E]` `max |union| = min(L, 1+q(r-1))` by exhaustive shape tuples for
  small `L`, `r`, `q`.
- `[F]` the order-2 pair `AACACC`/`AACCAC` at `L = 4`: all order-`<=2`
  profiles equal, both 4-spectra singletons (exhaustive over `4^6`), the
  4-spectra different, and the exact read-law `TV = 85064/151875`.
- `[G]` the boundary example `AACC`/`ACAC` at `L = 3`: order-1 profiles
  equal, the joint at `{0,2}` different (`19/1200` vs `65/144`).
- `[H]` the reversal read-law identity `q_{rev w}(y) = q_w(rev y)`
  exactly, `w = AACC`, `L = 3` (a finite instance of the imported
  Corollary R1's mechanism).
- `[I]` `K M = I` exactly for `M = K^{-1}` over `Fraction`s, and at
  `L = 2, h = 3..5`: the read law partitions words exactly as `D_2` does
  (exhaustively over words and `4^L` reads), and every singleton-fibre
  class is one rotation class.
- `[J]` mutation self-tests: each of the decisions above is recomputed
  with one input changed and must flip (non-vacuity).

## 8. Ledger

**Question.** At exactly `epsilon = 1/20`, for O7 (the shared
`(P-sound)` certificate self-check): can a check of fixed order `r` -
one that depends on the reads only through marginals, spectra or
reversal-invariant statistics of order `r` - give a `(P-sound)`
certificate uniformly in `B >= L` and `0 < delta <= 1/8`? Equivalently,
is the order-`r` profile map injective on the in-class words at general
`L`, and can any order-`r` check be complete and sound?

**Result.** General fixed-order blindness, refutation-leaning, in the span sense. (i) Theorem FO-R (proved here): for every `L >= 32` and every `R` with `2^{L-1} >= L+(L-1)N_tot(R,L)` there is an in-class same-length pair with identical order-`<=R` profiles and different read laws; in particular at `R = floor(L/8)` for every `L >= 128`, so for every fixed `r` at every `L >= max(128,8r)`. The order-4 theorem of [lemmaw-select-506.md](lemmaw-select-506.md) is the `R = 4` case. (ii) Theorem Span-R (proved here): on such a pair every adaptive check whose queried shapes have union of at most `R` offsets has the same transcript law under both truths, so it cannot be complete at one and sound against the other; this contains every single-shape statistic and every function of `q` coordinates with `q(r-1)+1 <= R`, and Theorem Marginal-q is the per-coordinate companion (the `F_A(q)` threshold form at general order). (iii) Consequently the fixed-order span-`R` family is retired as a supplier of `(P-sound)`, and the order must grow at least linearly in `L` (Section 0, Section 6). O7 remains **OPEN**; E27 keeps its label.

**Epistemic class.** Theorem FO-R, Corollary FO-L/8, Lemma N, Lemma T, Lemma Joint, Theorem Span-R and Theorem Marginal-q: proved here (exact counting and finite-union combinatorics; numeric instances in verifier blocks `[A]`-`[E]`). Lemma Simple, Theorem Blind, Theorem Imp-F, Corollary R1 and the explicit pairs: imported audited at the scopes of Section 1.2. Bertrand: imported standard. The `[128,4000]` exact-hypothesis sweep, the toy instances and the exact read-law distances: verified finite. Whether an aggregated spectrum statistic separates the pair, the `5 <= L <= 31` range, and any joint class beyond span `R`: **open**. Not Lean. No general word-RAM lower bound is claimed.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon = 1/20`; `C_506`, the read law and Definition P as in
[composition3-promise-506.md](composition3-promise-506.md) §1-§3.2;
checks may query arbitrary coordinates `(J,p)` of the read data and are
adaptive; Theorem Span-R's span bound `|U| <= R` is on the union of the
queried shapes.

**Evidence.** Section 2 (counting), Section 3 (blindness), Section 4
(boundary); `verify_506_x10_o7_blind.py` blocks `[A]`-`[J]`.

**Failed approaches.**
- Trying to make the whole order-`R` vector blind: profile equality does
  not imply equality of the joint law of the vector (the `[G]` example),
  and no pigeonhole is available for that joint law. (R-O7BL-3,
  2026-12-20: the earlier sentence said the sketch space `(L+1)^{N_tot}`
  is far larger than the `2^{Theta(L)}` classes. That comparison is
  wrong: the class count is `> 4^h/(2h) = 2^{Theta(2^L)}`, and at span
  `R` it is the profile-vector space `(h+1)^{N_tot}` that is the smaller
  side - which is exactly why the profile pigeonhole succeeds.) So the
  span restriction is not an artifact of the proof technique, it is
  where the counting stops.
- The order-2 pair at `L = 4` shows that even in-class order-`r` profile
  equality leaves the read law different, so any blindness argument that
  wants the full order-`r` class must use more than profile equality.
- Extending the reversal-invariance trick to non-invariant statistics:
  it fails, since `q_{rev w} != q_w` for chiral `w` (imported audited
  [b-gt-l-lemmaw2-reaudit-506.md](b-gt-l-lemmaw2-reaudit-506.md) §5).

**Recommended next packet.** Audit this note; then decide the aggregated-spectrum question of Section 6 (ii), or construct an explicit blind pair.

**Branch and commit.** `research/506-s50-o7blind-20261220`, based on
`origin/optimal-noisy` at `0ada5dab`; this note, its verifier and the O7
entry update are committed on it (signed), and the branch is pushed to
origin. Not merged into `optimal-noisy` or `main`.

# The middle-index threshold in `h`: the sharp `SQ` maximum and the exact threshold exponent `1/alpha` (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **research note, partial result; the `SQ` threshold exponent is pinned on both sides, the exact threshold is not.** Session 50, 2026-12-21, branch `research/506-s50-o2threshold-20261221`, based on `origin/optimal-noisy` at `aa8cfc02`. Exactly `epsilon = 1/20` symmetric substitution throughout; no other noise rate is considered. No Lean, no manuscript change, no milestone completion.
**`(SUP')` on all of `R2_open`, `(P-complete)` and `(P-sound)` on `R2_open`, `(PSOUND)`, `X8'`, `O2` and milestone 2 remain open; no leaf is upgraded.** This note is **not yet audited**. The support-recovery half `(DET)`/`(MAR)`/guard/`(I)` is not addressed.

This note answers the first item of the packet in
[x10-o2-qs-506.md](x10-o2-qs-506.md) §Ledger ("the exact threshold in `h`")
and of [x10-o2-mid-506-review.md](x10-o2-mid-506-review.md) §Ledger. It
builds on the repaired forms of [x10-o2-mid-506.md](x10-o2-mid-506.md)
(`R-O2M-1..7` in force), [x10-o2-qs-506.md](x10-o2-qs-506.md)
(`R-O2Q-1..10` in force), [x10-o2-agg-506.md](x10-o2-agg-506.md)
(`R-O2A-1..8`), [x10-o2-sup-506.md](x10-o2-sup-506.md) (`R-O2S-1..4`) and
[r2-pos-506.md](r2-pos-506.md) (`R-O2P-1..9`). It does not reopen any
recorded failed approach and does not use the withdrawn fixed-truth
Theorem 4.1 of [x10-o2-qs-506.md](x10-o2-qs-506.md) (`R-O2Q-6`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion finite check:
[`verify_506_x10_o2_threshold.py`](verify_506_x10_o2_threshold.py) (standard
library only; exact `int`/`Fraction` arithmetic; no floating point in any
decision; no randomness; every block fatal; a mutation block requiring real
checks to fail on semantically changed inputs). It checks the block-agreement
formula by exhaustive enumeration, the sharp-maximum lemma on the exact grid
`h = 4^{4^j}`, the algorithm's parameter inequalities at pinned instances,
and the impossibility arithmetic at a pinned instance. It checks no
analytical proof.

## 0. Verdicts, in packet order

| # | Packet item | Verdict |
|---|---|---|
| 1 | The exact threshold in `h` between the subset-query lower bound and the `Q_s = O(1)` positive regime: prove it, or give exact values at a sharp instance | **PARTIAL: the threshold exponent is proved exactly and the threshold is sandwiched up to a polylog; the exact threshold is OPEN.** Lemma 2.1 proves `max_p f_h(p) = Theta(h^{-alpha}/(log_4 h)^{1-alpha})` with explicit constants (`1/8` and `2`), correcting the log power of the recorded calculus sketch. Theorem 3.1 then gives impossibility for every `h >= L^{1/alpha}` at expected cost `c'L`, and Theorem 3.2 gives an `SQ` algorithm of expected cost `O(h^alpha log h)` with success at least `1 - 9e^{-8} - o(1) > 0.99` on the uniform ensemble, which is `O(L)` for every `h^alpha log h = O(L)`. Hence the threshold exponent is exactly `1/alpha = log_4(20/19)^{-1} = 27.0268...`, and the exact threshold satisfies `c_1 (L/log L)^{1/alpha} <= h*(L) <= c_2 L^{1/alpha}` (Theorem 3.4). The polylog factor at `a = 1/alpha` is **OPEN**. |
| 2 | An adaptive/comparison-augmented lower bound for the middle-index step: prove one, or give the exact obstruction | **OBSTRUCTION GIVEN; no adaptive lower bound is proved.** The recorded union-bound proof does not extend to adaptive queries for two exact reasons (Section 5): the query positions are functions of the answers, and past answers reveal letters of other middles that overlap `z*` on fresh positions, so the conditional source-agreement probability is not `(19/20)^{|P|}`. A small exact instance is computed where the conditional probability given a past answer differs from `(19/20)^{|P|}`. In the comparison-augmented model only the recorded counting bound `Omega(L log h/log L)` holds; at `h = L^a` it is `Omega(aL)`, so it does not separate, and no `O(L)` algorithm is known. Both lower bounds remain **OPEN**. |
| 3 | State exactly what is proved and what remains for `O2` | **DELIVERED** in Section 6 and the Ledger. `O2` stays **OPEN**: no branch is constructed, `(P-complete)` and `(P-sound)` on `R2_open` are untouched, and the positive side of the threshold is average-case over the uniform ensemble, not a minimax algorithm. |

Nothing open is called proved. No lower bound for general `O(nL)` word-RAM
algorithms is claimed; every lower bound here is for the subset-query model
`SQ` (Definition 5.1 of [x10-o2-mid-506.md](x10-o2-mid-506.md), repaired by
`R-O2M-4`).

Labels: **proved** is a mathematical argument in this note; **imported
audited** is a statement of a merged note with its recorded audit status;
**computed exact** is a finite exact computation, evidence for the listed
instances only; **computed float** is displayed for orientation only and is
never a decision; **open** means no proof.

## 1. Setting, notation and imports

### 1.1 Benchmark and interfaces (imported audited)

`C_506 = C_506(L)` is the class of primitive circular DNA words `S` of
length `h = |S| >= L` whose own-length `L`-spectrum fibre is a singleton.
Reads are `n` iid oriented uniform-start length-`L` windows of `S`, each
coordinate independently substituted with probability `1/20`:
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`; `q_S` is the one-read law.
`N*(B,L,delta)` is the minimax requirement with a comparator that knows `B`
but not `h` ([composition3-promise-506.md](composition3-promise-506.md) §1,
**imported audited**). Definition V and Definition P are ibid. §3.2,
**imported audited**.

The residual band is `R2 = {S in C_506 : ceil(6L/5) <= h < K}`,
`K = K(L) = ceil(L sqrt(V^L))`, `V = 3307/3136`, and `R2_open = R2 \ (W_band
u H_gamma3)` at `L >= 400` ([r2-open-506.md](r2-open-506.md) §1.2, repaired
form `R1-R4`, **imported audited**). `R2_small = R2_tri^m` is the subclass
with every component of `G_tau` of size at most `3` and diameter at most
`2`, `tau = 8L/25 - 1`, with arbitrary window multiplicities `m_w >= 1`
([r2-sup5-506.md](r2-sup5-506.md) §1.2, [r2-sup3-506.md](r2-sup3-506.md)
§1.1, **imported audited with repairs**).

### 1.2 The middle-index primitive (imported definition)

Fix `L >= 400`, `d = L - 2`. For a circular truth `g` of length `h >= L`,
`z_x = g[x+1..x+L-1)` is the middle of the window `g_x`, `Z = {z_x : x in
Z_h}` is the multiset of middles with multiplicities `c_z`, and for
`1 <= s <= d`, `0 <= i <= d - s`, `u in Sigma^s`,

```
T_i(u) = { z in Z : z[i..i+s) = u },        Q_s = max_{i,u} |T_i(u)|.
```

This is Definition 4.1 of [x10-o2-mid-506.md](x10-o2-mid-506.md) in its
repaired form `R-O2M-1` (**imported**). The two recorded facts are
`Q_s >= |Z|/4^s` and `Q_s` is the cost of one `s`-block lookup in `MIDX-V`.

### 1.3 The subset-query model `SQ` (imported definition, repaired)

`SQ` ([x10-o2-mid-506.md](x10-o2-mid-506.md) §5, Definition 5.1, repaired by
`R-O2M-4`, **imported**): preprocessing sees `Z` at `O(hL)` word-RAM time and
space; the query phase accesses `Z` only through queries `(P,w)`,
`P subseteq [d]`, `w in Sigma^{|P|}`, whose answer is the set of indices
`{x : z_x|_P = w}` and whose cost is `|P|` plus the size of that answer; the
query positions are oblivious (they may depend on the read middle `m` and
public coins, not on the answers); the output is an index in `Z_h`; success
is output `= x*`.

The middle-index lower bound is Theorem 5.3 of
[x10-o2-mid-506.md](x10-o2-mid-506.md) (**imported audited**, `R-O2M-4`):
for a uniformly random circular truth `g` of length `h`, every `SQ`
algorithm of expected total cost `C` has

```
P(success) <= C * max_{0 <= p <= d} (19/20)^p / ( p + (h-1) 4^{-p} ) + 1/h .   (5.3)
```

Its `+1/h` term is the recorded one-line guess term (`R-O2M-4`,
`R-O2Q-6`); it is used as audited.

### 1.4 The uniform-truth ensemble (imported, with a small extension)

Proposition 5.5 of [x10-o2-mid-506.md](x10-o2-mid-506.md) (**imported
audited**) states that for `h = 2^{cL}`, `c < 38/1000`, a uniformly random
circular `g` lies in `C_506 cap R2_small` with probability `1 - psi`,
`psi = O(h 2^{-L} + h^2 4^{-(L-1)} + h^2 2^{-0.58L})`. The same union bounds
give the extension used here: for **every** `L >= 400` and every integer
`h` with `h in R2` (i.e. `ceil(6L/5) <= h < K(L)`), `psi = o(1)`. This is
**proved here** from the two facts `h < L V^{L/2}` (from `h < K(L)`, since
`K(L) = ceil(L V^{L/2})` and `h` is an integer; R-O2T-2) and `V <
4^{1/25}` (Lemma 2.2): then `h^2 4^{-(L-1)} <= L^2 (V/4)^{L-1} 4 -> 0`,
`h^2 2^{-0.58L} <= L^2 2^{-(0.58 - log_2 V)L} -> 0` and `h 2^{-L} -> 0`.
Consequently, for every algorithm and every `h in R2`, the lower bound
(5.3) holds on the conditioned ensemble `g | (C_506 cap R2_small)` up to a
factor `1 + o(1)`:
`P(success | E) <= (P(success) + psi)/(1 - psi)`.

### 1.5 What is not repeated

Recorded failed approaches are not retried: the fixed-point contraction,
the constant-cap mass interface, the two non-search interfaces, the sub-read
branches, the score self-check, the marginal-Eulerian interface, the
Eulerian support step, the A-family exact-window search (inconclusive, not
refuted, `R-O2A-5`), the exact-lookup middle interface, the distance-query
exact normalizer, the capped range-DFS trie, and the fixed-truth averaging
route (`R-O2Q-6`).

## 2. The sharp maximum of the subset-query bound

Throughout, `alpha = log_4(20/19) = ln(20/19)/ln 4 = 0.037000290...` and
`s = log_4 h`, so `h^{-alpha} = 4^{-alpha s}` and `4^{alpha} = 20/19`.
`1/alpha = 27.026814...` (computed float; every decision below uses exact
arithmetic).

**Lemma 2.1 (sharp maximum). [proved]** For `h >= 16` and `d >= floor(log_4 h)`,
`f_h(p) = (19/20)^p/(p + (h-1)4^{-p})` satisfies

```
(1/8) h^{-alpha} s^{alpha-1}
      <= max_{0 <= p <= d, p integer} f_h(p)
      <= 2 h^{-alpha} s^{alpha-1},          s = log_4 h.
```

*Proof.* Write `p = s + q`, `beta = ln(20/19)`, so `(19/20)^p =
h^{-alpha} e^{-beta q}` and `(h-1)4^{-p} >= (h/2) 4^{-s-q} = 4^{-q}/2` for
`h >= 2`. The denominator is at least `s + q + 4^{-q}/2`.
- If `q >= 0`, then the denominator is `>= s` and the numerator is
  `<= h^{-alpha}`, so `f_h <= h^{-alpha} s^{alpha-1}` (as `s >= 1`).
- If `q < 0` and `y = -q <= log_4 s`, then the denominator is
  `>= s - log_4 s >= s/2` (for `s >= 2`, i.e. `h >= 16`), and the numerator is
  `h^{-alpha} e^{beta y} <= h^{-alpha} e^{beta log_4 s} = h^{-alpha}
  s^{alpha}`, so `f_h <= 2 h^{-alpha} s^{alpha-1}`.
- If `q < 0` and `y = -q >= log_4 s`, then `4^y >= s`, the denominator is
  `>= 4^y/2`, and the numerator is `h^{-alpha} 4^{alpha y}`, so
  `f_h <= 2 h^{-alpha} 4^{-(1-alpha)y} <= 2 h^{-alpha}
  4^{-(1-alpha)log_4 s} = 2 h^{-alpha} s^{alpha-1}`.

The lower-bound argument below also needs `s >= 2`. Every `h in R2` has
`h >= 480`, so the lemma covers every use in this note.

R-O2T-1 (audit, 2026-12-21). The lower bound also needs the maximizing `p`
to lie in the range of the maximum: `p = floor(s) - r <= floor(s)`. The side
condition `d >= floor(log_4 h)` is added; every `h in R2` has `s <= d`
(Lemma 2.2), so every use satisfies it. Without it the lower bound is false
(`h = 4^100`, `d = 1`: the maximum is at `p <= 1`, while the claimed lower
bound at `s = 100` is about `8.8 * 10^-6` and the maximum is about `3.8/h`).

Lower bound. Let `r = floor(log_4 s)` and `p = floor(s) - r` (so `p >= 0`;
`p <= d` under `h in R2`, Lemma 2.2). Then `4^r <= s < 4^{r+1}`,
`(19/20)^p >= (19/20)^{s-r-1} = h^{-alpha} (20/19)^{r+1} >=
h^{-alpha} s^{alpha}/4^{alpha}`, and the denominator is at most
`s + h 4^{-s+r+1} = s + 4^{r+1} <= 5s`. Hence
`f_h(p) >= (1/(5*4^{alpha})) h^{-alpha} s^{alpha-1} >= (1/8) h^{-alpha}
s^{alpha-1}` since `5*4^{alpha} = 5*(20/19) < 8`. `[]`

**Lemma 2.2 (`h` versus `L` in `R2`). [proved]** If `L >= 400` and
`h in R2`, then `s = log_4 h <= d = L - 2`. In particular the maximum in
Lemma 2.1 runs over `p <= d`.

*Proof.* `h < K(L) = ceil(L sqrt(V^L))` and `h` is an integer, so
`h < L sqrt(V^L) = L V^{L/2}` with `V = 3307/3136` (R-O2T-2), and
`V < 4^{1/25}` (exact: `3307^25 < 4*3136^25`, checked by the verifier,
Block A). Hence `log_4 h < log_4 L + L/50`. In general `log_4 L + L/50 <
L - 2` for `L >= 400` (the function `L - 2 - L/50 - log_4 L` is increasing
for `L >= 400` and positive at `400`). `[]`

R-O2T-2 (audit, 2026-12-21). The delivered chain wrote `K(L) = L sqrt(V^L)`;
`K` is the ceiling, so `K(L) <= L V^{L/2}` is false in general. The needed
fact `h < L V^{L/2}` follows because `h < ceil(x)` with `h` an integer
implies `h < x`. The same correction is applied in Section 1.4.

**Remark 2.3 (a log-power correction). [proved]** The calculus sketch of
Theorem 5.3 in [x10-o2-mid-506.md](x10-o2-mid-506.md) says the maximum is
`Theta(h^{-alpha}/log_4 h)`, and `R-O2Q-7` records the weaker `2h^{-alpha}`.
Lemma 2.1 gives the correct exponent: the maximum is
`Theta(h^{-alpha}/(log_4 h)^{1-alpha})`. The two differ by a factor
`(log_4 h)^{alpha}`, which is subpolynomial but unbounded. The verifier pins
both constants on the grid `h = 4^{4^j}` where `h^{-alpha}` and `s^{alpha}`
are rational (`(19/20)^{4^j}` and `(20/19)^j`).

## 3. The threshold in `h`

### 3.1 Impossibility above the exponent `1/alpha`

**Theorem 3.1 (impossibility at `h >= L^{1/alpha}`). [proved here from the
imported audited (5.3) and Lemma 2.1]** Let `L >= 400`, `h in R2`,
`C = c' L` with `c' > 0`. Every `SQ` algorithm of expected total cost `C`
on the uniform ensemble conditioned on `C_506 cap R2_small` has

```
P(success) <= 2 c' L h^{-alpha} (log_4 h)^{alpha-1} + 1/h + o(1).
```

If `h >= L^{1/alpha}` then `L h^{-alpha} <= 1`, so

```
P(success) <= 2 c' (log_4 h)^{alpha-1} + o(1)  ->  0.
```

*Proof.* (5.3) is imported audited. The conditioning is Section 1.4
(proved here). Lemma 2.1 bounds the maximum. `[]`

This is an impossibility for the minimax problem, not only for an
algorithm class: the ensemble is contained in `C_506 cap R2_small`, so an
algorithm that succeeded with constant probability on every truth would
contradict the average bound. It is an impossibility for the
middle-index primitive in `SQ`, not for `X8'` as a whole (a branch could use
a different primitive).

### 3.2 An algorithm below the exponent `1/alpha`

**Theorem 3.2 (block-intersection algorithm). [proved]** Let `L >= 400`,
`h in R2`, `p = ceil(log_4(2h))`, `t = ceil(8 (20/19)^p)`, and suppose
`t p <= d = L - 2`. Let `B_0,...,B_{t-1}` be disjoint blocks of `p`
consecutive positions in `[d]`. The `SQ` algorithm that queries
`(B_i, m|_{B_i})` for all `i`, counts one vote per query answer for each
index in it, and outputs an index of maximum vote (uniformly among ties)
has expected cost at most

```
t (p + 2)  =  O(h^alpha log h),
```

and success probability at least `1 - e^{-8}(1+8) - o(1) > 0.99` on the
uniform ensemble (in particular on its conditioning to
`C_506 cap R2_small`), with the `o(1)` as `h -> infinity` and `L/h -> 0`
(which holds for every `h = L^a`, `a > 1`).

*Proof.* Let `A_i` be the answer of query `i`.
*Source votes.* `x* in A_i` iff the read has no substitution on `B_i`, an
event of probability exactly `(19/20)^p`, independent over the disjoint
blocks. Since `p <= log_4(2h) + 1`, `(19/20)^p >= (19/20)(2h)^{-alpha}`,
so with `mu = t(19/20)^p` we have `mu >= 8`. Chernoff gives
`P(Bin(t,(19/20)^p) <= 1) <= e^{-(mu-1)}(1+mu) <= e^{-7} 9 < 0.05`
(R-O2T-3).
*False two-vote blocks.* Let `x != x*`. `Y_x >= 2` implies that for some
`i < j`, `z_x` agrees with `m` on `B_i u B_j`. By the agreement bound of
R-O2T-4 (Section 4), `P(agree on B_i u B_j) <= 2^{-2p}`. There are
`C(t,2) <= t^2/2`
pairs and `h` indices, so

```
P(some x != x* has >= 2 votes) <= h t^2 2^{-2p}/2 <= t^2/4,
```

which is **not** `o(1)` as written. The sharper split of R-O2T-4 is
needed: for `z_x` whose middle does not overlap `z*` (window distance
`>= d`), the agreement probability is exactly `4^{-2p}`, and summing the
`M`-transfer factors over all `x` gives at most `h 4^{-2p} + p^2 2^{-2p}`
(the shifts with a fully active cycle are at most `p^2` and each contributes
at most `2^{-2p}`). Hence

```
P(...) <= C(t,2) (h 4^{-2p} + p^2 2^{-2p})
        <= (t^2/2)(1/(4h) + p^2/(2h)) = o(1),
```

using `4^p >= 2h` and `t = O(h^alpha)`.
*Cost.* For a query, the `M`-transfer split gives
`E|A_i| <= h 4^{-p} + p^2 2^{-p} + (19/20)^p <= 3/2 + o(1)`
(`h 4^{-p} <= 1/2`, `p^2 2^{-p} = o(1)`, `(19/20)^p <= 1`), so the expected
cost is at most `t(p+2)`.
*Success.* The source middle is unique with probability `1-o(1)` (a
`(L-2)`-mer collision has probability at most `h^2 4^{-(L-2)} = o(1)` by
`h < K` and `V < 4`). On that event, with probability at least
`1 - 9e^{-8} - o(1)` `x*` has at least two votes and no other middle has
two, so the output is `x*`. `[]`

R-O2T-3 (audit, 2026-12-21). The delivered display
`e^{-mu/8}(1+mu) <= e^{-7/8}(1+7) < 0.05` is false (`e^{-7/8} * 8 = 3.33...`).
The correct lower-tail bound is
`P(Bin(t,p_s) <= 1) = (1-p_s)^{t-1}(1-p_s+t p_s) <= e^{-(mu-1)}(1+mu)`,
which at `mu >= 8` is at most `9 e^{-7} < 0.05`. Consequently the source has
at least two votes with probability at least `1 - 9e^{-8}`, not `1-o(1)`;
the theorem's stated bound `1 - e^{-8}(1+8) - o(1)` is unchanged, and the
`1-o(1)` phrases in the verdicts, Corollary 3.3 and the ledger are corrected
to `1 - 9e^{-8} - o(1) > 0.99`.

R-O2T-4 (audit, 2026-12-21). `P(agree on P) <= 2^{-|P|}` is **not** Lemma
4.1: Lemma 4.1 bounds `E prod_{p in P} K(z_x[p],m[p])`, and since
`K <= 19/20` that gives only `P(agree) <= (20/19)^{|P|} 2^{-|P|}`. The direct
argument sums `m` first: `P(agree on P) = E prod_{p in P}
M(g[y_p], g[y_p+Delta])` with `y_p = x+1+p` and
`M = (15/16) I + (1/80) J`. On a shift cycle `M J = J M = (79/80) J` and
`trace J = 4`, so the cycle factors are `(79/320)^k` for `0 < k < n`, `1`
for `k = 0`, and `((79/80)^n + 3(15/16)^n)/4^n <= 2^{-n}` for `k = n`; each
is at most `2^{-k}`, hence `P(agree) <= 2^{-|P|}`. The audit verifier
(Block E) checks the `M`-transfer formula against exhaustive enumeration.

R-O2T-5 (audit, 2026-12-21). The union over the `C(t,2)` block pairs was
dropped from the delivered display; it must be kept, and the sum over the
overlapping middles is `p^2 2^{-2p}`, not `2d 2^{-2p}`. With `2d 2^{-2p}`
and the pair factor the bound would be `(t^2/2) d/h = L^{1-a(1-2alpha)}` at
`h = L^a`, which is not `o(1)` for `a < 1/(1-2alpha) = 1.080...`; the
`M`-transfer sum over shifts is smaller and gives `o(1)` as displayed.

R-O2T-6 (audit, 2026-12-21). The delivered answer-size equality
`(h-1)4^{-p} + (19/20)^p` is not exact for the at most `2d` middles
overlapping `z*`; the `M`-transfer split gives the displayed upper bound
`3/2 + o(1)`, and hence the expected cost `t(p+2)`.

**Corollary 3.3 (threshold exponent). [proved]** For `h = L^a`:
1. if `a < 1/alpha` and `L` is sufficiently large (so `h in R2` and the
   algorithm's cost is at most `L`), the algorithm of Theorem 3.2 has
   expected cost `O(L)` and success at least `1 - 9e^{-8} - o(1) > 0.99`;
2. if `a >= 1/alpha` and `h in R2`, every `SQ` algorithm of expected cost
   `c'L` has success `-> 0` (Theorem 3.1).

Hence the threshold exponent is exactly `1/alpha`: constant success at
linear cost is possible for `a < 1/alpha` and impossible for `a >= 1/alpha`.

*Proof.* Item 1: `h^alpha log h = L^{a alpha} log L = o(L)` since
`a alpha < 1`; also `t p = O(h^alpha log h) = o(L) <= d`. Item 2 is
Theorem 3.1. `[]`

### 3.4 The exact threshold, sandwiched

Define, for `L >= 400`,

```
h*(L) = max { h in R2 : some SQ algorithm of expected cost <= L
             has success >= 1/2 on the uniform ensemble conditioned
             on C_506 cap R2_small }.
```

**Theorem 3.4 (sandwich). [proved]** There are constants `c_1, c_2 > 0`
and `L_0` such that for every `L >= L_0`,

```
c_1 (L / log L)^{1/alpha}  <=  h*(L)  <=  c_2 L^{1/alpha}.
```

*Proof.* Upper: at `h = L^{1/alpha}` (in `R2` for large `L`) Theorem 3.1
with `C = L` gives success at most `2 (log_4 h)^{alpha-1} + o(1) < 1/2`.
Lower: take `h` with `h^alpha log_4 h <= L/512`. The algorithm of Theorem 3.2
has cost `t(p+2) <= 8(20/19)(2h)^alpha (log_4(2h)+3) <= L/4 <= d` for
large `L` and succeeds with probability `> 0.99`. Such `h` include
`floor((L/(2^14 log_4 L))^{1/alpha})` (R-O2T-7). `[]`

R-O2T-7 (audit, 2026-12-21). The delivered witness
`floor((L/(256 log L))^{1/alpha})` does **not** satisfy
`h^alpha log h <= L/64`: with `log` base `4` and `h^alpha = L/(256 log_4 L)`
it gives `h^alpha log_4 h ~ L/(256 alpha)`, about `6.8` times `L/64`. With
the constant `2^14` both displays hold: `2^14 alpha > 512`, and
`8(20/19)^2 2^alpha (9/2) < 128 = 512/4`, so the cost is below `L/4`. The
theorem statement is unchanged.

**Remark 3.5 (what the sandwich does not decide). [open]** The polylog
factor is **not** decided: `h*(L)` lies between
`c_1 (L/log L)^{1/alpha}` and `c_2 L^{1/alpha}`. Theorem 3.2 costs
`h^alpha log h`, a factor `(log h)^{2-alpha}` above the scale
`h^alpha/(log h)^{1-alpha}` of the lower bound; the audited lower bound (5.3) counts an index in
an answer, not identification, so it is not known to be tight. The threshold is also only for the uniform ensemble and
the query-only model: the worst-case/minimax version is **open**, because
`Q_s` is unbounded on `R2_small` (Theorem 3.2 of
[x10-o2-qs-506.md](x10-o2-qs-506.md)) and the bucket sizes of any fixed
block can be huge on an adversarial truth (the algorithm's cost is
average-case).

## 4. The block-agreement lemma

**Lemma 4.1 (transfer matrix). [proved]** Fix `h >= L >= 2`, `d = L - 2`,
`x != x*` in `Z_h`, `P subseteq [d]`, and `Delta = x* - x mod h`. Let `g`
be a uniform circular word of length `h` and `m` the noisy read middle of
`z* = g[x*+1..x*+d)`. Decompose `Z_h` into the cycles of the shift
`y -> y + Delta`; a cycle has length `n`, and its `k` **active edges** are
the `y` in `T = x + 1 + P` (after summing the read noise, the edge
`{y, y+Delta}` carries the factor `(K^2)(g[y], g[y+Delta])`). Then

```
E[ prod_{p in P} K(z_x[p], m[p]) ] = prod over cycles zeta(n,k)/4^n,
zeta(n,k) = 4^{n-k}  if 0 < k < n,
          = 4^n      if k = 0,
          = 1 + 3(196/225)^n  if k = n.
```

Consequently the expectation is at most `2^{-|P|}`, and it equals
`4^{-|P|}` when no cycle is fully active (`k < n` for every cycle).

*Proof.* For one position the factor is `K(z_x[p], m[p])` with
`K(a,b) = 19/20` if `a = b` and `1/60` otherwise, and `m[p]` is a noisy copy
of `z*[p]`. Summing over the noise `m[p]` gives the two-step matrix
`K^2(g[y], g[y+Delta])`, `K^2 = (196/225) I + (29/900) J`
(eigenvalues `1` on the all-ones vector and `196/225` on its complement).
Summing over `g` factorizes over the shift cycles. On one cycle of length
`n`, the sum is `tr(prod M_e)` with `M_e = K^2` on active edges and `M_e = J`
(all-ones) on inactive ones. Since `J^2 = 4J` and `J K^2 = K^2 J = J`, a
product with `j >= 1` inactive edges and at least one active edge equals
`4^{j-1} J`, with trace `4^j`; with no active edge it is `4^{n-1} J`, trace
`4^n`; with all edges active it is `(K^2)^n`, trace `1 + 3(196/225)^n`.
Dividing by
`4^h = prod 4^n` gives the formula. For the bound: the `k = n` factor is
`(1 + 3(196/225)^n)/4^n <= 4/4^n <= 2^{-n}` for `n >= 2` (a cycle of length
`1` means `Delta = 0`, impossible as `x != x*`), and the other factors are
`4^{-k} <= 2^{-k}` or `1`; the product is at most `2^{-sum k} = 2^{-|P|}`.
The exact `4^{-|P|}` case is immediate from the formula. `[]`

**Corollary 4.2 (non-overlapping middles). [proved]** If the two middles
`z_x` and `z*` share no `g` coordinate (window distance at least `d`), then
`E[prod_p K(z_x[p], m[p])] = 4^{-|P|}` exactly. Indeed, with
`Delta = x* - x`, every active edge joins a coordinate of `x+1+P` to one of
`x*+1+P`; the two sets are disjoint, so no shift cycle can be fully active
(every cycle that meets an active edge has a vertex in `x*+1+P`, where the
edge is inactive), and Lemma 4.1 gives `4^{-|P|}`.

**Remark 4.3 (the bound `2^{-p}` is attained). [computed exact]** At
`h = 6`, `x = 0`, `x* = 3`, `Delta = 3`, `P = {0,3}` (so `T = {1,4}`
and the cycle `{1,4}` of the shift by `3` is fully active) the formula gives
`(165873/50625) * 16 * 16 / 4^6 = 55291/270000 = 0.2047...` against
`4^{-2} = 1/16`; the bound `2^{-2} = 1/4` is approached. The verifier recomputes this
exactly by enumerating all `4^6` words (Block E). This is why the exact
identity `4^{-|P|}` cannot be used for every middle, and why the split in
Theorem 3.2 is needed.

## 5. Adaptive and comparison-augmented models

**Definition 5.1 (adaptive `SQ`).** As Definition 5.1 of
[x10-o2-mid-506.md](x10-o2-mid-506.md) except that `P_i` may depend on the
answers `A_1,...,A_{i-1}` as well as on `m` and public coins.

**The exact obstruction to the recorded proof. [proved]**
1. The ratio step uses the unconditional pair
   `(P(x* in A_i), E[cost_i])` with `P_i` fixed before the answer is seen.
   For adaptive queries `P_i` is a function of the past answers, so the
   step needs the conditional pair `(P(hit | past), E[cost_i | past])`;
   neither equals the unconditional one (item 2 and the instance below).
2. Past answers reveal letters of other middles `z_x`; a middle
   `z_x|_{P_j}` revealed at `P_j` overlaps `z*` on a fresh position `p in
   P_i` whenever `x+1+P_j` meets `x*+1+p`. The posterior of `z*` on fresh
   positions is therefore not the unconditional read posterior. A past
   miss also conditions `z*|_{P_j}` to differ from `m|_{P_j}`.

A small exact instance of the second effect (computed exact in the
verifier, Block F, by enumerating the `4^8` words and the noise): `h = 8`,
`L = 4`, `x* = 0`, `m = AC`, past query `P = {0}`, fresh `P' = {1}`.
Unconditionally `P(x* in A') = 19/20` and `E|A'| = 37/15`. Given the past
answer `A = {0}`, both are larger: `P(x* in A' | A) = 57/59` and
`E|A'| = 175/59`. Given `A = {0,1}`, both are smaller:
`P(x* in A' | A) = 0` and `E|A'| = 2`. So neither the hit probability nor
the answer-size term is the unconditional one, in either direction. This is
an obstruction to the proof, not a lower bound.

**Comparison-augmented model. [open]** If a query may ask
`d(m,z_x)` for a chosen index `x` at cost `O(L)` (a "comparison"), then the
counting bound of [x10-o2-mid-506.md](x10-o2-mid-506.md) §6 item 4 gives
`Omega(log h/log L)` queries, i.e. `Omega(L log h/log L)` time; at
`h = L^a` this is `Omega(aL)`, which does not separate from `O(L)`. The
subset-query lower bound does not transfer to this stronger model, and no
`O(L)` algorithm is known: `d(m,z_x)` is `2`-Lipschitz along `x`
(`|d(m,z_x) - d(m,z_{x+1})| <= 2`), but a large value at `x` only forces the
minimum to be at distance at least `v/2`, so `O(1)` comparisons do not
locate `x*`; a matching lower or upper bound is **open**.

## 6. What remains, exactly

1. **The polylog factor of the threshold.** `h*(L)` is between
   `c_1(L/log L)^{1/alpha}` and `c_2 L^{1/alpha}`; which power of `log L`
   is correct is **open** (Remark 3.5). Closing it needs either a
   lower bound that counts identification (not only membership in an
   answer) or a better positive algorithm.
2. **Worst case and the minimax target.** The positive side is
   average-case over the uniform ensemble. `Q_s` is unbounded on
   `R2_small`, and no `O(L)`-cost algorithm is known for profiles with
   large `Q_s`; the minimax version of the threshold is **open**.
3. **Adaptive subset queries.** No lower bound; Section 5 records the two
   exact reasons the oblivious proof fails.
4. **Comparison-augmented and distance-query models.** Only the counting
   bound; both directions **open**.
5. **The branch.** `(SUP')` on `R2_open`, `(P-complete)`, `(P-sound)`,
   support recovery `(DET)`/`(MAR)`/guard/`(I)`, `X8'` and `O2` remain
   **open**. This note constructs no branch.

## 7. What is proved, imported, finite, open

**Proved here.** Lemma 2.1 (sharp maximum, constants `1/8` and `2` for
`s >= 2`); Lemma 2.2 (`h` versus `L` in `R2`); the extension of the ensemble
to every `h in R2` (Section 1.4); Theorem 3.1 (impossibility above the
exponent); Theorem 3.2 (block-intersection algorithm); Corollary 3.3
(threshold exponent); Theorem 3.4 (sandwich); Lemma 4.1 (transfer matrix);
Corollary 4.2; the obstruction statements of Section 5.

**Imported audited (or at the recorded repaired scope).** The benchmark,
`C_506`, `R2`, `K`, `N*` and Definitions V/P (composition3 §1, §3.2);
`R2_small` and `G_tau` (r2-sup3 §1.1, r2-sup5 §1.2); the middle profile,
`Q_s`, the `SQ` model and Theorem 5.3 (x10-o2-mid, `R-O2M-1..7`); the
`Q_s` unboundedness and the withdrawn fixed-truth theorem
(x10-o2-qs, `R-O2Q-1..10`); the Eulerian structure (x10-o2-sup,
`R-O2S-1..4`).

**Finite computations (evidence for the listed instances only).**
[`verify_506_x10_o2_threshold.py`](verify_506_x10_o2_threshold.py)
(`1081` exact checks): Block A the exact constants (`V < 4^{1/25}`,
`alpha` bracket); Block B the sharp maximum on `h = 4^{4^j}`; Block C the
positive instances (`h in R2`, `p`, `t`, `t p <= L`, source mean,
false-intersection bound); Block D the impossibility instance
(`h in R2`, `h >= L^{1/alpha}`, lower-bound value below `1/2`); Block E the
transfer-matrix formula by exhaustive enumeration including the full-cycle
case `55291/270000`; Block F the conditional-probability obstruction; Block G
mutations.

**Open.** The polylog factor of the threshold; the minimax/worst-case
threshold; adaptive subset queries; comparison-augmented queries; the
fixed-truth subset-query lower bound; support recovery; `(SUP')` on
`R2_open`; `(P-complete)` and `(P-sound)` on `R2_open`; `(PSOUND)`; `X8'`;
`O2`; milestone 2.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_o2_threshold.py` (standard library
only; `int`/`Fraction`; no floating point in any decision; no randomness;
every block fatal; a mutation block). Blocks:

* **A.** Exact constants: `3307^25 < 4*3136^25`; `(20/19)^1000 > 4^37` and
  `(20/19)^100000 < 4^3701` (so `37/1000 < alpha < 3701/100000`).
* **B.** The sharp maximum at `h = 4^{4^j}`, `j = 1..5`: compute
  `max_p f_h(p)` exactly and check
  `(1/8)(19/20)^{4^j}(20/19)^j/4^j <= max <= 2(19/20)^{4^j}(20/19)^j/4^j`.
* **C.** Positive instances `(L,h)`: `h in R2` (`h >= 6L/5`,
  `h^2 * 3136^L < L^2 * 3307^L`), `p = ceil(log_4(2h))` pinned by
  `4^{p-1} < 2h <= 4^p`, `t = ceil(8(20/19)^p)`, `t p <= L-2`,
  `t(19/20)^p >= 8`, and `h 4^{-2p} + 2(L-2) 2^{-2p} < 1/100`.
* **D.** Impossibility instance `L = 10^6`, `h = 4^{1024}`:
  `h in R2`, `h >= L^{1/alpha}` (checked as `20^{1024} > L 19^{1024}`),
  and `2L(19/20)^{1024}(20/19)^5/1024 + 1/h < 1/2`.
* **E.** The transfer-matrix formula by exhaustive enumeration over all
  `4^h` words for `h = 5, 6` and selected `(x, x*, P)`, including the
  full-cycle case `h = 6`, `x = 0`, `x* = 3`, `P = {0,3}` with exact value
  `55291/270000`, and a no-full-cycle case with exact value `4^{-|P|}`.
* **F.** The conditional-probability obstruction at `h = 8`, `L = 4`.
* **G.** Mutations, each required to fail a named check.

## Ledger

**Question.** At exactly `epsilon = 1/20`, under the #506 scope lock, in the
`O2`/`E13` setting: where is the exact threshold in `h` between the
subset-query lower bound and the `Q_s = O(1)` positive regime of the
middle-index step, and is there an adaptive/comparison-augmented lower
bound beyond the recorded search?

**Result.** The maximum of the audited subset-query bound is exactly
`Theta(h^{-alpha}/(log_4 h)^{1-alpha})`, `alpha = log_4(20/19)` (Lemma
2.1; this corrects the log power of the recorded calculus sketch and
strengthens `R-O2Q-7`). Consequently no `SQ` algorithm of expected cost
`c'L` succeeds with constant probability for `h >= L^{1/alpha}` (Theorem
3.1), while a block-intersection algorithm has expected cost
`O(h^alpha log h)` and success at least `1 - 9e^{-8} - o(1) > 0.99` on the
uniform ensemble (Theorem 3.2), which is `O(L)` for `h^alpha log h = O(L)`. Hence the threshold
exponent is exactly `1/alpha = 27.0268...` (Corollary 3.3), and the exact
threshold is sandwiched: `c_1(L/log L)^{1/alpha} <= h*(L) <=
c_2 L^{1/alpha}` (Theorem 3.4). The polylog factor is **OPEN**. No adaptive
lower bound is proved: Section 5 gives the exact obstruction to the
recorded union-bound proof. In the comparison-augmented model only the
counting bound `Omega(L log h/log L)` is recorded, which does not separate
at `h = L^a`. `O2` stays **OPEN** and no leaf is upgraded.

**Epistemic class.** Proved here: the sharp maximum, the threshold
theorems in `SQ` on the ensemble, the transfer-matrix lemma, and the
obstruction statements. Imported audited: the benchmark and definitions,
`R2_small`, `SQ`, Theorem 5.3, `Q_s` unboundedness. Computed exact: the
verifier's pinned instances. Open: the polylog factor, the minimax
threshold, adaptive and comparison-augmented lower bounds, the branch. No
general `O(nL)` lower bound is claimed.

**Assumptions.** Exactly `epsilon = 1/20` symmetric substitution; the scope
lock; `L >= 400` for the `R2` statements; the subset-query model with
query-only access (`R-O2M-4`); the uniform-truth ensemble for the positive
side; `Q_s` as defined.

**Evidence.** [`verify_506_x10_o2_threshold.py`](verify_506_x10_o2_threshold.py)
(`1081` exact checks, every block fatal, mutation block); the proofs of
Sections 2-5; the imported audited statements of Section 1.

**Failed approaches.** New in this note: the exact per-middle identity
`4^{-p}` fails when a shift cycle is fully active (Remark 4.3), so the
first vote-intersection analysis with the crude `2^{-p}` bound for every
middle is not enough and the overlap split is needed; the recorded adaptive
union-bound proof does not extend (Section 5). Not repeated: the
fixed-point contraction, the constant-cap mass interface, the two
non-search interfaces, the sub-read branches, the score self-check, the
marginal-Eulerian interface, the Eulerian support step, the A-family
exact-window search (inconclusive), the exact-lookup middle interface, the
distance-query exact normalizer, the capped range-DFS trie, and the
fixed-truth averaging route.

**Recommended next packet.** (a) Close the polylog factor of `h*(L)`: an
identification-based lower bound (Yao on the uniform ensemble with the
exact posterior over candidate sets) or an improved algorithm reaching
`h^alpha (log h)^{1-alpha}`. (b) An adaptive `SQ` lower bound, or an
adaptive algorithm beating `h^alpha log h`; (c) a comparison-augmented
algorithm or lower bound at `h = L^a`; (d) the support-recovery half
`(DET)`/`(MAR)`/guard/`(I)`, which is untouched here.

**Branch and commit.** `research/506-s50-o2threshold-20261221`, based on
`origin/optimal-noisy` at `aa8cfc02`; see the tip commit for this note and
the verifier.

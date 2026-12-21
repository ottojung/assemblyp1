# The exact constant of `h*(L)`: the exact sharp maximum and the two-sided constant window (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **research note, partial result; the exact constant of `h*(L)` is not
proved.** Session 50, 2026-12-21, branch
`research/506-s50-o2constant-20261221`, based on `origin/optimal-noisy` at
`125ad215`. Exactly `epsilon = 1/20` symmetric substitution throughout; no
other noise rate is considered. No Lean, no manuscript change, no milestone
completion.
**`(SUP')` on all of `R2_open`, `(P-complete)` and `(P-sound)` on `R2_open`,
`(PSOUND)`, `X8'`, `O2` and milestone 2 remain open; no leaf is upgraded.**
This note is **not yet audited**. The support-recovery half
`(DET)`/`(MAR)`/guard/`(I)` is not addressed.

This note works the recommended next packet (a) of
[x10-o2-polylog-506.md](x10-o2-polylog-506.md) §Ledger, in the repaired form
`R-O2PL-1..5` of [x10-o2-polylog-506-review.md](x10-o2-polylog-506-review.md):
the exact constant of `h*(L)`. It builds on the repaired forms of
[x10-o2-threshold-506.md](x10-o2-threshold-506.md) (`R-O2T-1..9` in force),
[x10-o2-qs-506.md](x10-o2-qs-506.md) (`R-O2Q-1..10` in force),
[x10-o2-mid-506.md](x10-o2-mid-506.md) (`R-O2M-1..7` in force),
[x10-o2-agg-506.md](x10-o2-agg-506.md) (`R-O2A-1..8` in force),
[x10-o2-sup-506.md](x10-o2-sup-506.md) (`R-O2S-1..4` in force),
[x10-o2-win-506.md](x10-o2-win-506.md) (`R-O2W-1..8` in force) and
[r2-pos-506.md](r2-pos-506.md) (`R-O2P-1..9` in force). It does not reopen any
recorded failed approach and does not use the withdrawn fixed-truth Theorem
4.1 of [x10-o2-qs-506.md](x10-o2-qs-506.md) (`R-O2Q-6`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion finite check:
[`verify_506_x10_o2_constant.py`](verify_506_x10_o2_constant.py) (standard
library only; exact `int`/`Fraction` arithmetic; every irrational constant
enters only through certified rational intervals with exact remainder
bounds; no floating point in any decision; no randomness; every block fatal;
the total count is pinned; a mutation block requires real checks to fail on
semantically changed inputs). It checks finite instances and exact
arithmetic only; it checks no analytical proof of this note.

## 0. Verdicts, in packet order

| # | Packet item | Verdict |
|---|---|---|
| 1 | The exact constant of `h*(L)`: prove it (both directions) with exact constants, or give the exact obstruction | **NOT PROVED; the constant is narrowed to a proved two-sided window.** The exact asymptotic constant of the sharp maximum is proved: `max_p f_h(p) = (phi* + o(1)) h^{-alpha} (log_4 h)^{alpha-1}` with `phi* = (1-alpha)^{1-alpha} alpha^alpha` (Theorem 2.2), replacing the audited constants `1/8` and `2` of `R-O2T-1` by the exact value. The algorithm's constant is improved from `57` to `mu0 = 1.6783...`, the exact root of `1 - e^{-mu}(1+mu) = 1/2` (Theorem 3.1), and is optimal up to `o(1)` in the single-scale vote family (Theorem 4.3, `R-O2C-5`). The lower-bound constant is improved from `1/2` to `ln 2 = 0.6931...` (Theorem 3.2), which is the exact limit of the hit-based route (Theorem 4.4). Hence the constant `c(L) = h*(L)^alpha (log_4 h*(L))^{1-alpha}/L` satisfies `liminf c >= phi*/mu0 > 0.508` and `limsup c <= phi*/ln 2 < 1.233` (Theorem 3.3), a factor `mu0/ln 2 = 2.42...` window. The exact constant is **OPEN**: closing it needs an identification-based lower bound or a better algorithm (Section 4.4). |
| 2 | If that fails, the minimax/worst-case threshold | **NOT ATTEMPTED, per the packet's stop rule** (item 1 produced a documented obstruction). It remains as recorded: `Q_s` is unbounded on `R2_small` (`R-O2Q-1..4`, `R-O2Q-8`) and no `O(L)` minimax algorithm is known; see [x10-o2-polylog-506.md](x10-o2-polylog-506.md) Remark 3.4. |
| 3 | State exactly what is proved and what remains for `O2` | **DELIVERED** in Section 5 and the Ledger. `O2` stays **OPEN**: no branch is constructed, `(P-complete)` and `(P-sound)` on `R2_open` are untouched, and everything here is the `SQ` subset-query model on the uniform-truth ensemble, not the minimax threshold. |

Nothing open is called proved. No lower bound for general `O(nL)` word-RAM
algorithms is claimed; the lower bound used is the audited subset-query bound
of [x10-o2-mid-506.md](x10-o2-mid-506.md) Theorem 5.3, in the query-only model
of its Definition 5.1 (`R-O2M-4`).

Labels: **proved** is a mathematical argument in this note; **imported
audited** is a statement of a merged note with its recorded audit status;
**computed exact** is a finite exact computation, evidence for the listed
instances only; **computed float** is displayed for orientation only and is
never a decision; **open** means no proof.

## 1. Setting, notation and imports

### 1.1 Benchmark and interfaces (imported audited)

`C_506 = C_506(L)` is the class of primitive circular DNA words `S` of length
`h = |S| >= L` whose own-length `L`-spectrum fibre is a singleton. Reads are
`n` iid oriented uniform-start length-`L` windows of `S`, each coordinate
independently substituted with probability `1/20`: `K(a,a) = 19/20`,
`K(a,b) = 1/60` for `a != b`; `q_S` is the one-read law. `N*(B,L,delta)` is
the minimax requirement with a comparator that knows `B` but not `h`
([composition3-promise-506.md](composition3-promise-506.md) §1, **imported
audited**). Definition V and Definition P are ibid. §3.2, **imported
audited**.

`R2 = {S in C_506 : ceil(6L/5) <= h < K}`, `K = K(L) = ceil(L sqrt(V^L))`,
`V = 3307/3136`, and `R2_open = R2 \ (W_band u H_gamma3)` at `L >= 400`
([r2-open-506.md](r2-open-506.md) §1.2, repaired form `R1-R4`, **imported
audited**). `R2_small = R2_tri^m` is the subclass with every component of
`G_tau` of size at most `3` and diameter at most `2`,
`tau = 8L/25 - 1`, with arbitrary window multiplicities `m_w >= 1`
([r2-sup5-506.md](r2-sup5-506.md) §1.2, [r2-sup3-506.md](r2-sup3-506.md)
§1.1, **imported audited with repairs**).

### 1.2 The subset-query model and the audited lower bound (imported audited)

`SQ` ([x10-o2-mid-506.md](x10-o2-mid-506.md) §5, Definition 5.1, repaired by
`R-O2M-4`, **imported audited**): preprocessing sees the middle profile `Z` at
`O(hL)` word-RAM time and space; the query phase accesses `Z` only through
queries `(P,w)`, `P subseteq [d]`, `d = L - 2`, `w in Sigma^{|P|}`, whose answer
is the set of indices `{x : z_x|_P = w}` and whose cost is `|P|` plus the size
of that answer; the query positions are oblivious (they may depend on the read
middle `m` and public coins, not on the answers); the output is an index in
`Z_h`; success is output `= x*`.

The lower bound is Theorem 5.3 of [x10-o2-mid-506.md](x10-o2-mid-506.md)
(**imported audited**, `R-O2M-4`; its `+1/h` guess term is used as audited,
`R-O2Q-6`): for a uniformly random circular truth `g` of length `h`, every `SQ`
algorithm of expected total cost `C` has

```
P(success) <= C * max_{0 <= p <= d} (19/20)^p / ( p + (h-1) 4^{-p} ) + 1/h .   (5.3)
```

Throughout, `alpha = log_4(20/19)`, `s = log_4 h`, `h in R2`, `L >= 400`, and

```
f_h(p) = (19/20)^p / ( p + (h-1) 4^{-p} ),        M(h) = max_{0 <= p <= d} f_h(p).
```

The audited sharp maximum is Lemma 2.1 of
[x10-o2-threshold-506.md](x10-o2-threshold-506.md) (repaired by `R-O2T-1`,
**imported audited**): for `h >= 16` and `d >= floor(log_4 h)`,
`(1/8) h^{-alpha} s^{alpha-1} <= M(h) <= 2 h^{-alpha} s^{alpha-1}`. Its side
condition `d >= floor(log_4 h)` holds for every `h in R2` (Lemma 2.2 there,
`R-O2T-2`). The consequent impossibility (Theorem 3.1 there, **imported
audited**) and the sandwich `c_1 (L/log L)^{1/alpha} <= h*(L) <= c_2
L^{1/alpha}` (Theorem 3.4 there, repaired by `R-O2T-7`, **imported audited**)
are used at their repaired scope.

`h*(L)` is Definition 3.1 of [x10-o2-polylog-506.md](x10-o2-polylog-506.md)
(**imported definition**), for `L >= 400`:

```
h*(L) = max { h in R2 : some SQ algorithm of expected cost <= L
             has success >= 1/2 on the uniform ensemble conditioned
             on C_506 cap R2_small }.
```

### 1.3 What is not repeated

Recorded failed approaches are not retried: the fixed-point contraction, the
constant-cap mass interface, the two non-search interfaces, the sub-read
branches, the score self-check, the marginal-Eulerian interface, the Eulerian
support step, the A-family exact-window search (inconclusive, not refuted,
`R-O2A-5`), the exact-lookup middle interface, the distance-query exact
normalizer, the capped range-DFS trie, the fixed-truth averaging route
(`R-O2Q-6`) and the adaptive union-bound route
([x10-o2-threshold-506.md](x10-o2-threshold-506.md) §5). The withdrawn
fixed-truth Theorem 4.1 of [x10-o2-qs-506.md](x10-o2-qs-506.md) is not used
(`R-O2Q-6`).

## 2. The exact sharp maximum

### 2.1 The exact constant

**Definition 2.1.** `phi(c) = 4^{-alpha c}/(1+4^{-c})` for real `c`, and
`phi* = max_c phi(c)`.

**Lemma 2.1 (the exact maximum of `phi`). [proved]** `phi` is maximized at
`4^{-c*} = alpha/(1-alpha)` and

```
phi* = phi(c*) = (1-alpha)^{1-alpha} alpha^alpha .
```

Moreover `c* = log_4((1-alpha)/alpha)` satisfies `47/20 < c* < 12/5`, and
`phi(c) <= 0.854` for every integer `c >= 0`.

*Proof.* Put `y = 4^{-c}`, so `phi = y^alpha/(1+y)`. Differentiating,
`alpha y^{alpha-1}(1+y) - y^alpha = 0` gives `y = alpha/(1-alpha)`, and
`phi = (alpha/(1-alpha))^alpha (1-alpha) = alpha^alpha (1-alpha)^{1-alpha}`.
The second derivative is negative there (the function tends to `0` at
`y -> 0` and `y -> infinity` for `0 < alpha < 1`), so it is the maximum.
`alpha in (1/28,1/27)` gives `alpha/(1-alpha) in (1/27,1/26)`, so
`4^{c*} in (26,27)`; `4^{47/20} < 26` and `4^{12/5} > 27` are exact integer
statements, hence `47/20 < c* < 12/5`. The integer values are exact
rationals `phi(c) = (19/20)^c/(1+4^{-c})` because `4^{-alpha c} =
(19/20)^c` for integer `c`. `[]`

Computed exact (verifier Block A, with `alpha` bracketed by
`1000/27027 < alpha < 1001/27027` and certified series bounds for the
transcendental powers): `0.853 < phi* < 0.854`; in particular
`phi* = 0.8536...` (computed float, orientation only).

### 2.2 The sharp maximum of the subset-query bound

**Theorem 2.2 (exact sharp maximum). [proved]** There is an absolute
constant `C_A` such that for `h >= 4^16`, `s = log_4 h` and
`d >= floor(log_4 h)`:

```
| M(h) - phi* h^{-alpha} s^{alpha-1} |  <=  C_A h^{-alpha} s^{alpha-1} (log_4 s)/s .
```

Consequently `M(h) = (phi* + o(1)) h^{-alpha} s^{alpha-1}`; this replaces the
constants `1/8` and `2` of the audited `R-O2T-1` by their exact common value.
The same holds for the maximum over integer `p`, up to the factor
`(1 - O(1/s))`: the integer maximizer has `|p - (s - log_4 s + c*)| = O(1)`.

*Proof.* Write `p = s - log_4 s + c` with `c` real. Since `4^{-alpha p} =
h^{-alpha} s^{alpha} 4^{-alpha c}` and `(h-1)4^{-p} = s 4^{-c}(1-1/h)`,

```
p + (h-1)4^{-p} = s[ 1 + 4^{-c} + R_0(c,s) ],
R_0(c,s) = (c - log_4 s)/s - 4^{-c}/h .
```

Hence

```
f_h(p) = h^{-alpha} s^{alpha-1} * phi(c) / (1 + R(c,s)),
R(c,s) = R_0(c,s)/(1+4^{-c}) .
```

The admissible range of `c` contains `[-C_0,C_0]` for every fixed `C_0` once
`s >= C_0 + log_4 s` (`p >= 0`) and `d >= s + C_0` (`p <= d`; Lemma 2.2 of the
threshold note gives `s <= d`, and in `R2` with `L >= 400` in fact
`d = L - 2 >= s + 10`, since `s < log_4 L + L/50` and
`L - 2 - L/50 - log_4 L` is increasing at `L = 400`). For `|c| <= C_0`, `|R| <= (C_0 + log_4 s)/s + 1/h`, so
`(1+R)^{-1} = 1 + O((C_0 + log_4 s)/s)` uniformly. For `c >= C_0`,
`phi(c) <= 4^{-alpha C_0}`; for `c <= -C_0`, `phi(c) <= 4^{-(1-alpha)C_0}`.
With `C_0 = 10` both are at most `0.6 < phi*`. Combining the three regions
gives the display. Finally, `c -> phi(c)` is smooth with `phi' = O(phi)`, so
moving to the nearest integer changes the value by a factor `1 - O(1)`; the
maximizer of the perturbed function is within `O(1)` of `c*` because the
second derivative of `log phi` at `c*` is negative with magnitude bounded
away from `0` and the perturbation has derivative `O(log s/s)`. `[]`

R-O2C-1 (audit, 2026-12-21). The proof needs `d >= s + C_0` for the range of
`c` (the delivered `d >= s` does not give `p = s - log_4 s + c <= d` once
`log_4 s > C_0`); it holds in every use (`h in R2`, `L >= 400`, `C_0 = 10`).
The delivered "the curvature of `log phi` at `c*` is positive" has the wrong
sign: `c*` is a maximum of `log phi`, so its second derivative there is
negative; only its magnitude is bounded away from `0`.

R-C-1 (own note, 2026-12-21). The error is `O((log s)/s)`, not `O(1/s)`:
the perturbation `R` carries the term `log_4 s/s`, whose derivative shifts
the maximizer by `O(log s/s)` and the value by the same order. The constant
`phi*` is exact; only the rate is `O(log s/s)`.

## 3. The constant of `h*(L)`

### 3.1 An algorithm with the exact single-scale constant

Throughout this section `q_i = (19/20)^{p_i}` for a query of block length
`p_i`, `mu = sum_i q_i`, and `mu0` is the unique positive root of

```
1 - e^{-mu0}(1+mu0) = 1/2,           mu0 = 1.67834...         (3.1)
```

**Definition 3.1 (`OPT-BLK`).** Let `p` be an integer maximizing `f_h` over
`[0,d]`, `t = ceil(mu0 (20/19)^p)`, and let `B_0,...,B_{t-1}` be disjoint
blocks of `p` consecutive positions in `[d]`. Query `(B_i, m|_{B_i})` for all
`i`, give one vote to each index in the answer, and output an index of maximum
vote (uniformly among ties).

**Theorem 3.1 (algorithm constant `mu0`). [proved]** Let `L >= 400`,
`h in R2`, `s = log_4 h >= 16`, and suppose `t p <= d`. Then `OPT-BLK` has
expected cost at most

```
(mu0 + O(log s/s + h^{-alpha} s^{alpha})) h^alpha s^{1-alpha}/phi* ,
```

and success probability at least `1/2 - o(1)` on the uniform ensemble (hence on
its conditioning to `C_506 cap R2_small`).

*Proof.* Let `q = (19/20)^p`, so `t q >= mu0`.

*Source votes.* The blocks are disjoint, so the source's votes are
`Bin(t,q)` with mean `mu = tq >= mu0`. The maximizer has `p >= 12`: the ratio
`f_h(p+1)/f_h(p)` is at least `1` exactly when
`(19/20)(p+X) >= p+1+X/4` with `X = (h-1)4^{-p}`, i.e.
`X >= (p+20)/14`, and `X >= (4^16-1)4^{-11} > 31/14` for `s >= 16` and
`p <= 11`. Hence `q <= (19/20)^12` and `t = ceil(mu0/q) >= 4`. For `t >= 4`,
`ln(1-q) <= -q - q^2/2` and `ln(1-q+mu) <= ln(1+mu) - q/(1+mu)` give

```
P(Bin(t,q) <= 1) = (1-q)^{t-1}(1-q+mu)
   <= e^{-mu}(1+mu) * exp(q[mu(1-mu)/(2(1+mu)) + q/2]) ,
```

and the exponent is at most `0` because `t >= (1+mu)/(mu-1)` (true for
`mu >= mu0 > 5/3` and `t >= 4`, as `1+2/(mu-1) <= 4`); hence
`P(Bin(t,q) <= 1) <= e^{-mu}(1+mu) <= e^{-mu0}(1+mu0) = 1/2`. (The audited
`R-O2T-3` is the weaker `e^{-(mu-1)}(1+mu)`, which is `> 1/2` at `mu0`.)

*False two-vote indices.* As in Theorem 2.4 of
[x10-o2-polylog-506.md](x10-o2-polylog-506.md) (with the repaired
`R-O2PL-3`), the expected number of `x != x*` with two votes is at most
`C(t,2)(h4^{-2p}+p^2 2^{-2p}) = O(h^{2alpha-1}s^{2-2alpha}) = o(1)`, since
`t = O(h^alpha s^{-alpha})` and `2alpha < 1`.

*Cost.* `E|A_i| <= h 4^{-p} + p^2 2^{-p} + q` (`R-O2T-6`, audited; the
delivered equality `(h-1)4^{-p} + q` is not exact for the overlapping
middles), so

```
E[cost] <= t(p + (h-1)4^{-p} + q + p^2 2^{-p})
         <= (mu0/q + 1)(s - log_4 s + c + s4^{-c} + q + p^2 2^{-p})
```

with `p = s - log_4 s + c`, `c = c* + O(1)`. The extra term is
`t p^2 2^{-p} = O(h^{alpha-1/2} s^{2-alpha}) = o(1)` after the normalization
below. Multiplying by `h^alpha s^{-alpha}`: the display is
`mu0 4^{alpha c}(1+4^{-c}+O(log s/s)) = mu0/phi(c) + O(log s/s)`, the ceiling
term contributes at most `(p + h4^{-p} + q) h^alpha s^{-alpha} =
O(h^{-alpha} s^alpha)`, and `phi(c) = phi*(1+O(1/s))` for `c = c* + O(1)`;
hence the cost is
`(mu0 + O(log s/s + h^{-alpha}s^alpha)) h^alpha s^{1-alpha}/phi*`.

*Success.* On the event that the source has at least two votes and no other
index has two, the source is the unique maximum and the output is `x*`; the
complement has probability at most `1/2 + o(1)`. The conditioning step is
Section 1.4 of [x10-o2-threshold-506.md](x10-o2-threshold-506.md)
(**imported audited**, `R-O2T-2`). `[]`

R-O2C-2 (audit, 2026-12-21). The delivered source-vote step cited `R-O2T-3`
for `e^{-mu}(1+mu)`; the audited `R-O2T-3` is the weaker
`e^{-(mu-1)}(1+mu)`, which at `mu0` is `5.28... > 1/2` and proves nothing. The
`e^{-mu}` form is proved above for `t >= 4` (the maximizer has `p >= 12`, so
`q <= (19/20)^12`), using `ln(1-q) <= -q-q^2/2` and
`ln(1-q+mu) <= ln(1+mu) - q/(1+mu)`.

R-O2C-3 (audit, 2026-12-21). The delivered cost used the answer-size equality
`(h-1)4^{-p}+q`, which `R-O2T-6` had already removed (it is not exact for the
at most `2d` middles overlapping `z*`); it is replaced by the audited upper
bound `h4^{-p}+p^2 2^{-p}+q`. The extra term is `o(1)` in the normalized
cost, so the `mu0` constant is unchanged.

### 3.2 The lower-bound constant `ln 2`

**Theorem 3.2 (lower-bound constant). [proved from imported audited (5.3); a
refinement of the audited union bound]**

For every `SQ` algorithm on the uniform ensemble with expected cost `C` and
`q_max` an upper bound on `max_i q_i` over the realizations of `m`,

```
P(success) <= 1 - e^{-mu/(1-q_max)} + 1/h ,        mu = E[sum_i q_i] .   (3.2)
```

Consequently, if `q_max = o(1)` and `P(success) >= 1/2`, then

```
C >= (ln 2 - o(1)) h^alpha s^{1-alpha}/phi* .
```

*Proof.* Let `Hit_i = {x* in A_i} = {z*[p] = m[p] for all p in P_i}`, and
`D_p = 1{z*[p] != m[p]}`. Condition on the read middle `m`: then
`P_i = P_i(m)` is fixed, and by the exact posterior `P(z*_p = m[p] | m) = 19/20`
independently over `p`, the `D_p` are iid Bernoulli `(1/20)`. `Hit_i` is the
complement of `E_i = union_{p in P_i} {D_p = 1}`, an increasing event in `D`.
By FKG/Harris, for each `m`,
`P(intersection_i E_i | m) >= prod_i P(E_i | m) = prod_i (1-q_i)`, and
averaging over `m` (with `mu = E[sum_i q_i]` and `q_i = (19/20)^{|P_i|}`), so

```
P(some hit) <= 1 - prod_i (1-q_i) <= 1 - e^{-mu/(1-q_max)}
```

because `-ln(1-q) <= q/(1-q)` for `0 <= q < 1`. Add the audited `+1/h` guess
term. For the consequent: `C >= sum_i (p_i + (h-1)4^{-p_i})` and
`q_i = f_h(p_i)(p_i + (h-1)4^{-p_i}) <= M(h)(p_i + (h-1)4^{-p_i})`, summing to
`mu <= C M(h)`. Also `(h-1)4^{-p_i} <= C`, and `4^{-p_i} = q_i^{1/alpha}`, so
`q_max <= (C/(h-1))^alpha = o(1)` when `C/h -> 0`. Then (3.2) with
`P(success) >= 1/2` gives `e^{-mu(1+o(1))} <= 1/2 + 1/h`, so
`mu >= ln 2 - o(1)`, and `C >= mu/M(h) = (ln 2 - o(1)) h^alpha s^{1-alpha}/phi*`
by Theorem 2.2. `[]`

Remark 3.2'. The audited Theorem 5.3 gives only `P(success) <= C M(h) + 1/h`,
hence `C >= (1/2 - o(1))/M(h)`. The FKG step is the only new ingredient: it
replaces the union bound `P(some hit) <= mu` by the exact product form.

R-O2C-4 (audit, 2026-12-21). The delivered FKG step treated the query sets
`P_i` as deterministic; in `SQ` they are functions of the read middle `m`
(`R-O2M-4`). Conditioning on `m` makes `P_i` fixed and the `D_p` iid
Bernoulli `(1/20)`, so Harris applies for each `m`; averaging gives the bound
with `mu = E[sum_i q_i]`, and the cost comparison `mu <= M(h) C` is unchanged.

### 3.3 The two-sided window

**Theorem 3.3 (constant window). [proved from Theorems 2.2, 3.1, 3.2 and the
imported audited sandwich]**

For `L >= 400` let

```
c(L) = h*(L)^alpha (log_4 h*(L))^{1-alpha} / L .
```

Then

```
liminf_{L -> infinity} c(L) >= phi*/mu0 > 0.508 ,
limsup_{L -> infinity} c(L) <= phi*/ln 2 < 1.233 .
```

In cost units, the coefficient of `h^alpha s^{1-alpha}` in the optimal expected cost lies in
`[ln 2/phi* - o(1), mu0/phi* + o(1)] = [0.812..., 1.966...]` (computed float;
the statement is the two displays).

*Proof.* Lower side: the algorithm of Theorem 3.1 at `h` with cost at most `L`
witnesses `h*(L) >= h`; solving `L = mu0 h^alpha s^{1-alpha}/phi*` gives the
bound `c(L) >= phi*/mu0 - o(1)`. Upper side: at `h = h*(L)` there is an
algorithm with `C <= L` and success `>= 1/2`; Theorem 3.2 gives
`L >= C >= (ln 2 - o(1)) h^alpha s^{1-alpha}/phi*`, i.e.
`c(L) <= phi*/ln 2 + o(1)`. The `q_max = o(1)` hypothesis of Theorem 3.2 at
`h = h*(L)` follows from `h*(L) >= c_1 (L/log L)^{1/alpha}`
(Theorem 3.4 of [x10-o2-threshold-506.md](x10-o2-threshold-506.md), repaired
by `R-O2T-7`, **imported audited**), which gives `L/h*(L) -> 0`, hence
`q_max <= (L/(h*-1))^alpha -> 0`. Both sides need `h in R2`, true for large
`L` as in [x10-o2-polylog-506.md](x10-o2-polylog-506.md) Theorem 3.2's proof
(repaired `R-O2PL-1`). `[]`

Computed exact (verifier Blocks D-E): at `s = 262` (`h = 4^262`) with
`L = 10^8` the bound (3.2) is below `1/2` (impossibility), while `OPT-BLK` costs
`2.868... * 10^8 <= 3 * 10^8` at the same `h` (computed exact);
`0.508 < phi*/mu0` and `phi*/ln 2 < 1.233` are certified with the rational
brackets of the verifier.

## 4. The obstruction

### 4.1 What is exactly decided

**Theorem 4.1 (sharp maximum). [proved]** `M(h) = (phi* + o(1)) h^{-alpha}
s^{alpha-1}` with `phi* = alpha^alpha (1-alpha)^{1-alpha}` (Theorem 2.2).
The audited constants `1/8` and `2` are not exact; their ratio to `phi*` is
`6.83...` and `2.34...` (computed float).

**Theorem 4.2 (algorithm). [proved]** `OPT-BLK` achieves success `1/2` at
expected cost `(mu0 + o(1)) h^alpha s^{1-alpha}/phi*` (Theorem 3.1).

**Theorem 4.3 (optimality within the single-scale vote family, up to
`o(1)`). [proved]** Consider algorithms with `t` disjoint blocks all of one length `p`
and a threshold `k` on the number of votes, output an index of maximum vote.
Then, in the regime where false `k`-vote indices are `o(1)`:

1. `k = 1` needs `p >= s + a` with `h^alpha 4^{-(1-alpha)a} = o(1)` for
   unique identification; its expected cost is
   `(ln 2 + o(1)) h^alpha 4^{alpha a} s` and exceeds the `k = 2` cost at
   `p = p*` for all sufficiently large `h`;
2. `k >= 2` succeeds with probability at most
   `1 - e^{-mu} sum_{j<k} mu^j/j! + o(1)` at
   cost `mu h^alpha s^{1-alpha}/phi*(1+o(1))`, so success `1/2` needs
   `mu >= mu_k`, where `1 - e^{-mu_k} sum_{j<k} mu_k^j/j! = 1/2`; the sequence
   `mu_k` is increasing and `mu_2 = mu0 = 1.678...` is the minimum over
   `k >= 2`.

Hence `mu0` is the constant of the family up to `o(1)` (`R-O2C-5`).

*Proof.* Item 2: the source has `Bin(t,q)` votes, so the success needs at least
`k` source votes and no false `k`-vote index; the first has probability at
most `P(Poisson(mu) >= k) + O(q)` (the binomial tail exceeds the Poisson tail
by `O(q)`; it is not at most it), the second is `1-o(1)` in the stated regime,
and
the cost is `t(p+(h-1)4^{-p}+q) = (mu/q)(p+h4^{-p})(1+o(1))`, minimized over
`p` at `c = c*` where `(p+h4^{-p})/q = h^alpha s^{1-alpha}/phi*`. Item 1: a
single hit must leave a bucket of size `h4^{-p} = 4^{s-p} <= 1`, so `p >= s`;
the number of false indices with a vote is
`h t 4^{-p} = mu h^alpha 4^{-(1-alpha)(p-s)}`, which must be `o(1)`; the cost
is `t p (1+o(1)) = mu (p/q)(1+o(1))` with `p >= s+a`. `[]`

R-O2C-5 (audit, 2026-12-21). The Poisson upper tail is **not** an exact
upper bound for the binomial one, so "`mu >= mu_k`" is only `mu >= mu_k -
o(1)`: at `t = 4`, `q = 42/100`, `k = 2` the exact `P(Bin >= 2) = 0.5590...`
exceeds `P(Poisson(1.68) >= 2) = 0.5005...` (verifier Block E). The comparison
is asymptotic (`O(q)` correction), so "`mu0` is the exact constant of the
family" is an up-to-`o(1)` statement, and `mu_2 = mu0` is the smallest `mu_k`
for `k >= 2` in that sense.

### 4.2 The hit-based route is exhausted at `ln 2`

**Theorem 4.4 (exact limit of the hit-based lower bound). [proved]** For
every `mu in [0,1)` and every `eps > 0` there is a family of `SQ` queries
(disjoint blocks, `q_i -> 0`, `sum q_i = mu`) with

```
P(some hit) = 1 - prod_i (1-q_i) -> 1 - e^{-mu} ,
```

and the expected cost of every such family is at least
`(mu - eps) h^alpha s^{1-alpha}/phi*` for large `h`. Hence no argument that
bounds `P(some hit)` by a function of `mu = sum q_i` alone, and then uses
`P(success) <= P(some hit) + 1/h`, can prove `C >= (ln 2 + delta)/M(h)` for
any `delta > 0`.

*Proof.* For disjoint blocks the hit events are independent, so
`P(some hit) = 1 - prod(1-q_i)`; with `q_i = mu/t` and `t -> infinity` this
tends to `1-e^{-mu}`. The cost bound is the variational computation of
Theorem 4.3's proof: `(p+h4^{-p})/q >= h^alpha s^{1-alpha}/phi*(1-o(1))`. The
final sentence is the definition of the sup: at `mu = ln 2` the displayed hit
probability is exactly `1/2`. `[]`

R-O2C-6 (audit, 2026-12-21). The family must consist of disjoint blocks in
`[d]`, so `t p <= d` is a constraint: the family of the display exists in the
limit `d -> infinity` (which holds when `h -> infinity` in `R2`), not for
every fixed `d`, and the statement is to be read with "for every `d` large
enough". The "expected cost" in the display is the query cost
`sum_i (p_i + (h-1)4^{-p_i})` (the full cost is larger), and the variational
computation is in Theorem 4.3's proof, not Theorem 4.2. In (4.1) the limit is
not known to exist: it is `liminf` (the window of Theorem 3.3 is what is
proved).

### 4.3 What the exact constant would need

The window `[ln 2, mu0] = [0.693..., 1.678...]` in cost units is a factor
`2.42...`. By Theorem 4.4 the lower side cannot be moved by any hit-probability
argument; a better lower bound must use **identification**: after a hit the
answer is a bucket of expected size `s4^{-c*} = O(s)`, so one hit does not
locate `x*`, while two hits at `p*` intersect in an expected `s^2/h = o(1)`
indices. Whether some strategy with one hit and further (miss) information can
identify the source at a cost below `mu0` is **OPEN**; equivalently, the exact
constant is the value of the minimax identification game below, which is
**OPEN**:

```
c* = lim_{L} h*(L)^alpha (log_4 h*(L))^{1-alpha}/L
   = inf over SQ algorithms of the cost-normalized constant .        (4.1)
```

The two sides are `phi*/mu0 <= c* <= phi*/ln 2`. Neither an
identification-based lower bound nor an algorithm beating `mu0` is known, and
this note constructs neither. The `Q_s`-aware/minimax version is untouched
(item 2 of the packet).

## 5. What remains, exactly

1. **The exact constant of `h*(L)`**: **open**, narrowed to
   `[phi*/mu0, phi*/ln 2]` (Theorem 3.3). Needs either an
   identification-based lower bound (beyond Theorem 4.4) or an algorithm with
   cost constant below `mu0`.
2. **The minimax/worst-case threshold**: **open**, as recorded (`Q_s`
   unbounded on `R2_small`; `OPT-BLK`'s cost is average-case).
3. **Adaptive `SQ` and comparison-augmented queries**: **open**, as recorded.
4. **The branch**: `(SUP')` on `R2_open`, `(P-complete)`, `(P-sound)`,
   support recovery `(DET)`/`(MAR)`/guard/`(I)`, `X8'` and `O2` remain
   **open**. This note constructs no branch.

## 6. What is proved, imported, finite, open

**Proved here.** Lemma 2.1 (exact maximum of `phi` and the location of `c*`);
Theorem 2.2 (exact sharp maximum); Theorem 3.1 (`OPT-BLK` at `mu0`);
Theorem 3.2 (FKG refinement of the lower bound, constant `ln 2`);
Theorem 3.3 (constant window); Theorem 4.3 (optimality in the
single-scale vote family, up to `o(1)`); Theorem 4.4 (exact limit of the hit-based route).

**Imported audited (or at the recorded repaired scope).** The benchmark,
`C_506`, `R2`, `K`, `N*` and Definitions V/P (composition3 §1, §3.2);
`R2_small` and `G_tau` (r2-sup3 §1.1, r2-sup5 §1.2); `SQ` and the lower bound
`(5.3)` (x10-o2-mid Theorem 5.3, `R-O2M-4`); the audited sharp maximum
(x10-o2-threshold Lemma 2.1 with `R-O2T-1`), the impossibility and sandwich
(Theorem 3.1 with `R-O2T-2`, Theorem 3.4 with `R-O2T-7`); the agreement and
answer-size bounds `R-O2T-3..6`; `Q_s` unboundedness (x10-o2-qs Theorem 3.2,
`R-O2Q-1..4`); `h*(L)` (x10-o2-polylog Definition 3.1).

**Finite computations (evidence for the listed instances only).**
[`verify_506_x10_o2_constant.py`](verify_506_x10_o2_constant.py): Block A the
certified constants, Block B the exact identity and integer maximizers,
Block C `OPT-BLK` instances, Block D the sharp instance `s = 262`, Block E the
window arithmetic, Block F mutations.

**Open.** The exact constant of `h*(L)`; the minimax/worst-case threshold;
adaptive subset queries; comparison-augmented queries; the fixed-truth
subset-query lower bound; support recovery; `(SUP')` on `R2_open`;
`(P-complete)` and `(P-sound)` on `R2_open`; `(PSOUND)`; `X8'`; `O2`;
milestone 2.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o2_constant.py` (standard library only;
`int`/`Fraction`; certified intervals only; no floating point in any decision;
no randomness; every block fatal; the count pinned; a mutation block). Blocks:

* **A.** Exact constants: the `alpha` bracket `1000/27027 < alpha <
  1001/27027` by `20^27027` against `4^1000 19^27027` and
  `4^1001 19^27027`; `0.853 < phi* < 0.854` through certified `ln`/`exp`
  series at the two `alpha` endpoints and the monotonicity of `phi`;
  `1.67834 < mu0 < 1.67835` through the alternating series of
  `(1+mu)e^{-mu}`; `0.693 < ln 2 < 0.694`; `V < 4^{1/25}` and
  `V > 4^{1/60}`; `alpha/(1-alpha) in (1/27, 1/26)` and the location
  `47/20 < c* < 12/5`.
* **B.** The sharp maximum: the exact integer maximizers at `h = 4^s`,
  `s = 4^j`, `j = 1..4`; the exact identity
  `f_h(p) h^alpha s^{1-alpha} = phi(c)/(1+R)` with
  `R = (c - log_4 s - s4^{-c}/h)/(s(1+4^{-c}))` at integer `c` (all rational),
  and `|R| <= 1/50`; `phi(c) <= 0.854` for integer `c`.
* **C.** `OPT-BLK` at `(s,L) = (20,2000)`, `(30,10^5)`, `(40,10^7)`,
  `(60,10^12)`: `h in R2`, the exact maximizer `p`, the `t` pin, the source
  mean `>= mu0`, `t p <= d`, expected cost `<= L` and
  `<= (mu0+1) h^alpha s^{1-alpha}/phi_lo`.
* **D.** The sharp instance `s = 262`, `h = 4^262`: at `L = 10^8` the FKG bound
  is `< 1/2` (impossibility) with `10^8 M < 3/5`; `OPT-BLK` at the same `h`
  costs `<= 3 * 10^8`.
* **E.** The window: `phi_lo/mu_hi > 0.508`, `phi_hi/mu_lo < 0.509`,
  `phi_hi/ln2_lo < 1.233`, `phi_lo/ln2_hi > 1.229`.
* **F.** Mutations, each required to fail a named check: the `phi` lower
  bound, the `mu0` pin, the `ln 2` bracket, the `alpha` bracket, the
  maximizer pin, the source mean at `t-1`, the cost bound at `t-1`, the window
  constant, the direction of the sharp instance, the sign of `R` in the exact
  identity, and the `R2` length check.

## Ledger

**Question.** At exactly `epsilon = 1/20`, under the #506 scope lock, in the
`O2`/`E13` setting: what is the exact constant of the `SQ` threshold `h*(L)`,
or, if it cannot be proved, what is the exact obstruction?

**Result.** Not proved; the constant is narrowed to a proved two-sided
window. The exact asymptotic constant of the sharp maximum is proved:
`M(h) = (phi* + o(1)) h^{-alpha} (log_4 h)^{alpha-1}` with
`phi* = (1-alpha)^{1-alpha} alpha^alpha = 0.8536...`, replacing the audited
constants `1/8` and `2` (Theorem 2.2). The block-intersection algorithm at
the exact maximizing scale has success `1/2` at expected cost
`(mu0 + o(1)) h^alpha s^{1-alpha}/phi*`, `mu0 = 1.6783...` the root of
`1 - e^{-mu}(1+mu) = 1/2` (Theorem 3.1), and `mu0` is optimal up to `o(1)` in the
single-scale vote family (Theorem 4.3, `R-O2C-5`). The lower bound improves from `1/2`
to `ln 2 = 0.6931...` by an FKG argument on the source-hit events
(Theorem 3.2), and `ln 2` is the exact limit of the hit-based route
(Theorem 4.4). Hence
`0.508 < liminf h*(L)^alpha (log_4 h*(L))^{1-alpha}/L <= limsup ... < 1.233`
(Theorem 3.3). The exact constant is **OPEN**: it needs an
identification-based lower bound or an algorithm below `mu0`. `O2` stays
**OPEN** and no leaf is upgraded.

**Epistemic class.** Proved here: the exact sharp maximum, the algorithm's
constant, the FKG refinement, the window, and the two exact-limit statements
for the techniques. Imported audited: the benchmark and definitions,
`R2_small`, `SQ`, `(5.3)` with its `+1/h` term, the audited sandwich, `h*(L)`.
Computed exact: the verifier's certified constants and pinned instances.
Computed float (orientation only): the decimals `0.8536...`, `1.678...`,
`0.693...`, `0.508...`, `1.232...`, `0.812...`, `1.966...`, `2.42...`.
Open: the exact constant, the minimax threshold, adaptive and
comparison-augmented models, the branch.

**Assumptions.** Exactly `epsilon = 1/20` symmetric substitution; the scope
lock; `L >= 400` for the `R2` statements; the subset-query model with
query-only access (`R-O2M-4`); the uniform-truth ensemble for the positive
side and for `h*(L)`; `h in R2`; `s >= 16` where stated.

**Evidence.** [`verify_506_x10_o2_constant.py`](verify_506_x10_o2_constant.py)
(`123` exact checks, every block fatal, count pinned, mutation block); the
proofs of Sections 2-4; the imported audited statements of Section 1.

**Failed approaches.** New in this note: the naive per-query union bound is
not tight for the algorithm's vote scheme, and the `O(1/s)` rate for the sharp
maximum is false (the correct rate is `O(log s/s)`, R-C-1). Not repeated: the
fixed-point contraction, the constant-cap mass interface, the two non-search
interfaces, the sub-read branches, the score self-check, the marginal-Eulerian
interface, the Eulerian support step, the A-family exact-window search
(inconclusive), the exact-lookup middle interface, the distance-query exact
normalizer, the capped range-DFS trie, the fixed-truth averaging route
(`R-O2Q-6`) and the adaptive union-bound route.

**Recommended next packet.** (a) An identification-based lower bound for the
exact constant: bound `P(one hit identifies)` or the posterior mass after the
transcript, e.g. by a second-moment argument on the candidate set. (b) An
algorithm below `mu0`: a non-vote decision rule or an unequal-length scheme.
(c) The minimax/worst-case threshold (`Q_s`-aware structure or a lower bound
covering large `Q_s`). (d) The support-recovery half `(DET)`/`(MAR)`/guard/
`(I)`.

**Branch and commit.** `research/506-s50-o2constant-20261221`, based on
`origin/optimal-noisy` at `125ad215`; see the tip commit for this note and the
verifier. Unaudited.

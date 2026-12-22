# The identification constant of the `SQ` threshold `h*(L)`: exact value `mu0` in the codebook model and the cluster obstruction (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **research note, partial result; the exact constant of `h*(L)` is not
proved in the full model.** Session 50, 2026-12-22, branch
`research/506-s50-o2window2-20261222`, based on `origin/optimal-noisy` at
`1358a5da`. Exactly `epsilon = 1/20` symmetric substitution throughout; no
other noise rate is considered. No Lean, no manuscript change, no milestone
completion.
**`(SUP')` on all of `R2_open`, `(P-complete)` and `(P-sound)` on `R2_open`,
`(PSOUND)`, `X8'`, `O2` and milestone 2 remain open; no leaf is upgraded.**
Independent audit (2026-12-22):
[x10-o2-window2-506-review.md](x10-o2-window2-506-review.md), overall PASS
with repairs `R-O2W2-1..9`, applied below with dated notes; the
identification lower bound in `SQ_cb` and the `O2`/`E13` labels stay
`OPEN`. The support-recovery half
`(DET)`/`(MAR)`/guard/`(I)` is not addressed.

This note works the recommended next packet (a) of
[x10-o2-constant-506.md](x10-o2-constant-506.md) §Ledger, in the repaired form
`R-O2C-1..8` of [x10-o2-constant-506-review.md](x10-o2-constant-506-review.md):
an identification-based lower bound for the exact constant of `h*(L)`,
"bound `P(one hit identifies)` or the posterior mass after the transcript,
e.g. by a second-moment argument on the candidate set". It builds on the
repaired forms of [x10-o2-threshold-506.md](x10-o2-threshold-506.md)
(`R-O2T-1..9` in force), [x10-o2-polylog-506.md](x10-o2-polylog-506.md)
(`R-O2PL-1..5` in force), [x10-o2-qs-506.md](x10-o2-qs-506.md)
(`R-O2Q-1..10` in force), [x10-o2-mid-506.md](x10-o2-mid-506.md)
(`R-O2M-1..7` in force), [x10-o2-agg-506.md](x10-o2-agg-506.md)
(`R-O2A-1..8` in force), [x10-o2-sup-506.md](x10-o2-sup-506.md)
(`R-O2S-1..4` in force), [x10-o2-win-506.md](x10-o2-win-506.md)
(`R-O2W-1..8` in force), [x10-o2-supclose-506.md](x10-o2-supclose-506.md)
(`R-O2SC-1..10` in force), [x10-o2-selrule-506.md](x10-o2-selrule-506.md)
(`R-O2SR-1..10` in force), [x10-o2-uniform-506.md](x10-o2-uniform-506.md)
(`R-O2U-1..7` in force), [x10-o2-weightI-506.md](x10-o2-weightI-506.md)
(`R-O2WI-1..4` in force) and [r2-pos-506.md](r2-pos-506.md)
(`R-O2P-1..9` in force). It does not reopen any recorded failed approach and
does not use the withdrawn fixed-truth Theorem 4.1 of
[x10-o2-qs-506.md](x10-o2-qs-506.md) (`R-O2Q-6`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Companion finite check:
[`verify_506_x10_o2_window2.py`](verify_506_x10_o2_window2.py) (standard
library only; exact `int`/`Fraction` arithmetic; every irrational constant
enters only through certified rational intervals with exact remainder
bounds; no floating point in any decision; no randomness; every block
failure fatal; the total count pinned; a mutation block requires real
checks to fail on semantically changed inputs). It checks finite instances
and exact arithmetic only; it checks no analytical proof of this note.

## 0. Verdicts, in packet order

| # | Packet item | Verdict |
|---|---|---|
| 1 | Close the two-sided window for the constant of `h*(L)`: matching upper and lower bounds, or narrow one side with an exact argument and state the exact new window | **NOT CLOSED in the full model; in the codebook model `SQ_cb` only the algorithm side is proved (R-O2W2-3, R-O2W2-4).** In `SQ_cb` (Definition 2.1, the model in which the per-position steps of the audited proof of `(5.3)` are exact) `OPT-BLK` attains `mu0` (imported audited, Theorem 3.5), so `h*_cb(L)^alpha (log_4 h*_cb(L))^{1-alpha}/L >= phi*/mu0 - o(1)`. The matching identification bound `(mu0)` is **not proved**: the delivered Theorem 3.4 uses the false Lemma 2.3 (R-O2W2-2, R-O2W2-3), so the exact constant of `SQ_cb` is **OPEN** and the predecessor window `[0.508, 1.233]` is narrowed only on its left side there. For the full model the window is **not narrowed**: the transfer is blocked at the near-window cluster (Theorem 4.3), and the separated far set alone has exact mean `0.118... < 1` (Theorem 4.2), so it cannot give the needed `o(1)` one-hit bound. `h*(L)`'s window stays `[phi*/mu0, phi*/ln 2] = [0.508..., 1.231...]` (imported audited Theorem 3.3 of [x10-o2-constant-506.md](x10-o2-constant-506.md), with `R-O2C-*`). |
| 2 | If the exact constant is unreachable, the exact obstruction with exact values at the tightest instance | **DELIVERED** in Section 4: the obstruction is the near-window cluster (the `O(L)` indices `y` with `|y - x*| < L-2`), whose membership events are conditioned on the source window and hence are not a product over queries. Exact values (with R-O2W2-5..7): the expected cluster count after a hit of total length `P` is `sum_{j=1}^{d} prod_i (1 - (3/2) j/d)^{p_i}` (exact for the averaged formula, not for the model expectation, R-O2W2-6), which at `P = s` and `d >= s` is asymptotic to `2L/(3P) = Omega(1)` (Theorem 4.3); at `L = 400`, `p = 6` it is exactly `48204694267564097/1278278045691904 = 37.71... > 37`, while at `h = 1200` the separated far set has `|Y| >= 1` (computed exact, verifier Block F). The `0.118` mean is at a one-hit transcript with disjoint queries and its Jensen consequence is repaired in R-O2W2-5. |
| 3 | State exactly what is proved and what remains for `O2` | **DELIVERED** in Section 5 and the Ledger. `O2` stays **OPEN**: no branch is constructed, `(P-complete)` and `(P-sound)` on `R2_open` are untouched, and everything here is the `SQ` subset-query model on the uniform-truth ensemble, not the minimax threshold. |

Nothing open is called proved. No lower bound for general `O(nL)` word-RAM
algorithms is claimed; the lower bound used is the audited subset-query bound
of [x10-o2-mid-506.md](x10-o2-mid-506.md) Theorem 5.3, in the query-only
model of its Definition 5.1 (`R-O2M-4`).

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
audited**).

`R2 = {S in C_506 : ceil(6L/5) <= h < K}`, `K = K(L) = ceil(L sqrt(V^L))`,
`V = 3307/3136`, and `R2_open = R2 \ (W_band u H_gamma3)` at `L >= 400`
([r2-open-506.md](r2-open-506.md) §1.2, repaired form `R1-R4`, **imported
audited**). `R2_small = R2_tri^m` is the subclass with every component of
`G_tau` of size at most `3` and diameter at most `2`, `tau = 8L/25 - 1`
([r2-sup3-506.md](r2-sup3-506.md) §1.1, [r2-sup5-506.md](r2-sup5-506.md)
§1.2, **imported audited with repairs**).

### 1.2 The subset-query model and the audited lower bound (imported audited)

`SQ` ([x10-o2-mid-506.md](x10-o2-mid-506.md) §5, Definition 5.1, repaired by
`R-O2M-4`, **imported audited**): preprocessing sees the middle profile `Z`
at `O(hL)` word-RAM time and space; the query phase accesses `Z` only through
queries `(P,w)`, `P subseteq [d]`, `d = L - 2`, `w in Sigma^{|P|}`, whose
answer is the set of indices `{x : z_x|_P = w}` and whose cost is `|P|` plus
the size of that answer; the query positions are oblivious (they may depend
on the read middle `m` and public coins, not on the answers); the output is
an index in `Z_h`; success is output `= x*`.

The lower bound is Theorem 5.3 of [x10-o2-mid-506.md](x10-o2-mid-506.md)
(**imported audited**, `R-O2M-4`; its `+1/h` guess term is used as audited,
`R-O2Q-6`): for a uniformly random circular truth `g` of length `h`, every
`SQ` algorithm of expected total cost `C` has

```
P(success) <= C * max_{0 <= p <= d} (19/20)^p / ( p + (h-1) 4^{-p} ) + 1/h .   (5.3)
```

Throughout, `alpha = log_4(20/19)`, `s = log_4 h`, `h in R2`, `L >= 400`,
`beta_i = 4^{-p_i}`, `q_i = (19/20)^{p_i}`, and

```
f_h(p) = (19/20)^p / ( p + (h-1) 4^{-p} ),        M(h) = max_{0 <= p <= d} f_h(p) .
```

The exact sharp maximum is Theorem 2.2 of
[x10-o2-constant-506.md](x10-o2-constant-506.md) (with `R-O2C-1`,
**imported audited after repair**):

```
M(h) = (phi* + o(1)) h^{-alpha} s^{alpha-1},
phi* = alpha^alpha (1-alpha)^{1-alpha} = 0.853601...             (2.2)
```

### 1.3 `h*(L)` (imported definition)

`h*(L)` is Definition 3.1 of [x10-o2-polylog-506.md](x10-o2-polylog-506.md)
(**imported definition**), for `L >= 400`:

```
h*(L) = max { h in R2 : some SQ algorithm of expected cost <= L
             has success >= 1/2 on the uniform ensemble conditioned
             on C_506 cap R2_small },
c(L) = h*(L)^alpha (log_4 h*(L))^{1-alpha}/L .
```

The audited window ([x10-o2-constant-506.md](x10-o2-constant-506.md)
Theorem 3.3 with `R-O2C-*`, **imported audited**) is

```
liminf c(L) >= phi*/mu0 > 0.508 ,
limsup c(L) <= phi*/ln 2 < 1.233 ,                                (3.3)
mu0 the positive root of 1 - e^{-mu}(1+mu) = 1/2, mu0 = 1.67834...
```

### 1.4 What is not repeated

Recorded failed approaches are not retried: the fixed-point contraction, the
constant-cap mass interface, the two non-search interfaces, the sub-read
branches, the score self-check, the marginal-Eulerian interface, the
Eulerian support step, the A-family exact-window search (inconclusive, not
refuted, `R-O2A-5`), the exact-lookup middle interface, the distance-query
exact normalizer, the capped range-DFS trie, the fixed-truth averaging route
(`R-O2Q-6`) and the adaptive union-bound route
([x10-o2-threshold-506.md](x10-o2-threshold-506.md) §5). The withdrawn
fixed-truth Theorem 4.1 of [x10-o2-qs-506.md](x10-o2-qs-506.md) is not used
(`R-O2Q-6`).

## 2. The codebook model and the posterior weight

**Definition 2.1 (`SQ_cb`).** Fix `m in Sigma^d` and `x* in [h]`. The blocks
are random with `z_{x*}` distributed by the exact product posterior

```
P(z_{x*} = z | m) = prod_{p=1}^{d} pi(z_p | m_p),
pi(a|b) = 19/20 if a = b, pi(a|b) = 1/60 if a != b,
```

and `z_y` (`y != x*`) iid uniform on `Sigma^d`, independent of `m` and of
`z_{x*}`. Queries, answers, cost, oblivious positions, output and success are
as in `SQ` (Definition 5.1, `R-O2M-4`).

`SQ_cb` is the model in which the two marginal facts used by the audited
proof of `(5.3)` -- `z_{x*}` has the product posterior, `z_y` uniform for
`y != x*` -- hold together with independence of the non-source blocks. The
circular uniform ensemble of `SQ` is a different joint law (the blocks are
overlapping windows of one circular word); the relation between the two is
exactly the subject of Section 4. `SQ_cb` is **not** claimed to be a
relaxation of `SQ` in either direction.

**Lemma 2.1 (posterior weight identity). [proved]** In `SQ_cb`, for every
`m`, every oblivious query sequence `(P_i, w_i)_{i<=k}`, every transcript
`(A_i)_{i<=k}` and every `x in [h]`:

```
P(T | x* = x) = P(m) * Xi(T) * prod_{i: x in A_i} rho_i ,
rho_i = lam_i (1-beta_i) / ((1-lam_i) beta_i) ,
lam_i = prod_{p in P_i} pi(w_{i,p} | m_p) ,
Xi(T)  = prod_i prod_y [ beta_i^{1{y in A_i}} (1-beta_i)^{1{y not in A_i}} ] .
```

Hence the posterior is `P(x* = x | T) = R_x / sum_y R_y` with
`R_x = prod_{i: x in A_i} rho_i`.

*Proof.* Condition on `m`. The blocks are independent and `x*` is uniform,
so `P(x* = x | m) = 1/h` and

```
P(T | x* = x) = P(m) * E[ prod_i 1{A_i(Z) = A_i} | m, x* = x ] .
```

The indicators are deterministic functions of `Z`. For the source block,
`1{A_i = A_i}` forces `z_{x*}|_{P_i} = w_i` when `x in A_i` and
`z_{x*}|_{P_i} != w_i` when `x not in A_i`; for a block `y != x` the indicator
forces `z_y|_{P_i} = w_i` exactly when `y in A_i`. Since the blocks are
independent and `E_{z_y}[1{z_y|_{P_i} = w_i}] = beta_i`, the expectation is

```
[prod_i (lam_i if x in A_i else 1-lam_i)]
  * prod_{y != x} prod_i [ beta_i if y in A_i else 1-beta_i ] ,
```

and the second factor is `Xi(T) * prod_i [(1-beta_i)/beta_i]^{1{x in A_i}}`.
Multiplying gives `P(m) Xi(T) prod_{i: x in A_i} lam_i(1-beta_i)/((1-lam_i)beta_i)`.
`[]`

R-O2W2-1 (audit, 2026-12-22). The displayed factorization as written
(`P(m) Xi(T) prod_{i: x in A_i} rho_i`) is **false**: the exact identity
carries the `x`-independent factor `prod_i (1-lam_i)/(1-beta_i)`,
`P(T | x*=x) = P(m) Xi(T) [prod_i (1-lam_i)/(1-beta_i)] prod_{i: x in A_i} rho_i`
(exact counterexample `h = 2`, `d = 1`, `m = (0)`, `P = {0}`, `w = (0)`,
`A = {0}`: the true value is `57/80` at `x*=0`, the displayed one `171/16`;
audit verifier Block C). The consequence `P(x*=x | T) = R_x/sum R` is
correct, because the missing factor does not depend on `x`. (Also,
Definition 2.1 says "fix `x*`", while the posterior `P(x*=x | T)` treats it
as uniform; the convention should be stated.)

**Lemma 2.2 (source weights dominate). [proved]** `lam_i <= q_i = (19/20)^{p_i}`,
with equality iff `w_i = m|_{P_i}`. Hence
`rho_i <= rho_i^max = q_i(1-beta_i)/((1-q_i)beta_i)`, and `rho_i^max >= 1`
whenever `q_i <= 1/2`.

*Proof.* `prod_p pi(w_p | m_p)` is maximized over `w_p` at `w_p = m_p`, where
`pi = 19/20`; every other letter contributes `1/60 < 19/20`. For the last
claim, `q(1-beta) >= (1-q)beta` iff `q >= beta`, true since
`(19/20)^p >= 4^{-p}` for all `p >= 0`. `[]`

**Lemma 2.3 (success as posterior mass). [proved]** In `SQ_cb`,

```
P(success) = E[ R_{x*} / sum_y R_y ] = E[ 1 / (1 + sum_{y != x*} R_y/R_{x*} ) ] .
```

*Proof.* The output is a function of the transcript; given the transcript, the
probability that it equals `x*` is the posterior mass `R_out/sum R`, and
success means `out = x*`. `[]`

R-O2W2-2 (audit, 2026-12-22). The identity `P(success) = E[R_{x*}/sum R]` is
**false**. The proof's first sentence gives `P(success) = E[R_out/sum R]`;
equality with `E[R_{x*}/sum R]` holds only if the output is sampled from the
posterior. For the optimal (posterior-maximizing) output,
`P(success) = E[max_x R_x/sum R] >= E[R_{x*}/sum R]`, with strict inequality
in general: exact enumeration gives `P(success) = 419/640` against
`E[R_{x*}/sum R] = 157459/249400` at `h = 4`, `d = 2`, `m = (0,1)`, one query
`P = {0}`, `w = (0)`, and `17/20` against `243/290` at `h = 2`, `d = 1`
(audit verifier Block C). Hence the one-hit bound of Lemma 3.1 bounds the
success of posterior sampling, not the success of an arbitrary `SQ`
algorithm.

Lemma 2.2 shows `w_i = m|_{P_i}` maximizes `lam_i` (hence `rho_i`). The rest
of the note assumes the canonical choice `w_i = m|_{P_i}`, for which
`rho_i = rho_i^max >= 1`; a query with `lam_i < beta_i` (necessarily
`w_i != m|_{P_i}`) has `rho_i < 1` and is not covered (it is an "anti-query"
that lowers the posterior at `x*` whenever `x*` is in its answer). Removing
that hypothesis is **open**.

## 3. The exact constant of the codebook model

Throughout this section the queries are pairwise disjoint blocks (the normal
form of `OPT-BLK`, and the form in which the answer-size term is exact).

**Lemma 3.1 (one-hit bound). [proved]** Suppose the queries are pairwise
disjoint blocks and the transcript has exactly one hit, at query `i1`. Then

```
E[ R_{x*}/sum_y R_y | one hit at i1 ] <= 6/(h beta_{i1}) .
```

*Proof.* `A_{i1} = {x*} union {y != x* : z_y|_{P_{i1}} = w_{i1}}` and the
non-source part is `Bin(h-1, beta_{i1})` (Definition 2.1). For every
`y in A_{i1}`, `y != x*`,

```
R_y / R_{x*} = prod_{i in A(y), i != i1} rho_i >= 1 ,
```

because `i1 in A(y)` and `i1 in A(x*)` cancel and all `rho_i >= 1`
(`q_i <= 1/2`; for `q_i > 1/2` the algorithm already spends `p_i >= 1`, and
the same conclusion holds by dropping the block). Hence
`sum_{y != x*} R_y/R_{x*} >= |A_{i1}| - 1` and the posterior is at most
`1/|A_{i1}|`. Chebyshev (`X = Bin(h-1,beta)`, `EX >= h beta/2`):

```
P(|A_{i1}| < h beta/2) <= Var(X)/(EX - h beta/2)^2 <= 4/(h beta) ,
E[1/|A_{i1}|] <= 2/(h beta) + 4/(h beta) = 6/(h beta) .      []
```

R-O2W2-8 (audit, 2026-12-22). The last Chebyshev step needs `h beta >= 4`:
`Var/(EX - h beta/2)^2 = (h-1)(1-beta)/((h/2-1)^2 beta) <= 4/(h beta)` is
equivalent to `h beta (h-1) >= 3h - 4`, which follows from `h beta >= 4`; it
fails at `h = 1200`, `beta = 1/1200`, where the exact ratio is
`4(h-1)^2/(h-2)^2 > 4/(h beta)` (audit verifier Block D). For `h beta <= 4`
the conclusion `E[1/|A|] <= 6/(h beta)` holds trivially
(`E[1/|A|] <= 1 <= 6/(h beta)`). By R-O2W2-2 the lemma bounds
`E[R_{x*}/sum R]`, not the success probability.

**Lemma 3.2 (long queries are paid for). [proved]** For a query with
`p_i > s`, `q_i <= h^{-alpha}` and `cost_i >= p_i > s`; hence
`sum_{p_i > s} q_i <= C h^{-alpha} / s` for total cost `C`.

*Proof.* `q_i = (19/20)^{p_i} <= (19/20)^s = h^{-alpha}`. `[]`

**Lemma 3.3 (efficiency). [proved; the exact form of `R-O2T-1`'s maximum]**
For every `p in [0,d]`, with `h in R2`, `L >= 400`,

```
q / (p + h 4^{-p}) <= phi* h^{-alpha} s^{alpha-1} (1 + O(log s/s)) .
```

*Proof.* Write `p = s - log_4 s + c` and `4^{-c} = y`. Then
`(19/20)^p = h^{-alpha} s^alpha 4^{-alpha c}` and
`h4^{-p} = s 4^{-c}`, so

```
q/(p + h4^{-p}) = h^{-alpha} s^{alpha-1} * 4^{-alpha c}/(1 + 4^{-c} + (c - log_4 s)/s)
                 = h^{-alpha} s^{alpha-1} phi(c)/(1 + R) ,
```

with `phi(c) = 4^{-alpha c}/(1+4^{-c})` and
`R = (c - log_4 s)/(s(1+4^{-c}))`. Lemma 2.1 of
[x10-o2-constant-506.md](x10-o2-constant-506.md) (imported audited, with
`R-O2C-1`) gives `max phi = phi*` at `4^{-c*} = alpha/(1-alpha)`; the
correction `(1+R)^{-1} = 1 + O((|c|+log_4 s)/s)` is handled by the three-region
argument of Theorem 2.2 there. `[]`

**Theorem 3.4 (identification lower bound in `SQ_cb`). [not proved as
delivered; the lower bound is OPEN, R-O2W2-3]** In
`SQ_cb`, for every algorithm with pairwise disjoint block queries, expected
cost `C` and success at least `1/2`:

```
C >= (mu0 - o(1)) h^alpha s^{1-alpha}/phi* .
```

*Proof.* Let `H` be the hit set, `N = |H|`, `M = sum_i q_i`. By Lemma 2.3
and Lemma 3.1,

```
P(success) <= P(N = 0)/h + P(N >= 2)
   + sum_{p_i <= s} P(N = 1, hit i) 6/(h beta_i)
   + sum_{p_i > s} P(N = 1, hit i) .
```

`P(N = 0) <= 1` gives `1/h`. For the short sum,
`P(N = 1, hit i) <= q_i e^{-(M - q_i)}` and
`q_i/(h beta_i) = h^{-alpha-1} 4^{(1-alpha)p_i} <= h^{-2alpha}` (as
`p_i <= s`), so it is at most `6 M e^{-M} h^{-2alpha} = o(1)`. For the long
sum, Lemma 3.2 gives at most `e^{-M} C h^{-alpha}/s = o(1)` when
`C = O(h^alpha s^{1-alpha})`. Hence

```
P(success) <= P(N >= 2) + o(1) .
```

The independent indicators have `P(N >= 2) = 1 - prod_i(1-q_i)
- sum_i q_i prod_{j != i}(1-q_j) <= 1 - e^{-M}(1+M) + O(sum q_i^2)`, and
`mu -> 1 - e^{-mu}(1+mu)` is increasing with value `1/2` at `mu0`
(`1 - e^{-mu0}(1+mu0) = 1/2` is the definition of `mu0`). So success `1/2`
forces `M >= mu0 - o(1)`, and Lemma 3.3 gives
`C >= M h^alpha s^{1-alpha}/phi* (1-o(1))`. `[]`

R-O2W2-3 (audit, 2026-12-22). The proof is **not valid**: the one-hit term
uses `P(success | one hit at i1) <= E[R_{x*}/sum R | one hit at i1]`, which
is false (R-O2W2-2). The identification lower bound is therefore **OPEN**;
what the note proves on this side is nothing beyond the imported upper bound
of Theorem 3.5. Two further slips: `q_i/(h beta_i) = h^{-alpha-1}
4^{(1-alpha)p_i}` is at most `h^{-alpha}` for `p_i <= s` (not
`h^{-2alpha}`), and the short sum is still `6 M e^{-M} h^{-alpha} = o(1)`;
and the theorem is stated for pairwise disjoint block queries only, while
`h*_cb` ranges over all `SQ` algorithms, so Corollary 3.6 would also need a
normal-form argument that is not supplied.

**Theorem 3.5 (the algorithm attains `mu0`). [imported audited]** Theorem
3.1 of [x10-o2-constant-506.md](x10-o2-constant-506.md) (with `R-O2C-2`,
`R-O2C-3`) defines `OPT-BLK` with `t = ceil(mu0/q)` disjoint blocks at the
maximizing `p` and proves expected cost at most
`(mu0 + O(log s/s + h^{-alpha}s^alpha)) h^alpha s^{1-alpha}/phi*` and success
at least `1/2 - o(1)`. Its analysis uses only the marginals of Definition
2.1, so it applies verbatim in `SQ_cb`.

**Corollary 3.6 (exact constant of `SQ_cb`). [upper side proved from
Theorem 3.5; lower side NOT proved, R-O2W2-3, R-O2W2-4]** Define `h*_cb(L)`
by §1.3 with `SQ` replaced by `SQ_cb` and
`c_cb(L) = h*_cb(L)^alpha (log_4 h*_cb(L))^{1-alpha}/L`. Then

```
c_cb(L) -> phi*/mu0 = 0.50859...   (NOT proved; only c_cb >= phi*/mu0 - o(1) is)
```

and the two-sided window `[phi*/mu0, phi*/ln 2]` of (3.3) would be the single
point `phi*/mu0` in `SQ_cb`; only its left endpoint is established
(R-O2W2-4). In cost units the algorithm's constant is `mu0`:
`1 - e^{-mu}(1+mu) = 1/2`'s root, not `ln 2` and not `1`; whether it is the
exact constant is **OPEN**.

*Proof.* Theorem 3.5 gives `h*_cb(L) >= h` for every `h` with cost at most
`L`, i.e. `c_cb >= phi*/mu0 - o(1)`. Theorem 3.4 gives the reverse bound at
`h = h*_cb(L)`, using `L/h*_cb(L) -> 0` from the imported audited sandwich
(Theorem 3.4 of [x10-o2-threshold-506.md](x10-o2-threshold-506.md) with
`R-O2T-7`). `[]`

R-O2W2-4 (audit, 2026-12-22). Only `c_cb(L) >= phi*/mu0 - o(1)` follows
(from Theorem 3.5); the reverse inequality needs the unproved Theorem 3.4
(R-O2W2-3), so the exact constant of `SQ_cb` is **OPEN**. The proof also
cites `R-O2T-7` for `L/h*_cb(L) -> 0`: that sandwich is for `h*(L)` of the
model `SQ`, not `h*_cb`; the direction actually needed follows from Theorem
3.5 itself (`h*_cb >= c (L/log L)^{1/alpha}`). Finally Theorem 3.5 gives
success `1/2 - o(1)`, not `1/2`, so `h*_cb` is controlled at cost
`(1+o(1)) L`; the window constant is unchanged.

**Remark 3.7 (narrowed by R-O2W2-3).** The predecessor's Theorem 4.3
(`R-O2C-5`) proved `mu0` optimal only within the single-scale vote family.
The delivered Corollary 3.6 claimed to prove it optimal among all
disjoint-block algorithms of `SQ_cb`; that is **not proved** (R-O2W2-3):
the identification step would replace the hit-based bound `P(some hit)` by
the posterior mass, but one hit leaves `h beta_i` candidates of weight at
least `R_{x*}`, and the posterior mass at `x*` is not the success
probability (R-O2W2-2). The gap `mu0/ln 2 = 2.42...` between the two
constants is the size of the identification factor; closing it is **OPEN**.

## 4. The circular uniform ensemble: the transfer and its obstruction

The uniform ensemble of `SQ` draws one circular word `g` and the blocks are
its `(L-2)`-window middles `z_y = g[y+1..y+L-2]`. Two windows are disjoint,
hence independent, iff `|x - y| >= L - 2` cyclically.

**Lemma 4.1 (far-index structure, exact). [proved]** Fix `m` and `x*`. For
every `y` with `|x* - y| >= L - 2`, conditioned on `(m, x*)`, `z_y` is uniform
on `Sigma^d` and independent of `z_{x*}`. Consequently, for every query `i`
and every set `S` of queries,

```
P(y in A_i | m, x*) = beta_i ,
P( z_y|_{P_i} = w_i for all i in S | m, x* ) = 4^{-| union_{i in S} P_i |} .
```

*Proof.* `z_y` is a window disjoint from the read window at `x*`, and `g` is a
uniform circular word. `[]`

**Theorem 4.2 (the separated far set has mean `0.118... < 1`). [proved;
computed exact for the constant]** Let `Y` be a set of indices pairwise at
distance at least `L` and at distance at least `L` from `x*`, so
`|Y| >= (h-2L)/L`. For any transcript with hit set `H` and `P = sum_{i in H}
p_i`,

```
E[ sum_{y in Y} R_y / R_{x*} | m, x*, H ] = |Y| * Phi / prod_{i in H} rho_i ,
Phi = prod_i (1 + (rho_i - 1) beta_i) .
```

At the normalization `h^alpha s^{1-alpha} = L phi*/mu0` (the scale of
`OPT-BLK`), `M = mu0`, `P = p*` and `rho_i = rho_i^max`, the right side
tends to

```
(phi*/mu0) e^{mu0} (4^{-c*})^{1-alpha} = 0.118... (computed float; certified
interval (0.117, 0.119) in verifier Block E) .
```

Hence by Jensen `E[ R_{x*}/sum_y R_y ] >= 1/(1 + 0.118...) = 0.894...` on the
one-hit transcripts: the separated far set alone **cannot** give the `o(1)`
one-hit bound of Lemma 3.1.

*Proof.* Lemma 4.1 gives, for each `y in Y`, `P(y in A_i) = beta_i`
independently across `i` and across `y in Y`, so `E[R_y] = Phi`; dividing by
`R_{x*} = prod_{i in H} rho_i` gives the display. The limit: `Phi -> e^M`,
`prod_{H} rho_i -> 4^{(1-alpha)P}`, `|Y|/h -> 1/L`, `h^{alpha} s^{1-alpha} =
L phi*/mu0` by the normalization, and
`e^{mu0}(4^{-c*})^{1-alpha} = e^{mu0}4^{-(1-alpha)c*}`. `[]`

R-O2W2-5 (audit, 2026-12-22). (a) The formula
`E[sum_{y in Y} R_y/R_{x*}] = |Y| Phi/prod_{i in H} rho_i` with
`Phi = prod_i (1+(rho_i-1)beta_i)` needs the query position sets `P_i`
pairwise disjoint (true for `OPT-BLK`, the application); for overlapping
`P_i` the exact expectation is not the product: at `h = 3`, `d = 2`,
`P_1 = {0}`, `P_2 = {0,1}`, `w_1 = (0)`, `w_2 = (0,0)` it is
`r_1 r_2/16 + 3 r_1/16 + 12/16`, not
`(1+(r_1-1)/4)(1+(r_2-1)/16)` (audit verifier Block E).
(b) The limit is evaluated on a **one-hit** transcript (`P = p*`), not at a
general `H`; the display should say so. (c) The Jensen sentence is **wrong**:
Jensen gives `E[1/(1+sum_{y in Y} R_y/R_{x*})] >= 1/(1+0.118...) = 0.894...`,
and `R_{x*}/sum R <= 1/(1+sum_Y)` pointwise, so no lower bound on
`E[R_{x*}/sum R]` follows. It would contradict Lemma 3.1 at the same
normalization: `h beta_{p*} = s 4^{-c*}` with `4^{c*} in (26,27)`, so
`6/(h beta) < 162/262 = 0.618 < 0.894 = 500/559` at `s = 262`. The correct
conclusion is that the separated far set alone cannot prove the `o(1)`
one-hit bound.

**Theorem 4.3 (the cluster obstruction). [proved; exact counts]** For
`j = 1,...,d` let `ends(j) = {1,...,j} union {d-j+1,...,d}` be the symmetric
difference between the middle at `x*` and the middle at `x* + j` (cyclic).
Given a hit at query `i` (so `z_{x*}|_{P_i} = w_i`), the neighbour `x* + j`
satisfies `x* + j in A_i` with probability exactly `4^{-|P_i cap ends(j)|}`
(conditioned on `z_{x*}`; the shared positions match automatically). Hence

```
E[ |A_i cap {x*+1,...,x*+d} | ] = sum_{j=1}^{d} prod_{i in H} 4^{-|P_i cap ends(j)|} ,
```

and for a random `P` of size `p`, `E_{P}[4^{-|P cap ends(j)|}] =
(1 - (3/2) j/d)^{p}`. For `p_i` with total `P = sum_{i in H} p_i` this is
`sum_j (1 - (3/2)j/d)^{P} ~ 2d/(3P)`, which is `Omega(1)` for `P = O(s)` and
`d = L = Theta(s)`. In particular, for `P = [d]` (full middle) the count is
`0`, but then `p_i = d` and the cost is `d` per query.

At the tightest instance `L = 400`, `p = 6` (computed exact, verifier
Block F): the cluster count `sum_{j=1}^{398} (1 - 3j/796)^6` equals
`48204694267564097/1278278045691904 = 37.71...`, the separated set `Y` has
`|Y| = floor((h-2L)/L) = 1` at `h = 1200` (so the separated bound is
essentially vacuous at this instance), and `2(L-2) = 796` indices lie within
one window length.

*Proof.* The middle at `x* + j` is the middle at `x*` shifted by `j`, so it
agrees with `z_{x*}` outside `ends(j)`; on `P_i cap ends(j)` it is uniform and
matches `w_i` with probability `1/4` per position, independently. `[]`

R-O2W2-6 (audit, 2026-12-22). (a)
`E_P[4^{-|P cap ends(j)|}] = (1-(3/2)j/d)^p` is exact for `P` drawn with
replacement; for a uniform `p`-subset it is a hypergeometric expectation,
which differs (`d = 4`, `p = 2`, `j = 1`: exactly `11/32` against `25/64`;
audit verifier Block F). The asymptotic
`sum_j (1-(3/2)j/d)^P ~ 2d/(3P)` is unchanged. (b) "`d = L = Theta(s)`" is
false for every `h in R2`: `h` can be `Theta(L)`, so `s = log_4 h` is only
`Theta(log L)`; the count is `Omega(1)` for `P = O(s)` and `d >= s`. (c) The
pinned rational at `L = 400`, `p = 6` is the exact value of the displayed
formula, not of the model expectation.

**Obstruction 4.4 (what is missing, exactly).** Let `Near(x*)` be the
`2(L-3)+1 = 2L-5` indices at distance `< L-2` from `x*` (R-O2W2-7). The proof of Lemma 3.1 in the
circular model needs a lower bound on `sum_{y != x*} R_y/R_{x*}`. The two
computable parts are:

1. `sum_{y in Y} R_y/R_{x*}` for the separated far set: exact mean `0.118`,
   so no argument based on it alone can give more than `0.894` (Theorem 4.2);
2. `sum_{y in Near(x*)} R_y/R_{x*}`: the cluster count of Theorem 4.3 is
   `Omega(1)`, but the likelihood ratio `R_y/R_{x*}` for a near `y` is **not**
   a product over queries: for `y'` near `y`, the event `y' in A_i`
   conditioned on `z_y` depends on `z_y` on the shared positions with
   probability `4^{-|P_i \ shared(y,y')|}` instead of `beta_i`. The audited
   per-position lemmas (Lemma 4.1 is exact only for disjoint windows) do not
   determine this joint factor.

The missing statement, exactly, is: there is a constant `c > 0` such that for
every `SQ` algorithm in the circular uniform ensemble with exactly one hit at
query `i1`,

```
(NEAR)   E[ R_{x*}/sum_y R_y | one hit at i1 ] <= 1 - c .
```

`(NEAR)` with any `c > 0` improves the window's upper side below `1.233`; the
exact constant `mu0` needs `(NEAR)` with `c = 1 - o(1)` uniformly along
`h = h*(L)`. Neither is proved here. `(NEAR)` is a statement about the
circular ensemble; in `SQ_cb` it is Lemma 3.1.

R-O2W2-7 (audit, 2026-12-22). The indices `y` with `|x*-y| < L-2` (the
windows overlapping `z_{x*}`) number `2(L-3)+1 = 2L-5 = 795` at `L = 400`,
not `2(L-2) = 796`. The packet verifier's check `2*(L-2) == 796` is
arithmetic on the definition, not a model count.

## 5. What is proved, imported, finite, open

**Proved here.** Lemma 2.1 (posterior identity in `SQ_cb`; the displayed
factorization is repaired by R-O2W2-1); Lemma 2.2; Lemma 3.1 (one-hit
posterior-mass bound, disjoint blocks, R-O2W2-8); Lemma 3.2; Lemma 3.3
(efficiency, exact maximum); Lemma 4.1 (far-index structure); Theorem 4.2
(separated-set mean `0.118` at a one-hit transcript with disjoint queries,
R-O2W2-5); Theorem 4.3 (cluster counts, R-O2W2-6). **Not proved:** Theorem
3.4 (identification lower bound in `SQ_cb`, R-O2W2-3) and hence the lower
side of Corollary 3.6 (R-O2W2-4); Lemma 2.3 is false (R-O2W2-2).

**Imported audited (or at the recorded repaired scope).** The benchmark,
`C_506`, `R2`, `K`, `N*` (composition3 §1); `R2_small` and `G_tau`
(r2-sup3 §1.1, r2-sup5 §1.2); `SQ` and `(5.3)` (x10-o2-mid Theorem 5.3,
`R-O2M-4`); the sharp maximum (x10-o2-constant Theorem 2.2, `R-O2C-1`);
`OPT-BLK` (x10-o2-constant Theorem 3.1, `R-O2C-2`, `R-O2C-3`); the `ln 2`
lower bound and the window (x10-o2-constant Theorems 3.2, 3.3, `R-O2C-4`);
`h*(L)` (x10-o2-polylog Definition 3.1); the sandwich `R-O2T-7`.

**Finite computations (evidence for the listed instances only).**
[`verify_506_x10_o2_window2.py`](verify_506_x10_o2_window2.py) (`217` exact
checks): Block A the certified constants (`alpha`, `phi*`, `mu0`, `ln 2`,
`c*`); Block B the exact efficiency maximum; Block C the posterior identity by
full enumeration at `h = 3, 4`, `d = 2`; Block D the one-hit Chebyshev
constants at `s = 256, 1024, 4096`; Block E the separated-set constant
`0.118` in `(0.117, 0.119)`; Block F the cluster and overlap counts; Block G
mutations.

**Open.** The identification lower bound `(mu0)` in `SQ_cb` (Theorem 3.4,
R-O2W2-3) and the exact constant of `SQ_cb`; `(NEAR)` and with it the exact
constant of `h*(L)`; the exact
minimum of `s` in the support-recovery line (`R-O2SR`); the minimax/worst-case
threshold; adaptive subset queries; comparison-augmented queries; the
support-recovery half; `(SUP')` on `R2_open`; `(P-complete)` and `(P-sound)`
on `R2_open`; `(PSOUND)`; `X8'`; `O2`; milestone 2.

## 6. Finite verifier

`python3 docs/research/verify_506_x10_o2_window2.py` (standard library only;
`int`/`Fraction`; certified intervals only; no floating point in any
decision; no randomness; every block fatal; the count pinned at `217`; a
mutation block). Blocks:

* **A.** `1000/27027 < alpha < 1001/27027` by integer powers; certified
  `0.853 < phi* < 0.854`; `mu0` pinned at `(167834/100000, 167835/100000)` by
  direct sign checks of `(1+mu)e^{-mu} - 1/2`; `0.693 < ln 2 < 0.694`;
  `4^{47/20} < 26` and `27 < 4^{12/5}`, hence `47/20 < c* < 12/5`;
  `phi*/mu0 > 0.508` and `phi*/ln 2 < 1.232`.
* **B.** For `h = 4^s`, `s = 16, 24, 32`: the exact rational
  `e(x) = (19/20)^x/(s+x+4^{-x})` satisfies `e(x) <= phi* s^{alpha-1}` for
  every integer `x in [-s, s+1]` and `e(x_max) >= phi* s^{alpha-1}(1-2/s)`,
  with `s^alpha` certified; the integer maximizer is `s - floor(log_4 s) +
  O(1)`.
* **C.** Full enumeration of the codebook posterior at `h = 3`, `d = 2` (four
  answer sets of one query, three `(m, P, w)` choices, one two-query
  instance) and at `h = 4`, `d = 2`, checking exact equality with
  `R_x = prod_{i: x in A_i} rho_i`.
* **D.** At the exact rational maximizer of `f_h`, `s = 256, 1024, 4096`:
  `h beta > 4`, the Chebyshev tail `4/(h beta) <= 105/s`, and the one-hit
  posterior `2/(h beta) <= 53/s`.
* **E.** The separated-set limit `(phi*/mu0)e^{mu0}(4^{-c*})^{1-alpha}` lies in
  `(0.117, 0.119)`.
* **F.** At `L = 400`: `2(L-2) = 796`, the separated count at `h = 1200` is
  `1`, the block count is `3`, `6L/5 <= h < K`, and the overlap length at
  shift `j` is `L-2-j`.
* **G.** Nine semantic mutations, each required to fail a named check: the
  `alpha` bracket, the `phi*` floor, the `mu0` pin, the `ln 2` pin,
  `4^alpha = 20/19`, the window endpoint, the separated constant with exponent
  `-P` instead of `-(1-alpha)P`, the cluster size and the posterior identity.

## Ledger

**Question.** At exactly `epsilon = 1/20`, under the #506 scope lock, in the
`O2`/`E13` setting: can the two-sided window `[0.508, 1.233]` for the constant
of `h*(L)` be closed by an identification-based lower bound, or what exactly
obstructs it?

**Result.** Not closed in the full model; in the codebook model `SQ_cb` only
the algorithm side is proved. `OPT-BLK` attains `mu0` (Theorem 3.5, imported
audited), so `c_cb(L) >= phi*/mu0 - o(1)`; the matching identification lower
bound `(mu0)` is **OPEN**, because the delivered proof uses the false Lemma
2.3 (R-O2W2-2, R-O2W2-3), so `c_cb(L) -> phi*/mu0` is **not** proved
(Corollary 3.6 narrowed by R-O2W2-4). For the circular uniform ensemble the transfer is blocked at
the near-window cluster: the separated far set has exact mean
`0.118... < 1` (Theorem 4.2), so it cannot even prove a constant one-hit
bound by a moment argument, while the `2L-5` near indices (R-O2W2-7) have an
`Omega(1)` expected cluster count of the averaging formula (Theorem 4.3,
R-O2W2-6) but likelihood ratios that
are not products over queries (Obstruction 4.4). The missing statement
`(NEAR)` is stated exactly. The full-model window remains
`[phi*/mu0, phi*/ln 2] = [0.508..., 1.231...]` and `O2` stays **OPEN**.

**Epistemic class.** Proved here: the `SQ_cb` posterior identity, the
one-hit Chebyshev bound on the posterior mass (R-O2W2-8), the far-index
structure, the separated-set mean and the cluster count; the `SQ_cb`
identification lower bound is **OPEN** (R-O2W2-3) and the exact constant of
`SQ_cb` is not established (R-O2W2-4). Imported audited:
the benchmark, `SQ`, `(5.3)`, the sharp maximum, `OPT-BLK`, the `ln 2`
lower bound, the window, `h*(L)`, the sandwich. Computed exact: the
verifier's certified intervals and pinned rationals. Computed float
(orientation only): `0.50859...`, `1.2314...`, `1.6783...`, `0.8536...`,
`0.118...`, `0.894...`, `2.42...`. Open: `(NEAR)`, the exact constant of
`h*(L)`, and the items of Section 5.

**Assumptions.** Exactly `epsilon = 1/20` symmetric substitution; the scope
lock; `L >= 400` for the `R2` statements; the subset-query model with
query-only access (`R-O2M-4`); the uniform-truth ensemble for the positive
side and for `h*(L)`; `h in R2`; `s >= 16` where stated; `SQ_cb` only where
named.

**Evidence.** [`verify_506_x10_o2_window2.py`](verify_506_x10_o2_window2.py)
(`217` exact checks, about `3` s, every block fatal, count pinned, nine
mutations); the proofs of Sections 2-4; the imported audited statements of
Section 1.

**Failed approaches.** New in this note: the direct second-moment route on the
weighted candidate sum in `SQ_cb` fails because the weights are heavy-tailed
(exact second-moment ratio `Psi` is astronomically large at the sharp scale,
so Paley-Zygmund and Cantelli give nothing), which is why the one-hit bound
uses the answer set `A_{i1}` instead; and the separated far set in the
circular model is too small (`|Y| ~ h/L`) to reach the cluster scale. Not
repeated: the recorded list of Section 1.4.

**Recommended next packet.** (a) Prove `(NEAR)` for the circular ensemble:
bound `sum_{y in Near(x*)} R_y/R_{x*}` from below, using the joint law of
overlapping windows (the cluster members are shifts of one window, so the
exact factor `4^{-|P_i \ shared(y,y')|}` of Obstruction 4.4 is computable);
a cluster of size `Omega(L/s)` would already give the `O(1/s)` one-hit bound
and hence the exact constant `phi*/mu0`. (b) A minimax version of Theorem
3.4 (`Q_s`-aware). (c) The support-recovery half `(DET)`/`(MAR)`/guard/`(I)`.

**Branch and commit.** `research/506-s50-o2window2-20261222`, based on
`origin/optimal-noisy` at `1358a5da`; see the tip commit for this note and
the verifier. Unaudited.

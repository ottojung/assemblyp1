# Cross-length self-check at 5% noise, repaired after audit: the deconvolved spread-free check, the exact `1/(h|g|)` gap, the KEY-L analogue, and the two obstructions (#506, milestone 2, leaf O7)

Status: **research note, repaired after independent audit, no Lean, no
milestone completion.** Session 50, 2026-12-13, branch
`research/506-s50-psound2fix-20261213`, based on
`origin/research/506-s50-psound2audit-20261213` at `719cd31c`, which sits on
`origin/optimal-noisy` at `7c9a8635` through `origin/research/506-s50-psound2-20261213`
at `0ad282bd`. The independent audit is
[psound-crosslength-audit-506.md](psound-crosslength-audit-506.md) with
verifier `verify_506_psound_crosslength_audit.py`; the repairs applied here
are R-1..R-7 of that audit (Section 0 of the audit, and the repair summary
below).

It continues the audit's recommended order for leaf O7 of
[m2-gap-map-506.md](m2-gap-map-506.md) §O7: (1) exact order-`<= 9`
recovery for `h <= B` at the `N*` scale with the `1/(h|g|)` gap,
(2) a KEY-L analogue for candidates `|g| > L`, (3) cross-length
separation and the Chernoff conversion.

Exactly `epsilon = 1/20` symmetric substitution; no other noise rate.
Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506; milestone 2; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching
allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM
`O(nL)` for `n >= 1`, including preprocessing and output).

**Repair summary (R-1..R-7 of the audit).**

* **R-1 (Remark A2, Lemma C, Theorem D).** The noisy read frequency has
  mean `K^{tensor k}(D(S)/h)`, not `D(S)/h`. The check now uses the
  deconvolved statistic `P_dec = (K^{-1})^{tensor k} P_hat`, which is
  unbiased for `D(S)/h`; the variance inflation is
  `(31/28)^{2k} < 7`. Theorem D is re-proved from scratch in §3.2.
* **R-2 (Theorem D).** The branch hypothesis `U >= L` is stated. In the
  `U < L` branch the check dispatches to `Psi^sharp`, whose completeness is
  only on the rigid `R1` slice (Remark D3).
* **R-3 (general `delta`).** Remark D4 converts `0 < delta <= 1/8` to the
  integer exponent `u = ceil(max(3,t))` at the cost of a factor `5`
  (`C_0 = 2^63`).
* **R-4 (Theorem F consistency).** The pairing `n_{L-t} = n_t` needs
  KEY-L's `Dmax < 1/(2h)` and `PER-S`, not symmetry of `g` alone; the
  factor is `1/h`, not `L/h^2` (§4.1).
* **R-5 (Proposition E).** `Var(P_hat) >= L/(100n)` is impossible; the
  exact constants are `Delta = 3248/3600`, `c2 = Delta^2/16`,
  `V_0 = L c2` (§3.3).
* **R-6 (Proposition H).** The boundary is `L >= 2172`, not `L > 2150`
  (§4.3).
* **R-7 (§5.1).** The KL chain is missing a factor `1/L`.
* **R-8 (re-audit, 2026-12-13).** Theorem D as repaired in `3a21e718` is
  false without a spread hypothesis: its Bernstein exponent replaces the
  per-read variance (`<= 7`, resp. `<= 7/L` on the spread slice) by the
  mean variance `7/n`, double-counting `n`
  ([psound-crosslength-reaudit-506.md](psound-crosslength-reaudit-506.md)
  §4, verifier block [E]). The spread hypothesis
  `max_w Q_S(w) <= 1/L` is restored; Lemma C and Theorem D are re-proved
  with the correct exponent `>= G'u/960`.

Companion finite verifier:
[`verify_506_psound_crosslength.py`](verify_506_psound_crosslength.py)
(standard library only; integers and `Fraction` only; no floating
point in any decision). It checks the finite instances and constant
arithmetic of §§2-6, including the audit's counterexample as a regression
test; it checks no analytical proof.

Labels: **PROVED here** (argument in this note from the imports of
§1.3), **imported audited** (named note with an independent PASS audit,
at that scope), **VERIFIED FINITE** (exact bounded computation;
evidence for the listed instances only), **OPEN**, **REFUTED**,
**OBSTRUCTED** (a named proof route is shown not to close, with an
exact reason; not a refutation of the goal).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Exact gap lemma `\|D_w(S)/h - D_w(g)/m\| = 0` or `>= 1/lcm(h,m)` | **PROVED** (Lemma A, §2), all orders `r >= 1`, all words |
| 2 | The `1/(h\|g\|)` gap separates cross-length candidates | **REFUTED as stated**: the gap is often `0` at order 2 for `h != m` (Proposition B2, §2); separation needs the candidate's own spectrum, not the gap alone |
| 3 | Exact order-`<= 9` recovery of `h` (or of the global spectrum) from reads alone for every truth `h <= B` | **REFUTED** (Proposition B3, §2): for `L = 2`, `S = AACC` and `g = AAACCCAC` are primitive, `h = 4 != 8 = m`, and `q_S = q_g` exactly; no read-only statistic can tell them apart. This refutes the *recovery* subgoal, not the self-check (which also sees `g`) |
| 4 | Candidate-conditioned order-`<= 9` check, deconvolved statistic, `U >= L`, spread `max_w Q_S(w) <= 1/L` | **PROVED** (Theorem D, §3, as repaired by re-audit R-8): length-blind, `O(nL)` including the deconvolution, complete for every spread truth, and sound against every candidate `\|g\| <= U` whose consecutive `k`-gram spectrum differs from the truth's (in particular against the rigid `R1` slice at `|g| = h`); constants `G' = 2^23`, `C_0 = 2^60` (`C_0 = 2^63` for general `delta`). The no-spread version in `3a21e718` is **FAIL** (re-audit §4: Bernstein double-counts `n`). Candidates with an identical consecutive `k`-gram spectrum are not separated |
| 5 | Check on the rigid `B = L` slice without `U >= L` | **OPEN** for completeness: for `U < L` the check dispatches to `Psi^sharp`, complete only on the `R1` slice (Remark D3). The exact obstruction to the *raw* (non-deconvolved) pair statistic is Proposition E (§3.3); the deconvolved statistic has variance `<= 7/n` in general and `<= 7/(nL)` on the spread slice (Lemma C, repaired) |
| 6 | KEY-L analogue for `\|g\| = m > L` | **PROVED identity/integrality** (Theorem F, §4): with `p(S) = p(g)`, `Delta Var_a = (2/(hm)) sum_t (L-t) n_t(a)` with `n_t(a) in Z`; hence `Delta Var_a in (2/(hm)) Z`. **OBSTRUCTED** as a positivity lemma: a primitive instance with `Delta Var_a = 0` exists (Proposition G), unlike KEY-L; and a single quantum at `h = m = B` is not certified above the `(V)` threshold from `X5(2)` for `L >= 2172` (Proposition H). The KEY-L consistency paragraph is repaired: under `Dmax < 1/(2h)` the factor is `1/h` |
| 7 | Cross-length separation and the Chernoff conversion | **Partially proved**: the necessary KL condition is met at `C N*` only for `L <= C_0 c_B 2 lambda^2` (§5.1), and on the spread slice the direct Hellinger exponent works with the noisy factor `(28/31)^{2k}` (§5.3). The general conversion is **OPEN**; the balanced-second-moment hypothesis is not established (imported audit), and the obstruction is `p_max` (§5.3). Theorem D bypasses the conversion with the deconvolved statistic on the spread slice only |

The honest summary: this packet proves the exact gap lemma, refutes the
"gap alone separates" and "reads recover `h`" readings, proves a genuine
cross-length self-check on the deconvolved statistic for every spread
truth when `U >= L` with explicit constants, and pins the two
failures of the remaining programme to exact quantities (`Theta(L^2)`
raw pair-count variance; the KEY-L quantum `2/(hm)`). It does
not close O7 or any branch obligation.

## 1. Setting and imports

### 1.1 Benchmark (source fact)

As in [composition3-promise-506.md](composition3-promise-506.md) §1.1:
`C_506 = C_506(L)` is the class of primitive circular DNA words `S` of
length `h = |S| >= L` whose own-length `L`-spectrum fibre is a singleton
(the multiset of the `h` length-`L` windows determines `S` up to
rotation). `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`, and `q_S(y) = (1/h) sum_{p in Z_h} prod_i K(S_{p+i}, y_i)`.
`N*(B,L,delta)` is the minimax requirement with a comparator that may
know `B` but not `h` (composition3 §1.2). `t = log2(1/delta) >= 3`; for an
integer exponent `u >= 3` we take `delta = 2^-u`, so `t = u` and
`ti = ceil(max(3,t)) = u`. The general-`delta` conversion is Remark D4.

### 1.2 The check

Fix absolute integers `G' = 2^23` and `C_0 = 2^60`. (The audit suggested
`G' = 2^23`; the exact recomputation in §3.2 in fact needs only
`G' = 2^20`, so `2^23` is a sufficient, non-tight constant.) For reads
`Y_1..Y_n`, candidate `g` (`m = |g|`) and integer `u >= 3`, define

```
U        = max { v in [0, n+L+1] : G' v^4 u <= nL }        (U = 0 if none)
k        = min(9, L)
N_w      = # {(i,j) : 1 <= i <= n, 0 <= j <= L-k, Y_i[j..j+k-1] = w}   (w in Sigma^k)
M        = n (L-k+1)
P_hat(w) = N_w/M
c        = (K^{-1})^{tensor k},   K^{-1} = (15/14) I - (1/56) J
P_dec(w) = sum_{v in Sigma^k} c(w,v) P_hat(v)
D_w(g)   = # {x in Z_m : g[x..x+k-1] = w}
tau      = 1/(8 U^2)
Psi_cross(Y, g, u) accepts  iff  m <= U  and  |P_dec(w) - D_w(g)/m| <= tau for every w in Sigma^k.
```

(`tau` is used only in the `U >= L` branch; when `U = 0` the check
dispatches as below and `tau` is never formed.)

`P_dec` is a signed statistic, not a probability. The deconvolution is
exact: `K^{-1}` is the inverse of `K` (verifier block [E]), and it costs
`O(k 4^k) <= 9 * 4^9` word operations by applying the one-letter transform
along each of the `k` coordinates; no `4^k x 4^k` matrix is formed.

If `U < L`, `Psi_cross` instead requires `m = L` and runs the merged
`Psi^sharp_u` of [psound-selfcheck-506.md](psound-selfcheck-506.md)
(§2 there); under the dispatch promise that is the `B = L` case
(composition3 `X1'`(3)), which the merged note already covers. The
note proves the `U >= L` branch (Theorem D) and states what the `U < L`
branch gives (Remark D3).

`Psi_cross` is deterministic and length-blind (it sees `n, L, u`, the
reads and `g`, never `h` or `B`).

### 1.3 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| (X5-1) | `N*` nondecreasing in `B` | composition3 §X5 item 1 (audited) |
| (X5-2) | `N*(B,L,2^-u) >= B^4 u/(52500 L)` for `B > L` | composition3 §X5 item 2, via [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7 (audited); also guard-long (I1) |
| (X5-3) | `N*(L,L,2^-u) >= 10^{-8} L(u + ln L)` | composition3 §X5 item 3, via [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) §0 (audited) |
| (U-disp) | the dispatch ceiling `U` and `X1'`(3): if `B > L` then `U >= B` at `n >= (4/3) G N*/c_B` | composition3 §X1', §X5 (audited) |
| (X2'-c) | `N*(B,L,t+s') <= 5^{ceil(s'/2)} N*(B,L,t)` for `s' >= 0` | composition3 §X2'(c) (audited) |
| (OB) | `S = A^m C^{m+1}` (`m >= L`) is primitive and in `C_506(L)` | [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) §2 (OB) via its repair note Theorem OB (audited) |
| (R1) | `R1` at width `k` implies the `k`-mer spectrum has a unique rotation-class realization | [alignment-promise-check-506.md](alignment-promise-check-506.md) §1.1 (I-R1) (audited) |
| (KL-CL) | cross-length `KL(q_S||q_g) >= 2 lambda^2/(h^2 m^2)` when compositions are not proportional, `>= 32 lambda^4/B^4` for proportional `k* = 2` | [nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md) §4-§5 (audited with the `k*` qualifications) |
| (CONV) | the KL-to-Chernoff conversion needs `max_s f''(s) <= a kl`, not established; `C <= min(KL, KL')` | [regime-r2-promise-check-506.md](regime-r2-promise-check-506.md) §4, audit §3.3 (audited) |
| (PER-S) | if `Dmax < 1/(2h)` then `C_S(L-t) = C_S(t)^T` | [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) §5 Lemma PER-S (audited) |
| (KEY-L) | `h >= 2L`, `S` primitive, `p(S) = p(g)`, `Dmax < 1/(2h)` imply `h Var_t(C_a) = L E_a`, `E_a >= 0` | [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) §5 Lemma KEY-L (audited) |

The sharp `B = L` constants of `Psi^sharp` are not used in the `U >= L`
branch.

## 2. The exact gap lemma, and what it does not give

### 2.1 The gap lemma

For a circular word `W` of length `l`, `r >= 1`, offsets
`t = (t_1,...,t_r) in Z^r` and a pattern `c in Sigma^r`, put

```
D_{t,c}(W) = # { x in Z_l : W_{x+t_i} = c_i for i = 1..r }  in {0,...,l}.
```

**Lemma A (PROVED here).** *For circular words `S, g` with
`h = |S|, m = |g|`, every `r >= 1`, every offset tuple `t` and every
pattern `c`,*

```
| D_{t,c}(S)/h - D_{t,c}(g)/m |  =  | m D_{t,c}(S) - h D_{t,c}(g) | / (h m)
                               in {0}  union  [ 1/lcm(h,m), 1 ].
```

*Proof.* The numerator is an integer. If it is nonzero, its absolute
value is at least `1` (indeed at least `gcd(h,m)`, since
`m D - h D' = gcd(h,m) (m' D - h' D')`), and the ratio is at most
`max(D/h, D'/m) <= 1`. `[]`

The verifier block [B] checks the lemma exactly on binary words of
lengths `2..6` for `r <= 2`.

**Remark A2 (the read meaning; repaired, R-1).** Under `q_S` the read
letters are substituted, so for a read offset `j` and pattern `w` of
length `k <= L`,

```
Pr[Y_{j..j+k-1} = w] = (K^{tensor k} P_S)(w) =: Q_S(w),    P_S(w) := D_w(S)/h,
```

not `P_S(w)`: the first version's parenthetical ("the clean `k`-window is
a cyclic `k`-window") ignored the substitution. The clean spectrum is
recovered only after deconvolution, `(K^{-1})^{tensor k} Q_S = P_S`.
Exact counterexample (verifier block [E], the audit's `[E]`): `S = AACC`,
`L = k = 2`, `w = AA`. The clean pair law is uniform on `AA, AC, CC, CA`,
so

```
E[P_hat(AA)] = (1/4)[(19/20)^2 + (1/60)(19/20) + (1/60)^2 + (19/20)(1/60)]
             = 841/3600,    while    D_AA(S)/h = 1/4,
```

a bias of `59/3600`; the deconvolved frequency is unbiased,
`E[P_dec(AA)] = 1/4`.

### 2.2 The gap is not a separation

**Proposition B2 (PROVED here; VERIFIED FINITE, block [D]).** There are
primitive words with `h != m` whose normalised order-`2` spectra are
equal, so Lemma A's gap is `0` at `r = 2` despite `h != m`. Explicitly,
`L = 2`, `S = AACC` (`h = 4`), `g = AAACCCAC` (`m = 8`): both are
primitive and the ordered adjacent-pair multisets are `{AA, AC, CC, CA}`
and its double.

*Proof.* Direct computation: the cyclic pairs of `AACC` are
`AA, AC, CC, CA`; those of `AAACCCAC` are
`AA, AA, AC, CC, CC, CA, AC, CA`. Primitivity is checked in the
verifier. `[]`

So the `1/(h|g|)` gap is a *bound on the smallest nonzero discrepancy*,
not a guarantee that a discrepancy exists at low order. The same
example is invisible to `Psi_cross` at `L = 2` (where `k = 2`): its
normalised consecutive `2`-gram spectra agree, so every `n` accepts it
with the same probability as the truth. Whether a primitive cross-length
pair with equal consecutive `k`-gram spectra for all `k <= 9` exists for
`L >= 9` is **OPEN**: a de Bruijn Euler-circuit construction (the
`L = 2` example is its smallest case) suggests it whenever the order-`8`
graph branches, but no instance for `L >= 9` is verified here.

### 2.3 Reads alone do not recover `h`

**Proposition B3 (PROVED here; VERIFIED FINITE, block [C]).** With
`L = 2`, `S = AACC` and `g = AAACCCAC`:
(i) `S` is in `C_506(2)` (its length-`2` spectrum fibre is exactly its
rotation class, checked exhaustively over DNA words of length 4);
(ii) `g` is primitive; (iii) `q_S = q_g` exactly; (iv) `|S| != |g|`.
Consequently no estimator that sees only the reads can determine `h`,
and no order-`<= 9` "recovery of the truth's global spectrum" from
reads alone is possible for every truth.

*Proof.* `q_S = K^{tensor L} p_S` with `p_S` the length-`L` window law,
and `K` is invertible; for `L = 2`, `p_S` is the pair multiset divided
by `h`, and the two pair multisets are proportional (`g`'s is twice
`S`'s), so `p_S = p_g` and `q_S = q_g`. Primitivity and the fibre check
are finite (verifier). `[]`

This refutes the recovery subgoal, not the self-check: `Psi_cross`
also receives `g`, and can reject `g` deterministically from `g`'s own
integer spectrum even when the reads have the same law. It does show
that any argument phrased as "recover the spectrum, then compare" must
recover a *candidate-relative* quantity, not `h`.

## 3. Candidate-conditioned separation at the `N*` scale

### 3.1 Exact means, deconvolution and the variance bound

For `k <= L` and `w in Sigma^k` let `P_hat(w) = N_w/M` be the empirical
frequency of §1.2, `P_S(w) = D_w(S)/h`, `P_g(w) = D_w(g)/m`,
`Q_S = K^{tensor k} P_S` the noisy `k`-window law, and
`c = (K^{-1})^{tensor k}`.

**Lemma C (repaired, R-1; PROVED here).** *For every `w in Sigma^k`,
with `Z_i(w) = # {0 <= j <= L-k : Y_i[j..j+k-1] = w}` (so
`Z_i in [0, L-k+1]`, iid):*

```
E[P_hat(w)] = Q_S(w),                    E[P_dec(w)] = P_S(w),
Var(P_hat(w)) = Var(Z_1(w)) / (n (L-k+1)^2) <= Q_S(w)/n <= 1/n,
Var(P_dec(w)) <= (31/28)^{2k} / n < 7/n.
```

*Moreover the per-read variable `X_i(w) = sum_v c(w,v) Z_i(v)/(L-k+1)`
has range at most `(31/28)^k < 3`, and `Var(X_i(w)) <= (31/28)^{2k}`.
If `max_v Q_S(v) <= 1/L` (the spread hypothesis of Theorem D), then
`Var(P_dec(w)) <= (31/28)^{2k}/(nL) < 7/(nL)` and
`Var(X_i(w)) < 7/L`.*

*Proof.* Each window indicator has mean `Q_S(w)` by Remark A2, so
`E Z_1 = (L-k+1) Q_S(w)`. For two offsets `j, j'`,
`Cov(1_j, 1_{j'}) = E[1_j 1_{j'}] - Q_S^2 <= E[1_j] - Q_S^2 <= Q_S`.
Summing over the `(L-k+1)^2` pairs gives `Var(Z_1) <= (L-k+1)^2 Q_S(w)`
and the first variance bound. For the deconvolved statistic,
`E[P_dec] = c K^{tensor k} P_S = P_S`, and
`Var(P_dec(w)) = Var(sum_v c(w,v) P_hat(v)) <= (max_v Var(P_hat(v))) (sum_v |c(w,v)|)^2`
by Minkowski's inequality in `L^2` for the centred variables
(`Var(sum_v c_v Y_v)^{1/2} <= sum_v |c_v| Var(Y_v)^{1/2}`; re-audit
repair: the `lambda_max` chain in `3a21e718` is not valid as written,
the inequality itself is), while
`sum_v |c(w,v)| = (31/28)^k` (each row of `K^{-1}` has absolute sum
`59/56 + 3/56 = 31/28`). Hence `Var(P_dec) <= (31/28)^{2k}/n`, and
`(31/28)^18 < 7` (verifier [E]). The per-read variable has
`|X_i| <= (31/28)^k`; over the cube `p_v in [0,1]^{4^k}` its maximum is
the sum of the positive coefficients, `(1 + (31/28)^k)/2`, and its
minimum the sum of the negative ones, `(1 - (31/28)^k)/2`, so its range
is `(31/28)^k < 3` for `k <= 9` (verifier [E]). The same Minkowski bound
applied to one read gives `Var(X_i) <= (31/28)^{2k} max_v Q_S(v)`, and
applied to `P_dec` with `max_v Var(P_hat(v)) <= (max_v Q_S(v))/n` gives
the spread displays. `[]`

### 3.2 The theorem

**Theorem D (repaired, R-1, R-2 and R-8; PROVED here from §1.3).** *Let
`L >= 2`, `B >= L`, `S in C_506` with `h <= B`, `u >= 3`,
`n >= C_0 N*(B,L,2^-u)`, suppose `U >= L` and the spread hypothesis
`max_w Q_S(w) <= 1/L` (at `k = min(9,L)`). Then for every candidate
`g` with `|g| <= U`:*

* *(complete) if `g` is a rotation of `S` then
  `Pr[Psi_cross accepts g] >= 1 - 2^-u`;*
* *(spectrum-separated sound) if some `w in Sigma^k` has
  `D_w(S)/h != D_w(g)/m`, then `Pr[Psi_cross accepts g] <= 2^-u`;*
* *(rigid-slice sound) if `|g| = h` and the `k`-mer spectrum of `S` is
  `R1`, then `Pr[Psi_cross accepts g and g notin [S]] <= 2^-u`.*

*The spread hypothesis is used exactly for the factor `1/L` in the
per-read variance. Without it the theorem is false: the repaired
`3a21e718` proof inserts the mean variance `7/n` where Bernstein needs
the per-read variance, and the two-run family of re-audit §4
(`S = A^{2L}C^{2L+1}`, `w = A^9`, `L >= 402653184`, `u = 3`) satisfies
every other hypothesis while the completeness probability is
`<= 55/64 < 7/8`.*

*Proof.* Let `k = min(9,L)` and `tau = 1/(8U^2)`.

*Preliminaries.* `B <= U`: if `B = L` this is the hypothesis; if
`B > L`, `n >= C_0 N* >= C_0 B^4 u/(52500 L)` ((X5-2)) and
`C_0/52500 >= G'` (`2^60/52500 >= 2^23`, verifier [F]) give
`G' B^4 u <= nL`. Also `B <= n+L+1`: `B^4 <= nL/(G'u) <= nL`, so
`B <= (nL)^{1/4} <= n+L+1`. Hence `B` lies in the defining interval
for `U` and satisfies its condition, so `B <= U`. Hence
`h <= B <= U`.

*Concentration (R-8).* `P_dec(w)` is the average of the `n` iid variables
`X_i(w)` with mean `P_S(w)`, **per-read** variance
`sigma_per^2 = Var(X_1(w)) < 7/L` (Lemma C + spread) and range `< 3`,
so `|X_i - E X_i| <= 3` (Lemma C). Bernstein for bounded variables,
`Pr[|P_dec - P_S| >= eta] <= 2 exp(- n eta^2/(2 sigma_per^2 + M eta/3))`
with `M = 3`, at `eta = tau = 1/(8U^2)` has exponent
`n eta^2/(2 sigma_per^2 + eta)`. The denominator is at most
`14/L + 1/(8U^2) <= 15/L` (using `U >= L`, so `1/(8U^2) <= 1/L`), hence
the exponent is at least `nL/(960 U^4) >= G'u/960`, using
`U^4 <= nL/(G'u)` from the definition of `U`, in one case (no split at
`56U^2` is needed or valid without spread). This is at least
`(u+19) ln 2`: at `u = 3`, `G'*3/960 = 131072/5 >= 22*(7/10)` using
`ln 2 < 7/10`, and `G'/960 > 7/10 > ln 2`, so the difference increases
in `u` (verifier [F]; the same holds with `G' = 2^20`). The union bound over
`4^k <= 4^9 = 2^18` patterns and two tails is
`<= 2^19 2^{-(u+19)} = 2^-u`. Call the complement `E_conc`.

*Spectrum-separated.* Let `w` have `P_S(w) != P_g(w)`. By Lemma A
`|P_S(w) - P_g(w)| >= 1/(hm) >= 1/(B U) >= 1/U^2` (using `h <= B <= U`
and `m <= U`; if `B <= L` then `B = L` and `h = L`; if `m = h` the
numerator is a multiple of `h`, so the gap is at least `1/h >= 1/U`).
On `E_conc`, `|P_dec(w) - P_g(w)| >= 1/U^2 - tau > tau`, so the check
rejects: `2 tau = 1/(4U^2) < 1/U^2`.

*Same length, rigid.* If `|g| = h` and the check accepts on `E_conc`,
then for every `w`,
`|D_w(S)/h - D_w(g)/h| <= 2 tau < 1/h` (as `h <= U`), so
`D_w(S) = D_w(g)` for every `w`: the `k`-spectra agree. `R1` then gives
`g in [S]` by (R1).

*Complete.* If `g in [S]`, then `m = h` and `D_w(g) = D_w(S)` for all
`w`, so the mean is `P_S(w)` and `E_conc` accepts. `[]`

**Remark D2 (what Theorem D gives a branch).** Wrapped around any branch,
`Psi_cross` is `(P-sound)` against every wrong output within `U` whose
consecutive `k`-gram spectrum differs from the truth's (this includes
the `R1` slice at `|g| = h`, and all candidates separated at any
consecutive order), and `(P-complete)` for every spread truth whenever
the branch returns a rotation of `S` and `U >= L` (both halves are for
spread truths; the concentration is what fails without spread).
Unlike `Psi^sharp` of the merged note, its completeness is not confined
to `h = L`. It does not handle candidates whose consecutive `k`-gram
spectrum agrees with the truth's (the `L = 2` example of §2.2 is such a
candidate, with `q_S = q_g`), nor same-length non-`R1` truths; it needs
`U >= L` and spread.

**Remark D3 (the `U < L` branch).** Theorem D does not cover `U < L`.
In that branch `Psi_cross` requires `m = L` and runs `Psi^sharp`, which
is sound for every truth `|S| <= B` but complete only on the rigid
`B = L` `R1` slice `{h = L, S R1 at width min(9,L)}` (merged note;
[psound-selfcheck-506.md](psound-selfcheck-506.md); those guarantees
carry the merged note's own constants `2^203`/`2^206`, not this note's
`C_0 = 2^60`/`2^63`). Non-`R1` primitive
truths exist at `h = L`, so completeness fails there. The hypothesis
`U >= L` is not redundant: at `B = L` the yardstick is only
`10^{-8} L(t + ln L) <= N* <= 15000 L(t + ln L)` ((X5) items 3-4), and if
`N*` were at its lower bound then at `L = 1000`, `u = 3`,
`n = C_0 10^{-8} L(u + ln L)` one has `n < G' L^3 u`, i.e. `U < L`
(verifier [F], certified `ln 1000` bounds by an exact atanh series with
geometric tail). Nothing imported excludes that value of `N*`. What is
lost relative to the first version is exactly this branch's completeness:
Theorem D's three bullets are proved for `U >= L`, and the `U < L`
branch keeps only the merged note's rigid-slice statement.

**Remark D4 (general `delta`, R-3).** For `0 < delta <= 1/8` put
`t = log2(1/delta) >= 3` and `u = ceil(max(3,t)) = ceil(t)`, so
`2^-u <= delta` and `0 <= u - t <= 1`. By (X2'-c) with `s' = u - t`,
`N*(B,L,2^-u) <= 5 N*(B,L,delta)`. Hence with `C_0' = 2^63 >= 5 * 2^60`
(`2^63 = 8 * 2^60`; re-audit repair of the `=` slip)
the theorem holds with `delta` in place of `2^-u` and `C_0'` in place of
`C_0`, the failure bound being `2^-u <= delta` (verifier [F]).

**Remark D5 (what is exact and what is not tight).** The read count is
`n >= C_0 N*` (`C_0 = 2^63` for general `delta`); the deconvolution adds
`O(k 4^k)` time but no reads. The worst-case time is `O(nL)`: counting
all `k`-mers is `O(nL)`; the transform is `O(k4^k) = O(1)`; first check
`m <= U` (an `O(1)` length comparison, so an over-long candidate costs
no scan), then computing `D_w(g)` is one `O(m)` scan with
`m <= U <= (nL/(G'u))^{1/4} <= nL`; the header (computing `U` by binary
search over `[0, n+L+1]`, or by a linear scan bounded by `U <= nL`) is
`O(nL)` on every input, including undersampled `n >= 1`. The constants
`G' = 2^23`, `C_0 = 2^60` are sufficient but not tight: the exponent
bound `G'u/960` already holds with `G' = 2^20` (verifier [F]), and
`C_0 c_B >= G'` holds with `C_0 = 2^60`.

### 3.3 The exact obstruction of the raw statistic

**Proposition E (repaired, R-5; PROVED here; VERIFIED FINITE, block
[G]).** Let `m >= L` and `S = A^m C^{m+1}` (so `h = 2m+1` and
`S in C_506` by (OB)). Let `X` be the number of adjacent `AA` pairs in a
length-`L` read, and
`Delta := (19/20)^2 - (1/60)^2 = 3248/3600`. If `L <= m/2` then

```
Var(X) >= (1/16)(L-1)^2 Delta^2,   hence   sigma^2 := n Var(P_hat_{AA}) >= c2 := Delta^2/16.
```

The first version's displayed `Var(P_hat_{AA}) >= L/(100n)` is
impossible: always `Var(P_hat_{AA}) <= 1/(4n)` (Popoviciu), which
contradicts it for `L > 25`. With `V_0 := L sigma^2 >= L c2` and `U`
maximal (`G'(U+1)^4 u > nL` at the `N*` scale, `(U+1)^4 <= 16U^4` for
`U >= 1`), the raw-statistic Bernstein exponent is at most
`n/(128 U^4 c2) < G'u/(8 V_0)`. At `L = 2^22`, `u = 3`, `G' = 2^20`
this is `151875/82418 < 8*(69/100) < (u+5) ln 2`, and the ceiling
constant needed to reach `(u+5) ln 2` is at least
`3975390691328/1265625 > 2^20` (verifier [G]). This obstructs the *raw*
pair-count statistic at `G' = 2^20`; it does not obstruct the
deconvolved statistic, whose variance is `<= 7/n` (Lemma C).

*Proof.* Condition on the clean start `p`.
`E[X|p] = sum_{j=0}^{L-2} f(S_{p+j}) f(S_{p+j+1})` with `f(A) = 19/20`,
`f(not A) = 1/60`. If the window lies inside the `A`-run (`m-L+1`
starts) then `E[X|p] = (L-1)(19/20)^2`; if it lies inside the `C`-run
(`m+2-L` starts) then `E[X|p] = (L-1)(1/60)^2`; for `L <= m/2` both start
sets have probability `>= 1/4` under the uniform start. A variable
taking two values at distance `Delta` with probabilities
`p_1, p_2 >= 1/4` has variance at least
`p_1 p_2/(p_1+p_2) Delta^2 >= p_1 p_2 Delta^2 >= (1/16) Delta^2`
(minimise over the mean; `p_1+p_2 <= 1`), and conditioning only
increases variance (`Var(X) >= Var(E[X|p])`), with
`Delta = (L-1) 3248/3600`.
The variance of `P_hat` is `Var(X)/(n(L-1)^2) >= c2/n`. The Bernstein
exponent with `sigma^2 >= c2` is at most
`n eta^2/(2 c2) = n/(128 U^4 c2)`; at the `N*` scale the cap is inactive
and `U >= 1` (`n >= C_0 N* >= C_0 10^{-8} L(u + ln L)` is enormous, so
`G'u <= nL` (hence `U >= 1`) and `G'u n^3 > L` (hence `v = n` already
fails the `U` condition, so `U < n <= n+L+1` and maximality applies to
`U+1`)), so
`G'(U+1)^4 u > nL` gives `n/U^4 < 16 G'u/L` and the
bound `G'u/(8 c2 L)`. `[]`

So `X5(2)` alone does not certify concentration of the raw pair
statistic at `C N*`: the worst-case per-read variance grows like `L`,
and with it the necessary `G'`. Closing the general case for the raw
statistic needs either a variance-efficient statistic or an upper bound
on `N*` (gap map O8 `X5(5)`, open); the deconvolved statistic is
variance-efficient **on the spread slice** (§3.2) -- this two-run truth
is not spread (`Q_S(A^9) > 1/L` at `L = 9`, `m = 18`; re-audit verifier
[D]), and without spread the deconvolved per-read variance is `O(1)`
while `tau = Theta(1/U^2)` at `U^4 ~ nL/(G'u)`, which is exactly the
re-audit counterexample regime.

## 4. The KEY-L analogue for `|g| = m > L`

### 4.1 The exact identity and its integrality

Let `C_a^S(p) = # {i in [0,L-1] : S_{p+i} = a}` for the length-`L`
window of a circular word `S` at `p in Z_h`, and
`Var_t^S(C_a) = (1/h) sum_p (C_a^S(p) - L c_a(S))^2`,
`D(S) = sum_a Var_t^S(C_a)`. Let
`C_S(t; a, a) = # {x in Z_h : S_x = a, S_{x+t} = a}`.

For `|g| != L` extend the guard-long definition of the spectrum gap by
comparing lag-`s` pair frequencies of `S` at absolute lag `h-L+s` with
those of `g` at lag `s`:
`Dmax(S,g) = max_{1 <= s <= L-1} max_{a,b} |A_S(h-L+s)_{a,b} - A_g(s)_{a,b}|`,
`A_W(t)_{a,b} = (1/|W|) # {x : W_x = a, W_{x+t} = b}` (for `|g| = L`
this is the guard-long `Dmax` transposed, and the max is the same).

**Theorem F (PROVED here).** *Let `L <= min(h,m)`, `p_a(S) = p_a(g)`
for all `a`. For every letter `a`, with*
`n_t(a) = m C_S(t;a,a) - h C_g(t;a,a) in Z`,

```
Var_t^S(C_a) - Var_t^g(C_a) = (2/(hm)) sum_{t=1}^{L-1} (L-t) n_t(a).
```

*In particular the left side lies in `(2/(hm)) Z`; if it is nonzero its
absolute value is at least `2/(hm)`.*

*Proof.* `sum_p C_a(p)^2 = L c_a + 2 sum_{t=1}^{L-1} (L-t) C_S(t;a,a)`
(each ordered pair of offsets `(i,j)` contributes `C_S(j-i)`, `L-t`
offsets for distance `t`, and `C_S(-t) = C_S(h-t) = C_S(t)` on the
diagonal by cyclic symmetry). Dividing by `h` and subtracting the
(equal) mean squares `(L c_a)^2` for `S` and `g` gives the identity. `[]`

**Consistency with KEY-L (repaired, R-4).** The first version said that
when `m = L`, "cyclic symmetry of `g` gives `n_{L-t} = n_t`". It does
not: `n_{L-t} = L C_S(L-t) - h C_g(L-t)`, and only the `g` term is
symmetric. Exact counterexample (verifier [J]): `S = AAACCC`,
`g = AACC`, `L = 4`, `a = A`: `n_1 = 2`, `n_3 = -6` (and `n_2 = 4`),
while `p` is equal. What makes the pairing true is the KEY-L
hypothesis: for `m = L`, `h >= 2L`, `p(S) = p(g)` and `Dmax < 1/(2h)`,
Lemma (PER-S) gives `C_S(L-t) = C_S(t)^T`, and cyclic symmetry of `g`
gives `C_g(L-t) = C_g(t)^T`, hence `n_{L-t} = n_t` on the diagonal.
Then `sum_t (L-t) n_t = (L/2) sum_t n_t` and the identity reads

```
Delta Var = (1/h) sum_t n_t        (since (2/(hL))(L/2) = 1/h),
```

not `(L/h^2) sum_t n_t`: exact counterexample (verifier [J]),
`h = 10`, `L = 6`, `S = AAACACCACC`, `g = AACACC`, `a = A`,
`Dmax = 1/30 < 1/(2h) = 1/20`: `Delta Var = 3/5 = (1/h) sum_t n_t`, but
`(L/h^2) sum_t n_t = 9/25`. With (KEY-L)'s `sum_t n_t = L E_a` the
repaired identity is exactly KEY-L's `Delta Var = (L/h) E_a` (at
`m = L` the `g`-window variance vanishes). The verifier block [J]
checks the identity exactly on a grid of small instances.

### 4.2 KEY-L positivity fails for `|g| > L`

**Proposition G (PROVED here; VERIFIED FINITE, block [K]).** With
`L = 2`, `S = AACC` (`h = 4`), `g = AAACCCAC` (`m = 8`), both primitive
and `p` equal, one has `Var_t^S(C_a) = Var_t^g(C_a)` for every `a`
(hence `Delta Var_a = 0` for every `a`).

*Proof.* Exact window-count distributions at `L = 2`: for `S`, the
counts of `A` are `2,1,0,1` (mean 1), variance `1/2`; for `g` they are
`2,2,1,0,0,1,1,1` (mean 1), variance `1/2`; the `C` counts are the
complements. Moreover the normalised pair spectra agree (Proposition
B2), so `Dmax(S,g) = 0` in the definition above: the failure is not
caused by a large lag gap. Verifier [K]. `[]`

So the KEY-L conclusion "primitivity forces `E_a >= 1`" has no analogue
at `m > L`: the integrality quantum can vanish, and with it the variance
separation. (In KEY-L the pairing `t <-> L-t` is available only because
`g` has period `L` and `Dmax < 1/(2h)`; for `m > L` the `g`-side
autocorrelation has period `m`, and `n_{L-t} != n_t` is possible.)

### 4.3 Even a nonzero quantum is below the `(V)` threshold

**Proposition H (PROVED arithmetic; VERIFIED FINITE, block [H]; R-6).**
Suppose `h, m <= B`, `B > L`, and `Delta Var_a != 0`. The smallest
possible nonzero quantum is `2/(hm) >= 2/B^2` (at `h = m = B`), and the
`(V)` threshold of `Psi_long` at `n` is
`tau_V^2 = (9/5) L^3 (u+2)/n`. `X5(2)` gives `n >= C_0 c_B B^4 u/L`
only, hence `tau_V^2 <= 3 L^4/(C_0 c_B B^4)` (using `(u+2)/u <= 5/3`),
i.e. at that scale a single quantum at `h = m = B` has

```
lambda^4 (2/B^2)^2 / tau_V^2  >=  4 lambda^4 C_0 c_B / (3 L^4),
```

which is `> 1` for `L^4 < 4 lambda^4 C_0 c_B/3` and `< 1` for
`L >= 2172` (the ratio is `1.00020...` at `L = 2171` and
`0.9983...` at `L = 2172`; verifier [H]). So for `L >= 2172` the scale
permitted by `X5(2)` does not certify detection of even one quantum:
one would need an upper bound
`n <= lambda^4 (2/B^2)^2 C_0 c_B B^4/(3L^4)` on the true `N*`, which
`X5(2)`-`X5(4)` do not give (`X5(5)` is open). The integrality alone
therefore does not close the range, and a closing argument would have
to force `Omega(L)` quanta. Proposition G shows the quantum can be
zero, so no primitivity argument of the KEY-L type is available to
force even one.

## 5. Cross-length separation and the Chernoff conversion

### 5.1 What the KL inventory gives

The audited cross-length KL bounds (KL-CL) are `2 lambda^2/(h^2 m^2)`
(non-proportional) and `32 lambda^4/B^4` (proportional, `k* = 2`). At
`n >= C_0 N* >= C_0 c_B B^4 u/L` the first gives

```
n KL >= C_0 c_B 2 lambda^2 u / L >= u     iff     L <= C_0 c_B 2 lambda^2
```

(repair R-7: the first version dropped the factor `1/L`). Since
`C_0 c_B 2 lambda^2 = 16140901064495857664/421875 = 38259913634360.55...`
and `2 lambda^2 = 392/225 > 1`, the *necessary* condition of the binary
testing lemma is comfortably satisfied for `L <= 3.82*10^13`, but not
uniformly in `L`; the displayed chain does not give it beyond that.
(Verifier [I].)

### 5.2 Why that is not a test

A KL lower bound is not a Chernoff lower bound: `C(q_S, q_g) <=
min(KL, KL')` (CONV), so large KL does not imply a good test exponent.
The conversion used in [regime-r2-promise-check-506.md](regime-r2-promise-check-506.md)
Lemma 4.1 needs the balanced second moment `max_s f''(s) <= a kl`, which
the audit records as **not established** (it fails with `a = 4` on the
exact pair `q_01, q_0011`). This packet does not assume it.

### 5.3 What is available instead

For two Bernoulli probabilities `p, p'` with `gamma = |p - p'|` and
`p_max = max(p,p')`, the Hellinger exponent obeys

```
H^2 = (1/2)(sqrt p - sqrt p')^2 = gamma^2 / (2 (sqrt p + sqrt p')^2) >= gamma^2/(8 p_max).
```

Applied to the *noisy* pair family: `gamma = |Q_S(v) - Q_g(v)|` and
`p_max <= 1`. Since `P_S - P_g = c (Q_S - Q_g)` and every row of `c` has
absolute sum `(31/28)^k`, for the maximising word `v`,
`gamma_v >= (28/31)^k |P_S(w) - P_g(w)| >= (28/31)^k/(hm)` (at some
word `v`, by the triangle inequality; re-audit wording repair). Hence
the Hellinger exponent at that `v` is at least
`(28/31)^{2k}/(8 h^2 m^2) >= (28/31)^18/(8 B^2 U^2)`, and at
`n >= C_0 N*` with `U^4 <= nL/(G'u)` it is at least
`(28/31)^18 sqrt(C_0 c_B G') u/(8L)`, which is below `u` once
`L >= 2^30` (verifier [L]): the noisy Hellinger route is short by the
factor `L`, the `p_max` obstruction. Had `max Q` been bounded by `1/L`,
the same chain (with `B^2 U^2` bounded via `(X5-2)` and the definition
of `U`) would give `>= (28/31)^18 sqrt(C_0 c_B G') u/8 >= u` (verifier
[L], sqrt form; the earlier `C_0 c_B` form needs `m <= B`).
So the Chernoff conversion is *bypassed* on the spread slice at best,
not proved in general, and the remaining obstruction is `p_max`.
Theorem D bypasses this detour on the spread slice: the deconvolved
statistic has variance `<= 7/(nL)` there, so the direct Bernstein
argument needs no Hellinger exponent -- but it does need spread
(re-audit §4).

## 6. Finite verifier

`python3 docs/research/verify_506_psound_crosslength.py` (standard
library and `Fraction`; exact; no randomness; no floating point in any
decision; a few seconds) checks:

* **[A]** `69/100 < ln 2 < 7/10` by the `atanh(1/3)` series with exact
  geometric tail;
* **[B]** Lemma A exactly on binary words `h, m = 2..6` for `r <= 2`,
  and that zero gaps with `h != m` occur;
* **[C]** Proposition B3: `S = AACC` and `g = AAACCCAC` are primitive,
  the pair multiset of `g` is twice that of `S`, the normalised pair laws
  agree, and the length-`2` spectrum fibre of `S` over all DNA words of
  length 4 is exactly its rotation class;
* **[D]** Proposition B2: the normalised order-`2` spectra agree despite
  `h != m`, and the order-`3` spectra differ;
* **[E]** R-1: the audit's regression counterexample
  `E[P_hat(AA)] = 841/3600 != 1/4 = D_AA(S)/h` for `S = AACC`, `L = 2`;
  `K K^{-1} = I`; the maximum absolute column sum `31/28` of `K^{-1}`;
  `E[P_dec(AA)] = 1/4`; `(31/28)^18 < 7`; the range `(31/28)^9 < 3`;
* **[F]** Theorem D constants (R-8 spread form): `C_0 c_B >= G'`; the
  spread denominator bound `14/L + 1/(8U^2) <= 15/L`; the exponent bound
  `G' u/960 >= (u+19) ln 2` at `u = 3` with slope `G'/960 > 7/10` (all
  `u >= 3`), and the same with `G' = 2^20`;
  `2 tau < 1/U^2`; `B <= U` implies `1/(B U) >= 1/U^2`; the `delta`
  conversion `2^63 >= 5 * 2^60` and `2^-ceil(t) <= 2^-t`; the
  non-redundance of `U >= L` (certified `ln 1000` bounds and
  `n < G' L^3 u` at the `X5(3)` lower bound);
* **[G]** Proposition E: the exact pair-count variance of the two-run
  family is `>= (1/16)(L-1)^2 Delta^2` on the grid `m = 2..10`,
  `L = 2..min(m,9)`; `Delta = 3248/3600` (not `3249/3600`);
  `Var(P_hat) <= 1/(4n)`, so `L/(100n)` fails at `L = 100`; the raw
  exponent bound `151875/82418 < 8*(69/100)` at `L = 2^22`, `u = 3`,
  `G' = 2^20`; the required constant `3975390691328/1265625 > 2^20`;
  and that `V_0 = L c2` is neither `L/100` nor `3L/20`;
* **[H]** Proposition H: the first `L` with the ratio below `1` is
  `2172`, and the ratio at `L = 2151` is still above `1`;
* **[I]** §5.1: `C_0 c_B 2 lambda^2 < 2^46` and `> 2^45`, and the chain
  without `/L` fails at `L = 2^46`;
* **[J]** Theorem F on a grid of exact instances, the quantum
  `|Delta Var| >= 2/(hm)`, the pairing counterexample `n_1 = 2`,
  `n_3 = -6`, and the `Dmax` instance where `Delta Var = (1/h) sum n_t`
  differs from `(L/h^2) sum n_t`;
* **[K]** Proposition G: the zero instance at `L = 2`, primitivity,
  equal `p`, and `Dmax = 0`;
* **[L]** §5.3: `(28/31)^36 C_0 c_B G'/64 >= 1` (spread sqrt form) and
  `< (2^30)^2` (with `p_max <= 1` the exponent bound is below `u` at
  `L = 2^30`); and the Hellinger inequality on an exact rational grid.

Recorded output (2026-12-13): `OK: all psound-crosslength checks passed`.

The computations are evidence for the finite instances listed; the
all-parameter statements are the lemmas and theorems above.

## 7. Ledger

**Question.** At exactly `epsilon = 1/20` and under the #506 scope lock,
can the shared self-check be pushed past the rigid `B = L` slice: (1) by
exact order-`<= 9` recovery for every truth `h <= B` at the `N*` scale
using the `1/(h|g|)` cross-length gap, (2) by a KEY-L analogue at
`|g| > L`, (3) by cross-length separation plus the Chernoff conversion?
And after the independent audit: can its main theorem be repaired?

**Result.** (1) The exact gap lemma is proved (Lemma A), but it is not a
separation: normalised order-`2` spectra can agree for `h != m`
(Proposition B2), and for `L = 2` there are a truth `S = AACC in C_506`
and a primitive `g = AAACCCAC` with `q_S = q_g` and `h != m`
(Proposition B3), so reads alone cannot recover `h` or the global
spectrum. What survives is a candidate-conditioned check (Theorem D):
on the deconvolved statistic `P_dec = (K^{-1})^{tensor k} P_hat`, with
`U >= L` and the spread hypothesis `max_w Q_S(w) <= 1/L` (R-8),
`Psi_cross` is length-blind, `O(nL)`, complete for every spread truth,
and sound against every candidate within the dispatch ceiling `U`
whose consecutive `k`-gram spectrum differs from the truth's
(including the `R1` slice at `|g| = h`), with `G' = 2^23`,
`C_0 = 2^60` (`2^63` for general `delta`). The no-spread version is
false (re-audit §4). (2) The KEY-L analogue is proved as an identity and integrality
(Theorem F: `Delta Var_a in (2/(hm)) Z`), but its positivity fails
exactly (Proposition G: a primitive zero instance) and its quantum is
not certified above the `(V)` threshold from `X5(2)` for `L >= 2172`
(Proposition H); the KEY-L consistency paragraph is repaired to use
`Dmax`/`PER-S` and the factor `1/h`. (3) The KL inventory satisfies the
necessary condition at `C N*` only for `L <= C_0 c_B 2 lambda^2`
(§5.1), but the Chernoff conversion is not available in general (CONV);
on the spread slice the direct Hellinger computation works with the
noisy factor `(28/31)^{2k}` (§5.3), and Theorem D bypasses it on the
spread slice. The
remaining obstruction to all three is the per-read variance inflation of
the raw statistic, `Theta(L^2)` on the two-run truth (Proposition E), or
equivalently `p_max` up to `1`.

**Epistemic class.** New proofs modulo audited imports (Lemma A,
Lemma C, Theorem D, Theorem F); exact finite refutations/examples
(Propositions B2, B3, E, G, H, VERIFIED FINITE); imported audited
inventory (KL-CL, CONV, R1, OB, X5, X2', PER-S, KEY-L). Not Lean, no
lower bound for the benchmark, no milestone completion.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented uniform-start common-length
reads; `N*` with a `B`-knowing comparator; integer `u >= 3` (or
`u = ceil(max(3,t))` for general `delta`); `U >= L` and spread
`max_w Q_S(w) <= 1/L` in Theorem D; the §1.3 imports at their audited
scopes.

**Evidence.** Lemmas A, C; Theorems D, F; Propositions B2, B3, E, G, H;
`verify_506_psound_crosslength.py`; the audited notes of §1.3; the
independent audit [psound-crosslength-audit-506.md](psound-crosslength-audit-506.md)
with `verify_506_psound_crosslength_audit.py`; the independent re-audit
[psound-crosslength-reaudit-506.md](psound-crosslength-reaudit-506.md)
with `verify_506_psound_crosslength_reaudit.py` (R-8).

**Failed approaches.** Treating the `1/(h|g|)` gap as a separation
(Proposition B2). Recovering `h` or the global spectrum from reads
(Proposition B3: identical read laws for different lengths). Using the
raw noisy `k`-mer frequency as if unbiased for the clean spectrum
(the audit's counterexample; repaired by deconvolution). Dropping the
spread hypothesis while keeping only `Var(P_dec) <= 7/n` (the `3a21e718`
Bernstein exponent double-counts `n`; re-audit Paley-Zygmund two-run
family). Rounding
integer spectra at general `h` (the estimator does not know `h`, which
is unrecoverable). KEY-L positivity at `|g| > L` (Proposition G).
Deriving `n_{L-t} = n_t` from `g`'s symmetry alone (needs
`Dmax`/`PER-S`). Converting the KL inventory into a Chernoff exponent
without the balanced second-moment hypothesis (CONV). Hoping the `(V)`
threshold absorbs the `2/(hm)` quantum at the `X5(2)` scale
(Proposition H).

**Recommended next packet.** (i) (Done by re-audit R-8: spread restored,
Bernstein corrected.) A statistic that is variance-efficient without
spread at the `C N*` scale, or a proof that none exists within this
packet's scope -- the two-run obstruction is exact for the raw and
deconvolved `k`-mer statistics. (ii) Replace the crude per-read pair-count variance by
an exact autocorrelation bound on `C_506` truths, or prove an upper
bound on `N*` for the two-run family (the `X5(5)`/O8 direction).
(iii) For same-length non-`R1` truths, a per-piece completeness tag as
in `X10'` (gap map O4). (iv) The KEY-L analogue at `|g| > L` needs a
primitivity argument forcing `Omega(L)` quanta or a different statistic;
Proposition G rules out the naive one.

**Branch and commit.** Originally `research/506-s50-psound2fix-20261213`
(`3a21e718`); R-8 repairs applied on
`research/506-s50-psound2reaudit-20261213` (based on
`origin/research/506-s50-psound2fix-20261213` at `ee1e49bb`, merged with
`origin/optimal-noisy`); this note and `verify_506_psound_crosslength.py`
are committed on it (signed; see branch history).

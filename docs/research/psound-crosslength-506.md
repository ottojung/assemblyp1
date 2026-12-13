# Cross-length self-check at 5% noise: the exact `1/(h|g|)` gap, the KEY-L analogue, and the two obstructions (#506, milestone 2, leaf O7)

Status: **research note, unaudited, no Lean, no milestone completion.**
Session 50, 2026-12-13, branch `research/506-s50-psound2-20261213`,
based on `origin/optimal-noisy` at `7c9a8635` (merge 137, which
integrates [psound-selfcheck-506.md](psound-selfcheck-506.md) with its
audit [psound-selfcheck-audit-506.md](psound-selfcheck-audit-506.md)).
It continues the audit's recommended order (audit §11) for leaf O7 of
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

Companion finite verifier:
[`verify_506_psound_crosslength.py`](verify_506_psound_crosslength.py)
(standard library only; integers and `Fraction` only; no floating
point in any decision). It checks the finite instances and constant
arithmetic of §§2-6; it checks no analytical proof.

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
| 4 | Candidate-conditioned order-`<= 9` check on the spread slice `max_{a,b} pi_S(a,b) <= 1/L` | **PROVED** (Theorem D, §3): length-blind, `O(nL)`, complete for every truth, and sound against every candidate `\|g\| <= U` whose consecutive `k`-gram spectrum differs from the truth's (in particular against the rigid `R1` slice at `|g| = h`); constants `G' = 2^20`, `C_0 = 2^60`. Candidates with an identical consecutive `k`-gram spectrum are not separated |
| 5 | Same, without the spread hypothesis | **OPEN**; the exact obstruction is the two-run truth `A^m C^{m+1} in C_506`, whose per-read pair-count variance is `Omega(L^2)` (Proposition E, §3), so the Bernstein exponent given only by `X5(2)` is short by a factor `Theta(L)` |
| 6 | KEY-L analogue for `\|g\| = m > L` | **PROVED identity/integrality** (Theorem F, §4): with `p(S) = p(g)`, `Delta Var_a = (2/(hm)) sum_t (L-t) n_t(a)` with `n_t(a) in Z`; hence `Delta Var_a in (2/(hm)) Z`. **OBSTRUCTED** as a positivity lemma: a primitive instance with `Delta Var_a = 0` exists (Proposition G), unlike KEY-L; and a single quantum at `h = m = B` is not certified above the `(V)` threshold from `X5(2)` for `L > 2150` (Proposition H) |
| 7 | Cross-length separation and the Chernoff conversion | **Partially proved**: the necessary KL condition is met at `C N*` (§5.1), and on the spread slice the direct Hellinger exponent replaces the conversion (Theorem D). The general conversion is **OPEN**; the balanced-second-moment hypothesis is not established (imported audit), and the obstruction is again `p_max` (§5.3) |

The honest summary: this packet proves the exact gap lemma, refutes the
"gap alone separates" and "reads recover `h`" readings, proves a genuine
cross-length self-check on the spread slice with explicit constants, and
pins the two failures of the remaining programme to exact quantities
(`Theta(L^2)` pair-count variance; the KEY-L quantum `2/(hm)`). It does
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
know `B` but not `h` (composition3 §1.2). `t = log2(1/delta) >= 3`;
for an integer exponent `u >= 3` we take `delta = 2^-u`, so `t = u` and
`ti = ceil(max(3,t)) = u`.

### 1.2 The check

Fix absolute integers `G' = 2^20` and `C_0 = 2^60`. For reads
`Y_1..Y_n`, candidate `g` (`m = |g|`) and integer `u >= 3`, define

```
U        = max { v in [0, n+L+1] : G' v^4 u <= nL }        (U = 0 if none)
k        = min(9, L)
N_w      = # {(i,j) : 1 <= i <= n, 0 <= j <= L-k, Y_i[j..j+k-1] = w}   (w in Sigma^k)
D_w(g)   = # {x in Z_m : g[x..x+k-1] = w}
M        = n (L-k+1)
tau      = 1/(8 U^2)
Psi_cross(Y, g, u) accepts  iff  m <= U  and  |N_w/M - D_w(g)/m| <= tau for every w in Sigma^k.
```

If `U < L`, `Psi_cross` instead requires `m = L` and runs the merged
`Psi^sharp_u` of [psound-selfcheck-506.md](psound-selfcheck-506.md)
(§2 there); under the dispatch promise that is the `B = L` case
(composition3 `X1'`(3)), which the merged note already covers. The
note proves the `U >= L` branch.

`Psi_cross` is deterministic and length-blind (it sees `n, L, u`, the
reads and `g`, never `h` or `B`).

### 1.3 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| (X5-1) | `N*` nondecreasing in `B` | composition3 §X5 item 1 (audited) |
| (X5-2) | `N*(B,L,2^-u) >= B^4 u/(52500 L)` for `B > L` | composition3 §X5 item 2, via [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7 (audited); also guard-long (I1) |
| (X5-3) | `N*(L,L,2^-u) >= 10^{-8} L(u + ln L)` | composition3 §X5 item 3, via [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) §0 (audited) |
| (U-disp) | the dispatch ceiling `U` and `X1'`(3): if `B > L` then `U >= B` at `n >= (4/3) G N*/c_B` | composition3 §X1', §X5 (audited) |
| (OB) | `S = A^m C^{m+1}` (`m >= L`) is primitive and in `C_506(L)` | [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) §2 (OB) via its repair note Theorem OB (audited) |
| (R1) | `R1` at width `k` implies the `k`-mer spectrum has a unique rotation-class realization | [alignment-promise-check-506.md](alignment-promise-check-506.md) §1.1 (I-R1) (audited) |
| (KL-CL) | cross-length `KL(q_S||q_g) >= 2 lambda^2/(h^2 m^2)` when compositions are not proportional, `>= 32 lambda^4/B^4` for proportional `k* = 2` | [nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md) §4-§5 (audited with the `k*` qualifications) |
| (CONV) | the KL-to-Chernoff conversion needs `max_s f''(s) <= a kl`, not established; `C <= min(KL, KL')` | [regime-r2-promise-check-506.md](regime-r2-promise-check-506.md) §4, audit §3.3 (audited) |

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

The verifier block [B] checks the lemma exactly on all binary words of
lengths `2..6` for `r <= 2` (443712 comparisons).

**Remark A2 (the read meaning).** Under `q_S`, for a read offset `j` and
pattern `w` of length `k <= L`, `Pr[Y_{j..j+k-1} = w] = D_w(S)/h`
(the average start is uniform over `Z_h` and the clean `k`-window of `S`
at `p+j` is a cyclic `k`-window). So the read data estimates the
normalised spectrum `D_w(S)/h` directly, and the candidate's reference
value is `D_w(g)/m`: the gap of Lemma A is exactly the frequency gap
between truth and candidate.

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

### 3.1 Exact means and the variance bound

For `k <= L` and `w in Sigma^k` let `P_hat(w) = N_w/M` be the empirical
frequency of §1.2 and `P_S(w) = D_w(S)/h`, `P_g(w) = D_w(g)/m`.

**Lemma C (PROVED here).** *`E_{q_S}[P_hat(w)] = P_S(w)` for every
`w`, and with `Z_i = # {0 <= j <= L-k : Y_i[j..j+k-1] = w}` (so
`Z_i in [0, L-k+1]`, iid),*

```
Var(P_hat(w)) = Var(Z_1) / (n (L-k+1)^2),      Var(Z_1) <= (L-k+1)^2 P_S(w).
```

*Proof.* Each window indicator has mean `P_S(w)` by Remark A2, so
`E Z_1 = (L-k+1) P_S(w)`. For two offsets `j, j'`,
`Cov(1_j, 1_{j'}) = E[1_j 1_{j'}] - P_S^2 <= E[1_j] - P_S^2 <= P_S`.
Summing over the `(L-k+1)^2` pairs gives the bound. `[]`

Hence if `p_max := max_{a,b} D_{ab}(S)/h <= 1/L`, then
`Var(Z_1) <= (L-k+1)^2/L` and `Var(P_hat) <= 1/(nL)` for every `k`.

### 3.2 The theorem

**Theorem D (PROVED here from §1.3).** *Let `L >= 2`, `B >= L`,
`S in C_506` with `h <= B`, `u >= 3`, `n >= C_0 N*(B,L,2^-u)`, and
suppose `p_max(S) <= 1/L`. Then for every candidate `g` with
`|g| <= U`:*

* *(complete) if `g` is a rotation of `S` then
  `Pr[Psi_cross accepts g] >= 1 - 2^-u`;*
* *(spectrum-separated sound) if some `w in Sigma^k` has
  `D_w(S)/h != D_w(g)/m`, then `Pr[Psi_cross accepts g] <= 2^-u`;*
* *(rigid-slice sound) if `|g| = h` and the `k`-mer spectrum of `S` is
  `R1`, then `Pr[Psi_cross accepts g and g notin [S]] <= 2^-u`.*

*Proof.* Let `k = min(9,L)` and `tau = 1/(8U^2)`.

*Concentration.* `P_hat` is the average of the `n` iid variables
`Z_i/(L-k+1) in [0,1]` with variance `sigma^2/n`,
`sigma^2 = Var(Z_1)/(L-k+1)^2 <= 1/L` (Lemma C and `p_max <= 1/L`).
Bernstein gives, for `eta > 0`,
`Pr[|P_hat - P_S| >= eta] <= 2 exp(- n eta^2/(2 sigma^2 + (2/3) eta))`
`<= 2 exp(- nL eta^2/3)`, since
`2/L + (2/3) eta <= 3/L` for `eta = tau <= 1/(8L^2)`.
At `eta = tau` and `U^4 <= nL/(G'u)`:
`nL tau^2/3 = nL/(3 * 64 U^4) >= G'u/192 >= (u+19) ln 2`
(the last inequality at `u = 3` is `2^20/64 >= 22 * 0.7`, and both sides
are linear in `u` with slopes `G'/192 > 0.7`; verifier block [F]).
Union over `4^9 = 2^18` patterns and two tails gives failure
`<= 2^18 * 2 * exp(-(u+19)ln2) = 2^{-u}`. For `2 <= L <= 8` we have
`k = L`, `M = n` and `sigma^2 <= L`; the exponent is
`>= n eta^2/(2L+1) >= G'u/(64 L(2L+1)) >= G'u/8704`, and
`G' * 3/8704 >= 20 * 0.7` at `u = 3` (verifier block [F]; at most
`4^8 = 2^16` patterns and two tails need `(u+17) ln 2`).

*Spectrum-separated.* Let `w` have `P_S(w) != P_g(w)`. By Lemma A
`|P_S(w) - P_g(w)| >= 1/(hm) >= 1/(B U) >= 1/U^2` (using `h <= B`
and `m <= U`; if `B <= L` then `B = L` and `h = L`; if `m = h` the
numerator is a multiple of `h`, so the gap is at least `1/h >= 1/U`).
On the concentration event
`|P_hat(w) - P_g(w)| >= 1/U^2 - tau > tau`, so the check rejects:
`2 tau = 1/(4U^2) < 1/U^2`.

*Same length, rigid.* If `|g| = h` and the check accepts on the
concentration event, then for every `w`,
`|D_w(S)/h - D_w(g)/h| <= 2 tau < 1/h`, so `D_w(S) = D_w(g)` for every
`w`: the `k`-spectra agree. `R1` then gives `g in [S]` by (R1).

*Complete.* If `g in [S]`, then `m = h` and `D_w(g) = D_w(S)` for all
`w`, so the mean is `P_S(w)` and the concentration event accepts.

`[]`

**Remark D2 (what Theorem D gives a branch).** Wrapped around any branch,
`Psi_cross` is `(P-sound)` against every wrong output within `U` whose
consecutive `k`-gram spectrum differs from the truth's (this includes
the `R1` slice at `|g| = h`, and all candidates separated at any
consecutive order), and `(P-complete)` for every truth whenever the
branch returns a rotation of `S`. Unlike `Psi^sharp` of the merged note,
its completeness is not confined to `h = L`. It does not handle
candidates whose consecutive `k`-gram spectrum agrees with the truth's
(the `L = 2` example of §2.2 is such a candidate, with `q_S = q_g`), nor
same-length non-`R1` truths; it needs the spread hypothesis.

### 3.3 The exact obstruction to dropping the spread hypothesis

**Proposition E (PROVED here; VERIFIED FINITE, block [E]).** Let
`m >= L` and `S = A^m C^{m+1}` (so `h = 2m+1` and `S in C_506` by
(OB)). Let `X` be the number of adjacent `AA` pairs in a length-`L`
read. If `L <= m/2` then `Var(X) >= L^2/100`. Consequently
`Var(P_hat_{AA}) >= L/(100 n)`, and the Bernstein exponent certified
from `X5(2)` alone is only `G' u/(64 (2L/100 + 1))`, which is below
`(u+5) ln 2` once `L` is large (at `L = 2^22` the required ceiling
constant exceeds `2^20`, verified exactly): `X5(2)` does not certify
the concentration.

*Proof.* Condition on the clean start `p`. `E[X|p] = sum_{j=0}^{L-2}
f(S_{p+j}) f(S_{p+j+1})` with `f(A) = 19/20`, `f(not A) = 1/60`. If the
window lies inside the `A`-run (`m-L+1` starts) then
`E[X|p] = (L-1)(19/20)^2`; if it lies inside the `C`-run (`m+2-L`
starts) then `E[X|p] = (L-1)(1/60)^2`; for `L <= m/2` both start sets
have probability `>= 1/4` under the uniform start. Two values with
probabilities `p_1, p_2 >= 1/4` have variance `>= p_1 p_2 Delta^2 >=
(1/16) Delta^2`, with
`Delta = (L-1)((19/20)^2 - (1/60)^2) = (L-1) 3249/3600`. Hence
`Var(X) >= (L-1)^2 (3249/3600)^2/16 >= L^2/100` for `L >= 2`
(verifier checks the constant algebra). The variance of `P_hat` is
`Var(X)/(n(L-1)^2) >= L/(100n)`. Then `nL tau^2/(2V_0+1)` with
`V_0 = L/100` and `U^4 <= nL/(G'u)` is
`<= G'u/(64(2L/100+1))`, and the exact fraction at `L = 2^22`, `u = 3`
exceeds `(u+5) ln 2`'s constant (block [E]). `[]`

So `X5(2)` alone does not certify concentration at `C N*`: the worst-case
per-read variance grows like `L`, and with it the necessary `G'`. The
spread hypothesis is a sufficient condition, not an artefact of the
proof. Closing the general case needs either a variance-efficient
statistic or an upper bound on `N*` (gap map O8 `X5(5)`, open).

## 4. The KEY-L analogue for `|g| = m > L`

### 4.1 The exact identity and its integrality

Let `C_a^S(p) = # {a in W_p}` for the length-`L` window of a circular
word `S` at `p in Z_h`, and
`Var_t^S(C_a) = (1/h) sum_p (C_a^S(p) - L c_a(S))^2`,
`D(S) = sum_a Var_t^S(C_a)`. Let
`C_S(t; a, a) = # {x in Z_h : S_x = a, S_{x+t} = a}`.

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

**Consistency with KEY-L.** When `m = L`, cyclic symmetry of `g` gives
`n_{L-t} = n_t`, so `sum_t (L-t) n_t = (L/2) sum_t n_t`, and the identity
reads `Delta Var = (L/h^2) sum_t n_t`. KEY-L ([full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md)
§5) proves `h Var_t^S(C_a) = L E_a` with `E_a in Z_{>= 0}` and
`sum_a E_a >= 1` when `p` is equal, `Dmax < 1/(2h)` and `S` is
primitive. The verifier block [G] checks the identity exactly on 14296
small instances.

### 4.2 KEY-L positivity fails for `|g| > L`

**Proposition G (PROVED here; VERIFIED FINITE, block [G]).** With
`L = 2`, `S = AACC` (`h = 4`), `g = AAACCCAC` (`m = 8`), both primitive
and `p` equal, one has `Var_t^S(C_a) = Var_t^g(C_a)` for every `a`
(hence `Delta Var_a = 0` for every `a`).

*Proof.* Exact window-count distributions at `L = 2`: for `S`, the counts
of `A` are `2,1,0,1` (mean 1), variance `1/2`; for `g` they are
`2,2,1,0,0,1,1,1` (mean 1), variance `1/2`; the `C` counts are the
complements. Moreover the normalised pair spectra agree (Proposition
B2), so `Dmax(S,g) = 0`: the failure is not caused by a large lag gap.
Verifier. `[]`

So the KEY-L conclusion "primitivity forces `E_a >= 1`" has no analogue
at `m > L`: the integrality quantum can vanish, and with it the variance
separation. (In KEY-L the pairing `t <-> L-t` is available only because
`g` has period `L`; for `m > L` the `g`-side autocorrelation has period
`m`, and `n_{L-t} != n_t` is possible.)

### 4.3 Even a nonzero quantum is below the `(V)` threshold

**Proposition H (PROVED arithmetic; VERIFIED FINITE, block [G]).**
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
`L > 2150`. So for `L > 2150` the scale permitted by `X5(2)` does not
certify detection of even one quantum: one would need an upper bound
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
`n KL >= C_0 c_B 2 lambda^2 u >= u` (since `C_0 c_B = 2^60/52500 >= 1`
and `2 lambda^2 = 392/225 > 1`). So the *necessary* condition of the
binary testing lemma is comfortably satisfied.

### 5.2 Why that is not a test

A KL lower bound is not a Chernoff lower bound: `C(q_S, q_g) <=
min(KL, KL')` (CONV), so large KL does not imply a good test exponent.
The conversion used in [regime-r2-promise-check-506.md](regime-r2-promise-check-506.md)
Lemma 4.1 needs the balanced second moment `max_s f''(s) <= a kl`, which
the audit records as **not established** (it fails with `a = 4` on the
exact pair `q_01, q_0011`). This packet does not assume it.

### 5.3 What is available instead

For the specific `k`-gram statistic the exact Hellinger-type exponent is
computable: for two Bernoulli probabilities `p, p'` with
`gamma = |p - p'|` and `p_max = max(p,p')`,

```
(sqrt p - sqrt p')^2 = gamma^2 / (sqrt p + sqrt p')^2 >= gamma^2/(4 p_max),
```

so the Hellinger exponent of the pair family is at least
`gamma^2/8 >= 1/(8 h^2 m^2 p_max)`. In the spread regime
`p_max <= 1/L` this is `>= L/(8 h^2 m^2)`, and
`n * L/(8 h^2 m^2) >= C_0 c_B u/8 >= u` at `n >= C_0 N*`: this is exactly
the computation behind Theorem D. In the non-spread regime
`p_max = 1` the same chain is short by the factor `L`; that is
Proposition E again. So the Chernoff conversion is *bypassed* on the
spread slice, not proved in general, and the remaining obstruction is the
same `p_max`, not the KL inventory.

## 6. Finite verifier

`python3 docs/research/verify_506_psound_crosslength.py` (standard
library and `Fraction`; exact; no randomness; no floating point in any
decision; a few seconds) checks:

* **[A]** `69/100 < ln 2 < 7/10` by the `atanh(1/3)` series with exact
  geometric tail;
* **[B]** Lemma A exactly on binary words `h, m = 2..6` for `r <= 2`
  (443712 comparisons), and that zero gaps with `h != m` occur;
* **[C]** Proposition B3: `S = AACC` and `g = AAACCCAC` are primitive,
  the pair multiset of `g` is twice that of `S`, the normalised pair laws
  agree, and the length-`2` spectrum fibre of `S` over all DNA words of
  length 4 is exactly its rotation class;
* **[D]** Proposition B2: the normalised order-`2` spectra agree despite
  `h != m`, and the order-`3` spectra differ;
* **[E]** the exact pair-count variance of the two-run family is
  `>= L^2/30` on the grid `m = 2..6`, `L = 2..m`; the constant algebra
  `(3/16)(3249/3600)^2 > 3/20`; and at `L = 2^22` the required ceiling
  constant exceeds `2^20`;
* **[F]** the Theorem D constants: `C_0 c_B >= G'`,
  `G' u/192 >= (u+19) ln 2` (at `u = 3`; `L >= 9`) and
  `G' u/8704 >= (u+17) ln 2` (at `u = 3`; `2 <= L <= 8`),
  `L(L-1)+L = L^2`, `2 tau < 1/U^2`, and `1/(B U) >= 1/U^2` for
  `B <= U`;
* **[G]** Theorem F on 14296 exact instances, the nonzero quantum
  `|Delta Var| >= 2/(hm)`, the zero instance of Proposition G, and the
  threshold comparison of Proposition H (ratio `> 1` at `L = 100`,
  `< 1` at `L = 10^6`, decreasing);
* **[H]** the Hellinger inequality `(sqrt p - sqrt p')^2 >= gamma^2/(4p_max)`
  on an exact rational grid, `C_0 c_B/8 >= 1`, and that the `p_max = 1`
  chain is short once `L > C_0 c_B/8`.

Recorded output (2026-12-13): `OK: all psound-crosslength checks passed`.

The computations are evidence for the finite instances listed; the
all-parameter statements are the lemmas and theorems above.

## 7. Ledger

**Question.** At exactly `epsilon = 1/20` and under the #506 scope lock,
can the shared self-check be pushed past the rigid `B = L` slice: (1) by
exact order-`<= 9` recovery for every truth `h <= B` at the `N*` scale
using the `1/(h|g|)` cross-length gap, (2) by a KEY-L analogue at
`|g| > L`, (3) by cross-length separation plus the Chernoff conversion?

**Result.** (1) The exact gap lemma is proved (Lemma A), but it is not a
separation: normalised order-`2` spectra can agree for `h != m`
(Proposition B2), and for `L = 2` there are a truth `S = AACC in C_506`
and a primitive `g = AAACCCAC` with `q_S = q_g` and `h != m`
(Proposition B3), so reads alone cannot recover `h` or the global
spectrum. What survives is a candidate-conditioned check (Theorem D):
on the spread slice `p_max <= 1/L`, `Psi_cross` is length-blind,
`O(nL)`, complete for every truth, sound against every candidate
within the dispatch ceiling `U` whose consecutive `k`-gram spectrum
differs from the truth's (including the `R1` slice at `|g| = h`), with
`G' = 2^20`, `C_0 = 2^60`. (2) The
KEY-L analogue is proved as an identity and integrality
(Theorem F: `Delta Var_a in (2/(hm)) Z`), but its positivity fails
exactly (Proposition G: a primitive zero instance) and its quantum is
not certified above the `(V)` threshold from `X5(2)` for `L > 2150` (Proposition H). (3) The KL
inventory satisfies the necessary condition at `C N*`
(§5.1), but the Chernoff conversion is not available in general
(CONV); on the spread slice the direct Hellinger computation replaces it
(§5.3). The remaining obstruction to all three is the same
per-read variance inflation, `Theta(L^2)` on the two-run truth
(Proposition E), or equivalently `p_max` up to `1`.

**Epistemic class.** New proofs modulo audited imports (Lemma A,
Lemma C, Theorem D, Theorem F); exact finite refutations/examples
(Propositions B2, B3, E, G, H, VERIFIED FINITE); imported audited
inventory and audit (KL-CL, CONV, R1, OB, X5). Not Lean, not an audit of
this note, no lower bound for the benchmark, no milestone completion.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented uniform-start common-length
reads; `N*` with a `B`-knowing comparator; integer `u >= 3`;
`p_max(S) <= 1/L` in Theorem D; the §1.3 imports at their audited
scopes.

**Evidence.** Lemmas A, C; Theorems D, F; Propositions B2, B3, E, G, H;
`verify_506_psound_crosslength.py`; the audited notes of §1.3.

**Failed approaches.** Treating the `1/(h|g|)` gap as a separation
(Proposition B2). Recovering `h` or the global spectrum from reads
(Proposition B3: identical read laws for different lengths). Rounding
integer spectra at general `h` (the estimator does not know `h`, which is
unrecoverable). KEY-L positivity at `|g| > L` (Proposition G). Converting
the KL inventory into a Chernoff exponent without the balanced
second-moment hypothesis (CONV). Hoping the `(V)` threshold absorbs the
`2/(hm)` quantum at the `X5(2)` scale (Proposition H).

**Recommended next packet.** (i) An independent audit of this note
(priority: Theorem D's Bernstein/union constants and the `U` bookkeeping;
Theorem F's offset-pairing identity; the two-run variance proof).
(ii) Replace the crude per-read pair-count variance by an exact
autocorrelation bound on `C_506` truths, or prove an upper bound on
`N*` for the two-run family (this is the `X5(5)`/O8 direction) so that
Theorem D's hypothesis can be discharged. (iii) For same-length
non-`R1` truths, a per-piece completeness tag as in `X10'` (gap map O4).
(iv) The KEY-L analogue at `|g| > L` needs a primitivity argument forcing
`Omega(L)` quanta or a different statistic; Proposition G rules out the
naive one.

**Branch and commit.** `research/506-s50-psound2-20261213`, based on
`origin/optimal-noisy` at `7c9a8635`; this note and
`verify_506_psound_crosslength.py` are committed on it (signed; see
branch history).

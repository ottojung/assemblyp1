# Cross-length self-check at 5% noise without spread: a studentised check complete for every truth, and an exact `L = 9` candidate pair with identical read laws (#506, milestone 2, leaf O7)

Status: **research note, no Lean, no milestone completion, not independently
audited** (audit repairs R-Z1..R-Z3, R-N1..R-N2, R-S1..R-S2 of
[psound-nonspread-audit-506.md](psound-nonspread-audit-506.md) applied). Session 50, 2026-12-13, branch
`research/506-s50-psound3-20261213`, based on `origin/optimal-noisy` at
`0e075ef4` (the merge of PR 143). It continues leaf O7 of
[m2-gap-map-506.md](m2-gap-map-506.md) §O7 after the cross-length note
[psound-crosslength-506.md](psound-crosslength-506.md), its audit
[psound-crosslength-audit-506.md](psound-crosslength-audit-506.md) and its
re-audit [psound-crosslength-reaudit-506.md](psound-crosslength-reaudit-506.md)
(R-8), and the shared self-check note
[psound-selfcheck-506.md](psound-selfcheck-506.md) with its audit
[psound-selfcheck-audit-506.md](psound-selfcheck-audit-506.md).

Exactly `epsilon = 1/20` symmetric substitution; no other noise rate.
Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion finite verifier:
[`verify_506_psound_nonspread.py`](verify_506_psound_nonspread.py)
(standard library only; integers and `Fraction` only; no randomness; no
floating point in any decision; 40 exact checks, under a second). It checks
the finite instances and constant arithmetic of §§2-3; it checks no
analytical proof.

Labels: **PROVED here** (argument in this note from the imports of §1.2),
**imported audited** (named note with an independent PASS audit, at that
scope), **VERIFIED FINITE** (exact bounded computation; evidence for the
listed instances only), **OPEN**, **REFUTED**, **OBSTRUCTED** (a named
statistic or route is shown not to close, with an exact reason; not a
refutation of the goal).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Studentised (self-normalised) deconvolved `k`-mer check `Psi_Z` (§2): completeness | **PROVED here** (Theorem Z(a), repaired R-Z1): for every truth `S in C_506` with `h <= U`, every `u >= 3`, every `n >= 1` with `h <= U`, `Pr[accept a rotation of S] >= 1 - 2^-u`; no spread hypothesis and no `L`-dependent constant (at `n >= C_0 N*` with `U >= L`, (U-disp) gives `h <= B <= U`, so the hypothesis holds at the target scale) |
| 2 | Same check: soundness | **PROVED here under an explicit noncentrality condition** (Theorem Z(b)): if some `w` has `\|P_S(w) - P_g(w)\| > 14 sqrt(sigma_w^2 z/n) + 26 b z/n` then `Pr[accept g] <= 2^-u`. **Not closed in general**: the condition is not proved for every pair at `C N*` |
| 3 | Spread implies the noncentrality condition at `C N*` | **PROVED here** (Corollary Z2): `max_w Q_S(w) <= 1/L` and `n >= C_0 N*` give the condition at every spectrum-separated `g` (constants `G' = 2^23`, `C_0 = 2^60`) |
| 4 | Identical-`k`-spectrum cross-length pairs at `L >= 9` | **CONSTRUCTED** (§3): `S = CCAACCCCCCCC` (`h = 12`, in `C_506(L)` for `L = 9,10,11,12`, verified exhaustively) and the primitive `g = CCAACCCCCCCCAACCCCCCCCCC` (`m = 24`), with the `9`-spectrum of `g` exactly twice that of `S` |
| 5 | Consequence at `L = 9` | **PROVED here** (Theorem N): `p_S = p_g`, hence the read laws are identical, `q_S = q_g`; every read-based statistic has the same law under both, and, when `m <= U`, `Psi_cross` accepts `g` exactly when it accepts `S` (R-N1). They pass every read-based merged guard; only a candidate-side rigidity/multiplicity gate rejects `g`, and `g`'s fibre is not singleton (`[S^2]` lies in it) |
| 6 | What of O7 remains | §5: separation of identical-9-spectrum cross-length candidates, `U < L` completeness, KEY-L positivity at `\|g\| > L`, the general Chernoff conversion, and the general soundness of `Psi_Z` |

The honest summary: the `L`-factor of Theorem D's concentration step is
removed on the completeness side by self-normalisation (Theorem Z is
complete for every truth, spread or not, whenever `h <= U` — in
particular at `n >= C_0 N*` with `U >= L`), but the pair of §3
shows that no read-based statistic can separate identical-`9`-spectrum
cross-length candidates at `L = 9`: the obstruction is not variance, it is
the equality of the read laws. O7 stays **OPEN**.

## 1. Setting and imports

### 1.1 Benchmark (source fact)

As in [psound-crosslength-506.md](psound-crosslength-506.md) §1.1:
`C_506 = C_506(L)` is the class of primitive circular DNA words `S` of
length `h = |S| >= L` whose own-length `L`-spectrum fibre is a singleton;
reads are `n` iid oriented uniform-start length-`L` windows of `S`, each
coordinate independently substituted with probability `1/20`:
`K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `lambda = 14/15`;
`q_S(y) = (1/h) sum_{p in Z_h} prod_i K(S_{p+i}, y_i)`; `N*(B,L,delta)` is
the minimax requirement with a comparator that knows `B` but not `h`
(composition3 §1.2). `t = log2(1/delta) >= 3`; for an integer exponent
`u >= 3` we take `delta = 2^-u`.

### 1.2 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| (X5-1) | `N*` nondecreasing in `B` | composition3 §X5 item 1 (audited) |
| (X5-2) | `N*(B,L,2^-u) >= B^4 u/(52500 L)` for `B > L` | composition3 §X5 item 2 (audited) |
| (X5-3) | `N*(L,L,2^-u) >= 10^{-8} L(u + ln L)` | composition3 §X5 item 3 (audited) |
| (U-disp) | the dispatch ceiling `U` of [composition3-promise-506.md](composition3-promise-506.md) §X1': `B <= U` at `n >= C_0 N*` when `U >= L` | composition3 §X1', §X5 (audited); re-derived in Theorem D §3.2 of the cross-length note |
| (LC) | deconvolved means, range `< 3` and variance bound of Lemma C | [psound-crosslength-506.md](psound-crosslength-506.md) §3.1 as repaired (audit R-1, re-audit R-8) |
| (LA) | the exact gap lemma: `\|D_w(S)/h - D_w(g)/m\|` is `0` or `>= 1/(hm)` | [psound-crosslength-506.md](psound-crosslength-506.md) §2.1 Lemma A (audited PASS) |

No import is used outside its audited scope. In particular `X5(5)` is not
used, and no lower bound for the benchmark is claimed.

## 2. The studentised check

### 2.1 Definition

Let `k = min(9,L)`, `b = (31/28)^k < 3`
(`K^{-1} = (15/14) I - (1/56) J`, every row has absolute sum
`59/56 + 3/56 = 31/28`; verifier [A]), and `c = (K^{-1})^{tensor k}`. For
`w in Sigma^k` and a read `Y_i`, let
`Z_i(v) = # {0 <= j <= L-k : Y_i[j..j+k-1] = v}` and

```
X_i(w)    = (L-k+1)^{-1} sum_v c(w,v) Z_i(v),
P_dec(w)  = (1/n) sum_i X_i(w),
s_w^2     = (1/n) sum_i (X_i(w) - P_dec(w))^2.
```

Fix `G' = 2^23`, `C_0 = 2^60`, the dispatch ceiling
`U = max {v in [0,n+L+1] : G' v^4 u <= nL}` and, for `eps = 2^-u`,

```
z    = ln(4 * 2^18 / eps),
tau_w = sqrt( 24 (s_w^2 + 2 b^2 z/n) z / n ) + 3 b z/n,
Psi_Z(Y,g,u) accepts  iff  m <= U and |P_dec(w) - D_w(g)/m| <= tau_w for every w in Sigma^k.
```

`Psi_Z` is deterministic, length-blind, and in worst-case `O(nL)` word-RAM
on every input including undersampled ones: counting all `k`-mers is one
`O(nL)` pass; the tensor transform per read is `O(k 4^k) = O(1)` because
`k <= 9` (apply the one-letter transform along each coordinate, never a
`4^k x 4^k` matrix); the second moments are `O(n 4^k) = O(n)`; the header
computes `U` by binary search over `[0,n+L+1]` in `O(log n)` exact
comparisons; and `D_w(g)` is computed by one `O(m)` scan only **after** the
`O(1)` test `m <= U`, so `m <= U <= (nL/(G'u))^{1/4} <= nL`.

### 2.2 The mean, range and variance of the per-read variable

These are re-derived from the definitions and match (LC) at its repaired
scope. `E[Z_i(v)/(L-k+1)] = Q_S(v) = (K^{tensor k} P_S)(v)` with
`P_S(v) = D_v(S)/h` (the noisy `k`-window law), and `c K^{tensor k} = I`,
so `E X_i(w) = P_S(w)`; the deconvolution is exact. The range bound is
`|X_i(w) - P_S(w)| <= b`: `X_i(w)` is a linear combination of indicators
with coefficient sum `(31/28)^k`; its maximum over the cube is the sum of
the positive coefficients, `(1 + (31/28)^k)/2`, its minimum the sum of the
negative ones, `(1 - (31/28)^k)/2`, so the range is `(31/28)^k = b < 3`
(verifier [A]). Finally, by Minkowski's inequality in `L^2`,

```
sigma_w^2 := Var(X_i(w)) <= (31/28)^{2k} max_v Q_S(v) <= 7 max_v Q_S(v).
```

The spread hypothesis of Theorem D is exactly `max_v Q_S(v) <= 1/L`, i.e.
`sigma_w^2 <= 7/L`.

### 2.3 Lemma Z1: the empirical variance

**Lemma Z1 (PROVED here).** *With the notation of §2.1, with probability at
least `1 - eps`, for every `w in Sigma^k` simultaneously,*

```
sigma_w^2 / 4 - 4 b^2 z/n  <=  s_w^2  <=  2 sigma_w^2 + 2 b^2 z/n,
|P_dec(w) - P_S(w)| <= sqrt(2 sigma_w^2 z/n) + (2/3) b z/n.
```

*Proof.* Fix `w`, write `Y_i = X_i(w) - P_S(w)`, `|Y_i| <= b`,
`E Y_i = 0`, `Var = sigma^2`, and `W_i = Y_i^2` (`E W = sigma^2`,
`Var(W) <= E Y^4 <= b^2 sigma^2`). Two Bernstein inequalities for bounded
iid variables: for any `z > 0`, with probability `>= 1 - 2e^{-z}`,

```
|P_dec - P_S| <= sqrt(2 sigma^2 z/n) + (2/3) b z/n,
|(1/n) sum_i W_i - sigma^2| <= b^2 z/n + b sigma sqrt(2 z/n)
```

(the second with `e = b^2 z/n + b sigma sqrt(2z/n)`: its exponent is
`n e^2/(2 b^2 sigma^2 + 2 b^2 e/3) >= z`, termwise:
`n e^2 = 2 b^2 sigma^2 z + 2 sqrt(2) b^3 sigma z^{3/2}/sqrt(n) + b^4 z^2/n`
dominates `2 b^2 sigma^2 z + (2/3) b^4 z^2/n + (2/3) sqrt(2) b^3 sigma z^{3/2}/sqrt(n)`).
Using `b sigma sqrt(2z/n) <= sigma^2/2 + b^2 z/n`,

```
(1/n) sum_i W_i in [ sigma^2/2 - 2b^2z/n , (3/2) sigma^2 + 2b^2z/n ],
(P_dec - P_S)^2 <= 4 sigma^2 z/n + 2 b^2 z^2/n^2.
```

Since `s^2 = (1/n) sum W_i - (P_dec - P_S)^2`, the upper bound `2 sigma^2 +
2b^2z/n` follows. For the lower bound, `s^2 >= sigma^2/2 - 2b^2z/n - 4
sigma^2 z/n - 2 b^2 z^2/n^2`; if `n >= 16 z` this is `>= sigma^2/4 -
4b^2z/n`, and if `n < 16 z` then `sigma^2/4 <= b^2/4 <= 4b^2z/n`, so
`s^2 >= 0 >= sigma^2/4 - 4b^2z/n` holds as well. The union bound over the
`4^k <= 2^18` patterns and the two inequalities gives `4 * 2^18 e^{-z} = eps`
by the choice of `z`. `[]`

### 2.4 Theorem Z

**Theorem Z (PROVED here from §2.2).** *Let `L >= 2`, `B >= L`,
`S in C_506` with `h <= B`, `u >= 3`, and suppose `h <= U`. Then*

* *(a) completeness, no spread: for every `n >= 1` and every `g in [S]`,
  `Pr[Psi_Z accepts g] >= 1 - 2^-u`;*
* *(b) soundness under noncentrality: for every `g` with `|g| = m <= U`
  and every `w in Sigma^k` with*
  `|P_S(w) - P_g(w)| > 14 sqrt(sigma_w^2 z/n) + 26 b z/n`,
  *`Pr[Psi_Z accepts g] <= 2^-u`.*

*Proof.* On the event of Lemma Z1 (probability `>= 1 - eps`).

(a) `g in [S]`: `P_g = P_S` and `m = h <= U` by hypothesis (at
`n >= C_0 N*` with `U >= L` this follows from `h <= B <= U` by (U-disp),
Theorem D preliminaries). Bernstein's mean bound gives
`|P_dec(w) - P_S(w)| <= sqrt(2 sigma^2 z/n) + (2/3) b z/n`. If
`sigma^2 >= 16 b^2 z/n` then `s^2 >= sigma^2/4 - 4b^2z/n` gives
`24(s^2 + 2b^2z/n) >= 6 sigma^2 - 48 b^2 z/n >= 3 sigma^2 >= 2 sigma^2`
(using `48 b^2 z/n <= 3 sigma^2`), i.e.
`sqrt(24(s^2+2b^2z/n)z/n) >= sqrt(2 sigma^2 z/n)`; if
`sigma^2 < 16 b^2 z/n` then the mean bound is `< sqrt(32) b z/n + (2/3) b
z/n < 7 b z/n <= tau_w` (using `s_w^2 >= 0`, so
`tau_w >= (sqrt(48)+3) b z/n > 7 b z/n`). In both cases `|P_dec - P_g| <= tau_w` for every
`w`.

(b) Acceptance gives `|P_S(w) - P_g(w)| <= tau_w + |P_dec(w) - P_S(w)| <=
2 tau_w`. By Lemma Z1, `s^2 + 2b^2z/n <= 2 sigma^2 + 4b^2z/n`, so

```
2 tau_w <= 2 sqrt(24(2 sigma^2 + 4b^2z/n)z/n) + 6 b z/n
        <= 2 sqrt(48 sigma^2 z/n) + 2 sqrt(96) b z/n + 6 b z/n
        <= 14 sqrt(sigma^2 z/n) + 26 b z/n
```

(`2 sqrt(48) <= 14` since `192 <= 196`; `2 sqrt(96) + 6 <= 26` since
`384 <= 400`; verifier [B]). So the displayed gap makes acceptance
impossible on the event. `[]`

**Corollary Z2 (spread recovers the separation; PROVED here, repaired R-Z3).** *If in
addition `max_w Q_S(w) <= 1/L` and `U >= L`, then at `n >= C_0 N*(B,L,2^-u)` (so
`U^4 <= nL/(G'u)` and, by (U-disp), `h <= B <= U`) every `g` with `|g| = m <= U`
and some `w` of `D_w(S)/h != D_w(g)/m`
satisfies the condition of Theorem Z(b):*

```
1/U^2 >= 14 sqrt(7 z/(L n)) + 26 b z/n.
```

*Proof.* `1/U^2 >= sqrt(G'u/(nL))` by `U^4 <= nL/(G'u)`; `sigma^2 <= 7/L`.
Each term on the right is at most half of `sqrt(G'u/(nL))`: the first iff
`G'u >= 4*1372 z = 5488 z`, and the second iff
`n >= 2704 b^2 z^2 L/(G'u)`, implied for all `L >= 2` by the `N*` lower
bound `n >= C_0 10^{-8} L u` ((X5-2) for `B > L` gives
`N* >= B^4 u/(52500 L) >= 10^{-8} L u` since `B > L >= 2`; (X5-3) at `B = L`)
together with `C_0 10^{-8} G' u^2 >= 2704 b^2 z^2` (audit verifier [B], which
checks both half-inequalities for `u = 3..600` exactly; uniformity in
`u >= 3` follows since `u/(20+u)` is increasing and `z = (20+u) ln 2`).
Hence `1/U^2` dominates the sum. The gap `1/(hm) >= 1/U^2` is (LA), using
`h <= U` and `m <= U`. `[]`

Corollary Z2 is Theorem D's separation conclusion with a different
statistic; what is new is Theorem Z(a): completeness needs no spread. The
constants are sufficient, not tight.

### 2.5 What is not closed

Theorem Z(b) is a condition, not a theorem about all pairs at `C N*`. For a
concentrated truth the coordinate carrying the gap `1/(hm)` may be one with
`sigma_w^2 = Theta(1)` (e.g. `w = A^9` on a two-run truth), and then the
condition needs `n` of order `h^2 m^2` at that coordinate. The lower-bound
inventory `N* >= B^4 u/(52500 L)` does not settle the comparison uniformly
in `B, L`; `X5(5)` (gap map O8) is open and unused. The next section shows
that for a whole family of pairs the gap is not merely small but **zero at
every `w`**, so no `n` helps.

## 3. The pair at `L = 9`: identical read laws

### 3.1 Construction

```
S = CCAACCCCCCCC            (h = 12)
g = CCAACCCCCCCCAACCCCCCCCCC (m = 24)
```

All statements are checked exactly in the verifier [C]:

* `h = 12`, `m = 24 = 2h`; `S` and `g` are primitive; `g` is not a rotation
  of `S` (lengths differ).
* The length-`L` spectrum fibre of `S` is exactly its rotation class for
  `L = 9, 10, 11, 12` (exhaustive Euler-circuit enumeration of the
  spectrum graph): `S in C_506(L)` for those `L`. (This is `VERIFIED
  FINITE`, not via the imported R1 theorem.)
* `D(g) = 2 D(S)` at width `9`, hence the normalised `k`-spectra agree for
  every `k <= 9`.
* Every lag-`t` pair spectrum agrees for `t = 1..8 = 1..L-1`; the lag-`t`
  spectra differ for `t = 9, 10, 11` (`L = 9`: outside the guard's range).
* The mean and variance of the number of `A`s in a length-`9` window agree
  (`var = 7/12`): the KEY-L-type difference `Delta Var_a` is `0` for every
  `a`.
* `Dmax` in the extended guard-long definition is `1/12`.
* `S` is R1 at width 9 (with multiplicity), `g` is not: a non-loop edge at
  some vertex has multiplicity `2`. `S^2` has the same `9`-spectrum as `g`
  and a different rotation class, so `g`'s fibre is not a singleton.
* The block word `A^9 C A^9 G A^9 T` at `h = L = 30` is primitive and not
  R1 at width `9`.

### 3.2 Theorem N

**Theorem N (PROVED here; the finite premises VERIFIED FINITE).** *Let
`L = 9` and let `S, g` be as in §3.1. Then `p_S = p_g` (the length-`9`
window laws), hence `q_S = q_g`: the read laws are identical. Consequently
for every statistic `T` of the reads and every functional `f` of the
candidate with `f(S) = f(g)` (for instance the normalised order-`9`
spectrum), the joint law of `(T(Y), f(candidate))` is the same under the
truth `S` and under the truth `g`. In particular:*

1. *(no read-based test) for every (possibly randomized) binary test of
   the reads deciding between `S` and `g`, the two error probabilities
   sum to exactly `1` at any `n` (R-N2);*
2. *(the check is blind) when `m <= U` (so both length headers pass; e.g.
   `B >= m` at `n >= C_0 N*` with `U >= L`), `Pr_{S}[Psi_cross accepts g] =
   Pr_{S}[Psi_cross accepts S]`, and the same for `Psi_Z`: whenever either
   check is complete for `S`, it accepts `g` with probability `>= 1 - 2^-u`
   (R-N1; without `m <= U` the `g` acceptance probability is `0` by the
   header, whatever the reads);*
3. *(pair spectra) every lag-`t` pair statistic with `t < L` agrees on the
   pair;*
4. *(fibre) `g` is not `k`-mer-rigid: `[S^2]` and `[g]` both realize
   `D(g)`.*

*Proof.* `p_g(w) = D_w(g)/m = 2D_w(S)/(2h) = p_S(w)` for every `w`, and the
read law is `K^{tensor L} p`. Items 1-3 are immediate from the equality of
the laws; item 4 is `D(S^2) = 2D(S) = D(g)` with `S^2` of period `12 < 24`.
`[]`

For `L = 10, 11, 12` the same `S` is in `C_506(L)` and `k = 9`, so the
width-`9` comparisons of items 2-3 still agree (item 2 under the same
`m <= U` proviso), although the read laws then differ (the reads are
longer windows).

### 3.3 What can still reject `g`

The pair passes every **read-based** guard whose candidate dependence is
through the normalised spectrum (length headers aside). The merged cross-length branch
`Psi_cross` (in the `U >= L` case) applies exactly two tests to `g`:
`m <= U`, which holds whenever `B >= m = 24` at `n >= C_0 N*` with
`U >= L` since `B <= U` by (U-disp),
and the `k`-mer comparison, which is blind by Theorem N. The `V` and
`Psi_long` guards of `Psi^sharp` are not applied to cross-length candidates:
their header requires `|g| = L`.

The pair is rejected only by a **candidate-side** gate on `g`'s own
spectrum: R1 fails for `g` (§3.1), and a fibre-singleton test fails too
(item 4). Both gates have a completeness cost on truths: at `h = L` every
primitive word is in `C_506(L)` (the `L`-windows are the `L` rotations and
the spectrum graph is a cycle), and the block word above is a primitive
non-R1 truth at `L = 30`, so an R1 gate rejects a truth. This is the exact
trade-off: at `L = 9` the reads cannot separate the pair (Theorem N), so
separation must come from the candidate's structure, and every known
candidate-side gate is incomplete on a named class of truths.

### 3.4 Relation to Proposition B3

Proposition B3 of [psound-crosslength-506.md](psound-crosslength-506.md) is
the same phenomenon at `L = 2` (`S = AACC`, `g = AAACCCAC`,
`q_S = q_g`); the note records the existence at `L >= 9` as open. Theorem N
settles it at `L = 9` (and the width-`9` blindness at `L = 10, 11, 12`),
with `S` verified in `C_506` exhaustively.

## 4. The statistics tried, and their exact status

| Statistic | Status | Exact obstruction or reason |
|---|---|---|
| raw `k`-mer frequency against the clean spectrum | **REFUTED** (imported audit; verifier [D] at `L = 2`) | `E[P_hat] = K^{tensor k} P_S != P_S`; `S = AACC`, `w = AA`: `841/3600 != 1/4` |
| deconvolved frequency, fixed `tau = 1/(8U^2)` (Theorem D) | **PROVED for spread** (imported, R-8); **REFUTED without spread** (re-audit) | the Bernstein exponent hides a factor `L`; the two-run truth has `Q_S(A^9) > 1/9` at `L = 9` and per-read `Var(X_1(A^9)) >= 1/16` (verifier [E]) |
| deconvolved, studentised `tau_w` (`Psi_Z`) | **PROVED complete for every truth** (Theorem Z(a)); sound under the noncentrality condition (b); **OBSTRUCTED in general** | the §3 pair has gap `0` at every `w`, so the condition can never hold: no `n` helps |
| chi-square / likelihood-ratio on `k`-mer counts | **OBSTRUCTED** | any function of the width-`9` `k`-mer counts is a read statistic with `f(S) = f(g)` at the pair, hence has the same law under both (Theorem N); for `L > 9` this scopes to statistics of the `9`-mer counts only — full `L`-mer statistics are not covered |
| run-length / period features | **OBSTRUCTED at `L = 9`**; **OPEN** for `L >= 10` | at `L = 9` they are functions of the reads, hence blind (Theorem N); at `L >= 10` the read laws differ and no analysis is attempted here |
| KEY-L / window-count variance | **OBSTRUCTED** | `Delta Var_a = 0` for every `a` at the pair (as in Proposition G of the cross-length note, now at `L = 9`) |
| lag-`t` pair spectra, `t < L` | **OBSTRUCTED** | equal on the pair for `t = 1..L-1`; `Dmax = 1/12` |

None of these rows closes O7; each row is exactly what is proved.

## 5. What of O7 remains

O7/E27 stays **OPEN**. After this packet, the open content is exactly:

1. **Identical-9-spectrum cross-length separation.** A check that is
   `(P-sound)` against primitive candidates `g` with `D(g) = c D(S)` and
   `(P-complete)` for every truth `S in C_506`. At `L = 9` no read-based
   statistic can do it (Theorem N); only a candidate-side gate can, and
   the known gates (R1, fibre-singleton) are incomplete on named truth
   classes. For `L >= 10` whether such pairs with `S in C_506(L)` exist is
   not settled here beyond `L = 10, 11, 12`'s blindness of the width-`9`
   check.
2. **`U < L` completeness** beyond the rigid `R1` slice (Remark D3 of the
   cross-length note), at the merged `Psi^sharp` constants.
3. **KEY-L positivity at `|g| > L`** (Propositions G and H of the
   cross-length note): a primitive zero instance exists and one quantum is
   below the `(V)` threshold for `L >= 2172`; an `Omega(L)`-quantum
   argument or a different statistic is needed.
4. **The general Chernoff conversion** (the `p_max` obstruction, §5.3 of
   the cross-length note); the balanced-second-moment hypothesis is not
   established.
5. **General soundness of `Psi_Z`.** Theorem Z(b)'s noncentrality
   condition is not proved for every pair at `C N*`; the pair shows it can
   fail identically. Whether it holds for all primitive `S` and all `g`
   outside the identical-spectrum class is open.

## 6. Finite verifier

`python3 docs/research/verify_506_psound_nonspread.py` (standard library
and `Fraction`; exact; no randomness; no floating point in any decision;
under a second) checks 40 items:

* **[A]** `69/100 < ln 2 < 7/10` by the `atanh(1/3)` series with exact
  geometric tail; `(31/28)^9 < 3`; `(31/28)^18 < 7`; `4^9 = 2^18`;
  `2 * 2^18 <= 2^19`;
* **[B]** the Theorem Z constant chain: `G'u >= 1372 z` at `u = 3`,
  `G' = 2^23` with `z <= (20+u) ln 2`; the `n`-scale inequality
  `(C_0 10^{-8} 2u)^2 >= 676 b^2 z^2 2/(G'u)`; `2 sqrt(48) <= 14`;
  `2 sqrt(96) + 6 <= 26`; the completeness monotonicity `18A >= 6A - 48`
  at `A = 16`;
* **[C]** the pair of §3.1: lengths, primitivity, non-rotation, R1 with
  multiplicity (`S` yes, `g` no), the exhaustive fibre enumeration for
  `L = 9..12`, the doubled `9`-spectrum, the normalised `k`-spectra for
  every `k <= 9`, the lag-`t` pair spectra, the window-count mean and
  variance, `Dmax = 1/12`, `[S^2]` in `g`'s fibre, and the block truth;
* **[D]** the `L = 2` regression pair: `q_S = q_g` exactly on all 16 read
  words, the doubled pair multiset, and the normalisation;
* **[E]** the two-run truth `A^18 C^19` at `L = 9`: `Q_S(A^9) > 1/9`
  (spread violated), `E[X_1(A^9)] = D_{A^9}(S)/h`, and the exact
  per-read variance `>= 1/16`.

Recorded output (2026-12-13): `OK: all 40 psound-nonspread checks passed`.

The computations are evidence for the finite instances listed; the
all-parameter statements are Theorem Z, Corollary Z2 and Theorem N above.

## 7. Ledger

**Question.** At exactly `epsilon = 1/20` and under the #506 scope lock
(leaf O7, cross-length part), can the shared `(P-sound)` self-check be made
variance-efficient for non-spread truths at `C N*` with constants
independent of `L` and `O(nL)` worst-case time, and can identical-`k`-
spectrum cross-length candidate pairs at `L >= 9` be constructed or ruled
out?

**Result.** A studentised deconvolved check `Psi_Z` is defined and proved
complete for **every** truth, spread or not, whenever `h <= U` (in
particular at `n >= C_0 N*` with `U >= L`), with
absolute constants (`z = ln(4*2^18/eps)`), and sound under the explicit
noncentrality condition of Theorem Z(b); the spread hypothesis implies that
condition at `C N*` (Corollary Z2), so the `L`-factor is removed from the
completeness side but general soundness stays open. The requested
cross-length pairs are constructed at `L = 9`: `S = CCAACCCCCCCC`
(`h = 12`, verified in `C_506(L)` for `L = 9..12`) and the primitive
`g = CCAACCCCCCCCAACCCCCCCCCC` (`m = 24`) have identical length-`9` window
laws, hence identical read laws `q_S = q_g`; every read-based statistic is
blind, `Psi_cross` accepts `g` exactly when it accepts `S` (when
`m <= U`), all lag-`t` pair
spectra with `t < L` agree, and the KEY-L variance difference vanishes.
The pair passes every read-based merged guard; only candidate-side gates
(R1, fibre-singleton) reject it, and both are incomplete on named truth
classes. O7 remains OPEN.

**Epistemic class.** New proof (Theorem Z, Corollary Z2, Theorem N) modulo
audited imports at their stated scopes; exact finite construction and
enumeration (`VERIFIED FINITE`: the pair and the `C_506` memberships).
Not Lean, no audit of this note, no benchmark lower bound, no milestone
completion.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented uniform-start common-length reads;
`N*` with a `B`-knowing comparator; integer `u >= 3`; `U >= L` for §2;
the imports of §1.2 at their audited scopes.

**Evidence.** The proofs of §§2-3; `verify_506_psound_nonspread.py`
(40 exact checks); the audited notes of §1.2.

**Failed approaches.** Dropping the spread hypothesis while keeping the
fixed `tau` (re-audit: Bernstein double-counts `n`). Keeping `Var(P_dec)
<= 7/n` as if it were a per-read variance (same). Hoping that a
variance-efficient statistic alone separates concentrated truths: the pair
of §3 has zero gap at every coordinate. Treating the `1/(h|g|)` gap as a
separation (Proposition B2 of the cross-length note). Expecting the
`R1`/fibre gates to be free: they reject the pair but are incomplete on
non-R1 truths.

**Recommended next packet.** (i) For `L >= 10`, construct or rule out a
pair with `S in C_506(L)` and `q_S = q_g` (the width-`9` blindness is
already there; full indistinguishability needs `p_S = p_g` at width `L`).
(ii) A candidate-side gate with a completeness proof on non-R1 truths, or
an exact obstruction for every gate of bounded description. (iii) Push
`Psi_Z`'s noncentrality condition to a named non-spread truth class other
than the identical-spectrum pairs. (iv) `U < L` completeness (Remark D3).

**Branch and commit.** `research/506-s50-psound3-20261213`, based on
`origin/optimal-noisy` at `0e075ef4`; this note and
`verify_506_psound_nonspread.py` are committed on it (signed; see branch
history).

# The `B = L` length guard at the `N*` scale: no pairwise obstruction, the exact dominant-run information, and a partial guard (#506 milestone 2)

Status: **research note, new information theorem, exact finite read-law computations, one partial guard, and the open composite test.** Session 49, 2026-12-12, branch `research/506-s49-guard2-20261212`, based on `origin/optimal-noisy` at `f5e762c6` (pulled first). Exactly `epsilon = 1/20` symmetric substitution; no other noise rate is considered. No Lean, no manuscript or slide change, no merge, no GitHub post. It does **not** solve milestone 2, does not discharge `X10'`, and claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Sources read and used, at their audited statements unless flagged:
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `VERIFY_u`, `C_506`, `N*`, `X10'`; `X5` items 1-4);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(the `(GUARD)` statement, the refuted guard forms, the `h = 2L` doubled-family
ambiguity, `N*(L+1,L,1/8) <= 36 L^5`, `N*(2L,L,1/8) <= 160 L^5`, the spike
lemma, the Euler-branch refutation);
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
with
[full-read-bl-anchor-soundness-audit-506.md](full-read-bl-anchor-soundness-audit-506.md)
(the `h = L+1` anchor witness `S = A^9 C^392`, `T = A^9 C^391`, the mixture
expectation, and its refutation of full `(P-sound)` for tags 11 and 8);
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) (tag 7
full `(P-sound)` already refuted; imported);
`full-read-bl-guard-506.md` at `f832fb04` of
`origin/research/506-s49-blguard-20261212` **with its independent audit**
`full-read-bl-guard-audit-506.md` at
`4426b851` of `origin/research/506-s49-blgaudit-20261212` (the dominant-run
collision **repaired**: `R >= h-9`, or the general bound
`((h-R+g)/h) 2(g+8)`; exact range `8(g+8)^2 <= h`; the `g = 1..8` anchor
extension is finite computation; the tag-7 witness is valid but not new; the
linear-window identity and the `h = 2L` ambiguity; `(GUARD)` OPEN);
`x9-certified-length-frontier2-506.md`
at `88518585` (the `h = 2.2L` and `h = 2L` X9' refutations, for how length
stages are defeated);
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
(the shared `VERIFY_u`, the tag table, the branch table).

Companion finite verifier:
[`verify_506_full_read_bl_guard2.py`](verify_506_full_read_bl_guard2.py)
(standard library only; exact `Fraction`/integer arithmetic; no randomness;
no floating point in any decision; lines whose value is a decimal are labelled
NUMERIC).

Labels: **proved** (argument here), **imported** (proved in an audited note
named), **verified finite** (exact bounded computation, evidence only),
**open**, **conjecture** (labelled, unproved).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`, `t = log2(1/delta) >= 3`, `u >= 3` an integer exponent and
`C_506 = C_506(L)` is the #506 truth class of [composition3-promise-506.md](composition3-promise-506.md).
For words `S`, `T` of length at least `L`, `q_S`, `q_T` are their length-`L`
read laws, `D_B(q_S,q_T) = -ln sum_y sqrt(q_S(y) q_T(y))` is the Bhattacharyya
divergence and `N*(B,L,delta)` is the minimax sample requirement whose
comparator knows `B` but not `h`.

- **Theorem A (pairwise information is always within a constant of `N*`;
  proved here, Section 2).** For every `L >= 2`, every `B >= L`, every
  `0 < delta < 1/2` and every `S, T in C_506` with `|S|, |T| <= B`:

  ```
  pairwise requirement at delta   <=  ln(1/delta) / D_B(q_S,q_T),
  minimax requirement  N*(B,L,delta) >=  ln(1/(1-(1-2 delta)^2)) / (2 D_B(q_S,q_T)),
  ```

  so the pairwise requirement is at most `C(delta) N*` with
  `C(delta) = 2 ln(1/delta) / ln(1/(1-(1-2 delta)^2))`; at `delta = 1/8`
  (i.e. `u = 3`), `C = 6 ln 2 / ln(16/7) = 5.031...`. **Consequently no pair
  of class truths can force a `(P-sound)` branch to abstain at `n >= C_0 N*`,
  and the `B = L` slice `(P-complete)` is not threatened by pair closeness.**
  Any obstruction to `(GUARD)` is composite (all `4^L` length-`L` candidates
  at once) or computational (word-RAM), never a "pair with too small chi^2".
- **Proposition B (dominant-run information; proved + verified finite,
  Section 2).** For a two-run truth `S = A^a C^{h-a}` (`h = L+g`) and
  `T = A^a C^{L-a}` with `g = 1`, the `h` linear windows of `S` are exactly
  the `C`-starting rotations of `T` (all `L-a+1` of them) together with all
  `a` rotations of `U = A^{a-1} C^{L-a+1}`; the `A`-starting rotations of
  `T` are absent, so `q_S != q_T`, while the cyclic front end is blind to
  the rotation offset (Lemma 2.3). The length
  information is carried by the **linear** letter-count / run-length
  histogram and by the wrap position of the run inside the read, which the
  cyclic `k`-spectrum is invariant to by definition (Lemma 2.3). Exact full
  read-law KL at `L = 4..8`: `1.008913, 0.838722, 0.716454, 0.624429,
  0.552694` (NUMERIC values of exact rational sums); at `L = 400` the exact
  letter-count marginal KL is `4.159531e-05` for the anchor pair
  (`L^2 KL = 6.655`).
- **Proposition C (partial guard for `h >= 2L`; proved, Section 4).** With
  `lambda' = 6`, `C_G = C_0 = 2^28`, the letter-count variance test (accept
  `g` iff `Var_hat_a <= V_a(g) + tau(n)` for every letter `a`, with
  `tau(n) = 6 L sqrt(0.05 L/n)` and `V_a(g)` the exact noisy variance under
  `g`) satisfies the `(GUARD)` completeness clause and the `(GUARD)`
  soundness clause for every truth with `|S| >= 2L`, in `O(nL)` work.
- **`(GUARD)` for `L < |S| < 2L`: OPEN (Section 5).** The exact missing step
  is stated. The known obstructions (fixed-order cyclic spectrum, linear
  `k`-window law at `h = 2L`, exact-match, order-`L` law, fixed-span) are
  imported; by Theorem A no pairwise-statistical obstruction can exist.
- **Composition (Section 6).** `U_aud'''` and `C = 2^4149` are unchanged.
  Conditional on `(GUARD)` at constants `(C_G, C_0^g)`, tags 7, 8 and 11
  become `(P-sound)` at the imported conditional constants
  `C_0 = 5 max(C_0^{slice}, C_0^g)` (anchor `5 max(3 x 10^13, C_0^g)`), each
  keeping its `(P-complete)` home class; `X10'` still needs the union of the
  home classes to cover `R0`, so it is not discharged by the guard alone.

## 1. Setting

### 1.1 Read law and `C_506`

`S in C_506(L)` is a primitive circular DNA word of length `h = |S| >= L`
whose own-length `L`-spectrum fibre is a singleton ([composition3-promise-506.md](composition3-promise-506.md)
Section 1.1). A read is a uniform-start oriented length-`L` window of `S`,
each coordinate passed through `K` independently:
`q_S(y) = (1/h) sum_{r in Z_h} prod_{j=0}^{L-1} K(y_j, S_{r+j})`; `p_S` is the
clean window law (uniform over the `h` starts with multiplicity) and
`q_S = K^{tensor L} p_S`. `K` is invertible with inverse `M` (`59/56`
diagonal, `-1/56` off diagonal).

### 1.2 Definition P, Definition V and `(GUARD)`

Definition P and Definition V are as in [composition3-promise-506.md](composition3-promise-506.md)
Section 3.2 (audited): a branch `q = (H_q, N_q, out_q)` in worst-case `O(nL)`
word-RAM work, returning `ABSTAIN` or a `VERIFY_u`-verified `(g,C)`, is
*promise-certified* with `C_0 >= 1`, `c_q` if `(P-complete)` holds on `H_q`
at `n >= N_q(B,L,u)`, `N_q <= c_q N*(B,L,2^-u)`, and `(P-sound)` holds for
every `S in C_506` with `|S| <= B` at `n >= C_0 N*(B,L,2^-u)`. No soundness
of `VERIFY_u` is assumed.

`(GUARD)` is the shared length test of [full-read-length-guard-506.md](full-read-length-guard-506.md)
Section 6.1: there are absolute constants `C_G, C_0` and a randomized
worst-case `O(nL)` word-RAM test `Psi(Y_1..Y_n, g, u)` (`|g| = L`) such that
for all `L >= 2`, `B >= L`, `u >= 3`, `S in C_506` with `|S| <= B`:

- (completeness) if `|S| = L`, `g` a rotation of `S`, and
  `n >= C_G L(u + ln L)`, then `Pr[Psi accepts] >= 1 - 2^-u`;
- (soundness, strong form) if `|S| > L` and `n >= C_0 N*(B,L,2^-u)`, then
  `Pr[exists length-L g : Psi accepts g] <= 2^-u`.

The weak form fixes `g` in the soundness clause. Both forms are addressed
below.

### 1.3 Yardstick

`N*(B,L,delta)` is the minimax requirement over `{S in C_506 : |S| <= B}`
with a comparator that knows `B` but not `h`. The audited `X5` items give:
monotonicity in `B`; `N* >= c_B B^4 t/L` for `B > L` with `c_B = 1/52500`;
`10^-8 L(t + ln L) <= N*(L,L,delta) <= 15000 L(t + ln L)`; and `N* >= 1`
(imported from [composition3-promise-506.md](composition3-promise-506.md) Section 1.2
and [full-read-length-guard-506.md](full-read-length-guard-506.md) Section 1.1).
Also `N*(L+1,L,1/8) <= 36 L^5` and `N*(2L,L,1/8) <= 160 L^5` (proved in the
length-guard note, audited).

## 2. Information first: no pair can force abstention (item 1)

The packet asks for the KL (or chi^2) of the full read laws of the
dominant-run pairs and a comparison with `N*` at the true `B`, and for the
consequence if separation needed `n >> C N*`. The comparison is settled for
*every* pair at once by the two-point lower bound that defines a minimax
requirement, so no pair can need more than a constant times `N*`.

**Lemma 2.1 (two-point bounds; proved here).** Let `P = q_S`, `Q = q_T`,
`rho = sum_y sqrt(P(y) Q(y))` and `D_B = -ln rho`. For `n` reads and any test
with errors at most `delta` under both `P^{tensor n}` and `Q^{tensor n}`:

```
(1 - 2 delta) <= TV(P^n, Q^n) <= sqrt(1 - rho^{2n}).
```

Hence `n >= ln(1/(1-(1-2 delta)^2)) / (2 D_B)`. Conversely the maximum-
likelihood test has error at most `rho^n` under each hypothesis, so
`n <= ln(1/delta)/D_B` suffices.

*Proof.* The first inequality is the standard two-point bound
`max(err_P, err_Q) >= (1 - TV)/2`. For the second, `TV = (1/2) sum |p-q| =
(1/2) sum |sqrt p - sqrt q|(sqrt p + sqrt q) <= (1/2) sqrt( (sum (sqrt p -
sqrt q)^2)(sum (sqrt p + sqrt q)^2) )` by Cauchy-Schwarz, and
`sum (sqrt p - sqrt q)^2 = 2(1-rho)`, `sum (sqrt p + sqrt q)^2 = 2(1+rho)`,
so `TV <= sqrt(1-rho^2)`. For product measures `rho(P^n,Q^n) = rho^n`. The
ML error under `P` is `P(q >= p) <= sum_{q >= p} p <= sum sqrt(pq) = rho`, and
symmetrically under `Q`. `[]`

**Theorem A (proved here).** *For every `L >= 2`, `B >= L`, `0 < delta < 1/2`
and `S, T in C_506` with `|S|, |T| <= B`:*

```
ln(1/(2 delta)) / D_B(q_S,q_T)  <=  C(delta) N*(B,L,delta),
C(delta) = 2 ln(1/(2 delta)) / ln(1/(1-(1-2 delta)^2)).
```

*At `delta = 1/8`: `C = 6 ln 2 / ln(16/7) = 5.031...`. In particular at
`n >= C_0 N*` with `C_0 >= C(delta)` the optimal pairwise test for `(S,T)`
has error at most `delta`, for every pair simultaneously.*

*Proof.* Both `S` and `T` lie in the finite class over which `N*` is the
minimax requirement, so `N*` is at least the two-point requirement of
Lemma 2.1. Divide the upper bound by the lower bound. `[]`

**Consequences (proved here).**

1. *No pair forces abstention.* A `(P-sound)` branch that abstains on a pair
   loses `(P-complete)` on that pair; Theorem A says a pair never makes this
   necessary at the `N*` scale, because the optimal pairwise test separates
   it there. In particular the packet's premise "if separation needs
   `n >> C N*` for some pair with `B = |S|`" is realized by **no** pair of
   class truths.
2. *The `B = L` slice is safe.* The `(P-complete)` obligation on the slice
   `h = L` (e.g. `X10'` with `B = L`) cannot be lost to a closeness argument
   between two class truths. The slice difficulty is the `O(nL)` algorithm,
   not the information.
3. *Shape of any `(GUARD)` obstruction.* It must be composite in the
   `4^L` candidates (the union bound costs `2L` in the exponent,
   [composition3-audit-506.md](composition3-audit-506.md) Section 4.2) or
   computational (a word-RAM lower bound); a two-point chi^2 obstruction is
   impossible.

### 2.1 Exact read-law KL of the dominant-run pairs

The dominant-run collision is now the **repaired** statement of
`full-read-bl-guard-audit-506.md`: a truth
`S` of length `h = L+g` with a run of length `R >= h-9` (or the general bound
`((h-R+g)/h) 2(g+8)`) presents the length-`L` cyclic-spectrum branches with
`D(T)` for `T = S` minus `g` letters of the run whenever `8(g+8)^2 <= h`.
For such a pair the *full* read laws are nevertheless different, and their
exact KL is computed here at small `L`.

**Proposition 2.2 (rotation-offset decomposition; proved here).** *Let
`h = L+1`, `1 <= a <= L-1`, `S = A^a C^{h-a}`, `T = A^a C^{L-a}` and
`U = A^{a-1} C^{L-a+1}`. The multiset of the `h` linear length-`L` windows
of `S` is exactly*

```
{ C^m A^a C^{L-a-m} : 0 <= m <= L-a }  u  { A^{a-1-x} C^{L-a+1} A^x : 0 <= x <= a-1 },
```

*while the `L` windows of `T` are `{ C^m A^a C^{L-a-m} : 0 <= m <= L-a } u
{ A^j C^{L-a} A^{a-j} : 1 <= j <= a-1 }`. Hence `p_S != p_T` and
`q_S != q_T`.*

*Proof.* A window of `S` misses one position. Missing a `C` at position `y`
gives `C^{h-1-y} A^a C^{y-a}`, i.e. `C^m A^a C^{L-a-m}` with `m = h-1-y`
ranging over `0..L-a`. Missing an `A` at `x` gives
`A^{a-1-x} C^{h-a} A^x = A^{a-1-x} C^{L-a+1} A^x`. The windows of `T` are its
rotations, displayed. Equality of the normalized multisets would need every
`T`-rotation to appear with integer multiplicity `h/L = (L+1)/L`, impossible;
so `p_S != p_T`, and `q_S != q_T` since `K^{tensor L}` is invertible. `[]`
(verifier block [E] checks both multisets and `p_S != p_T` exactly for
`L = 5, 6, 7` and all `a`.)

The same window census for general `g` gives the `h`-term mixture over the
two-run words `A^{a-j} C^{L-a+j}`, `j = 0..min(a,g)`, with integer
multiplicities; the verifier computes the KL directly for `g = 1` (the table)
and does not use a two-term formula.

**Consequence for the KL.** By Proposition 2.2 and the support inclusion
the two read laws differ, so `KL(q_S||q_T) > 0`; no closed form is claimed.
The exact values (verifier block [C], exact rational read weights; the
decimal is NUMERIC):

| `L` | `a` | `h` | `KL(q_S||q_T)` | `KL(q_T||q_S)` | `KL(count_A)` | `L^2 KL(q_S||q_T)` |
|---|---|---|---|---|---|---|
| 4 | 2 | 5 | 1.008913 | 0.882285 | 0.407213 | 16.143 |
| 5 | 2 | 6 | 0.838722 | 0.708337 | 0.292504 | 20.968 |
| 6 | 2 | 7 | 0.716454 | 0.591366 | 0.220294 | 25.792 |
| 7 | 2 | 8 | 0.624429 | 0.507340 | 0.171717 | 30.597 |
| 8 | 2 | 9 | 0.552694 | 0.444053 | 0.137410 | 35.372 |

At `L = 400`, `S = A^9 C^392`, `T = A^9 C^391` (the anchor witness), the exact
letter-count marginal KL is `4.159531e-05` for the letter `A` and
`1.294650e-05` for `C` (NUMERIC values of exact rational sums;
`L^2 KL = 6.655` and `2.071`). By data processing it is a lower bound on the
full `KL(q_S||q_T)`, which is therefore at least `4.159531e-05` at that
instance. The count-based pairwise test at that instance needs at most
`(u + ln 2)/4.159531e-05 <= 2.4 x 10^4 u` reads, which is at most
`25 N*` at `B = 401` by `N* >= c_B B^4 u/L >= 3690` at `u = 3`. The table's
`L^2 KL(q_S||q_T)` column is finite evidence for an `L^{-2}` scaling, not a
general bound.

### 2.2 Which statistic carries the information

**Lemma 2.3 (the cyclic spectrum is blind to the wrap; proved here).** *For
every word `y` of length `L` and every rotation `y'` of `y`, the cyclic
`k`-spectrum of `y` equals that of `y'`, for every `k <= L`. Hence any statistic
that factors through the per-read cyclic `k`-spectra is invariant under
rotating each read.*

*Proof.* The cyclic windows of `y` are the same multiset as those of `y'`.
`[]`

Under a dominant-run truth the missed block slides, so the wrap position of
the run inside the linear read changes while the cyclic spectrum does not.
The information sits in the **linear** read's:

- letter-count / run-length histogram (the exact A-count is `a` or `a-1`
  according to whether the missed position is an `A`; general `g` gives
  `a - #A`(missed block));
- boundary (wrap) position of each run, i.e. the offset of the run start
  inside the read;
- order of the letters along the read (the read is a linear word, and its
  prefix/suffix are the two sides of the deleted block).

None of these is a function of the cyclic spectrum, and all of them are
`O(nL)` computable. This answers the packet's "which statistic carries the
information": the read-boundary statistics, not the cyclic spectrum.

## 3. The guard (item 2): partial positive, then open

`(GUARD)` asks for one test working for every `h > L`. The information is
there (Theorem A), but the `O(nL)` composite test over all `4^L` candidates is
the open difficulty. This section proves the `h >= 2L` half and isolates the
open regime `L < h < 2L`.

### 3.1 The variance test

For a length-`L` candidate `g` and letter `a` put
`c_a(g)` = number of `a` in `g`, and

```
V_a(g) = c_a(g) (19/20)(1/20) + (L - c_a(g)) (1/60)(59/60)
       = 19 c_a(g)/400 + 59(L - c_a(g))/3600,
tau(n) = 6 L sqrt(0.05 L / n),
Psi: accept g  iff  Var_hat_a <= V_a(g) + tau(n) for every letter a,
```

where `Var_hat_a = (1/n) sum_i (X_{i,a} - bar X_a)^2` is the empirical variance
of the count `X_{i,a}` of `a` in read `i`.

**Lemma 3.1 (facts; proved here).** *Let `h >= L`, `p_a = c_a(S)/h` and let
`J_a` be the count of `a` in the missed block (length `h-L`).*

1. *`Var(clean count of a) = L p_a (1-p_a) (h-L)/(h-1)` exactly
   (hypergeometric), and for `h >= 2L` this is at least
   `L p_a (1-p_a)/2`.*
2. *`max_a p_a (1-p_a) >= 3/16`.*
3. *Under a length-`L` truth `g`, `Var(X_a) = V_a(g) <= 19L/400`.*
4. *Under any truth `S`, `Var(X_a) >= Var(clean count of a)`, and the fourth
   central moment of `X_a` is at most `2 L^3`.*

*Proof.* (1) is sampling `L` of `h` positions without replacement;
`(h-L)/(h-1) >= 1/2` is `h >= 2L-1`. (2) `sum p_a = 1`, so some `p_a >= 1/4`,
and `p(1-p) >= 3/16` on `[1/4,3/4]`, `>= 1/4` outside. (3) is the
Poisson-binomial variance at `h = L`, maximized at `c_a = L`. (4) is the law
of total variance `Var(X) = E Var(X|W) + Var(E[X|W]) >= Var(clean)`; for the
fourth moment, given the window `W` the count is a sum of `L` independent
Bernoullis, so `mu_4(W) <= 3 V(W)^2 + V(W)`, and with
`X - mu = (X - E[X|W]) + (E[X|W] - mu)`,
`mu_4 <= 8(3(0.0475L)^2 + 0.0475L + L^2 Var(clean)) <= 2L^3` using
`Var(clean) <= L/4`. `[]`

**Proposition 3.2 (partial `(GUARD)`: the `h >= 2L` half; proved here).**
*`Psi` is deterministic, `O(nL)` word-RAM, and with `C_G = C_0 = 2^28` it
satisfies:*

- *(completeness) if `|S| = L`, `g` a rotation of `S` and
  `n >= C_G L(u + ln L)`: `Pr[Psi accepts] >= 1 - 2^-u`;*
- *(soundness, strong form, for `|S| >= 2L`) if `S in C_506`, `|S| >= 2L`,
  `B >= |S|` and `n >= C_0 N*(B,L,2^-u)`:
  `Pr[exists length-L g : Psi accepts g] <= 2^-u`.*

*Proof.* Work is `O(nL)` (count letter occurrences; `V_a(g)` in `O(L)`).
Completeness: `X_{i,a}` is a sum of independent Bernoullis; by Lemma 3.1(3)
and the standard fourth-moment bound `mu_4 <= 3V^2 + V`, Bernstein gives for
the second central moment
`Pr[|Var_hat_a - V_a| >= tau/2] <= 2 exp(-n tau^2 / (8(3V_a^2 + V_a)))`,
and `n tau^2 = 36 * 0.05 L^3`, `V_a <= 0.0475 L`, so the exponent is at least
`14` for every `L >= 2` (verifier block [F]; at `L = 2` it is `14.75`, and it
grows). The mean-centering correction
`Pr[|bar X_a - c_a| >= sqrt(tau/2)]` is bounded by Bernstein with exponent at
least `18` at `L = 2` (verifier block [F]); union over at most `4` letters.
Soundness: let `a*` maximize `p_a(1-p_a)`. By Lemma 3.1, `Var(X_{a*}) >=
3L/32` and the threshold for every `g` is at most `19L/400 + tau` because
`V_{a*}(g) <= 19L/400`. Since `37L/800 - tau > 0` (at `n >= C_0 N* >=
C_0 * 16 c_B L^3 u`, `tau^2 = 36 * 0.05 / (C_0 * 16 c_B u) <= (37/800)^2`;
verifier block [F]), the one-sided Bernstein bound with deviation
`tau'' = 37L/800 - tau >= 37L/1600` and `mu_4 <= 2L^3` gives failure at most
`2 exp(-n tau''^2/(2(2L^3 + L^2 tau''/3)))`, whose exponent is at least
`100` at `C_0 = 2^28` (verifier block [F]). So `Var_hat_{a*} > 19L/400 +
tau`, and no `g` is accepted. `[]`

**What this does and does not give.** It is a proved `(GUARD)`-type test on the sub-regime
`h >= 2L` with explicit absolute constants (so the composite union over `g`
is handled). It is **not** `(GUARD)`: the regime `L < h < 2L` is untouched.

### 3.2 The open regime `L < h < 2L`

For `h = L+g` with `1 <= g < L`, the hypergeometric factor is
`(h-L)/(h-1) = g/(h-1)`, so the clean count variance is at most
`L p(1-p) g/h <= g p(1-p)`, of order `g`, of order `p(1-p)` at `g = 1` (and
`max_a p(1-p) >= 3/16`). The variance gap of the test of Proposition 3.2 is
therefore at most of order `g`, against a noise variance `0.0475 L`: for
`g = O(1)` the gap is a constant while the noise is `Theta(L)`, so that test
has no margin there. The dominant-run collision lives exactly in this
regime, and it is not handled here.

## 4. Exact missing step and verdict on `(GUARD)`

**`(GUARD)`: OPEN.** The exact missing statement, unchanged in substance but
now sharpened by Theorem A:

> an `O(nL)` statistic `Z(Y_1..Y_n, g)` and a threshold `theta(n)` such that
> (i) under `|S| = L` and `g in [S]`, `Pr[Z >= theta] >= 1 - 2^-u` at
> `n >= C_G L(u + ln L)`, and (ii) under every `S in C_506` with `|S| > L` and
> `n >= C_0 N*(B,L,2^-u)`, `Pr[exists length-L g : Z(g) >= theta] <= 2^-u`.

Proved around it: Theorem A (no pair obstruction, so the difficulty is
exactly the composite over `g` or the word-RAM cost); Proposition 3.2 (the
`h >= 2L` half); the imported obstructions for the named guard forms
(exact-match, order-`L` law, fixed-span marginals, cyclic fixed-order
spectrum, linear `k`-window law at `h = 2L`, and the row-mean fixed-alignment
barrier of [full-read-global-guard-506.md](full-read-global-guard-506.md)
Theorem P). Neither the positive statement nor its impossibility is proved
here. A failed construction is not an impossibility proof.

## 5. Consequences for tags 7, 8, 11 and the composition (item 3)

The packet asks for the branch consequences *if the guard exists*. No guard
for all `h > L` exists in this note, so the following is **conditional** and
is labelled so; the constants are the imported conditional ones of the
length-guard and anchor-soundness notes.

**Conditional statement (not claimed).** Assume `(GUARD)` at `(C_G, C_0^g)`.

| Tag | Branch | `(P-complete)` home class kept | `(P-sound)` after composing with `(GUARD)` |
|---|---|---|---|
| 7 | ACAG blocks | `H_ACAG^bal`, `L >= 1600`, `N_7 = 24000 L(u+ln L)`, `c_7 = 2.4 x 10^12` | full, at `C_0 = 5 max(2.4 x 10^12, C_0^g)` |
| 8 | Euler (`R1`) | `R1`, `N_8 ~ 14000 L(u+2+ln L)`, `c_8 ~ 2.4 x 10^12` | full, at `C_0 = 5 max(c_8, C_0^g)` |
| 11 | Anchor | `A_dag`, `N_10 = 14000 L(u+14)`, `c_10 = 3 x 10^13` | full, at `C_0 = 5 max(3 x 10^13, C_0^g)` |

The factor `5` is the `u -> u+1` exponent shift via `X2'(c)`; the anchor row is
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
Section 5.4, the blocks/Euler rows are [full-read-length-guard-506.md](full-read-length-guard-506.md)
Section 5. Without `(GUARD)`, tags 7, 8 and 11 have their full `(P-sound)`
**refuted** (imported: tags 11 and 8 in the anchor soundness note and its
audit, tag 7 in [full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md)
Theorem A, reconfirmed by the guard note's `L = 1600` witness).

**Composition.** Unchanged: `U_aud''' = {L < 400} u R4 u W_R1 u H_gamma3 u
W_band u H7^2` and `C = 2^4149` ([x9-word-soundness-506.md](x9-word-soundness-506.md)
Theorem 6.1; `ceil(2^4148 N*) <= 2^4149 N*` since `N* >= 1`). Even with
`(GUARD)`, `X10'` is not discharged: it asks for `H_10 = {S in C_506 :
|S| = L}` at every `B >= |S|`, and the guarded branches cover only the union
of their home classes `A_dag u R1 u H_ACAG^bal`, which is not all of `H_10`
(the anchor soundness audit also records `H_V u H_ACAG^bal` as the slice
covered by the audited selector). The guard would upgrade three branches,
not close `X10'`. No constant of the composition changes.

## 6. Finite verifier

`python3 docs/research/verify_506_full_read_bl_guard2.py` (standard library
only; exact `Fraction`/integer arithmetic; no randomness; decisions exact,
decimal values labelled NUMERIC). It checks, among others: [A] the channel
and inverse-channel constants; [B] the two-point arithmetic `1-(1-2 delta)^2
= 7/16` at `delta = 1/8` and `C(1/8) < 5.032` with a rigorous `ln 2` bracket
from the `atanh` series; [C] the exact full read-law KL of the two-run pairs
at `L = 4..8` (exact rational weights `57^m/60^L` summed over all `4^L` reads)
and the exact letter-count marginal, with `KL(count) <= KL(full)`; [D] the
exact letter-count marginal KL at `L = 400` for the anchor pair, with the
exact support inclusion (so positivity is exact); [E] the rotation-offset
decomposition of Proposition 2.2 exactly, and the rotation invariance of the
cyclic spectrum; [F] the Proposition 3.2 constants
`3/32 - 19/400 = 37/800`, `(h-L)/(h-1) >= 1/2` at `h >= 2L`,
`max p(1-p) >= 3/16`, the `tau` bounds at `C_G = C_0 = 2^28`, and the
Bernstein exponents; [G] the composition bookkeeping `2^4148 < 2^4149`,
`125 * 1.4e13 < 2^4148`.

Recorded output 2026-12-12:

```
== [A] channel constants ==
[ok] K row sums to 1
[ok] K M = I on the 4-letter simplex
[ok] Mtilde = 56 M has entries 59 diagonal, -1 off
[ok] lambda = 1 - eps*4/3 = 14/15
== [B] two-point information constants ==
[ok] 1-(1-2 delta)^2 = 7/16 at delta = 1/8
[ok] rigorous ln 2 bracket inside (0.693147, 0.693148)
[ok] C(1/8) = 6 ln2 / ln(16/7) < 5.032
    NUMERIC C(1/8) in [5.030834, 5.030834]
[ok] Pinsker two-point constant 2(1-2delta)^2 = 9/8 at delta=1/8
== [C] exact full read-law KL, two-run pairs, L = 4..8 ==
[ok] L=4: |S| = L+1, |T| = L
[ok] L=4: S primitive with singleton L-fibre (all (L-1)-mers distinct)
[ok] L=4: T primitive with singleton L-fibre
[ok] L=4: support of q_S inside support of q_T
[ok] L=4: support of q_T inside support of q_S
[ok] L=4: KL(q_S||q_T) > 0 and KL(q_T||q_S) > 0
    NUMERIC L=4 KL(S||T) = 1.008913  KL(T||S) = 0.882285  L^2 KL = 16.143
[ok] L=5: |S| = L+1, |T| = L
[ok] L=5: S primitive with singleton L-fibre (all (L-1)-mers distinct)
[ok] L=5: T primitive with singleton L-fibre
[ok] L=5: support of q_S inside support of q_T
[ok] L=5: support of q_T inside support of q_S
[ok] L=5: KL(q_S||q_T) > 0 and KL(q_T||q_S) > 0
    NUMERIC L=5 KL(S||T) = 0.838722  KL(T||S) = 0.708337  L^2 KL = 20.968
[ok] L=6: |S| = L+1, |T| = L
[ok] L=6: S primitive with singleton L-fibre (all (L-1)-mers distinct)
[ok] L=6: T primitive with singleton L-fibre
[ok] L=6: support of q_S inside support of q_T
[ok] L=6: support of q_T inside support of q_S
[ok] L=6: KL(q_S||q_T) > 0 and KL(q_T||q_S) > 0
    NUMERIC L=6 KL(S||T) = 0.716454  KL(T||S) = 0.591366  L^2 KL = 25.792
[ok] L=7: |S| = L+1, |T| = L
[ok] L=7: S primitive with singleton L-fibre (all (L-1)-mers distinct)
[ok] L=7: T primitive with singleton L-fibre
[ok] L=7: support of q_S inside support of q_T
[ok] L=7: support of q_T inside support of q_S
[ok] L=7: KL(q_S||q_T) > 0 and KL(q_T||q_S) > 0
    NUMERIC L=7 KL(S||T) = 0.624429  KL(T||S) = 0.507340  L^2 KL = 30.597
[ok] L=8: |S| = L+1, |T| = L
[ok] L=8: S primitive with singleton L-fibre (all (L-1)-mers distinct)
[ok] L=8: T primitive with singleton L-fibre
[ok] L=8: support of q_S inside support of q_T
[ok] L=8: support of q_T inside support of q_S
[ok] L=8: KL(q_S||q_T) > 0 and KL(q_T||q_S) > 0
    NUMERIC L=8 KL(S||T) = 0.552694  KL(T||S) = 0.444053  L^2 KL = 35.372
[ok] L=4: count support inclusion
[ok] L=4: KL(count) <= KL(full) (data processing, margin > 1e-50)
    NUMERIC L=4 count KL = 0.407213  full KL = 1.008913
[ok] L=5: count support inclusion
[ok] L=5: KL(count) <= KL(full) (data processing, margin > 1e-50)
    NUMERIC L=5 count KL = 0.292504  full KL = 0.838722
[ok] L=6: count support inclusion
[ok] L=6: KL(count) <= KL(full) (data processing, margin > 1e-50)
    NUMERIC L=6 count KL = 0.220294  full KL = 0.716454
[ok] L=7: count support inclusion
[ok] L=7: KL(count) <= KL(full) (data processing, margin > 1e-50)
    NUMERIC L=7 count KL = 0.171717  full KL = 0.624429
[ok] L=8: count support inclusion
[ok] L=8: KL(count) <= KL(full) (data processing, margin > 1e-50)
    NUMERIC L=8 count KL = 0.137410  full KL = 0.552694
== [D] L = 400 anchor pair: exact letter-count marginal KL ==
[ok] count support of q_S inside that of q_T
[ok] count laws differ exactly (=> KL > 0)
[ok] KL_A > 0
    NUMERIC L=400 KL_A = 4.15953136e-05   L^2 KL_A = 6.6553
[ok] C: count support inclusion
    NUMERIC L=400 KL_C = 1.29464952e-05   L^2 KL_C = 2.0714
    NUMERIC count-based pairwise requirement <= (u+ln2)/KL_A = 2.9596e+04 u
[ok] pairwise requirement at L=400 is <= 25 N* (N* >= 3690)
== [E] rotation-offset decomposition and cyclic-spectrum blindness ==
[ok] L=5 a=2: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=5 a=2: p_S != p_T exactly (=> q_S != q_T)
[ok] L=5 a=3: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=5 a=3: p_S != p_T exactly (=> q_S != q_T)
[ok] L=6 a=2: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=6 a=2: p_S != p_T exactly (=> q_S != q_T)
[ok] L=6 a=3: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=6 a=3: p_S != p_T exactly (=> q_S != q_T)
[ok] L=6 a=4: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=6 a=4: p_S != p_T exactly (=> q_S != q_T)
[ok] L=7 a=2: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=7 a=2: p_S != p_T exactly (=> q_S != q_T)
[ok] L=7 a=3: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=7 a=3: p_S != p_T exactly (=> q_S != q_T)
[ok] L=7 a=4: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=7 a=4: p_S != p_T exactly (=> q_S != q_T)
[ok] L=7 a=5: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=7 a=5: p_S != p_T exactly (=> q_S != q_T)
[ok] cyclic k-spectrum invariant under rotation (all words L<=5)
== [F] partial guard constants (h >= 2L) ==
[ok] 3/32 - 19/400 = 37/800
[ok] (h-L)/(h-1) >= 1/2 for 2L <= h, L <= 199 (algebra: 2(h-L) >= h-1 iff h >= 2L-1)
[ok] p(1-p) >= 3/16 on [1/4,3/4] (checked at the corners of the two monotone pieces)
[ok] tau^2 <= (37/800)^2 at C_0 = 2^28 (soundness gap half)
[ok] L=2: completeness Bernstein exponent 1.8L^3/(8 mu4) = 14.75 >= 14
[ok] L=3: completeness Bernstein exponent 1.8L^3/(8 mu4) = 29.86 >= 14
[ok] L=10: completeness Bernstein exponent 1.8L^3/(8 mu4) = 195.33 >= 14
[ok] L=100: completeness Bernstein exponent 1.8L^3/(8 mu4) = 3106.13 >= 14
[ok] sqrt(tau/2) <= 1/400 at L=2, n >= C_G L(u+ln L)
[ok] centering Bernstein exponent 18.6 >= 18 at L=2
[ok] L=2: soundness Bernstein exponent 131 >= 100
[ok] L=10: soundness Bernstein exponent 3.27e+03 >= 100
[ok] L=100: soundness Bernstein exponent 3.27e+05 >= 100
== [G] composition bookkeeping ==
[ok] 2^4148 < 2^4149
[ok] 125 * 1.4e13 < 2^4148
[ok] 125 * 2.4e12 < 2^4148
[ok] 125 * 3e13 < 2^4148

OK: all full-read B=L guard2 checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the proofs in Sections 2-4.

## 7. Limitations

- Theorem A compares each pair with `N*`; it does not construct the
  `O(nL)` composite test and does not prove `(GUARD)`.
- The exact KL values are at small `L` (`4..8`) and one `L = 400` marginal;
  they are evidence for the `L^{-2}` scaling, not a general bound on it.
- Proposition 3.2 covers `h >= 2L` only. The regime `L < h < 2L`, where the
  dominant-run collision lives, is open.
- The `(P-sound)` consequences for tags 7, 8, 11 are conditional on
  `(GUARD)` and do not discharge `X10'`.
- No Lean, no milestone claim, no general lower bound.

## Ledger

- **Question.** Packet `guard2`: (1) for dominant-run pairs `(S, |S| = L+g;
  T, |T| = L)` compute the KL/chi^2 of the full read laws at `eps = 1/20`
  and compare with `N*(B,L,delta)` at the true `B`; if some pair needs
  `n >> C N*`, say what that does to `(P-sound)` and to `(P-complete)` on the
  `B = L` slice; else name the statistic carrying the information. (2) Give
  an `O(nL)` guard accepting the true `T` and rejecting every `S in C_506`
  with `|S| != L` that could make a `B = L` branch output `T`, at
  `n >= C N*`, or the realisable obstruction, or a word-RAM argument.
  (3) If the guard exists, state how tags 7, 8, 11 become `(P-sound)` and
  what `(P-complete)` home class each keeps, with constants, and what
  changes in the composition (`U_aud'''`, `C = 2^4149`).
- **Result.** (1) **Resolved.** Theorem A: for every pair of class truths the
  pairwise requirement is at most `C(delta) N*` with `C(1/8) = 5.031...`;
  no pair forces abstention, the `B = L` slice is safe, and any obstruction
  must be composite or computational. Exact full read-law KL at `L = 4..8`
  and the exact `L = 400` letter-count marginal (`4.159531e-05`) are
  recorded; the informative statistic is the linear run-length/letter-count
  and wrap-position histogram, which the cyclic spectrum is invariant to
  (Lemma 2.3). (2) **Partially solved; `(GUARD)` OPEN.** Proposition 3.2
  proves the variance test with `C_G = C_0 = 2^28` for `h >= 2L` (both
  `(GUARD)` clauses, strong form). For `L < h < 2L` the exact missing step is
  Section 4; the imported obstructions cover the named forms; by Theorem A no
  pair obstruction can exist. (3) **Conditional.** With `(GUARD)` at
  `(C_G, C_0^g)`, tags 7, 8, 11 become fully `(P-sound)` at
  `C_0 = 5 max(C_0^{slice}, C_0^g)` (`2.4 x 10^12`, `~2.4 x 10^12`,
  `3 x 10^13` respectively), keeping `H_ACAG^bal`, `R1`, `A_dag`;
  `U_aud'''` and `C = 2^4149` are unchanged, and `X10'` remains open because
  the home classes do not cover `H_10`.
- **Epistemic class.** New analytical theorem (Theorem A, Lemma 2.1) and a
  partial guard (Proposition 3.2), with exact finite computations; the guard
  for `L < h < 2L` is explicitly open. Not an audit, no Lean, no milestone
  claim.
- **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`;
  single-strand oriented uniform-start common-length reads; `N*` comparator
  knows `B` not `h`; Definition P with Definition V; the repaired
  dominant-run hypothesis `R >= h-9` from the guard-note audit; audited `X5`
  items 1-4; the branch definitions at their stated scopes.
- **Evidence.** Proofs in Sections 2-4 and 5; `verify_506_full_read_bl_guard2.py`
  recorded in Section 6; the exact KL tables.
- **Failed approaches.** Seeking a "pair with too small chi^2" as the guard
  obstruction: Theorem A rules it out, since both members of any pair are in
  the minimax class and `N*` is at least the two-point requirement. Hoping the
  variance statistic handles `h = L+g` with small `g`: the clean variance is
  only of order `g`, so at `g = O(1)` it is below the noise variance and the
  required `n` is `Omega(L^3/g^2)`, at the `N*` boundary; hence the split at
  `h = 2L`. Treating the dominant-run collision as general for any run: the
  audited counterexample `S = A^100 C^600` shows the hypothesis must be
  `R >= h-9`.
- **Recommended next packet.** (i) The regime `L < h < 2L` of `(GUARD)`:
  either an `O(nL)` composite test with uniform separation over the `4^L`
  candidates (e.g. an exact `O(nL)` per-candidate likelihood for the
  wrap-position statistic), or a word-RAM lower bound, or a branch-specific
  abstention proof. (ii) Independent audit of Theorem A's use of `N*` (it
  only uses the definition) and of Proposition 3.2's Bernstein constants.
  (iii) Decide tag 9 (its exact missing step is unchanged).
- **Branch and commit.** `research/506-s49-guard2-20261212`, based on
  `origin/optimal-noisy` at `f5e762c6`; this note and
  `verify_506_full_read_bl_guard2.py` are committed on it (signed) and pushed
  to origin. Not merged.

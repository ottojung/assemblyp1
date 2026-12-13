# Repairing the random half of the strong whole-read length guard: the `L < h < 2L` regime is restored by a variance dichotomy, option (a) is impossible on `C_506`, and `h >= 2L` remains open (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note, independently audited** (`full-read-bl-guard-repair-audit-506.md` at `e2913399`:
PASS with repairs R-1 to R-8, no FAIL; the repairs are applied here, with the repair log in Section 9).
Originally written as a packet note without an independent audit. It repairs the part of
[full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) that used Lemma CV, after the
kernel-checked refutation `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` and its independent review
[lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md). The strong-guard restoration below is
only on `L < |S| < 2L` and only for the modified test `Psi_U'`; `h = 2L` and `h > 2L` were open at that point; **update 2026-12-13:** they are now supplied for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited: PASS with repairs R-1..R-3 and verifier items V-1..V-2), so with Theorem SG-2L the strong `(GUARD)` holds for all `h > L` at exactly `eps = 1/20` for the contiguous circular uniform-start read model, with `B >= |S|` in soundness and the Section 2 imports at their audited scopes; `X10'`'s decoder/slice half remains open. It proves
no new lower bound, does not complete milestone 2, and considers no noise rate other than exactly
`eps = 1/20`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20`
symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case
word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Companion finite verifier:
[`verify_506_full_read_bl_guard_repair.py`](verify_506_full_read_bl_guard_repair.py) (standard library and
`fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision).
Recorded output is in Section 7.

Labels: **proved here** (argument in this note), **imported audited** (a named note with an independent PASS audit,
at that scope), **kernel-checked** (Lean, with the axiom list), **verified finite** (exact bounded computation;
evidence for the listed instances only), **open** (not established).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`, `lambda = 14/15`,
`lambda^2 = 196/225`, `L >= 2`, `h = |S|`, `p_a = p_a(S) = c_a(S)/h`, and `C_506 = C_506(L)` is the #506 truth
class of [composition3-promise-506.md](composition3-promise-506.md) Section 1.1. Reads are uniform-start
contiguous circular length-`L` windows through the product channel `K^{tensor L}`
(`SourceFaithfulIs.Genome.window` then `noisy5Law`, the model of the kernel-checked
`noisy5Law_eq_window`). `X_a` is the count of `a` in one noisy read, `C_a(t)` the count of `a` in the clean
window starting at `t`, and

```
D(S) = sum_a Var_t(C_a) = W_block(S) = (1/h) sum_t sum_a (C_a(t) - L p_a)^2 .
```

`D` is exactly the `W_block` of the strong note (`Wlet(S) = lambda^2 D(S)`).

- **Option (a) is IMPOSSIBLE on `C_506` (Theorem OB, Section 2).** There is no constant `c` with
  `D(S) <= c L` for all `S in C_506`. In fact for every `L >= 2` the literal two-run words
  `S = A^m C^{m+1}` (`m >= L`, `h = 2m+1`) lie in `C_506(L)` and have `D(S) -> L^2/2` as `m -> infinity`;
  so `D(S)/L` is unbounded on `C_506`. The kernel-checked instance `S = A^13 C^14`, `L = 18` is the same
  phenomenon (`D = 68/3 > 18/4`). Any `O(L)` window-variance input must therefore use more than membership in
  `C_506`.
- **Option (b): the `L < h < 2L` random half is RESTORED (Theorem SG-2L, Section 4).** Add the
  candidate-independent variance-excess test `U' > Theta` of Section 3 to `Psi_U`. If `D(S) <= L/4` then
  `Var(X_a) <= 955L/3600 <= 27L/100`, so the historical proof of [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md)
  Sections 5-7 goes through verbatim (Lemma SPLIT and `(BND)` are untouched). If `D(S) > L/4` the test rejects
  **every** candidate `g` with failure `<= 2^-u` at the `N*` scale, so the strong form holds without a candidate
  union. Hence the strong soundness clause of `(GUARD)` holds for the modified test `Psi_U'` on the regime
  `L < |S| < 2L` at `(C_G, C_0) = (2^29, 2^200)` (integer `u`) and `C_0 = 2^205` (general
  `0 < delta <= 1/8`), with the same constants as the historical note. This restores, on `L < |S| < 2L` and
  for `Psi_U'` only, the `(L,2L)` part of: Proposition CONC's `(UM)` and `(Q)` probability bounds (under
  `D <= L/4`), the `Psi_U` error bound, and the guard half of `X10'` (`(I-SG)` of
  [x10-decoder-506.md](x10-decoder-506.md) and [x10-np1-506.md](x10-np1-506.md)), of the `H_R1` `F12`
  composite, and of the tag 7/8/11 composite `(P-sound)`. It does **not** restore Theorem SG as stated for
  all `|S| > L`: `h = 2L` and `h > 2L` were open here (Section 5), and anything needing all `|S| > L` stayed
  open; the guard part is now supplied for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new, independently audited).
- **`h >= 2L` was OPEN in this note (Section 5); it is now supplied by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md).** The variance-excess test reduces it exactly to the sub-case
  `{h >= 2L, D(S) <= L/4}`. On that sub-case the old `h >= 2L` variance test of
  [full-read-bl-guard2-506.md](full-read-bl-guard2-506.md) Proposition 3.2 is not re-proved: its Lemma 3.1(1)
  and 3.1(4) are refuted for contiguous windows (the audit's `S = A^18 C^18` instance). The long note closes
  this sub-case with Lemma KEY-L, Lemma SPLIT-L and the `(V)` sum event under `mu4 <= (11/5)L^3`
  (audited PASS with repairs R-1..R-3, V-1..V-2). Hence `Psi_long` has the strong form for all `h > L`
  together with Theorem SG-2L; Theorem SG for `Psi_U` itself is not claimed.
- **Option (c): sample splitting recovers the `(L,2L)` part of `(P-sound)` for the composites from the WEAK guard (Proposition SP, Section 5.2).**
  If a branch outputs at most one candidate `g` from the first half of the reads and the weak guard
  `Psi_W` of [full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md) Theorem GC runs on the independent
  second half, the composite is `(P-sound)` for `L < |S| < 2L` at twice the weak guard's `C_0`. This does not
  discharge `X10'` (its `(P-complete)` decoder half is separate) and does not cover `h = 2L` or `h > 2L`.

No claim here is a general lower bound, a milestone completion, or a statement about `Psi_W`'s strong form.

## 1. Setup, the exact identity, and the structural form of `D`

**Fact 1.1 (read law; kernel-checked).** `noisy5Law S L y = (1/h) sum_{t : Fin h} readChannel (1/20) (S.window L t) y`
(`AssemblyP1.Noisy5BLGuardRandom.noisy5Law_eq_window`, `#print axioms` exactly
`[propext, Classical.choice, Quot.sound]`; review [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)
Section 1).

**Proposition 1.2 (exact variance identity; proved here from Fact 1.1 and the exact conditional moments).**
*For every circular `S`, every `h >= L >= 2` and every letter `a`,*

```
Var(X_a) = 59L/3600 + (112/3600) L p_a + (196/225) Var_t(C_a),
```

*and, summing over `a`,*

```
sum_a Var(X_a) = 29L/300 + (196/225) D(S).
```

*Proof.* Condition on the clean window `W`. Given `W`, `X_a` is a sum of `L` independent indicators with
success probabilities `K(a|W_i) = 1/60 + lambda [W_i = a]`. Hence `E[X_a|W] = L/60 + lambda C_a(W)` and
`Var(X_a|W) = 59L/3600 + (112/3600) C_a(W)` (guard2 Lemma 3.1(1)'s conditional part, which is exact and does not
use the refuted hypergeometric formula). The law of total variance and `E[C_a] = L p_a` give the first display.
Summing: `4*59L/3600 + (112/3600)L + (196/225)D = 348L/3600 + (196/225)D = 29L/300 + (196/225)D`. `[]`

The identity is the "weakest correct replacement" CV' of the audit Section 5; it is re-proved here only to fix
notation. The audit's `Var_t(C_a) <= L^2/4` (Popoviciu) already shows that no `O(L)` bound follows from
`h >= L` alone.

**Proposition 1.3 (structural form of `D`; proved here).** *With
`r_k(a) = (1/h) sum_t ([S_{t+k} = a] - p_a)([S_t = a] - p_a)` for `k` modulo `h`,*

```
D(S) = sum_a [ L p_a(1-p_a) + 2 sum_{k=1}^{L-1} (L-k) r_k(a) ] .
```

*Proof.* `C_a(t) - L p_a = sum_{i=0}^{L-1} ([S_{t+i}=a] - p_a)`. Squaring and averaging over `t`,
`Var_t(C_a) = sum_{i,j} r_{j-i}(a) = L r_0(a) + 2 sum_{k=1}^{L-1}(L-k) r_k(a)`, and `r_0(a) = p_a(1-p_a)`. `[]`

Proposition 1.3 exhibits the `Theta(L^2)` possibility: the coefficients `L-k` are `Theta(L)` over `Theta(L)`
lags, so a long positive autocorrelation at one letter gives `Theta(L^2)`. Section 2 makes it exact.

## 2. Option (a) is impossible: `D` is unbounded on `C_506`

**Theorem OB (proved here).** *Let `L >= 2` and `m >= L`, and let `S = A^m C^{m+1}` be the literal word with an
`A`-run of length `m` and a `C`-run of length `m+1` (`h = 2m+1`). Then:*

1. *`S` is primitive and `S in C_506(L)`;*
2. *`D(S) = 2 Var_t(C_A)` with*
   ```
   Var_t(C_A) = (1/h)[ L^2(m-L+1) + L(L-1)(2L-1)/3 ] - (Lm/h)^2 ,
   ```
   *hence `D(S) -> L^2/2` as `m -> infinity`;*
3. *consequently `sup_{S in C_506} D(S)/L = infinity`, so there is no constant `c` with `D(S) <= cL` on `C_506`.*

*Proof.* (1) Primitivity: a period of a two-run circular word must preserve both runs, so it divides `gcd(m,m+1)=1`
and equals `h`. For the spectrum, let `X` be any circular word with the same multiset of cyclic length-`L`
windows. The window `A^L` occurs `m-L+1` times in `S` (starts deep in the `A`-run), `C^L` occurs `m-L+2` times,
`A^{L-1}C` occurs exactly once (the `A`-run has length `m >= L`), and `C^{L-1}A` exactly once. Also
`#A(X)` is recovered from `sum over windows of #A = L #A(X)`, so `#A(X) = m`. The multiplicity of `A^L` in `X`
is `sum_{A-runs r} max(r-L+1,0)`; this equals `m-L+1` only if exactly one `A`-run has length `>= L` and the
others have length `<= L-1` (two long runs would give at most `m-2(L-1) < m-L+1` because `L >= 2`). The single
occurrence of `A^{L-1}C` forces exactly one `A`-run of length `>= L-1`, and the single occurrence of `C^{L-1}A`
the same for `C`. Finally there is no other run: an extra `A`-run of length `s <= L-2` between two `C`'s would
produce the window `C A^s C`, and an extra `C`-run an `A C^s A`; neither pattern occurs in `S`, because any
window containing `C ... A ... C` must contain the whole `A`-run of length `m` plus two `C`'s, needing length
`> L` when `m >= L`. Hence `X` has one `A`-run and one `C`-run of the same lengths and is a rotation of `S`.
So the own-length `L`-spectrum fibre is the singleton rotation class of `S`.
(2) For `m >= L`, the window `A`-counts are: `L` with multiplicity `m-L+1`, `0` with multiplicity `m-L+2`,
and each `j in {1,...,L-1}` with multiplicity `2` (one `A^j C^{L-j}` and one `C^{L-j} A^j`). Hence
`sum_t C_A = L(m-L+1) + 2 sum_{j=1}^{L-1} j = Lm` and
`sum_t C_A^2 = L^2(m-L+1) + 2 sum_{j=1}^{L-1} j^2 = L^2(m-L+1) + L(L-1)(2L-1)/3`; the display is
`(1/h) sum C_A^2 - (Lm/h)^2`. As `m -> infinity`, `h = 2m+1`, so `(1/h) sum C_A^2 -> L^2/2` and
`(Lm/h)^2 -> L^2/4`; thus `Var_t(C_A) -> L^2/4` and, since `C_C = L - C_A`, `D = 2 Var_t(C_A) -> L^2/2`.
(3) For fixed `L`, `D(S)/L -> L/2` is unbounded as `L` grows along these examples; formally for every `M`
choose `L > 2M` and then `m` large. `[]`

**Corollary OB' (verified finite instance; kernel-checked endpoint cited).** For `S = A^13 C^14`, `L = 18`:
`Var_t(C_A) = 34/3`, `D = 68/3 > 18/4`, and `Var(X_A) = 18787/1800 > 243/50 = (27/100)18`. The last inequality is
the kernel-checked `lemma_CV_false`; the first equalities are recomputed exactly in verifier block [A] and in
[lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md) Section 3. This instance lies in
`L < h < 2L` (`27 < 36`), not in `h >= 2L`; the `h = 2L` witness for the refuted variance bound is
`S = A^18 C^18`, `L = 18`, with `Var_t(C_A) = 163/6` and `Var(X_A) = 130897/5400 > 243/50` (verifier [I];
no `C_506` membership is claimed for this witness).

Theorem OB settles option (a) negatively: the "exact set where the guard is used" is a subset of `C_506`, and
`D` is already unbounded on `C_506`. The remaining options must use the data, not just a bound on `D`.

## 3. The variance dichotomy and the variance-excess test

**Lemma CV_cond (proved here from Proposition 1.2).** *If `D(S) <= L/4`, then for every letter `a`*

```
Var(X_a) <= 955L/3600 <= 27L/100 .
```

*Proof.* `Var_t(C_a) <= D(S) <= L/4`, so by Proposition 1.2
`Var(X_a) <= 171L/3600 + (196/225)(L/4) = (171/3600 + 49/225)L = 955L/3600`, and
`955/3600 <= 972/3600 = 27/100`. `[]`

`955/3600 <= 27/100` is exactly the historical line of [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md)
Section 4, whose hypergeometric input is refuted; here it is derived from the dichotomy instead.

**The statistic.** For reads `Y_1..Y_n` put `Xbar_a = (1/n) sum_i X_{i,a}` and

```
U' = (1/(n-1)) sum_{i=1}^n sum_a (X_{i,a} - Xbar_a)^2 ,
Theta = 29L/300 + 49L/450 .
```

`U' = sum_a (1/(n-1)) sum_i (X_{i,a} - Xbar_a)^2` is the sum of the per-letter unbiased sample variances
(the trace of the empirical covariance of the count vector); it is **not** the sample variance of
`Z_i = sum_a X_{i,a}^2` (counterexample: reads `AA`, `CC` at `L = 2` give `U' = 4` while the sample variance
of `Z = (4,4)` is `0`; verifier [F]). It is computable in
`O(nL)` (letter counts and sums of squares in one pass) and uses neither `h` nor `B`.

**Lemma VE (proved here).** *`E[U'] = sum_a Var(X_a) = 29L/300 + (196/225)D(S)`. Moreover:*

1. *(null, `h = L`) `E[U'] = 29L/300 = Theta - 49L/450`;*
2. *(dichotomy, `D > L/4`) `E[U'] > Theta + 49L/450`;*
3. *(soundness concentration) for every `S` with `D(S) > L/4`, at `n >= 2^200 L^3 u/52500`,*
   `Pr[U' <= Theta] <= 2^{-(u+2)}`;*
4. *(completeness concentration, `h = L`) at `n >= 2^29 L(u + ln L)`,
   `Pr[U' > Theta] <= 2^{-(u+2)}`.*

*Proof.* The expectation is the standard unbiased sample variance identity with `X_{i,a}` iid, using
Proposition 1.2. Item 1: `D = 0` when `h = L` (all windows are rotations of `S`, so `C_a(t) = L p_a`). Item 2:
`29L/300 + (196/225)(L/4) = 29L/300 + 49L/225 = Theta + 49L/450`.

For the concentration write `U' = (n/(n-1))(V - W)` with `V = (1/n) sum_i sum_a X_{i,a}^2` and
`W = sum_a Xbar_a^2`.
*Item 3 (soundness).* Each term of `V` lies in `[0,L^2]`, and changing one read changes `W` by at most
`4L^2/n` (item 4 below). Hoeffding and McDiarmid give the conservative
`Pr[|U' - E U'| >= t] <= 4 exp(-n t^2/(128 L^4))` for `t = 49L/900` (bias `|U'-(V-W)| <= L^2/(n-1)` is
negligible). At `n >= 2^200 L^3 u/52500` the exponent is
`2^200 u L (49/900)^2/(52500*128)`, which is `> (u+2) ln 2` (verifier [C]; using `ln 2 < 7/10` and
`(u+2)/u <= 5/3` for `u >= 3`). At the required deviation `2t` the exponent is `4` times the checked one, so
the failure probability is `4 exp(-4 n t^2/(128 L^4)) = 4 exp(-n t^2/(32 L^4)) <= 4*2^{-4(u+2)} <= 2^{-(u+2)}`
for `u >= 3` (verifier [G]); the line at `t` alone gives only `4*2^{-(u+2)} = 2^-u`. Since
`E U' - Theta > 49L/450 = 2t`, this gives item 3.
*Item 4 (completeness).* At `h = L` every clean window `W` is a rotation of `S`, so `C_a(t) = L p_a` for every
`t` and `D(S) = 0`. Conditional on `W` (a rotation of `S`), the coordinates of the read are independent and
`E[sum_a X_a^2 | W] = sum_a [(sum_i b_i(a))^2 + sum_i b_i(a)(1-b_i(a))]` with
`b_i(a) = 1/60 + lambda [W_i = a]`. Both `sum_i b_i(a) = L/60 + lambda c_a(S)` and `sum_i b_i(a)(1-b_i(a))`
depend only on the letter counts of `S`, hence not on the rotation: `Var(E[sum X^2|W]) = 0`, and for
`Z = sum_a X_a^2`, `Var(Z) = E[Var(Z|W)]`. Conditionally on `W`, `Z = L + 2 sum_{i<j} h_{ij}` with
`h_{ij} = [y_i = y_j]`, a function of `L` independent variables with kernel in `[0,1]`. Counting covariances of
the pair indicators: `Cov(h_P,h_P) <= 1/4`, `Cov(h_P,h_Q) = 0` for disjoint `P,Q`, and `|Cov(h_P,h_Q)| <= 1/4`
for pairs sharing one index, of which there are `6 C(L,3)` ordered pairs. Hence
`Var(sum h) <= C(L,2)/4 + (6/4)C(L,3)` and
`Var(Z) <= 4(C(L,2)/4 + (6/4)C(L,3)) = L(L-1)(L-3/2) <= (3/2)L^3` for `L >= 2` (verifier [G]); therefore
`Var(V) <= (3/2)L^3/n`.

For `W`, write `Xbar_a = m_a + e_a` with `m_a = L/60 + lambda L p_a`; then
`W = sum m_a^2 + 2 sum m_a e_a + sum e_a^2`. Changing one read changes `Xbar_a` by at most `L/n`, so
`|Delta W| <= 2 L^2/n + 4 L^2/n^2 <= 4 L^2/n` for `n >= 2` (the first term from `sum_a Xbar_a = L`, the
second from `sum_a (L/n)^2 = 4L^2/n^2`). The linear term is `2 sum m_a e_a = (2/n) sum_i (T_i - E T_i)` with
`T_i = sum_a m_a X_{i,a} in [0,L^2]` (range `L^2`, not `O(L)`), and
`Var(T_i) = L Var(m_Y) <= L E[m_Y^2] <= L^3` because `m_a <= L` and `sum_a p_a m_a = L/60 + lambda L sum_a p_a^2 <= L`.

Let `t = 49L/900`, so `E U' = Theta - 2t`. Since `U' = (n/(n-1))(V - W)` and
`E U' = (n/(n-1))(E V - E W)`,

```
U' - E U' <= (n/(n-1)) [ (V - E V) - 2 sum m_a e_a + (1/n) sum_a Var(X_a) ]
```

(the dropped `sum e_a^2` is non-negative). At `h = L`, `(1/n) sum Var(X_a) = 29L/(300n)`, and
`29L/(300(n-1)) < t/2` for `n >= 5`. So on `U' > Theta = E U' + 2t` at least one of `V - E V > 3t/4` or
`-2 sum m_a e_a > 3t/4` holds.

- For the first, Bernstein with `Var(V) <= (3/2)L^3/n`, range `L^2` and deviation `s = 3t/4 = 49L/1200` gives
  an exponent at least `n s^2/(4L^3) = 2^29 (2401/5760000)(u + ln L) > 223731 (u + ln L)`.
- For the second, `-2 sum m_a e_a = -(2/n) sum_i (T_i - E T_i)`; Bernstein with `Var(T_i) <= L^3`, range `L^2`
  and deviation `s' = 3t/8 = 49L/2400` gives an exponent at least
  `n s'^2 (3/8)/L^3 = 2^29 (2401/15360000)(u + ln L) > 83900 (u + ln L)`.

Both exceed `(u+4) ln 2` at every `u >= 3` and `L >= 2` (verifier [G]), so item 4 is `<= 2^{-(u+4)}`. `[]`

Lemma VE's one-sided tails are exactly what the test uses: an upper tail at `h = L`, and a lower tail when
`D > L/4`; the threshold `Theta` uses no unknown quantity.

## 4. Theorem SG-2L: the strong guard restored for `L < h < 2L`

**The test `Psi_U'`.** Run `Psi_U` of [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) Section 3
(gate, primitivity, `(V)` at `u+2`, `(S)` for `L <= 17`, and for `L >= 18` `(UM)`, `(BND)`, `(Q)`) and additionally
reject if `U' > Theta`. The extra conjunct is candidate-independent and `O(nL)`.

**Theorem SG-2L (proved here modulo the audited imports `(I1)`, `(I7)`, `(I2)`, `(I-BND)`, `(I-UM)`,
`(I-VTEST)` completeness only, `(I-SMALL)`, `(I-LET1)`, `(I-LET2)`, `(I-TINY)`, `(I-MECH)`, `(I-LN2)` of the
strong note Section 2, with its Lemma CV replaced by Lemma CV_cond).** *There is a deterministic test `Psi_U'`
(using neither `h` nor `B`), worst-case
`O(nL)` word-RAM for `n >= 1` including preprocessing and output, such that for all `L >= 2`, `B >= L`, integers
`u >= 3`, `S in C_506` with `|S| <= B`, and every length-`L` word `g`:*

- *(completeness) if `|S| = L`, `g` a rotation of `S`, and `n >= 2^29 L(u + ln L)`, then
  `Pr[Psi_U' accepts g] >= 1 - 2^-u`;*
- *(strong soundness for `L < |S| < 2L`) if `L < |S| < 2L` and `n >= 2^200 N*(B,L,2^-u)`, then
  `Pr_S[exists length-L g : Psi_U' accepts g] <= 2^-u`. For general `0 < delta <= 1/8`,
  `n >= 2^205 N*(B,L,delta)` suffices for the same conclusion with `delta` in place of `2^-u`.*

*Proof.* Runtime and length-blindness: the strong note's Section 3 plus one letter-count pass for `U'`.
Completeness: the strong note's Section 6, except that its `(UM)` line now cites Lemma CV_cond, which applies because `D = 0 <= L/4` at `h = L`.
The consistent allocation is
`(V) 2^{-(u+2)} + (UM) 2^{-(u+2)} + (BND) 2^{-(u+3)} + (Q) 2^{-(u+3)} + (U') 2^{-(u+4)} = (13/16) 2^-u <= 2^-u`:
`(V)` runs at `u+2` (Section 3 of the strong note), so its failure is `2^{-(u+2)}`, not `2^{-(u+3)}`; `(UM)`'s
per-letter exponent `(u+5) ln 2` gives `2*2^{-(u+5)}` per letter and `2^{-(u+2)}` after the four-letter union,
not `2^{-(u+3)}`; `(BND)` keeps its `16(L-1)`-coordinate union at `2^{-(u+3)}`; `(Q)`'s median step is
`exp(-G_Q/8) <= 2^{-(u+3)}` since `(6u+25)/8 >= (u+3) ln 2`; the variance-excess failure is `2^{-(u+4)}` by
Lemma VE item 4. The `L <= 17` branch is
`(V) 2^{-(u+2)} + (S) 2^{-(u+34)} + (U') 2^{-(u+4)} <= 2^-u`. Alternatively run `(V)` at `u+3` (needs
`2^28 L(u+3+ln L)`, implied by `2^29 L(u+ln L)` since `u+ln L >= 3`) and cite the true `(UM)` exponent
`(19200/41)(u+3) >= (u+6) ln 2`; then `8 exp(-(19200/41)(u+3)) <= 2^{-(u+3)}` and the total is `9/16 2^-u`
(verifier [H]).
Strong soundness for `L < h < 2L`: fix `S in C_506`, `L < h < 2L`, `B >= h`, and `n >= 2^200 N*(B,L,2^-u)`.
If `D(S) > L/4`, Lemma VE item 3 says the new conjunct rejects every `g` with probability `>= 1-2^{-(u+2)}`,
so the result holds. If `D(S) <= L/4`, Lemma CV_cond gives `Var(X_a) <= 27L/100` for every `a`, and the
historical proof of the strong note Section 7 (`L >= 18` case) applies verbatim: Proposition CONC `(BND)`,
`(UM)`, `(Q)` as in its Section 5, Lemma SPLIT (unchanged, deterministic), and the three-case contradiction.
(The `L <= 17` case is the imported `(S)` route and does not use Lemma CV.)
The failure probability is at most `3*2^{-(u+2)} <= 2^-u`, as there.
General `delta`: the strong note's Section 7 conversion using `(I7)` and `N*` monotonicity, with the same
constants `2^200` and `2^205`. `[]`

**What Theorem SG-2L restores, precisely.** On `L < |S| < 2L` and for the modified test `Psi_U'`: the
`(L,2L)` part of Proposition CONC's `(UM)` and `(Q)` probability bounds (under the conditional `D <= L/4`;
when `D > L/4` the `U'` conjunct rejects every candidate and CONC is not used), of the `Psi_U` error bound,
and of the guard half of `X10'`/`F12`/tags 7-8-11. It does not restore Theorem SG as a statement for all `|S| > L`: `h = 2L` and `h > 2L` were open here (Section 5). **Update 2026-12-13:** the `h >= 2L` part is now supplied for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new, independently audited), so with this theorem the strong `(GUARD)` holds for all `h > L` at exactly `eps = 1/20` (contiguous circular uniform-start read model, `B >= |S|` in soundness, Section 2 imports at audited scopes); `X10'`'s decoder/slice half stays open.

**Why the proof is unchanged under `D <= L/4`.** Every use of Lemma CV in the strong note occurs in
Proposition CONC `(UM)` and in the `corr_j` term of `(Q)`, both with the numerical input
`Var(X_a/L) <= 27/(100L)`, plus the completeness `(UM)` line. Lemma CV_cond supplies the same numerical input
under the conditional, and the other constants of that note do not involve Lemma CV. Lemma SPLIT uses only
[full-read-bl-e9word-506.md](full-read-bl-e9word-506.md)'s EMPTY-TINY-E2 and the definitions, and `(BND)` uses
`(I-BND)`.

## 5. What remains open, and what the weak guard can still deliver

### 5.1 `h >= 2L`: exact reduction, remaining sub-case open

The variance-excess test handles `D(S) > L/4` for every `h > L`, by Lemma VE item 3 (the argument does not use
`L < h < 2L`). Hence the only open case for the strong guard is

```
{ h >= 2L,  D(S) <= L/4 } .
```

This set is non-empty: for `S = A^{h-1}C` and large `h`, the window `A`-counts are `L-1` (exactly `L` times)
and `L` (exactly `h-L` times), so `D(S) = 2L(h-L)/h^2 = O(1/h) <= L/4` for `h >= 2L` (verifier [D]; the bound is monotone decreasing in `h` on this range). On this sub-case the historical `h >= 2L` proof
([full-read-bl-guard2-506.md](full-read-bl-guard2-506.md) Proposition 3.2) is not available: its Lemma 3.1(1)
(the hypergeometric `Var(C_a)`) and Lemma 3.1(4) (`Var(X_a) <= 0.27L`) are refuted for contiguous windows, with
`S = A^18 C^18`, `h = 36 = 2L`, `L = 18` giving `Var(C_A) = 163/6` and `Var(X_A) = 130897/5400 > 243/50`
([lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md) Section 6; guard2's own status line).
No repair of that population-separation step is proved here. The strong form for all `h > L`, and so full
Theorem SG, is **OPEN**.

### 5.2 Option (c): the weak guard suffices for a composite on `(L,2L)` by sample splitting

**Proposition SP (proved here from the weak guard).** *Let a branch run on the first half of the reads and
output at most one candidate `g` (possibly `ABSTAIN`), and run the weak guard `Psi_W` of
[full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md) Theorem GC on the independent second half.
Then the composite is `(P-sound)` against every truth with `L < |S| < 2L` at `C_0 = 2^61` (integer exponent;
`2^66` general `delta`): the branch's own soundness at `n/2` would nominally cost `2 C_0^{slice}`, which is
absorbed because every slice constant is at most `3*10^13 < 2^60`, so
`max(2 C_0^{slice}, 2^61) = 2^61` (and `max(2 C_0^{slice}, 2^66) = 2^66`).*

*Proof.* Split `n` reads into two halves of `n/2`. Condition on the first half; the branch's output `g` is then
a fixed length-`L` word. The second half is independent and iid from the same read law, and Theorem GC gives
`Pr[Psi_W accepts g] <= 2^-u` for every fixed `g` at `n/2 >= 2^60 N*(B,L,2^-u)`, i.e. `n >= 2^61 N*`. For general
`delta` Theorem GC runs at `C_0 = 2^65`, so the split costs `2*2^65 = 2^66`. Averaging over the first half gives
the claim. `[]`

So on `L < |S| < 2L` the `(L,2L)` part of the tag 7/8/11 composite `(P-sound)` can be obtained from the
**weak** guard alone (Theorem GC is audited), with a factor `2` in `C_0`. This is a fallback, not the strong
guard: it gives `(P-sound)` for a single emitted candidate, requires the branch to emit at most one candidate,
and does not cover `h = 2L` or `h > 2L`, where the weak guard's `h >= 2L` half is guard2's affected
Proposition 3.2. `X10'` is still not discharged: its `(P-complete)` decoder half on the full `H_10` remains
open (composition3 Section 6.4).

## 6. Status table

| Statement | Before this note | After this note |
|---|---|---|
| (a) structural `O(L)` bound on `C_506` | proposed route | **IMPOSSIBLE** (Theorem OB) |
| Proposition CONC `(UM)`, `(Q)` | OPEN | **restored for `L<|S|<2L` under `D<=L/4`** (Theorem SG-2L); `h=2L` and `h>2L` open |
| `Psi_U` error bound | OPEN | **restored for `L<|S|<2L`** for the modified test `Psi_U'` |
| Theorem SG, `L<h<2L` | OPEN | **PROVED for the modified test `Psi_U'`** after the repairs R-1..R-8 (modulo the listed imports); this is not Theorem SG as stated |
| Theorem SG, `h=2L` and `h>2L` | OPEN | **OPEN**, reduced to `{h>=2L, D<=L/4}` |
| Theorem SG, all `|S|>L` | OPEN | **OPEN** (only the `(L,2L)` part for `Psi_U'` is restored) |
| `X10'` guard half / `F12` / tags 7/8/11 `(P-sound)` | OPEN | the `(L,2L)` part restored for `Psi_U'`; `h=2L` and `h>2L` open; weak-guard fallback Proposition SP |
| `X10'` decoder half | OPEN | OPEN |

None of these rows is an independent audit, and the `h = 2L` / `h > 2L` rows are not a milestone completion.

## 7. Finite verifier

`python3 docs/research/verify_506_full_read_bl_guard_repair.py` (standard library and `fractions.Fraction`
only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision; about 1 s). It
checks:

- **[A]** the kernel-checked instance `S = A^13 C^14`, `L = 18`: the 27 window `A`-counts, their sum `L*13` and
  square-sum, `Var_t(C_A) = 34/3`, `D = 68/3 > 18/4`, the identity `Var(X_A) = 18787/1800`, and
  `(196/225)(34/3) = 6664/675 > 243/50 = (27/100)18`;
- **[B]** the family `S = A^m C^{m+1}` on a grid: the window-count multiplicities (`L` occurs `m-L+1` times,
  `0` occurs `m-L+2` times, each `j` twice), `sum C_A = Lm`, the exact `Var_t(C_A)` formula, `D = 2 Var_t(C_A)`,
  `D >= (1/4)L^2` for `m` large, and the exact gap `L^2/2 - D` decreasing to `0`; the spectrum-reconstruction
  invariants (multiplicity of `A^L` is `m-L+1`, of `A^{L-1}C` and `C^{L-1}A` is `1`, no window `C A^s C` or
  `A C^s A` for `1 <= s <= L-2`, and `#A` from incidence is `m`);
- **[C]** the dichotomy constants: `171/3600 + 49/225 = 955/3600 <= 27/100`, `29L/300 + 49L/225 = Theta + 49L/450`,
  the soundness exponent coefficient at `L = 18` `>= 7/6` (which gives `> (u+2) ln 2` from `ln 2 < 7/10` and
  `(u+2)/u <= 5/3`), its monotonicity in `L`, and `N*(B,L,2^-u) >= B^4 u/(52500 L) >= L^3 u/52500` for `B>L`;
- **[D]** `h = L` implies `D = 0` for every primitive `S in {A,C}^L` at `L = 2..8`; and for `S = A^{h-1}C` the
  window `A`-counts `{L-1 (L times), L (h-L times)}`, `D = 2L(h-L)/h^2 = O(1/h) <= L/4` for the checked grid;
- **[E]** the exact identity of Proposition 1.2 by full enumeration of the 5% channel: all `S` at `L = 2,3`,
  `h = L..2L-1`, and selected `S` at `L = 4`, comparing `Var(X_a)` computed from all `4^L` reads with
  `59L/3600 + (112/3600)L p_a + (196/225)Var_t(C_a)`, and the `D` formula
  `D = (1/h) sum_t sum_a (C_a(t)-L p_a)^2`;
- **[F]** the R-1 counterexample: reads `AA`, `CC` at `L = 2` give `U' = 4` while the sample variance of
  `Z = (4,4)` is `0`;
- **[G]** the R-2/R-3 concentration algebra: the exponent at `2t` vs `(u+2) ln 2` and the prefactor
  `4*2^{-4(u+2)} <= 2^{-(u+2)}` for `u = 3..59`; `Var(Z) <= (3/2)L^3` from the covariance count for
  `L = 2..200`; the bounded difference `2L^2/n + 4L^2/n^2 <= 4L^2/n` for `n >= 2`; the mean shift
  `29L/(300(n-1)) < t/2` at `n >= 2^29 L(u+ln L)`; and the two Bernstein coefficients at `u = 3`;
- **[H]** the R-4 allocation `13/16 <= 1` (and the alternative `9/16 <= 1`), the `L <= 17` branch,
  `(V)` at `u+2`, the `(UM)` exponents `(u+5) ln 2` and `(u+6) ln 2`, the `(Q)` median step, and the
  R-7 constants `2*2^60 = 2^61`, `2*2^65 = 2^66`, `3*10^13 < 2^60`;
- **[I]** the R-6 instances: `A^13 C^14` has `h = 27 < 2L = 36`, and `A^18 C^18` at `L = 18` has
  `h = 2L`, `Var_t(C_A) = 163/6` and `Var(X_A) = 130897/5400 > 243/50`.

Recorded output 2026-12-13:

```
== [A] kernel-checked instance A^13 C^14, L = 18 ==
[ok] [A] h = 27 windows
[ok] [A] sum_t C_A(t) = L*13 = 234
[ok] [A] sum_t C_A(t)^2 = 2334
[ok] [A] Var_t(C_A) = 34/3
[ok] [A] Var(X_A) = 18787/1800
[ok] [A] D = 2 Var_t(C_A) = 68/3
[ok] [A] D = 68/3 > L/4 = 9/2
[ok] [A] (196/225) Var_t(C_A) = 6664/675
[ok] [A] 6664/675 > 243/50 = (27/100)18
== [B] family S = A^m C^(m+1): D -> L^2/2, spectrum invariants ==
[ok] [B] L=2: multiplicities, exact Var formula, D<=L^2/2, spectrum reconstruction invariants (6 scales)
[ok] [B] L=3: multiplicities, exact Var formula, D<=L^2/2, spectrum reconstruction invariants (6 scales)
[ok] [B] L=4: multiplicities, exact Var formula, D<=L^2/2, spectrum reconstruction invariants (6 scales)
[ok] [B] L=5: multiplicities, exact Var formula, D<=L^2/2, spectrum reconstruction invariants (6 scales)
[ok] [B] L=6: multiplicities, exact Var formula, D<=L^2/2, spectrum reconstruction invariants (6 scales)
[ok] [B] L=7: multiplicities, exact Var formula, D<=L^2/2, spectrum reconstruction invariants (6 scales)
[ok] [B] L=8: multiplicities, exact Var formula, D<=L^2/2, spectrum reconstruction invariants (6 scales)
[ok] [B] L=3: L^2/2 - D decreases to < 1/100
[ok] [B] L=5: L^2/2 - D decreases to < 1/100
[ok] [B] L=8: L^2/2 - D decreases to < 1/100
== [C] dichotomy constants ==
[ok] [C] 171/3600 + 49/225 = 955/3600
[ok] [C] 955/3600 <= 27/100
[ok] [C] 29L/300 + 49L/225 = Theta + 49L/450
[ok] [C] Theta - 29L/300 = 49L/450
[ok] [C] soundness exponent coefficient at L=18 is >= 7/6
[ok] [C] soundness exponent coefficient increases in L
[ok] [C] 7/6 >= (5/3)(7/10) converts the exponent using ln2 < 7/10
[ok] [C] (L+1)^4/L >= L^3 (so N* >= L^3 u/52500 for B > L)
== [D] h = L gives D = 0; S = A^(h-1)C has D = O(1/h) ==
[ok] [D] D = 0 for every primitive binary S at L=2
[ok] [D] D = 0 for every primitive binary S at L=3
[ok] [D] D = 0 for every primitive binary S at L=4
[ok] [D] D = 0 for every primitive binary S at L=5
[ok] [D] D = 0 for every primitive binary S at L=6
[ok] [D] D = 0 for every primitive binary S at L=7
[ok] [D] D = 0 for every primitive binary S at L=8
[ok] [D] A^(h-1)C: counts {L-1 (L times), L (h-L times)}, D = 2L(h-L)/h^2 <= L/4 (L=2, h=2L,4L,10L,40L)
[ok] [D] A^(h-1)C: counts {L-1 (L times), L (h-L times)}, D = 2L(h-L)/h^2 <= L/4 (L=3, h=2L,4L,10L,40L)
[ok] [D] A^(h-1)C: counts {L-1 (L times), L (h-L times)}, D = 2L(h-L)/h^2 <= L/4 (L=4, h=2L,4L,10L,40L)
[ok] [D] A^(h-1)C: counts {L-1 (L times), L (h-L times)}, D = 2L(h-L)/h^2 <= L/4 (L=5, h=2L,4L,10L,40L)
[ok] [D] A^(h-1)C: counts {L-1 (L times), L (h-L times)}, D = 2L(h-L)/h^2 <= L/4 (L=6, h=2L,4L,10L,40L)
== [E] exact identity of Proposition 1.2 by channel enumeration ==
[ok] [E] identity and D formula on 74 (S,L) instances
== [F] R-1: U' is the sum of coordinate sample variances, not the variance of Z ==
[ok] [F] reads AA, CC at L=2: U' = 4
[ok] [F] the same reads: empirical variance of Z_i is 0
[ok] [F] the two statistics differ (the unrepaired description is wrong)
== [G] R-2/R-3: Lemma VE concentration with explicit constants ==
[ok] [G] exponent at 2t gives 4*coef*u >= (u+2)ln2 (u=3..59)
[ok] [G] prefactor: 4*2^{-4(u+2)} <= 2^{-(u+2)} (u=3..59)
[ok] [G] Var(Z) <= (3/2)L^3 from the covariance count, L=2..200
[ok] [G] bounded difference of W <= 4L^2/n (n>=2)
[ok] [G] mean shift 29L/(300(n-1)) < t/2 at n >= 2^29 L(u+lnL)
[ok] [G] V Bernstein coefficient >= (u+4)ln2 at u=3 (ln2 < 7/10)
[ok] [G] linear-term Bernstein coefficient >= (u+4)ln2 at u=3
== [H] R-4/R-7: SG-2L allocation and Proposition SP constants ==
[ok] [H] consistent allocation 13/16 * 2^-u <= 2^-u
[ok] [H] alternative allocation 9/16 * 2^-u <= 2^-u
[ok] [H] L<=17 branch: 2^{-(u+2)} + 2^{-(u+4)} <= 2^-u
[ok] [H] (V) at u+2 fits 2^29 L(u+lnL) (u+2 <= 2u, u>=3)
[ok] [H] (UM) exponent >= (u+5)ln2 and >= (u+6)ln2 (u=3..59)
[ok] [H] (Q) median step >= (u+3)ln2 (u=3..59)
[ok] [H] 8 * 2^{-(u+6)} = 2^{-(u+3)}
[ok] [H] 2*2^60 = 2^61
[ok] [H] 2*2^65 = 2^66
[ok] [H] largest slice constant 3*10^13 < 2^60
== [I] R-6: A^13 C^14 is L<h<2L; the h=2L witness is A^18 C^18 ==
[ok] [I] A^13 C^14: h = 27 < 2L = 36 (the unrepaired sentence is false)
[ok] [I] A^18 C^18: h = 36 = 2L
[ok] [I] A^18 C^18: Var_t(C_A) = 163/6
[ok] [I] A^18 C^18: Var(X_A) = 130897/5400
[ok] [I] A^18 C^18: Var(X_A) > 243/50 = (27/100)18 (the h = 2L witness)
OK: all guard-repair checks passed
```

The computations are evidence for the finite instances and exact constants in the listed ranges; the
all-parameter statements are the propositions of Sections 1-5.

## 8. Limitations and failed approaches

- **Audit scope.** This note was independently audited (`full-read-bl-guard-repair-audit-506.md` at
  `e2913399`: PASS with repairs R-1 to R-8, no FAIL); the repairs are applied here (Section 9), and the
  repaired statements are the author's re-derivations, not audited in turn. Its central probabilistic theorem
  inherits every scope condition of the listed imports of the strong note.
- **Option (a) is dead, not merely hard.** Theorem OB is a proof on `C_506`; no extra structural lemma about
  `C_506` can give a uniform `O(L)` window-variance bound.
- **The `h >= 2L` sub-case `{D <= L/4}` is the remaining obstruction.** The old `h >= 2L` proof needs a lower
  bound on `Var(X_a)` at a letter with `p_a >= 1/4`; that lower bound fails for balanced periodic truths (for
  `S = (ACGT)^2`, `h = 8 = 2L`, `L = 4`, `a = A`, one has `Var_t(C_A) = 0` and
  `Var(X_A) - 19L/400 = -28/300 < 0`, the audit's instance), and the variance test has no margin there. A
  different population separation (for example a full-read-law argument sensitive to the positions of the
  letters, not just their counts) would be needed.
- **The candidate union bound for `Psi_W`'s strong form is still unpayable** (`2L` exponent against a fixed
  constant; [full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md) Section 5). The variance
  dichotomy avoids it for `L<h<2L` because the rejecting event is candidate-independent.
- No lower bound, no milestone completion, no claim about other noise rates. Exactly `eps = 1/20`.

## 9. Repair log (independent audit at `e2913399`, items R-1 to R-8)

The audit [full-read-bl-guard-repair-audit-506.md](full-read-bl-guard-repair-audit-506.md) returned PASS with
repairs and no FAIL. Each item is applied at the place named, and each repaired constant is re-checked in
verifier blocks [F]-[I].

| Item | Finding | Repair applied |
|---|---|---|
| R-1 | `U'` was described as the empirical variance of `Z_i = sum_a X_{i,a}^2`, which is false (`AA`, `CC` at `L=2`: `U'=4`, `var(Z)=0`) | Section 3: `U'` is the sum of the per-letter unbiased sample variances ([F]) |
| R-2 | Lemma VE item 3 checked the exponent at `t` while the argument needs `2t` | Section 3: at `2t` the exponent is `4` times larger; `4*2^{-4(u+2)} <= 2^{-(u+2)}` ([G]) |
| R-3 | Lemma VE item 4 used unspecified `C`, `c`, the bounded difference `2L^2/n` and range `O(L)` | Section 3: `Var(Z) <= (3/2)L^3`, `Var(T) <= L^3`, `4L^2/n`, mean shift `29L/(300(n-1)) < t/2`, explicit Bernstein coefficients ([G]) |
| R-4 | the completeness allocation `5*2^{-(u+3)}` did not match the tests (`(V)` at `u+2`; `(UM)` union `2^{-(u+2)}`) | Section 4: `13/16 2^-u`, with the `L<=17` branch and the alternative `9/16 2^-u` ([H]) |
| R-5 | `(I-VAR)` is refuted and `(I-VTEST)`'s soundness clause is not usable | Section 4: the theorem lists the imports actually used and drops both |
| R-6 | `A^13 C^14` has `h = 27 < 2L = 36`, so it is not an `h >= 2L` instance | Section 2: corrected; the `h = 2L` witness is `A^18 C^18` ([I]) |
| R-7 | downstream restorations read as full restorations; the SP constants were not booked | Sections 0, 4, 5.2: every restoration is `(L,2L)`-only; `max(2 C_0^{slice}, 2^61) = 2^61`, `2*2^65 = 2^66` ([H]) |
| R-8 | the "PROVED" table row was unqualified | Section 6: the row is `Psi_U'`, after these repairs, and `h = 2L`/`h > 2L` are separate OPEN rows |

Every repaired constant was re-checked: the item-3 exponent at `2t`, the item-4 Bernstein coefficients, the
completeness allocation and the SP constants all close with a large margin ([G], [H]); no statement had to be
downgraded to open for a failed constant. The only downgrades are the pre-existing scope limits `h = 2L` and
`h > 2L`.

## Ledger

- **Question.** Repair the random half of the strong whole-read length guard after Lemma CV was refuted
  (exactly `eps = 1/20`, scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)), by (a) a
  structural bound on `Var_t(C_a)` on `C_506`, (b) a statistic whose concentration does not need `Var(X_a) = O(L)`,
  or (c) the weak guard where the composite needs only it; otherwise give an exact obstruction, and state which
  now-open statements each result restores.
- **Result.** (a) is **impossible**: `D(S) = sum_a Var_t(C_a)` is unbounded on `C_506`, with `S = A^m C^{m+1}`
  giving `D -> L^2/2` (Theorem OB), so no uniform `O(L)` bound exists. (b) gives a **dichotomy repair**: if
  `D <= L/4` then `Var(X_a) <= 955L/3600 <= 27L/100` (Lemma CV_cond), and if `D > L/4` the candidate-independent
  empirical-variance excess `U' > Theta` rejects every candidate at the `N*` scale (Lemma VE). Adding that
  conjunct to `Psi_U` restores, on `L < |S| < 2L` and for the modified test `Psi_U'`, the strong guard at
  `(2^29, 2^200)` / `2^205` (Theorem SG-2L), hence the `(L,2L)` part of Proposition CONC `(UM)`/`(Q)`, of the
  `Psi_U` error bound and of the `X10'`/`F12`/tag guard half. `h = 2L` and `h > 2L` are reduced to `{D <= L/4}`
  and remain **OPEN** (guard2's variance inputs are refuted). The audit's repairs R-1 to R-8 are applied here
  (Section 9); the repaired constants still close.
  (c) is a valid fallback: sample splitting with the audited weak guard gives the `(L,2L)` part of `(P-sound)`
  for a single emitted candidate at `C_0 = 2^61` / `2^66` (Proposition SP), without discharging `X10'`.
- **Epistemic class.** Proofs here from the exact contiguous-window identity and the strong note's audited
  imports, plus exact finite arithmetic; the kernel-checked refutation is cited, not redone. Independently
  audited at `e2913399` (PASS with repairs R-1 to R-8, no FAIL); the repairs are applied here, so the repaired
  statements are re-derivations, not audited in turn.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; the read model of Fact 1.1; the strong note's audited
  imports at their stated scopes (Section 2 of that note), with Lemma CV removed; `N*` as in composition3;
  `B >= |S|` in soundness clauses.
- **Evidence.** Sections 1-5 and 9; verifier [A]-[I]; the independent audit
  [full-read-bl-guard-repair-audit-506.md](full-read-bl-guard-repair-audit-506.md); the kernel-checked
  `lemma_CV_false` and [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md); the weak guard
  [full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md) Theorem GC (audited).
- **Failed approaches.** Uniform `O(L)` bound on `C_506` (refuted by Theorem OB); the hypergeometric
  `Var(C_a)` (uniform `L`-subset, not contiguous windows); the `h >= 2L` variance lower bound at a letter with
  `p_a >= 1/4` (false for the balanced periodic `S = (ACGT)^2` at `L = 4`); the raw `4^L` candidate union
  (`2L` exponent).
- **Recommended next packet.** Close `{h >= 2L, D <= L/4}`: find a population separation for contiguous windows
  that does not need `Var_t(C_a) = Omega(L)` (e.g. a full-read-law test sensitive to the position of the rare
  letter, or a median-of-means statistic over window classes), then re-audit guard2 Proposition 3.2 under the
  contiguous model.
- **Branch and commit.** Branch `research/506-s50-guardfixfix-20261213`, based on
  `origin/research/506-s50-guardfixaudit-20261213` at `e2913399` (which descends from `origin/optimal-noisy`).
  This note and its verifier are committed on that branch. Not merged; no GitHub post.

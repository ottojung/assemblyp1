# Repairing the random half of the strong whole-read length guard: the `L < h < 2L` regime is restored by a variance dichotomy, option (a) is impossible on `C_506`, and `h >= 2L` remains open (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note, not independently audited** (this packet). It repairs the part of
[full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) that used Lemma CV, after the
kernel-checked refutation `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` and its independent review
[lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md). It proves no new lower bound, does not
complete milestone 2, and considers no noise rate other than exactly `eps = 1/20`.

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
  union. Hence the strong `(GUARD)` statement of Theorem SG holds for the regime `L < |S| < 2L` at
  `(C_G, C_0) = (2^29, 2^200)` (integer `u`) and `C_0 = 2^205` (general `0 < delta <= 1/8`), with the same
  constants as the historical note. This restores, in that regime, Proposition CONC's `(UM)` and `(Q)`
  probability bounds, the `Psi_U` error bound, and the `|S| in (L,2L)` part of the guard half of `X10'`
  (`(I-SG)` of [x10-decoder-506.md](x10-decoder-506.md) and [x10-np1-506.md](x10-np1-506.md)), of the `H_R1`
  `F12` composite, and of the tag 7/8/11 composite `(P-sound)`.
- **`h >= 2L` remains OPEN (Section 5).** The variance-excess test reduces it exactly to the sub-case
  `{h >= 2L, D(S) <= L/4}`. On that sub-case the old `h >= 2L` variance test of
  [full-read-bl-guard2-506.md](full-read-bl-guard2-506.md) Proposition 3.2 is not re-proved: its Lemma 3.1(1)
  and 3.1(4) are refuted for contiguous windows (the audit's `S = A^18 C^18` instance). The strong form for
  all `h > L`, and therefore full Theorem SG, is not claimed.
- **Option (c): sample splitting recovers `(P-sound)` for the composites from the WEAK guard (Proposition SP, Section 5.2).**
  If a branch outputs at most one candidate `g` from the first half of the reads and the weak guard
  `Psi_W` of [full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md) Theorem GC runs on the independent
  second half, the composite is `(P-sound)` for `L < |S| < 2L` at twice the weak guard's `C_0`. This does not
  discharge `X10'` (its `(P-complete)` decoder half is separate) and does not cover `h >= 2L`.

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
[lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md) Section 3. This instance also lies in
the regime `h >= 2L`.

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

`U'` is the unbiased empirical variance of the scalar sequence `Z_i = sum_a X_{i,a}^2`; it is computable in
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
`2L^2/n`. Hoeffding and McDiarmid give
`Pr[|U' - E U'| >= t] <= 4 exp(-n t^2/(128 L^4))` for `t = 49L/900` (bias `|U'-(V-W)| <= L^2/(n-1)` is
negligible). At `n >= 2^200 L^3 u/52500` the exponent is
`2^200 u L (49/900)^2/(52500*128)`, which is `> (u+2) ln 2` (verifier [C]; using `ln 2 < 7/10` and
`(u+2)/u <= 5/3` for `u >= 3`). Since `E U' - Theta > 49L/450 = 2t`, this gives item 3.
*Item 4 (completeness).* At `h = L` the crude range bound is not needed. Conditional on the clean window `W`
(a rotation of `S`), the coordinates of the read are independent and
`E[sum_a X_a^2 | W] = sum_a [(sum_i b_i(a))^2 + sum_i b_i(a)(1-b_i(a))]` with
`b_i(a) = 1/60 + lambda [W_i = a]`. Since `sum_i b_i(a) = L/60 + lambda c_a(S)` does not depend on the rotation,
`Var(E[sum X^2|W]) = 0`, and conditionally on `W`, `sum_a X_a^2 = sum_{i,j} [y_i = y_j]` is a (diagonal-included)
U-statistic with kernel in `[0,1]` of `L` independent variables, whose variance is at most `C L^3` for an
absolute `C`. Hence `Var(sum_a X_{i,a}^2) <= C L^3`, so `Var(V) <= C L^3/n`. For `W`, write
`Xbar_a = m_a + e_a` with `m_a = L/60 + lambda L p_a`; then `W = sum m_a^2 + 2 sum m_a e_a + sum e_a^2`, and the
last term is non-negative, so for the upper tail only the linear term `2 sum m_a e_a` matters; it is an average
of iid `sum_a m_a X_{i,a}` with mean zero, range `O(L)` and variance `O(L^3)`. Bernstein (each `X`-term in
`[0,L^2]` for `V`, and the linear term above) gives, at `n >= 2^29 L (u + ln L)` and `t = 49L/900`,
`Pr[U' > E U' + t] <= 4 exp(-c (u + ln L))` for an absolute `c > 0` (the exponent is
`Theta(n t^2 / L^3) = Theta(2^29 (u+ln L))`, independent of `L`). This is `<= 2^{-(u+4)}`. `[]`

Lemma VE's one-sided tails are exactly what the test uses: an upper tail at `h = L`, and a lower tail when
`D > L/4`; the threshold `Theta` uses no unknown quantity.

## 4. Theorem SG-2L: the strong guard restored for `L < h < 2L`

**The test `Psi_U'`.** Run `Psi_U` of [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) Section 3
(gate, primitivity, `(V)` at `u+2`, `(S)` for `L <= 17`, and for `L >= 18` `(UM)`, `(BND)`, `(Q)`) and additionally
reject if `U' > Theta`. The extra conjunct is candidate-independent and `O(nL)`.

**Theorem SG-2L (proved here modulo the audited imports of the strong note Section 2, with its Lemma CV
replaced by Lemma CV_cond).** *There is a deterministic test `Psi_U'` (using neither `h` nor `B`), worst-case
`O(nL)` word-RAM for `n >= 1` including preprocessing and output, such that for all `L >= 2`, `B >= L`, integers
`u >= 3`, `S in C_506` with `|S| <= B`, and every length-`L` word `g`:*

- *(completeness) if `|S| = L`, `g` a rotation of `S`, and `n >= 2^29 L(u + ln L)`, then
  `Pr[Psi_U' accepts g] >= 1 - 2^-u`;*
- *(strong soundness for `L < |S| < 2L`) if `L < |S| < 2L` and `n >= 2^200 N*(B,L,2^-u)`, then
  `Pr_S[exists length-L g : Psi_U' accepts g] <= 2^-u`. For general `0 < delta <= 1/8`,
  `n >= 2^205 N*(B,L,delta)` suffices for the same conclusion with `delta` in place of `2^-u`.*

*Proof.* Runtime and length-blindness: the strong note's Section 3 plus one letter-count pass for `U'`.
Completeness: the strong note's Section 6, except that its `(UM)` line now cites Lemma CV_cond, which applies because `D = 0 <= L/4` at `h = L`.
Allocate `2^{-(u+3)}` to each of the five conjuncts (the four old ones and the variance-excess): the sum is
`5*2^{-(u+3)} <= 2^-u`. Each old component has the slack for one extra exponent unit: `(V)` at `u+3` needs
`2^28 L(u+3+ln L)`, implied by `2^29 L(u+ln L)` since `u+ln L >= 3`; `(S)` is at `u+34`; `(UM)` has per-letter
exponent `>= (u+5) ln 2` (Section 5 of the strong note with `27/100`), so its four-letter union is
`<= 2^{-(u+3)}`; `(BND)` keeps its `16(L-1)`-coordinate union; `(Q)`'s median step is
`exp(-G_Q/8) <= 2^{-(u+3)}` since `(6u+25)/8 >= (u+3) ln 2`. The variance-excess failure is `2^{-(u+4)}` by
Lemma VE item 4.
Strong soundness for `L < h < 2L`: fix `S in C_506`, `L < h < 2L`, `B >= h`, and `n >= 2^200 N*(B,L,2^-u)`.
If `D(S) > L/4`, Lemma VE item 3 says the new conjunct rejects every `g` with probability `>= 1-2^{-(u+2)}`,
so the result holds. If `D(S) <= L/4`, Lemma CV_cond gives `Var(X_a) <= 27L/100` for every `a`, and the
historical proof of the strong note Section 7 (`L >= 18` case) applies verbatim: Proposition CONC `(BND)`,
`(UM)`, `(Q)` as in its Section 5, Lemma SPLIT (unchanged, deterministic), and the three-case contradiction.
(The `L <= 17` case is the imported `(S)` route and does not use Lemma CV.)
The failure probability is at most `3*2^{-(u+2)} <= 2^-u`, as there.
General `delta`: the strong note's Section 7 conversion using `(I7)` and `N*` monotonicity, with the same
constants `2^200` and `2^205`. `[]`

**What Theorem SG-2L restores, precisely.** In the regime `L < |S| < 2L`:
Proposition CONC's `(UM)` and `(Q)` probability bounds (under the conditional `D <= L/4`), the `Psi_U` error
bound, the strong form of Theorem SG, and the guard half of `X10'`/`F12`/tags 7-8-11. It does not restore the
`h >= 2L` branch (Section 5).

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
and `L` (exactly `h-L` times), so `D(S) = 2L(h-L)/h^2 = O(1/h) <= L/4` for `h >= 4L` (verifier [D]). On this sub-case the historical `h >= 2L` proof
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
`2^66` general `delta`), with the branch's own constants unchanged otherwise.*

*Proof.* Split `n` reads into two halves of `n/2`. Condition on the first half; the branch's output `g` is then
a fixed length-`L` word. The second half is independent and iid from the same read law, and Theorem GC gives
`Pr[Psi_W accepts g] <= 2^-u` for every fixed `g` at `n/2 >= 2^60 N*(B,L,2^-u)`, i.e. `n >= 2^61 N*`. Averaging
over the first half gives the claim; `delta` converts as in Theorem GC. `[]`

So on `L < |S| < 2L` the tag 7/8/11 composite `(P-sound)` can be obtained from the **weak** guard alone
(Theorem GC is audited), with a factor `2` in `C_0`. This is a fallback, not the strong guard: it gives
`(P-sound)` for a single emitted candidate, requires the branch to emit at most one candidate, and does not
cover `h >= 2L`, where the weak guard's `h >= 2L` half is guard2's affected Proposition 3.2. `X10'` is still
not discharged: its `(P-complete)` decoder half on the full `H_10` remains open (composition3 Section 6.4).

## 6. Status table

| Statement | Before this note | After this note |
|---|---|---|
| (a) structural `O(L)` bound on `C_506` | proposed route | **IMPOSSIBLE** (Theorem OB) |
| Proposition CONC `(UM)`, `(Q)` | OPEN | **restored for `L<h<2L`** (Theorem SG-2L, conditional on `D<=L/4`) |
| `Psi_U` error bound | OPEN | **restored for `L<h<2L`** with the extra conjunct |
| Theorem SG, `L<h<2L` | OPEN | **PROVED here** (modulo the strong note's audited imports) |
| Theorem SG, `h>=2L` | OPEN | **OPEN**, reduced to `{h>=2L, D<=L/4}` |
| `X10'` guard half / `F12` / tags 7/8/11 `(P-sound)` | OPEN | restored on `L<|S|<2L`; `h>=2L` open; weak-guard fallback Proposition SP |
| `X10'` decoder half | OPEN | OPEN |

None of these rows is an independent audit, and the `h >= 2L` row is not a milestone completion.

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
  `D = (1/h) sum_t sum_a (C_a(t)-L p_a)^2`.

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
[ok] [D] A^(h-1)C: counts {L-1 (L times), L (h-L times)}, D = 2L(h-L)/h^2 <= L/4 (L=2, h=4L,10L,40L)
[ok] [D] A^(h-1)C: counts {L-1 (L times), L (h-L times)}, D = 2L(h-L)/h^2 <= L/4 (L=3, h=4L,10L,40L)
[ok] [D] A^(h-1)C: counts {L-1 (L times), L (h-L times)}, D = 2L(h-L)/h^2 <= L/4 (L=4, h=4L,10L,40L)
[ok] [D] A^(h-1)C: counts {L-1 (L times), L (h-L times)}, D = 2L(h-L)/h^2 <= L/4 (L=5, h=4L,10L,40L)
[ok] [D] A^(h-1)C: counts {L-1 (L times), L (h-L times)}, D = 2L(h-L)/h^2 <= L/4 (L=6, h=4L,10L,40L)
== [E] exact identity of Proposition 1.2 by channel enumeration ==
[ok] [E] identity and D formula on 74 (S,L) instances
OK: all guard-repair checks passed
```

The computations are evidence for the finite instances and exact constants in the listed ranges; the
all-parameter statements are the propositions of Sections 1-5.

## 8. Limitations and failed approaches

- **Not audited.** This note is a research note of this packet; its proofs have not been independently audited.
  Its central probabilistic theorem inherits every scope condition of the strong note's audited imports.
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
  conjunct to `Psi_U` restores the strong guard for `L < h < 2L` at `(2^29, 2^200)` / `2^205` (Theorem SG-2L),
  hence Proposition CONC `(UM)`/`(Q)`, the `Psi_U` error bound and the `(L,2L)` part of the `X10'`/`F12`/tag
  guard half. `h >= 2L` is reduced to `{D <= L/4}` and remains **OPEN** (guard2's variance inputs are refuted).
  (c) is a valid fallback: sample splitting with the audited weak guard gives `(P-sound)` for a single emitted
  candidate on `L < |S| < 2L` at `C_0 = 2^61` (Proposition SP), without discharging `X10'`.
- **Epistemic class.** Proofs here from the exact contiguous-window identity and the strong note's audited
  imports, plus exact finite arithmetic; the kernel-checked refutation is cited, not redone. Not independently
  audited.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; the read model of Fact 1.1; the strong note's audited
  imports at their stated scopes (Section 2 of that note), with Lemma CV removed; `N*` as in composition3;
  `B >= |S|` in soundness clauses.
- **Evidence.** Sections 1-5; verifier [A]-[E]; the kernel-checked `lemma_CV_false` and
  [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md); the weak guard
  [full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md) Theorem GC (audited).
- **Failed approaches.** Uniform `O(L)` bound on `C_506` (refuted by Theorem OB); the hypergeometric
  `Var(C_a)` (uniform `L`-subset, not contiguous windows); the `h >= 2L` variance lower bound at a letter with
  `p_a >= 1/4` (false for the balanced periodic `S = (ACGT)^2` at `L = 4`); the raw `4^L` candidate union
  (`2L` exponent).
- **Recommended next packet.** Close `{h >= 2L, D <= L/4}`: find a population separation for contiguous windows
  that does not need `Var_t(C_a) = Omega(L)` (e.g. a full-read-law test sensitive to the position of the rare
  letter, or a median-of-means statistic over window classes), then re-audit guard2 Proposition 3.2 under the
  contiguous model.
- **Branch and commit.** Branch `research/506-s50-guardfix-20261213`, based on `origin/optimal-noisy`
  (fetched). This note and its verifier are committed on that branch. Not merged; no GitHub post.

# Deciding the missing inequality MI in the remaining case (`Delta = 0`, order-1 equal, order-9 differing): `d = 2, 3` impossible, MI proved for large `gcd(L,h)` and for small-count patterns, the residual class stated exactly and left OPEN (#506 milestone 2)

Status: **research note. Partial decision: new proved structural exclusions and a proved MI theorem outside an explicit residual class; MI in the residual class remains OPEN, and no statement below is called proved beyond its stated range.** Session 49, 2026-12-12, branch `research/506-s49-mi-20261212`, based on `origin/optimal-noisy` at `69d374ad`. Exactly `epsilon = 1/20` symmetric substitution; no other noise rate is considered. No Lean, no manuscript or slide change, no merge, no GitHub post. It does **not** complete milestone 2, does not discharge `X10'`, and claims no general lower bound and no impossibility for general `O(nL)` tests.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Sources read and used, at their audited statements unless flagged:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P, Definition V, `C_506`, `N*`, `X5` items 1-4, `X10'`);
[full-read-length-guard-506.md](full-read-length-guard-506.md) (`(GUARD)`, Theorem 2 polynomial `N*` upper bounds);
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) (tag 11);
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) (tag 7);
`docs/research/full-read-bl-guard3-506.md` on `origin/research/506-s49-g3fix-20261212` at `46989143` (Theorem G1c, the exact definition of MI in its Section 3.2, the small-count lemma of its Section 3.4 with constant `16`, Proposition 3.3 for `L <= 17`);
`docs/research/full-read-bl-guard3-audit-506.md` on `origin/research/506-s49-g3audit-20261212` and `docs/research/full-read-bl-guard3-reaudit-506.md` on `origin/research/506-s49-g3reaudit-20261212` (the factor-`L` finding, MI stated exactly);
`docs/research/full-read-bl-guard4-506.md` on `origin/research/506-s49-guard4-20261212` at `ff0e24e2` (`Psi_2`, lag statistics `Delta_{s,a,b}`, letter component, `E*`, the `E17` defect family);
`docs/research/full-read-bl-guard4-audit-506.md` on `origin/research/506-s49-g4audit-20261212` at `456ceb67` (Theorem S conditional on MI off `E_9`; `E*` empty and the letter component unconditional for `L <= 11856`, its Section 2.4; the remaining off-`E_9` case is order-9-only difference with all lag gaps zero);
`docs/research/full-read-bl-guard2-506.md` on `origin/research/506-s49-guard2-20261212` at `2b72b616` with its repair (Theorem A pairwise separation; Proposition 3.2 for `h >= 2L`);
[shared-verify-composition-506.md](shared-verify-composition-506.md) (tags 0-11);
[x9-word-soundness-506.md](x9-word-soundness-506.md) (`U_aud'''`, `C = 2^4149`).

Companion finite verifier:
[`verify_506_full_read_bl_mi.py`](verify_506_full_read_bl_mi.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 8.

Labels: **proved** (argument here), **imported** (proved in a named note at its stated scope), **verified finite** (exact bounded computation, evidence only unless it is the whole content of a realisable witness), **open**, **heuristic** (labelled counting/scaling argument, not a proof), **conjecture** (labelled, unproved).

## 0. Result

Throughout `eps = 1/20`, `lambda = 14/15`, `M = K^{-1}` (`59/56` diagonal, `-1/56` off), `alpha = 59/56`, `L >= 18`, `u >= 3` an integer exponent (`delta = 2^-u` in Definition P; the general-delta form is recovered by the imported Corollary 3.4c conversion, Section 1.3), `C_0 = 2^40`, `Lambda_9 = 10^4`, `Lambda_1 = 256`. `Psi_9` and MI are the guard3-fixed definitions (Section 1.2). The **remaining case** for `Psi_2` is

```
R = { (S,g) : S in C_506(L), L < h < 2L, |g| = L, not E_9(S,g),
              Delta_{s,a,b}(S,g) = 0 for all s=1..8 and all letters a,b },
```

where `Delta` is the read-boundary lag gap of guard4 (Section 1.2). Summing `Delta = 0` over `b` gives order-1 equality, so in `R` the UM gap is zero and only order-9 coordinates differ: this is the packet's remaining case. Write `d = gcd(L,h)`, `L = d L_1`, `h = d h_1`, `g_0 = h - L`.

- **Divisibility (proved here, Section 2).** In `R`, every lag-`s` pair count of `g` (`s <= 8`) is divisible by `L_1` and every lag-`(g_0+s)` pair count of `S` is divisible by `h_1`; hence every lag frequency of `g` at lags `1..8` lies in `(1/d)Z` and every letter frequency lies in `(1/d)Z`. In particular `d >= 2`.
- **`d = 2` and `d = 3` are impossible in `R` (proved here, Section 3).** The divisibility forces `g` to have period `2` (for `d = 2`) or period `3` (for `d = 3`, both the `(1,1,1)` ternary and the `(2,1)` binary letter-frequency cases); the corresponding lag of `S` is then diagonal, so `S` is invariant under a nontrivial shift and is not primitive, contradicting `S in C_506`. Hence **every pair in `R` has `d >= 4`**.
- **MI proved for large `d` (proved here, Section 4).** Let `Bmax(L) = ceil(log2(2L))`. If
  ```
  d^2 > 4 * Lambda_9 * 52500 * (L+1) * (3 + Bmax(L)) / (3 * C_0),        (LARGE)
  ```
  then **every** differing `w in supp_9(g)` satisfies MI-9(`w`) at every `n >= C_0 N*(B,L,2^-u)`, for every `B >= h` and every `u >= 3`. The constant `4` (replacing guard3's `16`) comes from using `n >= C_0 h^4 u/(52500 L)` at `B >= h` in `X5(2)` (verifier [A] checks the ratio identity exactly). Condition (LARGE) is `d` of order `sqrt(L log L)`; e.g. at `L = 11857` it already holds for `d >= 12` (exact arithmetic in verifier [B]/Section 4).
- **MI proved for small-count patterns, sharpened (proved here, Section 5).** If a differing `w` has `c = c_9(w;g) <= 1000` and `4 * Lambda_9 * 52500 * (c+1)(u + B_w) < C_0 * u * d^2`, then MI-9(`w`) holds (threshold and exponent; the exponent part holds for all `c <= 1000`, `d >= 1`). In `R` (`d >= 4`), for `c = 1`, `u = 3` the threshold condition is `B_w <= 12562`, i.e. `L <= 2^12561` (exact, verifier [C]) — a finite but enormous range, **not** all `L` at fixed `d, u`.
- **Residual class: OPEN (Section 6).** MI in `R` is proved *outside* the explicit residual class
  ```
  R_bad = { (S,g) in R : (LARGE) fails, and every differing w in supp_9(g)
                         fails the MI-9 threshold or exponent condition }.
  ```
  Inside `R_bad` MI is **open**; `R_bad` may be empty or not — no member is constructed here and no proof of emptiness is claimed. The class `R` itself is nonempty: verifier [I] (Section 8) checks an explicit primitive pair at `(L,h) = (40,44)`, `d = 4`, with `Delta = 0` and `S in C_506` (all cyclic `39`-mers distinct), where MI-9 holds for every differing pattern by a wide margin — so that pair is in `R \ R_bad`, not a counterexample. A labelled counting heuristic (Section 6.2) suggests certified-scale MI failures in `R` are plentiful for large parameters; this is **heuristic/conjecture**, not a certified family. For `L <= 11856` the imported letter route of the guard4 audit already settles `Psi_2` weak soundness without MI, so the residual matters for `Psi_2` only at `L >= 11857` with letter gap `< 1/(250 sqrt L)` (Section 6.1).
- **Certified-scale failure outside `R` (proved + verified finite, Section 7).** Guard3's run family `g = A^m C^m`, `S = A^{m+1} C^{m+1}` (`d = 2`) has `Delta_1(A,A) != 0`, so it is **not** in `R`; at the parametric scale `m = 2^3200` its boundary patterns (`c_g = c_S = 1`, reduced numerator `-1`) violate the MI-9 threshold at the `X5(2)`-certified scale `n_0` (exact big-integer check, verifier [F]). This shows the `d >= 4` exclusion is essential and that no proof of MI from `X5(2)` alone can work uniformly in `L` without the `Delta = 0` structure. It does **not** refute `(GUARD)`: the family is outside `R` (the lag component of `Psi_2` detects it), and `X5(5)` is open, so failure at `n_0 <= C_0 N*` does not imply failure at the true scale `n >= C_0 N*`.
- **`(GUARD)` for `L < h < 2L`: OPEN (Section 6.3).** Composition is unchanged: tags 7, 8, 11 are not upgraded, `U_aud'''` and `C = 2^4149` are unchanged (verifier [H]).

## 1. Setting and imported inputs

### 1.1 Read law, `C_506`, `N*`, certified scale

As in guard3/guard4 (imported): `S in C_506(L)` primitive circular, own-length `L`-spectrum fibre singleton, `h = |S| >= L`; reads are uniform-start oriented length-`L` windows through `K^{tensor L}`, `eps = 1/20`; `N*(B,L,delta)` minimax with comparator knowing `B` not `h`. Audited `X5(2)`: `N*(B,L,2^-u) >= c_B B^4 u / L` for `B > L`, `c_B = 1/52500`, `u >= 3`. For `B >= h > L` this gives the **certified scale**

```
n0(L,h,u) = C_0 * h^4 * u / (52500 * L)   <=   C_0 * N*(B,L,2^-u),   C_0 = 2^40,
```

minimal at `B = h`. Both parts of MI-9(`w`) are monotone in `n` (the threshold `tau_w` decreases as `n` grows; the Bernstein exponent grows linearly in `n`), so MI-9(`w`) at `n_0` implies MI-9(`w`) at every `n >= n_0`, in particular at every `n >= C_0 N*`. Conversely, failure of the threshold part at `n_0` shows only that the `X5(2)` lower bound does not prove MI for that pair; since `N* <= C B^4 t/L` (`X5(5)`) is open, it does not show MI fails at the true scale. Every use of "certified scale" below means `n_0`.

### 1.2 `Psi_9`, `E_9`, MI, `Psi_2`, `Delta`, `R`

`Psi_9` (imported, guard3 Definition 2.0): UM test with `tau_1^2 = Lambda_1 u/(nL)` and LIN9 test with `tau_w^2 = Lambda_9 (F_w + 1/L)(u + B_w)/n` on `supp_9(g)`, `B_w = ceil(log2(2/F_w))`, `F_w = c_9(w;g)/L`. `E_9(S,g)` iff `L < h < 2L`, all order-1 frequencies agree, and all order-9 frequencies agree.

**MI (imported, guard3-fixed Section 3.2, restated exactly).** For `gap_a = lambda|p_a(S)-p_a(g)|`, `sigma_a^2 = Var_S(X_a/L)`, `gap_w = |f_w - F_w|` with `f_w = c_9(w;S)/h`:

```
MI-UM(a):  tau_1 <= gap_a/2 and n(gap_a/2)^2 / (2 sigma_a^2 + (2/3)(gap_a/2)) >= (u+1) ln 2,
MI-9(w):   tau_w <= gap_w/2 and n(gap_w/2)^2 / (400(f_w+1/L) + (2/3)(17/10)(gap_w/2)) >= (u+1) ln 2.
```

`Psi_2` (imported, guard4 Definition 2.0) runs `Psi_9` at exponent `u+2`, plus a letter component and a lag component. For lag `t` and letters `a,b`, `R_X(t;a,b) = #{i : X_i=a, X_{i+t}=b}/|X|` (cyclic). The lag statistic `xi_{s,a,b} = M(a,Y_0)M(b,Y_{L-s})` (`s = 1..8`) has `E_S[xi] = R_S(g_0+s;b,a)` and candidate value `R_g(s;b,a)` (guard4 Section 4.2, imported); write `Delta_{s,a,b}(S,g) = R_S(g_0+s;b,a) - R_g(s;b,a)`. `Psi_2` at exponent `u` with `n >= 5*2^40 N*(B,L,2^-u)` runs `Psi_9` at `u+2` with an effective allowance `>= 2^40 N*(B,L,2^{-(u+2)})` by the imported shift `N*(2^{-(u+2)}) <= 5 N*(2^-u)`; hence MI results at exponent `u' >= 3` with `C_0 = 2^40` apply to `Psi_2` with `u' = u+2`. The guard4 audit (imported) proved: on `E_9 \ E*` the lag/letter routes reject unconditionally; for `18 <= L <= 11856` the letter component alone rejects every pair unconditionally (its Lemma 4.1 gives `W_block >= 1/h`, whence `lambda^2 W_block >= 98/(225L) >= 1/(250 sqrt L)` exactly for `L <= 11856`); for `L >= 11857` the off-`E_9` case with `Delta = 0` and small letter gap is the remaining case. That remaining case is `R` above intersected with `lambda^2 W_block(S) < 1/(250 sqrt L)` (order-1 equality makes `gap_full = lambda^2 W_block`).

### 1.3 General delta

Definition P uses integer `u >= 3` (`delta = 2^-u`). For `0 < delta <= 1/8` the packet form follows by the imported guard3 Corollary 3.4c conversion (`u = ceil(log2(1/delta)) + 2`, shift factor `25`, absorbed at `C = 10^15`); all statements below at exponent `u >= 3` therefore hold uniformly in `B >= L` and `0 < delta <= 1/8` at the converted constants, exactly as in guard3. No other noise rate is considered.

## 2. Divisibility in the remaining case

**Lemma D (proved here).** *Let `(S,g) in R`, `d = gcd(L,h)`, `L = dL_1`, `h = dh_1`, `gcd(L_1,h_1) = 1`. For every `s = 1..8` and letters `a,b`, `L_1` divides `C_g(s;b,a) := #{i : g_i=b, g_{i+s}=a}` and `h_1` divides `C_S(g_0+s;b,a)`. Hence `R_g(s;b,a) in (1/d)Z`, `R_S(g_0+s;b,a) in (1/d)Z`, and `p_a(g), p_a(S) in (1/d)Z` for every letter `a`. Moreover `d >= 2`.*

*Proof.* `Delta = 0` is `C_S/h = C_g/L`, i.e. `L_1 C_S = h_1 C_g` after cancelling `d`. Since `gcd(L_1,h_1) = 1`, `h_1 | C_S` and `L_1 | C_g`. Write `C_g = L_1 K`; then `R_g = K/d in (1/d)Z`. Summing over `b` gives `p_a(g) in (1/d)Z`, and `p_a(S) = p_a(g)` by the same sum applied to `Delta = 0` (this is the order-1 equality in `R`). If `d = 1` then every `p_a in Z`, so `g` and `S` are constant words, contradicting primitivity of `S` (`h >= L >= 18`). `[]`

**Lemma P (period transfer; proved here).** *If for some `p in {1,...,8}` the word `g` satisfies `g_{i+p} = g_i` for all `i`, then `S_{i+t} = S_i` for all `i` with `t = g_0 + p`; since `0 < t < h`, `S` is not primitive.*

*Proof.* Period `p` gives `R_g(p;b,a) = 0` for `b != a`. By `Delta_{p,a,b} = 0`, `R_S(t;b,a) = 0` for `b != a`, i.e. no `i` has `S_i = b != a = S_{i+t}`; hence `S_{i+t} = S_i` for all `i`. Here `t = h - L + p` with `1 <= p <= 8 < 18 <= L`, so `0 < t < h`. Invariance under shift `t` implies invariance under shift `gcd(h,t)` (the invariance group is the subgroup generated by `t` in `Z_h`), and `gcd(h,t) <= t < h`, so `S` is a proper power, contradicting primitivity. `[]`

## 3. `d = 2` and `d = 3` cannot occur in `R`

**Theorem (proved here).** *There is no pair `(S,g) in R` with `d = 2` or `d = 3`. Consequently every pair in `R` has `d >= 4`.*

*Proof.* Letter frequencies are multiples of `1/d` summing to `1` (Lemma D). Constant `g` would force constant `S` by order-1 equality, contradicting primitivity; assume `g` nonconstant. Write `k_a = d p_a(g)`, nonnegative integers summing to `d`, and let `supp` be the set of letters with `k_a > 0`. For `s = 1`, Lemma D gives an integer matrix `K^{(1)}` with `C_g(1;b,a) = L_1 K^{(1)}_{b,a}`; its row sums and column sums over the support are both `k_a` (cyclic stationarity), and `sum K^{(1)} = d`.

*Case `d = 2`.* The partitions of `2` are `(2,0,0,0)` (constant, excluded) and `(1,1,0,0)`. In the latter, `K^{(1)}` is a `2x2` permutation matrix: each letter has exactly one successor and exactly one predecessor in `g`. The successor map `pi` on the two support letters is a bijection, hence the identity or the swap. Identity gives `g_{i+1} = g_i` for all `i`, constant, contradiction. Swap gives `g_{i+2} = g_i` for all `i`, period `2`; Lemma P with `p = 2` contradicts primitivity of `S`.

*Case `d = 3`, partition `(1,1,1,0)`.* `K^{(1)}` is a `3x3` permutation matrix on the support; the successor map `pi` is a permutation whose cycles are the orbits of the cyclic word `g`. Since `g` visits all three support letters, `pi` is a single `3`-cycle, so `g_{i+3} = g_i` for all `i`; Lemma P with `p = 3` contradicts primitivity of `S`.

*Case `d = 3`, partition `(2,1,0,0)`.* Rename letters so the support is `{A,C}` with `k_A = 1`, `k_C = 2` (the other two letters are absent from `g`, hence from `S` by order-1 equality). Write `x = K^{(1)}_{A,A} in {0,1}` (row/col sum for `A` is `1`). Row/col sums force `K = [[x, 1-x],[1-x, 1+x]]` in `(A,C)` order. If `x = 1`, there are no `AC` or `CA` adjacencies, impossible in a cyclic word containing both letters (a block of `A`s in the cycle is followed by a `C`). Hence `x = 0`: no `AA` adjacencies (`A` isolated), exactly `L_1` transitions `C -> A` and `A -> C`, `2L_1` transitions `C -> C`. The `C`-runs therefore number `L_1` and have total length `2L_1`. Lag-2 divisibility (Lemma D with `s = 2`) applies to `#{i : g_i = A, g_{i+2} = A}`. Each `A` is followed by one `C`-run; `g_{i+2} = A` iff that run has length `1`. Hence this count equals the number of `C`-runs of length `1`; it is divisible by `L_1` and lies in `[0, L_1]`. It cannot be `L_1` (all runs length `1` would give `C`-count `L_1 != 2L_1`). So it is `0`: every `C`-run has length `>= 2`, and with `L_1` runs totalling `2L_1`, every run has length exactly `2`. Consecutive `A` positions are therefore at distance `3`, i.e. `g_{i+3} = g_i` for all `i`; Lemma P with `p = 3` contradicts primitivity of `S`.

The remaining partition `(3,0,0,0)` is constant `g`, excluded. `[]`

Remark. The finite patterns behind the two cases are checked exactly for small `L_1` in verifier [D] (evidence only; the proof above is for all `L_1`).

## 4. MI for large `d`

Fix a differing `w in supp_9(g)`, `c = c_9(w;g) >= 1`, `c_S = c_9(w;S)`, reduced numerator `Nred = L_1 c_S - h_1 c != 0`, so `gap_w = |Nred|/(d L_1 h_1)`. At the certified scale `n_0` (Section 1.1) the threshold ratio is exactly (verifier [A])

```
tau_w^2 / (gap_w/2)^2
  = 4 * Lambda_9 * 52500 * (c+1)(u+B_w) * L^2 / (C_0 * u * d^2 * h^2 * Nred^2)
  <= 4 * Lambda_9 * 52500 * (c+1)(1 + B_w/u) / (C_0 * d^2),          (1)
```

using `(L/h)^2 < 1`, `Nred^2 >= 1`, and `tau_w` evaluated at `n_0` (larger `n` only decreases the ratio). With `c <= L`, `B_w <= Bmax(L) := ceil(log2(2L))` (since `c >= 1`) and `1 + B_w/u <= 1 + Bmax(L)/3` for `u >= 3`, the ratio is `< 1` under (LARGE). For the exponent, `E(Gamma) = n Gamma^2/(4(A+B Gamma))` with `A,B > 0` fixed is increasing in `Gamma > 0` (for `0 < Gamma_0 <= Gamma`, `Gamma^2(A+B Gamma_0) - Gamma_0^2(A+B Gamma) = A(Gamma^2-Gamma_0^2) + B Gamma Gamma_0 (Gamma-Gamma_0) >= 0`), so with `f_w <= 1`, `Gamma <= 1`, `Gamma >= Gamma_0 = d/(Lh)`:

```
E >= n_0 Gamma_0^2 / (4*(400(1+1/L) + 17/30)) > n_0 Gamma_0^2 / 1700
  >= C_0 * u * d^2 / (52500 * 1700 * L),
```

using `L >= 18` (verifier [B]: `4*(400*19/18 + 17/30) < 1700` exactly) and `n_0 Gamma_0^2 = C_0 u d^2 h^2/(52500 L^3) >= C_0 u d^2/(52500 L)`. Since `u/(u+1) >= 3/4` and `ln 2 < 1` (verifier [A]: `e > 8/3 > 2`), the exponent condition `E >= (u+1) ln 2` follows from `C_0 (3/4) d^2 >= 52500*1700*L`. Under (LARGE) this holds because `(L+1)(3+Bmax(L))/L >= 9` for all `L >= 18` (as `Bmax(L) >= 6` for `2L >= 36 > 32` and `(L+1)/L > 1`), whence `d^2 > 4*Lambda_9*52500*(L+1)(3+Bmax)/(3C_0)` gives `C_0(3/4)d^2 >= 52500*1700*L` with a factor `> 50` to spare (verifier [B] loops `L = 18..2000` for the finite form `Lambda_9 (L+1)(3+Bmax) >= 1700 L`). This proves:

**Theorem L (proved here).** *Under (LARGE), every differing `w in supp_9(g)` satisfies MI-9(`w`) at every `n >= C_0 N*(B,L,2^-u)`, every `B >= h`, every `u >= 3`. In particular MI holds in `R` whenever (LARGE) holds.*

Numerically (LARGE) is `d ≳ sqrt(6.4e-4 * L * (3+log2(2L)))`; at `L = 11857` the bound is `d^2 > 132` approx., i.e. `d >= 12` suffices (exact integer form in the verifier's [B] inequalities).

## 5. MI for small-count patterns (sharpened)

**Theorem S (proved here).** *Let `w in supp_9(g)` differ, `c = c_9(w;g) <= 1000`. If `4 * Lambda_9 * 52500 * (c+1)(u+B_w) < C_0 * u * d^2`, then MI-9(`w`) holds at every `n >= C_0 N*(B,L,2^-u)`.*

*Proof.* Threshold: (1) with `Nred^2 >= 1` gives ratio `< 1` exactly under the displayed condition. Exponent: write the denominator bound with `f_w <= F_w + Gamma = c/L + Gamma` as `400(c+1)/L + (400 + 17/30) Gamma`; `E(Gamma)` is increasing (Section 4), minimal at `Gamma_0 = d/(Lh) = 1/(L h_1) <= 1/(2L)` (as `h_1 > L_1 >= 1`, so `h_1 >= 2`). Hence

```
E >= C_0 * u * d^2 / (210000 * (400(c+1) + 201)) >= (u+1) ln 2
```

whenever `c <= 1000`, `d >= 1`, `u >= 3`, because `u/(u+1) >= 3/4`, `ln 2 < 1`, and `C_0 * 3/4 >= 210000 * 400601` exactly (verifier [C]). `[]`

This sharpens guard3's small-count lemma (constant `16` there, from the weaker `n >= C_0 L^3 u/52500` bound) by the factor `4` from using `B >= h` in `X5(2)`. In `R` we now know `d >= 4` (Section 3). For `c = 1`, `d = 4`, `u = 3` the threshold condition is `B_w <= 12562`; since `B_w = ceil(log2(2L))` for `c = 1`, this is `L <= 2^12561` (exact maxima `Bmax(1,2,3) = 3138`, `Bmax(1,4,3) = 12562`, `Bmax(1,4,5) = 20938` in verifier [C]). **This is finite in `L` at fixed `d, u`: it does not prove MI for all `L`.**

## 6. The residual class and the status of `(GUARD)`

### 6.1 Exact residual

MI in `R` is proved unless `(S,g)` lies in

```
R_bad = { (S,g) in R : (LARGE) fails and for every differing w in supp_9(g),
          the MI-9 threshold or exponent condition fails }.
```

For `c_w <= 1000` the exponent condition always holds (Theorem S proof, any `d >= 1`), so failure for such `w` is exactly threshold failure `4 Lambda_9 52500 (c_w+1)(u+B_w) >= C_0 u d^2 Nred_w^2`. Membership in `R_bad` therefore requires `d <= sqrt(4 Lambda_9 52500 (L+1)(3+Bmax(L))/(3C_0))` (order `sqrt(L log L)`) and every differing pattern to be threshold-bad (or exponent-bad for `c_w > 1000`). For `Psi_2` specifically, `R_bad` matters only together with the small letter gap `lambda^2 W_block(S) < 1/(250 sqrt L)` and `L >= 11857` (Section 1.2); for `L <= 11856` the imported letter route already gives unconditional weak soundness regardless of MI.

**Status: MI in `R_bad` is OPEN. Emptiness of `R_bad` is not proved and no member is constructed.** Theorems L and S are the proved range; everything in `R_bad` is restated as open in the ledger.

### 6.2 Is `R` (and `R_bad`) nonempty? (finite instance + heuristic)

`R` is nonempty — verified finite (verifier [I]): at `(L,h) = (40,44)` (`d = 4`, `g_0 = 4`), the binary balanced words

```
g = AACAACCACCCCCCCAAACCACAAACACACCACAAACCAA,
S = CCACACAACACCACCAAACCCACAACACACACCCACACCAAAAA
```

(found by local search during exploration; every property rechecked exactly in the verifier) are both primitive, `S` has all `44` cyclic `39`-mers distinct (hence singleton own-length `40`-spectrum fibre, `S in C_506(40)` by the guard3 sufficient criterion), their lag frequencies at lags `1..8` (for `g`) and `5..12` (for `S`) are all exactly `1/4`, so `Delta = 0` for all `s, a, b`; order-1 frequencies agree; `39` of the `9`-mers in `supp_9(g)` differ; and MI-9 holds for every differing pattern at the certified scale at `u = 3` (maximum threshold ratio below `10^-5`, exact). This pair lies in `R \ R_bad`: it shows the `d >= 4` window of Section 3 is not vacuous at this size, and it is **not** a counterexample to MI.

At smaller sizes the picture is opposite: exhaustive binary-balanced search at `(L,h) = (16,20)` finds only non-primitive `Delta`-matching pairs (verifier [G]), and the explicit `(18,24)` pair is period-6 on both sides (verifier [E]).

*Labelled heuristic for large parameters (not a proof).* Fix `d = 4`, binary balanced words, `h = L + 4`. Lag profiles take values in `(1/4)Z` determined by one integer per lag given the marginals; balanced words number `binom(L, L/2)`, exponential in `L`, profiles polynomial in `L`. Local-limit heuristics predict many primitive `Delta = 0` pairs for large `L_1` (as at `(40,44)`), and — applying the same counting to the scaled 9-mer conditions `|Nred_w| <= O(sqrt(L))` (the certified-scale threshold-failure range for typical patterns) over `511` independent patterns against exponentially many pairs — certified-scale MI failures in `R` for large `L` as well. **The second prediction is heuristic/conjecture**: no local limit theorem for 9-mer spectra conditioned on lag profiles is established here, and no explicit primitive member of `R_bad` is constructed. Deciding `R_bad` nonemptiness rigorously is the recommended next packet (Section 9).

### 6.3 `(GUARD)` and composition

`(GUARD)` for `L < h < 2L` remains **OPEN**: the weak form now follows from `Psi_2` outside `R_bad` (with the `L <= 11856` letter range imported), the strong form still needs candidate uniformity (guard3 Section 6.4, imported proof-technique gap), and `R_bad` is open. No tag is upgraded; `U_aud'''` and `C = 2^4149` are unchanged (verifier [H] rechecks `125 * 2^40 < 2^4148 < 2^4149`). `X10'` remains open even under a hypothetical strong `(GUARD)`.

## 7. Certified-scale failure outside `R`: the run family

Guard3's family `g = A^m C^m` (`L = 2m`), `S = A^{m+1} C^{m+1}` (`h = 2m+2`, `d = 2`, order-1 equal) is **not** in `R`: verifier [F] checks `Delta_1(A,A) != 0` exactly at `m = 20, 50`. Its boundary patterns `A^8 C` etc. have `c_g = c_S = 1`, `Nred = -1`. At the certified scale `n_0` with `u = 3`, the exact threshold ratio for such a pattern is `> 1` at the parametric value `m = 2^3200` (`B_w = 3202`; exact big-integer `Fraction` check in verifier [F], with the count formulas validated by brute force at `m = 20, 50`). Hence:

- MI-at-certified-scale (i.e. MI provable from the `X5(2)` lower bound `n_0` alone) **fails** for this family at sufficiently large `m`, with `d = 2`. Any uniform proof of MI must therefore use the `Delta = 0` structure to exclude `d = 2` (Section 3 does) — and, by the same token, the remaining fixed-`d` cases are exactly where `B_w ~ log L` eventually defeats every fixed constant (Theorem S is finite in `L`).
- This does **not** refute `(GUARD)` or `Psi_2`: the family is outside `R` (`Delta != 0`, detected by the lag component at the true scale by guard4's lag bound on `E_9`-type gaps — here the gap is `Theta(1/L)`), and `X5(5)` is open, so `n_0 <= C_0 N*` may be strictly below the true scale at which MI is required. The same caveat applies to any future certified-scale counterexample inside `R`: it would refute MI-as-provable-from-`X5(2)`, and would refute MI at the true scale only together with a matching upper bound on `N*` (`X5(5)` direction).

## 8. Finite verifier

`python3 docs/research/verify_506_full_read_bl_mi.py` (standard library and `fractions` only; exact arithmetic; runs in about 1.5 s). Recorded output 2026-12-12:

```
[ok] ln2 < 1 (e > 8/3 > 2, exact partial sum)
[ok] MI-9 ratio identity at n0 and (L/h)^2<1 bound (exact, 7 tuples)
[ok] exponent denominator factor 4*(400(1+1/18)+17/30) < 1700 (exact)
[ok] LARGE => exponent side: LAM9*(L+1)*(3+ceil(log2(2L))) >= 1700*L for L=18..2000 (exact loop; all-L step in note)
[ok] small-count exponent: C0*3/4 >= 210000*400601 (exact; covers cg<=1000, d>=1)
    NUMERIC-INT Bmax(c=1,d=2,u=3) = 3138
    NUMERIC-INT Bmax(c=1,d=4,u=3) = 12562
    NUMERIC-INT Bmax(c=1,d=4,u=5) = 20938
[ok] small-count threshold Bmax exact at (c,d,u)=(1,2,3),(1,4,3),(1,4,5)
[ok] finite d=2 pattern (L1=2..6): balanced + lag1-divisible => alternating (evidence)
[ok] finite d=3 binary pattern (L1=2..4): lag1+lag2 divisible => period 3 (evidence)
[ok] finite d=3 ternary pattern (L1=2,3): lag1-divisible => period 3 (evidence)
[ok] period-6 pair (18,24): Delta_{s,a,b}=0 for all s=1..8,a,b; order-1 equal (exact)
    NUMERIC-INT differing 9-mers in period-6 pair: 6; first cg,cs = 3,0
[ok] period-6 pair: every differing w satisfies MI-9 at certified scale, u=3 (exact)
[ok] run family m=20,50: order-1 equal, boundary cg=cs=1, numerator(A^9)=16, Delta_1(A,A)!=0 (exact)
    NUMERIC-INT Bw at m=2^3200: 3202; ratio>1 certified exact (ratio numerator/denominator digits: 1927/1927)
[ok] run family parametric m=2^3200: boundary-w MI threshold ratio > 1 at certified scale (exact big-int)
[ok] exhaustive binary-balanced (16,20): 6 matching S-words, every match non-primitive on both sides (exact)
    NUMERIC-INT finite R pair (40,44): differing 9-mers 39, all MI-9 hold at certified scale, u=3
[ok] finite primitive R pair (40,44): Delta=0 all s,a,b; S distinct 39-mers; MI-9 holds for every differing w (exact)
[ok] 125*2^40 < 2^4148 < 2^4149 (U_aud''' and C=2^4149 unchanged)
OK: all MI checks passed
```

The computations are evidence for the finite instances only, except where a parametric formula is the whole content of a claim (the run-family ratio at `m = 2^3200`, whose count formulas are brute-force validated at `m = 20, 50`); the all-parameter statements are the proofs in Sections 2-5. The exhaustive `(16,20)` search is over binary balanced words only and is **not** a proof that `R` is empty in general (Section 6.2).

## 9. Limitations and recommended next packet

- MI is proved in `R` only outside `R_bad` (Sections 4-5). Inside `R_bad` — `4 <= d` below the (LARGE) bound, every differing pattern threshold/exponent-bad — MI is **OPEN**, and so is the nonemptiness of `R_bad` for primitive `S` at large parameters (`R` itself is nonempty by the finite instance of Section 6.2; abundance of `R_bad` members is heuristic there).
- Theorem S at fixed `d, u` covers only `L <= 2^{Bmax}`; uniformity in `L` for all `L` in `R_bad` is exactly the open content. No absolute-constant MI for all `L` in `R` is claimed.
- Certified-scale failures (Section 7) do not refute MI at the true `N*` scale (`X5(5)` open) and do not refute `(GUARD)`.
- `L <= 17` is imported from guard3 Proposition 3.3; `Psi_2` weak soundness for `L <= 11856` is imported from the guard4 audit Section 2.4. The strong form of `(GUARD)` (uniformity over `g`) is untouched.
- Recommended next packets: (i) construct or rule out primitive members of `R`/`R_bad` for fixed `d >= 4` at large `L_1` — e.g. a rigorous local-limit/counting existence proof, or an explicit block/Eulerian scaled-circuit family with `Delta = 0` and controlled `Nred_w` (the run-length divisibility constraints of Section 3 generalised to `d >= 4` are the natural starting point); (ii) decide the true `N*` exponent for `B = L + d` (`X5(5)` direction), which converts certified-scale statements into true-scale ones; (iii) independent audit of Sections 2-5 constants.

## Ledger

- **Question.** Packet `mi`: decide the missing inequality MI (guard3-fixed Section 3.2) in the remaining case for `L < h < 2L` — off `E_9`, order-1 equal, all read-boundary lag gaps zero — for all `L`, uniformly in `B >= L`, `0 < delta <= 1/8`, at exactly `eps = 1/20`; either prove MI there (sharper gap, sharper `N*` bound, or structural impossibility past `L = 11856`), or give a certified counterexample family and its consequence for the guard, or state the proved range exactly and keep the rest open.
- **Result.** **Partially decided; MI in the residual class `R_bad` remains OPEN, `(GUARD)` remains OPEN.** Proved here: divisibility in `R` (Lemma D); `d = 2, 3` impossible in `R` for primitive `S` (period transfer), so `d >= 4` in `R`; MI-9 for every differing pattern under the explicit large-`d` condition (LARGE) (Theorem L, constant `4` via `B >= h`); MI-9 for small-count patterns `c <= 1000` under the sharpened threshold condition (Theorem S; e.g. `c = 1, d = 4, u = 3` covers `L <= 2^12561`, finite only). The exact residual `R_bad` is stated in Section 6.1; `R` is nonempty by a verified finite primitive instance at `(40,44)` (MI holds there), while nonemptiness of `R_bad` at large parameters is a labelled heuristic/conjecture only. Guard3's run family shows certified-scale MI failure for `d = 2` outside `R` (`Delta != 0`); it does not refute `(GUARD)` (`X5(5)` open). Tags 7, 8, 11, `U_aud'''`, `C = 2^4149` unchanged.
- **Epistemic class.** New proved structural lemmas and a proved conditional-range MI theorem with explicit constants, exact finite verification (including one exhaustive small search and one parametric certified-scale failure outside the remaining case), a labelled counting heuristic for nonemptiness, and the residual explicitly open. Not an audit, no Lean, no milestone claim.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; Definition P with Definition V; audited `X5` items 1-4 (in particular `X5(2)` with `c_B = 1/52500`); guard3-fixed `Psi_9`/MI/Proposition 3.3, guard4 `Psi_2`/`Delta`, and the guard4-audit `L <= 11856` letter range, each at its audited scope.
- **Evidence.** Proofs in Sections 2-5; `verify_506_full_read_bl_mi.py` recorded in Section 8 (exact checks: ratio identity, exponent constants, `Bmax` thresholds, `d = 2, 3` finite patterns, the `(18,24)` period-6 `Delta = 0` pair with MI holding, run-family `Delta != 0` and parametric ratio `> 1` at `m = 2^3200`, exhaustive binary-balanced `(16,20)` search, and the finite primitive `(40,44)` member of `R` with MI holding).
- **Failed approaches.** Crude universal MI from `X5(2)` (factor `L`, imported failure rechecked in Section 7 for the run family at parametric scale); an `F_w`-growing gap lemma (guard3 Section 3.4, imported counterfamily); small-count MI for all `L` at fixed `d` (threshold `B_w <= Bmax` is finite, Section 5); exhaustive/structured search for a primitive member of `R` at small sizes (only periodic examples found, verifier [E][G] — evidence, not a proof of emptiness); closing the off-`E_9` case by `E*`-emptiness alone (does not supply MI, guard4 audit).
- **Recommended next packet.** (i) Decide `R`/`R_bad` for fixed `d >= 4`, large `L_1`: rigorous counting/local-limit existence of primitive `Delta = 0` pairs with controlled `Nred_w`, or an explicit scaled-circuit family, or a generalised run-length forcing proof excluding `d = 4..D(L)`; (ii) the `N*` exponent at `B = L + d` (`X5(5)` direction) to convert certified-scale results to the true scale; (iii) independent audit of Sections 2-5.
- **Branch and commit.** `research/506-s49-mi-20261212`, based on `origin/optimal-noisy` at `69d374ad`; this note and `verify_506_full_read_bl_mi.py` are committed on it (signed) and pushed to origin. Not merged.

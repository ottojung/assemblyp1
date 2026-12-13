# Deciding the missing inequality MI in the remaining case (`Delta = 0`, order-1 equal, order-9 differing): `d = 2, 3` impossible, MI proved for large `gcd(L,h)` and for small-count patterns, a certified-scale counterexample family in the residual class, true-scale MI in the residual OPEN (#506 milestone 2)

Status: **research note, independently audited at `99d4abe6` (branch `research/506-s49-miaudit-20261212`), PASS with textual repairs applied here. Proved here: divisibility in `R` and impossibility of `d = 2, 3`; MI (`MI-9`) for large `d` under the explicit condition (LARGE) and for small-count patterns under the explicit threshold of Theorem S; and a parametric family in `R` (Section 6.3, explicit template in verifier [J]-[L]) for which MI fails at the `X5(2)`-certified scale `n0` at every differing pattern, for every block count `a >= A1 = 502843320`, every `u >= 3`, at `B = h`. OPEN: MI at the true scale `n >= C_0 N*` in the residual class `R_res` (Section 6.1, which contains the family just named) — the family does not refute true-scale MI or `(GUARD)`, because no `X5(5)`-type upper bound on `N*` is known; the strong `(GUARD)` for all `h > L` was **OPEN** at that point: the proof in [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) (audited, with repairs) rests on Lemma CV, which is refuted for this read model by the kernel-checked `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` (see [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)); [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) restores, for the modified test `Psi_U'`, only the `L < |S| < 2L` part of the strong guard (Theorem SG-2L), so `h = 2L`, `h > 2L` and everything needing all `|S| > L` were open at that point. **Update 2026-12-13:** [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited: PASS with repairs R-1..R-3 and verifier items V-1..V-2) supplies the `h >= 2L` part for the modified test `Psi_long`, modulo its Section 2 imports at their audited scopes; with Theorem SG-2L for `L < h < 2L` this yields the strong `(GUARD)` for all `h > L`, at exactly `eps = 1/20`, for the contiguous circular uniform-start read model, with `B >= |S|` in soundness; downstream items that need more than the guard (`X10'`'s decoder/slice half) remain open; `X10'` still needs its decoder half (the weak form at `L >= 11857` is unchanged). Nothing below is called proved beyond its stated range, and certified-scale failure is never called true-scale failure. MI at the true scale remains OPEN; the strong `(GUARD)` for all `h > L` was **OPEN** at that point: the proof in [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) (audited, with repairs) rests on Lemma CV, which is refuted for this read model by the kernel-checked `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` (see [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)); [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) restores, for the modified test `Psi_U'`, only the `L < |S| < 2L` part of the strong guard (Theorem SG-2L), so `h = 2L`, `h > 2L` and everything needing all `|S| > L` were open at that point. **Update 2026-12-13:** [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited: PASS with repairs R-1..R-3 and verifier items V-1..V-2) supplies the `h >= 2L` part for the modified test `Psi_long`, modulo its Section 2 imports at their audited scopes; with Theorem SG-2L for `L < h < 2L` this yields the strong `(GUARD)` for all `h > L`, at exactly `eps = 1/20`, for the contiguous circular uniform-start read model, with `B >= |S|` in soundness; downstream items that need more than the guard (`X10'`'s decoder/slice half) remain open; `X10'` still needs its decoder half.; the result refutes only an `X5(2)`-only proof of MI.** Session 49 work at `50b25eeb`/`e4bc4bc5`, continued in session 50 on the branch `research/506-s49-mi-20261212` at `3a508d92` (new commits on top of `e4bc4bc5`, history not rewritten), based on `origin/optimal-noisy` at `69d374ad`; the audit's textual repairs are applied here on `research/506-s49-mifix-20261212`, on top of `3a508d92`. Exactly `epsilon = 1/20` symmetric substitution; no other noise rate is considered. No Lean, no manuscript or slide change, no merge, no GitHub post. It does **not** complete milestone 2, does not discharge `X10'`, and claims no general lower bound and no impossibility for general `O(nL)` tests.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Sources read and used, at their audited statements unless flagged:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P, Definition V, `C_506`, `N*`, `X5` items 1-4, `X10'`);
[full-read-length-guard-506.md](full-read-length-guard-506.md) (`(GUARD)`, Theorem 2 polynomial `N*` upper bounds);
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) (tag 11);
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) (tag 7);
`docs/research/full-read-bl-guard3-506.md` on `origin/research/506-s49-g3fix-20261212` at `46989143`, now integrated on `origin/optimal-noisy` (Theorem G1c, the exact definition of MI in its Section 3.2, the small-count lemma of its Section 3.4 with constant `16`, Proposition 3.3 for `L <= 17`);
`docs/research/full-read-bl-guard3-audit-506.md` on `origin/research/506-s49-g3audit-20261212` and `docs/research/full-read-bl-guard3-reaudit-506.md` on `origin/research/506-s49-g3reaudit-20261212`, now integrated on `origin/optimal-noisy` (the factor-`L` finding, MI stated exactly);
`docs/research/full-read-bl-guard4-506.md` on `origin/research/506-s49-guard4-20261212` at `ff0e24e2` (`Psi_2`, lag statistics `Delta_{s,a,b}`, letter component, `E*`, the `E17` defect family);
`docs/research/full-read-bl-guard4-audit-506.md` on `origin/research/506-s49-g4audit-20261212` at `456ceb67`, and the guard4 repair on `origin/research/506-s49-g4fix-20261212` at `e35297af` (Theorem S restated: unconditional on `E_9 \ E*`, conditional on MI off `E_9`; `E*` empty and the letter component unconditional for `L <= 11856`; the remaining off-`E_9` case is order-9-only difference with all lag gaps zero);
`docs/research/full-read-bl-guard2-506.md` on `origin/research/506-s49-guard2-20261212` at `2b72b616` with its repair (Theorem A pairwise separation; Proposition 3.2 for `h >= 2L`);
[shared-verify-composition-506.md](shared-verify-composition-506.md) (tags 0-11);
[x9-word-soundness-506.md](x9-word-soundness-506.md) (`U_aud'''`, `C = 2^4149`).

Companion finite verifier:
[`verify_506_full_read_bl_mi.py`](verify_506_full_read_bl_mi.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 8.

Labels: **proved** (argument here), **imported** (proved in a named note at its stated scope), **verified finite** (exact bounded computation, evidence only unless it is the whole content of a realisable witness), **open**, **heuristic** (labelled counting/scaling argument, not a proof), **conjecture** (labelled, unproved).

## 0. Result

Throughout `eps = 1/20`, `lambda = 14/15`, `M = K^{-1}` (`59/56` diagonal, `-1/56` off), `alpha = 59/56`, `L >= 18`, `u >= 3` an integer exponent (`delta = 2^-u` in Definition P; the general-delta form is recovered by the imported Corollary 3.4c conversion, Section 1.3), `C_0 = 2^40`, `Lambda_9 = 10^4`, `Lambda_1 = 256`. `Psi_9` and MI are the guard3-fixed definitions (Section 1.2). The **remaining case for `Psi_2` within the `Delta = 0` analysis** is

```
R = { (S,g) : S in C_506(L), L < h < 2L, |g| = L, not E_9(S,g),
              Delta_{s,a,b}(S,g) = 0 for all s=1..8 and all letters a,b },
```

where `Delta` is the read-boundary lag gap of guard4 (Section 1.2). Summing `Delta = 0` over `b` gives order-1 equality, so in `R` the UM gap is zero and only order-9 coordinates differ: this is the packet's remaining case *within the `Delta = 0` analysis*. Write `d = gcd(L,h)`, `L = d L_1`, `h = d h_1`, `g_0 = h - L`.

- **Divisibility (proved here, Section 2).** In `R`, every lag-`s` pair count of `g` (`s <= 8`) is divisible by `L_1` and every lag-`(g_0+s)` pair count of `S` is divisible by `h_1`; hence every lag frequency of `g` at lags `1..8` lies in `(1/d)Z` and every letter frequency lies in `(1/d)Z`. In particular `d >= 2`.
- **`d = 2` and `d = 3` are impossible in `R` (proved here, Section 3).** The divisibility forces `g` to have period `2` (for `d = 2`) or period `3` (for `d = 3`, both the `(1,1,1)` ternary and the `(2,1)` binary letter-frequency cases); the corresponding lag of `S` is then diagonal, so `S` is invariant under a nontrivial shift and is not primitive, contradicting `S in C_506`. Hence **every pair in `R` has `d >= 4`**.
- **MI proved for large `d` (proved here, Section 4).** Let `Bmax(L) = ceil(log2(2L))`. If
  ```
  d^2 > 4 * Lambda_9 * 52500 * (L+1) * (3 + Bmax(L)) / (3 * C_0),        (LARGE)
  ```
  then **every** differing `w in supp_9(g)` satisfies MI-9(`w`) at every `n >= C_0 N*(B,L,2^-u)`, for every `B >= h` and every `u >= 3`. The constant `4` (replacing guard3's `16`) comes from using `n >= C_0 h^4 u/(52500 L)` at `B >= h` in `X5(2)` (verifier [A] checks the ratio identity exactly). Condition (LARGE) is `d` of order `sqrt(L log L)`; e.g. at `L = 11857` it already holds for `d >= 12` (exact arithmetic in verifier [B]/Section 4).
- **MI proved for small-count patterns, sharpened (proved here, Section 5).** If a differing `w` has `c = c_9(w;g) <= 1000` and `4 * Lambda_9 * 52500 * (c+1)(u + B_w) < C_0 * u * d^2`, then MI-9(`w`) holds (threshold and exponent; the exponent part holds for all `c <= 1000`, `d >= 1`). In `R` (`d >= 4`), for `c = 1`, `u = 3` the threshold condition is `B_w <= 12562`, i.e. `L <= 2^12561` (exact, verifier [C]) — a finite but enormous range, **not** all `L` at fixed `d, u`.
- **Residual classes (Section 6.1, definitions made exact in this continuation).** Two classes must be distinguished. The *true-scale sufficient-condition residual* is
  ```
  R_res = { (S,g) in R : (LARGE) fails, and every differing w in supp_9(g) has
                         c_w > 1000 or fails the Theorem S threshold condition }.
  ```
  Outside `R_res` *inside `R`*, MI at the true scale `n >= C_0 N*` is proved by Theorem L or Theorem S; inside `R_res` true-scale MI is **OPEN** (the two theorems give sufficient, not necessary, conditions). The *certified-scale residual* is
  ```
  R_bad^cert(u) = { (S,g) in R : at n = n0(L,h,u) (B = h), every differing w in supp_9(g)
                                   has MI-9 threshold ratio > 1 }.
  ```
  Then `R_bad^cert(u) subset R_res` (Section 6.1), and inside `R_bad^cert(u)` MI-at-certified-scale is false by definition (the order-1 gap is zero in `R`, so MI-UM also fails there). The class `R` itself is nonempty at small size: verifier [I] checks an explicit primitive pair at `(L,h) = (40,44)`, `d = 4`, with `Delta = 0` and `S in C_506` (all cyclic `39`-mers distinct), where MI-9 holds for every differing pattern with maximum threshold ratio `< 1/100000` — so that pair is in `R \ R_res`, not a counterexample. For `L <= 11856` the imported letter route of the guard4 repair already settles `Psi_2` weak soundness without MI, so the residual matters for `Psi_2` only at `L >= 11857` with letter gap `< 1/(250 sqrt L)` (Section 6.1).
- **Certified-scale counterexample family inside `R` (proved here, Section 6.3).** There is an explicit binary template block `Q` of length `M0 = 490` (verifier [J], with a second block `P` obtained by swapping the symbols at two sites) such that for every integer block count `a >= 2` the pair `g_a = Q^{a-1}P` (`L = aM0`), `S_a = Q^aP` (`h = (a+1)M0`, so `d = M0`, `g_0 = M0`, `L_1 = a`, `h_1 = a+1`) lies in `R`: `S_a in C_506` (distinct `(L-1)`-mers, proved in Section 6.3 from a checked marker substring), order-1 frequencies agree, `Delta_{s,a,b} = 0` for all `s, a, b` (the two sites' lag variations cancel exactly), and exactly the `36` patterns with `delta_w != 0` differ at order 9, with `c_g(w) = a q_w + delta_w`, `q_w >= 1`, `|delta_w| = 1`, reduced numerator `Nred_w = -delta_w`. For every `a >= A1 = 502843320` (explicit formula in Section 6.3; verifier [L] checks the bound at `A1` by exact `Fraction` arithmetic from the template counts) the pair lies in `R_res ∩ R_bad^cert(u)` for every `u >= 3`: (LARGE) fails, every differing `w` has `c_g(w) > 1000`, and the MI-9 threshold ratio at `n0` exceeds `1` for every differing `w` and every `u >= 3` at `B = h`, by a uniform-in-`u` lower bound exceeding `1` at `A1` and increasing in `a`. Its letter gap is exactly `lambda^2 W_block(S_a) = lambda^2 * 68/h = Theta(1/L)`, below `1/(250 sqrt L)` for `a >= A1`, so the imported `Psi_2` lag and letter routes do not settle it either. **This refutes MI-at-certified-scale in `R` for arbitrarily large `L` (fixed `d = 490`); it does not refute MI at the true scale or `(GUARD)`**, because `N*(h,L,2^-u)` may exceed its `X5(2)` lower bound by an unbounded factor and `X5(5)` is open (conditional consequence stated in Section 6.3).
- **Certified-scale failure outside `R` (proved + verified finite, Section 7).** Guard3's run family `g = A^m C^m`, `S = A^{m+1} C^{m+1}` (`d = 2`) has `Delta_1(A,A) != 0`, so it is **not** in `R`; at the parametric scale `m = 2^3200` its boundary patterns (`c_g = c_S = 1`, reduced numerator `-1`) violate the MI-9 threshold at the `X5(2)`-certified scale `n_0` (exact big-integer check, verifier [F]). This shows the `d >= 4` exclusion is essential and that no proof of MI from `X5(2)` alone can work uniformly in `L` without the `Delta = 0` structure. It does **not** refute `(GUARD)`: the family is outside `R` (the lag component of `Psi_2` detects it), and `X5(5)` is open, so failure at `n_0 <= C_0 N*` does not imply failure at the true scale `n >= C_0 N*`.
- **`(GUARD)` for `L < h < 2L`: OPEN (Section 6.4).** Composition is unchanged: tags 7, 8, 11 are not upgraded, `U_aud'''` and `C = 2^4149` are unchanged (verifier [H]). The Section 6.3 family shows the `Psi_9` route through MI-at-certified-scale cannot close the weak form in `R`; it does not show `Psi_2` accepts the family at the true scale.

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

`Psi_2` (imported, guard4 Definition 2.0) runs `Psi_9` at exponent `u+2`, plus a letter component and a lag component. For lag `t` and letters `a,b`, `R_X(t;a,b) = #{i : X_i=a, X_{i+t}=b}/|X|` (cyclic). The lag statistic `xi_{s,a,b} = M(a,Y_0)M(b,Y_{L-s})` (`s = 1..8`) has `E_S[xi] = R_S(g_0+s;b,a)` and candidate value `R_g(s;b,a)` (guard4 Section 4.2, imported); write `Delta_{s,a,b}(S,g) = R_S(g_0+s;b,a) - R_g(s;b,a)`. `Psi_2` at exponent `u` with `n >= 5*2^40 N*(B,L,2^-u)` runs `Psi_9` at `u+2` with an effective allowance `>= 2^40 N*(B,L,2^{-(u+2)})` by the imported shift `N*(2^{-(u+2)}) <= 5 N*(2^-u)`; hence MI results at exponent `u' >= 3` with `C_0 = 2^40` apply to `Psi_2` with `u' = u+2`. The guard4 audit (imported) proved: on `E_9 \ E*` the lag/letter routes reject unconditionally; for `18 <= L <= 11856` the letter component alone rejects every pair unconditionally (its Lemma 4.1 gives `W_block >= 1/h`, whence `lambda^2 W_block >= 98/(225L) >= 1/(250 sqrt L)` exactly for `L <= 11856`); for `L >= 11857` the off-`E_9` case with `Delta = 0` and small letter gap is the remaining case *within the `Delta = 0` analysis*. That remaining case is `R` above intersected with `lambda^2 W_block(S) < 1/(250 sqrt L)` (order-1 equality makes `gap_full = lambda^2 W_block`); summing `Delta = 0` over `b` gives order-1 equality, hence membership in `R`. Off-`E_9` pairs outside `R` (e.g. tiny nonzero lag gaps) are not discharged by Theorems L/MI-S and remain under the general MI hypothesis of guard4 Theorem S.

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

*Case `d = 3`, partition `(2,1,0,0)`.* Rename letters so the support is `{A,C}` with `k_A = 1`, `k_C = 2` (the other two letters are absent from `g`, hence from `S` by order-1 equality). Write `x = K^{(1)}_{A,A} in {0,1}` (row/col sum for `A` is `1`). Row/col sums force `K = [[x, 1-x],[1-x, 1+x]]` in `(A,C)` order. If `x = 1`, there are no `AC` or `CA` adjacencies, impossible in a cyclic word containing both letters (a block of `A`s in the cycle is followed by a `C`). Hence `x = 0`: no `AA` adjacencies (`A` isolated), exactly `L_1` transitions `C -> A` and `A -> C`, and `L_1` transitions `C -> C` (the total is `3L_1 = L`, as it must be). The `C`-runs therefore number `L_1` and have total length `2L_1`. Lag-2 divisibility (Lemma D with `s = 2`) applies to `#{i : g_i = A, g_{i+2} = A}`. Each `A` is followed by one `C`-run; `g_{i+2} = A` iff that run has length `1`. Hence this count equals the number of `C`-runs of length `1`; it is divisible by `L_1` and lies in `[0, L_1]`. It cannot be `L_1` (all runs length `1` would give `C`-count `L_1 != 2L_1`). So it is `0`: every `C`-run has length `>= 2`, and with `L_1` runs totalling `2L_1`, every run has length exactly `2`. Consecutive `A` positions are therefore at distance `3`, i.e. `g_{i+3} = g_i` for all `i`; Lemma P with `p = 3` contradicts primitivity of `S`.

The remaining partition `(3,0,0,0)` is constant `g`, excluded. `[]`

Remark. The finite patterns behind the two cases are checked exactly for small `L_1` in verifier [D] (evidence only; the proof above is for all `L_1`).

## 4. MI for large `d`

Fix a differing `w in supp_9(g)`, `c = c_9(w;g) >= 1`, `c_S = c_9(w;S)`, reduced numerator `Nred = L_1 c_S - h_1 c != 0`, so `gap_w = |Nred|/(d L_1 h_1)`. At the certified scale `n_0` (Section 1.1) the threshold ratio is exactly (verifier [A])

```
tau_w^2 / (gap_w/2)^2
  = 4 * Lambda_9 * 52500 * (c+1)(u+B_w) * L^2 / (C_0 * u * d^2 * h^2 * Nred^2)
  <= 4 * Lambda_9 * 52500 * (c+1)(1 + B_w/u) / (C_0 * d^2),          (1)
```

using `(L/h)^2 < 1`, `Nred^2 >= 1`, and `tau_w` evaluated at `n_0` (larger `n` only decreases the ratio). With `c <= L`, `B_w <= Bmax(L) := ceil(log2(2L))` (since `c >= 1`) and `1 + B_w/u <= 1 + Bmax(L)/3` for `u >= 3`, the ratio is `< 1` under (LARGE). For the exponent, `E(Gamma) = n Gamma^2/(4(A+B Gamma))` with `A,B > 0` fixed is increasing in `Gamma > 0` (for `0 < Gamma_0 <= Gamma`, `Gamma^2(A+B Gamma_0) - Gamma_0^2(A+B Gamma) = A(Gamma^2-Gamma_0^2) + B Gamma Gamma_0 (Gamma-Gamma_0) >= 0`); applied with the uniform bounds `f_w <= 1`, `Gamma = gap_w <= 1` in the denominator and `Gamma >= Gamma_0 = d/(Lh)` in the numerator — i.e. directly `E >= n_0 Gamma_0^2 / [4*(400(1+1/L) + 17/30)]`, with no joint monotonicity in `(f_w, Gamma)` needed — we get:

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

### 6.1 Exact residuals, at the true scale and at the certified scale

Fix an exponent `u >= 3`. Theorems L and S prove true-scale MI-9(`w`) under, respectively, the global condition (LARGE), and the per-pattern conditions `c_w <= 1000` together with `4 Lambda_9 52500 (c_w+1)(u+B_w) < C_0 u d^2` (in Theorem S the exponent part then holds for every `c_w <= 1000` and `d >= 1`, by the proof in Section 5). Hence true-scale MI for the pair is proved whenever (LARGE) holds, or whenever some differing `w in supp_9(g)` satisfies the Theorem S conditions. The exact complement inside `R` is

```
R_res(u) = { (S,g) in R : (LARGE) fails, and every differing w in supp_9(g) has
                           c_w > 1000 or 4 Lambda_9 52500 (c_w+1)(u+B_w) >= C_0 u d^2 }.
```

Inside `R_res(u)` true-scale MI is **OPEN**: Theorems L and S are sufficient, not necessary, and no argument here decides the necessity direction. Membership in `R_res(u)` requires in particular `d <= sqrt(4 Lambda_9 52500 (L+1)(3+Bmax(L))/(3C_0))` (order `sqrt(L log L)`).

Separately, evaluating MI at the certified scale `n0(L,h,u)` of Section 1.1 (the `X5(2)` lower bound at the minimal `B = h`; for `B > h` the certified scale is larger), define

```
R_bad^cert(u) = { (S,g) in R : for every differing w in supp_9(g), the MI-9
                               threshold ratio at n0 exceeds 1 }.
```

For `c_w <= 1000` the exponent condition at `n0` always holds (Theorem S proof), so for such `w` MI-9 failure at `n0` is exactly threshold failure, i.e. exactly `4 Lambda_9 52500 (c_w+1)(u+B_w) L^2 > C_0 u d^2 h^2 Nred_w^2` (the factor `(h/L)^2` is essential; the session-49 draft omitted it here). In general `R_bad^cert(u) subset R_res(u)`: the ratio bound (1) of Section 4 gives `ratio <= 4 Lambda_9 52500 (c_w+1)(u+B_w)/(C_0 u d^2 Nred_w^2)`, so ratio `> 1` forces the Theorem S threshold quantity to be `>= C_0 u d^2` whenever `Nred_w^2 >= 1` is dropped in that bound — precisely, ratio `>1` implies `4 Lambda_9 52500 (c_w+1)(u+B_w) > C_0 u d^2 Nred_w^2 (h/L)^2 >= C_0 u d^2` — and (LARGE) cannot hold, since Theorem L would then give ratio `< 1` at `n0`. Inside `R_bad^cert(u)` MI-at-certified-scale is false (threshold failure for every differing `w`; the UM gap is zero in `R`, so MI-UM fails as well). This says nothing by itself about MI at `n >= C_0 N*`, because `n0 <= C_0 N*` with an unknown gap (`X5(5)` open).

For `Psi_2` specifically, the residual matters only together with the small letter gap `lambda^2 W_block(S) < 1/(250 sqrt L)` and `L >= 11857` (Section 1.2); for `L <= 11856` the imported letter route already gives unconditional weak soundness regardless of MI.

**Status after this continuation: `R_res(u)` is nonempty for arbitrarily large `L` (Section 6.3 family, in fact `R_res(u) ∩ R_bad^cert(u)` for every `u >= 3`), while true-scale MI inside `R_res(u)` remains OPEN.** Theorems L and S are the proved true-scale range; Section 6.3 shows they cannot be extended to all of `R` by any argument that only uses the certified scale `n0`.

### 6.2 The finite instance (40,44), and the status of the earlier heuristic

`R` is nonempty — verified finite (verifier [I]): at `(L,h) = (40,44)` (`d = 4`, `g_0 = 4`), the binary balanced words

```
g = AACAACCACCCCCCCAAACCACAAACACACCACAAACCAA,
S = CCACACAACACCACCAAACCCACAACACACACCCACACCAAAAA
```

(found by local search during exploration; every property rechecked exactly in the verifier) are both primitive, `S` has all `44` cyclic `39`-mers distinct (hence singleton own-length `40`-spectrum fibre, `S in C_506(40)` by the guard3 sufficient criterion), their lag frequencies at lags `1..8` (for `g`) and `5..12` (for `S`) are all exactly `1/4`, so `Delta = 0` for all `s, a, b`; order-1 frequencies agree; `39` of the `9`-mers in `supp_9(g)` differ; and MI-9 holds for every differing pattern at the certified scale at `u = 3` (maximum threshold ratio below `10^-5`, exact). This pair lies in `R \ R_res`: it shows the `d >= 4` window of Section 3 is not vacuous at this size, and it is **not** a counterexample to MI (at either scale).

At smaller sizes the picture is opposite: exhaustive binary-balanced search at `(L,h) = (16,20)` finds only non-primitive `Delta`-matching pairs (verifier [G]), and the explicit `(18,24)` pair is period-6 on both sides (verifier [E]).

The session-49 draft conjectured here, by a labelled counting heuristic, that certified-scale MI failures in `R` are plentiful at large parameters, and left nonemptiness of the residual open. That heuristic is **superseded** by the explicit construction of Section 6.3 below, which proves (modulo the finite template checks in verifier [J]) that the certified-scale residual `R_bad^cert(u)` is nonempty for every `u >= 3` at arbitrarily large `L`, with fixed `d = 490`. No claim about typical or random pairs is made or needed; the earlier scaling sentence about typical patterns is withdrawn as unproved.

### 6.3 A certified-scale counterexample family inside `R` (proved here; template checked in verifier [J]-[L])

*Why two sites are needed (failed simpler attempts, for the record).* A single substituted position in a periodic background changes lag counts by a contribution that does not scale with the number of blocks, so exact frequency equality `Delta = 0` forces that contribution to vanish, which in turn forces periodicity. Two sites whose symbols are swapped, with identical radius-8 neighbourhoods and opposite orientations, cancel in the 9-mer variations as well as the lag variations (the pair is then in `E_9`, not `R`). The template below uses two sites whose radius-8 neighbourhoods are *swapped mixed* neighbourhoods: the lag variations cancel per lag, but the 9-mer variations do not.

*Template (finite, checked in verifier [J]).* Let `Q` be the explicit binary word of length `M0 = 490` over `{A,C}` given as the string `QSTR` in verifier [J] (positions numbered from `0`), and let `P` be `Q` with the symbols at the two sites `q1 = 20`, `q2 = 37` swapped: `Q[q1] = A`, `Q[q2] = C`, `P[q1] = C`, `P[q2] = A`, and `P = Q` elsewhere. Thus `P` and `Q` have the same letter counts. Verifier [J] checks, by exact computation on this finite template:

- (spacing) `q1 >= 9`, `q2 - q1 = 17`, `M0 - q2 >= 9`, and `M0 - (q2 - q1) >= 17`; in particular distinct site positions in any concatenation of `Q`/`P` blocks are at distance at least `17` within a block or across one boundary (`q2 - q1` within a block; `M0 - (q2-q1)` from `q2` in one block to `q1` in the next), and the radius-8 neighbourhoods of both sites lie inside the block;
- (lag cancellation) for every `s = 1..8`, the neighbours of site 1 are mixed (`Q[q1-s] != Q[q1+s]`), those of site 2 are the swapped pair (`Q[q2-s] = Q[q1+s]`, `Q[q2+s] = Q[q1-s]`), and the two sites' lag variations (defined below) sum to zero for every ordered letter pair;
- (marker) the substring `K = Q[54:78]` (length `24`, at offset `54`, the same in `P`) occurs in `QQ` exactly at starts `54, 544` and in `QPQ` exactly at starts `54, 544, 1034` (i.e. exactly at starts `54 mod M0` in those words);
- (9-mer data) with `F_w(Q)`, `F_w(P)` the per-block 9-mer contributions by starting block (windows starting in one block, using the common first `8` letters of the next block where they cross a boundary; computed in the verifier from `QQ` resp. `PQ`), writing `q_w = F_w(Q)` and `delta_w = F_w(P) - F_w(Q)`: the set `{w : delta_w != 0}` has `36` elements, `|delta_w| = 1` on it, and `q_w >= 1` (in fact `>= 2`) on it. The template contains a dictionary segment (starting at offset `87`) listing those `36` patterns, which is how `q_w >= 1` is achieved; the verifier checks the resulting inequality directly, so the proof below only uses the checked inequalities, not the dictionary's internal layout.

*Family.* For every integer `a >= 2` let `g_a = Q^{a-1}P` (cyclic, length `L = aM0`) and `S_a = Q^aP` (cyclic, length `h = (a+1)M0`). Then `d = gcd(L,h) = M0`, `g_0 = M0`, `L_1 = a`, `h_1 = a+1`, `delta := h_1 - L_1 = 1`, and `L < h < 2L`.

*Per-block attribution for lags (proved here).* Fix `s in 1..8`. Partition the lag-`s` pairs of `g_a` by the block containing the first endpoint, and the lag-`(M0+s)` pairs of `S_a` by the block containing the first endpoint; within a block, index pairs by the offset `o in Z_{M0}` of the first endpoint. The second endpoint has offset `(o+s) mod M0`. At most one of `o`, `(o+s) mod M0` is a site offset: site offsets differ by `0` or `17` (or `M0-17` cyclically), never by `s <= 8`. The letter at a non-site offset is the template letter `Q[offset]`, the same in `Q` and `P` blocks and in both words; the letter at a site offset is the block type's site symbol, with the block determined by role: in `g_a` (lag `s`) a site as second endpoint lies in the same block as its first endpoint (predecessor offset `q_j - s`, no wrap, since `q_j - s + s = q_j < M0`), so grouping by first block gives `(a-1)F_s(Q) + F_s(P)` below; in `S_a` (lag `M0+s`) a site as first endpoint contributes by first-block type, whereas a site as second endpoint lies in the next block and contributes by destination-block type. The cyclic successor map on blocks sends the `a` `Q`-blocks and one `P`-block of `S_a` to destinations of the same type counts (`a` `Q`-destinations and one `P`-destination: the `a-1` non-final `Q`-blocks go to `Q`, the final `Q`-block goes to `P`, and the `P`-block wraps to `Q`), so both roles total `aF_s(Q) + F_s(P)` (with `Common_s` counted once per block). Crossing pairs in `g_a` (first offset `>= M0-s`) land at offset `<= 7 < q1` of the next block, hence are non-site template pairs, as are the corresponding pairs in `S_a`. Consequently both totals are sums over blocks of one and the same per-block function: writing site symbols of a block type as `(v_1, v_2)`,

```
F_s(v) = Common_s + sum_{j=1,2} [ e_{(Q[q_j-s], v_j)} + e_{(v_j, Q[q_j+s])] } }   (ordered pair counts),
```

where `Common_s` is the sum over offsets `o` with neither `o` nor `(o+s) mod M0` a site of `e_{(Q[o], Q[(o+s) mod M0])}`, identical in the two decompositions. Hence `C_{g_a}(s) = (a-1) F_s(Q) + F_s(P)` and `C_{S_a}(M0+s) = a F_s(Q) + F_s(P)`.

Now `F_s(P) - F_s(Q)` is the sum over the two sites of the variation delta_j(s) from changing the site symbol `t_j -> v_j`. For site 1 (`t=A`, `v=C`) with mixed neighbours `(L,R)`, both cases `(A,C)` and `(C,A)` give `delta_1(s) = e_{(C,C)} - e_{(A,A)}` (direct expansion: for `(L,R)=(A,C)` the variation is `e_{(A,C)} + e_{(C,C)} - e_{(A,A)} - e_{(A,C)}`; for `(L,R)=(C,A)` it is `e_{(C,C)} + e_{(C,A)} - e_{(C,A)} - e_{(A,A)}`). For site 2 (`t=C`, `v=A`) with mixed swapped neighbours, `delta_2(s) = e_{(A,A)} - e_{(C,C)}`. The sum is zero for every `s` and every ordered pair — exactly the finite check [J]. Therefore `F_s(P) = F_s(Q) =: F_s`, `C_{g_a}(s) = a F_s`, `C_{S_a}(M0+s) = (a+1) F_s`, the lag frequencies agree, and `Delta_{s,a,b}(S_a,g_a) = 0` for all `s, a, b`. Summing over `b` gives order-1 equality (also immediate: `P` and `Q` have identical letter counts).

*Per-block attribution for 9-mers (proved here).* Partition length-9 windows by their starting block. A window covers at most one site (distinct sites are `>= 17` apart, windows span `<= 8`). Site-covering windows start at offsets in `[q_j-8, q_j]` and end by offset `45 < M0`, hence lie inside their starting block and depend only on that block's type; windows crossing a block boundary cover only offsets `<= 7` of the next block, hence no site of the next block, and depend only on the starting block's type and the common template prefix. Therefore `C_{g_a}^9(w) = (a-1) F_w^9(Q) + F_w^9(P) = a q_w + delta_w` and `C_{S_a}^9(w) = a F_w^9(Q) + F_w^9(P) = (a+1) q_w + delta_w`, with `q_w, delta_w` as in [J]. The reduced numerator is `Nred_w = L_1 c_S - h_1 c_g = a[(a+1)q_w + delta_w] - (a+1)[a q_w + delta_w] = -delta_w`. For `a >= 2` every pattern with `delta_w != 0` occurs in `g_a` (`c_g(w) = a q_w + delta_w >= 2 - 1 = 1`), so exactly those `36` patterns differ at order 9; in particular the pair is not in `E_9`.

*Membership `S_a in C_506` (proved here from [J]).* Any length-24 window of the cyclic word `S_a = Q^aP` lies in two consecutive blocks, i.e. in `QQ`, `QP`, or `PQ`, all of which occur in the checked words `QQ`, `QPQ`; hence by [J] the marker `K` occurs in `S_a` exactly at starts `54 mod M0` (one per block). The word `P` contains `K` at offset `54`, so any occurrence of `P` as a length-`M0` window in `S_a` has `54` in `K`-offset, hence starts at `0 mod M0` — an aligned block — and aligned blocks equal `P` only for the unique `P` block. Thus `P` occurs exactly once in `S_a`. Now take a cyclic `(L-1)`-mer `W_r` of `S_a` (`L = aM0`, length `aM0 - 1 >= 2M0 - 1`). Its first `K` occurrence is at offset `d = (54 - r) mod M0`, fully inside the window since `d + 24 <= (M0-1) + 24 <= aM0 - 1` for `a >= 2`; with no spurious `K` occurrences, the pattern `W_r` determines `r mod M0`. Site-1 positions (offset `20 mod M0`) carry letter `C` exactly at the unique `P` site `p_1 = aM0 + 20` and `A` elsewhere; site-2 positions (offset `37 mod M0`) carry `A` exactly at `p_2 = aM0 + 37` and `C` elsewhere. Recovery: if `W_r` contains `p_1`, the unique `C` at a site-1-phase offset `o_1` in the pattern gives `r = p_1 - o_1`; else if it contains `p_2`, the unique `A` at a site-2-phase offset `o_2` gives `r = p_2 - o_2`; else the complementary arc of length `M0+1` covers both `p_1, p_2`. To exclude wrap-around starts: that arc, starting at `c`, contains both sites only if the forward distances from `c` to `p_1` and to `p_2` are both `<= M0`; for `a >= 2`, `p_1 = aM0 + 20 >= 1000 > 491`, if `c in (p_1, p_2]` the forward distance to `p_1` is `>= h - 17 > 491`, and if `c > p_2` it is `(h-c) + p_1 >= p_1 + 1 > 491`, so no wrap-around start works and `c in [p_2 - M0, p_1]` as integer representatives, an interval of `474 = M0-16` consecutive residues. On it `r = c - (L-1)` has `r mod M0 = (c+1) mod M0`, injective since the span is `473 < M0`; equal patterns have equal phase, hence equal `c`, hence equal `r` — the recovered phase therefore determines `r` in this case too. The three cases are distinguishable from the pattern together with its phase (presence of a site-1 resp. site-2 deviant), so the recovery is injective: all `h` cyclic `(L-1)`-mers of `S_a` are distinct. Distinct `(L-1)`-mers imply a singleton own-length `L`-spectrum fibre (each occurring `(L-1)`-mer occurs once, so the `L`-window with a given `(L-1)`-prefix in the spectrum is unique and the successor cycle is forced; the argument used in guard3 Proposition 5.1), and they imply primitivity (a nontrivial shift invariance would repeat an `(L-1)`-mer). Hence `S_a in C_506(L)`, and `(S_a, g_a) in R` for every `a >= 2`. Verifier [K] rechecks all of this by brute force at `a = 2, 3` (including distinct `(L-1)`-mers, marker and `P`-uniqueness), as evidence for the attribution steps; the all-`a` statement is the proof above.

*Certified-scale failure for `a >= A1` (proved here; arithmetic in verifier [L]).* Let `Dmax = 1` (from [J]) and

```
A1 = floor( C_0 * M0^2 * Dmax^2 / (Lambda_9 * 52500) ) + Dmax + 2 = 502843320.
```

Fix `a >= A1` and a differing pattern `w` (`delta_w = ±1`, `q_w >= 1`). Then `c_g(w) = a q_w + delta_w >= a - 1 > 1000`, so Theorem S does not apply to `w`. Also (LARGE) fails: its right-hand side increases with `L` (through the factor `(L+1)(3+Bmax(L))`), and verifier [L] checks the failure at `a = A1` in exact integer form (`M0^2 * 3C_0 <= 4 Lambda_9 52500 (L+1)(3+Bmax(L))` at `L = A1 M0`); hence it fails for all `a >= A1`. Therefore `(S_a,g_a) in R_res(u)` for every `u >= 3`. At the certified scale `n0(L,h,u)` with `B = h`, since `d = M0` and `Nred_w^2 = 1`, the MI-9 threshold ratio of Section 4 is

```
ratio_w(u) = 4 Lambda_9 52500 (c_g(w)+1)(u+B_w) L^2 / (C_0 u M0^2 h^2)
           >= ratio_lower(a,w) := 4 Lambda_9 52500 (c_g(w)+1) L^2 / (C_0 M0^2 h^2),
```

using `(u+B_w)/u >= 1` — uniform in `u`. Both factors in `ratio_lower` increase with `a` (`c_g(w)+1 = a q_w + delta_w + 1` with `q_w >= 1`, and `(L/h)^2 = (a/(a+1))^2`), and verifier [L] checks `ratio_lower(A1, w) > 1` for all `36` patterns by exact `Fraction` arithmetic from the [J] counts. Hence `ratio_w(u) > 1` for all `a >= A1`, all `u >= 3`, and every differing `w`: the MI-9 threshold part fails at `n0` for every differing pattern, i.e. `(S_a,g_a) in R_bad^cert(u)`. Since the order-1 gap is zero, MI-UM also fails at `n0`. **So MI, evaluated at the `X5(2)`-certified scale, is false in `R` for arbitrarily large `L` with fixed `d = 490`, uniformly in `u >= 3` at `B = h$.** No proof of MI in `R` from the `X5(2)` lower bound alone can exist; Theorems L and S are exactly the range that the `n0` argument can reach by those sufficient conditions. (The same caveat as in Section 7 applies: this is failure at `n0 <= C_0 N*`, not automatically failure at the true scale.)

*Letter gap (proved here; checked at `a = 2, 3` in [K]).* For `W_block(S_a)` (guard4 Lemma 4.1: variance over starts `r` of the letter-count vector of the length-`g_0 = M0` window at `r`), windows containing neither or both `P` sites have the template count vector (a length-`M0` window meets every offset mod `M0` once, and the two site swaps cancel in count); windows containing exactly one `P` site differ by `(-1,+1)` resp. `(+1,-1)`. Exactly `17` starts contain `p_1` but not `p_2` and `17` contain `p_2` but not `p_1` (intervals of `M0` starts each, overlap `M0-17`), so the mean deviation is `0` and `W_block(S_a) = (17*2 + 17*2)/h = 68/h` exactly. The letter gap is `lambda^2 * 68/h = 13328/(225h) = Theta(1/L)`, and it is `< 1/(250 sqrt L)` for all `a >= A1` (verifier [L] checks the squared integer form at `A1`; the ratio of the two sides is proportional to `sqrt(a)/(a+1)`, decreasing for `a >= 1`). Hence neither the lag route (all gaps zero) nor the letter route at its imported threshold `1/(250 sqrt L)` settles this family. This does **not** prove that the letter component of `Psi_2` accepts `(S_a,g_a)` at the true scale — only that the guard4 sufficient condition for rejection does not apply.

*What this means for the guard, and the `X5(5)` caveat (conditional, labelled).* The family refutes the statement "MI at the certified scale holds for all pairs in `R`, all `L`, all `u >= 3`, at `B = h`". It does not refute MI at the true scale `n >= C_0 N*(h,L,2^-u)`: if, hypothetically, an `X5(5)`-type upper bound `N*(h,L,2^-u) <= K h^4 u/L` held for some fixed `K`, then the threshold ratio at `n = C_0 N*` would be at least `ratio_lower(a,w)/(52500 K)` (since `n0/(C_0 N*) >= 1/(52500 K)` under that bound), which exceeds `1` for `a` large depending on `K` — so under any such fixed-`K` upper bound the family (with `a` chosen large, depending also on any proposed enlarged constant in place of `C_0`, since `ratio_lower(a,w)` is unbounded in `a`) would also fail MI at the true scale, and the `Psi_9`-via-MI route could not be repaired by enlarging `C_0` alone. No such `K` is known (`X5(5)` is OPEN, composition3), and a sufficiently large true `N*` would instead rescue the threshold. Deciding true-scale MI on this family is therefore exactly as hard as the open `N*` exponent at `B = L + M0` (Section 9). `X5(5)` itself is not decided here, in either direction.

### 6.4 `(GUARD)` and composition

`(GUARD)` for `L < h < 2L` remains **OPEN**: for pairs in `R \ R_res(u)` the `Psi_9` route (at exponent `u+2`) follows; together with the imported `L <= 11856` letter range this leaves `R_res(u)` (for `L >= 11857`) and the general off-`E_9`/off-`R` MI cases open, the strong form still needs candidate uniformity (guard3 Section 6.4, imported proof-technique gap), and true-scale MI inside `R_res(u)` is open (Section 6.3 family included). The Section 6.3 family additionally shows that the lag component has zero population gap and the letter component's population gap is `Theta(1/L)`, below the imported letter-route threshold, on those pairs; it does not show that `Psi_2` accepts them at the true scale, and it is not an `E*` member (it is not in `E_9`). No tag is upgraded; `U_aud'''` and `C = 2^4149` are unchanged (verifier [H] rechecks `125 * 2^40 < 2^4148 < 2^4149`). `X10'` remains open even under a hypothetical strong `(GUARD)`.

## 7. Certified-scale failure outside `R`: the run family

Guard3's family `g = A^m C^m` (`L = 2m`), `S = A^{m+1} C^{m+1}` (`h = 2m+2`, `d = 2`, order-1 equal) is **not** in `R`: verifier [F] checks `Delta_1(A,A) != 0` exactly at `m = 20, 50`, and for general `m >= 9` the run counts give `R_g(1;A,A) = (m-1)/(2m)` and `R_S(3;A,A) = (m-2)/(2m+2)`, unequal since `(m-2)(2m) - (m-1)(2m+2) = -4m+2 != 0` (also checked parametrically at `m = 2^3200` in [F]). Its boundary patterns `A^8 C` etc. have `c_g = c_S = 1`, `Nred = -1`. At the certified scale `n_0` with `u = 3`, the exact threshold ratio for such a pattern is `> 1` at the parametric value `m = 2^3200` (`B_w = 3202`; exact big-integer `Fraction` check in verifier [F], with the count formulas validated by brute force at `m = 20, 50`). Hence:

- MI-at-certified-scale (i.e. MI provable from the `X5(2)` lower bound `n_0` alone) **fails** for this family at sufficiently large `m`, with `d = 2`. Any uniform proof of MI must therefore use the `Delta = 0` structure to exclude `d = 2` (Section 3 does). Section 6.3 shows the exclusion of `d = 2, 3` is not enough at the certified scale: there the failure is inside `R`, at fixed `d = 490`, driven by `c_g(w)` growing linearly in `L` with `Nred_w = ±1`, not only by `B_w ~ log L` for `c_w = 1` patterns (Theorem S is finite in `L` at fixed `d`, as noted there).
- This does **not** refute `(GUARD)` or `Psi_2`: the family is outside `R` (`Delta != 0`, detected by the lag component at the true scale — direct gap `|Delta_1| >= 1/(2L)` by the run counts above, then guard4's lag Bernstein bounds; here the gap is `Theta(1/L)` — and `X5(5)` is open, so `n_0 <= C_0 N*` may be strictly below the true scale at which MI is required. The same caveat applies to the Section 6.3 family inside `R`: it refutes MI-as-provable-from-`X5(2)`, and would refute MI at the true scale only together with a matching upper bound on `N*` (`X5(5)` direction, conditional statement in Section 6.3).

## 8. Finite verifier

`python3 docs/research/verify_506_full_read_bl_mi.py` (standard library and `fractions` only; exact arithmetic; runs in about 2 s). Recorded output 2026-12-12 (session-50 continuation):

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
[ok] run family parametric m=2^3200: Delta_1(A,A)!=0 from run counts (exact big-int)
    NUMERIC-INT (16,20): matching words g=6 S=6, primitive g=0 S=0
[ok] exhaustive binary-balanced (16,20): 6+6 matching words, every match non-primitive on both sides (proper two-sided enumeration; exact)
    NUMERIC-INT finite R pair (40,44): differing 9-mers 39, all MI-9 hold at certified scale, u=3; max threshold ratio < 1/100000 (exact)
[ok] finite primitive R pair (40,44): Delta=0 all s,a,b; S distinct 39-mers; MI-9 holds for every differing w (exact)
[ok] 125*2^40 < 2^4148 < 2^4149 (U_aud''' and C=2^4149 unchanged)
[ok] template [J]: M=490, sites q1=20 (A->C), q2=37 (C->A), spacing >=17 and >=9 from ends (exact)
[ok] template [J]: mixed/swapped site neighbours; lag variations of the two sites cancel for s=1..8 (exact)
[ok] template [J]: marker K=Q[54:78] occurs in QQ and QPQ exactly at aligned starts (exact)
    NUMERIC-INT template: M=490, differing-per-block patterns=36, Dmax=1, min fq on delta patterns=2
[ok] template [J]: delta_w patterns nonempty, |delta_w|<=1, fq[w]>=1 on every delta pattern (dictionary segment, exact)
[ok] small instances a=2,3 [K]: Delta=0, 9-mer formulas, distinct (L-1)-mers, marker/P uniqueness, W_block=68/h (exact)
    NUMERIC-INT parametric family: A1=502843320, L(A1) digits=12, min ratio_lower numerator/denominator digits=19/18, ratio_lower>1 exact
[ok] parametric a>=A1 [L]: every differing w has cg>1000, uniform-in-u certified threshold ratio>1; (LARGE) fails; letter gap below 1/(250 sqrt L) (exact)
OK: all MI checks passed
```

The computations are evidence for the finite instances only, except where a parametric formula is the whole content of a claim (the run-family ratio and `Delta_1` at `m = 2^3200`, whose count formulas are brute-force validated at `m = 20, 50`; and the Section 6.3 family, whose template properties are finite checks [J], whose instances at `a = 2, 3` are brute-force validated [K], and whose all-`a` count formulas and ratio bound are proved in Section 6.3 with the `A1` arithmetic checked in [L]); the remaining all-parameter statements are the proofs in Sections 2-5. The exhaustive `(16,20)` search is over binary balanced words only and is **not** a proof that `R` is empty in general (Section 6.2).

## 9. Limitations and recommended next packet

- MI at the true scale is proved in `R` only outside `R_res(u)` (Sections 4-5). Inside `R_res(u)` true-scale MI is **OPEN**. The residual is nonempty at arbitrarily large `L` in the strong certified sense of Section 6.3 (`R_bad^cert(u)`), but membership there decides only the certified scale: for the Section 6.3 family, true-scale MI is open, exactly because the gap between `n0` and `C_0 N*` is uncontrolled (`X5(5)` open).
- Theorem S at fixed `d, u` covers only `L <= 2^{Bmax}` for `c = 1` patterns; the Section 6.3 family shows this finiteness is not an artifact at the certified scale (its patterns have `c_g` growing linearly in `L` with `Nred = ±1`). No absolute-constant MI for all `L` in `R` at the certified scale is claimed — Section 6.3 refutes it — and no true-scale uniformity in `R_res(u)` is claimed either.
- Certified-scale failures (Sections 6.3 and 7) do not refute MI at the true `N*` scale (`X5(5)` open) and do not refute `(GUARD)`. For the Section 6.3 family specifically, the lag population gaps are zero and the letter population gap is exactly `lambda^2 * 68/h`, below the imported letter-route threshold for `a >= A1`; whether the letter component of `Psi_2` nevertheless rejects it at the true scale is **not** decided here.
- `L <= 17` is imported from guard3 Proposition 3.3; `Psi_2` weak soundness for `L <= 11856` is imported from the guard4 repair (Section 2.4 of the audit, Theorem S/Corollary 6.4 of the repair). The strong form of `(GUARD)` (uniformity over `g`) is untouched, as is `E*` emptiness for `L >= 11857` (the Section 6.3 family is not in `E_9`).
- Recommended next packets: (i) independent audit of Sections 2-7, in particular the Section 6.3 per-block attribution, the marker/`C_506` recovery argument, and the [J]-[L] template arithmetic; (ii) decide the true-scale status of the Section 6.3 family — an `X5(5)`-type upper bound `N*(L+M0, L, 2^-u) <= K (L+M0)^4 u / L` for fixed gap `M0` would, by the conditional computation in Section 6.3, refute true-scale MI there for `a` large depending on `K`, while a stronger lower bound on `N*` at adjacent lengths could instead rescue the threshold; equivalently, analyse the `Psi_2` letter component exactly on this family at scale `n ~ N*`; (iii) the `N*` exponent at `B = L + d` for fixed `d` (`X5(5)` direction generally).

## Ledger

- **Question.** Packet `mi`: decide the missing inequality MI (guard3-fixed Section 3.2) in the remaining case for `L < h < 2L` — off `E_9`, order-1 equal, all read-boundary lag gaps zero — for all `L`, uniformly in `B >= L`, `0 < delta <= 1/8`, at exactly `eps = 1/20`; either prove MI there (sharper gap, sharper `N*` bound, or structural impossibility past `L = 11856`), or give a certified counterexample family and its consequence for the guard, or state the proved range exactly and keep the rest open.
- **Result.** **MI decided at the certified scale (false in `R` for arbitrarily large `L`); MI at the true scale in the residual `R_res(u)` remains OPEN; `(GUARD)` remains OPEN.** Proved here: divisibility in `R` (Lemma D); `d = 2, 3` impossible in `R` for primitive `S` (period transfer), so `d >= 4` in `R`; MI-9 for every differing pattern under the explicit large-`d` condition (LARGE) (Theorem L, constant `4` via `B >= h`); MI-9 for small-count patterns `c <= 1000` under the sharpened threshold condition (Theorem S; e.g. `c = 1, d = 4, u = 3` covers `L <= 2^12561`, finite only). New in this continuation: the exact residual classes `R_res(u)` (true scale) and `R_bad^cert(u)` (certified scale) of Section 6.1, with `R_bad^cert(u) subset R_res(u)`; and an explicit template family `(S_a, g_a) in R` for every block count `a >= 2` (fixed `d = M0 = 490`, `g_0 = M0`) which for every `a >= A1 = 502843320` lies in `R_res(u) ∩ R_bad^cert(u)` for all `u >= 3` — i.e. MI fails at the `X5(2)`-certified scale `n0` at `B = h` at every differing pattern, uniformly in `u`, with letter gap exactly `lambda^2 * 68/h`. This refutes MI-at-certified-scale in `R` and shows no proof of MI in `R` from `X5(2)` alone can work uniformly in `L`; it does not refute true-scale MI or `(GUARD)` (`X5(5)` open; conditional consequence in Section 6.3). `R` is also nonempty at small size by the verified `(40,44)` instance (MI holds there). Guard3's run family remains the `d = 2` certified failure outside `R`. Tags 7, 8, 11, `U_aud'''`, `C = 2^4149` unchanged.
- **Epistemic class.** Proved structural lemmas, a proved true-scale MI theorem outside an explicit residual with explicit constants, and a proved parametric certified-scale counterexample family in `R` (finite template properties checked exactly in verifier [J], instances `a = 2, 3` brute-force checked in [K], all-`a` count formulas proved in Section 6.3 with the threshold arithmetic checked parametrically in [L]); the true-scale residual explicitly OPEN. Unaudited research note, no Lean, no milestone claim.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; Definition P with Definition V; audited `X5` items 1-4 (in particular `X5(2)` with `c_B = 1/52500`); guard3-fixed `Psi_9`/MI/Proposition 3.3, guard4 `Psi_2`/`Delta`, and the guard4-repair `L <= 11856` letter range, each at its audited scope. No `X5(5)` assumption anywhere (the Section 6.3 conditional remark is labelled hypothetical).
- **Evidence.** Proofs in Sections 2-7; `verify_506_full_read_bl_mi.py` recorded in Section 8 (exact checks: ratio identity, exponent constants, `Bmax` thresholds, `d = 2, 3` finite patterns, the `(18,24)` period-6 `Delta = 0` pair and the `(40,44)` primitive pair with MI holding, run-family `Delta != 0` and parametric ratio `> 1` at `m = 2^3200`, exhaustive binary-balanced `(16,20)` search, template [J] spacing/lag-cancellation/marker/9-mer data, small instances `a = 2, 3` [K] including distinct `(L-1)`-mers and `W_block = 68/h`, and parametric certified failure at `a = A1` [L] including (LARGE) failure and the letter-gap inequality).
- **Failed approaches.** Crude universal MI from `X5(2)` (factor `L`, imported failure rechecked in Section 7); an `F_w`-growing gap lemma (guard3 Section 3.4, imported counterfamily); small-count MI for all `L` at fixed `d` (threshold `B_w <= Bmax` is finite, Section 5); exhaustive/structured search for a primitive member of `R` at small sizes (only periodic examples at `(16,20)`/`(18,24)`, verifier [E][G] — evidence, not emptiness); closing the off-`E_9` case by `E*`-emptiness alone (guard4 repair); single-defect periodic-background gadgets (defect lag contribution does not scale with block count, forcing periodicity — Section 6.3 preamble); two sites with identical neighbourhoods and opposite orientations (lag *and* 9-mer variations cancel, landing in `E_9` — Section 6.3 preamble); exact repetition of a finite pair (non-primitive `S`); the session-49 counting heuristic for typical pairs (withdrawn as unproved in Section 6.2, superseded by the explicit family).
- **Recommended next packet.** (i) Independent audit of Sections 2-7 (priority: Section 6.3 attribution and `C_506` recovery, [J]-[L] arithmetic). (ii) True-scale status of the Section 6.3 family: an `X5(5)`-type upper bound at adjacent lengths `B = L+M0` would refute true-scale MI there (Section 6.3 conditional computation, `a` depending on the hypothetical constant); a stronger adjacent-length lower bound on `N*` could rescue it; alternatively analyse the `Psi_2` letter component exactly on the family at `n ~ N*` (its population letter gap is `Theta(1/L)` with `W_block = 68/h` exactly). (iii) `E*` emptiness for `L >= 11857` (untouched by this packet; the family is not in `E_9`).
- **Branch and commit.** `research/506-s49-mi-20261212` (session-50 continuation commits on top of session-49 head `e4bc4bc5`; history not rewritten), based on `origin/optimal-noisy` at `69d374ad`; this note and `verify_506_full_read_bl_mi.py` are committed on it (signed) and pushed to origin. Not merged.

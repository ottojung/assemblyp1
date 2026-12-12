# A studentized length guard `Psi_3` for `L < h < 2L`: proved completeness without an empirical-Bernstein import, weak soundness under an explicit studentized `MI*` replacing `MI`, unconditional rejection of the `S_a = Q^aP` family at the true scale, and `(GUARD)` still open off the stated class (#506 milestone 2)

Status: **research note, UNAUDITED. Proved here (modulo the named imported inputs of Section 1.3, at their stated scopes):** a deterministic worst-case `O(nL)` guard `Psi_3` (Section 2: `Psi_2` at exponent `u+1`, plus studentized full and colour-0 linear 9-mer components active for `L >= 11857`) with **unconditional completeness** at its gate (Theorem C3, Section 3; the empirical-Bernstein step is proved here by a peeling argument, Lemma EB, not imported); **weak soundness** (`Pr <= 2^-u` at `n >= 2^48 N*(B,L,2^-u)`) whenever one of five explicit cases holds (Theorem S3, Section 6: the imported `Psi_2` cases on `E_9 \ E*`, under `MI`, and under a large letter gap, plus the two new studentized cases under the explicit condition `MI*` of Section 4); `MI*` implied at that scale by the explicit variance/frequency bounds of Proposition 5.3; and **unconditional rejection of the family `S_a = Q^a P`, `g_a = Q^{a-1}P` at the true scale for every `a >= 2`** (Corollary 6.2), where `Psi_2`'s verdict was open for `a > A_rej(u)` and `MI` fails at the certified scale for `a >= A1`. **Not proved:** `MI*` for arbitrary pairs, emptiness of `E*` for `L >= 11857`, and `(GUARD)` — studentizing does **not** remove the `E*` hypothesis (Section 7.1) and removes `MI` only on the `MI*` class (Section 7.2). `(GUARD)` for `L < h < 2L` remains **OPEN** outside the classes of Theorem S3; the exact remaining class is stated in Section 7.3. No Lean, no milestone claim, no general lower bound. Exactly `eps = 1/20`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Sources used, at their audited statements unless flagged:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
[composition3-promise-506.md](composition3-promise-506.md) (Definition P/V, `C_506`, `N*`, `X5` items 1-4; audited);
[full-read-bl-mi-truescale-506.md](full-read-bl-mi-truescale-506.md) on this branch's base (the family, `Psi*` for the single pattern `w*`; **unaudited — every input used here is re-derived in Section 6 / verifier [B][F], and the `Psi*` completeness route there is not used**);
[full-read-bl-mi-506.md](full-read-bl-mi-506.md) on this branch's base (the family in `R`; **unaudited — used only for context in Section 6.1, never load-bearing for a proved claim here**);
`docs/research/full-read-bl-guard3-506.md` on `origin/optimal-noisy` at `ec1642b0` (re-audited; `Psi_9` Definition 2.0, Lemma 3.1 variance bounds, Lemma 3.2 gaps, Theorem G1c, the exact `MI` of its Section 3.2, Corollary 3.4c conversion);
`docs/research/full-read-bl-guard4-506.md` on `origin/optimal-noisy` at `ec1642b0` (re-audited, Section 5.1 textual repair applied; `Psi_2` Definition 2.0, Lemma 2.2 cost, Theorem C completeness, Theorem S weak soundness off `E*` (unconditional on `E_9 \ E*`, conditional on `MI` off `E_9`), Lemma 4.1 `W_block >= 1/h`, Lemma 6.3 letter route, Corollary 6.4 unconditional range `L <= 11856`).
Files on `origin/optimal-noisy` not on this branch's base are cited in code spans, not as links.

Companion finite verifier:
[`verify_506_full_read_bl_guard5.py`](verify_506_full_read_bl_guard5.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 9.

Labels: **proved** (argument here, modulo clearly named imported inputs), **conditional** (hypothesis stated in the same sentence), **imported** (proved in a named note at its stated scope), **verified finite** (exact bounded computation, evidence only unless it is the whole content of a realisable witness), **open**, **heuristic** (labelled, not used in any proved claim).

## 0. Result

Notation: `u >= 3` integer (`delta = 2^-u`), `L_w = u + 8 + B_w` with `B_w = ceil(log2(2/F_w))`, `F_w = c_9(w;g)/L`, `M = L - 8`, `m0 = ceil(M/9)`. `Psi_2` is the guard4 guard; `E_9`, `E*`, `Delta`, `MI`, `gap_full` are guard4/guard3 definitions (Section 1.2). Constants: gate `10^7 L(u + 1 + ceil(log2 L) + 1)`, `C_G = 4*10^7`, `C_0^{(3)} = 2^48` (general `delta`: `2^54`).

- **The guard `Psi_3` (Section 2).** `Psi_2` at exponent `u+1`, plus (only when `L >= 11857`) two studentized linear-9-mer components STUF (full statistic `T_w`) and STU0 (colour-0 statistic `T_w^(0)`): for each `w in supp_9(g)`, reject iff `|Tbar_w - F_w| > sqrt(20 Vhat_w L_w/n) + 20 L_w/n`, where `Vhat_w` is the empirical variance of the per-read statistic. Deterministic, needs neither `h` nor `B`, worst-case `O(nL)` for `n >= 1` (Lemma 2.2; the per-read tensor cost `O(4^9)` is absorbed by `L >= 11857`, verifier [G]).
- **Completeness, unconditional (Theorem C3, Section 3).** If `|S| = L`, `g` a rotation of `S`, `n >= 10^7 L(u + 1 + ceil(log2 L) + 1)` (hence `n >= 4*10^7 L(u + ln L)`), then `Pr[Psi_3 accepts] >= 1 - 2^-u`. The studentized components are proved complete for *every* bounded per-read statistic by Lemma EB (peeling proof here; no Maurer–Pontil import): per pattern failure `<= 3 exp(-L_w)`, summed over `supp_9(g)` with `sum F_w = 1` to `<= 2^{-(u+5)}` per component. `Psi_2(u+1)` contributes `<= 2^{-(u+1)}` (imported Theorem C at `u+1`).
- **Weak soundness on explicit cases (Theorem S3, Section 6).** At `n >= 2^48 N*(B,L,2^-u)`, `B >= h`, `L < h < 2L`, `Psi_3` rejects a fixed `g` with probability `>= 1 - 2^-u` if any of: (i) `E_9` and not `E*`; (ii) not `E_9` and `MI` at exponent `u+3`; (iii) `gap_full >= 1/(250 sqrt(L))`; (iv) `MI*_F(w)` for some differing `w`; (v) `MI*_0(w)` for some differing `w` — where `MI*` (Section 4) is `n >= 10000 sigma_w^2 L_w/gap_w^2` and `n >= 1000 L_w/gap_w` with `sigma_w^2` the *true* per-read variance under `S` (full resp. colour-0). Cases (i)-(iii) are imported guard4 at `u+1` (scale shift by monotonicity + imported `X2'(c)`, Section 1.3); cases (iv)-(v) are Lemma 4.1 (proved here, Bernstein events A1/A2 with exponents `>= 200 L_w` and `>= 70 L_w`, verifier [D]). For `L <= 11856`, case (iii) always holds (imported Corollary 6.4), so `Psi_3` is a weak `(GUARD)` there exactly as `Psi_2` was.
- **`MI*` from population bounds (Proposition 5.3).** At the same scale, `MI*_F(w)` (resp. `MI*_0(w)`) holds whenever `w` differs, `F_w >= 1/512` (so `B_w <= 10`, `L_w <= u + 18`), and `sigma_w^2 <= 51/L` (resp. `<= 20/L`): the `X5(2)` certified scale `n >= 2^48 L^3 u/52500` dominates both `MI*` inequalities using only `gap_w >= 1/(Lh) >= 1/(2L^2)` (integrality, proved here) — exact integer checks in verifier [E], with margin `>= 375` in the displayed constant comparison.
- **The `S_a` family rejected unconditionally at the true scale (Corollary 6.2).** For every `a >= 2`, `u >= 3`, `B >= h_a`, at `n >= 2^48 N*(B,L_a,2^-u)`: `Pr[Psi_3 rejects g_a under S_a] >= 1 - 2^-u` and `Pr[Psi_3 accepts g_a under g_a] >= 1 - 2^-u` at the completeness gate. Via `w* = AACCCCCAC`: `B_{w*} = 9`, `gap = 1/(490 a (a+1))`, `sigma_F^2 <= 51/L` (conditional bound `<= 50/L` by overlapping-pair covariances, Lemma 5.1, handling the overlap obstruction by absolute values over `|t| <= 8` pairs only; mean-part range `<= 7`), `sigma_0^2 <= 5/L <= 20/L` (colour-0 conditional bound Lemma 5.2; mean-part range `<= 12` by residue counting). For `a <= 24` (`L <= 11856`) rejection already follows from case (iii); for `a >= 25` from `MI*`. This closes the family for `Psi_3` at *every* `a`, where `Psi_2` was proved to reject only for `a <= A_rej(u)` and straddled for `a >= A1`.
- **Studentizing does not remove `E*`; it weakens `MI` to `MI*` only where the true variance is small (Section 7).** On `E_9` every `gap_w = 0`, `MI*` is impossible, and by Lemma EB the studentized components *accept* w.h.p. (their mean equals `F_w`): rejection on `E_9 \ E*` still comes solely from `Psi_2`'s lag/letter components, and `E*`-emptiness for `L >= 11857` is still needed and still open. Off `E_9`, `MI*` replaces the `Psi_9` variance proxy `200(f_w + 1/L)` (guard3 Lemma 3.1(2), Theta(`f_w`)) by the true `sigma_w^2` (Theta(`1/L`) on the family despite `f_w ~ 1/490`); `MI*` is proved to hold on the family and under Proposition 5.3's bounds, but **not** for arbitrary pairs — the mean-part variances `Var(N_w/M)` and `Var(N_{c0}/m0)` cannot be bounded by `O(1/L)` from `f_w` alone (Section 7.2). `(GUARD)` remains **OPEN** on the exact class of Section 7.3; no tag is upgraded.

## 1. Setting and imported inputs

### 1.1 Read law, `N*`, yardstick

As in guard3/guard4/composition3 (imported): `eps = 1/20`, `K` diagonal `19/20`, off `1/60`; `lambda = 14/15`; `M = K^{-1}` diagonal `59/56`, off `-1/56`; `alpha = 59/56`. `S in C_506(L)` primitive circular with singleton own-length `L`-spectrum fibre, `h = |S|`; reads are `n` iid uniform-start oriented length-`L` windows through `K^{⊗L}`. `N*(B,L,delta)` is the minimax requirement with comparator knowing `B` not `h` (composition3 Definition P). Per-read linear 9-mer statistics (guard3): for a 9-mer `w`, `Z_x = prod_{j=0}^8 M(w_j, Y_{x+j})`, full `T_w = (1/M) sum_{x=0}^{M-1} Z_x` (`M = L-8`), colour-0 `T_w^(0) = (1/m0) sum_{x in c0} Z_x` (`c0 = {x < M : x = 0 mod 9}`, `m0 = |c0| = ceil(M/9)`). Both are unbiased for the cyclic frequency `f_w = c_9(w;S)/h` under any truth: `E[Z_x | clean window] = 1[window_x = w]`, and as the start `r` is uniform, each placement `r+x` is uniform on `Z_h`. Each `Z_x` lies in `[-(1/56)(59/56)^8, (59/56)^9] subset [-1, 17/10]` (verifier [A]), hence so do the averages, and with `mu = f_w in [0,1]`, `|T - mu| <= 3` (crude bound used throughout; `27/10 < 3`, verifier [A]).

### 1.2 `Psi_9`, `Psi_2`, `E_9`, `E*`, `MI`, lag/letter gaps

`Psi_9` (guard3 Definition 2.0): UM test `tau_1^2 = Lambda_1 u/(nL)`, `Lambda_1 = 256`; LIN9 test `tau_w^2 = Lambda_9 (F_w + 1/L)(u + B_w)/n` on `supp_9(g)`, `Lambda_9 = 10^4`, `B_w = ceil(log2(2/F_w))`, gate `n >= 10^6 L(u + ln L)`. `E_9(S,g)`: `L < h < 2L`, all order-1 and order-9 cyclic frequencies of `S,g` equal. `Psi_2` (guard4 Definition 2.0): `Psi_9` at `u+2`, letter median-of-means (`G = 6u+13`, `tau_L^2 = 49L^2u/n` around `29L/300`), lag component (`s = 1..8`, all letter pairs, `tau_lag^2 = 64u/n` around `R_g(s;b,a)`), gate `n >= 10^7 L(u + ceil(log2 L) + 1)`. Lag gaps `Delta_{s,a,b}(S,g) = R_S(g_0+s;b,a) - R_g(s;b,a)`, `g_0 = h-L` (guard4 Section 4.2). Letter gap `gap_full = lambda^2 [W_block(S) + L^2 sum_a (p_a(S)-p_a(g))^2] >= lambda^2 W_block(S)` (guard4 Section 4.1). `E* = {E_9 and Delta = 0 all s,a,b and lambda^2 W_block(S) < 1/(250 sqrt(L))}` (guard4 Section 0). `MI` at exponent `u'` (guard3 Section 3.2): for a differing letter `a`, `MI-UM(a)`; for a differing `w in supp_9(g)`, `MI-9(w)`: `tau_w <= gap_w/2` and `n (gap_w/2)^2 / (400(f_w+1/L) + (2/3)(17/10)(gap_w/2)) >= (u'+1) ln 2`, with `gap_w = |f_w - F_w|`.

### 1.3 Imported inputs (exact scopes used)

- (I1) `X5`: monotonicity of `N*` in `B`; `N*(B,L,2^-u) >= B^4 u/(52500 L)` for `B > L`, `u >= 3` (`c_B = 1/52500`); `N*(L,L,delta) >= 10^-8 L(t + ln L)`, `t = log2(1/delta)` (composition3, audited; restated in guard3 Section 1.1).
- (I2) Standard Bernstein, in the forms used in guard3/truescale Section 1.1: if `|X_i - mu| <= Bnd`, `Var <= sig2`, then `Pr[|avg - mu| >= sqrt(2 sig2 t/n) + Bnd t/(3n)] <= 2 exp(-t)`; one-sided form for `Y_i` with `|Y_i - EY| <= Mnd`: `Pr[avgY - EY >= d] <= exp(-n d^2/(2 VarY + (2/3) Mnd d))`, and the lower-tail analogue. No other concentration import is used; Lemma EB is proved from (I2) here.
- (I3) Guard3 Lemma 3.1(2) ingredients for `E[Z_x^2 | clean]`: `<= (3307/3136)^9 < 17/10` if the clean window is `w`, `<= (59/3136)(3307/3136)^8 <= 3/50` otherwise (re-derived as exact constants in verifier [A]); Lemma 3.1(2) itself (`Var(T_w) <= 200(f_w+1/L)`) is **not** used for `Psi_3`'s new components (it is the loose proxy `MI*` replaces), only through imported `Psi_9` inside `Psi_2`.
- (I4) Guard3 Theorem G1c (completeness unconditional; weak soundness off `E_9` conditional on `MI`), guard3 Lemma 3.2(3) is **not** needed (Section 5.3 uses only `gap >= 1/(Lh)`), guard3 Corollary 3.4c conversion (`u = ceil(log2(1/delta)) + 2`, shift factor `25`).
- (I5) Guard4 Theorem C (`Psi_2` completeness at its gate, statement at any exponent `>= 3`), Theorem S (weak soundness: unconditional on `E_9 \ E*`; conditional on `MI` off `E_9`; letter route Lemma 6.3 when `gap_full >= 1/(250 sqrt(L))`), Lemma 4.1 (`W_block(S) >= 1/h` for primitive `S`, `L < h`), Corollary 6.4 (`E*` empty and letter route unconditional for `L <= 11856`), Lemma 2.2 (`Psi_2` cost `O(nL)`), Remark 3.1 (gate `<= 3*10^7 L(u + ln L)`).
- (I6) Shift `N*(B,L,2^{-(u+2)}) <= 5 N*(B,L,2^-u)` for `u >= 3` (composition3 `X2'(c)`, via guard3). By monotonicity in `delta`, `N*(2^{-(u+1)}) <= N*(2^{-(u+2)}) <= 5 N*(2^-u)`. Hence `Psi_2` at exponent `u+1` (which by guard4 Section 6.1 needs scale `5*2^40 N*(2^{-(u+1)})`) is covered by `n >= 25*2^40 N*(2^-u)`, and `2^48 >= 25*2^40` (verifier [G]).
- (I7) Distinct cyclic `(L-1)`-mers imply a singleton own-length `L`-spectrum fibre (guard3 Proposition 5.1 argument, via guard4 Section 5.1); every primitive length-`L` word has singleton own-length spectrum fibre (guard4 Section 5.1, imported lemma). Used only for the family membership in Section 6.1.
- (I8) General `delta`: Section 8 follows (I4)'s conversion with the constants replaced (`C = 2^54`, gate `C_G = 4*10^7`); no other noise rate is considered.

## 2. The guard `Psi_3`

Fix `L >= 18`, `u >= 3`. Constants: `C_G^{(3)} = 4*10^7` (coarser gate form), implemented gate `n >= 10^7 L(u + 1 + ceil(log2 L) + 1)`, `C_0^{(3)} = 2^48`.

**Definition 2.0 (`Psi_3`).** Input reads `Y_1..Y_n`, candidate `g` (`|g| = L`), exponent `u`.
1. *Gate.* If `n < 10^7 L(u + 1 + ceil(log2 L) + 1)`, reject.
2. *`Psi_2` component.* Run guard4's `Psi_2` at exponent `u+1` (its gate is exactly step 1). Reject if it rejects.
3. *Studentized components (only if `L >= 11857`).* For `type in {F, 0}` and each `w in supp_9(g)`, let `X_i^(type)` be the per-read statistics `T_w(Y_i)` (full, all positions `x = 0..M-1`) resp. `T_w^(0)(Y_i)` (colour-0, positions `x in c0`). Let `Xbar`, `Vhat = (1/n) sum_i (X_i - Xbar)^2`, `L_w = u + 8 + B_w`. Reject iff for some `w` of either type,
   ```
   |Xbar_w - F_w| > sqrt(20 Vhat_w L_w/n) + 20 L_w/n        (exact rational compare, below).
   ```
   If `L < 11857` this step is vacuous (`Psi_3 = Psi_2(u+1)` there).
Accept iff all components accept. The test uses only `L, u, g` and the reads — neither `h` nor `B`.

Exact comparison: with scaled integers `S_i = sum_x prod_j N(w_j, Y_{i,x+j})` (`N = 56M`, diagonal `59`, off `-1`), `X_i = S_i/(m 56^9)` (`m = M` resp. `m0`), `F_w` rational, `Vhat` rational; `D <= sqrt(A) + Bfloor` with rational `A, Bfloor >= 0` is equivalent to `D <= Bfloor or (D - Bfloor)^2 <= A`, all exact rational arithmetic.

**Lemma 2.2 (cost; proved here modulo imported `Psi_2` cost).** *`Psi_3` is deterministic and worst-case `O(nL)` word-RAM for every `n >= 1`.*

*Proof.* Below the gate: `O(L)` to read `g` plus `O(1)` compares, and `L <= nL` for `n >= 1`. Above the gate: `Psi_2(u+1)` costs `O(nL)` (imported Lemma 2.2 at exponent `u+1`; its internal gate is step 1). For the studentized steps (active only if `L >= 11857`): per read, form the dense observed-9-mer count array (full: over `M` windows; colour-0: over `m0` windows) in `O(L + 4^9)`, then apply `N^{⊗9}` mode-wise (9 modes, each `4 * 4^9` integer multiply-adds, total `<= 36 * 4^9` per tensor). Two tensors per read: `O(L + 4^9)` operations per read. Since `4^9 = 262144 <= 23L` for `L >= 11857` (verifier [G]), this is `O(L)` per read with an absolute constant (`<= 72 * 23` tensor operations per unit `L`, still `O(nL)`). Integer sizes: counts `<= L`; after each mode magnitudes multiply by at most `59`; final per-read numerators `|S_i| <= 59^9 L`; aggregates `|sum S_i| <= 59^9 n L` and `sum S_i^2 <= n (59^9 L)^2` — `O(log(nL))` bits plus an additive constant (`59^18 < 2^107`), i.e. `O(1)` bounded words per operation in the same convention as guard3/guard4 Lemma 2.2. Extracting the `<= L` support values per read is `O(L)`; accumulators are `O(L)` integers. Candidate preprocessing (`supp_9(g)`, `F_w`, `B_w` via bit-length) is `O(L log L)` word operations, absorbed above the gate since `n >= 10^7 L >= log L`. Threshold comparisons: `O(L)` exact rational compares once, absorbed. `[]`

Remark: the tensor-per-read cost is why the studentized steps are switched off for `L < 11857`: there `4^9 >> L` and `Psi_2` alone already gives unconditional weak soundness (Corollary 6.4, imported). Switching is by known `L` only.

## 3. Completeness: an elementary empirical-Bernstein peeling lemma

**Lemma EB (proved here from (I2)).** *Let `X_1..X_n` be iid with `|X_i - mu| <= 3`, `sig2 = Var(X_1)`, `Xbar` their mean, `Vhat = (1/n) sum (X_i - Xbar)^2`. For any `Lw >= 1`, with `tau = sqrt(20 Vhat Lw/n) + 20 Lw/n`,*
```
Pr[ |Xbar - mu| > tau ] <= 3 exp(-Lw).
```

*Proof.* Let `avgSq = (1/n) sum (X_i - mu)^2`, so `Vhat = avgSq - (Xbar-mu)^2` and `sig2 <= 9`. Event E1 (Bernstein (I2) at `t = Lw`, centred bound `3`): `|Xbar - mu| <= sqrt(2 sig2 Lw/n) + Lw/n`, failure `<= 2 exp(-Lw)`. Event E2: `avgSq >= sig2/2`. For `Y_i = (X_i-mu)^2 in [0,9]`: `Var(Y) <= E[(X-mu)^4] <= 9 sig2` (since `(X-mu)^2 <= 9`), `|Y - sig2| <= 9`; lower-tail Bernstein at deviation `sig2/2` has exponent `>= n (sig2/2)^2 / (18 sig2 + 3 sig2) = n sig2/84` (denominator `2*9 sig2 + (2/3)*9*(sig2/2) = 21 sig2`; verifier [C]). If `sig2 = 0`, E2 holds a.s.

*Small regime* `n sig2 < 84 Lw`: on E1, `|dev| <= sqrt(2 sig2 Lw/n) + Lw/n < (sqrt(168) + 1) Lw/n <= 14 Lw/n <= tau` (floor term; `sqrt(168) <= 13`, verifier [C]).

*Large regime* `n sig2 >= 84 Lw`: E2 fails with probability `<= exp(-Lw)` (exponent `>= Lw`). On E1: `|dev| <= sig2 (sqrt(2/84) + 1/84) <= sig2 (1/6 + 1/84) = 5 sig2/28` (first term `= sig2 sqrt(2 Lw/(n sig2)) <= sig2/sqrt(42) <= sig2/6`), so `dev^2 <= (25/784) sig2^2 <= (225/784) sig2` (using `sig2 <= 9`), and `Vhat >= sig2/2 - dev^2 >= (167/784) sig2 >= sig2/5`. Hence `tau >= sqrt(20 (sig2/5) Lw/n) = 2 sqrt(sig2 Lw/n)`. On E1 also `|dev| <= (sqrt(2) + 1/sqrt(84)) sqrt(sig2 Lw/n) <= (71/50 + 1/9) sqrt(sig2 Lw/n) = (689/450) sqrt(sig2 Lw/n) < 2 sqrt(sig2 Lw/n) <= tau` (`sqrt(2) <= 71/50`, `1/sqrt(84) <= 1/9`; verifier [C]).

In both regimes `|dev| > tau` implies `E1^c`, plus `E2^c` in the large regime: probability `<= 3 exp(-Lw)`. `[]`

Note: Lemma EB uses only boundedness and `mu` — not disjointness of windows. It therefore applies to both the full statistic (overlapping windows, covariances irrelevant for completeness) and the colour-0 statistic, and to any truth with `f_w = F_w` (in particular on `E_9`, Section 7.1). This is the repair of the truescale note's conditional Maurer–Pontil route: the constants `20` (in place of `2`) and `20 Lw/n` (in place of `7 kappa/(n-1)`) are chosen exactly so that the peeling proof above closes.

**Theorem C3 (completeness; proved here modulo imported `Psi_2`).** *For `L >= 18`, `u >= 3`, if `S in C_506` with `|S| = L`, `g` a rotation of `S`, and `n >= 10^7 L(u + 1 + ceil(log2 L) + 1)`, then `Pr[Psi_3 accepts g] >= 1 - 2^-u`. In particular `n >= 4*10^7 L(u + ln L)` suffices.*

*Proof.* `Psi_2` at `u+1`: failure `<= 2^{-(u+1)}` (imported Theorem C at exponent `u+1`, gate exactly the hypothesis). Each studentized component (if active): under `|S| = L`, `mu_w = f_w = F_w(g)` for both statistic types (Section 1.1). Lemma EB per `w` with `Lw = u + 8 + B_w`: failure `<= 3 exp(-Lw) <= 3 * 2^{-Lw}` (`e >= 2`, verifier [A]). Since `2^{-B_w} <= F_w/2` and `sum_{supp} F_w = 1`, the union over `w` is `<= 3 * 2^{-(u+8)} * (1/2) = 3 * 2^{-(u+9)} <= 2^{-(u+5)}` (verifier [C]). Total failure `<= 2^{-(u+1)} + 2 * 2^{-(u+5)} <= 2^-u`. The coarser gate: imported Remark 3.1 gives gate`(u+1) <= 3*10^7 L(u + 1 + ln L) <= 4*10^7 L(u + ln L)` since `3(u+1) <= 4u` for `u >= 3` and `ln L >= 0` (verifier [G]). `[]`

## 4. Studentized soundness conditional on `MI*`

Fix a type (`F` or `0`), a pattern `w in supp_9(g)` with `gap = |f_w - F_w| > 0`, `sig2 = Var_S(X_1^(type))`, `Lw = u + 8 + B_w`.

**Definition (`MI*_type(w)`).** The conjunction
```
(ST1)  n >= 10000 * sig2 * Lw / gap^2,     (ST2)  n >= 1000 * Lw / gap.
```

**Lemma 4.1 (proved here from (I2)).** *If `MI*_type(w)` holds at the given `n`, then `Pr_S[that studentized component rejects g] >= 1 - 2^{-(u+1)}`.*

*Proof.* Let `mu = f_w`, `Xbar`, `Vhat`, `avgSq` as in Lemma EB (`|X-mu| <= 3`), `Vallow = n gap^2/(1280 Lw)`.
Event A1: `|Xbar - mu| <= gap/2`. Bernstein exponent `= n (gap/2)^2 / (2 sig2 + (2/3)*3*(gap/2)) = n gap^2/(8 sig2 + 4 gap) >= Lw / (8/10000 + 4/1000) >= 200 Lw` by (ST1),(ST2) (verifier [D]); failure `<= 2 exp(-200 Lw) <= 2^{-(u+2)}` (`Lw >= u + 9`).
Event A2: `avgSq <= Vallow`. With `Y = (X-mu)^2`: `Var(Y) <= 9 sig2`, range `<= 9`. By (ST1), `sig2 <= n gap^2/(10000 Lw) = (1280/10000) Vallow <= Vallow/7`. Deviation `Vallow - sig2 >= 6 Vallow/7`; exponent `>= n Vallow * (2/21) >= (2/21) * (1000^2 Lw/1280) >= 70 Lw` by (ST2) (`n Vallow = (n gap)^2/(1280 Lw) >= 1000^2 Lw/1280`; coefficient `2/21` and bound `>= 70`, verifier [D]); failure `<= exp(-70 Lw) <= 2^{-(u+2)}`.
On `A1 ∩ A2`: `Vhat <= avgSq <= Vallow`, so the threshold is `<= sqrt(20 Vallow Lw/n) + 20 Lw/n = gap/8 + 20 Lw/n <= gap/8 + gap/50` (first: `20/1280 = 1/64 = (1/8)^2`; second by (ST2): `Lw/n <= gap/1000`). And `|Xbar - F_w| >= gap - |Xbar - mu| >= gap/2 > gap/8 + gap/50`. Hence rejection. Total failure `<= 2^{-(u+1)}`. `[]`

Remark: no lower bound on `sig2` is used in Lemma 4.1 (event A2 is formulated against `Vallow`, not `2 sig2`) — this is why the overlapping-window lower-bound obstruction for the full statistic (truescale Section 6.2) does not arise. What is needed is an *upper* bound on `sig2`, addressed next.

## 5. Variance bounds and `MI*` from the certified scale

Write `W` for the clean length-`L` window of a read (uniform start `r`), `Z_x` for the placement products of Section 1.1. Given `W`, `E[Z_x | W] = 1[window_x = w]`. For the full statistic `E[T_w | W] = N_w(W)/M` with `N_w(W) = #{x in [0,M) : window_{r+x} = w}`; for colour-0 `E[T_w^(0) | W] = N_{c0}(W)/m0`. By total variance, `sig2 = E[Var(T|W)] + Var(E[T|W])` in both cases.

**Lemma 5.1 (full conditional variance; proved here).** *For every truth, `E[Var(T_w|W)] <= 459/(10M) <= 50/L` for `L >= 98`.*

*Proof.* Given `W`, `Var(T_w|W) = (1/M^2) sum_{x,x'} Cov(Z_x, Z_{x'} | W)`. If `|x - x'| >= 9` the windows are disjoint, the `Z`'s depend on disjoint noise coordinates, and the covariance is `0` — this is the overlap-covariance control: only `|t| <= 8` pairs contribute. For `|t| <= 8`: `|Cov| <= |E[Z_x Z_{x'}|W]| + |E[Z_x|W] E[Z_{x'}|W]| <= sqrt(E[Z_x^2|W] E[Z_{x'}^2|W]) + 1 <= 17/10 + 1 = 27/10`, using `E[Z^2|W] = prod_j e_j <= (3307/3136)^9 < 17/10` (verifier [A]) and `|E[Z|W]| <= 1`. At most `17` partners per `x`, so `E[Var|W] <= 17 * (27/10) / M = 459/(10M) <= 50/L` iff `4000 <= 41 L` (verifier [F]). Absolute values are used, so no sign/cancellation of overlapping covariances is assumed. `[]`

**Lemma 5.2 (colour-0 conditional variance; proved here).** *`E[Var(T_w^(0)|W)] <= ((17/10) f_w + 3/50)/m0`.*

*Proof.* Colour-0 windows are pairwise disjoint, hence `Z_x`, `x in c0`, are independent given `W`, and `E[Var(T^(0)|W)] = (1/m0^2) sum_{c0} E[Var(Z_x|W)]`. Averaging over the uniform start, each placement's clean window is `w` with probability `f_w`; `Var(Z|W) <= E[Z^2|W] <= 17/10` if the window is `w` and `<= (59/3136)(3307/3136)^8 <= 3/50` otherwise (verifier [A]). Hence the average per placement is `<= (17/10) f_w + 3/50`, and dividing by `m0` (from `(1/m0^2) * m0`) gives the claim. `[]`

**Gap integrality (proved here).** If `f_w != F_w` then `gap_w = |L c_9(w;S) - h c_9(w;g)|/(Lh) >= 1/(Lh) >= 1/(2L^2)` (numerator a nonzero integer; `h < 2L`).

**Proposition 5.3 (`MI*` sufficient; proved here modulo (I1)).** *Let `L >= 11857`, `u >= 3`, `B >= h > L`, `n >= 2^48 N*(B,L,2^-u)`. Let `w in supp_9(g)` differ with `F_w >= 1/512` (so `B_w <= 10`, `L_w <= u + 18`). If `sigma_F,w^2 <= 51/L` then `MI*_F(w)` holds; if `sigma_0,w^2 <= 20/L` then `MI*_0(w)` holds.*

*Proof.* By monotonicity in `B` (I1) and (I1) at `B = h`: `n >= 2^48 h^4 u/(52500 L) >= 2^48 L^3 u/52500` (`h > L`). (ST1), full case: RHS `<= 10000 * (51/L) * (u+18) * 4L^4 = 2040000 (u+18) L^3` (using `1/gap^2 <= 4L^4`); suffices `2^48 u/52500 >= 2040000 (u+18)` for all `u >= 3`, i.e. `2^48 >= 52500 * 2040000 * 7` since `(u+18)/u <= 7` (verifier [E]). Colour-0 case identical with `10000*20*4 = 800000` (verifier [E]). (ST2): RHS `<= 1000 (u+18) * 2L^2`; suffices `2^48 L u/52500 >= 2000 (u+18)`; with `L >= 11857` and `(u+18)/u <= 7` this is `2^48 * 11857 >= 52500 * 2000 * 7` (verifier [E]). `[]`

The bounds `sigma^2 <= 51/L` (resp. `20/L`) are population hypotheses on the pair `(S,w)`: by Lemmas 5.1-5.2 they follow from conditional bounds (`<= 50/L` full, always; colour-0 `<= ((17/10)f + 3/50)/m0`) **plus** mean-part bounds `Var(N_w/M) <= 1/L` resp. `Var(N_{c0}/m0) <= 20/L - cond`. The mean-part bounds are *not* proved in general (Section 7.2); they are proved for the family in Section 6.2.

## 6. Weak soundness (Theorem S3) and the family

### 6.1 Theorem S3

**Theorem S3 (proved here modulo (I1),(I4),(I5),(I6)).** *Let `L >= 18`, `u >= 3`, `B >= h`, `L < h < 2L`, `|g| = L`, `n >= 2^48 N*(B,L,2^-u)`. If `(S,g)` satisfies any of (i) `E_9` and not `E*`; (ii) not `E_9` and `MI` at exponent `u+3`; (iii) `gap_full >= 1/(250 sqrt(L))`; (iv) `MI*_F(w)` for some `w in supp_9(g)`; (v) `MI*_0(w)` for some `w in supp_9(g)` — then `Pr_S[Psi_3 accepts g] <= 2^-u` (in fact `<= 2^{-(u+1)}` in each case).*

*Proof.* `Psi_3` accepts only if `Psi_2(u+1)` accepts; at `n >= 2^48 N*(2^-u) >= 5*2^40 N*(2^{-(u+1)})` (Section 1.3 (I6), verifier [G]), imported guard4 Theorem S at exponent `u+1` gives rejection `>= 1 - 2^{-(u+1)}` in cases (i) (unconditional on `E_9 \ E*`) and (ii) (conditional on `MI` at `(u+1)+2 = u+3`), and imported Lemma 6.3 at `u+1` gives case (iii). Cases (iv),(v) are Lemma 4.1 (rejection by that studentized component alone implies `Psi_3` rejects). `[]`

For `L <= 11856`, case (iii) always holds: `gap_full >= lambda^2 W_block(S) >= (196/225)(1/(2L)) = 98/(225L) >= 1/(250 sqrt(L))` iff `24500^2 >= 225^2 L`, exact boundary `11856/11857` (imported Lemma 4.1/Corollary 6.4; arithmetic rechecked verifier [G]). So Theorem S3 recovers the guard4 unconditional weak guard in that range, with `Psi_3 = Psi_2(u+1)` there.

### 6.2 The family `S_a = Q^a P`: membership and `w*` variance bounds

`Q` is the explicit binary word of length `M0 = 490` over `{A,C}` given as `QSTR` in verifier [B]; `P` is `Q` with symbols at sites `q1 = 20` (`A -> C`) and `q2 = 37` (`C -> A`) swapped. `g_a = Q^{a-1}P` (`L = 490a`), `S_a = Q^a P` (`h = 490(a+1)`), `a >= 2`. (Context only, not used below: finite lag-cancellation checks [B] plus the per-block attribution of [full-read-bl-mi-506.md](full-read-bl-mi-506.md) Section 6.3 put the pair in `R` with `Delta = 0`; that attribution is unaudited and is not load-bearing here.)

*Membership `S_a in C_506` (proved here from finite checks [B]).* The marker `K = Q[54:78]` occurs in `QQ` exactly at starts `54, 544` and in `QPQ` exactly at `54, 544, 1034` (verifier [B]). Any length-24 window of cyclic `S_a` lies in two consecutive blocks, hence in `QQ`, `QP` or `PQ`, all substrings of the checked words; so `K` occurs in `S_a` exactly at starts `54 mod 490`. Since `P` contains `K` at offset `54`, any occurrence of `P` in `S_a` starts at `0 mod 490` — an aligned block — and aligned blocks equal `P` only for the unique `P` block; so `P` occurs exactly once. Let `W_r` be a cyclic `(L-1)`-mer of `S_a`. Its first `K` is at offset `d = (54-r) mod 490`, fully inside (`d + 24 <= 513 <= L-1` for `a >= 2`), and with no spurious occurrences the pattern determines `r mod 490`. Site-1 positions (offset `20 mod 490`) carry `C` exactly at the unique `P` site `p_1 = 490a + 20` (`Q[20] = A` elsewhere, verifier [B]); site-2 positions carry `A` exactly at `p_2 = 490a + 37` (`Q[37] = C`). Recovery: if `W_r` contains `p_1`, the unique `C` at a site-1-phase offset gives `r`; else if it contains `p_2`, the unique `A` at a site-2-phase offset gives `r`; else the complementary arc (length `491`) covers both `p_1, p_2`, its start `c` lies in the interval `[p_2 - 490, p_1]` of `474` residues on which `r mod 490 = (c+1) mod 490` is injective (`L = 490a`), so the recovered phase determines `c` and hence `r`. The cases are distinguished by the pattern with its phase, so all `(L-1)`-mers are distinct; by (I7) `S_a in C_506`. (Verifier [B] brute-force rechecks distinctness at `a = 2` as evidence.) The same marker argument with `Q^{a-1}P` shows `P` occurs exactly once in `g_a`, so `g_a` is primitive, hence in `C_506(L)` by (I7).

*`w*` counts (finite [B] + algebra).* `w* = AACCCCCAC` has per-block counts `q = 2` in `Q` (offsets `[122,208]`) and `3` in `P` (offsets `[18,122,208]`) (verifier [B]); windows meeting a site lie inside their block (sites `>= 17` apart, verifier [B] spacing), cross-boundary windows are site-free and `P,Q` share their first `8` letters (verifier [B]), so per-block counts are next-block-independent and `c_S(w*) = 2a + 3`, `c_g(w*) = 2a + 1`. Hence `f = (2a+3)/(490(a+1)) <= 1/210` (`a >= 2`, verifier [F]), `F = (2a+1)/(490a) >= 1/512`, `B_{w*} = 9` for all `a >= 2` (`2/F = 980a/(2a+1) in (256,512]`, verifier [F]), and `gap = 1/(490 a (a+1))` (polynomial identity `a(2a+3) - (a+1)(2a+1) = -1`, verifier [F]).

*Full mean-part.* `N_{w*}(r) = c_S(w*) - excl(r)`, `excl(r)` = #occurrences in the complementary arc of `h - M = 498` starts. An arc of `498` consecutive starts meets at most `3` blocks of length `490` (meeting `4` would need `>= 982` starts, verifier [F]), at most one of them the `P` block, so `excl <= 3 + 2 + 2 = 7`. Range of `N_{w*}` over `r` is `<= 7`, `Var(N/M) <= (7/2)^2/M^2 <= 1/L` for `L >= 980` (verifier [F]). With Lemma 5.1 (`<= 50/L`): `sigma_F^2 <= 51/L` under `S_a`, for every `a >= 2`.

*Colour-0 mean-part.* `N_{c0}(r) = Tot_{r mod 9} - excl_{c0}(r)`. `Tot_phi` (occurrences at starts `= phi mod 9`): block `b` starts contribute offsets `490b + o`, `o in {122,208}` (Q) resp. `{18,122,208}` (P, `b = a`); `490 = 4 mod 9`, and counts of `b in [0,a)` with `4b = phi - o mod 9` differ by `<= 1` over `phi` for each `o` (residue classes mod 9, `4` invertible), so the Q part has range `<= 2` and the P part (values in `[0,3]`) range `<= 3`: `Tot` range `<= 5`. `excl_{c0}(r) in [0,7]` by the same arc count. Hence `N_{c0}` range `<= 12`, `Var(N_{c0}/m0) <= 36/m0^2 <= 4/L` for `L >= 980` (verifier [F]). Colour-0 conditional part (Lemma 5.2): `<= ((17/10)(1/210) + 3/50)/m0 = (143/2100)/m0 <= 1/L` (verifier [F]). Total `sigma_0^2 <= 5/L <= 20/L` under `S_a`, for every `a >= 2`.

**Corollary 6.2 (proved here modulo (I1),(I4),(I5),(I6)).** *For every `a >= 2`, `u >= 3`, `B >= h_a`, at every `n >= 2^48 N*(B,L_a,2^-u)`: `Pr[Psi_3 rejects g_a under S_a] >= 1 - 2^-u`. At the completeness gate, `Pr[Psi_3 accepts g_a under g_a] >= 1 - 2^-u`.*

*Proof.* Acceptance is Theorem C3 with truth `g_a in C_506(L_a)` (Section 6.2 above). Rejection: if `a <= 24` then `L <= 11760 <= 11856` and case (iii) of Theorem S3 applies. If `a >= 25` then `L >= 12250 >= 11857`, the studentized steps are active, `w* in supp_9(g_a)` with `B_{w*} = 9 <= 10`, `F >= 1/512`, and `sigma_F^2 <= 51/L`, `sigma_0^2 <= 5/L` under `S_a`; Proposition 5.3 gives `MI*_F(w*)` and `MI*_0(w*)`, and Theorem S3 cases (iv),(v) conclude. `[]`

## 7. What studentizing does and does not remove

### 7.1 `E*` is not removed

On `E_9`, `f_w = F_w` for every `w`, so `gap_w = 0` and `MI*_F/MI*_0` are impossible for every pattern. Moreover Lemma EB applies verbatim with `mu = F_w` (its proof uses only `mu = F_w` and boundedness): each studentized component accepts any fixed candidate on `E_9` with probability `>= 1 - 2^{-(u+5)}`. Hence on `E*`, no studentized component is proved to reject — rejection on `E_9 \ E*` comes solely from `Psi_2`'s lag component (some `|Delta| >= 1/h`, imported Lemma 4.3) or letter component (imported Lemma 6.2), exactly as in guard4. Whether `E*` is empty for primitive `S` at `L >= 11857` remains the open question stated in guard4 Section 8.1; studentizing the 9-mer means cannot help there because the 9-mer means themselves agree.

### 7.2 `MI` is weakened to `MI*`, not proved everywhere

`MI-9(w)` prices variance by the proxy `400(f_w + 1/L)` (guard3 Lemma 3.1(2) bound `200(f_w + 1/L)`), Theta(`f_w`). `MI*` prices by the true `sigma_w^2`. On the family `f_{w*} ~ 1/490` (constant) while `sigma^2 = Theta(1/L)`, so `MI*` holds at the certified scale `n >= 2^48 L^3 u/52500` (Proposition 5.3) where the `MI-9` threshold `tau_w = gap_w/2` fails at the `X5(2)` scale for `a >= A1` (truescale Section 3.1, rechecked there; context only). In general, however, `sigma_w^2 = E[Var|W] + Var(mean part)` and the mean-part terms `Var(N_w/M)`, `Var(N_{c0}/m0)` are **not** `O(1/L)` from `f_w` alone: e.g. the bound on `Var(N_{c0}/m0)` obtained from `f_w` alone, `(max_phi Tot_phi/m0) f_w`, is `Theta(f_w^2)` in the worst case over residue distributions (resp. `Theta(f_w)` for `Var(N_w/M)` under clustered occurrence arcs). No construction in `C_506` with `Delta = 0` realising the concentrated case is given here (labelled obstruction to the *bound*, not a counterexample to `(GUARD)`); proving `Var(mean part) = O(1/L)` in the remaining case, or a pair-specific lower bound on `N*` strong enough to compensate, is open. The full statistic's mean part is a weighted average (weights `m_c/M`, `sum = 1`) of the nine colour mean parts, so its variance is `<=` the same weighted average of colour variances (Jensen: `(sum w_c a_c)^2 <= sum w_c a_c^2`); both components are retained because STU0's conditional bound (Lemma 5.2) has the smaller constant on the family and STU0 is the statistic of the packet.

### 7.3 Exact remaining class; `(GUARD)` verdict

**`(GUARD)` for `L < h < 2L`: OPEN.** Weak form proved: `L <= 11856` (all pairs, case (iii)); `L >= 11857` on the union of cases (i)-(v) of Theorem S3. Open exactly: `E*` pairs, and pairs off `E_9` with `¬MI` at `u+3`, `gap_full < 1/(250 sqrt(L))`, and `¬MI*_F(w) ∧ ¬MI*_0(w)` for every differing `w in supp_9(g)`. (The `R_res` class of the unaudited MI note — `Delta = 0`, order-1 equal, `(LARGE)` fails, small-count fails — is contained in this open class only where also `¬MI*`; the `S_a` family shows `R_res ∩ R_bad^cert` pairs can satisfy `MI*` and are thereby removed.) The strong form additionally needs candidate uniformity (guard3 Section 6.4, imported proof-technique gap), untouched here.

**Composition.** No tag is upgraded: `U_aud'''` and `C = 2^4149` are unchanged. Conditional constants would use `C_0^{(3)} = 2^48` in place of guard4's (imported mechanism, not restated as a claim).

## 8. General `delta`

For `0 < delta <= 1/8`, put `t = log2(1/delta) >= 3`, `u = ceil(t) + 2 >= 5`, so `2^-u <= delta/4`. At `n >= 2^54 N*(B,L,delta)`: soundness scale `N*(2^-u) <= 25 N*(delta)` (imported shift-2, (I4)) and `25 * 2^48 <= 2^54` (verifier [G]) give `n >= 2^48 N*(2^-u)`, so Theorem S3 applies with failure `<= delta/4`; completeness gate: `n >= 2^54 * 10^-8 L(t + ln L)` (I1) `>= 4*10^7 L(u + ln L)` since `u <= t + 3` and `t >= 3` give `(u + ln L) <= 2(t + ln L)`, and `2^54 >= 8*10^15` (verifier [G]), so Theorem C3 applies with failure `<= delta/4`. All statements are therefore uniform in `B >= L` and `0 < delta <= 1/8` at `C = 2^54`, exactly `eps = 1/20`.

## 9. Finite verifier

`python3 docs/research/verify_506_full_read_bl_guard5.py` (standard library and `fractions` only; exact arithmetic; runs in about 2 s). Recorded output 2026-12-12:

```
[ok] [A] KM=I constants: (59/56)^9<17/10, (3307/3136)^9<17/10, mismatch<=3/50, e>8/3>2, centred bound 27/10<3
[ok] [B] template: sites 20(A->C),37(C->A), spacing>=17/>=9; marker Q[54:78] occurs in QQ,QPQ exactly at aligned starts
[ok] [B] per-block 9-mer data: 36 differing patterns, |delta|=1, q in [2,5]; w*=AACCCCCAC has (q,delta)=(2,+1)
[ok] [B] w* occurrence offsets per block: O^Q=[122,208], O^P=[18,122,208] (exact)
[ok] [B] lag variations cancel for s=1..8 (Delta=0 on the family; exact)
    NUMERIC-INT a=2 truth=S_a: range N_w*=2 (<=7), range Nc0=2 (<=12)
    NUMERIC-INT a=3 truth=S_a: range N_w*=2 (<=7), range Nc0=3 (<=12)
    NUMERIC-INT a=4 truth=S_a: range N_w*=2 (<=7), range Nc0=3 (<=12)
[ok] [B] a=2,3,4: ranges of N_w* (<=7) and N_c0 (<=12) under S_a (exact, evidence)
    NUMERIC-INT a=2 truth=g_a: range N_w*=1, range Nc0=2
    NUMERIC-INT a=3 truth=g_a: range N_w*=1, range Nc0=3
[ok] [B] a=2,3: ranges under g_a computed (exact, evidence)
[ok] [B] a=2: all h cyclic (L-1)-mers of S_a distinct (exact, evidence)
[ok] [B] a=2..60: Tot_phi(S_a) range <=5 for every phi (exact, evidence)
[ok] [C] EB peeling: exponent n*sig2/84; Vhat>=sig2/5 in large regime; dev coeff 689/450<2; small-regime dev<=14*Lw/n<20*Lw/n floor (exact)
[ok] [C] completeness allocation: sum_w 3*2^{-Lw} <= 2^{-(u+5)} per STU component (exact)
[ok] [D] STU soundness: A1 exponent>=200*Lw, A2 exponent>=70*Lw, threshold<=gap/8+gap/50<gap/2 on A1+A2 (exact)
[ok] [E] MI* sufficient at n>=2^48 N*: sig2<=51/L (resp. 20/L), Bw<=10, gap>=1/(2L^2) imply ST1+ST2 (exact integer checks)
[ok] [F] w*: B=9 all a>=2, gap=1/(490a(a+1)), f<=1/210, F>=1/512, cond/mean variance bounds at L>=980 (exact)
[ok] [G] gates/shifts: C_G=4*10^7, C0=2^48, general-delta C=2^54, 4^9<=23*11857, E* boundary 11856/11857 (exact)
OK: all guard5 checks passed
```

The computations are evidence for the finite instances only, except where a parametric formula is the whole content of a claim (template properties feeding Section 6.2; threshold/`MI*` coefficients reduced to boundary integer inequalities by the stated monotone factors). The all-parameter statements are the proofs in Sections 3-6.

## 10. Limitations and recommended next packet

- `MI*` for arbitrary pairs in the open class of Section 7.3 is **open**: the missing step is a mean-part variance bound `Var(N_w/M) = O(1/L)` (resp. colour-0) in the remaining case, or a pair-specific `N*` lower bound replacing `X5(2)`. `E*` emptiness for `L >= 11857` is likewise open and is *not* addressed by studentizing (Section 7.1).
- Lemma EB's constants (`20`, floor `20 Lw/n`) are crude by design (peeling proof); a sharper empirical-Bernstein import would improve constants but is not needed for the `O(1)`-constant target.
- The full-statistic conditional bound (Lemma 5.1) uses absolute covariances (`459/(10M)`); the colour-0 conditional bound is sharper when `f_w` is small. Either suffices for `MI*` under Proposition 5.3's hypotheses.
- Recommended next packets: (i) independent audit of Sections 3-6 (priority: Lemma EB peeling, Lemma 4.1 event A2, Lemma 5.1 pair count, Section 6.2 residue/arc counting); (ii) mean-part variance in the remaining class — prove or refute `Var(N_w/M) <= C/L` under `Delta = 0` + `¬MI` + small letter gap, with the period-resonant templates of Section 7.2 as the test case; (iii) `E*` emptiness at `L >= 11857` (paired-defect cancellation question, guard4 Section 8.1).

## Ledger

- **Question.** Packet `lin9guard`: define `Psi_3` (`Psi_2` plus a studentized colour-0 LIN9 component, or a cleaner replacement; neither `h` nor `B`; worst-case `O(nL)`) and prove for `L < h < 2L`, exactly `eps = 1/20`, explicit constants uniform in `B >= L`, `0 < delta <= 1/8`: completeness at `n >= C_G L(u + log L)` and weak soundness at `n >= C_0 N*(B,L,2^-u)`; check whether studentizing removes `E*`-emptiness and `MI`-everywhere at `L >= 11857`, handling the overlap-covariance obstruction; failing the whole statement, prove the strongest exact part and keep `(GUARD)` OPEN.
- **Result.** **Strongest exact part proved; `(GUARD)` OPEN.** `Psi_3` (Section 2) has unconditional completeness (Theorem C3, `C_G = 4*10^7`, elementary Lemma EB — no empirical-Bernstein import) and weak soundness on the five explicit cases of Theorem S3 (`C_0^{(3)} = 2^48`; general `delta` at `2^54`), including the new studentized cases under `MI*` (true-variance replacement of `MI`, Lemma 4.1) and under the population bounds of Proposition 5.3. Studentizing **does not** remove `E*` (Section 7.1: on `E_9` all gaps vanish and studentized components accept). It **does** remove `MI` on the `MI*` class, which includes the `S_a` family for every `a >= 2` at the true scale (Corollary 6.2) — the family where `MI` fails at the certified scale and `Psi_2`'s verdict was open/straddled. Overlap covariances are handled by absolute-value pair counting (`|t| <= 8` only, Lemma 5.1); no lower bound on the full variance is needed (Lemma EB and event A2 design). Remaining open class stated exactly in Section 7.3. No tag upgraded; `C = 2^4149` unchanged.
- **Epistemic class.** Proved conditional only on named audited imports (I1),(I4),(I5),(I6) at stated scopes, plus standard Bernstein (I2) with Lemma EB proved here from it; family template/membership/`w*` arithmetic re-derived here and finite-checked (verifier [B][F]); `MI*`-everywhere, `E*` emptiness, strong-form uniformity explicitly OPEN. Unaudited research note, no Lean, no milestone claim.
- **Assumptions.** Scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly `eps = 1/20`; Definition P/V; audited `X5` items 1-4; guard3 `Psi_9`/`MI`/G1c and guard4 `Psi_2`/Theorem S/Lemma 6.3/Corollary 6.4 on `origin/optimal-noisy` at `ec1642b0`, each at stated scope. No `X5(5)`/`(US)`/`MI`-Theorems-L/S assumption anywhere.
- **Evidence.** Companion verifier [`verify_506_full_read_bl_guard5.py`](verify_506_full_read_bl_guard5.py) (exact Fraction/integer; output in Section 9): channel constants [A]; template/marker/`w*` offsets/lag cancellation, arc ranges at `a = 2,3,4`, distinct `(L-1)`-mers at `a = 2`, `Tot_phi` ranges `a = 2..60` [B]; EB peeling constants and completeness allocation [C]; `MI*` soundness exponents [D]; `MI*`-from-certified-scale integer checks [E]; `w*` parametric arithmetic [F]; gates/shifts/runtime/`E*` boundary [G].
- **Failed approaches.** Non-studentized colour-0/full thresholds with `F_w`-based variance proxies fail on the family exactly as `Psi_9` does (`sigma^2 = Theta(1/L)` vs proxy `Theta(f_w)`, constant `f_w`); studentizing with the sharp Maurer–Pontil constants was not needed — the cruder `20`-constants admit the elementary peeling proof. Bounding mean-part variances from `f_w` alone gives only `Theta(f_w)`/`Theta(f_w^2)` (Section 7.2): the obstruction to `MI*`-everywhere is mean-part equidistribution, not conditional noise and not empirical-variance concentration.
- **Recommended next packet.** Audit of Sections 3-6; then mean-part variance (`Var(N_w/M) = O(1/L)`?) in the remaining `Delta = 0`, `¬MI`, small-letter-gap class, tested against period-resonant templates; in parallel `E*` emptiness at `L >= 11857`.
- **Branch and commit.** Branch `research/506-s49-lin9guard-20261212` (based on `origin/research/506-s49-truescale-20261212` at `4e0f9400`); verifier commit `60220b7e`, note commit recorded in the push (see git log on the branch).

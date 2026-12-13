# Closing the `h >= 2L` half of the strong whole-read length guard: a KEY-long integrality lemma, a sum-of-margins variance event, and a re-audit of guard2 Proposition 3.2 (#506 milestone 2, exactly `eps = 1/20`)

Status: **packet research note, independently audited** in [full-read-bl-guard-long-audit-506.md](full-read-bl-guard-long-audit-506.md): PASS with repairs R-1, R-2, R-3 and verifier items V-1, V-2, no FAIL; all five are applied here in separate commits (Section 11). It proves the strong `(GUARD)` for every `h >= 2L` for a modified test `Psi_long` (= the repaired `Psi_U'` of [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md), plus `(UM)`/`(BND)` conjuncts when `L <= 17`), modulo the named audited imports of Section 2, and re-audits guard2 Proposition 3.2 under the contiguous-window model (Section 8). Combined with Theorem SG-2L of the repair note (`L < h < 2L`), `Psi_long` gives the strong `(GUARD)` for all `h > L` (Corollary SG-ALL). This does **not** complete milestone 2: the `X10'` decoder/slice half and the full-home-class `(P-complete)` obligations remain open (Section 7). No claim is made about noise rates other than exactly `eps = 1/20`, and no general lower bound is proved.

Controlling plan and scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Companion finite verifier: [`verify_506_full_read_bl_guard_long.py`](verify_506_full_read_bl_guard_long.py) (standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 9.

Labels: **proved here** (argument in this note from the Section 2 imports), **imported audited** (named note with independent PASS audit, at that scope), **verified finite** (exact bounded computation; evidence for the listed instances only), **open**.

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `lambda = 14/15`, `lambda^2 = 196/225`, `M = K^{-1}` (diagonal `59/56`, off-diagonal `-1/56`), `L >= 2`, `h = |S|`, `p_a = p_a(S)`, `C_a(t)` the count of `a` in the clean length-`L` window starting at `t`, and

```
D(S) = sum_a Var_t(C_a),  Wlet(S) = lambda^2 D(S),
Pdiff(S,g) = lambda^2 L^2 sum_a (p_a(S)-p_a(g))^2,  gamma_Let = Wlet + Pdiff,
g0 = h-L,  Delta_{s,a,b} = R_S(g0+s;b,a) - R_g(s;b,a)  (1<=s<=L-1),
Dmax(S,g) = max_{s,a,b} |Delta_{s,a,b}|.
```

Reads are uniform-start contiguous circular windows through `K^{⊗L}` (repair note Fact 1.1, kernel-checked). `Psi_long` is defined in Section 3: for `L >= 18` it is exactly the repaired test `Psi_U'` (strong note `Psi_U` plus the candidate-independent variance-excess conjunct `U' <= Theta`); for `L <= 17` it is `Psi_U'` plus `(UM)` and `(BND)` conjuncts. Small-`L` note: `Psi_U'` for `L <= 17` contains `(V)`, `(S)`, `(U')` but not `(UM)`/`(BND)`; the two added conjuncts are what the `h >= 2L` proof uses at small `L`.

- **Theorem SG-LONG (proved here modulo Section 2 imports).** *There is a deterministic test `Psi_long(Y_1..Y_n, g, u)` (`|g| = L`, using neither `h` nor `B`), worst-case `O(nL)` word-RAM for `n >= 1` including preprocessing and output, such that for all `L >= 2`, `B >= L`, integers `u >= 3`, `S in C_506` with `|S| <= B`, `h >= 2L`, and every length-`L` word `g`:*
  - *(completeness) if `|S| = L`, `g` a rotation of `S`, and `n >= 2^29 L(u + ln L)`, then `Pr[Psi_long accepts g] >= 1 - 2^-u`;*
  - *(strong soundness) if `n >= 2^200 N*(B,L,2^-u)`, then `Pr_S[exists length-L g : Psi_long accepts g] <= 2^-u`. For general `0 < delta <= 1/8`, `n >= 2^205 N*(B,L,delta)` suffices for the same conclusion with `delta` in place of `2^-u`.*

  Constants `(C_G, C_0) = (2^29, 2^200)` (integer `u`) / `2^205` (general `delta`) — the same constants as Theorem SG-2L.
- **Corollary SG-ALL (proved here from SG-LONG + imported SG-2L).** *`Psi_long` satisfies the strong `(GUARD)` for all `h > L` at the same constants.* For `L < h < 2L`, acceptance by `Psi_long` implies acceptance by `Psi_U'` (equal tests for `L >= 18`; strictly more conjuncts for `L <= 17`), so imported Theorem SG-2L applies; for `h >= 2L`, Theorem SG-LONG applies.
- **The new population ingredient (Lemma KEY-L, Section 5).** For `h >= 2L`, `S` primitive, `p(S) = p(g)`, and `Dmax < 1/(2h)`, one has `h·Var_t(C_a) = L·E_a` with integers `E_a >= 0`; primitivity then forces `D(S) >= L/h`. This replaces the variance lower bound `Var(X_a) - 19L/400 >= (7/90)L/h` of guard2 Lemma 3.1(2) (false, Section 8) by an exact integrality statement that needs no `Var_t(C_a) = Omega(L)`: the whole-read variance excess `sum_a [Var_S(X_a) - V_a(g)] = (196/225) D(S)` is at least `(196/225)(L/h)`, and the candidate-independent four-letter variance event `E_V` (Section 7.3) detects it at the `N*` scale because under the dichotomy branch `D <= L/4` the fourth moment `mu4(X_a) <= (11/5)L^3` holds (Lemma MU4cond) — the correct conditional form of guard2 Lemma 3.1(4).
- **Guard2 Proposition 3.2 re-audit (Section 8).** Under the contiguous model: the test definition/runtime and the completeness clause **hold**; Lemma 3.1(1)'s conditional moments **hold** but its hypergeometric formula **fails** (`A^13C^14`, `A^18C^18`); Lemma 3.1(2)'s displayed lower bound **fails inside `C_506`** (`S = AAACAGGC`, `L = 4`, `h = 8`); Lemma 3.1(3) **holds**; Lemma 3.1(4)'s `Var <= 0.27L` and `mu4 <= 2.2L^3` **fail inside `C_506`** (`S = A^200C^201`, `L = 100`). The soundness *proof* of Proposition 3.2 is therefore invalid; the standalone soundness *statement* for the variance-only test `Psi_V` is **not established** by audited inputs (and is not used here). The `(V)` conjunct inside `Psi_long` is proved sound in the regimes where it is invoked, by the different sum-of-margins argument above.

What this discharges downstream (Section 7.2): the guard/long-truth half of `X10'`, of `F12`, and of tags 7/8/11 is now supplied for **all** `|S| > L` (previously only `L < |S| < 2L` for `Psi_U'`). `X10'` as a whole obligation remains **open** (its `(P-complete)` decoder half on the full `H_10` and `(P-sound)` slice remainder are unchanged).

## 1. Setup and exact read identities (imported)

**Fact 1.1 (read law; kernel-checked, imported).** `noisy5Law S L y = (1/h) sum_t readChannel (1/20) (S.window L t) y` for the contiguous uniform-start window model (repair note Fact 1.1; `AssemblyP1.Noisy5BLGuardRandom.noisy5Law_eq_window`, review [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)).

**Proposition 1.2 (exact variance identity; imported from repair note Proposition 1.2).** *For every circular `S`, `h >= L >= 2`, letter `a`:*

```
Var(X_a) = 59L/3600 + (112/3600) L p_a + (196/225) Var_t(C_a),
sum_a Var(X_a) = 29L/300 + (196/225) D(S).
```

*Consequences used here (repair Lemma CV_cond): if `D(S) <= L/4` then `Var(X_a) <= 955L/3600 <= 27L/100` for every `a`; at `h = L`, `Var_t(C_a) = 0` and `Var(X_a) = V_a(g) := 59L/3600 + (112/3600) c_a(g)` for `g` a rotation of `S` (guard2 Lemma 3.1(3), rechecked in Section 8).*

**Proposition 1.3 (triangular window-variance form; imported from repair note Proposition 1.3).** *With `r_k(a) = R_S(k;a,a) - p_a^2` (`R_X(k;a,b) = #{i : X_i=a, X_{i+k}=b}/|X|` cyclic),*

```
Var_t(C_a) = L p_a(1-p_a) + 2 sum_{k=1}^{L-1} (L-k) r_k(a).
```

*Hence if `p_a(S) = p_a(g)` for all `a`, subtracting the `g` identity (`Var_g(count_a) = 0`, every length-`L` window of `g` being a rotation of `g`) gives*

```
Var_t(C_a) = 2 sum_{k=1}^{L-1} (L-k) eps_k(a,a),   eps_k := A_S(k) - A_g(k).   (TRI)
```

## 2. Imports (each at its audited stated scope)

| Import | Statement used | Source |
|---|---|---|
| (I1) `N*` lower bounds | `N*` nondecreasing in `B`; for `B > L`, `N*(B,L,2^-u) >= B^4 u/(52500 L)` | [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) Sec. 2 (I1), via composition3 `X5` items 1–2 (audited PASS) |
| (I7) exponent shift | `N*(B,L,2^{-(u+2)}) <= 25 N*(B,L,2^-u)`; for `u = ceil(log2(1/delta))+2`, `N*(B,L,2^-u) <= 25 N*(B,L,delta)` | strong note Sec. 2 (I7) (audited PASS) |
| (I2) Bernstein | `Pr[|avg-mean| >= d] <= 2 exp(-n d^2/(2 sigma^2 + (2/3) D d))` form used in Sections 4 and 7 | strong note Sec. 2 (I2) (audited) |
| (I-BNDid) boundary identity | `E_S[xi_{s,a,b}] = R_S(g0+s;b,a)`, `E_g[xi] = R_g(s;b,a)`; `Var <= 4`, centred range `< 2` | strong note Sec. 2 (I-BND), via [full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) Sec. 5.1 (audited PASS) |
| (I-UMid) letter means | `E_S[X_a/L] = lambda p_a(S) + 1/60` | strong note Sec. 2 (I-UM) (audited PASS) |
| (I-LN2) | `69/100 < ln 2 < 7/10` | strong note Sec. 2 (I-LN2); recomputed in verifier [A] |
| (I-EXACT) | Proposition 1.2, Lemma CV_cond, Proposition 1.3 above; Lemma VE items 3 (soundness under `D > L/4` at `n >= 2^200 L^3 u/52500`, failure `<= 2^{-(u+2)}`) and 4 (completeness at `h = L`, `n >= 2^29 L(u+ln L)`, failure `<= 2^{-(u+2)}`; its proof's last line writes `2^{-(u+4)}`, but each of the two Bernstein tails carries a factor 2, so the audited union is `2^{-(u+2)}`) | [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) Props. 1.2–1.3, Lemmas CV_cond, VE (audited PASS with repairs R-1–R-8, integrated at `bb5ac8ab`) |
| (I-LET1) letter conditional moments | For `Z* = sum_a (X_a - muS_a)^2`, `muS_a = lambda L p_a(S) + L/60`: `E[Z*|W] = 29L/300 + lambda^2 sum_a dev_a(W)^2`; `Var(||H||^2|W) <= L/5 + L^2/100`; covariance term abs `<= L^2/2`; `E[4 Var(Mvec.H|W)] <= (116/300) L * Wlet(S)` (general centre `p^mu = p(S)`) | strong note Sec. 2 (I-LET1): guard4 Secs. 3, 4.1–4.2 (audited PASS at `p^mu = p(g)`) plus the general-centre paragraph of strong Sec. 4 |
| (I-LET2) median step + letter passage | Balanced groups, min size `>= n/(2G)` above the gate; per-group deviation prob `<= 1/4` implies median deviation `<= exp(-G/8)`; guard4 Theorem C letter passage at exponent `u+2` for `(Q)` completeness at `h=L` | strong note Sec. 2 (I-LET2) and Sec. 6 `(Q)` completeness (audited PASS) |
| (I-SMALL-C) small-`L` completeness only | For `2 <= L <= 17`, guard3's `Psi_{L-1}` at exponent `v` is deterministic `O(nL)` and complete: failure `<= 2^-v` at `n >= 10^6 L(v + ln L)` | strong note Sec. 2 (I-SMALL), guard3 Proposition 3.3 (audited PASS). **The weak-soundness clause of (I-SMALL) is not used for `h >= 2L`.** |
| (I-VC) guard2 completeness only | Guard2's variance test `(V)` at exponent `v`: completeness failure `<= 2^-v` at `n >= 2^28 L(v + ln L)` when `|S| = L`, `g` a rotation | guard2 Proposition 3.2 completeness proof (audited repairs N1–N3); re-audited in Section 8 below. **Its soundness clause is not imported.** |
| (I-MECH) tag mechanism | *If* `(GUARD)` holds at `C_0^g`, the composite (branch ∧ guard) is `(P-sound)` at `C_0 = 5 max(C_0^{slice}, C_0^g)` for tags 7, 8, 11, keeping home classes | strong note Sec. 2 (I-MECH): guard2 Sec. 5 (audited PASS at that conditional scope) |
| (I8) distinct-mer criterion | If all `h` cyclic `(L-1)`-mers of `S` are distinct, `S in C_506(L)` | [full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) Sec. 1.1 (I8) (audited). Used only for the re-audit instance in Section 8. |
| (OB) two-run family | `S = A^m C^{m+1}` (`m >= L`) is primitive and in `C_506(L)` | repair note Theorem OB (audited). Used only for the re-audit instance in Section 8. |
| (SG-2L) | `Psi_U'` strong soundness for `L < |S| < 2L` at `(2^29, 2^200)`/`2^205`, completeness at `2^29` | repair note Theorem SG-2L (audited with repairs). Used only for Corollary SG-ALL. |

No statement from the unaudited guard-close reconciliation is used as a probabilistic input. In particular the `(BND)`/`(UM)`/`(Q)` concentration bounds are re-derived in Sections 4 and 7 from (I-BNDid)/(I-UMid)/(I-LET1)/(I-LET2)/(I-EXACT) rather than imported wholesale from strong Proposition CONC, whose Lemma CV input is refuted.

## 3. The test `Psi_long`, runtime, and completeness

Input: reads `Y_1..Y_n` (each length `L >= 2`), candidate `g` (`|g| = L`), integer `u >= 3`. Output accept/reject. `Psi_long` uses neither `h` nor `B` and is deterministic.

0. *Gate.* If `n < 10^7 L(u + ceil(log2 L) + 3)` reject.
1. *Primitivity.* Reject if `g` is a nontrivial repetition (trial-division divisor check, `O(L^{3/2})`, as in strong Sec. 3).
2. *Conjuncts* (accept iff every applicable conjunct accepts; all evaluated only above the gate):
   - **(V)** (all `L`): for every letter `a`, `Var_hat_a <= V_a(g) + tau_V`, `V_a(g) = 19 c_a(g)/400 + 59(L-c_a(g))/3600`, `tau_V = tau(n,u+2) = 6L sqrt(0.05 L (u+2)/n)` (guard2 threshold at exponent `u+2`). `Var_hat_a = (1/n) sum_i (X_{i,a} - Xbar_a)^2`.
   - **(U')** (all `L`): `U' <= Theta`, `U' = (1/(n-1)) sum_i sum_a (X_{i,a} - Xbar_a)^2`, `Theta = 29L/300 + 49L/450` (candidate-independent; one letter-count pass).
   - **(S)** (if `L <= 17`): guard3's `Psi_{L-1}` at exponent `u+34` (import (I-SMALL-C) for completeness; its soundness is not used for `h >= 2L`).
   - **(UM)** (all `L`): for every `a`, `|Xbar_a/L - (lambda p_a(g) + 1/60)| <= tau_UM`, `tau_UM^2 = 256(u+3)/(nL)`.
   - **(BND)** (all `L`): for every `s = 1..L-1`, `a,b`, `|xibar_{s,a,b} - R_g(s;b,a)| <= tau_B`, `tau_B^2 = 64(u+4+ceil(log2(16L)))/n`, `xi_{s,a,b}(Y) = M(a,Y_0) M(b,Y_{L-s})`.
   - **(Q)** (if `L >= 18`): partition reads into `G_Q = 6u+25` consecutive groups (sizes differ by at most 1); `Qmed` = median of group letter-variance estimates `Qhat_j`. Reject if `Qmed > 29L/300 + tau_Q`, `tau_Q^2 = 49 L^2 (u+2)/n`.

For `L >= 18`, `Psi_long = Psi_U'` (repair note Sec. 4). For `L <= 17`, `Psi_long = Psi_U'` + `(UM)` + `(BND)`.

**Runtime (proved here).** Below the gate: `O(1)` plus `O(L) <= O(nL)` to read `g`. Above the gate `n >= 10^7 L`: primitivity `O(L^{3/2}) <= O(nL)` (strong Sec. 3 accounting); `(V)` and `(U')` are one pass of letter counts and sums of squares, `O(nL)`; `(S)` is `O(nL)` by (I-SMALL-C) over the bounded range `L <= 17`; `(UM)` reuses the same pass; `(BND)` preprocessing is `O(L^2) <= O(nL)` above the gate (for `L <= 17` it is `O(1)` in `L` absorbed by the absolute constant since `nL >= 2`) and per-read accumulation is `16(L-1)` products, `O(nL)`, with the exact integer comparison of wholeread Sec. 3 (strong Sec. 3); `(Q)` computes per-group sums in the same pass and median selection in `O(G_Q) <= O(nL)` above the gate. All threshold comparisons are exact by squaring rationals (`q > c + tau` iff `q > c` and `(q-c)^2 > tau^2` for rational `q`). Total worst-case `O(nL)` word-RAM for `n >= 1` with an absolute constant. `[]`

**Theorem COMP (completeness; proved here from imports).** *If `|S| = L`, `g` a rotation of `S`, and `n >= 2^29 L(u + ln L)`, then `Pr[Psi_long accepts g] >= 1 - 2^-u`.*

*Proof.* Gate conversion: `ceil(log2 L) <= 2 ln L + 1` (since `log2 L = ln L / ln 2 <= 2 ln L` by `ln 2 > 1/2`, verifier [A]), so `u + ceil(log2 L) + 3 <= u + 2 ln L + 4 <= 3(u + ln L)` (as `4 <= 2u + ln L` for `u >= 3`, `ln L >= 0`); with `2^29 >= 3*10^7`, `n` is above the step-0 gate. Component failures at `h = L`:

- `(V) <= 2^{-(u+2)}` by (I-VC) at `v = u+2`; the hypothesis `n >= 2^28 L(u+2+ln L)` follows from `n >= 2^29 L(u+ln L)` since `2(u+ln L) >= u+2+ln L` (as `u + ln L >= 3`).
- `(U') <= 2^{-(u+2)}` by (I-EXACT) Lemma VE item 4 at its audited exponent (R-3; the proof there writes `2^{-(u+4)}` but each of its two Bernstein tails carries a factor 2).
- `(UM) <= 2^{-(u+2)}`: by Proposition 1.2 at `h = L`, `sigma_a^2 = Var(X_a/L) = V_a(g)/L^2 <= 19/(400L)`. Above the gate `tau_UM^2 <= 256/(10^7 L^2)` (verifier [B]), so `tau_UM <= 1/(100L)` and the Bernstein denominator is `<= 19/(200L) + 2/(300L) = 61/(600L)`. Exponent `>= 256(u+3)/L / (61/(600L)) = (153600/61)(u+3) >= (u+5) ln 2` (verifier [C], using `ln 2 < 7/10`); per letter `<= 2^{-(u+4)}`, union over 4 letters `<= 2^{-(u+2)}`.
- `(BND) <= 2^{-(u+3)}`: means equal `R_g` under `h = L` by (I-BNDid). Above the gate `tau_B <= 1/100`: `tau_B^2 <= 128/(10^7 L) <= 128/(2*10^7) < 1/10000` (verifier [B]; numerator `(u+4+ceil(log2(16L))) <= 2(u+ceil(log2 L)+3)` since `ceil(log2(16L)) <= ceil(log2 L)+4`). Bernstein denominator `<= 8 + (4/3)tau_B < 9`; exponent `>= (64/9)(u+4+C) >= (u+4+C) ln 2` (`C = ceil(log2(16L))`), per-coordinate failure `<= 2^{-(u+3+C)}`; union over `16(L-1) < 16L <= 2^C` coordinates gives `<= 2^{-(u+3)}`.
- `(S)` (`L <= 17`) `<= 2^{-(u+34)}` by (I-SMALL-C): hypothesis `n >= 10^6 L(u+34+ln L)` follows since `u+34+lnL <= 14(u+lnL)` (iff `34 <= 13u + 13 ln L`, true for `u >= 3`) and `14*10^6 <= 2^29` (verifier [H]).
- `(Q)` (`L >= 18`) `<= 2^{-(u+4)}`: under `h = L`, `Wlet = 0` and `mu(g) = muS`, so `Qhat_j <= A_j` pointwise (`A_j` = group average of `Z*`, Lemma Q0 in Section 7.1) and `Qmed <= median_j A_j`; by (I-LET2)/guard4 Theorem C letter passage at exponent `u+2` (strong Sec. 6; gate exactly step 0), `Pr[median A_j > 29L/300 + tau_Q] <= 2^{-(u+4)}`.

Allocation (in units of `2^-u`, verifier [H]; R-3: with the audited `(U')` exponent `2^{-(u+2)}`): for `L >= 18`, `(V) 1/4 + (U') 1/4 + (UM) 1/4 + (BND) 1/8 + (Q) 1/16 = 15/16 <= 1`; for `L <= 17`, `(V) 1/4 + (U') 1/4 + (UM) 1/4 + (BND) 1/8 + (S) 2^-34 = 7/8 + 2^-34 <= 1`. `[]`

## 4. Concentration events `(BND)` and `(UM)` for all `L`

Fix `L >= 2`, `u >= 3`, `S in C_506` with `h >= 2L`, `B >= h`, `n >= 2^200 N*(B,L,2^-u)`. By (I1), `n >= 2^200 h^4 u/(52500 L) >= 2^200 L^3 u/52500`. Above the gate: `n / [10^7 L(u+ceil(log2 L)+3)] >= [2^200 * 16 L^2/(52500*10^7)] * [u/(u+ceil(log2 L)+3)]`, with `(u+ceil(log2 L)+3)/u <= (L+6)/3` (verifier [B]: `ceil(log2 L) <= L`, linear in `u` with maximum at `u=3`) and `L^2/(L+6) >= 1/2` (verifier [B]); the ratio exceeds `1` by the enormous factor `2^200` (verifier [B] checks the constituent inequalities; `2^200 > 10^60`).

Define `E_BND` (`|xibar_{s,a,b} - E_S xi_{s,a,b}| <= tau_B` for all `s,a,b`) and `E_UM` (`|Xbar_a/L - E_S[X_a/L]| <= tau_UM` for all `a`).

**Proposition CONC-BU (proved here from (I2), (I-BNDid), (I-UMid), (I-EXACT), assuming `D(S) <= L/4`).** *`Pr[E_BND^c] <= 2^{-(u+2)}` and `Pr[E_UM^c] <= 2^{-(u+2)}`.*

*Proof.* `(BND)`: exactly the completeness calculation of Theorem COMP with `S`-population means (by (I-BNDid), `Var <= 4`, range `< 2`); above the gate `tau_B <= 1/100` (verifier [B]), denominator `< 9`, union over `16(L-1)` coordinates gives `<= 2^{-(u+3)} <= 2^{-(u+2)}`. `(UM)`: by Lemma CV_cond (imported), `sigma_a^2 = Var(X_a/L) <= 27/(100L)`; `tau_UM <= 1/(100L)` above the gate (verifier [B]); denominator `<= 27/(50L) + (2/3)(1/(100L)) = 41/(75L)`; exponent `>= (19200/41)(u+3) >= (u+5) ln 2` (verifier [C]); per letter `<= 2^{-(u+4)}`, union `<= 2^{-(u+2)}`. `[]`

Deterministic contradiction ratios (verifier [C]): on `E_BND` with `(BND)` acceptance, any gap `>= 1/(50h)` would need `2 tau_B >= 1/(50h)`, i.e. `4 tau_B^2/(1/(50h))^2 >= 1`; but this ratio is `<= 33600000000 * 13/24 / 2^200 < 1` (using `n >= 2^200 h^4 u/(52500L)`, `(u+4+ceil(log2(16L)))/u <= (L+11)/3`, `L/h^2 <= 1/(4L)`). On `E_UM` with `(UM)` acceptance, a letter gap `gamma_a` must satisfy `gamma_a <= 2 tau_UM`; the ratios `4 tau_UM^2/gamma_a^2 < 1` hold both for `gamma_a >= lambda/(Lh)` (ratio `<= (1024*52500*2/4)(225/196)/2^200 < 1`, verifier [C]) and for `gamma_a^2 >= 1/(2000 L^3)` (ratio `<= 2048000*52500/2^200 < 1`, verifier [C]).

## 5. Lemma KEY-L: integrality of the window-count variance at the tiny scale (`h >= 2L`)

Let `h >= 2L`, `d = gcd(L,h)`, `L = dL1`, `h = dh1`, `gcd(L1,h1) = 1`, `g0 = h-L >= L`. For `1<=t<=L-1` write `eps_t = A_S(t) - A_g(t)`, `M_t = L1 C_S(t) - h1 C_g(t)` (entrywise integers), so `eps_t = M_t/(L1 h)`. For `1<=s<=L-1` write `delta_s = A_S(g0+s) - A_g(s)`, `m_s = L1 C_S(g0+s) - h1 C_g(s)`, so `delta_s = m_s/(L1 h)` and `Delta_{s,a,b} = delta_s(b,a)`; `Dmax < 1/(2h)` iff all `|m_s|, |M_t| < L1/2` (the `M_t` bound via Lemma SL-long below).

**Lemma SL-long (proved here).** *For `1<=t<=L-1`, `eps_t = delta_{L-t}^T` entrywise. Hence `Dmax < 1/(2h)` implies `|M_t| < L1/2` for all `t`.*

*Proof.* `A_S(t)^T = A_S(h-t) = A_S(g0+L-t) = A_g(L-t) + delta_{L-t}`. Transposing and using `A_g(L-t)^T = A_g(t)` (cyclic symmetry on length `L`) gives `A_S(t) = A_g(t) + delta_{L-t}^T`. Scaling by `L1 h` (each gap entry is an integer multiple of `1/(L1 h)`) gives the bound. `[]` (This is the `SL` argument of [full-read-bl-e9word-506.md](full-read-bl-e9word-506.md) Lemma SL, whose proof is valid for every `h > L`; re-derived here because that note's setup assumes `L < h < 2L`.)

**Lemma PER-S (proved here).** *If `Dmax < 1/(2h)` then `C_S(t+g0) = C_S(t)` for `1<=t<=L-1`, and consequently `C_S(L-t) = C_S(t)^T` and `M_{L-t} = M_t^T` for `1<=t<=L-1`.*

*Proof.* `m_t - M_t = L1 [C_S(t+g0) - C_S(t)]` entrywise (the `C_g(t)` terms cancel). Each of `|m_t|, |M_t| < L1/2`, so the left side has absolute value `< L1` while the right side is a multiple of `L1`; hence it is `0`. Symmetry `C_S(h-r) = C_S(r)^T` with `r = L-t` gives `C_S(t+g0) = C_S(h-(L-t)) = C_S(L-t)^T`, so `C_S(L-t)^T = C_S(t)`, i.e. `C_S(L-t) = C_S(t)^T`. For `g` always `C_g(L-t) = C_g(t)^T`; subtracting the scaled definitions gives `M_{L-t} = M_t^T`. `[]`

Note where `h >= 2L` is used: `PER-S` only needs the lags `t+g0` (`h-L+1 <= t+g0 <= h-1`) inside `S`, which exists for every `h > L`; the consequence `C_S(L-t) = C_S(t)^T` pairs lags *inside* `1..L-1`. The `L < h < 2L` proof instead obtains `g0`-periodicity of both words' autocorrelations (e9word Lemma PER) and needs the orbit identity; that route does not extend verbatim because for `g0 >= L` the `g`-periodicity step has no lags `t+g0 <= L-1` to compare. The pairing above replaces it.

**Lemma KEY-L (proved here).** *Let `h >= 2L`, `S` primitive, `g` any length-`L` word with `p_a(S) = p_a(g)` for all `a`, and `Dmax(S,g) < 1/(2h)`. Then for every letter `a`, with `K_a := h Var_t(C_a)`,*

```
K_a = L * E_a,   E_a := (sum_{t=1}^{L-1} M_t(a,a)) / L1  in Z_{\ge 0},
```

*and if `S` is primitive then `D(S) >= L/h`.*

*Proof.* Fix `a`; put `u_t = M_t(a,a)`. By Lemma PER-S, `u_{L-t} = u_t`. By (TRI) (Proposition 1.3 minus the `g` identity),

```
Var_t(C_a) = 2 sum_{t=1}^{L-1} (L-t) eps_t(a,a) = (2/(L1 h)) sum_t (L-t) u_t,
K_a = (2/L1) sum_t (L-t) u_t.
```

Pairing `t <-> L-t` (equal `u_t`, weights summing to `L`; a middle term `t = L/2` when `L` is even has weight `L/2`), `sum_t (L-t) u_t = (L/2) sum_t u_t`. Hence `K_a = (L/L1) sum_t u_t = d * sum_t u_t`.

Order-1 equality gives `L1 c_a(S) = h1 c_a(g)`; with `gcd(L1,h1) = 1`, `c_a(g) = L1 k_a`, `c_a(S) = h1 k_a` for integers `k_a >= 0`. For `g`, `sum_{t=0}^{L-1} C_g(t) = c(g)c(g)^T` (every ordered pair of positions occurs once), so on the diagonal, removing `t=0`, `sum_{t=1}^{L-1} C_g(t;a,a) = c_a(g)(c_a(g)-1)`. Therefore

```
sum_t u_t = L1 * sum_t C_S(t;a,a) - h1 * c_a(g)(c_a(g)-1) ≡ 0 (mod L1),
```

since `c_a(g) ≡ 0 (mod L1)`. Write `sum_t u_t = L1 E_a`; then `K_a = d L1 E_a = L E_a`. As `K_a >= 0`, `E_a >= 0`.

If every `E_a = 0` then every `Var_t(C_a) = 0`: every length-`L` window of `S` has the same count vector (`L p_a(S) = c_a(g)`). Comparing windows at `R` and `R+1` (count difference `e_{S_{R+L}} - e_{S_R}`) gives `S_{R+L} = S_R` for all `R mod h`. Let `k` be the inverse of `L1` modulo `h1` (`1 <= k < h1`, `kL1 = 1 + q h1`); then `kL = d + qh ≡ d (mod h)`, and iterating shift-by-`L` invariance `k` times gives `S_{i+d} = S_i` for all `i`. Since `d | h` and `0 < d <= L < h`, this is a nontrivial period, contradicting primitivity of `S`. Hence some `E_a >= 1`, `K_a >= L`, and `D(S) = (sum_a K_a)/h >= L/h`. `[]`

Verifier [F] checks the pairing identity, the divisibility step on a grid, 885 periodic instances (`S = B^{h1}`, `g = B^{L1}`: `Delta = 0`, `D = 0`, `K_a = L*0`, period `d` — the imprimitive boundary case of KEY-L), and explicit primitive instances at `L = 6`, `h = 16` that satisfy KEY-L's hypothesis (`p` equal, `Dmax < 1/(2h)`): `PER-S`, `L1 | sum_t M_t(a,a)`, `K_a = L E_a`, `E_a >= 0` and `D >= L/h`. These are finite instances of the identities proved above, not substitutes for the proof.

## 6. Lemma SPLIT-L: the deterministic population split for `h >= 2L`

**Lemma SPLIT-L (proved here).** *Let `h >= 2L`, `S` primitive (in particular `S in C_506`), `g` primitive of length `L`. Then at least one of the following holds:*

- *(BND)* `Dmax(S,g) >= 1/(50h)`;
- *(UMs)* `p(S) != p(g)` and some letter `a` has `gamma_a := lambda |p_a(S)-p_a(g)| >= lambda/(Lh)`;
- *(UML)* `Pdiff(S,g) >= 1/(500 sqrt L)` (hence some `a` has `gamma_a^2 >= 1/(2000 L^3)`);
- *(QW)* `Wlet(S) >= 1/(500 sqrt L)`;
- *(VK)* `p(S) = p(g)`, `Dmax(S,g) < 1/(50h)`, and `D(S) >= L/h`.

*Proof.* Let `Gamma = gamma_Let = Wlet + Pdiff`. If `Gamma >= 1/(250 sqrt L)`, either `Wlet >= Gamma/2 >= 1/(500 sqrt L)` — case (QW) — or `Pdiff >= Gamma/2 >= 1/(500 sqrt L)` — case (UML). For (UML): `sum_a (p_a(S)-p_a(g))^2 = Pdiff/(lambda^2 L^2) >= 1/(500 sqrt L lambda^2 L^2)`, so some `a` has `(p_a(S)-p_a(g))^2 >= sum/4` and `gamma_a^2 >= 1/(2000 L^2 sqrt L) >= 1/(2000 L^3)` (as `sqrt L <= L`). If `Gamma < 1/(250 sqrt L)`: if `p(S) != p(g)`, some `a` has `|L c_a(S) - h c_a(g)| >= 1` (nonzero integer), so `|p_a(S)-p_a(g)| >= 1/(Lh)` — case (UMs). If `p(S) = p(g)`: either `Dmax >= 1/(50h)` — case (BND) — or `Dmax < 1/(50h) < 1/(2h)`, in which case Lemma KEY-L gives `D(S) >= L/h` — case (VK). `[]`

Note (QW) and (VK) are properties of `S` alone once the case is entered (through `D(S) >= L/h`, resp. `D(S) >= (225/196)/(500 sqrt L)`), so they are separated by candidate-independent events in Section 7.

## 7. Concentration for `(Q)` and `(V)`, Theorem SG-LONG, and consequences

Assume throughout this section `D(S) <= L/4` (the complementary case is closed by `(U')` in the proof of Theorem SG-LONG), so Lemma CV_cond gives `Var(X_a) <= 27L/100` for all `a`.

### 7.1 Lemma Q0 and the `(Q)` event (`L >= 18`)

**Lemma Q0 (proved here from (I-LET1)).** *For `L >= 18`, any `S` (`h >= L`), with `muS_a = lambda L p_a(S) + L/60` and `Z* = sum_a (X_a - muS_a)^2` for one read, `E_S[Z*] = 29L/300 + Wlet(S)` and `Var_S(Z*) <= L^2 (1 + 3 Wlet(S))`.*

*Proof.* This is (I-LET1) at `p^mu = p(S)`: `E[Z*|W] = 29L/300 + lambda^2 sum_a dev_a(W)^2`, averaged over `W` gives `Wlet`. For the variance, `Var(Z*) = E[Var(Z*|W)] + Var(E[Z*|W])`. By (I-LET1): `Var(||H||^2|W) <= L/5 + L^2/100`, `E[4 Var(Mvec.H|W)] <= (116/300) L Wlet`, covariance term `<= L^2/2` in absolute value; and `Y := lambda^2 sum_a dev_a(W)^2 >= 0` has `E[Y] = Wlet`, `Y <= 2L^2`, so `Var(Y) <= 2L^2 Wlet`. Summing, `Var(Z*) <= (L/5 + 51L^2/100) + ((116/300)L + 2L^2) Wlet <= L^2(1+3Wlet)` for `L >= 18` (verifier [D]: `L/5 + 51L^2/100 <= L^2` and `(116/300)L <= L^2`). `[]`

**Proposition Q-EVENT (proved here from Lemma Q0, (I-LET2), Lemma CV_cond).** *For `L >= 18`, `D(S) <= L/4`, `W := Wlet(S) >= 1/(500 sqrt L)`, `n >= 2^200 h^4 u/(52500 L)` (in particular at the `N*` scale), `Pr[Qmed <= 29L/300 + tau_Q] <= 2^{-(u+2)}`.*

*Proof.* Identical in structure to strong Sec. 5 `(Q)`, with `n` now lower-bounded through `h^4` (stronger than the `L^3` bound used there). `tau_Q < W/4`: `16 tau_Q^2/W^2 <= 196000000 L^3 (u+2)/n <= 196000000*52500*5/(48 * 2^200) < 1` (verifier [D]; using `W^2 >= 1/(250000L)`, `h^4 >= 16L^4`, `(u+2)/u <= 5/3`). For group `j`, `Qhat_j = A_j - corr_j` exactly (group-mean centring, `A_j` = group average of `Z*`, `corr_j = sum_a (Xbar_{j,a}-muS_a)^2`); if `A_j >= E[Z*] - W/2` and `corr_j <= W/4` then `Qhat_j > 29L/300 + tau_Q`. Chebyshev via Lemma Q0: `Pr[A_j < E Z* - W/2] <= 4L^2(1+3W)/(mW^2)` with `m >= n/(2G_Q)`; `(1+3W)/W^2` is decreasing in `W` (for `W >= W0`, `(1+3W)W0^2 <= (1+3W0)W^2` since both sides' difference is `(W^2-W0^2) + 3WW0(W-W0) >= 0`), so at `W0 = 1/(500 sqrt L)` it is `<= 250750 L` (using `sqrt L >= 4`); the ratio is `<= 1003000*52500*86/(48 * 2^200) <= 1/8` (verifier [D]; using `G_Q/u <= 43/3`, `L^4/h^4 <= 1/16`). Correction term: `corr_j > W/4` implies `|Xbar_{j,a}-muS_a| > sqrt(W)/4` for some `a`; in fraction units `X_a/L` the deviation is `d = sqrt(W)/(4L)`. Bernstein ((I2), Lemma CV_cond: `sigma^2 <= 27/(100L)`, range `<= 1`) has exponent `>= m/(4339 L^2)`: indeed `d^2 = W/(16L^2) >= 1/(8000 L^3)` (using the weaker `W >= 1/(500L)`), `d >= d0 := 1/(4 sqrt(500) L^{3/2})` with `d0 <= 1/(352L)` (since `sqrt(500) > 22` and `L^{3/2} >= 4L` for `L >= 16`), `f(d) = d^2/(2sigma^2+(2/3)d)` is increasing in `d`, and `f(d0) >= [1/(8000L^3)]/[(27/50 + 1/528)/L] = 13200/(8000*7153 L^2) >= 1/(4339 L^2)` (verifier [D]). Hence each `(j,a)` fails with probability `<= 1/32` (exponent `>= ln 64`, verifier [D] coefficient at `L = 18`), union over `a` gives `<= 1/8`. So every group is bad with probability `<= 1/4`, and by (I-LET2) `Pr[Qmed <= 29L/300 + tau_Q] <= exp(-G_Q/8) <= 2^{-(u+2)}` since `(6u+25)/8 >= (u+2) ln 2` (verifier [D]). `[]`

### 7.2 Lemma MU4cond and the `(V)` sum-of-margins event

**Lemma MU4cond (proved here).** *If `D(S) <= L/4` then for every letter `a`, the fourth central moment of `X_a` satisfies `mu4(X_a) <= (11/5) L^3`.*

*Proof.* Condition on the clean window `W`. Given `W`, `X_a` is a sum of independent Bernoullis with success probabilities `19/20` (positions with `W_i = a`) and `1/60` (others); its variance `V(W) <= 19L/400` and fourth central moment `<= 3V(W)^2 + V(W)` (for a Bernoulli sum, `mu4 = 3 sigma^4 + sum_i p_i q_i (1-6 p_i q_i) <= 3 sigma^4 + sigma^2` since `p_i q_i (1-6p_iq_i) <= p_i q_i`; verifier [G] checks the two channel values). Write `X_a - mu_a = (X_a - E[X_a|W]) + (E[X_a|W]-mu_a)` and use `(u+v)^4 <= 8(u^4+v^4)`. Now `E[X_a|W]-mu_a = lambda (C_a(W) - L p_a)`, so `E[(E[X_a|W]-mu_a)^4] = lambda^4 E[(C_a-Lp_a)^4] <= L^2 Var_t(C_a) <= L^2 D(S) <= L^3/4` (using `lambda^4 <= 1` and `|C_a - Lp_a| <= L`). Hence `mu4 <= 8[3(19L/400)^2 + 19L/400 + L^3/4] <= (11/5)L^3` for `L >= 2`: dividing by `L^3`, it suffices that `3(19/400)^2/L + 19/(400L^2) <= 11/40 - 1/4 = 1/40`, whose left side decreases in `L` and at `L=2` equals `1083/320000 + 19/1600 <= 1/40` (verifier [E] grid plus this monotonicity). `[]`

This is the correct conditional form of guard2 Lemma 3.1(4): the unconditional bound is false (Section 8), but under the dichotomy hypothesis `D <= L/4` the *same* proof template works, with `Var_t(C_a) <= D <= L/4` replacing the refuted hypergeometric bound.

**Proposition V-EVENT (proved here from (I2), Lemma CV_cond, Lemma MU4cond).** *Assume `D(S) <= L/4`, `n >= 2^200 h^4 u/(52500 L)`. For `eta > 0` let `E_V(eta)` be the event `|Var_hat_a - Var_S(X_a)| <= eta` for all four letters `a`. Then:*

- *(KEY regime) with `eta0 = (49/900)(L/h)`, `Pr[E_V(eta0)^c] <= 2^{-(u+2)}`, and `tau_V <= eta0`;*
- *(W regime, `L <= 17`) with `etaW = 1/(8000 sqrt L)`, `Pr[E_V(etaW)^c] <= 2^{-(u+2)}`, and `tau_V <= etaW`.*

*Moreover, if `(V)` accepts some `g` and `E_V(eta)` holds with `tau_V <= eta`, then `(196/225) D(S) <= 8 eta`.*

*Proof.* Write `Var_hat_a = S2_a - (Xbar_a-mu_a)^2` with `S2_a = (1/n) sum_i (X_{i,a}-mu_a)^2`, `mu_a = E X_a`. Then `|Var_hat_a - Var(X_a)| > eta` implies `|S2_a - Var(X_a)| > eta/2` or `(Xbar_a-mu_a)^2 > eta/2`. Bernstein denominators: for `S2_a`, `Var((X_a-mu_a)^2) <= mu4 <= (11/5)L^3` (Lemma MU4cond) and centred range `<= L^2` (as `0 <= X_a, mu_a <= L`; with the earlier `2L^2` the `441 L^3/100` denominator would fail exactly at the boundary `eta = 49/1800`, verifier [E]), deviation `eta/2`, denominator `<= 441 L^3/100` provided `eta <= 49/1800` (both regimes: `eta0 <= 49/1800` since `L/h <= 1/2`; `etaW <= 1/8000`); for the mean, `Var(X_a) <= 27L/100` (Lemma CV_cond), range `<= L`, deviation `delta = sqrt(eta/2) <= 7/60`, denominator `<= (139/225)L` (verifier [E]). Exponents: `S2` exponent `>= 25 n eta^2/(441 L^3)`; mean exponent `>= 225 n eta/(278 L)`. In the KEY regime `eta0^2 = (49/900)^2 L^2/h^2` and `n >= 2^200 h^4 u/(52500L)` give `S2` exponent `>= C 2^200 u` with `C = 100*2401/(810000*441*52500)` (using `h^2/L^2 >= 4`) and mean exponent `>= C' 2^200 u` with `C' = 32*49/(1112*52500)` (using `h^3/L >= 8L^2 >= 32`); in the W regime `etaW^2 = 1/(64000000 L)` (verifier [E]: `etaW = (49/900) D_w` with `D_w = (225/196)/(500 sqrt L)`, and `(49/900)^2 (225/196)^2 /250000 = 1/64000000`), `n >= 2^200 * 16 L^3 u/52500` (from `h >= 2L`), `L <= 17`, giving the coefficients checked in verifier [E]. In all cases both exponents are `>= (u+6) ln 2` for `u >= 3` (verifier [E]: value at `u=3` plus positive slope `C 2^200 >= 7/10`). Per letter failure `<= 2e^{-(u+6)ln2} + 2e^{-(u+6)ln2} = 4*2^{-(u+6)}`; union over 4 letters `<= 16*2^{-(u+6)} = 2^{-(u+2)}`. Threshold comparison: `tau_V^2 = 1.8 L^3 (u+2)/n <= 157500 L^4/(2^200 h^4)` (using `(u+2)/u <= 5/3`); squared ratios `tau_V^2/eta0^2 <= 157500*(900/49)^2/(4*2^200) < 1` and, for `L <= 17`, `tau_V^2/etaW^2 <= 157500*64000000*17/(16*2^200) < 1` (verifier [E]). Sum contradiction: `(V)` acceptance gives `Var_S(X_a) <= V_a(g) + tau_V` for all `a`; with `E_V(eta)`, `Var_S(X_a) <= V_a(g) + tau_V + eta`; summing over `a` and using `sum_a V_a(g) = 29L/300` (independent of `g`) and Proposition 1.2 (`sum_a Var_S(X_a) = 29L/300 + (196/225)D(S)`) gives `(196/225)D(S) <= 4(tau_V+eta) <= 8 eta`. `[]`

Applications: in case (VK), `D(S) >= L/h` gives `(196/225)D(S) >= (196/225)(L/h) = 16 eta0 > 8 eta0`, contradiction. In case (QW) at `L <= 17`, `D(S) >= D_w` gives `(196/225)D(S) >= (196/225)D_w = 16 etaW > 8 etaW`, contradiction.

### 7.3 Theorem SG-LONG and Corollary SG-ALL

**Theorem SG-LONG (proved here modulo Section 2 imports).** *Statement as in Section 0 for `h >= 2L`.*

*Proof.* Runtime and length-blindness: Section 3. Completeness: Theorem COMP. Soundness: fix `S in C_506`, `h >= 2L`, `B >= h`, `n >= 2^200 N*(B,L,2^-u)`. Non-primitive `g` are rejected at step 1, so let `g` be primitive.

If `D(S) > L/4`: by (I-EXACT) Lemma VE item 3, at `n >= 2^200 L^3 u/52500` (implied by (I1): `N* >= h^4 u/(52500L) >= L^3 u/52500`), `Pr[U' <= Theta] <= 2^{-(u+2)}`; on the complementing event `(U')` rejects every `g`. Done (failure `<= 2^{-(u+2)} <= 2^-u`).

Assume `D(S) <= L/4`. Consider the good events `E_BND`, `E_UM` (Proposition CONC-BU, failure `<= 2^{-(u+2)}` each), `E_Q` (Proposition Q-EVENT, failure `<= 2^{-(u+2)}`, relevant only if `L >= 18` and case (QW) occurs), and `E_V(eta0)` / `E_V(etaW)` (Proposition V-EVENT, failure `<= 2^{-(u+2)}`). On their intersection, no primitive `g` is accepted: suppose `g` is accepted by `(UM)∧(BND)∧(V)∧(U')` (and `(Q)` if `L >= 18`). Apply Lemma SPLIT-L:

- *(BND)* gap `>= 1/(50h)` contradicts `E_BND` + acceptance since `2 tau_B < 1/(50h)` (Section 4 ratio, verifier [C]).
- *(UMs)* `gamma_a >= lambda/(Lh)` contradicts `E_UM` + acceptance since `2 tau_UM < gamma_a` (Section 4 ratio, verifier [C]).
- *(UML)* `gamma_a^2 >= 1/(2000L^3)` contradicts `E_UM` + acceptance since `2 tau_UM < gamma_a` (Section 4 ratio, verifier [C]).
- *(QW)* if `L >= 18`, `Wlet >= 1/(500 sqrt L)` contradicts `E_Q` + `(Q)` acceptance; if `L <= 17`, `D(S) >= D_w` contradicts `E_V(etaW)` + `(V)` acceptance by the sum argument of Proposition V-EVENT.
- *(VK)* `D(S) >= L/h` contradicts `E_V(eta0)` + `(V)` acceptance by the sum argument.

Hence `Pr[exists accepted g] <= Pr[E_BND^c] + Pr[E_UM^c] + Pr[E_Q^c or E_V^c] <= 4*2^{-(u+2)} = 2^-u` (at most four events are charged; in each SPLIT case only one of `E_Q`, `E_V(eta0)`, `E_V(etaW)` is needed beyond `E_BND`, `E_UM`, so the bound `3*2^{-(u+2)}` also suffices). General `delta`: put `u = ceil(log2(1/delta))+2 >= 5`; then `2^-u <= delta/4` and by (I7) `N*(B,L,2^-u) <= 25 N*(B,L,delta)`; `n >= 2^205 N*(B,L,delta)` implies `n >= 2^200 N*(B,L,2^-u)` since `25*2^200 <= 2^205` (verifier [H]), so the integer form gives failure `<= delta`. `[]`

**Corollary SG-ALL (proved here from SG-LONG and imported SG-2L).** *`Psi_long` satisfies the strong `(GUARD)` for all `h > L` at `(C_G, C_0) = (2^29, 2^200)` (integer `u`) / `2^205` (general `delta`).*

*Proof.* Completeness is Theorem COMP (all `h = L`). Soundness `h >= 2L` is Theorem SG-LONG. Soundness `L < h < 2L`: `Psi_long` acceptance implies `Psi_U'` acceptance (for `L >= 18` the tests coincide; for `L <= 17`, `Psi_long` has strictly more conjuncts), so imported (SG-2L) bounds the probability that any `g` is accepted by `Psi_U'`, hence by `Psi_long`, by `2^-u` at `n >= 2^200 N*` (resp. `delta` at `2^205`). `[]`

### 7.4 Downstream consequences (checked against composition3)

- **Tags 7, 8, 11.** By imported (I-MECH) with `C_0^g = 2^205` from Corollary SG-ALL, the composites (branch ∧ `Psi_long`) are `(P-sound)` at `C_0 = 5 max(C_0^{slice}, 2^205) <= 2^208` (general-`delta` form; slice constants `<= 3*10^13 < 2^205`, verifier [H]), keeping home classes `H_ACAG^bal`, `R1`, `A_dag`. This extends the repair note's `(L,2L)`-only upgrade to all `|S| > L`. It does not upgrade the ungated branches alone and does not enlarge any home class; the branches' verified `(P-complete)` forms remain as recorded in [composition3-promise-506.md](composition3-promise-506.md) Sec. 6.4.
- **`F12`.** Composition3 Sec. 6.4 records `F12` (tag-12 `R1mult` Euler branch on `H_R1`, [x10-decoder-506.md](x10-decoder-506.md) Theorems R12-C/R12-S/V12/F12, audited) as promise-certified on `H_R1` *conditional on Theorem SG*. Composition3 and Theorem F12 are stated for `Psi_U`, and their proof uses `(I-SG)`: completeness at `|S| = L` and strong soundness at `|S| > L`. **R-2: the row is to be read as `F12` with `Psi_long` in place of `Psi_U`.** `Psi_long` has both halves at the same constants (Theorem COMP for `|S| = L`; Corollary SG-ALL for `|S| > L`), so the same proof gives `F12` for `Psi_long`; the remaining content of `F12` is exactly its audited `H_R1` slice clauses, which are not reproved here.
- **`X10'` remains open.** Its guard half (`|S| > L` truths) is now supplied for all `|S| > L` by Corollary SG-ALL. Its decoder half — `(P-complete)` on the full `H_10` plus `(P-sound)` on the slice `B = L`, open exactly on `(RES \ H_R1) ∪ ((SUPERLIN \ COVER) \ (A_dag ∪ H_R1)) ∪ (NP1-home \ VC)` (composition3 Sec. 6.4) — is untouched.
- **Composition constants unchanged.** No recomputation of `U_aud'''` is made; every new constant is dominated by `2^4148` (`125*2^208 < 2^4148`, verifier [H]), so `C = 2^4149` in composition3 is unchanged and the old roster remains valid.

## 8. Re-audit of guard2 Proposition 3.2 under the contiguous model

Guard2's test `Psi_V` is conjunct `(V)` of Section 3 (without the other conjuncts): accept `g` iff `Var_hat_a <= V_a(g) + tau(n,u)` for all `a`, `tau(n,u) = 6L sqrt(0.05 L u/n)`. Proposition 3.2 claims completeness at `h = L` and strong soundness for `h >= 2L` at `C_G = C_0 = 2^28`. Verdict, part by part (all finite instances recomputed in verifier [G]):

| Part | Verdict | Reason / instance |
|---|---|---|
| Test definition: deterministic, `O(nL)` | **HOLDS** | Letter counts + sums of squares in one pass; `V_a(g)` in `O(L)`; threshold comparisons exact by squaring. Unchanged by the model correction. |
| Lemma 3.1(1), conditional moments `E[X_a|C_a]`, `Var(X_a|C_a)` | **HOLDS** | Exact for a clean window with count `C_a` (Poisson-binomial); this is the conditional part of repair Proposition 1.2. |
| Lemma 3.1(1), `Var(C_a) = L p_a(1-p_a)(h-L)/(h-1)` | **FAILS** | `C_a` is a contiguous-window count, not a uniform `L`-subset. `S=A^13C^14`, `L=18`: exact `34/3` vs hypergeometric `14/9`. `S=A^18C^18`, `L=18`: exact `163/6` vs `81/35`. `S=A^200C^201`, `L=100`: exact `>` hypergeometric (verifier [G]). |
| Lemma 3.1(2), existence of `p_a >= 1/4`; `1-p_a >= 1/h` for primitive `S` | **HOLDS** | `sum p_a = 1`; primitivity gives `c_a(S) <= h-1` (else `S = a^h`). |
| Lemma 3.1(2), `Var(X_a) - 19L/400 >= (7/90)L/h` for `p_a >= 1/4`, `h >= 2L` | **FAILS in `C_506`** | `S = AAACAGGC`, `L=4`, `h=8`, `a=C`: `p_a=1/4`, `Var_t(C_a)=0`, difference `= -7/75 < 7/180 = (7/90)L/h`. `S` is primitive with 8 distinct cyclic 3-mers, hence in `C_506` by (I8) (verifier [G]). (The imprimitive `(ACGT)^2` at `L=4` gives the same `-7/75`.) The proof step uses the false hypergeometric formula. |
| Lemma 3.1(3), `h=L`: `Var(X_a)=V_a(g) <= 19L/400` | **HOLDS** | At `h=L`, `Var_t(C_a)=0`; Proposition 1.2 gives `V_a(g) = 59L/3600 + (112/3600)c_a(g)`, increasing in `c_a(g)`, max `19L/400` at `c_a=L` (verifier [G]). |
| Lemma 3.1(4), conditional fourth-moment bound given `W` | **HOLDS** | `mu4 <= 3V(W)^2+V(W)` for a Bernoulli sum (`kappa4 <= kappa2` termwise; verifier [G] at `p=19/20,1/60`). |
| Lemma 3.1(4), `E[(E[X_a|W]-mu)^4] <= L^3/4` via `Var(C_a) <= L/4` | **FAILS unconditionally; HOLDS under `D <= L/4`** | The identity `E[(E[X|W]-mu)^4] = lambda^4 E[(C_a-EC_a)^4] <= L^2 Var_t(C_a)` is exact, but `Var_t(C_a) <= L/4` is false in general (two-run family: `D -> L^2/2`). Under the dichotomy branch `D <= L/4` it holds; see Lemma MU4cond. |
| Lemma 3.1(4), `Var(X_a) <= 0.27L` and `mu4 <= 2.2L^3` for `h >= 2L` | **FAILS in `C_506`** | `S = A^200C^201`, `L=100`, `h=401` (in `C_506` by (OB), `m=200 >= L`): `Var(X_A) > 27 = 0.27L` and `mu4 > (11/5)L^3` (verifier [G], exact mixture computation). Also `S=A^18C^18`: `Var(X_A)=130897/5400 > 243/50` (kernel-checked instance; spectrum invariants in verifier [G] give `C_506` membership by the two-run argument: `#A=18` from incidence, multiplicity of `A^18` resp. `C^18` equal to `1` forces one `A`-run and one `C`-run of length `18`). |
| Proposition 3.2, completeness at `h=L` (`C_G=2^28`) | **HOLDS** | The proof uses only Lemma 3.1(3) and Bernoulli moments at `h=L` (where contiguous windows are rotations, `Var_t=0`); the refuted inputs are never invoked. Audited exponent repair N1 (`tau` scaling in `u`) is unaffected by the model correction. Imported here as (I-VC). |
| Proposition 3.2, soundness proof for `h >= 2L` | **INVALID** | Every probabilistic input is one of the failed items: the margin `(7/90)L/h` (Lemma 3.1(2)), the upper variance `0.27L` and `mu4 <= 2.2L^3` in the Bernstein denominator (Lemma 3.1(4)), and the hypergeometric `Var(C_a)` (Lemma 3.1(1)). The internal `tau''/2` split and exponent algebra audited as N2/N3 are correct *given* those inputs, but the inputs are false. |
| Proposition 3.2, soundness *statement* for `Psi_V` alone | **NOT ESTABLISHED** | The audited inputs do not prove it under the contiguous model, and the claimed uniform population margin is false (above). This note neither asserts nor refutes the standalone statement (a refutation would need an upper bound on `N*` at the relevant scale, which is not an audited import); `Psi_V` alone is not used for `h >= 2L` here. The `(V)` conjunct of `Psi_long` is proved sound in cases (VK)/(QW, `L<=17`) by Proposition V-EVENT, a different argument (sum of margins + Lemma MU4cond). |

In particular, the often-quoted summary "`h >= 2L` is handled by guard2 Proposition 3.2" is **not** valid under the contiguous model, for either the proof or (as far as audited inputs go) the statement. Theorem SG-LONG above is the replacement: it keeps `(V)` but never uses Lemma 3.1(1)/(2)/(4) unconditionally.

## 9. Finite verifier

`python3 docs/research/verify_506_full_read_bl_guard_long.py` (standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision; about 1 s). It checks:

- **[A]** the `ln 2` bracket `69/100 < ln2 < 7/10` by the `atanh(1/3)` series with geometric tail;
- **[B]** the constants `955/3600 <= 27/100`, `16L <= 2^L` (`L=8..5000`; induction in the note), ceiling bounds, the gate ratios `(u+ceil(log2 L)+3)/u <= (L+6)/3` and `L^2/(L+6) >= 1/2`, and `tau_B <= 1/100`, `tau_UM <= 1/(100L)` above the gate;
- **[C]** the `(BND)`/`(UM)` exponent inequalities (`(19200/41)(u+3)`, `(153600/61)(u+3)`, slope `64/9`) and the three deterministic contradiction ratios (`1/(50h)` gap, `lambda/(Lh)` gap, `1/(2000L^3)` gap) against `2^200`;
- **[D]** the `(Q)` constants: `G_Q/u <= 43/3`, median step, `tau_Q < Wlet/4` coefficient, group Chebyshev `<= 1/8`, corr slope `13200/(8000*7153) >= 1/4339` and exponent `>= ln 64`, Lemma Q0 algebra at `L >= 18`;
- **[E]** Lemma MU4cond (`mu4 <= (11/5)L^3` grid; divided form decreasing in `L`), `tau_V <= eta0` and `tau_V <= etaW` (squared ratios), `etaW^2 = 1/(64000000L)`, the `S2`/mean Bernstein exponents `>= (u+6)ln2` in both V regimes, and the denominator identity `139/225 = 27/50 + (2/3)(7/60)`;
- **[F]** KEY-long finite instances: pairing identity for symmetric `u_t = t(L-t)` (`L=2..200`), order-1 divisibility grid (`L<=80`), 885 periodic instances (`Delta=0`, `D=0`, `K_a = L*0`), and primitive instances at `L=6`, `h=16` satisfying KEY-L's hypothesis;
- **[G]** guard2 re-audit instances: Lemma 3.1(3) algebra, Bernoulli `kappa4 <= kappa2`, `A^13C^14` (`34/3` vs `14/9`), `A^18C^18` (`163/6` vs `81/35`, `Var=130897/5400`, spectrum invariants, primitivity), `A^200C^201` (window multiplicities, `Var > 27`, exact `>` hypergeometric, `mu4 > (11/5)L^3`), `AAACAGGC` (primitive, distinct 3-mers, diff `-7/75 < 7/180`), `(ACGT)^2` imprimitive instance, adjacent-swap `ACGATCGT` (`p` equal, `D=1/2`, max lag gap `1/4`);
- **[H]** completeness allocations with the audited `(U')` exponent (`15/16` and `7/8+2^-34`), `(S)` scale `14*10^6 <= 2^29`, general-`delta` shift `25*2^200 <= 2^205`, tag constants `5*2^205 <= 2^208`, `125*2^208 < 2^4148`, slice `3*10^13 < 2^205`.

Recorded output 2026-12-13:

```
== [A] ln 2 bracket by the atanh(1/3) series ==
[ok] [A] ln2 > 69/100 (partial sum)
[ok] [A] ln2 < 7/10 (partial sum + geometric tail)
[ok] [A] 64/9 > 7/10 (BND exponent slope)
== [B] basic constants, ceilings, gate algebra ==
[ok] [B] 955/3600 <= 27/100 (Lemma CV_cond line)
[ok] [B] sum_a base = 29L/300 per unit L
[ok] [B] 16L <= 2^L for L=8..5000 (induction in the note covers all L>=8)
[ok] [B] 16L <= 2^ceil(log2(16L)) for L=2..5000
[ok] [B] ceil(log2 L) <= L for L=2..5000
[ok] [B] (u+ceil(log2 L)+3)/u <= (L+6)/3 at the checked u (linear in u, max at u=3)
[ok] [B] L^2/(L+6) >= 1/2 for L>=2 (2L^2-L-6>=0)
[ok] [B] tau_B^2 <= 128/(10^7 L) <= 1/10000 for L>=2 (tau_B <= 1/100)
[ok] [B] tau_UM <= 1/(100L) above the gate (256/10^7 <= 1/10000)
== [C] BND/UM concentration constants ==
[ok] [C] UM exponent (19200/41)(u+3) >= (u+5)ln2 (slope + u=3, grid)
[ok] [C] UM completeness exponent (153600/61)(u+3) >= (u+5)ln2
[ok] [C] BND ratio for gap 1/(50h) < 1 (constant 3.36e10*13/24 < 2^200)
[ok] [C] UM-small ratio for gap lambda/(Lh) < 1
[ok] [C] UM-large ratio < 1
[ok] [C] BND exponent (64/9)(u+4+C) >= (u+4+C)ln2
== [D] Q-component constants (L>=18) ==
[ok] [D] G_Q/u <= 43/3 for u>=3
[ok] [D] median step (6u+25)/8 >= (u+2)ln2
[ok] [D] tau_Q < Wlet/4 (16 tau_Q^2/W^2 coefficient < 2^200)
[ok] [D] Q-group Chebyshev ratio <= 1/8 after the 2^200 factor
[ok] [D] corr f(d) >= 1/(4339 L^2) (13200/(8000*7153) >= 1/4339)
[ok] [D] Q-corr Bernstein exponent >= ln64 (coefficient at L=18)
[ok] [D] Lemma Q0 constant part <= L^2 for L>=18
[ok] [D] Lemma Q0 Wlet linear part <= L^2 for L>=18
== [E] V-sum events: fourth moment under D<=L/4, tau<=eta, exponents ==
[ok] [E] mu4 <= (11/5)L^3 under Var_t(C_a)<=L/4 (grid; divided form decreases in L)
[ok] [E] tau <= eta_KEY=(49/900)L/h (squared ratio)
[ok] [E] V-KEY S2 exponent >= (u+6)ln2 for u>=3 (C_s2*2^200 >= 21/10 at u=3)
[ok] [E] V-KEY mean exponent >= (u+6)ln2 for u>=3
[ok] [E] eta_W^2 = 1/(64000000 L) (eta_W=(49/900)D_w)
[ok] [E] tau <= eta_W for L<=17 (squared ratio)
[ok] [E] V-W (L<=17) S2 exponent >= (u+6)ln2 for u>=3
[ok] [E] V-W (L<=17) mean exponent >= (u+6)ln2 for u>=3
[ok] [E] mean Bernstein denominator <= (139/225)L (delta<=7/60)
[ok] [E] R-1: with centred range 2L^2 the denominator bound 441L^3/100 fails at eta=49/1800
[ok] [E] R-1: with the true centred range L^2 the denominator bound 441L^3/100 holds
== [F] KEY-long finite instances: pairing, divisibility, periodic ==
[ok] [F] pairing identity sum (L-t)u_t = (L/2) sum u_t for symmetric u_t=t(L-t), L=2..200
[ok] [F] order-1 equality => L1 | c_a(g) (grid L<=80)
[ok] [F] periodic instances Delta=0, D=0, K_a=L*0 (885 instances)
[ok] [F] V-2: primitive KEY-L instances (L=6, h=16): p equal, Dmax < 1/(2h), PER-S, L1 | sum M_t(a,a), K_a = L E_a, E_a >= 0, D >= L/h
== [G] guard2 re-audit instances ==
[ok] [G] Lemma 3.1(3): V_a(g)=59L/3600+112c_a/3600 <= 19L/400
[ok] [G] Bernoulli kappa4 <= kappa2 at p=19/20,1/60 (conditional mu4 bound)
[ok] [G] A^13C^14: Var_t(C_A)=34/3
[ok] [G] A^13C^14: hypergeometric value 14/9 (refuted formula)
[ok] [G] A^13C^14: Var(X_A)=18787/1800 > 243/50
[ok] [G] A^18C^18: Var_t(C_A)=163/6
[ok] [G] A^18C^18: hypergeometric value 81/35 (refuted formula)
[ok] [G] A^18C^18: Var(X_A)=130897/5400 > 243/50 (Lemma 3.1(4) Var part false)
[ok] [G] A^18C^18 spectrum invariants (A^18,C^18,A^17C,C^17A each once)
[ok] [G] A^18C^18 is primitive
[ok] [G] A^200C^201 window A-count multiplicities (repair OB)
[ok] [G] A^200C^201: Var(X_A) > 27 = 0.27L (Lemma 3.1(4) false in C_506)
[ok] [G] A^200C^201: exact Var_t(C_A) > hypergeometric value
[ok] [G] A^200C^201: mu4 > (11/5)L^3 = 2.2L^3 (Lemma 3.1(4) false in C_506)
[ok] [G] AAACAGGC is primitive
[ok] [G] AAACAGGC has 8 distinct cyclic 3-mers (I8 => in C_506)
[ok] [G] AAACAGGC a=C: Var diff -7/75 < (7/90)L/h=7/180 (Lemma 3.1(2) false)
[ok] [G] (ACGT)^2: imprimitive period-4 instance, same diff -7/75
[ok] [G] adjacent swap ACGATCGT: p equal, D=1/2
[ok] [G] adjacent swap: max lag gap = 1/4 (>= 1/(50h), BND case)
== [H] completeness allocation and composition constants ==
[ok] [H] R-3: completeness allocation L>=18 with (U') at 2^-(u+2): 15/16 <= 1
[ok] [H] R-3: completeness allocation L<=17 with (U') at 2^-(u+2): 7/8 + 2^-34 <= 1
[ok] [H] (S) completeness scale 14*10^6 <= 2^29
[ok] [H] general-delta shift 25*2^200 <= 2^205
[ok] [H] tag mechanism 5*2^205 <= 2^208
[ok] [H] 125*2^208 < 2^4148 (composition budget)
[ok] [H] slice constants 3*10^13 < 2^205
OK: all guard-long checks passed (68 assertions)
```

The computations are evidence for the finite instances and exact constants in the listed ranges; the all-parameter statements are the propositions of Sections 3–8.

## 10. Limitations and failed approaches

- **Audited packet note.** Theorem SG-LONG/SG-ALL are proved here modulo the Section 2 imports at their audited scopes; the note is independently audited (PASS with repairs R-1..R-3 and verifier items V-1..V-2, all applied; Section 11) but has no Lean formalization.
- **Verbatim extension of e9word tiny-emptiness fails.** For `g0 >= L` there are no lags `t+g0 <= L-1` for the `g`-periodicity step (e9word Lemma PER), so EMPTY-TINY-E2 does not literally cover `h >= 2L`. Lemma KEY-L replaces it: `PER-S` + lag pairing + the `L1`-divisibility of `sum_t M_t(a,a)` give `K_a = L E_a` directly.
- **Guard2's variance margin is dead, not merely unproved.** Lemma 3.1(2) fails inside `C_506` (`AAACAGGC`), and Lemma 3.1(4) fails inside `C_506` (`A^200C^201`). No repair of the *standalone* `Psi_V` soundness proof along those lines exists; the standalone statement itself is left open (Section 8), not refuted.
- **The `(Q)` threshold alone is insufficient in case (VK) for large `h`.** `Wlet >= lambda^2 L/h` can be far below `1/(500 sqrt L)` when `h >> L^{3/2}`; case (VK) is therefore separated by the `(V)` sum-of-margins event, whose exponent scales like `h^2/L^2` and closes uniformly. At `L <= 17` case (QW) is likewise separated by `(V)` (finite-`L` event) instead of `(Q)`, avoiding any small-`L` scope question for guard4's `(Q)` machinery.
- **Sample splitting with the weak guard is not needed** for the strong form in this packet (it remains a valid fallback for single-candidate composites on `(L,2L)`, repair Proposition SP, but `Psi_long` proves the strong form directly for all `h > L`, modulo the imports above).
- **Milestone 2 is not complete.** `X10'` still needs its decoder half; `X6'`–`X9'` verified forms and `(P-sound)` clauses remain as in composition3 Sec. 6.4 except for the tag/`F12` guard halves noted in Section 7.4. No lower bound is claimed. Exactly `eps = 1/20`.

## 11. Audit repair log

This note was independently audited in [full-read-bl-guard-long-audit-506.md](full-read-bl-guard-long-audit-506.md) (PASS with repairs R-1, R-2, R-3 and verifier items V-1, V-2; no FAIL). The repairs are applied in separate commits, each citing its audit item.

- **R-1 (audit Section 4).** The centred range of `(X_a-mu_a)^2` is `L^2`, not `2L^2`, since `(X_a-mu_a)^2 in [0, L^2]` for `0 <= X_a, mu_a <= L`. With `2L^2` the claimed Bernstein denominator `441L^3/100` fails at the boundary `eta = 49/1800` (the `h = 2L` case); with `L^2` it holds. No exponent or final constant changes. Applied in the commit that adds this line (note Section 7.2, verifier [E]).
- **R-2 (audit Section 7.3).** The `F12` downstream row must be restated with `Psi_long` in place of `Psi_U`, not as Corollary SG-ALL supplying `(I-SG)` for `Psi_U` unchanged: Composition3 and Theorem F12 are stated for `Psi_U`, and the same proof applies to `Psi_long`, which has completeness (Theorem COMP) and strong soundness (Corollary SG-ALL) at the same constants. No constant changes. Applied in the commit that adds this line (note Section 7.4; no verifier change).
- **R-3 (audit Section 7.1).** `(U')` completeness is `2^{-(u+2)}` at the audited Lemma VE item 4, not `2^{-(u+4)}` (the proof's last line writes `2^{-(u+4)}`, but the two Bernstein tails each carry a factor 2). The allocations then close as `15/16` (`L >= 18`) and `7/8 + 2^-34` (`L <= 17`). The `(Q)` exponent `2^{-(u+4)}` is separately correct (median tail). Applied in the commit that adds this line (note Section 2 import table, Section 3 Theorem COMP, verifier [H]).
- **V-1 (audit Section 8).** The shipped verifier's `[E]` S2-KEY check was four times weaker than its label: it checked `4C*2^200*3 >= 63/10`, i.e. only `C*2^200 >= 21/40`, whereas the label needs `C*2^200 >= 21/10` (the `u = 3` value of `(u+6)ln2`) and the slope `C*2^200 >= 7/10`. The check now tests `C` itself. The claim was already true; this is a verifier-quality repair, not a change to the note's theorem. Applied in the commit that adds this line (verifier [E]).
- **V-2 (audit Section 8).** The shipped verifier's `[F]` KEY-L instances `S = B^{h1}`, `g = B^{L1}` are all imprimitive, so they only exercise the boundary case `E_a = 0` and never KEY-L's primitivity hypothesis. The verifier now also checks explicit primitive instances at `L = 6`, `h = 16` with `p(S) = p(g)` and `Dmax < 1/(2h)` (`PER-S`, `L1 | sum_t M_t(a,a)`, `K_a = L E_a`, `E_a >= 0`, `D >= L/h`). Verifier-quality repair only. Applied in the commit that adds this line (verifier [F]).

## Ledger

- **Question.** Close the remaining random half of the strong whole-read length guard for genomes at least two reads long (#506 milestone 2, exactly `eps = 1/20`, scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)): prove the strong `(GUARD)` (or the weaker guard the composite really needs, checked against composition3) for all `h >= 2L` in worst-case `O(nL)` without knowing `h` or `B`, with explicit constants — e.g. by a population separation for contiguous circular windows that does not need `Var_t(C_a) = Omega(L)` — or else give an exact obstruction for a named class and the exact remaining open set; and re-audit guard2 Proposition 3.2 under the contiguous model.
- **Result.** **Strong `(GUARD)` proved for all `h >= 2L`** (Theorem SG-LONG, modulo the audited imports of Section 2) for the modified test `Psi_long` at `(C_G, C_0) = (2^29, 2^200)`/`2^205`, deterministic `O(nL)`, length-blind. With imported SG-2L this gives the strong `(GUARD)` for **all `h > L`** (Corollary SG-ALL), discharging the guard/long-truth half of `X10'`, `F12`, and tags 7/8/11 for all `|S| > L` (tag composites `(P-sound)` at `C_0 <= 2^208` via (I-MECH); `X10'` decoder/slice half still open). The mechanism is Lemma KEY-L (`K_a = L E_a`, hence `D >= L/h` in the `p`-equal tiny case) + Lemma SPLIT-L + the `(V)` sum-of-margins event under the conditional fourth-moment bound `mu4 <= (11/5)L^3` (valid when `D <= L/4`), with `(Q)` retained for the `Wlet`-large case at `L >= 18`. **Guard2 Proposition 3.2 re-audited (Section 8):** test/runtime and completeness **hold**; Lemma 3.1(1) hypergeometric formula, 3.1(2) lower bound, and 3.1(4) unconditional bounds **fail inside `C_506`** (exact instances `A^13C^14`, `A^18C^18`, `A^200C^201`, `AAACAGGC`); the soundness proof is **invalid** and the standalone `Psi_V` soundness statement is **not established** (left open, not refuted). No milestone completion and no general lower bound are claimed.
- **Epistemic class.** Proofs here from the exact contiguous-window identity (repair note, audited) and the listed audited imports, plus exact finite arithmetic (verifier [A]–[H]); kernel-checked refutations cited, not redone. Independently audited (PASS with repairs, applied); no Lean.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; contiguous uniform-start read model (Fact 1.1); Section 2 imports at their audited scopes (in particular (SG-2L) only for `L < h < 2L`, (I-SMALL-C) completeness only, (I-VC) completeness only, (I-MECH) conditional on `(GUARD)`); `B >= |S|` in soundness clauses.
- **Evidence.** Sections 3–8; verifier [A]–[H] (65 assertions, recorded in Section 9); repair note Theorem SG-2L/Lemma VE (audited); kernel-checked `lemma_CV_false` and [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md).
- **Failed approaches.** Hypergeometric `Var(C_a)` (uniform subset, not contiguous windows); guard2 Lemma 3.1(2) margin `(7/90)L/h` (false for `AAACAGGC` in `C_506`); guard2 Lemma 3.1(4) unconditional `Var`/`mu4` bounds (false for `A^200C^201` in `C_506`); verbatim e9word EMPTY-TINY extension (no `g`-periodicity lags when `g0 >= L` — replaced by KEY-L pairing); `(Q)` threshold alone in case (VK) for `h >> L^{3/2}` (replaced by the `(V)` sum event); raw `4^L` candidate union (`2L` exponent).
- **Recommended next packet.** Independent audit of this note (priority: Lemma KEY-L pairing/divisibility bookkeeping, Proposition V-EVENT Bernstein denominators and `(u+6)ln2` exponents, Proposition Q-EVENT corr-term algebra, completeness allocation at `L <= 17` with the added `(UM)`/`(BND)` conjuncts, and the Section 8 membership arguments). After audit: `X10'` decoder half — an `O(nL)` `(P-complete)` decoder on the full `H_10` with `(P-sound)` on the slice `B = L` — remains the sole item between Corollary SG-ALL and `X10'`.
- **Branch and commit.** Branch `research/506-s50-guard2l-20261213`, based on `origin/optimal-noisy` at `bb5ac8ab`. This note and its verifier are committed on that branch (verifier `23a1ea60`, note following). Not merged; no GitHub post.

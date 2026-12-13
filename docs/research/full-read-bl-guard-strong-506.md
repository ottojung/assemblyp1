# Strong (uniform) whole-read length guard for `L < h < 2L` proved for a new test `Psi_U` by uniform concentration over `O(L)` statistics: `(GUARD)` strong form closes at `(C_G, C_0) = (2^29, 2^200)`; `X10'` still needs its decoder half (#506 milestone 2)

Status: **research note, independently audited** (`full-read-bl-guard-strong-audit-506.md` at `668e40c5`, audit verifier `7f940f16`: PASS with repairs R-1–R-6, no FAIL; the repairs are applied here). **Update 2026-12-13: Lemma CV (Section 4) is REFUTED for this repository's contiguous-window read model** by the kernel-checked `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` (`S = A^13 C^14`, `L = 18`, `h = 27`, `a = A`: `Var(X_A) >= 6664/675 > 243/50 = (27/100)18`; independent review [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)). Consequently Proposition CONC's `(UM)` and `(Q)` probability bounds, the error bound of `Psi_U` and **Theorem SG are OPEN** for `|S| >= 2L` and as a single statement for all `|S| > L`: [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) (Theorem SG-2L, after its audit repairs R-1..R-8) restores only the `L < |S| < 2L` part, and only for the modified test `Psi_U'`, so `h = 2L` and `h > 2L` remain open; the text below is kept as history, not as a current claim. The `(BND)` component, Lemma SPLIT and the deterministic parts are unaffected. Result (Goal A of the packet), **as originally claimed and now superseded on the points above**: the **strong form** of `(GUARD)` is **proved here modulo the labelled audited imports of Section 2**, for a new deterministic test `Psi_U` (Section 3) that is *not* `Psi_W`. The proof does not union over the `4^L` candidates. It unions over the `O(L)` empirical statistics that `Psi_U` actually uses (all-lag boundary statistics, 4 letter means, one group-median letter-variance statistic, and guard2's variance test), and uses a deterministic population case split (Section 4) in which every primitive pair `(S,g)` with `L < h < 2L` is separated by the boundary component, or by a letter-mean component, or by the single candidate-independent letter-variance component. The letter component of `Psi_W` (a median over the candidate-dependent centre `mu(g)`) is replaced by a group-centred letter-variance median `Qmed`; this is what makes the composite bound uniform. The constants are `C_G = 2^29`, `C_0 = 2^200` (integer-exponent form) and `C_0 = 2^205` for general `0 < delta <= 1/8`, far below the composition budget `2^4148` (verifier [B]). Consequently `(GUARD)` as written (strong soundness) is proved for every `h > L` at these constants, modulo the imports. `U_aud'''` and `C = 2^4149` are unchanged (the old roster remains valid and may be enlarged). `X10'` is **not** discharged: `Psi_U` discharges only the guard half of its `(P-sound)` clause (via the guard2 Section 5 mechanism); the remaining obligation is the decoder half, an `O(nL)` branch with `(P-complete)` on the full `H_10` plus `(P-sound)` on the slice `B = L` (a slice-sound certificate at `B = L` is sufficient for the latter; Section 8). No new axiom, no Lean, no milestone-completion claim, no general lower bound. Exactly `eps = 1/20`; no other noise rate is considered. Session 50, 2026-12-12, branch `research/506-s50-gstrong-20261212`, based on `origin/optimal-noisy` with `origin/research/506-s50-guardrec-20261212` merged in (080d5501).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Companion finite verifier:
[`verify_506_full_read_bl_guard_strong.py`](verify_506_full_read_bl_guard_strong.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 9.

Labels: **proved here** (argument in this note, from imported statements), **imported audited** (proved in a named note that has an independent audit with PASS, at that scope), **conditional** (hypothesis in the same sentence), **verified finite** (exact bounded computation; evidence for the listed instances only).

Background read: the weak-form reconciliation [full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md) (merged, unaudited; used here only as a status map — its Theorem GC is *not* imported), the whole-read guard [full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) with Theorem R and classes (A)–(C), [full-read-bl-guard2-506.md](full-read-bl-guard2-506.md) (variance test, Proposition 3.2, Section 5 mechanism), guard3/guard4/guard5, hierarchy, truescale/MI, estar, rw/tiny/wplus/stable/e9word notes and audits, and the composition notes [composition3-promise-506.md](composition3-promise-506.md), [shared-verify-composition-506.md](shared-verify-composition-506.md), [x9-word-soundness-506.md](x9-word-soundness-506.md). Anything unaudited that is used below is re-derived or labelled conditional.

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `lambda = 14/15`, `lambda^2 = 196/225`, `u >= 3` an integer, `L >= 2`, `h = |S|`, `C_506 = C_506(L)` as in [composition3-promise-506.md](composition3-promise-506.md) Section 1.

**Theorem SG (strong whole-read guard; proved here modulo Section 2 imports).** **OPEN since 2026-12-13: the proof uses Lemma CV, which is refuted (see the Status line and Section 4); the statement is kept as history and is not claimed.** On `L < |S| < 2L` the `(L,2L)` part is restored for `Psi_U'` (this test plus the candidate-independent `U' > Theta` conjunct) by [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) Theorem SG-2L; `h = 2L` and `h > 2L` remain open. *There is a deterministic test `Psi_U(Y_1..Y_n, g, u)` (`|g| = L`, using neither `h` nor `B`), worst-case `O(nL)` word-RAM for `n >= 1` including preprocessing and output (Section 3), such that for all `L >= 2`, `B >= L`, integers `u >= 3`, `S in C_506` with `|S| <= B`, and every length-`L` word `g`:*

- **(completeness)** *if `|S| = L`, `g` a rotation of `S`, and `n >= 2^29 L(u + ln L)`, then `Pr[Psi_U accepts g] >= 1 - 2^-u`;*
- **(strong soundness)** *if `|S| > L` and `n >= 2^200 N*(B,L,2^-u)`, then `Pr_S[exists length-L g : Psi_U accepts g] <= 2^-u`. For general `0 < delta <= 1/8`, `n >= 2^205 N*(B,L,delta)` suffices for the same conclusion with `delta` in place of `2^-u`.*

*Constants:* `C_G = 2^29`, `C_0 = 2^200` (integer-exponent form) / `2^205` (general `delta`). The implied `(P-complete)` scale constant is `c_U = 2^29 / 10^-8 = 2^29 * 10^8 <= 2^56` (using `N*(B,L,2^-u) >= 10^-8 L(u+ln L)`, import (I1)); `125 * 2^208 < 2^4148` (verifier [B]), so the composition budget `C = 2^4149` is unchanged.

What is new relative to `Psi_W`: (i) the per-candidate letter median-of-means is replaced by the candidate-independent group-centred variance median `Qmed` (component (c) below); (ii) the LIN9 and lag-`1..8` components of `Psi_2` are dropped — completeness only gets easier, and the population split of Section 4 never needs them in the regime `L < h < 2L`; (iii) guard2's variance test at exponent `u+2` is conjoined to cover `h >= 2L` in the strong form; (iv) for `L <= 17` the imported order-`(L-1)` test at exponent `u+34` plus the `4^L <= 2^34` union covers `L < h < 2L` (the only regime where the candidate union is affordable). The strong form for `Psi_W` itself is neither proved nor refuted here.

## 1. The exact statement discharged

`(GUARD)` is the statement of [full-read-length-guard-506.md](full-read-length-guard-506.md) Section 6.1 (imported audited, restated in [full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md) Section 1.1): absolute `C_G, C_0` and a randomized worst-case `O(nL)` word-RAM test `Psi(Y_1..Y_n, g, u)` with completeness at `|S| = L` and **strong** soundness `Pr[exists length-L g : Psi accepts g] <= 2^-u` against `|S| > L` at `n >= C_0 N*(B,L,2^-u)`. Theorem SG is exactly this statement with `Psi = Psi_U`. The weak form (fixed `g`) follows.

## 2. Imports (each at its audited stated scope)

| Import | Statement used | Source | Audit |
|---|---|---|---|
| (I1) `X5` lower bounds | `N*` monotone in `B`; `N*(B,L,2^-u) >= B^4 u/(52500 L)` for `B > L`; `N*(L,L,2^-u) >= 10^-8 L(u+lnL)`; `N* >= 1` | composition3 `X5` items 1–4, via wholeread (I1) | audited PASS |
| (I7) exponent shift | `N*(B,L,2^{-(u+s)}) <= 5^{ceil(s/2)} N*(B,L,2^-u)` (`X2'(c)`); in particular factor `25` for `s=2`, `5^17` for `s=34`, and `N*(B,L,2^-u) <= 25 N*(B,L,delta)` for `u = ceil(log2(1/delta))+2` | composition3 `X2'(c)`; guard3 Corollary 3.4c; wholeread Section 9 | audited PASS |
| (I2) Bernstein | `Pr[|avg-mean| >= d] <= 2 exp(-n d^2/(2 sigma^2 + (2/3) D d))` for iid summands, `Var <= sigma^2`, centred bound `<= D` | guard3/guard4 standard form | audited |
| (I-BND) boundary identity/variance | `E_S[xi_{s,a,b}] = R_S(g_0+s;b,a)`, `E_g[xi] = R_g(s;b,a)`; `Var <= 4`, centred range `< 2`; values in `{3481,-59,1}/3136` | wholeread Sections 5.1, 4 (component (b) calculation) | audited PASS |
| (I-UM) letter means | `E_S[X_a/L] = lambda p_a(S) + 1/60`, candidate `lambda p_a(g) + 1/60` | wholeread Section 5.1 | audited PASS |
| (I-VAR) letter-count variance | `Var(C_a) = L p_a(1-p_a)(h-L)/(h-1)` (hypergeometric, `h > L`; `0` at `h = L`); `E[X_a|C_a] = L/60 + (14/15) C_a`, `Var(X_a|C_a) = 59L/3600 + 112 C_a/3600` | guard2 Lemma 3.1(1) and its proof | audited (re-audited) |
| (I-VTEST) variance test | guard2's test (Section 3.1 there), deterministic `O(nL)`, at exponent argument `v`: completeness `>= 1-2^-v` at `n >= 2^28 L(v+lnL)` (`|S|=L`, `g` rotation); strong soundness for `h >= 2L`: `Pr[exists g accepted] <= 2^-v` at `n >= 2^28 N*(B,L,2^-v)` | guard2 Proposition 3.2 | audited PASS after repairs N1–N3 |
| (I-SMALL) small `L` | for `2 <= L <= 17`, `Psi_{L-1}` at exponent `v` is deterministic `O(nL)`, complete at `C_G = 10^6`, and weakly sound for `L < h < 2L` at `C_0 = 2^44`, no exceptional class | guard3 Proposition 3.3 | audited PASS (re-audited) |
| (I-LET1) letter conditional moments | for `Z(mu) = sum_a (X_a - mu_a)^2` with `mu_a = lambda L p_a^mu + L/60` and `p^mu = p(g)`: `E[Z|W] = 29L/300 + lambda^2 sum_a (count_a(W) - L p_a^mu)^2`; `Var(||H||^2 | W) <= L/5 + L^2/100`; covariance term `= -(532/1125) lambda sum_a count_a(W) dev_a(W)`, absolute `<= L^2/2`; operator-norm bound `E[4 Var(Mvec.H|W)] <= (116/300) L * lambda^2 E[sum dev_a^2]`. The general centre `p^mu` is proved here (Section 4, one line from guard4's displayed identity) | guard4 Sections 3, 4.1–4.2 (Lemma 4.2 proof machinery) at `p^mu = p(g)` | audited PASS at `p^mu = p(g)` |
| (I-LET2) letter median step | groups of sizes differing by at most 1, min group size `m >= n/(2G)` above the gate; if each group deviates towards the centre with probability `<= 1/4`, the median deviates with probability `<= exp(-G/8)` (Hoeffding for Bernoulli sums) | guard4 Definition 2.0, Theorem C proof, Lemma 2.2 partition arithmetic | audited PASS |
| (I-TINY) tiny emptiness | no pair `(S,g)` with `L < h < 2L`, `S` primitive, `p_a(S) = p_a(g)` for all `a`, `gamma_Let < 1/(250 sqrt L)`, `max|Delta| < 1/(2h)` (all `e = h_1 - L_1 >= 1`; `e >= 2` is EMPTY-TINY-E2, `e = 1` is its Section 4.3 corollary); `g` primitivity and `E_9` not assumed | [full-read-bl-e9word-506.md](full-read-bl-e9word-506.md) Theorem EMPTY-TINY-E2 + Section 4.3 | audited PASS with repairs R-E1–R-E3, repairs applied in tree |
| (I-MECH) tag mechanism | *if* `(GUARD)` holds at `C_0^g`, the composite (branch ∧ guard) is `(P-sound)` at `C_0 = 5 max(C_0^{slice}, C_0^g)` for tags 7, 8, 11, keeping home classes | guard2 Section 5 (via length-guard Section 5 and anchor-soundness Section 5.4) | audited PASS at that conditional scope |
| (I-LN2) | `69/100 < ln 2 < 7/10` | rw/wholeread verifier [A] (`atanh(1/3)` series); re-checked in verifier [A] here | audited finite bracket |

No import from the unaudited guard-close reconciliation is used in the proof of Theorem SG; in particular Theorem GC (weak form for `Psi_W`) is not assumed.

## 3. The test `Psi_U` and its runtime

Input: reads `Y_1..Y_n` (each length `L >= 2`), candidate `g` (`|g| = L`), integer `u >= 3`. Output accept/reject. `Psi_U` uses neither `h` nor `B`, and is deterministic.

0. *Gate.* If `n < 10^7 L(u + ceil(log2 L) + 3)` reject.
1. *Primitivity.* Reject if `g` is a nontrivial repetition (as in wholeread step 1: trial-division divisor check, `O(L^{3/2})`).
2. *Conjuncts* (accept iff every applicable conjunct accepts):
   - **(V)** guard2's variance test (I-VTEST) at exponent `u+2`: accept iff for every letter `a`, `Var_hat_a <= V_a(g) + tau(n,u+2)`, `tau(n,v) = 6L sqrt(0.05 L v/n)`, `V_a(g) = 19 c_a(g)/400 + 59(L-c_a(g))/3600`.
   - **(S)** if `L <= 17`: guard3's `Psi_{L-1}` at exponent `u+34` (I-SMALL), including its own gate.
   - **(UM)** if `L >= 18`: for every letter `a`, `|Xbar_a/L - (lambda p_a(g) + 1/60)| <= tau_UM`, `tau_UM^2 = 256(u+3)/(nL)`, `Xbar_a` the empirical mean count.
   - **(BND)** if `L >= 18`: for every `s = 1..L-1` and letters `a,b`, `|xibar_{s,a,b} - R_g(s;b,a)| <= tau_B`, `xibar` the empirical mean of `xi_{s,a,b}(Y_i) = M(a,Y_{i,0}) M(b,Y_{i,L-s})`, `tau_B^2 = 64(u+4+ceil(log2(16L)))/n` (exactly wholeread component (b)).
   - **(Q)** if `L >= 18`: partition the `n` reads into `G_Q = 6u+25` consecutive groups of sizes differing by at most 1. For group `j` let `Xbar_j` be its letter-count mean vector and `Qhat_j = (1/|group_j|) sum_{i in j} sum_a (X_{i,a} - Xbar_{j,a})^2`. Let `Qmed` be the median of the `Qhat_j` (deterministic linear-time selection). Reject if `Qmed > 29L/300 + tau_Q`, `tau_Q^2 = 49 L^2 (u+2)/n`. Component (Q) does not use `g`.

*Runtime (proved here, modulo imported component costs).* Below the gate: `O(1)` compares plus `O(L) <= O(nL)` to read `g`. Above the gate `n >= 10^7 L`: step 1 is `O(L^{3/2}) <= O(L^2) <= O(nL)` (wholeread Section 3 accounting). (V) is `O(nL)` by (I-VTEST) (letter counts and sums of squares). (S) is `O(nL)` by (I-SMALL) over the bounded range `L <= 17`. For `L >= 18`: (UM) reuses one pass of letter counts, `O(nL)`; (BND) preprocessing is `O(L^2) <= O(nL)` above the gate and per-read accumulation is `16(L-1)` products as in wholeread Section 3, `O(nL)`, with the exact integer comparison `|Acc*L - 3136*n*Cnt_g|^2 <= 3136^2 L^2 n * 64(u+4+ceil(log2(16L)))` there; (Q) computes per-group sums `sum X_{i,a}`, `sum X_{i,a}^2` in the same letter-count pass (`Qhat_j = sum_a (S2_{j,a}/m_j - (S1_{j,a}/m_j)^2)`, exact rationals on `O(log(nL))`-bit words in the guard4 Lemma 2.2 accounting), and median selection is `O(G_Q) <= O(nL)` above the gate since `n >= 10^7 L u > G_Q`. The comparison `Qmed > 29L/300 + tau_Q` is exact: for rational `q`, `q > c + tau_Q` iff `q > c` and `(q-c)^2 > tau_Q^2`. UM and variance-test comparisons are likewise exact by squaring rationals. Total worst-case `O(nL)` word-RAM for `n >= 1` with an absolute constant (sum of component constants). `[]`

## 4. Population identities and the deterministic case split (proved here)

Fix `L >= 18`, `u >= 3`, `S in C_506` with `L < h < 2L` (`h = |S|`, `g_0 = h-L`), and a primitive length-`L` word `g` (non-primitive `g` is rejected by step 1). Notation as in wholeread Section 1.1: `Delta_{s,a,b} = R_S(g_0+s;b,a) - R_g(s;b,a)`, `p_a(X)` letter frequencies.

Define the candidate-independent letter-variance excess and the letter-frequency term
```
Wlet(S)  = lambda^2 * W_block(S),
Pdiff(S,g) = lambda^2 L^2 * sum_a (p_a(S) - p_a(g))^2,
gamma_Let(S,g) = Wlet(S) + Pdiff(S,g)      (guard4 Section 4.1 identity (I-LET1) with mu = mu(g))
Dmax(S,g) = max_{s,a,b} |Delta_{s,a,b}|.
```

**Lemma CV (letter-count variance, all `h >= L`; proved here from (I-VAR)).**
`Var_S(X_a) <= (27/100) L` for every letter `a` and every truth length `h >= L`.

> **REFUTED 2026-12-13 (do not use; kept as history).** For the repository's contiguous-window read model (`SourceFaithfulIs.Genome.window` then `noisy5Law`), `S = A^13 C^14`, `h = 27`, `L = 18`, `a = A` gives `Var_t(C_A) = 34/3` and hence `Var(X_A) >= (196/225)(34/3) = 6664/675 > 243/50 = (27/100)18`. The instance is primitive, has `18 < 27 < 36`, and lies in `C_506(18)` (its own-length 18-spectrum fibre is one rotation class), so it is inside this note's scope. Kernel-checked endpoint: `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` (`#print axioms`: `propext, Classical.choice, Quot.sound`); independent review and scope check: [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md). The proof below is the historical proof; its `Var(C_a) <= L/4` step uses the hypergeometric variance of a uniform `L`-subset, which is not the variance of a contiguous window.

*Proof.* `Var(X_a) = E[Var(X_a|C_a)] + lambda^2 Var(C_a)` (law of total variance over the clean count `C_a`). By (I-VAR), `E[Var(X_a|C_a)] = 59L/3600 + (112/3600) E[C_a] <= 59L/3600 + 112L/3600 = 171L/3600` (as `E[C_a] = L p_a <= L`), and `Var(C_a) = L p_a(1-p_a)(h-L)/(h-1) <= L/4` (since `p_a(1-p_a) <= 1/4` and `(h-L)/(h-1) <= 1`, with value `0` at `h = L`). Hence `Var(X_a) <= L(171/3600 + (196/225)(1/4)) = (955/3600)L <= (27/100)L` (verifier [B]). `[]`

*General centre of (I-LET1) (proved here from guard4's displayed identities).* Guard4 displays `E[X_a|W] = lambda count_a(W) + L/60`; hence for every `p^mu` with `sum_a p^mu_a = 1`, `E[X_a|W] - mu_a(p^mu) = lambda (count_a(W) - L p^mu_a)`, and the variance terms in (I-LET1) involve `p^mu` only through `sum_a Mvec_a = 0`, which holds for every such `p^mu`. Thus the displayed (I-LET1) at `p^mu = p(S)` follows from the audited statement at `p^mu = p(g)`; no additional guard4 audit scope is used.

**Lemma Q0 (centred letter statistic; proved here from (I-LET1)).**
Let `muS_a = lambda L p_a(S) + L/60` and `Z* = sum_a (X_a - muS_a)^2` for one read. Then
```
E_S[Z*] = 29L/300 + Wlet(S),        Var_S(Z*) <= L^2 (1 + 3 Wlet(S)).
```

*Proof.* This is (I-LET1) with `p_a^mu = p_a(S)`: `E[Z*|W] = 29L/300 + lambda^2 sum_a dev_a(W)^2` with `dev_a(W) = count_a(W) - L p_a(S)`, `sum_a dev_a = 0`, and averaging over `W` gives `lambda^2 W_block(S) = Wlet(S)`. For the variance, `Var(Z*) = E[Var(Z*|W)] + Var(E[Z*|W])`. Conditional on `W`, write `Z* = ||Mvec + H||^2` with `Mvec_a = lambda dev_a(W)` as in guard4 Lemma 4.2. By (I-LET1): `Var(||H||^2|W) <= L/5 + L^2/100`; `E[4 Var(Mvec.H|W)] <= (116/300) L * Wlet(S)` (since `lambda^2 E[sum dev_a^2] = Wlet(S)`); the covariance term is at most `L^2/2` in absolute value. Also `Var(E[Z*|W]) = Var(Y)` for `Y = lambda^2 sum dev_a^2 >= 0` with `E[Y] = Wlet(S)` and `Y <= lambda^2 * 2L^2 <= 2L^2` (nonnegative count vectors summing to `L` have squared norm `<= L^2`, so `sum dev_a^2 <= 2L^2`), hence `Var(Y) <= E[Y^2] <= 2L^2 Wlet(S)`. Summing: `Var(Z*) <= (L/5 + L^2/100 + L^2/2) + ((116/300)L + 2L^2) Wlet(S) <= L^2 (1 + 3 Wlet(S))` for `L >= 18` (verifier [C]: `L/5 + (51/100)L^2 <= L^2`, `(116/300)L <= L^2`). `[]`

**Lemma SPLIT (population separation; proved here from (I-TINY) and the definitions).**
*For every pair `(S,g)` as above, at least one of the following holds:*
- *(BND)* `Dmax(S,g) >= 1/(50h)`;
- *(UM)* some letter `a` has population letter-mean gap `gamma_a := lambda |p_a(S)-p_a(g)|` with `gamma_a^2 >= 49/(225 L^4)` (small-letter case: `gamma_a >= lambda/(Lh)`) *or* `gamma_a^2 >= 1/(2000 L^3)` (letter-large case: `Pdiff >= gamma_Let/2`);
- *(Q)* `Wlet(S) >= 1/(500 sqrt L)`.

*Proof.* If `Dmax >= 1/(50h)` we are in (BND). Else `Dmax < 1/(50h) < 1/(2h)`.

*Case `gamma_Let < 1/(250 sqrt L)`.* If `p_a(S) = p_a(g)` for all `a`, the pair contradicts (I-TINY) (all its hypotheses hold: `Dmax < 1/(50h) < 1/(2h)` and `gamma_Let < 1/(250 sqrt L)`); hence `p(S) != p(g)`, so some `a` has `p_a(S) != p_a(g)`, `|p_a(S)-p_a(g)| = |L c_a(S) - h c_a(g)|/(Lh) >= 1/(Lh)` (nonzero integer numerator), and `gamma_a >= lambda/(Lh) > lambda/(2L^2)`, i.e. `gamma_a^2 > lambda^2/(4L^4) = 49/(225L^4)` (using `h < 2L`).

*Case `gamma_Let >= 1/(250 sqrt L)`.* Since `gamma_Let = Wlet + Pdiff`, either `Wlet >= gamma_Let/2 >= 1/(500 sqrt L)` — case (Q) — or `Pdiff >= gamma_Let/2 >= 1/(500 sqrt L)`. In the latter case `sum_a (p_a(S)-p_a(g))^2 = Pdiff/(lambda^2 L^2) >= 1/(500 lambda^2 L^2 sqrt L)`, so some `a` has `(p_a(S)-p_a(g))^2 >= sum/4`, and `gamma_a^2 = lambda^2 (p_a(S)-p_a(g))^2 >= 1/(2000 L^2 sqrt L) >= 1/(2000 L^3)` (as `sqrt L <= L`). `[]`

Note that no LIN9, letter-median-per-candidate, or `(I-W)` ingredient is used: the former class-(C) letter case is split into its `Wlet` part (separated by the candidate-independent (Q)) and its `Pdiff` part (separated by (UM)).

## 5. Uniform concentration events (proved here from (I2) and Section 4)

Fix `L >= 18`, `u >= 3`, `S in C_506` with `L < h < 2L`, `B >= h`, and assume `n >= 2^200 N*(B,L,2^-u)`. Throughout, (I1) gives `n >= 2^200 * h^4 u/(52500 L) >= 2^200 L^3 u/52500` (using `h > L`). The gate in step 0 may be assumed (below the gate `Psi_U` rejects deterministically). Define the good events:

- `E_BND`: for all `s,a,b`, `|xibar_{s,a,b} - E_S xi_{s,a,b}| <= tau_B`.
- `E_UM`: for all `a`, `|Xbar_a/L - E_S[X_a/L]| <= tau_UM`.
- `E_Q`: `Qmed > 29L/300 + tau_Q` (this event is only needed, and only asserted with the stated probability, under the additional hypothesis `Wlet(S) >= 1/(500 sqrt L)` of Lemma SPLIT case (Q)).

**Proposition CONC.** *`Pr[E_BND^c] <= 2^{-(u+2)}`, `Pr[E_UM^c] <= 2^{-(u+2)}`, and under `Wlet(S) >= 1/(500 sqrt L)`, `Pr[E_Q^c] <= 2^{-(u+2)}`.* **Restored scope (2026-12-13):** the `(UM)` and `(Q)` bounds are restored for `L < |S| < 2L` under `D(S) <= L/4` by Lemma CV_cond and Theorem SG-2L of [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md); for `D(S) > L/4` the repair note's `U'` conjunct rejects every candidate instead. The `h = L` completeness use is also under `D = 0 <= L/4`; `h >= 2L` remains open. The `(BND)` bound is unaffected.

*Proof.* *(BND)* By (I-BND), `Var(xi) <= 4` and centred range `< 2`. Above the gate `tau_B <= 1/500`: `tau_B^2 = 64(u+4+ceil(log2(16L)))/n <= 128/(10^7 L) <= 128/(10^7 * 18) < 1/500^2` (using `ceil(log2(16L)) <= ceil(log2 L)+4`, so `u+4+ceil(log2(16L)) <= 2(u+ceil(log2 L)+3)`; verifier [C]). Bernstein (I2) with denominator `<= 8 + (4/3) tau_B < 9` gives per-coordinate failure `<= 2 exp(-n tau_B^2/9) = 2 exp(-(64/9)(u+4+ceil(log2(16L)))) <= 2^{-(u+2)}/(16L)` (using `(64/9)(u+4+C) >= (u+3+C) ln 2` by (I-LN2) and `16L <= 2^C`, `C = ceil(log2(16L))`; exactly the wholeread Section 4 calculation). Union over `16(L-1)` coordinates gives `<= 2^{-(u+2)}`.

*(UM)* By Lemma CV, `sigma_a^2 = Var(X_a/L) <= 27/(100L)`, centred range `<= 1`. Above the gate, `tau_UM^2 = 256(u+3)/(nL) <= 256/(10^7 L^2) < 1/(10000 L^2)`, so `tau_UM <= 1/(100L)` and the Bernstein denominator is `<= 27/(50L) + (2/3)(1/(100L)) = 41/(75L)`. The exponent is at least `256(u+3)/L / (41/(75L)) = (19200/41)(u+3) >= (u+5) ln 2` (verifier [C], using (I-LN2)), so each letter fails with probability `<= 2^{-(u+4)}`; union over 4 letters `<= 2^{-(u+2)}`.

*(Q)* Let `W = Wlet(S) >= 1/(500 sqrt L)`. Partition into `G_Q = 6u+25` groups (odd), min group size `m >= n/(2G_Q)` by (I-LET2) above the gate. For group `j`, with `A_j` the group average of `Z*` (Lemma Q0) and `corr_j = sum_a (Xbar_{j,a} - muS_a)^2`, the exact identity `Qhat_j = A_j - corr_j` holds (group-mean centring). Set `tau_Q^2 = 49 L^2 (u+2)/n`. First, `tau_Q < W/4`: `16 tau_Q^2/W^2 <= 16 * 49 L^2 (u+2)/n * 250000 L <= (196000000 * 52500 * 5/3)/2^200 < 1` (using `W^2 >= 1/(250000 L)`, `n >= 2^200 L^3 u/52500`, `(u+2)/u <= 5/3`; verifier [C]). Call group `j` *bad* if `Qhat_j <= 29L/300 + tau_Q`. If `A_j >= E[Z*] - W/2` and `corr_j <= W/4`, then `Qhat_j >= (29L/300 + W) - W/2 - W/4 = 29L/300 + W/4 > 29L/300 + tau_Q`, so `j` is not bad. Hence
`Pr[j bad] <= Pr[A_j < E Z* - W/2] + Pr[corr_j > W/4]`.
By Chebyshev and Lemma Q0, the first term is `<= [L^2(1+3W)/m]/(W/2)^2 = 4L^2(1+3W)/(mW^2)`. The function `(1+3W)/W^2` is decreasing in `W > 0`, and `W >= 1/(500 sqrt L)` with `sqrt L >= 4` (`L >= 18`) gives `(1+3W)/W^2 <= 250000 L (1 + 3/2000)`; with `m >= n/(2G_Q)` and `G_Q/u <= 43/3` (`75 <= 25u`), the ratio is `<= (2003000 * 52500 * 43/3)/2^200 <= 1/8` (verifier [C]). For the second term, `corr_j > W/4` implies `|Xbar_{j,a} - muS_a| > sqrt(W)/4` for some `a`; in fraction units `X_a/L` the deviation is `d = sqrt(W)/(4L)`. Bernstein (I2) per `(j,a)` with Lemma CV (`sigma^2 <= 27/(100L)`, range `<= 1`) has exponent at least `m * 3/(16960 L^2)` (using `W >= 1/(500L)`, monotonicity of `d^2/(2sigma^2+(2/3)d)` in `d`, and `sqrt(W)/(4L) <= 1/(4L)` at the lower endpoint; algebra in verifier [C] inputs), which is `>= coeff_corr * 2^200 > 42/10 > ln 64` with `coeff_corr = 3*18*3/(43*105000*16960)` (verifier [C]); hence each `(j,a)` fails with probability `<= 1/32`, and the union over `a` is `<= 1/8`. Thus `Pr[j bad] <= 1/4` for every `j`. By (I-LET2)'s median step, `Pr[Qmed <= 29L/300 + tau_Q] <= exp(-G_Q/8) <= 2^{-(u+2)}` (since `(6u+25)/8 >= (u+2) ln 2` by (I-LN2): `(6u+25)/8 >= (7/10)(u+2)` iff `60u+250 >= 56u+112`; verifier [C]). This is `Pr[E_Q^c]`. `[]`

## 6. Completeness (proved here from imports)

*If `|S| = L`, `g` a rotation of `S`, `n >= 2^29 L(u+lnL)`, then `Pr[Psi_U accepts g] >= 1-2^-u`.*

*Proof.* The gate conversion `u + ceil(log2 L) + 3 <= 3(u + ln L)` (wholeread Section 4, using `ln 2 >= 1/2`) shows `n` is above the step-0 gate since `2^29 >= 3*10^7`. Assign each conjunct failure `<= 2^{-(u+2)}`; the sum of four is `<= 2^-u`. (In the `L <= 17` branch there are only (V) and (S).)

- *(V)* at exponent `u+2` by (I-VTEST): failure `<= 2^{-(u+2)}` provided `n >= 2^28 L(u+2+lnL)`; this follows from `n >= 2^29 L(u+lnL)` since `2(u+lnL) >= u+2+lnL` (as `u+lnL >= 2`).
- *(S)* (`L <= 17`) at exponent `u+34` by (I-SMALL): failure `<= 2^{-(u+34)}` provided `n >= 10^6 L(u+34+lnL)`; this follows since `u+34+lnL <= 14(u+lnL)` (iff `34 <= 13u + 13 ln L`, true for `u >= 3`) and `14*10^6 <= 2^29` (verifier [B]).
- *(UM)* (`L >= 18`): the Proposition CONC calculation with `Var(X_a/L) <= 27/(100L)` (Lemma CV also covers `h = L`) gives failure `<= 2^{-(u+2)}` at the gate.
- *(BND)* (`L >= 18`): wholeread Section 4 component (b) calculation (imported (I-BND)) gives failure `<= 2^{-(u+2)}` (means are `R_g` under `h = L`).
- *(Q)* (`L >= 18`): under `h = L` and `g` a rotation, `mu(g) = muS` and `Wlet(S) = 0`, so `Z* = Z(g)` of guard4's letter component at exponent `u+2` (its `G = 6(u+2)+13 = 6u+25`, `tau_L^2 = 49L^2(u+2)/n`), and `Qhat_j <= A_j` pointwise, hence `Qmed <= median_j A_j`. By (I-LET2)/guard4 Theorem C letter passage at exponent `u+2` (gate: `10^7 L((u+2)+ceil(log2 L)+1) = 10^7 L(u+ceil(log2 L)+3)`, exactly step 0), `Pr[median A_j > 29L/300 + tau_Q] <= 2^{-(u+4)} <= 2^{-(u+2)}`. `[]`

## 7. Strong soundness (proved here)

*If `|S| > L` and `n >= 2^200 N*(B,L,2^-u)` with `S in C_506`, `|S| <= B`, then `Pr_S[exists length-L g : Psi_U accepts g] <= 2^-u`.*

*Proof.* Non-primitive `g` are rejected deterministically, so only primitive `g` matter. Split on `h = |S|`.

*Case `h >= 2L`.* Acceptance by `Psi_U` implies acceptance by (V) at exponent `u+2`. By (I-VTEST) strong soundness, `Pr[exists g : (V) accepts g] <= 2^{-(u+2)}` provided `n >= 2^28 N*(B,L,2^{-(u+2)})`. By (I7), `N*(B,L,2^{-(u+2)}) <= 25 N*(B,L,2^-u)` and `25 * 2^28 <= 2^200` (verifier [B]), so the hypothesis `n >= 2^200 N*(B,L,2^-u)` implies it. Hence `Pr[exists g accepted] <= 2^{-(u+2)} <= 2^-u`. (This case is uniform in `L`, including `L <= 17`.)

*Case `L <= 17`, `L < h < 2L`.* Acceptance implies (S) accepts. By (I-SMALL) at exponent `u+34`, each fixed `g` is accepted with probability `<= 2^{-(u+34)}` provided `n >= 2^44 N*(B,L,2^{-(u+34)})`. By (I7) with shift `34`, `N*(B,L,2^{-(u+34)}) <= 5^17 N*(B,L,2^-u)` and `2^44 * 5^17 <= 2^200` (verifier [B]). Union over all `4^L <= 4^17 = 2^34` length-`L` words: `Pr[exists g] <= 2^34 * 2^{-(u+34)} = 2^-u`.

*Case `L >= 18`, `L < h < 2L`.* By Proposition CONC, `Pr[E_BND ∩ E_UM ∩ E_Q'] >= 1 - 3*2^{-(u+2)} >= 1 - 2^-u`, where `E_Q'` is `E_Q` under the hypothesis of Lemma SPLIT case (Q) (outside that case (Q) is not needed). We show that on this intersection no primitive `g` is accepted by `(UM) ∧ (BND) ∧ (Q)`. Suppose `g` is accepted by all three. Apply Lemma SPLIT to `(S,g)`:
- *(BND case)* Some coordinate has population gap `|Delta_{s,a,b}| >= 1/(50h) > 1/(100L)`. Acceptance and `E_BND` give `|Delta| <= 2 tau_B`. But `4 tau_B^2/(1/(100L))^2 <= (256*10000*52500/2)/2^200 < 1` (using `ceil(log2(16L)) <= L` for `L >= 8` — induction from `16*8 <= 2^8`, verifier [C] grid — `(u+4+L)/(Lu) <= 1/2` for `u >= 3, L >= 18`, and `n >= 2^200 L^3 u/52500`), i.e. `2 tau_B < 1/(100L)`. Contradiction.
- *(UM case)* Some `a` has `gamma_a` as in Lemma SPLIT. Acceptance and `E_UM` give `gamma_a <= 2 tau_UM`. Sub-case `gamma_a^2 >= 49/(225L^4)`: `4 tau_UM^2/gamma_a^2 <= (230400*52500*2/49)/2^200 < 1` (verifier [C]). Sub-case `gamma_a^2 >= 1/(2000L^3)`: `4 tau_UM^2/gamma_a^2 <= (2048000*52500*2/18)/2^200 < 1` (verifier [C]). Contradiction either way.
- *(Q case)* `Wlet(S) >= 1/(500 sqrt L)`. Acceptance by (Q) means `Qmed <= 29L/300 + tau_Q`, contradicting `E_Q`. Contradiction.

Hence on the intersection no `g` is accepted by `Psi_U`, and `Pr[exists g accepted] <= 3*2^{-(u+2)} <= 2^-u`. `[]`

*General `delta`.* For `0 < delta <= 1/8` put `u = ceil(log2(1/delta)) + 2 >= 5`; then `2^-u <= delta/4` and by (I7) `N*(B,L,2^-u) <= 25 N*(B,L,delta)`. If `n >= 2^205 N*(B,L,delta)` then `n >= 2^200 N*(B,L,2^-u)` (since `25*2^200 <= 2^205`, verifier [B]), so the integer form gives `Pr[exists g] <= 2^-u <= delta`. Combined with Section 6 (whose completeness hypothesis at this `u` is absorbed by `N*(B,L,delta) >= 10^-8 L(t+lnL)`, `t = log2(1/delta)`, with a factor `>= 2^176` to spare), this is Theorem SG. `[]`

## 8. What `X10'` becomes, and which status lines change

`Psi_U` is a length decision for `|S| > L` plus a true-candidate verifier at `|S| = L`, but it is **not** by itself a `(P-sound)` certificate verifier for a `B = L` branch: under a length-`L` truth, a wrong length-`L` candidate `g` that is homometric to `S` (same letter frequencies and same lag-pair counts at every lag; e.g. the audited `L = 6` pair `(0,0,1,1,0,1)`, `(0,0,1,0,1,1)` of [pair-spectrum-phase-ambiguity-506.md](pair-spectrum-phase-ambiguity-506.md)) has identical UM, BND and Q population values, so `Psi_U` accepts it with high probability. (This is a limitation of `Psi_U`, not a counterexample to Theorem SG, whose soundness quantifies over `|S| > L` only.) The composition use of a guard is therefore exactly the guard2 Section 5 mechanism (I-MECH): a branch's own slice-sound certificate handles `|S| = L` wrong candidates, and the strong guard handles `|S| > L` with no candidate union.

Precisely, with Theorem SG in place of the conditional hypothesis of (I-MECH):

1. **Tags 7, 8, 11 (composite branch ∧ `Psi_U`) become `(P-sound)`** at `C_0 = 5 max(C_0^{slice}, 2^205) <= 2^208` (general-`delta` form; slice constants `<= 3*10^13` by (I-MECH)), keeping home classes `H_ACAG^bal`, `R1`, `A_dag`. This instantiates the conditional upgrade recorded in [full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md) Section 5. It does not upgrade the ungated branches alone (their full `(P-sound)` remains refuted as imported there), and it does not enlarge any home class.
2. **`X10'` still needs its decoder half.** `X10'` ([composition3-promise-506.md](composition3-promise-506.md) Section 3.2, obligation `X10'` on `H_10 = {S : |S| = L}`) is discharged **if** there is an `O(nL)` branch with **(P-complete) on the full `H_10`** at some `c_10 N*` and a certificate verifier that is **slice-sound at `B = L`** (wrong length-`L` candidates rejected when `|S| = L`); composing that verifier with `Psi_U` then gives full `(P-sound)` at `C_0 = 5 max(C_0^{slice}, 2^205) <= 2^208` if `C_0^{slice} <= 2^205` (verifier [B]). A slice-sound certificate verifier is sufficient for the `|S| = L` half, not necessary: the necessary condition is `(P-complete)` on `H_10` plus `(P-sound)` on the slice `B = L` (a branch can be `(P-sound)` without its verifier rejecting every wrong `g`, if it never outputs one). Two further conditions are separate: `|g| <= B` holds because the guard is only run on `|g| = L <= B`; `(O3)` (exact `O(L)`-per-read evaluation of `q_g(y)`) is a property of a likelihood-based verifier that a generic certificate verifier does not automatically supply. No such branch is known: composition3 Section 6.4 records `X10'` `(P-complete)` only on subclasses (`H_V`, `R1`, alignment `(H)` subclasses, etc.) and no `O(nL)` decoder for all primitive length-`L` words. **So `X10'` remains OPEN: its guard/`(P-sound)`-vs-long-truths half is supplied by Theorem SG only on `L < |S| < 2L`, and there by `Psi_U'` via Theorem SG-2L of [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md); `h = 2L` and `h > 2L` remain open, as does the decoder half.**
3. **`U_aud'''` and `C = 2^4149` are unchanged**: we do not recompute `U_aud'''`; the old roster remains valid and may be enlarged, since the tag upgrades can only add promise-certified branches. `C = 2^4149` is unchanged because every constant is dominated by `2^4148` (`125 * 2^208 < 2^4148`, verifier [B]).

Status lines refreshed after the audit (only the top Status line of each named note is edited):

- [full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) (status, Section 0 residual bullet, Section 8 verdict, Section 9, ledger): `(GUARD)` for `L<h<2L` OPEN → strong form **proved** for `Psi_U` (Theorem SG here); `(FEAT)`/`Psi_W` weak-soundness statements unchanged.
- [full-read-bl-rw-506.md](full-read-bl-rw-506.md), [full-read-bl-rw-tiny-506.md](full-read-bl-rw-tiny-506.md), [full-read-bl-rw-tiny2-506.md](full-read-bl-rw-tiny2-506.md), [full-read-bl-rw-tiny3-506.md](full-read-bl-rw-tiny3-506.md), [full-read-bl-rw-tiny4-506.md](full-read-bl-rw-tiny4-506.md), [full-read-bl-wplus-506.md](full-read-bl-wplus-506.md), [full-read-bl-stable-506.md](full-read-bl-stable-506.md): `(GUARD)` OPEN / remaining-range lines → strong form proved here (tiny emptiness already recorded; the remaining ranges stay empty).
- [full-read-bl-e9word-506.md](full-read-bl-e9word-506.md) Section 8/ledger and [full-read-bl-e9word-audit-506.md](full-read-bl-e9word-audit-506.md) Section 5 item 4: strong-form uniformity (listed as a remaining transfer item) → supplied here. The e9word note's own "(GUARD) not claimed" scope statement is historical and unchanged.
- [full-read-bl-guard-506.md](full-read-bl-guard-506.md) Section 0/4.5/6, [full-read-length-guard-506.md](full-read-length-guard-506.md) Section 6.1, [full-read-bl-guard2-506.md](full-read-bl-guard2-506.md) status and Section 4, [full-read-bl-guard3-506.md](full-read-bl-guard3-506.md) Sections 6.1/6.4, [full-read-bl-guard4-506.md](full-read-bl-guard4-506.md), [full-read-bl-guard5-506.md](full-read-bl-guard5-506.md), [full-read-bl-hierarchy-506.md](full-read-bl-hierarchy-506.md), [full-read-bl-mi-506.md](full-read-bl-mi-506.md), [full-read-bl-mi-truescale-506.md](full-read-bl-mi-truescale-506.md), [full-read-bl-estar-506.md](full-read-bl-estar-506.md): every "`(GUARD)` for `L<h<2L` OPEN" / "strong form needs uniformity" line → strong form **proved** (Theorem SG); each note's own results (obstructions for named guard classes, conditional routes) are unchanged. Guard3 Section 6.4's "proof-technique gap" is closed by composite concentration over `O(L)` statistics, not by a candidate union.
- [full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md) Sections 0/5/6 (items 1–14): the weak-form reconciliation stands; its Section 5 "strong form OPEN" and item 15's "`X10'` remains open" are refined as in items 1–2 above (guard half supplied; `X10'` decoder half open; tags 7/8/11 composite `(P-sound)` upgraded).
- [composition3-promise-506.md](composition3-promise-506.md) Section 6.4 table rows for tags 7, 8, 11 and [shared-verify-composition-506.md](shared-verify-composition-506.md) tag table: composite `(P-sound)` OPEN/refuted-ungated → **proved** at `C_0 <= 2^208` via (I-MECH) + Theorem SG; rows for `X9'`/`X10'` as whole obligations stay OPEN (no full-home-class `(P-complete)` branch), and Theorem 3.1'' / `U_aud'''` / `C` are unchanged.

## 9. Finite verifier

`python3 docs/research/verify_506_full_read_bl_guard_strong.py` (standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision; about 33 s). It checks: [A] the `ln 2` bracket `69/100 < ln2 < 7/10` by the `atanh(1/3)` series with geometric tail; [B] the constant arithmetic (`2^29 >= 14*10^6`, `2^28*25 <= 2^200`, `2^44*5^17 <= 2^200`, `25*2^200 <= 2^205`, `5*2^205 <= 2^208`, `125*2^208 < 2^4148`, and the exact refutation `(196/225)(34/3) > (27/100)18` of Lemma CV; the historical `955/3600 <= 27/100` line is kept but relabelled conditional on the refuted hypergeometric input); [C] every ratio/exponent inequality of Sections 5–7 in worst-case monotonic form (BND ratio, UM-small and UM-pdiff ratios, `tau_Q < W/4`, Q-group Chebyshev `<= 1/8`, Q-correction Bernstein exponent `> ln 64`, UM exponent `(19200/41)(u+3) >= (u+5)ln2`, `tau_B <= 1/500`, median step `(6u+25)/8 >= (u+2)ln2`, `G/u <= 43/3`, `16L <= 2^L` on `L=8..5000`, Lemma Q0 constant parts); [D] all binary primitive pairs at `L=2..6`, `h=L+1..2L-1` (`241428` pairs), checked exactly: no pair with `p` equal, `gamma_Let < 1/(250 sqrt L)` (squared form) and `Dmax < 1/(50h)` (finite instance of (I-TINY) at the `1/(50h)` scale), the `1/(Lh)` letter-gap quantum, the Lemma SPLIT alternatives `(BND)` or `(UM)` or `(Q)` outside that tiny residual in the repaired (R-1) case form, and `p` differs `=>` the UM-small quantum; [E] the group-partition arithmetic on a finite grid; [F] Lemma Q0 at the general centre `p^mu = p(S)` on `308` binary instances (`L=2..4`, `h=L..2L-1`), by exact enumeration of every read window of the real 4-letter substitution channel: `E[Z*] = 29L/300 + Wlet` and `Var(Z*) <= L^2(1+3Wlet)` (the R-4 repaired claim).

Recorded output 2026-12-12:

```
[ok] [A] ln2 < 7/10 by atanh(1/3) partial sum + geometric tail (exact)
[ok] [A] ln2 > 69/100 by the same partial sum (exact)
[ok] [B] C_G=2^29 dominates the wholeread gate constant 3*10^7
[ok] [B] C_G=2^29 >= 14*10^6 (small-L exponent-shift absorption)
[ok] [B] variance-test shift: 2^28 * 25 <= C0=2^200
[ok] [B] small-L shift: 2^44 * 5^17 <= 2^200 (X2'(c), shift 34)
[ok] [B] general-delta constant 25*C0 <= 2^205
[ok] [B] tag mechanism constant 5*2^205 <= 2^208
[ok] [B] 125*2^208 < 2^4148 (composition budget, C=2^4149 unchanged)
[ok] [B] ceil(2^4148 N*) <= 2^4149 N* for N* >= 1
[ok] [B] Lemma CV refuted: (196/225)(34/3) = 6664/675 > 243/50 = (27/100)18
[ok] [B] historical: 955/3600 <= 27/100, conditional on the refuted hypergeometric Var(C_a)
[ok] [C] BND ratio 4*tau_B^2/gap^2 < 1 (coeff 256*10000*52500/2 < C0)
[ok] [C] UM-small ratio < 1 (coeff 230400*52500*2/49 < C0)
[ok] [C] UM-pdiff ratio < 1 (coeff 2048000*52500*2/18 < C0)
[ok] [C] tau_Q < Wlet/4 (coeff 196000000*52500*5/3 < C0)
[ok] [C] Q-group Chebyshev ratio <= 1/8 (8*coeff < C0)
[ok] [C] Q-correction Bernstein exponent > 42/10 > ln64 (coeff*C0)
[ok] [C] UM exponent (19200/41)(u+3) >= (u+5)ln2 (slope + u=3 value *6)
[ok] [C] tau_B^2 <= 128/(10^7*18) < 1/500^2 (exact)
[ok] [C] 64/9 > ln2 upper bound 7/10 (BND exponent)
[ok] [C] Q median: (6u+25)/8 >= (u+2)*7/10 for u>=3 (linear, checked at u=3 + slope)
[ok] [C] G/u <= 43/3 for u>=3 (75 <= 25u)
[ok] [C] 16L <= 2^L for L=8..5000 (finite grid; induction in note)
[ok] [C] Var(Z*) constant part <= L^2 at L=18 (monotone in L)
[ok] [C] Var(Z*) Wlet coefficient (116/300)L <= L^2 at L=18
    NUMERIC-INT binary pairs checked=241428 tiny_bad=0 quantum_bad=0 split_bad=0 um_bad=0
[ok] [D] finite binary: no p-equal gamma-small Dmax<1/(50h) pair (tiny instance)
[ok] [D] finite binary: nonzero p-gap >= 1/(Lh) (quantum)
[ok] [D] finite binary: Lemma SPLIT alternatives (BND) or (UM) or (Q) outside the tiny residual (R-1 case form)
[ok] [D] finite binary: p differs implies the UM-small quantum (R-1)
[ok] [D] finite binary pair count is the full enumerated range
[ok] [E] group partition finite grid: balanced sizes, min >= n/(2G) for n>=2G
[ok] [F] Lemma Q0 exact at the general centre on 308 binary instances: E[Z*]=29L/300+Wlet, Var<=L^2(1+3Wlet)
OK: all guard-strong checks passed
```

The computations are evidence for the finite instances and exact constant identities in the listed ranges; the all-parameter statements are the propositions in Sections 4–7, built from the imported audited theorems listed in Section 2.

## 10. Limitations and failed approaches

- **Audited, with repairs R-1–R-6 applied.** Theorem SG is as strong as its weakest import plus the new arguments of Sections 4–7; the independent audit at `668e40c5` (PASS, no FAIL) checked exactly these steps: the monotonicity/worst-case steps in Proposition CONC (especially the Q-correction Bernstein exponent and the `(1+3W)/W^2` bound), the Lemma Q0 extension of guard4's Lemma 4.2 machinery to the centre `muS`, the group partition/median invocation for `Qmed` (as opposed to guard4's per-candidate `Zmed`), and the small-`L` exponent-shift bookkeeping.
- **`Psi_W` strong form not decided.** The candidate-union obstruction for `Psi_W` (per-candidate exponents `Theta(u)` vs `4^L` candidates; guard3 Section 6.4) is bypassed here by changing the test, not by a chaining argument for `Psi_W`. Uniformity over `Psi_W`'s letter median over the `O(L^3)` centre grid `mu(g)` would need a per-centre median exponent growing like `log L`; at fixed `u` the guard4 median exponent is `Theta(u)`, which does not pay `log L` — a proof-technique obstruction for that route (recorded, not an impossibility for `Psi_W`).
- **Guard2 variance test alone** has no margin for `L < h < 2L` with `h-L = O(1)` (gap `O(h-L)` against `Theta(L)` noise; guard2 Section 3.2, imported).
- **LIN9 uniformity not needed** in the main regime: the refined split of `gamma_Let` into `Wlet`/`Pdiff` replaces the `(FEAT)` letter case, so the MI/`E_9` difficulties of the `Psi_W` route do not arise for `Psi_U`. (For `L <= 17` the order-`(L-1)` test is used instead, where its variance bound is uniform.)
- **`Psi_U` does not reject wrong length-`L` candidates under a length-`L` truth** (homometric limitation, Section 8). It is a guard, not a complete `VERIFY_u` for `X10'`; the slice-sound half at `B = L` must come from the branch's own certificate mechanism (I-MECH).
- No lower bound, no milestone completion, no Lean claim. Exactly `eps = 1/20`. The composition constant `C = 2^4149` is unchanged and the old `U_aud'''` roster remains valid (the tag upgrades can only add certified branches; no home class grows).

## Ledger

- **Question.** Prove (Goal A preferred, B/C as fallbacks) the strong (uniform) form of the whole-read length guard for `L < h < 2L` (#506 milestone 2, exactly `eps = 1/20`, scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)): a single `O(nL)` test whose error is `<= 2^-u` simultaneously for all length-`L` candidates at sample size within the composition constant, by chaining/covering over candidate statistics or a composite concentration bound; state exactly what `X10'` then becomes and which status lines change. (Input context: [full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md) proves only the weak form for `Psi_W` and leaves the strong form open over the `4^L` union.)
- **Result.** **Update 2026-12-13: SUPERSEDED ON THE MAIN CLAIM.** Lemma CV is refuted for the contiguous-window read model by the kernel-checked `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` (independent review [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)); hence Proposition CONC's `(UM)`/`(Q)` bounds, the `Psi_U` error bound and Theorem SG are **OPEN**. On `L < |S| < 2L` the `(L,2L)` part is restored for `Psi_U'` by [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) Theorem SG-2L (after its audit repairs R-1..R-8); `h = 2L` and `h > 2L` remain open. Everything after this sentence is the historical record. **Goal A proved (modulo labelled audited imports) and independently audited** (`full-read-bl-guard-strong-audit-506.md` at `668e40c5`: PASS with repairs R-1–R-6, no FAIL; repairs applied here). New test `Psi_U` (primitivity ∧ guard2 variance test at `u+2` ∧ [`Psi_{L-1}` at `u+34` if `L <= 17` else UM ∧ all-lag boundary ∧ group-centred letter-variance median `Q`]) is deterministic, length-blind, worst-case `O(nL)`, complete at `C_G = 2^29`, and strongly sound for every `|S| > L` at `C_0 = 2^200` (integer `u`) / `2^205` (general `delta`): for `h >= 2L` the conjoined variance test (imported, strong); for `L <= 17 < h < 2L` the imported order-`(L-1)` test at `u+34` with the affordable `2^34` candidate union; for `18 <= L`, `L < h < 2L` uniform concentration over the `O(L)` boundary/letter statistics plus the candidate-independent `Qmed` statistic, with the deterministic split (boundary gap `>= 1/(50h)`) ∨ (letter-mean gap, via tiny-emptiness contrapositive or the `Pdiff` half of `gamma_Let`) ∨ (`Wlet >= 1/(500 sqrt L)`, via `Qmed`). Hence `(GUARD)` (strong) is proved for all `h > L` at `(2^29, 2^200)`. Tags 7, 8, 11 composite `(P-sound)` follows by the imported guard2 mechanism at `C_0 <= 2^208`; `X10'` still needs its decoder half (`(P-complete)` on full `H_10` + `(P-sound)` on the slice `B = L`, for which a slice-sound certificate is sufficient) and stays open; the old `U_aud'''` roster remains valid and `C = 2^4149` is unchanged. The strong form for `Psi_W` itself is not decided.
- **Epistemic class.** Proof here from independently audited imports (Section 2), plus exact finite arithmetic (Section 9). Independently audited at `668e40c5` (PASS with repairs R-1–R-6, applied here). No new axiom. No Lean, no milestone claim, no general lower bound.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; the audited imports of Section 2 at their stated scopes; `N*` as in composition3; `B >= |S|` in soundness clauses.
- **Evidence.** Sections 3–7; `verify_506_full_read_bl_guard_strong.py` recorded in Section 9 (ln2 bracket, budget/ratio/exponent constants, 241428 binary population pairs, partition grid); source notes/audits in Section 2.
- **Failed approaches.** Candidate union bound for `Psi_W` (`2L` exponent, unpayable); uniformity over `Psi_W`'s per-candidate letter median over the `O(L^3)` centre grid (`Theta(u)` median exponent cannot pay `log L` at fixed `u`); guard2 variance test alone for `L < h < 2L` (no margin at `h-L = O(1)`); LIN9/MI uniformity route (unnecessary after the `Wlet`/`Pdiff` split; `E_9` difficulties avoided). No counterexample to the strong form for `Psi_U` exists by the proof; no impossibility for `Psi_W` is claimed.
- **Recommended next packet.** `X10'` decoder half: an `O(nL)` `(P-complete)` decoder on the full `H_10` with `(P-sound)` on the slice `B = L` (a slice-sound certificate suffices) — the sole remaining item between Theorem SG and `X10'`. The audit and the status-line refresh of Section 8 are done in this packet.
- **Branch and commit.** Branch `research/506-s50-gsfix-20261212`, based on `origin/research/506-s50-gstrong-20261212` at `cdcef49d` with `origin/optimal-noisy` merged in (signed merge `1d4dd944`); the audit repairs are in `43687146` and the status-line refresh in the following commit. Not merged; no GitHub post.

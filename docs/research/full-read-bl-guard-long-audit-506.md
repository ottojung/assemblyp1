# Independent audit of the long-genome length guard: KEY-L, SPLIT-L, the `(V)` sum event and the guard2 Proposition 3.2 re-audit (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, not the author's note. Overall verdict: PASS with repairs (R-1, R-2, R-3 and the verifier items V-1, V-2); no FAIL and no counterexample to any load-bearing claim of the audited note.** Audited material: [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) and [verify_506_full_read_bl_guard_long.py](verify_506_full_read_bl_guard_long.py) at `dc069697` on `origin/research/506-s50-guard2l-20261213` (based on `origin/optimal-noisy` at `bb5ac8ab`). The audited note is itself labelled "packet research note (unaudited)"; this note is the independent audit it asks for. It proves no new theorem of the benchmark and repeats none of the author's proofs: the all-parameter arguments are re-derived by reading, and the finite/exact claims are checked by an independent verifier that shares no code with the shipped one.

Controlling plan and scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Companion verifier:
[`verify_506_full_read_bl_guard_long_audit.py`](verify_506_full_read_bl_guard_long_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision; about 13 s). It was written independently of the shipped verifier and shares no code with it. Recorded output is in Section 8.

Labels: **PASS**, **PASS with repair**, **FAIL** are verdicts on the audited note's claims; **proved here** means re-derived in this note; **imported audited** means a named note with an independent audit at that scope; **verified finite** means exact bounded computation, evidence for the listed instances only; **open** is unchanged from the source notes.

## 0. Verdict table

| # | Packet item | Verdict |
|---|---|---|
| 1 | Lemma KEY-L and Lemma SPLIT-L exactly as stated (small genomes, exhaustive) | **PASS** |
| 2 | The fourth-moment bound `mu4 <= (11/5)L^3` and exactly where `D <= L/4` is used | **PASS** |
| 3 | The `(V)` event's denominators, exponents and its concentration at the `N*` scale | **PASS with repair R-1** |
| 4 | The `(Q)`-event correlation algebra | **PASS** |
| 5 | `Psi_long` uses neither `h` nor `B`, and is worst-case `O(nL)` | **PASS** |
| 6 | The `L <= 17` completeness allocation with the added `(UM)`/`(BND)` conjuncts | **PASS with repair R-3** |
| 7 | Joining with SG-2L at `h = 2L`: no gap, no double counting of failure probability | **PASS** |
| 8 | Do the downstream composites really only need the guard (composition3, guard2)? | **PASS with repair R-2** |
| 9 | The guard2 counterexamples of Section 8 | **PASS** |
| 10 | The Section 8 membership arguments | **PASS** |
| 11 | Status honesty | **PASS** (with the notes of Section 7) |

Overall: **PASS with repairs.** No repair changes a theorem, an exponent, a constant of the final bound, a class or an open/proved label. R-1 is a local constant slip whose conclusion survives with the true value; R-2 is a restatement (`Psi_U` -> `Psi_long`) in one downstream row; R-3 is a citation of an import at a stronger exponent than its audited statement, and the allocations still close.

## 1. The model, the imports, and what this audit does not redo

The read model is the merged contiguous circular one of [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) Fact 1.1 (`noisy5Law S L y = (1/h) sum_t readChannel (1/20) (S.window L t) y`, kernel-checked `AssemblyP1.Noisy5BLGuardRandom.noisy5Law_eq_window`, reviewed in [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)). Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60`, `lambda = 14/15`.

The audited note's proof rests on the imports of its Section 2 at their audited scopes. This audit accepts those statements only as labelled and does **not** re-prove them; it checks the *new* argument built on them. The load-bearing imports are:

- (I1)/(I7): the `N*` lower bound `N*(B,L,2^-u) >= B^4 u/(52500 L)` for `B > L` and the exponent-shift stability ([composition3-promise-506.md](composition3-promise-506.md) `X5` items 1-4 and `X2'(c)`, audited);
- (I2) Bernstein, (I-BNDid) the boundary identity, (I-UMid) the letter means, (I-LET1) letter conditional moments, (I-LET2) the median step (strong note Section 2 at their audited scopes);
- (I-EXACT): [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) Proposition 1.2, Proposition 1.3, Lemma CV_cond and Lemma VE items 3-4 (audited PASS with repairs R-1..R-8);
- (I-SMALL-C) guard3 Proposition 3.3 completeness only, (I-VC) guard2 Proposition 3.2 completeness only, (I8), (OB), (I-MECH) and (SG-2L).

I also re-derive, where they are used, the elementary facts `sum_a V_a(g) = 29L/300` and `sum_a Var_S(X_a) = 29L/300 + (196/225)D(S)`.

## 2. Lemmas KEY-L and SPLIT-L (item 1) -- PASS

**KEY-L, re-derived.** Let `h >= 2L`, `d = gcd(L,h)`, `L = d L1`, `h = d h1`, `g0 = h - L`, and `M_t = L1 C_S(t) - h1 C_g(t)`, so that `eps_t := A_S(t) - A_g(t) = M_t/(L1 h)`.

- *SL-long* is an identity for every pair `(S,g)`: `A_S(t)^T = A_S(h-t)`, `A_S(h-t) = A_g(L-t) + delta_{L-t}` and `A_g(L-t)^T = A_g(t)` give `eps_t = delta_{L-t}^T`. Hence `Dmax < 1/(2h)` bounds `|M_t| < L1/2` as well as `|m_s| < L1/2`. Checked entrywise on every pair in the exhaustive range below.
- *PER-S*: `m_t - M_t = L1(C_S(t+g0) - C_S(t))`; both `|m_t|, |M_t| < L1/2` give `|m_t - M_t| < L1`, and the left side is a multiple of `L1`, so it is `0`. Then `C_S(t+g0) = C_S(h-(L-t)) = C_S(L-t)^T` and the `g`-symmetry gives `M_{L-t} = M_t^T`.
- *(TRI) and divisibility*: by Proposition 1.3 minus the `g` identity, `Var_t(C_a) = (2/(L1 h)) sum_t (L-t) M_t(a,a)`. The pairing `t <-> L-t` (legal by PER-S, weights summing to `L`, the middle term at `t = L/2` included) gives `K_a := h Var_t(C_a) = d sum_t M_t(a,a)`. Order-1 equality `L1 c_a(S) = h1 c_a(g)` forces `c_a(g) = L1 k_a`; and `sum_{t=1}^{L-1} C_g(t;a,a) = c_a(g)(c_a(g)-1)` because every ordered pair occurs once in `sum_{t=0}^{L-1} C_g(t) = c(g)c(g)^T`. Hence `sum_t M_t(a,a) = L1 E_a` for an integer `E_a`, and `K_a = L E_a`. Since `K_a >= 0`, `E_a >= 0`.
- *The primitivity step*: if all `E_a = 0` then all window count vectors are equal, so `S_{R+L} = S_R`; with `k L1 = 1 + q h1` one gets `k L = d + q h ≡ d (mod h)`, i.e. the nontrivial period `d <= L < h`, contradicting primitivity. Hence `D(S) >= L/h`.

Every step is correct. One bookkeeping note (not a repair): the `h >= 2L` hypothesis is not used in the derivation itself (only `h > L` is); it is the regime of the theorem.

**SPLIT-L, re-derived.** If `Gamma = Wlet + Pdiff >= 1/(250 sqrt L)` then either `Wlet >= Gamma/2` (case QW) or `Pdiff >= Gamma/2`, and `sum_a (p_a(S)-p_a(g))^2 >= 1/(500 lambda^2 L^2 sqrt L)` gives some `a` with `gamma_a^2 >= 1/(2000 L^2 sqrt L) >= 1/(2000 L^3)` (case UML). If `Gamma < 1/(250 sqrt L)` and `p(S) != p(g)`, a nonzero integer `L c_a(S) - h c_a(g)` gives `gamma_a >= lambda/(Lh)` (case UMs). If `p(S) = p(g)`, either `Dmax >= 1/(50h)` (BND) or `Dmax < 1/(50h) < 1/(2h)` and KEY-L gives `D >= L/h` (VK). The cases are exhaustive and use `>=` at every threshold, so the boundary values `Dmax = 1/(50h)`, `Wlet = 1/(500 sqrt L)`, `gamma_a^2 = 49/(225L^4)` fall into the corresponding case. Correct.

**Exhaustive check (verified finite).** My verifier enumerates every primitive binary `S` with `L = 2..5`, `h = 2L..2L+3`, and every binary `g` of length `L` (165912 pairs), and checks in integer arithmetic: the SL-long identity entrywise, PER-S, `|M_t| < L1/2`, the (TRI) identity, `L1 | sum_t M_t(a,a)`, `K_a = L E_a`, `E_a >= 0` and `D >= L/h` whenever `p(S) = p(g)` and `Dmax < 1/(2h)`; and the SPLIT-L alternatives for every primitive `g`. All hold.

**Nonvacuity of KEY-L.** In that exhaustive range KEY-L's hypothesis (which needs `S` primitive) is empty, and the shipped verifier's `[F]` instances `S = B^{h1}`, `g = B^{L1}` are all *imprimitive* (`S` has period `d`), so they exercise only the boundary case `E_a = 0`, `D = 0`. KEY-L's hypothesis is however satisfiable: e.g. `L = 6`, `h = 16`, `S = 0001011001011011` (primitive, period-16), `g = 001011`, has `p(S) = p(g)`, `Dmax = 1/48 < 1/32`, `D = 3/4 >= 3/8 = L/h`, `K_a = L E_a` with `E = (1,1,0,0)`. My verifier checks two such instances explicitly (they were found by an exhaustive `p`-equal search at `L = 6`, `h = 16`).

## 3. The fourth-moment bound and where `D <= L/4` is used (item 2) -- PASS

**Lemma MU4cond, re-derived.** Condition on the clean window `W`. Given `W`, `X_a` is a Bernoulli sum with success probabilities `19/20` and `1/60`, so `V(W) = sum p_i(1-p_i) <= 59L/3600 + (112/3600)L = 19L/400` (maximized when every window position is `a`) and its central fourth moment is `3V^2 + sum p_i q_i(1-6p_iq_i) <= 3V^2 + V` (both channel values have `p q (1-6pq) <= pq`, exact). With `X_a - mu_a = (X_a - E[X_a|W]) + (E[X_a|W]-mu_a)` and `(u+v)^4 <= 8(u^4+v^4)`:

- `E[(X_a-E[X_a|W])^4|W] <= 3V(W)^2 + V(W) <= 3(19L/400)^2 + 19L/400`;
- `E[(E[X_a|W]-mu_a)^4] = lambda^4 E[(C_a-Lp_a)^4] <= L^2 E[(C_a-Lp_a)^2] = L^2 Var_t(C_a) <= L^2 D(S) <= L^3/4`,

where the first inequality uses `|C_a - L p_a| <= L`, the second the definition of `D` as the sum of the four `Var_t`, and the third is **exactly the dichotomy hypothesis `D(S) <= L/4`**. Then `mu4 <= 8[3(19L/400)^2 + 19L/400 + L^3/4] <= (11/5)L^3` for `L >= 2` (my verifier checks the last inequality exactly for `L = 2..5000`; it decreases in `L`).

**Where `D <= L/4` is used, exactly.** (i) In MU4cond's third inequality above. (ii) In Lemma CV_cond, `Var(X_a) <= 955L/3600 <= 27L/100`, used in the mean term of Proposition V-EVENT and in the `corr_j` Bernstein denominator of Proposition Q-EVENT. (iii) The complementary branch `D > L/4` is closed by `(U')` (Lemma VE item 3), which needs no variance bound. No other step uses it. `D <= L/4` is *not* implied by `D >= L/h`, and the proof never treats the two as jointly automatic: the dichotomy is assumed before the KEY-L/VK analysis starts.

The hypothesis is essential, not cosmetic: `S = A^200 C^201`, `L = 100` has `D = 2 Var_t(C_A) > L/4` and `mu4 > (11/5)L^3` (checked exactly), which is precisely why guard2's unconditional Lemma 3.1(4) is false and MU4cond is conditional.

## 4. The `(V)` event (item 3) -- PASS with repair R-1

**The exact chain, re-derived.** `Var_hat_a = S2_a - (Xbar_a-mu_a)^2` with `S2_a = (1/n) sum_i (X_{i,a}-mu_a)^2`, `mu_a = E X_a`; `Var(X_a) = E S2_a`. So `|Var_hat_a - Var(X_a)| > eta` forces `|S2_a - Var(X_a)| > eta/2` or `|Xbar_a - mu_a| > sqrt(eta/2)`.

- `S2_a`: `Var((X_a-mu_a)^2) <= mu4 <= (11/5)L^3`, deviation `eta/2`, centred range bound `D`. With `D = L^2` the Bernstein denominator is at most `2(11/5)L^3 + (2/3)L^2(eta/2)`, and at `eta <= 49/1800` this is `<= (22/5 + 49/5400)L^3 <= 441 L^3/100`. The exponent is `>= n eta^2/4 * 100/(441L^3) = 25 n eta^2/(441L^3)`.
- Mean: `Var(X_a) <= 27L/100` (CV_cond), range `<= L`, deviation `delta = sqrt(eta/2) <= 7/60`; denominator `<= 54L/100 + (2/3)(7/60)L = 139L/225`; exponent `>= n (eta/2) * 225/(139L) = 225 n eta/(278L)`.

**Repair R-1 (constant slip).** The note bounds the centred range of `(X_a-mu_a)^2` by `2L^2`. But `(X_a-mu_a)^2 in [0, L^2]` (as `0 <= X_a, mu_a <= L`), so the true centred range is at most `L^2`. With the note's `2L^2` the claimed denominator `441L^3/100` is **false** at the boundary `eta = 49/1800`: `22/5 + (2/3)(49/1800) = 4.418148... > 4.41`. (This is why the boundary `h = 2L`, where `eta0 = 49/1800` exactly, matters.) With the true `L^2`: `22/5 + (1/3)(49/1800) = 4.409074... <= 4.41`, so the claimed inequality and every exponent below are correct. Replace "centred range `<= 2L^2`" by "centred range `<= L^2`". No exponent or constant of the final result changes.

**Concentration at the `N*` scale, re-derived.** In the KEY regime `eta0 = (49/900)L/h`:

- `S2` exponent `>= C_key 2^200 u` with `C_key = 100*2401/(810000*441*52500)` (using `h^2/L^2 >= 4`), and `C_key 2^200 >= 21/10`;
- mean exponent `>= C_mean 2^200 u` with `C_mean = 32*49/(1112*52500)` (using `h^3/L >= 32`), and `C_mean 2^200 >= 21/10`;

so both are `>= (u+6) ln 2` for `u >= 3` (`(u+6)/u <= 3`, `ln 2 < 7/10`). In the W regime (`L <= 17`) the same computation with `h^4 >= 16L^4` and `L <= 17` gives the coefficients `C_s2_w = 400/(441*52500*64000000*17)` and `C_mean_w = 225*64/(278*40000*52500)`, each with `*2^200 >= 21/10`. Hence per letter `4*2^{-(u+6)}`, and over four letters `2^{-(u+2)}`. Correct.

**Threshold comparison.** `tau_V^2 = 1.8 L^3 (u+2)/n`; against `eta0^2` the ratio is `<= 157500(900/49)^2/(4*2^200) < 1`, against `etaW^2 = 1/(64000000 L)` it is `<= 157500*64000000*17/(16*2^200) < 1` (both exact rational checks). Correct.

**The "moreover" clause.** Summing `(V)` acceptance (`Var_hat_a <= V_a(g) + tau_V`) and `E_V(eta)` gives `sum_a Var_S(X_a) <= sum_a V_a(g) + 4(tau_V+eta) = 29L/300 + 4(tau_V+eta)`; with Proposition 1.2 and `tau_V <= eta`, `(196/225)D(S) <= 8 eta`. Correct. The applications are exact: `(196/225)(L/h) = 16 eta0 > 8 eta0` and `(196/225)D_w = 1/(500 sqrt L) = 16 etaW > 8 etaW`.

## 5. The `(Q)`-event correlation algebra (item 4) -- PASS

**Q0, re-derived.** `Z* = sum_a (X_a - muS_a)^2` with `muS_a = lambda L p_a(S) + L/60`. From (I-LET1) at the general centre (justified by `E[X_a|W] = lambda count_a(W) + L/60`, so the centre enters only through `sum_a Mvec_a = 0`): `E[Z*] = 29L/300 + Wlet(S)`. For the variance, `E[Var(Z*|W)]` is bounded by `(L/5+L^2/100) + (116/300)L Wlet + L^2/2` (covariance term, whose exact per-position moments make it `-(532/1125)lambda sum_a count_a(W) dev_a(W)` at every centre, absolute value `<= L^2/2`), and `Var(Y) <= 2L^2 Wlet` for `Y = lambda^2 sum dev^2 <= 2L^2`; at `L >= 18`, `L/5+51L^2/100 <= L^2` and `(116/300)L + 2L^2 <= 3L^2`. Correct.

**Q-EVENT, re-derived.** The identity `Qhat_j = A_j - corr_j` is exact (group-mean centring; my verifier checks it on full four-letter count vectors). `A_j >= E Z* - W/2` and `corr_j <= W/4` give `Qhat_j >= 29L/300 + W/4 > 29L/300 + tau_Q` when `tau_Q < W/4`; the latter is `16 tau_Q^2/W^2 <= 196000000*52500*(5/3)/(16*2^200) < 1` (exact). Chebyshev: `4L^2(1+3W)/(mW^2)` with `(1+3W)/W^2` decreasing and at `W0 = 1/(500 sqrt L)` at most `250750 L` (`sqrt L <= L/2`), `m >= n/(2G_Q)`, `G_Q/u <= 43/3`, `h^4 >= 16L^4`: ratio `<= 1003000*52500*86/(48*2^200) <= 1/8`. Correction: `corr_j > W/4` implies some `a` has `|Xbar_{j,a}-muS_a| > sqrt(W)/4`, i.e. fraction deviation `d = sqrt(W)/(4L)`; with `d^2 >= 1/(8000L^3)`, `d >= d0 = 1/(4 sqrt(500)L^{3/2})`, `d0 <= 1/(352L)`, `f(d) = d^2/(2sigma^2+(2/3)d)` increasing and `f(d0) >= (13200/7153)/(8000L^2) >= 1/(4339L^2)`, the exponent is `>= m/(4339L^2) >= 864*2^200/(52500*2*4339*43) >= 21/5 >= ln 64`. So each `(j,a)` fails with probability `<= 1/32`, each group is bad with probability `<= 1/8 + 1/8 = 1/4`, and the median fails with probability `<= exp(-G_Q/8) <= 2^{-(u+2)}` (`(6u+25)/8 >= (u+2) ln 2`). Correct.

The exact Q0 identity `E[Z*] = 29L/300 + Wlet` and `Var(Z*) <= L^2(1+3Wlet)` are rechecked for the real four-letter channel on 308 binary instances (`L = 2..4`, `h = L..2L-1`), by exact enumeration of every read.

## 6. `Psi_long`: length- and `B`-blindness, runtime (item 5) -- PASS

Every conjunct is a function of `(Y_1..Y_n, g, u)` and `L = |g|`: `(V)` uses `c_a(g)`; `(UM)` uses `p_a(g)`; `(BND)` uses `R_g(s;b,a)`; `(Q)` uses no `g`; `(S)` is guard3's order-`(L-1)` test; `(U')` and the gate use only the reads, `L`, `n`, `u`; primitivity is a property of `g`. Neither `h` nor `B` appears. My verifier's reference decision procedure has the signature `(reads, g, u)` and no other input.

Runtime above the implemented gate `n >= 10^7 L(u+ceil(log2 L)+3)`: primitivity `O(L^{3/2})`; `(V)`, `(U')` and the letter counts `O(nL)`; `(UM)` reuses the pass; `(BND)` preprocessing `O(L^2)` and `16(L-1)` products per read, `O(nL)`; `(Q)` per-group sums in the same pass plus `O(G_Q)` selection with `G_Q = 6u+25 <= n/(2L) <= nL`; `(S)` only for `L <= 17`, `O(nL)` with a constant depending on the bounded `L`. Below the gate, `O(1) + O(L) = O(nL)` for `n >= 1`. All threshold comparisons are exact (squaring rationals), including the integer form of `(BND)` `|Acc*L - 3136*n*Cnt_g|^2 <= 3136^2 L^2 n * 64(u+4+ceil(log2(16L)))` and the `(Q)` comparison `q > c + tau_Q iff q > c and (q-c)^2 > tau_Q^2`. Total worst-case `O(nL)` with an absolute constant. Correct.

## 7. Completeness, joining, downstream, status (items 6-11)

### 7.1 `L <= 17` completeness allocation (item 6) -- PASS

`(V)` at `u+2` has failure `<= 2^{-(u+2)}` by (I-VC) (completeness only; its hypothesis `n >= 2^28 L(u+2+lnL)` follows from `2^29 L(u+lnL)`); `(U') <= 2^{-(u+4)}` by Lemma VE item 4; `(UM) <= 2^{-(u+2)}` and `(BND) <= 2^{-(u+3)}` by the Bernstein computations at `h = L`; `(S) <= 2^{-(u+34)}` by (I-SMALL-C) (`u+34+lnL <= 14(u+lnL)` and `14*10^6 <= 2^29`). The allocation is `(1/4+1/16+1/4+1/8+2^-34) 2^-u = (11/16+2^-34) 2^-u <= 2^-u`; for `L >= 18`, `(1/4+1/16+1/4+1/8+1/16) 2^-u = (3/4) 2^-u`. Both hold. The `(Q)` completeness exponent claimed is `2^{-(u+4)}`, and it is correct: guard4's median tail is `exp(-G_Q/8)` and `(6u+25)/8 >= (u+4) ln 2` for `u >= 3` (checked exactly), even though the quoted `(I-LET2)` route only directly states `2^{-(u+2)}`.

Gate conversion: `ceil(log2 L) <= 2 ln L + 1` and `u+ceil(log2 L)+3 <= 3(u+ln L)`, so `n >= 2^29 L(u+lnL) >= 10^7 L(u+ceil(log2 L)+3)`. Correct.

**Repair R-3 (import scope).** The note cites `(U') <= 2^{-(u+4)}` from (I-EXACT) Lemma VE item 4. But the audited statement of item 4 in [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) is `Pr[U' > Theta] <= 2^{-(u+2)}` at `n >= 2^29 L(u+lnL)` (its proof's final line even writes `2^{-(u+4)}`, but the two Bernstein tails each carry a factor 2, so the proved union is `2^{-(u+2)}`, which is the stated item). With the audited exponent the allocations become `(1/4+1/4+1/4+1/8+1/16) = 15/16` for `L >= 18` and `(1/4+1/4+1/4+1/8+2^-34) = 7/8+2^-34` for `L <= 17`, both `<= 1`. So the conclusion is unaffected; either cite item 4 at `2^{-(u+2)}` (preferred) or re-derive `2^{-(u+4)}` from the explicit Bernstein exponents in its proof.

### 7.2 Joining with SG-2L at `h = 2L` (item 7) -- PASS

SG-2L is stated for `L < h < 2L` (strict) and SG-LONG for `h >= 2L`, so `h = 2L` is covered exactly once (by SG-LONG) and each `S` lies in exactly one regime; the failure bound is per truth `S`, not unioned over regimes, so nothing is double counted and no `S` is missed. `Psi_long` contains every conjunct of `Psi_U'` (for `L >= 18` they coincide; for `L <= 17` `Psi_long` adds `(UM)` and `(BND)`), so acceptance by `Psi_long` implies acceptance by `Psi_U'`, which is what transfers SG-2L's soundness. Both regimes have the same constants `(2^29, 2^200)/2^205`. Correct.

One wording point (not a repair): Theorem SG-LONG's completeness clause is stated under `h >= 2L` and `|S| = L`, hence vacuously; Corollary SG-ALL's completeness is Theorem COMP (`h = L`), which is separately proved for all `L`. The note does say this, but the vacuous clause could mislead.

### 7.3 Downstream composites (item 8) -- PASS with repair R-2

- **Tags 7, 8, 11.** Guard2's Section 5 mechanism is exactly conditional: *if* `(GUARD)` holds at `C_0^g`, the composite `(branch ∧ guard)` is `(P-sound)` at `C_0 = 5 max(C_0^{slice}, C_0^g)`, keeping `H_ACAG^bal`, `R1`, `A_dag`. The `(P-sound)` clause splits over truths into the slice `|S| = L` (branch certificate, unchanged) and `|S| > L` (guard). Corollary SG-ALL supplies the guard for all `|S| > L`, so the table's earlier "on L < |S| < 2L" restriction disappears. With `C_0^g = 2^205`, `5*2^205 <= 2^208`. Correct.
- **`F12`.** Composition3 and [x10-decoder-506.md](x10-decoder-506.md) Theorem F12 are stated for `Psi_U`, and their proof uses `(I-SG)`: completeness at `|S| = L` and strong soundness at `|S| > L`. `Psi_long` has both (Theorem COMP, Corollary SG-ALL) at the same constants, so the same proof gives F12 with `Psi_long`; the `H_R1` slice clauses are the audited ones and are not reproved. **Repair R-2:** the row should say "F12 with `Psi_long` in place of `Psi_U`", not that Corollary SG-ALL supplies `(I-SG)` for `Psi_U` unchanged. No constant changes: the `(P-sound)` step needs `2^205 * 5 <= 2^208` for the `u+1` shift as well.
- **`X10'`.** Its `(P-sound)` at `B = L` quantifies over all `S in C_506` with `|S| <= B`: the `|S| > L` half is the guard, the `|S| = L` half is the slice. The note correctly says the guard half is supplied and the decoder/slice half is untouched, and it does not claim `X10'` is discharged.

### 7.4 Guard2 counterexamples (item 9) -- PASS

All instances recompute exactly with my own code:

- `A^13C^14`, `L = 18`: `Var_t(C_A) = 34/3` against the hypergeometric `14/9`; `Var(X_A) = 18787/1800 > 243/50`. (This is `L < h < 2L`; the note does not claim membership needed, and the formula is asserted for all `S`.)
- `A^18C^18`, `L = 18`, `h = 36 = 2L`: `Var_t(C_A) = 163/6`, hypergeometric `81/35`, `Var(X_A) = 130897/5400 > 243/50 = 0.27L`.
- `A^200C^201`, `L = 100`, `h = 401`: window A-count multiplicities `L` once `m-L+1` times, `0` `m-L+2` times, every `j in 1..L-1` twice; `Var(X_A) > 27`; `Var_t(C_A) >` hypergeometric; `mu4 > (11/5)L^3`.
- `AAACAGGC`, `L = 4`, `a = C`: primitive, eight distinct cyclic 3-mers, `p_C = 1/4`, `Var_t(C_C) = 0`, `Var(X_C) - 19L/400 = -7/75 < 7/180 = (7/90)L/h`.
- `(ACGT)^2`, `L = 4`: imprimitive period 4, same `-7/75`.
- Adjacent swap `S = ACGATCGT`, `g = ACGT`, `L = 4`: `p` equal, `D = 1/2`, `Dmax = 1/4 >= 1/(50h)`.

The guard2 re-audit verdicts (test/runtime and completeness hold; Lemma 3.1(1) hypergeometric formula, 3.1(2) lower bound, 3.1(4) unconditional `Var`/`mu4` bounds fail; the soundness *proof* is invalid; the standalone `Psi_V` soundness *statement* is not established, neither asserted nor refuted) are consistent with these computations and with the guard2 note's own status line. The `h = L` completeness proof indeed uses only Lemma 3.1(3) and Bernoulli moments, so the refutations do not touch it.

### 7.5 Section 8 membership arguments (item 10) -- PASS

- `AAACAGGC in C_506(4)` by (I8) (audited): eight distinct cyclic 3-mers imply a unique de Bruijn predecessor/successor, hence a unique rotation class. The eight 3-mers are checked distinct.
- `A^200C^201 in C_506(100)` by (OB) (`m = 200 >= L = 100`), the audited two-run theorem of the repair note.
- `A^18C^18 in C_506(18)`: the note's ad hoc argument is valid: from incidence `#A = 18`; the single `A^18` window forces exactly one A-run of length `>= 18`, hence exactly one of length `18`; similarly for `C`; so the spectrum determines the word up to rotation. I checked it exhaustively for the analogues `A^m C^m`, `L = m`, `h = 2m`, `m = 2..5`: every primitive word with the same `m`-spectrum is a rotation of `A^mC^m`.
- The `A^13C^14` and `(ACGT)^2` instances are used only to refute a formula, so no membership is needed.

### 7.6 Status honesty (item 11) -- PASS

The note is labelled "packet research note (unaudited)", says it does not complete milestone 2, makes no lower-bound claim, restricts to `eps = 1/20`, separates imports, proofs and finite checks, and states that `X10'`'s decoder half and the full-home-class `(P-complete)` obligations remain open. The downstream rows are conditional on the audited imports and on the note's own unaudited theorem; R-2 above is the only place where the wording could be read as stronger than the mechanism supports. The vacuous completeness clause of Theorem SG-LONG (Section 7.2 here) is a wording issue, not a false claim.

## 8. Verifier observations and repairs

- **V-1 (shipped verifier `[E]`, S2-KEY exponent).** The note's `S2` coefficient is `C = 100*2401/(810000*441*52500)`, and the needed inequality is `C*2^200 >= 21/10` (to get `(u+6)ln2` at `u = 3`). The shipped check computes `C_s2_key = 4*C` and checks `C_s2_key*2^200*3 >= 63/10`, i.e. it only certifies `C*2^200 >= 21/40`. The claim is true (my verifier checks `C*2^200 >= 21/10` directly; the actual value is astronomically larger), but the shipped line does not imply its own label. Replace the line by the check at `C` (or by `4*C*2^200*3 >= 84/10`).
- **V-2 (shipped verifier `[F]`, KEY-L instances).** The 885 periodic instances `S = B^{h1}`, `g = B^{L1}` are all imprimitive, so KEY-L's primitivity hypothesis is never exercised. This is not an error (they are the boundary case `E_a = 0`), but a reader could overestimate what is verified; adding one primitive instance (e.g. the `L = 6`, `h = 16` one above) would cover the hypothesis.

Both are verifier-quality items; neither affects the audited note's theorem.

## 9. Adversarial attempts (all failed except R-1)

- *Break KEY-L with a primitive `S` and a near-periodic `g`.* No counterexample in the exhaustive binary range; the pairing/divisibility argument leaves no slack (`|m_t|, |M_t|` are integers strictly below `L1/2`).
- *Make `(V)` fail by making `(Q)` and `(V)` both necessary for one `S`.* The union is at most four events per `L`: `E_Q` is charged only for `L >= 18` and `E_V(etaW)` only for `L <= 17`, while `E_V(eta0)` is charged in case (VK). Hence `4*2^{-(u+2)} = 2^-u`; a fifth event would have broken the bound.
- *Break MU4cond.* It is false without `D <= L/4` (`A^200C^201`) but holds under it; no counterexample with `D <= L/4` was found (4374 exact instances checked).
- *Find a double count at `h = 2L`.* None: the two regimes are disjoint and the bound is per truth.
- *Find a gap in the `(Q)` corr exponent.* The exact ratio gives `>= 21/5 >= ln 64`; the chain is monotone in the right direction at every step.
- *Find a membership error.* None: `AAACAGGC`, `A^200C^201` and the `A^mC^m` analogues reconstruct exactly.

## 10. What remains external / open

- The imports of the audited note's Section 2 are not re-proved here; in particular `(I1)`/`(I7)` (the `N*` yardstick), `(I-EXACT)` (Lemma VE items 3-4), `(I-LET1)`/`(I-LET2)`, `(I-SMALL-C)`, `(I-VC)`, `(I-MECH)` and `(SG-2L)` are taken at their audited scopes. A failure there would propagate, but it would not be a failure of this note's argument.
- No Lean formalization of KEY-L, SPLIT-L or SG-LONG exists.
- Milestone 2 is not complete: `X10'`'s decoder half and the full-home-class `(P-complete)` obligations remain open, as the audited note states.

## 11. Finite verifier

`python3 docs/research/verify_506_full_read_bl_guard_long_audit.py` (standard library and `fractions.Fraction` only; exact arithmetic; no randomness; no floating point in any decision; about 13 s). It checks: `[A]` the `ln 2` bracket by the alternating harmonic series with exact tail (a different series from the shipped verifier's `atanh(1/3)`); `[B]` the basic constants, ceilings and gate algebra (`2^29 >= 3*10^7`, `14*10^6`, `16L <= 2^L`, `ceil(log2(16L)) = 4 + ceil(log2 L)`, `(u+C+3)/u <= (L+6)/3`, `L^2/(L+6) >= 1/2`, `tau_B`, `tau_UM`, `25*2^200 <= 2^205`, `5*2^205 <= 2^208`, `125*2^208 < 2^4148`, the general-delta completeness absorption); `[C]` every `(BND)`/`(UM)` ratio and exponent; `[D]` 165912 exhaustive binary pairs at `L = 2..5`, `h = 2L..2L+3` (SL-long identity entrywise, PER-S, `|M_t| < L1/2`, TRI, `L1`-divisibility, `K_a = L E_a`, `E_a >= 0`, `D >= L/h`, and the SPLIT-L alternatives), plus explicit nonvacuous KEY-L instances; `[E]` the exact proof inequality for `mu4` on 9316 small instances and `mu4 <= (11/5)L^3` on the 4374 with `D <= L/4`; `[F]` the `(V)` denominators, exponents and `tau_V <= eta` checks, and the R-1 repair (`22/5 + (2/3)(49/1800) > 441/100` but `22/5 + (1/3)(49/1800) <= 441/100`); `[G]` the `(Q)` constants, exact Lemma Q0 on 308 binary instances of the real channel, and the `Qhat_j = A_j - corr_j` identity; `[H]` the guard2 re-audit instances including membership; `[I]` the allocations, the `h = 2L` joining, the conjunct inclusion `Psi_U' <= Psi_long`, the length-blind signature and the downstream constants.

## Ledger

- **Question.** Independent audit of `full-read-bl-guard-long-506.md` (h >= 2L strong guard at exactly `eps = 1/20`, contiguous circular read model): are KEY-L and SPLIT-L correct, is the `(V)` sum event correctly concentrated under `mu4 <= (11/5)L^3` and `D <= L/4`, is the `(Q)` algebra right, is `Psi_long` length-blind and `O(nL)`, does the `L <= 17` allocation close, does it join SG-2L at `h = 2L` without gap or double counting, do the downstream composites only need the guard, and are the guard2 counterexamples, the Section 8 membership arguments and the status labels honest?
- **Result.** **PASS with repairs R-1, R-2, R-3 (and verifier items V-1, V-2); no FAIL, no counterexample.** KEY-L and SPLIT-L are correct as stated (exhaustive checks plus two nonvacuous primitive KEY-L instances). MU4cond is correct and `D <= L/4` is used exactly in `L^2 Var_t <= L^2 D <= L^3/4` and in CV_cond. The `(V)` and `(Q)` events, their exponents, thresholds and `N*`-scale concentration re-derive exactly. `Psi_long` is length- and `B`-blind, `O(nL)`. The completeness allocations close (`3/4` as written, `15/16` with the audited `(U')` exponent; `11/16 + 2^-34` as written, `7/8 + 2^-34` audited). `h = 2L` is covered once. Tags 7/8/11, F12 and X10' split exactly as the note says (guard half supplied; slice/decoder parts unchanged). Guard2's Lemma 3.1(1)(2)(4) counterexamples and the `C_506` memberships recompute. Repairs: **R-1** the centred range of `(X_a-mu_a)^2` is `L^2`, not `2L^2` (with `2L^2` the claimed `441L^3/100` denominator fails at `eta = 49/1800`); **R-2** the F12 row must be restated with `Psi_long` in place of `Psi_U`; **R-3** `(U')` completeness is `2^{-(u+2)}` at the audited Lemma VE item 4, not `2^{-(u+4)}` (allocations still `<= 1`); **V-1** the shipped `[E]` S2-KEY check is 4x weaker than its label; **V-2** the shipped `[F]` KEY-L instances are all imprimitive.
- **Epistemic class.** Independent audit: all-parameter arguments re-derived by reading; audited imports accepted only at their labelled scopes; exact finite computations as evidence for the listed instances only. No Lean, no milestone-completion claim, no general lower bound.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; the contiguous circular read model (Fact 1.1); the audited imports of the audited note's Section 2 at their stated scopes; `N*` as in composition3; `B >= |S|` in soundness clauses.
- **Evidence.** Sections 2-7; `verify_506_full_read_bl_guard_long_audit.py` recorded in Section 8 (83 `[ok]` blocks); the shipped verifier rerun (65 assertions, passes); the merged notes and audits listed in Section 1.
- **Failed approaches.** Breaking KEY-L with primitive near-periodic truths; forcing a fifth charged concentration event; violating MU4cond under `D <= L/4`; double counting at `h = 2L`; a gap in the `(Q)` corr exponent; a membership error. The successful findings are R-1 (a local range-bound slip) and R-3 (an import cited above its audited exponent); neither changes any exponent or constant of the final result.
- **Recommended next packet.** Apply R-1, R-2 (and optionally V-1, V-2), then the `X10'` decoder half: an `O(nL)` `(P-complete)` decoder on the full `H_10` with `(P-sound)` on the slice `B = L` -- with Corollary SG-ALL the guard half is supplied, so this is the sole remaining item between the guard and `X10'`.
- **Branch and commit.** Branch `research/506-s50-guard2laudit-20261213`, based on `origin/research/506-s50-guard2l-20261213` at `dc069697`. This note and its verifier are committed on that branch. Not merged; no GitHub post.

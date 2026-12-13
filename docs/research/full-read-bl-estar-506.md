# `E*` is non-empty for `L >= 11857`: an explicit paired-site block pair in `E*`, and a lag-10 statistic that rejects it (#506 milestone 2)

Status: **research note. Result (proved here, modulo the named imported inputs (I1)–(I3) of Section 1.2): option (b) of the packet — an explicit certified pair in `E*` at `L = 219302440` (and, by the same formulas, for every block count `a >= 447556`), built from two swapped sites with identical radius-8 neighbourhoods inside a length-490 block template. Its order-1 and order-9 frequencies agree (lower orders follow by marginalisation), all read-boundary lag gaps `Delta_{s,a,b}` vanish for `s = 1..8`, and its letter gap is below `1/(250 sqrt L)`. The guard4 conjecture that `E*` is empty for `L >= 11857` is therefore false. A new `O(nL)` statistic using neither `h` nor `B` — the lag-10 read-boundary component `s = 10`, `(a,b) = (A,C)` — provably rejects this pair at `n >= 5*2^40 N*(B,L,2^-u)` (Theorem 6.2; the lag-9 and order-10 extensions have zero population gap on this template — Section 6.3 — not probability-zero rejection). The strong `(GUARD)` for all `h > L` was **OPEN** at that point: the proof in [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) (audited, with repairs) rests on Lemma CV, which is refuted for this read model by the kernel-checked `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` (see [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)); [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) restores, for the modified test `Psi_U'`, only the `L < |S| < 2L` part of the strong guard (Theorem SG-2L), so `h = 2L`, `h > 2L` and everything needing all `|S| > L` were open at that point. **Update 2026-12-13:** [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited: PASS with repairs R-1..R-3 and verifier items V-1..V-2) supplies the `h >= 2L` part for the modified test `Psi_long`, modulo its Section 2 imports at their audited scopes; with Theorem SG-2L for `L < h < 2L` this yields the strong `(GUARD)` for all `h > L`, at exactly `eps = 1/20`, for the contiguous circular uniform-start read model, with `B >= |S|` in soundness; downstream items that need more than the guard (`X10'`'s decoder/slice half) remain open; true-scale `Psi_2` acceptance stays **OPEN**; `X10'` still needs its decoder half: `E*`-membership does not prove that `Psi_2` accepts at the true scale, and no general guard is proved here. No Lean, no milestone claim, no tag upgrade.** Exactly `epsilon = 1/20`; no other noise rate is considered. Session 50, 2026-12-12. Independently audited at `22aade5c` (PASS with repairs R1–R3); repairs applied in this revision.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Sources read and used, at their audited statements unless flagged:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock);
[full-read-bl-guard4-506.md](full-read-bl-guard4-506.md) on `origin/optimal-noisy` (re-audited; `E*` definition in Section 0, population identities in Sections 4.1–4.2, `Psi_2` in Section 2, defect family and Section 5.4 in Section 5, Corollary 6.4, and the open `(E*-emptiness)` question in Section 8.1 — every fact used from it is re-checked in Section 1.3 / verifier [A]);
[full-read-bl-guard4-audit-506.md](full-read-bl-guard4-audit-506.md) and [full-read-bl-guard4-reaudit-506.md](full-read-bl-guard4-reaudit-506.md) (the `Miss` `b+2` repair; the `18 <= L <= 11856` range);
[full-read-bl-mi-506.md](full-read-bl-mi-506.md) on `origin/optimal-noisy` (audited; Section 6.3 block template `Q`/`P`, the class `R = {Delta = 0, not E_9}`, and the remark that two sites with *identical* radius-8 neighbourhoods would cancel at order 9 as well — used here only as the construction idea; the final template below is checked directly in verifier [B], and the provenance is not load-bearing);
[composition3-promise-506.md](composition3-promise-506.md) (Definition P/V, `C_506`, `N*`, `X5`; audited), at the scope restated in guard4 Section 1.
The unaudited guard5 note on `origin/research/506-s49-lin9guard-20261212` (file `docs/research/full-read-bl-guard5-506.md` there, commit `40c18991`) is context only: nothing below depends on it. It is consistent with Section 6.3 here that studentized order-9 components cannot help on an `E_9` pair.

Companion finite verifier:
[`verify_506_full_read_bl_estar.py`](verify_506_full_read_bl_estar.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 8.

Labels: **proved** (argument here, modulo named imports at their stated scope), **imported** (proved in a named note at its stated scope), **verified finite** (exact bounded computation; evidence for the parametric formulas, and the whole content of the finite template checks), **open**, **conjecture** (labelled, unproved).

## 0. Result

Fix `eps = 1/20`, `lambda = 14/15`, `M = K^{-1}` (diagonal `59/56`, off-diagonal `-1/56`), `L >= 18`, `u >= 3`. `E_9(S,g)` and `E*` are the guard4 definitions (Section 1.1). Let `Q` be the explicit binary (`{A,C}`) block of length `M0 = 490` in verifier [B], with sites `q1 = 20` (`Q[q1] = A`) and `q2 = 37` (`Q[q2] = C`) whose radius-8 neighbourhoods are identical except at the centre, and let `P` be `Q` with the two site symbols swapped. For integer `a >= 2` put

```
S_a = Q^a P   (length h = (a+1)*490),      g_a = Q^(a-1) P   (length L = a*490),
```

cyclic words, so `L < h < 2L` and `g0 = h - L = 490 = M0`. Letters are DNA letters `A, C` (with `G, T` unused in the clean words).

- **Theorem 1 (inhabitation; proved here modulo (I3), Section 4).** For every `a >= 2`: `S_a` is primitive and in `C_506(L)` (distinct cyclic `(L-1)`-mers, Lemma 4.2), `g_a` is primitive, `E_9(S_a, g_a)` holds (Lemma 3.1), `Delta_{s,a,b}(S_a, g_a) = 0` for all `s = 1..8` and all letters `a, b` (Lemma 3.2), and `W_block(S_a) = 68/h` exactly (Lemma 4.1), so the letter gap is `lambda^2 * 68/h`. The letter-gap inequality `lambda^2 * 68/h < 1/(250 sqrt L)` holds iff `a >= a0 := 447556` for this template (Section 4.2, verifier [D]).
- **Corollary (certified pair; option (b)).** At `a0 = 447556`, `L0 = 219302440`, `h0 = 219302930`: `(S_{a0}, g_{a0}) in E*`, with `L0 >= 11857`, both words primitive, `S_{a0} in C_506(L0)`. The same holds for every `a >= a0`. Hence `E*` is **non-empty** for arbitrarily large `L` in this range; the emptiness conjecture of guard4 Section 8.1 is false. (For `a < a0` the same pair satisfies `E_9` and `Delta = 0` but its letter gap is at or above the `E*` threshold, so it is not in `E*` as defined.)
- **Theorem 2 (lag-10 rejection; proved here modulo (I1),(I2), Section 6).** For every `a >= 2`, `Delta_{10,A,C}(S_a,g_a) = -1/(490*a*(a+1)) != 0` (Lemma 6.1). At `a = a0`, the single read-boundary lag-10 component (candidate value `R_g(10;C,A)`, threshold `8 sqrt(u/n)`) rejects `g_{a0}` under `S_{a0}` with probability `>= 1 - 2^-u` whenever `n >= 5*2^40 N*(B,L,2^-u)`, `B >= h` (Theorem 6.2, exact arithmetic in verifier [E]). It uses only read positions `0` and `L-10` and the candidate `g`: `O(nL)` with the rest of `Psi_2`, neither `h` nor `B`. The natural cheaper extensions fail on this template: the lag-9 site variation and the per-block order-10 contributions also vanish (verified finite, verifier [B]), so `s = 10` is the first lag that separates it (order-11 per-block contributions also differ, finite remark in Section 6.3).
- **`(GUARD)` stays OPEN.** On this pair every `Psi_2` component named in guard4 is population-blind at its guard4 sufficient-condition level (`Psi_9` and order-1 means agree exactly, lag `s <= 8` means agree exactly, letter gap nonzero but below the guard4 letter-route threshold), which kills the `E*`-emptiness route to `Psi_2` soundness. It does **not** prove that `Psi_2` accepts the pair at the true scale `n >= C N*` (the letter component's fluctuation scale at that scale is not analysed here), and lag-10 rejection of this one family does not prove a general guard. No tag in the composition ledger is upgraded.

## 1. Setting, definitions, imported inputs, re-checked guard4 facts

### 1.1 Definitions (restated from guard4, re-checked)

`S in C_506(L)` is a primitive circular word of length `h >= L` whose own-length `L`-spectrum fibre is a singleton (composition3 Definition P, via guard4 Section 1.1). `E_9(S,g)` (for `L < h < 2L`, `|g| = L`): all order-1 and all order-9 cyclic frequencies of `S` and `g` agree. For a cyclic word `X` and lag `t`, `R_X(t;a,b) = #{i : X_i = a, X_{i+t} = b}/|X|`. With `g0 = h - L`, the read-boundary lag gap (guard4 Section 4.2) is

```
Delta_{s,a,b}(S,g) = R_S(g0+s; b,a) - R_g(s; b,a),     s = 1..8,
```

the difference between the `S`-mean and the candidate value of the debiased read statistic `xi_{s,a,b} = M(a,Y_0) M(b,Y_{L-s})`. The letter gap is `lambda^2 W_block(S)`, where `W_block(S) = sum_a Var_W(count_a(W))` over uniform length-`L` windows `W` of `S` (equivalently over length-`g0` missing blocks; guard4 Section 4.1). The exceptional class is

```
E* = { (S,g) : S in C_506(L), L < h < 2L, E_9(S,g),
       Delta_{s,a,b} = 0 for all s=1..8, all a,b,
       and lambda^2 W_block(S) < 1/(250 sqrt L) }.
```

These are exactly guard4 Sections 0, 4.1, 4.2 as integrated on `origin/optimal-noisy`; the re-audit's Section 5.1 `Miss` repair (`b+2` positions) is in that integrated text and is not load-bearing here.

### 1.2 Imported inputs (exact scopes used)

- **(I1) `X5` lower bound + monotonicity** (composition3, audited; restated guard4 Section 1.1): `N*(B,L,2^-u) >= B^4 u/(52500 L)` for `B > L`, `u >= 3`, monotone in `B`; hence for `B >= h`, `N* >= h^4 u/(52500 L)`. Used only in Theorem 6.2.
- **(I2) Bernstein** (standard form used in guard3/guard4): for iid `X_i` with `Var <= sigma^2` and `|X_i - E X_i| <= Bnd`, `Pr[|avg - mean| >= d] <= 2 exp(- n d^2 / (2 sigma^2 + (2/3) Bnd d))`. Used only in Theorem 6.2 with `sigma^2 <= 4`, `Bnd <= 2` (re-checked in verifier [A]).
- **(I3) Distinct `(L-1)`-mers criterion** (guard4 Section 5.1, imported there from guard3's argument): if a word `S` of length `h` has all `h` cyclic `(L-1)`-mers distinct, its order-`(L-1)` de Bruijn graph is a single directed cycle, so its own-length `L`-spectrum fibre is a singleton and `S in C_506(L)`. Also imported from the same place: every primitive length-`L` word has singleton own-length spectrum fibre (used only to note `g_a` is in the analogous length-`L` class; not needed for `E*` membership of the pair, which needs `S in C_506` and `|g| = L`).

### 1.3 Guard4 facts used, re-checked here

- `lambda^2 = 196/225` and the `E*` range boundary `225^2 * 11856 <= 24500^2 < 225^2 * 11857` (guard4 Corollary 6.4): verifier [A] (exact integers). This is context: the present construction lives at `L0 >> 11857`, where the `W_block >= 1/h` lower bound of guard4 Lemma 4.1 no longer reaches the `1/(250 sqrt L)` threshold. (Our `W_block = 68/h` is consistent with Lemma 4.1; we do not use Lemma 4.1.)
- Lag debiased values: `xi` takes values in `{3481/3136, -59/3136, 1/3136}`, range `<= 2`, and `E[M(a,Y)^2 | clean] <= 3307/3136`, hence `Var(xi) <= (3307/3136)^2 < 4` (guard4 Sections 3, 4.2): verifier [A] recomputes `E[M^2|clean]` in both match/cross cases exactly (`3307/3136` and `59/3136`).
- The `ln 2 < 1` step: from `e > 1 + 1 + 1/2 + 1/6 = 8/3 > 2`: verifier [A].
- Guard4 Section 5.4 defect family (contrast in Section 7): at `b = 22` the letter-equality lag gap `Delta_1^{eq} = 4/(3L)` is re-checked by direct enumeration in verifier [A]; the general `b` statement is imported from guard4 Section 5.4 and is used only as a contrast, never load-bearing.

## 2. The template

Let `M0 = 490`. `Q` is the binary word of length `M0` over `{A,C}` given as `QSTR` in verifier [B] (242 `A`s, 248 `C`s). Sites are `q1 = 20`, `q2 = 37`. `P` is `Q` with `Q[q1] = A`, `Q[q2] = C` swapped (`P[q1] = C`, `P[q2] = A`) and `P = Q` elsewhere.

**Lemma T (template; verified finite, verifier [B]).** The following hold for this `Q, P`, by exact computation:

1. (sites) `Q[q1] = A`, `Q[q2] = C`; `q1 - 8 >= 0`, `q2 + 8 < M0`, `q2 - q1 = 17 > 8`; no site lies in offsets `0..7` or `M0-8..M0-1`; `P` agrees with `Q` on offsets outside `{q1,q2}`, on the first 8 and last 8 offsets, and has the same letter counts (242/248).
2. (identical neighbourhoods) for every `t` with `1 <= |t| <= 8`, `Q[q1+t] = Q[q2+t]`. (In fact this also holds for `|t| = 9` for this template; that is used only for the failed lag-9 remark in Section 6.3.)
3. (marker) `K = Q[54:78]` (length 24, contained in `P` at offset 54) occurs in each of `QQ`, `QP`, `PQ`, `QPQ` only at starts congruent to `54 mod M0`, and in each two-block word the only occurrence start `< M0` is `54`.
4. (per-block 9-mers) writing `block9(X,Y)` for the multiset of length-9 windows starting at offsets `0..M0-1` of the block `X` followed by block `Y`: `block9(Q,Q) = block9(Q,P) = block9(P,Q) = block9(P,P)`. The same holds at order 10; at order 11 the contributions differ (remark only).
5. (lag site variations) for `s = 1..9` the two sites' lag variations sum to zero (Section 3.2 notation: `Site_s(P) = Site_s(Q)`); for `s = 10` they differ by `D = {(C,A):+1, (A,A):-1, (A,C):+1, (C,C):-1}`, with neighbours `(Q[q1-10], Q[q1+10]) = (A,A)` and `(Q[q2-10], Q[q2+10]) = (C,A)`.

Provenance (not load-bearing): `Q` was obtained from the MI note's Section 6.3 template by overwriting offsets `29..45` except `37` with the corresponding radius-8 neighbourhood of `q1`. The MI template has *swapped mixed* neighbourhoods (lag cancellation without 9-mer cancellation, class `R`); the overwrite makes the neighbourhoods *identical*, which is exactly the extra condition that also cancels the 9-mer contributions (`Site` pairing in Lemma 3.1). Verifier [B] checks every item above directly on the final string, including that the marker property (item 3) survived the overwrite.

## 3. Block lemmas

Throughout, a *block word* is a cyclic concatenation of `n >= 1` blocks, each `Q` or `P` (`n_Q` of them `Q`, `n_P` of them `P`, `n = n_Q + n_P`), total length `n*M0`. Positions are indexed by (block `i`, offset `o in Z_{M0}`).

### 3.1 Order-9 frequencies are composition-independent

**Lemma 3.1 (proved here from Lemma T).** *For every block word `X` as above and every 9-mer `w`, `C_X(w) = n * F_w`, where `F_w` is the per-block attributed count of `w` in `QQ` (windows whose start lies in the first block). Hence the cyclic 9-mer frequency of `X` is `F_w / M0`, independent of `n` and of the block sequence. The same holds for order 1 (per-block letter counts of `Q` and `P` agree).*

*Proof.* Attribute each cyclic 9-mer window to the block containing its start, at offset `o`.

- *Crossing windows* (`o >= M0 - 8`): the window uses offsets `o..M0-1` of its own block (no sites, by Lemma T(1): sites are at `20, 37 <= M0-9`) and offsets `0..o+8-M0 <= 7` of the next block (no sites). Its letters are therefore the common template letters, independent of both block types and of the following block.
- *Internal windows* (`o <= M0 - 9`): the window lies inside its block. If it covers no site, it is a common template pattern. If it covers a site, it covers exactly one: the sites are distance `17 > 8`, and a length-9 window spans offsets differing by at most `8`. A window covering site `q_j` starts at `o in [q_j-8, q_j]`; all its letters except possibly the centre are template letters `Q[o..o+8]` with the centre replaced by the block's site symbol `v_j`.
Now pair the site-covering windows of a `P` block with those of a `Q` block. A `P`-block window covering `q1` at relative offset `t` (centre position `q1`, window letters at `q1+t`) has centre `C = Q[q2]` and neighbour letters `Q[q1+t] = Q[q2+t]` for `t != 0` (Lemma T(2)); it is therefore identical to the `Q`-block window covering `q2` at the same relative offset `t`. Symmetrically, `P`-block windows covering `q2` equal `Q`-block windows covering `q1`. Hence the multiset of internal windows attributed to a `P` block equals that attributed to a `Q` block, and adding the common crossing windows gives `block9(P, *) = block9(Q, *)` — exactly Lemma T(4), whose finite check is the same statement. Summing over the `n` blocks gives `C_X(w) = n F_w`. Order 1 is immediate from equal per-block letter counts. `[]`

### 3.2 Lag frequencies at shifts `t = k*M0 + s` are composition-independent

**Lemma 3.2 (proved here from Lemma T).** *Let `1 <= s <= 8` and `t = k*M0 + s` with `0 <= k` and `0 < t < n*M0`. For every block word `X` as above and all letters `x, y`, the lag count `C_X(t; x, y) = #{p : X_p = x, X_{p+t} = y}` equals `n * F_s(x,y)`, where `F_s` is independent of `n`, of the block sequence, and of `k`. Hence `R_X(t; x, y) = F_s(x,y)/M0`.*

*Proof.* Partition ordered pairs `(p, p+t)` by the offset `o in Z_{M0}` of `p`. The second endpoint has offset `o' = (o+s) mod M0` and lies in block `i+k` or `i+k+1` (the latter iff `o+s >= M0`), where `i` is `p`'s block. At most one endpoint is at a site offset: two site offsets differ by `17` or `M0-17` modulo `M0`, neither of which is `s in 1..8`.

- *Neither endpoint a site:* the pair is `(Q[o], Q[o'])`, contributing `n * e_{(Q[o],Q[o'])}` — define this summed over such `o` as `Common_s`.
- *First endpoint at site `q_j`:* then `o' = q_j + s <= 45 < M0` is not a site, and the pair is `(v_j, Q[q_j+s])` where `v_j` is block `i`'s site symbol. Summing over blocks by type gives `n_Q e_{(Q_j, Q[q_j+s])} + n_P e_{(P_j, Q[q_j+s])}` with `Q_1 = A, Q_2 = C`, `P_1 = C, P_2 = A`.
- *Second endpoint at site `q_j`:* then `o = q_j - s >= 12`, no offset wrap occurs, the destination block is `i+k`, and as `i` ranges over all blocks so does `i+k` (a permutation). The contribution is `n_Q e_{(Q[q_j-s], Q_j)} + n_P e_{(Q[q_j-s], P_j)}`.

Summing the site contributions over `j = 1, 2` for a block of type with site symbols `v = (v_1, v_2)` gives `Site_s(v) = sum_j [ e_{(Q[q_j-s], v_j)} + e_{(v_j, Q[q_j+s])} ]`. By Lemma T(2) the neighbours agree across sites: `Q[q1-s] = Q[q2-s] =: L_s` and `Q[q1+s] = Q[q2+s] =: R_s`. With `v_Q = (A,C)` and `v_P = (C,A)`,

```
Site_s(Q) = [e_(L,A)+e_(A,R)] + [e_(L,C)+e_(C,R)],
Site_s(P) = [e_(L,C)+e_(C,R)] + [e_(L,A)+e_(A,R)] = Site_s(Q),
```

termwise swapped by `j`. Therefore `C_X(t) = n_Q (Common_s + Site_s(Q)) + n_P (Common_s + Site_s(P)) = n * F_s` with `F_s = Common_s + Site_s(Q)`, independent of `k` (the destination-block permutation works for every `k`) and of the composition. `[]`

*Remark.* The proof uses only `s <= 8 < 17`, `q_j +/- s` inside the block, and neighbour equality at distance `s`. The same argument with `s = 10` is used in Section 6; there neighbour equality fails and `Site_{10}(P) != Site_{10}(Q)` is quantified (Lemma T(5)).

## 4. The family `S_a, g_a`: `E*` membership

### 4.1 `E_9`, `Delta = 0`, and `W_block`

**Lemma 4.1a (proved here from Lemmas 3.1–3.2).** *For `a >= 2`, `E_9(S_a, g_a)` holds and `Delta_{s,a,b}(S_a,g_a) = 0` for all `s = 1..8`, all letters `a, b`.*

*Proof.* `S_a` has `a+1` blocks, `g_a` has `a` blocks, `g0 = M0`. By Lemma 3.1 both have 9-mer frequency `F_w/M0`, and letter frequencies `242/490, 248/490, 0, 0` for both. By Lemma 3.2 at `t = M0 + s` (`k=1`) for `S_a` and `t = s` (`k=0`) for `g_a`, both lag frequencies equal `F_s/M0`; i.e. `R_{S_a}(M0+s; b,a) = R_{g_a}(s; b,a)`, which is `Delta_{s,a,b} = 0`. `[]`

**Lemma 4.1 (`W_block`; proved here).** *`W_block(S_a) = 68/h` for all `a >= 2`.*

*Proof.* Missing blocks have length `g0 = M0`. A length-`M0` window meets every offset modulo `M0` exactly once. Its letter-count vector equals the template count vector `c(Q) = (242, 248, 0, 0)`, except at the two site offsets: the offset-20 position in the window carries `C` instead of `A` iff that position is `p1` (the `P` block's site 1, at absolute position `p1 = a*M0 + 20`), and the offset-37 position carries `A` instead of `C` iff it is `p2 = p1 + 17`. (All other site-offset positions belong to `Q` blocks and carry the template letter.) Let `I_j` be the set of starts `r` whose length-`M0` window contains `p_j`; each `I_j` is a cyclic interval of `M0` starts, `I_2` is `I_1` shifted by `17`, so `|I_1 cap I_2| = M0 - 17` and `|I_j \ I_{3-j}| = 17`. The deviation of the count vector from `c(Q)` is `e_C - e_A` exactly on `I_1 \ I_2`, `e_A - e_C` exactly on `I_2 \ I_1`, and `0` elsewhere (containing both sites cancels). The mean deviation is `0` (17 starts of each sign), and each nonzero deviation has squared norm `2`. Hence `W_block = (17*2 + 17*2)/h = 68/h`. `[]`

### 4.2 The letter-gap threshold and the certified parameter

The letter gap is `lambda^2 * 68/h = (196/225)*(68/h)`. With `L = 490a`, `h = 490(a+1)`, the inequality

```
(196/225) * 68/h < 1/(250 sqrt L)
```

squared (both sides positive) is `gap^2 * 62500 * L < 1`, i.e. a constant multiple of `a/(a+1)^2 = 1/(a + 2 + 1/a)`. The denominator `a + 2 + 1/a` is strictly increasing in integers `a >= 1` (increment `1 - 1/(a(a+1)) > 0`), so the inequality holds iff it holds at the minimal crossing. Exact evaluation (verifier [D]) gives: it **fails** at `a = 447555` and **holds** at `a0 = 447556` (squared ratio `16224871720960/16224888728169 < 1` at `a0`). Hence for this template the letter-gap condition in `E*` holds iff `a >= a0`, with

```
L0 = 447556 * 490 = 219302440,   h0 = 219302930,   L0 < h0 < 2L0.
```

Note the scale: the letter gap is `Theta(1/L)` with coefficient `68 * 196/225 ≈ 59.3`, while the `E*` threshold is `Theta(1/sqrt L)`; crossing requires `sqrt L > 59.3 * 250 ≈ 14800`, i.e. `L` above about `2.2*10^8` — the exact minimal `a0` above. A template with site distance `delta` in place of `17` would give `W_block = 4*delta/h` by the same interval argument (finite remark, not used); `delta = 17` is retained because the marker/membership proof of Section 4.3 then matches the audited MI template geometry, and the packet imposes no upper limit on `L`.

### 4.3 Membership in `C_506` and primitivity

**Lemma 4.2 (proved here from Lemma T(3) and (I3)).** *For every `a >= 2`, `S_a` has distinct cyclic `(L-1)`-mers (hence is primitive and, by (I3), in `C_506(L)`), and `g_a` is primitive.*

*Proof.* Three steps. Write `M0 = 490`, `L = a*M0`, `h = (a+1)*M0`.

*(K) Marker positions.* `K = Q[54:78]` occurs in the cyclic word `S_a` (resp. `g_a`) exactly at starts `54 mod M0`. Indeed, a length-24 window of `S_a` starts in some block `i` and lies in the two consecutive blocks `(i, i+1)`; the occurring pairs are only `QQ`, `QP`, `PQ` (the block sequence is `Q^a P` cyclically; `PP` never occurs, and similarly for `g_a`). By Lemma T(3) the only occurrence start `< M0` in each of `QQ`, `QP`, `PQ` is `54`, so any occurrence in `S_a` starts at offset `54` within its first block.

*(U) Unique `P` block.* `P` contains `K` at offset `54`. Any occurrence of `P` (as a length-`M0` window) in `S_a` therefore gives a `K` occurrence at start+54, aligned by (K), so the occurrence starts at `0 mod M0` — an aligned block. Aligned length-`M0` windows are exactly the blocks, and only one block is `P`. So `P` occurs exactly once, at start `a*M0` in `S_a` (resp. `(a-1)*M0` in `g_a`). In particular both words are primitive: a nontrivial period shift would move the unique `P` occurrence to a different one. (Primitivity of `S_a` also follows from distinct `(L-1)`-mers below.)

*(D) Distinct `(L-1)`-mers of `S_a`.* Let `W_r` be the cyclic window of length `L-1 = a*M0 - 1` starting at `r`, and let `p1 = a*M0 + 20`, `p2 = p1 + 17` be the `P` block's site positions. Positions with offset `20 mod M0` in `S_a` are exactly the blocks' site-1 positions; among them only `p1` carries `C` (all others `A`). Positions with offset `37 mod M0` carry `A` only at `p2` (all others `C`).

The first `K` occurrence in `W_r` is at offset `d = (54 - r) mod M0 in [0, M0-1]`, fully inside the window since `d + 24 <= 513 <= a*M0 - 1` for `a >= 2`; by (K) every `K` substring of `W_r` is at an aligned start, so `W_r` determines `r mod M0`. The site-phase positions in `W_r` (indices congruent to `(20 - r) mod M0`, resp. `(37 - r) mod M0`) are computable from this phase. Now decode `r` from `W_r` alone:

- If `W_r` contains `p1`: the unique `C` at a site-1-phase index `o1` in `W_r` is `p1`, and `r = p1 - o1 (mod h)`.
- Else if `W_r` contains `p2`: the unique `A` at a site-2-phase index gives `r` similarly.
- Else: the complementary arc of length `M0 + 1` (the positions after `W_r`) contains both `p1, p2`. Let `c` be its start (`c = r + L - 1 mod h`, representative in `[0,h)`). The forward distances from `c` to `p1, p2` are both `<= M0`. No wrap is possible: if `c in (p1, p2]` (integers) the forward distance to `p1` is `>= h - 17 > M0`; if `c > p2` it is `>= p1 + 1 = a*M0 + 21 > M0`. Hence `c <= p1` and `p2 - c <= M0`, i.e. `c in J := [p2 - M0, p1]`, an interval of `474 = M0 - 16` consecutive integers inside `[0,h)`. Residues mod `M0` on `J` are distinct (`474 < 490`), and `c = r - 1 (mod M0)` (since `L` is a multiple of `M0`), so the phase determines `c`, hence `r = c - (L-1) (mod h)`.

The three cases are distinguished by the pattern `W_r` with its phase, so `W_r` determines `r`; all `h` windows are distinct. By (I3), `S_a in C_506(L)`; primitivity is also immediate from (U). By the second part of (I3), the primitive word `g_a` of length `L` likewise has singleton own-length fibre. `[]`

## 5. The certified pair

Combining Lemmas 4.1a, 4.1, 4.2 and Section 4.2 at `a = a0` proves the Corollary of Section 0: `(S_{a0}, g_{a0}) in E*` with `L0 = 219302440 >= 11857`. This refutes `(E*-emptiness)` as stated in guard4 Section 8.1 (which conjectured emptiness for primitive `S` at every `L >= 11857`; labelled conjecture there, disproved here by an explicit infinite subfamily). Finite instances `a = 2, 3` of every formula above (`E_9`, `Delta = 0`, lag-10 gap, `W_block = 68/h`, distinct `(L-1)`-mers, primitivity, unique `P`, aligned markers) are brute-force checked in verifier [C] as evidence; the all-`a` statements are Lemmas 3.1–4.2.

## 6. The lag-10 statistic rejecting the pair

### 6.1 The lag-10 gap

**Lemma 6.1 (proved here from Lemma T(5)).** *For every `a >= 2`, `Delta_{10,A,C}(S_a,g_a) = -1/(M0 * a * (a+1))`, where `Delta_{10,A,C} = R_{S_a}(M0+10; C,A) - R_{g_a}(10; C,A)`. Brute-force lag counts at `a = 2, 3` agree (verifier [C]).*

*Proof.* Repeat the Lemma 3.2 attribution at `s = 10` (`t = 10` for `g_a`, `t = M0 + 10` for `S_a`). The structural hypotheses still hold: site offsets differ by `17` or `M0-17`, neither `10`, so at most one endpoint of any lag pair is at a site; the neighbours `q_j +/- 10` (offsets `10..47`) are not sites; destination blocks are permutations as before. The only change is that neighbour equality fails. By Lemma T(5), with neighbours `(A,A)` at site 1 and `(C,A)` at site 2:

```
Site_10(Q): site1 (A→A): 2 e_(A,A);  site2 (C,C): e_(C,C) + e_(C,A)   [from (L,v)=(C,C),(v,R)=(C,A)]
Site_10(P): site1 (A,C): e_(A,C) + e_(C,A);  site2 (C,A): e_(C,A) + e_(A,A)
D := Site_10(P) - Site_10(Q) = {(C,A):+1, (A,A):-1, (A,C):+1, (C,C):-1}.
```

The common part `Common_{10}` is unchanged. Hence `C_{g_a}(10) = (a-1)*(Common+Site_Q) + (Common+Site_P) = a*F_Q + D` and `C_{S_a}(M0+10) = a*F_Q + (F_Q + D) = (a+1)*F_Q + D`, where `F_Q = Common_{10} + Site_{10}(Q)`. Dividing by `L = a*M0` resp. `h = (a+1)*M0`, the `F_Q/M0` terms cancel and `Delta_{10,A,C} = D_{(C,A)} * (1/((a+1)*M0) - 1/(a*M0)) = -1/(M0*a*(a+1))`. `[]`

### 6.2 Definition and rejection theorem

**Definition (lag-10 component).** For candidate `g` (`|g| = L`), reads `Y_1..Y_n`, set `xi_i = M(A, Y_{i,0}) * M(C, Y_{i,L-10})` and `R = R_g(10; C, A)`. Reject `g` iff `|xibar - R| > 8*sqrt(u/n)`. This uses only read positions `0, L-10` (`O(n)` products) and `O(L)` candidate preprocessing: no `h`, no `B`, worst-case `O(nL)` as a component of any guard.

Its mean under a truth `X` of length `h_X` is `R_X(h_X - L + 10; C, A)` by the same two-position calculation as guard4 Section 4.2 (positions `0` and `L-10` are distinct, noise independent given the clean window; `sum_y K(y,alpha) M(a,y) = 1[a=alpha]`; and `L-10 = -(g0+10) (mod h)` under `S`). Under `g_a` the candidate value is exact; under `S_a` the mean differs from it by `|Delta_{10,A,C}| = gap10 := 1/(490*a*(a+1))` (Lemma 6.1). The values of `xi_i` lie in `{3481/3136, -59/3136, 1/3136}` with `Var <= 4` and centred bound `<= 2` (the mean lies in the value interval, whose length is `<= 2`; verifier [A], re-checked guard4 constants).

**Theorem 6.2 (proved here modulo (I1),(I2); arithmetic in verifier [E]).** *At `a = a0`, `L = L0`, `B >= h`, `u >= 3`, if `n >= 5*2^40 * N*(B,L,2^-u)` then `Pr_{S_{a0}}[lag-10 component rejects g_{a0}] >= 1 - 2^-u`.*

*Proof.* By (I1) at `B >= h`, `n >= 5*2^40 * h^4*u/(52500*L) =: K*u` with `K = 5*2^40*h^4/(52500*L)` (a specific positive rational at `a0`). Let `tau = 8*sqrt(u/n)` and `d = gap10/2`.

- *Threshold:* `tau <= d` iff `256*u <= n*gap10^2`; since `n >= K*u` it suffices that `K*gap10^2 >= 256`. Verifier [E] checks this exact Fraction inequality at `a0` (value `12044384327927758585856/105056623986627675 ≈ 1.1e5`, NUMERIC).
- *Bernstein:* acceptance implies `|xibar - mean_S| >= gap10 - tau >= d`. By (I2) with `sigma^2 <= 4`, centred bound `<= 2`, the failure probability is at most `2 exp(- n*d^2/(8 + (4/3)*d))`. Since `d = gap10/2 << 1/2` (verifier [E]), the denominator is `< 9`, so the exponent is `> n*gap10^2/36 >= K*u*gap10^2/36`. This is `>= (u+1)*ln 2` iff `K*gap10^2/36 >= (u+1)/u * ln 2`; using `ln 2 < 1` (Section 1.3) and `(u+1)/u <= 4/3` for `u >= 3`, it suffices that `K*gap10^2/36 >= 4/3`, checked exactly in verifier [E]. Hence acceptance probability `<= 2*exp(-(u+1)) <= 2*2^{-(u+1)} = 2^-u` (using `e > 2`). `[]`

Completeness side (not needed for Theorem 6.2): under the candidate truth the same Bernstein values and the guard4 lag threshold give per-component failure `<= 2^{-(u+2)}` at the usual gate by the identical calculation to guard4 Section 3 (values, variance and range are the same at `s=10`); we label this *imported calculation*, and do not claim a full modified guard theorem here.

### 6.3 Why `s = 10` and not `s = 9` or order 10

By Lemma T(5) the lag site variation also vanishes at `s = 9` for this template, and by Lemma T(4) the per-block order-10 contributions of `Q` and `P` agree; the attribution proofs of Lemmas 3.1–3.2 extend verbatim to `s=9` / order 10 using radius-9 equality and site distance `17 > 9`, so both extensions have exactly zero population gap here. So a guard extended only to lag `9`, or to order-10 linear frequencies, still has zero population gap on `(S_a, g_a)`. The first separating lag is `s = 10` (Lemma 6.1); equivalently the per-block order-11 contributions differ (verifier [B], remark only — no rejection theorem is claimed for an order-11 statistic here). This is a property of this template, whose radius-9 neighbourhoods happen to agree; it is **not** a general claim that lag 10 (or order 11) suffices for arbitrary pairs.

## 7. What this does and does not settle; failed approaches

- **Disproved (proved here):** `(E*-emptiness)` for `L >= 11857` as conjectured in guard4 Section 8.1. `E*` contains the explicit infinite family `(S_a, g_a)`, `a >= a0`, with `L = 490a` unbounded. The "paired-defect inhabitation" left open in guard4 is realised — but by a different defect geometry from guard4 Section 5 (see below).
- **Failed approaches (recorded).** (i) Guard4 Section 5.4's flip-pair argument: for two-flip defect-block words on an *alternating period-2 background* with spacings in `[b-2, b+2]` **and even average spacing `b`** (guard4 Section 5.4's hypothesis), `Delta_1 != 0` unless periodic (re-checked at `b=22`, verifier [A]). The even-average-spacing hypothesis is essential: without it the unqualified shorthand is false — e.g. even `b >= 22`, two defects at starts `0, b` on `Z_{2b+2}` (spacings `b, b+2`) have flip-pair counts `P_S(1) = 2` and `P_S(b+1) = 2`, so `Delta_1^{eq} = 0`, yet the word is primitive/non-periodic (audit `22aade5c`, R2). It does not apply here: the periodic background is the length-490 block `Q` repeated, there is a single `P` block, and the cancellation is between two sites *inside* one block (distance 17), not between flip clusters at spacing `~g0`. (ii) The MI template with swapped mixed neighbourhoods: lag cancels but order-9 variations do not (class `R \ E_9`, MI Section 6.3); overwriting one neighbourhood to make them identical (Lemma T) is precisely the repair that moves the pair into `E_9`. (iii) Extending the lag component to `s = 9` only, or order-10 frequencies: zero gap on this template (Section 6.3). (iv) Hoping `W_block` is forced `>= c/sqrt(L)` under `Delta = 0`: false here, `W_block = 68/h` with `Delta = 0` and `E_9`.
- **Not proved / open.** Whether `Psi_2` (guard4) accepts `(S_{a0}, g_{a0})` at the true scale `n >= C_0 N*` is not decided here: `E*` membership only says the guard4 *sufficient* conditions (lag integrality `>= 1/h`, letter gap `>= 1/(250 sqrt L)`) do not apply. The letter component, for instance, might still reject at the true scale — its gap is `Theta(1/L)` and the certified scale `n >= 5*2^40 * h^4 u/(52500 L)` is enormous — but no such theorem is proved here, and the guard4 Proposition 7.1 (letter accepts at the `X5`-certified scale for the *defect* family) is a different family at a different scale statement, not imported to this pair. `(GUARD)` for `L < h < 2L` therefore remains **OPEN**, now with the additional exact obstruction that no proof via `E*`-emptiness for `Psi_2` can work. The strong form additionally needs candidate uniformity (guard3 Section 6.4, imported proof-technique gap), untouched here.
- **Conjecture (labelled, unproved).** The construction generalises hierarchically: templates with two sites (spaced `> R` apart, at least `R` from the block ends) having identical radius-`R` neighbourhoods would, by the same attribution, cancel lags `<= R` and orders `<= R+1`; whether such templates can simultaneously be given marker primitivity/`C_506` membership and small `W_block` at arbitrarily large `L`, inhabiting the analogue of `E*` for a guard extended to those lags/orders, is open. The first separating lag in the present instance is `R+2 = 10` because radius-9 neighbourhoods also agree. No general lower bound is claimed; deciding whether some fixed finite lag/order extension can close the guard, or whether the hierarchy is unavoidable, is the recommended next packet. (The present note proves the `R = 8` instance and the first-gap phenomenon at `s = 10` for one template.)

## 8. Finite verifier

`python3 docs/research/verify_506_full_read_bl_estar.py` (standard library and `fractions` only; exact arithmetic). It checks: [A] `lambda^2`, the guard4 `E*` boundary, `ln 2 < 1` via `e > 8/3`, lag values/range/`E[M^2]` constants, and the guard4 defect-family `Delta_1` at `b = 22`; [B] the template (counts, sites, spacing, identical radius-`<=9` neighbourhoods, marker occurrences in `QQ/QP/PQ/QPQ`, per-block order-9/10 equality for every following block and order-11 difference, lag site variations `s=1..9` zero and the exact `s=10` vector `D`); [C] instances `a = 2, 3`: `E_9`, `Delta(s<=8) = 0`, lag-10 gap formulas, distinct `(L-1)`-mers, primitivity of both words, unique `P`, aligned markers, `W_block = 68/h` by brute force; [D] the certified parameter `a0 = 447556` (letter-gap inequality by exact squaring, failure at `a0-1`, `L0, h0` values, monotonicity increment formula); [E] lag-10 threshold and Bernstein-exponent inequalities at `a0` from `n >= K*u`.

Recorded output 2026-12-12:

```
[ok] [A] lambda^2=196/225; guard4 E* boundary 225^2*11856<=24500^2<225^2*11857 (exact)
[ok] [A] ln2<1 via e>8/3>2 (exact partial sum; next terms positive)
[ok] [A] lag values {3481,-59,1}/3136, range<=2, E[M^2]<=3307/3136, square<4 (exact)
[ok] [A] guard4 defect family b=22: Delta_1(eq)=4/(3L)=1/33 (exact re-check)
[ok] [B] template: M=490, A/C counts 242/248, sites 20(A)/37(C), spacing/prefix/suffix (exact)
[ok] [B] radius-<=9 neighbourhoods of q1,q2 identical except centre (exact; radius 8 is used)
[ok] [B] marker K occurs only at aligned starts 54 mod 490 in QQ,QP,PQ,QPQ (exact)
[ok] [B] per-block 9-mer (and 10-mer) contributions Q==P for every following block (exact)
[ok] [B] lag site-variations vanish for s=1..9; s=10 D={CA:+1,AA:-1,AC:+1,CC:-1} (exact)
    NUMERIC-INT a=2: L=980 h=1470 W_block=34/735 (exact)
    NUMERIC-INT a=3: L=1470 h=1960 W_block=17/490 (exact)
[ok] [C] a=2,3: E9, Delta(s<=8)=0, lag-10 gap formula, W=68/h, distinct (L-1)-mers, primitive, unique P, aligned markers (exact)
    NUMERIC-INT a0=447556 L0=219302440 h0=219302930 letter-gap^2*62500*L0=16224871720960/16224888728169 (exact Fraction<1)
[ok] [D] certified a0=447556 minimal for this template; L0=219302440, h0=219302930 (exact)
    NUMERIC-INT K*gap10^2 at a0 = 12044384327927758585856/105056623986627675 (exact Fraction)
[ok] [E] lag-10 at a0: tau<=gap/2 and Bernstein exponent>=(u+1)ln2 from n>=5*2^40*N* (exact)
OK: all estar checks passed
```

The computations are evidence for the finite instances and the whole content of the finite template checks (Lemma T); the all-`a` statements are Lemmas 3.1–6.1, and the certified pair at `a0` (word length `219302440`, not constructed by the verifier) follows from those lemmas plus the exact arithmetic in [D]–[E]. This parametric mode of certification matches the audited MI family (template checks plus parametric arithmetic at a huge block count).

## 9. Limitations

- Modulo imports (I1)–(I3) at their stated scopes (Section 1.2). In particular, membership `S_a in C_506` uses the imported distinct-`(L-1)`-mers criterion (I3); the distinctness itself is proved for all `a >= 2` in Lemma 4.2 from the finite marker checks.
- The certified pair is given parametrically (`a0 = 447556`); the verifier does not materialise the length-`219302440` word. Template properties and the `a = 2, 3` instances are brute-forced; the passage to all `a` is the block-lemma proof, not computation.
- Theorem 6.2 (lag-10 rejection) is proved at `a0` only (the exact inequalities are checked there); Lemma 6.1's gap formula holds for all `a >= 2`, but the Bernstein/threshold inequalities at the certified scale are not asserted for all `a`.
- No statement is made that `Psi_2` accepts this pair at the true scale, and no general guard, `(GUARD)` proof, or lower bound is claimed. `(GUARD)` for `L < h < 2L` remains **OPEN**; `MI`-everywhere and strong-form uniformity remain open exactly as in guard4/guard5.

## Ledger

- **Question.** Packet `estar`: decide `E*`-emptiness for `L >= 11857` in the `L < h < 2L` guard (exactly `eps = 1/20`): prove `E*` empty structurally, or give an exact certified pair in `E*` at some `L >= 11857` (primitive, in `C_506`) plus a new `O(nL)` statistic without `h` or `B` rejecting it, or prove the strongest exact partial statement. Re-check guard4 facts used; keep `(GUARD)` open unless proved.
- **Result.** **Option (b) proved (modulo (I1)–(I3)): `E*` is non-empty.** Explicit block pair `S_a = Q^a P`, `g_a = Q^(a-1) P` over a length-490 template `Q` with two swapped sites having identical radius-8 neighbourhoods: `E_9` and `Delta_{s<=8} = 0` for all `a >= 2` (Lemmas 3.1–3.2), `W_block = 68/h` (Lemma 4.1), letter gap below threshold iff `a >= 447556` (Section 4.2), `S_a` primitive in `C_506` and `g_a` primitive for all `a >= 2` (Lemma 4.2). Certified pair at `L0 = 219302440`, `h0 = 219302930`, and for every `a >= a0`. New statistic: lag-10 component, gap `-1/(490*a*(a+1))` (Lemma 6.1), proved to reject at `n >= 5*2^40 N*` at `a0` (Theorem 6.2); lag-9/order-10 extensions have zero gap on this template. `(GUARD)` remains **OPEN**; no claim that `Psi_2` accepts the pair at the true scale; no tag upgraded.
- **Epistemic class.** New proved inhabitation theorem (parametric family, finite template inputs exact-checked) disproving the guard4 `E*`-emptiness conjecture, plus a proved single-component rejection theorem at the certified scale for the certified parameter. Conditional only on named audited imports (I1)–(I3). Not an audit, no Lean, no milestone claim.
- **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; Definition P/V via guard4 Section 1.1; `X5(2)` lower bound (I1); standard Bernstein (I2); distinct-`(L-1)`-mers criterion (I3). Guard4 facts used are listed in Section 1.3 and re-checked in verifier [A]; the MI template is used only as provenance for the construction idea, with all template properties re-checked on the final string in [B].
- **Evidence.** Proofs in Sections 2–7; `verify_506_full_read_bl_estar.py` recorded in Section 8 (`[A]` guard4 re-checks incl. defect family at `b=22`; `[B]` template incl. marker, per-block order-9/10 equality, lag variations `s<=9` zero and exact `s=10` vector; `[C]` brute force at `a=2,3` incl. `E_9`, `Delta`, `W_block`, distinct `(L-1)`-mers; `[D]` `a0` minimality and `L0/h0` by exact squaring; `[E]` lag-10 threshold/Bernstein arithmetic at `a0`).
- **Failed approaches.** Guard4 §5.4 flip-pair/periodicity argument (alternating background, spacings near `b` with even average spacing `b`): inapplicable to a single-`P`-block template with in-block paired sites. MI swapped-mixed template: lag cancels, order-9 does not (`R`, not `E_9`) — repaired by identical neighbourhoods. Lag-9 or order-10 extensions: zero population gap on this template (radius-9 neighbourhoods agree). Expecting `Delta = 0 + E_9` to force `W_block ≳ 1/sqrt L`: refuted, `W_block = 68/h` here.
- **Recommended next packet.** (i) Independent audit of this note (priority: Lemma 3.2 destination-permutation attribution at `s=10`, Lemma 4.2 recovery cases, Theorem 6.2 constant bookkeeping). (ii) Decide the next hierarchy level: characterise pairs in the `E*`-analogue for lags `<= 10` / orders `<= 11` — construct identical-radius-10 (or 11) paired-site templates inhabiting it, or prove a structural barrier at some fixed lag/order; this decides whether lag/order extensions can ever close `Psi_2`-style soundness. (iii) Whether `Psi_2`'s letter component rejects the present pair at the true scale (gap `59/h` vs fluctuation at `n ≳ C_0 N*`) — labelled open here. (iv) `MI`-everywhere off `E_9` and strong-form uniformity, as before.
- **Branch and commit.** Branch `research/506-s49-estar-20261212`, based on `origin/optimal-noisy` (at `9d582c0e`); verifier commit `fec3f65a`, note commit recorded in the push (see git log on the branch). Not merged; no GitHub post.

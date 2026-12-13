# The fixed-order hierarchy does not close for `H_k` or the one explicit first-moment test `G_k`: for every fixed `k` a sparse paired-site pair in `C_506` agrees on all orders `<= k` and all lags `<= k` (#506 milestone 2)

Status: **research note. Result (proved here, modulo the named imported inputs (I1)–(I3) of Section 1.2): option (b) of the packet — the hierarchy question is decided for the classes `H_k` and `G_k` exactly as defined in Section 7 (Sections 1.1 and 7.3). For every fixed integer `k >= 1` there is an explicit pair `(S_{k,a_k}, g_{k,a_k})` with `S` primitive in `C_506(L)`, `g` primitive, `L < h < 2L`, agreeing on all cyclic order-`m` frequencies for `m <= k`, with all read-boundary lag gaps `Delta_{s,x,y} = 0` for `s <= k`, and with letter gap `lambda^2 W_block(S) < 1/(250 sqrt L)` (Theorem C, Section 5). The first separating lag for this template is exactly `s = k+1`, with gap `1/h` (Lemma 6.1). Two formal bounded classes are proved fooled: any decision based only on lag pairs / fixed-placement `m`-mers with `m,s <= k` has identical law under `S` and `g` (Proposition 7.1), and `G_k` of Section 7.2 — one explicit first-moment threshold test, not all bounded-order guards — accepts the wrong candidate with probability `>= 1 - 2^-u` at every `n >= 4(u+2k+4)`, in particular at `n >= N*(h,L,2^-u)` for the chosen parameters (Theorem 7.2). The negative result is for the classes `G_k`/`H_k` exactly as defined in Section 7: neither is a weak `(GUARD)`. The strong `(GUARD)` for all `h > L` was **OPEN** at that point: the proof in [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) (audited, with repairs) rests on Lemma CV, which is refuted for this read model by the kernel-checked `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` (see [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)); [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) restores, for the modified test `Psi_U'`, only the `L < |S| < 2L` part of the strong guard (Theorem SG-2L), so `h = 2L`, `h > 2L` and everything needing all `|S| > L` were open at that point. **Update 2026-12-13:** [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited: PASS with repairs R-1..R-3 and verifier items V-1..V-2) supplies the `h >= 2L` part for the modified test `Psi_long`, modulo its Section 2 imports at their audited scopes; with Theorem SG-2L for `L < h < 2L` this yields the strong `(GUARD)` for all `h > L`, at exactly `eps = 1/20`, for the contiguous circular uniform-start read model, with `B >= |S|` in soundness; downstream items that need more than the guard (`X10'`'s decoder/slice half) remain open; `X10'` still needs its decoder half. Guards using whole-read joint statistics (correlations across placements, letter-count variance at the true scale, studentized whole-read variances, likelihoods) are outside the proved-fooled classes and are not ruled out here. No Lean, no milestone claim, no tag upgrade, no general lower bound beyond the named classes.** Exactly `epsilon = 1/20`; no other noise rate is considered. Session 50, 2026-12-12. Independently audited at `d8d2ea50` (PASS with repairs R1–R5); repairs applied in this revision.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Sources read and used, at their audited statements unless flagged:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock);
[full-read-bl-guard4-506.md](full-read-bl-guard4-506.md) on `origin/optimal-noisy` (re-audited; `Psi_2`, `E*` in Section 0, population identities Sections 4.1–4.2, Corollary 6.4 — facts used are re-checked in Section 1.3 / verifier [A]);
[full-read-bl-guard3-506.md](full-read-bl-guard3-506.md) on `origin/optimal-noisy` (Proposition 5.2: an orders-only fixed-order barrier; imported as context in Section 9 — the simultaneous lag statement there is false for its run family, finite check in verifier [F]);
[full-read-bl-estar-506.md](full-read-bl-estar-506.md) on `origin/research/506-s49-estar-20261212` at `35488e54` (the `k = 9/8` instance via a length-490 complex template, and the conjecture in its Section 7 that identical-radius-`R` paired-site templates generalise hierarchically; **unaudited — used only as the construction idea; the sparse template below is proved and checked directly, and no estar template fact is load-bearing**).
The unaudited guard5 note (`docs/research/full-read-bl-guard5-506.md` on `origin/research/506-s49-lin9guard-20261212` at `40c18991`, repairs on `origin/research/506-s49-g5fix-20261212` at `042034b6`) is context only: nothing below depends on it. In particular the studentized whole-read acceptance (`Lemma EB` there) is **not** imported; see the boundary discussion in Section 7.3.

Companion finite verifier:
[`verify_506_full_read_bl_hierarchy.py`](verify_506_full_read_bl_hierarchy.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 10.

Labels: **proved** (argument here, modulo named imported inputs (I1)–(I3) at their stated scope), **imported** (proved in a named audited note at its stated scope), **verified finite** (exact bounded computation; evidence for the parametric formulas, and the whole content of finite template/instance checks), **open**, **conjecture** (labelled, unproved), **conditional** (hypothesis in the same sentence).

## 0. Result

Fix `k >= 1`. Put `d = k+1`, `q1 = k+1`, `q2 = 2k+2`, `M = 4k+8`. Let `Q` be the word `A^M` with the single letter at offset `q2` changed to `C`, and `P` be `A^M` with the single letter at offset `q1` changed to `C` (Section 2). For `a >= 2` put

```
S_{k,a} = Q^a P   (length h = (a+1)M),      g_{k,a} = Q^(a-1) P   (length L = aM),
```

cyclic words, so `L < h < 2L` and `g0 = h - L = M`. Letters `G, T` do not occur in the clean words.

- **Theorem A (simultaneous agreement; proved here, Lemmas 3.1–3.2, for every `a >= 2`).** For every `m = 1..k` all cyclic `m`-mer frequencies of `S_{k,a}` and `g_{k,a}` agree; for every `s = 1..k` and all letters `x, y`, `R_{S}(M+s; x, y) = R_{g}(s; x, y)`, i.e. `Delta_{s,x,y} = 0`. (The proof in fact also gives orders `<= k+1`; lags are the binding constraint, Lemma 6.1.)
- **Theorem B (membership; proved here modulo (I3), Section 4, for `a >= 3`).** `S_{k,a}` is primitive, has distinct cyclic `(L-1)`-mers, hence is in `C_506(L)`; `g_{k,a}` is primitive. The proof is a decoder for the start `r` from the length-`(L-1)` window, using only the `C`-spacing pattern `{M-d, M, M+d}` (no marker substring is needed).
- **Theorem C (letter gap and parameters; proved here, Section 5).** `W_block(S_{k,a}) = 4d/h` for all `a >= 2`. With the explicit `a_k = max{3, floor(coeff_k)+1, 70000(2k+7)}` (`coeff_k` in Section 5), the pair at `a = a_k` also satisfies `lambda^2 W_block(S) < 1/(250 sqrt L)`. Hence it lies in the analogue `E*_k` of guard4's exceptional class with orders/lags bounded by `k` (Definition 1.1), for every fixed `k`.
- **Theorem D (bounded classes fooled; proved here modulo (I1),(I2), Section 7).** At `a = a_k`: (i) for `s <= k` the noisy lag-pair law and for `m <= k` the fixed-placement noisy `m`-mer law are *identical* under `S` and under `g` (Proposition 7.1); (ii) `G_k` (Definition 7.2 — one explicit first-moment threshold test, not all bounded-order guards; whole-read averaged linear `m`-mer statistics for `m <= k` plus lag statistics for `s <= k`, threshold `2 B*_k sqrt(v/n)`, `B*_k = (59/56)^(k+2)`, `v = u+2k+4`) accepts `g` under `S` with probability `>= 1 - 2^-u` whenever `n >= 4v`, and by (I1) already whenever `n >= N*(h,L,2^-u)` at `a = a_k` (Theorem 7.2). So neither class contains a weak `(GUARD)`: for any proposed `C_0`, weak soundness would require acceptance `<= 2^-u` for all `n >= C_0 N*`, whereas at `n_1 = max(ceil(C_0 N*), 4v)` acceptance is `>= 1 - 2^-u` (Corollary in Section 7.2).
- **First separation for this template (Lemma 6.1).** At lag `s = d = k+1`, `Delta_{d,C,C} = 1/h != 0`. This does not contradict the hierarchy statement: the guard bound `k` is fixed *before* the template is chosen, and the template for bound `k+1` moves the separation to lag `k+2`.

**(GUARD) stays OPEN.** Theorem D rules out exactly the classes `H_k` (pair-law/fixed-placement decisions) and `G_k` (the one explicit first-moment threshold test of Definition 7.2) for each fixed `k`. It does not rule out a guard using statistics whose law depends on correlations between placements inside a read (lags up to `L`), on the letter-count variance at the true scale, on empirical variances of whole-read statistics compared against candidate variances, or on likelihoods. Section 8 states precisely what such a guard (option (a)) would additionally need.

## 1. Setting, definitions, imported inputs, re-checked facts

### 1.1 Definitions

`S in C_506(L)`: primitive circular word of length `h >= L` whose own-length `L`-spectrum fibre is a singleton (composition3 Definition P, via guard4 Section 1.1). For a cyclic word `X`, `c_m(w; X)` is the cyclic count of the `m`-mer `w`, and `R_X(t; x, y) = #{p : X_p = x, X_{p+t} = y}/|X|` (indices mod `|X|`). With `g0 = h - L`, the read-boundary lag gap at lag `s` (guard4 Section 4.2, with `x, y` in place of its swapped `(b,a)`) is

```
Delta_{s,x,y}(S,g) = R_S(g0+s; x, y) - R_g(s; x, y).
```

The letter gap is `lambda^2 W_block(S)`, `lambda = 14/15`, where `W_block(S)` is the sum over letters of the variance of the letter count over uniform length-`L` windows of `S`, equivalently over uniform length-`g0` missing blocks (guard4 Section 4.1). For fixed `k >= 1` define the analogue exceptional class

```
E*_k = { (S,g) : S in C_506(L), L < h < 2L, orders m<=k frequencies of S and g agree,
         Delta_{s,x,y} = 0 for all s<=k and all x,y,
         and lambda^2 W_block(S) < 1/(250 sqrt L) }.
```

Guard4's `E*` is the hybrid class `E*_{9,8}` (its `E_9` is orders `1` and `9`, hence all orders `<= 9` by marginalisation, and lag bound `8`); it is not hierarchy-`E*_9` under the definition above (which requires lags `<= 9`), and hierarchy-`E*_9` is a strict subset of `E*_{9,8}`. The estar pair inhabits `E*_{9,8}`, and the `k = 9` pair below lies in both. Theorem C inhabits `E*_k` for every fixed `k`.

The two bounded classes proved fooled in Section 7 are defined there (Definition 7.2 for `G_k`; `H_k` in Proposition 7.1 is any decision function of the lag-pair / fixed-placement observations alone). `H_k` is exact for its named lag-pair/fixed-placement observation types, while `G_k` is one explicit first-moment threshold test, not an exhaustive formalisation of every bounded-order guard (Section 7.3). Guard3 Proposition 5.2 (**imported**) already proves the orders-only analogue for threshold guards on linear `m`-mer frequencies; it gives no lag agreement (Section 9).

### 1.2 Imported inputs (exact scopes used)

- **(I1) `X5` lower bound + monotonicity** (composition3, audited; guard4 Section 1.1): `N*(B,L,2^-u) >= B^4 u/(52500 L)` for `B > L`, `u >= 3`, monotone in `B`; hence for the pair at `B = h`, `N* >= h^4 u/(52500 L)`. Used only for the scale remark in Theorem 7.2.
- **(I2) Bernstein** (standard form used in guard3/guard4): for iid `X_i` with `Var <= sigma^2` and `|X_i - E X_i| <= D`, `Pr[|avg - mean| >= tau] <= 2 exp(- n tau^2 / (2 sigma^2 + (2/3) D tau))`. Used only in Theorem 7.2.
- **(I3) Distinct `(L-1)`-mers criterion** (guard3 Proposition 5.1 argument, via guard4 Section 5.1): if `S` of length `h` has all `h` cyclic `(L-1)`-mers distinct, its order-`(L-1)` de Bruijn graph is a single directed cycle, so its own-length `L`-spectrum fibre is a singleton and `S in C_506(L)`. Also imported from the same place: every primitive length-`L` word has singleton own-length spectrum fibre (used only for the remark that `g_{k,a}` is in the analogous class; not needed for Theorem C).

### 1.3 Facts used from audited notes, re-checked here

Verifier [A] recomputes exactly: `K M = I` for the `eps = 1/20` channel (`K` diagonal `19/20`, off-diagonal `1/60`; `M = K^{-1}` diagonal `59/56`, off-diagonal `-1/56`), `lambda^2 = 196/225`, the lag debiased values `{3481, -59, 1}/3136` of range `<= 2`, the product bound `|prod_{j<m} M(.,.)| <= (59/56)^m`, `ln 2 < 1` via `e > 8/3 > 2`, and the guard4 `E*` boundary `225^2 * 11856 <= 24500^2 < 225^2 * 11857` (context only; our parameters are not tied to that boundary). No fact from the unaudited estar template or the unaudited guard5 note is used.

## 2. The sparse template

Fix `k >= 1` and set

```
d = k+1,   q1 = k+1,   q2 = 2k+2,   M = 4k+8.
```

`Q` is the length-`M` word over `{A,C}` with `Q[q2] = C` and `A` elsewhere; `P` is `A` everywhere except `P[q1] = C`. Thus `Q` and `P` have identical letter counts (`M-1` of `A`, one of `C`), differ exactly at the two sites `q1, q2`, and the site symbols are swapped: `Q`-sites `(A,C)`, `P`-sites `(C,A)`. The following hold by the displayed formulas (verifier [B], `k = 1..64`):

1. `M > 2d`, `q2 - q1 = d > k`, `M - d > k`, `q1 - k >= 1`, `q2 + k < M`. In particular no site lies in the first `k` or last `k` offsets relevant below, and the radius-`k` neighbourhoods of the sites lie inside the block.
2. (Identical neighbourhoods) for `1 <= |t| <= k`, `Q[q1+t] = Q[q2+t] = A`. This is the condition of estar's Lemma T(2), here realised trivially because every non-site letter is `A`.

A *block word* is a cyclic concatenation of `n >= 1` blocks, each `Q` or `P`. `S_{k,a}` and `g_{k,a}` are block words with a single `P` block (last). The key point of the sparse choice is that the only `C` in a block is at a site, so every window/pair not touching a site is `A`-only, and site-touching windows/pairs are classified by the single covered site.

## 3. Block lemmas: orders and lags agree to `k`

### 3.1 Orders

**Lemma 3.1 (proved here from Section 2).** *For every block word `X` with `n` blocks and every `1 <= m <= k`, the cyclic `m`-mer count of `X` is `n F_m(w)` for a per-block count `F_m(w)` independent of `n` and of the block sequence. Hence every block word has cyclic `m`-mer frequency `F_m(w)/M`, and in particular `S_{k,a}` and `g_{k,a}` agree at all orders `<= k` (indeed the proof gives `m <= k+1`).*

*Proof.* Attribute each cyclic `m`-window to the block containing its first position, at offset `o in Z_M`. If `o >= M-m+1` (crossing; vacuous for `m = 1`) the window uses offsets `o..M-1` of its block, all `>= M-k+1 = 3k+9 > q2`, hence all `A`, and offsets `0..o+m-1-M <= m-2 <= k-2 < q1` of the next block, hence all `A`: the pattern `A^m`, independent of both blocks. If `o <= M-m` the window is internal. It covers at most one site, since its span is `m-1 <= k-1 < d`. If it covers no site it is `A^m` (the only possible `C` in a block is at a site). If it covers site `q_j` at relative position `t in [0, m-1]` (start `o = q_j - t`, which lies in `[0, M-m]` for both `j` since `q1-(m-1) >= 2` and `q2 <= M-m`), the pattern is `A^t v A^{m-1-t}` where `v` is that block's symbol at `q_j`. Pair the windows of a `P` block with those of a `Q` block at the same `(j, t)` swapped: `P` at `(q1, t)` has `v = C` and `Q` at `(q2, t)` has `v = C`; `Q` at `(q1, t)` and `P` at `(q2, t)` both have `v = A`. The attributed multisets per block are therefore equal (`blockm` equality in verifier [B]), crossing windows included. Summing over the `n` blocks gives the claim. `[]`

### 3.2 Lags

**Lemma 3.2 (proved here from Section 2).** *Let `1 <= s <= k`, `t = J M + s` with `J >= 0` and `0 < t < nM`. For every block word `X` with `n` blocks and all letters `x, y`, the lag count `C_X(t; x, y)` equals `n F_s(x, y)` with `F_s` independent of `n`, the block sequence, and `J`. Hence `R_X(t; x, y) = F_s(x, y)/M`; in particular `R_{S_{k,a}}(M+s; x, y) = R_{g_{k,a}}(s; x, y)`, i.e. `Delta_{s,x,y} = 0` for `s <= k`.*

*Proof.* Partition ordered pairs `(p, p+t)` by the offset `o` of `p`. The second endpoint has offset `o' = (o+s) mod M` and lies in block `i+J` or `i+J+1` (`i` = `p`'s block). At most one endpoint is at a site offset: site offsets differ by `d > k >= s` and by `M-d > k >= s` cyclically, neither equal to `s in 1..k`.

- *Neither endpoint a site:* the pair is `(A, A)` (non-site letters are `A` in both block types).
- *First endpoint at site `q_j`:* `o' = q_j + s < M` (since `q2 + s <= 3k+2 < M`) is not a site; the pair is `(v_j, A)`, `v_j` the site symbol of block `i`.
- *Second endpoint at site `q_j`:* `o = q_j - s >= 1` is not a site and no offset wrap occurs; the destination block is `i+J`, and as `i` ranges over `Z_n` so does `i+J`. The pair is `(A, v_j)` of the destination block.

Summing the site contributions over `j = 1, 2` for a block with site symbols `v` gives `Site_s(v) = sum_j [e_{(A, v_j)} + e_{(v_j, A)}]`. For `v_Q = (A, C)`: `{(A,A): 2, (A,C): 1, (C,A): 1}`; for `v_P = (C, A)`: termwise the same. Hence `C_X(t) = n_Q (Common_s + Site_s(Q)) + n_P (Common_s + Site_s(P)) = n F_s`, independent of `J` (the destination permutation works for every `J`) and of the composition. Apply with `(X, t) = (S_{k,a}, M+s)` (`J = 1`) and `(g_{k,a}, s)` (`J = 0`). `[]`

## 4. Primitivity and `C_506` membership: the `C`-spacing decoder

Throughout this section fix `k` and `a >= 3`, write `M, q1, q2, d` as in Section 2, `L = aM`, `h = (a+1)M`, `S = S_{k,a}`, `g = g_{k,a}`. Positions are in `Z_h` (resp. `Z_L`) with representatives in `[0, h)`.

### 4.1 `C` positions and gaps

The `C` positions in `S` are exactly `iM + q2` for `i = 0..a-1` (the `Q` blocks) and `c* := aM + q1` (the `P` block); denote the missing position `m* := aM + q2` (letter `A`), its predecessor `C` `prev := (a-1)M + q2`, and the successor of `c*` cyclically `succ := q2`. Successive `C` gaps (forward distances) are: `M` repeated `a-1` times, then `M - d` (`prev -> c*`), then `M + d` (`c* -> succ` cyclically). In `g` the same description holds with `a` blocks: `M - d` and `M + d` each occur once (and `M` occurs `a-2` times), so each of `S, g` has a *unique* gap of size `M - d`.

**Primitivity.** A nontrivial rotation preserving `S` (resp. `g`) preserves the `C` set and its cyclic gap sequence, hence maps the unique `M-d` gap to itself and fixes its initial `C`; a translation of `Z_h` fixing a point is `0`. So both words are primitive. `[]`

### 4.2 Distinct `(L-1)`-mers

Let `W_r` be the cyclic window of `S` of length `L-1 = aM-1` starting at `r`, and let `A_r` be its complementary arc (the next `M+1` positions). We exhibit a decoder recovering `r` from `W_r` alone; hence the `h` windows are distinct. Note `M > 2d`, so an `(M+1)`-arc contains at most two `C`s (three would span `>= 2(M-d) > M`), and `W_r` therefore contains at least `a-1 >= 2` of the `a+1` `C`s.

Two consecutive `C`s in `W_r` are consecutive `C`s of `S` (the subarc between them lies in `W_r`), so their spacing is one of `M-d, M, M+d`.

*Neighbour lemma.* If `c* in W_r` then `prev in W_r` or `succ in W_r`. Indeed `A_r` cannot contain both `prev` and `succ`: the two directed circular distances between them are `2M` (through `c*`) and `(a-1)M >= 2M` (the other way, using `a >= 3`), both `> M`, whereas two points of an `(M+1)`-interval are at directed distance `<= M` in the interval direction. Since `c* notin A_r`, at least one neighbour lies in `W_r`. Moreover if `prev in W_r` then `prev` precedes `c*` in `W_r` at spacing `M-d` (the other directed distance is `aM+d`, exceeding the maximum offset difference `aM-2` in `W_r`); if `prev notin W_r` but `succ in W_r`, then `c*` precedes `succ` at spacing `M+d` (`succ` preceding `c*` in `W_r` would put the long arc `succ -> prev -> c*` inside `W_r`, forcing `prev in W_r`). Consequently: *if no spacing `M-d` or `M+d` occurs in `W_r`, then `c* notin W_r`*, and all `C` spacings in `W_r` equal `M`.

*Decoder.* (1) If a spacing `M-d` occurs in `W_r`, the pair is `(prev, c*)` (the unique such gap); if its first element is at offset `j`, then `r = c* - (j + M - d) mod h`. (2) Else if a spacing `M+d` occurs, the pair is `(c*, succ)`; if its first element is at offset `j`, then `r = c* - j mod h`. (3) Else all spacings are `M`. Let `rho` be the offset of the first `C` mod `M`. Since `c* notin W_r` (above), every `C` in `W_r` is a `Q`-block `C` at a position `== q2 (mod M)`, so `r == q2 - rho (mod M)`, and the position at offset `rho` (valid since `rho < M <= L-2`) is a `q2`-phase position. Positions `== q2 (mod M)` in `S` are exactly the block positions `iM+q2`; the only one carrying `A` is `m*`.

- (3A) If `W_r[rho] = A`, that position is `m*`, so `r = m* - rho mod h`.
- (3C) If `W_r[rho] = C`, then `m* notin W_r`: otherwise `m*` would sit at an offset `== rho (mod M)`; at offset `rho` it would be `A`, contradicting the case, and at offset `>= rho + M > d` the position `m* - d = c*` would lie in `W_r` (offset `>= 0`), contradicting `c* notin W_r`. Hence the complementary arc `A_r` (start `c_s = r + L - 1 mod h`, length `M+1`) contains both `c*` and `m*`. The starts whose length-`M` forward interval contains both are exactly the integer interval `I2 = [m* - M, c*]` (representatives in `[0, h)`; `m* - M = (a-1)M + q2 >= 0`, so no wrap), of size `M - d + 1 <= M - 1`, whose residues mod `M` are distinct. Since `c_s == r - 1 (mod M)` (`L` is a multiple of `M`), the phase determines `c_s` uniquely in `I2`, and `r = c_s - (L-1) mod h`.

In every case the decoder output is a function of `W_r` alone and equals `r`. Hence all `(L-1)`-mers are distinct, `S` is primitive, and by (I3) `S in C_506(L)`. The decoder is implemented and tested on every start for sample instances in verifier [F]. `[]`

*Remark.* The condition `a >= 3` is used only in the neighbour lemma ((a-1)M >= 2M). For `a = 2` the two directed `prev`–`succ` distances are `2M` and `M`, and the lemma's argument fails. Exact boundary case (audit `d8d2ea50`; verifier [F]): at `k = 1` (`M = 12`, `q1 = 2`, `q2 = 4`), `a = 2`, `S` of length `36`, start `r = 17 = prev+1` (with `prev = 16`, `c* = 26`, `succ = 4`), the window `W_r` (length `23`) contains only `c*` among the special `C`s, both neighbours lie in the complementary arc, the decoder takes branch (3C) and returns `31 != 17`; more generally the stated decoder fails at exactly one start `r = prev+1` for `k = 1..6` at `a = 2`, while distinctness still holds in those samples. This confirms `a >= 3` is essential for *this decoder*; no `a = 2` membership claim is made here (Theorem C uses `a >= 3`).

## 5. `W_block`, the letter threshold, and `a_k`

**Lemma 5.1 (`W_block`; proved here).** *For all `a >= 2`, `W_block(S_{k,a}) = 4d/h`.*

*Proof.* Missing blocks have length `g0 = M`. A length-`M` window meets every offset mod `M` exactly once. Relative to the base count vector `c(Q) = (M-1, 1, 0, 0)` at `(A, C, G, T)`, its count deviates exactly when it contains precisely one of the two defect positions of the `P` block: `p1 = aM+q1` (carries `C` instead of `A`) or `p2 = aM+q2` (carries `A` instead of `C`). The start sets `I_1, I_2` are cyclic intervals of `M` starts, `I_2` shifted by `d`; hence `|I_1 \ I_2| = |I_2 \ I_1| = d`, the deviation is `e_C - e_A` on `I_1 \ I_2`, `e_A - e_C` on `I_2 \ I_1`, and `0` elsewhere (both defects cancel). The mean deviation is `0` and each nonzero deviation has squared norm `2`, so `W_block = (2d + 2d)/h = 4d/h`. `[]`

The letter gap is `lambda^2 * 4d/h`. Squaring `lambda^2 * 4d/h < 1/(250 sqrt L)` (both sides positive) gives, with `L = aM`, `h = (a+1)M`,

```
ratio^2 := (lambda^2 4d/h)^2 * 62500 L = coeff_k * a/(a+1)^2,
coeff_k := (196/225)^2 * 62500 * 16 d^2 / M,   d = k+1, M = 4k+8.
```

Since `a/(a+1)^2 < 1/a`, any `a > coeff_k` satisfies the inequality. Define explicitly

```
a_k := max{ 3, floor(coeff_k) + 1, 70000*(2k+7) }.
```

The third term gives `h^4/L = (a+1)^4 M^3/a > a^3 M^3 >= 70000*(2k+7)` at `a = a_k` (used in Section 7.3). Verifier [D] checks the identity, both inequalities, and the values of `a_k` for `k = 1, 2, 3, 8, 20, 50` exactly (e.g. `k = 1`: `a_1 = 630000`, `L = 7560000`).

**Theorem C (proved here modulo (I3)).** *For every fixed `k >= 1`, the pair `(S_{k,a_k}, g_{k,a_k})` satisfies: `S` primitive in `C_506(L)`, `g` primitive, `L < h < 2L`, all orders `<= k` agree, `Delta_{s,x,y} = 0` for `s <= k`, and `lambda^2 W_block(S) < 1/(250 sqrt L)`; i.e. `(S,g) in E*_k`. The same order/lag/`W_block` conclusions hold for every `a >= 2`, and membership for every `a >= 3`.* `[]`

## 6. The first separating lag

**Lemma 6.1 (proved here).** *At lag `s = d = k+1`, `Delta_{d,C,C} = 1/h`, `Delta_{d,A,C} = Delta_{d,C,A} = -1/h`, `Delta_{d,A,A} = 1/h`.*

*Proof.* Count lag-`d` pairs by the offset `o` of the first endpoint (exactly one `P` block, last; `J = 0` for `g` with `n = a` blocks, `J = 1` for `S` with `n = a+1`). The site-site case is `o = q1` (`o + d` offset `= q2`); `o = q2` gives `(v(q2), A)`; `o = 0` gives `(A, v(q1))` of the destination block; the remaining `M-3` offsets give `(A, A)` (note `q1 = d`, so `o = 0` is distinct from the sites). For `g` (`J = 0`, destination = own block): counts are `(A,A): a(M-2)`, `(A,C): a` (`o=0` once, `o=q1` for the `a-1` `Q` blocks), `(C,A): a`, `(C,C): 0`. For `S` (`J = 1`): the `P` block's `o = q1` pair is `(C, C)` (destination is block `0`, a `Q` block), the last `Q` block's is `(A, A)` (destination `P`), the other `a-1` `Q` blocks give `(A, C)`; with `o = q2` and `o = 0` contributions, counts are `(A,A): (a+1)M - 2a - 1`, `(A,C): a`, `(C,A): a`, `(C,C): 1`. Dividing by `h` resp. `L` and subtracting gives the stated gaps; e.g. `Delta_{d,C,C} = 1/h - 0`. `[]`

## 7. Bounded classes fooled; boundary

### 7.1 Exact law equality (`H_k`)

**Proposition 7.1 (proved here).** *Let `a >= 2`. For `1 <= s <= k`, the law of the noisy ordered pair `(Y_0, Y_{L-s})` in one read is identical under truth `S_{k,a}` and under truth `g_{k,a}`. For `1 <= m <= k`, the law of the noisy `m`-mer `(Y_0, ..., Y_{m-1})` is identical. Consequently any (randomised) decision based only on these per-read observations (and the candidate `g`) has exactly the same acceptance probability under `S` and under `g`.*

*Proof.* Positions `0` and `L-s` are distinct (`s <= k < L`), and `m`-mer positions are distinct, so noise is independent across the positions given the clean letters. It suffices to equate the clean laws. For the lag pair, under `g` the clean pair `(g_R, g_{R-s})` (`R` uniform on `Z_L`) has law `P((x,y)) = R_g(s; y, x)` (substitute `R' = R - s`); under `S` the clean pair `(S_R, S_{R-(g0+s)})` (`R` uniform on `Z_h`, since `L - s == -(g0+s) (mod h)`) has law `R_S(g0+s; y, x)`. Lemma 3.2 gives equality for every `(y, x)`. For the fixed-placement `m`-mer, the clean law under a truth is its cyclic `m`-mer frequency distribution, equal by Lemma 3.1. The noisy laws are the same mixtures of the same per-position channel `K`. `[]`

In particular studentized or variance-based tests *of these pair/fixed-placement observations alone* cannot separate the pair: their rejection probability is literally the same number under both truths.

### 7.2 The explicit bounded linear mean guard `G_k` (one first-moment threshold test)

For a read `Y` and `1 <= m <= k`, `w in Sigma^m`, let `T_w^{(m)}(Y) = (1/(L-m+1)) sum_{x=0}^{L-m} prod_{j=0}^{m-1} M(w_j, Y_{x+j})`. Its expectation under any truth is the cyclic frequency of `w` in the truth (each placement start is uniform, and `sum_y K(y, alpha) M(w, y) = 1[w = alpha]`). For `1 <= s <= k` let `xi_{s,a,b}(Y) = M(a, Y_0) M(b, Y_{L-s})`; its expectation under `S_{k,a}` is `R_S(M+s; b, a) = R_g(s; b, a)` by Section 7.1, i.e. the candidate value computed from `g`.

**Definition 7.2 (`G_k`).** Fix `k >= 1`, `u >= 3`, `v = u + 2k + 4`, `B*_k = (59/56)^(k+2)`. `G_k` rejects `g` iff some component `X` among `{T_w^{(m)} : m <= k, w in supp_m(g)} union {xi_{s,a,b} : s <= k, all a,b}` satisfies `|Xbar - mu_g(X)| > tau_k(n) := 2 B*_k sqrt(v/n)`. It uses neither `h` nor `B`; its components are exactly the whole-read averaged linear statistics of order `<= k` and the lag statistics of lag `<= k` (the `Psi_9`/`Psi_2`-lag component shapes, with `k` in place of `9`/`8` and the displayed explicit threshold in place of guard-specific constants). `G_k` is this one explicit first-moment threshold test; it is not an exhaustive formalisation of all bounded-order guards (Section 7.3).

Every component satisfies `|X| <= B*_k` (each placement product has absolute value `<= (59/56)^m <= B*_k` for `m <= k`, lag products `<= (59/56)^2 <= B*_k` since `k >= 1`; verifier [A]) and `mu_g(X) in [0, 1]`, so `|X - mu| <= 2B*_k` and `Var(X) <= (B*_k)^2`. The number of components is at most `sum_{m<=k} 4^m + 16k <= 4^(k+1) + 16k =: N_k <= 2^(2k+3)` (the last inequality is `16k <= 4^(k+1)`, by induction from equality at `k = 1`; verifier [E]).

**Theorem 7.2 (proved here modulo (I2); constants in verifier [E]).** *For every `a >= 2`, `u >= 3`, and `n >= 4v`: `Pr_{S_{k,a}}[G_k accepts g_{k,a}] >= 1 - 2^-u`, and likewise under truth `g_{k,a}`.*

*Proof.* Under either truth every component mean equals `mu_g(X)` (Section 7.1 and the expectation identities above; under `g` by definition). Note `tau_k(n) <= B*_k` iff `n >= 4v` (since the threshold coefficient is `2B*_k`). By (I2) with `sigma^2 <= (B*_k)^2` and centred bound `2B*_k`, the denominator is at most `2(B*_k)^2 + (4/3) B*_k tau_k <= (10/3)(B*_k)^2`, so the Bernstein exponent is at least `3 n tau_k^2 / (10 (B*_k)^2) = (6/5) v >= v`. Per-component failure is at most `2 e^{-v} <= 2^{1-v}` (using `e > 2`, Section 1.3), and `2^{1-v} = 2^{-(u+2k+3)} <= 2^-u / N_k`. Union over at most `N_k` components gives failure `<= 2^-u`. `[]`

**Corollary.** *`G_k` is not a weak `(GUARD)` for `L < h < 2L` (for any fixed `k`, and any proposed scale constant `C_0 >= 0`).* Indeed weak soundness at `delta = 2^-u` requires acceptance probability `<= 2^-u` for **all** `n >= C_0 N*(B,L,2^-u)` (take `B = h`); at `n1 = max(ceil(C_0 N*), 4v)` (an integer in the soundness range for any proposed `C_0 >= 0`) Theorem 7.2 gives acceptance `>= 1 - 2^-u`, contradicting that universal clause (rejection `<= 2^-u < 1 - 2^-u` for `u >= 3`). `[]` (Runtime is not needed for this implication: failure of soundness alone, at arbitrarily large `n` in the soundness range, already excludes `G_k` from `(GUARD)`.)

### 7.3 Scale at `a_k`, and the exact boundary of the result

At `a = a_k`, (I1) gives `N*(h,L,2^-u) >= h^4 u/(52500 L) >= (70000(2k+7)/52500) u = (4/3)(2k+7) u >= 4(u+2k+4) = 4v` (the last step uses `u >= 3`, so `(8k+16)/u <= (8k+16)/3`). Hence Theorem 7.2 already applies at every `n >= N*(h,L,2^-u)`, with no extra max taken. This is the only use of (I1).

**Boundary (not ruled out).** The following are *outside* `H_k` and `G_k` and are **open** here: (i) whole-read statistics whose per-read law depends on the joint law of placements inside one read — e.g. the letter-count aggregate of `Psi_2` (its population gap here is `lambda^2 W_block = lambda^2 4d/h > 0`, below the guard4 letter-route threshold `1/(250 sqrt L)` by Theorem C, but its acceptance at the true scale `n ≳ C_0 N*` is not analysed here, exactly as in estar Section 7 for its template); (ii) studentized whole-read linear statistics: acceptance when the mean agrees would follow from an empirical-Bernstein lemma of guard5 type, which is unaudited and is not re-proved or used here (**conditional** remark only); a guard that instead compares the *empirical variance itself* against the candidate variance is a different, second-moment statistic and is not covered; (iii) likelihood / spectrum statistics of order growing with `L`. Proposition 7.1 does cover studentization of lag-pair and fixed-placement observations, since those laws are identical.

## 8. What a working guard (a) would need

From Theorems A–D, any guard that is a weak `(GUARD)` for all `L < h < 2L` (uniformly in `B >= L`, `0 < delta <= 1/8`, exactly `eps = 1/20`, `O(nL)`, knowing neither `h` nor `B`) must, at minimum:

1. **Leave `H_k ∪ {G_k}` for each fixed `k`.** For each fixed `k`, its decision cannot be based only on comparing order-`<=k` sample means (and the named lag-pair / fixed-placement observations) against candidate means: the `E*_k` pair at `a_k` defeats every such guard in `H_k` and the explicit first-moment test `G_k` (Section 7). A working guard must therefore, for each fixed `k`, leave `H_k ∪ {G_k}` — by growing order/lag, whole-read joint or second-moment information, likelihood/spectrum statistics, or another route outside those classes; a bounded-order second-moment statistic is not ruled out. (In this template the first separating lag is `d = k+1`, and the letter gap is nonzero but below the guard4 threshold.)
2. **Have a detectable gap at the `N*` scale for every pair (mean-threshold route).** Relative to the classes of Section 7, a nonzero population gap is not enough for a mean-threshold guard: it must exceed the fluctuation scale of its own statistic at `n = O(N*)`, uniformly over pairs. For frequency/lag gaps the integrality bound is only `>= 1/(Lh)` when nonzero, which is below the naive fluctuation scale for large `L`; the missing ingredient is an `MI`-type inequality (guard3, imported) linking the gap, the *true* per-read variance under `S`, and `n` — or a pair-specific lower bound on `N*` replacing it. Proving such an inequality for all pairs, including pairs in `E*_k` for arbitrarily large `k`, is the open core of the mean-threshold route to `(GUARD)`; second-moment / non-mean routes outside `H_k ∪ {G_k}` would need their own detectable-gap argument and are not ruled out here.
3. **Compute the unbounded statistic in `O(nL)`.** All-lag pair counts cost `O(n L^2)` naively and order-`m` tensor statistics cost `4^m` per read; a single rolling statistic or sketch must be given with a worst-case `O(nL)` word-RAM analysis (including preprocessing and candidate-dependent quantities, which may depend on `L` but not on `h` or `B`) *and* a proof that the sketch preserves a detectable gap for every pair. No such sketch is proved here.
4. **Handle the letter component at the true scale.** Since `E*_k` is inhabited for every `k` with letter gap `< 1/(250 sqrt L)`, the guard4 letter-route sufficient condition cannot be the universal last step; either a sharper letter analysis at `n ≳ C_0 N*` for the remaining class, or another component covering `E*_k`, is needed. Whether the present pair is rejected by Psi_2's letter component at the true scale is **open** (Section 7.3).

These are necessary conditions relative to the classes of Section 7, not a general lower bound: no claim is made that (a) is impossible.

## 9. Failed approaches (recorded)

- **Guard3 run family (orders only).** Proposition 5.1/5.2 of guard3 (**imported**) gives pairs agreeing at all orders `<= k` (runs of length `>= k+1`). Its lag gaps do not vanish: verifier [F] recomputes `Delta_1(A,A) = -2/33` at `k = 3` and `-2/63` at `k = 8` for that family (finite remark). So an orders-only barrier does not settle the simultaneous order+lag question; the sparse paired-site mechanism (identical neighbourhoods, single covered site per window/pair) is what makes lags cancel too.
- **Guard4 defect flips / estar complex template.** Guard4 Section 5.4 (**imported**): on an alternating background with flip spacings near `b` and even average spacing `b`, `Delta_1 != 0` unless periodic — inapplicable to a single-`P`-block template. Estar's length-490 template realises the `k = 9/8` case with a complex `Q` and a finite marker check; generalising it by random templates with identical radius-`R` neighbourhoods would need a marker/`C_506` argument for each `R`. The sparse template replaces the marker by the `C`-spacing decoder of Section 4 (all neighbourhoods are `A`), which is what makes the all-`k` proof uniform.
- **The case `a = 2` in the decoder.** The neighbour lemma needs `(a-1)M > M`; at `a = 2` both `prev, succ` can lie in the complementary arc, and the stated decoder fails at exactly one start `r = prev+1` for `k = 1..6` (e.g. `k = 1`, `r = 17` decodes to `31`; Section 4 Remark, verifier [F]), while distinctness still holds in those samples. Restricting to `a >= 3` loses nothing, since `a_k >= 3` anyway. (Finite distinctness at `a = 2` was observed in exploration for sample parameters but is not claimed or used.)
- **Lag-`k+1` / order-`k+1` extensions as a fix.** For this template lag `k+1` separates (Lemma 6.1), so extending a guard by one lag helps on this pair — but the template for bound `k+1` moves the separation out by one. This is the hierarchy phenomenon itself, not a closure.
- **Growing-order threshold heuristics** (guard3 Section 6.2, **imported heuristic**, not used): at `n ~ N*` the fluctuation scale of an order-`k` linear statistic grows like `(3307/3136)^{k/2} sqrt(f_w/(nL))` while the first differing gap is `lambda^k/(Lh)`, so thresholds exceed gaps once `k >> log L`. No proof of (a) along these lines is attempted here; the variance (`MI`) obstruction in item 2 of Section 8 is the precise blocker.

## 10. Finite verifier

`python3 docs/research/verify_506_full_read_bl_hierarchy.py` (standard library and `fractions` only; exact arithmetic). It checks: [A] channel/lag constants, product bound, `ln2 < 1`, `E*` boundary; [B] template parameters for `k = 1..64` and per-block order-`m` equality / lag site-variation vanishing for sample `k`; [C] instances `(k,a) = (1,3),(2,3),(3,3),(8,3),(8,4),(20,3)`: order-`<=k` equality, lag-`<=k` `Delta = 0`, lag-`(k+1)` gap `1/h`, read-pair law equality, `W_block = 4d/h` by brute force, distinct `(L-1)`-mers, primitivity, `C`-gap multisets; [D] `a_k` letter inequality and `h^4/L` condition for sample `k`; [E] `G_k` constants (`6/5` exponent coefficient, `N_k <= 2^(2k+3)` for `k = 1..64`); [F] the Section 4 decoder on every start for sample instances, the `a = 2` diagnostic (exactly one failing start `r = prev+1` for `k = 1..6`, distinctness still holding in those samples), and the guard3 run-family lag-1 finite remark.

Recorded output 2026-12-12:

```
[ok] [A] e=1/20 channel KM=I, lambda^2=196/225, lag values, product bound, ln2<1, E* boundary (exact)
[ok] [B] parameters k=1..64: M=4k+8, q1=k+1, q2=2k+2, d=k+1, spacing/margins, radius-k neighbourhoods identical (exact)
[ok] [B] sample k=1,2,3,8,20: per-block order-m (m<=k) equality for Q/P, lag site-variations vanish (s<=k) (exact)
    NUMERIC-INT k=1 a=3: M=12 L=36 h=48 W_block=1/6 (exact)
    NUMERIC-INT k=2 a=3: M=16 L=48 h=64 W_block=3/16 (exact)
    NUMERIC-INT k=3 a=3: M=20 L=60 h=80 W_block=1/5 (exact)
    NUMERIC-INT k=8 a=3: M=40 L=120 h=160 W_block=9/40 (exact)
    NUMERIC-INT k=8 a=4: M=40 L=160 h=200 W_block=9/50 (exact)
    NUMERIC-INT k=20 a=3: M=88 L=264 h=352 W_block=21/88 (exact)
[ok] [C] instances (k,a): orders<=k equal, lags<=k Delta=0, lag(k+1) gap=1/h, W_block=4d/h, distinct (L-1)-mers, primitive, read-pair laws equal (exact)
    NUMERIC-INT k=1: a_k=630000 L=7560000 h=7560012 letter-ratio^2=4302592000000/10716334020027 (exact Fraction<1)
    NUMERIC-INT k=2: a_k=770000 L=12320000 h=12320016 letter-ratio^2=2958032000000/5336113860009 (exact Fraction<1)
    NUMERIC-INT k=3: a_k=910000 L=18200000 h=18200020 letter-ratio^2=44746956800000/67076247420081 (exact Fraction<1)
    NUMERIC-INT k=8: a_k=1610000 L=64400000 h=64400040 letter-ratio^2=2473990400000/2592103220001 (exact Fraction<1)
    NUMERIC-INT k=20: a_k=3802796 L=334646048 h=334646136 letter-ratio^2=1431664469132800/1431665237297691 (exact Fraction<1)
    NUMERIC-INT k=50: a_k=9489081 L=1973728848 h=1973729056 letter-ratio^2=877915856801200/877916102726559 (exact Fraction<1)
[ok] [D] a_k(k) explicit: letter gap < 1/(250 sqrt L) and h^4/L >= 70000(2k+7), sample k=1,2,3,8,20,50 (exact)
[ok] [E] G_k constants: exponent coefficient 6/5, N_k<=2^(2k+3) for k=1..64, tau<=B* iff n>=4v (exact)
[ok] [F] (L-1)-mer decoder (Sec.4 branches) recovers every start r on sample instances (exact)
    NUMERIC-INT a=2 diagnostic k=1: r=17 (prev+1) decodes to 31 != 17 (exact, finite remark)
[ok] [F] a=2 diagnostic: stated decoder fails exactly at r=prev+1 for k=1..6 (distinctness still holds in those samples); a>=3 essential for this decoder (exact)
    NUMERIC-INT guard3-run family k=3: lag1 (A,A) gap = -2/33 (exact, finite remark)
    NUMERIC-INT guard3-run family k=8: lag1 (A,A) gap = -2/63 (exact, finite remark)
[ok] [F] guard3 run family fails lag 1 at k=3,8 (finite remark; orders-only barrier does not give lags)
OK: all hierarchy checks passed
```

The computations are evidence for the finite instances and the finite template checks; the all-`k`, all-`a` statements are Lemmas 3.1–3.2 and 4.2, Lemma 5.1, and the exact `a_k` inequalities of Section 5 (the verifier does not materialise the length-`7560000` word at `k = 1, a = a_1`).

## 11. Limitations

- Modulo imports (I1)–(I3) at their stated scopes. In particular `C_506` membership uses the imported distinct-`(L-1)`-mers criterion (I3); distinctness itself is proved for all `a >= 3` in Section 4.2. Theorem B is not claimed at `a = 2`.
- The `E*_k` inhabitation at `a_k` is parametric (e.g. `L = 7560000` already at `k = 1`); finite instances are brute-forced only at small `a`.
- Theorem 7.2 fools exactly the classes `H_k`/`G_k` defined in Section 7. Whole-read second-moment comparison guards, studentized whole-read statistics (whose acceptance on mean-agreeing pairs is **conditional** on an empirical-Bernstein lemma not proved here), the letter component at the true scale, and likelihood guards are outside the proved scope and remain **open**. No statement is made that `Psi_2` (guard4) accepts `(S_{k,a_k}, g_{k,a_k})` at the true scale.
- No general lower bound for `O(nL)` guards is claimed. `(GUARD)` for `L < h < 2L` remains **OPEN**; `MI`-everywhere and strong-form uniformity remain open exactly as in guard3/guard4.

## Ledger

- **Question.** Packet `hierarchy`: does the fixed-order length-guard hierarchy ever close (exactly `eps = 1/20`, property `(GUARD)` for `L < h < 2L`)? For every fixed `k`, is there a template pair (primitive, in `C_506`, `L < h < 2L`) agreeing on all orders `<= k` and all lags `<= k` — so no bounded-order guard can be a `(GUARD)` — or does some bounded `k` suffice? Preference order: (a) a provably working `O(nL)` guard using neither `h` nor `B` with explicit constants; (b) decide the hierarchy exactly and say precisely what (a) would need; (c) strongest exact partial statement.
- **Result.** **Option (b) proved (modulo (I1)–(I3)).** For every fixed `k >= 1` the sparse paired-site pair `S_{k,a} = Q^a P`, `g_{k,a} = Q^(a-1) P` (`M = 4k+8`, sites at `k+1, 2k+2`, single `C` per block) agrees on all orders `<= k` and all lags `<= k` for every `a >= 2` (Lemmas 3.1–3.2), is primitive with `S in C_506(L)` for `a >= 3` via a `C`-spacing decoder for `(L-1)`-mers (Section 4), has `W_block = 4(k+1)/h`, and at the explicit `a_k` has letter gap `< 1/(250 sqrt L)`, i.e. lies in `E*_k` (Theorem C). The first separating lag is `k+1` with gap `1/h` (Lemma 6.1). Formally, lag-pair/fixed-placement laws at bound `k` are identical under `S` and `g` (Proposition 7.1) and `G_k` (one explicit first-moment threshold test, not all bounded-order guards) accepts the wrong candidate with probability `>= 1 - 2^-u` at `n >= 4(u+2k+4)`, already at `n >= N*` for `a_k` (Theorem 7.2), so neither `G_k` nor `H_k`, exactly as defined in Section 7, is a weak `(GUARD)`. `(GUARD)` remains **OPEN**; whole-read second-moment/likelihood guards and the letter component at the true scale are outside this result (Section 7.3). Section 8 lists precisely what (a) would need. No tag upgraded.
- **Epistemic class.** New proved parametric inhabitation theorem (all fixed `k`; finite template/instance inputs exact-checked) for the simultaneous order+lag exceptional classes, plus a proved acceptance theorem for the explicitly defined bounded classes `G_k`/`H_k`. Conditional only on named audited imports (I1)–(I3). The orders-only barrier is imported from guard3 Proposition 5.2; the simultaneous lag statement, the `E*_k` inhabitation with small letter gap, the exact law equality, and the explicit-constant `G_k` acceptance are new here. Not an audit, no Lean, no milestone claim.
- **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; Definition P/V via guard4 Section 1.1; `X5(2)` lower bound (I1); standard Bernstein (I2); distinct-`(L-1)`-mers criterion (I3). Audited-note facts used are listed in Section 1.3 and re-checked in verifier [A]/[E]; estar and guard5 are unaudited context only, with no load-bearing use.
- **Evidence.** Proofs in Sections 2–8; `verify_506_full_read_bl_hierarchy.py` recorded in Section 10 (`[A]` channel/lag constants and boundary; `[B]` parameters `k = 1..64`, per-block equalities; `[C]` brute force at `(1,3),(2,3),(3,3),(8,3),(8,4),(20,3)` incl. orders, lags, lag-`(k+1)` gap, `W_block`, distinct `(L-1)`-mers, read-pair laws; `[D]` `a_k` arithmetic; `[E]` `G_k` constants and component bound; `[F]` decoder recovery on every start and the guard3-run lag-1 finite remark).
- **Failed approaches.** Guard3 run family: orders cancel, lag 1 does not (finite `-2/33, -2/63`). Guard4 defect flips: `Delta_1 != 0` on that geometry (imported). Estar complex-template generalisation by random marker templates: replaced by the sparse all-`A` neighbourhood template plus spacing decoder. Decoder at `a = 2`: neighbour lemma fails, restricted to `a >= 3`. Extending lag/order by one: separates this template (lag `k+1`, gap `1/h`) but the hierarchy moves out one step. A working `O(nL)` all-lag/sketch guard (option (a)) was not obtained: the blockers are the `MI`-type variance/gap inequality at the `N*` scale and an `O(nL)` computation preserving a detectable gap (Section 8), both open.
- **Recommended next packet.** (i) Independent audit of this note (priority: Lemma 3.2 destination-permutation attribution, Section 4.2 neighbour/decoder cases, Lemma 6.1 offset table, Theorem 7.2 union/exponent bookkeeping). (ii) Decide the first whole-read level beyond `G_k`/`H_k`: do whole-read second-moment comparison statistics (empirical variance of order-`k` linear statistics vs candidate variance) separate the `E*_k` family at `n = O(N*)`, uniformly in `k`? A positive uniform answer is a candidate ingredient for (a); a family in the analogue exceptional class for that statistic extends the hierarchy by one more level. (iii) The `Psi_2` letter component on `(S_{k,a_k}, g_{k,a_k})` at the true scale (gap `lambda^2 4(k+1)/h` vs fluctuation at `n ≳ C_0 N*`) — open here. (iv) `MI`-everywhere / `MI*` mean-part variance bounds and strong-form uniformity, as before.
- **Branch and commit.** Branch `research/506-s49-hierarchy-20261212`, based on `origin/research/506-s49-estar-20261212` at `35488e54` (itself based on `origin/optimal-noisy` at `9d582c0e`); verifier commit `990f8526`, note commit recorded in the push (see git log on the branch). Not merged; no GitHub post.

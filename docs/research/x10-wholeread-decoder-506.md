# Whole-read obstructions at `h = L`: reversal symmetry of the read law and an `L/2`-deep mirror family (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note, new results proved here; not independently audited.**
Session 50, 2026-12-13, branch `research/506-s50-x10whole-20261213`, based on
`origin/optimal-noisy` at `b566b9dc` with `origin/research/506-s50-x10sup-20261213`
and `origin/research/506-s50-x10np1-20261212` merged first (two signed merge
commits; see the branch history). This is **Goal C** of the packet, in a
restricted but broad statistic-class form: exact certified obstructions for
whole-read decoders on an infinite explicit family. **Goal A is not achieved**
(no new `O(nL)` decoder with a slice certificate is proved here) and **Goal B is
not achieved** (no subfamily is closed exactly). No general word-RAM lower bound
is claimed or proved. Exactly `eps = 1/20` symmetric substitution; no other
noise rate is considered. No Lean, no manuscript change, no milestone
completion.

Companion finite verifier:
[`verify_506_x10_wholeread_decoder.py`](verify_506_x10_wholeread_decoder.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision). Recorded output
is in Section 8.

Labels: **proved here** (argument in this note), **imported audited** (proved in
a named note with an independent audit PASS, at that scope), **verified finite**
(exact bounded computation; evidence for the listed instances only),
**context** (named, not used in a proof), **open**, **conjecture** (labelled).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^{-1}` (`M(a,a) = 59/56`, `M(a,b) = -1/56`), `lambda = 14/15`,
`L >= 2`, `u >= 3` an integer, `C_506 = C_506(L)` and `H_10 = {S in C_506 :
|S| = L}` as in [composition3-promise-506.md](composition3-promise-506.md)
Section 1, and `N*` as in Section 1.2 there. `q_S` is the noisy length-`L` read
law of the circular truth `S`, and `rev` is the reversal of a word
(`rev(w)_i = w_{|w|-1-i}`); `[S]` is the rotation class.

The packet's state at `origin/optimal-noisy` leaves `X10'` (the `h = L` decoder
half) open on the three pieces of the audited decomposition (Section 1). Two
prior notes prove obstructions of this shape for restricted statistic classes on
the middle piece: [x10-superlin-506.md](x10-superlin-506.md) (Theorem O:
lag-statistic estimators, `L = 402`, **context, unaudited**) and
[x10-np1-506.md](x10-np1-506.md) (spectrum-based decoders, `L = 2000`,
audited with repairs). This note proves:

- **Theorem A (reversal symmetry of the read law; proved here, general `h`,
  `L`).** For every circular word `S`: `q_{rev S}(y) = q_S(rev y)` for every
  read `y`. Consequently (Corollary A1) every branch whose output depends only
  on a statistic `F` with `F(rev Y_1, ..., rev Y_n) = F(Y_1, ..., Y_n)` has the
  **same output distribution** under the truth `S` and under `rev S`; if
  `[S] != [rev S]` and both are in the branch's home class, the branch has worst
  case error `>= 1/2` and is **not** `(P-complete)` at any sample size (Lemma
  A2). This covers, e.g., all unordered lag profiles at every lag, all letter
  statistics, the unoriented read multiset, and every product statistic built
  from the palindromic part of any window profile.

- **Lemma A3 (symmetric offset sets; proved here).** A fixed-offset `j`-point
  statistic whose offset set `D` satisfies `D = -D (mod L)` is
  reversal-invariant, hence cannot separate a chiral pair. Arithmetic
  progressions `{0, t, 2t}` are of this type, which is why the naive triple
  route fails.

- **Theorem B (an `L/2`-deep mirror family; proved here for every `m >= 67`).**
  Let `S_m = C A^m C A^{3m} C A^{2m}` and `T_m = C A^{2m} C A^m C A^{3m}`
  (cyclic, `L = 6m`; `T_m` is a rotation of `rev S_m`). Then:
  1. `S_m, T_m in H_10(L)`, both primitive, `[S_m] != [T_m]`;
  2. both lie in `H_10 \ (VC u NP1-home)` (all of `H_V`, `H_ACAG^bal`,
     `A_dag`, `H_R1`, `NP1-home` are excluded), hence in one of the two open
     pieces `(RES \ H_R1) u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1))`;
  3. **mirror depth `L/2`:** the cyclic `k`-window multisets of `S_m` and
     `T_m` agree for **every** `1 <= k <= 3m = L/2`, and differ at
     `k = 3m+1 = L/2+1`.
  Consequently (Corollary B3) every branch deciding from the exact `k`-mer
  spectrum for `k <= L/2`, and (Theorem A) every reversal-invariant branch, is
  blind on the pair; no such branch is `(P-complete)` on `H_10` (or on any home
  class containing the pair).

- **Sharpness (Theorem C, proved/verified finite).** At `k = 3m+1` the pair is
  separated, and an explicit `O(nL)` long-range oriented statistic separates it
  (the fixed-offset `(C,C,C)` count at the asymmetric offsets `(0, m, 4m)`:
  `1` for `S_m`, `0` for `T_m`). So the family is **not** an obstruction to all
  `O(nL)` methods: the obstruction is the exact-spectrum class up to `L/2` (and
  the reversal-invariant class).

- **Budget remark (exact arithmetic).** The complete `k`-mer spectrum has `4^k`
  entries, so materialising it costs `Omega(4^k)`; at the yardstick scale
  `n <= 14000 L(u + ln L)` the budget is `nL <= 14000 L^2(u+ln L)`, so this is
  affordable only for `k <= log_4(nL) = O(log L)`, far below the mirror depth
  `L/2`.
  A decoder may of course use less than the complete spectrum; that is exactly
  the remaining open question (Section 6).

No general lower bound against arbitrary `O(nL)` algorithms is claimed: the
obstructions are for precisely stated statistic classes.

## 1. Scope, sources and imports

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre truths
of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P (`(P-complete)`, `(P-sound)`), Definition V, `C_506`, `H_10`, `N*` | [composition3-promise-506.md](composition3-promise-506.md) Sections 1, 3.2 + [audit](composition3-audit-506.md) | imported audited |
| (I-YARD) | `N*` monotone in `B`; `N*(L,L,2^-u) >= 10^-8 L(u+ln L)` | composition3 `X5`(1)(3) | imported audited |
| (I-DEF) | `A_dag`, `W`, `H_V`, `H_ACAG^bal`, `SUPERLIN`, `RES`, `COVER_anchor` | [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Section 2, 5.2 + [reaudit](full-read-bl-anchor-reaudit-506.md) PASS | imported audited |
| (I-PIECE) | `H_10 \ VC = (RES \ H_R1) u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)) u (NP1-home \ VC)` | [x10-decoder-506.md](x10-decoder-506.md) Section 6.2 + [audit](x10-decoder-audit-506.md) PASS with repairs R-1..R-4 at `2f7a4fd8` | imported audited |
| (I-R1) | `R1mult` (multiplicity reading of `R1`), `H_R1`, `G9(D)` | x10-decoder Section 2; dispatch audit Section 2 (multiplicity reading) | imported audited |
| (I-NP) | `NP1-home` (near-periodic total-1 home class, `L >= 2000`) | [near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) + [audit](near-periodic-open-pieces-audit-506.md); x10-np1 Section 2 restatement | imported audited |
| (I-FE) | exact cyclic `k_s`-mer counts (`k_s = min(9,L)`) at `n >= 14000L(v+lnL)`, `O(nL)` | [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) Thm A1 + [audit](linear-time-full-read-decoder-audit-506.md) | imported audited (used only in the discussion, Section 6) |
| (I-HOM) | the pair `S = C A^67 C A^201 C A^134`, `T = C A^134 C A^67 C A^201` at `L = 402` | [x10-superlin-506.md](x10-superlin-506.md) (Theorem O) | **context**: the note is unaudited; every fact used here is re-derived in Section 4 for all `m >= 67` |
| (I-C3) | the reading `C3neq` = count-3 non-equilateral | x10-superlin Section 2 | **context, interpretation**: `SUPERLIN`'s component definitions are not spelled out in the audited sources; Section 4 states membership in the pieces independently of this reading |

Nothing unaudited is used as a premise of a proof below. The definitions of
`SUPERLIN`'s components are quoted from their sources with their status; the
piece membership of Theorem B1 is proved without needing them (Corollary B2
records the conditional refinement).

## 2. Model and notation

**Circular words.** A word of length `h` is read cyclically (`S_i` for `i mod h`);
`[S]` is its rotation class; `S` is primitive if no nontrivial rotation fixes it.
`rev(S)_i = S_{h-1-i}`.

**Read law.** For a truth `S` of length `h` and read length `L`:

```
q_S(y) = (1/h) sum_{s=0}^{h-1} prod_{j=0}^{L-1} K(S_{s+j mod h}, y_j),   |y| = L.
```

`n` reads are iid with law `q_S` (`Y ~ q_S^{tensor n}`), and the estimator sees
`(L, n, u, Y_1..Y_n)` only: never `h`, never `B`.

**Lemma 2.1 (h = L: the promise class is the primitive words; proved here).**
*For `h = L`, a circular word `S` lies in `C_506(L)` iff it is primitive. Hence
`H_10(L)` is the set of primitive length-`L` words.*

*Proof.* If `S` is primitive the `L` windows are the `L` distinct rotations;
any word `X` of length `L` with the same window multiset has its window at
position `0` equal to some rotation `r` of `S`, and consecutive windows of `X`
overlap consistently, so `X = r`: the fibre is a singleton up to rotation.
Conversely, primitivity is part of the definition of `C_506` (the promise
class), so no non-primitive word is in it; note that the fibre condition alone
does not exclude non-primitive words (`a^L` has the singleton fibre `{a^L}`),
which is why the promise's primitivity is what Lemma 2.1 identifies at
`h = L`. `[]`

**Lemma 2.2 (at h = L the read law separates every rotation class; proved
here, census in verifier [B]).** *For `|S| = |T| = L`: `q_S = q_T` iff
`[S] = [T]`.*

*Proof.* `q_S = K^{tensor L} mu_S` where `mu_S = (1/L) sum_s delta_{rot_s S}` is
the clean window law. `K^{tensor L}` is invertible (`K M = I`, verifier [A]), so
`q_S = q_T` iff `mu_S = mu_T`, i.e. the rotation multisets agree, i.e.
`[S] = [T]`. `[]`

Lemma 2.2 shows the orientation is *information-theoretically* available at
`h = L`; the obstructions below are about which `O(nL)`-computable statistics
retain it.

## 3. Theorem A: reversal symmetry of the read law

**Lemma 3.0 (rotation invariance in the truth; proved here).** *For every
circular `S` and every rotation `rot_r S`: `q_{rot_r S} = q_S`.*

*Proof.* `q_{rot_r S}(y) = (1/h) sum_s prod_j K(S_{s+j+r}, y_j)`, and `s -> s+r`
is a bijection of `Z_h`. `[]`

**Theorem A (reversal symmetry; proved here).** *For every circular word `S` of
length `h` and every `L >= 2`:*

```
q_{rev S}(y) = q_S(rev y)       for every read y of length L.
```

*Proof.* By Lemma 3.0 it suffices to prove it for `T` with `T_i = S_{-i mod h}`
(`T` is a rotation of `rev S`). Then

```
q_T(y) = (1/h) sum_s prod_{j=0}^{L-1} K(S_{-(s+j) mod h}, y_j).
```

Substitute `s' = -(s + L - 1) mod h`: as `s` runs over `Z_h` so does `s'`, and
`-(s+j) = s' + (L-1-j) mod h`. Hence, with `j' = L-1-j`,

```
q_T(y) = (1/h) sum_{s'} prod_{j'} K(S_{s'+j'}, y_{L-1-j'}) = q_S(rev y).  []
```

**Corollary A1 (reversal-invariant statistics are exactly indistributed;
proved here).** *Let `F` be a statistic of the reads (possibly using the
branch's coins `R`) with `F(rev Y_1, ..., rev Y_n, R) = F(Y_1, ..., Y_n, R)` for
every read tuple and every coin string `R`. Then `F` has the same distribution
under `q_S^{tensor n}` and under `q_{rev S}^{tensor n}`.*

*Proof.* `Y ~ q_S^{tensor n}` iff `rev Y ~ q_{rev S}^{tensor n}` by Theorem A
(applied coordinatewise, the reversal being an involution on reads), and `F`
is invariant. `[]`

**Lemma A2 (no `(P-complete)` from an indistributed output; proved here).**
*Let a branch have home class `H_q` containing `S` and `T` with `[S] != [T]`,
and suppose its output `G` has the same distribution under the two truths.
Then the branch is not `(P-complete)` for any `N_q` and any `c_q`.*

*Proof.* The events `[G] = [S]` and `[G] = [T]` are disjoint, and
`Pr[[G] = [S]] = Pr[[G] = [T]]` because the laws agree; so
`2 Pr[[G] = [S]] <= 1`, i.e. `Pr[[G] = [S]] <= 1/2 < 1 - 2^-u` for `u >= 3`.
`(P-complete)` (Definition P, imported) requires `Pr[[G] = [S]] >= 1 - 2^-u`
for every `n >= N_q`. `[]`

Corollary A1 supplies the hypothesis for reversal-invariant statistics, and
Corollary B3 for exact-spectrum statistics up to `L/2`.

**Lemma A3 (symmetric offset sets; proved here).** *Fix offsets
`D = (d_1, ..., d_j)` and letters `(a_1, ..., a_j)`, and consider the statistic
`cnt_{D,a}(y) = #{x : y_{x+d_i} = a_i for all i}` (cyclic read). Then
`cnt_{D,a}(rev y) = cnt_{-D,a}(y)` exactly. Consequently, if `D = -D` as an
ordered tuple (a permutation `sigma` with `-d_i = d_{sigma(i)}`) and the letter
vector is symmetric (`a_i = a_{sigma(i)}` for all `i`, e.g. all letters equal),
then `cnt_{D,a}` is reversal-invariant.*

*Proof.* `cnt_{D,a}(rev y) = #{x : (rev y)_{x+d_i} = a_i} = #{x : y_{L-1-x-d_i} = a_i}`;
substituting `x' = L-1-x`: `= #{x' : y_{x'-d_i} = a_i} = cnt_{-D,a}(y)`. If
`-d_i = d_{sigma(i)}` and `a_{sigma(i)} = a_i`, the constraint set
`{(d_{sigma(i)}, a_i)}` equals `{(d_j, a_j)}`, so `cnt_{-D,a} = cnt_{D,a}`. `[]`

Arithmetic progressions `{0, t, 2t}` satisfy `D = -D` iff `3t = 0 (mod L)`, and
the naive symmetric triple `(a, b, a)` is then reversal-invariant: verifier [G]
checks both the invariance when `3t = 0 mod L` and its failure in general. This
is why "triple correlation at a lag" is not by itself an escape from Theorem A.

**What Theorem A covers.** Every statistic that is a function of the multiset
of reads up to reversal: unordered `j`-point profiles at every offset set
(symmetric or not, when the letters are averaged accordingly), letter counts,
`k`-mer count multisets, the likelihood of the unoriented read model, and any
branch that is invariant under flipping all reads. It does **not** cover
oriented statistics (Lemma 2.2 shows the oriented law separates the pair).

**Relation to Theorem O ([x10-superlin-506.md](x10-superlin-506.md), context,
unaudited).** Theorem O there shows the same `L = 402` pair is not separated by
any function of letter counts and ordered pair counts at all lags. That
statistic class is disjoint from the one of Theorem A in general (ordered pair
counts are transposed by reversal, not preserved); both apply to the same pair
because on that pair the ordered pair counts agree literally at all lags, which
is proved here for every `m`: for binary `{A, C}` words `pc(d)[(C,C)]` is the
number of directed `C`-pairs at lag `d`, hence a function of the C-distance
multiset (`{m, 2m, 3m, 3m, 4m, 5m}` for both words), and `pc(d)[(C,A)] =
pc(d)[(A,C)] = 3 - pc(d)[(C,C)]` (every `C` has one successor at lag `d`),
`pc(d)[(A,A)] = L - 3 - pc(d)[(A,C)]` are then determined; both words have the
same letter counts `(L-3, 3)`.

## 4. The mirror family

### 4.1 Definition

For an integer `m >= 1`, `L = 6m`, cyclically:

```
S_m = C A^m C A^{3m} C A^{2m}     (C at positions {0, m, 4m})
T_m = C A^{2m} C A^m C A^{3m}     (C at positions {2m, 3m, 5m})
```

`T_m` is a rotation of `rev S_m`: `rev S_m` has `C` at `L - c mod L` for
`c in {0, m, 4m}`, i.e. at `{0, 5m, 2m}`, and rotating by `3m` gives
`{3m, 2m, 5m} = {2m, 3m, 5m}`. The
pair at `m = 67` (`L = 402`) is the pair of Theorem O in
[x10-superlin-506.md](x10-superlin-506.md) (context, unaudited); everything
below is re-derived for every `m >= 67`.

The C-gap cycle of `S_m` is `(m, 3m, 2m)`, that of `T_m` is `(m, 2m, 3m)`; both
have the pairwise-distance multiset `{m, 2m, 3m, 3m, 4m, 5m}`.

### 4.2 Theorem B1: membership

**Theorem B1 (proved here for every `m >= 67`; instance checks in verifier
[C]).** *For every `m >= 67`, with `L = 6m`: `S_m, T_m in H_10(L)`,
`[S_m] != [T_m]`, and `S_m, T_m notin H_V u H_ACAG^bal u NP1-home u A_dag u H_R1`.
Hence both lie in `H_10 \ (VC u NP1-home)` and, by (I-PIECE), in
`(RES \ H_R1) u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1))`.*

*Proof.*

*(a) `H_10`.* `S_m, T_m` are primitive: their C-gaps are three distinct values,
so a rotation fixing the word would permute the C's preserving all gaps, hence
fix each C, hence be the identity (the C positions are distinct). By Lemma 2.1,
primitive length-`L` words lie in `C_506(L)`, so in `H_10(L)`.

*(b) `[S_m] != [T_m]`.* The cyclic gap sequence of `S_m` is `(m, 3m, 2m)`; the
cyclic shifts are `(m,3m,2m), (3m,2m,m), (2m,m,3m)`. The gap sequence of `T_m`
is `(m, 2m, 3m)`, which is not in that list.

*(c) Not in `H_R1`, hence not in `H_V`.* In `G9(D(S_m))` the vertex `A^8` has
the three non-loop out-edges `A^8C` (one before each of the three `C`s), so the
non-loop out-multiplicity is `3 > 1` and `R1mult` fails. `H_V` is defined
using `R1` in the multiplicity reading (I-R1), so `S_m notin H_V`; the same
argument for `T_m`.

*(d) Not in `H_ACAG^bal`.* Both words have `G`-count `0`, while
`H_ACAG^bal` requires a `G`-block of length `>= ceil(L/8) >= 1` (and `L >= 1600`
for the class to be nonempty).

*(e) Not in `NP1-home`.* A word in the near-periodic total-1 class has a period
`p | L`, `p <= H_max = sqrt(L/ln L)`, with `D_p(S) = #{i : S_i != S_{i+p}} <= 2`
(one defect position affects exactly the two comparisons through it). For
`L >= 402 > e^5` (verifier [C]: exact partial sum `e^5 < 402`), `ln L > 5`, so
`p^2 < L/5 = 6m/5 <= m^2`, i.e. `p < m`. For `q <= m`: `D_q = #{i : S_i != S_{i+q}}`; each of the three `C`s
contributes `[S_{c+q} != C] + [S_{c-q} != C] = 2 - #(other C's at distance q)`,
so `D_q = 6 - 2 P_q` with `P_q` the number of unordered `C`-pairs at distance
`q`; since `q <= m` the only gap equal to `q` is `q = m` (one pair), giving
`D_q >= 6 - 2 = 4` (checked exactly for all divisors `q <= m` in [C]). Hence no admissible `p` exists. (`NP1-home` is empty for
`L < 2000`, which needs no argument.)

*(f) Not in `A_dag`.* For `m >= 9` no cyclic 9-mer contains two `C`s (gaps
`>= m >= 9`). The 9-mers containing a `C` are the 9 junction types, each
occurring exactly 3 times (once per `C`), and `A^9` occurs `L - 9` times; no
9-mer is unique, so no unique 9-mer `a` with `W(a) <= 1/20` exists. (For
`L > 4^9`, `A_dag(L)` is empty by definition; for `m >= 67`, `L <= 4^9` holds
only for `m <= 43690`, and the argument above covers those.) `[]`

**Corollary B2 (piece refinement, conditional on the component reading).**
*If `S_m, T_m in SUPERLIN` (e.g. under the reading `C3neq` = count-3
non-equilateral of (I-C3)), then they lie in the middle piece
`(SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)`.* Independently of that reading,
both lie in `H_10 \ (VC u NP1-home)`, i.e. in one of the two pieces
`RES \ H_R1` or `(SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)`.

*Proof.* Theorem B1 plus `H_10 \ VC = (RES \ H_R1) u ((SUPERLIN \ COVER) \
(A_dag u H_R1)) u (NP1-home \ VC)` (I-PIECE), `NP1-home` excluded. `[]`

### 4.3 Theorem B2: mirror depth `L/2`

**Lemma B0 (proved here).** *For every word `X` and length `k`, the cyclic
`k`-window multiset `W_k` satisfies `W_k(rev X) = rev(W_k(X))` (each window
replaced by its reversal). Hence `W_k(X)` is invariant under reversal iff it is
"reflection-palindromic".*

*Proof.* Windows of `rev X` are the reversals of windows of `X`, and reversal
is a bijection on starts. `[]`

**Lemma B1 (proved here).** *Let `X` be a binary word over `{A, C}` and
`k >= 1` such that every cyclic length-`k` window of `X` contains at most two
`C`s. Then `W_k(X)` is reflection-palindromic.*

*Proof.* A window is determined by its C-offset set `A(s) = {c - s mod L :
c a C position} cap [0, k)`. By hypothesis `|A(s)| <= 2`. 

- `|A| = 0`: the empty pattern is its own reversal; its multiplicity is the
  total minus the others, hence matches.
- `|A| = 2`, `A = {a, a+d}`: for fixed `d`, the multiplicity of `{a, a+d}` is
  `P_d`, the number of C-pairs at directed distance `d`, independent of `a`
  (`a in [0, k-1-d]`). The reversal is `{k-1-a-d, k-1-a} = {a', a'+d}` with
  `a' = k-1-a-d`, an involution of `[0, k-1-d]`: multiplicities match.
- `|A| = 1`, `A = {a}`: `mu(a) = sum_i [window at c_i - a contains only C_i]`.
  For fixed `i` the other C's are at offsets `+-(d) mod L` from `c_i` for some
  `d`, so the condition is `(a+d) mod L >= k` and `(a-d) mod L >= k`. For
  `x in Z_L` and integer `k`: `x mod L in [0,k)` iff `(k-1-x) mod L in [0,k)`
  (check both ranges of `x`). Hence the condition at `a` equals the condition
  at `k-1-a` (with `d` and `-d` interchanged), so `mu(a) = mu(k-1-a)`. `[]`

**Theorem B2 (mirror depth; proved here; all `k` checked exactly for
`m = 9, 30, 67` in verifier [D], palindromicity in [E]).** *For every `m >= 1`
and every `1 <= k <= 3m`: `W_k(S_m) = W_k(T_m)`. For `k = 3m+1`:
`W_k(S_m) != W_k(T_m)`. Hence the same holds for the oriented `k`-mer count
functions `c_k`.*

*Proof.* At `k <= 3m` a window contains at most two `C`s: a window with all
three `C`s has a complementary arc of length `L - k >= 3m` free of `C`s, but
every arc of `3m` consecutive positions contains a `C` (the gaps between
consecutive `C`s are `m, 3m, 2m`, so an arc avoiding `C`s lies in an open gap
of length at most `3m - 1`). So Lemma B1 applies: `W_k(S_m)` is
reflection-palindromic. By Lemma B0, `W_k(T_m) = W_k(rev S_m)` (rotation
classes have equal window multisets) `= rev(W_k(S_m)) = W_k(S_m)`.
Sharpness at `k = 3m+1` is verified exactly for `m = 9, 30, 67` (verifier [D]);
structurally, at `k = 3m+1` a window can contain all three `C`s (the
complement of length `3m-1` fits inside the `3m` gap), so the mirror argument
of Lemma B1 (which needs `|A(s)| <= 2`) no longer applies. `[]`

**Corollary B3 (spectrum-statistic blindness; proved here).** *For every
`m >= 67`: the exact cyclic `k`-mer spectra of `S_m` and `T_m` agree for every
`k <= 3m` (Theorem B2). Hence any branch whose output is a function of the
exact `k`-mer spectrum `D(S)` for some `k <= 3m` (in particular the tag-8 /
tag-12 / anchor family fed by the exact (I-FE) front end at `k = 9`, as long as
`m >= 3`) returns the same word on `S_m` and `T_m`, and therefore errs on one of
them; by Lemma A2 it is not `(P-complete)` on `H_10`. If the front end is
correct only with probability `1 - 2^-v`, the two output laws differ by total
variation at most `2^-v`, so the worst-case success is at most
`1/2 + 2^-v < 1 - 2^-u` for `u >= 3`, `v <= u - 1`.*

*Proof.* The exact spectrum is the same deterministic object under both truths
(Theorem B2), so a function of it is identical; the error bound is Lemma A2.
The total-variation slack: each output law is within `2^-v` (in TV) of the law
of the common spectrum statistic, hence the success probabilities differ by at
most `2^-v`, and `Pr[[G] = [S]] + Pr[[G] = [T]] <= 1 + 2^-v`. `[]`

*Remark (linear statistics of bounded span: equal means, not equal laws).* For
`k <= 3m` and any linear statistic of the reads of span `<= k-1`, the
expectation is a function of the clean `k`-window multiset (Theorem B2), hence
equal under `S_m` and `T_m`. The **laws** are not claimed equal: overlapping
windows share noise, so higher joint moments can depend on the arrangement of
windows, which differs between the two words.

## 5. Sharpness: what separates, and at what cost

**Theorem C (proved here; verifier [F]).** *The pair `(S_m, T_m)` is separated
by an `O(nL)` statistic: the fixed-offset count of `(C, C, C)` at offsets
`(0, m, 4m)` is `1` for `S_m` and `0` for `T_m`.*

*Proof.* In `S_m` the `C`s are `{0, m, 4m}`: `x = 0` gives the triple. For any
`x`, a triple needs `x, x+m, x+4m` all `C`: `x` is one of the three `C`s; `x =
m` gives `2m` (not `C`), `x = 4m` gives `8m = 2m` (not `C`). In `T_m` the `C`s
are `{2m, 3m, 5m}`: `x = 2m` gives `3m` ok but `6m = 0` (not `C`); `x = 3m`
gives `4m` no; `x = 5m` gives `0` no. So `0`. `[]`

The offset set `{0, m, 4m}` is asymmetric (`-{0,m,4m} = {0, 5m, 2m}`), consistent
with Lemma A3. So the family is not an obstruction for arbitrary `O(nL)`
statistics; the obstruction is the spectrum class of Corollary B3 and the
reversal-invariant class of Theorem A.

**Budget remark (exact arithmetic, verifier [H]).** The oriented `k`-mer count
vector has `4^k` entries, so any procedure that materialises it costs
`Omega(4^k)` (output size). At the yardstick scale `n <= 14000 L (u + ln L)`
(where the (I-FE) front end operates) the work budget is
`nL <= 14000 L^2 (u + ln L)`, while for the family
`4^{3m+1} > 14000 L^2 (u + ln L)` (exact integers in [H] for `m = 67`), so the
complete spectrum at the first separating order is beyond the budget at that
scale, and the materialised spectrum is affordable there only for
`k <= log_4(nL) = O(log L)`. This is a statement about the explicit spectrum,
not a lower bound for decoders that use less.

## 6. What the composition could use instead, and what remains

The pair of Theorem B is in the home class `H_10` and (at least) in one of the
two open pieces. Any `X10'` branch that is `(P-complete)` on `H_10` must
therefore:

1. **use the orientation of the reads** (Theorem A: reversal-invariant
   statistics are useless; Lemma 2.2: the oriented law does separate);
2. **use statistics that are not functions of the length-`k` window multiset
   for any `k <= L/2`** (Theorem B2: those are identical on the pair).

The known `O(nL)` exact whole-read statistics are the `9`-mer spectrum (I-FE)
and single-lag pair counts (fixed lag `t`: `O(nL)`); all-lag pair counts are
`O(nL log L)` (FFT) or `O(nL^2)` (direct). A fixed-offset long-range statistic
(such as Theorem C's) is `O(nL)`, but no decoder based on such statistics is
proved to be `(P-complete)` at `C N*`; that is the remaining open problem. A
concrete route for the family, **not proved here**, is a C-position histogram
decoder: aggregate C-C distances and ordered adjacent gap pairs over reads
(`O(1)` per read after `O(L)` extraction), read off the gap multiset
`{m, 2m, 3m}` and then the cyclic order, and vote. Its `(P-complete)` proof at
`C N*` (concentration with exact constants, spurious-`C` interference) is open.

## 7. Limitations and failed approaches

- **Not a general lower bound.** The obstructions are for the statistic classes
  of Theorem A (reversal-invariant) and Corollary B3 (exact spectrum up to `L/2`). An
  `O(nL)` algorithm using asymmetric long-range oriented statistics is not
  excluded (Theorem C exhibits one that separates the pair).
- **Goal A not achieved.** No new `O(nL)` decoder with a slice certificate is
  proved here. The C-position histogram route is described but not proved.
- **Goal B not achieved.** No subfamily is closed exactly.
- **Rotation-invariance confusion (recorded).** The read truth is circular, so
  `q_{rot S} = q_S` (Lemma 3.0), but the read is a linear window: `q_S` is
  *not* rotation-invariant in the read argument `y`, and Theorem A's correct
  statement uses the plain reversal `rev y`, with `rev S` (not `S_0 S_{h-1}...`)
  as the truth. The verifier caught the wrong version ([B] fails for the
  rotated reversal at `h = 4, L = 3`), and the statement was corrected.
- **Arithmetic-progression triples (recorded).** The naive "triple correlation
  at a lag" route is reversal-invariant whenever the offset set is symmetric
  (`3t = 0 mod L`, Lemma A3), and finite checks show agreement on the family for
  the tested lags; it cannot orient in general.
- **`k`-mer profiles.** They are mirror-symmetric up to `L/2` (Theorem B2), and
  the complete profile beyond `L/2` costs `Omega(4^k)` (Section 5).
- **Spectrum-based decoders.** Obstructed on this pair already by
  [x10-np1-506.md](x10-np1-506.md) at its own instance; here the pair has equal
  window multisets up to `L/2`, which is stronger than 9-mer equality.
- Exactly `eps = 1/20`. No Lean, no manuscript change, no milestone completion.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_wholeread_decoder.py` (standard library
and `fractions.Fraction` only; exact arithmetic; no randomness; no floating
point; about three seconds). It checks: [A] channel algebra `K M = I`,
`lambda = 14/15`, `alpha = 59/56`; [B] Theorem A by exact enumeration of all
`4^L` reads for seven `(h, L)` pairs with the full 5% channel as `Fraction`s
(`q_rev(S)(y) = q_S(rev y)` for every read), the failure of the unrotated
version at `h = 4, L = 3` (recorded in Section 7), `q_S != q_rev(S)` for four
chiral pairs, and the binary census `L = 3, 4, 5` that oriented read laws
separate exactly the rotation classes; [C] for `m = 67, 68, 100, 200` the
membership facts of Theorem B1 (primitivity, distinct classes, equal letter
counts, `R1mult` failure at `A^8`, no unique 9-mer, `G`-count, `D_q >= 4` for
all divisors `q <= m`) plus the exact `e^5 < 402` partial sum and the
inequality `6m <= 5m^2`; [D] the window multiset equality for all
`k = 1..3m` and inequality at `3m+1` and at `L`, for `m = 9, 30, 67`; [E]
reflection-palindromicity at sample orders; [F] the separating `(C,C,C)`
statistic and the agreement of AP triple profiles; [G] AP palindromicity when
`3t = 0 mod L` and its failure otherwise; [H] the exact integer budget
comparisons.

Recorded output 2026-12-13:

```
[ok] [A] K M = I (exact Fractions)
[ok] [A] lambda = 1 - (4/3)(1/20) = 14/15
[ok] [A] alpha = 59/56
[ok] [B] h=2 L=2: q_rev(S)(y) = q_S(rev y) for all 4^2 reads (exact)
[ok] [B] h=2 L=2: q_S is a probability law
[ok] [B] h=3 L=2: q_rev(S)(y) = q_S(rev y) for all 4^2 reads (exact)
[ok] [B] h=3 L=2: q_S is a probability law
[ok] [B] h=4 L=3: q_rev(S)(y) = q_S(rev y) for all 4^3 reads (exact)
[ok] [B] h=4 L=3: q_S is a probability law
[ok] [B] h=4 L=3: q_rev(S)(y) = q_S(rev y) for all 4^3 reads (exact)
[ok] [B] h=4 L=3: q_S is a probability law
[ok] [B] h=5 L=4: q_rev(S)(y) = q_S(rev y) for all 4^4 reads (exact)
[ok] [B] h=5 L=4: q_S is a probability law
[ok] [B] h=5 L=4: q_rev(S)(y) = q_S(rev y) for all 4^4 reads (exact)
[ok] [B] h=5 L=4: q_S is a probability law
[ok] [B] h=5 L=5: q_rev(S)(y) = q_S(rev y) for all 4^5 reads (exact)
[ok] [B] h=5 L=5: q_S is a probability law
[ok] [B] L=4 S=ACGT: chiral pair has q_S != q_rev(S) (orientation is informative)
[ok] [B] L=4 S=AACG: chiral pair has q_S != q_rev(S) (orientation is informative)
[ok] [B] L=5 S=AACGT: chiral pair has q_S != q_rev(S) (orientation is informative)
[ok] [B] L=6 S=AAAACG: chiral pair has q_S != q_rev(S) (orientation is informative)
[ok] [B] L=3: at h=L equality of oriented read laws iff same rotation class (binary census, exact)
[ok] [B] L=4: at h=L equality of oriented read laws iff same rotation class (binary census, exact)
[ok] [B] L=5: at h=L equality of oriented read laws iff same rotation class (binary census, exact)
[ok] [C] m=67: |S| = |T| = L = 6m = 402 >= 400
[ok] [C] m=67: S and T primitive (hence in C_506 at h=L, i.e. H_10)
[ok] [C] m=67: [S] != [T]
[ok] [C] m=67: both are A^(L-3) C^3 (letter counts identical)
[ok] [C] m=67: R1mult fails at A^8 (non-loop out-multiplicity 3): not H_R1, not H_V
[ok] [C] m=67: no unique 9-mer (min count 3 >= 2): not A_dag
[ok] [C] m=67: exactly 9 junction 9-mer types of count 3
[ok] [C] m=67: G-count 0 < ceil(L/8): not H_ACAG^bal
[ok] [C] m=67: D_q >= 4 for every divisor q <= m (all q <= sqrt(L/ln L)): not NP1-home
[ok] [C] m=67: D_1 = 6 (counts (L-3,3), not (L-1,1))
[ok] [C] m=68: |S| = |T| = L = 6m = 408 >= 400
[ok] [C] m=68: S and T primitive (hence in C_506 at h=L, i.e. H_10)
[ok] [C] m=68: [S] != [T]
[ok] [C] m=68: both are A^(L-3) C^3 (letter counts identical)
[ok] [C] m=68: R1mult fails at A^8 (non-loop out-multiplicity 3): not H_R1, not H_V
[ok] [C] m=68: no unique 9-mer (min count 3 >= 2): not A_dag
[ok] [C] m=68: exactly 9 junction 9-mer types of count 3
[ok] [C] m=68: G-count 0 < ceil(L/8): not H_ACAG^bal
[ok] [C] m=68: D_q >= 4 for every divisor q <= m (all q <= sqrt(L/ln L)): not NP1-home
[ok] [C] m=68: D_1 = 6 (counts (L-3,3), not (L-1,1))
[ok] [C] m=100: |S| = |T| = L = 6m = 600 >= 400
[ok] [C] m=100: S and T primitive (hence in C_506 at h=L, i.e. H_10)
[ok] [C] m=100: [S] != [T]
[ok] [C] m=100: both are A^(L-3) C^3 (letter counts identical)
[ok] [C] m=100: R1mult fails at A^8 (non-loop out-multiplicity 3): not H_R1, not H_V
[ok] [C] m=100: no unique 9-mer (min count 3 >= 2): not A_dag
[ok] [C] m=100: exactly 9 junction 9-mer types of count 3
[ok] [C] m=100: G-count 0 < ceil(L/8): not H_ACAG^bal
[ok] [C] m=100: D_q >= 4 for every divisor q <= m (all q <= sqrt(L/ln L)): not NP1-home
[ok] [C] m=100: D_1 = 6 (counts (L-3,3), not (L-1,1))
[ok] [C] m=200: |S| = |T| = L = 6m = 1200 >= 400
[ok] [C] m=200: S and T primitive (hence in C_506 at h=L, i.e. H_10)
[ok] [C] m=200: [S] != [T]
[ok] [C] m=200: both are A^(L-3) C^3 (letter counts identical)
[ok] [C] m=200: R1mult fails at A^8 (non-loop out-multiplicity 3): not H_R1, not H_V
[ok] [C] m=200: no unique 9-mer (min count 3 >= 2): not A_dag
[ok] [C] m=200: exactly 9 junction 9-mer types of count 3
[ok] [C] m=200: G-count 0 < ceil(L/8): not H_ACAG^bal
[ok] [C] m=200: D_q >= 4 for every divisor q <= m (all q <= sqrt(L/ln L)): not NP1-home
[ok] [C] m=200: D_1 = 6 (counts (L-3,3), not (L-1,1))
[ok] [C] e^5 < 402 (exact partial sum; tail positive), so ln L > 5 for L >= 402
[ok] [C] q^2 < L/5 = 6m/5 <= m^2, so q <= sqrt(L/lnL) implies q < m (exact)
[ok] [D] m=9: cyclic window multisets agree for every k = 1..3m = 27
[ok] [D] m=9: window multisets differ at k = 3m+1 = 28 (sharp)
[ok] [D] m=9: differ at k = L (full rotation content)
[ok] [D] m=30: cyclic window multisets agree for every k = 1..3m = 90
[ok] [D] m=30: window multisets differ at k = 3m+1 = 91 (sharp)
[ok] [D] m=30: differ at k = L (full rotation content)
[ok] [D] m=67: cyclic window multisets agree for every k = 1..3m = 201
[ok] [D] m=67: window multisets differ at k = 3m+1 = 202 (sharp)
[ok] [D] m=67: differ at k = L (full rotation content)
[ok] [E] m=67 k=1: W_k(S) is reflection-palindromic, so W_k(T) = W_k(S)
[ok] [E] m=67 k=50: W_k(S) is reflection-palindromic, so W_k(T) = W_k(S)
[ok] [E] m=67 k=100: W_k(S) is reflection-palindromic, so W_k(T) = W_k(S)
[ok] [E] m=67 k=201: W_k(S) is reflection-palindromic, so W_k(T) = W_k(S)
[ok] [F] (C,C,C) at asymmetric offsets (0, m, 4m) separates the pair: 1 vs 0
[ok] [F] AP offsets (0, t, 2t), t=67: triple profile agrees
[ok] [F] AP offsets (0, t, 2t), t=134: triple profile agrees
[ok] [F] AP offsets (0, t, 2t), t=201: triple profile agrees
[ok] [F] AP offsets (0, t, 2t), t=150: triple profile agrees
[ok] [G] AP triple profile is reversal-palindromic when 3t = 0 mod L (offset set symmetric)
[ok] [G] and it can fail when 3t != 0 mod L (offset set asymmetric): AP symmetry is not automatic
[ok] [H] 4^(3m+1) = 4^202 > 14000 L^2 (u+ln L) budget (exact integers)
[ok] [H] 4^9 <= 14000 L^2 u at L = 402, u = 3 (the (I-FE) order fits the yardstick budget)
OK: all x10-wholeread checks passed (88 checks)
```

The computations are evidence for the finite instances; the all-parameter
statements are the proofs of Sections 3-5 built from the labelled imports of
Section 1.

## 9. Ledger

- **Question.** Close the `X10'` decoder half at `B = L` (#506 milestone 2,
  exactly `eps = 1/20`, estimator blind to `h` and `B`, time `O(nL)`,
  `N_A <= C N*` uniformly): Goal A (an `O(nL)` whole-read decoder that is
  `(P-complete)` at a constant times `N*` on the open pieces with a slice-sound
  certificate at `B = L`), Goal B (an explicit large subfamily closed exactly
  with constants), or Goal C (an exact certified obstruction plus what the
  composition could use instead).
- **Result.** **Goal C, in a restricted statistic-class form.** Theorem A:
  `q_{rev S} = q_S o rev` exactly, so every reversal-invariant branch is
  `(P-complete)`-impossible on any home class containing a chiral pair
  (Lemma A2). Theorem B: for every `m >= 67` an explicit pair
  `S_m = C A^m C A^{3m} C A^{2m}`, `T_m = C A^{2m} C A^m C A^{3m}` at `L = 6m`
  in `H_10`, in distinct rotation classes, both outside `VC u NP1-home`
  (hence in an open piece), whose cyclic `k`-window multisets agree for all
  `k <= L/2` and differ at `L/2 + 1`. Corollary B3: no branch deciding from the
  exact `k`-mer spectrum for `k <= L/2` is `(P-complete)` on `H_10`. Theorem C: the
  pair *is* separated by an explicit `O(nL)` asymmetric long-range statistic,
  so this is not a general lower bound. Goal A and Goal B are **not**
  achieved; no general word-RAM lower bound is claimed.
- **Epistemic class.** Analytical research note with exact finite
  verification. Theorems A, B1, B2, C, Lemmas A2, A3, B0, B1, 2.1, 2.2 are
  proved here; the imports of Section 1 are used at their audited scopes only
  (the unaudited `x10-superlin` pair is context, re-derived). Finite checks (88)
  are exact computations, evidence for the listed instances only. No Lean
  result.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the `B = L`
  slice (`h = L`) where the piece decomposition is quoted; single-strand
  oriented uniform-start common-length reads; Definitions P/V and `N*` as in
  composition3; imported audited definitions at their corrected scopes.
- **Evidence.** Proofs in Sections 2-5; verifier output in Section 8;
  sources in Section 1.
- **Failed approaches.** "Unrotated reversal" (the correct identity is with
  `rev y`, not the rotated `y_0 y_{L-1}...`: caught by the verifier). AP triple
  correlations (reversal-invariant when `3t = 0 mod L`, and observed to agree
  on the family at other tested `t`: no orientation). `k`-mer profiles (mirror
  depth `L/2`; complete profile beyond costs `Omega(4^k)`). Pure lag statistics
  (already blocked by Theorem O at the same pair). Spectrum-based decoders
  (blocked by [x10-np1-506.md](x10-np1-506.md) at its own instance, and here by
  the stronger window equality).
- **Recommended next packet.** (i) Independent audit of this note. (ii) The
  C-position histogram decoder on the family, with a full `(P-complete)` proof
  at an explicit constant (the first concrete whole-read decoder candidate that
  is orientation-sensitive and long-range and `O(nL)`, not proved here).
  (iii) Extend Theorem B to other low-complexity families (e.g. `A^{L-s} C^s`
  with `s >= 4`, or words with two rare letters) and decide whether the mirror
  depth is always `L/2`. (iv) A spectrum-based or paired statistic beyond span
  `L/2` with an `O(nL)` (not `O(nL log L)`) evaluation.
- **Branch and commit.** Branch `research/506-s50-x10whole-20261213`, based on
  `origin/optimal-noisy` at `b566b9dc`, with
  `origin/research/506-s50-x10sup-20261213` (`876f1e6a`) and
  `origin/research/506-s50-x10np1-20261212` (`e0016114`) merged first (two
  signed merge commits). This note and `verify_506_x10_wholeread_decoder.py`
  are the only files added by the packet; signed commits; no merge into
  `main`; no GitHub post.

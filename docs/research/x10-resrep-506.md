# The `X10'` remainder `RES \ H_R1 \ H_T` at `B = L`: repeated 9-mers with unique 10-mer contexts are closed by a whole-read 10/11-mer branch (`(P-complete)` at `c = 3x10^12`, unconditional slice `(P-sound)`), and the exact remainder is reduced to repeated 10-mers (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note, new result proved here modulo the labelled audited
imports of Section 1; not yet independently audited.** Session 50, 2026-12-13,
branch `research/506-s50-resrep-20261213`, based on `origin/optimal-noisy` at
`c2e048e4`. This is **Goal B** of the packet for the piece
`RES \ H_R1 \ H_T` of [x10-res-506.md](x10-res-506.md): an explicit
subfamily containing `H_T` and the de Bruijn order-10 family is closed
exactly, with constants, and the remainder is stated precisely. Goal A (all of `RES \ H_R1 \ H_T`) is **not** proved, and no
milestone completion and no general lower bound is claimed. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered.
No Lean, no manuscript change.

Companion finite verifier:
[`verify_506_x10_resrep.py`](verify_506_x10_resrep.py) (standard library and
`fractions.Fraction` only; exact integer/`Fraction` arithmetic; no
randomness; no floating point in any decision; about four seconds). Recorded
output is in Section 9.

Labels: **proved here** (argument in this note from imported statements),
**imported audited** (proved in a named note with an independent audit PASS,
at that scope), **verified finite** (exact bounded computation; evidence
only), **context** (named, not used in a proof), **open**, **conjecture**
(labelled).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`L >= 2`, `u >= 3` an integer, `b = ceil(log2 L)`, and `C_506 = C_506(L)`,
`H_10`, `N*`, Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2,
3.2 (imported audited). `[S]` is the rotation class of the circular word `S`.
A word is read cyclically; `A^k` means the word of `k` copies of the letter
`A` (literal concatenation, never a set or a type).

**The home class `H_2` (plain terms).** For `L >= 10` and `k >= 9` put
`H^(k) = {S in H_10 : the L cyclic k-windows of S are pairwise distinct}`
(so `H^(9) = H_T` is the 9-mer-singleton class of
[x10-res-506.md](x10-res-506.md)) and

```
H_2 := H^(10) = {S in H_10 : all L cyclic 10-windows of S are distinct}.
```

For `L < 10` the branch `out14` abstains, so the theorems below are read for
`L >= 10`.

`H^(k)` is monotone in `k`, `H_T = H^(9) subset H_2`, and `H_2 \ H_T` is
exactly the set of words with a repeated 9-mer in which every pair of
occurrences of a repeated 9-mer is followed by a *different* letter (a unique
10-mer context). Equivalently `H_2` is the set of words whose repeated 9-mers
are separated by unique 10-mer contexts on the successor side (and, because a
10-mer is also determined by its last 9 letters plus the preceding letter, on
the predecessor side).

**The new closure.**

- **Theorem A14 (`(P-complete)` on `H_2`; proved here modulo
  (I-FE),(I-YARD)).** The branch `out14` of Section 2 (9-mer spectrum front
  end, whole-read 10-mer and 11-mer counts, threshold, forced cycle) is
  length-blind and `B`-blind, worst-case `O(nL)` word-RAM for `n >= 1`, and
  for every `S in H_2`, every `B >= L`, every `u >= 3` and every
  `n >= T(u,L) := 14140 L(u+1) + 9940 L b` it returns a `VERIFY_u`-accepted
  certificate for a rotation of `S` with probability at least `1 - 2^-u`.
  Moreover `T(u,L) <= 3x10^12 N*(B,L,2^-u)` uniformly in `B >= L`.
- **Theorem S14 (unconditional slice `(P-sound)`; proved here modulo
  (I-FE),(I-YARD),(I-P)).** For every `L >= 2`, every `u >= 3`, every
  `S in C_506` with `|S| = L` and every `n >= 3x10^12 N*(L,L,2^-u)`,
  `Pr[out14 returns a verified (g,C14) with g not a rotation of S] <= 2^-u`.
  The verifier `check_14` is fixed, deterministic and worst-case `O(nL)`
  word-RAM on every input (Theorem V14). No hypothesis on `S` beyond
  `S in C_506` is used: the proof is uniform in the repeated-9-mer and
  repeated-10-mer structure.
- **Theorem R14 (the exact remainder; proved here from the definitions).**
  For `L >= 400`,

  ```
  RES \ H_R1 = H_T  u  (H_2 \ H_T)  u  R_11      (disjoint),
  R_11 := {S in RES \ H_R1 : some cyclic 10-window of S repeats}
        = {S in RES \ H_R1 : k*(S) >= 11},
  k*(S) := min{k >= 9 : the L cyclic k-windows of S are pairwise distinct}.
  ```

  `out14` closes the first two parts (Theorems A14, S14 with
  `H_T subset H_2`). The open remainder after this note is exactly `R_11`,
  the words with a repeated 10-mer. At `L > 4^10`, `H_2 = empty` and
  `R_11 = RES \ H_R1`.
- **Proposition N14 (nonemptiness in the remainder; proved here modulo
  (I-DEF),(I-SPEC) with the readings recorded in Section 6).** Let
  `L = 4^10 = 1048576` and let `S` be a de Bruijn sequence of order 10 (every
  10-mer exactly once). Then `S in H_2 cap (RES \ H_R1 \ H_T)`. Hence `R_11`
  is a proper subset of `RES \ H_R1` at this `L`, and the part closed by
  `out14` beyond `H_T` is nonempty.

**What is new relative to [x10-res-506.md](x10-res-506.md).** That note
closed `H_T` (all 9-windows distinct) and left `RES \ H_R1 \ H_T` open. This
note closes the next layer `H_2` (all 10-windows distinct), which strictly
contains `H_T`, and reduces the open set to `R_11`, one level higher. The
mechanism is genuinely the repeated-9-mer structure: `H_2 \ H_T` has
non-functional 9-mer transition data (`T_S` is non-functional on the entire
remainder, Lemma 6.1), so the `out13` argument does not apply; the 11-mer
successor map replaces it.

## 1. Scope, sources and imports

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

### 1.1 Imports used in proofs (each at its audited scope)

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P (`(P-complete)`, `(P-sound)`), Definition V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + [audit](composition3-audit-506.md) | imported audited |
| (I-YARD) | `N*` monotone in `B`; `N*(L,L,2^-u) >= 10^-8 L(u+lnL)` | composition3 `X5(1)(3)` | imported audited |
| (I-FE) | spectrum front end: deterministic estimator returning every exact cyclic `k_s`-mer count (`k_s = min(9,L)`) w.p. `>= 1-2^-v` at `n >= 14000 L(v+lnL)`, `O(nL)` work | [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) Theorem A1 + [audit](linear-time-full-read-decoder-audit-506.md) A1-A3 PASS; restated in [full-read-dispatch-506.md](full-read-dispatch-506.md) Theorem 2.1 | imported audited |
| (I-DEF) | `H_10`, `COVER_anchor`, `SUPERLIN`, `RES`, `A_dag` | [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Sections 2, 5.2 + [reaudit](full-read-bl-anchor-reaudit-506.md) PASS | imported audited |
| (I-SPEC) | at `h = L` the own-length `L`-spectrum fibre is automatic; `C_506(L) = H_10(L) =` the primitive length-`L` words | composition3 Section 1.1; x10-wholeread Lemma 2.1 | imported audited |
| (I-R1) | `R1mult`, `H_R1`, `G9(D)` | [x10-decoder-506.md](x10-decoder-506.md) Section 2 + dispatch audit Section 2 (multiplicity reading) | imported audited |

Read but not used as a premise: [x10-res-506.md](x10-res-506.md) (its
Section 7 remainder identity is the starting point; I re-prove the `k`-mer
analogue of its Lemma 5.1 rather than importing it),
[x10-asym-decoder-506.md](x10-asym-decoder-506.md) (the anchored ordered
statistic and the `check_A` pattern), [x10-wholeread-decoder-506.md](x10-wholeread-decoder-506.md)
(the reversal identity and the `L/2` mirror depth: context for which statistic
classes are blind), [composition3-promise-506.md](composition3-promise-506.md)
(Definition P/V and `N*`). Nothing unaudited is imported.

## 2. Definitions: the branch `out14` and the verifier `check_14`

### 2.1 Notation

For a word `S` of length `L` and `k >= 1`, `D_k(S)` is the multiset of the `L`
cyclic `k`-windows of `S` (`D(S) := D_9(S)`), `supp(D_k(S))` its support, and
`w_k(U,W) := prod_{i=0}^{k-1} K(U_i, W_i)` the weight of a noisy copy of a
`k`-window `W` being the `k`-mer `U`. For a read `y` (a linear word of length
`L`, identified with the cyclic word it spells) and a `k`-mer `U`,
`X_{U}(y) := #{p in Z_L : y[p..p+k-1] = U}`, and
`N_k(U) := sum_{i=1}^n X_U(Y_i)`. Indices are cyclic in `Z_L`. All words are
literal words over `{A,C,G,T}`.

### 2.2 Branch `out14`

Input: `n`, `L`, reads `Y_1..Y_n`, integer exponent `u >= 3`. It knows
neither `h` nor `B`.

1. If `L < 10` or `n < T(u,L) = 14140 L(u+1) + 9940 L b`: abstain.
2. Run the imported front end (I-FE) at exponent `u+1`, obtaining the rounded
   count vector `Dhat` over the `4^9` 9-mers. If any entry is negative or
   `sum Dhat != L`: abstain.
3. Whole-read `10`-mer and `11`-mer counts: for every read and every position
   `p in Z_L`, increment `N_10(Y[p..p+9])` and `N_11(Y[p..p+10])` in two hash
   tables (at most `nL` increments each; rolling hashes of `O(log(nL))` bits,
   `O(1)` word operations per position).
4. Threshold: `F_10 = {U : 2 N_10(U) >= n}`, `F_11 = {V : 2 N_11(V) >= n}`.
5. If `|F_10| != L`: abstain. For every `U in F_10`, let
   `Succ(U) = {V in F_11 : V[0..9] = U}` (the `V` whose `10`-letter prefix is
   `U`); if `|Succ(U)| != 1` for some `U`: abstain. Let `s(U)` be the unique
   element.
6. If the map `s` is not a single cycle through `F_10`: abstain. Traverse the
   cycle and set `g[i] = U_i[0]` for the `i`-th `10`-mer `U_i` on it; then
   `|g| = |F_10| = L`.
7. If `D(g) != Dhat`, or `g` is not primitive (prefix-function period test),
   or the `10`-windows of `g` are not pairwise distinct, or
   `supp(D_10(g)) != F_10`, or `supp(D_11(g)) != F_11`: abstain.
8. Emit `(g, C14)` with `C14 = (tag 14, g, c, payload)`, `c` the sparse
   length-`L` window multiset of `g` (shared core) and `payload` the sparse
   support list of `Dhat`.

### 2.3 Verifier `check_14`

`check_14(g, c, payload, Y_1..Y_n, L)` runs after the shared envelope and core
checks (saturated headers first, reject unless `n >= L`,
`L <= |g| <= n+L+1`, support and field caps):

1. Caps first: reject unless `L >= 10`, `|g| = L`, payload is a sparse list
   of distinct `9`-mers with support `<= L`, entries `>= 1`, `sum = L`, every
   field `<= n+L+1`; reject unless `c` is the length-`L` window multiset of
   `g`.
2. Reject unless `g` is primitive and its `L` cyclic `10`-windows are
   pairwise distinct (`O(L)` with a hash set).
3. Recompute `Dhat` from the reads by the same deterministic (I-FE)
   estimator; expand the payload and compare exactly; reject on mismatch;
   reject unless `D(g) == expand(payload)`.
4. Recompute `N_10`, `F_10` from the reads exactly as in steps 3-4 of the
   branch; reject unless `F_10 == supp(D_10(g))`.
5. Recompute `N_11`, `F_11`; reject unless `F_11 == supp(D_11(g))`.

### 2.4 Work

**Theorem V14 (proved here).** *`out14` and `check_14` are fixed,
deterministic and worst-case `O(nL)` word-RAM on every input (with `out14`
abstaining in `O(1)` below its gate, and `O(nL)` for `n >= 1` above it).*

*Proof.* The gate and the `L < 10` test are `O(1)`. The front end is
`O(nL)` by (I-FE). Step 3 is `O(nL)` hash increments for each of the two
tables (one rolling hash evaluation per position, `O(1)` word operations).
Steps 4-6 are `O(|F_10| + |F_11|) = O(nL)` by the caps `|F_k| <= nL`, and the
cycle traversal is `O(L)`. Step 7 is `O(L)` for the spectra and the
primitivity test `O(L^{3/2})` by divisor enumeration, which is `O(nL)` for
`n >= L`. The verifier's envelope and cap checks are `O(L)` field reads after
saturated rejection; step 1 is `O(L)`; step 2 is `O(L)` expected for the hash
set; step 3 is one (I-FE) run plus `O(4^9)` expansion; steps 4-5 are `O(nL)`.
All arithmetic is on integers of `O(log(nL))` bits. `[]`

Acceptance is not soundness (Definition V); the soundness statements below
concern the branch.

## 3. The `k`-mer false-match bound

This is Lemma 5.1 of [x10-res-506.md](x10-res-506.md) for a general `k`,
re-proved here so that `k = 11` is covered at the same scope.

**Lemma K14 (false `k`-mer weight; proved here).** *Let `k >= 1`, let `S` be a
word of length `L` whose cyclic `k`-windows are pairwise distinct, and let
`U` be a `k`-mer that is not a cyclic window of `S`. Then*

```
FW_k(S,U) := sum_{p in Z_L} w_k(U, S[p..p+k-1])  <=  1 - (19/20)^k  <  1/2.
```

*Proof.* For one window `W`, `w_k(U,W) <= (19/20)^{k-d} (1/60)^d` with `d`
the Hamming distance, since `K(a,a) = 19/20` and `K(a,b) = 1/60` for `a != b`.
The `L` windows are pairwise distinct `k`-mers and none equals `U`, so

```
FW_k(S,U) <= sum_{W != U} w_k(U,W) = sum_{d>=0} C(k,d) 3^d (19/20)^{k-d} (1/60)^d - (19/20)^k
           = (19/20 + 3/60)^k - (19/20)^k = 1 - (19/20)^k,
```

where the sum over all `W != U` counts each `k`-mer once and the binomial
identity is exact (`19/20 + 3/60 = 19/20 + 1/20 = 1`). `[]`

The hypothesis is real: for `S = A^40`, `U = C A^9` the general statement fails
(the counterexample is recorded in x10-res-506.md Remark 5.1a and checked
there). In every use below `S in H_2`, so all `10`- and `11`-windows are
distinct and the lemma applies with `k = 10, 11`.

**Corollary K14' (proved here).** *Let `S in H_2`. Then for every `k in
{10, 11}` and every `k`-mer `U` not a window of `S`, `FW_k(S,U) < 1/2`.*

*Proof.* `H_2` means the `10`-windows are pairwise distinct; a repeated
`11`-window would share its `10`-letter prefix with another occurrence, so
`11`-windows are distinct too. Apply Lemma K14. `[]`

## 4. Theorem A14: `(P-complete)` on `H_2`

**Lemma 4.1 (concentration; proved here).** *Let `k in {10, 11}`. Let `S` be
a word of length `L` and `U` a cyclic `k`-window of `S`, with multiplicity
`m >= 1` in `D_k(S)`. Then for one read `Y ~ q_S`, the variable
`X = X_U(Y)` satisfies `E[X] >= m (19/20)^k > 1/2`, `0 <= X <= L` and
`Var(X) <= L E[X]`; consequently, for `n >= 1` and `mu >= (19/20)^k` with
`mu > 1/2`,*

```
Pr[ sum_{i=1}^n X_U(Y_i) < n/2 ]  <=  exp( -(n/L) g(mu) ),
g(mu) := (mu-1/2)^2 / ( 2 mu + (2/3)(mu-1/2) ),
```

*and `g` is increasing on `mu > 1/2`.*

*Proof.* `X = sum_p 1[noisy window at p = U]`, so
`E[X] = sum_p w_k(U, S[p..p+k-1]) >= m (19/20)^k` (each of the `m` occurrences
of `U` contributes `(19/20)^k`, all other terms are nonnegative).
`0 <= X <= L` gives `Var(X) <= E[X^2] <= L E[X]`. Bernstein's inequality for
iid bounded variables at threshold `n/2`, with gap `mu - 1/2 > 0` and
denominator `2 L mu + (2/3) L (mu - 1/2)`, gives the display. For the
monotonicity, `g(mu) = (mu-1/2)^2/(2mu + (2/3)(mu-1/2))` has derivative
`(mu-1/2)(8mu+2) / (3(2mu + (2/3)(mu-1/2))^2) > 0` for `mu > 1/2` (exact
algebra; the verifier checks `g` increasing on a rational grid). `[]`

**Lemma 4.2 (T13 recursion; proved here; constants in verifier [B]).** *For
`L >= 10`, `u >= 3`, `b = ceil(log2 L)`: `T(u,L) >= 14000 L(u+1+ln L)` and
`T(u,L) <= 28000 L(u+ln L)`.*

*Proof.* Lower: `T/L = 14140(u+1) + 9940 b >= 14000(u+1) + 9800 b` and
`b >= log2 L = (ln L)/(ln 2) >= (10/7) ln L` (`ln 2 < 7/10`), so
`9800 b >= 14000 ln L` and `T/L >= 14000(u+1) + 14000 ln L`. Upper:
`b <= log2 L + 1 = (ln L)/(ln 2) + 1 <= 2 ln L` for `L >= 10` (`ln 2 > 69/100`
gives `1/ln 2 < 1.45` and `ln L >= 2` gives `1.45 ln L + 1 <= 1.95 ln L <
2 ln L`), so `T/L <= 14140(u+1) + 19880 ln L <= 28000(u + ln L)` for `u >= 3`,
`ln L >= 2` (equivalent to `14140 <= 13860 u + 8120 ln L`, exact check). `[]`

**Theorem A14.** *`out14` is `(P-complete)` on `H_2` with
`N_q(B,L,u) := T(u,L) <= 3x10^12 N*(B,L,2^-u)` for every `B >= L`.*

*Proof.* Let `S in H_2`, `B >= L`, `u >= 3`, `n >= T(u,L)`. By Lemma 4.2
`n >= 14000 L(u+1+ln L)`, which is the hypothesis of (I-FE) at exponent
`u+1`: with probability `>= 1 - 2^{-(u+1)}`, `Dhat = D(S)`.

Define the events

- `E2`: every `10`-window `U` of `S` has `2 N_10(U) >= n`;
- `E3`: every `11`-window `V` of `S` has `2 N_11(V) >= n`;
- `E4`: every `10`-mer `U` that is not a window of `S` has `2 N_10(U) < n`;
- `E5`: every `11`-mer `V` that is not a window of `S` has `2 N_11(V) < n`.

On `E2 cap E4`, `F_10 = supp(D_10(S))`, of size `L` (S in H_2); on
`E3 cap E5`, `F_11 = supp(D_11(S))`. Since `10`-windows of `S` are distinct,
the successor map on `F_10` (defined by the `11`-windows) is exactly the
successor map of the circle `S`: each `10-mer` has exactly one successor, and
the map is a single `L`-cycle. Hence the branch reconstructs `g =` a rotation
of `S` and all checks of step 7 pass.

Probabilities. `E2` and `E3`: there are `L` windows; by Lemma 4.1 with
`mu >= (19/20)^k` and `g((19/20)^10) >= 47/10000`,
`g((19/20)^11) >= 39/10000`, the union bound at exponent `u+3` gives
`Pr[E2^c] + Pr[E3^c] <= 2 . 2^{-(u+3)}` because
`(T/L) g((19/20)^k) >= ln 2 (u+3) + ln L` (verifier [B] on its grid).
`E4` and `E5`: at most `4^k` `k`-mers, Corollary K14' bounds the mean of the
per-read count by `Q_k = 1-(19/20)^k < 1/2`, Bernstein with `d_k = 1/2 - Q_k`
and denominator `2 L Q_k + (2/3) L d_k` gives per-`k`-mer probability
`exp(-(n/L) E_k)`, `E_k = d_k^2/(2Q_k + (2/3)d_k)`, and
`(T/L) E_k >= ln 2 (u+3) + ln(4^k) + ln L` (verifier [B]), so
`Pr[E4^c] + Pr[E5^c] <= 2 . 2^{-(u+3)}`. Total failure
`<= 2^{-(u+1)} + 4 . 2^{-(u+3)} = 2^{-(u+1)} + 2^{-(u+1)} = 2^{-u}`.

Scale: `T <= 28000 L(u+ln L) <= 28000 . 10^8 N*(B,L,2^-u) <= 3x10^12 N*`
by Lemma 4.2 and (I-YARD) (monotonicity in `B`). `[]`

## 5. Theorem S14: unconditional slice `(P-sound)`

**Lemma M14 (propagation; proved here; brute-forced at a small analogue in verifier
[C]).** *Let `S` and `g` be primitive circular words of length `L` with
`D_9(S) = D_9(g)`, with `supp(D_10(S)) subset supp(D_10(g))` and
`supp(D_11(S)) subset supp(D_11(g))`, and suppose all `10`-windows of `g`
are pairwise distinct. Then `g` is a rotation of `S`.*

*Proof.* Both `S` and `g` are Euler circuits of the same `9`-mer multigraph
`G9(D_9(S))`: the edges are the `9`-mer occurrences (with multiplicity), and
an occurrence of a `10`-mer is a pair (in-edge, out-edge) at a vertex (`8`-mer)
of `G9`. Let `M_S` and `M_g` be the multisets of type pairs used by `S` and
`g`; `supp(M_S) = supp(D_10(S)) subset supp(D_10(g)) = supp(M_g)`, and `M_g`
is simple (distinct `10`-windows of `g`). Both have `L` pairs.

If `M_S` is simple, then `supp(M_S) subset supp(M_g)` with both supports of
size `L` gives `M_S = M_g`.

Otherwise some type pair `(alpha,beta)` has multiplicity `>= 2` in `M_S`.
Let `x_1 != x_2` be two occurrences of the `9`-mer `alpha` whose successors
have type `beta`. I claim `type(pi^t x_1) = type(pi^t x_2)` for all `t >= 0`,
where `pi` is the successor permutation of `S`. Induction: it holds at
`t = 0`. Suppose `type(pi^t x_1) = type(pi^t x_2) =: gamma_t`, and put
`delta_i = type(pi^{t+1} x_i)`, `epsilon_i = type(pi^{t+2} x_i)`. The
`11`-mer types `(gamma_t, delta_i, epsilon_i)`, `i = 1,2`, lie in
`supp(D_11(S)) subset supp(D_11(g))`. In `g` the `10`-mer type `gamma_t`
occurs at most once (its `10`-windows are distinct), so `g` has at most one
`10`-mer type following `gamma_t`; hence `(delta_1, epsilon_1) =
(delta_2, epsilon_2)`, in particular `delta_1 = delta_2`.

Let `p` be the cyclic distance from `x_1` to `x_2` (`x_2 = pi^p x_1`). The
claim says the `9`-mer type sequence `i |-> S[i..i+8]` is `p`-periodic, so
`S[i] = S[i+p]` for all `i` (take the first letter of the `9`-mer at `i` and
at `i+p`), i.e. `S` is `p`-periodic. Since `S` is primitive, `L | p`, so
`x_2 = pi^p x_1 = x_1`, a contradiction. Hence `M_S` is simple and
`M_S = M_g`.

Now `M_S = M_g` means the successor permutation of `S` and that of `g`
coincide as maps on the `9`-mer occurrences (each occurrence has one successor,
and the pairing at each vertex is the same). Since `S` is one `L`-cycle of it,
the permutation is a single `L`-cycle, and `g` traverses the same cycle, so
`g` is a rotation of `S`. `[]`

(The two hypotheses on `D_11` and on the distinctness of `g`'s `10`-windows
are both necessary for this argument; verifier [C] exhibits exact
counterexamples when either is dropped at the `k = 2` analogue.)

**Theorem S14.** *For every `L >= 2`, every `u >= 3`, every `S in C_506` with
`|S| = L` and every `n >= 3x10^12 N*(L,L,2^-u)`,
`Pr[out14 returns a verified (g,C14) with g not a rotation of S] <= 2^-u`.*

*Proof.* If `L < 10` the branch abstains, probability `0`. Let
`n >= 3x10^12 . 10^-8 L(u+ln L) = 30000 L(u+ln L) >= T(u,L)` (I-YARD and
Lemma 4.2), so the branch does not abstain for size. Let `E1` be the
front-end event `Dhat = D(S)` (`Pr[E1] >= 1-2^{-(u+1)}` by (I-FE) at `u+1`,
using `n/L >= 30000(u+ln L) >= 14000(u+1+ln L)`). Let `E2` and `E3` be as in
the proof of Theorem A14 (only true `10`- and `11`-windows, at exponent
`u+2`: `Pr[E2^c] + Pr[E3^c] <= 2 . 2^{-(u+2)}`, since `u+2 < u+3` and the
verifier's inequalities hold at `u+3`).

Suppose `E1 cap E2 cap E3` holds and the branch returns a verified
`(g, C14)`. Then `D_9(g) = Dhat = D_9(S)` (check 3), `supp(D_10(S)) subset
F_10 = supp(D_10(g))` (check 4 and `E2`), `supp(D_11(S)) subset F_11 =
supp(D_11(g))` (check 5 and `E3`), and `g` is primitive with distinct
`10`-windows (check 2). By Lemma M14, `g` is a rotation of `S`. Hence a wrong
verified output implies failure of `E1 cap E2 cap E3`, and the probability is
`<= 2^{-(u+1)} + 2 . 2^{-(u+2)} = 2^-u`. `[]`

*Remark 5.1.* The proof uses neither false-positive event: the verifier's
equalities `F_k = supp(D_k(g))` convert false positives into a statement
about `g`, which Lemma M14 then rules out. This is why (P-sound) is uniform in
`S` (it never needs `FW_k < 1/2`) while (P-complete) on `H_2` does.

## 6. The exact remainder and nonemptiness

**Lemma 6.1 (the remainder has non-functional transition data; proved here).**
*For every primitive `S` of length `L >= 10` with a repeated `9`-mer,
`T_S` (Definition D13 of [x10-res-506.md](x10-res-506.md)) is not functional.*

*Proof.* If `T_S` were functional, Lemma 3.1 of [x10-res-506.md](x10-res-506.md)
(proved there) gives `D_S` constant `= m` on the support with `S` the `m`-fold
repetition of the cycle word, and primitivity gives `m = 1`, i.e. `S` is
`9`-mer-singleton, contradicting the repeated `9`-mer. `[]`

So on the whole remainder `RES \ H_R1 \ H_T` the `out13` mechanism (forced
transition cycle) is unavailable; the `11`-mer successor map of `out14` is the
replacement.

**Theorem R14.** *For `L >= 400`, with `H_T`, `H_2` and `R_11` as in Section
0 and `k*(S)` the least `k >= 9` with pairwise distinct cyclic `k`-windows,*

```
RES \ H_R1 = H_T  u  (H_2 \ H_T)  u  R_11      (disjoint),
R_11 = {S in RES \ H_R1 : k*(S) >= 11}.
```

*Proof.* `H_T = H^(9)` and `H_2 = H^(10)`, and `H^(k)` is monotone in `k`
(if the `k`-windows are distinct, so are the `(k+1)`-windows: an `(k+1)`-window
determines its `k`-prefix). So `H_T subset H_2`, and every `S` with a `9`-mer
repeat is either in `H_2` (if all `10`-windows are distinct, so `k*(S) = 10`)
or in `R_11` (if some `10`-window repeats, so `k*(S) >= 11`). `H_T` is exactly
`H^(9)`, disjoint from the other two. `[]`

*Remark 6.2.* The run-swap equivalence class of Proposition 6.3 of
[x10-res-506.md](x10-res-506.md) lies outside `H_2`: for `S = A^x C^y A^z G^w`
with `x,z >= 10`, `y,w >= 10`, the `10`-mer `A^10` occurs `(x-9) + (z-9) >= 2`
times (verifier [F] checks the equal `9`- and `10`-mer spectra and the
repeated `10`-mers on a grid). So the run-swap obstruction is not covered by
`out14`; it sits one level above `H_2`. It is not claimed to lie in
`RES \ H_R1` (x10-res-506.md does not claim that either).

**Proposition N14.** *Let `L = 4^10` and let `S` be the prefer-max de Bruijn
sequence of order 10 (or any de Bruijn sequence of order 10). Then
`S in H_2 cap (RES \ H_R1 \ H_T)`, modulo (I-DEF),(I-SPEC) and the readings
recorded below.*

*Proof.* (a) `S in H_10`: `S` is primitive (if `S = W^t`, `t >= 2`, then `S` is
`|W|`-periodic and has at most `|W| < L` distinct `10`-mers, contradicting
`L` distinct); at `h = L` the fibre is automatic (I-SPEC).
(b) `S in H_2`: every `10`-mer occurs exactly once.
(c) `S notin H_T`: every `9`-mer occurs exactly four times (each `9`-mer
extends to four `10`-mers), so `9`-mers repeat.
(d) `S notin H_R1`: at the vertex `A^8` of `G9(D_S)` the non-loop out-edges
`A^8C`, `A^8G`, `A^8T` each occur four times, so `R1mult` (total non-loop
out-edge multiplicity at most `1`) fails.
(e) `S notin COVER_anchor`: `R1` fails, so `S notin H_V` (whose `L >= 100`
part is inside `R1`); `S notin H_ACAG^bal` (that class is a four-block word
`A^s C^{m2} A^t G^{m4}` with every block `>= ceil(L/8)`, while every run of
`S` has length `<= 10`); `S notin NP1-home`: if `S` were within total defect
`1` of a `p`-periodic word (`p | L`, `p <= sqrt(L/ln L)`), every `9`-mer of `S`
would be one of the at most `p + 18` `9`-mers determined by `p mod p` and the
defect neighbourhood, but `S` has `4^9` distinct `9`-mers and
`p + 18 <= 256 + 18 < 4^9` (divisors of `4^10` are powers of `2`, and
`p <= sqrt(L/ln L) < 300`).
(f) `S notin SUPERLIN`: all four letter counts are `4^9`, so `S notin
SING u C2odd u C3neq` (those classes require a letter of multiplicity `1`,
`2`, `3` under the readings recorded in x10-res-506.md Section 6); for `REFL`
the same reading as in x10-res-506.md Proposition 6.1 (repair F11) applies:
the reflection-mate family is a class whose members have a three-marker
letter, which the counts exclude.
(g) `S notin A_dag`: `A_dag` consists of primitive words with a `9`-mer that
occurs exactly once and has `W(a) <= 1/20`
([full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Section 2,
imported (I-DEF)), and every `9`-mer of `S` occurs four times. (Independently,
`A_dag` is empty for `L > 4^9` by pigeonhole, Proposition E there, and the
exact de Bruijn value for an anchor would be
`W(a) = 4 ((21/20)^9 - 1) > 1/20`, verifier [E].)
Hence `S in RES`, and with (d) `S in RES \ H_R1`, and with (b),(c)
`S in H_2 \ H_T`. `[]`

*Readings.* The REFL and `SUPERLIN` component readings are those recorded in
[x10-res-506.md](x10-res-506.md) Proposition 6.1 (repair F11) and
[x10-wholeread-decoder-506.md](x10-wholeread-decoder-506.md); the `NP1-home`
step is re-derived here. The verifier checks the finite structural facts
(a)-(d),(f),(g) on the explicit de Bruijn sequence (length `4^10`, uniform
spectra, runs `<= 10`, the exact `W(a)`, the `R1mult` failure, primitivity).

## 7. Limitations and failed approaches

- **Goal A not achieved.** `H_2` is closed, but `R_11` (repeated `10`-mers)
  is not. At `L > 4^10`, `H_2` is empty and the whole remainder is `R_11`.
- **Higher `k` levels are not free.** The same branch at level `k` counts
  `k`- and `(k+1)`-mers, so it needs `(19/20)^{k+1} > 1/2`, i.e. `k <= 12`
  (`p_13 > 1/2 > p_14`, verifier [B]). At `k = 12` the false `13`-mer union
  bound already fails at `T(u,L)` (exact check in [B]), so the same constant
  `3x10^12` does not pay; a larger explicit constant might, which is left as a
  labelled direction, not claimed. This is an arithmetic limitation of the
  same branch, not a lower bound.
- **The naive matching-support argument is false.** `supp(M_S) subset
  supp(M_g)` with `M_g` simple does **not** force `M_S = M_g`: at a vertex
  with in-edges `{a,a}`, out-edges `{c,d}` one has `M_S = {ac, ac, bd, bd}`
  and `M_g = {ac, ad, bc, bd}` in the `4`-edge analogue. The `11`-mer support
  inclusion is what repairs it (verifier [C] shows the lemma fails without
  it).
- **Distinctness of `g`'s `10`-windows is needed in (P-sound).** Without it
  the propagation stops at a repeated `10`-mer of `g` (verifier [C], second
  counterexample).
- **Spectrum-only routes.** Proposition O13 of x10-res-506.md still applies
  to `RES \ H_R1`: no branch whose output is a function of `Dhat` alone can
  be `(P-complete)` there. `out14` uses the whole-read `10`- and `11`-mer
  counts, not only `Dhat`.
- **Transition-only routes.** Proposition 6.3 of x10-res-506.md: the
  run-swap pair has the same transition multiset, hence the same `10`-mer
  spectrum (verifier [F]), and it has repeated `10`-mers, so it is outside
  `H_2` and `out14` does not cover it (it is not claimed to lie in `RES`).
  Its `11`-mer spectra differ when the runs are short enough; `out14` does
  not use them.
- **Run-length circle recovery** from whole reads is not attempted: the
  order of the runs is the only information left after the `k`-mer spectra
  below the run length, and no `O(nL)` decoder for it is proved here.
- **`h > L` is out of scope** (`B = L` slice); the `h = L+1` witness class
  (I-REF of x10-res-506.md) remains the obstruction to ungated spectrum
  branches at `B > L`.
- Exactly `eps = 1/20`. No Lean, no manuscript change, no milestone
  completion, no general lower bound.

## 8. Conjectures and open problems

**Conjecture 8.1 (labelled).** The `10`-mer distinctness of `H_2` is not the
limit of the support method: a branch that estimates `12`-mer and `13`-mer
counts (where `(19/20)^k > 1/2`) and verifies the `10`-mer support equality
can be `(P-complete)` on `H^(13)` at some explicit constant, closing
`R_11` up to `k* = 13`. Not attempted here.

**Open 8.2.** Decode `R_11` (repeated `10`-mers): every `S` there has a
non-functional `10`-mer successor map, and the run-swap pair shows that the
`10`-mer spectrum alone cannot do it. Multi-lag exact long-match statistics
are the natural next candidate; none is proved.

## 9. Finite verifier

`python3 docs/research/verify_506_x10_resrep.py` (standard library and
`fractions` only; exact arithmetic; no randomness; no floating point in any
decision; about four seconds). It checks:

- [A] a rigorous rational bracket for `ln 2` from the `atanh(1/3)` series and
  for `ln L` from `ln L = e ln 2 + ln(L/2^e)` on a grid of `L`, each
  self-tested against the exact integer statement `2^e <= L < 2^{e+1}`; the
  bracket `27/10 < e < 68/25` and `e^2 < 10` (so `ln L >= 2` for `L >= 10`);
- [B] all constant arithmetic of Section 4-5 on a grid of `L` and `u`:
  `p_10, p_11 > 1/2`, `Q_10, Q_11 < 1/2`, `g` increasing on the grid and
  `g(p_10) >= 47/10000`, `g(p_11) >= 39/10000`, the F7 gap bracket, the four
  union-bound inequalities for the true/false `10`- and `11`-mer events,
  `p_13 > 1/2 > p_14` and the failure of the level-`12` false `13`-mer bound
  at `T(3,10)`,
  `T >= 14000 L(u+1+ln L)`, `T <= 28000 L(u+ln L)`, `28000 . 10^8 <= 3 . 10^12`,
  `30000 >= 28000`, and the two bookkeeping identities
  `1/2 + 4(1/8) = 1`, `1/2 + 2(1/4) = 1`;
- [C] the propagation lemma at the small analogue `k = 1,2,3` by exhaustive
  search over all words (`q = 2, L <= 10`; `q = 3, L <= 8`), plus the two
  sharpness counterexamples: dropping the `(k+2)`-mer support hypothesis
  gives `S = AACACC`, `g = AACCAC`, `L = 6`; dropping the distinctness of
  `g`'s `(k+1)`-windows gives `S = AAACAACC`, `g = AAACCAAC`, `L = 8`;
- [D] `9`-mers distinct implies `10`-mers distinct; `all10 distinct` is
  equivalent to "every repeated `9`-mer has distinct successor letters" on
  small words; the literal example `A^9 C A^9 G` is primitive, has a repeated
  `9`-mer and all `10`-windows distinct;
- [E] the prefer-max de Bruijn sequence of order 10 at `L = 4^10`: length,
  every `10`-mer once, every `9`-mer four times, primitivity, uniform letter
  counts `4^9`, `W(a) = 4((21/20)^9 - 1) > 1/20` computed exactly, the
  `R1mult` failure at `A^8`, and runs `<= 10 < ceil(L/8)`;
- [F] the run-swap pair on a grid with all runs `>= 10`: equal `9`- and
  `10`-mer spectra, not rotations, both primitive, both with repeated
  `10`-mers; at `x = z` the words are rotations.

Recorded output 2026-12-13:

```
[ok] [A] 26 checks
[ok] [B] 302 checks
[ok] [C] 10 checks
[ok] [D] 7010 checks
[ok] [E] 12 checks
[ok] [F] 22 checks
OK: all x10-resrep checks passed (7382 checks)
```

## Ledger

- **Question.** The packet's Goal A/B/C for the `X10'` remainder
  `RES \ H_R1 \ H_T` at `B = L` (#506 milestone 2, exactly `eps = 1/20`,
  estimator blind to `h` and `B`, time `O(nL)`, `N_A <= C N*` uniformly):
  give an `O(nL)` branch that is `(P-complete)` at `C N*` and slice
  `(P-sound)` on a large explicit subfamily of the remainder, with constants
  and a precise remainder; or an exact obstruction for a stated method class.
- **Result.** **Goal B.** The home class `H_2` (all `10`-windows distinct,
  `H_T subset H_2`) is closed by the whole-read `10`/`11`-mer branch
  `out14`: `(P-complete)` at `c = 3x10^12` (Theorem A14) and unconditional
  slice `(P-sound)` at `C0 = 3x10^12` for every length-`L` truth (Theorem S14),
  in `O(nL)` worst case. The exact remainder is reduced to
  `R_11 = {S in RES \ H_R1 : some 10-window repeats}` (Theorem R14), and
  `H_2` meets the remainder (de Bruijn order 10 at `L = 4^10`, Proposition
  N14). Goal A on all of the remainder is not proved.
- **Epistemic class.** Analytical research note, not yet independently
  audited. Theorems V14, A14, S14, R14, Lemmas K14, K14', 4.1, 4.2, M14 and
  Proposition N14 are proofs here from the labelled audited imports of
  Section 1. Finite checks are exact computations, evidence only.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; single-strand
  oriented uniform-start common-length reads; `N*` as in composition3;
  Definition P/V; the imported audited statements of Section 1.1 at their
  scopes; for N14 the class readings recorded in Section 6.
- **Evidence.** Proofs in Sections 3-6; verifier [A]-[F] of Section 9
  (constants, propagation lemma and its sharpness, `H_2`/`H_T` relations,
  the de Bruijn order-10 instance, the run-swap pair).
- **Failed approaches.** Spectrum-only decoding of `RES \ H_R1` (O13 of
  x10-res-506.md); transition-only decoding of the remainder (Lemma 6.1 and
  Proposition 6.3); the naive matching-support argument (false at the
  `4`-edge analogue, repaired by the `11`-mer support check); `(P-sound)`
  without the distinctness check on `g` (counterexample in verifier [C]);
  levels `k >= 14` of the same branch (mean `(19/20)^k < 1/2`).
- **Recommended next packet.** Decode `R_11`: multi-lag or exact long-match
  whole-read statistics on words with repeated `10`-mers, where both the `9`-
  and `10`-mer spectra are provably insufficient; or the higher-level branch
  of Conjecture 8.1 (`k <= 13`). A re-audit of this note is the other option.
- **Branch and commit.** Branch `research/506-s50-resrep-20261213`, based on
  `origin/optimal-noisy` at `c2e048e4`. Only
  `docs/research/x10-resrep-506.md` and
  `docs/research/verify_506_x10_resrep.py` are added by this packet (signed
  commits, no merge into `main`, no GitHub post).

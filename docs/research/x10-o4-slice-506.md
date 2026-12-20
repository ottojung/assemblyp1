# The `RES \ H_R1` slice piece: the excess bound, the `E = 1` class, and the exact pair-statistics collision that blocks `(H-List)`-only separation (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **research note; partial and unaudited.** It restates the piece exactly
from the merged record (Section 1), proves a candidate bound for non-`R1`
spectra (Lemma 4.1), proves that the exact `10`-mer multiset determines the
word when its excess is `E <= 1` (Theorem 3.4), and proves an exact collision:
two primitive words of `RES \ H_R1` with identical `9`-mer spectra, identical
`10`-mer multisets and identical labelled pair counts at **every** lag, in
distinct rotation classes (Theorem 5.1). It also fixes the certificate
interface (tag `22`, Section 6) and states what remains exactly (Section 7).
It is **not** a closure of E22: no `O(nL)` decoder of the whole piece
`RES \ H_R1` is proved, and O4 stays **OPEN**. Not Lean-checked. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered. No
general lower bound and no milestone completion is claimed.

Session 50, 2026-12-19/20, branch `research/506-s50-o4slice-20261219`, based on
`origin/optimal-noisy` (`880ac1be`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output). This packet works in the slice `B = L` (`h = L`) and touches only the
`B = L` decoder remainder E22 of leaf O4.

Companion exact verifier:
[verify_506_x10_o4_slice.py](verify_506_x10_o4_slice.py) (standard library
only; exact integers and `fractions.Fraction`; no randomness; no floating
point in any decision; `--mutations` runs semantic mutations and `--long`
enables the slower exhaustive blocks).

Labels: **proved here** (argument from the literal read law and the labelled
audited imports), **imported audited** (proved in a named merged note with an
independent audit PASS at that scope, with its repairs in force), **verified
finite** (exact bounded computation; evidence only for the displayed
instances), **open**, **conjecture** (labelled; none is used as a premise).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`L >= 2`, `u >= 3` an integer, `b = ceil(log2 L)`, and `C_506`, `N*`,
Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2,
3.2 (imported audited). At `B = L` every truth has `h = L`, so
`C_506(L) = H_10(L)` is the set of primitive length-`L` words (I-SPEC).

* **The piece, exactly (Section 1, imported).** `RES \ H_R1` is the first
  piece of the audited display
  `H_10 \ VC = (RES \ H_R1) u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)) u (NP1-home \ VC)`
  ([x10-decoder-506.md](x10-decoder-506.md) Section 6.2). It splits exactly as
  `RES \ H_R1 = H_T u R_res` ([x10-res-506.md](x10-res-506.md) Section 7,
  imported audited): `H_T` (9-mer-singleton) is closed by tag `13`;
  `R_res` (some repeated `9`-mer) is **OPEN**. O4 is **OPEN**.
* **The excess bound (Lemma 4.1; proved here).** Let `S` be primitive and
  `E := L - |supp D_9(S)|` (the 9-mer excess, exactly readable from the audited
  front end). The rotation classes with the same `10`-mer multiset `T` as `S`
  number at most `E! 2^E`. Consequences: `E = 0` is the functional case (one
  class), `E = O(1)` gives `O(1)` candidates, and
  `E = O(log L / log log L)` gives `L^{O(1)}` candidates. Since
  `|supp T| >= |supp D_9|`, the 10-mer excess `E(T) = L - |supp T|` is at
  most `E`.
* **The `E = 1` class (Theorem 3.4; proved here).** If `E <= 1` then the
  `10`-mer multiset determines `S` up to rotation: exactly one rotation class
  has the `10`-mer multiset `T_S`. Together with `E = 0` this decodes
  `H_{E<=1} = {S in H_10 : L - |supp D_9(S)| <= 1}` at the spectrum level, a
  class strictly containing `H_T`.
* **The front end (Lemmas 3.1, 3.2; proved here modulo (I-BERN), (I-LN2)).**
  At `E <= 1` (so `E(T_S) <= 1`) the whole-read `10`-mer counts classify every
  `10`-mer exactly: the support by the threshold `n/2`, the doubled window by
  the threshold `11n/10`. The false-window mean is at most
  `Q1 = 1 - (19/20)^10 + (19/20)^9/60 = 1581186115547/3840000000000 < 1/2`
  (exact), the smallest true single-window mean is at least
  `p = (19/20)^10 = 6131066257801/10240000000000 > 1/2`, and
  `p + Q1 < 11/10 < 2p` (exact), so the thresholds `n/2` and `11n/10`
  classify every `10`-mer.
* **The collision (Theorem 5.1; proved here, membership verified finite).**
  For every `L >= 2000` put `C` at `P = {0,100,400,600}` and `G` at
  `P + 50` in `S`, and `C` at `P' = {0,200,500,600}` and `G` at `P' + 50` in
  `S'`, and `A` elsewhere. Then `S` and `S'` are primitive, in distinct
  rotation classes, and have identical cyclic `9`-mer spectra, identical
  `10`-mer multisets, and identical labelled pair counts `N_d(a,c)` for
  **every** ordered pair and **every** lag `d`. At `L = 2000` both lie in
  `RES \ H_R1` (exact membership in verifier [D]). Consequently no method
  whose data are the `9`-mer spectrum, the `10`-mer multiset and the pair
  counts at any set of lags can be `(P-complete)` on `RES \ H_R1`: it cannot
  output a rotation of both `S` and `S'`.
* **Separation cost (Lemma 4.2; proved here).** With `M` candidates and `K`
  lags of separation, comparing exact counts costs `Theta(M K L)` after the
  `O(nL)` front ends. At the sample scale `n = O(L polylog L)` at which these
  branches are scheduled this is `O(nL)` for `M K = O(L polylog L)` (repair
  R-O4SL-2), so `M = O(1)` is sufficient: the route's target is `(H-List)`
  (at a lister size within that budget) **plus** a separating family of
  `O(1)` tests that is not pair-only (Theorem 5.1).
* **The certificate interface (Section 6; proved here).** Tag `22` with
  acceptance predicate `check_22` (candidate consistency + exact recomputed
  statistics + a uniqueness check over the capped candidate list) is
  deterministic `O(nL)`; a branch `out22` at tag `22` is slice `(P-sound)` on
  `{E(T_S) <= 1}` (up to the front-end and pair good events, because the
  truth is then always a candidate; the general `H_10` clause is **OPEN**,
  repair R-O4SL-3) and `(P-complete)` on the subclass where a fixed `O(1)`
  family separates the candidate list and the enumeration completes.
* **What remains (Section 7).** A separating `O(1)` family that separates the
  candidate list for every `S in RES \ H_R1` (pair-only is impossible,
  Theorem 5.1), an `O(nL)` enumeration of the list at the yardstick scale
  (Lemma 4.1 gives it for `E = O(1)`), and the full `(P-sound)` for `B > L`
  (E22 item 4, O5). `(H-List)` with `M = O(1)` alone does not close the piece.

## 1. The piece, exactly

This section quotes the merged record and proves nothing. Everything is at
`B = L`, `L >= 400` (the `L < 400` part is the `SHORT` tag `10`).

**E22.** The gap-map entry reads ([m2-gap-map-506.md](m2-gap-map-506.md)
Section 2.1): `NODE: X10' decoder remainder`, `LABEL: OPEN`,
`NOTE: [x10-decoder-506.md](x10-decoder-506.md) §7. What remains of X10', exactly`,
`STATUS: <<After Sections 4-6, X10' (both clauses on the full H_10) is open with
the following exact remaining content at L>=400.>>` It is not closed here.

**The audited display (imported).** With `H_10`, `A_dag`,
`COVER_anchor = (H_V u H_ACAG^bal) u NP1-home`,
`SUPERLIN = SING u C2odd u C3neq u REFL` (recorded readings for the last
three), `RES = H_10 \ [COVER_anchor u SUPERLIN u A_dag]`,
`H_R1 = {S in H_10 : R1mult(G9(D(S)))}` (multiplicity reading),
`VC = (H_V u H_ACAG^bal) u A_dag u H_R1`, for `L >= 400`:

```
H_10 \ VC = (RES \ H_R1)
          u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1))
          u (NP1-home \ VC)                (disjoint union).
```

**The split of the first piece (imported).** [x10-res-506.md](x10-res-506.md)
Section 7 (audited PASS with repairs F1-F15) proves, for `L >= 400`,

```
RES \ H_R1 = H_T u (RES \ H_R1 \ H_T),
```

where `H_T` is the set of 9-mer-singleton words of `RES \ H_R1` (all cyclic
9-windows distinct), closed there by the whole-read transition decoder
`out13` (tag `13`) with `(P-complete)` at `c = 3x10^12` and unconditional
slice `(P-sound)` at `C0 = 3x10^12`, and `RES \ H_R1 \ H_T = R_res` is exactly
the set of words of `RES \ H_R1` with some repeated `9`-mer. This packet works
on `R_res` (Section 7 says exactly what remains).

**What each piece needs (x10-decoder Section 7, imported).** (1) slice
`(P-complete)` plus a slice certificate on `RES \ H_R1`; (2) the same on
`(SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)`; (3) a slice certificate on
`NP1-home \ VC`; (4) full `(P-sound)` (`B > L`) for every new slice branch
(the guard half for `|S| > L` is `Psi_long`, E20 audited; the slice half is
O5, E23, **OPEN**).

## 2. Setting, imports and notation

Throughout, `alpha = 1/60`, `beta = 14/15` (so `K(s,a) = alpha + beta 1[s = a]`),
`delta = 2^-u` unless stated, and the estimator receives `(n, L, delta)` and
the reads, never `h` or `B`. A read is a linear word `Y` of length `L`; for a
truth `S` of length `h = L` the start is uniform in `Z_L` and the substitutions
are independent given the start.

For a circular word `S` of length `L`: `m_a(S)` is the multiplicity of letter
`a`; `N_d(a,c;S) = #{p in Z_L : S_p = a, S_{p+d} = c}`; for a `10`-mer `U`,
`D10(U)` is its cyclic multiplicity; `T` is the multiset `{D10(U)}` of `10`-mer
multiplicities and `E(T) = L - |supp T| = sum_U (D10(U) - 1)` its `10`-mer
excess; the **excess** used below is `E := L - |supp D_9(S)|`, the `9`-mer
excess, and `E(T) <= E` because distinct `9`-mers have distinct `10`-mer
prefixes. `G10(T)` is the directed multigraph with vertices the `9`-mers of
`supp T` and, for every `10`-mer `U = e f[8]` with multiplicity `m`, `m` edges
`e -> f`; its out-degree at `e` is `D_9(e)`. A **rotation class** is a cyclic
word up to rotation; `[S]` is the class of `S`.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P (both clauses), Definition V, `C_506`, `H_10`, `N*`, monotonicity of `N*` in `B` | composition3 Sections 1, 1.2, 3.2 + [audit](composition3-audit-506.md) | imported audited |
| (I-SPEC) | at `h = L`, `C_506(L) = H_10(L)` = primitive length-`L` words | composition3 Section 1.1 | imported audited |
| (I-YARD) | `10^-8 L(t+ln L) <= N*(L,L,delta)`, `t = log2(1/delta)` | composition3 `X5(3)` | imported audited |
| (I-FE) | exact cyclic 9-mer counts at exponent `v` for `n >= 14000 L(v+ln L)`, `O(nL)` work | [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) Theorem A1 + audit; [full-read-dispatch-506.md](full-read-dispatch-506.md) Theorem 2.1 | imported audited |
| (I-BERN) | one-sided Bernstein: for iid `X_t`, mean `mu`, variance `sigma^2`, `X_t - mu <= b`: `P[sum (X_t-mu) >= n tau] <= exp(-n tau^2/(2(sigma^2 + b tau/3)))` | [x10-shiftmass-506.md](x10-shiftmass-506.md) Section 1 + audit | imported audited (form) |
| (I-LN2) | `2/3 < ln 2 < 7/10` | x10-shiftmass verifier [A], re-audited PASS | imported audited |
| (I-DEF) | `H_10`, `SING`, `SUPERLIN`, `A_dag`, `H_V`, `H_ACAG^bal`, `H_R1`, `R1mult`, `NP1-home` | [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Sections 2, 5.2 + [reaudit](full-read-bl-anchor-reaudit-506.md); x10-decoder Section 2 | imported audited |
| (I-RES) | `RES \ H_R1 = H_T u R_res`; `out13` at tag `13` `(P-complete)` on `H_T` at `3x10^12 N*` and slice `(P-sound)` at `3x10^12` | [x10-res-506.md](x10-res-506.md) Theorems R13-C, R13-S, Section 7 + [audit](x10-res-audit-506.md) | imported audited |
| (I-TRANS) | whole-read `10`-mer counting is `O(nL)`; the threshold event of `out13` (G2/G3) holds at `n >= T(u,L)` | x10-res Section 4.1 and Theorem R13-C proof | imported audited |
| (I-DEC) | `D(L)` lag convention `1000` for `2000 <= L < 4000`, `2000` for `L >= 4000`; pair variance `<= 1002/L` | [x10-o4-next-506.md](x10-o4-next-506.md) Definition 3.1, Lemma 4.1 + [audit](x10-o4-next-review-506.md) | imported audited |
| (I-REG) | tag registry `0`-`20` registered, `21` registered by [x10-o4-dec-506.md](x10-o4-dec-506.md) | x10-o4-reg (I-REG) row; x10-o4-dec Section 8 | imported audited / unaudited as noted |
| (I-ENV) | shared verifier envelope and core; extension tags keep saturated header caps before payload | [shared-verify-composition-506.md](shared-verify-composition-506.md) Section 2 + [audit](shared-verify-composition-audit-506.md) | imported audited |

No unaudited statement is used as a premise. The read law and the front ends
are imported audited; the new content is Sections 3-6.

## 3. The `E <= 1` class: front end and uniqueness

### 3.1 The false-window mean at `E <= 1`

**Lemma 3.1 (proved here modulo (I-DEF), the literal read law).** *Let
`S in H_10`, `E(T_S) <= 1`, and let `U` be a `10`-mer that is not a cyclic
window of `S`. Write `W*` for the unique repeated `10`-mer if `E(T_S) = 1`.
Then*

```
mu(U) := sum_{W in windows} K(U,W)  <=  (1 - (19/20)^10) + (19/20)^9 (1/60)
       =  Q1  <  1/2,
```

*and if `U` is a window with multiplicity `m in {1,2}` then
`mu(U) >= m (19/20)^10`.*

*Proof.* The windows of `S` are `L` positions, `L-1` distinct `10`-mers plus
`W*` once more (or `L` distinct). For `U` not a window, `K(U,W)` depends only
on the Hamming distance `d(U,W)`, and among distinct `10`-mers at distance `d`
from `U` there are at most `C(10,d) 3^d`. Hence the sum over the distinct
windows is at most `sum_{d>=1} C(10,d) 3^d (19/20)^{10-d}(1/60)^d =
(19/20 + 3/60)^10 - (19/20)^10 = 1 - (19/20)^10`, and the extra copy of `W*`
contributes at most `(19/20)^9 (1/60)` (at distance at least `1` since
`U != W*`, maximized at distance `1`). The lower bound is `m K(U,U)`. The
exact value `Q1 = 1581186115547/3840000000000` is pinned in verifier [A];
`Q1 < 1/2` by the exact rational comparison there. `[]`

This is the distinct-window argument of [x10-res-506.md](x10-res-506.md)
Lemma 5.1 with one repeated window; the hypothesis "pairwise distinct windows"
there is replaced by "at most one repeat", which is what `E <= 1` gives. The
counterexample of that note's Remark 5.1a (`S = A^40`, `U = C A^9`, many
repeats) does not apply at `E <= 1`.

### 3.2 The front end

**Lemma 3.2 (proved here modulo (I-BERN), (I-LN2), (I-TRANS)).** *Let
`L >= 11`, `u >= 3` and `n >= T22(u,L) := 14000 L (u+2) + 9800 L b`. For every
`S in H_10` with `E(T_S) <= 1`, with probability at least `1 - 2^-u` (over
the reads) the whole-read `10`-mer averages `N(U)` satisfy*

```
supp T  = { U : 2 N(U) >= n },   { U : N(U) >= (11/10) n } = { U : D10(U) = 2 }.
```

*Proof.* For one `10`-mer `U`, `N(U)` is the average of `n` iid per-read
normalized counts `X_i in [0,L]` (the count divided by the `L-9` start
positions), and `E X_i = mu(U)` with `mu` of Lemma 3.1. `Var(X_i) <=
L E[X_i]` (a count of at most `L` window positions). Bernstein (I-BERN) with
`tau = theta - mu_hi` on the upper side and `tau = mu_lo - theta` on the lower
side gives per-`U` failure `exp(-(n/L) g)` with
`g = tau^2/(2 mu + (2/3) tau)` at the relevant `mu`; the four values are
computed exactly in verifier [A] and all exceed `1/280`:
`g >= 1/280` for (false, `1/2`), (`m=1`, `1/2`), (`m=1`, `11/10`) and
(`m=2`, `11/10`), since `Q1 < 1/2`, `p > 1/2`, `p + Q1 < 11/10` and
`2p > 11/10`. At `n = T22` we have
`(n/L) g >= (14000(u+2) + 9800 ln L)/280 = 50(u+2) + 35 ln L`, and the union
over at most `4^10` windows is at most
`4^10 exp(-50(u+2) - 35 ln L) <= 2^{-(u+1)}` because `4^10 e^{-100} <= 1` and
`e^{-50} <= 2^{-2}` (verifier [A]). `[]`

> **Repair R-O4SL-5 (2026-12-20, audit).** The target displayed
> `E X_i = mu(U) L`; with `N` the average of the normalized counts the mean is
> `mu(U)` (the raw count has mean `(L-9) mu(U)`). The bounds `X_i in [0,L]`
> and `Var(X_i) <= L E[X_i]` remain valid, so the Bernstein exponent and
> every conclusion are unchanged.

The multiplicity classification uses only exact integer threshold comparisons of `N(U)` against `n` and `11n/10`; the estimator is deterministic given the reads. Note `E <= 1` is a property of the truth, not something the branch must know: the branch simply classifies and then works with whatever `T'` is consistent.

### 3.3 Uniqueness at `E = 1`

**Lemma 3.3 (proved here).** *Let `G` be a strongly connected Eulerian directed
multigraph with out-degrees `d_v` and `E = sum_v (d_v - 1) = 1`. Then `G` has
exactly one Euler circuit up to cyclic rotation.*

*Proof.* Exactly one vertex `t` has `d_t = 2` and all others have `d_v = 1`
(`sum (d_v - 1) = 1`). Fix an edge `e` whose tail is `t` (`t` has out-degree
`2`, so one exists). By the BEST theorem the number of Euler circuits
starting with `e` is `t_w(G) prod_v (d_v - 1)!` for the root `w` of `t_w`,
the tail of `e`, where `t_w` is the number of in-arborescences toward `w`.
The factorial product is `1` and here `w = t`: every vertex `v != t` has
out-degree `1`, so its tree out-edge is forced, and the chosen edges form an
arborescence toward `t` (every vertex reaches `t` by strong connectivity, and
the forced paths have no choice). Hence `t_t = 1` and exactly one Euler
circuit starts with `e`. Every rotation class contains such a circuit
(rotate it to `e`), so there is exactly one class. `[]`

> **Repair R-O4SL-4 (2026-12-20, audit).** The target wrote "Let `e` be any
> edge" and then "Choose `w = t`", but the BEST root is the tail of `e` and
> is not freely choosable. Fixing `e` with tail `t` makes the argument
> literal; the conclusion is unchanged (the audit verifier confirms
> `t_w = 1` at every root for all `18` small `E = 1` graphs).

**Theorem 3.4 (proved here).** *Let `S` be primitive with `E <= 1` and
`L >= 11`. Then `T_S` determines `S` up to rotation: `[S]` is the unique
rotation class whose `10`-mer multiset is `T_S`.*

*Proof.* `G10(T_S)` has out-degrees `d_v = D_9(v)` and `sum_v (d_v - 1) = E`.
For `E = 0`, every `d_v = 1`: the support is a single directed cycle (strong
connectivity), and the Euler circuit is the cycle: one class. For `E = 1`,
Lemma 3.3. `[]`

*Remark.* `{E <= 1}` strictly contains `H_T` (which is `{E = 0}` restricted to
`RES \ H_R1`), and it is not contained in `H_R1`: `E = 1` words can be `R1`
for instance when the repeated `10`-mer is a constant one, and can be non-`R1`
otherwise. The statement here is a spectrum-level statement on `H_10`,
independent of `RES`; its intersection with the piece is discussed in
Section 7.

## 4. Candidate generation and the cost of separation

### 4.1 The BEST bound

**Lemma 4.1 (proved here).** *Let `S` be primitive, `T = T_S`,
`E = L - |supp D_9(S)|`, and let `C(T)` be the set of rotation classes with
`10`-mer multiset `T`. Then*

```
|C(T)| <= t_w(G10(T)) prod_v (d_v - 1)! <= E! 2^E .
```

*In particular `E = 0` gives one class, `E = 1` one class (Lemma 3.3), and in
general `|C(T)| <= E! 2^E`.*

*Proof.* The support of `G10(T)` is strongly connected (the word `S` is a
closed walk using every edge) and Eulerian, with `d_v` the out-degree of
vertex `v` and `sum_v (d_v - 1) = L - |supp D_9(S)| = E`. Each rotation class
contains at least one Euler circuit starting with a fixed edge `e`, and BEST
counts those as `t_w prod (d_v - 1)!`. Since `prod_{v != w} indeg(v) =
prod_{v != w} d_v` bounds the number of choices of one in-edge per non-root
vertex, `t_w <= prod_v d_v`. `prod_v (d_v - 1)! <= E!` because
`(a+b)! >= a! b!` (superadditivity over the `E` excess units), and
`prod_v d_v <= 2^E`: writing `d_v = 1 + e_v` with `sum e_v = E`,
`prod (1+e_v) <= 2^{sum e_v}` by `1+x <= 2^x`. `[]`

*Remark 4.1a.* The bound is an upper bound, checked exhaustively at small
lengths in verifier [B]; no tightness is claimed. For `E = 0` it is attained
(`|C| = 1`), and for `E = 1` too (Lemma 3.3). The `E!` factor is what makes
the enumeration exponential for large `E` even when `prod d_v` is small.

### 4.2 Separation cost

**Lemma 4.2 (proved here).** *After the `O(nL)` front ends, comparing a
candidate `g` against the exact estimates at one lag costs `O(L)`
(computing `N_d(g)` is a sum of `L` terms), and no sharing between distinct
candidates is proved here. Hence testing `M` candidates at `K` lags costs
`O(M K L)`, and this is `O(nL)` on every input with `n >= L` only if
`M K = O(n)`. If the branch is to be `O(nL)` at a sample size
`n = O(L polylog L)`, this forces `M K = O(L polylog L)`, so `M = O(1)` is
sufficient but not necessary: `K = O(1)` allows `M` up to `O(L polylog L)`.*

*Proof.* One lag-`d` pair count is `L` additions; a plausible sharing would
have to compute all `M` candidates' counts from the common `10`-mer multiset
in less than `Omega(L)` per candidate, which is not proved. The last
sentence substitutes `n = O(L polylog L)`. `[]`

> **Repair R-O4SL-2 (2026-12-20, audit).** The target wrote that
> `n = O(L polylog L)` forces `M K = O(polylog L)`, "essentially
> `M = O(1)`". Dividing `O(M K L) = O(nL)` by `L` gives `M K = O(n)`, and
> `n = O(L polylog L)` gives `M K = O(L polylog L)`, not `O(polylog L)`.
> The `M = O(1)` case is sufficient; the statement that it is forced was
> wrong. Consequently the `(H-List)` route is not excluded by the
> separation cost when its lister keeps `M = O(L polylog L)` (it promises
> only some polynomial `M`); what remains against it is the pair-only
> obstruction (Theorem 5.1) and the need for a non-pair separating family.

*Remark.* This is the `T_sep = O(M 4^9 L^9)` obstruction of the merged decoder
route in its sharp form: even with a polynomial lister (`(H-List)`), `O(nL)`
at the yardstick needs `M K = O(n)`, i.e. `M = O(L polylog L)` at `K = O(1)`
(repair R-O4SL-2), not necessarily `M = O(1)`.

## 5. The collision: pair statistics do not separate the piece

**Theorem 5.1 (statistics equality proved here; membership verified finite).**
*Let `L >= 2000`, `P = {0,100,400,600}`, `P' = {0,200,500,600}`, `delta = 50`,
`S` with `C` at `P`, `G` at `P + delta` and `A` elsewhere, `S'` with `C` at
`P'`, `G` at `P' + delta` and `A` elsewhere. Then*

1. `S` and `S'` are primitive and `[S] != [S']`;
2. `D_9(S) = D_9(S')` and `D_10(S) = D_10(S')` (as multisets);
3. `N_d(a,c; S) = N_d(a,c; S')` for every ordered pair `(a,c)` and every
   `1 <= d < L`;
4. at `L = 2000` both `S` and `S'` lie in `RES \ H_R1` (and at `L = 1000`
   the statistics equality of items 2-3 is re-verified; the exclusions are
   re-checked in the audit verifier, not in the companion verifier).

*Proof.* (1) `S` has period `p` only if the `C`-set `P` is invariant under
`+p` and the `G`-set `P + delta` too; `P` has no nonzero period on `Z_L` for
`L > 1200` (its difference set is contained in `100 Z` and no `p` with
`P + p = P` exists; verifier [D] checks primitivity at the displayed `L`). The
classes differ because the labelled `C`-sets differ and any rotation
mapping `S` to `S'` maps `C`-positions to `C`-positions.
(2) Every marker is at cyclic distance at least `50 > 9` from every other, so
the `9`-windows are: `A^9` (`L - 72` times), and for each marker letter `x`
and each `j = 0..8` the window `A^j x A^{8-j}` exactly once per marker of
letter `x`; the window multiset therefore depends only on `L` and the marker
counts `(4,4)`, which agree. The `10`-windows are analogous
(`A^10` and `A^j x A^{9-j}`, `j = 0..9`).
(3) For `d` not a difference of `P` or `P'`: `N_d(C,C) = 0` both; in general
`N_d(C,C) = #{p in P : p + d in P} = D_P(d)` and `D_P = D_{P'}` because
`P` and `P'` have the same unordered difference multiset
`{100,300,200,600,500,400}` (each of `+-100, +-200, +-300, +-400, +-500,
+-600` once; verifier [D]). Also `N_d(G,G) = D_P(d)`,
`N_d(C,G) = D_P(d - delta)` and `N_d(G,C) = D_P(d + delta)` (`delta` is not a
difference of `P`, so `C`- and `G`-positions are disjoint), `N_d(C,A) = 4 - D_P(d) - D_P(d-delta)`,
`N_d(A,C) = 4 - D_P(d) - D_P(d+delta)`, `N_d(G,A) = 4 - D_P(d) - D_P(d+delta)`,
`N_d(A,G) = 4 - D_P(d) - D_P(d-delta)`, and `N_d(A,A)` is determined by the
total. Everything is a function of `D_P` alone, which agrees.
(4) verifier [D] checks at `L = 2000` for both `S` and `S'`: letter counts
`(L-8,4,4,0)` (no multiplicity `1,2,3`, so not `SING`, `C2odd` or `C3neq`),
non-`R1` (vertex `A^8` has non-loop out-multiplicity `8`; hence not `H_V`,
whose `L >= 100` part lies in `R1`), not pair-equivalent to its reversal (so
not in the reflection-mate family under the reading `[rev S] in P(S)`), not
`H_ACAG^bal` (four `G`-runs of length `1`, not the four-block form), not
`NP1-home` (fold defect `16` at every divisor `q <= sqrt(L/ln L)`, as the
checked divisors go up to the superset bound `sqrt(L/2)`), not `A_dag` (no
unique `9`-mer exists), and `S in H_10` (primitive). `[]`

> **Repair R-O4SL-1 (2026-12-20, audit).** The displayed line
> `N_d(C,G) = N_d(G,C) = D_P(d - delta)` was wrong for `N_d(G,C)`: with
> `G` at `P + delta`, `N_d(G,C) = #{p in P : p + d in P} = D_P(d + delta)`
> (the audit verifier
> [verify_506_x10_o4_slice_audit.py](verify_506_x10_o4_slice_audit.py)
> checks both formulas, and every other pair formula, against the literal
> counts at every lag). The conclusion of item (3) is
> unchanged: both are functions of `D_P` alone, and `D_P = D_{P'}`.

> **Repair R-O4SL-6 (2026-12-20, audit).** Item 4 said the `L = 1000`
> non-`R1`/`SING`/`C2odd`/`C3neq` exclusions are re-verified by the companion
> verifier; that verifier checks only the statistics equality and the
> distinct classes there. The sentence is narrowed; the exclusions at
> `L = 1000` are checked in the audit verifier
> [verify_506_x10_o4_slice_audit.py](verify_506_x10_o4_slice_audit.py).

*Remark 5.1a.* The pair `S, S'` is *not* a reflection mate: the reversal of
`S` has different pair counts at lag `50` (verifier [D]). It is also not a
rotation of `S'`.

*Remark 5.1b (why this is not `(H-List)`-refuting).* The pair class of `S`
contains `[S']`, so `M >= 2`, but nothing here shows `M` grows: `(H-List)`
with `M = O(1)` is not refuted. What is refuted is that pair data of *any*
number of lags can separate the pair class: the separation must use a
statistic of order at least `3`. At offsets `(100,400)` the triple
`(C,C,C)` has count `1` in `S` and `0` in `S'` (verifier [E]).

## 6. The certificate interface (tag `22`) and `VERIFY_u`

**Definition 6.1 (payload).** `C22 = (22, g, c, payload)` where `c` is the
sparse length-`L` window multiset of `g` (the shared core) and `payload` is
`(P_D, P_T, Lambda, (Q_lambda)_{lambda in Lambda})`: sparse `9`-mer counts
`P_D`, sparse `10`-mer multiplicities `P_T`, a lag list `Lambda` of size
`K = O(1)` with `Lambda` a subset of `{10, ..., L-1}`, and exact integer pair
count matrices `Q_lambda` at lag `lambda` for the candidate.

**Definition 6.2 (acceptance predicate `check_22`).** After the shared
envelope and core checks (I-ENV), reject unless:

1. caps first: `L >= 400`, `|g| = L`, payload sparse within the shared field
   caps, `|Lambda| = K`, entries in `[10, L-1]`, each `Q_lambda` a list of
   distinct `(a,c,count)` with `count >= 0` and total `L`;
2. recompute `Dhat` (I-FE at exponent `u+1`) and the whole-read `10`-mer
   averages `N(U)`; expand `P_D` and compare exactly; classify the `10`-mer
   support and multiplicities by the thresholds of Lemma 3.2 and compare with
   `P_T`;
3. check `g` is primitive and its cyclic `9`-mer counts equal `P_D` and its
   `10`-mer multiset equals `P_T` (so `g` is an Euler circuit of `G10(P_T)`);
4. recompute the exact pair counts of `g` at each `lambda in Lambda` and
   compare with `Q_lambda` exactly; recompute the estimated pair averages from
   the reads and check each `Q_lambda` entry is within the tolerance
   `tau_P = 98/(225 L)` of its mean formula (the (I-MEAN) law, imported);
5. enumerate the rotation classes with `10`-mer multiset `P_T` in a fixed
   order, aborting (reject) after `W_max = 48001 nL` edge steps; reject unless
   exactly one class matches all `Q_lambda`, and it is `[g]`.

**Theorem 6.1 (proved here modulo (I-ENV), (I-FE), (I-MEAN), (I-DEC)).**
*`check_22` is fixed, deterministic, length-blind and worst-case `O(nL)`. A
branch `out22` that emits only payloads passing `check_22` is slice
`(P-sound)` on the class `{S in C_506 : |S| = L, E(T_S) <= 1}`: for every such
`S` and every `n >= 3x10^12 N*(L,L,2^-u)` the probability that it emits a
verified `(g,C22)` with `g` not a rotation of `S` is at most `2^-u`. It is
`(P-complete)` on every subclass of `H_10` on which the estimated statistics
are exact, `Lambda` separates the candidate list, and the enumeration of
step 5 completes (`|C(P_T)| L <= W_max`), with `N_q <= 3x10^12 N*`.*

*Proof.* Work: step 2 is one front end plus `O(nL)` counting; step 3 is
`O(L^2) = O(nL)` (each candidate word `g` costs `O(L^2)` for its spectrum,
absorbed since `n >= L`); step 4 is `O(K L)` per candidate plus one `O(nL)`
estimate; step 5
is bounded by `W_max` plus `O(M K L)`. `(P-sound)`: on the front-end good
event and the pair good event, `P_T = T_S` (this is Lemma 3.2, which needs
`E(T_S) <= 1`) and the `Q_lambda` are exact
counts of `S`. `S` is always in the enumerated list (its `10`-mer multiset is
`P_T`), and it matches every `Q_lambda` (its own pair counts equal the
estimates). If `[g]` is the unique match, `[g] = [S]`. The failure events are
those of Lemmas 3.2 and of the pair front end at exponent `u+1`; their
probabilities sum to at most `2^-u` at the stated scale. `(P-complete)`:
`S` is in the list and is the unique match by the separation hypothesis, the
enumeration completes by hypothesis, and `check_22` accepts. `[]`

> **Repair R-O4SL-3 (2026-12-20, audit).** The target stated `(P-sound)` for
> every `S in C_506` with `|S| = L`, but its proof uses `P_T = T_S`, which is
> Lemma 3.2 and is proved only under `E(T_S) <= 1`. For general `S` the
> threshold classification is false: at `L = 2000`, `S = A^{1999}C` and the
> non-window `U = A^9 G` have mean `80315269620889/3840000000000 > 1/2`
> (exact in the audit verifier), so `U` enters the classified support while
> `D10(U) = 0`. The `(P-sound)` clause is narrowed to `E(T_S) <= 1`; the
> general clause stays **OPEN**. The `(P-complete)` clause also needs the
> step-5 enumeration not to abort, which the target's proof did not state;
> it is added as a hypothesis (for `E = O(1)` candidates it holds at the
> gate, since `E! 2^E L = O(1) n L <= W_max`).

Tag `22` is free: the merged registry lists `0`-`20` and the tag-`21`
registration of [x10-o4-dec-506.md](x10-o4-dec-506.md) (unaudited). No merged
note registers `22` (verifier [F] scans the registry line).

## 7. What remains, exactly

1. **A separating `O(1)` family.** For every `S in RES \ H_R1`, an explicit
   fixed-size set of statistics (order and offsets, e.g. ordered triple counts
   at candidate-derived offsets) that separates every pair of distinct
   rotation classes in `C(T_S)`. Theorem 5.1 proves that pair statistics of
   any lags cannot serve. At the yardstick scale the family must have size
   `O(1)` and each member must be estimable in `O(nL)` and comparable per
   candidate in `O(L)` (Lemma 4.2).
2. **An `O(nL)` candidate enumeration at the yardstick.** Lemma 4.1 gives it
   for `E = O(1)` (`E! 2^E` candidates) and Theorem 3.4 for `E <= 1`
   (one candidate, no separation). For large `E` the enumeration is exponential
   (Lemma 4.1) unless the `(H-List)` lister exists; `(H-List)` is open (it is
   equivalent to a polynomial homometric bound up to the reduction of
   [hlist-gaps-506.md](hlist-gaps-506.md) Corollary 2.3, imported), and it is
   not by itself sufficient (item 1). The lister's `M` must stay within the
   `O(n)` cost budget (`M = O(L polylog L)` at `K = O(1)`, repair R-O4SL-2).
3. **The intersection of the `E <= 1` class with the piece.** `{E <= 1}` is
   decoded at the spectrum level (Theorem 3.4) and is nonempty in `H_10`
   (verified finite: the `E = 1` groups of the binary census at `L = 11..14`).
   It is
   **not known** whether `{E <= 1} cap RES \ H_R1` is nonempty at `L >= 400`;
   no construction of a near-`10`-mer-singleton word of length `>= 400` in
   `RES \ H_R1` is proved here.
4. **Full `(P-sound)` for `B > L`.** The guard half for `|S| > L` is
   `Psi_long` (E20, imported audited); the slice half at `B = L` is O5 (E23,
   OPEN), and every composite statement is conditional on it.

`(H-List)` (even with `M = O(L polylog L)`) would settle neither item 1 nor
item 4; it would help item 2 only.

## 8. Limitations and failed approaches

- **Pair-only separation.** Refuted on the piece by Theorem 5.1 (exact).
  Every merged bounded-lag pair decoder (`WIDE2`, `H_adm`, `PAIRWG2`) lives
  inside classes where pair data happens to separate; the collision shows
  that this is not a property of `RES \ H_R1`.
- **Transition-only decoding.** Refuted by the run-swap pair of
  [x10-res-506.md](x10-res-506.md) Proposition 6.3 (imported audited).
- **Spectrum-only decoding.** Refuted by Proposition O13 of x10-res
  (imported audited).
- **`(H-List)` as a closure route.** It would give a polynomial lister but
  not an `O(nL)` decoder on its own: the pair-only obstruction (Theorem 5.1)
  remains, and a non-pair separating family is still needed. The separation
  cost does not exclude it at `M = O(L polylog L)` (repair R-O4SL-2); the
  lister promises only some polynomial `M`, so its degree would have to fit
  the `O(n)` budget.
- **The `E <= 1` route as a closure.** It is one new stratum at the spectrum
  level; it does not meet the piece in any proved instance at `L >= 400`.
- Exactly `eps = 1/20`. No Lean, no manuscript change, no milestone
  completion, no general lower bound.

## 9. Finite verifier

`python3 docs/research/verify_506_x10_o4_slice.py` (standard library only;
exact integers and `Fraction`s; no randomness; no floating point in any
decision; `--mutations` runs semantic mutations, `--long` enables the slower
exhaustive blocks):

* [A] constants: `Q1` exact and `< 1/2`; `(19/20)^10 > 1/2`;
  `2(19/20)^10 > 11/10 > (19/20)^10 + Q1`; the four Bernstein coefficients
  `tau^2/(2 mu + (2/3) tau)` all `>= 1/280`; `4^10 e^{-100} <= 1`;
  `e^{-50} <= 1/4`; `T22 <= 28000 L (u + ln L)` on a grid with a rigorous
  `ln L` bracket; `28000*10^8 <= 3*10^12`; the `E! 2^E` table;
* [B] exhaustive E-census on binary primitive words `L = 10..14`: group by
  `10`-mer multiset, count rotation classes, assert `E(T) <= E` and
  `#classes <= E! 2^E` and `E <= 1 => #classes = 1` for every group (the
  group counts `99, 186, 335, 630, 1161` and the `E = 1` group counts
  `0, 10, 6, 18, 36` are pinned);
* [C] the `E = 1` uniqueness theorem on explicit multigraphs: for every
  strongly connected Eulerian multigraph with `sum_v (outdeg(v) - 1) = 1` on
  `<= 3` vertices and `<= 6` edges (`18` of them), enumerate Euler circuits
  and assert exactly one rotation class;
* [D] the collision pair at `L = 2000`: `D_9`, `D_10` equal, all labelled pair
  counts equal at every lag, distinct classes, primitive, and for **both**
  words the `RES \ H_R1` membership items (counts `(L-8,4,4,0)`, non-`R1`
  out-multiplicity `8`, reversal pair-count differing exactly at
  `50, 650, 1350, 1950`, fold defect `16` at every divisor `q` up to the
  superset bound `sqrt(L/2)`, no unique `9`-mer); for `S` also the run items
  (eight runs of length `1`, longest run `1349`); the same statistics equality
  at `L = 1000`;
* [E] the separating triple at offsets `(100,400)`, pattern `(C,C,C)`: exact
  counts `1` vs `0`, while the pair data at lags `100` and `400` still agree;
* [F] text pins of this note and of the gap-map paragraph, and the scope
  tokens (`O4` OPEN, `E22` OPEN, unaudited, exactly `eps = 1/20`, tag `22`);
* [G] `--mutations`: semantic mutations of the constructions (three changed
  marker positions, `1/60 -> 1/6` in the false-window bound, the threshold
  `11/10 -> 1`, a singleton marker letter entering `SING`, the reversal lag
  `50 -> 51`, the triple offset `(100,400) -> (100,401)`), each asserted to be
  caught by the corresponding check (and the base cases asserted not to be
  caught).

The finite checks are evidence for the displayed instances only; the general
statements are the proofs of Sections 3-6.

## 10. Honesty

**Proved here** (from the literal read law and the labelled audited imports):
Lemma 3.1, Lemma 3.2, Lemma 3.3, Theorem 3.4, Lemma 4.1, Lemma 4.2,
Theorem 5.1(1)-(3), Theorem 6.1.

**Verified finite** (exact, bounded; evidence only): Theorem 5.1(4) at the
displayed lengths, the exhaustive `E`-census of [B], the multigraph census of
[C], the triple separation of [E].

**Imported audited:** the Section 2 table at their scopes, with the repairs
in force.

**Open:** everything of Section 7, E22 as a whole, and every other `X10'`
piece. **This note has not been independently audited and is not
Lean-checked. No leaf is upgraded; O4 stays OPEN; `(Info-Upper)` stays a
conjecture; no general lower bound and no milestone completion is claimed.**

## Ledger

- **Question.** At exactly `eps = 1/20`, gap-map leaf O4, E22, first remainder
  piece: produce an `O(nL)` candidate-generation-plus-separation method on
  non-`R1` spectra for `RES \ H_R1`, or prove `(H-List)` with `M = O(1)`, and
  give the tag that certifies the output; or else the strongest partial result
  with exact ranges and what remains.
- **Result.** Neither of the two target statements is proved. New proved:
  the BEST candidate bound `|C(T)| <= E! 2^E` (Lemma 4.1); the `E <= 1`
  spectrum-level class with a unique realization (Theorem 3.4, Lemmas 3.1-3.3
  and the exact front-end thresholds); and an exact collision in
  `RES \ H_R1` between two primitive words with identical `9`-mer spectra,
  `10`-mer multisets and pair counts at every lag, in distinct rotation
  classes (Theorem 5.1), which rules out pair-based separation on the piece
  for any number of lags. The tag-`22` certificate interface is fixed and
  proved `O(nL)`, slice `(P-sound)` on `{E(T_S) <= 1}` (general clause OPEN,
  repair R-O4SL-3) and `(P-complete)` under separation with a completing
  enumeration (Theorem 6.1). What remains is exactly a separating `O(1)` family (not
  pair-only), an `O(nL)` enumeration at the yardstick (Lemma 4.1 gives it for
  `E = O(1)`), the `E <= 1` intersection with the piece, and the `B > L`
  bookkeeping.
- **Epistemic class.** Analytical research note: new lemmas and theorems
  proved from audited imports, with exact finite verification; not
  Lean-checked; unaudited.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the slice
  `B = L`; `L >= 400`; `u >= 3`; Definition P/V; the imports of Section 2 at
  their audited scopes with their repairs in force. No claim removed by an
  earlier audit is reintroduced.
- **Evidence.** Sections 3-6; `verify_506_x10_o4_slice.py` (blocks [A]-[G]).
- **Failed approaches.** Pair-only separation (Theorem 5.1); spectrum-only and
  transition-only decoding (imported refutations); `(H-List)` as a closure
  route (Lemma 4.2 and Theorem 5.1); the `E <= 1` route as a closure of the
  piece (no `L >= 400` instance proved).
- **Recommended next packet.** An independent audit of this note; then a
  separating family of higher-order tests on the collision pair and its
  homometric relatives, with the exact estimation cost; or a proof that
  `{E <= 1} cap RES \ H_R1` is nonempty at `L >= 400` by a de Bruijn-segment
  construction.
- **Branch and commit.** `research/506-s50-o4slice-20261219`, based on
  `origin/optimal-noisy` (`880ac1be`); signed commits per `AGENTS.md`, pushed
  by the ssh URL.

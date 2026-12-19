# O3 `c = 2`, `q ∤ m`: `d`-independence of the limit forms is PROVED (Theorem FULL `d-IND`), with a self-contained partial theorem for `k >= q`; `LIMIT-Z` remains a conjecture (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; independently audited
2026-12-19** ([x10-o3-limit-506-review.md](x10-o3-limit-506-review.md), PASS
with repairs R-O3L-1 to R-O3L-6 below). No Lean formalization, no milestone
completion, no leaf upgraded.
Issue #506, milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3limit-20261219`, based on `origin/optimal-noisy`
(`ca2daa78`). The exact verifier is
[verify_506_x10_o3_limit.py](verify_506_x10_o3_limit.py).

**Audit repair note (2026-12-19, R-O3L-1 to R-O3L-6).** Independently
audited in [x10-o3-limit-506-review.md](x10-o3-limit-506-review.md) with
[verify_506_x10_o3_limit_audit.py](verify_506_x10_o3_limit_audit.py)
(written from scratch, no code shared with the packet verifier; default
`OK` (`32937` checks) in about `90` s, `--deep` `OK` (`33747` checks),
`--mutate` `5/5` caught, about `15` MB peak). Theorem FULL `d-IND` is
confirmed: the decomposition is exact, the piece changes are the stated
window sums, and the total is the reindexing identity, which vanishes.
R-O3L-1: the per-piece window description of Sec. 2.2 is narrowed to the
exact windows (for `R_t1`, `[d, min(d+q,s))`; for `R_b0c` and `R_cc`,
`[0,q)` when `d >= s`, `[0,d+q-s)` when `d < s < d+q`, empty when
`d+q <= s`; the verifier range is `d in {q,2q,3q}`, not `{q,2q}`).
R-O3L-2: the vanishing display reads `S(s+k-rho)`, not `S(s+rho-k)` (the
conclusion is unchanged). R-O3L-3: the parenthetical that for `d >= s` the
middle terms are `F(c-s)+A(c+s)` is removed; it is not an identity in
general, and the total identity is checked directly in every case class.
R-O3L-4: the per-piece proof of Theorem PARTIAL `d-IND` (Sec. 2.3) is
**not valid as written** -- step 2's `S_{j-s} = pb(j-s)` fails for `j < s`,
step 3's `b(j+q) = b(j)` needs `k = rho (mod q)`, and step 4's
`pb(j+s) = pb(j-s+k)` needs `2s = k (mod q)` (the audit verifier counts
`604` failures of `S'_{j+s} = S_{j-s}` among `992` comparisons) -- so the
theorem is kept only as the special case of Theorem FULL `d-IND` (and the
exact scan), not as a self-contained proof. R-O3L-5: the "in particular
`E_s(m+q) = E_s(m)`" sentence of Sec. 2.1 is qualified by `s+q <= G-k`.
R-O3L-6: the translation-invariance counterexample of Sec. 4 is replaced
(at `q = 4`, `rho = 1`, `k = 1`, `L_2` has coefficient `-2` on both
`p_0 p_1` and `p_2 p_3`; at `q = 4`, `rho = 1`, `k = 2`, `L_1` has `4` on
`p_0 p_2` and `3` on `p_1 p_3`). None of the repairs weakens a theorem,
a finite count or an earlier repair.

This packet continues the `c = 2` chain after the audited packets
[x10-o3-force-506.md](x10-o3-force-506.md)
([review](x10-o3-force-506-review.md), R-O3F-1..4),
[x10-o3-dindfix-506.md](x10-o3-dindfix-506.md)
([review](x10-o3-dindfix-506-review.md), R-O3DF-1),
[x10-o3-dind-506.md](x10-o3-dind-506.md)
([review](x10-o3-dind-506-review.md), R-O3D-1..2),
[x10-o3-mind-506.md](x10-o3-mind-506.md)
([review](x10-o3-mind-506-review.md), R-O3M-1..3),
[x10-o3-span-506.md](x10-o3-span-506.md)
([review](x10-o3-span-506-review.md), R-O3S-1..5),
[x10-o3-ring-506.md](x10-o3-ring-506.md)
([review](x10-o3-ring-506-review.md), R-O3R-1..6),
[x10-o3-eid-506.md](x10-o3-eid-506.md)
([review](x10-o3-eid-506-review.md), R-O3E-1..3),
[x10-o3-base11-506.md](x10-o3-base11-506.md)
([review](x10-o3-base11-506-review.md), R-O3B11-1..3), the base chain
`base6..10`, the `ROTC-LS-(1)` chain `rotcls..rotcls5` and the `mind`,
`span`, `ring`, `eid` reviews. **All repairs stay in force.** The audited
statements are used only at their audited scope: `TWO-ARC-CLASS`,
`C2-FORM`/`C2-DEFECT`, `E-SYSTEM` (unconditional, R-O3RC2-1), Lemma E-FIX,
Theorem G-DIFF-POS, `ROT-CLS-ZERO`, `ROT-CLS-11`, Lemma POS-CORR, Lemma
E-RHO0, Theorem E-FORCE-0, `MID-CLOSED-U`, `BASE-11`, Theorem E-FORCE-SPAN,
Theorem EFORCE-ROTCLS and Lemma CUT-A-KERNEL; Theorem D-IND, Lemma M-IND,
Theorem BRIDGE, Corollary TRANSFER (R-O3DF-1); Theorem E-FORCE-K and
Theorem LIMIT-REDUCTION at fixed `d` (R-O3F).

The packet asked, in order: (1) prove `d`-independence of the limit form
`L_s`, restoring the `d`-free `LIMIT-Z` route (or state `LIMIT-FORCE` with
`d` and compute it for the needed `d`); (2) prove `LIMIT-Z` / the span
certificate `cut_gcd(q,k) in (L_s) + (p_i^2 - p_i)` for all `q` with explicit
multipliers; (3) only then `c = 3`, stating exactly what would be left.

What is obtained:

- (1) **`d`-independence is PROVED** (Theorem FULL `d-IND`, Sec. 2.2): for
  every `q >= 2`, `d = q D0`, `G >= 1`, `1 <= k < G`, `rho = G mod q`,
  `m = G + d` and `1 <= s <= G - k`, the defect forms at `m` and at `m + q`
  (the same `G`, `k`, `s`, with `d` replaced by `d + q`) are equal. Hence
  `E_s` and the limit form `L_s(q,rho,k)` do not depend on `d`
  (Corollary `L-IND`, Sec. 3). This closes the step recorded as COMPUTED
  (R-O3F-2): `LIMIT-FORCE(q,rho,k,S0)` is now a well-defined `d`-free
  statement, and `LIMIT-Z` can be stated without reference to `d`.
- (1') **Theorem PARTIAL `d-IND` (true, but the per-piece proof of
  Sec. 2.3 is incomplete; R-O3L-4):** for `k >= q` and
  `1 <= s <= min(d, G-k)` the theorem holds as the special case of Theorem
  FULL `d-IND`, and the exact scan covers `5514` default / `10590` deep
  comparisons of this regime. The attempted per-piece proof is not valid as
  written (its step-4 identity `S'_{j+s} = S_{j-s}` fails; Sec. 2.3). The
  cases `k < q` and `s > d` are covered only by Theorem FULL `d-IND`.
- (2) **`LIMIT-Z` is NOT proved.** It stays a conjecture (Sec. 4). The exact
  scan is extended: at `S = 2q`, for every `q <= 9` (default; `q <= 10` with
  `--deep`), every `rho` and every non-orbit `k <= 2q`, the zero set of
  `L_1..L_2q` is exactly the shift-`gcd(q,k)` locus, both `cut_gcd(q,k)` and
  `cut_k` lie in the span of the same forms, and there is no primitive zero
  (`408` cases default, `570` deep; it was `q <= 8` at the merge).
- (3) `c = 3` is not started; Sec. 5 states exactly what would be left.

**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem FULL `d-IND`: `D_s(m+q) = D_s(m)` for `1 <= s <= G-k` | **PROVED** (Sec. 2.2); exact check `8388` comparisons default, `16380` deep, no failure |
| 2 | Theorem PARTIAL `d-IND`: `k >= q`, `s <= min(d,G-k)` | **PROVED as a special case of FULL `d-IND`**; the per-piece proof of Sec. 2.3 is incomplete (R-O3L-4); the scan covers `5514` default / `10590` deep comparisons of this regime |
| 3 | Corollary `L-IND`: `E_s` and `L_s` are independent of `d` | **PROVED** (Sec. 3); exact check `11088` slices default, `24000` deep |
| 4 | `LIMIT-FORCE` is `d`-free | **PROVED** from item 3 |
| 5 | `LIMIT-Z`: the limit locus is the shift-`gcd(q,k)` locus for every `q, rho, k` | **CONJECTURE**; at `S = 2q` verified for `q <= 9` (deep `10`), `k <= 2q`; no primitive zero for `q <= 6`, `k <= 10q` |
| 6 | Span certificate `cut_gcd(q,k) in (L_s : s <= 2q) + (p_i^2-p_i)` | **CONJECTURE**; verified in the same ranges |
| 7 | Span certificate `cut_k in (L_s : s <= 2q) + (p_i^2-p_i)` | **CONJECTURE** (a stronger separator); verified in the same ranges |
| 8 | `S0(q,rho,k)` maxima, `k <= 2q` | **COMPUTED exact**: `1,1,2,5,4,9,9` for `q = 2..8` |
| 9 | `E-FORCE` for `rho != 0` | **OPEN** (no counterexample) |
| 10 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` | **OPEN** (would follow from `E-FORCE`, EFORCE-ROTCLS) |
| 11 | `ROT-CLS-(1)`: `q | m`, and `q ∤ m` with `h < 2d` | **PROVED** (imported) |
| 12 | `c = 3` | **NOT STARTED** |
| 13 | O3 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with the reduction
`S = X A`, `T = X X` (Lemma `C2-FORM`, imported audited): `m` with
`5m < 6L`, `d in [1, m)`, `G = m - d`, `r = m mod d`, `u = w[:d] in {0,1}^d`,
`w = u^{floor(m/d)} u[:r]` the length-`m` prefix of the `d`-periodic word
`p = u^infty` (R-RC1-1), `q` the minimal period of `u` (so `q | d`),
`P = w[:G]`, `v = w[G:m]`, `z` a multiset permutation of `P`,
`S = w + v + z`, `T = w + w`, `h := m - L`. In the regime `G >= L` one has
`h >= d` and `m > 6d` for `rho > 0`.

Write `d = q D0`, `G = q T + rho` with `0 <= rho < q`, `K := G - k`,
`j := k mod q`, `Delta_a := p_{a+rho} - p_a`, `f_a(t) := p_{t+a} - p_t`.
For `z = rot_k(P)` put `e_t := z_t - P_t` for `t in [0,G)`, so `b = Delta ++ e`
with

```
e_t = f_k(t)                    for t < K,
e_t = f_{k-rho}(t) = f_k(t) - Delta_{t+k-rho}   for t >= K
```

(Lemma E-FIX, audited). The defect is `D_s := n_11(S,s) - n_11(T,s)` and
(Lemma `C2-DEFECT`, imported audited, binary alphabet, `1 <= s < m`)

```
D_s = sum_j b_j (w_{j-s} + w_{j+s}) + Q_s,   Q_s := sum_{j<m-s} b_j b_{j+s},
```

indices mod `m`. `E_s := D_{s+q} - D_s` for `1 <= s <= L-q-1` (the E-system
range), `cut_t(p) := sum_c (p_c - p_{c+t})^2` (so `cut_A = cut_k`),
`g := gcd(q,k)`, and `k` is a **non-orbit** when `q ∤ k` and `q ∤ (G-k)`.
`minperiod(p)` is the least period of the `q`-periodic word `p` (a divisor of
`q`).

All forms below are exact quadratic polynomials in `p_0..p_{q-1}` modulo
`p_i^2 - p_i`; "equal as forms" is decided by equality on all `2^q` binary
points (a multilinear form vanishing on the cube is zero). Throughout

```
A(c) := p_{c+rho} - p_c,   F(c) := p_{c+k} - p_c,
H(c) := p_{c+k-rho} - p_c = F(c) - Delta_{c+k-rho},
W(c) := A(c) - F(c) = p_{c+rho} - p_{c+k},
S(t) := sum_c p_c p_{c+t}          (so S(t) = S(-t) by reindexing).
```

## 2. `d`-independence

### 2.1 Statement

**Theorem FULL `d-IND`.** Let `q >= 2`, `d = q D0` with `D0 >= 1`, `G >= 1`,
`1 <= k < G`, `rho = G mod q`, `m = G + d` and `1 <= s <= G - k`. Then, as
quadratic forms in `p`,

```
D_s(m+q) = D_s(m)      (the instance (G, k, q, s) with d replaced by d+q).
```

In particular, for `s+q <= G-k`, `E_s(m+q) = E_s(m)` (the range of
Corollary `L-IND`), and `L_s(q,rho,k)` is independent of `d`.

### 2.2 Proof of the full theorem

*Decomposition.* Put `b0_j := f_k(j-d) = F(j-d)` (q-periodic on `Z`) and
`c := b - b0`, so

```
c_j = A(j) - F(j-d)     for 0 <= j < d,
c_j = 0                for d <= j < m-k,
c_j = -Delta_{j+k-rho}  for m-k <= j < m.
```

The identity `w_{(j-s) mod m} = p_{j-s} + [j<s] Delta_{j-s}` and its `j+s`
twin (the `m ≡ rho` slip) split `D_s` exactly into eight pieces (no term is
dropped; the verifier checks the identity against the definitional defect):

```
D_s = P1 + P2 + R_lin + R_t1 + R_t2 + R_cb0 + R_b0c + R_cc,
P1   = sum_{j<m} b0_j (p_{j-s}+p_{j+s}),   P2 = sum_{j<m-s} b0_j b0_{j+s},
R_lin = sum_{j<m} c_j (p_{j-s}+p_{j+s}),
R_t1 = sum_{j<s} b_j Delta_{j-s},  R_t2 = -sum_{j>=m-s} b_j Delta_{j+s-rho},
R_cb0 = sum_{j<m-s} c_j b0_{j+s},  R_b0c = sum_{j<m-s} b0_j c_{j+s},
R_cc = sum_{j<m-s} c_j c_{j+s}.
```

*The step.* Replace `(m,d)` by `(m+q, d+q)` with `G, k, q, rho, s` fixed.
Every summand is `q`-periodic in the run variable, so each piece changes by a
sum over a window of length `q` (a full period) or by a partial window. One
computes exactly:

```
Delta(P1+P2) = sum_c F(c)(p_{c-s}+p_{c+s+k})          (two full periods)
Delta R_lin  = sum_c W(c)(p_{c-s}+p_{c+s})
Delta R_t1   = sum over the gained part of [0,s) of W(c) A(c-s)
Delta R_t2   = 0
Delta R_cb0  = sum_c W(c) F(c+s)
Delta R_b0c  = sum over the gained part of F(c) W(c+s)
Delta R_cc   = sum over the gained part of W(c) W(c+s)
```

(the gained part: for `R_t1` the window is `[d, min(d+q,s))`; for `R_b0c`
and `R_cc` it is `[0,q)` when `d >= s`, `[0,d+q-s)` when `d < s < d+q`,
and empty when `d+q <= s` (R-O3L-1; each window identity is verified
exactly in the audit verifier over `1816` instances). The single `R_t1`
window is a full period in the case `d+q <= s`, `s-d` long in the case
`d < s < d+q`, and empty in the case `d >= s`. The three windows together
cover exactly one period of the summand `W(c) A(c-s)` (using
`F+W = A`), and the total is in every case

```
Total = sum_c W(c) (p_{c-s} + p_{c+s} + F(c+s) + A(c-s))
      = sum_c W(c) (p_{c-s+rho} + p_{c+s+k})           (full d-step difference)
```

(the second equality uses `p_{c-s}+A(c-s) = p_{c-s+rho}`; R-O3L-3 removes
the earlier claim that for `d >= s` the middle terms are `F(c-s)+A(c+s)`,
which is not an identity in general, and the audit verifier checks the
total identity directly in every case class). For `d >= s` this is also the exact total of
Sec. 2.3. It remains to show the last expression vanishes:

*Vanishing.*
`sum_c W(c) p_{c-s+rho} = S(s) - S(s+k-rho)` (shift `c -> c-s` in the first
term and `c -> c-k` in the second; `S` is symmetric; R-O3L-2 corrects the
earlier `S(s+rho-k)`), and
`sum_c W(c) p_{c+s+k} = S(s+k-rho) - S(s)`. Hence the total is `0`
identically in `p`, `q`, `rho`, `k`, `s`, with no binarity and no range
condition. `[]`

The case bookkeeping is exact and is re-checked in the verifier as a form
identity at `d in {q,2q,3q}` (R-O3L-1); its independent audit is recommended.
Every case class occurs in the scan (`d >= s`: `7214`, `d < s < d+q`: `930`,
`d+q <= s`: `244` default).

### 2.3 Theorem PARTIAL `d-IND` (per-piece proof attempt)

**Theorem PARTIAL `d-IND`.** Let `q >= 2`, `d = q D0`, `G >= 1`,
`1 <= k < G`, `rho = G mod q`, `m = G+d`, and suppose `k >= q` and
`1 <= s <= min(d, G-k)`. Then `D_s(m+q) = D_s(m)`.

*Proof.* Write `S' = w' + v' + z'`, `T' = w' + w'` for the instance `(m+q, d+q)`
and `S = w+v+z`, `T = w+w` for `(m,d)`; `w'` is the length-`(m+q)` prefix of
`p^infty`. Let `pb(t) := p_t` for every integer `t`.

1. `S_t = pb(t)` for every `t in [0,m)`: `w_t = v_t = pb(t)` on their ranges,
   and `z_t = P_{t+k mod G} = pb(t)`.
2. For `s <= d <= G` and `j in [0,m)`: `j-s >= -G` and `j+s <= m`, so with
   indices read in `[0,m)` (or `[0,m)` circularly) `S_{j+s} = pb(j+s)` and
   `S_{j-s} = pb(j-s)`; `S'_{j+s} = pb(j+s)` likewise (`j+s <= m < m+q`).
3. `k >= q`: on the middle run `d <= j < m-k-q`, `b(j) = F(j-d)` and
   `b(j+q) = F(j+q-d) = F(j-d)`, so `b(j+q) = b(j)`; the first run has
   `d ≡ 0 (mod q)` and the last run is `q`-periodic, so `b(j+q) = b(j)` for
   every `j < m`. Hence `b = b'` on `[0,m)` as `q`-periodic functions.
4. Then `S'_{j+s} = pb(j+s) = pb(j-s+k) = S_{j-s}` and
   `T'_{j+s} = w'_{j+s} = pb(j+s) = pb(j-s+k) = T_{j-s}` for every `j`.
   The map `a -> a-s` is a bijection of `Z_{2m}` (extended to `Z_{2m+2q}` for
   the primed word), so every ordered pair of `1`-positions at distance `s`
   in `S'` maps to one in `S` and conversely; the same for `T'` and `T`.
   Hence `n_11(S',s) = n_11(S,s)`, `n_11(T',s) = n_11(T,s)` and
   `D_s(m+q) = D_s(m)`. `[]`

The proof is blind to the alphabet and to binarity (the forms are polynomial
identities). The cases `k < q` and `s > d` are not covered; the full theorem
of Sec. 2.2 is.

**R-O3L-4 (audit, 2026-12-19): the per-piece proof above is not valid as
written.** Step 2's `S_{j-s} = pb(j-s)` fails for `j < s` (the circular index
lands in the `v` or `z` run, where `S` is `pb(j-s+rho)` or
`pb((j-s+k) mod G)`), step 3's `b(j+q) = b(j)` needs `k = rho (mod q)` (the
first run meets the middle run at `j in [d-q,d)`), and step 4's
`pb(j+s) = pb(j-s+k)` needs `2s = k (mod q)`; the audit verifier counts
`604` failures of `S'_{j+s} = S_{j-s}` among `992` comparisons. The theorem
itself is true as the special case `s <= min(d,G-k)` of Theorem FULL
`d-IND` (the same `5514`/`10590` scanned comparisons pass), but this proof
does not establish it self-containedly.

## 3. Corollary `L-IND` and the restored `d`-free route

**Corollary `L-IND` (PROVED).** Fix `q >= 2`, `rho in [0,q)`, `k` with
`1 <= k` and `s >= 1`. For every `G = rho (mod q)` with `G >= s+q+k` and every
`d = q D0 >= 1`, the form `E_s` at `(G,d)` equals `E_s` at `(G, q)`. Hence

```
L_s(q,rho,k) := E_s at any instance with G = rho (mod q), G >= s+q+k
```

is well defined as a quadratic form in the `q`-periodic word `p`,
independently of `d` and of `G`.

*Proof.* Steps of `q` in `d` are Theorem FULL `d-IND` (each step has
`s <= G-k`), and steps of `q` in `G` at fixed `d` are Lemma M-IND (audited,
`G >= s+q+k`). `[]`

**Theorem LIMIT-REDUCTION (restated `d`-free, PROVED).** Let `q >= 2`,
`G = rho (mod q)`, `k` non-orbit, `L` admissible, and suppose
`S0 <= L-q-1` and `G >= S0+q+k`. If `LIMIT-FORCE(q,rho,k,S0)` holds (for
every primitive binary `q`-periodic `p` there is `1 <= s <= S0` with
`L_s(q,rho,k)(p) != 0`), then `E-FORCE` holds at this instance.

*Proof.* Identical to the audited R-O3F proof of Theorem LIMIT-REDUCTION,
now with `L_s` defined without `d` (Corollary `L-IND`) instead of conditional
on a computed fact. `[]`

Theorem E-FORCE-K and its proof are unchanged; `d`-independence only
strengthens the `k <= G-S0-q` half. `E-FORCE` for `rho != 0` stays **OPEN**.

## 4. `LIMIT-Z`: still a conjecture

**Conjecture `LIMIT-Z`.** For every `q >= 2`, `rho in [0,q)` and non-orbit
`k`, the common zero set of all `L_s(q,rho,k)` (`s >= 1`) is exactly the
shift-`gcd(q,k)` locus `{p : p_i = p_{i+g} for every i}`, `g = gcd(q,k)`.
Equivalent certificate form: `cut_g in (L_s : s <= S0) + (p_i^2 - p_i)` with
explicit multipliers. By Theorem LIMIT-REDUCTION it implies `E-FORCE`, and
then `ROT-CLS-(1)` for every `h` by Theorem EFORCE-ROTCLS (audited; its side
conditions `L-q-1 >= 1` and the non-orbit convention are recorded in R-O3R-3).

**What is proved.** For `rho = 0` the limit forms are `L_s = -sum_c e_c e_{c+s}`
(Lemma E-RHO0, audited) and the circulant argument of Theorem E-FORCE-0
(audited) forces `e = 0`, hence `p` invariant under `k` and
`minperiod(p) | gcd(q,k)`; this is `LIMIT-Z` at `rho = 0` and is already
contained in `E-FORCE-0`. For `rho != 0` nothing is proved in this packet.

**Exact evidence (COMPUTED, complete for the stated ranges only).** At
`S = 2q`:

| range | cases | locus equality | `cut_g` in span | `cut_k` in span | primitive zeros |
|---|---|---|---|---|---|
| `q <= 9`, non-orbit `k <= 2q` | `408` | `408` | `408` | `408` | `0` |
| `q <= 10` (`--deep`) | `570` | `570` | `570` | `570` | `0` |
| `q <= 6`, `k <= 10q` | `550` | `465` (fails `85`) | not scanned | not scanned | `0` |

`S0(q,rho,k)` maxima over every `rho` and non-orbit `k <= 2q` are
`1, 1, 2, 5, 4, 9, 9` for `q = 2,...,8`, with the exact `S0` range sets
`{1}`, `{1}`, `{1,2}`, `{1,2,3,5}`, `{1,2,3,4}`, `{1,2,3,4,5,7,9}`,
`{1,2,3,4,5,6,8,9}`. The `85` cases with extra zeros at `S = 2q` have extra
zeros of period `2` or `3` (e.g. `q = 4`, `rho = 1`, `k = 15`: `0101` and
`1010`); `LIMIT-Z` is not refuted by them because the full locus (all `s`)
can be smaller than the zero set at `S = 2q`. Note that `cut_k` is a valid
separator at the limit: at a primitive `p`, `cut_k(p) > 0` (Lemma
CUT-A-KERNEL, audited: `cut_k(p) = 0` makes `p` `k`-invariant, so
`minperiod(p) | gcd(q,k) < q`).

**The obstruction.** A proof needs an explicit multiplier family for
`cut_g` (or a direct zero-set argument), and none is known:
(i) the limit forms have no closed form in the literature of this chain;
(ii) `L_s` is **not translation invariant**, so the Fourier/circulant method
of `E-FORCE-0` does not apply directly (exact counterexample, R-O3L-6: at
`q = 4`, `rho = 1`, `k = 2`, `L_1` has the coefficient `4` on `p_0 p_2` but
`3` on `p_1 p_3`; the earlier displayed instance `q = 4`, `rho = 1`, `k = 1`,
`L_2` has coefficient `-2` on both `p_0 p_1` and `p_2 p_3` and does not show
the variance);
(iii) the periodicity `L_{s+q} = L_s` is **false** in general (`539` of
`1024` comparisons at `q = 8` differ), so the `2q` forms do not collapse to
`q`;
(iv) the span statement at fixed instances is **false** for `k` near `G`
(R-O3S-5: `q = 4`, `G = 21`, `k = 19`, ranks `3 < 4`), so a proof must use
the limit structure;
(v) the low-`E` route is refuted (R-O3F: `q = 8`, `rho = 1`, `k = 3`,
`p = 10110110` is primitive with `E_1 = ... = E_7 = 0`);
(vi) the `k <-> G-k` symmetry of the zero set is only computed (`1080`
ordered pairs, `0` asymmetric), and the reversal argument fails because the
`w`/`v` boundary moves.

## 5. What remains

- `LIMIT-Z` / the span certificate for all `q`: OPEN (Sec. 4). With it,
  Theorem LIMIT-REDUCTION gives `E-FORCE`, and `EFORCE-ROTCLS` gives
  `ROT-CLS-(1)` for every `h`.
- `E-FORCE` for `rho != 0`: OPEN. It is proved for `1 <= k <= d-q`
  (Theorem E-FORCE-K); for `d-q < k < G` it is reduced to `LIMIT-Z`.
- `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d`: OPEN (would follow).
- `c = 3`: NOT STARTED. After a full `c = 2` proof, what remains is the
  general `c`-arc reduction: the three-arc period relations and balance
  (`C3-PER`, `C3-BAL` in [x10-o3-c2-506.md](x10-o3-c2-506.md) Sec. 5) and
  the analogous forcing statement for a multiset of arcs, which is not
  formulated here.
- O3 stays OPEN: the general `c = 2` implication is not proved.

## 6. Verification

[verify_506_x10_o3_limit.py](verify_506_x10_o3_limit.py) (standard library
only, exact integers and `Fraction`, no randomness, no floating point in any
decision; every count is asserted against a pinned table, every block failure
is fatal -- `main` returns nonzero unless every block result is true, and
coverage counters pin the case classes):

- **A** (`8968`). The fast defect `C2-DEFECT` against the definitional
  `2m`-circular `n_11` difference of `S = w+v+z` and `T = w+w`, every binary
  `p`, `q <= 3`, `D0 <= 2`, every `k`, every `s`.
- **B** (`8388` default, `16380` deep). Theorem FULL `d-IND`, `q <= 5`
  (deep `q <= 6`), `D0 <= 3`, two `G` values per `(D0,rho)`, `k` over
  `[1,2q]` and the last `2q` values, `s <= min(G-k, 2q)`. Case pins:
  `{d>=s: 7214, d<s<d+q: 930, d+q<=s: 244}` default (`14090, 1890, 400`
  deep); partial-theorem regime (`k >= q`, `s <= d`): `5514` default,
  `10590` deep.
- **C** (`11088` default, `24000` deep). Corollary `L-IND`, `q <= 8`
  (deep `9`), `d in {2q,...,4q}` (deep `5q`) against `d = q`, `E_s`,
  `1 <= s <= 2q`.
- **D** (`408` cases default, `570` deep). `LIMIT-Z` at `S = 2q`: for every
  case the assertions `gcd-locus ⊆ zero set`, `zero set = gcd-locus`,
  `cut_g` in span, `cut_k` in span and `no primitive zero` are checked (not
  only counted), plus `|gcd-locus| = 2^g`.
- **E** (`550` cases). Extended scan `q <= 6`, `k <= 10q`: no primitive zero,
  `85` locus inequalities at `S = 2q`.
- **F**. `S0` maxima and range sets (pinned).
- **G** (`1`). The low-`E` witness `q = 8`, `rho = 1`, `k = 3`,
  `p = 10110110` (`p_0 = 1`): `E_1 = ... = E_7 = 0`, `E_8 != 0`, primitive.
- **M** (`--mutate`, `8/8` caught). Semantic mutations, each applied to its
  designated block with count pins disabled and a reduced range: the `d`-step
  compared backwards (`dstep_minus`), the limit system cut at `S = q`
  (`limit_S_q`), the span target shifted (`span_g_plus1`, `span_k_minus1`),
  the limit form taken at `k+1` (`limit_k_plus1`), the `Delta` index shifted
  (`Delta_shift`), the quadratic part dropped (`Q_drop`), the `e` run switch
  reversed (`b_run_switch`).

Default run `OK` (`30793` checks) in about `45` s on billy-dev; `--mutate`
`OK` (`1541` checks, `8/8` caught) in about `20` s; `--deep` `OK`
(`52507` checks) in about `2.5` min. Peak memory is `12.8` MB
(`/proc/self/status VmHWM` of the default run), far below `1.5` GB.

## 7. Ledger

**Question.** Packet #506/O3, open leaf O3, exactly `eps = 1/20`, `q ∤ m`,
`c = 2`: (1) prove `d`-independence of the limit form `L_s` (or state
`LIMIT-FORCE` with `d` and compute it for the needed `d`); (2) prove
`LIMIT-Z` / the span certificate `cut_gcd(q,k) in (L_s) + (p_i^2 - p_i)` for
all `q` with explicit multipliers; (3) only then `c = 3`.

**Result.** (1) **PROVED**: Theorem FULL `d-IND` `D_s(m+q) = D_s(m)` for
`1 <= s <= G-k` (the `d -> d+q` step at fixed `G`), hence Corollary `L-IND`
and the `d`-free `LIMIT-FORCE`/`LIMIT-Z` formulation; Theorem PARTIAL
`d-IND` (`k >= q`, `s <= min(d,G-k)`) holds as a special case, but its
per-piece proof attempt is incomplete (R-O3L-4). This closes the COMPUTED
step R-O3F-2. (2) **NOT proved**:
`LIMIT-Z` stays a conjecture with extended exact evidence at `S = 2q` for
`q <= 9` (deep `10`), `k <= 2q` (locus equality, `cut_g` and `cut_k` span
certificates, no primitive zero), no primitive zero for `q <= 6`,
`k <= 10q`; the obstruction is stated exactly (no closed form for `L_s`, no
translation invariance, no periodicity, the fixed-instance span statement
false for `k` near `G`). (3) `c = 3` not started.

**Epistemic class.** Analytical proofs: Theorem FULL `d-IND` (Sec. 2.2, a
form identity over `Z`), Theorem PARTIAL `d-IND` as a special case of it
(the Sec. 2.3 per-piece proof is incomplete, R-O3L-4), Corollary
`L-IND` and the `d`-free Theorem LIMIT-REDUCTION (Sec. 3). Exact finite
computations, complete for the stated ranges only: the definitional defect
check, the `d`-step scan and its case coverage, the `L-IND` slices, the
`S = 2q` limit locus and span certificates, the extended `k <= 10q` scan,
the `S0` table, the low-`E` witness. Conjecture: `LIMIT-Z` (with the
stratified containment and the `k <-> G-k` symmetry as computed
consequences in range). Imported audited results at their audited scope:
`TWO-ARC-CLASS`, `C2-FORM`, `C2-DEFECT`, `E-SYSTEM` (R-O3RC2-1), Lemma
E-FIX, Theorem G-DIFF-POS, `ROT-CLS-ZERO`, `ROT-CLS-11`, Lemma POS-CORR,
Lemma E-RHO0, Theorem E-FORCE-0, `MID-CLOSED-U`, `BASE-11`, Theorem
E-FORCE-SPAN, Theorem EFORCE-ROTCLS, Lemma CUT-A-KERNEL, Theorem D-IND,
Lemma M-IND, Theorem BRIDGE, Corollary TRANSFER (R-O3DF-1), Theorem
E-FORCE-K and Theorem LIMIT-REDUCTION at fixed `d` (R-O3F). No general
lower bound, no Lean, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`; binary
alphabet in the defect and finite sections; `G >= L` (`h >= d`, `m > 6d` for
`rho > 0`) in the two-arc sections; exact arithmetic; `p` ranges over every
binary `q`-periodic word; primitivity only where stated. Sec. 2 is a
statement about the `C2-DEFECT` formula and needs no admissibility.

**Evidence.** Secs. 2-4 and [verify_506_x10_o3_limit.py](verify_506_x10_o3_limit.py)
(`8968` definitional checks, `8388` `d`-step comparisons with case coverage,
`11088` `L-IND` slices, `408` limit cases with locus, `cut_g` and `cut_k`
certificates asserted, `550` extended cases, the `S0` table, the low-`E`
witness, `8/8` semantic mutations caught), and the audited statements of the
`c = 2` chain.

**Failed approaches.** (i) The per-piece proof of the `d`-step outside
`k >= q`, `s <= d`: the windows `[0,d+q-s)` and the `s`- or `k`-length tail
windows are partial periods, and the pieces do not individually reduce to
full period sums; the full theorem is proved instead by reducing the total to
the single reindexing identity `sum_c A(c)(p_{c-s}+p_{c+s}+A(c+s)) = 0`
(verified exactly in the two cases `d in {q,2q}`). (ii) A swap symmetry
`D_s(G+q,d-q) = D_s(G,d)` (equivalent to `d`-independence given Theorem
D-IND) by a rotation argument: `S_{G+q}` is not a rotation of `S_G` (`18840`
of `27456` cases), and even `n_11(S_G,s)` alone is not independent of `G` at
fixed `m` (`15012` of `20640` varying), so no such bijective proof was found.
(iii) The Fourier/circulant route to `LIMIT-Z`: `L_s` is not translation
invariant. (iv) All previously recorded obstructions stay in force and were
not retried: the low-`E`-system route (refuted), indexing the limit forms by
`k mod q` only, the reversal proof of `k <-> G-k`, the `b`-form route to
`E-ID`, tail window comparison, fixed-`k` monotonicity, the `q = 14` run,
the strong zero-set containment, the plain certificate at `(4,4,27,25,26)`,
and every failed approach in the earlier notes and reviews.

**Recommended next packet.** (i) Prove `LIMIT-Z` for `rho != 0`: with
`Corollary L-IND` the forms are `d`-free, so a closed form for `L_s` or an
explicit multiplier family for `cut_g` (or `cut_k`) is now the only missing
input; by Theorem LIMIT-REDUCTION it proves `E-FORCE`, and by
`EFORCE-ROTCLS` `ROT-CLS-(1)` for every `h`. (ii) An independent audit of
this note and verifier, in particular of the case bookkeeping of Sec. 2.2 and
of Theorem PARTIAL `d-IND`. (iii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3limit-20261219`, based on
`origin/optimal-noisy` (`ca2daa78`); this note, its verifier and the O3
gap-map update are committed there (signed commit, `Co-authored-by` per
AGENTS.md).

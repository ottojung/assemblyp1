# O3 `c = 2` at `L = G`: Claim S proved for every `g_1`, the `q | k` case of Z-G-LOCUS at `L = G`, and the exact boundary of its all-`L` extension (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note with new proved theorems; UNAUDITED.** No Lean
formalization, no milestone completion, no leaf upgraded. Issue #506,
milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3claim-20261222`, based on `origin/optimal-noisy`
(`1d4ce216`). The exact verifier is
[verify_506_x10_o3_claim.py](verify_506_x10_o3_claim.py).

This packet continues the `c = 2` chain after the audited packets
[x10-o3-kedge-506.md](x10-o3-kedge-506.md) (R-O3KE-1..5),
[x10-o3-kedge2-506.md](x10-o3-kedge2-506.md) (R-O3KE2-1..2),
[x10-o3-band-506.md](x10-o3-band-506.md) (R-O3BD-1..5),
[x10-o3-kg-506.md](x10-o3-kg-506.md) (R-O3KG-1..8),
[x10-o3-zglocus-506.md](x10-o3-zglocus-506.md) (R-O3ZG-1..4),
[x10-o3-ideal2-506.md](x10-o3-ideal2-506.md) (R-O3ID2-1..4),
[x10-o3-ideal-506.md](x10-o3-ideal-506.md) (R-O3ID-1..3),
[x10-o3-ed-506.md](x10-o3-ed-506.md) (R-O3ED-1..4),
[x10-o3-period-506.md](x10-o3-period-506.md) (R-O3PR-1..4),
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) (R-O3FS-1..6),
[x10-o3-idcut-506.md](x10-o3-idcut-506.md) (R-O3IC-1..3),
[x10-o3-sym-506.md](x10-o3-sym-506.md) (R-O3SY-1..2),
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) (R-O3SB-1..6),
[x10-o3-dindfix-506.md](x10-o3-dindfix-506.md) (R-O3DF-1) and the earlier O3
notes with their reviews. **All repairs stay in force.** The audited
statements are used only at their audited scope, in repaired form:
`TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, the `E`-system, Lemma E-FIX,
Theorem D-ZERO, Theorem LOCUS-ZERO, Theorem K-EDGE and Corollary
CLAIM-S-QK (R-O3KE), and Corollary CLAIM-S-BAND (R-O3BD-1).
`ID-CUT`, `LIMIT-Z`, `E-FORCE`, `ROT-CLS-(1)` and `D-IND` are **not** used.
No claim removed by an earlier audit is reintroduced.

The packet asked, in order: (1) the `g_1 < q` part of Claim S, stated
exactly and proved, or the exact obstruction at the smallest failing
instance; (2) the `q | k` case of Z-G-LOCUS in general, stated exactly and
proved (e.g. by a linear certificate) or refuted exactly; (3) exactly what is
proved and what remains for O3.

What is obtained:

- (1) **Claim S is PROVED for every `g_1`** (Theorem CLAIM-S, Sec. 6). The
  `g_1 < q` part is not vacuous as a statement over the `g_1`-subcube, and it
  is settled by a new reduction (Theorem CLAIM-S-LOW, Sec. 5): the step-`q`
  `E`-forms are sliding sums of step-`g_1` `E`-forms (Lemma SLIDE), so
  `E`-zero forces the step-`g_1` forms to be `q`-periodic; K-EDGE at
  `q' = g_1` seeds zeros, and the periodicity propagates them to the whole
  range, so the audited `q | k` result at `q' = g_1` applies. The range
  `k >= q + 1` is settled directly by a new theorem (Theorem K-EDGE-STRAT,
  Sec. 4), which extends K-EDGE from `q | k` to every `k >= q` on the
  stratum. **Claim S stops being a conjecture.**
- (2) **The `q | k` case of Z-G-LOCUS at `L = G` is PROVED** (imported
  audited, R-O3KE): `Z_G = locus(g_12)` for every `d = q D0`, every
  `G > 5d` and every positive multiple `k` of `q`. The note states it
  exactly and records the explicit linear certificates
  `cut_rho = -E_K` (`k >= 2q`) and `cut_rho = 2 sum_s E_s` over the band
  (`k = q`). The natural strengthening to **every admissible `L` is
  REFUTED exactly** (Proposition ZGLOCUS-ALL-L-FAIL, Sec. 7.3): the smallest
  witness is `(q,d,G,k,L,p) = (2,2,17,2,16,01)`, where every `E_s` with
  `1 <= s <= L-q-1` vanishes but `cut_rho = 2` and `b != 0`. The named
  conjecture is only about `L = G`, so this does not refute it; it pins the
  boundary (and shows that `q = 2` is not exempt at `q | k`).
- (3) `O3` stays **OPEN** and `E16` stays **OPEN**: Claim S is one stratum
  statement, and `Z-G-LOCUS` at `L = G` for `q ∤ k`, `Z-UNION` for `L < G`,
  `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` remain
  open as recorded (Sec. 8). No leaf is upgraded and milestone 2 is not
  complete.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma SLIDE: `E^(q)_s = sum_{t<h} F_{s+t g_1}`, `h = q/g_1` | **PROVED HERE** (Sec. 3) |
| 2 | Lemma TAIL-VANISH-GEN: the tail block vanishes on `locus(g_1)` for every `k` a multiple of `g_1` | **PROVED HERE** (Sec. 4.1) |
| 3 | Lemma CROSS-GEN: cross terms absent for `s <= K`, and `Q_ST = -cut_rho` at `s = K+q` | **PROVED HERE** (Sec. 4.2) |
| 4 | Theorem K-EDGE-STRAT: for `k >= q` on the stratum, `D_s = 0` (`s <= K`) and `D_{K+q} = -cut_rho` | **PROVED HERE** (Sec. 4.3) |
| 5 | Theorem K-EDGE at `q \| k` | **imported audited** (R-O3KE-1..4) |
| 6 | Corollary CLAIM-S-EDGE: `g_1 < q`, `k >= q+1`, E-zero implies `cut_rho = 0` and `b = 0` | **PROVED HERE** (Sec. 4.4) |
| 7 | Theorem CLAIM-S-LOW: `k < q`, E-zero on `locus(g_1)` implies `b = 0` | **PROVED HERE** (Sec. 5) |
| 8 | Corollary CLAIM-S-QK: `g_1 = q`, E-zero implies `b = 0` | **imported audited** (R-O3KE) |
| 9 | **Theorem CLAIM-S**: every `g_1`, E-zero on `locus(g_1)` implies `b = 0` | **PROVED** (Sec. 6; items 6-8) |
| 10 | `Z-G-LOCUS` at `L = G` for `q \| k` (`Z_G = locus(g_12)`) | **PROVED** (imported audited R-O3KE; Sec. 7.1) |
| 11 | Explicit linear certificates at `L = G`, `q \| k` | **PROVED** (Sec. 7.2) |
| 12 | The all-`L` strengthening of item 10 | **REFUTED exactly** (Sec. 7.3; smallest witness `(2,2,17,2,16,01)`) |
| 13 | `Z-G-LOCUS` at `L = G` for `q ∤ k` | **OPEN** (CONJECTURE, unchanged) |
| 14 | `Z-UNION` for `L < G`, the `L < G` symmetry | **OPEN** (unchanged) |
| 15 | `E-FORCE` for `rho != 0` / `ROT-CLS-(1)` for `h >= 2d` | **OPEN** (unchanged) |
| 16 | `c = 3` | **NOT STARTED** |
| 17 | O3 / E16 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

Labels: **PROVED** (a complete argument here or an imported audited theorem
at its audited scope), **COMPUTED exact** (an exact finite computation,
complete only for the stated range), **CONJECTURE**, **OPEN**,
**NOT STARTED**. There is no floating-point computation.

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with `S = X A`, `T = X X`
(Lemma `C2-FORM`, imported audited): `m` with `5m < 6L`, `d in [1,m)`,
`G = m-d`, `r = m mod d`, `u = w[:d] in {0,1}^d`,
`w = u^{floor(m/d)} u[:r]` the length-`m` prefix of the `d`-periodic word
`p = u^infty` (R-RC1-1), `q` the minimal period of `u` (so `q | d`),
`P = w[:G]`, `v = w[G:m]`, `z = rot_k(P)`, `S = w+v+z`, `T = w+w`,
`h := m-L`. This note is about the slice `L = G` (so `h = d`), where
admissibility `5m < 6L` gives `G > 5d`.

Write `d = q D0`, `G = q T + rho` with `0 <= rho < q`, `K := G-k`,
`g_1 := gcd(q,k)`, `g_2 := gcd(q,G-k)`, `g_12 := gcd(g_1,g_2)`,
`Delta_a := p_{a+rho} - p_a` (a `d`-periodic sequence, also `q`-periodic),
`e_x := z_x - P_x` for `x in [0,G)`, and `b := (v z) - w` (so
`b = Delta ++ e`, Lemma E-FIX). The defect is `D_s := n_11(S,s) - n_11(T,s)`
for `0 <= s < m`, with the audited `C2-DEFECT` formula

```
D_s = sum_{j<m} b_j (w_{j-s} + w_{j+s}) + Q_s,
Q_s = sum_{j<m-s} b_j b_{j+s}          (indices j +- s mod m).
```

The `E`-system is `E_s := D_{s+q} - D_s` for `1 <= s <= L-q-1 = G-q-1`,
and `Z_L := {p in {0,1}^q : E_s(p) = 0 for every 1 <= s <= G-q-1}`.

`cut_g := sum_c (p_c - p_{c+g})^2` counts the `c` with `p_c != p_{c+g}`
(indices mod `q`), so `cut_g(p) = 0` iff `minperiod(p) | g`, and
`locus(g) := {p : minperiod(p) | g}`. Since `sum Delta = 0`,
`sum_c Delta_c^2 = cut_rho`. The **stratum** is `locus(g_1)`; on it
`p_{x+k} = p_x` for every `x`, and the slip structure (Lemma E-FIX plus
Corollary 2.2 of [x10-o3-kg-506.md](x10-o3-kg-506.md), audited R-O3KG) gives
`e_x = 0` for `x < K` and `e_x = -Delta_{x-rho}` for `K <= x < G`, so `b` is
supported on `[0,d) u [m-k,m)`.

Two exact identities are imported at their audited scope:

- **Theorem D-ZERO** (audited, R-O3SY-1): the full `D`-system is equivalent
  to `b = 0`, equivalent to `minperiod(p) | gcd(q,k,G) = g_12`.
- **Theorem LOCUS-ZERO** (audited): `locus(g_12) <= Z_L` for every `L`.

## 2. Claim S, exactly

**Claim S** (as stated in [x10-o3-kg-506.md](x10-o3-kg-506.md) Sec. 3.1,
after R-O3ID2-1). For every `c = 2` instance with `L = G`, every
`p in locus(g_1)` that is `E`-zero satisfies `b = 0`. Equivalently, by
D-ZERO and LOCUS-ZERO,

```
Claim S':   Z_L  ∩  locus(g_1)  <=  locus(g_12).
```

Here `q >= 2` is a period of `p` and the quantifier is over the whole
`g_1`-subcube of the binary `q`-cube (`p` need not be primitive at `q`).
In the genuine `c=2` class one has `minperiod(p) = q`, so for `g_1 < q` the
intersection `locus(g_1) ∩ {minperiod = q}` is empty; Claim S is a stronger
statement than the one needed on the class, and it is the stronger statement
that is proved below. (`q | k` makes `g_1 = q` and the stratum the whole
cube.)

## 3. Lemma SLIDE (PROVED)

**Lemma SLIDE.** Let `q >= 2`, `p` a binary `q`-periodic word, `g := g_1 =
gcd(q,k)`, `h := q/g`, and `F_r := D_{r+g} - D_r` for `r >= 1` (defined
whenever both indices are `< m`). Then for every `1 <= s <= G-q-1`,

```
E_s = D_{s+q} - D_s = sum_{t=0}^{h-1} F_{s+t g}.
```

*Proof.* Telescoping: `sum_{t=0}^{h-1} (D_{s+(t+1)g} - D_{s+t g}) =
D_{s+h g} - D_s = D_{s+q} - D_s`. `[]`

No stratum hypothesis is used. The identity is exact for every `p`.

## 4. Theorem K-EDGE-STRAT (PROVED)

Throughout this section `q >= 2`, `d = q D0`, `G >= 1`, `k >= q` with
`k < G`, `K = G-k`, `m = G+d`, `rho = G mod q`, and `p in locus(g_1)`
(so `p` is `g_1`-periodic and `g_1 | k`). The block split of
[x10-o3-kedge-506.md](x10-o3-kedge-506.md) Sec. 2 applies verbatim:
`D_s = Lin_SS + Lin_TT + Q_SS + Q_TT + Q_ST + Q_TS` with the six pieces
defined there.

### 4.1 Lemma TAIL-VANISH-GEN (PROVED)

**Lemma TAIL-VANISH-GEN.** Under the hypotheses above, for every
`1 <= s <= K+q`,

```
Lin_TT + Q_TT = 0.
```

*Proof.* The computation of Lemma TAIL-VANISH (R-O3KE) is re-derived with
the period replaced by `g := g_1`. For `1 <= r <= k`, `j = m-r` lies in the
tail, `b_{m-r} = -Delta_{-r}`, `w_{m-r-s} = p_{rho-r-s}` and
`w_{m-r+s} = p_{rho+s-r} - [r<=s] Delta_{s-r}` (the wrap uses `r+s <= m`,
which holds because `r <= k` and `s <= K+q`). Hence

```
Lin_TT + Q_TT = -sum_{r=1}^{k} Delta_{-r}(p_{rho-r-s}+p_{s-r}).
```

The summand is `g`-periodic in `r` (`p` and `Delta` are `g`-periodic), and
`k` is a multiple of `g`, so the sum is `(k/g)` times one full period:

```
sum_{r mod g} Delta_{-r}(p_{rho-r-s}+p_{s-r})
  = F_g(s-rho) + F_g(-s),
F_g(a) := sum_{j<g} Delta_j p_{j-a} = R_g(a+rho) - R_g(a),
R_g(t) := sum_{j<g} p_j p_{j+t}.
```

`R_g` is `g`-periodic and even, so
`F_g(s-rho) + F_g(-s) = [R_g(s)-R_g(s-rho)] + [R_g(s-rho)-R_g(s)] = 0`. `[]`

This is the repaired Lemma TAIL-VANISH of R-O3KE with the full-period sum
extended from `q` to the actual period `g_1`; at `q | k` it is the audited
lemma.

### 4.2 Lemma CROSS-GEN (PROVED)

**Lemma CROSS-GEN.** Under the same hypotheses:

- if `1 <= s <= K`: `Q_ST = Q_TS = 0`;
- if `s = K+q`: `Q_ST = -cut_rho` and `Q_TS = 0`.

*Proof.* `Q_TS` is always empty: `j in [m-k,m)` gives `j >= d`, so
`j+s < d` is impossible. `Q_ST` needs `j < d` and `j+s >= m-k = d+K`, i.e.
`j >= d+K-s`. For `s <= K` this lower bound is `>= d`, so there is no
`j < d`. For `s = K+q`, `j in [d-q,d)`, and `b_{j+s} = e_{j+s-d}` (the
index is in `[0,G)` because `j+s <= d-1+K+q = m-1-(k-q) < m` for `k >= q`).
Writing `x = j+s-d = j+K+q-d`, the slip structure gives
`b_{j+s} = -Delta_{x-rho}`. Modulo `g`,

```
x - rho = j + K + q - d - rho = j - k + q + (K - (rho-k)) = j (mod g),
```

because `g | q`, `g | d`, `g | k` and `G = K+k = rho (mod q)` implies
`K = rho-k (mod q)`, hence modulo `g`. `Delta` is `g`-periodic, so
`b_{j+s} = -Delta_j`. Therefore
`Q_ST = -sum_{j=d-q}^{d-1} Delta_j^2 = -cut_rho`, the last equality because
`q` consecutive values of `j` run through one full period of the
`q`-periodic `Delta`. `[]`

The audited CROSS (R-O3KE) is the case `q | k`; the only new input is that
the index difference is a multiple of `g_1` rather than of `q`.

### 4.3 Theorem K-EDGE-STRAT (PROVED)

**Theorem K-EDGE-STRAT.** Let `q >= 2`, `D0 >= 1`, `d = q D0`, `G >= 1`,
`rho = G mod q`, `k` with `q <= k < G`, `K = G-k`, and `p in locus(g_1)`.
Then, with `m = G+d`,

```
(a)  D_s = 0          for every 1 <= s <= K,
(b)  D_{K+q} = -cut_rho.
```

*Proof.* Lemma START-VANISH (R-O3KE, stated for `k >= q` and every binary
`q`-periodic `p`) gives `Lin_SS + Q_SS = 0` for every `1 <= s <= K+q`;
Lemma TAIL-VANISH-GEN gives `Lin_TT + Q_TT = 0`; Lemma CROSS-GEN supplies
the cross terms. For `s <= K` all six pieces vanish, giving (a). For
`s = K+q` all six pieces vanish except `Q_ST = -cut_rho`, giving (b). `[]`

At `q | k` the stratum is the whole cube and this is the audited K-EDGE
(R-O3KE-1..4); the new content is `q ∤ k` on the stratum.

### 4.4 Corollary CLAIM-S-EDGE (PROVED)

**Corollary CLAIM-S-EDGE.** Let `q >= 2`, `d = q D0`, `G > 5d`,
`1 <= k < G` with `k >= q+1`, and `p in locus(g_1)` be `E`-zero. Then
`cut_rho = 0` and `b = 0`.

*Proof.* `K = G-k >= 1` and `K <= G-q-1` because `k >= q+1`, so `E_K` is
one of the vanishing `E`-forms. By Theorem K-EDGE-STRAT,
`E_K = D_{K+q} - D_K = -cut_rho`, hence `cut_rho = 0`. On the stratum
`minperiod(p) | g_1`, and `cut_rho = 0` gives `minperiod(p) | rho`, hence
`minperiod(p) | gcd(g_1,rho)`. Then `Delta = 0`, and `e_x = -Delta_{x-rho}`
on `[K,G)`, so `b = 0`. `[]`

## 5. Theorem CLAIM-S-LOW: the `k < q` case (PROVED)

**Theorem CLAIM-S-LOW.** Let `q >= 2`, `d = q D0`, `G > 5d`, `1 <= k < q`,
`g := g_1 = gcd(q,k)`, and `p in locus(g)` be `E`-zero at `L = G`. Then
`b = 0`.

*Proof.* If `g = 1` then `p` is constant, `Delta = 0` and `b = 0`. Assume
`2 <= g < q`. Put `h = q/g` and `F_r = D_{r+g}-D_r` for `1 <= r <= G-g-1`.
By Lemma SLIDE, `E_s = sum_{t<h} F_{s+t g}`. For
`1 <= s <= G-q-g-1`, both `E_s` and `E_{s+g}` are in the `E`-system, so
`E`-zero gives

```
0 = E_s - E_{s+g} = F_s - F_{s+h g} = F_s - F_{s+q}.          (5.1)
```

Let `K = G-k`. At `q' = g` the integer `k` is a positive multiple of `q'`
with `k < G`, so the audited K-EDGE (R-O3KE, Sec. 4.3 above at `q'|k`)
gives `D_s = 0` for `1 <= s <= K`. Hence `F_r = D_{r+g}-D_r = 0` for
`1 <= r <= K-g`.

Now `K-g = G-k-g >= G-q-g > 5q-q-q > q-1` (using `G > 5d >= 5q`,
`k < q`, `g < q`). Fix `r` with `1 <= r <= G-g-1` and write `r = r0 + t q`
with `r0 in [1,q]`. Then `r0 <= q <= K-g`, so `F_{r0} = 0`, and each step
`F_{r0+(j+1)q} = F_{r0+j q}` is (5.1) at `s = r0+j q`, whose lower index is
at most `r-q <= G-g-1-q`, hence inside the range. Therefore `F_r = 0` for
every `1 <= r <= G-g-1`, i.e. the `E`-system at `q' = g` vanishes.

Finally apply the audited Corollary CLAIM-S-QK at `q' = g` (for `k >= 2g`)
or Corollary CLAIM-S-BAND at `q' = g` (for `k = g`, where
`G > 5d >= 5g > 3g-1 = 2k+q'-1`): its hypotheses hold (`g >= 2`,
`g | d`, `G > 5d`, `g | k`, `k < G`), and it concludes `cut_rho = 0` and
`b = 0`. `[]`

## 6. Theorem CLAIM-S (PROVED)

**Theorem CLAIM-S.** Let `q >= 2`, `d = q D0`, `G > 5d`, `L = G`, and
`1 <= k < G`. Let `p` be a binary `q`-periodic word with
`minperiod(p) | g_1`. If `p` is `E`-zero, then `b = 0` (and `cut_rho = 0`).

*Proof.* Let `g = g_1`. If `g = 1`, `p` is constant and `b = 0`. If `g = q`,
this is the audited Corollary CLAIM-S-QK (R-O3KE) for every `k` a multiple
of `q` (the `k = q` case is Corollary CLAIM-S-BAND, R-O3BD-1). If
`2 <= g < q`, then `k` is not a multiple of `q`. For `k >= q+1` use
Corollary CLAIM-S-EDGE; for `k < q` use Theorem CLAIM-S-LOW. `[]`

Consequently Claim S' holds: on the stratum, an `E`-zero word lies in
`locus(g_12)`. The case `g_1 < q` is no longer open.

## 7. The `q | k` case of Z-G-LOCUS

### 7.1 Exact statement at `L = G` (PROVED, imported audited)

**Theorem ZGLOCUS-QK (R-O3KE).** Let `q >= 2`, `d = q D0`, `G > 5d`,
`k` a positive multiple of `q` with `k < G`, and
`Z_G := {p in {0,1}^q : E_s(p) = 0 for 1 <= s <= G-q-1}`. Then
`Z_G = locus(g_12) = locus(gcd(q,G))`.

This is exactly the `q | k` case of `Z-G-LOCUS` at `L = G`
(Z-G-LOCUS itself is the inclusion `Z_G <= locus(g_12)` for `q ∤ k`, still
a CONJECTURE). The inclusion `Z_G <= locus(g_12)` is Corollary CLAIM-S-QK
(`g_1 = q`); the reverse inclusion is Theorem LOCUS-ZERO (audited). In
particular `b = 0` on `Z_G`.

### 7.2 Explicit linear certificates (PROVED)

At `L = G` and `q | k`, with `rho = G mod q`:

- if `k >= 2q` (so `K = G-k` satisfies `1 <= K <= G-q-1`),
  Theorem K-EDGE gives `D_K = 0` and `D_{K+q} = -cut_rho`, hence

  ```
  cut_rho = -E_K = D_K - D_{K+q};
  ```

- if `k = q`, Theorem BAND-GEN (R-O3BD-1) gives

  ```
  cut_rho = 2 sum_{s=K-q+1}^{G-q-1} E_s.
  ```

Both are exact linear certificates expressing `cut_rho` in the span of the
`E_s` on the whole cube; the span census of [x10-o3-kg-506.md](x10-o3-kg-506.md)
Sec. 6 is consistent with them.

### 7.3 The all-`L` strengthening is REFUTED exactly

**Proposition ZGLOCUS-ALL-L-FAIL.** The statement "for every admissible
`L` (`5m < 6L`, `L <= m`), `Z_L <= locus(g_12)`" is false. The smallest
witness is

```
q = 2, d = 2, G = 17, k = 2 (so q | k), L = 16, p = 01 (mask 1).
```

m = 19, h = m-L = 3, 5m = 95 < 96 = 6L, rho = G mod 2 = 1,
g_12 = gcd(2,2,17) = 1. Exact values: `E_s(p) = 0` for every
`1 <= s <= L-q-1 = 13`, `cut_rho = cut_1 = 2`, and
`b` is supported at `{0,1,17,18}` with `(b_0,b_1,b_17,b_18) = (-1,1,1,-1)`.
Hence `p in Z_L` but `p not in locus(1)`, so `Z_L` is not contained in
`locus(g_12)`. Note `minperiod(p) = q = 2`, so this is a genuine
primitive instance; it shows that the `q | k` case is a statement about the
slice `L = G`, not about every admissible `L`, and that `q = 2` is not
exempt (Corollary Q2-COMPLETE covers the non-orbit `k`).

Minimality in the pinned family: `L = 16` is the smallest admissible `L`
(`6L > 5m = 95` forces `L >= 16`); `q = 2` is the smallest possible; and
`G = 17` is the smallest `G` with a witness in the exact scan
`q <= 4`, `D0 <= 2`, `G < 17`, every `rho`, every `k` with `q | k`,
every admissible `L <= G` (COMPUTED exact, pinned in the verifier). This does
not affect the `L = G` conjecture, which is only about the slice `L = G`.
*(Audit repair R-O3CL-1, 2026-12-22: the sentence said "every admissible `L`",
but the packet verifier's scan is `L <= G` only; it is narrowed to the pinned
family. The audit verifier additionally scans every admissible `L <= m` and
finds no witness for `G < 17` either, so the claim itself is unchanged.)*

## 8. What is proved and what remains

**Proved here (pending independent audit).**

- Lemma SLIDE; Lemma TAIL-VANISH-GEN; Lemma CROSS-GEN; Theorem
  K-EDGE-STRAT; Corollary CLAIM-S-EDGE; Theorem CLAIM-S-LOW.
- **Theorem CLAIM-S** (all `g_1`, from the above and the audited
  `q | k` case).
- Proposition ZGLOCUS-ALL-L-FAIL (exact witness).

**Imported audited at the stated scope.** `TWO-ARC-CLASS`, `C2-FORM`,
`C2-DEFECT`, the `E`-system, Lemma E-FIX, Lemma START-VANISH, Theorem
K-EDGE, Corollary CLAIM-S-QK (R-O3KE), Corollary CLAIM-S-BAND (R-O3BD-1),
Theorem D-ZERO (R-O3SY-1), Theorem LOCUS-ZERO, Corollary Q2-COMPLETE and
Theorem Z-RHO0 (R-O3ZG).

**Computed exact, complete only for the stated ranges.** The verifier's
family scans: the sliding identity, the seed, the reduction to `q' = g_1`,
Claim S on `q <= 6`, K-EDGE-STRAT on `q <= 5`, the `q | k` certificates, and
the minimal witness family.

**Open (unchanged).**

- `Z-G-LOCUS` at `L = G` for `q ∤ k` (a CONJECTURE), `Z-UNION` for
  `L < G`, the `L < G` symmetry, the reverse restriction direction.
- `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d`.
- O3 proper: `(P-sound)` for a branch on `R1reg \ W_R1`, etc.
- `c = 3`.

`O3` stays **OPEN**, `E16` stays **OPEN**, no leaf is upgraded and
milestone 2 is not complete.

## 9. Verification

[verify_506_x10_o3_claim.py](verify_506_x10_o3_claim.py) (standard library
only, exact integers, no randomness, no floating point in any decision;
every count is asserted against a literal pin in `PINS`, every block failure
is fatal -- `check` raises `CheckError` and `main` propagates it -- and
`--mutate` runs nine semantic mutations, each of which must be detected):

- **A** (`692` checks). The `C2-DEFECT` formula against the definitional
  `2m`-circle ordered-pair count, for every `p` and every `s in [0,m)`, on
  four pinned instances.
- **B** (`568` checks). Lemma SLIDE: `E_s = sum_{t<h} F_{s+t g}` for every
  `p` in the `g`-subcube and every `s`, on four pinned instances.
- **C** (`640` checks). The seed: at `q' = g`, `D_s = 0` for `1 <= s <= K`
  on the same instances.
- **D** (`14` `E`-zero words, including non-constant ones). `E`-zero
  implies `F_s = F_{s+q}` and then `E^(g) = 0`, on instances with
  non-constant `E`-zero words.
- **E** (`976` `E`-zero words over `488` instances). Claim S: every
  `E`-zero stratum word has `b = 0` and `cut_rho = 0`, for
  `q in {3,4,5,6}`, `D0 in {1,2}` where applicable, `T in {6,7}`,
  `rho in {1,q-1}`, every `k`.
- **F** (`11470` lags over `132` instances, `622` words with
  `cut_rho != 0`). Theorem K-EDGE-STRAT for every `k >= q`, every `p` in the
  stratum: `D_s = 0` for `s <= K` and `D_{K+q} = -cut_rho`.
- **G** (`36` instances, `600` words with `cut_rho != 0`, `72` `E`-zero
  words). At `L = G`, `q | k`: `E`-zero iff `cut_rho = 0` iff `b = 0`, and
  the pinned linear certificates of Sec. 7.2.
- **H**. The witness `(2,2,17,2,16,01)`: `E`-zero, `cut_rho = 2`,
  `b != 0`, admissible; and the cross-`q` no-witness check for
  `q <= 4`, `D0 <= 2`, `G < 17` (`408` evaluated word instances).
  *(Audit repair R-O3CL-2, 2026-12-22: the `408` count is over
  `(tuple, word)` evaluations, not triples.)*
- **M** (`--mutate`, `9/9` caught). Semantic mutations: the circular
  quadratic part; the sliding sum with `h-1` terms; the seed range extended
  by one; the `E`-range shortened by one; the cut off by one; the edge sign
  flipped; the `K` index shifted; the witness `L` moved to `17`; the witness
  cut changed.

Default run `OK` with counts `[692, 568, 640, 14, 976, 11470, 36, 1]` in
about `1.5` s; `--mutate` `OK mutations 9/9`. Peak memory is a few tens of
MB, far below `1.5` GB, and the run is far inside the `20`-minute budget.
`python3 docs/research/verify_506_m2_gap_map.py` prints `OK` and
`python3 scripts/check-research-docs.py` passes.

## 10. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on
the near-full band `R1`, gap-map entry E16), `c = 2` at `L = G`: (1) the
`g_1 < q` part of Claim S, stated exactly and proved or the exact
obstruction; (2) the `q | k` case of Z-G-LOCUS in general, stated exactly
and proved or refuted; (3) exactly what is proved and what remains for O3.

**Result.** (1) **Claim S is PROVED for every `g_1`** (Theorem CLAIM-S):
the new Theorem K-EDGE-STRAT settles `k >= q+1` directly, and the new
Theorem CLAIM-S-LOW settles `k < q` by reducing the step-`q` `E`-system to
the step-`g_1` one and invoking the audited `q | k` result at `q' = g_1`.
(2) The `q | k` case of Z-G-LOCUS at `L = G` is **PROVED** (imported
audited, R-O3KE): `Z_G = locus(g_12)` for every `d = q D0` and `G > 5d`,
with explicit linear certificates; its all-`L` strengthening is
**REFUTED exactly** at `(2,2,17,2,16,01)`, where `E` is zero for
`s <= 13` but `cut_rho = 2` and `b != 0`. (3) `O3` and `E16` stay
**OPEN**; `Z-G-LOCUS` for `q ∤ k`, `Z-UNION` for `L < G`, `E-FORCE` for
`rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` remain open.

**Epistemic class.** Analytical proofs new here: Lemma SLIDE, Lemma
TAIL-VANISH-GEN, Lemma CROSS-GEN, Theorem K-EDGE-STRAT, Corollary
CLAIM-S-EDGE, Theorem CLAIM-S-LOW, Theorem CLAIM-S (using the audited
`q | k` case). Imported audited at their audited scope: `TWO-ARC-CLASS`,
`C2-FORM`/`C2-DEFECT`, the `E`-system, Lemma E-FIX, Lemma START-VANISH,
Theorem K-EDGE, Corollary CLAIM-S-QK, Corollary CLAIM-S-BAND, Theorem
D-ZERO, Theorem LOCUS-ZERO, Theorem Z-RHO0, Corollary Q2-COMPLETE.
Exact finite computations, complete only for the stated ranges: the
verifier's scans. Conjecture, unchanged: `Z-G-LOCUS` for `q ∤ k`. The note
is UNAUDITED; the new theorems require independent audit before promotion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `c = 2` with
`5m < 6L`; `L = G` (so `h = d` and `G > 5d`); `q | d`; binary alphabet in
the finite sections; exact arithmetic; `p` ranges over binary `q`-periodic
words (the `g_1`-subcube in Claim S). No claim depends on `ID-CUT`,
`LIMIT-Z`, `E-FORCE`, `ROT-CLS-(1)` or `D-IND`.

**Evidence.** Secs. 3-7 and
[verify_506_x10_o3_claim.py](verify_506_x10_o3_claim.py) (`692`
definitional defect checks, `568` sliding identities, `640` seed checks,
`14` `E`-zero words in the reduction including non-constant ones, `976`
`E`-zero words in the Claim S scan, `11470` K-EDGE-STRAT lags, the `q | k`
certificates with `600` nonzero-cut words, the pinned minimal witness, `9/9`
semantic mutations caught; `OK` default and `--mutate`), plus the audited
statements listed above.

**Failed approaches.** None retried. In particular this note does not
retry: rotation arguments (refuted at `q = 6`, R-O3SY); the ideal-membership
route as a reduction (exactly the conjecture, R-O3ZG); plain reversal and
form permutations (R-O3S0); the pure cone argument (R-O3ED); both cuts from
`ID-CUT` (CONJECTURE, R-O3ID-1/R-O3IC-2); `LIMIT-FORCE(1)` (false, R-O3RZ);
the fixed-instance span (R-O3S-5); the `d`-step periodicity (R-O3S-2); and
the direct "`e = 0` on the stratum" argument (refuted: `e` is
`-Delta(x-rho)` on `[K,G)` unless `minperiod | rho`).

**Recommended next packet.** (i) An independent audit of this note and
verifier. (ii) `Z-G-LOCUS` at `L = G` for `q ∤ k`: with Claim S proved, the
remaining primitive case is where `p` has minimal period `q` and is not in
`locus(g_1)`, so the `Z-UNION` route `Z_G <= locus(g_1) u locus(g_2)` would
give `b = 0` in both branches (Claim S at `k`, CLAIM-S-QK at `G-k`); the open
content is `Z-UNION`. (iii) `Z-UNION` for `L < G`, `E-FORCE` for
`rho != 0`, `ROT-CLS-(1)` for `h >= 2d`. (iv) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3claim-20261222`, based on
`origin/optimal-noisy` (`1d4ce216`); this note, its verifier and the O3
gap-map update are committed there (signed commit, `Co-authored-by` per
AGENTS.md).

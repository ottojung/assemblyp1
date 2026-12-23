# O3 `c = 2`: Lemma PERIOD is PROVED for every `q` -- the limit forms are explicit -- and with it `ID-CUT`, `S0(q,rho,t) <= q+t-1`, and `E-FORCE`/`ROT-CLS-(1)` at the whole short end of `d = q` (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note with an analytical proof and exact finite checks;
independently audited 2026-12-21**
([x10-o3-period-506-review.md](x10-o3-period-506-review.md), PASS with
repairs R-O3PR-1 to R-O3PR-4 below). No Lean formalization, no milestone
completion, no leaf upgraded.
Issue #506, milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3period-20261221`, based on `origin/optimal-noisy`
(`a8d51802`); reconciled on
`origin/research/506-s50-o3period-20261223` (`4fb15dd2`). The exact verifier is
[verify_506_x10_o3_period.py](verify_506_x10_o3_period.py); the independent
audit verifier is
[verify_506_x10_o3_period_audit.py](verify_506_x10_o3_period_audit.py).

**Audit repair note (2026-12-21, R-O3PR-1 to R-O3PR-4).** Independently
audited in [x10-o3-period-506-review.md](x10-o3-period-506-review.md) with
[verify_506_x10_o3_period_audit.py](verify_506_x10_o3_period_audit.py)
(written from scratch, no code shared with the packet verifier: an exact
quadratic-form engine over `p_0..p_{q-1}`). Every theorem is re-derived and
recomputed; four repairs are applied (three narrowings in this note and one
numeric correction in the O3 gap-map paragraph) and no theorem or finite
count changes. R-O3PR-1: the header's "the reduction condition `G >= S0+q+k`
cannot hold there for any `S0 >= 1`" is false for the middle range as a
whole -- at `(8,8,44,44,21)`, `rho = 4`, `S0 = 4`, `G = 44 >= 33` -- and is
narrowed to the boundary `k >= G-q+1`. R-O3PR-2: in the LIMIT-FORM proof the
`phi` index is `-Delta(u)`, not `-Delta(u-rho)`, since `G = rho (mod q)`; the
conclusion `Phi1 = Phi2` is unchanged. R-O3PR-3: the scaling-route sentence
of Sec. 5.3 is withdrawn -- the identity is asserted only at `g`-periodic
`p`, where both sides vanish, so it cannot prove `LIMIT-Z` in full.
R-O3PR-4: the O3 gap-map paragraph's `1316`/`4438` figures are not
reproducible and are replaced by the verifier's `28880`/`33560` (and
`172016`/`193168` with `--deep`).

This packet continues the `c = 2` chain after the audited packets
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md)
([review](x10-o3-forceshort-506-review.md), repairs R-O3FS-1..6),
[x10-o3-idcut-506.md](x10-o3-idcut-506.md)
([review](x10-o3-idcut-506-review.md), R-O3IC-1..3),
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md)
([review](x10-o3-s0bound-506-review.md), R-O3SB-1..6),
[x10-o3-short-506.md](x10-o3-short-506.md)
([review](x10-o3-short-506-review.md), R-O3SH-1..3),
[x10-o3-s0-506.md](x10-o3-s0-506.md)
([review](x10-o3-s0-506-review.md), R-O3S0-1..6),
[x10-o3-revz-506.md](x10-o3-revz-506.md)
([review](x10-o3-revz-506-review.md), R-O3RZ-1..2),
[x10-o3-limitz-506.md](x10-o3-limitz-506.md)
([review](x10-o3-limitz-506-review.md), R-O3LZ-1..4),
[x10-o3-limit-506.md](x10-o3-limit-506.md)
([review](x10-o3-limit-506-review.md), R-O3L-1..6),
[x10-o3-force-506.md](x10-o3-force-506.md)
([review](x10-o3-force-506-review.md), R-O3F-1..4),
[x10-o3-dindfix-506.md](x10-o3-dindfix-506.md)
([review](x10-o3-dindfix-506-review.md), R-O3DF-1),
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
`base6..10` and the `ROT-CLS-(1)` chain `rotcls..rotcls5` with their reviews.
**All repairs stay in force.** The audited statements are used only at their
audited scope: `TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, `E-SYSTEM`
(unconditional, R-O3RC2-1), Lemma E-FIX, Lemma E-RHO0, Theorem E-FORCE-0,
Theorem EFORCE-ROTCLS (R-O3R-3), Lemma CUT-A-KERNEL, Theorem M-IND,
Corollary `L-IND` (R-O3L), Theorem LIMIT-REDUCTION (R-O3F, R-O3L),
Theorem TAIL-CUT and Corollary LIMIT-CONTAIN (R-O3LZ), and Theorem REFL
(R-O3SH-2, bijection only).

The packet asked, in order: (1) prove Lemma PERIOD for all `q` (an
`E-ID`-type identity) or prove `S0(q,rho,t) <= q+t-1` in general; (2) if
neither, give the exact obstruction; (3) state exactly what is proved and
what remains for O3.

What is obtained:

- (1) **Lemma PERIOD is PROVED for every `q`**, in the stronger form: for
  every `q >= 2`, every `rho in [0,q)`, every `k >= 1` and every `s >= k`,
  `L_{s+q}(q,rho,k) = L_s(q,rho,k)` as quadratic forms in `p` (Sec. 3,
  from the explicit limit form of Theorem LIMIT-FORM). The threshold
  `s >= k` is sharp (Sec. 3.3, COMPUTED exact).
- (1') **Theorem ID-CUT is PROVED for every `q`**: `L_s(q,rho,k) = -cut_k`
  for every `rho`, every `k >= 1` and every `s >= k` with `s = rho (mod q)`;
  in particular `L_{q+rho} = -cut_k` when `k <= q+rho`, i.e. for every
  `t < q` (Sec. 4). This settles, as a theorem, the identity that
  [x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) and
  [x10-o3-idcut-506.md](x10-o3-idcut-506.md) had left as a CONJECTURE.
- (1'') **`S0(q,rho,t) <= q+t-1` is PROVED** for every `q >= 2`, `rho in
  [0,q)` and `t < q` (Corollary S0-BOUND-STRONG, Sec. 5.1); in fact
  `S0(q,rho,t) <= min(q+rho, q+t-1)`. Hence Corollary SHORT-CLOSE of
  [x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) is unconditional:
  `E-FORCE` holds and `ROT-CLS-(1)` holds for every `h` at **every**
  admissible `d = q` short-end remainder instance, for every `q` (Sec. 5.2).
  Together with the audited Corollary SHORT-FORCE (`d >= 2q`) this settles
  the short end `t = G-k in [1,q-1]`, `q ∤ k`, for every `d`.
- (2) **The frontier is stated exactly** (Sec. 6): the middle `k` range at
  `d = q` (`min(k,G-k) >= q`) stays **OPEN** -- no bound on `S0` settling the
  whole range is proved, and the reduction condition `G >= S0+q+k` fails at
  `k >= G-q+1` for every `S0 >= 1` (R-O3PR-1) -- and `c = 3` is
  **NOT STARTED**. `LIMIT-Z` in full stays a **CONJECTURE**, but it is now
  reduced to a single statement: the tail zero set is proved to be the
  shift-`gcd(q,k)` locus (Theorem TAIL-LOCUS, Sec. 5.3), so only the
  reverse inclusion on the prefix `s < k` is missing.

**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma E-ID-BAND: `D_{s+q}-D_s` = band difference + `Delta` boundary | **PROVED HERE** (Sec. 2) |
| 2 | Theorem LIMIT-FORM: `L_s = -R(s) + sum_j Delta_j (F(s+j) - F(rho-s+j))` for `s >= k` | **PROVED HERE** (Sec. 3.1) |
| 3 | Lemma PERIOD: `L_{s+q} = L_s` for every `s >= k` (in particular `s >= t`, `t < q`) | **PROVED HERE** (Sec. 3.2) |
| 4 | Sharpness of the threshold `s >= k` | **COMPUTED exact** (Sec. 3.3) |
| 5 | Theorem ID-CUT: `L_s(q,rho,k) = -cut_k` at every `s >= k`, `s = rho (mod q)` (in particular `L_{q+rho}` when `k <= q+rho`) | **PROVED HERE** (Sec. 4) |
| 6 | `S0(q,rho,t) <= min(q+rho, q+t-1)`, `t < q` | **PROVED HERE** (Sec. 5.1) |
| 7 | `E-FORCE` and `ROT-CLS-(1)` (every `h`) at every admissible `d = q` remainder instance | **PROVED** (Sec. 5.2, on the audited SHORT-CLOSE imports) |
| 8 | Theorem TAIL-LOCUS: the zero set of `{L_s : s >= k}` is the shift-`gcd(q,k)` locus | **PROVED HERE** (Sec. 5.3) |
| 9 | `LIMIT-Z` in full | **CONJECTURE** (reduced to the reverse inclusion on the prefix `s < k`, Sec. 5.3; proved at `k = 1`, computed at `q <= 8`, `k < 2q` here and `q <= 6` in the chain) |
| 10 | Middle `k` range at `d = q` (`min(k,G-k) >= q`) | **OPEN** (Sec. 6) |
| 11 | `E-FORCE` for `rho != 0` in general | **OPEN** (middle `k` only; the short end is item 7) |
| 12 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` in general | **OPEN** (same) |
| 13 | `c = 3` | **NOT STARTED** |
| 14 | O3 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

Labels used: **PROVED** (a complete argument in this note or an imported
audited theorem at its audited scope), **COMPUTED exact** (an exact finite
computation, complete only for the stated range), **CONJECTURE**, **OPEN**,
**CONDITIONAL**, **NOT STARTED**. There is no floating-point computation.

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with `S = X A`, `T = X X`
(Lemma `C2-FORM`, audited): `m` with `5m < 6L`, `d in [1,m)`, `G = m-d`,
`r = m mod d`, `u = w[:d] in {0,1}^d`, `w = u^{floor(m/d)} u[:r]` the
length-`m` prefix of the `d`-periodic word `p = u^infty` (R-RC1-1), `q` the
minimal period of `u` (so `q | d`), `P = w[:G]`, `v = w[G:m]`,
`z = rot_k(P)`, `S = w+v+z`, `T = w+w`, `h := m-L`. In the regime `G >= L`
one has `h >= d`.

Write `d = q D0`, `G = q T + rho` with `0 <= rho < q`,
`Delta_a := p_{a+rho} - p_a`, `F(a) := p_{a+k} - p_a`,
`H(a) := p_{a+k-rho} - p_a`, `t := G-k` and
`cut_t(p) := sum_c (p_c - p_{c+t})^2`. The defect is
`D_s := n_11(S,s) - n_11(T,s)` and `E_s := D_{s+q} - D_s`. The limit form is

```
L_s(q,rho,k) := E_s at any instance with G = rho (mod q) and G >= s+q+k
                (well defined by Lemma M-IND and Corollary L-IND, audited)
S0(q,rho,k)  := the least S such that no primitive p has L_s(p) = 0
                for every 1 <= s <= S
LIMIT-FORCE(q,rho,k,S0): no primitive p has L_s(p) = 0 for every s <= S0
```

`k` is a **non-orbit** when `q ∤ k` and `q ∤ (G-k)`. `E-FORCE` (at a
non-orbit `k`) is `Z_L` primitive-free; it implies `ROT-CLS-(1)` for every
`h` by Theorem EFORCE-ROTCLS (audited, R-O3R-3). Theorem REFL (audited)
states `D_s(G,k,p) = D_s(G,G-k,p')` for `p'_j := p_{rho-1-j mod q}`, so
`E-FORCE` and `ROT-CLS-(1)` are equivalent at `k` and `G-k` (the set
equality `Z_L(k) = Z_L(G-k)` is not claimed; only the bijection, R-O3SH-2).

The exact remainder set (R-O3S0-1) is `{k : G-k in [1,q-1], q ∤ k}`. At
`d = q` admissibility gives `G > 5q`, hence `G >= 5q+1` and
`L >= floor(5(G+q)/6)+1 >= 5q+1`.

Throughout this note, for a binary `q`-periodic word `p` all indices are
read modulo `q`, and

```
F(a) := p_{a+k} - p_a,   Delta(a) := p_{a+rho} - p_a,
R(s) := sum_{c<q} F(c) F(c+s),   S(a) := sum_{c<q} p_c p_{c+a},   P := sum_{c<q} p_c.
```

`S(a) = S(-a)` and `cut_k = 2P - 2S(k)`. All forms are multilinear quadratic
polynomials in `p_0..p_{q-1}` modulo `p_i^2 - p_i`; by Lemma BASIS-2 of
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) (PROVED, audited) such a
form is determined by its values at the `1+q+q(q-1)/2` points of weight
`<= 2`, which is how the verifier checks form identities exactly.

**Repairs in force (not reopened here).** R-O3FS-1..6, R-O3SB-1..6,
R-O3IC-1..3, R-O3SH-1..3, R-O3S0-1..6, R-O3RZ-1..2, R-O3LZ-1..4, R-O3L-1..6,
R-O3F-1..4, R-O3DF-1, R-O3M-1..3, R-O3S-1..5, R-O3R-1..6, R-O3E-1..3,
R-O3B11-1..3 and the base/rotcls repairs. In particular: `LIMIT-FORCE(1)` is
**false** (R-O3RZ-1); `LIMIT-Z` in full is a **CONJECTURE** and only
Corollary LIMIT-CONTAIN is proved (R-O3LZ-2, R-O3IC-1); the `d = q`
junction split is locus-only; the fixed-instance span certificate fails for
`k` near `G` (R-O3S-5); the remainder set is the repaired one above; the
`rho = 0` periodicity is E-RHO0's all-`s` circulant form, not `ID-CUT-0`
(R-O3FS-5).

## 2. Lemma E-ID-BAND (PROVED)

This section proves the band identity at `d = q`, which is the instance the
limit forms need. (Lemma E-ID of [x10-o3-eid-506.md](x10-o3-eid-506.md) is
stated there for general `d` and labelled "checked, no general proof
claimed"; the `d = q` case below is proved here, the general-`d` case is not
reopened.)

**Lemma E-ID-BAND.** In the limit regime `d = q`, `m = G+q`,
`G = rho (mod q)`, for every binary `q`-periodic `p` and every
`0 <= s <= G-q`:

```
D_{s+q} - D_s = sum_{x<G-s-q} e_x e_{x+s+q} - sum_{x<G-s} e_x e_{x+s}
              + sum_{j<q} Delta_j e_{s+j} - sum_{j<q} Delta_j e_{G-s-q+j},
```

where `e_x = z_x - P_x` for `x in [0,G)`.

*Proof.* Let `w = p^infty[:m]`, so `w_x = p_x` for `x in [0,m)`, and let
`b = (v z) - w`, a word of length `m`. Since the first `q` letters of `v z`
are those of `p` shifted by `rho` and the remaining `G` are `z`, one has

```
b = Delta ++ e,   i.e.  b_j = Delta_j (j<q),  b_{q+x} = e_x (0 <= x < G).
```

By `C2-DEFECT` (audited), with the linear part read on the `m`-circle,

```
D_s = sum_{j<m} b_j (w_{j-s} + w_{j+s}) + Q_s,   Q_s = sum_{j<m-s} b_j b_{j+s}.
```

(1) *Slip decomposition of the linear part.* For `j in [0,m)`,
`(j-s) mod m = j-s` if `j >= s` and `j-s+m` if `j < s`, and `m = rho (mod q)`
gives `p_{j-s+m} = p_{j-s+rho} = p_{j-s} + Delta_{j-s}`; likewise
`(j+s) mod m = j+s` if `j+s < m` and `j+s-m` if `j+s >= m`, with
`p_{j+s-m} = p_{j+s-rho} = p_{j+s} - Delta_{j+s-rho}`. Hence

```
Lin_s := sum_{j<m} b_j (w_{j-s} + w_{j+s}) = V_s + T_s + U_s,
V_s := sum_{j<m} b_j (p_{j-s} + p_{j+s}),   T_s := sum_{j<s} b_j Delta_{j-s},
U_s := -sum_{j>=m-s} b_j Delta_{j+s-rho}.
```

(2) *The `V` term is `q`-shift invariant:* `V_{s+q} = V_s`, because `p` is
`q`-periodic.

(3) *Quadratic part.* For `j < q` the term `b_j b_{j+s}` is `Delta_j b_{j+s}`
(it exists because `m-s > q`), and for `j = q+x` it is `e_x e_{x+s}` exactly for
`x < G-s`. Hence

```
Q_s = sum_{x<G-s} e_x e_{x+s} + sum_{j<q} Delta_j b_{j+s}.
```

(4) *The `T` term.* Since `Delta` is `q`-periodic,

```
T_{s+q} - T_s = sum_{j=s}^{s+q-1} b_j Delta_{j-s}.
```

(5) *The `U` term.* For `s <= G`, `m-s+u = q + (G-s+u)` with
`0 <= G-s+u < G`, so `b_{m-s+u} = e_{G-s+u}` and `Delta_{j+s-rho}` at
`j = m-s+u` is `Delta_u` (as `m = rho (mod q)`). Thus
`U_s = -sum_{u<s} e_{G-s+u} Delta_u`, and for `s+q <= G`

```
U_{s+q} - U_s = -sum_{a<q} e_{G-s-q+a} Delta_a
```

(the sums for `u in [q, s+q)` cancel after the reindexing `u -> u-q`).

(6) *The `Delta` boundary.* In `Q_{s+q} - Q_s` the `Delta` sum contributes
`sum_{j<q} Delta_j (b_{j+s+q} - b_{j+s})`. By (4),

```
(T_{s+q} - T_s) - sum_{j<q} Delta_j b_{j+s}
= sum_{a=s}^{s+q-1} b_a Delta_{a-s} - sum_{a=s}^{s+q-1} b_a Delta_{a-s} = 0,
```

so the `T` difference, the `b_{j+s}` part and the `U` difference combine to

```
-sum_{a<q} e_{G-s-q+a} Delta_a + sum_{j<q} Delta_j b_{j+s+q}.
```

Since `b_{j+s+q} = e_{j+s}` (`j+s+q >= q` and `j+s < G`), this is
`-sum_{a<q} e_{G-s-q+a} Delta_a + sum_{j<q} Delta_j e_{j+s}`.

Adding `V_{s+q}-V_s = 0` and the band difference `B_s` of `Q` gives the
claimed identity. `[]`

The verifier's Block A checks the identity against the definitional
`n_11` defect on the full cube (`6896` instance-word pairs, `216952`
`(p,s)` checks at `q <= 6`; `52208`/`2187000` with `--deep` at `q <= 8`).

## 3. The explicit limit form and Lemma PERIOD

### 3.1 Theorem LIMIT-FORM (PROVED)

**Theorem LIMIT-FORM.** Let `q >= 2`, `rho in [0,q)`, `k >= 1`, `s >= k` and
`G = rho (mod q)` with `G >= s+q+k`. Then

```
L_s(q,rho,k) = -R(s) + sum_{j<q} Delta(j) (F(s+j) - F(rho-s+j)).
```

*Proof.* Write `e_x = F(x) + phi_x` for `x in [0,G)`, where `F(x) = p_{x+k}-p_x`;
by `e_x = z_x - P_x` and the rotation formula, `phi_x = 0` for `x < G-k` and
`phi_x = H(x) - F(x) = -Delta(x+k-rho)` for `G-k <= x < G` (Lemma E-FIX's
instance form, audited). In Lemma E-ID-BAND:

- the band difference splits as `[P1 - P2] + [Phi1 - Phi2]` with
  `P1 = sum_{x<G-s-q} F(x)F(x+s+q)`,
  `P2 = sum_{x<G-s} F(x)F(x+s)`,
  `Phi1 = sum_{x<G-s-q} F(x) phi_{x+s+q}`,
  `Phi2 = sum_{x<G-s} F(x) phi_{x+s}`;
- `P1 - P2 = -R(s)`: `F(x+s+q) = F(x+s)` and
  `P2 - sum_{x<G-s-q} F(x)F(x+s) = sum_{x=G-s-q}^{G-s-1} F(x)F(x+s) = R(s)`
  because the extra window has length `q` and the summand is `q`-periodic in
  `x` (here `s <= G-q`);
- `Phi1 = Phi2`: `phi` is supported on `[G-k,G)`, so the two sums run over
  exactly `k` indices each, `x = G-k-s-q+u` and `x = G-k-s+u` (`u<k`), where
  `F(x) = F(rho-k-s+u)` in both (as `G = rho (mod q)`) and
  `phi_{x+...} = -Delta_{G-k+u+k-rho} = -Delta(u)` in both (again
  `G = rho (mod q)`; audit repair R-O3PR-2);
- the `Delta` boundary is `sum_j Delta_j (e_{s+j} - e_{G-s-q+j})
  = sum_j Delta_j (F(s+j) - F(rho-s+j))`: `s+j < G-k` because `j < q` and
  `G >= s+q+k` (the stated limit side condition), and `G-s-q+j < G-k`
  because `j < q <= s+q-k` (equivalently `s >= k`, which is where that index
  uses the threshold), and `G-s-q+j = rho-s+j (mod q)`. (Audit R-O3PD-2:
  side-condition wording only; the inequalities and conclusion are
  unchanged.) `[]`

The identity is a form identity of degree `<= 2`; Block B checks it at every
basis point for `q <= 9`, every `rho`, every `k < q`, every `s in [k,3q]`
(`4590` form equalities, `160614` point evaluations; `10065`/`501699` with
`--deep`).

### 3.2 Lemma PERIOD (PROVED)

**Lemma PERIOD.** For every `q >= 2`, `rho in [0,q)`, `k >= 1` and
`s >= k`:

```
L_{s+q}(q,rho,k) = L_s(q,rho,k).
```

In particular, for `k = t < q`, `L_{s+q} = L_s` for every `s >= t`, which is
Lemma PERIOD of [x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) §4.1 in
its stated range.

*Proof.* By Theorem LIMIT-FORM at `s` and at `s+q` (both `>= k`, and
`G >= s+2q+k`), `R`, `F(s+j)` and `F(rho-s+j)` are unchanged when `s` is
replaced by `s+q`, since `F` and `R` are `q`-periodic (`R(s) = sum_c
F(c)F(c+s)`). `[]`

The verifier's Block C checks `L_{s+q} = L_s` at every basis point for
`q <= 9`, every `rho`, every `k < q`, every `s in [k, 3q]` (`4590` form
equalities, `160614` point evaluations; `10065`/`501699` with `--deep`). No
earlier claim is reopened: the unrestricted periodicity `L_{s+q} = L_s` for
all `s` is still false (R-O3FS-5); here it is proved only for `s >= k`.

### 3.3 The threshold is sharp (COMPUTED exact)

For `s = k-1` the identity can fail: Block B counts `168` `(q,rho,k)` with
`k >= 2`, `q <= 9`, where `L_{k-1+q} != L_{k-1}` at some basis point
(`330` with `--deep`). The forceshort packet recorded the same phenomenon
for `(q,t)` pairs (`55` at `q <= 12`); this shows the range `s >= k` is not
an artefact of the proof. The reason is visible in the proof
of Theorem LIMIT-FORM: for `s < k` the index `G-s-q+j` reaches into the slip
region `[G-k,G)` for `j >= s+q-k`, where `e = H`, not `F`.

## 4. Theorem ID-CUT (PROVED)

**Theorem ID-CUT.** For every `q >= 2`, `rho in [0,q)`, `k >= 1` and every
`s >= k` with `s = rho (mod q)`, as quadratic forms,

```
L_s(q,rho,k) = - cut_k.
```

In particular (taking `s = q+rho` when `q+rho >= k`, e.g. every `k < q`),
`ID-CUT(q,rho,t)` holds for every `t < q`, which was a **CONJECTURE** in
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) (R-O3SB-6) and
[x10-o3-idcut-506.md](x10-o3-idcut-506.md) (R-O3IC-1..3).

*Proof.* Theorem LIMIT-FORM applies at any `s >= k`:

```
L_s = -R(s) + sum_j Delta_j (F(s+j) - F(rho-s+j)).
```

Since `s = rho (mod q)` and all functions are `q`-periodic, `R(s) = R(rho)`,
`F(s+j) = F(rho+j)` and `F(rho-s+j) = F(j)`, so `L_s` is the same form for
every such `s`:

```
L_s = -R(rho) + sum_j Delta_j (F(rho+j) - F(j)).
```

Put `W(c) := Delta(c) - F(c) = p_{c+rho} - p_{c+k}`. Using
`sum_c Delta(c) F(c+rho) = sum_c Delta(c-rho) F(c)` and
`sum_c W(c) F(c+rho) = sum_c W(c-rho) F(c)`,

```
-R(rho) + sum_j Delta_j F(rho+j) - sum_j Delta_j F(j)
= sum_c [Delta(c-rho) - Delta(c)] F(c) - R(rho)
= sum_c [W(c-rho) - Delta(c)] F(c)
= sum_c (2 p_c - p_{c+k-rho} - p_{c+rho})(p_{c+k} - p_c),
```

where the last step uses `W(c-rho) = p_c - p_{c+k-rho}`. Expanding with
`p_c^2 = p_c` and `S(a) = sum_c p_c p_{c+a} = S(-a)`:

```
2 sum_c p_c(p_{c+k}-p_c)                    = 2S(k) - 2P,
-sum_c p_{c+k-rho}(p_{c+k}-p_c)             = -S(rho) + S(k-rho),
-sum_c p_{c+rho}(p_{c+k}-p_c)               = -S(k-rho) + S(rho),
```

and the total is `2S(k) - 2P = -cut_k`. `[]`

The verifier's Block D checks `L_{q+rho} = -cut_t` at every basis point for
`q <= 10`, every `rho` and every `k < q` (`330` form cases, `12804` point
evaluations; `572` cases, `30602` evaluations with `--deep` at `q <= 12`),
the general-`s` form at `q <= 6`, `k < 2q`, `s` the least number `>= k` in
class `rho` (`2609` evaluations), and rechecks the `rho = 0` slice
`L_s(q,0,k) = -cut_k` at `s = q,2q,3q` for `q <= 8` (`1974` evaluations),
which is Theorem ID-CUT-0 (audited, R-O3SB-4).

## 5. Consequences

### 5.1 Corollary S0-BOUND-STRONG (PROVED)

**Corollary S0-BOUND-STRONG.** For every `q >= 2`, `rho in [0,q)` and
`1 <= t < q`:

```
S0(q,rho,t) <= q+t-1,      and      S0(q,rho,t) <= q+rho.
```

*Proof.* By Lemma PERIOD, every `s >= t` is congruent modulo `q` to some
`s' in [t, t+q-1]`, so the infinite system `{L_s : s >= 1}` has the same zero
set as the finite system `{L_1, ..., L_{q+t-1}}` (Proposition FINITE-SYSTEM
of [x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) §4.2, now
unconditional). By Theorem ID-CUT, `-cut_t` is one of these forms: if
`rho <= t-1` then `q+rho in [q, q+t-1]`; if `rho >= t` then `L_rho = L_{q+rho}
= -cut_t` by Lemma PERIOD at `s = rho`. Hence every common zero `p` of the
finite system has `cut_t(p) = 0`; if `p` is primitive then Lemma
CUT-A-KERNEL (audited) gives `minperiod(p) | gcd(q,t) < q` because `q ∤ t`,
a contradiction. So no primitive `p` is a common zero, i.e.
`S0 <= q+t-1`. The second bound is the same argument with the single form
`L_{q+rho} = -cut_t` at `S = q+rho`. `[]`

The exact `S0` table for `q <= 8` is reproduced by Block E (`168` values,
maxima `1,2,3,5,5,9,9`, matching the audited table of
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) §2.5 and the forceshort
packet's `q <= 8` entries), with `S0 <= q+t-1` asserted case by case, and
the pinned digest `1036796964742550547`. Block F checks the containment
`s = q+rho` or `s = rho` used in the proof for every `rho`, `t < q`,
`q <= 9` (`120` direct, `120` by period).

### 5.2 Corollary SHORT-CLOSE-ALL (PROVED on audited imports)

**Corollary SHORT-CLOSE-ALL.** Let `q >= 2`, `d = q`, `G = rho (mod q)`,
`G > 5q`, `m = G+q`, `L` admissible (`5m < 6L`, `L <= G`), and let `k` be a
non-orbit with `t := G-k in [1,q-1]`. Then `E-FORCE` holds at the instance
and `ROT-CLS-(1)` holds for every `h = m-L` there.

*Proof.* This is Corollary SHORT-CLOSE of
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) §4.3 (PROVED there,
with the repaired hypotheses R-O3FS-4: `L <= G`, `E-FORCE` at non-orbit
`k`) with its hypothesis `S0(q,rho,t) <= q+t-1` supplied by Corollary
S0-BOUND-STRONG. Concretely: `t` is non-orbit (R-O3SB-5), `S0 <= 2q-2 <=
4q <= L-q-1` and `G >= 5q+1 >= S0+q+t`; Theorem LIMIT-REDUCTION (audited,
`d`-free) gives `E-FORCE` at parameter `t`, Theorem REFL transfers it to
`k`, Theorem EFORCE-ROTCLS gives `ROT-CLS-(1)` at `t`, and REFL transfers it
back. `[]`

The arithmetic side conditions are checked exactly by Block G (`79600`
inequalities for `q <= 200`, for both `S0 = q+t-1` and `S0 = 2q-1` at the
minimal admissible `G = 5q+1` and `L = floor(5(G+q)/6)+1`; `319200` with
`--deep` at `q <= 400`). With the audited Corollary SHORT-FORCE for
`d >= 2q` ([x10-o3-short-506.md](x10-o3-short-506.md) §3.2), **`E-FORCE`
and `ROT-CLS-(1)` are proved at every short-end instance `t = G-k in
[1,q-1]`, `q ∤ k`, for every `d`, `q`, `rho` and admissible `L`.**

Block H checks two definitional `d = q` remainder instances in the word
model, `(q,d,G,L,k) = (4,4,21,21,19)` and `(6,6,32,32,29)`: the `E`-system
zero set is exactly the two constant words at each (`H_zeros = (2,2)`), and
Theorem REFL is recomputed for every `p` and every `s` (`2304` word-lag
pairs).

### 5.3 Theorem TAIL-LOCUS (PROVED) and the exact frontier of LIMIT-Z

**Theorem TAIL-LOCUS.** Let `q >= 2`, `rho in [0,q)`, `k >= 1` and
`g := gcd(q,k)`. The common zero set of `{L_s : s >= k}` is exactly the
shift-`g` locus `{p : p_i = p_{i+g} for every i}`.

*Proof.* (<=) If `p` lies in the locus then `p` is `g`-periodic, and `g | k`,
so `F = 0` and `R = 0`; Theorem LIMIT-FORM (all `s >= k`) gives
`L_s = 0`. (=>) Choose `s >= k` with `s = rho (mod q)`; by Theorem ID-CUT
`L_s = -cut_k`. If all `L_s` vanish then `cut_k(p) = 0`, and Lemma
CUT-A-KERNEL (audited) gives `minperiod(p) | g`. `[]`

Consequently `LIMIT-Z` in full (zero set of the whole system `= locus`, still
a **CONJECTURE**, R-O3LZ-2) is equivalent to the single reverse inclusion
`locus(g) ⊆ {L_1 = ... = L_{k-1} = 0}` for every `k >= 1`, because
`zeros({L_s : s >= 1}) = zeros({L_s : s >= k}) ∩ zeros(L_1,...,L_{k-1})
= locus(g) ∩ zeros(L_1,...,L_{k-1})`. It is **PROVED** for `k = 1` (empty
prefix: `LIMIT-Z` holds at `k = 1`, where `g = 1` and the locus is the
constant words), and the reverse inclusion is COMPUTED exact in Block I for
every `k < 2q` at `q <= 8` (every `rho`, every locus point -- with the locus
size `2^g` asserted -- `28880` evaluations at `s < k` and `33560` at
`s in [k,k+q-1]`, no failure; `172016`/`193168` with `--deep` at `q <= 10`);
the chain's earlier scans (`q <= 6`, `S = 6q`,
[x10-o3-limitz-506.md](x10-o3-limitz-506.md) §4.1) are consistent with it.
It is not proved for general `k`. The theorem sharpens Corollary
LIMIT-CONTAIN (which gives the containment of a prefix zero set in the
locus): it identifies the whole tail zero set and shows that the only
missing input is the prefix. A scaling route is recorded as COMPUTED only
(Block I, `3136` checks at `(q,k) = (6,3), (8,4), (8,6)`): at a `g`-periodic
`p`, `L_s(q,rho,k)(p) = (q/g) L_s(g, rho mod g, 0)(p[:g])`, and the
`g`-instance vanishes identically since its `F` is `0` (Theorem LIMIT-FORM at
`k = 0`). The identity is asserted only at `g`-periodic `p`, where both
sides vanish, so proving it would only re-derive the already-proved
inclusion `locus(g) <= zeros({L_s : s >= k})`; it would not prove `LIMIT-Z`
in full, whose missing half is the reverse inclusion (audit repair
R-O3PR-3). It is not proved (and not needed).

## 6. What remains

- **The middle `k` range at `d = q`** (`q <= k <= G-q`, so
  `min(k,G-k) >= q`): **OPEN**. It is not reached by LIMIT-REDUCTION: the
  reduction condition `G >= S0+q+k` fails near `k = G` for every `S0 >= 1`
  (Proposition REMAINDER-UNREACHABLE, R-O3S0-1). The new bound
  `S0 <= q+rho` covers `G >= 3q-1+k`, which still leaves `k > G-3q+1`
  open.
- **`LIMIT-Z` in full**: **CONJECTURE**, now equivalent to the reverse
  inclusion on the prefix `s < k` (Sec. 5.3), proved only at `k = 1`,
  computed otherwise.
- **`c = 3`**: **NOT STARTED**. After a full `c = 2` proof, what would be
  left is the general `c`-arc reduction: the three-arc period relations and
  balance (`C3-PER`, `C3-BAL` in [x10-o3-c2-506.md](x10-o3-c2-506.md) §5) and
  the analogous forcing statement for a multiset of arcs, which is not
  formulated here.
- **O3** therefore stays **OPEN**: this note does not prove the full
  statement, and it has not been independently audited.

## 7. Verification

[verify_506_x10_o3_period.py](verify_506_x10_o3_period.py) (standard library
only, exact integers, bit-mask pair counts on the `2m`-circle, no randomness,
no floating point in any decision; every count is pinned in `PINS` or
`DEEP_PINS`, every block failure is fatal -- `check` raises `CheckError` and
`main` returns nonzero unless every block passes -- and `--mutate` runs ten
semantic mutation tests, each a wrong variant that must be rejected):

- **A** (`6896` instance-word pairs, `216952` checks; `--deep` `52208`,
  `2187000`). Lemma E-ID-BAND on the full cube, `q <= 6` (deep `8`).
- **B** (`4590` form equalities, `160614` evaluations, `168` sharp; `--deep`
  `10065`, `501699`, `330`). Theorem LIMIT-FORM for `s >= k` at basis points,
  `q <= 9` (deep `11`), and the pinned failure at `s = k-1`.
- **C** (`4590` form equalities, `160614` evaluations, `168` non-periodic;
  `--deep` `10065`, `501699`, `330`). Lemma PERIOD `L_{s+q} = L_s` for
  `s >= k`, same range, and the pinned non-periodic cases at `s = k-1`.
- **D** (`330` form cases, `12804` evaluations, `2609` general-`s`
  evaluations, `1974` `rho = 0` evaluations; `--deep` `572`, `30602`).
  Theorem ID-CUT for every `rho`, `k < q`, `q <= 10` (deep `12`), the
  general-`s` form at `q <= 6`, and the `rho = 0` slice at `s = q,2q,3q`,
  `q <= 8`.
- **E** (`168` exact `S0` values, maxima `1,2,3,5,5,9,9`, digest
  `1036796964742550547`; `--deep` `240`, maxima to `13` at `q = 9`). The
  exact least `S0(q,rho,t)`, `t < q`, cap `6q`, with `S0 <= q+t-1` asserted
  per case.
- **F** (`120` direct, `120` by period; `--deep` `220`/`220`). The
  containment `-cut_t in {L_1,...,L_{q+t-1}}` used in Corollary
  S0-BOUND-STRONG, `q <= 9` (deep `11`).
- **G** (`79600` inequalities; `--deep` `319200`). The range arithmetic of
  Corollary SHORT-CLOSE-ALL at the minimal admissible `G`, `L`, `q <= 200`
  (deep `400`).
- **H** (`H_zeros = (2,2)`, `2304` REFL pairs). Two definitional remainder
  instances: the `E`-system zero set is the two constant words, and REFL.
- **I** (`28880` prefix, `33560` tail, `3136` scaling; `--deep`
  `172016`/`193168`). The gcd-locus lies in the zero set of the tail
  `s in [k,k+q-1]` (Theorem TAIL-LOCUS), and the still-open reverse inclusion
  on the prefix `s < k` is recorded as computed, with the locus size `2^g`
  asserted, `k < 2q`, `q <= 8` (deep `10`); plus the computed scaling route
  (a remark, not a claim).
- **M** (`--mutate`, `10/10` caught). Semantic mutations, each a wrong
  variant that is asserted and must be rejected: period `q-1`; threshold
  `s >= k+1` (the identity at `s = k-1`); `ID-CUT` against `-cut_{t+1}`;
  `ID-CUT` at `s = q`; the closed form with `Delta_{s+j}` for `Delta_j`; the
  closed form with `R(s+1)` for `R(s)`; the primitive filter dropped (the
  constant word is a common zero); the wrong bound `S0 <= t` at the `q = 8`
  argmax; the `E-ID` boundary sign flipped; the band window shifted by one.

Peak memory is `17.6` MB for the default run and `19.1` MB with `--deep`
(`RUSAGE_CHILDREN` maxrss of a subprocess run), far below `1.5` GB. The
default run is `OK` in about `14` s, `--deep` in about `70` s, `--mutate` in
under a second, all well inside the `20`-minute budget. `python3 docs/research/verify_506_m2_gap_map.py`
prints `OK` and `python3 scripts/check-research-docs.py` passes.

## 8. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on
the near-full band `R1`, `E16`), `c = 2`: prove Lemma PERIOD for all `q` (an
`E-ID`-type identity) or prove `S0(q,rho,t) <= q+t-1` in general, closing
`E-FORCE` and `ROT-CLS-(1)` at the `d = q` short-end remainder; otherwise the
exact obstruction; and state exactly what is proved and what remains.

**Result.** Both targets are **PROVED**, and more. Theorem LIMIT-FORM gives
the explicit limit form `L_s = -R(s) + sum_j Delta_j (F(s+j) - F(rho-s+j))`
for every `s >= k`, via the now-proved Lemma E-ID-BAND; hence Lemma PERIOD
`L_{s+q} = L_s` for every `s >= k` (all `q`, `rho`, `k`), and Theorem ID-CUT
`L_s = -cut_k` at every `s >= k` with `s = rho (mod q)`. Consequently
`S0(q,rho,t) <= min(q+rho, q+t-1)` for `t < q`, so the audited Corollary
SHORT-CLOSE closes `E-FORCE` and `ROT-CLS-(1)` (every `h`) at every
admissible `d = q` remainder instance, and with the audited SHORT-FORCE the
whole short end `t = G-k in [1,q-1]`, `q ∤ k` is proved for every `d`.
Theorem TAIL-LOCUS identifies the tail zero set with the shift-`gcd` locus,
reducing `LIMIT-Z` in full to the reverse inclusion on the prefix `s < k`. What remains
open is the middle `k` range at `d = q`, `LIMIT-Z` in full, and `c = 3`.
**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Epistemic class.** Analytical proofs: Lemma E-ID-BAND (Sec. 2), Theorem
LIMIT-FORM and Lemma PERIOD (Sec. 3), Theorem ID-CUT (Sec. 4), Corollary
S0-BOUND-STRONG and Theorem TAIL-LOCUS (Sec. 5), Corollary SHORT-CLOSE-ALL
(on the audited SHORT-CLOSE imports). Exact finite computations, complete
for the stated ranges only: Blocks A-I (the band identity `q <= 6`/`8`, the
limit form and periodicity `q <= 9`/`11`, ID-CUT `q <= 10`/`12`, the `S0`
table `q <= 8`/`9`, the containment `q <= 9`/`11`, the range arithmetic
`q <= 200`/`400`, the two definitional instances). Conjectures: `LIMIT-Z`
in full. Open: the middle `k` range at `d = q`, `E-FORCE`/`ROT-CLS-(1)` there,
`c = 3`. Imported audited results at their audited scope: `TWO-ARC-CLASS`,
`C2-FORM`, `C2-DEFECT`, `E-SYSTEM`, Lemma E-FIX, Lemma E-RHO0, Lemma
CUT-A-KERNEL, Theorem M-IND, Corollary `L-IND`, Theorem LIMIT-REDUCTION,
Corollary LIMIT-CONTAIN, Theorem REFL, Theorem EFORCE-ROTCLS,
Corollary SHORT-FORCE, Lemma BASIS-2. No Lean, no general lower bound, no
milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`; binary
alphabet in the defect and finite sections; `G >= L` (`h >= d`) in the
two-arc sections; `G = rho (mod q)`; exact arithmetic; `p` ranges over every
binary `q`-periodic word; primitivity and non-orbit only where stated.
Secs. 2-4 are statements about the `C2-DEFECT` formula and the limit forms
and need no admissibility; admissibility enters in Sec. 5.2.

**Evidence.** Secs. 2-5 and [verify_506_x10_o3_period.py](verify_506_x10_o3_period.py)
(`216952` band checks, `160614` limit-form evaluations, `160614` periodicity
evaluations, `12804` ID-CUT evaluations, `168` exact `S0` values, `240`
containment checks, `79600` range inequalities, the two definitional
instances, `2304` REFL pairs, `10/10` semantic mutations caught; default,
`--deep` and `--mutate` all `OK`), plus the audited statements of the `c = 2`
chain listed in Sec. 1.

**Failed approaches.** None new, and none retried: (i) the `d = q` junction
split is locus-only and was not used; (ii) TAIL-CUT/BRIDGE at `d = q`; (iii)
the same-instance `G-DIFF-POS`; (iv) the fixed-instance span near `G`
(R-O3S-5); (v) `LIMIT-FORCE(1)` (false, R-O3RZ-1); (vi) the `G`-dependent
`S0` bound (R-O3SH-1); (vii) plain reversal (R-O3S0-3); (viii) the
unrestricted periodicity (R-O3FS-5), which Lemma PERIOD does not retry: it
is the restricted statement `s >= k`. The earlier obstruction record
(no closed form for `L_s`, the Fourier/circulant route, the per-piece
`d`-step proof, the low-`E` route, the strong containment, the set equality
`Z_L(k) = Z_L(G-k)`, the word-rotation reduction, the ideal route) stays in
force; the closed form now proved for `s >= k` is not a closed form for all
`s`, and `L_s` is still not translation invariant.

**Recommended next packet.** (i) An independent audit of this note and
verifier, in particular of the slip bookkeeping in Lemma E-ID-BAND and the
algebra of Theorem ID-CUT. (ii) The middle `k` range at `d = q`: a
non-vanishing argument at `k` itself, since LIMIT-REDUCTION cannot reach it;
Theorem TAIL-LOCUS reduces `LIMIT-Z` to the reverse inclusion on the prefix `s < k`,
which would prove the full limit zero set. (iii) Only then `c = 3`.

**Branch and commit.** Original packet on
`research/506-s50-o3period-20261221`, based on `origin/optimal-noisy`
(`a8d51802`); reconciled on `origin/research/506-s50-o3period-20261223`
(`4fb15dd2`). This independent audit (R-O3PD-1..2) is committed on
`research/506-s50-o3periodaudit-20261223` (signed commit, `Co-authored-by`
per AGENTS.md).

# O3 `c = 2` at `L = G`: Conjecture K-EDGE proved -- the defect vanishes up to `K` and `E_K = -cut_rho` (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note with three new proved lemmas, one new proved theorem
and one new proved corollary; UNAUDITED.** (Audit repair R-O3KE-3,
2026-12-22: the status line said two lemmas; START-VANISH, TAIL-VANISH and
CROSS are three.) No Lean formalization, no milestone
completion, no leaf upgraded. Issue #506, milestone 2, exactly `eps = 1/20`,
under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3kedge-20261222`, based on `origin/optimal-noisy`
(`dc74b3f8`). The exact verifier is
[verify_506_x10_o3_kedge.py](verify_506_x10_o3_kedge.py).

This packet continues the `c = 2` chain after the audited packets
[x10-o3-band-506.md](x10-o3-band-506.md) (R-O3BD-1..5),
[x10-o3-kg-506.md](x10-o3-kg-506.md) (R-O3KG-1..8),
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
statements are used only at their audited scope: `TWO-ARC-CLASS`,
`C2-FORM`/`C2-DEFECT`, the `E`-system, Lemma E-FIX, Theorem D-ZERO and
Theorem LOCUS-ZERO. `ID-CUT`, `LIMIT-Z`, `E-FORCE`, `ROT-CLS-(1)` and
Theorem D-IND are **not** used (the proof below covers every `d = q D0`
directly, so goal 2 does not need D-IND). `ID-CUT` in particular is not
needed in either of its disputed readings (CONJECTURE per R-O3ID-1,
R-O3SB-6, R-O3IC-2; re-derived in the period review).

The packet asked, in order: (1) prove or refute Conjecture K-EDGE at `d = q`
(`D_K = 0`, `D_{K+q} = -cut_rho` on the stratum); (2) if proved, extend it to
`d > q` using D-IND for the `K` window; (3) state exactly what is proved and
what remains for O3.

What is obtained:

- (1) **Conjecture K-EDGE is PROVED**, and in a stronger form: for every
  `q >= 2`, every `d = q D0`, every `G >= 1`, every positive multiple `k` of
  `q` with `k < G` and **every** binary `q`-periodic `p` (the stratum
  `locus(q)` is the whole cube), `D_s = 0` for every `1 <= s <= K` and
  `D_{K+q} = -cut_rho` (Theorem K-EDGE, Sec. 5). The `d = q` case is the
  packet's conjecture; the `s = K` case is its first half.
- (2) **The extension to `d > q` is part of the same theorem**, proved
  directly (the sums in Sec. 3-4 run over `d`, a multiple of `q`, and the
  tail sums use only that `k` is a multiple of `q`). D-IND is not needed;
  it independently gives `D_K(d) = D_K(q)` for the `K` window
  (R-O3DF-1), consistent with the theorem.
- (3) **Corollary CLAIM-S-QK (PROVED):** for `q | k` and `k >= 2q`,
  every `E`-zero `p` has `cut_rho = 0` and `b = 0`. Since `q | k` makes
  `g_1 = q` and the stratum the whole cube, this is the `g_1 = q` case of
  Claim S, i.e. the `q | k` case of `Z-G-LOCUS` at `L = G`
  (`Z_G = locus(g_12)`, [x10-o3-sym-506.md](x10-o3-sym-506.md) Sec. 3.2),
  for every `d = q D0`; for `k = q` the audited Corollary CLAIM-S-BAND
  (R-O3BD-1) already gives it. The `g_1 < q` part of Claim S, `Z-G-LOCUS`
  for `q ∤ k`, `Z-UNION`, `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for
  `h >= 2d` and `c = 3` stay **OPEN**. `O3` stays **OPEN**, `E16` stays
  **OPEN**, no leaf is upgraded, milestone 2 is not complete.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma START-VANISH: the start-block contribution plus its quadratic part vanishes | **PROVED HERE** (Sec. 3) |
| 2 | Lemma TAIL-VANISH: the tail-block contribution plus its quadratic part vanishes on the stratum, `q \| k` | **PROVED HERE** (Sec. 4) |
| 3 | Lemma CROSS: the cross pairs are absent for `s <= K`, and at `s = K+q` the start-tail cross sum is `-cut_rho` | **PROVED HERE** (Sec. 5) |
| 4 | Theorem K-EDGE: `D_s = 0` for `1 <= s <= K` and `D_{K+q} = -cut_rho`, every `d = q D0`, `q \| k` | **PROVED HERE** (Sec. 5) |
| 5 | Conjecture K-EDGE at `d = q` of [x10-o3-band-506.md](x10-o3-band-506.md) Sec. 5.1 | **PROVED** (special case `D0 = 1`), was COMPUTED exact |
| 6 | Corollary CLAIM-S-QK: Claim S at `q \| k`, `k >= 2q`, every `d = q D0` | **PROVED HERE** (Sec. 6) |
| 7 | `k = q` case of Claim S | **imported audited** (CLAIM-S-BAND, R-O3BD-1) |
| 8 | The `g_1 < q` part of Claim S | **OPEN** (unchanged) |
| 9 | `Z-G-LOCUS` at `L = G` for `q ∤ k` | **OPEN** (CONJECTURE, unchanged) |
| 10 | `Z-UNION` for `L < G`, the `L < G` symmetry | **OPEN** (unchanged) |
| 11 | `E-FORCE` for `rho != 0` / `ROT-CLS-(1)` for `h >= 2d` | **OPEN** (unchanged) |
| 12 | `c = 3` | **NOT STARTED** |
| 13 | O3 / E16 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

Labels: **PROVED** (a complete argument here or an imported audited theorem at
its audited scope), **COMPUTED exact** (an exact finite computation, complete
only for the stated range), **CONJECTURE**, **OPEN**, **NOT STARTED**. There
is no floating-point computation.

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
`Delta_a := p_{a+rho} - p_a` (a `d`-periodic sequence: `Delta_{a+d} = Delta_a`,
and it depends only on `a mod q`), `e_x := z_x - P_x` for `x in [0,G)`,
`b := (v z) - w` (so `b = Delta ++ e`, Lemma E-FIX), and
`D_s := n_11(S,s) - n_11(T,s)` for `1 <= s < m`, with the audited
`C2-DEFECT` formula

```
D_s = sum_{j<m} b_j (w_{j-s} + w_{j+s}) + Q_s,
Q_s = sum_{j<m-s} b_j b_{j+s}          (indices j +- s mod m).
```

The `E`-system is `E_s := D_{s+q} - D_s` for `1 <= s <= L-q-1 = G-q-1`, and
`Z_L := {p in {0,1}^q : E_s(p) = 0 for every 1 <= s <= G-q-1}`.

`cut_g := sum_c (p_c - p_{c+g})^2` counts the `c` with `p_c != p_{c+g}`
(indices mod `q`), so `cut_g(p) = 0` iff `minperiod(p) | g`;
`locus(g) := {p : minperiod(p) | g}`. Since `sum Delta = 0`,
`sum_c Delta_c^2 = cut_rho`. The **stratum** is `locus(g_1)`; on it
`p_{x+k} = p_x` for every `x`.

Two exact identities are targets:

- **Theorem D-ZERO** (audited, R-O3SY-1): the full `D`-system `D_s = 0` for
  `1 <= s <= m` is equivalent to `b = 0`, equivalent to
  `minperiod(p) | gcd(q,k,G)`; in particular `{b = 0} = locus(g_12)`.
- **Theorem LOCUS-ZERO** (audited): `locus(g_12) <= Z_L`.

The proof below is self-contained and uses neither of them except in
Sec. 6, where D-ZERO converts `cut_rho = 0` into `b = 0`.

## 2. The block split

`b` is supported on the two blocks

```
Start S := [0, d)          (b_j = Delta_j there),
Tail  T := [m-k, m)        (b_{m-r} = -Delta_{-r}, 1 <= r <= k).
```

The support statement is Lemma E-FIX plus the slip structure: for `x >= K`,
`e_x = z_x - P_x = P_{x+k-G} - P_x = p_{x-rho} - p_x = -Delta_{x-rho}`, and
`e_x = 0` for `x < K` on the stratum; `b` has no other nonzero positions
because `e_x` for `x in [0,K)` vanishes on the stratum. Splitting the linear
sum by the support and the quadratic sum by block pairs,

```
D_s = Lin_SS + Lin_TT + Q_SS + Q_TT + Q_ST + Q_TS,
```

with

```
Lin_SS = sum_{j<d}      Delta_j (w_{j-s} + w_{j+s}),
Lin_TT = sum_{j in T}   b_j     (w_{j-s} + w_{j+s}),
Q_SS   = sum_{j<d, j+s<d}      Delta_j Delta_{j+s},
Q_TT   = sum_{j in T, j+s<m}   b_j b_{j+s},
Q_ST   = sum_{j<d, m-k <= j+s < m} Delta_j b_{j+s},
Q_TS   = sum_{j in T, j+s<d}   b_j b_{j+s}.
```

`Q_ST` counts the start-tail pairs (only those with `j+s < m`, since `Q_s`
is truncated) and `Q_TS` the tail-start pairs. This is a bookkeeping identity:
every `j` in `[d, m-k)` has `b_j = 0`, and every pair `j < j+s < m` of `Q_s`
falls in exactly one of the four block pairs.

Throughout, `1 <= k < G`, `1 <= s <= K+q`, and hence for `j < d`

```
j + s <= d - 1 + K + q = m - 1 - (k - q) < m     (k >= q),
```

so `w_{j+s} = p_{j+s}` has no wrap correction, and `r + s <= k + K + q = m`
for `r <= k`.

## 3. Lemma START-VANISH (PROVED)

**Lemma START-VANISH.** Let `q >= 2`, `d` a positive multiple of `q`,
`G >= 1`, `k >= q` with `k < G`, `s >= 1` with `s <= K+q`, and `p` any
binary `q`-periodic word (no stratum hypothesis). Then

```
Lin_SS + Q_SS = 0.
```

*Proof.* Since `m = rho (mod q)`, for `j < d`

```
w_{j-s} = p_{j-s} + [j<s] Delta_{j-s},        w_{j+s} = p_{j+s}.
```

Hence `Lin_SS = sum_j Delta_j (p_{j-s}+p_{j+s}) + sum_{j<min(s,d)} Delta_j Delta_{j-s}`.
For `s < d` substitute `j' = j-s+d` in the wrap sum:
`Delta_j Delta_{j-s} = Delta_{j'+s} Delta_{j'}`, so it is
`sum_{j'=d-s}^{d-1} Delta_{j'} Delta_{j'+s}`, and it combines with
`Q_SS = sum_{j<d-s} Delta_j Delta_{j+s}` to the full period sum
`R_D(s) := sum_{j<d} Delta_j Delta_{j+s}`. For `s >= d`,
`min(s,d) = d`, `Q_SS = 0`, and the wrap sum is `sum_{j<d} Delta_j Delta_{j-s} = R_D(-s) = R_D(s)`.
So in both cases `Lin_SS + Q_SS = sum_j Delta_j(p_{j-s}+p_{j+s}) + R_D(s)`.

Define `R(t) := sum_{j<d} p_j p_{j+t}` and
`F(a) := sum_{j<d} Delta_j p_{j-a} = R(a+rho) - R(a)` (using
`sum_j p_{j+rho} p_{j-a} = R(a+rho)` and `sum_j p_j p_{j-a} = R(-a) = R(a)`).
Then

```
sum_j Delta_j p_{j-s} = F(s),       sum_j Delta_j p_{j+s} = F(-s),
R_D(s) = sum_j Delta_j (p_{j+s+rho} - p_{j+s}) = F(-s-rho) - F(-s),
```

so the total is `F(s) + F(-s-rho) = [R(s+rho)-R(s)] + [R(-s)-R(-s-rho)] = 0`,
since `R` is even. `[]`

*(Audit repair R-O3KE-1, 2026-12-22: the statement had `d >= 1`; the proof
uses `m ≡ rho (mod q)` and `p` `d`-periodic (`Delta_{a+d} = Delta_a` and the
reindexing of `R_D`), both of which need `q | d`. Without it the lemma is false:
`q = 2`, `d = 1`, `G = 3`, `k = 2`, `p = (0,1)`, `s = 1` gives
`Lin_SS + Q_SS = 2`. In the setting `q | d` is automatic (`q` is the
minimal period of `u` of length `d`), so the hypotheses are now stated with
`d` a positive multiple of `q` and nothing is lost.)*

The lemma is checked for every `p` in verifier Block C.

## 4. Lemma TAIL-VANISH (PROVED)

**Lemma TAIL-VANISH.** Let `q >= 2`, `d` a positive multiple of `q`, `G >= 1`,
`k` a positive multiple of `q` with `k < G`, `1 <= s <= K+q`, and
`p` a binary `q`-periodic word with `minperiod(p) | q` (the stratum). Then

```
Lin_TT + Q_TT = 0.
```

*Proof.* For `1 <= r <= k`, `j = m-r` lies in the tail and
`b_{m-r} = e_{G-r} = -Delta_{G-r-rho} = -Delta_{-r}`
(`Delta` is `d`-periodic, and `G-r-rho` is `-r` modulo the period).
Since `r+s <= m`,

```
w_{m-r-s} = p_{rho-r-s},
w_{m-r+s} = p_{rho+s-r} - [r<=s] Delta_{s-r}
```

(the second is the wrap `m-r+s -> s-r` for `r <= s`: `p_{s-r} = p_{rho+s-r} - Delta_{s-r}`).
Therefore

```
Lin_TT = -sum_{r=1}^{k} Delta_{-r}(p_{rho-r-s}+p_{rho+s-r})
         + sum_{r=1}^{min(s,k)} Delta_{-r} Delta_{s-r},
Q_TT   = sum_{r=s+1}^{k} Delta_{-r} Delta_{s-r},
```

and the partial sums cancel exactly:

```
Lin_TT + Q_TT = -sum_{r=1}^{k} Delta_{-r}(p_{rho-r-s}+p_{rho+s-r}-Delta_{s-r})
              = -sum_{r=1}^{k} Delta_{-r}(p_{rho-r-s}+p_{s-r}),
```

using `p_{rho+s-r} - Delta_{s-r} = p_{s-r}`. The summand is `q`-periodic in
`r` and `k` is a multiple of `q`, so the sum is `(k/q)` times a full period
sum:

```
sum_{j mod q} Delta_j (p_{rho+j-s} + p_{s+j})
  = F_q(s-rho) + F_q(-s) = [R_q(s)-R_q(s-rho)] + [R_q(s-rho)-R_q(s)] = 0,
```

with `R_q(t) := sum_{j<q} p_j p_{j+t}` and
`F_q(a) := sum_{j<q} Delta_j p_{j-a} = R_q(a+rho) - R_q(a)`. `[]`

The lemma is checked for every stratum word in verifier Block D.

## 5. Lemma CROSS, Theorem K-EDGE (PROVED)

**Lemma CROSS.** Let `q >= 2`, `d` a positive multiple of `q`, `G >= 1`,
`k` a positive multiple of `q` with `k < G`, `m = G+d`, `rho = G mod q`,
`K = G-k`, `p` on the stratum. Then:

- if `1 <= s <= K`: `Q_ST = Q_TS = 0`;
- if `s = K+q`: `Q_ST = -cut_rho` and `Q_TS = 0`.

*Proof.* `Q_TS` is always empty: `j in T` gives `j >= m-k >= d`, so
`j+s < d` is impossible (`m-k = d+K > d`). `Q_ST` needs `j < d` and
`j+s >= m-k`, i.e. `j >= m-k-s`. For `s <= K`, `m-k-s >= m-k-K = d`, so
there is no `j < d`. For `s = K+q`, `m-k-s = d-q`, so
`j in [d-q, d)`, and `b_{j+s} = e_{j+s-d} = -Delta_{j+s-d-rho} = -Delta_j`
(using `q | d` and `K ≡ rho (mod q)`; note the index is `j+s-d`, not
`j+K`, which need not lie in `[0,G)`). Hence
`Q_ST = -sum_{j=d-q}^{d-1} Delta_j^2 = -cut_rho`, because `q` consecutive
values `j` run through one full period of `Delta^2`. `[]`

*(Audit repair R-O3KE-2, 2026-12-22: the proof wrote `b_{j+s} = e_{j+K}`;
the actual position is `e_{j+s-d}`, and `j+K` can exceed `G-1` (e.g.
`q = 2`, `d = 4`, `G = 21`, `k = 2`, `j = 2` has `j+K = 21 = G`). The two
values agree because both indices differ by a multiple of `q`, so the
conclusion `b_{j+s} = -Delta_j` is unchanged.)*

**Theorem K-EDGE.** Let `q >= 2`, `D0 >= 1`, `d = q D0`, `G >= 1`, and `k` a
positive multiple of `q` with `k < G`. Put `m = G+d`, `rho = G mod q`,
`K = G-k`, and let `p in {0,1}^q` be arbitrary, extended `q`-periodically.
Then

```
(a)  D_s = 0          for every 1 <= s <= K,
(b)  D_{K+q} = -cut_rho.
```

*Proof.* At `q | k` the stratum `locus(g_1)` is `locus(q)`, the whole cube,
so Lemmas START-VANISH and TAIL-VANISH apply at every `s <= K+q`, and
Lemma CROSS supplies the cross terms. For `1 <= s <= K` all four pieces
vanish and the cross sums are empty, giving (a). For `s = K+q` the four pieces
vanish and `Q_ST = -cut_rho`, giving (b). `[]`

The proof does not use `G > 5d`: the O3 regime `G > 5d` is a special case.
It also does not use `D-IND`, `ID-CUT`, `LIMIT-Z`, `E-FORCE`, `ROT-CLS-(1)`
or the earlier K-EDGE computations; the conjecture's COMPUTED evidence is
superseded by the proof.

**Remark (the `d = q` case and goal 2).** At `D0 = 1` this is exactly
Conjecture K-EDGE of [x10-o3-band-506.md](x10-o3-band-506.md) Sec. 5.1:
there `k` is a multiple of `q` with `2q <= k < G`, and the stratum hypothesis
`minperiod(p) | gcd(q,k)` is automatic. The same proof, with the sums over
`d`, gives every `d = q D0` directly, so the requested extension to `d > q`
does not need D-IND. (D-IND, R-O3DF-1, independently gives
`D_K(d) = D_K(q)` for the `K` window, which is consistent with (a).)

**Remark (the off-stratum witness).** K-EDGE is a stratum statement for
general `k`; the witness `(q,d,G,k,p) = (2,2,12,3,(0,1))` of the band note
with `D_K = 9` has `q ∤ k`, so it is not an instance of the theorem. At
`q | k` the theorem holds for every `p`.

## 6. Corollary CLAIM-S-QK (PROVED)

**Corollary CLAIM-S-QK.** Let `q >= 2`, `d = q D0`, `G > 5d`, `k` a multiple
of `q` with `2q <= k < G`, and `p` a binary `q`-periodic `E`-zero word
(`E_s = 0` for every `1 <= s <= G-q-1`). Then `cut_rho = 0` and `b = 0`. For
`k = q` the same conclusion is the audited Corollary CLAIM-S-BAND
(R-O3BD-1). Hence, for `q | k`, `Z_G = locus(g_12)` at `L = G` for every
`d = q D0`.

*Proof.* `K = G-k` satisfies `1 <= K <= G-q-1` because `k >= 2q > q`, so
`E_K` is one of the vanishing `E`-forms. By Theorem K-EDGE,
`E_K = D_{K+q} - D_K = -cut_rho`, hence `cut_rho = 0`. Then `p` is
`rho`-periodic, so `minperiod(p) | gcd(q,rho) = gcd(q,G) = gcd(q,k,G) = g_12`
(the middle equality uses `q | k`), and Theorem D-ZERO (audited) gives
`b = 0`. The last sentence is `LOCUS-ZERO` plus `Z_G <= {b = 0}`, i.e. the
equivalence recorded in [x10-o3-sym-506.md](x10-o3-sym-506.md) Sec. 3.2.
`[]`

This closes the `g_1 = q` case of Claim S. It does **not** close Claim S: for
`1 < g_1 < q` the stratum is a proper subcube and the tail sums in
Lemma TAIL-VANISH are no longer full periods of `Delta`.

## 7. What is proved and what remains

**Proved here.**

- Lemma START-VANISH (Sec. 3), Lemma TAIL-VANISH (Sec. 4), Lemma CROSS and
  Theorem K-EDGE (Sec. 5), Corollary CLAIM-S-QK (Sec. 6).

**Imported audited at the stated scope.** `TWO-ARC-CLASS`, `C2-FORM`,
`C2-DEFECT`, the `E`-system, Lemma E-FIX, Theorem D-ZERO, Theorem
LOCUS-ZERO, and Corollary CLAIM-S-BAND for `k = q` (R-O3BD-1).

**Computed exact, complete only for the stated ranges.** The verifier's
scans over `q <= 7` (`q <= 8` with `--deep`), `d in {q,2q}` for the lemma
blocks and `d in {q,2q,3q}` for the theorem block, `G in {5d+1,5d+2,6d+1}`, every multiple `k` of `q`, every `p` and the listed
lags; exact `D` arrays are pinned for two instances.

**Open.**

- The `g_1 < q` part of Claim S (`Z_L ∩ locus(g_1) <= locus(g_12)` for
  `1 < g_1 < q`).
- `Z-G-LOCUS` at `L = G` for `q ∤ k`, `Z-UNION` for `L < G`, the `L < G`
  symmetry, the reverse restriction direction.
- `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d`, and `c = 3`.
- O3 proper: `(P-sound)` for a branch on `R1reg \ W_R1` etc.

`O3` stays **OPEN**, `E16` stays **OPEN**, no leaf is upgraded and milestone 2
is not complete. The new result is a proved subcase, pending independent
audit.

## 8. Verification

[verify_506_x10_o3_kedge.py](verify_506_x10_o3_kedge.py) (standard library
only, exact integers, no randomness, no floating point in any decision; every
count asserted against a `PINS` table, every block failure fatal -- `check`
raises `CheckError` and `main` returns nonzero -- and `--mutate` runs nine
semantic mutations, each of which must be detected):

- **A** (`492` checks). `C2-DEFECT` against the definitional `2m`-circle
  ordered-pair count for every `p` and every `s in [1,m)`, on four pinned
  instances.
- **B** (`200` checks). The stratum slip structure: `b[:d] = Delta`,
  `e_x = 0` for `x < K`, `e_x = -Delta_{x-rho}` on `[K,G)`, on five pinned
  instances over every stratum word.
- **C** (`159912` checks). Lemma START-VANISH for `q <= 7`, `d in {q,2q}`,
  `G in {5d+1,5d+2,6d+1}`, every multiple `k` of `q`, every `p` and the lags
  `[1,min(K+q,2q)] u {K,K+q}`.
- **D** (`159912` checks). Lemma TAIL-VANISH on the same family, every
  stratum word.
- **E** (`812307` checks). Theorem K-EDGE definitionally over every `p`:
  `D_s = 0` for every `1 <= s <= K`, `D_{K+q} = -cut_rho`, plus `Q_ST` and
  `Q_TS` at `s = K+q`; `q <= 7`, `d in {q,2q,3q}`, `G in {5d+1,5d+2,6d+1}`,
  every multiple `k` of `q` in `[2q,G)`. Each instance also asserts that the
  `cut_rho` values are not all zero when `rho != 0`.
- **F** (`570` `E`-zero words). The corollary scan over `q <= 6`, `d in
  {q,2q}`, three `G` per `d`, every multiple `k` of `q`: every `E`-zero word
  has `cut_rho = 0` and `b = 0`.
- **G** (`842` checks). Edge cases: `rho = 0` (trivial), `k = 2q`,
  `k = G-1`, and two exactly pinned full `D` arrays
  (`(4,4,21,8,(1,0,1,1))` and `(3,6,22,9,(1,1,0))`).
  *(Audit repair R-O3KE-4, 2026-12-22: this bullet also claimed `k = G-q`
  (`K = q`), but no listed instance has `K = q`; the independent audit
  verifier covers `k = q` and `K = q` instead.)*
- **M** (`--mutate`, `9/9` caught). Semantic mutations: the tail quadratic
  range shifted; the start wrap correction dropped; the slip sign flipped;
  the wrong cut `cut_{rho+1}`; `D_{K+q}` checked against `0`; the edge lag
  shifted to `K`; a `d-1` residue sum instead of a full period; the circular
  quadratic part; K-EDGE at a non-multiple `k` without the stratum.

Default run `OK (1134235 checks)` in about `19` s; `--deep` `OK (2599632
checks)` in about `47` s; `--mutate` `OK` (`9/9`) in about `21` s; peak memory
`12.6` MB. `python3 docs/research/verify_506_m2_gap_map.py` prints `OK` and
`python3 scripts/check-research-docs.py` passes.

## 9. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on
the near-full band `R1`, gap-map entry E16), `c = 2` at `L = G`: prove or
refute Conjecture K-EDGE at `d = q` (`D_K = 0`, `D_{K+q} = -cut_rho` on the
stratum), extend it to `d > q` if proved, and state exactly what is proved
and what remains.

**Result.** Conjecture K-EDGE is **PROVED**, in the stronger form of Theorem
K-EDGE: for every `q >= 2`, `d = q D0`, `G >= 1`, `k` a positive multiple of
`q` with `k < G` and every binary `q`-periodic `p`, `D_s = 0` for every
`1 <= s <= K` and `D_{K+q} = -cut_rho`. The extension to `d > q` is part of
the same theorem (no D-IND needed). Consequently (Corollary CLAIM-S-QK) Claim
S holds for `q | k` and `k >= 2q`, so the `g_1 = q` case of Claim S and the
`q | k` case of `Z-G-LOCUS` at `L = G` are proved for every `d = q D0`; with
the audited CLAIM-S-BAND this covers every multiple `k` of `q`. **O3 stays
OPEN; E16 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Epistemic class.** Analytical proofs: Lemmas START-VANISH, TAIL-VANISH
and CROSS, Theorem K-EDGE, Corollary CLAIM-S-QK. Exact finite computations,
complete only for the stated ranges: the verifier's scans and pinned arrays.
Imported audited statements at their audited scope: `TWO-ARC-CLASS`,
`C2-FORM`/`C2-DEFECT`, the `E`-system, Lemma E-FIX, Theorem D-ZERO, Theorem
LOCUS-ZERO, CLAIM-S-BAND. This note is **UNAUDITED**; the new proofs require
an independent audit before any claim is promoted. No Lean, no general lower
bound, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `c = 2` with
`5m < 6L`; `L = G`; `q | d`; binary alphabet in the finite sections; exact
arithmetic; `p` ranges over binary `q`-periodic words; `q | k` in Theorem
K-EDGE and Corollary CLAIM-S-QK (the stratum is then the whole cube).
`G > 5d` is only used in the corollary (the theorem does not need it).

**Evidence.** Secs. 2-6 and [verify_506_x10_o3_kedge.py](verify_506_x10_o3_kedge.py)
(`492` formula checks, `200` slip checks, `159912` START checks, `159912`
TAIL checks, `812307` theorem checks, `570` `E`-zero words, `842` pinned
edge checks, `9/9` semantic mutations caught; `OK` in default, `--deep` and
`--mutate`), plus the audited statements listed above.

**Failed approaches.** None retried. This note does not retry: the
ideal-membership route as a reduction (R-O3ZG), rotation arguments (refuted
at `q = 6`, R-O3SY), plain reversal and form permutations (R-O3S0), the pure
cone argument (R-O3ED), both cuts from `ID-CUT` (R-O3ED), the `d`-step
periodicity and the per-piece `d-IND` proof (R-O3L-4), the fixed-instance
span (R-O3S-5), or `LIMIT-FORCE(1)` (false, R-O3RZ-1). No limit-form input is
used.

**Recommended next packet.** (i) An independent audit of this note and
verifier. (ii) The `g_1 < q` part of Claim S: the same block split with
`Delta` no longer summed over full periods; or a proof that the partial tail
sum vanishes on the smaller stratum. (iii) `Z-G-LOCUS` at `L = G` for
`q ∤ k`. (iv) `E-FORCE` for `rho != 0` and `ROT-CLS-(1)` for `h >= 2d`.
(v) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3kedge-20261222`, based on
`origin/optimal-noisy` (`dc74b3f8`); this note, its verifier and the O3
gap-map update are committed there (signed commit, `Co-authored-by` per
AGENTS.md).

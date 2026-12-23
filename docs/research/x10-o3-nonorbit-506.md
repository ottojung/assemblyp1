# O3 `c = 2` at `d = q`: the front form of `L_s` for `s <= k-q-1` is PROVED (so the prefix depends only on `k mod q` for `k >= 2q`), NONORBIT-S0 is PROVED at `rho = 0` and REFUTED at `q = 12` (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note with new analytical proofs and exact finite
computations; UNAUDITED.** No Lean formalization, no milestone completion, no
leaf upgraded. Issue #506, milestone 2, exactly `eps = 1/20`, under the scope
lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Branch `research/506-s50-o3nonorbit-20261223`, based on
`origin/optimal-noisy`. The exact verifier is
[verify_506_x10_o3_nonorbit.py](verify_506_x10_o3_nonorbit.py)
(standard library only, exact integers, no randomness, no floating point in
any decision; default `OK` (`710805` counted checks) in about `13` s,
`--deep` `OK` (`3129747`) in about `28` s, `--mutate` `8/8` semantic mutations
caught, `11.5` MB peak).

This packet was asked for the next decisive step recommended by the merged
O3-forceshort2 audit (R-O3FS2-1..2): a proof of **NONORBIT-S0**
([x10-o3-forceshort2-506.md](x10-o3-forceshort2-506.md) Sec. 4.2), or of any
`k`-uniform non-orbit bound `S0 <= q-1`, which together with the audited
Lemma NONORBIT-COVER would cover the middle window at `d = q` for
`G >= 6q-3`. It continues the audited chain
[x10-o3-forceshort2-506.md](x10-o3-forceshort2-506.md) (R-O3FS2-1..2),
[x10-o3-middle-506.md](x10-o3-middle-506.md) (R-O3MD-1..3),
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) (R-O3FS-1..6),
[x10-o3-period-506.md](x10-o3-period-506.md) (R-O3PR-1..4, R-O3PD-1..2),
[x10-o3-limit-506.md](x10-o3-limit-506.md) (R-O3L-1..6),
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) (R-O3SB-1..6),
[x10-o3-eid-506.md](x10-o3-eid-506.md) (R-O3E-1..3) and their merged audits.
**All repairs stay in force**; only repaired/audited forms are used.

What is obtained:

- (1) **Theorem FRONT-FORM (PROVED HERE, Sec. 2):** for `1 <= s <= k-q-1`
  the limit form has the closed expression

  ```
  L_s = -R(s) + X(s) - X(rho-s) + X(rho+s-k) - RD(s) + RD(k-s),
  ```

  where `R(s) = sum_c F(c)F(c+s)`, `X(t) = sum_c Delta_c F(c+t)`,
  `RD(s) = sum_c Delta_c Delta_{c+s}`, `F(a) = p_{a+k}-p_a`,
  `Delta_a = p_{a+rho}-p_a`. The first three terms are exactly the audited
  `s >= k` formula (LIMIT-FORM); the three remaining ones are the correction
  in the front range. The proof is the `E-ID-BAND` split with the `E-FIX`
  run structure, every region bounded and summed over full periods.
- (2) **Corollary K-RED (PROVED HERE, Sec. 3):** for `k >= 2q` and
  `1 <= s <= q-1`, `L_s(q,rho,k) = L_s(q,rho,k+q)`. Hence the prefix system
  at any `k >= q` is the one at a representative in `[q,3q]`, and the finite
  scan `k in [q,3q]` is complete for every `k >= q`.
- (3) **Theorem NONORBIT-S0-RHO0 (PROVED HERE, Sec. 4):**
  `S0(q,0,k) <= q-1` for every `q >= 2` and every `k >= 1` with `q ∤ k`
  (no `k >= q` needed). The proof is a Parseval argument on the
  `rho = 0` correlation identity of the audited Lemma E-RHO0: the prefix
  `s = 1..q-1` alone already forces `e = 0`.
- (4) **NONORBIT-S0 is REFUTED (COMPUTED exact, Sec. 5):** at `q = 12` there
  are non-orbit pairs with primitive common zeros of `L_1..L_{q-1}` --
  `(rho,k) = (2,20), (2,30), (2,32), (10,28), (10,30)` with exact
  `S0 = 12, 20, 24, 20, 20`. `q = 12` is the least `q` with a counterexample
  in the scanned range: no non-orbit pair at `q <= 11` (every `k >= q` by
  K-RED) has one, and the `--deep` run adds `q = 13`. The witnesses are
  pinned and checked definitionally, at several `G` and `d`, and by an
  independent tuple engine.
- (5) **Consequences:** Lemma NONORBIT-COVER
  ([x10-o3-forceshort2-506.md](x10-o3-forceshort2-506.md) Sec. 4.3) keeps its
  audited conditional proof but its hypothesis is **false in general**, so it
  can no longer cover the window as a class; at `rho = 0` the hypothesis is
  now a theorem, so **at `rho = 0` every window instance with `G >= 6q-3` is
  covered** (Corollary WINDOW-RHO0, on the audited imports). No `k`-uniform
  non-orbit `S0` bound better than the audited `S0 <= q+k-1`
  (S0-BOUND-MID) is proved. **O3 stays OPEN; E16 stays OPEN; no leaf
  upgraded; milestone 2 not complete; `c = 3` NOT STARTED.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem FRONT-FORM: closed form of `L_s` for `1 <= s <= k-q-1` | **PROVED HERE** (Sec. 2) |
| 2 | The equivalent RD form of the same identity | **PROVED HERE** (Sec. 2.3) |
| 3 | Corollary K-RED: prefix forms depend only on `k mod q` for `k >= 2q` | **PROVED HERE** (Sec. 3) |
| 4 | Theorem NONORBIT-S0-RHO0: `S0(q,0,k) <= q-1` for every `q ∤ k` | **PROVED HERE** (Sec. 4) |
| 5 | NONORBIT-S0 (forceshort2 Sec. 4.2) for all `q,rho,k` | **REFUTED** (Sec. 5, exact witnesses at `q = 12`) |
| 6 | Lemma NONORBIT-COVER as a class cover of the window | **INAPPLICABLE** in general (its hypothesis is false); **APPLICABLE at `rho = 0`** (Corollary WINDOW-RHO0) |
| 7 | A `k`-uniform non-orbit bound `S0 <= q-1` | **OPEN** (no such bound; the best proved is `S0 <= q+k-1`, S0-BOUND-MID) |
| 8 | The middle window `(G-2q+1)/2 < k < (G+2q-1)/2` at `d = q` | **OPEN** (unchanged) |
| 9 | `E-FORCE` for `rho != 0` in general / `ROT-CLS-(1)` for `h >= 2d` | **OPEN** (unchanged) |
| 10 | `c = 3` | **NOT STARTED** |
| 11 | O3 / E16 / leaves | **UNCHANGED, O3 OPEN, E16 OPEN**; no leaf upgraded, milestone 2 not complete |

Labels used: **PROVED** (a complete argument in this note or an imported
audited theorem at its audited scope), **COMPUTED exact** (an exact finite
computation, complete only for the stated range), **REFUTED** (an exact finite
witness contradicting a universal statement), **CONJECTURE**, **OPEN**,
**JUDGEMENT** (a reading of the record), **NOT STARTED**. There is no
floating-point computation.

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with `S = X A`, `T = X X`
(Lemma `C2-FORM`, imported audited): `m` with `5m < 6L`, `d in [1,m)`,
`G = m-d`, `r = m mod d`, `u = w[:d] in {0,1}^d`,
`w = u^{floor(m/d)} u[:r]` the length-`m` prefix of the `d`-periodic word
`p = u^infty` (R-RC1-1), `q` the minimal period of `u` (so `q | d`),
`P = w[:G]`, `v = w[G:m]`, `z = rot_k(P)`, `S = w + v + z`, `T = w + w`,
`h := m-L`. At `d = q` the normal form is `m = G+q`, `w = p^infty[:G+q]`.
The rotation convention is the documented one, `z = p[k:k+G]`, i.e.
`z_x = P[(x+k) % G]` for `x in [0,G)`
([x10-o3-c2-506.md](x10-o3-c2-506.md) Sec. 3.2); the verifier of this note uses
it (its `rot` is applied as `rot(P,-k,G)`).

Write `d = q D0`, `G = q T + rho` with `0 <= rho < q`,
`Delta_a := p_{a+rho} - p_a`, `F(a) := p_{a+k} - p_a`,
`H(a) := p_{a+k-rho} - p_a = F(a) - Delta_{a+k-rho}`,
`t := G-k` and `cut_t(p) := sum_c (p_c - p_{c+t})^2`. The defect is
`D_s := n_11(S,s) - n_11(T,s)` and `E_s := D_{s+q} - D_s`. The `E`-system is
`E_s` for `1 <= s <= L-q-1`, and
`Z_L := {p : E_s(p) = 0 for every 1 <= s <= L-q-1}`. The limit form is

```
L_s(q,rho,k) := E_s at any instance with G = rho (mod q) and G >= s+q+k
                (well defined by Lemma M-IND and independent of d by
                 Corollary L-IND, both audited)
S0(q,rho,k)  := the least S such that no primitive p has L_s(p) = 0
                for every 1 <= s <= S
LIMIT-FORCE(q,rho,k,S0): no primitive p has L_s(p) = 0 for every s <= S0
```

`k` is a **non-orbit** when `q ∤ k` and `q ∤ (G-k)`; `E-FORCE` (at a
non-orbit `k`) is `Z_L` primitive-free, and it implies `ROT-CLS-(1)` for every
`h` by Theorem EFORCE-ROTCLS (audited, R-O3R-3). Theorem REFL (audited,
R-O3SH-2) states `D_s(G,k,p) = D_s(G,G-k,p')` for `p'_j := p_{rho-1-j mod q}`,
a bijection of the primitive words; hence `E-FORCE` at `k` is equivalent to
`E-FORCE` at `G-k` (the set equality `Z_L(k) = Z_L(G-k)` is not claimed).

For a binary `q`-periodic word `p` all indices are read modulo `q`; `minperiod(p)`
is the least period of `p` (a divisor of `q`) and `p` is **primitive** when
`minperiod(p) = q`. The shift-`g` locus is `locus(g) := {p : p_i = p_{i+g}}`
with `g = gcd(q,k)`; it equals `{p : minperiod(p) | g}`. The audited Theorem
LIMIT-Z (R-O3RZ, R-O3MD-1) states that the common zero set of all `L_s`,
`s >= 1`, is exactly `locus(gcd(q,k))`.

**Repairs in force (not reopened here).** R-O3FS2-1..2, R-O3MD-1..3,
R-O3FS-1..6, R-O3PD-1..2, R-O3PR-1..4, R-O3IC-1..3, R-O3SB-1..6,
R-O3S0-1..6, R-O3RZ-1..2, R-O3LZ-1..4, R-O3L-1..6, R-O3F-1..4, R-O3DF-1,
R-O3M-1..3, R-O3S-1..5, R-O3R-1..6, R-O3E-1..3 and the base/rotcls repairs.
In particular: `LIMIT-FORCE(1)` is **false** (R-O3RZ-1) and is not used;
unrestricted periodicity is **refuted** (`539` of `1024` at `q = 8`,
R-O3FS-5) and is not retried -- Lemma PERIOD is the restricted statement
`s >= k`; rotation closure is refuted at `q = 6` and is not used; the
`d = q` junction split is locus-only; the fixed-instance span certificate
fails for `k` near `G` (R-O3S-5); the remainder set is
`{k : G-k in [1,q-1], q ∤ k}` (R-O3S0-1).

The limit form used by the verifier is the explicit form of the audited
Theorem LIMIT-FORM
([x10-o3-period-506.md](x10-o3-period-506.md) Sec. 3.1), valid for `s >= k`:

```
L_s = -R(s) + sum_{j<q} Delta_j (F(s+j) - F(rho-s+j))
    = -R(s) + X(s) - X(rho-s),      s >= k,
```

with `R(s) := sum_c F(c) F(c+s)` and `X(t) := sum_c Delta_c F(c+t)`.

## 2. Theorem FRONT-FORM (PROVED)

### 2.1 Statement

**Theorem FRONT-FORM.** Let `q >= 2`, `rho in [0,q)`, `k >= 1` and
`1 <= s <= k-q-1` (the range is empty unless `k >= q+2`). Then, as quadratic
forms in the binary `q`-periodic word `p`,

```
L_s = -R(s) + Y(s) - RH(s) + X(s) - X_H(rho-s),
```

where

```
Y(s)  := sum_c F(c) H(c+s),        RH(s) := sum_c H(c) H(c+s),
X_H(t) := sum_c Delta_c H(c+t),
```

and `R`, `X`, `F`, `H`, `Delta` are as in Sec. 1.

The identity is also the reason the range `s < k` is not covered by the
audited `s >= k` formula: the two formulas differ exactly by the `H`-terms
(Sec. 2.4).

### 2.2 Proof

Take the limit instance: `G = rho (mod q)`, `G >= s+q+k`, `d = q`,
`m = G+q`. Put `A := G-k`, `x0 := A-s-q` (so `x0 >= 0` by `G >= s+q+k`) and
`e_x := z_x - P_x` on `[0,G)`. By Lemma E-FIX (audited):

```
e_x = F(x)   for 0 <= x < A,        e_x = H(x)   for A <= x < G.
```

By Lemma E-ID-BAND ([x10-o3-period-506.md](x10-o3-period-506.md) Sec. 2,
PROVED, audited R-O3PD), valid for every `p` and every `0 <= s <= G-q`:

```
E_s = B_s + C2_s + C3_s,
B_s  = sum_{x<G-s-q} e_x e_{x+s+q} - sum_{x<G-s} e_x e_{x+s},
C2_s = sum_{j<q} Delta_j e_{s+j},
C3_s = -sum_{j<q} Delta_j e_{G-s-q+j}.
```

*The `C2` term.* For `j <= q-1`, `s+j <= s+q-1 < A` (since `A >= s+q`), so
`e_{s+j} = F(s+j)` and `C2_s = X(s)`.

*The `C3` term.* The index `G-s-q+j` is `rho-s+j` modulo `q`, and it lies in
the `H`-region (`>= A`) exactly when `j >= s+q-k`. In the range
`s <= k-q-1` the threshold `s+q-k` is negative, so every `j` is in the
`H`-region and `C3_s = -X_H(rho-s)`.

*The band sum.* Split `B1 := sum_{x<G-s-q} e_x e_{x+s+q}`. The first factor
is `F(x)` for `x < A` and `H(x)` for `x >= A` (the range reaches past `A`
because `s <= k-q-1` gives `G-s-q > G-k`); the second factor is
`H(x+s+q)` exactly for `x >= x0`. In `B2 := -sum_{x<G-s} e_x e_{x+s}`
the first factor is `F(x)` for `x < A` and `H(x)` for `x >= A`, and the second
factor switches at `x = x0+q` (since `A-s = x0+q`). So

```
B_s = sum_{x<x0} F F(x+s+q) - sum_{x<x0+q} F F(x+s)
    + sum_{x0 <= x < A} F H(x+s+q) - sum_{x0+q <= x < A} F H(x+s)
    + sum_{A <= x < G-s-q} H H(x+s+q) - sum_{A <= x < G-s} H H(x+s),
```

where each displayed range is nonempty exactly under the side conditions
`x0 >= 0` (`G >= s+q+k`), `s >= 1`, `s <= k-q-1` and `s <= k-1` -- all
satisfied. Since every summand is `q`-periodic in `x`,

- the first line is `-sum_{x=x0}^{x0+q-1} F F(x+s) = -R(s)`;
- the second line is `sum_{y=A+s}^{A+s+q-1} F H(y) = Y(s)`
  (the two ranges are `[A+s, A+s+q)` minus `[A+s, A+s)`, after the
  substitution `y = x+s+q` resp. `y = x+s`);
- the third line is `-sum_{y=A+s}^{A+s+q-1} H H(y) = -RH(s)`
  (the two ranges are `[A+s+q, G)` and `[A+s, G)`, whose difference is the
  `q`-window `[A+s, A+s+q)`).

Adding, `B_s = -R(s) + Y(s) - RH(s)` and hence
`E_s = -R(s) + Y(s) - RH(s) + X(s) - X_H(rho-s)`. `[]`

The verifier's block A checks the identity at every word for every case in
its range (`18800` evaluations default, `69488` deep), against the
definitional `L_s`, not against the formula.

### 2.3 The equivalent RD form (PROVED)

**Corollary FRONT-RD.** In the range of Theorem FRONT-FORM,

```
L_s = -R(s) + X(s) - X(rho-s) + X(rho+s-k) - RD(s) + RD(k-s),
RD(s) := sum_c Delta_c Delta_{c+s}.
```

*Proof.* Expanding `H(c) = F(c) - Delta_{c+k-rho}`:
`Y(s) = R(s) - X(rho-s-k)`,
`RH(s) = R(s) - X(rho-s-k) - X(s-k+rho) + RD(s)` and
`X_H(t) = X(t) - RD(t+k-rho)`. Substituting in Theorem FRONT-FORM and
cancelling gives the claim, with `RD(k-s) = RD(s-k)` by the symmetry of
`RD`. `[]`

Note that the first three terms are the audited `s >= k` formula. The
correction is `+X(rho+s-k) - RD(s) + RD(k-s)`.

### 2.4 The tail form as the companion

For `s >= k` the audited LIMIT-FORM gives `L_s = -R(s) + X(s) - X(rho-s)`.
So the front range differs from the tail range by exactly
`Y(s) - RH(s) - (X_H(rho-s) - X(rho-s))`, which is the `H`-dependent part:
the front range sees the slip run `[0,A)` through `H`, the tail range does
not. This is why no formula valid uniformly in `s` is obtained by simply
interpolating the two.

## 3. Corollary K-RED (PROVED)

**Corollary K-RED.** Let `q >= 2`, `rho in [0,q)`, `k >= 2q` and
`1 <= s <= q-1`. Then `L_s(q,rho,k) = L_s(q,rho,k+q)` as forms.

*Proof.* `k >= 2q` gives `s <= q-1 <= k-q-1`, so Theorem FRONT-FORM applies to
both `k` and `k+q` (the latter is `>= 2q` as well). Every term of the RD form
depends on `k` only through `k mod q`: `F(a) = p_{a+k}-p_a` and
`RD`, `R`, `X(s)`, `X(rho-s)`, `RD(s)` use `k` only modulo `q`, and the two
explicit `k`-terms are `X(rho+s-k)` and `RD(k-s)`. `[]`

**Consequence (K-RED reduction).** The prefix system `L_1,...,L_{q-1}` and
the two orbit conditions (`q | k`, `rho = k mod q`) depend only on `k mod q`
once `k >= 2q`. Hence for every `k >= q` the prefix system is the one at the
representative `k+ := 2q + (k mod q) in [2q,3q-1]` (same residue, `>= 2q`),
and a scan of `k in [q,3q]` covers every `k >= q`. In particular NONORBIT-S0
(for `k >= q`) is equivalent to its restriction to `k in [q, 3q]`.

The verifier's block B checks `770` cases (`1400` deep), `q <= 6`
(`q <= 7` deep), `k in [2q,4q]`, every `rho`, every `s <= q-1`.

## 4. Theorem NONORBIT-S0-RHO0 (PROVED)

**Theorem NONORBIT-S0-RHO0.** Let `q >= 2` and `k >= 1` with `q ∤ k`. Then

```
S0(q,0,k) <= q-1.
```

*Proof.* Let `rho = 0`. Then `G = m - d = 0 (mod q)` and `Delta = 0`. By Lemma
E-RHO0 (audited, [x10-o3-eid-506.md](x10-o3-eid-506.md) Sec. 3.2), for every
`s >= 1`

```
L_s(q,0,k) = -C(s),     C(s) := sum_c e_c e_{c+s},
```

where `e_c := p_{c+k} - p_c` is `q`-periodic and integer-valued, and
`C(s+q) = C(s)`. Let `p` be primitive with `C(s) = 0` for every
`1 <= s <= q-1`; then `C(s) = 0` for every `s != 0 (mod q)`. For a `q`-th root
of unity `omega`, with `E_i := sum_c e_c omega^{ic}`,

```
sum_{s=0}^{q-1} C(s) omega^{-is}
   = sum_c e_c omega^{ic} sum_s e_{c+s} omega^{-i(c+s)}
   = (sum_c e_c omega^{ic}) (sum_u e_u omega^{-iu})
   = E_{-i} E_i = |E_i|^2,
```

since `e` is real. The left side is `C(0) = sum_c e_c^2` (all other terms
vanish), so `|E_i|^2 = sum_c e_c^2` for every `i`; at `i = 0`, where
`E_0 = sum_c e_c = 0`, this gives `sum_c e_c^2 = 0`, hence `e = 0`. Then `p` is
`k`-invariant, so `minperiod(p) | gcd(q,k) < q` because `q ∤ k`, against
primitivity. `[]`

So `LIMIT-FORCE(q,0,k,q-1)` holds and `S0(q,0,k) <= q-1`.

**Remark.** The full-system statement at `rho = 0` (`LIMIT-Z` there, and
`E-FORCE-0` in the algorithmic chain) is audited [x10-o3-limit-506.md](x10-o3-limit-506.md)
Sec. 4. What is new here is that the **prefix** `s <= q-1` already forces
`e = 0`: the Parseval step uses only `C(s) = 0` for `s != 0 (mod q)`.

**Corollary WINDOW-RHO0 (PROVED on the audited imports).** At `rho = 0`
(`q | G`), every window instance `(G-2q+1)/2 < k < (G+2q-1)/2` with
`G >= 6q-3`, non-orbit `k`, admissible `L`, has `E-FORCE`, and
`ROT-CLS-(1)` for every `h`.

*Proof.* Lemma NONORBIT-COVER
([x10-o3-forceshort2-506.md](x10-o3-forceshort2-506.md) Sec. 4.3, PROVED
conditionally on NONORBIT-S0, audited with R-O3FS2-1) applies, its
hypothesis being Theorem NONORBIT-S0-RHO0 at `rho = 0` (the reflected pair of
its proof keeps `rho = 0`). `[]`

The verifier's block C checks the `rho = 0` identity (`1680` lags default,
`2520` deep) and the finite mechanism `C(s) != 0` for some `s <= q-1` at every
primitive word (`5752` triples default, `13816` deep).

## 5. Refutation of NONORBIT-S0 (COMPUTED exact)

### 5.1 The statement refuted

**Conjecture NONORBIT-S0** ([x10-o3-forceshort2-506.md](x10-o3-forceshort2-506.md)
Sec. 4.2, stated there as a Conjecture with exact evidence at `q <= 8`,
`k <= 3q`): for every `q >= 2`, every `rho in [0,q)` and every `k >= q` with
`q ∤ k` and `rho != k mod q`, one has `S0(q,rho,k) <= q-1`.

It is **false**. The failure occurs first at `q = 12`.

### 5.2 The witnesses

At `q = 12`, five non-orbit pairs have primitive common zeros of
`L_1,...,L_{q-1}` (pinned in verifier block E):

| `rho` | `k` | `k mod q` | least witness `word` | `word` (12-bit binary, most significant bit first) | exact `S0` |
|---|---|---|---|---|---|
| 2 | 20 | 8 | 923 | `001110011011` | 12 |
| 2 | 30 | 6 | 403 | `000110010011` | 20 |
| 2 | 32 | 8 | 403 | `000110010011` | 24 |
| 10 | 28 | 4 | 403 | `000110010011` | 20 |
| 10 | 30 | 6 | 403 | `000110010011` | 20 |

Each pair satisfies `q ∤ k`, `rho != k mod q` and `k >= q`; each witness has
`minperiod = 12` and `L_s(word) = 0` for every `1 <= s <= 11`. The zeros are
checked four ways: (i) through the reconstructed forms; (ii) definitionally by
the bit-mask engine at each `s`'s own least limit `G`, also at `G+q`
(Lemma M-IND) and at `d = 2q` (Corollary `L-IND`); (iii) by an independent
tuple implementation with explicit index loops (verifier block G
cross-checks the engine itself at `12928` comparisons); (iv) for the pair
`(2,20)`, in the opposite rotation convention as well (witness `806`), so the
refutation is not an artifact of the rotation direction.

### 5.3 Least `q`

The exact scan of every non-orbit pair over `k in [q,3q]` -- complete for every
`k >= q` by K-RED -- finds no counterexample for `q <= 11` (verifier block D:
`770` pairs and `670612` primitive evaluations default; `1058` pairs and
`3029332` evaluations at `q <= 13` with `--deep`, skipping `q = 12`). Hence
`q = 12` is the least `q` at which NONORBIT-S0 fails in the scanned range.

### 5.4 The exact values at `q = 12`

The maximum of `S0` over all `242` non-orbit pairs at `q = 12` is `24 = 2q`
(at `(rho,k) = (2,32)`); exactly `5` pairs exceed `q-1` (verifier block E).
For comparison the audited table gives the non-orbit maxima
`1,1,2,3,4,5,6` (`= q-2` for `q >= 3`) at `q = 2..8`
([x10-o3-forceshort2-506.md](x10-o3-forceshort2-506.md) Sec. 4.1) and the
orbit maximum `3q-2`. The failure is therefore not catastrophic -- `S0` stays
`O(q)` at every computed pair -- but the `q-1` target is false.

### 5.5 What this does not show

It does not show that a `k`-uniform non-orbit bound `S0 <= C q` fails: at
`q = 12` the computed maximum is `2q`, and the exact data is consistent with
`S0 <= 3q-2` (the orbit maximum), but neither is proved. It does not close or
open the window, and it upgrades no label.

## 6. What remains

- **The middle window** `(G-2q+1)/2 < k < (G+2q-1)/2` at `d = q`: **OPEN**.
  The `S0` route of Lemma NONORBIT-COVER is no longer available as a class
  cover: NONORBIT-S0 is false, and no `k`-uniform non-orbit bound better than
  the audited `S0 <= q+k-1` (S0-BOUND-MID) is proved. At `rho = 0` the window
  is covered for `G >= 6q-3` (Corollary WINDOW-RHO0). Any `k`-uniform bound
  `S0 <= B(q)` would again cover the window beyond a finite threshold, but
  none is proved.
- **`E-FORCE` for `rho != 0` in general** and **`ROT-CLS-(1)` for `h >= 2d`
  in general**: **OPEN** (unchanged).
- **`c = 3`**: **NOT STARTED**.
- **O3** stays **OPEN** and **E16** stays **OPEN**; no leaf upgraded;
  milestone 2 not complete.

## 7. Verification

[verify_506_x10_o3_nonorbit.py](verify_506_x10_o3_nonorbit.py) (standard
library only, exact integers, no randomness, no floating point in any
decision; the definitional `d`-multiple instance with the documented rotation
convention; every count pinned in `PINS`/`DEEP_PINS`; a block failure raises
`CheckError` and `main` returns nonzero; `--mutate` runs eight semantic
mutations, each of which must be rejected):

- **A** (`18800` evaluations; `--deep` `69488`). Theorem FRONT-FORM and its
  equivalent RD form (Corollary FRONT-RD) against the definitional `L_s`,
  every `(q,rho,k,s)` in range, every word, `q <= 5` (deep `q <= 6`).
- **B** (`770` cases; deep `1400`). Corollary K-RED, `q <= 6` (deep `q <= 7`),
  `k in [2q,4q]`, every `rho`, every `s <= q-1`.
- **C** (`1680` lags, `5752` triples; deep `2520`, `13816`). At `rho = 0`:
  the exact form identity `L_s = -R(s)` for `s <= 3q`, every `k` with
  `q ∤ k`, `q <= 7` (deep `q <= 8`); and `R(s) != 0` for some `s <= q-1`
  at every primitive word, every `k in [q,3q]` with `q ∤ k`.
- **D** (`770` pairs, `670612` primitive evaluations; deep `1058`,
  `3029332`). No primitive common zero of `L_1..L_{q-1}` at any non-orbit
  pair, `k in [q,3q]`, `q <= 11` (deep adds `q = 13`; `q = 12` is block E).
- **E** (five pinned pairs with witnesses, exact `S0` `12,20,24,20,20`, maximum
  `24`, `5` pairs above `q-1`). The refutation of Sec. 5, with the
  definitional checks at each `s`'s least `G`, at `G+q` and at `d = 2q`, the
  tuple-engine checks in both rotation conventions, and the exact `S0`.
- **F** (context pins). The audited `t < q` maxima `1,2,3,5,5,9,9` at
  `q <= 8` and the witnesses `S0(6,5,59) = 58`, `S0(6,4,59) = 4`,
  `S0(8,5,21) = 20`, `S0(8,4,21) = 4`, `S0(4,0,10) = 2` reproduced in the
  documented convention.
- **G** (`12928` comparisons). The bit-mask defect engine against the
  independent tuple implementation on small instances (`q <= 4`, every `p`,
  several `G`, `d`, `k`, `s`).
- **H** (`60` pairs: `cut_k` in the span of `L_1..L_{q-1}` in `55`, `cut_g` in
  `54`). At `q <= 5` the linear span of the prefix does not contain the two
  natural separators in every non-orbit case, so no linear certificate covers
  the prefix; `--mutate` includes the variant at `S = 2q` (where the counts
  change), which is rejected.

Default run `OK` (`710805` counted checks) in about `13` s; `--deep` `OK`
(`3129747`) in about `28` s; `--mutate` `8/8` in about `8` s; peak memory
`11.5` MB (`RUSAGE_CHILDREN` maxrss), far below `1.5` GB and far inside the
`20`-minute budget. `python3 docs/research/verify_506_m2_gap_map.py` prints
`OK` and `python3 scripts/check-research-docs.py` passes.

## 8. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on
the near-full band `R1`, `E16`): prove NONORBIT-S0 (or any `k`-uniform
non-orbit `S0` bound `<= q-1`) as a prefix-form statement, or the sharpest
correct partial result with exactly what remains -- after the merged
O3-forceshort2 audit, without claiming `c = 2` closed, without starting
`c = 3`, and without retrying refuted claims.

**Result.** (i) **NONORBIT-S0 is REFUTED**: at `q = 12` five non-orbit pairs
have primitive common zeros of `L_1..L_{q-1}` with exact
`S0 = 12,20,24,20,20`; `q = 12` is the least `q` with a counterexample in the
scanned range (`q <= 11` and `q = 13` clean, complete for every `k >= q`).
(ii) **Theorem FRONT-FORM is proved**: for `1 <= s <= k-q-1`,
`L_s = -R(s)+X(s)-X(rho-s)+X(rho+s-k)-RD(s)+RD(k-s)`; consequently the prefix
forms at `k >= 2q` depend only on `k mod q` (Corollary K-RED), reducing
NONORBIT-S0 to `k in [q,3q]`. (iii) **Theorem NONORBIT-S0-RHO0 is proved**:
`S0(q,0,k) <= q-1` for every `q ∤ k`, by a Parseval argument on the audited
`rho = 0` identity; at `rho = 0` the window is therefore covered for
`G >= 6q-3` on the audited imports. No `k`-uniform non-orbit bound is proved;
the window, `E-FORCE` for `rho != 0` and `ROT-CLS-(1)` for `h >= 2d` stay
OPEN; `c = 3` NOT STARTED. `O3`/`E16` stay OPEN; no leaf upgraded; milestone
2 not complete.

**Epistemic class.** Analytical proofs: Theorem FRONT-FORM and Corollary
FRONT-RD (Secs. 2, from the audited E-ID-BAND and E-FIX), Corollary K-RED
(Sec. 3), Theorem NONORBIT-S0-RHO0 and Corollary WINDOW-RHO0 (Sec. 4, from
the audited E-RHO0 and the audited conditional NONORBIT-COVER). Exact finite
computations, complete only for the stated ranges: verifier blocks A-G,
including the refutation witnesses of Sec. 5. Refuted: Conjecture
NONORBIT-S0. Imported audited results at their audited scope:
`TWO-ARC-CLASS`, `C2-FORM`, `C2-DEFECT`, `E-SYSTEM`, Lemma E-FIX, Lemma
E-RHO0, Theorem E-FORCE-0, Theorem EFORCE-ROTCLS, Lemma CUT-A-KERNEL, Lemma
M-IND, Corollary `L-IND`, Theorem LIMIT-FORM, Theorem LIMIT-REDUCTION,
Theorem REFL (bijection only), Theorem LIMIT-Z, Lemma E-ID-BAND, Theorem
ID-CUT, Corollary S0-BOUND-MID (context), Lemma NONORBIT-COVER. No Lean, no
general lower bound, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`; binary
alphabet in the defect and finite sections; `G >= L` (`h >= d`) where the
two-arc instance is used; `G = rho (mod q)`; `d = q` for the instance and the
window corollary; exact arithmetic; `p` ranges over every binary `q`-periodic
word; primitivity and non-orbit only where stated.

**Evidence.** Secs. 2-5 and
[verify_506_x10_o3_nonorbit.py](verify_506_x10_o3_nonorbit.py):
`18800` (`69488` deep) FRONT-FORM/FRONT-RD word evaluations, `770` (`1400`) K-RED
cases, `1680` (`2520`) `rho = 0` lags and `5752` (`13816`) support triples,
`770` (`1058`) no-counterexample pairs with `670612` (`3029332`) primitive
evaluations, the five pinned refutation pairs with exact `S0`
`12,20,24,20,20`, the context pins, `12928` engine cross-checks, `60` span
cases and `8/8` semantic mutations caught; default, `--deep` and `--mutate`
all `OK`. Plus
the audited statements of the `c = 2` chain listed in Sec. 1.

**Failed approaches.** None retried: `LIMIT-FORCE(1)` is false (R-O3RZ-1);
unrestricted periodicity is refuted (R-O3FS-5) and Lemma PERIOD is only the
restricted `s >= k` statement; rotation closure is refuted at `q = 6`; the
`d = q` junction split is locus-only; the fixed-instance span certificate
fails near `G` (R-O3S-5); `LIMIT-Z` is not assumed anywhere. New here: the
span-certificate route to the prefix (is `cut_k` or `cut_g` in the span of
`L_1..L_{q-1}`?) fails in the exact scan: at `q <= 5` the prefix span contains `cut_k` in
`55` of `60` non-orbit pairs and `cut_g` in `54` (e.g. `q = 4`, `rho = 1`,
`k = 3`, rank `3`), so no linear separator is obtained; and NONORBIT-S0 itself is now refuted, so the `S0 <= q-1` target is
not retried.

**Recommended next packet.** (i) An independent audit of this note and
verifier, in particular of Theorem FRONT-FORM's region split and of the
`q = 12` refutation witnesses. (ii) The window at `d = q`: with the `q-1`
route refuted, a `k`-uniform non-orbit bound (the exact data suggests
`S0 <= 2q` or `3q-2`; both unproved), or a non-vanishing argument at
`s = G-q-k` / a separator at the lag `s = G-d`. (iii) Only then `c = 3`.

**Branch and commit.**
`research/506-s50-o3nonorbit-20261223`, based on `origin/optimal-noisy`;
this note, its verifier and the O3 gap-map NOTE are committed there (signed
commit, `Co-authored-by` per AGENTS.md; see the branch tip for the hash).

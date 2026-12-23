# O3 `c = 2` at `d = q`: the explicit middle-range identity for `E_s` at the `E-ID-BAND` boundary, its block sum, and the span identity that would give `S0 <= k-1` (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note with new analytical identities and exact finite
computations; UNAUDITED.** No Lean formalization, no milestone completion, no
leaf upgraded. Issue #506, milestone 2, exactly `eps = 1/20`, under the scope
lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Branch `research/506-s50-o3midid-20261223`, based on `origin/optimal-noisy`.
The exact verifier is
[verify_506_x10_o3_midid.py](verify_506_x10_o3_midid.py) (standard library
only, exact integers, no randomness, no floating point in any decision;
default `OK` `165985` checks in about `3.4` s, `8/8` semantic mutations
detected, `12.1` MB peak).

This packet was asked, after the merged O3 front-period audit
(R-O3FP-1..2), for the middle-range identity of `E_s`, `s in [k-q,k-1]`, at
the `E-ID-BAND` boundary `G-s-q in [A-q+1, A]`, and then for
`S0 <= k-q+g_2-2` (the observed pattern) or at least `S0 <= k-1`, or the
sharpest correct partial identity with an exact statement of what is
missing. It continues the audited chain
[x10-o3-frontperiod-506.md](x10-o3-frontperiod-506.md) (R-O3FP-1..2),
[x10-o3-kuniform-506.md](x10-o3-kuniform-506.md) (R-O3KU-1..3),
[x10-o3-middle-506.md](x10-o3-middle-506.md) (R-O3MD-1..3),
[x10-o3-period-506.md](x10-o3-period-506.md) (R-O3PR-1..4, R-O3PD-1..2)
and their merged audits. **All repairs stay in force**; only repaired/audited
forms are used. The refuted routes (`LIMIT-FORCE(1)`, unrestricted
periodicity, rotation closure, the `q-1` route) are recorded and not retried.

What is obtained:

- (1) **Theorem MID-ID (PROVED HERE from the audited Lemma E-ID-BAND,
  Sec. 2):** for `1 <= r <= q`, `s = k-r`, in the limit regime
  `G = rho (mod q)`, `G >= 2k+q`,

  ```
  E_{k-r} = -Phi(k-r) + sum_{u<r} Delta_u h_{rho-r+u} + C(k-r)
            - sum_{j<q-r} Delta_j f_{rho+r+j-k}
            - sum_{j>=q-r} Delta_j h_{rho+r+j-k},
  ```

  with `f_c = p_{c+k}-p_c`, `h_c = p_{c+k-rho}-p_c`,
  `Delta_c = p_{c+rho}-p_c`, `Phi(t) = sum_c f_c f_{c+t}` and
  `C(t) = sum_c Delta_c f_{c+t}`. This is the requested case split: for
  `s in [k-q,k-1]` the boundary index is `G-s-q = A+(k-s)-q`, i.e.
  `A+r-q in [A-q+1, A]` with `A = G-k`, and the identity records exactly
  which band indices fall below `A` (where `e = f`) and which fall into
  `[A, G)` (where `e = h`).
- (2) **Corollary BLOCK-SUM (PROVED HERE, Sec. 3):** with
  `M_j := L_{k-q+j}`,

  ```
  sum_{j<q} M_j = sum_{u<q} Delta_u (Pf_{u+1} - H_u) + sum_{u<q} h_{rho-k+u} Pd_u,
  Pf_j := sum_{v<j} f_{rho-k+v},  H_u := sum_{v<u} h_{rho+v},
  Pd_u := sum_{v<u} Delta_v.
  ```
- (3) **Proposition RHO0-MID (PROVED HERE, Sec. 4):** at `rho = 0` the
  identity collapses to `M_j = -Phi(k-q+j)` exactly, and `Phi` is the
  autocorrelation of a `g_2`-periodic sequence at a union word; the
  zero-window lemma then would give `S0 <= k-q+g_2-2`. This is a complete
  model of the intended `g_2-2` argument; in the general case the cross
  terms with `Delta` break it, and at `rho = 0` no primitive union word
  exists at all (Lemma RHO0-UNION), so it does not settle the general case.
- (4) **The span identity (CONJECTURE MID-HALF, Sec. 5):** on the union span
  `U = V_{g_1} + V_{g_2}` (the Fourier support condition of Theorem
  FRONT-ZERO), the exact data give `sum_{j<q} M_j = cut_k/2 = W_0 - W_k`.
  It is verified exactly at `q = 12` on all `100` span words of each of the
  four pairs (`400` checks, Block D), and it holds at `rho = 0`. **If it is
  a theorem then `S0(q,rho,k) <= k-1` for every `q ∤ k`, `k >= 2q+1`**
  (Proposition MID-HALF-S0, PROVED as an implication).
- (5) **The block-level zero set (CONJECTURE MID-LOCUS, Sec. 5.3):** the
  common zero set of the whole middle block is exactly the shift-`gcd(q,k)`
  locus (COMPUTED exact for `q <= 5`, every `rho`, `k in [2q+1,3q]`,
  every `p`, Block E). It likewise implies `S0 <= k-1`.
- (6) **Exact lag data (COMPUTED exact, Block D):** at `q = 12` the largest
  first-nonzero lag of the middle block is `g_2-2` at every one of the four
  pairs (`(2,30),(2,32),(10,28),(10,30)`, `24` primitive union words each),
  reproducing the merged pattern with the exact union test.
- (7) **What is missing (Sec. 6):** a proof of MID-HALF or of MID-LOCUS, i.e.
  a non-vanishing argument on the span. The identity of Sec. 2 alone does
  not give it: the plain block sum is not always nonzero as a form (it is
  identically zero at `rho = 0`), so the span hypothesis is essential.

**O3 stays OPEN; E16 stays OPEN; no leaf upgraded; milestone 2 not complete;
`c = 2` not closed here; `c = 3` NOT STARTED.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem MID-ID: the explicit middle-range identity for `E_{k-r}` | **PROVED HERE** (Sec. 2, on the audited Lemma E-ID-BAND) |
| 2 | Corollary BLOCK-SUM: the summed identity | **PROVED HERE** (Sec. 3) |
| 3 | Proposition RHO0-MID: `M_j = -Phi(k-q+j)` at `rho = 0` | **PROVED HERE** (Sec. 4) |
| 4 | Lemma ZERO-WINDOW and the `rho = 0` `g_2-2` mechanism | **PROVED HERE** (Sec. 4.2) |
| 5 | Lemma RHO0-UNION: no primitive union word at `rho = 0`, `q ∤ k` | **PROVED HERE** (Sec. 4.3) |
| 6 | Conjecture MID-HALF: `sum_{j<q} M_j = cut_k/2` on the union span | **CONJECTURE**; exact at `q = 12` (Block D), at `rho = 0` proved |
| 7 | Proposition MID-HALF-S0: MID-HALF implies `S0 <= k-1` | **PROVED HERE** (Sec. 5.2, implication on audited FRONT-ZERO) |
| 8 | Conjecture MID-LOCUS: zeros of the middle block `=` the locus | **CONJECTURE**; COMPUTED exact `q <= 5` (Block E) |
| 9 | Proposition MID-LOCUS-S0: MID-LOCUS implies `S0 <= k-1` | **PROVED HERE** (Sec. 5.3) |
| 10 | Lag maximum `g_2-2` at `q = 12` | **COMPUTED exact** (Block D) |
| 11 | `S0 <= k-q+g_2-2` in general | **OPEN** |
| 12 | `S0 <= k-1` in general | **OPEN** (proved only conditionally, items 7, 9) |
| 13 | `E-FORCE` for `rho != 0` in general / `ROT-CLS-(1)` for `h >= 2d` | **OPEN** (unchanged) |
| 14 | `c = 3` | **NOT STARTED** |
| 15 | O3 / E16 / leaves | **UNCHANGED, O3 OPEN, E16 OPEN**; no leaf upgraded, milestone 2 not complete |

Labels used: **PROVED** (a complete argument in this note or an imported
audited theorem at its audited scope), **COMPUTED exact** (an exact finite
computation, complete only for the stated range), **CONJECTURE**,
**REFUTED**, **OPEN**, **NOT STARTED**. There is no floating-point
computation.

## 1. Setting, notation and imports

As in [x10-o3-frontperiod-506.md](x10-o3-frontperiod-506.md) Sec. 1
(repaired R-O3FP-1..2) and [x10-o3-middle-506.md](x10-o3-middle-506.md)
Sec. 1 (repaired R-O3MD-1..3). At the limit instance `d = q`, `m = G+q`,
`G = rho (mod q)`, `p = u^infty` binary `q`-periodic, `w = p^infty[:G+q]`,
`P = w[:G]`, `v = w[G:G+q]`, `z = rot_k(P)`, `S = P v z`, `T = w w`,
`e_x = z_x - P_x`, `A := G-k`, `D_s := n_11(S,s) - n_11(T,s)`,
`E_s := D_{s+q} - D_s`, and

```
L_s(q,rho,k) := E_s at any instance with G = rho (mod q) and G >= s+q+k
                (well defined by Lemma M-IND and Corollary L-IND, audited)
S0(q,rho,k)  := the least S such that no primitive p has L_s(p) = 0
                for every 1 <= s <= S
M_j          := L_{k-q+j},  j = 0..q-1   (the middle block)
```

`g_1 := gcd(q,k)`, `g_2 := gcd(q,k-rho)`, `g_12 := gcd(g_1,g_2)`,
`cut_t(p) := sum_c (p_c - p_{c+t})^2`, `W_t := sum_c p_c p_{c+t}`,
`locus(g) := {p : p_i = p_{i+g}}`.

The q-periodic sequences (all with zero period sum):

```
f_c     := p_{c+k} - p_c          h_c := p_{c+k-rho} - p_c
Delta_c := p_{c+rho} - p_c        Phi(t) := sum_c f_c f_{c+t}
C(t)    := sum_c Delta_c f_{c+t}  RD(t)  := sum_c Delta_c Delta_{c+t}
```

Identities used: `h_c = f_c - Delta_{c+k-rho} = f_{c-rho} - Delta_{c-rho}`,
`cut_k = sum_c f_c^2`, `sum_c f_c = sum_c h_c = sum_c Delta_c = 0`.

`e` in closed form (Lemma E-FIX's instance reading, audited; `A = G-k`):

```
e_x = f_x    for 0 <= x < A,        e_x = h_x    for A <= x < G.
```

The union span is `U := V_{g_1} + V_{g_2}` over `Q`, where
`V_g = {p : p is g-periodic}`; `U` is exactly the set of `p` whose Fourier
transform is supported in `H_1 u H_2` (`H_g` the `g`-th roots of unity).
A word of `U` is called a union word. Membership is a **rational** linear
condition, not an `F_2` one (Sec. 6.2).

Imported audited statements, at their audited scope:

- **Lemma E-ID-BAND** (R-O3PD, [x10-o3-period-506.md](x10-o3-period-506.md)
  Sec. 2): for `0 <= s <= G-q`,
  `E_s = B_s + C2_s + C3_s` with
  `B_s = sum_{x<G-s-q} e_x e_{x+s+q} - sum_{x<G-s} e_x e_{x+s}`,
  `C2_s = sum_{j<q} Delta_j e_{s+j}`,
  `C3_s = -sum_{j<q} Delta_j e_{G-s-q+j}`;
- **FRONT-POLY / FRONT-ZERO** (R-O3KU): for `1 <= s <= k-q-1`,
  `L_s = [x^s] M_front W`, `M_front = (x^k-1)(1-x^{rho-k})`; for `k >= 2q+1`,
  the front forms vanish on one full period `{1,...,q}` iff `hat p` is
  supported in `H_1 u H_2` (i.e. `p in U`);
- **TAIL-POLY** (R-O3PD, LIMIT-FORM): for `s >= k`, `L_s = T_s` with
  `T_s := [x^s] M_tail W`, `M_tail = x^{rho-k}(x^k-1)^2`;
- **TAIL-SUPPORT** (R-O3KU): at a union word `T` is supported on `H_2`,
  hence `g_2`-periodic in `s`;
- **PERIOD** (R-O3PD): `L_{s+q} = L_s` for `s >= k`;
- **ID-CUT** (R-O3PD): `L_s = -cut_k` for `s >= k`, `s = rho (mod q)`;
- **CUT-A-KERNEL** (R-O3IC, R-O3MD): a primitive `cut_k`-zero has `q | k`;
- **VANISH-A/B/C** (R-O3MD): at the locus `E_s = 0` for all `s >= 1`.

## 2. Theorem MID-ID (PROVED)

### 2.1 Statement

**Theorem MID-ID.** Let `q >= 2`, `rho in [0,q)`, `k >= q+1`, `G = rho (mod q)`
with `G >= 2k+q`, `p` binary `q`-periodic and `1 <= r <= q`. With
`s = k-r` (so `s+q+k <= 2k+q-1 <= G` and `E_s = L_s`), the identity in
item (1) of the summary holds.

The boundary index is `G-s-q = A+r-q`, and since `1 <= r <= q` it lies in
`[A-q+1, A]`: this is exactly the boundary case of the packet question.

### 2.2 Proof

Write `S1 = sum_{x<G-s-q} e_x e_{x+s+q}` and `S2 = sum_{x<G-s} e_x e_{x+s}`,
so `B_s = S1 - S2`; put `y := x+s+q = x+k-r+q` in `S1` and `y := x+s = x+k-r`
in `S2`.

*(a) First band sum.* `G-s-q = A+r-q <= A`, so the first factor is `f_x` for
every `x` in `S1`. The second factor is `f_y` for `y < A`, i.e.
`x < A-k+r-q = G-2k+r-q` (nonnegative by `G >= 2k+q`), and `h_y` after that:

```
S1 = sum_{x<A-k+r-q} f_x f_{x+k-r+q} + sum_{x=A-k+r-q}^{A+r-q-1} f_x h_{x+k-r+q}
```

(the second range has length `k`).

*(b) Second band sum.* In `S2` the first factor is `f_x` for `x < A` and
`h_x` for `A <= x < A+r`; the second factor is `f_y` for `x < A-k+r` and `h_y`
after:

```
S2 = sum_{x<A-k+r} f_x f_{x+k-r}
     + sum_{x=A-k+r}^{A-1} f_x h_{x+k-r}
     + sum_{x=A}^{A+r-1} h_x h_{x+k-r}.
```

*(c) The `f f` difference.* Since `f_{x+k-r+q} = f_{x+k-r}` and the summand is
`q`-periodic,

```
sum_{x<A-k+r-q} f_x f_{x+k-r} - sum_{x<A-k+r} f_x f_{x+k-r}
  = -sum_{x=A-k+r-q}^{A-k+r-1} f_x f_{x+k-r} = -Phi(k-r).
```

*(d) The `f h` difference.* Substituting `x' = x+q` in the second sum of (a)
gives `S1`'s `f h` part `= sum_{x'=A-k+r}^{A+r-1} f_{x'} h_{x'+k-r}`, hence
`S1 - S2` contributes `sum_{x=A}^{A+r-1} f_x h_{x+k-r}`.

*(e) The `h h` term.* `-sum_{x=A}^{A+r-1} h_x h_{x+k-r}`.

*(f) `B_s`.* Adding (c)-(e) and using `f_x - h_x = Delta_{x+k-rho}`,

```
B_s = -Phi(k-r) - sum_{x=A}^{A+r-1} (h_x - f_x) h_{x+k-r}
    = -Phi(k-r) + sum_{x=A}^{A+r-1} Delta_{x+k-rho} h_{x+k-r}.
```

*(g) `C2_s`.* `s+j <= k+q-2 < A` (as `A >= k+q`), so `e_{s+j} = f_{s+j}` and
`C2_s = C(k-r)`.

*(h) `C3_s`.* Split `j < q-r` (index `A+r-q+j < A`, `e = f`) and
`j >= q-r` (index in `[A, A+r)`, `e = h`), and reduce indices modulo `q`
using `G = rho (mod q)`: `A+u+k-rho = u`,
`A+u+k-r = rho-r+u`, `A+r-q+j = rho+r+j-k`. []

### 2.3 Remarks

- The three cases `s <= k-q-1`, `k-q <= s <= k-1`, `s >= k` are the split of
  VANISH-A/B/C; MID-ID is the third case's general-`p` refinement (VANISH-B
  is the locus specialization, re-derived here with `f = 0`).
- For `s >= k` the same bookkeeping gives Theorem LIMIT-FORM, and for `rho`
  such that `Delta = 0` (i.e. `q | rho`) it gives the `rho = 0` case of
  Sec. 4.
- The verifier's Block A checks Theorem MID-ID against the definitional
  defect on the whole cube, `126000` `(q,rho,k,p,r)` checks at `q <= 7`
  (every `rho`, `k in [q+1,3q]`, every `p`, every `r`).

## 3. Corollary BLOCK-SUM (PROVED)

**Corollary BLOCK-SUM.** Same hypotheses. Then the identity in item (2) of
the summary holds.

*Proof.* Sum Theorem MID-ID over `r = 1..q`.

- `sum_{r=1}^q Phi(k-r) = sum_{t=0}^{q-1} Phi(t) = sum_c f_c (sum_t f_{c+t})
  = (sum_c f_c)^2 = 0`, and likewise `sum_r C(k-r) = 0` because
  `sum_c f_c = 0`.
- `sum_{r=1}^q sum_{u<r} Delta_u h_{rho-r+u} = sum_u Delta_u
  sum_{v=1}^{q-u} h_{rho-v} = -sum_u Delta_u H_u`, since
  `sum_{v=1}^{q-u} h_{rho-v} = -sum_{v=0}^{u-1} h_{rho+v}` (the full period
  sum of `h` vanishes).
- `sum_{r=1}^q sum_{j<q-r} Delta_j f_{rho+r+j-k} = sum_j Delta_j
  sum_{t=1}^{q-j-1} f_{rho-k-t} = -sum_j Delta_j Pf_{j+1}`, since
  `sum_{t=1}^{q-j-1} f_{x-t} = -sum_{t=0}^{j} f_{x+t}` (`x = rho-k`).
- `sum_{r=1}^q sum_{j>=q-r} Delta_j h_{rho+r+j-k} = -sum_u h_{rho-k+u} Pd_u`
  (with `u = r+j-q`, `r` from `u+1` to `q`, and `sum_{v>=u} Delta_v
  = -Pd_u`).

Collecting the signs gives the formula. []

The verifier's Block B checks Corollary BLOCK-SUM at `19440` instances
(`q <= 7`, every `rho`, `k in [q+1,3q]`, every `p`).

## 4. The `rho = 0` case (PROVED)

### 4.1 Proposition RHO0-MID

**Proposition RHO0-MID.** Let `rho = 0`. Then `Delta = 0`, `h = f`, and for
every `r in [1,q]`, `E_{k-r} = -Phi(k-r)`, i.e. `M_j = -Phi(k-q+j)`.

*Proof.* In Theorem MID-ID every term with `Delta` vanishes and `C = 0`. []

The verifier's Block C checks it at `19440` `(q,k,j,p)` points
(`q <= 7`, `k in [q+1,3q]`, every `p`, every `j`).

### 4.2 Lemma ZERO-WINDOW and the `g_2-2` mechanism

**Lemma ZERO-WINDOW.** Let `Psi` be `g`-periodic with `sum_{t<g} Psi(t) = 0`.
If `Psi(t) = 0` for `g-1` consecutive `t`, then `Psi` is identically zero.

*Proof.* The zero window meets `g-1` residue classes; at most one class `t_0`
can be nonzero, and the period sum forces `Psi(t_0) = 0`. []

**Proposition RHO0-LAG (PROVED).** Let `rho = 0`, `q ∤ k`, `k >= 2q+1`, and
suppose a primitive union word `p` exists. Then there is `j <= g_2-2` with
`M_j != 0`.

*Proof.* At a union word `f` is `g_2`-periodic (Sec. 5.1), so `Phi` is
`g_2`-periodic, and `sum_{t<g_2} Phi(t) = (q/g_2)(sum_{c<g_2} f_c)^2 = 0`
(the last because `sum_c f_c = 0`). If
`M_j = 0` for `j <= g_2-2`, then `Phi` vanishes on `g_2-1` consecutive lags
and Lemma ZERO-WINDOW gives `Phi = 0`, contradicting
`Phi(0) = sum_c f_c^2 = cut_k != 0` (CUT-A-KERNEL, `q ∤ k`, primitive). []

### 4.3 Lemma RHO0-UNION (the vacuity)

**Lemma RHO0-UNION.** Let `rho = 0`. Then `g_1 = g_2 = gcd(q,k) =: g` and
`U = V_g`; if `q ∤ k` then `U` contains no primitive word.

*Proof.* `p in V_g` implies `minperiod(p) | g`; primitivity gives
`minperiod(p) = q`, hence `q | g`, and `g | q` gives `g = q`, i.e. `q | k`. []

So at `rho = 0` the bound `S0 <= q <= k-q-1` is already known and
Proposition RHO0-LAG is vacuous as stated; it is recorded because it is the
exact mechanism that the general case would need. The obstruction in the
general case is visible in Theorem MID-ID: `M_j` is `-Phi(k-q+j)` plus partial
correlation terms in `Delta` and `h`, and `Delta` is not `g_2`-periodic, so
`M_j` is not `g_2`-periodic and the ZERO-WINDOW argument does not apply.

## 5. The union span: MID-HALF, MID-LOCUS and `S0 <= k-1`

### 5.1 Structure on the span (PROVED)

**Lemma SPAN-STRUCT.** Let `p in U = V_{g_1} + V_{g_2}`. Then
`h = (x^{k-rho}-1)p` is `g_1`-periodic and `f = (x^k-1)p` is `g_2`-periodic.

*Proof.* For `omega in H_2` (i.e. `omega^{g_2} = 1`) one has
`omega^{k-rho} = 1` since `g_2 | k-rho`, so `hat h(omega) = 0`: `h` is
supported on `H_1`, i.e. `g_1`-periodic. For `omega in H_1`,
`omega^k = 1`, so `hat f(omega) = 0`: `f` is supported on `H_2`, i.e.
`g_2`-periodic. (`Delta = (x^rho-1)p` need not be periodic on the span: it
is `g_2`-periodic when `p in V_{g_2}`, and at `(q,k) = (12,30)` only `16` of
the `100` span words have it `g_2`-periodic and `64` have it
`g_1`-periodic.) []

### 5.2 Conjecture MID-HALF and Proposition MID-HALF-S0

**Conjecture MID-HALF.** For every `q >= 2`, `rho in [0,q)`, `k >= 2q+1` and
`p in U`:

```
sum_{j<q} M_j = cut_k/2 = W_0 - W_k.
```

*Evidence.* COMPUTED exact at `q = 12` for `(rho,k) = (2,30), (2,32),
(10,28), (10,30)`: every one of the `100` 0/1 span words of each pair
satisfies `2 sum_j M_j = cut_k` (Block D, `400` checks). It is PROVED at
`rho = 0`: the left side is `-sum_j Phi(k-q+j) = -sum_t Phi(t) = 0` and
`cut_k = 0` on `U = V_{g_1}` (Lemma RHO0-UNION). It is not asserted for
arbitrary `p`: at `q = 6`, `rho = 1`, `k = 15`, `p = 000111` (not a union
word) the sum is `-1` while `cut_k/2 = 3`.

**Proposition MID-HALF-S0 (PROVED implication).** Assume MID-HALF for all
`q, rho` and `k >= 2q+1`. Then `S0(q,rho,k) <= k-1` for every `q ∤ k` and
`k >= 2q+1`.

*Proof.* Let `p` be primitive. If `p` is not a union word, then `k >= 2q+1`
and FRONT-ZERO give `L_s(p) != 0` for some `1 <= s <= q <= k-q-1`. If `p`
is a union word, `cut_k != 0` (CUT-A-KERNEL: `cut_k = 0` would make
`minperiod(p) | g_1 < q`), so MID-HALF gives some `M_j != 0` with
`j <= q-1`, i.e. `L_s(p) != 0` for some `s <= k-1`. []

So a proof of MID-HALF would improve Theorem MID-LAG (`S0 <= k`) by one lag
on every pair and would cover the window instances with `2k <= G-q+1` (one
more than MID-COVER-LAG); the sharper target `S0 <= k-q+g_2-2` would cover
`2k <= G-g_2+2`.

### 5.3 Conjecture MID-LOCUS

**Conjecture MID-LOCUS.** For every `q >= 2`, `rho in [0,q)`, `k >= 2q+1`,
`{p : M_j(p) = 0 for all j} = locus(g_1)`.

*Evidence.* COMPUTED exact at `q <= 5`, every `rho`, `k in [2q+1,3q]` with
`q ∤ k`, every `p` (`30` cases, `66` zero words, all in the locus; Block E).
The inclusion `locus(g_1) <= zeros` is PROVED (VANISH-B). It is the exact
middle-block analogue of Theorem TAIL-LOCUS and of `LIMIT-Z`.

**Proposition MID-LOCUS-S0 (PROVED implication).** Assume MID-LOCUS. Then
`S0(q,rho,k) <= k-1` for every `q ∤ k`, `k >= 2q+1`.

*Proof.* As in Proposition MID-HALF-S0: a primitive union word is not in
`locus(g_1)`, so some `M_j != 0` with `j <= q-1`. []

## 6. Exact data and obstructions

### 6.1 The lag maximum (COMPUTED exact)

At `q = 12`, for the four pairs with primitive union words, the largest lag
`j` of a first nonzero in the middle block is `g_2-2`: `(2, 4, 4, 2)` for
`g_2 = (4,6,6,4)` (Block D). The block sum is `cut_k/2` on every span word
(Sec. 5.2). The pattern `lag <= g_2-2` is data, not a theorem; the
`rho = 0` mechanism of Sec. 4.2 is the only proved instance.

### 6.2 Obstructions

1. **The plain block sum is not always nonzero as a form.** At `rho = 0`
   every term of Corollary BLOCK-SUM vanishes and `sum_j M_j = 0`
   identically (while `cut_k` need not be zero off the span). Hence any
   general non-vanishing argument must use the span hypothesis, a different
   functional of the `M_j`, or an extra structure.
2. **The union condition is rational, not `F_2`.** The Fourier condition
   `hat p` supported in `H_1 u H_2` means `p in V_{g_1}+V_{g_2}` over `Q`.
   Testing membership with Gaussian elimination over `F_2` gives spurious
   words: at `q = 10`, `(g_1,g_2) = (2,5)`, `p = 0000011111` passes the
   `F_2` test but is not in the span (exactly checked), and it has
   `M_0 = cut_k != 0`, which appeared to contradict Remark MID-START
   (Remark of the front-period note) until the test was corrected. The
   verifier's Block D mutation `union_gf2` records this: the `F_2` test is
   rejected.
3. **The middle is not a function of `W`.** Merged witness
   `(q,rho,k,s) = (5,2,3,1)`: `00011` and `00110` share `W = (2,1,0,0,1)`
   but have `L_1 = -2` and `-1`. So the polynomial route through `W` that
   proves FRONT-POLY and TAIL-POLY cannot prove MID-HALF directly.
4. **`Delta` need not be periodic on the span** (Lemma SPAN-STRUCT remark), which
   is precisely what breaks the `rho = 0` mechanism.

## 7. What remains

- **A proof of MID-HALF (or MID-LOCUS), i.e. a non-vanishing argument on
  the span**: OPEN. With it, `S0 <= k-1` is immediate (Propositions
  MID-HALF-S0, MID-LOCUS-S0).
- **The sharper `S0 <= k-q+g_2-2`**: OPEN; it needs besides MID-HALF that a
  zero run of length `g_2-1` inside the middle forces the whole middle block
  to vanish (the `rho = 0` argument of Sec. 4.2 does exactly this).
- **The middle window** `(G-2q+1)/2 < k < (G+2q-1)/2` at `d = q`:
  **OPEN** (unchanged).
- **`E-FORCE` for `rho != 0` in general**, **`ROT-CLS-(1)` for `h >= 2d`**:
  **OPEN** (unchanged).
- **`c = 3`**: **NOT STARTED**.
- **O3** stays **OPEN**, **E16** stays **OPEN**; no leaf upgraded;
  milestone 2 not complete.

## 8. Verification

[verify_506_x10_o3_midid.py](verify_506_x10_o3_midid.py) (standard library
only, exact integers, no randomness, no floating point in any decision;
every block value is compared with `PINS`; a failure raises `CheckError` and
`main` returns nonzero):

- **A** (`126000` checks). Theorem MID-ID against the definitional defect on
  the whole cube: `q <= 7`, every `rho`, `k in [q+1,3q]`, every `p`, every
  `r in [1,q]`, at `G` the least `G = rho (mod q)` with `G >= 2k+2q`.
- **B** (`19440`). Corollary BLOCK-SUM at the same instances.
- **C** (`19440`). Proposition RHO0-MID: at `rho = 0`, `M_j = -Phi(k-q+j)`
  for every `j`.
- **D** (`D_census = ((2,30,100,24),(2,32,100,24),(10,28,100,24),(10,30,100,24))`,
  `D_ident = 400`, `D_maxlag = (2,4,4,2)`). At `q = 12`: the exact span census
  (`100` 0/1 span words, `24` primitive, per pair), MID-HALF on every span
  word, and the in-block lag check `max first-nonzero = g_2-2`.
- **E** (`E = (30,66)`). The middle-block common zero set equals the locus
  for `q <= 5`, every `rho`, `k in [2q+1,3q]` with `q ∤ k`, every `p`
  (`30` cases, `66` zero words).
- **F** (`--mutate`, `8/8`). Semantic mutations, each of which must raise:
  the sign of the `Delta h` term of MID-ID; `f` for `h` in the `C3` boundary
  sum; the `h Pd` term dropped from BLOCK-SUM; the `Phi` shift by one at
  `rho = 0`; the `F_2` union test; `cut_k` for `cut_k/2`; the lag pin off by
  one; the locus `g_2` for `g_1`.

Default `OK` in about `3.4` s, `--mutate` `8/8`, `12.1` MB peak, far below
`1.5` GB. `python3 docs/research/verify_506_m2_gap_map.py` prints `OK` and
`python3 scripts/check-research-docs.py` passes.

## 9. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on
the near-full band `R1`, `E16`), gap-map entry E16: derive the explicit
middle-range identity for `E_s`, `s in [k-q,k-1]`, at the `E-ID-BAND`
boundary `G-s-q in [A-q+1, A]`, and prove `S0 <= k-q+g_2-2` (the observed
pattern) or at least `S0 <= k-1`, or the sharpest correct partial identity
with an exact statement of what is missing, without claiming O3 closed and
without starting `c = 3`.

**Result.** (i) Theorem MID-ID is proved from the audited Lemma E-ID-BAND:
the explicit middle-range identity, with the `Delta`-cross terms as the only
non-`W` content. (ii) Corollary BLOCK-SUM sums it over the middle block.
(iii) At `rho = 0` it collapses to `M_j = -Phi(k-q+j)`, and the zero-window
mechanism would give `S0 <= k-q+g_2-2` there (vacuously: no primitive union
word exists at `rho = 0`). (iv) Exact data at `q = 12`: on the union span
`sum_j M_j = cut_k/2` for all `100` span words of each of the four pairs, and
the first-nonzero lag maximum is `g_2-2`. (v) If the span identity (MID-HALF)
or the block zero-set statement (MID-LOCUS) is proved, then `S0 <= k-1` for
every `q ∤ k`, `k >= 2q+1`. Neither is proved; the plain block sum is not
always nonzero, and `Delta` is not periodic on the span.

**Epistemic class.** Analytical proofs: Theorem MID-ID, Corollary
BLOCK-SUM, Proposition RHO0-MID, Lemma ZERO-WINDOW, Proposition RHO0-LAG,
Lemma RHO0-UNION, Lemma SPAN-STRUCT, Propositions MID-HALF-S0 and
MID-LOCUS-S0 (implications), all on the audited imports Lemma E-ID-BAND,
FRONT-ZERO and CUT-A-KERNEL at their audited scope. Exact finite
computations, complete only for the stated ranges: Blocks A-E (the identity
`q <= 7`, the span data at `q = 12`, the zero set at `q <= 5`).
Conjectures: MID-HALF, MID-LOCUS. Open: `S0 <= k-q+g_2-2`, `S0 <= k-1`,
the middle window, `E-FORCE`, `ROT-CLS-(1)`, `c = 3`. No Lean, no general
lower bound, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `d = q`; binary
alphabet; `G = rho (mod q)`; `G >= 2k+q` (limit regime for every `s <= k-1`);
exact arithmetic; `p` ranges over every binary `q`-periodic word; primitivity and
non-orbit only where stated; the union span over `Q`.

**Evidence.** Secs. 2-6 and [verify_506_x10_o3_midid.py](verify_506_x10_o3_midid.py)
(`126000` MID-ID checks, `19440` block-sum instances, `19440` `rho = 0`
checks, the `q = 12` census `((2,30,100,24),(2,32,100,24),(10,28,100,24),
(10,30,100,24))` with `400` span identities and lag pin `(2,4,4,2)`, the zero
set `(30,66)` at `q <= 5`; `8/8` semantic mutations; `12.1` MB, `3.4` s),
plus the audited statements of the `c = 2` chain listed in Sec. 1.

**Failed approaches.** None retried from the record: `LIMIT-FORCE(1)` is
false (R-O3RZ-1); unrestricted periodicity is refuted (only the restricted
PERIOD is used); rotation closure is refuted at `q = 6`; the `q-1` route is
refuted (R-O3KU); `LIMIT-Z` is not assumed. New here: the `F_2` union test is
rejected (Sec. 6.2.2); the plain block sum cannot be the general mechanism
(Sec. 6.2.1); the `W`-only route is blocked by the merged witness
(Sec. 6.2.3); the `rho = 0` mechanism does not extend because `Delta` is not
`g_2`-periodic on the span (Sec. 6.2.4).

**Recommended next packet.** (i) An independent audit of this note and
verifier, in particular the three-way range bookkeeping of Theorem MID-ID
(the lengths `k` and `k-r` of the `f h` ranges) and the pins of Block D.
(ii) A proof of MID-HALF on the span: equivalently, a proof that
`sum_{u<q} Delta_u (Pf_{u+1} - H_u) + sum_{u<q} h_{rho-k+u} Pd_u
= cut_k/2` for `p in V_{g_1}+V_{g_2}`, using `h` `g_1`-periodic and `f`
`g_2`-periodic (Lemma SPAN-STRUCT); a sharpening that shows the `g_2-1`
zero run forces `Phi = 0` would give the observed `g_2-2` pattern. (iii) Only
then revisit the middle window.

**Branch and commit.** `research/506-s50-o3midid-20261223`, based on
`origin/optimal-noisy`; this note, its verifier and the gap-map NOTE are
committed there (signed commit, `Co-authored-by` per AGENTS.md; see the
branch tip for the hash).

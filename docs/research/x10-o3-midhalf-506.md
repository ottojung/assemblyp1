# O3 `c = 2` at `d = q`: MID-HALF proved on the union span (`sum_j M_j = cut_k/2`), hence `S0 <= k-1`, and the sharpening that stays open (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note with new analytical theorems; UNAUDITED.** No Lean
formalization, no milestone completion, no leaf upgraded. Issue #506,
milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3midhalf-20261223`, based on `origin/optimal-noisy`. The
exact verifier is
[verify_506_x10_o3_midhalf.py](verify_506_x10_o3_midhalf.py) (standard
library only, exact integers and `Fraction`s, no randomness, no floating
point in any decision; default `OK` `1334` checks in about `2.5` s, `6/6`
semantic mutations detected, `13.6` MB peak).

This packet was asked, after the merged O3 middle-range identity packet and
its audit (R-O3MI-1..4), to prove MID-HALF on the span -- the identity
`sum_{j<q} M_j = cut_k/2` for `p in V_{g_1}+V_{g_2}` -- using `h`
`g_1`-periodic and `f` `g_2`-periodic (Lemma SPAN-STRUCT), and if possible to
sharpen it to the observed `g_2-2` pattern. It continues the audited chain
[x10-o3-frontperiod-506.md](x10-o3-frontperiod-506.md) (R-O3FP-1..2),
[x10-o3-kuniform-506.md](x10-o3-kuniform-506.md) (R-O3KU-1..3),
[x10-o3-middle-506.md](x10-o3-middle-506.md) (R-O3MD-1..3),
[x10-o3-period-506.md](x10-o3-period-506.md) (R-O3PR-1..4, R-O3PD-1..2),
[x10-o3-midid-506.md](x10-o3-midid-506.md) (R-O3MI-1..4) and their merged
audits. **All repairs stay in force**; only repaired/audited forms are used.
The refuted routes (`LIMIT-FORCE(1)`, unrestricted periodicity, rotation
closure, the `q-1` route, the `F_2` union test, the `W`-only route) are
recorded and not retried.

What is obtained:

- (1) **Lemma MID-INV (PROVED HERE, Sec. 2):** the middle block sum
  `Q(p) := sum_{j<q} M_j(p)` is a translation-invariant quadratic form in
  `p`.
- (2) **Lemma HALF-G1 (PROVED HERE, Sec. 3):** for every `p in V_{g_1}`,
  `Q(p) = 0 = cut_k(p)/2`.
- (3) **Lemma HALF-G2 (PROVED HERE, Sec. 4):** for every `p in V_{g_2}`,
  `Q(p) = cut_k(p)/2`.
- (4) **Theorem MID-HALF (PROVED HERE, Sec. 5):** for every `q >= 2`,
  `rho in [0,q)`, `k >= q+1` and every `p in U = V_{g_1}+V_{g_2}` (over `R`,
  hence every binary span word),

  ```
  sum_{j<q} M_j = cut_k/2 = W_0 - W_k.
  ```

  This settles the merged **Conjecture MID-HALF** (in the repaired range
  `k >= 2q+1` of R-O3MI-1, and in fact for every `k >= q+1`) as a theorem.
- (5) **Corollary MID-HALF-S0 (now unconditional, Sec. 6.1):**
  `S0(q,rho,k) <= k-1` for every `q ∤ k` and `k >= 2q+1`; this improves the
  merged Theorem MID-LAG (`S0 <= k`) by one lag.
- (6) **Corollary MID-COVER-HALF (PROVED HERE, Sec. 6.2):** in the middle
  window at `d = q`, the instances with `2k <= G-q+1` and `k <= L-q-1` are
  covered; in the pinned sample of the front-period note (`q <= 24`,
  `G = rho+6q`, `L = G`) this is `2432` of `8803` window instances against
  `2300` for MID-COVER-LAG and `1078` for MID-COVER-S0.
- (7) **The sharpening `S0 <= k-q+g_2-2` stays OPEN (Sec. 6.3).** The exact
  `q = 12` data reproduce the `g_2-2` lag maximum, and the natural routes are
  **refuted exactly**: block equality of the aligned `g_2`-blocks, twisted
  sums `sum_j zeta^j M_j` at `zeta^{g_2} = 1`, `g_2`-periodicity of `M_j`,
  and invariance of the partial sums on `U`. What is missing is exactly a
  proof that a `g_2-1` zero run in the middle forces `Phi = 0`.

**O3 stays OPEN; E16 stays OPEN; no leaf upgraded; milestone 2 not complete;
`c = 2` not closed here; `c = 3` NOT STARTED.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma MID-INV: the block sum is a translation-invariant quadratic form | **PROVED HERE** (Sec. 2) |
| 2 | Lemma HALF-G1: `Q = 0` on `V_{g_1}` | **PROVED HERE** (Sec. 3) |
| 3 | Lemma HALF-G2: `Q = cut_k/2` on `V_{g_2}` | **PROVED HERE** (Sec. 4) |
| 4 | Theorem MID-HALF: `sum_j M_j = cut_k/2` on the span `U` | **PROVED HERE** (Sec. 5) |
| 5 | Corollary MID-HALF-S0: `S0 <= k-1` for `q ∤ k`, `k >= 2q+1` | **PROVED HERE** (Sec. 6.1, unconditional) |
| 6 | Corollary MID-COVER-HALF: window cover for `2k <= G-q+1` | **PROVED HERE** (Sec. 6.2) |
| 7 | The cover counts `8803/2300/2432/1078` | **COMPUTED exact** (Block H) |
| 8 | `S0 <= k-q+g_2-2` (the observed `g_2-2` pattern) | **OPEN** (Sec. 6.3) |
| 9 | The lag maximum `g_2-2` at `q = 12` | **COMPUTED exact** (Block G) |
| 10 | Block equality / twisted sums / `M_j` `g_2`-periodicity as routes | **REFUTED exactly** (Sec. 6.3, Block G) |
| 11 | `E-FORCE` for `rho != 0` in general / `ROT-CLS-(1)` for `h >= 2d` | **OPEN** (unchanged) |
| 12 | `c = 3` | **NOT STARTED** |
| 13 | O3 / E16 / leaves | **UNCHANGED, O3 OPEN, E16 OPEN**; no leaf upgraded, milestone 2 not complete |

Labels used: **PROVED** (a complete argument in this note or an imported
audited theorem at its audited scope), **COMPUTED exact** (an exact finite
computation, complete only for the stated range), **REFUTED**, **OPEN**,
**CONJECTURE**, **NOT STARTED**. There is no floating-point computation.

## 1. Setting, notation and imports

As in [x10-o3-midid-506.md](x10-o3-midid-506.md) Sec. 1 (repaired R-O3MI-1..4).
At the limit instance `d = q`, `m = G+q`, `G = rho (mod q)`,
`p = u^infty` binary `q`-periodic, `w = p^infty[:G+q]`, `P = w[:G]`,
`v = w[G:G+q]`, `z = rot_k(P)`, `S = w + v + z`, `T = w w`,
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

The `q`-periodic sequences (each with zero period sum):

```
f_c     := p_{c+k} - p_c          h_c := p_{c+k-rho} - p_c
Delta_c := p_{c+rho} - p_c        Phi(t) := sum_c f_c f_{c+t}
C(t)    := sum_c Delta_c f_{c+t}
Pf_j    := sum_{v<j} f_{rho-k+v}  H_u := sum_{v<u} h_{rho+v}
Pd_u    := sum_{v<u} Delta_v
```

The union span is `U := V_{g_1} + V_{g_2}`, where `V_g := {p : p is
g-periodic}`; `U` is exactly the set of `p` whose Fourier transform is
supported in `H_1 u H_2`, with `H_g` the `g`-th roots of unity as
frequencies and `H_1 := H_{g_1}`, `H_2 := H_{g_2}`. A word of `U` is a union word. Membership is a **rational**
linear condition, not an `F_2` one (merged R-O3MI, Sec. 6.2).

Imported audited statements, at their audited scope:

- **Corollary BLOCK-SUM** (R-O3MI, [x10-o3-midid-506.md](x10-o3-midid-506.md)
  Sec. 3): for `q >= 2`, `rho in [0,q)`, `k >= q+1`,

  ```
  Q(p) := sum_{j<q} M_j = sum_{u<q} Delta_u (Pf_{u+1} - H_u) + sum_{u<q} h_{rho-k+u} Pd_u ,
  ```

  as an identity of quadratic forms in the `q`-periodic word `p`;
- **FRONT-ZERO** (R-O3KU): for `k >= 2q+1`, one full front period
  `{1,...,q}` of `L_s` vanishes iff `hat p` is supported in `H_1 u H_2`
  (i.e. `p in U`);
- **CUT-A-KERNEL** (R-O3IC, R-O3MD): a primitive `cut_k`-zero has `q | k`;
- **Lemma SPAN-STRUCT** (R-O3MI): for `p in U`, `h` is `g_1`-periodic and
  `f` is `g_2`-periodic;
- **Theorem MID-LAG** (R-O3FP): `S0 <= k` for `q ∤ k`, `k >= 2q+1`;
- **LIMIT-REDUCTION** (R-O3L, `d`-free) with side conditions
  `S0 <= G-q-k` and `S0 <= L-q-1`; **EFORCE-ROTCLS** (R-O3R).

Two elementary facts are used throughout: `sum_c f_c = sum_c h_c =
sum_c Delta_c = 0`, and `cut_k = sum_c f_c^2`.

## 2. Lemma MID-INV

**Lemma MID-INV.** For fixed `q, rho, k` the block sum
`Q(p) = sum_{j<q} M_j(p)` is a translation-invariant quadratic form in `p`:
`Q(p)` is unchanged when `p` is rotated.

*Proof.* `Q` is a quadratic polynomial in the entries of `p` (every `n_11`
is a sum of products of two entries, and the construction is linear in `p`).
In the BLOCK-SUM display every summand is of the form `(X_u)(Y_u)` where
`X` and `Y` are sequences obtained from `p` by fixed shifts and partial
sums: under `p_c -> p_{c+1}` each sequence is shifted by one, and
`sum_u X_{u+1} Y_{u+1} = sum_u X_u Y_u` by reindexing. Hence `Q` is
invariant. []

Consequently `Q(p) = sum_{u,v} M_{uv} p_u p_v` with `M_{uv} = A_{v-u}` for a
symmetric impulse response `A_r = A_{-r}` (`A_r = M_{0r}`). For such a form
and a `q`-th root of unity `X` put

```
Ahat(X) := sum_r A_r X^r.
```

**Lemma SYMBOL-DECOMP.** For every `p` with Fourier coefficients
`c_t` (`c_t = sum_c p_c X_t^c`, `p_c = (1/q) sum_t c_t X_t^{-c}`,
`X_t = omega^t`),

```
F(p) = (1/q) sum_t c_t c_{-t} Ahat(X_t).
```

If moreover `F` is real-valued on real `p` and `Ahat(1) = 0`, then for
real `p`

```
F(p) = (2/q) sum_{pairs {t,-t}, t != 0} |c_t|^2 Re Ahat(X_t).
```

*Proof.* Expand `p_u p_v` and sum: `sum_u X_t^{u} X_{t'}^{u} = q` if
`t+t' = 0 (mod q)` and `0` otherwise; the coefficient of `p_u p_v` is
`A_{v-u}`, giving `(1/q) sum_{t} c_t c_{-t} Ahat(X_t)` (a change of
variable `r = v-u`). The second display uses `c_{-t} = conj(c_t)` for real
`p`, `|c_t| = |c_{-t}|` and `Ahat(X_{-t}) = conj(Ahat(X_t))` (the `A_r` are
real), and drops the `t = 0` term `c_0^2 Ahat(1)`, which vanishes by
hypothesis. []

**Lemma SYMBOL-SPAN.** Let `T` be a set of residues closed under negation.
Then `F` vanishes on every `p` whose Fourier support lies in `T` if and
only if `Re Ahat(X_t) = 0` for every `t in T`.

*Proof.* If `Re Ahat = 0` on `T`, the pair sum in Lemma SYMBOL-DECOMP
vanishes term by term. Conversely, take `p` real with support in `T`; if
`0 in T` the constant word gives `Ahat(1) = 0`, and by the pair display
`0 = sum_{pairs t != 0}|c_t|^2 Re Ahat(X_t)` for every choice of the real
numbers `|c_t|^2 >= 0`, so each term vanishes. []

## 3. Lemma HALF-G1

**Lemma HALF-G1.** For every `p in V_{g_1}`, `Q(p) = 0` and
`cut_k(p) = 0`.

*Proof.* Let `p` be `g_1`-periodic. Then `f = (x^k-1)p = 0` because
`g_1 | k`, so `Pf = 0`; and `h`, `Delta`, `Pd` are `g_1`-periodic.

Summation by parts in the second BLOCK-SUM term (using
`sum_u Delta_u = 0`):

```
-sum_u Delta_u H_u = -sum_v h_{rho+v} sum_{u>v} Delta_u
                   = +sum_v h_{rho+v} Pd_{v+1}.
```

In the third term substitute `w = u-k` and use `Pd_{w+k} = Pd_w`
(`g_1 | k`, `Pd` is `g_1`-periodic):

```
sum_u h_{rho-k+u} Pd_u = sum_w h_{rho+w} Pd_{w+k} = sum_w h_{rho+w} Pd_w.
```

Hence, with `Pd_{w+1} = Pd_w + Delta_w`,

```
Q = sum_w h_{rho+w} (2 Pd_w + Delta_w).
```

Now `h_{rho+w} = p_{w+k} - p_{w+rho} = p_w - p_{w+rho} = -Delta_w` (again
`g_1 | k`), so

```
Q = -2 sum_w Delta_w Pd_w - sum_w Delta_w^2.
```

Finally `sum_w Delta_w Pd_w = sum_{v<w} Delta_v Delta_w
= (1/2)((sum_c Delta_c)^2 - sum_c Delta_c^2) = -(1/2) sum_w Delta_w^2`,
so `Q = sum_w Delta_w^2 - sum_w Delta_w^2 = 0`. And
`cut_k = sum_c f_c^2 = 0`. []

## 4. Lemma HALF-G2

**Lemma HALF-G2.** For every `p in V_{g_2}`, `Q(p) = cut_k(p)/2`.

*Proof.* Let `p` be `g_2`-periodic. Then `h = (x^{k-rho}-1)p = 0` because
`g_2 | k-rho`, so `H = 0` and the third BLOCK-SUM term vanishes. Summation
by parts in the first term (with `Pf_{u+1} = sum_{v<=u} f_{rho-k+v}` and
`sum_{u>=v} Delta_u = -Pd_v`):

```
Q = sum_v f_{rho-k+v} sum_{u>=v} Delta_u = -sum_v f_{rho-k+v} Pd_v.
```

Substituting `w = rho-k+v`, and using that `Delta` and `f` are
`g_2`-periodic and `k-rho = 0 (mod g_2)`, so `Pd_{w+k-rho} = Pd_w`:

```
Q = -sum_w f_w Pd_{w+k-rho} = -sum_w f_w Pd_w.
```

Since `p` is `g_2`-periodic and `k = rho (mod g_2)`,
`f_w = p_{w+k} - p_w = p_{w+rho} - p_w = Delta_w`. Therefore

```
Q = -sum_w Delta_w Pd_w = (1/2) sum_w Delta_w^2 = (1/2) sum_w f_w^2 = cut_k/2,
```

using the same half-square identity as in Lemma HALF-G1 and
`cut_k = sum_c f_c^2`. []

## 5. Theorem MID-HALF

### 5.1 Statement and proof

**Theorem MID-HALF.** Let `q >= 2`, `rho in [0,q)`, `k >= q+1`. Then for
every `p in U = V_{g_1}+V_{g_2}` (over `R`, in particular every binary span
word)

```
sum_{j<q} M_j = cut_k/2 = W_0 - W_k.
```

*Proof.* Let `F := Q - cut_k/2`. By Lemma MID-INV and the definition of
`cut`, both `Q` and `cut_k/2` are translation-invariant quadratic forms, so
`F` is one. By Lemma HALF-G1, `F = 0` on `V_{g_1}`; by Lemma HALF-G2,
`F = 0` on `V_{g_2}`. The constant word lies in both loci, so
`F(1,...,1) = 0`, i.e. `Ahat(1) = 0`. Apply Lemma SYMBOL-SPAN: `F = 0` on `V_{g}`
(`g in {g_1,g_2}`) gives `Re Ahat(X_t) = 0` for every `t` with
`X_t in H_{g}`, i.e. for every `t` in the support set of `V_g`. Hence
`Re Ahat(X_t) = 0` for every `t in H_{g_1} u H_{g_2}`, and applying Lemma
SYMBOL-SPAN once more, `F = 0` on `U`. []

Note: `cut_k/2 = (1/2) sum_c (p_c - p_{c+k})^2 = sum_c p_c^2 - sum_c p_c p_{c+k}
= W_0 - W_k`.

The theorem is the span hypothesis used exactly: the merged exact data show
the sum is not `cut_k/2` for a general word (merged `(6,1,15)`, `000111`:
`-1` against `3`), and the plain block sum is identically zero at `rho = 0`.

### 5.2 Range and relation to the merged statement

The merged Conjecture MID-HALF (R-O3MI-1) is quantified over `k >= 2q+1`;
Theorem MID-HALF covers every `k >= q+1`, the range in which the middle
block `M_j = L_{k-q+j}` is defined (`s = k-q+j >= 1`) and in which
Corollary BLOCK-SUM is proved. No `G` condition remains: the identity is
`G`-free by M-IND/L-IND. The exact verifier checks it definitionally at
`q = 12` on the four pinned pairs (`400` span words) and at every span word
for `q <= 8` (`7852` words), and on `72` rational (non-`0/1`) span vectors
(Block E).

### 5.3 What the proof does not use

It uses no `LIMIT-Z`, no `E-FORCE`, no `ROT-CLS-(1)`, no `ID-CUT`, no
periodicity theorem, no `S0` bound, and no refuted route. The only imported
inputs are Corollary BLOCK-SUM (R-O3MI), and, for the notation, the audited
definitions of `L_s` and `S0` (M-IND, L-IND).

## 6. Consequences and the sharpening

### 6.1 Corollary MID-HALF-S0 (now unconditional)

**Corollary MID-HALF-S0.** For every `q >= 2`, `rho in [0,q)` and every
`k >= 2q+1` with `q ∤ k`: `S0(q,rho,k) <= k-1`.

*Proof.* Let `p` be primitive. If `p` is not a union word, `k >= 2q+1`
and FRONT-ZERO give `L_s(p) != 0` for some `1 <= s <= q <= k-q-1`. If
`p in U`, then `cut_k != 0` by CUT-A-KERNEL (`cut_k = 0` would force
`minperiod(p) | g_1 < q`), and Theorem MID-HALF gives some `M_j != 0` with
`j <= q-1`, i.e. `L_s(p) != 0` for some `s <= k-1`. []

This is the merged Proposition MID-HALF-S0 with its hypothesis now proved;
it improves Theorem MID-LAG (`S0 <= k`) by one lag. The primitive union
words at the four `q = 12` pairs (`96` words) all have a nonzero middle
entry (Block G).

### 6.2 Corollary MID-COVER-HALF

**Corollary MID-COVER-HALF.** Let `q >= 2`, `d = q`, `G = rho (mod q)`
with `G >= 5q+1`, `L` admissible (`5(G+q) < 6L`, `L <= G`) and `k`
non-orbit with `k >= 2q+1`. If `2k <= G-q+1` and `k <= L-q-1`, then
`E-FORCE` holds at `(q,d,G,L,k)` and `ROT-CLS-(1)` holds for every
`h = m-L`.

*Proof.* By Corollary MID-HALF-S0, `LIMIT-FORCE(q,rho,k,k-1)` holds by the
definition of `S0`, and `k-1 <= G-q-k` is `2k <= G-q+1`. The two side
conditions of LIMIT-REDUCTION are `k-1 <= G-q-k` and `k-1 <= L-q-1`, both
under the stated hypotheses; LIMIT-REDUCTION gives `E-FORCE`, and
EFORCE-ROTCLS gives `ROT-CLS-(1)`. []

In the pinned sample of the front-period note (`q in [2,24]`, every `rho`,
`G = rho+6q`, `L = G`, `k` in the window `(G-2q+1)/2 < k < (G+2q-1)/2`
with `k >= 2q+1`, `q ∤ k`, `k <= L-q-1`) there are `8803` window
instances; `2k <= G-q+1` covers `2432` of them (`2300` were covered by
`2k <= G-q`, `1078` by `s0 <= G-q-k`; Block H, COMPUTED exact).

### 6.3 The sharpening `S0 <= k-q+g_2-2` stays OPEN

The observed pattern is `max first nonzero M_j = g_2-2` (COMPUTED exact at
the four `q = 12` pairs: `(2,4,4,2)` for `g_2 = (4,6,6,4)`; Block G). If it
held as a theorem, `S0 <= k-q+g_2-2` would follow by the same argument as
Corollary MID-HALF-S0, and a `g_2-1` zero run in the middle would have to
force `Phi = 0`: at `rho = 0` this is the merged mechanism (`Phi` is
`g_2`-periodic with zero period sum, so a `g_2-1` zero run forces
`Phi = 0`, contradicting `Phi(0) = cut_k != 0`), but there no primitive
union word even exists (Lemma RHO0-UNION).

What is missing is exactly: **a proof that `M_0 = ... = M_{g_2-2} = 0` at a
primitive union word forces `Phi = 0`** (or any other non-vanishing
statement for the partial sum `S_{g_2-1} = sum_{j<g_2-1} M_j` on `U`).
Theorem MID-HALF supplies only `sum_{j<q} M_j = cut_k/2 != 0`, which gives
`S0 <= k-1` and nothing about where inside the block the nonzero sits.

The natural routes are refuted exactly, at `q = 12`, `(rho,k) = (2,30)`,
`g_2 = 4`, at the span word `p = 000110010011` (Block G):

| route | exact value | verdict |
|---|---|---|
| aligned `g_2`-block sums equal | `(2, 1, 0)` | **REFUTED** |
| `M_{j+g_2} = M_j` | `M_4 - M_0 = -2` | **REFUTED** |
| twisted sum `sum_j zeta^j M_j`, `zeta^4 = 1`, `zeta != 1` | `-15` (real weight `(1,0,-1,0)`) | **REFUTED** |
| partial sums invariant on `U` (`t = 2`) | `20` of `100` span words | **REFUTED** |

The `rho = 0` mechanism does not extend: `Delta` need not be periodic on the
span (R-O3MI-3), so `M_j = -Phi(k-q+j) + (Delta-terms)` is not
`g_2`-periodic (the second row above is that failure at a concrete word).

## 7. Verification

[verify_506_x10_o3_midhalf.py](verify_506_x10_o3_midhalf.py) (standard
library only, exact integers and `Fraction`s, no randomness, no floating
point in any decision; every block value is compared with `PINS`; a failure
raises `CheckError` and `main` returns nonzero):

- **A** (`2044` naive-engine checks, `3448` block checks). The big-integer
  circular pair counter against the naive loop on every binary word of
  length `2..10`; the audited BLOCK-SUM formula against the definitional
  `sum_{j<q} E_{k-q+j}` at limit instances, `q <= 6`, every `rho`,
  `k in [q+1,2q]`, every word.
- **B** (`438` cases, `438` checks). Lemma MID-INV: the exact symmetric matrix of the block
  sum is circulant, `q <= 10`, every `rho`, `k in [q+1,2q+1]`.
- **C** (`9080`). Lemma HALF-G1: every `0/1` `g_1`-periodic word has
  `Q = 0` and `cut_k = 0`, `q <= 9`, every `rho`, `k in [q+1,2q+1]`.
- **D** (`10126`). Lemma HALF-G2: every `0/1` `g_2`-periodic word has
  `2Q = cut_k`, same parameters.
- **E** (`400` definitional at `q = 12`, `7852` at `q <= 8`, `72` rational).
  Theorem MID-HALF: `sum_j M_j = cut_k/2` computed from the definitional
  defect at every binary span word (four pinned pairs at `q = 12`, all
  parameters at `q <= 8`), and on `72` rational span vectors `a+b` with
  `a` `g_1`-periodic and `b` `g_2`-periodic and entries in `[-2,2]`.
- **F** (`438` cases, `286` nonzero symbols, digest `427773`). The
  symmetrized exact symbol `R(x) = (P(x)+P(x^{-1}))/2` of `F = Q - cut_k/2`
  is divisible by `x^{g_1}-1` and by `x^{g_2}-1` in `Q[x]`, `q <= 10`; the
  pin digest records the quotients.
- **G**. The `q = 12` census `((2,30,100,24),...)` and lag maximum
  `(2,4,4,2)`, and the refuted routes of Sec. 6.3 with pinned witnesses
  (`(2,1,0)`, `-2`, `-15`).
- **H** (`8803/2300/2432/1078`). The cover counts of Sec. 6.2 by exact
  integer arithmetic.
- **M** (`--mutate`, `6/6`). Semantic mutations, each of which must be
  detected: the BLOCK-SUM formula without the `h Pd` term; `cut_k` for
  `cut_k/2`; the two lemmas swapped between the loci; the `F_2` union test
  (which accepts the non-member `0000011111` at `(q,g_1,g_2) = (10,2,5)`);
  the lag pin `g_2-1` for the computed `g_2-2`; the tail period `g_1` for
  `g_2`.

Default `OK` `1334` checks in about `2.5` s, `6/6` mutations, `13.6` MB peak,
far below `1.5` GB and `20` min. `python3 docs/research/verify_506_m2_gap_map.py`
prints `OK` and `python3 scripts/check-research-docs.py` passes.

## 8. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on
the near-full band `R1`, `E16`), gap-map entry E16: prove MID-HALF on the
span, `sum_j M_j = cut_k/2` for `p in V_{g_1}+V_{g_2}`, using `h`
`g_1`-periodic and `f` `g_2`-periodic; and if possible the sharpening that
the `g_2-1` zero run forces `Phi = 0` (the observed `g_2-2` pattern), or the
sharpest correct partial result with exactly what is missing. No O3
closure, no `c = 3`, no refuted route retried.

**Result.** MID-HALF is **proved** (Theorem MID-HALF) for every `q >= 2`,
`rho in [0,q)`, `k >= q+1` and every `p in U` over `R`: the proof is Lemma
MID-INV (invariance), Lemma HALF-G1 (`Q = 0` on `V_{g_1}`) and Lemma HALF-G2
(`Q = cut_k/2` on `V_{g_2}`) followed by the Fourier symbol argument on the
span. Consequently `S0 <= k-1` for `q ∤ k`, `k >= 2q+1` (Corollary
MID-HALF-S0), and the middle window is covered for `2k <= G-q+1` (Corollary
MID-COVER-HALF; `2432` of `8803` in the pinned sample). The sharpening
`S0 <= k-q+g_2-2` is **not** proved: the block-equality, twisted-sum,
`g_2`-periodicity and partial-sum routes are refuted exactly, and what is
missing is a proof that a `g_2-1` zero run forces `Phi = 0`.

**Epistemic class.** Analytical proofs: Lemmas MID-INV, SYMBOL-DECOMP,
SYMBOL-SPAN, HALF-G1, HALF-G2 and Theorem MID-HALF, Corollaries
MID-HALF-S0 and MID-COVER-HALF, on the audited import Corollary BLOCK-SUM
(and FRONT-ZERO, CUT-A-KERNEL, LIMIT-REDUCTION, EFORCE-ROTCLS for the
corollaries). Exact finite computations, complete only for the stated
ranges: verifier Blocks A-H. Open: `S0 <= k-q+g_2-2`, `E-FORCE`, the middle
window, `c = 3`. No Lean, no general lower bound, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `d = q`; binary
alphabet for the probabilistic instance (`p` ranges over `R^q` in the
form lemmas); `G = rho (mod q)`; `G >= 2k+q` for BLOCK-SUM; exact
arithmetic; primitivity and non-orbit only where stated; the union span
over `R`.

**Evidence.** Secs. 2-6 and
[verify_506_x10_o3_midhalf.py](verify_506_x10_o3_midhalf.py): `1334` counted
checks (`2044`/`3448` engine, `438` invariance, `9080`/`10126` loci,
`400+7852+72` span, `438` symbol cases with `286` nonzero and digest
`427773`, the `q = 12` census and lag pins, the refuted-route witnesses, and
the cover counts `8803/2300/2432/1078`); `6/6` mutations; `13.6` MB,
`2.5` s. Plus the audited statements of the `c = 2` chain listed in Sec. 1.

**Failed approaches.** None retried from the record (`LIMIT-FORCE(1)`,
unrestricted periodicity, rotation closure, the `q-1` route, the `F_2`
union test, the `W`-only route are recorded and unused). New here, refuted
exactly for the sharpening: aligned `g_2`-block sums equal, `M_j`
`g_2`-periodic, twisted sums at `g_2`-th roots, partial-sum invariance on
`U` (Sec. 6.3, Block G).

**Recommended next packet.** (i) An independent audit of this note and
verifier, in particular the two summation-by-parts steps of Lemmas HALF-G1
and HALF-G2 and the symbol argument of Theorem MID-HALF. (ii) The
sharpening: a proof that a `g_2-1` zero run in the middle forces `Phi = 0`
at a primitive union word, or a non-vanishing statement for
`S_{g_2-1}` on `U` -- the exact data and the refuted routes of Sec. 6.3
delimit what can work. (iii) Only then revisit the middle window.

**Branch and commit.** `research/506-s50-o3midhalf-20261223`, based on
`origin/optimal-noisy`; this note, its verifier and the gap-map NOTE are
committed there (signed commit, `Co-authored-by` per AGENTS.md; see the
branch tip for the hash).

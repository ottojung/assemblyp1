# O3 `c = 2`, `q ∤ m`: the slip-corrected residue count is `D = -((s-rho)/q) A_k - C`, the semidefinite reading of the corrected Laplacian conjecture is refuted exactly, and the binary kernel claims are narrowed (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; independently audited
2026-12-17** ([x10-o3-rotcls4-506-review.md](x10-o3-rotcls4-506-review.md),
PASS with repairs R-O3R4-1 to R-O3R4-7 below). No Lean formalization, no
milestone completion, no leaf upgraded. Issue #506, milestone 2, exactly
`eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3rotcls4-20261217`, based on `origin/optimal-noisy`.

**Audit repair note (2026-12-17, R-O3R4-1 to R-O3R4-7).** Independently
audited in [x10-o3-rotcls4-506-review.md](x10-o3-rotcls4-506-review.md) with
[verify_506_x10_o3_rotcls4_audit.py](verify_506_x10_o3_rotcls4_audit.py)
(written from scratch, no code shared with the packet verifier).
R-O3R4-1: the summary "for `k < d` it is also independent of `D0`" (verdict
row 2, ledger) is narrowed to `k < q`: `d = q D0` depends on `D0`, and the
independence already fails at `k >= q` (`q = 3`, `rho = 1`, `k = 5`: `C`
differs at `D0 = 1` and `D0 = 2`). R-O3R4-2: "By the `T`-independence of the
first statement, the second propagates to every `T >= 5D0`" is narrowed: the
`T`-independence is scanned only for `T in {5D0, 5D0+1, 5D0+2, 5D0+3}`, and
the `D0` comparison is checked directly at `T = 5D0+5`. R-O3R4-3: "for every
`q <= 6`" is narrowed to the scanned `3 <= q <= 6`; `q = 2` is checked in
the audit verifier (it holds). R-O3R4-4: the reduction's consequences "for
every `T >= 5D0`" and for every `k` are narrowed to the scanned identity
range (`T in {5D0, 5D0+1}`, `k in [1,3q)`); the telescoping is rechecked in
the audit at further samples. R-O3R4-5: "`p = 100100` (mask `100100`)" is
clarified: the checked word is mask `36`, i.e. `p_2 = p_5 = 1` (the word
`001001` in position order); the literal word `100100` (mask `9`) has
`D = -17`, also at period `3`. R-O3R4-6: a dated repair note for the
corrected split `D = -T A_k - C` and for the "negative semidefinite"
summary is added to [x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md).
R-O3R4-7: the timings are narrowed to the measured ones (about `33` s
default, `82` s with `--extended`). No theorem, proof step or finite count
changes otherwise.

This packet continues the `c = 2` chain after the audited packets
[x10-o3-rotcls-506.md](x10-o3-rotcls-506.md) (R-A1..R-A4),
[x10-o3-lagfib-506.md](x10-o3-lagfib-506.md) (R-LF1..R-LF2),
[x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md) (R-RC1-1..R-RC1-6),
[x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md) (R-O3RC2-1..R-O3RC2-5) and
[x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md) (R-O3RC3-1..R-O3RC3-6). It
uses **only the repaired statements**: `E-SYSTEM` is unconditional
(R-O3RC2-1); `E-ID` is computed only; the `Q-BLOCK` no-kernel claim holds
only at `a0 = 1` (R-O3RC2-2); connectivity of the weight graph holds only
for non-orbit `k` (R-O3RC3-1); the threshold values are first occurrences,
not monotone (R-O3RC3-2); the zone proof's last step holds only in sum
(R-O3RC3-3); there is no `1/2` in the edge-sum identity (R-O3RC3-5); the
kernel lag is `G - d` (R-O3RC3-6). Negative semidefiniteness of `D_{G-d}`
was finite evidence only, and this note shows that the semidefinite reading
itself is false.

The packet asked, in order: (1) prove the corrected Laplacian conjecture
for the lag `s = G - d` (`D_{G-d}` negative semidefinite with kernel the
constants plus the vectors of minimal period `< q`), starting from
`D = -T A_k - C` and the slip-corrected residue counting, which would settle
`ROT-CLS-(1)` for `h < 2d`; (2) if so extend to `h >= 2d`; (3) alternatively
prove `E-ID` for binary anagrams and that the E-system forces the `q`-orbit;
(4) only after a full proof of `ROT-CLS-(1)` for `q ∤ m`, start `c = 3`.

What is obtained:

- the exact leading term of the defect at this lag is
  `-((s-rho)/q) A_k`, not `-T A_k`, and the correction `C` is **independent
  of `T`** (`d = q D0`), computed exactly over the stated ranges (for `k < q`
  it is also independent of `D0`);
- the `G`-difference identity `D(G+q) - D(G) = -cut_A` reduces the binary
  statement to the base family `G = 5d + rho` (`T = 5 D0`), computed exactly;
- the **quadratic-form** reading of the corrected Laplacian conjecture is
  **REFUTED** exactly: at `m = 25`, `L = 21`, `d = 4`, `u = 1000`, `k = 2`
  the form `D` has a positive eigenvalue (rational certificate
  `v = (119,-9,126,0)`, `v^T M v = 1008 > 0`), although its maximum on the
  binary cube is `0`, attained exactly at the words of period `< 4`;
- the two natural exact kernel descriptions are **false**: the kernel on
  the binary cube is neither the words of period `< q` (`q = 6`, `m = 37`,
  `k = 2`: `p = 100100` has period `3 < 6` and `D = -16`), nor the words
  invariant under the shift `k` (`q = 4`, `m = 25`, `k = 19`: `p = 0101`
  is a zero although `gcd(4,19) = 1`);
- the case `rho = G mod q = 0` is **PROVED** completely: then
  `D = -(T-D0) sum_c (p_c - p_{c+k})^2`, with kernel exactly the binary
  words invariant under the shift `k` (period dividing `gcd(q,k)`);
- an exact all-`p` scan beyond the audited `m <= 64` range (`q = 11, 12,
  13` at `T = 5`) finds no positive value and no zero at `minperiod(p) = q`.

`ROT-CLS-(1)` for `q ∤ m` stays **OPEN**, goals (2)-(4) are not reached.
**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `D_{G-d} = -T A_k - C` (packet's stated leading term) | **CORRECTED**: the exact leading coefficient is `(s-rho)/q = T - D0`, i.e. `D = -((s-rho)/q) A_k - C` (COMPUTED exact, Sec. 2.4) |
| 2 | `C` is independent of `T` (and of `D0` for `k < q`) | **COMPUTED exact** over the ranges of Sec. 2.3 (every `p`; the form depends only on `q`) |
| 3 | `rho = 0` (`q \| G`): exact closed form | **PROVED HERE**: `D = -(T-D0) sum_c (p_c-p_{c+k})^2` (Sec. 2.1) |
| 4 | `D_{G-d}` is negative semidefinite as a quadratic form | **REFUTED** exactly at `m = 25`, `L = 21`, `d = 4`, `k = 2` (Sec. 3): `v = (119,-9,126,0)` has `v^T M v = 1008` |
| 5 | `D_{G-d}(p) <= 0` on the binary cube | **COMPUTED exact**, no counterexample: audited range `m <= 64`, extended here to `q = 11, 12, 13` at `T = 5` (Sec. 5). Not proved |
| 6 | Kernel on the binary cube = words of period `< q` | **FALSE** as an equality (`q = 6`, `m = 37`, `k = 2`, `p = 100100`); only the containment `D(p) = 0 => minperiod(p) < q` is supported (COMPUTED) |
| 7 | Kernel on the binary cube = words invariant under shift `k` | **FALSE** (`q = 4`, `m = 25`, `k = 19`, `p = 0101`); it is a theorem only for `rho = 0` (Sec. 2.1) |
| 8 | `ROT-CLS-(1)` for `q ∤ m` | **OPEN**: no proof, no counterexample; O3 stays OPEN |

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with the reduction
`S = X A`, `T = X X` (Lemma `C2-FORM`, imported audited): `m` with
`5m < 6L`, `d in [1, m)`, `G = m - d`, `r = m mod d`, `u = w[:d] in {0,1}^d`,
`w = u^{floor(m/d)} u[:r]` the length-`m` prefix of the `d`-periodic word
`p = u^infty` (R-RC1-1), `q` the minimal period of `u` (so `q | d`),
`P = w[:G]`, `v = w[G:m]`, `z` a multiset permutation of `P`,
`S = w + v + z`, `T = w + w`, `h := m - L`. In the regime `G >= L` one has
`h >= d` and `m > 6d`.

Write `d = q D0`, `G = q T + rho` with `0 <= rho < q`, and
`s := G - d = q (T - D0) + rho`; the lag is in range (`1 <= s < L`) exactly
for `h < 2d`. `rho = G mod q = m mod q`.

The defect is `b := (v z) - w`, a length-`m` word, and (Lemma `C2-DEFECT`,
imported audited, binary alphabet)

```
D_s := n_11(S,s) - n_11(T,s)
     = sum_j b_j (w_{j-s} + w_{j+s}) + Q_s,   Q_s := sum_{j<m-s} b_j b_{j+s},
```

indices mod `m`. For `z = rot_k(P)` put `e_t := z_t - P_t` for `t in [0,G)`
and `Delta_j := p_{r+j} - p_j`; since `r ≡ rho (mod q)`,
`Delta_j = p_{j+rho} - p_j =: f_rho(j)`, `Delta` is `q`-periodic with
`sum_{j<q} Delta_j = 0`, and `b = Delta ++ e`. The exact form of `e` is

```
e_t = f_k(t)                          for t < G-k,
e_t = f_{k-rho}(t) = f_k(t) - Delta_{t+k-rho}   for t >= G-k,
```

where `f_a(t) := p_{t+a} - p_t`. Both `f_a` and `Delta` are `q`-periodic
with zero period sum.

The exact statement under study ([x10-o3-lagfib-506.md](x10-o3-lagfib-506.md)
Sec. 3.4, as repaired):

> **ROT-CLS-(1).** For every `G >= L` instance and every `k in [0,G)` with
> `q ∤ k` and `q ∤ (G-k)`, some lag `1 <= s < L` has `D_s(rot_k(P)) != 0`.

Throughout, `p` is a binary `q`-periodic word and `D(p) := D_s(rot_k(P))` at
`s = G-d`; `D` is a quadratic polynomial in `p` with no constant term.
`cut_A(p) := sum_c (p_c - p_{c+k})^2 = p^T A_k p`, where `A_k` is the graph
Laplacian of the cycles of the subgroup `<k>` of `Z_q` (each coset gets its
cycle; the repaired edge-sum identity R-O3RC3-5).

## 2. The exact slip-corrected residue count

### 2.1 The case `rho = 0` (`q | G`, hence `q | m`): PROVED

**Theorem SLIP-ZERO (PROVED HERE).** If `q | G` then `e_t = f_k(t)` for every
`t in [0,G)` and

```
D(x) = -(T - D0) sum_c (p_c - p_{c+k})^2 = -((G-d)/q) cut_A(p)
```

as a quadratic form on `q`-periodic `p`. Hence `D(p) <= 0` for every binary
`p`, with equality exactly for the binary `p` invariant under the shift `k`,
i.e. of period dividing `gcd(q,k)`.

*Proof.* If `rho = 0` then `f_{k-rho} = f_k`, so `e = f_k` everywhere and
`Delta = 0`. Use the zone identity of the rotcls3 packet (Sec. 4.1 there,
imported audited with R-O3RC3-3): in the regime `m > 6d`, `s = G-d`,

```
D = sum_{j<d} Delta_j e_{G-2d+j}
  + sum_{t<d} e_t (p_t + p_{t+r})
  + sum_{t<d} e_t e_{G-d+t}
  + 2 sum_{t=d}^{G-2d-1} e_t p_{t+d}
  + sum_{t=G-2d}^{G-1} e_t (p_{t-r} + p_t),
```

all `p` and `Delta` indices modulo `d` (equivalently modulo `q`); the five
lines are `R1, R2, R3, R4, R5` below. With
`Delta = 0`, `e = f_k`, `r ≡ 0`, every range is a union of whole `q`-periods
(`q | d`, `q | G`), so each sum is its residue count times a full-period sum:

```
R1 = 0,
R2 = 2(d/q)(S_k - |p|),          R3 = (d/q)(2|p| - 2S_k),
R4 = 2((G-3d)/q)(S_k - |p|),     R5 = 4(d/q)(S_k - |p|),
```

where `S_k := sum_c p_c p_{c+k}` and `|p| = sum_c p_c`. In R2 the bracket is
`p_t + p_{t+r} = 2p_t`; in R3 `f_k(G-d+t) = f_k(t)`; in R4 `p_{t+d} = p_t`;
in R5 `p_{t-r} + p_t = 2p_t`. Summing,

```
D = (2d/q - 2d/q + 2(G-3d)/q + 4d/q)(S_k - |p|)
  = 2(G-d)/q (S_k - |p|) = -(G-d)/q sum_c (p_c - p_{c+k})^2,
```

because `sum_c (p_c - p_{c+k})^2 = 2(|p| - S_k)`. The kernel statement:
`D = 0` iff `p_c = p_{c+k}` for all `c` iff `p` is invariant under `k`; for
binary `p` the invariant space consists of the words of period dividing
`gcd(q,k)`. `[]`

For a non-orbit `k` one has `q ∤ k`, hence `gcd(q,k) < q`, so every zero has
`minperiod(p) < q`. This proves `ROT-CLS-(1)` at this lag for `q | G` and
`q ∤ k`; since `q | G` is equivalent to `q | m` (as `q | d`), this is the
already-known `q | m` case (Theorem `ROT-CLS-ZERO`, imported audited), now
with an independent proof at the lag `G-d`. It does **not** touch `q ∤ m`.

### 2.2 The `G`-difference identity (COMPUTED exact)

**Statement.** For fixed `q, d, k` and every binary `q`-periodic `p`,

```
D_{G+q,d,k}(p) - D_{G,d,k}(p) = - cut_A(p) = - sum_c (p_c - p_{c+k})^2.
```

**Status.** COMPUTED exact (Sec. 7, Block B), for every `p` and every scanned
instance with `q <= 6`, `d = q D0`, `D0 <= 2`, every `rho`, every `k` in
`[1, 3q)`, at `T = 5 D0` (for `rho > 0`; both endpoints in the regime
`m > 6d`) and `T = 5 D0 + 1`. It is consistent with the computed `G`-slope
of the weights being `A_k` (the rotcls3 packet's item 4, audited as
COMPUTED). A proof is not completed here: the summands of the zone identity
are `q`-periodic and every range except R4 shifts by a full period when `G`
grows by `q`, but the slip pattern inside R4's added period is not
transcribed by hand.

### 2.3 The correction is independent of `T` (and of `D0` for `k < q`) (COMPUTED exact)

Write `w_{ij}` for the weights of `D = -sum_{i<j} w_{ij}(p_i-p_j)^2` (they are
rational; the representation is unique because the functions
`(p_i-p_j)^2` are linearly independent on `{0,1}^q` for `q >= 2`, checked
exactly) and define

```
C := w - (T - D0) A_k.
```

**Statement.** `C` is independent of `T` in the scanned range. For `k < q`
(hence `k < d` for every `D0`) it is also independent of `D0`.

**Status.** COMPUTED exact (Sec. 7, Block C): for every `q` in `[3,6]`
(the scanned range), every `rho`, every `D0 in {1,2}`, every `k in [1,3q)`
and `T in {5D0, 5D0+1, 5D0+2, 5D0+3}` (`T = 5D0` only for `rho > 0`), `C` is
the same at fixed `D0` and `k`; and for every `k in [1,q)`, `C` is the same
at `D0 in {1,2,3}` (`T = 5D0+5`). The `T`-independence is scanned for those
four values only; the `D0` comparison is checked directly at `T = 5D0+5`.
The restriction `k < q` is necessary in the second statement: at `k = 2q`
and `D0 = 2` one has `k = d`, while at `D0 = 1` one has `k = 2d`, and the
slip correction is piecewise in the comparisons of `k` with `d`, `2d`,
`G-2d`. A proof is not
completed here; the slip-correction bookkeeping of the rotcls3 packet
(Sec. 4.2 there, COMPUTED only) is the missing step.

### 2.4 The corrected leading coefficient and the reduction to the base family

Since `(s - rho)/q = T - D0`, Secs. 2.2-2.3 give, on the scanned range,

```
D = -((s - rho)/q) A_k - C = -(T - D0) A_k - C.
```

The packet's stated shape `D = -T A_k - C` is therefore **corrected**: the
coefficient of the cycle Laplacian is `(s-rho)/q = T-D0 = (G-d-rho)/q`, the
`-D0 A_k` part being absorbed into the correction. In particular, in the
regime `m > 6d` one has `G > 5d`, hence `T - D0 > 4 D0 - rho/q` and thus
`T - D0 >= 4 D0 >= 4`, so the `A_k` coefficient is at least `4`. This is why
the semidefinite reading can only fail through the correction `C`, which is
exactly what happens (Sec. 3).

**Reduction (COMPUTED exact, from Sec. 2.2).** For fixed `q, d, k, rho` and
every binary `p`, summing the `G`-difference identity from `G_0 = 5d + rho`
(`T_0 = 5 D0`) to `G = qT + rho` gives

```
D_{G}(p) = D_{G_0}(p) - (T - 5 D0) cut_A(p).
```

(For `rho = 0` use `G_0 = 5d + q`, where the theorem of Sec. 2.1 already
applies.) Consequently (in the scanned identity range `T in {5D0, 5D0+1}` and
`k in [1,3q)`; the telescoping is rechecked in the audit at further samples
only):

- if `D_{G_0} <= 0` on the binary cube for every base instance, then
  `D_G <= 0` for every `T >= 5 D0`;
- for `T > 5 D0`, `D_G(p) = 0` forces `cut_A(p) = 0`, i.e. `p` invariant
  under `k` and hence `minperiod(p) | gcd(q,k) < q` for non-orbit `k`; a zero
  at `minperiod(p) = q` can only occur at the base `T = 5 D0`.

So the binary conjecture is equivalent (in the scanned range) to its base
case `G = 5d + rho`, `T = 5 D0`, plus the `G`-difference identity. The base
case is not proved here.

## 3. The semidefinite reading is refuted (COMPUTED exact)

Let `M` be the symmetric matrix of the quadratic form `D` on `p`:
`D(p) = p^T M p = sum_i M_{ii} p_i + 2 sum_{i<j} M_{ij} p_i p_j` on
`{0,1}^q` (so `M_{ij} = w_{ij}` for `i != j` and `M_{ii} = -sum_j w_{ij}`).

**Counterexample.** `m = 25`, `L = 21`, `d = 4`, `u = 1000`, `k = 2`
(`q = 4`, `G = 21`, `T = 5`, `D0 = 1`, `rho = 1`, `s = 17`; `m > 6d`). Then

```
M = [[ -9,   0, 17/2,  1/2],
     [  0,  -7, -1/2, 15/2],
     [17/2, -1/2, -8,  0 ],
     [ 1/2, 15/2, 0,  -8 ]]
```

(the weights `w_{01}=0, w_{02}=17/2, w_{03}=1/2, w_{12}=-1/2, w_{13}=15/2,
w_{23}=0` agree with the rotcls3 packet's item 1), and for the rational vector
`v = (119, -9, 126, 0)`

```
v^T M v = 1008 > 0.
```

So `D` is **not** negative semidefinite as a quadratic form, although
`max_{p in {0,1}^4} D(p) = 0`, attained exactly at the masks
`{0, 5, 10, 15}` (i.e. `0000, 0101, 1010, 1111`, all of period `< 4`). The
conjecture is therefore false in the semidefinite reading and survives only
in the binary reading. This is a repair of the rotcls3 packet's item 5, which
verified the binary statement (its wording already said "binary `q`-periodic
`p`") but whose summary sentence "negative semidefinite" is too strong.

## 4. Kernel claims on the binary cube

Define `Ker_bin := {p in {0,1}^q : D(p) = 0}`.

### 4.1 The two natural exact descriptions are false

**COMPUTED exact** (Sec. 7, Block E):

- `Ker_bin` is **not** the set of words of period `< q`. At `q = 6`,
  `m = 37`, `L = 31`, `d = 6`, `k = 2` (`G = 31`, `T = 5`, `rho = 1`) the
  `Ker_bin` is `{000000, 010101, 101010, 111111}` (periods `1, 2, 2, 1`),
  while mask `36` (bit `t` = letter `t`, i.e. `p_2 = p_5 = 1`, the word
  `001001` in position order; written as a mask, `100100`) has period
  `3 < 6` and `D = -16` (the literal word `100100`, mask `9`, has `D = -17`,
  also period `3`).
- `Ker_bin` is **not** the set of words invariant under the shift `k`. At
  `q = 4`, `m = 25`, `L = 21`, `d = 4`, `k = 19` (`G = 21`, `rho = 1`) the
  `Ker_bin` is `{0000, 0101, 1010, 1111}`, but `gcd(4,19) = 1`, so `0101` is
  not invariant under `k`.
- For `rho = 0` the invariant-set description is a theorem (Sec. 2.1).

### 4.2 What is supported

The only kernel statement supported by the scans is the **containment**

```
D(p) = 0  =>  minperiod(p) < q      (p in {0,1}^q),
```

which is exactly what `ROT-CLS-(1)` needs at `p = u^infty` (`u` has minimal
period `q`). It is COMPUTED exact in the audited range `m <= 64` and in the
extended scan of Sec. 5, and it is PROVED for `rho = 0` (Sec. 2.1). No
equality description of `Ker_bin` is proved. The exact kernel claim I can
state and prove is therefore only:

> **Theorem K0 (PROVED).** For `rho = 0`, `Ker_bin` is exactly the space of
> binary words of period dividing `gcd(q,k)`.

No exact kernel description is claimed for `rho != 0`.

## 5. Finite evidence beyond the audited range

**COMPUTED exact** (Sec. 7, Block F). For `q in {11, 12}` (and `q = 13`
behind `--extended`), `d = q`, `T = 5` (`G = 5q + rho`, or `G = 6q` at
`rho = 0` to keep `m > 6d`), every `rho`, every `k in [1, 2q]` with `k` not
in the `q`-orbit of `G`:

- `D(p) <= 0` for every binary `q`-periodic `p` (every `p` is enumerated; this
  covers every `u` of minimal period `q`, since the form depends only on
  `q`);
- `D(p) = 0` only for `minperiod(p) < q`.

No zero at `minperiod(p) = q` and no positive value was found. This extends
the evidence beyond the audited `m <= 64` range (here `m >= 6q + 1 > 64`
for `q >= 11`). It is finite evidence, not a proof.

## 6. What is not done

- No proof of `ROT-CLS-(1)` for `q ∤ m`: no counterexample either. The
  semidefinite reading is refuted (Sec. 3), the binary reading stays OPEN.
- No hand transcription of the slip correction; Secs. 2.2-2.3 are COMPUTED
  only.
- No exact kernel description for `rho != 0`.
- Goal 2 (`h >= 2d`) not started; goal 3 (`E-ID` for binary anagrams, then
  the E-system forces the `q`-orbit) not started; goal 4 (`c = 3`) not
  started.
- No Lean, no milestone completion, no leaf upgraded.

## 7. Verification

`python3 docs/research/verify_506_x10_o3_rotcls4.py` (standard library only,
exact `Fraction`/integer arithmetic, no randomness, no floating point in any
decision):

- **A** (`972`). Theorem SLIP-ZERO: for `q in [2,7]`, `d = q D0`,
  `D0 in [1,2]`, `T in {5D0+1, 5D0+2}`, `rho = 0`, every `k in [0,G)`, every
  binary `q`-periodic `p` (so every `u`), the weight identity
  `w = (T-D0) A_k`, and `D(p) = 0` iff `p` is invariant under `k`.
- **B** (`890`). The `G`-difference identity of Sec. 2.2, every `p`, every
  scanned `(q, D0, rho, k)`.
- **C** (`548`). The independence of `C` from `T` (all scanned `k`) and from
  `D0` (`k < q`), exact rationals, Sec. 2.3.
- **D** (`1`). The certificate of Sec. 3: the weights at `m = 25`,
  `v^T M v = 1008`, the binary maximum `0` and its zero set.
- **E** (`3`). The kernel facts of Sec. 4: the two counterexamples and the
  `rho = 0` theorem at a pinned instance.
- **F** (`442` default, `730` with `--extended`). The extended all-`p` scan
  of Sec. 5 (`q in {11,12}`; `q = 13` with `--extended`).
- **G** (`3212`). Every-`u` separation regression: for `q in [2,5]`, `d = q`,
  `m in [6d+1, 6d+4]`, every `u in {0,1}^d` (all `2^d`, not one per rotation
  class), every non-orbit `k in [0,G)`: `D(u^infty) <= 0`, and
  `D(u^infty) < 0` when `minperiod(u) = q`.

Default run: `129531` checks, `OK`, about `33` s. `--extended` adds `q = 13`
to Block F (about `82` s total). Peak memory is dominated by the
`q <= 13` cube arrays (`14` MB measured), far below `2 GB`.

## 8. Ledger

**Question.** Packet #506/O3, gap-map leaf O3, exactly `eps = 1/20`, case
`c = 2`, in order: (1) prove the corrected Laplacian conjecture at the lag
`s = G-d` (`D_{G-d}` negative semidefinite, kernel the constants plus the
vectors of minimal period `< q`) from `D = -T A_k - C` and the
slip-corrected residue counting, settling `ROT-CLS-(1)` for `h < 2d` (state
the exact range), or give the exact counterexample; (2) if so extend to
`h >= 2d`; (3) alternatively prove `E-ID` for binary anagrams and that the
E-system forces the `q`-orbit; (4) only after a full proof of
`ROT-CLS-(1)` for `q ∤ m`, start `c = 3`.

**Result.** (1) **Not settled; the semidefinite reading is refuted.** The
exact leading coefficient is `(s-rho)/q = T-D0`, not `T`, and the correction
`C` is independent of `T` (and of `D0` for `k < q`) (COMPUTED). The
`G`-difference identity reduces the binary statement to the base family
`G = 5d+rho` (`T = 5 D0`), COMPUTED. The quadratic form is not negative
semidefinite (`m = 25`, `L = 21`, `d = 4`, `k = 2`: `v = (119,-9,126,0)`,
`v^T M v = 1008 > 0`), while on the binary cube it is `<= 0` with zeros of
period `< q` in every scanned instance. The `rho = 0` case is PROVED
(`D = -(T-D0) cut_A`, kernel exactly the shift-invariant words); this is
the `q | m` case. The two natural exact kernel descriptions fail (Sec. 4.1);
only the containment is supported. The all-`p` scan extends the evidence to
`q = 11, 12, 13` at `T = 5`, beyond `m = 64`. (2), (3), (4) **not started.**
`ROT-CLS-(1)` for `q ∤ m` stays **OPEN**. **O3 stays OPEN; no leaf upgraded;
milestone 2 not complete.**

**Epistemic class.** One analytical proof (Theorem SLIP-ZERO and its kernel
statement for `rho = 0`, using the audited zone identity); exact finite
computations complete for the stated ranges only (the `G`-difference
identity, the independence of `C`, the semidefinite certificate, the kernel
facts, the extended scan, the every-`u` separation); one conjecture with
computed support only (binary nonpositivity with kernel containment). No
general lower bound, no Lean, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`; binary
alphabet in the defect and finite sections; `G >= L` (`h >= d`, `m > 6d`) in
the two-arc sections; exact arithmetic; no primitivity assumed in the
combinatorial statements.

**Evidence.** Secs. 2-5 and
[verify_506_x10_o3_rotcls4.py](verify_506_x10_o3_rotcls4.py); the imported
audited statements of
[x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md),
[x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md),
[x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md) and their reviews.

**Failed approaches.** (i) Negative semidefiniteness of `D_{G-d}` as a
quadratic form: refuted (Sec. 3). (ii) The exact kernel as "all words of
period `< q`": false (Sec. 4.1). (iii) The exact kernel as the shift-`k`
invariant words: false for `rho != 0` (Sec. 4.1), true for `rho = 0`.
(iv) The packet's leading term `-T A_k`: the exact coefficient is
`(s-rho)/q`.

**Recommended next packet.** (i) Prove the `G`-difference identity of
Sec. 2.2 and the `T`/`D0`-independence of `C` by transcribing the slip
correction (then the binary conjecture reduces to the base `T = 5 D0` case).
(ii) Alternatively prove `E-ID` for binary anagrams and then that the
E-system forces the `q`-orbit. (iii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3rotcls4-20261217`, based on
`origin/optimal-noisy`; this note, its verifier and the O3 gap-map update
are committed on that branch (signed commit, `Co-authored-by` per AGENTS.md).

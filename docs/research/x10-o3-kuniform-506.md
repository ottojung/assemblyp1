# O3 `c = 2` at `d = q`: the front period of `L_s` is exactly characterised, and no `k`-uniform non-orbit `S0` bound exists (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note with new analytical proofs and exact finite
computations; UNAUDITED.** No Lean formalization, no milestone completion, no
leaf upgraded. Issue #506, milestone 2, exactly `eps = 1/20`, under the scope
lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Branch `research/506-s50-o3kuniform-20261223`, based on
`origin/optimal-noisy` at `4af8df98`. The exact verifier is
[verify_506_x10_o3_kuniform.py](verify_506_x10_o3_kuniform.py) (standard
library only, exact integers, no randomness, no floating point in any
decision; default `OK` (`88208` counted checks) in about `2.2` s, `--deep`
`OK` (`88208`) in about `2.4` s, `--mutate` `7/7` semantic mutations detected,
`14.3` MB peak).

This packet was asked for the next decisive step after the merged O3
non-orbit audit (R-O3NO-1): a `k`-uniform non-orbit `S0` bound (the exact data
suggested `S0 <= 2q` or `S0 <= 3q-2`), or a non-vanishing argument at
`s = G-q-k`, or a separator at lag `s = G-d`. It continues the audited chain
[x10-o3-nonorbit-506.md](x10-o3-nonorbit-506.md) (R-O3NO-1),
[x10-o3-forceshort2-506.md](x10-o3-forceshort2-506.md) (R-O3FS2-1..2),
[x10-o3-middle-506.md](x10-o3-middle-506.md) (R-O3MD-1..3),
[x10-o3-base11-506.md](x10-o3-base11-506.md) (R-O3B11-1..3) and their merged
audits. **All repairs stay in force**; only repaired/audited forms are used.
The refuted routes (`LIMIT-FORCE(1)`, unrestricted periodicity at `q = 8`,
rotation closure at `q = 6`, the `q-1` route) are recorded and not retried.

What is obtained:

- (1) **Theorem FRONT-POLY (PROVED HERE, Sec. 2):** in the front range
  `1 <= s <= k-q-1` the limit form is exactly

  ```
  L_s = [x^s] (x^k - 1)(1 - x^(rho-k)) W,      W := P P^- mod (x^q - 1),
  ```

  where `P(x) = sum_a p_a x^a` and `P^- = P(x^-1)`. This is the factorised
  closed form behind the audited FRONT-FORM.
- (2) **Corollary FRONT-PERIOD (PROVED HERE, Sec. 3.1):** the front forms are
  `q`-periodic, `L_(s+q) = L_s`, inside the front range.
- (3) **Theorem FRONT-ZERO (PROVED HERE, Sec. 3.2):** for `k >= 2q+1` the
  common zeros of one full front period are exactly the binary `p` whose
  Fourier support lies in `H_1 u H_2`, where `H_1 = locus(g_1)`,
  `H_2 = locus(g_2)`, `g_1 = gcd(q,k)`, `g_2 = gcd(q,k-rho)`.
- (4) **Corollary SINGLE-LOCUS (PROVED HERE, Sec. 3.3):** if `g_1 | g_2` or
  `g_2 | g_1` then `S0(q,rho,k) <= q` at every non-orbit `k >= 2q+1`.
- (5) **Corollary TAIL-G2 (PROVED HERE, Sec. 4):** at every non-orbit
  `k >= 2q+1`, `S0(q,rho,k) <= k + g_2 - 1`. Since `g_2 < q` this strictly
  improves the audited `S0 <= q+k-1` (S0-BOUND-MID) whenever `g_2 < q`.
- (6) **Theorem NO-UNIFORM (PROVED HERE with a COMPUTED exact input, Sec. 5):
  no `k`-uniform non-orbit bound exists.** At `q = 12`, `rho = 2` there are
  `24` primitive words whose Fourier support lies in `H_1 u H_2`
  (`g_1 = 6`, `g_2 = 4`), e.g. `000110010011`; by FRONT-ZERO each vanishes on
  `L_1..L_(k-q-1)` for every `k = 6 (mod 12)`, hence `S0 >= k-q -> infinity`.
  In particular the suggested `S0 <= 2q` and `S0 <= 3q-2` are **false as
  `k`-uniform statements**; the exact values at `k = 30, 42, 54` are
  `S0 = 20, 32, 44 = k-q+2` (the `k = 30` value reproduces the audited pin).
- (7) **What remains (Sec. 6):** the only `S0`-route statement that can still
  cover the middle window is the `k`-dependent `S0(q,rho,k) <= G-q-k`
  (equivalently `LIMIT-FORCE` at `s = G-q-k`). The middle-range forms
  `s in [k-q,k-1]` are **not** functions of `W` (COMPUTED exact witness), so
  this needs a genuinely new identity; no proof is obtained.

**O3 stays OPEN; E16 stays OPEN; no leaf upgraded; milestone 2 not complete;
`c = 3` NOT STARTED.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem FRONT-POLY: `L_s = [x^s] (x^k-1)(1-x^(rho-k))W`, `1 <= s <= k-q-1` | **PROVED HERE** (Sec. 2) |
| 2 | Corollary FRONT-PERIOD: front forms are `q`-periodic | **PROVED HERE** (Sec. 3.1) |
| 3 | Theorem FRONT-ZERO: full front period zeros = Fourier support in `H_1 u H_2` | **PROVED HERE** (Sec. 3.2) |
| 4 | Corollary SINGLE-LOCUS: `g_1 | g_2` or `g_2 | g_1` implies `S0 <= q` | **PROVED HERE** (Sec. 3.3) |
| 5 | Theorem TAIL-POLY: `L_s = [x^s]x^(rho-k)(x^k-1)^2 W` for `s >= k` | **PROVED** (audited LIMIT-FORM, restated) |
| 6 | Corollary TAIL-G2: `S0 <= k + g_2 - 1` for non-orbit `k >= 2q+1` | **PROVED HERE** (Sec. 4) |
| 7 | Conjecture NONORBIT-S0 (`S0 <= q-1`) | **REFUTED** (merged, R-O3NO-1) |
| 8 | A `k`-uniform non-orbit bound `S0 <= B(q)` | **REFUTED HERE** (Sec. 5, Theorem NO-UNIFORM) |
| 9 | The suggestions `S0 <= 2q`, `S0 <= 3q-2` as `k`-uniform statements | **REFUTED HERE** (COMPUTED exact + Sec. 5) |
| 10 | `S0 <= G-q-k` at the middle window (`LIMIT-FORCE` at `s = G-q-k`) | **OPEN** (Sec. 6) |
| 11 | The middle range `[k-q,k-1]` as a function of `W` | **REFUTED** (COMPUTED exact witness, Sec. 6) |
| 12 | The middle window `(G-2q+1)/2 < k < (G+2q-1)/2` at `d = q` | **OPEN** (unchanged) |
| 13 | `E-FORCE` for `rho != 0` in general / `ROT-CLS-(1)` for `h >= 2d` | **OPEN** (unchanged) |
| 14 | `c = 3` | **NOT STARTED** |
| 15 | O3 / E16 / leaves | **UNCHANGED, O3 OPEN, E16 OPEN**; no leaf upgraded, milestone 2 not complete |

Labels used: **PROVED** (a complete argument in this note or an imported
audited theorem at its audited scope), **COMPUTED exact** (an exact finite
computation, complete only for the stated range), **REFUTED** (an exact
witness or argument contradicting a universal statement), **CONJECTURE**,
**OPEN**, **JUDGEMENT**, **NOT STARTED**. There is no floating-point
computation.

## 1. Setting and notation

As in [x10-o3-nonorbit-506.md](x10-o3-nonorbit-506.md) Sec. 1 (repaired
R-O3NO-1). At the limit instance `d = q`, `m = G+q`, `G = rho (mod q)`,
`p = u^infty` is a binary `q`-periodic word, `w = p^infty[:G+q]`,
`P = w[:G]`, `v = w[G:G+q]`, `z = rot_k(P)` (`z_x = P[(x+k) mod G]`),
`S = P v z`, `T = w w`, and `e_x = z_x - P_x`. Lemma E-FIX (audited) gives
`e_x = F(x)` for `x < A = G-k` and `e_x = H(x)` for `A <= x < G`, where

```
Delta_a := p_(a+rho) - p_a,   F(a) := p_(a+k) - p_a,
H(a) := p_(a+k-rho) - p_a = F(a) - Delta_(a+k-rho).
```

The defect is `D_s := n_11(S,s) - n_11(T,s)`, `E_s := D_(s+q) - D_s`, and
`L_s(q,rho,k) := E_s` at any instance with `G = rho (mod q)` and
`G >= s+q+k` (well defined by Lemma M-IND and independent of `d` by
Corollary `L-IND`, both audited).

```
S0(q,rho,k) := the least S such that no primitive p has L_s(p) = 0
               for every 1 <= s <= S
k is non-orbit  <=>  q does not divide k and q does not divide G-k
                    <=>  q does not divide k and q does not divide k-rho
```

For a binary `q`-periodic `p`: `W(x) := P(x)P(x^-1) mod (x^q-1)` (so
`W_s = sum_c p_c p_(c+s)`), `minperiod(p)` is its least period,
`locus(g) := {p : p_i = p_(i+g)} = {p : minperiod(p) | g}`, and
`hat p(j) = sum_a p_a omega_j^a` at `omega_j = exp(2 pi i j / q)`.

**Repairs in force (not reopened here).** R-O3NO-1, R-O3FS2-1..2,
R-O3MD-1..3, R-O3B11-1..3, R-O3FS-1..6, R-O3PD-1..2, R-O3PR-1..4,
R-O3IC-1..3, R-O3SB-1..6, R-O3S0-1..6, R-O3RZ-1..2, R-O3LZ-1..4,
R-O3L-1..6, R-O3DF-1 and the earlier base/rotcls repairs.

## 2. Theorem FRONT-POLY (PROVED)

### 2.1 Statement

**Theorem FRONT-POLY.** Let `q >= 2`, `rho in [0,q)`, `k >= 1` and
`1 <= s <= k-q-1` (the range is empty unless `k >= q+2`). Then, as quadratic
forms in the binary `q`-periodic word `p`,

```
L_s = [x^s] (x^k - 1)(1 - x^(rho-k)) W.
```

Write `a := x^k`, `b := x^rho` in `Z[x,x^-1]/(x^q-1)`. The multiplier is

```
M_front := (a-1)(1-b a^-1) = (a-1)(a-b) a^-1.
```

### 2.2 Proof

By the audited Theorem FRONT-FORM in its equivalent RD form,
`L_s = -R(s) + X(s) - X(rho-s) + X(rho+s-k) - RD(s) + RD(k-s)`, where
`R(s) = sum_c F(c)F(c+s)`, `X(t) = sum_c Delta_c F(c+t)` and
`RD(s) = sum_c Delta_c Delta_(c+s)`. Each of the six terms is a coefficient
of an explicit Laurent monomial times `W`:

```
-R(s)        = [x^s] (-(2-a-a^-1)) W
+X(s)        = [x^s] (a^-1-1)(b-1) W
-X(rho-s)    = [x^s] (a-1)(b-1) W
+X(rho+s-k)  = [x^s] x^(k-rho)(a^-1-1)(b-1) W
-RD(s)       = [x^s] (b+b^-1-2) W
+RD(k-s)     = [x^s] a(2-b-b^-1) W
```

Each line is the coefficient form of the corresponding convolution:
`F = (a^-1-1)P`, `Delta = (b^-1-1)P`, `W = P P^-`; for the last line,
`RD(k-s) = [x^(k-s)]|Delta|^2` and `|Delta|^2` is palindromic. Summing and
writing `M_tail := a^-1 b (a-1)^2`:

- the first three lines sum to `a^-1(a-1)^2 [1 + (b-1)] = M_tail`;
- the last three lines sum to
  `-b^-1(a-1)(b-1) + b^-1(b-1)^2 - a b^-1(b-1)^2
   = -(a-1)(b-1)` (using `x^(k-rho) = a b^-1`);
- their total is `(a-1)[b a^-1(a-1) - (b-1)] = (a-1)(1-b a^-1) = M_front`.

The verifier's block A checks the coefficient identity at every word for
every `(q,rho,k,s)` in its range against the definitional `E_s` of the
audited E-ID-BAND decomposition (`15360` evaluations at `q <= 6`), not
against the RD formula.

### 2.3 The tail companion (PROVED, audited)

For `s >= k` the audited Theorem LIMIT-FORM gives
`L_s = -R(s) + X(s) - X(rho-s)`, and the same coefficient conversion gives

**Theorem TAIL-POLY.** For `s >= k`,

```
L_s = [x^s] M_tail W,        M_tail = x^(rho-k)(x^k - 1)^2.
```

This is not new mathematics (it is the audited LIMIT-FORM rewritten); the
verifier's block T checks it definitionally (`58692` evaluations at
`q <= 6`). It is used in Sec. 4.

## 3. The front period

### 3.1 Corollary FRONT-PERIOD (PROVED)

**Corollary FRONT-PERIOD.** For `q >= 2`, `rho in [0,q)`, `k >= 1`, and
`1 <= s`, `s+q <= k-q-1`:

```
L_(s+q)(q,rho,k) = L_s(q,rho,k).
```

*Proof.* Both lags are in the range of Theorem FRONT-POLY, and
`[x^(s+q)]V = [x^s]V` for every `V in Z[x]/(x^q-1)`. `[]`

The verifier's block B checks the identity definitionally (`2064`
comparisons, `q <= 5`). This is the front-range statement only; it is not
the refuted unrestricted periodicity (R-O3FS-5).

### 3.2 Theorem FRONT-ZERO (PROVED)

**Theorem FRONT-ZERO.** Let `q >= 2`, `rho in [0,q)`, `k >= 2q+1`, and let
`p` be binary. Then `L_s(p) = 0` for every `s` in one full front period
`{1,...,q}` if and only if

```
hat p(j) = 0  whenever  omega_j^k != 1  and  omega_j^(k-rho) != 1,
```

i.e. `hat p` is supported in `H_1 u H_2`, `H_1 := locus(g_1)`,
`H_2 := locus(g_2)`, `g_1 = gcd(q,k)`, `g_2 = gcd(q,k-rho)`.

*Proof.* `k >= 2q+1` makes `s = q` belong to the front range, so the period
`{1,...,q}` is `{V_1,...,V_(q-1),V_0}` with `V := M_front W`. In the Fourier
basis `hat V_j = M_j |hat p(j)|^2` with `M_j = (omega_j^k-1)(1-omega_j^(rho-k))`.
`M_j = 0` exactly when `omega_j^k = 1` or `omega_j^(k-rho) = 1`, i.e. exactly
on `H_1 u H_2`. Since `|hat p(j)|^2 >= 0`, `V = 0` is equivalent to
`M_j |hat p(j)|^2 = 0` for every `j`, which is the stated support condition.
`[]`

Note that the support condition is strictly weaker than
`p in locus(g_1) u locus(g_2)`: a word with `hat p` supported in `H_1 u H_2`
decomposes as `p = p_1 + p_2` with `p_1` `g_1`-periodic and `p_2`
`g_2`-periodic but need not lie in either locus. The audited Conjecture
Z-UNION ([x10-o3-s0-506.md](x10-o3-s0-506.md) Sec. 3.3) is about the whole
`E`-system at admissible `L < G` and stays a CONJECTURE; Theorem FRONT-ZERO
characterises only the front lags at the limit and does not decide it.

### 3.3 Corollary SINGLE-LOCUS (PROVED)

**Corollary SINGLE-LOCUS.** Let `k >= 2q+1` be non-orbit. If `g_1 | g_2` or
`g_2 | g_1`, then

```
S0(q,rho,k) <= q.
```

*Proof.* If `g_1 | g_2` then `H_1 <= H_2`, so `H_1 u H_2 = H_2 = locus(g_2)`;
otherwise the union is `locus(g_1)`. At a non-orbit `k`, `q` divides neither
`k` nor `k-rho`, so `g_1, g_2 < q` and a primitive `p` lies in neither locus.
By Theorem FRONT-ZERO no primitive `p` vanishes on the full front period, so
`LIMIT-FORCE(q,rho,k,q)` holds. `[]`

The census in Sec. 5 shows that for `q <= 10` the conclusion `S0 <= q` holds
even without the divisibility hypothesis (there is no primitive union word at
all in the scanned range), while at `q = 12` it fails; the divisibility
hypothesis is what the current proof can use.

## 4. The tail period and the improved bound

**Lemma TAIL-SUPPORT.** Let `p` be a binary `q`-periodic word with Fourier
support in `H_1 u H_2` (as in Theorem FRONT-ZERO). Then the tail sequence
`T_s := [x^s]M_tail W` is supported on `H_2`, hence `g_2`-periodic in `s`. If
`p` is primitive and `g_1 < q` (in particular at non-orbit `k`), then `T` is
not identically zero.

*Proof.* `hat T_j = M_j^tail |hat p(j)|^2`, and
`M^tail = x^(rho-k)(x^k-1)^2` vanishes whenever `omega_j^k = 1`, i.e. on
`H_1`. So `hat T` is supported in `H_2` outside `H_1`, hence in `H_2` and `T` is
`g_2`-periodic. If `T = 0` then `hat p = 0` on `H_2` outside `H_1`, and since it is
already `0` off `H_1 u H_2` we get `hat p` supported in `H_1`, i.e.
`p in locus(g_1)` and `minperiod(p) | g_1 < q`, contradicting primitivity.
`[]`

**Corollary TAIL-G2 (PROVED).** For every `q >= 2`, `rho in [0,q)`, and
non-orbit `k >= 2q+1`:

```
S0(q,rho,k) <= k + g_2 - 1,       g_2 = gcd(q,k-rho) < q.
```

*Proof.* Let `p` be primitive with `L_s(p) = 0` for every
`s <= k+g_2-1`. Since `k+g_2-1 >= q`, the front period is included, so `p`
is a union word of Theorem FRONT-ZERO. For `s >= k` we have `L_s = T_s` by
Theorem TAIL-POLY, so `T_s = 0` on the window `[k,k+g_2-1]`, one full period
of the `g_2`-periodic `T`. Hence `T = 0`, contradicting Lemma TAIL-SUPPORT.
`[]`

This strictly improves the audited `S0 <= q+k-1` (S0-BOUND-MID) because
`g_2 < q` at non-orbit `k`. It is still linear in `k`; it does not give a
`k`-uniform bound (none exists, Sec. 5).

## 5. No `k`-uniform non-orbit bound

### 5.1 The exact census

The verifier's block C enumerates every binary `p` for `q <= 9`
(`--deep`: `q <= 10`), every `rho`, every non-orbit `k in [2q+1,3q]`, and
counts the primitive `p` with `V = M_front W = 0` (Theorem FRONT-ZERO's
condition):

| range | non-orbit pairs | with `g_1 | g_2` or `g_2 | g_1` | neither divides | primitive union words |
|---|---|---|---|---|---|
| `q <= 9` | `204` | `200` | `4` | `0` |
| `q <= 10` (`--deep`) | `285` | `273` | `12` | `0` |

So in the scanned range a primitive union word never occurs. At `q = 12` it
does (block C12, COMPUTED exact): for `(rho,k) = (2,30)`, `(2,32)` and
`(10,28)` there are exactly `24` primitive words with `V = 0`
(`g_1,g_2 = (6,4)`, `(4,6)`, `(4,6)`), while at the non-orbit divisible pairs
`(4,30)`, `(8,30)`, `(6,20)` there are none. These include the residue
classes of the five merged `q = 12` refutation witnesses. The pinned word
used below is `403 = 000110010011`.

### 5.2 Theorem NO-UNIFORM

**Theorem NO-UNIFORM.** There is no function `B(q)` with
`S0(q,rho,k) <= B(q)` for every `rho` and every non-orbit `k`.

*Proof.* Take `q = 12`, `rho = 2`, `k = 6 (mod 12)`, `k >= 2q+1 = 25`. By
block C12 the primitive word `403` has `V = 0` at `(12,2,k)`, since
`M_front` and `W` depend on `k` only modulo `q`. By Theorem FRONT-ZERO and
Theorem FRONT-POLY, `L_s(403) = 0` for every `1 <= s <= k-q-1`, so
`S0(12,2,k) >= k-q`. As `k` is unbounded in the class, `S0` is unbounded. `[]`

The `q = 12`, `k = 30, 42, 54` values are exact (block H, using the
definitional engine and the proved cap `q+k-1`):

| `k` | `30` | `42` | `54` |
|---|---|---|---|
| `S0(12,2,k)` | `20` | `32` | `44` |
| `k-q+2` | `20` | `32` | `44` |
| `2q` | `24` | `24` | `24` |
| `3q-2` | `34` | `34` | `34` |

The `k = 30` entry reproduces the merged audited pin `S0(12,2,30) = 20`
(R-O3NO-1), which is an independent check of the engine. Hence

- `S0 <= 2q` fails at `k = 42` (`32 > 24`), and in fact for every `k > 3q`;
- `S0 <= 3q-2` fails at `k = 54` (`44 > 34`), and in fact for every
  `k > 4q-2`;
- the exact-data suggestion `S0 <= 2q` / `S0 <= 3q-2` is a statement about
  the scanned range `k <= 3q` only; neither is a `k`-uniform statement.

This refutes no merged theorem: the best proved bound is still
`S0 <= q+k-1`, improved here to `S0 <= k+g_2-1`. It removes the first of the
two named options of this packet (a `k`-uniform bound is impossible), leaving
only the `k`-dependent one.

## 6. What remains: the `k`-dependent bound and the middle range

The window reduction (Theorem MID-COVER-S0, R-O3MD) covers the window as
soon as `S0(q,rho,k) <= G-q-k` and `S0 <= L-q-1`. Since by Theorem NO-UNIFORM
no `k`-uniform bound can supply the first inequality for all `k`, the only
`S0`-route statement left is the `k`-dependent one:

```
LIMIT-FORCE(q,rho,k,G-q-k):   no primitive p has L_s(p) = 0 for s <= G-q-k.
```

At the window with `k <= G/2` (the half that matters, by Theorem REFL's
bijection) one has `G-q-k >= k-q`, and at `k >= 2q+1` union words have
`S0 >= k-q`; the needed bound exceeds this lower bound by exactly `G-2k`, so
no uniform slack is available near `k = G/2`.

Two facts delimit what a proof can use.

- **The middle range is not a function of `W` (COMPUTED exact, block G).**
  At `(q,rho,k,s) = (5,2,3,1)` the words `00011` and `00110` have the same
  `W = (2,1,0,0,1)` but different definitional values `L_1 = -2` and `-1`.
  So no multiplier `M` with `L_s = [x^s]M W` exists for the middle lags:
  the front identity (Sec. 2) and the tail identity (Sec. 4) do not extend,
  and a proof in `[k-q,k-1]` must use more than the autocorrelation.
- **The first deviation is at `s = k-q+1` (COMPUTED exact).** At
  `s = k-q` the front polynomial still equals `L_s` in the scanned cases,
  and at `s = k-q+1` it already fails, e.g. at
  `(q,rho,k,s,p) = (3,1,7,5,(0,1,1))`; the mutation check m2 is built on
  this.

What a decisive step needs is therefore one of: (i) an explicit middle-range
identity for `E_s` in terms of `p` beyond `W`, from which a kill lag
`<= G-q-k` follows; (ii) a direct non-vanishing argument at `s = G-q-k`; or
(iii) the separator route at lag `s = G-d` (ROT-CLS-11, R-O3B11-3), which is
proved only for `h < 2d` and does not reach the `E`-system forcing. None is
obtained here.

## 7. Verification

[verify_506_x10_o3_kuniform.py](verify_506_x10_o3_kuniform.py) (standard
library only, exact integers, no randomness, no floating point in any
decision; every block value is compared with `PINS`/`DEEP_PINS`; a failure
raises `CheckError` and `main` returns nonzero; `--mutate` runs seven
semantic mutations, each of which must be detected):

- **A** (`15360`). Theorem FRONT-POLY against the definitional `E_s`, every
  word, `q <= 6`, every `rho`, `k in [q+2,2q+2]`, every front `s`.
- **B** (`2064`). Corollary FRONT-PERIOD, `q <= 5`, `k in [2q+2,3q]`.
- **T** (`58692`). Theorem TAIL-POLY, `q <= 6`, every `rho`,
  `k in [1,2q+1]`, every tail `s` in range.
- **C** (`(204,200,4,0)`; deep `(285,273,12,0)`). The union census of
  Sec. 5.1; it also asserts that no divisible pair has a primitive union
  word.
- **C12** (`6`). The `q = 12` pins: `24` union words at `(2,30)`, `(2,32)`,
  `(10,28)`; `0` at the non-orbit divisible pairs `(4,30)`, `(8,30)`,
  `(6,20)`.
- **D** (`6`). The survivor family: `first nonzero = k-q+2` at
  `k = 30,42,54,66`, primitivity of `403`, and the pin `L_31 = 0`,
  `L_32 != 0` at `k = 42`.
- **E** (`288`). At `q = 12`, `rho = 2`, `k = 42`, all `24` union words:
  the tail is `g_2 = 4`-periodic and not identically zero.
- **F** (`11792`). The from-scratch two-arc engine against E-ID-BAND,
  `q <= 4`, every word, `rho`, `k in [1,2q]`, `s` in range.
- **G** (`(-2,-1)`). The `W`-ambiguity witness of Sec. 6.
- **H** (`(20,32,44)`). Exact `S0(12,2,k)` at `k = 30,42,54` by definition
  over all primitive words, capped at the proved `q+k-1`.

Default run `OK` (`88208` counted checks) in about `2.2` s; `--deep` `OK` in
about `2.4` s; `--mutate` `7/7` in about `0.1` s; peak memory `14.3` MB
(`RUSAGE_CHILDREN` maxrss), far below `1.5` GB and the `20`-minute budget.
`python3 docs/research/verify_506_m2_gap_map.py` prints `OK` and
`python3 scripts/check-research-docs.py` passes.

## 8. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on
the near-full band `R1`, `E16`), gap-map entry E16: after the merged
O3-nonorbit audit (R-O3NO-1), prove a `k`-uniform non-orbit `S0` bound
(`S0 <= 2q` or `S0 <= 3q-2` suggested by exact data) or a non-vanishing
argument at `s = G-q-k` / a separator at lag `s = G-d`, as the smallest
decisive step, keeping proved / imported-audited / computed-exact / open
distinct, without claiming O3 closed and without starting `c = 3`.

**Result.** (i) **Theorem FRONT-POLY is proved**: in the front range
`L_s = [x^s] (x^k-1)(1-x^(rho-k))W`; hence the front forms are `q`-periodic
(FRONT-PERIOD) and one full front period at `k >= 2q+1` has exactly the
binary zeros with Fourier support in `H_1 u H_2` (FRONT-ZERO). (ii) If
`g_1 | g_2` or `g_2 | g_1` this gives `S0 <= q` (SINGLE-LOCUS). (iii) The
tail period gives `S0 <= k+g_2-1` for non-orbit `k >= 2q+1` (TAIL-G2), a
strict improvement of the audited `S0 <= q+k-1`. (iv) **No `k`-uniform
non-orbit `S0` bound exists** (Theorem NO-UNIFORM): at `q = 12`, `rho = 2`
the primitive union words force `S0 >= k-q` for every `k = 6 (mod 12)`,
with exact `S0 = 20, 32, 44` at `k = 30, 42, 54`. The suggested
`S0 <= 2q` and `S0 <= 3q-2` are therefore refuted as `k`-uniform
statements. (v) The remaining `S0`-route statement is the `k`-dependent
`S0 <= G-q-k` (Sec. 6), which is OPEN, needs a middle-range identity, and is
exactly tight at `k <= G/2`; the middle forms are not functions of `W`
(COMPUTED exact witness). `O3`/`E16` stay OPEN; no leaf upgraded; milestone
2 not complete; `c = 3` NOT STARTED.

**Epistemic class.** Analytical proofs: Theorem FRONT-POLY (Sec. 2, from the
audited FRONT-FORM and exact ring algebra), Corollary FRONT-PERIOD,
Theorem FRONT-ZERO, Corollary SINGLE-LOCUS, Lemma TAIL-SUPPORT and
Corollary TAIL-G2 (from the audited LIMIT-FORM). Exact finite computations,
complete only for the stated ranges: verifier blocks A, B, T, C, C12, D, E,
F, G, H, including the `q = 12` census, the survivor pins and the exact `S0`
values. Refuted here: the existence of a `k`-uniform non-orbit `S0` bound
(and the two data suggestions as uniform statements); the `W`-representability
of the middle forms. Imported audited results at their audited scope:
`TWO-ARC-CLASS`, `C2-FORM`, `C2-DEFECT`, `E`-system, Lemma E-FIX,
Lemma E-ID-BAND, Theorem LIMIT-FORM, Lemma M-IND, Corollary `L-IND`,
Theorem LIMIT-REDUCTION, Theorem REFL (bijection only), Theorem
EFORCE-ROTCLS, Theorem S0-BOUND-MID (context), Theorem ROT-CLS-11
(context). No Lean, no general lower bound, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`;
`G >= L` (`h >= d`) where the two-arc instance is used; `G = rho (mod q)`;
`d = q`; binary alphabet; exact integer arithmetic; `p` ranges over every
binary `q`-periodic word; primitivity and non-orbit only where stated.

**Evidence.** Secs. 2-6 and
[verify_506_x10_o3_kuniform.py](verify_506_x10_o3_kuniform.py): `15360`
FRONT-POLY evaluations, `2064` front-period comparisons, `58692` TAIL-POLY
evaluations, the union census `204/200/4/0` (`285/273/12/0` deep) plus the
`q = 12` pins, the survivor pins at `k = 30,42,54,66`, `288` tail-period
checks, `11792` two-arc cross-checks, the `W`-ambiguity witness and the
exact `S0 = 20,32,44`; `7/7` mutations detected; default, `--deep` and
`--mutate` all `OK`. Plus the audited statements of the `c = 2` chain listed
in Sec. 1.

**Failed approaches.** None retried: `LIMIT-FORCE(1)` is false (R-O3RZ-1);
unrestricted periodicity is refuted (R-O3FS-5) and only the front/tail
restricted forms are used; rotation closure is refuted at `q = 6`; the
`q-1` route is refuted by the merged `q = 12` witnesses; `LIMIT-Z` is not
assumed. New here: the suggested `k`-uniform bounds `S0 <= 2q` and
`S0 <= 3q-2` are refuted for large `k`; a multiplier identity for the middle
range does not exist (the middle is not a function of `W`); a separator at
`s = G-d` is available only through ROT-CLS-11 for `h < 2d`.

**Recommended next packet.** (i) An independent audit of this note and
verifier, in particular of the six-term reduction of Theorem FRONT-POLY and
of the exact `S0` block. (ii) A middle-range identity for `E_s`
(`s in [k-q,k-1]`) in terms of `p` beyond `W`, or a direct non-vanishing at
`s = G-q-k`; the exact data `S0 = k-q+2` at `q = 12`, `rho = 2` suggests
that the first nonzero after the front is only a bounded number of lags
away. (iii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3kuniform-20261223`, based on
`origin/optimal-noisy` (`4af8df98`); this note, its verifier and the O3
gap-map NOTE are committed there (signed commit, `Co-authored-by` per
AGENTS.md; see the branch tip for the hash).

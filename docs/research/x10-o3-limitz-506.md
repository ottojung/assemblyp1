# O3 `c = 2`, `q ∤ m`: the limit-form tail is an explicit multiplier family for `cut_k`, and the containment half of `LIMIT-Z` is PROVED (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; independently audited
2026-12-19** ([x10-o3-limitz-506-review.md](x10-o3-limitz-506-review.md),
PASS with repairs R-O3LZ-1 to R-O3LZ-4 below). No Lean formalization, no
milestone completion, no leaf upgraded.
Issue #506, milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3limitz-20261219`, based on `origin/optimal-noisy`
(`efa91b55`, the merge that integrates the O3 LIMIT audit). The exact
verifier is [verify_506_x10_o3_limitz.py](verify_506_x10_o3_limitz.py).

**Audit repair note (2026-12-19, R-O3LZ-1 to R-O3LZ-4).** Independently
audited in [x10-o3-limitz-506-review.md](x10-o3-limitz-506-review.md) with
[verify_506_x10_o3_limitz_audit.py](verify_506_x10_o3_limitz_audit.py)
(written from scratch, no code shared with the packet verifier; default
`OK` (`62506` checks) in about `6` s, `--long` in about `18` s, about `15` MB
peak). Theorem TAIL-CUT and the `cut_k` multiplier family are confirmed.
R-O3LZ-1: the `h >= 2d` inference "`G >= S0+q+k` follows from
`L >= S0+q+1`" needs `d >= q+k` at the instance; it is false without it
(`q = 4`, `d = 4`, `k = 21`, `h = 8`, `L = 122`: `h >= 2d`,
`L >= S0+q+1 = 119` with `S0 = 114`, but `G = 126 < 139 = S0+q+k`).
R-O3LZ-2: "Together with Corollary LIMIT-CONTAIN this gives the LIMIT-Z
equality at the scanned prefix" is not a valid inference: `LIMIT-CONTAIN`
bounds the zero set of *all* `L_s`, not of the prefix, and the verifier checks
only the reverse inclusion at the prefix. R-O3LZ-3: the `539` of `1024`
periodicity count at `q = 8` is recorded in
[x10-o3-limit-506.md](x10-o3-limit-506.md) Sec. 4, not in R-O3L-6 (which is
the translation-invariance repair). R-O3LZ-4: Block C asserts
`S0 <= L-q-1` and `G >= S0+q+k` with `S0` computed for the parameter `rho`,
but the instance's own `rho` is `G mod q = (rho+k) mod q != rho`; the block is
a valid direct `E-FORCE`/`ROT-CLS` scan, not a test of the corollaries at
their stated `rho`. None of the repairs weakens a theorem or a finite count.

This packet continues the `c = 2` chain after the audited packets
[x10-o3-limit-506.md](x10-o3-limit-506.md)
([review](x10-o3-limit-506-review.md), repairs R-O3L-1..6),
[x10-o3-force-506.md](x10-o3-force-506.md)
([review](x10-o3-force-506-review.md), R-O3F-1..4),
[x10-o3-dindfix-506.md](x10-o3-dindfix-506.md)
([review](x10-o3-dindfix-506-review.md), R-O3DF-1),
[x10-o3-dind-506.md](x10-o3-dind-506.md)
([review](x10-o3-dind-506-review.md), R-O3D),
[x10-o3-mind-506.md](x10-o3-mind-506.md)
([review](x10-o3-mind-506-review.md), R-O3M),
[x10-o3-span-506.md](x10-o3-span-506.md)
([review](x10-o3-span-506-review.md), R-O3S-1..5),
[x10-o3-ring-506.md](x10-o3-ring-506.md)
([review](x10-o3-ring-506-review.md), R-O3R-1..6),
[x10-o3-eid-506.md](x10-o3-eid-506.md)
([review](x10-o3-eid-506-review.md), R-O3E-1..3),
[x10-o3-base11-506.md](x10-o3-base11-506.md)
([review](x10-o3-base11-506-review.md), R-O3B11-1..3), the base chain
`base6..10`, and the `ROT-CLS-(1)` chain `rotcls..rotcls5` with their reviews.
**All repairs stay in force.** The audited statements are used only at their
audited scope: `TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, `E-SYSTEM`
(unconditional, R-O3RC2-1), Lemma E-FIX, Theorem G-DIFF-POS, `ROT-CLS-ZERO`,
`ROT-CLS-11`, Lemma POS-CORR, Lemma E-RHO0, Theorem E-FORCE-0,
`MID-CLOSED-U`, `BASE-11`, Theorem E-FORCE-SPAN, Theorem EFORCE-ROTCLS and
Lemma CUT-A-KERNEL; Theorem D-IND, Lemma M-IND, Theorem BRIDGE, Corollary
TRANSFER (R-O3DF-1); Theorem E-FORCE-K and Theorem LIMIT-REDUCTION at fixed
`d` (R-O3F); and Corollary `L-IND` (R-O3L).

The packet asked, in order: (1) prove `LIMIT-Z` for `rho != 0` on the
`d`-free forms -- a closed form or an explicit multiplier family for
`cut_g`/`cut_k`, keeping `rho = 0` and `rho != 0` distinct -- and, if it is
proved, record `E-FORCE` by `LIMIT-REDUCTION` and `ROT-CLS-(1)` for every `h`
by `EFORCE-ROTCLS`, checking every side condition; (2) otherwise a correct
self-contained partial proof (for example a subfamily of `k` or `q`) with
exact ranges, or an exact counterexample to the span certificate in a case
not covered by the evidence; (3) only then `c = 3`, stating exactly what
would be left.

What is obtained:

- (1) **The containment half of `LIMIT-Z` is PROVED, with an explicit
  one-term multiplier family for `cut_k`** (Theorem TAIL-CUT, Sec. 2): for
  every `q >= 2`, `rho in [0,q)`, `k >= 1`, `D0 >= 2` with
  `d = q D0 >= q+k`, and every `s >= 4d+1` with `s = rho (mod q)`,
  `L_s(q,rho,k) = -cut_k` as quadratic forms modulo `p_i^2 - p_i`. No closed
  form for `L_s` is needed. Consequently every common zero of the limit
  system is `k`-invariant, the limit zero set is contained in the
  shift-`gcd(q,k)` locus, and `LIMIT-FORCE(q,rho,k,S0)` holds with
  `S0 = S0(q,k,rho)` the least tail lag (Corollary LIMIT-CONTAIN, Sec. 3.1).
  The `rho = 0` and `rho != 0` cases are not conflated: at `rho = 0` the full
  statement is already `E-FORCE-0`; the new theorem covers both and is new at
  `rho != 0`.
- (1') With `LIMIT-FORCE` now proved, **`E-FORCE` holds at every instance
  with `S0 <= L-q-1` and `G >= S0+q+k`** (Corollary E-FORCE-RANGE, Sec. 3.2,
  by Theorem LIMIT-REDUCTION), and **`ROT-CLS-(1)` holds at the same
  instances for every `h`** (Corollary ROT-CLS-RANGE, Sec. 3.3, by Theorem
  EFORCE-ROTCLS). In the regime `h >= 2d` with `d >= q+k` at the instance
  the `G`-condition is automatic from `L >= S0+q+1` (R-O3LZ-1), so this
  covers `h >= 2d` whenever `L >= S0+q+1` and `d >= q+k`.
- (2) **`LIMIT-Z` in full (zero set = locus) is not proved.** The reverse
  inclusion (the locus is contained in the zero set) is COMPUTED exact in an
  extended range (Sec. 4), so `LIMIT-Z` stays a **CONJECTURE**, now with its
  containment half proved. No counterexample to the span certificate was
  found.
- (3) `c = 3` is not started; Sec. 5 states exactly what would be left.

**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem TAIL-CUT: `L_s(q,rho,k) = -cut_k` for `s = rho (mod q)`, `s >= 4d+1`, `d = qD0 >= q+k`, `D0 >= 2` | **PROVED** (Sec. 2, from BRIDGE, M-IND, L-IND) |
| 2 | Explicit multiplier family for `cut_k` | **PROVED**: `cut_k = -L_s` for every tail `s` (item 1) |
| 3 | Limit zero set contained in the shift-`gcd(q,k)` locus; no primitive zero | **PROVED** (Corollary LIMIT-CONTAIN, Sec. 3.1) |
| 4 | `LIMIT-FORCE(q,rho,k,S0)` with the explicit `S0` | **PROVED** (same) |
| 5 | `E-FORCE` at instances with `S0 <= L-q-1`, `G >= S0+q+k` | **PROVED** (Corollary E-FORCE-RANGE, Sec. 3.2, via LIMIT-REDUCTION) |
| 6 | `ROT-CLS-(1)` at the same instances, every `h` | **PROVED** (Corollary ROT-CLS-RANGE, Sec. 3.3, via EFORCE-ROTCLS) |
| 7 | Reverse inclusion: locus contained in the zero set, `s <= 6q` (deep `8q`) | **COMPUTED exact** (Sec. 4.1); not proved |
| 8 | Eventual `q`-periodicity of `s -> L_s` | **COMPUTED exact** in range (Sec. 4.2); not proved |
| 8' | `cut_g` in the span of one tail cycle | **COMPUTED exact** (Block E, `140` cases default, `336` deep); for `cut_k` exact by Theorem TAIL-CUT |
| 9 | `LIMIT-Z` in full (zero set = locus for every `q, rho, k`) | **CONJECTURE** (containment half proved; reverse computed) |
| 10 | `E-FORCE` for `rho != 0` at every instance | **OPEN** (proved on the ranges of items 5 and E-FORCE-K) |
| 11 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` at every instance | **OPEN** (proved on the range of item 6) |
| 12 | `c = 3` | **NOT STARTED** |
| 13 | O3 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with `S = X A`, `T = X X`
(Lemma `C2-FORM`, imported audited): `m` with `5m < 6L`, `d in [1, m)`,
`G = m - d`, `r = m mod d`, `u = w[:d] in {0,1}^d`,
`w = u^{floor(m/d)} u[:r]` the length-`m` prefix of the `d`-periodic word
`p = u^infty` (R-RC1-1), `q` the minimal period of `u` (so `q | d`),
`P = w[:G]`, `v = w[G:m]`, `z = rot_k(P)`, `S = w + v + z`, `T = w + w`,
`h := m - L`. In the regime `G >= L` one has `h >= d` and `m > 6d` for
`rho > 0`.

Write `d = q D0`, `G = q T + rho` with `0 <= rho < q`, `K := G - k`,
`j := k mod q`, `Delta_a := p_{a+rho} - p_a`, `f_a(t) := p_{t+a} - p_t`,
`F(c) := f_k(c)`, `H(c) := f_{k-rho}(c) = F(c) - Delta_{c+k-rho}`,
`cut_t(p) := sum_c (p_c-p_{c+t})^2` (so `cut_A = cut_k`), and
`g := gcd(q,k)`; `k` is a **non-orbit** when `q ∤ k` and `q ∤ (G-k)`.

The defect is `D_s := n_11(S,s) - n_11(T,s)` and (Lemma `C2-DEFECT`,
imported audited, binary alphabet, `1 <= s < m`)

```
D_s = sum_j b_j (w_{j-s} + w_{j+s}) + Q_s,   Q_s := sum_{j<m-s} b_j b_{j+s},
```

indices mod `m`, with `b = Delta ++ e`, `e_t = F(t)` for `t < K` and
`e_t = H(t)` for `t >= K` (Lemma E-FIX, audited). `E_s := D_{s+q} - D_s` for
`1 <= s <= L-q-1`. The `d`-free limit form is

```
L_s(q,rho,k) := E_s at any instance with G = rho (mod q) and G >= s+q+k,
```

well defined by Lemma M-IND and Corollary `L-IND` (both PROVED; R-O3DF-1,
R-O3L). `LIMIT-Z` is the conjecture that the common zero set of all
`L_s` (`s >= 1`) is exactly the shift-`gcd(q,k)` locus
`{p : p_i = p_{i+g} for every i}`; `LIMIT-FORCE(q,rho,k,S0)` is its prefix
form (no primitive zero among `L_1..L_S0`).

## 2. Theorem TAIL-CUT: an explicit multiplier family for `cut_k`

### 2.1 Statement

**Theorem TAIL-CUT.** Let `q >= 2`, `rho in [0,q)`, `k >= 1`, `D0 >= 2`
and `d := q D0 >= q+k`. Then for every `s >= 4d+1` with `s = rho (mod q)`,
as quadratic forms in `p_0..p_{q-1}` modulo `p_i^2 - p_i`,

```
L_s(q,rho,k) = - cut_k.
```

Equivalently `cut_k = -L_s` for every such tail `s`: an explicit multiplier
family (all multipliers `-1`) for the separator `cut_k`.

### 2.2 Proof

Fix `s >= 4d+1`, `s = rho (mod q)`. Put `G' := s+d` and `m' := G'+d = s+2d`.

*BRIDGE.* Since `d >= q+k >= q+1`, one has `1 <= k <= d-q < d < s = G'-d`,
`m' = s+2d > 6d`, and `s+q <= G'-k` is exactly `k <= d-q`. Theorem BRIDGE
(PROVED; audited R-O3DF-1) applies with `D0 >= 2`, `1 <= k <= d-q` and
`s >= 4d+1`, and gives

```
E_s(m') = D_{s+q}(m') - D_s(m') = -cut_A = -cut_k.
```

*Transfer.* Lemma M-IND (PROVED; audited R-O3DF-1) states that for
`1 <= s <= m-q-1` and `G >= s+q+k`, `E_s(m+q) = E_s(m)`. At the first step
from `G'` upward the smaller endpoint is `G' = s+d >= s+q+k` because
`d >= q+k`; the same bound holds at every later step. Hence
`E_s(G) = E_s(G')` for every `G >= G'` with `G = G' (mod q)`.

*Limit.* Corollary `L-IND` (PROVED; audited R-O3L) states that for
`G >= s+q+k` and every `d = q D0 >= 1`, `E_s` at `(G,d)` equals `E_s` at
`(G,q)`. Taking `G = G'` (valid, `G' >= s+q+k`) gives

```
L_s(q,rho,k) = E_s at (G',q) = E_s at (G',d) = -cut_k.      []
```

The proof uses no case analysis: it is the composition of the three audited
independence statements at an instance chosen so that all their side
conditions hold. The only point that is not a direct instantiation is the
choice of the instance `G' = s+d`: the earlier `R-O3S-3` obstruction is the
observation that at `d = q` the transfer step needs `k <= d-q`, which fails;
choosing `d >= q+k` (allowed because `L_s` is `d`-free by `L-IND`) removes it.

### 2.3 Side conditions

Every condition is asserted in verifier Block A for every scanned case:
`D0 >= 2`; `d >= q+k`; `k <= d-q`; `s >= 4d+1`; `s = rho (mod q)`;
`G' = s+d >= s+q+k`; `s <= G'-q-1` (the `E`-system range). BRIDGE itself
supplies `D0 >= 2`, `1 <= k <= d-q`, `s >= 4d+1` and `m' > 6d`.

### 2.4 The bound `d >= q+k` is needed

At `q = 3`, `rho = 1`, `k = 5`, `D0 = 2` (`d = 6 < 8 = q+k`), `s = 25`
(`s >= 4d+1`, `s = 1 (mod 3)`) and `p = 100`, the defect form gives
`L_25(p) = -3` while `-cut_5(p) = -2`, so the identity fails outside the
theorem's hypothesis. No sharpness is claimed for the bound `s >= 4d+1`
(the identity can also hold below it; the theorem only needs `BRIDGE`'s
range).

## 3. Consequences

### 3.1 Corollary LIMIT-CONTAIN (PROVED)

**Corollary LIMIT-CONTAIN.** Let `q >= 2`, `rho in [0,q)`, `k` non-orbit
(`q ∤ k`) and `D0 >= 2` with `d = q D0 >= q+k`. Let
`S0 := min{s >= 4d+1 : s = rho (mod q)} <= 4d+q`. Then every
`p in {0,1}^q` with `L_s(p) = 0` for all `s >= 1` satisfies `p_c = p_{c+k}`
for every `c`, hence `minperiod(p) | gcd(q,k) < q`. In particular
`LIMIT-FORCE(q,rho,k,S0)` holds and there is no primitive common zero.

*Proof.* `L_{S0} = -cut_k` by Theorem TAIL-CUT, so `cut_k(p) = 0`. Lemma
CUT-A-KERNEL (audited) gives `p_c = p_{c+k}` for every `c`, so `k` is a
period of `p`, `minperiod(p) | gcd(q,k)`, and `gcd(q,k) < q` because `q ∤ k`.
At a primitive `p`, `minperiod(p) = q`, a contradiction. `[]`

For `rho = 0` the conclusion is already contained in `E-FORCE-0`; the
corollary is new for `rho != 0`, where it proves the containment direction
of `LIMIT-Z`.

### 3.2 Corollary E-FORCE-RANGE (PROVED)

**Corollary E-FORCE-RANGE.** Under the hypotheses of Corollary
LIMIT-CONTAIN, at every admissible instance (`5m < 6L`, `L <= G`) with

```
S0 <= L-q-1        and        G >= S0+q+k,
```

`E-FORCE` holds: no primitive binary `q`-periodic `p` has
`E_s(p) = 0` for all `1 <= s <= L-q-1`.

*Proof.* `LIMIT-FORCE(q,rho,k,S0)` is Corollary LIMIT-CONTAIN; Theorem
LIMIT-REDUCTION (PROVED; audited R-O3L as `d`-free) gives `E-FORCE`. `[]`

This is different in shape from Theorem E-FORCE-K (`k <= d-q`, at a fixed
instance): here `k` is unrestricted and the range is in `(G,L)`.

### 3.3 Corollary ROT-CLS-RANGE (PROVED)

**Corollary ROT-CLS-RANGE.** At every instance of Corollary E-FORCE-RANGE,
`ROT-CLS-(1)` holds for the same `q`, `rho`, `k` and every `h = m-L`: for no
primitive `p` and non-orbit `k` is `rot_k(P)` lag-valid (`D_s = 0` for
`1 <= s < L`).

*Proof.* Theorem EFORCE-ROTCLS (PROVED; audited, side conditions recorded
in R-O3R-3: `L-q-1 >= 1` is automatic in the regime, and the non-orbit
convention is the same) turns `E-FORCE` into `ROT-CLS-(1)`. `[]`

In the regime `h >= 2d` one has `G = m-d = L+h-d >= L+d`; if in addition
the instance's `d` satisfies `d >= q+k` (the hypothesis under which `S0` is
defined), then `G >= S0+q+k` follows from `L >= S0+q+1`, so
`ROT-CLS-(1)` holds there at every instance with `L >= S0+q+1`. Without
`d >= q+k` the inference is false (R-O3LZ-1: `q = 4`, `d = 4`, `k = 21`,
`h = 8`, `L = 122` has `h >= 2d`, `L >= S0+q+1 = 119` with `S0 = 114`, yet
`G = 126 < 139 = S0+q+k`).

### 3.4 Exact ranges

Let `d* := q max(2, 1 + ceil(k/q))`, the least admissible `d`, and
`S0* := min{s >= 4d*+1 : s = rho (mod q)} <= 4d*+q`. Then
`d* <= 2q+k`, so `S0* <= 9q+4k`, and the corollaries hold whenever

```
L >= 10q+4k+1        and (for E-FORCE)   G >= 10q+5k.
```

These are sufficient conditions only; the exact ones are
`L >= S0*+q+1` and `G >= S0*+q+k`. For `1 <= k < q`, `d* = 2q` and the
maximum of `S0*` over `rho` is exactly `9q` (`= 4d*+q`, attained at
`rho = 0`, which is non-orbit since `q ∤ k`; e.g. `q = 8`, `k = 4`:
`S0* <= 72`), so the range is not vacuous and grows linearly in `q` and `k`.

## 4. What is not proved: the reverse inclusion

### 4.1 The locus is contained in the zero set (COMPUTED exact)

For `q <= 7` (deep `8`), every `rho`, every non-orbit `k <= 2q` (deep `3q`),
every `p` of the shift-`gcd(q,k)` locus and every `s <= 6q` (deep `8q`), the
verifier checks `L_s(p) = 0`: `16656` checks default (`76320` deep), no
failure. This is the reverse inclusion at the scanned prefix. It does not
give the `LIMIT-Z` equality at the prefix: Corollary LIMIT-CONTAIN bounds
the zero set of *all* `L_s`, not of the prefix `L_1..L_S`, and the verifier
does not check the forward inclusion at the prefix (R-O3LZ-2). The equality
of the prefix zero set with the locus is a separate finite statement,
checked in the audit for `q <= 6`, `S = 6q` (see the review). This
reproduces the existing `S = 2q` evidence in the reverse direction at a
longer prefix. Whether the forms beyond the scanned prefix add zeros is not
settled (Sec. 4.2); it is finite evidence only.

### 4.2 Eventual `q`-periodicity (COMPUTED exact)

`L_{s+q} = L_s` is false in general (the count `539` of `1024` comparisons
at `q = 8` recorded in [x10-o3-limit-506.md](x10-o3-limit-506.md) Sec. 4
stays in force; R-O3L-6 is the separate translation-invariance repair,
R-O3LZ-3), but in the scanned
range the sequence stabilizes: for every scanned `(q,rho,k)` there is an
`s0` with `L_{s+q} = L_s` for every `s0 <= s <= Sq-q` (`S = 6` default, `8`
deep). The verifier pins the exact maxima of `s0` per `q` (the quantity
depends on the scan bound, so it is pinned per mode): `q = 2..7` gives
`1, 5, 7, 9, 11, 13` at `S = 6` and `q = 2..8` gives
`1, 8, 11, 14, 17, 20, 23` at `S = 8` (i.e. `2q-1` resp. `3q-1` for
`q >= 3`), and the count of cases with a mismatch before `s0` (`125`
default of `182`, `315` deep of `420`), which records that the periodicity
is genuinely only eventual. This is not
used in any proof.

### 4.3 `LIMIT-Z` status

`LIMIT-Z` (equality) remains a **CONJECTURE**. What is now proved is
`zero set ⊆ locus` for every `q, rho, k` (Corollary LIMIT-CONTAIN), which is
the direction that yields `E-FORCE`. The reverse inclusion is computed in
the range of Sec. 4.1. The obstruction to a full proof is unchanged in
kind: `L_s` has no closed form, is not translation invariant, and its
`q`-periodicity holds only eventually; the containment direction avoided
all three by using the audited independence statements at a large-`d`
instance. For `cut_g` the exact multiplier certificate is also only
computed (Block E: `cut_g` lies in the span of one tail cycle in the
scanned range); the proved exact certificate is for `cut_k`, which is a
valid separator by Lemma CUT-A-KERNEL.

## 5. `c = 3` (not started)

Nothing about `c >= 3` is claimed. Everything here is specific to the
`c = 2` normal form `S = X A`, `T = X X` of `TWO-ARC-CLASS`. After a full
`c = 2` proof, what remains is the general `c`-arc reduction: the three-arc
period relations and balance (`C3-PER`, `C3-BAL` in
[x10-o3-c2-506.md](x10-o3-c2-506.md) Sec. 5) and the analogous forcing
statement for a multiset of arcs, which is not formulated here.

## 6. Verification

[verify_506_x10_o3_limitz.py](verify_506_x10_o3_limitz.py) (standard
library only, exact integers and `Fraction`, no randomness, no floating
point in any decision; every count is asserted against a pinned table, every
block failure is fatal -- `check` raises and `main` returns nonzero unless
every block passes):

- **A** (`1120` default, `2040` deep). Theorem TAIL-CUT at the theorem's own
  instance `(G',d)`: every side condition is asserted, and
  `L_s + cut_k = 0` as a form for every case. `144` (`180` deep) of the
  cases are also checked definitionally against the `2m`-circular pair
  count `n_11(S,s+q) - n_11(T,s+q) - (n_11(S,s) - n_11(T,s))`.
- **B** (`273` cases, `714` zeros; deep `560`, `1848`). Corollary
  LIMIT-CONTAIN: `|locus| = 2^g`, every zero of `L_1..L_S0` is in the locus,
  no primitive zero, and the zero count is nonzero (non-vacuous).
- **C** (`20` instances, `216` primitive `p`; deep `78`, `1764`). Direct scan
  at every `p` of instances with no primitive `E`-system zero and no
  primitive `p` with `rot_k(P)` lag-valid, with admissibility,
  `S0 <= L-q-1` and `G >= S0+q+k` asserted. Caveat (R-O3LZ-4): `S0` is
  computed for the parameter `rho`, while the instance's own `rho` is
  `G mod q = (rho+k) mod q != rho`; the block is a valid direct
  `E-FORCE`/`ROT-CLS` scan but not a test of Sec. 3.2's instances (which the
  audit scans with `G = rho (mod q)`).
- **D**. The computed statements of Sec. 4: the locus checks and the
  stabilization index pins (per-`q` maxima and early-mismatch counts).
- **E** (`140` cases, `52` of them with `cut_g != cut_k` as forms; deep
  `336`, `114`). `cut_g` and `cut_k` both lie in the span of one full tail
  cycle `L_S0..L_{S0+q-1}` (exact rational RREF on the evaluation vectors);
  `0` failures. This is the `cut_g` certificate form of `LIMIT-Z`, COMPUTED
  in the scanned range (for `cut_k` it is already exact by Theorem
  TAIL-CUT, since one member of the cycle is `-cut_k`).
- **M** (`--mutate`, `6/6` caught). Semantic mutations of Block A, each on a
  reduced range with pins disabled: `d_below` (`d` one step below `q+k`),
  `F_shift` (`f_k` at `k+1`), `cut_k_plus1` (target `cut_{k+1}`), `k_minus1`
  (the instance at `k-1`), `sign_flip` (`L_s - cut_k` instead of
  `L_s + cut_k`), `Q_drop` (the quadratic part dropped).

Default run `OK` (`9784` checks) in about `17` s on billy-dev; `--mutate`
`OK` (`6/6` caught); `--deep` `OK` (`17915` checks) in about `75` s. Peak
memory is about `15` MB (`/proc/self/status` peak of the default run), far
below `1.5` GB.

## 7. Ledger

**Question.** Packet #506/O3, open leaf O3, exactly `eps = 1/20`,
`q ∤ m`, `c = 2`: prove `LIMIT-Z` for `rho != 0` on the `d`-free forms (a
closed form or an explicit multiplier family for `cut_g`/`cut_k`); if
proved, record `E-FORCE` by `LIMIT-REDUCTION` and `ROT-CLS-(1)` for every
`h` by `EFORCE-ROTCLS`; otherwise a correct self-contained partial proof
with exact ranges or an exact counterexample; only then `c = 3`.

**Result.** Theorem TAIL-CUT is **PROVED**: for every `q >= 2`,
`rho in [0,q)`, `k >= 1`, `D0 >= 2`, `d = qD0 >= q+k` and every
`s >= 4d+1` with `s = rho (mod q)`, `L_s(q,rho,k) = -cut_k`. This is an
explicit one-term multiplier family for `cut_k`; the proof is BRIDGE
(audited R-O3DF-1) + M-IND (audited R-O3DF-1) + `L-IND` (audited R-O3L) at
the instance `G' = s+d`, and it resolves the range obstruction of
`R-O3S-3` by choosing `d >= q+k`, which `L-IND` allows. Consequently the
limit zero set is **contained in the shift-`gcd(q,k)` locus** (Corollary
LIMIT-CONTAIN, `LIMIT-FORCE` with explicit `S0 <= 4d+q`), so **`E-FORCE` is
PROVED** at every instance with `S0 <= L-q-1`, `G >= S0+q+k` (Corollary
E-FORCE-RANGE via LIMIT-REDUCTION) and **`ROT-CLS-(1)` for every `h`** holds at the
same instances (Corollary ROT-CLS-RANGE via EFORCE-ROTCLS), including the
`h >= 2d` regime whenever `L >= S0+q+1` and `d >= q+k` (R-O3LZ-1). `LIMIT-Z` in full is **not
proved**: the reverse inclusion is COMPUTED exact (`q <= 7`, `k <= 2q`,
`s <= 6q`; deep `q <= 8`, `k <= 3q`, `s <= 8q`), and the eventual
`q`-periodicity of `L_s` is COMPUTED. `E-FORCE` for `rho != 0` at every
instance and `ROT-CLS-(1)` for `h >= 2d` at every instance stay **OPEN**;
`c = 3` is not started. **O3 stays OPEN; no leaf upgraded; milestone 2 not
complete.**

**Epistemic class.** Analytical proof: Theorem TAIL-CUT (Sec. 2.2) and its
three corollaries (Sec. 3), as exact consequences of the audited BRIDGE,
M-IND, `L-IND`, LIMIT-REDUCTION, EFORCE-ROTCLS and CUT-A-KERNEL at their
audited scope. Exact finite computations, complete for the stated ranges
only: the TAIL-CUT instances and their definitional cross-checks, the
locus-containment cases, the direct `E-FORCE`/`ROT-CLS` scans, the reverse
inclusion and the eventual periodicity. Conjecture: `LIMIT-Z` in full.
Imported audited results at their audited scope: `TWO-ARC-CLASS`,
`C2-FORM`/`C2-DEFECT`, `E-SYSTEM` (R-O3RC2-1), Lemma E-FIX, Theorem
G-DIFF-POS, `ROT-CLS-ZERO`, `ROT-CLS-11`, Lemma POS-CORR, Lemma E-RHO0,
Theorem E-FORCE-0, `MID-CLOSED-U`, `BASE-11`, Theorem E-FORCE-SPAN, Theorem
EFORCE-ROTCLS, Lemma CUT-A-KERNEL, Theorem D-IND, Lemma M-IND, Theorem
BRIDGE, Corollary TRANSFER (R-O3DF-1), Theorem E-FORCE-K, Theorem
LIMIT-REDUCTION (R-O3F) and Corollary `L-IND` (R-O3L). No general lower
bound, no Lean, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`; binary
alphabet in the defect and finite sections; `G >= L` (`h >= d`) in the
two-arc sections; exact arithmetic; `p` ranges over every binary
`q`-periodic word; primitivity only where stated. The TAIL-CUT form
identity itself needs no admissibility (it is an identity of forms); the
admissibility enters only through BRIDGE, M-IND, `L-IND` and
LIMIT-REDUCTION, each at its stated range.

**Evidence.** Secs. 2-4 and [verify_506_x10_o3_limitz.py](verify_506_x10_o3_limitz.py)
(`1120` TAIL-CUT instances with `144` definitional cross-checks, `273`
locus-containment cases with `714` zeros, `20` direct `E-FORCE`/`ROT-CLS`
instances, the reverse inclusion `16656` checks and the stabilization pins,
`6/6` semantic mutations caught; `OK` (`9784` checks) in about `17` s,
`--deep` `OK` (`17915`) in about `75` s, about `15` MB peak), and the
audited statements of the `c = 2` chain.

**Failed approaches.** (i) A closed form for `L_s`: not found; the tail
identity is proved without one. (ii) Full `LIMIT-Z` by proving the reverse
inclusion with a cut-window argument: at `k`-invariant `p` the cut
difference of `S = w+v+z` and `T = w+w` is a sum of local terms with slip
windows; the `s >= k` part reduces to a fixed window of `q`-periodic
functions, but the `s < k` overlap and the `m`-wrap slip terms were not
brought into a form I could certify in this packet, so the reverse inclusion
stays COMPUTED. (iii) All previously recorded obstructions stay in force
and were not retried: the Fourier/circulant route (`L_s` is not translation
invariant), the swap symmetry by rotation, the per-piece `d`-step proof
outside its range, the low-`E`-system route, the fixed-instance span
statement for `k` near `G`, and every failed approach in the earlier notes
and reviews.

**Recommended next packet.** (i) Prove the reverse inclusion
`locus ⊆ zero set` to complete `LIMIT-Z`: with Sec. 2 this would give
`LIMIT-Z` for every `q, rho, k`, then `E-FORCE` at every instance by
LIMIT-REDUCTION and `ROT-CLS-(1)` for every `h` by EFORCE-ROTCLS. The
computed eventual `q`-periodicity (Sec. 4.2) suggests reducing the reverse
inclusion to finitely many residues per `q`; a proof would need the exact
cut-window analysis at `k`-invariant `p`. (ii) Alternatively, remove the
condition `G >= S0+q+k` from Corollary E-FORCE-RANGE to reach the remaining
`k` near `G`. (iii) An independent audit of this note and verifier.
(iv) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3limitz-20261219`, based on
`origin/optimal-noisy` (`efa91b55`); this note, its verifier and the O3
gap-map update are committed there (signed commit, `Co-authored-by` per
AGENTS.md).

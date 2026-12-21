# O3 `c = 2`, `q ∤ m`: the short-end `E`-system is exactly a finite limit system under Lemma PERIOD (computed, not proved), `ID-CUT` is checked exactly at `q <= 20` by a degree-2 basis argument, and the `d = q` short end is verified for `q <= 10` (`q <= 11` with `--deep`) -- no proof for general `q` (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note with exact finite checks; independently audited
2026-12-21** ([x10-o3-forceshort-506-review.md](x10-o3-forceshort-506-review.md),
PASS with repairs R-O3FS-1 to R-O3FS-6 below). No Lean formalization, no
milestone completion, no leaf upgraded.
Issue #506, milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3forceshort-20261221`, based on `origin/optimal-noisy`
(`5a3706e6`). The exact verifier is
[verify_506_x10_o3_forceshort.py](verify_506_x10_o3_forceshort.py).

**Audit repair note (2026-12-21, R-O3FS-1 to R-O3FS-6).** Independently
audited in [x10-o3-forceshort-506-review.md](x10-o3-forceshort-506-review.md)
with [verify_506_x10_o3_forceshort_audit.py](verify_506_x10_o3_forceshort_audit.py)
(written from scratch, no code shared with the packet verifier: an exact
quadratic-form engine over `p_0..p_{q-1}` with a Gray-code cube search for
`S0`). Every pinned count is reproduced, including `A` `168/168/42256`, `B`
`2660/362558` (all `2660` identities equal as forms, not only at basis
points), `C` `19591/1925/55`, the `330` exact `S0` values with the pinned
digest and argmax, `E` `18,666,200`, `F` `1392/4950`, `G`, and the deep `B`
`3542/577346`, `C` `35945/3731/78`, `D` `440`. Six statements are narrowed:
R-O3FS-1 Block B checks the weight-`<= 2` basis points (complete by
BASIS-2), not the full cube, and the `42256` counter includes the 3-face
checks; R-O3FS-2 the `q = 11` entries are `--deep` only; R-O3FS-3 the
concrete instance `(13,13,66,66,60)` is not an obstruction -- the audit
computes `S0(13,1,6) = 1`, so Corollary SHORT-CLOSE decides it; R-O3FS-4
SHORT-CLOSE needs `L <= G`, `E-FORCE` is meant at non-orbit `k` (it is false
at orbit `k`: `q = 2`, `d = 2`, `G = L = 12`, `k = 2` has the primitive zeros
`10`, `01`), and Block E checks only the arithmetic side conditions;
R-O3FS-5 the `rho = 0` periodicity is E-RHO0's all-`s` circulant form
(ID-CUT-0 is only the slice `q | s`), and the unrestricted periodicity
refuted earlier (`539` of `1024` at `q = 8`) is recorded as not retried;
R-O3FS-6 the word "exactly" is conditional on PERIOD. None of the repairs
weakens a theorem or a finite count.

This packet was asked to close the short-end remainder of `E-FORCE`
(`G-k in [1,q-1]`, `q ∤ k`) -- rank 2 of the third route review
[m2-route-review3-506.md](m2-route-review3-506.md)
([audit](m2-route-review3-506-audit.md), repairs R-M2R3-1..13 in force) -- by
a new argument, or to give the exact obstruction, and to state exactly what is
proved and what remains for O3.

This packet continues the `c = 2` chain after the audited packets
[x10-o3-short-506.md](x10-o3-short-506.md)
([review](x10-o3-short-506-review.md), repairs R-O3SH-1..3),
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md)
([review](x10-o3-s0bound-506-review.md), R-O3SB-1..6),
[x10-o3-idcut-506.md](x10-o3-idcut-506.md)
([review](x10-o3-idcut-506-review.md), R-O3IC-1..3),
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
(unconditional, R-O3RC2-1), Lemma E-FIX, Theorem G-DIFF-POS, `ROT-CLS-ZERO`,
`ROT-CLS-11`, Lemma POS-CORR, Lemma E-RHO0, Theorem E-FORCE-0,
`MID-CLOSED-U`, `BASE-11`, Theorem E-FORCE-SPAN, Theorem EFORCE-ROTCLS
(R-O3R-3), Lemma CUT-A-KERNEL; Theorem D-IND, Lemma M-IND, Theorem BRIDGE,
Corollary TRANSFER (R-O3DF-1); Corollary `L-IND` (R-O3L); Theorem
LIMIT-REDUCTION (R-O3F, R-O3L); Theorem TAIL-CUT and Corollary LIMIT-CONTAIN
(R-O3LZ); Theorem LIMIT-Z is a **CONJECTURE** and only LIMIT-CONTAIN is proved
(R-O3LZ-2, R-O3IC-1); Theorem E-FORCE-K (R-O3F); Lemma S0-FREE, Theorem
S0-BOUND, Proposition REMAINDER-UNREACHABLE (R-O3S0); Theorem REFL and
Corollary SHORT-FORCE (R-O3SH-1..3).

The packet asked, in order: (1) close the short-end remainder
`G-k in [1,q-1]`, `q ∤ k`, of `E-FORCE` for `rho != 0` by a new argument (for
example a sharper `S0` bound that survives the `S0 = 1` failure, `BASE-11`'s
`s = G-d` non-vanishing extended, or a direct stratified certificate); (2) or
give the exact obstruction with a concrete instance where every known route
fails; (3) state exactly what is proved and what remains for O3.

What is obtained:

- (1) **No new proof of `E-FORCE` at the remainder.** The short end of
  `d = q` is **reduced exactly to a finite limit system**
  (Proposition FINITE-SYSTEM, Sec. 4.2): since `L_{s+q} = L_s` for every
  `s >= t` (Lemma PERIOD, **COMPUTED exact**), the infinite limit system at
  `t` is the finite system `{L_1, ..., L_{q+t-1}}`, so -- conditionally on
  `PERIOD` (computed, not proved) -- the missing bound is exactly
  `S0(q,rho,t) <= q+t-1`: with it, `E-FORCE` and `ROT-CLS-(1)` follow at
  every admissible `d = q` remainder instance (Corollary SHORT-CLOSE; its
  arithmetic side conditions are checked in Block E).
- (2) **The exact `S0` table is extended to `q <= 10`** (`q <= 11` with
  `--deep`) (Block D, exhaustive on the cube, cap `6q`): maxima
  `1,2,3,5,5,9,9,13,13,17` for `q = 2..11` (the last is `--deep`; the
  `q <= 8` values agree with the audited table of
  [x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) §2.5), and
  `S0(q,rho,t) <= q+t-1` in every case. Hence the `d = q` remainder is
  **verified** (COMPUTED exact, on the audited imports) for every
  `q <= 10` (and `q = 11` with `--deep`). Together with the audited
  Corollary SHORT-FORCE (`d >= 2q`) this verifies the whole short end for
  `q <= 10` (`q <= 11` with `--deep`).
- (3) **`ID-CUT` is checked exactly at `q <= 20`** (`q <= 22` with
  `--deep`) instead of the audited `q <= 11`, by a new elementary lemma:
  a multilinear form of degree `<= 2` is determined by its values on the
  `1 + q + q(q-1)/2` points of weight `<= 2` (Lemma BASIS-2, **PROVED**
  here). `ID-CUT` stays a **CONJECTURE** (R-O3SB-6); the finite evidence is
  strengthened, no proof is claimed.
- (4) The exact obstruction is recorded (Sec. 5): `ID-CUT` and `LIMIT-Z`
  are unproved, no bound on `S0` that closes the remainder is proved,
  `TAIL-CUT` needs `d >= q+k`, `BRIDGE` needs `k <= d-q`, the `d = q`
  junction split is locus-only, the fixed-instance span fails near `G`, and
  `LIMIT-FORCE(1)` is false. No concrete instance witnessing a failure of
  every route is established: the instance proposed in Sec. 5 is decided by
  Corollary SHORT-CLOSE once `S0(13,1,6) = 1` is computed (R-O3FS-3).
- (5) `c = 3` is **NOT STARTED**.

**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma BASIS-2: a degree-`<= 2` multilinear form is determined by its weight-`<= 2` values | **PROVED HERE** (Sec. 2.1) |
| 2 | `L_s(q,rho,k)` and `cut_t` are multilinear of degree `<= 2` in `p` | **PROVED HERE** (Sec. 2.2, from `C2-DEFECT` and Lemma E-FIX) |
| 3 | `ID-CUT(q,rho,t)`: `L_{q+rho} = -cut_t` for every `q` | **CONJECTURE** (R-O3SB-6); `rho = 0` **PROVED** (imported audited, ID-CUT-0) |
| 4 | `ID-CUT` checked completely via the weight-`<= 2` basis points (the full cube at `q <= 8`, Block A) | **COMPUTED exact**: `q <= 20` (`q <= 22` with `--deep`), every `rho`, every `t < q` (Block B) |
| 5 | Lemma PERIOD: `L_{s+q} = L_s` for every `s >= t` | **COMPUTED exact**: `q <= 12` (`q <= 14` deep), sharp at `s = t-1` (Block C) |
| 6 | Proposition FINITE-SYSTEM: under PERIOD, the infinite limit system is `{L_1,...,L_{q+t-1}}` | **PROVED HERE** (Sec. 4.2) |
| 7 | Exact `S0(q,rho,t)`, `t < q` | **COMPUTED exact**: `q <= 10` (`q <= 11` deep), maxima `1,2,3,5,5,9,9,13,13` (`17` at `q = 11` only with `--deep`) |
| 8 | `S0(q,rho,t) <= q+t-1` | **COMPUTED exact** in the same range; **OPEN** for all `q` |
| 9 | Corollary SHORT-CLOSE: `S0 <= q+t-1` gives `E-FORCE` and `ROT-CLS-(1)` at the `d = q` remainder | **PROVED HERE** (Sec. 4.3) conditional on the bound |
| 10 | Closures at the `d = q` remainder from the exact `S0` values, `q <= 10` (`q <= 11` with `--deep`) | **COMPUTED exact** on the audited imports (Sec. 4.4) |
| 11 | `E-FORCE` for `rho != 0` in general | **OPEN** (no counterexample) |
| 12 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` in general | **OPEN** |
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
`cut_t(p) := sum_c (p_c - p_{c+t})^2 = 2 sum_c p_c - 2 sum_c p_c p_{c+t}`.
The defect is `D_s := n_11(S,s) - n_11(T,s)` and `E_s := D_{s+q} - D_s`.
The limit form is

```
L_s(q,rho,k) := E_s at any instance with G = rho (mod q) and G >= s+q+k,
                (well defined by Lemma M-IND and Corollary L-IND, audited)
S0(q,rho,k)  := the least S such that no primitive p has L_s(p) = 0
                for every 1 <= s <= S,
LIMIT-FORCE(q,rho,k,S0): no primitive p has L_s(p) = 0 for every s <= S0.
```

`k` is a **non-orbit** when `q ∤ k` and `q ∤ (G-k)`. `E-FORCE` (at a
non-orbit `k`) is `Z_L` primitive-free; it implies
`ROT-CLS-(1)` for every `h` by Theorem EFORCE-ROTCLS (audited, R-O3R-3). Theorem REFL (audited) states
`D_s(G,k,p) = D_s(G,G-k,p')` for `p'_j := p_{rho-1-j mod q}`, so `E-FORCE`
and `ROT-CLS-(1)` are equivalent at `k` and `G-k` (the set equality
`Z_L(k) = Z_L(G-k)` is not claimed; only the bijection, R-O3SH-2).

The exact remainder set (R-O3S0-1, repaired form) is
`{k : G-k in [1,q-1], q ∤ k}`; `k = G-q` is an orbit because `q | (G-k)`.
At `d = q` admissibility gives `G > 5q`, hence `G >= 5q+1` and
`L >= floor(5(G+q)/6)+1 >= 5q+1`; on the remainder `k >= G-q+1 >= 4q+2`.

**Repairs in force (not reopened here).** R-O3SH-1..3, R-O3SB-1..6,
R-O3IC-1..3, R-O3S0-1..6, R-O3RZ-1..2, R-O3LZ-1..4, R-O3L-1..6, R-O3F-1..4,
R-O3DF-1, R-O3M-1..3, R-O3S-1..5, R-O3R-1..6, R-O3E-1..3, R-O3B11-1..3,
R-O3B6-1..5 ... R-O3B10-1..3, R-A1..A4, R-LF1..2, R-RC1-1..6,
R-O3RC2-1..5, R-O3RC3-1..6, R-O3R4-1..7, R-O3R5-1..6, and R-M2R3-1..13 of
the third route review. In particular: `LIMIT-FORCE(1)` is **false**
(R-O3RZ-1); `LIMIT-Z` in full is a **CONJECTURE** and only
Corollary LIMIT-CONTAIN is proved (R-O3LZ-2, R-O3IC-1); the `d = q` junction
split is locus-only (END-JUNCTION is false off locus at
`(q,k,rho,s,p) = (2,1,1,1,01)`); the fixed-instance span certificate fails
for `k` near `G` (R-O3S-5); the remainder set is the repaired one above.

## 2. Lemma BASIS-2: exact checks of degree-2 form identities

### 2.1 Lemma BASIS-2 (PROVED)

**Lemma BASIS-2.** Let `f` be a multilinear polynomial in `q` variables of
degree `<= 2`, `f(p) = c + sum_i l_i p_i + sum_{i<j} m_ij p_i p_j`. Then
`f` is determined by its values on the `1 + q + q(q-1)/2` points of weight
`<= 2` (the zero word, the unit vectors `e_i`, and `e_i + e_j`); in
particular `f = 0` identically iff `f` vanishes on all of them.

*Proof.* `f(0) = c`, `f(e_i) = c + l_i` and `f(e_i+e_j) = c + l_i + l_j +
m_ij`; these are the coefficients, read off by subtraction. `[]`

Consequently an identity between two multilinear forms of degree `<= 2` can
be verified **completely** by `1 + q + q(q-1)/2` evaluations instead of
`2^q`. This is the exact form of the "full cube" checks used throughout the
chain: no coefficient of degree `>= 3` can hide, because the forms are
degree `<= 2` by Sec. 2.2.

### 2.2 `L_s` and `cut_t` are degree `<= 2` (PROVED)

`n_11(W,s) = sum_i W_i W_{i+s}` is a quadratic form in the entries of the
length-`2m` word `W = S` or `T`, and `S = w + v + z`, `T = w + w` have
entries that are linear functions of `p` (`w_x = p_{x mod q}`,
`z_x = P_{(x+k) mod G}`). Hence `D_s` is a quadratic form in `p`, and so are
`E_s = D_{s+q} - D_s` and `L_s`. `cut_t = sum_c (p_c - p_{c+t})^2` is
quadratic. A quadratic form is multilinear of degree `<= 2`. `[]`

The verifier certifies degree `<= 2` independently at `q <= 6` (Block A: every
3-face alternating sum of `L_s` and of `cut_t` vanishes) and checks at
`q <= 8` that the basis-point check of `ID-CUT` agrees with the full-cube
check (`168` cases, `168` agreements, `42256` checks in the packet's counter:
`26972` coordinate comparisons plus `15284` 3-face sums).

## 3. ID-CUT: the exact evidence is extended to `q <= 20`

### 3.1 The statement (CONJECTURE)

**ID-CUT(q,rho,t).** For `q >= 2`, `rho in [0,q)` and `1 <= t < q`, as
quadratic forms modulo `p_i^2 - p_i`,

```
L_{q+rho}(q,rho,t) = - cut_t.
```

The all-`q` statement is a **CONJECTURE** (R-O3SB-6, restated by R-O3IC-2:
`ID-CUT` implies `LIMIT-FORCE(q,rho,t,q+rho)`, the converse is not proved).
The only proved case is `rho = 0` (Theorem ID-CUT-0, imported audited, from
Lemma E-RHO0 with R-O3SB-4).

### 3.2 Exact evidence (COMPUTED exact)

Block B checks the identity at every weight-`<= 2` point, by Lemma BASIS-2 a
complete check for each `q`: every `rho` and every `t < q`, `q <= 20`
(`--deep`: `q <= 22`).

| | cases | coordinates |
|---|---|---|
| `q <= 20` (default) | `2660` | `362558` |
| `q <= 22` (`--deep`) | `3542` | `577346` |

The engine agrees with the audited one on its range: at `q <= 8` the full
cube is checked too (Block A), and the exact `S0` maxima at `q <= 8` agree
with the audited table (Block D, asserted). This is finite evidence only;
`ID-CUT` is not proved.

## 4. The short end of `d = q`: exact finite reduction

### 4.1 Lemma PERIOD (COMPUTED exact)

**Lemma PERIOD(q,rho,t).** For `q >= 2`, `rho in [0,q)` and `1 <= t < q`,
as quadratic forms in `p`,

```
L_{s+q}(q,rho,t) = L_s(q,rho,t)      for every s >= t.
```

Block C checks it at every weight-`<= 2` point for every `s in [t, 4q]`,
`q <= 12` (`--deep` `q <= 14`): `19591` form equalities (deep `35945`).
The threshold is sharp: `L_{s+q} != L_s` occurs for `s < t` in `1925` cases
(deep `3731`), and for every `t >= 2` some `rho` has `L_{t-1+q} != L_{t-1}`
(`55` (q,t) pairs, deep `78`). At `rho = 0` the periodicity holds from `s = 1`: Lemma E-RHO0 gives
`L_s = -sum_c e_c e_{c+s}` with `e` of length `q`, which is `q`-periodic in
`s` (Theorem ID-CUT-0 is only the slice `q | s` of this; the audit verifies
the identity and the periodicity at `q <= 8`). Lemma PERIOD is
**not proved**; it is exact in the scanned range only.

### 4.2 Proposition FINITE-SYSTEM (PROVED, conditional on PERIOD for all q)

**Proposition FINITE-SYSTEM.** Assume PERIOD(q,rho,t) for all `q`, `rho` and
`t < q`. Then the common zero set of the infinite system
`{L_s : s >= 1}` equals that of the finite system `{L_1, ..., L_{q+t-1}}`.
Consequently

```
S0(q,rho,t) <= q+t-1  <=>  no primitive common zero of all L_s.
```

*Proof.* Every `s >= t` is congruent mod `q` to some `s' in [t, t+q-1]`, and
`t+q-1 <= q+t-1`, so by PERIOD the infinite system is the finite one
(including `L_1..L_{t-1}`). The equivalence is the definition of `S0`. `[]`

In particular LIMIT-Z at `(q,rho,t)` (the CONJECTURE that the limit zero set
is the shift-`gcd` locus, R-O3LZ-2/R-O3IC-1) implies `S0 <= q+t-1`, and the
primitive part of LIMIT-Z is equivalent to it.

### 4.3 Corollary SHORT-CLOSE (PROVED, conditional on the bound)

**Corollary SHORT-CLOSE.** Let `q >= 2`, `d = q`, `G = rho (mod q)`,
`G > 5q`, `L` admissible (`5m < 6L`, `L <= G`) and `k` non-orbit with
`t := G-k in [1,q-1]`. If `S0(q,rho,t) <= q+t-1`, then `E-FORCE` holds at
the instance and `ROT-CLS-(1)` holds for every `h = m-L` there.

*Proof.* `q ∤ t` and `q ∤ (G-t) = q ∤ k`, so `t` is non-orbit
(R-O3SB-5). `S0 <= q+t-1 <= 2q-2 <= 4q <= L-q-1`, and
`G >= 5q+1 >= (q+t-1)+q+t = S0+q+t`; Theorem LIMIT-REDUCTION (audited,
`d`-free) gives `E-FORCE` at parameter `t`, Theorem REFL transfers it to
`k`, Theorem EFORCE-ROTCLS gives `ROT-CLS-(1)` at `t`, and REFL transfers
it back. The arithmetic side conditions are checked exactly in Block E
(`18,666,200` checks for `q <= 200`, `t < q`, `G in [5q+1, 12q]`); the
non-orbit conditions are `q ∤ t` (`t < q`) and `q ∤ (G-t) = q ∤ k`, and the
`EFORCE-ROTCLS` condition `L-q-1 >= 1` is automatic. `[]`

The target `q+t-1` is sharper than the audited `4q` target of
[x10-o3-short-506.md](x10-o3-short-506.md) §3.3: at `(q,t,G) = (8,7,41)` the
`4q` target needs `G >= 47` and fails, while `q+t-1 = 14` needs `G >= 29` and
fits (Block E, pinned).

### 4.4 Exact S0 table and verified closures for `q <= 10` (`q <= 11` with `--deep`) (COMPUTED exact)

Block D computes the exact least `S0(q,rho,t)` (`t < q`) by exhaustive search
over the binary cube, cap `6q`, `q <= 10` (`--deep` `q <= 11`, `440` values):

| `q` | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|
| max over `rho`, `t < q` | 1 | 2 | 3 | 5 | 5 | 9 | 9 | 13 | 13 | 17 |

(`q = 2..10` in the default run; the `q = 11` column is `--deep`.) The
`q <= 8` maxima agree with the audited table (`1,2,3,5,5,9,9`,
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) §2.5). Every value satisfies
`S0 <= q+t-1` (asserted per case) and the maximum at `q = 8` is attained at
`(rho,t) = (2,5)` with `S0 = 9` (the per-`q` argmax tuple is pinned). Since
the `q <= 10` values (and `q = 11` with `--deep`) are exact,
Corollary SHORT-CLOSE applies at every remainder case for `q <= 10` (and
`q = 11` with `--deep`):
`E-FORCE` and `ROT-CLS-(1)` at the `d = q` remainder are **verified**
(COMPUTED exact, on the audited imports) for every `q <= 10` (and `q = 11`
with `--deep`). Together with
the audited Corollary SHORT-FORCE (`d >= 2q`) the whole short end is
verified for `q <= 10` (`q <= 11` with `--deep`); for general `q` the bound
`S0 <= q+t-1` is **OPEN**
(no proof of `ID-CUT`, no proof of the bound; LIMIT-Z is a conjecture).

The verifier also checks two definitional `d = q` remainder instances in the
word model (Block G): at `(q,G,L,t) = (4,21,21,3)` and `(6,32,32,5)` the
full `E`-system zero set is exactly the two constant words
(`|Z| = 2`, maximal `minperiod` `1`), and Theorem REFL is recomputed for
every `p` and every `s` on the `2m` circle (`80` word pairs).

## 5. The exact obstruction (and a proposed instance that is decided)

Every recorded route to `ID-CUT` or to a proof of the bound is unproved or
fails, in its repaired form:

- **`ID-CUT`** is unproved for general `q` (only `rho = 0` proved): the finite
  evidence is now `q <= 20` (deep `22`), still not a proof.
- **`LIMIT-Z`** in full is a CONJECTURE; only LIMIT-CONTAIN is proved
  (R-O3LZ-2, R-O3IC-1).
- **`TAIL-CUT`** needs `d >= q+k` and `s >= 4d+1`; at `d = q` and `k = t >= 1`
  the first fails for every `t` (`4950` pinned failures, Block F), and at the
  remainder the final condition `G >= s+q+k` fails for every `d` and every
  `s >= 1` (`G-q-k = t-q < 0`).
- **`BRIDGE`** needs `1 <= k <= d-q`, empty at `d = q`.
- **The `d = q` junction split** is locus-only; END-JUNCTION is false off
  locus at `(2,1,1,1,01)`.
- **`G-DIFF-POS`** is a cross-instance identity; its same-instance form is
  refuted at `(q,d,G,k) = (4,8,45,14)`, `p = 0101` (`D_{G+q}-D_G = -4`,
  `cut_A = 0`).
- **The fixed-instance span** fails near `G` (R-O3S-5: ranks `3 < 4` at
  `(4,4,21,21,19)`).
- **`LIMIT-FORCE(1)`** is false (R-O3RZ-1; recomputed at `q = 4`, `rho = 2`,
  `k = 1`, `p = 0011`: `L_1(p) = 0`).
- **`E-FORCE-K`** needs `k <= d-q`, empty at `d = q`.

**A proposed concrete instance (decided, not an obstruction).** Take
`(q,d,G,L,k) = (13,13,66,66,60)`: `m = 79`, `5m = 395 < 396 = 6L` and
`L = G`, so it is admissible; `rho = 66 mod 13 = 1`, `t = G-k = 6`,
`k mod 13 = 8`, so `k` is non-orbit. At it: `TAIL-CUT` needs
`d >= q+k = 73` (fails); `BRIDGE` needs `k <= 0` (fails); `LIMIT-REDUCTION` at
`k` needs `G >= S0+q+k`, impossible for every `S0 >= 1` (the remainder); the
`t`-route needs the exact `S0(13,1,6)`, which is not computed in this note
(the exact table stops at `q = 11`), and `ID-CUT` is unproved, so this note
supplies no bound `S0 <= q+t-1 = 18`. (Audit repair 2026-12-21, R-O3FS-3: the
independent audit verifier computes the exact `S0(13,1,6) = 1`; since
`1 <= 18`, Corollary SHORT-CLOSE decides the instance, so it does not
witness a failure of every route.)

## 6. `c = 3`

**NOT STARTED**, as instructed. After a full `c = 2` proof, what would be left
is the general `c`-arc reduction: the three-arc period relations and balance
(`C3-PER`, `C3-BAL` in [x10-o3-c2-506.md](x10-o3-c2-506.md) §5) and the
analogous forcing statement for a multiset of arcs, which is not formulated
here. Lemma BASIS-2 is not specific to `c = 2`, but Lemma PERIOD, `ID-CUT` and
every `S0` statement here are about the two-arc normal form.

## 7. Verification

[verify_506_x10_o3_forceshort.py](verify_506_x10_o3_forceshort.py) (standard
library only, exact integers, bit-mask pair counts on the `2m`-circle, no
randomness, no floating point in any decision; every count is pinned, every
block failure is fatal -- `check` raises `CheckError` and `main` returns
nonzero unless every block passes -- and `--mutate` runs ten semantic
mutation tests, each of which must be caught):

- **A** (`168` cases, `168` agreements, `42256` checks). Degree-2
  certificate (all 3-face alternating sums of `L_s` and `cut_t` vanish,
  `q <= 6`) and basis/full-cube agreement of `ID-CUT` (`q <= 8`).
- **B** (`2660` cases, `362558` coordinates; `--deep` `3542`, `577346`).
  `ID-CUT` at the weight-`<= 2` basis points, every `rho`, every `t < q`,
  `q <= 20` (`q <= 22` deep).
- **C** (`19591` form equalities, `1925` non-periodic pairs, `55` sharp
  `(q,t)`; `--deep` `35945`, `3731`, `78`). Lemma PERIOD for `s >= t` and its
  sharpness, `q <= 12` (`q <= 14` deep).
- **D** (`330` values; `--deep` `440`). The exact `S0(q,rho,t)`, maxima
  pinned per `q`, a per-`q` digest pinned, and `S0 <= q+t-1` asserted.
- **E** (`18,666,200` checks, the `4q` witness). The range arithmetic of
  Corollary SHORT-CLOSE for `q <= 200`.
- **F** (`1392` remainder-set checks, `4950` side-condition failures).
  `LIMIT-FORCE(1)` false at the witness; the remainder set form
  (R-O3S0-1); `TAIL-CUT`/`BRIDGE` fail at `d = q`; `S0(8,4,21) = 4` and
  `S0(8,5,21) = 20`.
- **G** (two pinned instances, `|Z| = 2` with maximal `minperiod` `1`;
  `80` REFL word pairs). Definitional checks in the word model.
- **M** (`--mutate`, `10/10` caught). Semantic mutations, each a wrong
  variant that is asserted and must be rejected: `ID-CUT` at `s = q`;
  `ID-CUT` against `-cut_{t+1}`; `ID-CUT` at `k+1`; periodicity at `s = t-1`;
  period `q-1`; the primitive filter dropped; `S0 <= t`; `LIMIT-FORCE(1)` at
  the witness; `TAIL-CUT` at `d = q`; the `4q` target at `G = 5q+1`.

Peak memory is `17.7` MB (`RUSAGE_CHILDREN` maxrss of a subprocess run), far
below `1.5` GB. The default run is `OK` in about `1` min (`56`-`85` s on
billy-dev), `--deep` in about `2.5` min, `--mutate` in under a second, all
well inside the `20`-minute budget. `python3
docs/research/verify_506_m2_gap_map.py` prints `OK` and
`python3 scripts/check-research-docs.py` passes.

## 8. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3
(`X9'` on the near-full band `R1`, `E16`), `c = 2`, `q ∤ m`: close the
short-end remainder of `E-FORCE` (`G-k in [1,q-1]`, `q ∤ k`, `rho != 0`) by a
new argument (a sharper `S0` bound, `BASE-11`'s `s = G-d` non-vanishing
extended, or a direct stratified certificate), or give the exact obstruction
with a concrete instance where every known route fails; then state exactly
what is proved and what remains.

**Result.** No new proof. The short end of `d = q` is **reduced exactly to a
finite limit system** conditionally on Lemma PERIOD: `L_{s+q} = L_s` for
every `s >= t` (Lemma PERIOD,
COMPUTED exact, `q <= 12`, deep `14`, sharp at `s = t-1`), so, under
`PERIOD`, the missing
input is exactly `S0(q,rho,t) <= q+t-1` (Proposition FINITE-SYSTEM, PROVED
from PERIOD), and with that bound `E-FORCE` and `ROT-CLS-(1)` follow at every
admissible `d = q` remainder instance (Corollary SHORT-CLOSE, PROVED; its
arithmetic side conditions checked). The exact `S0` table is extended to
`q <= 10` (`q <= 11` with `--deep`)
(maxima `1,2,3,5,5,9,9,13,13,17`, the last `--deep`; every value
`<= q+t-1`), which verifies the
remainder for `q <= 10` (and `q = 11` with `--deep`). `ID-CUT` stays a
CONJECTURE, with the new exact
evidence `q <= 20` (deep `22`) obtained from Lemma BASIS-2 (PROVED: a
degree-`<= 2` multilinear form is determined by its weight-`<= 2` values).
`LIMIT-Z` stays a CONJECTURE. `c = 3` is NOT STARTED. **O3 stays OPEN; no
leaf upgraded; milestone 2 not complete.**

**Epistemic class.** Analytical proofs: Lemma BASIS-2 and the degree-`<= 2`
statement (Secs. 2.1-2.2), Proposition FINITE-SYSTEM (Sec. 4.2), Corollary
SHORT-CLOSE (Sec. 4.3, conditional on the unproved bound). Exact finite
computations, complete for the stated ranges only: Blocks A-G (the identity
`q <= 20`/`22`, periodicity `q <= 12`/`14`, the `S0` table `q <= 10`/`11`,
the range arithmetic `q <= 200`). Conjectures: `ID-CUT`, `LIMIT-Z`,
`PERIOD` for all `q`, `S0 <= q+t-1` for all `q`. Imported audited results at
their audited scope: `TWO-ARC-CLASS`, `C2-FORM`, `C2-DEFECT`, `E-SYSTEM`,
Lemma E-FIX, Lemma E-RHO0, Theorem E-FORCE-0, Theorem EFORCE-ROTCLS
(R-O3R-3), Lemma CUT-A-KERNEL, Theorem M-IND, Corollary `L-IND`, Theorem
LIMIT-REDUCTION, Theorem TAIL-CUT, Corollary LIMIT-CONTAIN, Theorem REFL,
Corollary SHORT-FORCE. No Lean, no general lower bound, no milestone
completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`;
binary alphabet in the defect and finite sections; `G >= L` (`h >= d`) in
the two-arc sections; `G = rho (mod q)`; exact arithmetic; `p` ranges over
every binary `q`-periodic word; primitivity and non-orbit only where
stated.

**Evidence.** Secs. 2-4 and
[verify_506_x10_o3_forceshort.py](verify_506_x10_o3_forceshort.py)
(`42256` degree/basis checks, `362558`/`577346` identity coordinates,
`19591`/`35945` periodicity equalities, `330`/`440` exact `S0` values,
`18,666,200` range checks, `1392` remainder-set checks, `4950`
side-condition failures, the definitional instances, `10/10` semantic
mutations caught; default, `--deep` and `--mutate` all `OK`), plus the
audited statements of the `c = 2` chain listed in Sec. 1.

**Failed approaches.** (i) Proving `ID-CUT` from the `d = q` junction split:
locus-only, not retried. (ii) `TAIL-CUT`/`BRIDGE` at `d = q`: their exact
hypotheses fail. (iii) The same-instance `G-DIFF-POS` form: refuted. (iv)
The fixed-instance span certificate near `G`: fails (R-O3S-5). (v)
`LIMIT-FORCE(1)`: false (R-O3RZ-1). (vi) A bound on `S0` in terms of `G`:
cannot close the remainder (R-O3SH-1, R-O3S0). (vii) Plain reversal without
the reflected word: refuted (R-O3S0-3); the correct map is REFL. (viii)
Every earlier recorded obstruction stays in force and was not retried: no
closed form for `L_s`, the Fourier/circulant route, the per-piece `d`-step
proof, the low-`E`-system route, the strong zero-set containment, the plain
certificate at `(4,4,27,25,26)`, the set equality `Z_L(k) = Z_L(G-k)`, the
word-rotation reduction, and the ideal-membership route (R-O3ZG). (ix) The
unrestricted periodicity `L_{s+q} = L_s` stays refuted (the `539` of `1024`
count at `q = 8`, [x10-o3-limit-506.md](x10-o3-limit-506.md) §4): Lemma
PERIOD is the restricted statement `s >= t` with `t < q`, not a retry of the
refuted unrestricted one.

**Recommended next packet.** (i) Prove `L_{s+q} = L_s` for `s >= t` (Lemma
PERIOD) -- it is a statement about the `q`-shift of the defect at the limit,
so it is an `E-ID`-type identity. (ii) Prove `ID-CUT` for all `q`, or the
bound `S0(q,rho,t) <= q+t-1` directly; either closes the `d = q` short end.
(iii) An independent audit of this note and verifier. (iv) Only then
`c = 3`.

**Branch and commit.** `research/506-s50-o3forceshort-20261221`, based on
`origin/optimal-noisy` (`5a3706e6`); this note, its verifier and the O3
gap-map update are committed there (signed commit, `Co-authored-by` per
AGENTS.md).

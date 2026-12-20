# O3 `c = 2`, `q ∤ m`: the exact identity `L_{q+rho} = -cut_t` is COMPUTED -- its proof would close `d = q` at the short-end remainder; the `rho = 0` case is PROVED, the general case is OPEN (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; independently audited
2026-12-20** ([x10-o3-s0bound-506-review.md](x10-o3-s0bound-506-review.md),
PASS with repairs R-O3SB-1 to R-O3SB-6 below). No Lean formalization, no
milestone completion, no leaf upgraded.
Issue #506, milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3s0bound-20261220`, based on `origin/optimal-noisy`
(`18b789ba`). The exact verifier is
[verify_506_x10_o3_s0bound.py](verify_506_x10_o3_s0bound.py); the independent
audit verifier is
[verify_506_x10_o3_s0bound_audit.py](verify_506_x10_o3_s0bound_audit.py).

**Audit repair note (2026-12-20, R-O3SB-1 to R-O3SB-6).** Independently
audited in [x10-o3-s0bound-506-review.md](x10-o3-s0bound-506-review.md) with
[verify_506_x10_o3_s0bound_audit.py](verify_506_x10_o3_s0bound_audit.py)
(written from scratch, no code shared with the packet verifier; exact integer
convolution engine; `OK` in about `25` s default, about `70` s with
`--deep`, `12/12` semantic mutations caught, `17.8` MB peak). Every computed
count is reproduced exactly (`240`/`59384` and `440`/`376824` identity
coordinates, the `rho = 0` slice at `s = q,2q,3q,4q`, `1400` lags with `260`
hits, `112`/`168` exact `S0` values with the maxima `1,2,3,5,5,9,9`, the
`18,666,200` range checks), the `168` exact `S0` values agree case by case
with the packet's table, and Lemma E-RHO0 is rechecked at its instance scope
(`1440` forms). Six statements are narrowed or completed:
R-O3SB-1 Theorem D-Q-COND is narrowed to `min(k,G-k) <= q-1` (the proof
needs `t := G-k in [1,q-1]`; for general non-orbit `k` that fails, exact
witness `(q,d,G,L,k) = (8,8,44,44,21)` with `S0 = 20`, where neither the
direct nor the `t`-route satisfies the reduction condition);
R-O3SB-2 the exact `S0` values are not pinned per case by the packet
verifier (only the count and the maxima are);
R-O3SB-3 the `E` range-check total is printed, not asserted;
R-O3SB-4 the `rho = 0` proof's explicit `s <= L-q` range is extended to every
`s >= 1` with `q | s` (choose `L = G` large enough; `L_s` is `(G,d)`-free);
R-O3SB-5 the non-orbit side condition for the reduction parameter `t` is
recorded; R-O3SB-6 ID-CUT is labelled a CONJECTURE at its statement.
None of the repairs weakens a theorem or a finite count.

This packet continues the `c = 2` chain after the audited packets
[x10-o3-short-506.md](x10-o3-short-506.md)
([review](x10-o3-short-506-review.md), repairs R-O3SH-1..3),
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
[x10-o3-base8-506.md](x10-o3-base8-506.md) (`ROT-CLS-(1)` chain
[x10-o3-rotcls5-506.md](x10-o3-rotcls5-506.md)) and their reviews.
**All repairs stay in force.** The audited statements are used only at their
audited scope: `TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, `E-SYSTEM`,
Lemma E-FIX, Lemma E-RHO0, Theorem E-FORCE-0, Theorem EFORCE-ROTCLS,
Lemma CUT-A-KERNEL, Theorem G-DIFF-POS, Theorem D-IND, Lemma M-IND,
Corollary `L-IND`, Theorem LIMIT-REDUCTION, Theorem TAIL-CUT,
Corollary LIMIT-CONTAIN, Theorem LIMIT-Z and Theorem REFL.

The packet asked, in order: (1) prove `S0(q,rho,t) <= 4q` for `t < q` (or
any bound fitting `L-q-1` at the minimal `L`) to close `d = q`; (2) if
proved, combine with LIMIT-Z / LIMIT-REDUCTION and state the closed
`E-FORCE` / `ROT-CLS-(1)` range; (3) otherwise the strongest partial result
with exact ranges; (4) only then `c = 3`.

What is obtained:

- (1) **A new exact separator identity, COMPUTED:** for `t < q`,
  `L_{q+rho}(q,rho,t) = -cut_t` as quadratic forms, for every `rho` and every
  `t in [1,q)`, `q <= 9` (`q <= 11` with `--deep`, Block A). A proof of it
  would give `S0(q,rho,t) <= q+rho <= 2q-1 < 4q`, i.e. exactly the requested
  bound.
- (1') **The `rho = 0` case is PROVED** (Sec. 2.3, from the audited Lemma
  E-RHO0). The general case is **OPEN**: the exact obstruction is Sec. 3.
- (1'') **Conditional closure of the short-end remainder of `d = q`:**
  assuming the identity for every `q`, Theorem REFL, Theorem LIMIT-REDUCTION
  and Theorem EFORCE-ROTCLS give `E-FORCE` and `ROT-CLS-(1)` (every `h`) at
  **every admissible `d = q` instance with non-orbit `k` and
  `min(k,G-k) <= q-1`** (the remainder `G-k in [1,q-1]` or its REFL image),
  with every side condition checked (Sec. 2.2). General `k` is not covered
  (R-O3SB-1). The exact `S0` values (COMPUTED) reproduce the maxima
  `1,2,3,5,5,9,9` for `q = 2..8` (Sec. 2.5); they unconditionally verify the
  remainder of `d = q` for `q <= 8`, not in general and not for every `k`.
- (2) With `d = q` closed, the remaining `c = 2` open part is `d >= 2q` at
  `ROT-CLS-(1)`'s `h >= 2d` (already covered at the short end by SHORT-FORCE
  for `D0 >= 2`) and the leaves outside this packet; `E-FORCE` for
  `rho != 0` at `d = q` is exactly what the conditional theorem settles.
- (3) `c = 3` is **NOT STARTED**; Sec. 5 states exactly what would be left.

**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `L_{q+rho}(q,rho,t) = -cut_t` for every `rho`, `1 <= t < q` | **COMPUTED exact** (Block A: `q <= 9`, `--deep` `q <= 11`) |
| 2 | The same identity at `rho = 0` for every `s = 0 (mod q)` | **PROVED HERE** (Sec. 2.3, from the audited Lemma E-RHO0) |
| 3 | The exact hit set `{s in [1,4q] : L_s = -cut_t}` | **COMPUTED exact** (Block C, `q <= 6`) |
| 4 | Exact `S0(q,rho,t)` for `t < q` | **COMPUTED exact** (Block D, `q <= 7`, `--deep` `q <= 8`); maxima `1,2,3,5,5,9,9` |
| 5 | `S0(q,rho,t) <= q+rho <= 2q-1` for all `q` | **CONDITIONAL** on item 1 for all `q` (not proved) |
| 6 | `E-FORCE` and `ROT-CLS-(1)` (every `h`) at every admissible `d = q` instance with non-orbit `k` and `min(k,G-k) <= q-1` | **CONDITIONAL** on item 1 for all `q` (Sec. 2.2; every side condition checked; general `k` is not covered, R-O3SB-1) |
| 7 | `d = q`, `E-FORCE` at the scanned `q <= 8` in the remainder (reduction at `t = G-k`) | **COMPUTED exact** from Block D (not a proof for all `q`; outside the remainder the reduction condition need not hold, R-O3SB-1) |
| 8 | A proof of item 1 | **OPEN**; exact obstruction in Sec. 3 |
| 9 | `E-FORCE` for `rho != 0` in general | **OPEN** |
| 10 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` in general | **OPEN** |
| 11 | `c = 3` | **NOT STARTED** |
| 12 | O3 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with `S = X A`,
`T = X X` (Lemma `C2-FORM`, audited): `m` with `5m < 6L`, `d in [1,m)`,
`G = m-d`, `r = m mod d`, `u = w[:d] in {0,1}^d`,
`w = u^{floor(m/d)} u[:r]` the length-`m` prefix of the `d`-periodic word
`p = u^infty` (R-RC1-1), `q` the minimal period of `u` (so `q | d`),
`P = w[:G]`, `v = w[G:m]`, `z = rot_k(P)`, `S = w+v+z`, `T = w+w`,
`h := m-L`. In the regime `G >= L` one has `h >= d`.

Write `d = q D0`, `G = q T + rho` with `0 <= rho < q`,
`Delta_a := p_{a+rho} - p_a`, `F(a) := p_{a+k} - p_a`,
`H(a) := p_{a+k-rho} - p_a` and `cut_t(p) := sum_c (p_c - p_{c+t})^2`.
The defect is `D_s := n_11(S,s) - n_11(T,s)` and
`E_s := D_{s+q} - D_s`. The limit form is

```
L_s(q,rho,k) := E_s at any instance with G = rho (mod q) and G >= s+q+k,
                (well defined by Lemma M-IND and Corollary L-IND, audited)
S0(q,rho,k)  := the least S such that no primitive p has L_s(p) = 0
                for every 1 <= s <= S,
LIMIT-FORCE(q,rho,k,S0): no primitive p has L_s(p) = 0 for every s <= S0.
```

`k` is a **non-orbit** when `q ∤ k` and `q ∤ (G-k)`. `E-FORCE` is `Z_L`
primitive-free; it implies `ROT-CLS-(1)` for every `h` by Theorem
EFORCE-ROTCLS (audited). Theorem REFL (audited) states
`D_s(G,k,p) = D_s(G,G-k,p')` for `p'_j := p_{rho-1-j mod q}`, so
`E-FORCE` and `ROT-CLS-(1)` are equivalent at `k` and `G-k`.

## 2. The identity `L_{q+rho} = -cut_t`

### 2.1 Statement (COMPUTED exact)

**ID-CUT(q,rho,t).** For `q >= 2`, `rho in [0,q)` and `1 <= t < q`, as
quadratic forms modulo `p_i^2 - p_i`,

```
L_{q+rho}(q,rho,t) = - cut_t.
```

The all-`q` statement is a **CONJECTURE** (R-O3SB-6): only the finite range
below is computed, and only `rho = 0` is proved. Equivalently
`LIMIT-FORCE(q,rho,t,q+rho)` holds: at a primitive `p`,
`cut_t(p) = 0` would make `t` a period of `p` (Lemma CUT-A-KERNEL, audited),
so `minperiod(p) | gcd(q,t) < q` since `q ∤ t`, a contradiction.

**Evidence.** Block A of [verify_506_x10_o3_s0bound.py](verify_506_x10_o3_s0bound.py)
checks the identity for every `rho` and every `t < q` at `q = 2..9`
(`240` cases, `59384` coordinates) and `q = 2..11` with `--deep`
(`440` cases, `376824` coordinates), each coordinate an exact integer
equality of the two evaluation vectors on the full binary cube. A
multilinear form vanishing on the cube is zero, so this is an exact check
of the form identity in the stated range. It is **not** a proof for all `q`.

### 2.2 Conditional closure of the short-end remainder of `d = q` (CONDITIONAL)

**Theorem D-Q-COND (conditional on ID-CUT for every q).** Assume
ID-CUT(q,rho,t) for every `q >= 2`, `rho in [0,q)`, `1 <= t < q`. Let a
`c = 2` instance be admissible (`5m < 6L`, `L <= G`) with `d = q`, `G = rho
(mod q)` and `k` non-orbit with `min(k,G-k) <= q-1`. Then `E-FORCE` holds at
the instance, and `ROT-CLS-(1)` holds for every `h = m-L` there.

*Proof.* If `G-k` is not in `[1,q-1]` then `k in [1,q-1]`; apply the argument
below to the parameter `k' := G-k` (whose complement is `k in [1,q-1]`, and
which is non-orbit because `q ∤ k` and `q ∤ (G-k)`) and transfer both
conclusions back to `k` by Theorem REFL. So assume `t := G-k in [1,q-1]`
(the remainder); then `q ∤ t` (`k` non-orbit) and `q ∤ (G-t) = q ∤ k`, so `t`
is non-orbit for LIMIT-REDUCTION (R-O3SB-5). ID-CUT gives
`LIMIT-FORCE(q,rho,t,S0)` with `S0 <= q+rho <= 2q-1`.
Admissibility with `d = q` gives `G > 5q` (`5(G+q) < 6L <= 6G`), hence
`G >= 5q+1`, `L > 5(G+q)/6 > 5q`, hence `L >= 5q+1`; then
`L-q-1 >= 4q >= S0` and `G >= 5q+1 >= 3q+t-1 >= S0+q+t`. Theorem
LIMIT-REDUCTION (audited, `d`-free) gives `E-FORCE` at parameter `t`. Theorem
REFL transfers it to parameter `k`. Theorem EFORCE-ROTCLS gives
`ROT-CLS-(1)` at parameter `t`, and Theorem REFL transfers it to `k`
(lag validity is `D_s = 0` for every `1 <= s < L`, and `p -> p'` preserves
`minperiod`). Every side condition is checked. `[]`

The hypothesis `min(k,G-k) <= q-1` cannot be dropped from this proof: at
`(q,d,G,L,k) = (8,8,44,44,21)` (admissible, non-orbit) one has
`t = G-k = 23 >= q`, `S0(q,rho,k) = 20` (computed), `G = 44 < 49 =
S0+q+k` and `G < S0+q+t = 51`, so neither the direct reduction at `k` nor the
reduction at `t` followed by REFL applies (R-O3SB-1).

Block E of the verifier checks the range arithmetic exactly: for every
`q <= 200`, `t < q` and `G in [5q+1, 12q]`, `S0 = 2q-1` satisfies
`S0 <= L_min-q-1` and `G >= S0+q+t` at the minimal admissible
`L_min = floor(5m/6)+1 <= G` (`18,666,200` checks). It also pins the exact
witness `(q,t,4q+q+t,G) = (8,7,47,41)` showing that the weaker bound
`S0 <= 4q` does **not** close every admissible instance by itself (at
`G = 5q+1 = 41` one needs `G >= 4q+q+t = 47`); this is the `G >= 5q+t`
condition of [x10-o3-short-506.md](x10-o3-short-506.md) Sec. 3.3, and the
sharper `2q-1` removes it.

### 2.3 The `rho = 0` case (PROVED)

**Theorem ID-CUT-0 (PROVED).** Let `rho = 0`. Then for every `q >= 2`,
`k >= 1` and every `s >= 1` with `q | s`,

```
L_s(q,0,k) = - cut_k.
```

*Proof.* At `rho = 0` one has `H(a) = p_{a+k} - p_a = F(a)`, so the defect
`e_t = z_t - P_t` equals `F(t)` for every `t in [0,G)` (Lemma E-FIX,
audited), and `e` is `q`-periodic. Lemma E-RHO0 (audited) gives
`L_s = - sum_{c<q} e_c e_{(c+s) mod q}` for every `1 <= s <= L-q` (in the
admissible regime `L >= 5q+1`, every `s <= 3q` satisfies `s <= L-q`; for an
arbitrary fixed `s` choose `G >= max(s+q+k, 5q+1)` and `L = G`, admissible
because `G > 5q`, so `s <= L-q` holds and `L_s` is unchanged by M-IND and
L-IND: R-O3SB-4). For
`s = 0 (mod q)`, `e_{(c+s) mod q} = e_c`, so
`L_s = - sum_c e_c^2 = - sum_c (p_{c+k}-p_c)^2 = -cut_k`. `[]`

The audited Theorem E-FORCE-0 already closes `rho = 0` in the actual
algorithmic chain; this theorem is the `rho = 0` slice of ID-CUT and shows
the shape of the identity. Block B checks it exactly at `s = q, 2q, 3q` for
`q <= 8`, `t < q` (`84` cases, `9228` coordinates); the audit verifier adds
`s = 4q` and rechecks Lemma E-RHO0 itself at its instance scope.

### 2.4 The exact hit set (COMPUTED exact)

Block C scans every `q <= 6`, every `rho`, every `t < q` and every
`s in [1,4q]` (`1400` lags, `62592` coordinates) and checks that

```
L_s = -cut_t   <=>   [s = rho (mod q) and s >= q+rho]
                     or [rho >= 1 and t <= rho and s = rho],
```

with `260` hits and `0` exceptions. So the identity of Sec. 2.1 is not an
isolated coincidence at `s = q+rho`: once `s` reaches `q+rho` in the class
`rho` it persists for the whole scanned window, and there is one earlier
hit at `s = rho` when `t <= rho`. This is COMPUTED for `q <= 6` only.

### 2.5 Exact `S0` values (COMPUTED exact)

Block D computes the least `S` with no primitive common zero of
`L_1..L_S` (`S` capped at `4q`) for every `rho` and every `t < q`: `q <= 7`
(`112` values) and `q <= 8` with `--deep` (`168` values), with maxima

```
q       2  3  4  5  6  7  8
max S0  1  2  3  5  5  9  9
```

(the same maxima as in [x10-o3-short-506.md](x10-o3-short-506.md) Sec. 3.3,
recomputed by the bit-mask engine). Since `S0(q,rho,t) <= q+rho <= 2q-1` in
every computed case (the audit verifier asserts it) and `G >= 5q+1` at
`d = q`, the reduction condition `G >= S0+q+t` and `S0 <= L-q-1` both hold at
the remainder, so these values verify `E-FORCE` at the remainder for
`q <= 8`; they do not prove it for all `q` and say nothing about
non-remainder `k` (R-O3SB-1). ID-CUT for all `q` would give the uniform
bound `2q-1`.

## 3. Why the general case is open: the exact obstruction

The available separators do not reach `s = q+rho`.

- **The `d = q` junction split is locus-only.** Theorem DEFECT-LOCUS
  (audited) splits `D_s = L1(s) + L2(s)` at `d = q` only for a locus word
  `p`: the structure of `b` used in its proof (`b_j = 0` in the middle run)
  needs `k`-invariance. Off the locus `b` has three non-trivial runs, and
  Lemma END-JUNCTION is false there (its pinned off-locus witness is
  `(q,k,rho,s,p) = (2,1,1,1,01)` in [x10-o3-revz-506.md](x10-o3-revz-506.md)
  Sec. 2.3). No identity `L_s = -cut_t` follows from the junction analysis
  alone.
- **TAIL-CUT cannot be applied at `s = q+rho`.** Theorem TAIL-CUT
  (audited R-O3LZ) needs `d >= q+k` and `s >= 4d+1`. At `d = q`,
  `k = t >= 1`, so `d >= q+k` fails; at `d = 2q` it needs `s >= 8q+1`,
  while `q+rho <= 2q-1`. This is exactly the gap recorded in
  [x10-o3-short-506.md](x10-o3-short-506.md) Sec. 3.3.
- **BRIDGE cannot be applied at `d = q`.** Theorem BRIDGE (audited
  R-O3DF-1) needs `1 <= k <= d-q`; at `d = q` this is `k <= 0`, false for
  `t >= 1`.
- **`G-DIFF-POS` is a cross-instance identity.** It compares `D` at lag `G`
  of the instance `G+q` with `D` at lag `G-q` of the instance `G`; the
  same-instance form `D_{G+q} - D_G` is refuted exactly at
  `(q,d,G,k) = (4,8,45,14)`, `p = 0101` (R-O3M-1). It does not give
  `E_s = D_{s+q}-D_s` for a small `s`.
- **The fixed-instance span certificate is false for `k` near `G`.**
  R-O3S-5 ([x10-o3-span-506.md](x10-o3-span-506.md) Sec. 2: rank `3 < 4` at
  `(q,d,G,L,k) = (4,4,21,21,19)`), so a proof cannot be a linear-span
  certificate at the instance.
- **No closed form for `L_s`.** `L_s` is not translation invariant
  (R-O3L-6) and `L_{s+q} != L_s` in general (the `539` of `1024`
  comparisons at `q = 8`, [x10-o3-limit-506.md](x10-o3-limit-506.md) Sec. 4),
  so the circulant argument of Theorem E-FORCE-0 does not extend to
  `rho != 0`.

What a proof of ID-CUT needs is one of: a general-`p` version of the `d = q`
junction split, or a uniform (in `q`) explicit multiplier family
`-cut_t in (L_1,...,L_{q+rho}) + (p_i^2 - p_i)`. Neither is obtained here.
The identity itself is exact in the scanned range and is the strongest
partial result of this packet.

## 4. What remains

1. Prove ID-CUT for all `q` (finite evidence: `q <= 11`). Then Theorem
   D-Q-COND closes `E-FORCE` and `ROT-CLS-(1)` at the short-end remainder of
   `d = q` (and its REFL image `k <= q-1`), and that remainder of
   [x10-o3-s0-506.md](x10-o3-s0-506.md) Sec. 2.3 is settled. The middle range
   of `k` at `d = q` stays OPEN (R-O3SB-1).
2. Alternatively prove a uniform span certificate `cut_t in
   (L_s : s <= 4q) + (p_i^2 - p_i)`; the identity is the stronger
   one-term form.
3. `E-FORCE` for `rho != 0` at `d >= 2q` and `ROT-CLS-(1)` for `h >= 2d`
   outside the short-end range stay OPEN (SHORT-FORCE covers `D0 >= 2`).

## 5. `c = 3` (NOT STARTED)

Not started, as instructed. After a full `c = 2` proof, what would be left
is the general `c`-arc reduction: the three-arc period relations and
balance (`C3-PER`, `C3-BAL` in [x10-o3-c2-506.md](x10-o3-c2-506.md) Sec. 5)
and the analogous forcing statement for a multiset of arcs, which is not
formulated here. Theorem REFL is specific to the two-arc normal form and
ID-CUT says nothing about `c >= 3`.

## 6. Verification

[verify_506_x10_o3_s0bound.py](verify_506_x10_o3_s0bound.py) (standard
library only, exact integers, bit-mask pair counts on the `2m`-circle, no
randomness, no floating point in any decision; the A-D and M counts are
pinned, every block failure is fatal -- `check` raises `CheckError` and
`main` returns nonzero unless every block passes -- and `--mutate` runs
eight semantic mutation tests, each of which must be caught; R-O3SB-2: the
exact `S0` values are NOT pinned per case, only their count and maxima;
R-O3SB-3: the `E` range-check total is printed, not asserted. The independent
audit verifier
[verify_506_x10_o3_s0bound_audit.py](verify_506_x10_o3_s0bound_audit.py)
pins both):

- **A** (`240` cases, `59384` coordinates; `--deep` `440`, `376824`). ID-CUT
  for every `rho`, `t < q`, `q <= 9` (`q <= 11` deep), on the full cube.
- **B** (`84` cases, `9228` coordinates). Theorem ID-CUT-0 at `s = q,2q,3q`,
  `q <= 8`, `t < q`.
- **C** (`1400` lags, `62592` coordinates, `260` hits). The exact hit set,
  `q <= 6`, `s <= 4q`.
- **D** (`112` values, maxima `(1,2,3,5,5,9)`; `--deep` `168`, maxima
  `(1,2,3,5,5,9,9)`). The exact `S0(q,rho,t)`; only the count and the maxima
  are pinned in `main` (R-O3SB-2).
- **E** (`18,666,200` checks, witness `(8,7,47,41)`). The range arithmetic
  of Theorem D-Q-COND for `q <= 200`, `t < q`, `G in [5q+1,12q]`, and the
  exact `4q` witness. The total is printed, not asserted by this verifier
  (R-O3SB-3).
- **M** (`--mutate`, `8/8` caught). Semantic mutations, each asserting a
  wrong conclusion that the verifier must reject: `s = q` instead of
  `q+rho` (`q=7,rho=3,t=5`); `cut_1` instead of `cut_t`
  (`q=5,rho=1,t=2,s=6`); `L` at `k+1` (`q=4,rho=1,t=1,s=5`); the primitive
  filter dropped (the constant words are common zeros at every `S`); the
  hit predicate with `s > q+rho` (`q=5,rho=1,t=3`); the `E`-difference
  backwards (`q=4,rho=1,t=1,s=6`); the `rho = 0` case at `s = q-1`
  (`q=6,t=2`); and the range claim `S0 <= 4q` at `G = 5q+1` (`q=8,t=7`).

Default run `OK` in about `38` s; `--deep` `OK` in about `54` s;
`--mutate` `OK` (`8/8` caught). Peak memory is `15` MB
(`RUSAGE_CHILDREN` maxrss of a subprocess run), far below `1.5` GB.

## 7. Ledger

**Question.** #506/O3, open leaf O3, exactly `eps = 1/20`, `q ∤ m`,
`c = 2`, `q not dividing m`: prove `S0(q,rho,t) <= 4q` for `t < q` (or any
bound fitting `L-q-1` at the minimal `L`) to close `d = q`, then combine with
LIMIT-Z / LIMIT-REDUCTION and state the closed range; otherwise the
strongest partial result; only then `c = 3`.

**Result.** The identity `L_{q+rho}(q,rho,t) = -cut_t` is **COMPUTED
exact** for every `rho` and every `t < q`, `q <= 9` (`q <= 11` with
`--deep`); its `rho = 0` case is **PROVED** from the audited Lemma E-RHO0.
If it holds for every `q`, then `S0 <= q+rho <= 2q-1`, and Theorem REFL +
LIMIT-REDUCTION + EFORCE-ROTCLS close `E-FORCE` and `ROT-CLS-(1)` (every
`h`) at every admissible `d = q` instance with non-orbit `k` and
`min(k,G-k) <= q-1` (Theorem D-Q-COND; every side condition checked exactly,
Block E; the general `k` is not covered, R-O3SB-1). The exact hit set
and `S0` values are computed (`S0` maxima `1,2,3,5,5,9,9` for `q = 2..8`).
The general identity is **OPEN**; the exact obstruction is that the junction
split is locus-only, TAIL-CUT needs `d >= q+k`, BRIDGE needs `k <= d-q`,
`G-DIFF-POS` is cross-instance, and the fixed-instance span fails near `G`.
`c = 3` is not started. **O3 stays OPEN; no leaf upgraded; milestone 2 not
complete.**

**Epistemic class.** Analytical proof: Theorem ID-CUT-0 (Sec. 2.3, from the
audited Lemma E-RHO0 at its audited scope) and Theorem D-Q-COND as a
conditional consequence of the audited REFL, LIMIT-REDUCTION and
EFORCE-ROTCLS plus the unproved ID-CUT. Exact finite computations, complete
for the stated ranges only: Blocks A-E (the identity `q <= 11`, the hit set
`q <= 6`, the `S0` table `q <= 8`, the range arithmetic `q <= 200`).
Conjecture: ID-CUT for all `q` (equivalently `LIMIT-FORCE(q,rho,t,q+rho)`).
Imported audited results at their audited scope: `TWO-ARC-CLASS`,
`C2-FORM`, `C2-DEFECT`, `E-SYSTEM`, Lemma E-FIX, Lemma E-RHO0, Theorem
E-FORCE-0, Theorem EFORCE-ROTCLS, Lemma CUT-A-KERNEL, Theorem G-DIFF-POS,
Theorem D-IND, Lemma M-IND, Corollary `L-IND`, Theorem LIMIT-REDUCTION,
Theorem TAIL-CUT, Corollary LIMIT-CONTAIN, Theorem LIMIT-Z and Theorem
REFL. No Lean, no general lower bound, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`;
binary alphabet in the defect and finite sections; `G >= L` (`h >= d`) in
the two-arc sections; `G = rho (mod q)`; exact arithmetic; `p` ranges over
every binary `q`-periodic word; primitivity and non-orbit only where
stated. Theorem ID-CUT-0 is a statement about the limit forms; admissibility
enters only through LIMIT-REDUCTION and EFORCE-ROTCLS in Theorem D-Q-COND.

**Evidence.** Secs. 2-3 and [verify_506_x10_o3_s0bound.py](verify_506_x10_o3_s0bound.py)
(`59384`/`376824` identity coordinates, `9228` `rho = 0` coordinates,
`1400` lags with `260` hits, `112`/`168` exact `S0` values, `18,666,200`
range checks, the `4q` witness, `8/8` semantic mutations caught; `OK`
default, `--deep`, `--mutate`), the independent audit
[x10-o3-s0bound-506-review.md](x10-o3-s0bound-506-review.md) with
[verify_506_x10_o3_s0bound_audit.py](verify_506_x10_o3_s0bound_audit.py)
(`OK` in about `33` s default, about `80` s with `--deep`, `12/12` semantic
mutations caught, `16.3` MB peak), plus the audited statements of the
`c = 2` chain.

**Failed approaches.** (i) Proving ID-CUT from the `d = q` junction split
of [x10-o3-revz-506.md](x10-o3-revz-506.md): the split is proved only at
locus words (the off-locus end junction is false), not retried here beyond
recording it. (ii) TAIL-CUT at `d = q` and BRIDGE at `d = q`: their exact
hypotheses fail (`d >= q+k`, `k <= d-q`). (iii) Rotating the word to reduce
`rho` to `0`: the naive equivariance is not an exact identity and is not
used. (iv) All previously recorded obstructions stay in force and were not
retried: no closed form for `L_s`, the Fourier/circulant route, the
per-piece `d`-step proof outside its range, the fixed-instance span near
`G`, the strong zero-set containment, the plain certificate at
`(4,4,27,25,26)`, the set equality `Z_L(k) = Z_L(G-k)` (the bijection REFL
is proved, the set equality only computed), and every failed approach in
the earlier notes and reviews.

**Recommended next packet.** (i) Prove ID-CUT for all `q`: a general-`p`
junction analysis at `d = q`, or a uniform ideal membership
`-cut_t in (L_1,...,L_{q+rho}) + (p_i^2 - p_i)`. (ii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3s0bound-20261220`, based on
`origin/optimal-noisy` (`18b789ba`); this note, its verifier and the O3
gap-map update are committed there (signed commit, `Co-authored-by` per
AGENTS.md).

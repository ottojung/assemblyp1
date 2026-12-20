# O3 `c = 2`, `q ∤ m`: the `k <-> G-k` bijection of zero sets is PROVED by an explicit reflection, and `E-FORCE` holds at the short end for every `d >= 2q` (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; independently audited
2026-12-20** ([x10-o3-short-506-review.md](x10-o3-short-506-review.md), PASS
with repairs R-O3SH-1 to R-O3SH-3 below). No Lean formalization, no milestone
completion, no leaf upgraded.
Issue #506, milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3short-20261220`, based on `origin/optimal-noisy`
(`f9314792`). The exact verifier is
[verify_506_x10_o3_short.py](verify_506_x10_o3_short.py).

**Audit repair note (2026-12-20, R-O3SH-1 to R-O3SH-3).** Independently
audited in [x10-o3-short-506-review.md](x10-o3-short-506-review.md) with
[verify_506_x10_o3_short_audit.py](verify_506_x10_o3_short_audit.py) (written
from scratch, no code shared with the packet verifier; bitmask pair-count
engine, default `OK` in about `17` s, `--long` about `29` s, `--mutate` about
`45` s, `15.3` MB peak). Theorem REFL and its bijection consequences,
Corollary SHORT-FORCE with every side condition, the `S0(t)` maxima, the
range arithmetic and the packet verifier's counts are confirmed. Three
statements are narrowed: R-O3SH-1 "a bound of `S0` in terms of `G` is
impossible" is narrowed to "cannot close the remainder" (`S0` is
`(q,rho,k)`-only by S0-FREE, and the reduction condition `S0 <= G-q-k` fails
at the remainder for every `S0 >= 1`; a `G`-dependent upper bound itself
trivially exists); R-O3SH-2 "the `k <-> G-k` symmetry is PROVED" is narrowed
to the proved bijection `Z_L(G-k) = R(Z_L(k))` (the stronger set equality
`Z_L(k) = Z_L(G-k)` stays COMPUTED, as the note itself states); R-O3SH-3 the
`q = 8` entry of the `S0` maxima table is produced only by `--deep`. None of
the repairs weakens a theorem or a finite count.

This packet continues the `c = 2` chain after the audited packets
[x10-o3-revz-506.md](x10-o3-revz-506.md)
([review](x10-o3-revz-506-review.md), repairs R-O3RZ-1..2),
[x10-o3-s0-506.md](x10-o3-s0-506.md)
([review](x10-o3-s0-506-review.md), R-O3S0-1..6),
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
(unconditional, R-O3RC2-1), Lemma E-FIX, `ROT-CLS-ZERO`, `ROT-CLS-11`,
Lemma POS-CORR, Lemma E-RHO0, Theorem E-FORCE-0, `MID-CLOSED-U`, `BASE-11`,
Theorem E-FORCE-SPAN, Theorem EFORCE-ROTCLS and Lemma CUT-A-KERNEL; Theorem
D-IND, Lemma M-IND, Theorem BRIDGE and Corollary TRANSFER (R-O3DF-1);
Corollary `L-IND` (R-O3L); Theorem LIMIT-REDUCTION (R-O3F, R-O3L); Theorem
TAIL-CUT and Corollary LIMIT-CONTAIN (R-O3LZ); Theorem LIMIT-Z (R-O3RZ);
Theorem E-FORCE-K (R-O3F); Lemma S0-FREE, Theorem S0-BOUND, Proposition
REMAINDER-UNREACHABLE (R-O3S0).

The packet asked, in order: (1) settle `E-FORCE` at the short end
`G-k in [1,q-1]` by a bound on the least `S0(q,rho,k)` in terms of `G`, or by
the `k <-> G-k` symmetry of the zero set, or by an `E-FORCE` proof not routed
through `S0 = 1`, with exact ranges and side conditions; (2) otherwise the
strongest partial result with exact ranges; (3) only then `c = 3`.

What is obtained:

- (1) **The `k <-> G-k` bijection of zero sets is PROVED** (Theorem REFL,
  Sec. 2), for every instance: with the reflection `p'_j := p_{rho-1-j mod q}` one has
  `D_s(G,k,p) = D_s(G,G-k,p')` for every `s`, and `p -> p'` is an involution
  preserving `minperiod`. Hence it bijects `Z_L(G-k)` onto `Z_L(k)` and
  `E-FORCE` / `ROT-CLS-(1)` are equivalent at `k` and at `G-k`. This is the
  second named question of the packet. The proof is an exact cyclic-word
  identity `rot_G(rev S) = S'` together with `rev T = T'`.
- (1') **`E-FORCE` (and `ROT-CLS-(1)`) hold at the short end whenever the
  TAIL-CUT separator fits** (Corollary SHORT-FORCE, Sec. 3): with
  `s0 := min{s >= 8q+1 : s = rho (mod q)} <= 9q`, if `s0 <= L-q-1` and
  `G >= s0+q+t` then `E_{s0}(k) = L_{s0}(q,rho,t) = -cut_t`, so no primitive
  `p` survives. The two side conditions hold **automatically for every
  instance with `d >= 2q`** (exact arithmetic, Sec. 3.2), so the short-end
  remainder is settled for every `D0 >= 2`. For `d = q` they hold exactly on
  `G >= s0+q+t` and `L >= s0+q+1`.
- (1'') A bound of `S0` **in terms of `G` cannot close the remainder**
  (imported: `S0` is a function of `(q,rho,k)` alone, Lemma S0-FREE, and the reduction
  condition fails at the remainder, Proposition REMAINDER-UNREACHABLE), so
  the first alternative of the packet was already excluded; the symmetry is
  the alternative that is now proved.
- (2) The remaining short end is exactly `d = q` with `G < s0+q+t` or
  `L < s0+q+1` (Sec. 3.3). There the symmetry reduces `E-FORCE` exactly to
  `E-FORCE` at `k = t <= q-1`; the TAIL-CUT separator is no longer reached by
  the E-system range and the exact `S0(t)` values are only computed
  (maxima `1,2,3,5,5,9` for `q = 2..7`, `9` at `q = 8`; a proved bound
  `S0(t) <= 4q` would close `d = q` at every instance with `G >= 5q+t`).
  This is **OPEN**.
- (3) `c = 3` is **NOT STARTED**; Sec. 5 states exactly what would be left.

**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem REFL: `D_s(G,k,p) = D_s(G,G-k,p')` for every `s`, every binary `q`-periodic `p` | **PROVED HERE** (Sec. 2) |
| 2 | The reflection `p -> p'` is an involution preserving `minperiod` | **PROVED HERE** (Sec. 2.1) |
| 3 | `Z_L(G-k)` bijects onto `Z_L(k)`; `E-FORCE` and `ROT-CLS-(1)` are equivalent at `k` and `G-k` | **PROVED HERE** (Sec. 2.5) |
| 4 | The set equality `Z_L(k) = Z_L(G-k)`, recorded as COMPUTED in [x10-o3-s0-506.md](x10-o3-s0-506.md) §4.1 | **COMPUTED exact** here (`480/480` cases), not claimed as proved; it is the bijection plus the reflection-invariance of `Z` |
| 5 | Corollary SHORT-FORCE: at the short end with `s0 <= L-q-1`, `G >= s0+q+t`, `E-FORCE` and `ROT-CLS-(1)` hold | **PROVED HERE** (Sec. 3.2, from REFL, LIMIT-REDUCTION, TAIL-CUT, EFORCE-ROTCLS) |
| 6 | The side conditions hold for every `D0 >= 2` instance | **PROVED HERE** (Sec. 3.2, exact arithmetic) |
| 7 | `S0` bounded in terms of `G` to close the remainder | **IMPOSSIBLE** (imported S0-FREE, REMAINDER-UNREACHABLE; audited R-O3S0-1; R-O3SH-1) |
| 8 | The remaining short end (`d = q` outside the side conditions) | **OPEN**, reduced exactly to `E-FORCE` at `k = t` (Sec. 3.3) |
| 9 | Exact `S0(q,rho,t)` maxima for `t < q` | **COMPUTED exact**: `1,2,3,5,5,9,9` for `q = 2..8` (verifier Block E; `q = 8` with `--deep`; R-O3SH-3) |
| 10 | `E-FORCE` for `rho != 0` in general | **OPEN** (no counterexample) |
| 11 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` | **OPEN in general**; PROVED at every short-end instance with `d >= 2q` (Sec. 3.2) |
| 12 | `c = 3` | **NOT STARTED** |
| 13 | O3 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with the reduction
`S = X A`, `T = X X` (Lemma `C2-FORM`, imported audited): `m` with
`5m < 6L`, `d in [1, m)`, `G = m - d`, `r = m mod d`,
`u = w[:d] in {0,1}^d`, `w = u^{floor(m/d)} u[:r]` the length-`m` prefix of the
`d`-periodic word `p = u^infty` (R-RC1-1), `q` the minimal period of `u` (so
`q | d`), `P = w[:G]`, `v = w[G:m]`, `z` a multiset permutation of `P`,
`S = w + v + z`, `T = w + w`, `h := m - L`. In the regime `G >= L` one has
`h >= d` and `m > 6d` for `rho > 0`.

Write `d = q D0`, `G = q T + rho` with `0 <= rho < q`, `K := G - k`,
`t := G - k`, `Delta_a := p_{a+rho} - p_a`, `f_a(u) := p_{u+a} - p_u`,
`cut_A(p) := sum_c (p_c - p_{c+k})^2`. For `z = rot_k(P)` put
`e_u := z_u - P_u` for `u in [0,G)`, so `b = Delta ++ e` with

```
e_u = f_k(u)                    for u < K,
e_u = f_{k-rho}(u)              for u >= K
```

(Lemma E-FIX, audited). The defect is `D_s := n_11(S,s) - n_11(T,s)` and
(Lemma `C2-DEFECT`, imported audited, binary alphabet, `1 <= s < m`)

```
D_s = sum_j b_j (w_{j-s} + w_{j+s}) + Q_s,   Q_s := sum_{j<m-s} b_j b_{j+s},
```

indices mod `m`. `E_s := D_{s+q} - D_s` for `1 <= s <= L-q-1` (the E-system
range), and

```
Z_L(q,d,G,k) := { p in {0,1}^q : E_s(p) = 0 for every 1 <= s <= L-q-1 }.
```

A word is **primitive** when `minperiod(p) = q`, and `k` is a **non-orbit**
when `q ∤ k` and `q ∤ (G-k)`. `E-FORCE` is `Z_L` primitive-free. A gap word is
**lag-valid** when `D_s = 0` for every `1 <= s < L`; `ROT-CLS-(1)` says no
primitive `p` and non-orbit `k` have `rot_k(P)` lag-valid.

`n_11(W,s)` is the ordered pair count of `1`-positions at circular difference
`s` in the length-`2m` circle `W + W`, so it is invariant under rotating `W`
and even under reversing `W` (`n_11(rev W, s) = n_11(W, s)`).

## 2. Theorem REFL: the `k <-> G-k` symmetry (PROVED)

### 2.1 The reflection

For a binary `q`-periodic word `p` and `rho = G mod q` define

```
p'_j := p_{rho-1-j mod q}        (j in Z).
```

This is the reflection of the `q`-periodic word about `rho-1`. It is an
involution (`p'' = p`) and `p'` is a rotation of `rev(p)`:
`rev(p)_i = p_{q-1-i}`, so `p'_j = rev(p)_{q-rho+j}`, i.e. `p' = rot_{q-rho}(rev p)`.
Since rotation and reversal preserve the least period, `minperiod(p') = minperiod(p)`.

Also `m = G+d ≡ rho (mod q)` and `d ≡ 0 (mod q)`.

### 2.2 The cyclic word identity

Let the `c = 2` normal form of the packet instance be
`(w, v, z, S, T)` and that of the same `(q, d, G)` with parameter `t = G-k` be
`(w', v', z', S', T')` at the reflected word `p'`.

**Lemma W-REFL.** `w' = rev(w)` and `T' = rev(T)`.

*Proof.* `w'_i = p'_{i mod q} = p_{rho-1-i} = w_{m-1-i}` because
`w_{m-1-i} = p_{m-1-i}` and `m-1-i ≡ rho-1-i (mod q)`. Hence
`w' = rev(w)`, and `T' = w'+w' = rev(w)+rev(w) = rev(T)`. `[]`

**Lemma S-REFL.** With `S = w+v+z`, `S' = w'+v'+z'` and `z' = rot_t(P')`,
`P' = w'[:G]`, the length-`2m` words satisfy the cyclic identity

```
S' = rot_G(rev S).
```

*Proof.* Work on the circle `Z_{2m}`. Write `S_i` for `0 <= i < 2m`:

```
S_i = p_i                       for 0 <= i < m,
S_i = p_{i-d}                   for m <= i < m+d,
S_i = p_{(i-m-d+k) mod G}        for m+d <= i < 2m,
```

(the first is `w`, the second is `v` because `m = G+d`, the third is `z`).
Similarly, using `p'` and `t` in place of `p` and `k`,

```
S'_i = p'_{i}                   for 0 <= i < m,
S'_i = p'_{i-d}                 for m <= i < m+d,
S'_i = p'_{(i-m-d+t) mod G}      for m+d <= i < 2m.
```

`rot_G(rev S)_i = S_{2m-1-u}` with `u := (i+G) mod 2m`. We check the three
ranges of `i`.

*Case 1: `0 <= i < m`.* Then `u = i+G` (as `i+G < 2m`), so
`j := 2m-1-u = G+2d-1-i`.

- If `i < d`: `j >= G+d = m` and `j < G+2d = m+d`, so `S_j = p_{j-d} =
  p_{G+d-1-i} = p_{rho-1-i}` (as `G ≡ rho`, `d ≡ 0`), which equals `S'_i`.
- If `i >= d`: `j < G+d = m`, so `S_j = p_j = p_{G+2d-1-i} = p_{rho-1-i}`
  (`2d ≡ 0`), which equals `S'_i`.

*Case 2: `m <= i < m+d`.* Write `i = m+a`, `0 <= a < d`. Then
`u = (m+a+G) mod 2m = 2G+d+a` (it lies in `(0,2m)`), so
`j = 2m-1-u = d-1-a in [0,d)`. Hence `S_j = p_j = p_{d-1-a} = p_{-1-a}`,
while `S'_i = p'_{i-d} = p'_{G+a} = p_{rho-1-G-a} = p_{-1-a}` (as `G ≡ rho`).

*Case 3: `m+d <= i < 2m`.* Write `i = m+d+u0`, `0 <= u0 < G`. Then
`u = (m+d+u0+G) mod 2m = u0` (as `m+d = 2m-G`), so `j = 2m-1-u0` and
`j >= G+2d > m+d`, hence `S_j = p_{(j-m-d+k) mod G} = p_{(G-1-u0+G-t) mod G}`.
If `u0+t <= G-1` the residue mod `G` is `G-1-u0-t`, and modulo `q` it is
`rho-1-u0-t`; if `u0+t >= G` it is `2G-1-u0-t ≡ 2rho-1-u0-t`. In both cases
this is `p_{rho-1-((u0+t) mod G)}` (in the second case `(u0+t) mod G =
u0+t-G` and `rho-1-(u0+t-G) ≡ 2rho-1-u0-t`). This is exactly
`S'_i = p'_{(u0+t) mod G}`. `[]`

### 2.3 Defect equality

**Theorem REFL.** For every `q >= 2`, `d = q D0 >= 1`, `G >= 1`,
`1 <= k < G`, `rho = G mod q`, every binary `q`-periodic `p` and every
integer `s`,

```
D_s at (G, k, p)  =  D_s at (G, G-k, p').
```

*Proof.* By Lemma W-REFL and Lemma S-REFL,
`rev(S) = rot_{-G}(S')` and `rev(T) = T'`. Since `n_11` is even under
reversal and invariant under rotation,

```
n_11(S,s) = n_11(rev S, s) = n_11(rot_{-G} S', s) = n_11(S', s),
n_11(T,s) = n_11(rev T, s) = n_11(T', s),
```

so `D_s(S,T) = n_11(S,s) - n_11(T,s) = n_11(S',s) - n_11(T',s) = D_s(S',T')`.
`[]`

The theorem holds for every `s` (not only the E-system range), for every
`k in [1,G)` (orbit or not), and for every `d`; it is a statement about the
normal form alone, with no admissibility, primitivity or non-orbit hypothesis.

### 2.4 Why the recorded reversal refutation does not contradict it

[x10-o3-s0-506.md](x10-o3-s0-506.md) §4.2 refutes
`E_s^(k)(p) = E_s^(G-k)(rev p)` with the witness `q = 3`, `d = 3`, `G = 22`,
`k = 2`, `p = 100`, `s = 1` (`-2` versus `-1`), and the audit R-O3S0-3 records
that `rev(w)` is a prefix shift `c ≡ -r (mod d)`. Theorem REFL uses the
*reflected* word `p' = rot_{q-rho}(rev p)` instead of `rev p`; the witness
above is consistent: at `rho = 1`, `p = 100`, `p' = rot_{2}(001) = 100 = p`,
so the theorem compares `k = 2` with `t = 20` at the same `p`, while the
refuted identity compared `k = 2` with `G-k = 20` at `rev p = 001`. The
rotation of the word is exactly the boundary shift the audit identified.

### 2.5 Consequences

Since `p -> p'` is a bijection of the binary `q`-periodic words preserving
`minperiod`, Theorem REFL gives, for every `L`,

```
Z_L(q,d,G,G-k) = { p' : p in Z_L(q,d,G,k) },
```

a bijection that preserves the primitive part. Therefore

- `E-FORCE` at `(G,k)` holds iff `E-FORCE` at `(G,G-k)` holds;
- `ROT-CLS-(1)` at `(G,k)` holds iff `ROT-CLS-(1)` at `(G,G-k)` holds (lag
  validity is `D_s = 0` for every `1 <= s < L`, and Theorem REFL is an
  equality of every `D_s`; primitivity is preserved by `p -> p'`).

The audited computed statement `Z_L(k) = Z_L(G-k)` (set equality,
[x10-o3-s0-506.md](x10-o3-s0-506.md) §4.1) is stronger than the bijection by
the reflection-invariance `R(Z_L) = Z_L`; the verifier reproduces it
(`480/480` cases) but this note does not claim a proof of it.

## 3. The short-end remainder

### 3.1 The remainder and what is impossible

The remainder is `G-k = t in [1,q-1]` with `q ∤ k` (and `q ∤ t`), i.e.
`k in [G-q+1,G-1]` minus the orbit `k = G-q` (R-O3S0-1). It is exactly the
range where `LIMIT-REDUCTION`'s side condition `G >= S0+q+k` fails for every
`S0 >= 1` (Proposition REMAINDER-UNREACHABLE, audited with R-O3S0-1 for the
exact remainder set), and `S0` is a function of `(q,rho,k)` alone
(Lemma S0-FREE, audited), so no bound on `S0`
in terms of `G` can satisfy the reduction condition `S0 <= G-q-k` at the
remainder (R-O3SH-1).

### 3.2 Corollary SHORT-FORCE (PROVED)

**Corollary SHORT-FORCE.** Let `q >= 2`, `d = q D0`, `G > 5d`,
`m = G+d`, `L` admissible (`5m < 6L`, `L <= G`), and let `k` be a non-orbit
with `t := G-k in [1,q-1]` and `rho = G mod q`. Put

```
s0 := min{ s >= 8q+1 : s = rho (mod q) } <= 9q.
```

If `s0 <= L-q-1` and `G >= s0+q+t`, then `E-FORCE` holds at the instance and
`ROT-CLS-(1)` holds for every `h = m-L` there.

*Proof.* Take `d' := 2q >= q+t` (a multiple of `q`, so an admissible `d`).
By Theorem TAIL-CUT (audited R-O3LZ) at `d'` and `s0`,
`L_{s0}(q,rho,t) = -cut_t` (Theorem S0-BOUND applies the same way). At a
primitive `p`, `cut_t(p) = 0` would make `p` invariant under the shift `t`
(Lemma CUT-A-KERNEL, audited), hence `minperiod(p) | gcd(q,t) < q` because
`q ∤ t`, a contradiction. So `LIMIT-FORCE(q,rho,t,s0)` holds and
`S0(q,rho,t) <= s0`.

By Theorem LIMIT-REDUCTION (audited, `d`-free) at the non-orbit `t`, with
`S0 := S0(q,rho,t) <= s0 <= L-q-1` and `G >= s0+q+t >= S0+q+t`, `E-FORCE`
holds at the instance with parameter `t`. By Theorem REFL (Sec. 2.5) it holds
at parameter `k`. Then `ROT-CLS-(1)` follows from `E-FORCE` at `t` by Theorem
EFORCE-ROTCLS (audited) and transfers to `k` by Sec. 2.5. `[]`

**The side conditions hold automatically for `D0 >= 2` (PROVED, exact
arithmetic).** Let `G_0` be the least `G > 5d` with `G_0 = rho (mod q)`; since
`G` is arbitrary above it, it suffices to check `G_0`.

- `D0 >= 2`: `d = q D0 >= 2q`, so `G_0 = 5d+1+((rho-(5d+1)) mod q)
  = 10q+1+((rho-1) mod q) = s0 + 2q >= s0 + q + t` (`t <= q-1`).
  And `m >= G_0+d >= 12q+1` gives `L-q-1 >= 9q >= s0` (as `L > 5m/6`).
- `D0 >= 3`: `G_0 >= 15q+1 >= s0+q+t` and `L-q-1 >= 14q >= s0`.
  (The `D0 = 2` line already covers every `D0 >= 2`, since `d` grows.)

Hence **`E-FORCE` and `ROT-CLS-(1)` are proved at every short-end instance
with `d >= 2q`**, for every `rho`, every `q ∤ k` and every admissible `L`.

The argument is not vacuous: e.g. `q = 4`, `d = 8`, `rho = 1`, `G = 41`,
`k = 39` (`t = 2`) has `m = 49`, so `L = 41` is the only admissible value,
`s0 = 33 <= L-q-1 = 36` and `G = 41 >= 39 = s0+q+t`.

### 3.3 What remains

The corollary covers `d >= 2q`. The remaining short end is

```
d = q, and either G < s0+q+t or L < s0+q+1.
```

There Theorem REFL still gives `E-FORCE(k) <=> E-FORCE(t)` exactly, but the
TAIL-CUT separator `s0` is not reached by the E-system range (or is not
`G`-admissible), so the argument of Sec. 3.2 does not apply. This is
**OPEN**.

The exact `S0(q,rho,t)` for `t < q` is COMPUTED (verifier Block E):

| `q` | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|
| max over `rho`, `1 <= t < q` | 1 | 2 | 3 | 5 | 5 | 9 | 9 |

So a proved bound `S0(q,rho,t) <= 4q` (true in the table for every `q <= 8`)
would close `d = q` at every instance with `G >= 5q+t` (the `L` condition
`L >= 5q+1` is then automatic: `L > 5m/6 >= 5q`); no other
route to `E-FORCE` at `d = q` is claimed.

The single-instance obstruction is recorded exactly: at the remainder no
`E_s` equals a limit form before the separator; `E-FORCE-K` needs `k <= d-q`,
false for `k` near `G`; the fixed-instance span statement is false for `k`
near `G` (R-O3S-5); and the reversal route without the word reflection is
refuted (R-O3S0-3).

## 4. What is not claimed

- No set equality `Z_L(k) = Z_L(G-k)` is claimed as proved; only the
  reflection bijection. The set equality is the audited COMPUTED statement
  and is reproduced here.
- No counterexample to `E-FORCE` is known; the census of
  [x10-o3-force-506.md](x10-o3-force-506.md) §5 has `0` primitive zeros in
  its range, and this packet's verifier checks `0` primitive zeros at every
  scanned short-end instance.
- The `m = 31` non-rotation, the `E-ID` obstruction, `Z-G-LOCUS` and
  `Z-UNION` are untouched.
- No general lower bound, no Lean, no milestone completion.

## 5. `c = 3` (not started)

Not started, as instructed. After a full `c = 2` proof, what would be left is
the general `c`-arc reduction: the three-arc period relations and balance
(`C3-PER`, `C3-BAL` in [x10-o3-c2-506.md](x10-o3-c2-506.md) §5) and the
analogous forcing statement for a multiset of arcs, which is not formulated
here. Theorem REFL is specific to the two-arc normal form `S = X A`,
`T = X X` and says nothing about `c >= 3`.

## 6. Verification

[verify_506_x10_o3_short.py](verify_506_x10_o3_short.py) (standard library
only, exact integers, no randomness, no floating point in any decision; every
block count is pinned, every block failure is fatal -- `check` raises and
`main` returns nonzero unless every block passes -- and `--mutate` runs eight
semantic mutation tests, each of which must be caught):

- **A** (`18048` default, `54528` with `--deep`). The cyclic word identities
  `S' = rot_G(rev S)` and `T' = rev T` at every `q <= 5` (deep `6`),
  `d in {q,2q}`, every `rho`, every `k in [1,G)`, every binary `p`, at the
  least admissible `G`; `minperiod(p') = minperiod(p)` is asserted.
- **B** (`4032`). The definitional defect equality: `n_11(S,s) - n_11(T,s)`
  from the ordered pair counts on the `2m`-circle equals the same at
  `(t, p')`, for every `s`, `q <= 4`, `d in {q,2q}`, every `rho`, every `k`,
  every `p`.
- **C** (`480` cases, `480` set equalities, `0` proper). At every admissible
  `L`: the reflection bijection `Z_L(k) = R(Z_L(G-k))` and no primitive zero;
  the stronger set equality is counted separately.
- **D** (`90`). Corollary SHORT-FORCE with every side condition: for
  `D0 in {2,3}` at the least `G > 5d`, and for `D0 = 1` at `L = G` and the
  least `G` satisfying the two conditions; `L_{s0}(t) = -cut_t` at the
  TAIL-CUT instance, `E_{s0}(k)(p) = -cut_t(p')` at the instance, and no
  primitive zero of the full E-system.
- **E** (maxima `1,2,3,5,5,9` for `q = 2..7`, `9` at `q = 8`). The exact
  least `S0(q,rho,t)` for every `rho` and `t < q`, pinned per `q`.
- **F** (`210`). The exact range arithmetic of Sec. 3.2: `s0 <= 9q`, its
  formula, `G_0 >= s0+q+t` for `D0 in {2,3}`, `G_0 < s0+q+t` for `d = q`, and
  the `d = q` cases that are covered.
- **M** (`--mutate`, `8/8` caught). Semantic mutations: the reflection offset
  `rho` instead of `rho-1`; reversal without the word rotation; the parameter
  `k` instead of `G-k`; the TAIL-CUT lag below `4d+1` (exact witness
  `q = 3`, `rho = 1`, `t = 2`, `s = 1`); the separator `cut_k` instead of
  `cut_t`; the primitive filter replaced by `minperiod <= q`; the `G` side
  condition off by one; the limit form at the wrong residue.

Default run `OK` in about `65` s on billy-dev; `--mutate` `OK` (`8/8` caught)
in about `1.5` min; `--deep` `OK` in about `2.5` min. Peak memory is a few
tens of MB, far below `1.5` GB.

## 7. Ledger

**Question.** #506/O3, open leaf O3, exactly `eps = 1/20`, `q ∤ m`,
`c = 2`, at the short-end remainder `G-k in [1,q-1]`: settle `E-FORCE` by a
bound on the least `S0(q,rho,k)` in terms of `G`, or by the `k <-> G-k`
symmetry of the zero set, or by an `E-FORCE` proof not routed through
`S0 = 1`, with exact ranges and side conditions; otherwise the strongest
partial result; only then `c = 3`.

**Result.** The `k <-> G-k` bijection of zero sets is **PROVED** (Theorem
REFL): the word reflection `p'_j = p_{rho-1-j}` gives `D_s(G,k,p) = D_s(G,G-k,p')` for every
`s`, and it is an involution preserving `minperiod`, so it bijects
`Z_L(G-k)` onto `Z_L(k)` and makes `E-FORCE` and `ROT-CLS-(1)` equivalent at
`k` and `G-k`. Combined with `LIMIT-REDUCTION`, `TAIL-CUT` and
`EFORCE-ROTCLS`, this **proves `E-FORCE` and `ROT-CLS-(1)` at every
short-end instance with `d >= 2q`** (Corollary SHORT-FORCE; the side
conditions are automatic by exact arithmetic). A bound of `S0` in terms of
`G` cannot close the remainder (imported). The remaining short end is `d = q`
outside the side conditions; there the symmetry reduces the problem exactly to
`E-FORCE` at `k = t <= q-1`, the exact `S0(t)` values are computed
(maxima `1,2,3,5,5,9,9` for `q = 2..8`) and no proof is claimed. `c = 3` is
not started. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Epistemic class.** Analytical proofs: Theorem REFL (Sec. 2, an exact
cyclic-word identity plus reversal/rotation invariance of `n_11`), the
bijection consequences (Sec. 2.5), and Corollary SHORT-FORCE (Sec. 3.2, as
an exact consequence of REFL, LIMIT-REDUCTION, TAIL-CUT, CUT-A-KERNEL and
EFORCE-ROTCLS at their audited scope) with its range arithmetic. Exact
finite computations, complete for the stated ranges only: Blocks A-E of the
verifier, in particular the set equality `Z_L(k) = Z_L(G-k)` and the `S0(t)`
table. Conjectures imported and untouched: `Z-G-LOCUS`, `Z-UNION`. Imported
audited results at their audited scope: `TWO-ARC-CLASS`, `C2-FORM`,
`C2-DEFECT`, `E-SYSTEM` (R-O3RC2-1), Lemma E-FIX, `ROT-CLS-ZERO`,
`ROT-CLS-11`, Lemma POS-CORR, Lemma E-RHO0, Theorem E-FORCE-0,
`MID-CLOSED-U`, `BASE-11`, Theorem E-FORCE-SPAN, Theorem EFORCE-ROTCLS,
Lemma CUT-A-KERNEL, Theorem D-IND, Lemma M-IND, Theorem BRIDGE, Corollary
TRANSFER (R-O3DF-1), Corollary `L-IND` (R-O3L), Theorem LIMIT-REDUCTION
(R-O3F, R-O3L), Theorem TAIL-CUT and Corollary LIMIT-CONTAIN (R-O3LZ),
Theorem LIMIT-Z (R-O3RZ), Theorem E-FORCE-K (R-O3F), and Lemma S0-FREE,
Theorem S0-BOUND, Proposition REMAINDER-UNREACHABLE (R-O3S0). No general
lower bound, no Lean, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`; binary
alphabet in the defect and finite sections; `G >= L` (`h >= d`, `m > 6d` for
`rho > 0`) in the two-arc sections; exact arithmetic; `p` ranges over every
binary `q`-periodic word; primitivity and non-orbit only where stated.
Theorem REFL needs no admissibility at all; admissibility enters only through
LIMIT-REDUCTION and EFORCE-ROTCLS in the corollary.

**Evidence.** Secs. 2-3 and [verify_506_x10_o3_short.py](verify_506_x10_o3_short.py)
(`18048` cyclic word identities, `4032` definitional defect equalities,
`480` zero-set bijections with `480` set equalities and `0` proper, `90`
short-end instances with every side condition and the separator identities,
the `S0(t)` maxima table, `210` range-arithmetic checks, `8/8` semantic
mutations caught; `OK` default, `--deep` and `--mutate`), and the audited
statements of the `c = 2` chain.

**Failed approaches.** (i) Reversal without reflecting the word: refuted in
[x10-o3-s0-506.md](x10-o3-s0-506.md) §4.2 and not retried; the correct map
has the rotation `c ≡ -rho` (R-O3S0-3), which is the one used here. (ii) A
bound of `S0` in terms of `G`: impossible (Lemma S0-FREE). (iii) The set
equality `Z_L(k) = Z_L(G-k)`: not proved; only the bijection is. (iv) The
fixed-instance span certificate for `k` near `G`: false (R-O3S-5), not
retried. (v) All previously recorded obstructions stay in force and were not
retried: no closed form for `L_s`, the Fourier/circulant route, the swap
symmetry by rotation, the per-piece `d`-step proof outside its range, the
low-`E`-system route, the strong zero-set containment, the plain certificate
at `(4,4,27,25,26)`, and the symmetry `D_s = D_{m-s}`.

**Recommended next packet.** (i) Close `d = q`: prove `S0(q,rho,t) <= 4q`
(or any bound `<= L-q-1` at the minimal `L`) for `t < q`, which with
Theorem REFL would give `E-FORCE` and `ROT-CLS-(1)` at every short-end
instance. (ii) An independent audit of this note and verifier, in particular
of Theorem REFL and of the range arithmetic of Sec. 3.2. (iii) Only then
`c = 3`.

**Branch and commit.** `research/506-s50-o3short-20261220`, based on
`origin/optimal-noisy` (`f9314792`); this note, its verifier and the O3
gap-map update are committed there (signed commit, `Co-authored-by` per
AGENTS.md).

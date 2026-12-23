# O3 `c = 2`: an independent proof of the `LIMIT-Z` reverse inclusion by the `E-ID-BAND` case split, `S0(q,rho,k) <= q+k-1`, and the middle `k` range at `d = q` closed outside a `2q-1` window (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note with new proofs and exact finite checks;
UNAUDITED.** No Lean formalization, no milestone completion, no leaf
upgraded. Issue #506, milestone 2, exactly `eps = 1/20`, under the scope
lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Branch `research/506-s50-o3middle-20261223` (tip `64076573`), based on
`origin/optimal-noisy` (`b7e156a5`, merged again at `6d3a74d8`). Exact verifier:
[verify_506_x10_o3_middle.py](verify_506_x10_o3_middle.py) (standard
library only, exact integers, no randomness, no floating point in any
decision; default `OK` in about `2` s, `--deep` `OK` in about `5` s,
`--mutate` `10/10` caught, about `11` MB peak).

This packet continues the `c = 2` chain after the audited packets
[x10-o3-period-506.md](x10-o3-period-506.md)
([review](x10-o3-period-506-review.md), R-O3PD-1..2),
[x10-o3-idcut-506.md](x10-o3-idcut-506.md)
([review](x10-o3-idcut-506-review.md), R-O3IC-1..3),
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md)
([review](x10-o3-s0bound-506-review.md), R-O3SB-1..6),
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md)
([review](x10-o3-forceshort-506-review.md), R-O3FS-1..6),
[x10-o3-short-506.md](x10-o3-short-506.md)
([review](x10-o3-short-506-review.md), R-O3SH-1..3),
[x10-o3-s0-506.md](x10-o3-s0-506.md)
([review](x10-o3-s0-506-review.md), R-O3S0-1..6),
[x10-o3-revz-506.md](x10-o3-revz-506.md)
([review](x10-o3-revz-506-review.md), R-O3RZ-1..2),
[x10-o3-limitz-506.md](x10-o3-limitz-506.md)
([review](x10-o3-limitz-506-review.md), R-O3LZ-1..4),
[x10-o3-force-506.md](x10-o3-force-506.md)
([review](x10-o3-force-506-review.md), R-O3F-1..4),
[x10-o3-ring-506.md](x10-o3-ring-506.md)
([review](x10-o3-ring-506-review.md), R-O3R-1..6), the `eid`, `base11`,
base-chain and `ROT-CLS-(1)` packets with their reviews.
**All repairs stay in force.** The audited statements are used only at
their audited scope: `TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, `E-SYSTEM`
(unconditional, R-O3RC2-1), Lemma E-FIX, Lemma CUT-A-KERNEL, Theorem
M-IND, Corollary `L-IND` (R-O3L), Theorem LIMIT-REDUCTION (R-O3F, R-O3L),
Corollary LIMIT-CONTAIN (R-O3LZ), Theorem REFL (R-O3SH-2, bijection only),
Theorem EFORCE-ROTCLS (R-O3R-3) and, from the period packet
(R-O3PD-1..2), Lemma E-ID-BAND and Theorem ID-CUT.

The packet asked, in order: (1) the smallest decisive step on item (ii)
of the milestone-2 plan: a proved non-vanishing or zero-set argument for
the middle `k` range at `d = q`, or the reverse inclusion on the prefix
`s < k` advancing `LIMIT-Z`, or a sharp boundary lemma naming the
missing identity; (2) state exactly what is proved and what remains for
O3.

What is obtained:

- (1) **The reverse inclusion of `LIMIT-Z` is PROVED independently**
  (Theorem PREFIX-VANISH, Sec. 3): at every word of the shift-`gcd(q,k)`
  locus the limit form vanishes for **every** `s >= 1`, not only on the
  prefix `s < k`. The proof is a three-case split of the now-proved Lemma
  E-ID-BAND and uses neither Theorem DEFECT-LOCUS nor the junction
  lemmas; it re-proves the statement of Theorem REV-Z
  (R-O3RZ) by a different route. Together with the audited Corollary
  LIMIT-CONTAIN it gives `LIMIT-Z` in full.
- (1') The recorded status of `LIMIT-Z` is inconsistent: the audited
  revz packet records it PROVED (R-O3RZ), while R-O3LZ-2 (written
  earlier), R-O3IC-1 and the audited period note keep it a CONJECTURE.
  No note records a refutation of `REV-Z`, and the CONJECTURE label
  traces to the pre-`REV-Z` repair R-O3LZ-2. The conflict is documented
  in Sec. 1.2 and resolved there (R-O3MD-1: the CONJECTURE labels are
  stale; `LIMIT-Z` in full is proved); **no gap-map label is changed**.
- (2) **`S0(q,rho,k) <= q+k-1` for every `q ∤ k`** (Theorem
  S0-BOUND-MID, Sec. 4), from Theorem ID-CUT and Lemma CUT-A-KERNEL.
  This improves the audited `S0 <= 4k+9q` by a factor of `4` in `k`. It
  does **not** extend the `t < q` bound `S0 <= q+rho`: at
  `(q,rho,k) = (8,5,21)` the exact value is `S0 = 20 > 13 = q+rho`
  (COMPUTED exact, pinned; the same value as in the audited idcut note).
- (3) **The middle `k` range at `d = q` is closed outside a window of at
  most `2q-1` values** (Theorem MID-COVER and its mirror, Sec. 5): for
  admissible `L` and non-orbit `k` with `1 <= k <= (G-2q+1)/2` or
  `(G+2q-1)/2 <= k < G`, `E-FORCE` holds and `ROT-CLS-(1)` holds for
  every `h`. The boundary is exact for the method: the proved `S0` bound
  reaches LIMIT-REDUCTION's condition `G >= S0+q+k` exactly on the
  complement of the window (Lemma BOUNDARY-ARITH).
- (4) **O3 stays OPEN**: the window, `E-FORCE` for `rho != 0` in general,
  `ROT-CLS-(1)` for `h >= 2d` in general, and `c = 3` (**NOT STARTED**)
  remain. `E16` stays `OPEN`; no leaf is upgraded; milestone 2 is not
  complete.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma E-FORM: at the locus `e_x = 0` on `[0,G-k)` and `e_x = -Delta_{x-rho}` on `[G-k,G)` | **PROVED HERE** (Sec. 2) |
| 2 | Case lemmas VANISH-A/VANISH-B/VANISH-C of the `E-ID-BAND` split | **PROVED HERE** (Sec. 3.2-3.4) |
| 3 | Theorem PREFIX-VANISH: `locus <= zeros({L_s : s >= 1})`, every `q, rho, k` | **PROVED HERE** (Sec. 3.5, independent of `REV-Z` and `DEFECT-LOCUS`) |
| 4 | Theorem REV-Z (the same statement) | **imported audited** (R-O3RZ; see Sec. 1.2) |
| 5 | `LIMIT-Z` in full (zero set `= locus`) | **PROVED** jointly (item 3 + audited LIMIT-CONTAIN); **record conflict**: R-O3LZ-2/R-O3IC-1 and the period note say CONJECTURE, R-O3RZ says PROVED (Sec. 1.2) |
| 6 | `S0(q,rho,k) <= q+k-1` for `q ∤ k` | **PROVED HERE** (Sec. 4, from audited ID-CUT and CUT-A-KERNEL) |
| 7 | Exact `S0` values, maxima `3q-2` at `q <= 8`; `S0(8,5,21) = 20`, `S0(8,4,21) = 4` | **COMPUTED exact** (Sec. 4.3; the `t < q` maxima reproduce the period verifier's pin) |
| 8 | Theorem MID-COVER: `d = q`, non-orbit `k <= (G-2q+1)/2` (and mirror), admissible `L` | **PROVED HERE** (Sec. 5, from items 3, 6 and audited LIMIT-REDUCTION/REFL) |
| 9 | The window `(G-2q+1)/2 < k < (G+2q-1)/2` | **OPEN** (no proved `S0` bound reaches it; case-by-case computed facts only) |
| 10 | `E-FORCE` for `rho != 0` in general | **OPEN** (unchanged; the window is what remains at `d = q`) |
| 11 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` in general | **OPEN** (unchanged) |
| 12 | `c = 3` | **NOT STARTED** |
| 13 | O3 / E16 / leaves | **UNCHANGED, O3 OPEN, E16 OPEN**; no leaf upgraded, milestone 2 not complete |

Labels used: **PROVED** (a complete argument in this note or an imported
audited theorem at its audited scope), **COMPUTED exact** (an exact finite
computation, complete only for the stated range), **CONJECTURE**,
**OPEN**, **CONDITIONAL**, **NOT STARTED**. There is no floating-point
computation.

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with `S = X A`, `T = X X`
(Lemma `C2-FORM`, imported audited): `m` with `5m < 6L`, `d in [1,m)`,
`G = m-d`, `r = m mod d`, `u = w[:d] in {0,1}^d`,
`w = u^{floor(m/d)} u[:r]` the length-`m` prefix of `p = u^infty`
(R-RC1-1), `q` the minimal period of `u` (so `q | d`), `P = w[:G]`,
`v = w[G:m]`, `z = rot_k(P)`, `S = w+v+z`, `T = w+w`, `h := m-L`.
In the regime `G >= L` one has `h >= d`. This note works at `d = q`, so
`m = G+q`, `w = p^infty[:G+q]` and `p` is `q`-periodic.

Write `d = q D0`, `G = q T + rho` with `0 <= rho < q`,
`Delta_a := p_{a+rho} - p_a`, `F(a) := p_{a+k} - p_a`,
`t := G-k` and `cut_t(p) := sum_c (p_c - p_{c+t})^2`. The defect is
`D_s := n_11(S,s) - n_11(T,s)` and `E_s := D_{s+q} - D_s`. The `E`-system
is `E_s` for `1 <= s <= L-q-1`, and `Z_L := {p : E_s(p) = 0 for every
1 <= s <= L-q-1}`. The limit form is

```
L_s(q,rho,k) := E_s at any instance with G = rho (mod q) and G >= s+q+k
                (well defined by Lemma M-IND and Corollary L-IND, audited)
S0(q,rho,k)  := the least S such that no primitive p has L_s(p) = 0
                for every 1 <= s <= S
LIMIT-FORCE(q,rho,k,S0): no primitive p has L_s(p) = 0 for every s <= S0
```

`k` is a **non-orbit** when `q ∤ k` and `q ∤ (G-k)`; `E-FORCE` (at a
non-orbit `k`) is `Z_L` primitive-free, and it implies `ROT-CLS-(1)` for
every `h` by Theorem EFORCE-ROTCLS (audited, R-O3R-3). Theorem REFL
(audited, R-O3SH-2) states `D_s(G,k,p) = D_s(G,G-k,p')` for
`p'_j := p_{rho-1-j mod q}`, a bijection of the primitive words; hence
`E-FORCE` at `k` is equivalent to `E-FORCE` at `G-k` (the set equality
`Z_L(k) = Z_L(G-k)` is not claimed).

For a binary `q`-periodic word `p` all indices are read modulo `q`. At
`d = q`, `P = p^infty[:G]`, `z = rot_k(P)` and `e_x := z_x - P_x` for
`x in [0,G)`. The shift-`g` locus is `locus(g) := {p : p_i = p_{i+g}}`
with `g = gcd(q,k)`; it equals `{p : minperiod(p) | g}`.

**Repairs in force (not reopened here).** R-O3PD-1..2, R-O3IC-1..3,
R-O3SB-1..6, R-O3FS-1..6, R-O3SH-1..3, R-O3S0-1..6, R-O3RZ-1..2,
R-O3LZ-1..4, R-O3L-1..6, R-O3F-1..4, R-O3DF-1, R-O3M-1..3, R-O3S-1..5,
R-O3R-1..6, R-O3E-1..3, R-O3B11-1..3 and the base/rotcls repairs. In
particular: `LIMIT-FORCE(1)` is **false** (R-O3RZ-1); the `d = q`
junction split is locus-only; the fixed-instance span certificate fails
for `k` near `G` (R-O3S-5); the remainder set is `{k : G-k in [1,q-1],
q ∤ k}` (R-O3S0-1); the `rho = 0` periodicity is E-RHO0's all-`s`
circulant form, not `ID-CUT-0` (R-O3FS-5); plain reversal
`D_s = D_{m-s}` is a recorded failed approach and is not used.

### 1.2 The recorded status of `LIMIT-Z`

`LIMIT-Z` is the statement that the common zero set of all limit forms
`L_s(q,rho,k)`, `s >= 1`, is the shift-`gcd(q,k)` locus. The project
record contains both labels:

| Record | Date | Statement about `LIMIT-Z` |
|---|---|---|
| [x10-o3-limitz-506-review.md](x10-o3-limitz-506-review.md), R-O3LZ-2 | 2026-12-19 | "`LIMIT-Z` stays a CONJECTURE; the reverse inclusion ... computed exactly" |
| [x10-o3-revz-506.md](x10-o3-revz-506.md) §4.2, Theorem LIMIT-Z | 2026-12-19 | **PROVED** (reverse inclusion Theorem REV-Z, containment LIMIT-CONTAIN) |
| [x10-o3-revz-506-review.md](x10-o3-revz-506-review.md) §4 item 5 | 2026-12-19 | **PASS**: "Correct. The two inclusions are proved at compatible scopes" |
| [m2-gap-map-506.md](m2-gap-map-506.md) O3 paragraph | 2026-12-19 | "`LIMIT-Z` is now proved for every `q, rho, k`" |
| [x10-o3-idcut-506.md](x10-o3-idcut-506.md) header, R-O3IC-1 | 2026-12-21 | "the full `LIMIT-Z` is a **CONJECTURE** ... only its containment half ... is proved (R-O3LZ-2)" |
| [x10-o3-sym-506.md](x10-o3-sym-506.md), [x10-o3-zglocus-506.md](x10-o3-zglocus-506.md) ledgers | 2026-12-19/20 | `Theorem LIMIT-Z (R-O3RZ)` listed among **imported audited** results |
| [x10-o3-period-506.md](x10-o3-period-506.md) §5.3, §6 | 2026-12-23 | "still a **CONJECTURE**, R-O3LZ-2"; "`LIMIT-Z` in full: **CONJECTURE**" |

Reading the record:

1. Every CONJECTURE label traces to `R-O3LZ-2`, which was written
   **before** Theorem REV-Z proved the reverse inclusion. R-O3IC-1 and the
   period note repeat it; neither gives a new reason, and neither cites
   `REV-Z`.
2. No note in the chain records a refutation of `REV-Z`, of
   `DEFECT-LOCUS` or of `LIMIT-Z` after the revz audit. The period note
   lists the revz packet among its predecessors but does not import
   `LIMIT-Z`; its Theorem TAIL-LOCUS uses only the containment half.
3. The independent proof of the reverse inclusion in Sec. 3 agrees with
   `REV-Z` by a different route (no junction decomposition).

So the written record contains a PROVED determination (twice, and now a
third time in Sec. 3) and repeated CONJECTURE labels inherited from a
pre-`REV-Z` repair. No note records a doubt about `REV-Z`, `DEFECT-LOCUS`
or `LIMIT-Z` after the revz audit; a later audit holding one would have to
state it.

**Resolution (audit repair R-O3MD-1, 2026-12-23).** The independent audit
[x10-o3-middle-506-review.md](x10-o3-middle-506-review.md) resolves the
record explicitly, without changing any gap-map label: the CONJECTURE
labels are stale. R-O3LZ-2 was written before Theorem REV-Z and concerns
the limtz packet's own evidence; R-O3IC-1 and
[x10-o3-period-506.md](x10-o3-period-506.md) §5.3 repeat it without
importing `LIMIT-Z`; the merged period audit repeats the period packet's
scope (its parenthetical "prefix reverse inclusion open" describes what
that packet proved, not a refutation of `REV-Z`). What is proved:
Theorem REV-Z (audited, R-O3RZ) and Theorem PREFIX-VANISH (Sec. 3 here,
independently re-derived by the audit) give `locus <= zeros`, and
Corollary LIMIT-CONTAIN (audited, R-O3LZ) gives `zeros <= locus` for
`q ∤ k` (trivial for `q | k`). Hence `LIMIT-Z` in full is **PROVED**;
`O3` and `E16` remain **OPEN** and no leaf label changes.

## 2. Lemma E-FORM (PROVED)

**Lemma E-FORM.** Let `q >= 2`, `rho in [0,q)`, `k >= 1`, `G = rho (mod q)`
and let `p` be a binary `q`-periodic word at the shift-`g` locus,
`g = gcd(q,k)`. At `d = q`, with `P = p^infty[:G]`, `z = rot_k(P)` and
`e_x = z_x - P_x`:

```
e_x = 0               for 0 <= x < G-k,
e_x = -Delta(x-rho)    for G-k <= x < G.
```

*Proof.* `P_x = p_x` and `z_x = P_{(x+k) mod G}`. For `x < G-k`:
`z_x = p_{x+k} = p_x`, since `g | k` and `p` is `g`-periodic. For
`G-k <= x < G`: `(x+k) mod G = x+k-G`, and `x+k-G = x+k-rho (mod q)`
because `G = rho (mod q)`, so `z_x = p_{x+k-rho} = p_{x-rho}` (again
`g | k`), i.e. `e_x = p_{x-rho} - p_x = -Delta(x-rho)`. `[]`

The support statement `e_x = 0` on `[0,G-k)` is `F(x) = 0` at the locus;
the non-locus form is Lemma E-FIX's instance reading (audited). The
verifier's Block A checks the lemma definitionally on every locus word
for every `rho`, `k <= 3q`, `q <= 6` (`2544` case-word pairs, `72000`
coordinates; `--deep` `q <= 7`: `5484`, `182838`).

## 3. Theorem PREFIX-VANISH (PROVED)

### 3.1 The `E-ID-BAND` split

Lemma E-ID-BAND ([x10-o3-period-506.md](x10-o3-period-506.md) §2, PROVED,
audited R-O3PD): in the limit regime `d = q`, `m = G+q`, `G = rho (mod q)`,
for every binary `q`-periodic `p` and every `0 <= s <= G-q`,

```
E_s = B_s + C2_s + C3_s,
B_s  = sum_{x<G-s-q} e_x e_{x+s+q} - sum_{x<G-s} e_x e_{x+s},
C2_s = sum_{j<q} Delta_j e_{s+j},
C3_s = -sum_{j<q} Delta_j e_{G-s-q+j}.
```

Throughout this section `p` is at the locus, `G = rho (mod q)` and
`G >= s+q+k` for the `s` considered; then `s <= G-q-k`, so the lemma
applies. Write

```
RD(s) := sum_{c<q} Delta(c) Delta(c+s)
```

(note `RD` is `q`-periodic in `s` and even: `RD(s) = RD(-s)`).

### 3.2 Lemma C2-VANISH

**Lemma C2-VANISH.** For `1 <= s` and `G >= s+q+k`, `C2_s = 0`.

*Proof.* If `e_{s+j} != 0` then, by Lemma E-FORM, `s+j >= G-k`. But
`j <= q-1` gives `s+j <= s+q-1 <= G-k-1`. `[]`

### 3.3 Lemma VANISH-A

**Lemma VANISH-A.** For `1 <= s <= k-q-1`, `B_s = -RD(s)` and
`C3_s = RD(s)`; hence `E_s = 0`.

*Proof.* (i) *First band sum.* Its index `x` ranges over `[0,G-s-q)`. If
`e_x != 0` then `x >= G-k`; and `e_{x+s+q} != 0` needs `x+s+q >= G-k`,
while `x < G-s-q` gives `x+s+q < G`. So both indices lie in `[G-k,G)`
and the summand is `(-Delta(x-rho))(-Delta(x+s+q-rho))`; the effective
range is `x in [G-k, G-s-q-1]`, of length `k-s-q >= 1`.

(ii) *Second band sum.* If `e_x != 0` then `x >= G-k`, and `x < G-s`
gives `x+s < G`; also `x+s >= G-k+s >= G-k`. So the effective range is
`x in [G-k, G-s-1]`, of length `k-s`, and the summand is
`Delta(x-rho)Delta(x+s-rho)`.

(iii) The difference. Put `a := G-k-rho`, so `a = -k (mod q)`. With
`y = x-(G-k)` the two sums are `sum_{y<k-s-q} Delta(a+y)Delta(a+y+s)` and
`sum_{y<k-s} Delta(a+y)Delta(a+y+s)`, hence

```
B_s = -sum_{y=k-s-q}^{k-s-1} Delta(a+y) Delta(a+y+s).
```

Substituting `u = a+y+s` (so `u` runs over `-q, ..., -1`, all residues,
and `Delta(a+y) = Delta(u-s)`):

```
B_s = -sum_{u=-q}^{-1} Delta(u-s) Delta(u)
    = -sum_{v=0}^{q-1} Delta(v) Delta(v+s) = -RD(s).
```

(iv) *The `C3` term.* The index `G-s-q+j` ranges over `[G-s-q, G-s-1]`,
and `s <= k-q-1` gives `G-s-q >= G-k+1 > G-k`, so all indices lie in
`[G-k, G)`. By Lemma E-FORM, `e_{G-s-q+j} = -Delta(j-s-q) = -Delta(j-s)`,
and

```
C3_s = -sum_j Delta(j) (-Delta(j-s)) = sum_j Delta(j) Delta(j-s) = RD(s).
```

(v) With Lemma C2-VANISH, `E_s = -RD(s) + 0 + RD(s) = 0`. `[]`

### 3.4 Lemma VANISH-B

**Lemma VANISH-B.** For `k-q <= s <= k-1`, the first band sum is empty and
`B_s + C3_s = 0`; hence `E_s = 0`.

*Proof.* (i) The first band sum needs `x < G-s-q <= G-k` (since
`s >= k-q`) together with `x >= G-k` for `e_x != 0`: empty.

(ii) The second band sum is `sum_{x=G-k}^{G-s-1} Delta(x-rho)Delta(x+s-rho)`
(the range is nonempty because `s <= k-1`), so `B_s` is minus that. With
`a = G-k-rho = -k (mod q)` it is `sum_{y<k-s} Delta(a+y)Delta(a+y+s)`.

(iii) In `C3_s`, `e_{G-s-q+j} != 0` iff `G-s-q+j >= G-k`, i.e.
`j >= s+q-k`; then `e = -Delta(j-s-q) = -Delta(j-s)`. Hence

```
C3_s = sum_{j=s+q-k}^{q-1} Delta(j) Delta(j-s).
```

(iv) Reindex both sums by the same product: in `C3` put `c = j-q`, running
over `[s-k, -1]`, giving `sum_c Delta(c) Delta(c-s)`; in `-B_s` put
`b = a+y`, running over `[-k, -s-1]`, giving
`sum_b Delta(b) Delta(b+s)`; with `c = b+s` this is the same range and the
same product. `[]`

### 3.5 Lemma VANISH-C and the theorem

**Lemma VANISH-C.** For `s >= k`, `B_s = 0` and `C3_s = 0`; hence (with
Lemma C2-VANISH) `E_s = 0`.

*Proof.* In the first band sum, `x >= G-k` would give
`x+s+q >= G-k+k+q = G+q > G-1`, so `e_{x+s+q} = 0`; in the second,
`x+s >= G`, so `e_{x+s} = 0`. For `C3`, every index
`G-s-q+j <= G-s-1 <= G-k-1` is below `G-k`. `[]`

**Theorem PREFIX-VANISH.** Let `q >= 2`, `rho in [0,q)`, `k >= 1`,
`s >= 1`, `G = rho (mod q)` with `G >= s+q+k`, and let `p` be a binary
`q`-periodic word at the shift-`gcd(q,k)` locus. Then at `d = q`

```
E_s = D_{s+q} - D_s = 0,   and hence   L_s(q,rho,k)(p) = 0.
```

*Proof.* `s <= G-q-k <= G-q`, so Lemma E-ID-BAND applies. Exactly one of
`s <= k-q-1`, `k-q <= s <= k-1`, `s >= k` holds (the first case is empty
for `k <= q+1`, the second for `k = 1`), and Lemmas VANISH-A, VANISH-B,
VANISH-C give `E_s = 0` in the three cases. `L_s` is `E_s` at any instance
with `G = rho (mod q)` and `G >= s+q+k` by Lemma M-IND and Corollary
`L-IND` (audited). `[]`

**Corollary REV-Z-INDEPENDENT.** For every `q >= 2`, `rho in [0,q)` and
`k >= 1`, `locus(gcd(q,k)) <= zeros({L_s : s >= 1})`.

**Corollary LIMIT-Z (jointly with the audited LIMIT-CONTAIN).** For every
`q >= 2`, `rho in [0,q)` and `k >= 1`, `zeros({L_s : s >= 1})` equals the
shift-`gcd(q,k)` locus.

*Proof.* The inclusion `zeros <= locus` is Corollary LIMIT-CONTAIN
(audited, R-O3LZ) for `q ∤ k`, and for `q | k` (`g = q`) the locus is
everything. The reverse is Theorem PREFIX-VANISH. `[]`

This is the same conclusion as Theorem LIMIT-Z of the audited revz packet
(R-O3RZ); see Sec. 1.2 for the recorded status conflict. The proof here is
independent of the junction decomposition: it uses only Lemma E-ID-BAND,
Lemma E-FORM and `q`-periodicity of `p` and `Delta`.

## 4. Theorem S0-BOUND-MID (PROVED)

### 4.1 The statement and proof

**Theorem S0-BOUND-MID.** Let `q >= 2`, `rho in [0,q)` and `k >= 1` with
`q ∤ k`. Let `s0 := min{s >= k : s = rho (mod q)}`. Then
`s0 <= q+k-1` and

```
S0(q,rho,k) <= s0 <= q+k-1.
```

*Proof.* `s0 = k + ((rho-k) mod q)`, so `k <= s0 <= k+q-1`. By Theorem
ID-CUT ([x10-o3-period-506.md](x10-o3-period-506.md) §4, PROVED, audited
R-O3PD): `L_{s0}(q,rho,k) = -cut_k` as forms. Let `p` be primitive with
`cut_k(p) = 0`; Lemma CUT-A-KERNEL (audited) makes `k` a period of `p`, so
`minperiod(p) | gcd(q,k)`, and `gcd(q,k) < q` because `q ∤ k`; but
`minperiod(p) = q`. Contradiction. Hence every primitive `p` has
`L_{s0}(p) != 0`, so `LIMIT-FORCE(q,rho,k,s0)` holds and
`S0(q,rho,k) <= s0`. `[]`

The theorem does not touch the `q | k` case: then `cut_k = 0` identically
and `S0 = infinity` (at the locus every `L_s` vanishes, and the locus is
everything).

### 4.2 Comparison with the recorded bounds

- Theorem S0-BOUND (audited R-O3S0-2): `S0 <= 4k+9q`. The new bound is
  smaller for every `k >= 1` (their difference is `3k+8q+1 > 0`).
- Corollary S0-BOUND-STRONG (audited R-O3PD): for `t < q`,
  `S0(q,rho,t) <= min(q+rho, q+t-1)`. The `q+rho` half does **not** extend
  to `k > q+rho`: at `(q,rho,k) = (8,5,21)` the exact value is `20 > 13`
  (COMPUTED exact; the same value as in the audited idcut note §4 item 2).
  The new bound gives `S0(8,5,21) = 20 <= 28`, consistent.

### 4.3 Exact values (COMPUTED exact)

The verifier computes `S0` exactly over all primitive words for `q <= 6`
(`--deep`: `q <= 8`, which adds the `q = 7, 8` columns below) and every
`k <= 3q`, `q ∤ k`:

| `q` | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|
| `max S0` (`k <= 3q`) | 4 | 7 | 10 | 13 | 16 | 19 | 22 |
| `max S0` (`k < q`) | 1 | 2 | 3 | 5 | 5 | 9 | 9 |

The maximum over `k <= 3q` is `3q-2` for every scanned `q`; no sharpness
of the bound `q+k-1` is claimed (it is not attained at `q <= 6`). The
`k < q` row is exactly the pin `E_maxima = (1,2,3,5,5,9,9)`
of [verify_506_x10_o3_period.py](verify_506_x10_o3_period.py), reproduced
here by an independently written block. The two recorded witnesses are
`S0(8,5,21) = 20` and `S0(8,4,21) = 4`.

## 5. Theorem MID-COVER (PROVED)

### 5.1 The theorem

**Theorem MID-COVER.** Let `q >= 2`, `d = q`, `G = rho (mod q)` with
`G >= 5q+1`, and let `L` be admissible (`5(G+q) < 6L` and `L <= G`). Let
`k` be non-orbit with `1 <= k <= (G-2q+1)/2`. Then `E-FORCE` holds at the
instance `(q,d,G,L,k)` and `ROT-CLS-(1)` holds for every `h = m-L`.

*Proof.* Put `S0 := q+k-1`. By Theorem S0-BOUND-MID,
`LIMIT-FORCE(q,rho,k,S0)` holds. Two side conditions:

- `G >= S0+q+k = 2q+2k-1`, since `2k <= G-2q+1`.
- `S0 <= L-q-1`, i.e. `k <= L-2q`. From `2k <= G-2q+1` we get
  `6k <= 3G-6q+3 <= 5G-7q` (as `2G >= q+3`, true for `G >= 5q+1`), so
  `k <= 5(G+q)/6 - 2q < L-2q` because `L > 5(G+q)/6`.

Theorem LIMIT-REDUCTION (audited R-O3F, R-O3L) gives `E-FORCE`, and
Theorem EFORCE-ROTCLS (audited R-O3R-3) gives `ROT-CLS-(1)`. `[]`

**Corollary MID-COVER-MIRROR.** Under the same hypotheses on `q`, `G`, `L`,
if `k` is non-orbit with `(G+2q-1)/2 <= k < G`, then `E-FORCE` and
`ROT-CLS-(1)` (every `h`) hold.

*Proof.* `k' := G-k` satisfies `1 <= k' <= (G-2q+1)/2` and is non-orbit;
apply Theorem MID-COVER at `k'` and transfer `E-FORCE` back with Theorem
REFL (audited bijection), then `ROT-CLS-(1)` with EFORCE-ROTCLS. `[]`

**Corollary MID-RANGE.** In the middle range `q <= k <= G-q`
(`min(k,G-k) >= q`), every non-orbit `k` outside the window

```
(G-2q+1)/2 < k < (G+2q-1)/2
```

is covered by Theorem MID-COVER or Corollary MID-COVER-MIRROR. The window
contains at most `2q-1` integer values (`2q-1` for even `G`, `2q-2` for odd
`G`), and it lies inside `[q, G-q]` because `G >= 5q+1 >= 4q-1`.

### 5.2 The boundary is exact for the method

**Lemma BOUNDARY-ARITH.** Let `q >= 2`, `k >= 1` and `G` be integers. The
proved bound `S0 <= q+k-1` satisfies `G >= S0+q+k` if and only if
`2k <= G-2q+1`.

*Proof.* `G >= 2q+2k-1` iff `2k <= G-2q+1`. `[]`

So the window is exactly the set of `k` where every currently proved `S0`
bound fails LIMIT-REDUCTION's `G` condition; at its lower edge the bound
misses by one or two (`G-2k-2q+1` is `-1` or `-2`). Whether the reduction
applies inside the window is a case-by-case computed fact about the true
`S0` (for the instance `(q,d,G,L,k) = (8,8,44,44,21)` and `rho = 4` one has
`S0 = 4` and the condition holds; at `rho = 5`, `S0 = 20` and it fails;
this is the audited idcut note's witness). No bound settling the window as
a class is proved.

### 5.3 What the theorem adds

- Theorem E-FORCE-K gives `k <= d-q = 0` at `d = q`: nothing.
- The short end `t = G-k < q` is `k >= G-q+1`, contained in the mirror
  range when `G >= 4q-3`; at `d = q` this is not new, the short end being
  settled for every `d` by Corollary SHORT-CLOSE-ALL at `d = q` (R-O3PD)
  together with Corollary SHORT-FORCE for `d >= 2q` (R-O3SH).
- With the audited `S0 <= 4k+9q` the reduction needed `G >= 5k+10q`,
  i.e. `k <= (G-10q)/5`; the new range `k <= (G-2q+1)/2` is strictly larger
  for every `G >= 1`. The genuinely new part is the middle stretch
  `q <= k <= (G-2q+1)/2` and its mirror.

The verifier's Block E checks `E-FORCE` and `ROT-CLS-(1)` definitionally in
the word model for `q <= 5` (`--deep`: `q <= 6`), every `rho`, admissible
`L`, and every non-orbit `k` in both ranges: `118` instances, `50256`
`E`-scans and `61588` `D`-scans (`--deep`: `214`, `188604`, `231040`); no
primitive `E`-zero or `D`-zero word occurs.

## 6. What remains

- **The window** `(G-2q+1)/2 < k < (G+2q-1)/2` at `d = q`: **OPEN**. It
  needs a sharper `S0` bound, a non-vanishing argument at `s = G-q-k` (or
  another separator such as `BASE-11` at the lag `s = G-d`), or the
  general-`p` junction analysis. No such argument is obtained here. The
  window is not claimed to be empty: it may contain `k` whose true `S0`
  satisfies the reduction, but that is a case-by-case computed fact.
- **`LIMIT-Z`**: the reverse inclusion is proved in Sec. 3 (and was proved
  in the audited revz packet); the conflict in Sec. 1.2 is a bookkeeping
  matter, not a mathematical gap that this note can find.
- **`E-FORCE` for `rho != 0` in general** and **`ROT-CLS-(1)` for `h >= 2d`
  in general**: **OPEN** (unchanged; the window is the remaining part at
  `d = q`).
- **`c = 3`**: **NOT STARTED**.
- **O3** stays **OPEN** and `E16` stays **OPEN**; no leaf upgraded;
  milestone 2 not complete.

## 7. Verification

[verify_506_x10_o3_middle.py](verify_506_x10_o3_middle.py), standard
library only, exact integers, no randomness, no floating point in any
decision; the `2m`-circle bit-mask pair-count engine
`n_11(W,s) = popcount(W & rot(W,s))`, the `e`-vector and the `q`-periodic
`Delta`. Every count is an `expect` against `PINS` (or `DEEP_PINS`), every
failure is fatal, and `main` returns nonzero.

- **A** (`2544` case-word pairs, `72000` coordinates; `--deep` `5484`,
  `182838`). Lemma E-FORM definitionally on every locus word, every
  `rho`, `k <= 3q`, `q <= 6` (deep `q <= 7`).
- **B** (`27240` evaluations; case split `A 10832`, `B 9080`, `C 7328`).
  At the locus: the `E-ID-BAND` decomposition recomputed from the
  definitional defect, `C2_s = 0`, `B_s = -RD(s)` and `C3_s = RD(s)` in
  case `A`, first band sum `0` and `B_s+C3_s = 0` in case `B`, `B_s = C3_s
  = 0` in case `C`, and `E_s = 0` in every case. All three cases are
  nonempty.
- **C** (`278` cases, `19440` word checks, `28864` prefix checks;
  `--deep` `406`, `52208`, `77504`). For every word: the zero set of
  `{L_s : 1 <= s <= 2q}` equals the locus (per word, not only as sets),
  for every `rho`, `k <= 2q`, `q <= 7` (deep `q <= 8`); the prefix
  `s < k` checks are counted separately.
- **D** (`8424` ID-CUT evaluations at `s0`; `--deep` `67560`). Exact `S0`
  over all primitive words (`q <= 6`, deep `q <= 8`, `k <= 3q`, `q ∤ k`)
  with the bound `S0 <= q+k-1` asserted case by case, the pinned maxima
  and the witnesses `S0(8,5,21) = 20`, `S0(8,4,21) = 4`; and
  `L_{s0}(p) = -cut_k(p)` for every word `p` at
  `s0 = min{s >= k : s = rho (mod q)}`, the identity behind the bound.
- **E** (`118` instances, `50256` `E`-scans, `61588` `D`-scans; `--deep`
  `214`, `188604`, `231040`). Definitional `E-FORCE` and `ROT-CLS-(1)` at
  `d = q`, `q <= 5` (deep `q <= 6`), every `rho`, admissible `L`,
  non-orbit `k` in the two ranges of Sec. 5.
- **F** (`1189236` checks). The side-condition arithmetic for `q <= 200`,
  `rho in [0,q)`, five `G` classes and every admissible sampled `L`:
  admissibility, `k <= L-2q`, `S0 = q+k-1 <= L-q-1`,
  `G >= S0+q+k`, and the mirror arithmetic.
- **M** (`--mutate`): `10/10` semantic mutations caught (support start,
  tail sign, case-`A` sign, case-`B` target, case-`C` threshold, locus
  shift, `s0` residue, linear `cut`, primitive filter, corollary `S0`).

Default `OK` in about `2` s, `--deep` `OK` in about `5` s, `--mutate`
`10/10` in about `4` s, about `11` MB peak.

## 8. Ledger

**Question.** At `d = q` (exactly `eps = 1/20`), can the middle `k` range
be advanced: by the missing `LIMIT-Z` direction on the prefix `s < k`, by a
non-vanishing argument, or by a sharp boundary lemma? Which `S0` bound and
which `k` range follow?

**Result.** (i) The reverse inclusion of `LIMIT-Z` is proved independently
of `REV-Z`: at the shift-`gcd(q,k)` locus, `L_s = 0` for every `s >= 1`, by
the three-case split of Lemma E-ID-BAND (Theorem PREFIX-VANISH). With the
audited Corollary LIMIT-CONTAIN this is `LIMIT-Z` in full; the record
labels that statement both PROVED (R-O3RZ) and CONJECTURE (R-O3LZ-2,
R-O3IC-1, period note), a conflict documented in Sec. 1.2 and not resolved
here. (ii) `S0(q,rho,k) <= q+k-1` for `q ∤ k` (Theorem S0-BOUND-MID), from
Theorem ID-CUT and Lemma CUT-A-KERNEL; exact maxima `3q-2` in the scan
`q <= 8`. (iii) At `d = q`, for admissible `L` and non-orbit `k` outside
the window `(G-2q+1)/2 < k < (G+2q-1)/2` (at most `2q-1` values), `E-FORCE`
and `ROT-CLS-(1)` hold (Theorem MID-COVER and mirror). The window is
exactly where the proved `S0` bound fails LIMIT-REDUCTION's `G` condition
(Lemma BOUNDARY-ARITH) and stays OPEN. `E16` and `O3` stay OPEN; no leaf
upgraded; milestone 2 not complete; `c = 3` not started.

**Epistemic class.** Analytical proofs: Lemma E-FORM, Lemmas C2-VANISH,
VANISH-A, VANISH-B, VANISH-C, Theorems PREFIX-VANISH, S0-BOUND-MID,
MID-COVER, Corollaries MID-COVER-MIRROR and MID-RANGE, Lemma
BOUNDARY-ARITH (using the audited imports ID-CUT, CUT-A-KERNEL,
LIMIT-REDUCTION, REFL, EFORCE-ROTCLS, LIMIT-CONTAIN). Imported audited:
the `c = 2` normal form, `C2-DEFECT`, `E-SYSTEM`, E-FIX, E-ID-BAND,
M-IND, `L-IND`, BASIS-2. Exact finite computations, complete only for the
stated ranges: Blocks A-F. The window's true `S0` values are case-by-case
computed facts, not a proof. No Lean.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`;
binary alphabet in the defect and finite sections; `G >= L` where the
two-arc instance is used; `G = rho (mod q)`; `d = q` in Secs. 2, 3, 5 and in
the `S0` identity; exact arithmetic; `p` ranges over every binary
`q`-periodic word; primitivity and non-orbit only where stated. Lemma
E-ID-BAND and Theorem ID-CUT are used at their audited scope (R-O3PD).

**Evidence.** Secs. 2-5 and
[verify_506_x10_o3_middle.py](verify_506_x10_o3_middle.py) (default `OK`,
`--deep` `OK`, `--mutate` `10/10`; the pins are listed in Sec. 7; about
`11` MB peak), plus the audited statements listed in Sec. 1 at their
audited scope.

**Failed approaches.** None new, and none retried: (i) the `d = q`
junction split is locus-only and is not used; (ii) `LIMIT-FORCE(1)` is
false (R-O3RZ-1) and is not used; (iii) unrestricted `q`-periodicity is
refuted and not retried; (iv) rotation arguments (refuted at `q = 6`) are
not used; (v) plain reversal `D_s = D_{m-s}` and the set equality
`Z_L(k) = Z_L(G-k)` are not claimed (REFL is used as a bijection only);
(vi) the fixed-instance span certificate near `G` (R-O3S-5) is not used;
(vii) the `S0 <= q+rho` bound does not extend to `k > q+rho` (witness
`(8,5,21)`), so no attempt is made to push it; (viii) the window is not
claimed empty and no case-by-case computed `S0` there is turned into a
bound.

**Recommended next packet.** (i) An independent audit of this note and
verifier, in particular of the case split in Sec. 3 and of the `S0` bound's
use of ID-CUT, and an explicit resolution of the `LIMIT-Z` status conflict
of Sec. 1.2. (ii) The window `(G-2q+1)/2 < k < (G+2q-1)/2` at `d = q`:
a sharper bound on `S0(q,rho,k)` for `k >= q`, or a non-vanishing argument
at `s = G-q-k` / a separator at the lag `s = G-d`. (iii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3middle-20261223` (tip
`64076573`), based on `origin/optimal-noisy` (`b7e156a5`, merged again at
`6d3a74d8`); signed commit with `Co-authored-by` per AGENTS.md (see the
final commit of the branch for the hash). Independent audit R-O3MD-1..3 on
`research/506-s50-o3middleaudit-20261223`.

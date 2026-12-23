# O3 `c = 2` at `d = q`: the E-FORCE short-end remainder has no remaining sub-item (the audited period packet settles it), and at the actual frontier -- the middle window -- `S0 <= s0` is a new in-window cover while a `k`-uniform non-orbit `S0` bound is the exact missing input (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note with one new proved cover theorem, exact finite
checks, and a record reconciliation; NOT independently audited.** No Lean
formalization, no milestone completion, no leaf upgraded. Issue #506,
milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3forceshort2-20261223`, based on `origin/optimal-noisy`.
The exact verifier is
[verify_506_x10_o3_forceshort2.py](verify_506_x10_o3_forceshort2.py)
(standard library only; default `OK` in about `35` s, `--deep` `OK` in about
`2` s, `--mutate` `4/4` caught, `11.5` MB peak).

This packet was asked for the next decisive step of the `E-FORCE` short-end
remainder (`G-k in [1,q-1]`, `q ∤ k`; rank 2 of the merged m2-stat-core
recommendation, directive D16(b)), "either a proved statement that closes one
named remaining sub-item of the short-end case analysis (state exactly
which), or a sharp boundary lemma showing precisely what is missing and
why", after the merged O3-middle audit R-O3MD-1..3.

It continues the audited chain
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) (R-O3FS-1..6),
[x10-o3-force-506.md](x10-o3-force-506.md) (R-O3F-1..4),
[x10-o3-claim-506.md](x10-o3-claim-506.md) (R-O3CL-1..2),
[x10-o3-fend-506.md](x10-o3-fend-506.md) (R-O3FD-1),
[x10-o3-short-506.md](x10-o3-short-506.md) (R-O3SH-1..3),
[x10-o3-period-506.md](x10-o3-period-506.md) (R-O3PR-1..4) with its merged
audit (R-O3PD-1..2), and
[x10-o3-middle-506.md](x10-o3-middle-506.md) with its merged audit
(R-O3MD-1..3). **All repairs stay in force.** The record reconciliation of
[x10-o3-period-status-506.md](x10-o3-period-status-506.md) is read and
extended in Sec. 2.3.

What is obtained:

- (1) **The named sub-items of the short-end case analysis are all settled;
  none remains.** The last ones were `S0(q,rho,t) <= q+t-1` for general `q`
  and the `SHORT-CLOSE` chain at `d = q`: both are now theorems (Corollary
  S0-BOUND-STRONG and Corollary SHORT-CLOSE-ALL of
  [x10-o3-period-506.md](x10-o3-period-506.md) §5, audited PASS with
  R-O3PD-1..2), and the `d >= 2q` half is Corollary SHORT-FORCE (audited
  R-O3SH). The later OPEN rows of
  [x10-o3-fend-506.md](x10-o3-fend-506.md) §0 and the
  [m2-stat-core-506.md](m2-stat-core-506.md) "last explicit gap" sentence are
  **stale**: they do not cite the period packet, and no note refutes it
  (Sec. 2.3, a JUDGEMENT about the record, not new mathematics). So the
  packet's first alternative is answered with the empty remaining list, not
  by a new closure.
- (2) **The actual frontier at `d = q` is the middle window**
  `(G-2q+1)/2 < k < (G+2q-1)/2` of Theorem MID-COVER
  ([x10-o3-middle-506.md](x10-o3-middle-506.md) §5, audited R-O3MD). Two
  statements about it:
  - **Theorem MID-COVER-S0 (PROVED HERE, Sec. 3.2):** the sharper exact
    bound `S0(q,rho,k) <= s0`, `s0 := min{s >= k : s = rho (mod q)}`, of
    Theorem S0-BOUND-MID (audited) replaces `S0 <= q+k-1` in the boundary
    arithmetic. Within the window this covers a strict part that MID-COVER
    does not cover at all: `12276` of `57816` window instances at `q <= 24`
    (deep `25382` of `115427` at `q <= 30`), and `712` of `712` window
    instances at `k <= 4q`, `q <= 8`, are covered by the true `S0`
    (COMPUTED exact).
  - **Conjecture NONORBIT-S0 (OPEN, Sec. 4):** for a non-orbit pair
    (`q ∤ k`, `rho != k mod q`) and `k >= q`, the exact values at `q <= 8`
    are `S0 <= q-1` (maxima `1,1,2,3,4,5,6` for `q = 2..8`), while at the
    orbit `rho = k mod q` the maxima are `3q-2`. **NONORBIT-S0 implies that
    every window instance with `G >= 6q-3` is covered** (Lemma
    NONORBIT-COVER, PROVED HERE, Sec. 4.3, with the arithmetic checked at
    `31,799,804` inequalities for `q <= 200`). Only `G <= 6q-4` would
    remain, where `k <= 4q-3` and the exact `S0` already covers every
    window instance at `q <= 8`.
- (3) `E-FORCE` for `rho != 0` in general, `ROT-CLS-(1)` for `h >= 2d` in
  general, the window, and `c = 3` (**NOT STARTED**) remain.
  **O3 stays OPEN; E16 stays OPEN; no leaf upgraded; milestone 2 not
  complete.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma PERIOD, `L_{s+q} = L_s` for every `s >= k`, all `q` | **imported audited** ([x10-o3-period-506.md](x10-o3-period-506.md) §3.2, R-O3PD) |
| 2 | Theorem ID-CUT, `L_s = -cut_k` at every `s >= k`, `s = rho (mod q)` | **imported audited** (period note §4, R-O3PD) |
| 3 | `S0(q,rho,t) <= q+t-1`, `t < q` | **imported audited** (Corollary S0-BOUND-STRONG, period note §5.1, R-O3PD) |
| 4 | `E-FORCE` and `ROT-CLS-(1)` (every `h`) at the `d = q` short-end remainder | **imported audited** (Corollary SHORT-CLOSE-ALL, period note §5.2, R-O3PD item 3 PASS) |
| 5 | `E-FORCE` and `ROT-CLS-(1)` at the short end for `d >= 2q` | **imported audited** (Corollary SHORT-FORCE, [x10-o3-short-506.md](x10-o3-short-506.md) §3.2, R-O3SH) |
| 6 | Remaining sub-items of the short-end case analysis | **NONE** (Sec. 2.1) |
| 7 | Status of the short-end remainder in the record | **JUDGEMENT** (Sec. 2.3): the OPEN rows of [x10-o3-fend-506.md](x10-o3-fend-506.md) §0 are stale relative to the audited period proof; no gap-map label changed |
| 8 | Theorem MID-COVER-S0 (in-window cover from `S0 <= s0`) | **PROVED HERE** (Sec. 3.2) |
| 9 | Exact interval identity for the `S0` cover | **PROVED HERE** (Sec. 3.3), recomputed at `57816` (deep `115427`) window instances |
| 10 | Non-orbit exact `S0 <= q-1` for `k >= q`, `k <= 3q`, `q <= 8` (`q = 8` with `--deep`) | **COMPUTED exact** (Sec. 4.1) |
| 11 | NONORBIT-S0 for all `q,rho,k` | **OPEN** (Conjecture, no counterexample) |
| 12 | NONORBIT-S0 covers every window instance with `G >= 6q-3` | **PROVED HERE** (conditional, Sec. 4.3) |
| 13 | Window instances at `k <= 4q`, `q <= 8`, covered by the true `S0` | **COMPUTED exact** (`712/712`, Sec. 4.4) |
| 14 | The middle window `(G-2q+1)/2 < k < (G+2q-1)/2` at `d = q` | **OPEN** (unchanged) |
| 15 | `E-FORCE` for `rho != 0` in general / `ROT-CLS-(1)` for `h >= 2d` | **OPEN** (unchanged) |
| 16 | `c = 3` | **NOT STARTED** |
| 17 | O3 / E16 / leaves | **UNCHANGED, O3 OPEN, E16 OPEN**; no leaf upgraded, milestone 2 not complete |

Labels used: **PROVED** (a complete argument in this note or an imported
audited theorem at its audited scope), **COMPUTED exact** (an exact finite
computation, complete only for the stated range), **CONJECTURE**, **OPEN**,
**JUDGEMENT** (a reading of the record, not a theorem), **NOT STARTED**.
There is no floating-point computation.

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with `S = X A`,
`T = X X` (Lemma `C2-FORM`, imported audited): `m` with `5m < 6L`,
`d in [1,m)`, `G = m-d`, `r = m mod d`, `u = w[:d] in {0,1}^d`,
`w = u^{floor(m/d)} u[:r]` the length-`m` prefix of the `d`-periodic word
`p = u^infty` (R-RC1-1), `q` the minimal period of `u` (so `q | d`),
`P = w[:G]`, `v = w[G:m]`, `z = rot_k(P)`, `S = w+v+z`, `T = w+w`,
`h := m-L` (the overlap parameter of `C2-FORM`, disambiguated from the
genome length by R-O3C2-5). In the regime `G >= L` one has `h >= d`. At
`d = q` the normal form is `m = G+q`, `w = p^infty[:G+q]`.

Write `d = q D0`, `G = q T + rho` with `0 <= rho < q`,
`Delta_a := p_{a+rho} - p_a`, `F(a) := p_{a+k} - p_a`,
`t := G-k` and `cut_t(p) := sum_c (p_c - p_{c+t})^2`. The defect is
`D_s := n_11(S,s) - n_11(T,s)` and `E_s := D_{s+q} - D_s`. The `E`-system is
`E_s` for `1 <= s <= L-q-1`, and `Z_L := {p : E_s(p) = 0 for every
1 <= s <= L-q-1}`. The limit form is

```
L_s(q,rho,k) := E_s at any instance with G = rho (mod q) and G >= s+q+k
                (well defined in G by Lemma M-IND and independent of d by Corollary L-IND, audited)
S0(q,rho,k)  := the least S such that no primitive p has L_s(p) = 0
                for every 1 <= s <= S
s0(q,rho,k)  := min{s >= k : s = rho (mod q)} = k + ((rho-k) mod q)
```

`k` is a **non-orbit** when `q ∤ k` and `q ∤ (G-k)`; `E-FORCE` (at a
non-orbit `k`) is `Z_L` primitive-free, and it implies `ROT-CLS-(1)` for
every `h` by Theorem EFORCE-ROTCLS (audited, R-O3R-3). Theorem REFL
(audited, R-O3SH-2) states `D_s(G,k,p) = D_s(G,G-k,p')` for
`p'_j := p_{rho-1-j mod q}`, a bijection of the primitive words; hence
`E-FORCE` at `k` is equivalent to `E-FORCE` at `G-k` (the set equality
`Z_L(k) = Z_L(G-k)` is not claimed).

For a binary `q`-periodic word `p` all indices are read modulo `q`. The
shift-`g` locus is `locus(g) := {p : p_i = p_{i+g}}` with `g = gcd(q,k)`; it
equals `{p : minperiod(p) | g}`.

The limit form used by the verifier is the explicit form of the audited
Theorem LIMIT-FORM (period note §3.1), cross-checked against the
definitional `E_s` in verifier block A:

```
L_s = -R(s) + sum_{j<q} Delta_j (F(s+j) - F(rho-s+j)),   s >= k,
R(s) := sum_c F(c) F(c+s).
```

**Repairs in force (not reopened here).** R-O3PR-1..4, R-O3PD-1..2,
R-O3MD-1..3, R-O3FS-1..6, R-O3F-1..4, R-O3CL-1..2, R-O3FD-1, R-O3SH-1..3,
R-O3SB-1..6, R-O3IC-1..3, R-O3S0-1..6, R-O3RZ-1..2, R-O3LZ-1..4,
R-O3L-1..6, R-O3DF-1, R-O3M-1..3, R-O3S-1..5, R-O3R-1..6, R-O3E-1..3,
R-O3B11-1..3 and the base/rotcls repairs. In particular: `LIMIT-FORCE(1)` is
**false** (R-O3RZ-1) and is not used; unrestricted periodicity is **refuted**
(`539` of `1024` at `q = 8`, R-O3FS-5) and is not retried (Lemma PERIOD is the
restricted statement `s >= k`); rotation closure is refuted at `q = 6` and is
not used; `LIMIT-Z` is **PROVED** per the audited resolution R-O3MD-1 (the
CONJECTURE labels R-O3LZ-2/R-O3IC-1 are stale) and is not needed here; the
`d = q` junction split is locus-only; the fixed-instance span certificate
fails for `k` near `G` (R-O3S-5); the remainder set is
`{k : G-k in [1,q-1], q ∤ k}` (R-O3S0-1); the `rho = 0` periodicity is
E-RHO0's all-`s` circulant form, not `ID-CUT-0` (R-O3FS-5).

## 2. The short-end remainder: every named sub-item is settled

### 2.1 The sub-items and their settling entries

The short-end remainder is the set `G-k in [1,q-1]`, `q ∤ k` (R-O3S0-1),
with `k` non-orbit. The case analysis accumulated the following named
sub-items; each now has a settling result at its audited scope.

| sub-item | status when named | settling result |
|---|---|---|
| Lemma PERIOD: `L_{s+q} = L_s` for `s >= t`, `t < q` | [x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) §4.1 **COMPUTED exact** (`q <= 12`) | [x10-o3-period-506.md](x10-o3-period-506.md) §3.2 **PROVED** for every `q,rho,k,s >= k`; audit R-O3PD item 1 PASS (R-O3PD-2) |
| ID-CUT: `L_{q+rho} = -cut_t` | forceshort §3.1 **CONJECTURE** (R-O3SB-6, R-O3IC-2) | period note §4 **PROVED** for every `q` (at `s >= k`, `s = rho (mod q)`); audit item 1 PASS |
| `S0(q,rho,t) <= q+t-1` | forceshort §0 row 8 **OPEN** | period note §5.1 Corollary S0-BOUND-STRONG **PROVED**; audit item 2 PASS |
| `SHORT-CLOSE`: the bound gives `E-FORCE` and `ROT-CLS-(1)` at the remainder | forceshort §4.3 **PROVED, conditional on the bound** | period note §5.2 Corollary SHORT-CLOSE-ALL **PROVED on the audited imports** (hypothesis discharged); audit item 3 PASS |
| `d >= 2q` half | [x10-o3-short-506.md](x10-o3-short-506.md) §3.2 **PROVED** | unchanged (Corollary SHORT-FORCE, R-O3SH) |

The period review records the statuses verbatim: "E-ID-BAND/LIMIT-FORM/
PERIOD/ID-CUT/S0-BOUND-STRONG/TAIL-LOCUS/SHORT-CLOSE-ALL are proved
(SHORT-CLOSE-ALL on audited imports)" and "The note claims SHORT-CLOSE-ALL
'PROVED on the audited SHORT-CLOSE imports' and states the short end is
settled for every d on those imports; this is supported by the proved
S0/ID-CUT/PERIOD plus audited
SHORT-CLOSE/SHORT-FORCE/REFL/EFORCE-ROTCLS/LIMIT-REDUCTION"
([x10-o3-period-506-review.md](x10-o3-period-506-review.md) §0 items 1-2,
both **PASS**).

Consequently, at the audited scope, `E-FORCE` holds and `ROT-CLS-(1)` holds
for every `h` at every admissible short-end instance, for every `d`, `q`,
`rho` and `L`. **No named sub-item of the short-end case analysis remains
open.** This is not a new proof: it is the audited chain read in full.

### 2.2 What is not claimed

This does **not** close `c = 2`, `O3` or `E16`. The `E-FORCE` range
`min(k,G-k) >= q` at `d = q` (the middle window, Sec. 3) stays open, as do
`E-FORCE` for `rho != 0` in general and `ROT-CLS-(1)` for `h >= 2d` in
general. `c = 3` is not started. The short end is one range of the case
analysis, not the whole leaf.

### 2.3 The record conflict and its resolution (JUDGEMENT)

The record contains both OPEN and settled readings of the short end:

| record | merge state | statement |
|---|---|---|
| [x10-o3-period-506.md](x10-o3-period-506.md) §5.2, audit commit `6af4df39` | merged | `SHORT-CLOSE-ALL` proved; short end settled for every `d` |
| [x10-o3-period-status-506.md](x10-o3-period-status-506.md) | merged | the fend framing "is stale relative to the earlier audited period proof"; no new proof needed |
| [x10-o3-fend-506.md](x10-o3-fend-506.md) §0 rows 1-4, audit R-O3FD-1, commits `cb776394`, `d8f1a969` | merged | PERIOD, ID-CUT, the `S0` bound and the remainder "OPEN for general `q`" |
| [m2-stat-core-506.md](m2-stat-core-506.md) §1 | merged | "the short-end remainder G-k in [1, q-1], q ∤ k is the last explicit gap" |
| [x10-o3-middle-506.md](x10-o3-middle-506.md) §5.3, audit R-O3MD | merged, newest O3 audit | the short end is "settled for every `d` by Corollary SHORT-CLOSE-ALL at `d = q` ... together with Corollary SHORT-FORCE for `d >= 2q`" |

Reading the record:

1. The fend note does not cite the period packet at all, and its audit
   ([x10-o3-fend-506-review.md](x10-o3-fend-506-review.md)) does not mention
   it either. The m2-stat-core sentence summarizes the gap map's O3 label,
   which has been OPEN throughout, rather than the short-end sub-range.
2. The period proof is the newest audited statement on the question: in the
   history of `optimal-noisy` the period audit commit `6af4df39` ("Audit O3
   period note") is newer than the fend note and its audit (`cb776394`,
   `d8f1a969`), and the middle audit, the latest merged O3 audit, reads the
   short end as settled.
3. No note records a refutation of PERIOD, ID-CUT, S0-BOUND-STRONG or
   SHORT-CLOSE-ALL after the period audit. R-O3PD-2 corrected side-condition
   wording only, with the conclusion unchanged.

So the OPEN rows are stale labels inherited from the pre-period state, in
exactly the pattern resolved for `LIMIT-Z` by R-O3MD-1. This is a
**JUDGEMENT** about the written record: no gap-map label is changed, and the
underlying proofs are the audited ones, not re-proved here. If a future audit
found an error in the period argument, this reading would have to be
revisited; nothing in the record does.

## 3. The frontier at `d = q`: the middle window

### 3.1 The window (imported)

Theorem MID-COVER and Corollary MID-COVER-MIRROR
([x10-o3-middle-506.md](x10-o3-middle-506.md) §5.1, PROVED there, audited
R-O3MD): let `q >= 2`, `d = q`, `G = rho (mod q)` with `G >= 5q+1`, `L`
admissible (`5(G+q) < 6L`, `L <= G`) and `k` non-orbit. Then `E-FORCE` holds
at the instance and `ROT-CLS-(1)` holds for every `h`, provided

```
k <= (G-2q+1)/2     or     k >= (G+2q-1)/2        (outside the window).
```

Inside the window `(G-2q+1)/2 < k < (G+2q-1)/2` the method is OPEN. By
Lemma BOUNDARY-ARITH (middle note §5.2) the window is exactly the set where
the bound `S0 <= q+k-1` fails LIMIT-REDUCTION's `G` condition
`G >= S0+q+k`.

### 3.2 Theorem MID-COVER-S0 (PROVED)

**Theorem MID-COVER-S0.** Let `q >= 2`, `d = q`, `G = rho (mod q)` with
`G >= 5q+1`, `L` admissible (`5(G+q) < 6L`, `L <= G`), and `k` non-orbit.
Put `s0 := k + ((rho-k) mod q)`. If `s0 <= G-q-k` and `s0 <= L-q-1`, then
`E-FORCE` holds at the instance `(q,d,G,L,k)` and `ROT-CLS-(1)` holds for
every `h = m-L`.

*Proof.* Theorem S0-BOUND-MID ([x10-o3-middle-506.md](x10-o3-middle-506.md)
§4.1, PROVED, audited R-O3MD) gives `S0(q,rho,k) <= s0`: at
`s0 = min{s >= k : s = rho (mod q)}` Theorem ID-CUT gives `L_{s0} = -cut_k`,
and `cut_k` has no primitive zero by Lemma CUT-A-KERNEL. Hence
`LIMIT-FORCE(q,rho,k,s0)` holds by the definition of `S0`, and the two
hypotheses are exactly LIMIT-REDUCTION's side conditions with
`S0 := s0 <= G-q-k` and `S0 <= L-q-1`. Theorem LIMIT-REDUCTION (audited,
`d`-free after R-O3L) gives `E-FORCE`, and Theorem EFORCE-ROTCLS (audited,
R-O3R-3) gives `ROT-CLS-(1)`. `[]`

**Corollary MID-COVER-S0-MIRROR.** Under the same hypotheses on `q`, `G`,
`L`, if `s0(G-k) := (G-k) + (k mod q)` satisfies `s0(G-k) <= k-q` and
`s0(G-k) <= L-q-1`, then `E-FORCE` and `ROT-CLS-(1)` hold.

*Proof.* Apply Theorem MID-COVER-S0 at the non-orbit `G-k` (the same locus
`g = gcd(q,k)`) and transfer `E-FORCE` back by Theorem REFL (bijection),
then `ROT-CLS-(1)` by EFORCE-ROTCLS. `[]`

### 3.3 Lemma BOUNDARY-S0 (PROVED)

**Lemma BOUNDARY-S0.** Let `q >= 2`, `rho in [0,q)`, `k >= 1`,
`delta := (rho-k) mod q` and `delta' := k mod q`. Then

```
s0(k) <= G-q-k     <=>     2k + delta <= G-q,
s0(G-k) <= k-q     <=>     2k >= G+q+delta',
```

and the window `k` not covered by either side is exactly

```
{ k : G-q-delta < 2k < G+q+delta' }.
```

Its width in `2k` is `2q + delta + delta'`, where `delta + delta'` is
`rho` or `rho+q`; in `k` the width is `q+rho/2` or `(3q+rho)/2`, i.e. at
most `2q-1` integers.

*Proof.* `s0(k) = k+delta`, so the first equivalence divides by nothing and
rearranges. At `G-k`, `s0(G-k) = G-k+((rho-G+k) mod q) = G-k+delta'` since
`G = rho (mod q)`, and the condition is `G-k+delta' <= k-q`. The interval is
the complement. `delta,delta' in [0,q-1]` and `delta+delta' = rho (mod q)`
give the sum. `[]`

The verifier recomputes the interval identity at every window instance of
block D (`57816` default, `115427` deep), so the identity is exercised, not
only stated. Within the window, MID-COVER has no claim by definition
(`0` instances), while MID-COVER-S0 covers `12276` of `57816` at `q <= 24`
(deep `25382` of `115427` at `q <= 30`); a pinned strict example is
`(q,rho,G,k) = (4,0,28,11)`, where `delta = 1`, `2k+delta = 23 <= 24 = G-q`,
while `2k = 22` is strictly inside the window `(21,35)`.

## 4. The missing input: a `k`-uniform non-orbit `S0` bound

### 4.1 The exact `S0` phenomenon (COMPUTED exact)

Block C computes the exact least `S0(q,rho,k)` over all `2^q` words for
`q <= 8` (default `q <= 7`) and `k <= 3q`, separating the orbit
`rho = k mod q` (where `q | G-k`) from the non-orbit pairs:

| `q` | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|
| max `S0`, non-orbit, `k >= q` | 1 | 1 | 2 | 3 | 4 | 5 | 6 |
| max `S0`, orbit `rho = k mod q` | 4 | 7 | 10 | 13 | 16 | 19 | 22 |
| max `S0`, non-orbit, `k < q` | 1 | 1 | 2 | 5 | 4 | 9 | 9 |

(`q <= 7` in the default run, `q = 8` with `--deep`; the orbit row is
`3q-2`, the overall maximum of the middle note §4.3, so the largest exact
values are attained at the orbit.) The non-orbit `k >= q` row is `q-2` for
`q >= 3` and does not grow with `k`. At the orbit `s0 = k` and
`L_k = -cut_k`, so `S0 <= k` is the only proved bound there; the contrast is
pinned at `q = 6`, `k = 59`: `S0(6,5,59) = 58` at the orbit `rho = 5` and
`S0(6,4,59) = 4` at the non-orbit `rho = 4`.

### 4.2 Conjecture NONORBIT-S0 (OPEN)

**NONORBIT-S0.** For every `q >= 2`, every `rho in [0,q)` and every `k >= q`
with `q ∤ k` and `rho != k mod q`, one has `S0(q,rho,k) <= q-1`.

It holds exactly in the scanned range (`q <= 8`, `k <= 3q`, block C: every
non-orbit case with `k >= q` satisfies `S0 <= q-1`), with no counterexample.
It is not proved; the exact values suggest `q-2` for `q >= 3`.

### 4.3 Lemma NONORBIT-COVER (PROVED, conditional on NONORBIT-S0)

**Lemma NONORBIT-COVER.** Assume NONORBIT-S0. Then `E-FORCE` holds and
`ROT-CLS-(1)` holds for every `h` at every window instance with
`G >= 6q-3` (every `q >= 2`, `rho`, non-orbit `k`, admissible `L`).

*Proof.* By Theorem REFL it suffices to treat `k <= G/2` (the reflected
parameter is also non-orbit and in the window). Put `S0 := S0(q,rho,k)`.
First `k > (G-2q+1)/2 >= 2q-1`, so `k >= 2q`. Then
`G >= 2k >= S0+q+k` because `S0 <= q-1` and `k >= 2q-1`. Second,
`S0 <= q-1 <= 4q <= L-q-1`: `L <= G` and `5(G+q) < 6L` give `G > 5q` and
`L > 5q`, hence `L >= 5q+1`. Theorem LIMIT-REDUCTION (audited, `d`-free)
applies with `S0` -- its `LIMIT-FORCE(q,rho,k,S0)` is the definition of
`S0` -- and gives `E-FORCE`; Theorem EFORCE-ROTCLS gives
`ROT-CLS-(1)`. `[]`

The verifier's block E checks the two inequalities at every window `k` with
`k <= G/2`, `G >= 6q-3`, for `q <= 200` (`31,799,804` checks). So under
NONORBIT-S0 the whole window is covered except `G <= 6q-4`.

### 4.4 What remains after that

For `G <= 6q-4` every window `k` satisfies `k <= (G+2q-1)/2 <= 4q-3`. Block D
computes the true `S0` at every window instance with `k <= 4q`, `q <= 8`,
`G <= 12q` (which contains every `G <= 6q-4`), and finds it covers all `712`
of them (`712/712`, COMPUTED exact; the same `712` in the deep run, the
range being `q <= 8` in both). So at `q <= 8` no window
instance is left beyond the true `S0`, and the only missing piece for a
general cover is the proof of NONORBIT-S0 (or any other `k`-uniform
non-orbit bound `S0 <= q-1`).

### 4.5 Why this is the exact boundary

In the scanned range the exact values show that `S0` grows with `k` only at
the orbit `rho = k mod q`; the non-orbit values stay `<= q-1`. Every `S0`-based route
to the window needs a bound valid at non-orbit pairs, and NONORBIT-S0 is the
strongest statement consistent with the data. It is a statement about the
prefix forms `L_1, ..., L_{q-1}` (for `k > q` all forms `s <= q` are prefix
forms), i.e. about the `LIMIT-Z` frontier `s < k` of
[x10-o3-period-506.md](x10-o3-period-506.md) §5.3 -- not about the tail,
whose zero set is proved to be the locus. The middle window, not the short
end, is therefore where the next decisive step lies.

## 5. What is proved and what remains for O3

- **Short end** `G-k in [1,q-1]`, `q ∤ k`: **settled at the audited scope**
  for every `d` (`SHORT-CLOSE-ALL` at `d = q`, `SHORT-FORCE` for `d >= 2q`).
  No sub-item remains (Sec. 2).
- **Middle window** at `d = q`: **OPEN**. `MID-COVER-S0` adds a strict
  in-window cover (Sec. 3); `NONORBIT-S0` would cover every window instance
  with `G >= 6q-3` (Sec. 4.3), and the remaining `G <= 6q-4` is covered by
  the exact `S0` at `q <= 8` (Sec. 4.4).
- **`E-FORCE` for `rho != 0` in general, `ROT-CLS-(1)` for `h >= 2d`**:
  **OPEN** (unchanged; the window is the remaining part at `d = q`).
- **`c = 3`**: **NOT STARTED**.
- **O3** stays **OPEN** and **E16** stays **OPEN**; no leaf upgraded;
  milestone 2 not complete.

## 6. Verification

[verify_506_x10_o3_forceshort2.py](verify_506_x10_o3_forceshort2.py)
(standard library only, exact integers, bit-mask popcount pair counts on the
`2m` circle, no randomness, no floating point in any decision; every count is
pinned in `PINS`/`DEEP_PINS`, every block failure is fatal -- `check` raises
`CheckError` and `main` returns nonzero -- and `--mutate` runs four semantic
mutations, each a wrong variant that must be rejected):

- **A** (`5208` checks; `--deep` `22008`). Theorem LIMIT-FORM against the
  definitional `E_s` at the least limit `G`, every `p`, every `rho`, every
  `k < 3q`, every `s >= k`, `q <= 4` (deep `q <= 5`).
- **B** (`240` values, maxima `1,2,3,5,5,9,9,13` for `q = 2..9`, digest
  `1101527312327223081`; `--deep` `330`, maxima to `13` at `q = 10`,
  digest `2158045671333637497`). The exact `S0(q,rho,t)`, `t < q`, cap
  `q+t-1`, with `S0 <= q+t-1` asserted case by case; the `q <= 8` maxima
  agree with the audited pin `1,2,3,5,5,9,9`.
- **C** (`336` cases; `--deep` `504`). The exact `S0(q,rho,k)`, `k <= 3q`,
  split into non-orbit `k < q`, non-orbit `k >= q` (with `S0 <= q-1`
  asserted) and the orbit `rho = k mod q`; maxima in Sec. 4.1, and the
  pinned witnesses `S0(6,5,59) = 58`, `S0(6,4,59) = 4`.
- **D** (`57816` window instances, `12276` covered by `MID-COVER-S0`, `0` by
  `MID-COVER`, `57816` interval identities, `712/712` exact-`S0` instances;
  `--deep` `115427`, `25382`, `115427`, `712/712`). The set identity of
  Lemma BOUNDARY-S0, the absence of an in-window `MID-COVER` claim, the
  strict in-window cover, and the true `S0` at `k <= 4q`, `q <= 8`.
- **E** (`31,799,804` inequalities). The arithmetic of Lemma NONORBIT-COVER
  for `q <= 200`: `2q-2+k <= G` and `s0 <= L-q-1` at every window `k` with
  `k <= G/2`, `G >= 6q-3`.
- **F** (`21,173,600` by the verifier's counting convention -- `2` per
  remainder `t` at `d = q` and `3` per `t` at `d = 2q, 3q`; the number of
  conditions actually evaluated is `10,727,493`). The side conditions of
  the settled short end: `SHORT-CLOSE-ALL` at the least admissible
  `G > 5q` (`S0 = q+t-1`
  inside the `E`-system, `G >= S0+q+t`) and `SHORT-FORCE` at `d = 2q, 3q`
  (`s0 = 8q+1+((rho-1) mod q) = G-(5D0-8)q`, `s0 <= L-q-1`,
  `G >= s0+q+t`), `q <= 200`.
- **M** (`--mutate`, `4/4` caught). Semantic mutations: LIMIT-FORM with
  `R(s+1)`; the primitive filter dropped (the constant words then survive
  every form); the cover with `s0 = k` (no residue); `SHORT-FORCE` with
  `s0 = 8q+1` (no residue).

Peak memory is `11.5` MB (`RUSAGE_CHILDREN` maxrss of a subprocess run), far
below `1.5` GB. The default run is `OK` in about `35` s (`42,649,139`
counted checks), `--deep` in about `2` s (`254,310`), `--mutate` in under a
second, all well inside the `20`-minute budget.
`python3 docs/research/verify_506_m2_gap_map.py` prints `OK` and
`python3 scripts/check-research-docs.py` passes.

## 7. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on
the near-full band `R1`, `E16`): deliver the next decisive step of the
`E-FORCE` short-end remainder (`G-k in [1,q-1]`, `q ∤ k`) -- a proved
statement closing one named remaining sub-item, or a sharp boundary lemma
showing precisely what is missing and why -- after the merged O3-middle
audit, without claiming `c = 2` closed, without starting `c = 3`, and
without retrying refuted claims.

**Result.** (i) **No sub-item remains:** PERIOD, ID-CUT, the `S0` bound and
`SHORT-CLOSE` are all settled by the audited period packet (R-O3PD), and the
`d >= 2q` half by `SHORT-FORCE` (R-O3SH); the later OPEN rows of the fend
note and the m2-stat-core "last explicit gap" sentence are stale, resolved as
a JUDGEMENT about the record in the pattern of R-O3MD-1 (Sec. 2.3). (ii) The
actual frontier at `d = q` is the middle window; **Theorem MID-COVER-S0** is
proved, using the audited exact bound `S0 <= s0` in place of `S0 <= q+k-1`,
and covers `12276` of `57816` window instances at `q <= 24` (deep `25382` of
`115427`) where MID-COVER has no claim. (iii) The exact `S0` values are
`<= q-1` at every non-orbit pair and reach `3q-2` only at the orbit
`rho = k mod q`; **NONORBIT-S0** (`S0 <= q-1` for non-orbit `k >= q`) is
stated as the exact missing lemma, and it is proved to cover every window
instance with `G >= 6q-3` (Lemma NONORBIT-COVER); the remaining `G <= 6q-4`
has `k <= 4q-3` and is covered by the exact `S0` at `q <= 8` (`712/712`).
`O3`/`E16` stay OPEN; no leaf upgraded; milestone 2 not complete; `c = 3`
not started.

**Epistemic class.** Analytical proofs: Theorem MID-COVER-S0 and Corollary
MID-COVER-S0-MIRROR (Sec. 3.2, from the audited S0-BOUND-MID,
LIMIT-REDUCTION, REFL, EFORCE-ROTCLS), Lemma BOUNDARY-S0 (Sec. 3.3), Lemma
NONORBIT-COVER (Sec. 4.3, conditional on the open NONORBIT-S0). Exact finite
computations, complete for the stated ranges only: verifier blocks A-F.
Conjectures: NONORBIT-S0. Judgement: the record reconciliation of Sec. 2.3.
Imported audited results at their audited scope: `TWO-ARC-CLASS`, `C2-FORM`,
`C2-DEFECT`, the `E`-system, Lemma E-FIX, Theorem M-IND, Corollary `L-IND`,
Theorem LIMIT-REDUCTION, Theorem REFL (bijection only), Theorem
EFORCE-ROTCLS, Corollary SHORT-FORCE, Lemma PERIOD, Theorem ID-CUT,
Corollary S0-BOUND-STRONG, Corollary SHORT-CLOSE-ALL, Theorem S0-BOUND-MID,
Theorem MID-COVER and its mirror. No Lean, no general lower bound, no
milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`; binary
alphabet in the defect and finite sections; `G >= L` (`h >= d`) where the
two-arc instance is used; `G = rho (mod q)`; `d = q` in Secs. 3-4; exact
arithmetic; `p` ranges over every binary `q`-periodic word; primitivity and
non-orbit only where stated. `LIMIT-Z` is not used by any proof here: its
audited resolved status (R-O3MD-1) is recorded in Sec. 1 but no argument
depends on it.

**Evidence.** Secs. 2-4 and
[verify_506_x10_o3_forceshort2.py](verify_506_x10_o3_forceshort2.py)
(`5208` limit-form cross-checks, `240` exact `t < q` values, `336` exact
non-orbit/orbit cases, `57816` window instances with the interval identity and `712/712`
exact-`S0` instances, `31,799,804` cover inequalities, `21,173,600` short-end
side-condition inequalities by the verifier's counting convention
(`10,727,493` evaluated), `4/4` semantic mutations caught; default,
`--deep` and `--mutate` all `OK`), plus the audited statements of the
`c = 2` chain listed in Sec. 1.

**Failed approaches.** None new, and none retried: (i) `LIMIT-FORCE(1)` is
false (R-O3RZ-1); (ii) the unrestricted periodicity is refuted (R-O3FS-5)
and Lemma PERIOD is the restricted statement `s >= k`; (iii) rotation
closure is refuted at `q = 6`; (iv) the `d = q` junction split is
locus-only; (v) the fixed-instance span certificate fails near `G`
(R-O3S-5); (vi) the plain certificate at `(4,4,27,25,26)` is impossible at
any degree; (vii) a bound on `S0` in terms of `G` cannot close the
remainder (R-O3SH-1, R-O3S0). The `S0` route inside the window is not
retried blindly: the exact values show it succeeds at every window instance
at `q <= 8` and would succeed everywhere with NONORBIT-S0, but no proof of
that lemma is obtained here.

**Recommended next packet.** (i) An independent audit of this note and
verifier, in particular of the record reconciliation of Sec. 2.3 and of the
`S0 <= s0` arithmetic of Sec. 3. (ii) A proof of NONORBIT-S0 (or of any
`k`-uniform non-orbit `S0` bound `<= q-1`): it is a prefix-form statement
(`s <= q-1`, all `s < k` for `k > q`) and would cover the window for
`G >= 6q-3`; the remaining `G <= 6q-4` is finite per `q`. (iii) Only then
`c = 3`.

**Branch and commit.** `research/506-s50-o3forceshort2-20261223`, based on
`origin/optimal-noisy`; this note, its verifier and the O3 gap-map NOTE are
committed there (signed commit, `Co-authored-by` per AGENTS.md; see the
branch tip for the hash).

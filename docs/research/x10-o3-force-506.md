# O3 `c = 2`, `q ∤ m`: `E-FORCE` for `rho != 0` reduced to a `q`-periodic limit system, `E-FORCE` proved for `k <= d-q`, and the low `E`-system route refuted (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; NOT independently
audited.** No Lean formalization, no milestone completion, no leaf upgraded.
Issue #506, milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3force-20261219`, based on `origin/optimal-noisy`
(`0825d55c`). The exact verifier is
[verify_506_x10_o3_force.py](verify_506_x10_o3_force.py).

**Audit repair note (2026-12-19, R-O3F-1 to R-O3F-4).** Independently audited
in [x10-o3-force-506-review.md](x10-o3-force-506-review.md) with
[verify_506_x10_o3_force_audit.py](verify_506_x10_o3_force_audit.py) (written
from scratch, no code shared with the packet verifier). R-O3F-1: the ledger
and Sec. 1 still called D-IND/M-IND/BRIDGE/TRANSFER unaudited; they were
audited on 2026-12-19 (R-O3DF-1,
[x10-o3-dindfix-506-review.md](x10-o3-dindfix-506-review.md)). R-O3F-2: `L_s`
is well defined in `G` at fixed `d` by M-IND, but its independence from `d` is
not proved; it is COMPUTED (verifier Block C2 for `d in {q,2q,3q}`; the audit
scan `q <= 6`, `1120` slices, finds no dependence), so the `d`-free reading of
LIMIT-FORCE and the sentence that the reduction "removes `d`" are conditional
on that computed fact. R-O3F-3: the ledger's "item 2 of the packet is not
reached" is narrowed -- item 2 is reached for `k <= d-q` (`ROT-CLS-(1)`
follows there from E-FORCE-K and EFORCE-ROTCLS) and not in general. R-O3F-4:
the `1080` `k <-> G-k` pairs of Sec. 5 are ordered pairs (`540` unordered).

This packet continues the `c = 2` chain after the audited packets
[x10-o3-dindfix-506.md](x10-o3-dindfix-506.md)
([review](x10-o3-dindfix-506-review.md), repair R-O3DF-1),
[x10-o3-mind-506.md](x10-o3-mind-506.md)
([review](x10-o3-mind-506-review.md), R-O3M-1..3),
[x10-o3-span-506.md](x10-o3-span-506.md)
([review](x10-o3-span-506-review.md), R-O3S-1..5),
[x10-o3-ring-506.md](x10-o3-ring-506.md)
([review](x10-o3-ring-506-review.md), R-O3R-1..6),
[x10-o3-eid-506.md](x10-o3-eid-506.md)
([review](x10-o3-eid-506-review.md), R-O3E-1..3) and the
`BASE-6..11`, `ROT-CLS-(1)` packets with their reviews. **All repairs stay in
force.** The audited statements are used only at their audited scope:
`TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, `E-SYSTEM` (unconditional,
R-O3RC2-1), Lemma E-FIX, Theorem G-DIFF-POS, `ROT-CLS-ZERO`, `ROT-CLS-11`,
Lemma POS-CORR, Lemma E-RHO0, Theorem E-FORCE-0, `MID-CLOSED-U`, `BASE-11`,
Theorem E-FORCE-SPAN, Theorem EFORCE-ROTCLS and Lemma CUT-A-KERNEL. From
[x10-o3-dindfix-506.md](x10-o3-dindfix-506.md) (PROVED there, audited
R-O3DF-1) it uses Theorem D-IND, Lemma M-IND, Theorem BRIDGE and Corollary
TRANSFER.

The packet asked, in order: (1) prove `E-FORCE` for `rho != 0` (no primitive
non-orbit `p` with all `E_s(p) = 0`), for instance with M-IND plus the exact
`E`-system relations and the primitive period structure, or give an exact
counterexample; a stratified certificate counts; (2) if proved, combine with
`EFORCE-ROTCLS` and state what follows for `ROT-CLS-(1)`; (3) otherwise the
strongest partial result plus exact evidence on a larger structured family.

What is obtained:

- (1) `E-FORCE` for `rho != 0` is **not proved in general**, but it is
  **PROVED for `1 <= k <= d-q`** (Theorem E-FORCE-K, Sec. 2) by combining
  M-IND with the audited G-DIFF-POS through Theorem BRIDGE and
  Corollary TRANSFER, with every side condition checked. The remaining range
  is `d-q < k < G`. That range is **REDUCED** (Theorem LIMIT-REDUCTION,
  Sec. 3.2) to a finite statement about `q`-periodic words: no primitive
  common zero of the first `S0` forms `L_s(q,rho,k)` of the limit system. The
  reduction is exact and uses only M-IND. The limit statement is then
  **COMPUTED** (Sec. 3.3): for `q <= 8` and every non-orbit `k <= 2q`, the
  zero set of `L_s`, `1 <= s <= 2q`, is exactly the shift-`gcd(q,k)` locus
  (`280` cases, `0` exceptions), and `cut_gcd(q,k)` lies in the span of the
  same `2q` forms (`280` cases); for `q <= 6` and `k <= 10q` there is no
  primitive zero (`550` cases) although the locus equality fails in `85` of
  them (the extra zeros are non-primitive). A proof for all `(q,rho,k)`
  would settle `E-FORCE`.
- (2) `E-FORCE` implies `ROT-CLS-(1)` for every `h` (Theorem EFORCE-ROTCLS,
  audited). The `k <= d-q` half of `E-FORCE` is now proved, so `ROT-CLS-(1)`
  follows there; no new `ROT-CLS-(1)` statement for `h >= 2d` is claimed
  beyond that.
- (3) The strengthening "the low `E`-system `s = 1..q-1` already forces
  non-primitivity" is **REFUTED** exactly (Sec. 4): at `q = 8`, `rho = 1`,
  `k = 3`, `p = 10110110` is primitive and `E_s(p) = 0` for every
  `s = 1..7`. The full-`E`-system census is extended (Sec. 5): `40`
  instances, `44848` `(k,p)` forms, `6414` zeros, **`0` primitive zeros**.
- `E-FORCE` for `rho != 0` in general, `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d`,
  and `c = 3` stay **OPEN**; `O3` stays **OPEN**; no leaf upgraded;
  milestone 2 not complete.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem E-FORCE-K: `E-FORCE` for `1 <= k <= d-q` (`D0 >= 2`) | **PROVED** (Sec. 2, from M-IND, BRIDGE, TRANSFER, G-DIFF-POS) |
| 2 | Theorem LIMIT-REDUCTION: `E-FORCE` at `(G,k)` follows from LIMIT-FORCE at `(q,rho,k,S0)` and `G >= S0+q+k` | **PROVED at fixed `d`** (Sec. 3.2, uses M-IND); the `d`-free form uses the COMPUTED `d`-independence (R-O3F-2) |
| 3 | Limit zero set at `S = 2q` equals the shift-`gcd(q,k)` locus, `q <= 8`, non-orbit `k <= 2q` | **COMPUTED exact** (`280` cases, `0` exceptions) |
| 4 | `cut_gcd(q,k)` in the span of `{L_s : 1 <= s <= 2q}`, same range | **COMPUTED exact** (`280` cases) |
| 5 | No primitive zero of `{L_s : 1 <= s <= 2q}`, `q <= 6`, non-orbit `k <= 10q` | **COMPUTED exact** (`550` cases; `85` not locus-equal) |
| 6 | The limit zero set is the shift-`gcd(q,k)` locus for every `q, rho, k` | **CONJECTURE** (item 3 is finite evidence; would prove `E-FORCE`) |
| 7 | The low `E`-system `s = 1..q-1` forces non-primitivity | **FALSE** (Sec. 4, exact witness) |
| 8 | Every census zero has `minperiod | gcd(q,k)` or `minperiod | gcd(q,G-k)` | **COMPUTED exact** (`0` exceptions; each single alternative fails `102` times) |
| 9 | The full zero set is symmetric under `k <-> G-k` | **COMPUTED exact** (`1080` pairs, `0` asymmetric) |
| 10 | `E-FORCE` for `rho != 0` in general | **OPEN** (no counterexample) |
| 11 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` | **OPEN** (would follow from `E-FORCE`, EFORCE-ROTCLS) |
| 12 | `ROT-CLS-(1)`: `q | m`, and `q ∤ m` with `h < 2d` | **PROVED** (imported) |
| 13 | `c = 3` | **NOT STARTED** |
| 14 | O3 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with the reduction
`S = X A`, `T = X X` (Lemma `C2-FORM`, imported audited): `m` with
`5m < 6L`, `d in [1, m)`, `G = m - d`, `r = m mod d`,
`u = w[:d] in {0,1}^d`, `w = u^{floor(m/d)} u[:r]` the length-`m` prefix of the
`d`-periodic word `p = u^infty` (R-RC1-1), `q` the minimal period of `u`
(so `q | d`), `P = w[:G]`, `v = w[G:m]`, `z` a multiset permutation of `P`,
`S = w + v + z`, `T = w + w`, `h := m - L`. In the regime `G >= L` one has
`h >= d` and `m > 6d` for `rho > 0`.

Write `d = q D0`, `G = q T + rho` with `0 <= rho < q`, `K := G - k`,
`j := k mod q`, `Delta_a := p_{a+rho} - p_a`, `f_a(t) := p_{t+a} - p_t`,
`cut_A(p) := sum_c (p_c - p_{c+k})^2 = sum_c (p_c - p_{c+j})^2`. For
`z = rot_k(P)` put `e_t := z_t - P_t` for `t in [0,G)`, so `b = Delta ++ e`
with

```
e_t = f_k(t)                    for t < K,
e_t = f_{k-rho}(t) = f_k(t) - Delta_{t+k-rho}   for t >= K
```

(Lemma E-FIX, audited). The defect is `D_s := n_11(S,s) - n_11(T,s)` and
(Lemma `C2-DEFECT`, imported audited, binary alphabet, `1 <= s < m`)

```
D_s = sum_j b_j (w_{j-s} + w_{j+s}) + Q_s,   Q_s := sum_{j<m-s} b_j b_{j+s},
```

indices mod `m`. `E_s := D_{s+q} - D_s` for `1 <= s <= L-q-1` (the `E`-system
range), and `k` is a **non-orbit** when `q ∤ k` and `q ∤ (G-k)`. A word `p`
is **primitive** when `minperiod(p) = q`. The common zero set is

```
Z(q,d,G,k,L) := { p in {0,1}^q : E_s(p) = 0 for every 1 <= s <= L-q-1 }.
```

`E-FORCE` is the statement `Z` contains no primitive `p` (at every instance,
for every non-orbit `k`). The limit form used in Sec. 3 is

```
L_s(q,rho,k) := E_s at any instance with G = rho (mod q) and G >= s+q+k,
```

which is well defined in `G` at fixed `d` by Lemma M-IND (PROVED in
[x10-o3-dindfix-506.md](x10-o3-dindfix-506.md) Sec. 3, audited R-O3DF-1);
independence from `d` is COMPUTED, not proved (R-O3F-2). The
verifier computes it at a pinned explicit `G` and checks the definition
against `d in {q,2q,3q}`.

## 2. Theorem E-FORCE-K: `E-FORCE` for `k <= d-q` (PROVED)

### 2.1 Statement

**Theorem E-FORCE-K.** Let `q >= 2`, `d = q D0` with `D0 >= 2`, `G` with
`m = G+d > 6d`, `L` admissible (`5m < 6L`, `L <= G`), and let `k` be
non-orbit with `1 <= k <= d-q`. Let `s` be the least integer with `s > 4d`
and `s = G (mod q)`. If `s <= L-q-1` and `k <= G-s-q`, then `E-FORCE` holds
at this instance: no primitive `p` has `E_{s'}(p) = 0` for all
`1 <= s' <= L-q-1`.

Since `s <= 4d+q`, the two conditions `s <= L-q-1` and `k <= G-s-q` hold
automatically as soon as `4d+2q+1 <= L` and `k <= G-5d-2q`; with
`k <= d-q` they hold for every `G >= 5d+q` and `L >= 4d+2q+1`.

### 2.2 Proof

Fix the instance. Since `q | d`, `s = G (mod q)` gives `s+d = G (mod q)`.
Put `G' := s+d` and `m' := s+2d`. Then `m' > 6d` because `s > 4d`.

(i) Theorem BRIDGE ([x10-o3-dindfix-506.md](x10-o3-dindfix-506.md) Sec. 4.1,
PROVED there) applies with `D0 >= 2`, `1 <= k <= d-q` and `s > 4d`, and
gives, at the shifted instance `G'`,

```
E_s(m') = D_{s+q}(m') - D_s(m') = -cut_A.
```

(ii) `E_s` is independent of `m` along the `q`-chain between `G'` and `G` by
Lemma M-IND: each step compares `G0` and `G0+q` and needs `G0 >= s+q+k` at
the smaller one. Both endpoints are `= G (mod q)`, the smaller endpoint is
`min(G,G')`, and `min(G,G') >= s+q+k` follows from `G >= s+q+k` (hypothesis)
and `G' = s+d >= s+q+k` (`k <= d-q`). Hence `E_s(G) = E_s(m') = -cut_A`.

(iii) At a binary `p` with `cut_A(p) = 0` one has `p_c = p_{c+k}` for every
`c`, so `minperiod(p) | gcd(q,k) < q` (non-orbit `k`), and `p` is not
primitive. So at a primitive `p`, `cut_A(p) > 0` and `E_s(p) = -cut_A(p)`
is nonzero. `[]`

This is a genuine partial result for `E-FORCE`: it covers every non-orbit
`k` up to `d-q`, including the regime `h >= 2d` where `ROT-CLS-(1)` is open.
It does not touch the middle range `d-q < k < G`.

### 2.3 Exact verification

Verifier Block D: for `q <= 4`, `D0 in {2,3}`, every `rho`, every non-orbit
`k <= d-q` and every admissible `L` in `{lmin, G}` (`lmin` the least `L`
with `5m < 6L`), the side conditions of Sec. 2.1 are asserted and
`E_s = -cut_A` is asserted as an identity of quadratic forms (`84`
instances, `OK`). The form equality is exact: both sides are multilinear
polynomials in `p_0..p_{q-1}`, compared coefficient by coefficient.

## 3. The limit system

### 3.1 Definition

**LIMIT-FORCE(q,rho,k,S0).** For every primitive binary `q`-periodic `p`
there is `s` with `1 <= s <= S0` and `L_s(q,rho,k)(p) != 0`.

`S0(q,rho,k)` is the least such `S0` (it exists once the limit locus is
contained in a proper period stratum). In the scanned range the maximum of
`S0(q,rho,k)` over every `rho` and every non-orbit `k <= 2q` is `1, 1, 2, 5,
4, 9, 9` for `q = 2, ..., 8`.

### 3.2 Theorem LIMIT-REDUCTION (PROVED)

**Theorem LIMIT-REDUCTION.** Let `q >= 2`, `d = q D0`, `G = rho (mod q)`,
`k` non-orbit, `L` admissible, and suppose `S0 <= L-q-1` and
`G >= S0+q+k`. If LIMIT-FORCE(q,rho,k,S0) holds, then `E-FORCE` holds at
this instance.

*Proof.* Let `p` be primitive with `E_s(p) = 0` for all `1 <= s <= L-q-1`.
For every `s <= S0` the two instances `G` and `G0 := (least value >= s+q+k
with G0 = rho (mod q))` are connected by `q`-steps on which M-IND applies
(the smaller endpoint is `>= s+q+k`), so `E_s(G) = L_s(q,rho,k)`. Hence
`L_s(q,rho,k)(p) = 0` for `1 <= s <= S0`, contradicting
LIMIT-FORCE. `[]`

At fixed `d` the reduction removes `G`, `L` and `m` from the problem: the
limit statement is then about `q`-periodic binary words alone. The removal
of `d` itself uses only the COMPUTED independence of `L_s` from `d`
(R-O3F-2), not a proof. Combined with
Theorem E-FORCE-K, `E-FORCE` at `(G,k)` is now proved for `k <= d-q` and
reduced for `k <= G-S0-q` (which contains the middle range whenever
`S0 <= G-d`).

### 3.3 The limit locus (COMPUTED exact)

For `q <= 8`, every `rho in [0,q)` and every non-orbit `k <= 2q`:
the zero set `{p : L_s(q,rho,k)(p) = 0, 1 <= s <= 2q}` is **exactly**

```
{ p : p_i = p_{i+gcd(q,k)} for every i }
```

(`280` cases, `0` exceptions), hence it contains no primitive word, and
`cut_gcd(q,k)` lies in the `Q`-span of the same `2q` forms (`280` cases).
For `q <= 6` and `k <= 10q` (`550` cases) there is no primitive zero; the
locus equality fails in `85` of them, always with extra zeros of period
`2` or `3` (e.g. `q = 4`, `rho = 1`, `k = 15`: the extra zeros are `0101`
and `1010`).

The maximum of `S0` at each `q` is pinned in the verifier
(`S0_MAX = {2:1, 3:1, 4:2, 5:5, 6:4, 7:9, 8:9}`); the full `S0` range sets
are `{1}`, `{1}`, `{1,2}`, `{1,2,3,5}`, `{1,2,3,4}`, `{1,2,3,4,5,7,9}` and
`{1,2,3,4,5,6,8,9}` for `q = 2, ..., 8`.

**Conjecture LIMIT-Z.** For every `q`, `rho` and non-orbit `k`, the limit
zero set is the shift-`gcd(q,k)` locus. It holds in the scanned range
(finite evidence). By Theorem LIMIT-REDUCTION it implies `E-FORCE` for
every `k` once `S0` is known for every `(q,rho,k)`.

The certificate form of the conjecture: `cut_gcd(q,k)` lies in
`(L_s : 1 <= s <= S0) + (p_i^2 - p_i)`. On the binary cube the second ideal
vanishes, so a span identity suffices; the verifier finds one in every
scanned case. This is the "stratified certificate" the packet asked for,
in its limit form: `cut_g` is the separating form for the proper strata of
period dividing `g`.

## 4. The low `E`-system is not enough (REFUTED)

The natural strengthening "already `E_s = 0` for `s = 1..q-1` forces `p`
non-primitive" (the analogue of the Theorem E-FORCE-0 proof at `rho != 0`)
is **FALSE**. Exact witness, verifier Block F:

```
q = 8, d = 8, G = 57 (rho = 1), k = 3, p = 10110110:
E_s(p) = 0 for every s = 1..7, and E_8(p) != 0;
minperiod(p) = 8.
```

So the extra lags `s >= q` are essential, and a proof of `E-FORCE` cannot
repeat the `rho = 0` Fourier argument on the first `q-1` forms only. (At
`q <= 6` no such witness exists in the scanned ranges; the first is at
`q = 8`.)

## 5. The census (COMPUTED exact)

Family: `q in [2,6]`, `d in {q, 2q}`, every `rho in [0,q)`,
`G` = the least integer `>= 6d+2` with `G = rho (mod q)`, every non-orbit
`k in [0,G)`, every admissible `L` (`5(G+d) < 6L`, `L <= G`), every binary
`q`-periodic `p`. The defect is the exact integer formula of `C2-DEFECT`.

| quantity | value |
|---|---|
| instances `(q,d,rho,G)` | `40` |
| `(k,p)` forms | `44848` |
| zeros `(instance,k,p,L)` | `6414` |
| primitive zeros | **`0`** |
| zeros with `rho = 0` / `rho != 0` | `1976` / `4438` |
| `minperiod` histogram | `1: 5398`, `2: 562`, `3: 454` |
| zeros with `minperiod ∤ gcd(q,k)` | `102` |
| zeros with `minperiod ∤ gcd(q,G-k)` | `102` |
| zeros violating both alternatives | **`0`** |
| largest `|Z|` at one instance and `L` | `10` |
| `k <-> G-k` ordered pairs (`540` unordered) / asymmetric | `1080` / `0` |

The disjunction `minperiod | gcd(q,k)` or `minperiod | gcd(q,G-k)` holds at
every scanned zero; each single alternative fails (`102` times), so the
stratification is genuinely needed. Since a non-orbit `k` has
`gcd(q,k) < q` and `gcd(q,G-k) < q`, the disjunction implies non-primitivity
(a stratified containment). It is COMPUTED here, not proved.

The symmetry `Z(q,d,G,k,L) = Z(q,d,G,G-k,L)` is also COMPUTED (`1080`
pairs, `0` asymmetric). It is not proved and is not used in any proof above;
a reversal argument does not give it, because reversing the instance moves
the boundary between `w` and `v`.

## 6. What remains

- `E-FORCE` for `rho != 0`: OPEN for `d-q < k < G`. The proved half is
  Theorem E-FORCE-K; the reduced half is Theorem LIMIT-REDUCTION plus
  Conjecture LIMIT-Z. A proof of LIMIT-Z for all `q` (equivalently, the
  span certificate `cut_gcd(q,k) in (L_s) + (p_i^2 - p_i)` for all
  `(q,rho,k)`) would settle it.
- `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d`: OPEN. It follows from `E-FORCE`
  (Theorem EFORCE-ROTCLS, audited); the `k <= d-q` half now follows.
- `c = 3`: NOT STARTED. Every statement here is specific to the `c = 2`
  normal form.

## 7. Verification

[verify_506_x10_o3_force.py](verify_506_x10_o3_force.py) (standard library
only, exact integers and `Fraction`, no randomness, no floating point in any
decision; every count is asserted against a pinned table, so a silently
reduced range fails the run, and every block failure is fatal):

- **A** (`27104`). The fast defect `C2-DEFECT` against the definitional
  `2m`-circular `n_11` difference of `S = w+v+z` and `T = w+w`, every
  binary `p`, every `k`, every `s`, `q <= 4`, `m <= 12`.
- **B** (`280`). The limit zero set at `S = 2q` is the shift-`gcd(q,k)`
  locus, `q <= 8`, every `rho`, every non-orbit `k <= 2q`; and
  `cut_gcd(q,k)` is in the span of the `2q` forms.
- **C** (`550`). The same at `S = 2q` for `q <= 6`, `k <= 10q`: no
  primitive zero (`85` cases have extra non-primitive zeros).
- **C2** (`1112`). The limit forms do not depend on `d` (`d` in `{q,2q,3q}`
  at fixed `q`, `rho`, `k`, `s`).
- **D** (`84`). Theorem E-FORCE-K with every side condition and the form
  identity `E_s = -cut_A`.
- **E** (the census of Sec. 5, every count pinned).
- **F** (`1`). The low-`E`-system witness of Sec. 4 (`p = 10110110`).
- **G** (`--mutate`, `6/6` caught). Semantic mutations: `E_s` defined with
  `+` instead of `-`; the truncated quadratic part dropped; the limit form
  taken at `k+1`; the span target shifted to `cut_{g+1}`; the limit system
  cut at `S = q`; the `E`-system slice one step too short in the census.

## 8. Ledger

**Question.** Packet #506/O3, open leaf O3, exactly `eps = 1/20`, `c = 2`,
`q ∤ m`: prove `E-FORCE` for `rho != 0` (no primitive non-orbit `p` with all
`E_s(p) = 0`), or give an exact counterexample; a stratified certificate
counts. If proved, state the consequence for `ROT-CLS-(1)`; otherwise the
strongest partial result plus exact evidence on a larger structured family.

**Result.** `E-FORCE` for `rho != 0` is **not proved in general**. It is
**PROVED for `1 <= k <= d-q`** (Theorem E-FORCE-K, from M-IND, BRIDGE,
TRANSFER and the audited G-DIFF-POS). For the remaining `k` it is
**REDUCED** (Theorem LIMIT-REDUCTION, from M-IND) to LIMIT-FORCE: no
primitive zero of the first `S0` limit forms `L_s(q,rho,k)`. LIMIT-FORCE
with `S0 = 2q` is **COMPUTED** for `q <= 8`, `k <= 2q` (`280` cases, the
zero set is exactly the shift-`gcd(q,k)` locus) and for `q <= 6`, `k <= 10q`
(`550` cases, no primitive zero). The strengthening to the low `E`-system
`s = 1..q-1` is **REFUTED** (`q = 8`, `rho = 1`, `k = 3`, `p = 10110110`).
The census (`40` instances, `44848` forms, `6414` zeros) has **no primitive
zero** and supports the stratified disjunction
`minperiod | gcd(q,k)` or `minperiod | gcd(q,G-k)` (`0` violations). Since
`E-FORCE` is not proved in general, item 2 of the packet is reached only for
`k <= d-q` (`ROT-CLS-(1)` follows there from E-FORCE-K and EFORCE-ROTCLS):
`ROT-CLS-(1)`
for `h >= 2d` stays OPEN in general (it would follow from `E-FORCE`), and
`c = 3` is
not started. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Epistemic class.** Analytical proofs: Theorem E-FORCE-K (Sec. 2, using
M-IND/BRIDGE/TRANSFER (audited R-O3DF-1) and audited G-DIFF-POS), Theorem
LIMIT-REDUCTION at fixed `d` (Sec. 3.2, using M-IND, audited R-O3DF-1; the
`d`-independence is computed only, R-O3F-2). Exact finite
computations, complete for the stated ranges only: the limit locus and span
(`q <= 8`, `k <= 2q`), the extended limit scan (`q <= 6`, `k <= 10q`), the
census of Sec. 5, the `d`-independence check, the low-`E`-system witness.
Conjectures: LIMIT-Z, the stratified disjunction, the `k <-> G-k`
symmetry. Imported audited results at their audited scope: `TWO-ARC-CLASS`,
`C2-FORM`/`C2-DEFECT`, `E-SYSTEM` (R-O3RC2-1), Lemma E-FIX, Theorem
G-DIFF-POS, `ROT-CLS-ZERO`, `ROT-CLS-11`, Lemma POS-CORR, Lemma E-RHO0,
Theorem E-FORCE-0, `MID-CLOSED-U`, `BASE-11`, Theorem E-FORCE-SPAN, Theorem
EFORCE-ROTCLS, Lemma CUT-A-KERNEL. Imported audited (R-O3DF-1): Theorem
D-IND, Lemma
M-IND, Theorem BRIDGE, Corollary TRANSFER. No general lower bound, no Lean,
no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`;
binary alphabet in the defect and finite sections; `G >= L` (`h >= d`,
`m > 6d` for `rho > 0`) in the two-arc sections; exact arithmetic; `p`
ranges over every binary `q`-periodic word; primitivity only where stated.

**Evidence.** Secs. 2-5 and [verify_506_x10_o3_force.py](verify_506_x10_o3_force.py)
(`27104` definitional defect checks, `280` limit-locus cases with span
certificates, `550` extended limit cases, `1112` `d`-independence checks,
`84` bridge instances, the census with `0` primitive zeros, the low-system
witness, `6/6` semantic mutations caught), and the audited statements of the
`c = 2` chain.

**Failed approaches.** (i) The low-`E`-system route: `s = 1..q-1` alone does not force non-primitivity (Sec. 4), so the `rho = 0` Fourier argument does not extend to `rho != 0` on the first `q-1` forms. (ii) The `j`-only parametrization of the limit forms: `L_s` depends on `k`, not only on `k mod q` (`q = 3`, `rho = 1`, `s = 1`: `k = 1` and `k = 4` give different forms), so the limit statement must be indexed by `k`. (iii) A reversal argument for the `k <-> G-k` symmetry: reversing the instance maps `w + v + z` to `rev(z) + rev(v) + rev(w)`, which is not the normal form with the same `(d,G)` (the `w/v` boundary moves), so the symmetry stays computed. (iv) The previously recorded obstructions stay in force and were not retried: the `b`-form route to `E-ID`, window comparison of `|Delta|` against `|F|,|H|`, fixed-`k` monotonicity from FIX-K-GEN, the `q = 14` exhaustive run, the symmetry `D_s = D_{m-s}`, the strong zero-set containment, the plain ideal certificate, and every failed approach in the earlier notes and reviews.

**Recommended next packet.** (i) Prove LIMIT-Z for all `q`: the span
certificate `cut_gcd(q,k) in (L_s : s <= S0) + (p_i^2 - p_i)` with an
explicit multiplier family, which by Theorem LIMIT-REDUCTION proves
`E-FORCE` for every `k` and then `ROT-CLS-(1)` for every `h` via
EFORCE-ROTCLS. (ii) An independent audit of this note and verifier, and of
the M-IND/BRIDGE input. (iii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3force-20261219`, based on
`origin/optimal-noisy` (`0825d55c`); this note, its verifier and the O3
gap-map update are committed there (signed commit, `Co-authored-by` per
AGENTS.md).

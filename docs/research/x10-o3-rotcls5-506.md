# O3 `c = 2`, `q ∤ m`: the `G`-difference identity is proved for `k <= G-d` (slip transcription), it fails for `k > G-d`, and the correction form `C` is `T`-independent in that range (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; independently audited
2026-12-17** ([x10-o3-rotcls5-506-review.md](x10-o3-rotcls5-506-review.md),
PASS with repairs R-O3R5-1 to R-O3R5-6 below). No Lean
formalization, no milestone completion, no leaf upgraded. Issue #506,
milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3rotcls5-20261217`, based on
`origin/research/506-s50-o3rotcls4audit-20261217` (the rotcls4 review branch,
since [x10-o3-rotcls4-506-review.md](x10-o3-rotcls4-506-review.md) was not yet
on `origin/optimal-noisy`), with `origin/optimal-noisy` merged before pushing.

**Audit repair note (2026-12-17, R-O3R5-1 to R-O3R5-6).** Independently
audited in [x10-o3-rotcls5-506-review.md](x10-o3-rotcls5-506-review.md) with
[verify_506_x10_o3_rotcls5_audit.py](verify_506_x10_o3_rotcls5_audit.py)
(written from scratch, no code shared with the packet verifier). R-O3R5-1:
in `X_t` the slip term is `Delta_{t+k-d} = Delta_{t+k}`, not
`Delta_{t+k-rho}` (the `e_{G-d+t}` slip is `Delta_{G-d+t+k-rho}`, and
`G-d ≡ rho`); the note-literal formula fails on `3656` of `33640` checked
instances (e.g. `q = 2`, `D0 = 1`, `rho = 1`, `T = 5`, `k = 10`, `p = 10`),
the corrected one holds on all; Theorem G-DIFF-POS is unaffected because
`I` is empty for `k <= G-d`. R-O3R5-2: the counterexample's second value is
`D(22) = -9` (`m = G+q+d = 22`), not `D(25)` (`D(25) = -11`). R-O3R5-3: the
minimality parenthetical attributes the `m < 19` scan to Block C, which does
not contain it; the scan (every legal instance, `75` forms) is in the audit
verifier and finds no counterexample, so the claim stands. R-O3R5-4: Block C
never scans `q = 2`, and the audit finds `q = 2` counterexamples from
`m = 25` (pinned below), so "no counterexample is known for `q = 2`" is
narrowed. R-O3R5-5: the reported failure values `-16`/`-18` are the rotcls4
weight correction `w - (T-D0) A_k`; the note's own `C = D + (T-D0) cut_A`
is `+16`/`+18` (and `w = (T-D0) A_k - C`). R-O3R5-6: Sec. 4.3's
consequences inherit the base scan's range (`q <= 10`, `q <= 12` extended,
`D0 <= 2`), which the bullets did not restate.

This packet continues the `c = 2` chain after the audited packets
[x10-o3-rotcls-506.md](x10-o3-rotcls-506.md) (R-A1..R-A4),
[x10-o3-lagfib-506.md](x10-o3-lagfib-506.md) (R-LF1..R-LF2),
[x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md) (R-RC1-1..R-RC1-6),
[x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md) (R-O3RC2-1..R-O3RC2-5) and
[x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md) (R-O3RC3-1..R-O3RC3-6), and
[x10-o3-rotcls4-506.md](x10-o3-rotcls4-506.md) (R-O3R4-1..R-O3R4-7). It uses
**only the repaired statements**: `E-SYSTEM` is unconditional (R-O3RC2-1);
`E-ID` is computed only; `Q-BLOCK`'s no-kernel claim holds only at `a0 = 1`
(R-O3RC2-2); the uniform `p·e` coefficient is `2 (sum_c p_c) sum_t e_t`
(R-O3RC2-3); connectivity of the weight graph is claimed only for non-orbit
`k` (R-O3RC3-1); thresholds are first occurrences, not monotone (R-O3RC3-2);
the zone proof's last step holds only in sum (R-O3RC3-3); there is no `1/2` in
the edge-sum identity (R-O3RC3-5); the kernel lag is `G-d` (R-O3RC3-6); `C`'s
`D0`-independence is claimed only for `k < q` (R-O3R4-1); the `T`-propagation
and the reduction's consequences were narrowed to the scanned range
(R-O3R4-2, R-O3R4-4); `q = 2` for Block C was checked only in the audit
(R-O3R4-3). The `rho = 0` case is PROVED (Theorem SLIP-ZERO,
[x10-o3-rotcls4-506.md](x10-o3-rotcls4-506.md) Sec. 2.1).

The packet asked, in order: (1) prove the `G`-difference identity
`D(G+q) - D(G) = -cut_A` by transcribing the slip correction exactly, and then
the `T`-independence of `C`, so that the binary conjecture reduces to the base
case `T = 5 D0`; (2) prove the binary statement in the base case
(`D_{G-d}(p) <= 0` with equality only at `minperiod(p) < q`), settling
`ROT-CLS-(1)` for `h < 2d`; (3) alternatively prove `E-ID` for binary anagrams
and that the E-system forces the `q`-orbit; (4) only after a full proof, extend
to `h >= 2d` and `c = 3`.

What is obtained:

- (1) **PROVED for `k <= G-d`**: the slip transcription (Sec. 2.1-2.2) gives
  the exact remainder formula, and for `k <= G-d` its two surviving `R4` sums
  cancel term by term after reindexing (Theorem G-DIFF-POS, Sec. 2.3). The
  identity is **FALSE for `k > G-d`** (Sec. 2.4): the minimal exact
  counterexample is `m = 19`, `L = 16`, `d = 3`, `u = 010`, `k = 14` with
  `p = 010`, `D(G) = -8`, `D(G+q) = -9`, `cut_A = 2`. This narrows the
  rotcls4 COMPUTED claim (scanned at `k in [1,3q)`, which lies inside the
  proved range) without contradicting it.
- The correction form `C := D + (T-D0) cut_A` is `T`-independent for
  `k <= G-d` (PROVED in that range as a corollary; it fails in general beyond,
  e.g. at `q = 2`, `D0 = 2`, `rho = 1`, `k = 19`, COMPUTED exact, Sec. 3.1).
- (2) **Reduction PROVED, base case NOT proved.** For `k <= 4d + rho`,
  `D_G(p) = D_{G0}(p) - (T - 5 D0) cut_A(p)` with `G0 = 5d + rho`, and hence:
  `D_G <= 0` for **every** `T >= 5 D0` follows from the base scan
  `D_{G0} <= 0` (COMPUTED for `q <= 10`, `--extended` `q <= 12`, `D0 <= 2`);
  and for `T > 5 D0` every zero at a non-orbit `k` has `minperiod(p) < q`
  **PROVED given the base scan** (because `cut_A(p) = 0` already forces
  `minperiod(p) | gcd(q,k)`),
  so only the base `T = 5 D0` kernel statement still needs the scan
  (Sec. 4). The base case itself (`D_{G0} <= 0` as a theorem, and its kernel
  exactly) is **not proved**; `ROT-CLS-(1)` for `q ∤ m` stays **OPEN**.
- (3) not done, (4) not started.

**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Slip transcription: the exact remainder formula for `D(G+q) - D(G) + cut_A` | **PROVED HERE** by the zone index arithmetic of Sec. 2.1-2.2 (Lemma REM-FORM); exactly checked for every `p` in the scanned range (verifier Block A) |
| 2 | `G`-difference identity `D(G+q) - D(G) = -cut_A` for every binary `q`-periodic `p` and `k <= G-d` | **PROVED HERE** (Theorem G-DIFF-POS, Sec. 2.3) |
| 3 | The same identity for all `k` | **FALSE**: minimal exact counterexample `m = 19`, `L = 16`, `d = 3`, `u = 010`, `k = 14`, `p = 010` (Sec. 2.4, COMPUTED exact) |
| 4 | `C := D + (T-D0) cut_A` is independent of `T` | **PROVED** for `k <= G-d` (Corollary C-IND, Sec. 3.1); **FALSE in general** for `k > G-d` (`q = 2`, `D0 = 2`, `rho = 1`, `k = 19`: `C = 16` at `G = 21`, `18` at `G = 27`; the rotcls4 weight correction `w - (T-D0) A_k` is `-16`, `-18`; COMPUTED exact, R-O3R5-5) |
| 5 | `C` independent of `D0` for `k < q` | **COMPUTED** (imported R-O3R4-1 as narrowed: it fails for `k >= q`, regressed) |
| 6 | Reduction `D_G = D_{G0} - (T-5D0) cut_A` for `k <= 4d+rho` | **PROVED HERE** from Theorem G-DIFF-POS (Corollary RED, Sec. 4.1) |
| 7 | Base case `T = 5 D0`: `D_{G0}(p) <= 0` on the binary cube | **COMPUTED exact** for `q <= 10` (`q <= 12` with `--extended`), `D0 <= 2`, every `p`, every `k`; not proved |
| 8 | Base case kernel: for non-orbit `k`, `D_{G0}(p) = 0` implies `minperiod(p) < q` | **COMPUTED exact**, same range; not proved. For `T > 5 D0` it follows from 6 and 7 (Sec. 4.3), conditional on the same base range `q <= 10` (`12`), `D0 <= 2` (R-O3R5-6) |
| 9 | `ROT-CLS-(1)` for `q ∤ m` | **OPEN**: no proof, no counterexample |
| 10 | O3 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with the reduction
`S = X A`, `T = X X` (Lemma `C2-FORM`, imported audited): `m` with `5m < 6L`,
`d in [1, m)`, `G = m - d`, `r = m mod d`, `u = w[:d] in {0,1}^d`,
`w = u^{floor(m/d)} u[:r]` the length-`m` prefix of the `d`-periodic word
`p = u^infty` (R-RC1-1), `q` the minimal period of `u` (so `q | d`),
`P = w[:G]`, `v = w[G:m]`, `z` a multiset permutation of `P`,
`S = w + v + z`, `T = w + w`, `h := m - L`. In the regime `G >= L` one has
`h >= d` and `m > 6d`.

Write `d = q D0`, `G = q T + rho` with `0 <= rho < q`, and
`s := G - d = q (T - D0) + rho`. The lag is in range (`1 <= s < L`) exactly
for `h < 2d`.

The defect is `b := (v z) - w`, a length-`m` word, and (Lemma `C2-DEFECT`,
imported audited, binary alphabet)

```
D_s := n_11(S,s) - n_11(T,s)
     = sum_j b_j (w_{j-s} + w_{j+s}) + Q_s,   Q_s := sum_{j<m-s} b_j b_{j+s},
```

indices mod `m`. For `z = rot_k(P)` put `e_t := z_t - P_t` for `t in [0,G)`
and `Delta_j := p_{r+j} - p_j`; since `r ≡ rho (mod q)`,
`Delta_j = p_{j+rho} - p_j`, `Delta` is `q`-periodic with
`sum_{j<q} Delta_j = 0`, and `b = Delta ++ e`. The exact form of `e` is

```
e_t = f_k(t)                          for t < G-k,
e_t = f_{k-rho}(t) = f_k(t) - Delta_{t+k-rho}   for t >= G-k,
```

where `f_a(t) := p_{t+a} - p_t`; both `f_a` and `Delta` are `q`-periodic with
zero period sum. Throughout, `p` is a binary `q`-periodic word,
`D(p) := D_s(rot_k(P))` at `s = G-d`, and
`cut_A(p) := sum_c (p_c - p_{c+k})^2 = p^T A_k p` (the repaired edge-sum
identity, R-O3RC3-5).

The zone identity of [x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md) Sec. 4.1
(imported audited with R-O3RC3-3), for `m > 6d` and `s = G-d`, is

```
D = R1 + R2 + R3 + R4 + R5,
R1 = sum_{j<d} Delta_j e_{G-2d+j},
R2 = sum_{t<d} e_t (p_t + p_{t+r}),
R3 = sum_{t<d} e_t e_{G-d+t},
R4 = 2 sum_{t=d}^{G-2d-1} e_t p_{t+d},
R5 = sum_{t=G-2d}^{G-1} e_t (p_{t-r} + p_t),
```

all `p` and `Delta` indices modulo `q`. `D` is a quadratic polynomial in `p`
with no constant term. The exact statement under study
([x10-o3-lagfib-506.md](x10-o3-lagfib-506.md) Sec. 3.4, as repaired) is

> **ROT-CLS-(1).** For every `G >= L` instance and every `k in [0,G)` with
> `q ∤ k` and `q ∤ (G-k)`, some lag `1 <= s < L` has `D_s(rot_k(P)) != 0`.

## 2. The slip transcription and the `G`-difference identity

Fix `d = q D0`, `k in [1,G)`, a binary `q`-periodic `p`, and compare the zone
identity at `G` and at `G+q` (same `p`, `d`, `k`; `rho = G mod q` is the same
for both). Write `e` for the slip function at `G` and `e'` for the one at
`G+q`.

### 2.1 The five zone differences

**`R1` and `R5` (PROVED: the differences vanish).** Since `f_k` and `Delta`
are `q`-periodic, `e'_{x+q} = e_x` for every `x`. The ranges of `R1` (`j < d`)
and of `R5` (`2d` terms) are whole numbers of `q`-periods, so the `G+q` sum is
the `G` sum term by term: `Delta R1 = Delta R5 = 0`.

**`R2` and `R3` (PROVED).** `e'_t - e_t = [t in I] Delta_{t+k-rho}` with
`I := [G-k, G+q-k) ∩ [0,d)`, because `e_t = f_k(t) - [t >= G-k] Delta_{t+k-rho}`
and `f_k` is `q`-periodic. Hence

```
Delta R2 = sum_{t in I} Delta_{t+k-rho} (p_t + p_{t+r}).
```

For `R3`: `e'_{G+q-d+t} = f_k(G+q-d+t) - [G+q-d+t >= G+q-k] Delta_{G+q-d+t+k-rho}
= f_k(G-d+t) - [t >= d-k] Delta_{G-d+t+k-rho} = e_{G-d+t}` (the indicator and
`f_k` are unchanged by the shift `q`), so `Delta R3 = sum_{t<d} (e'_t - e_t)
e_{G-d+t} = sum_{t in I} Delta_{t+k-rho} e_{G-d+t}`. Since
`e_{G-d+t} = f_k(t+rho) - [t >= d-k] Delta_{t+k-rho}` (`G-d ≡ rho` mod `q`),

```
Delta R2 + Delta R3 = sum_{t in I} Delta_{t+k-rho} X_t,
X_t := p_t + p_{t+rho+k} - [t >= d-k] Delta_{t+k-d},
```

with `Delta_{t+k-d} = Delta_{t+k}` (R-O3R5-1: the slip of `e_{G-d+t}` is
`Delta_{G-d+t+k-rho}` and `G-d ≡ rho` modulo `q`).

**`R4` (PROVED).** With `M0 := [max(d,G-k), G-2d)` and
`M1 := [max(d,G+q-k), G+q-2d)`, the same substitution gives

```
Delta R4 = -cut_A - 2 sum_{t in M1} Delta_{t+k-rho} p_{t+d}
                 + 2 sum_{t in M0} Delta_{t+k-rho} p_{t+d}:
```

the added block `[G-2d, G+q-2d)` contributes `2 sum f_k(t) p_{t+d}`, which is
`2 (S_k - |p|) = -cut_A` because it is a whole period (and `p_{t+d} = p_t`);
the slip indicators contribute `-Delta` on `M1` and `+Delta` on `M0`.

### 2.2 Lemma REM-FORM (PROVED by the transcription; exact check)

**Statement.** In the normal form with `m > 6d`, `1 <= k <= G-d`, binary
`q`-periodic `p`,

```
Rem := D(G+q) - D(G) + cut_A
     = sum_{t in I} Delta_{t+k-rho} X_t
       - 2 sum_{t in M1} Delta_{t+k-rho} p_{t+d}
       + 2 sum_{t in M0} Delta_{t+k-rho} p_{t+d}.
```

*Proof.* Add the three displayed zone differences of Sec. 2.1 (`Delta R1 =
Delta R5 = 0`). `[]`

The formula is exactly checked for every `p` in the scanned range (verifier
Block A, `803` forms at the default bounds: `q <= 4`, `D0 <= 2`, `rho < q`,
`T in [5D0, 5D0+1]`, every `k`, every `p`).

### 2.3 Theorem G-DIFF-POS (PROVED): the identity for `k <= G-d`

**Statement.** Let `q >= 2`, `d = q D0`, `G = q T + rho` with `m = G + d >
6d`, and `1 <= k <= G-d`. Then for every binary `q`-periodic `p`,

```
D(G+q) - D(G) = -cut_A(p) = - sum_c (p_c - p_{c+k})^2.
```

*Proof.* By `m > 6d` and `k <= G-d` one has `G-k >= d`, so
`I = [G-k, G+q-k) ∩ [0,d)` is empty (its elements are `< d`). Also
`G+q-k >= q + d > d`, so `M1 = [G+q-k, G+q-2d)` and
`M0 = [max(d,G-k), G-2d) = [G-k, G-2d)`. If `k < 2d` both are empty and
`Rem = 0` by Lemma REM-FORM. If `k >= 2d`, write `t = G+q-k+i` in the `M1`
sum and `t = G-k+i` in the `M0` sum, `i in [0, k-2d)`; in both, `t+k-rho`
and `t+d` depend only on `i` modulo `q` (`t+k-rho ≡ i-rho` and
`t+d ≡ i-k`, using `d ≡ 0`), so the summands agree term by term and the two
sums cancel. Hence `Rem = 0`, i.e. `D(G+q) - D(G) = -cut_A`. `[]`

**Remark on the hypothesis.** The interval lengths in the `M` sums are
`k-2d`, which can exceed `q`; the termwise identification uses only the
periodicity of `Delta` and `p` in the running index, so it holds verbatim.
The interval `I` is exactly what makes `k > G-d` different: it is nonempty as
soon as `G-k < d`.

### 2.4 The range is exact: counterexamples for `k > G-d` (COMPUTED exact)

**COMPUTED exact** (verifier Block C; exact integer arithmetic, every `p`):

- **Minimal counterexample.** `m = 19`, `L = 16`, `d = 3`, `u = 010`
  (`q = 3`, `G = 16`, `T = 5`, `D0 = 1`, `rho = 1`), `k = 14`, `p = 010`
  (so `z = rot_14(P)`, `p = u^infty`): `D(G) = -8`, `D(G+q) = D(22) = -9`
  (`m = G+q+d = 22`, R-O3R5-2), and `cut_A = 2`; so
  `D(G+q) - D(G) = -1 != -2 = -cut_A`. The instance is a
  legal normal-form instance (`m = 19 > 6d = 18`, `G = 16 >= L`, `h = 3 = d`).
  No counterexample exists with `m < 19` (the complete scan of every legal
  instance with `m < 19` - necessarily `q = 2`, `d = 2`, `m` from `13` to
  `18` - is in the audit verifier Block 5, not in Block C (R-O3R5-3); it
  finds none; the `rho = 0` cases are also proved by Theorem SLIP-ZERO).
- **Per instance.** For every `q in [3,4]`, `D0 in [1,2]`, `rho != 0` and
  `T in {5D0, 5D0+1}` there is some `k > G-d` and some `p` where the identity
  fails (Block C asserts this instance by instance).
- The `q = 2` case is not scanned by Block C; the audit verifier scans it
  and finds counterexamples from `m = 25` on (R-O3R5-4): `q = 2`, `D0 = 2`,
  `rho = 1`, `T = 10`, `k = 19`, `p = 10` has `D(G+q) - D(G) = 0 != -2 =
  -cut_A`, so the failure beyond `k = G-d` is not confined to `q >= 3`.

This does not contradict the rotcls4 COMPUTED identity
[x10-o3-rotcls4-506.md](x10-o3-rotcls4-506.md) Sec. 2.2, which was scanned at
`k in [1,3q)`: with `G > 5d` and `d >= q` one has `G-d > 4d >= 4q > 3q`, so
that scanned range is inside the now-proved range `k <= G-d`. It narrows the
implicit generality to `k <= G-d`.

## 3. The correction form `C`

### 3.1 Corollary C-IND (PROVED for `k <= G-d`; can fail beyond, COMPUTED exact)

Define the quadratic form `C := D + (T-D0) cut_A` (`T = (G-rho)/q`). By
Theorem G-DIFF-POS, for `k <= G-d` and `G` and `G+q` both `> 5d`,

```
C(G+q) = D(G+q) + (T+1-D0) cut_A = D(G) - cut_A + (T+1-D0) cut_A = C(G).
```

So `C` is independent of `T` for `k <= G-d` (PROVED). When `D` has Laplacian
shape at both `G` and `G+q`, this is the weight statement
`w(G+q) - w(G) = A_k`, i.e. `w = (T-D0) A_k - C` (R-O3R5-5; the rotcls4
weight correction is `w - (T-D0) A_k = -C`), the corrected split of
[x10-o3-rotcls4-506.md](x10-o3-rotcls4-506.md) Sec. 2.4.

For `k > G-d` it is **FALSE in general** (COMPUTED exact, verifier Block D):
`q = 2`, `D0 = 2`, `rho = 1`, `k = 19`, at `G = 21` (`T = 10`, `m = 25`) the
form is `C = 16` (weight correction `-16`) and at `G = 27` (`T = 13`,
`m = 31`) it is `C = 18` (weight correction `-18`) (R-O3R5-5).
Note `k = 19 > G-d = 17` at the first instance. (At `rho = 0` it is
identically `0`, so the failure needs `rho != 0`.)

### 3.2 Dependence on `D0`

The `D0`-independence holds only for `k < q` (imported R-O3R4-1). Regressed
exactly: at `q = 3`, `rho = 1`, `k = 5`, `C = (1/2, 1/2, -3/2)` at `D0 = 1`
(`G = 31`) but `C = (-1/2, 1/2, -3/2)` at `D0 = 2` (`G = 46`), while at `q = 2`,
`rho = 1`, `k = 1 < q` the corrections at `D0 = 1` and `D0 = 2` agree
(`C = 0` on the single edge both times; verifier Block D).

## 4. The base family `T = 5 D0` and the reduction

### 4.1 Corollary RED (PROVED from Theorem G-DIFF-POS)

For `rho > 0`, `G0 := 5d + rho` (`T0 = 5 D0`, `m0 = 6d + rho > 6d`) and
`k <= G0 - d = 4d + rho`, summing Theorem G-DIFF-POS from `G0` to
`G = qT + rho`:

```
D_G(p) = D_{G0}(p) - (T - 5 D0) cut_A(p).
```

(The hypothesis `k <= G-d` holds at every intermediate `G >= G0` because it
holds at `G0`.) For `rho = 0` the base is the boundary `m = 6d`, but that case
is already fully proved by Theorem SLIP-ZERO
([x10-o3-rotcls4-506.md](x10-o3-rotcls4-506.md) Sec. 2.1:
`D = -(T-D0) cut_A`), so the reduction is only needed for `rho > 0`.

### 4.2 Base scans (COMPUTED exact)

Verifier Block E, for every `q <= 10` (`q <= 12` with `--extended`),
`D0 <= 2`, every `rho in [1,q)`, every `k in [1,G0)` and **every** binary
`q`-periodic `p` (`G0 = 5q D0 + rho`, `m0 = G0 + d`):

- `D_{G0}(p) <= 0`;
- if `k` is not in the `q`-orbit of `G0` and `D_{G0}(p) = 0`, then
  `minperiod(p) < q`.

The scan enumerates every `p`, hence every `u` (`u = p[:d]`; the form depends
only on `q`). It is finite evidence, not a proof: the base case is the hard
core and is not proved here.

### 4.3 What the reduction now proves

Combining Sec. 4.1 with the base scan (so: PROVED from a finite computed
base):

- `D_G(p) <= 0` for **every** `T >= 5 D0` (not only the scanned `T`), every
  binary `p`, every `k <= 4d + rho`, for the base scan's range `q <= 10`
  (`q <= 12` with `--extended`), `D0 <= 2` (R-O3R5-6);
- for `T > 5 D0`, `D_G(p) = 0` implies
  `D_{G0}(p) = (T-5D0) cut_A(p) >= 0`, hence `D_{G0}(p) = cut_A(p) = 0`,
  hence `p_c = p_{c+k}` for all `c` and `minperiod(p)` divides `gcd(q,k)`.
  For a non-orbit `k` (`k mod q != 0`) this is `minperiod(p) < q`, **without
  any scan at the larger `T`** (same base range; the base scan is the only
  finite input).

So the kernel containment at non-orbit `k` is now proved for all `T > 5D0`
given the base, and only the base `T = 5 D0` itself remains computed. This is
a strict improvement of the rotcls4 status, where both statements were
scanned at finitely many `T` only.

## 5. What is not done

- No proof of the base case: neither `D_{G0}(p) <= 0` nor the base kernel
  statement is proved. `ROT-CLS-(1)` for `q ∤ m` stays **OPEN**.
- The range `k > 4d + rho` is not covered by the reduction: for `k > G-d` the
  `G`-difference identity is false (Sec. 2.4), so the correction form `C` is
  genuinely `T`-dependent there.
- Goal 3 (`E-ID` for binary anagrams, the E-system forces the `q`-orbit) is
  not done; goal 4 (`h >= 2d`, then `c = 3`) is not started.
- No Lean, no milestone completion, no leaf upgraded.

## 6. Verification

`python3 docs/research/verify_506_x10_o3_rotcls5.py` (standard library only,
exact integers/Fractions, no randomness, no floating point in any decision;
every scan enumerates every `p in {0,1}^q`, hence every `u`):

- **A** (`803`). Lemma REM-FORM: the displayed remainder formula equals
  `D(G+q) - D(G) + cut_A`, every `p`, every `k`, `q <= 4`, `D0 <= 2`,
  `rho < q`, `T in [5D0, 5D0+1]`.
- **B** (`2220`). Theorem G-DIFF-POS: `D(G+q) - D(G) = -cut_A` for every `p`
  and every `k <= G-d`, `q <= 5`, `D0 <= 2`, `T in [5D0, 5D0+2]`.
- **C** (`21`). Sec. 2.4: the pinned minimal counterexample (`D = -8, -9`,
  `cut_A = 2`) and, per instance, some failing `k > G-d`, `q in [3,4]`,
  `D0 <= 2`, `rho != 0`, `T in {5D0, 5D0+1}`.
- **D** (`1319`). Sec. 3: `C(G) = C(G+q)` for every `k <= G-d`, plus the exact
  failures (`q = 2`, `D0 = 2`, `rho = 1`, `k = 19`: `-16` vs `-18`) and the
  `D0` regressions (differs at `q = 3`, `rho = 1`, `k = 5`; agrees at
  `q = 2`, `rho = 1`, `k = 1`).
- **E** (`5190` default, `9020` with `--extended`). Sec. 4.2: the base scans,
  every `p`, every `k`, `q <= 10` (`q <= 12`).
- **F** (`4`). Regressions: the `m = 25` certificate (`w_12 = -1/2`,
  `v^T M v = 1008`), the `q = 6`, `m = 37` kernel word (mask `36`, `D = -16`),
  the `q = 4`, `m = 25`, `k = 19` kernel word `0101`, and the agreement of
  the definitional defect with `C2-DEFECT` at pinned instances including the
  Sec. 2.4 counterexample.
- **G** (`720`). Theorem SLIP-ZERO regression (`rho = 0`): `w = (T-D0) A_k`
  and the exact kernel.

Default run: `2500096` checks, `OK`, about `72` s. `--extended`: `14641846`
checks, `OK`, about `7m41s` (Block E to `q = 12`). Peak memory is a few tens
of MB (measured `12` MB for Block E at `q = 11`), far below `2 GB`.

## 7. Ledger

**Question.** Packet #506/O3, gap-map leaf O3, exactly `eps = 1/20`, case
`c = 2`, `q ∤ m`, in order: (1) prove the `G`-difference identity
`D(G+q)-D(G) = -cut_A` by transcribing the slip correction, and then the
`T`-independence of `C`, reducing the binary conjecture to `T = 5 D0`;
(2) prove the binary statement in the base case (`D_{G-d}(p) <= 0`, equality
only at `minperiod(p) < q`), settling `ROT-CLS-(1)` for `h < 2d`;
(3) alternatively `E-ID` for binary anagrams and the E-system forces the
`q`-orbit; (4) only after a full proof, `h >= 2d` and `c = 3`.

**Result.** (1) **Proved for `k <= G-d` and false beyond.** The slip
transcription gives Lemma REM-FORM exactly (the `R2+R3` part and the `R4`
part are derived zone by zone), and for `k <= G-d` the two surviving `R4`
sums cancel termwise: Theorem G-DIFF-POS, `D(G+q)-D(G) = -cut_A` for every
binary `q`-periodic `p`. The range is exact: the minimal counterexample is
`m = 19`, `L = 16`, `d = 3`, `u = 010`, `k = 14`, `p = 010` with
`D = -8, -9` and `cut_A = 2` (COMPUTED exact). Consequently the correction
form `C = D + (T-D0)cut_A` is `T`-independent for `k <= G-d` (PROVED) and not
beyond (exact failure at `q = 2`, `D0 = 2`, `k = 19`). The reduction
`D_G = D_{G0} - (T-5D0)cut_A` (Corollary RED) is proved for `k <= 4d+rho`.
(2) **Base case not proved.** The base scans (`T = 5 D0`, every `p`, every
`k`) give `D <= 0` and, off the `q`-orbit, zeros only at `minperiod < q`, for
`q <= 10` (`q <= 12` extended), `D0 <= 2` (COMPUTED). Via Corollary RED this
now yields `D_G <= 0` for all `T` at `k <= 4d+rho`, and kernel containment
for all `T > 5D0` off the orbit **without further scans**, in the same base
range (R-O3R5-6). (3), (4) not done.
`ROT-CLS-(1)` for `q ∤ m` stays **OPEN**. **O3 stays OPEN; no leaf upgraded;
milestone 2 not complete.**

**Epistemic class.** Analytical proofs: Lemma REM-FORM and Theorem
G-DIFF-POS, Corollary C-IND (in range), Corollary RED. Exact finite
computations complete for the stated ranges only: the counterexamples, the
base scans, the `D0` regressions, the `C` failure. Imported audited results at
their audited scope: `TWO-ARC-CLASS`, `C2-FORM`, `C2-DEFECT`, the zone
identity (R-O3RC3-3), `ROT-CLS-ZERO`, `SLIP-ZERO`, `E-SYSTEM`, `ZERO-LAG`,
`LAG-FIBRE`, and the repairs R-O3RC2-1..5, R-O3RC3-1..6, R-O3R4-1..7. No
general lower bound, no Lean, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`; binary
alphabet in the defect and finite sections; `G >= L` (`h >= d`, `m > 6d`) in
the two-arc sections; exact arithmetic; no primitivity assumed in the
combinatorial statements.

**Evidence.** Secs. 2-4 and
[verify_506_x10_o3_rotcls5.py](verify_506_x10_o3_rotcls5.py) (`2500096` exact
checks at the default bounds, `OK`, `72` s; `14641846` with `--extended`,
`OK`, `7m41s`); the audited statements of the `c = 2` chain and their reviews.

**Failed approaches.** (i) The `G`-difference identity for every `k`:
false for `k > G-d` (Sec. 2.4). (ii) `C` independent of `D0` for all `k < d`:
false from `k >= q` (imported R-O3R4-1, regressed). (iii) Proving the base
case: not attempted to completion. The base statement is exactly the kernel
containment (the zero word is always a zero of the form), and the scan
supports it only for non-orbit `k`; for orbit `k` zeros at minimal period `q`
exist, and the zone identity at `G0 = 5d + rho` offers no obvious
simplification.

**Recommended next packet.** (i) The base case `T = 5 D0` at `k <= 4d+rho`:
prove `D_{G0}(p) <= 0` on the binary cube, or find a counterexample at
`minperiod(p) = q` (the verifier's Block E enumerates every `p`). (ii) The
range `k > G-d`: since `C` is `T`-dependent there, look for a different
normalisation (for instance `C` at fixed `G-k`, which is `T`-independent by
the termwise pairing of Sec. 2.3). (iii) Alternatively `E-ID` for binary
anagrams and the E-system forces the `q`-orbit. (iv) Only then `h >= 2d` and
`c = 3`.

**Branch and commit.** `research/506-s50-o3rotcls5-20261217`, based on
`origin/research/506-s50-o3rotcls4audit-20261217` with `origin/optimal-noisy`
merged before pushing; this note, its verifier and the O3 gap-map update are
committed on that branch (signed commit, `Co-authored-by` per AGENTS.md).

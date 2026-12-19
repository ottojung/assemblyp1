# O3 `c = 2`, `q ∤ m`: `D`-independence is PROVED for `1 <= s <= G-k`, hence `M-IND`, and the kernel-lag bridge closes for `k <= d-q` (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; NOT independently
audited.** No Lean formalization, no milestone completion, no leaf upgraded.
Issue #506, milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3dindfix-20261219`, based on `origin/optimal-noisy`
(`0cd01d74`). The exact verifier is
[verify_506_x10_o3_dindfix.py](verify_506_x10_o3_dindfix.py).

This packet repairs the one-step `D`-independence bridge of
[x10-o3-dind-506.md](x10-o3-dind-506.md)
([review](x10-o3-dind-506-review.md), repairs R-O3D-1..2) by the
period-sum computation over the three `q`-periodic runs of `b` that its
recommended-next-packet line asked for. It continues the `c = 2` chain after
[x10-o3-mind-506.md](x10-o3-mind-506.md)
([review](x10-o3-mind-506-review.md), R-O3M-1..3),
[x10-o3-span-506.md](x10-o3-span-506.md)
([review](x10-o3-span-506-review.md), R-O3S-1..5),
[x10-o3-ring-506.md](x10-o3-ring-506.md)
([review](x10-o3-ring-506-review.md), R-O3R-1..6) and the earlier `E-ID`,
`BASE-11`, `BASE-6..10` and `ROT-CLS-(1)` packets with their reviews
(R-O3E-1..3, R-O3B11-1..3, R-O3B6-1..5, R-O3B7-1..6, R-O3B8-1..3,
R-O3B9-1..5, R-O3B10-1..3, R-A1..R-A4, R-LF1..2, R-RC1-1..6, R-O3RC2-1..5,
R-O3RC3-1..6, R-O3R4-1..7, R-O3R5-1..6). **All repairs stay in force.** The
audited statements are used only at their audited scope: `TWO-ARC-CLASS`,
`C2-FORM`/`C2-DEFECT`, `E-SYSTEM` (unconditional, R-O3RC2-1), Lemma E-FIX,
Theorem G-DIFF-POS, `ROT-CLS-ZERO`, `ROT-CLS-11`, Lemma POS-CORR, Lemma
E-RHO0, Theorem E-FORCE-0, `MID-CLOSED-U`, `BASE-11`, Theorem E-FORCE-SPAN,
Theorem EFORCE-ROTCLS and Lemma CUT-A-KERNEL.

The packet asked, in order: (1) prove `D`-independence for `s + q <= G - k`
by a period-sum computation over the three `q`-periodic runs of `b`, or prove
`M-IND`, and state exactly what is proved, on which ranges, and what remains;
(2) if `D`-independence is proved there, close the kernel-lag bridge for
`k <= d - 2q` by deriving the interior identity from `G-DIFF-POS` plus
`D`-independence, checking the side conditions exactly; (3) only then
consider `c = 3`.

What is obtained:

- (1) **`D`-independence is PROVED, on a larger range than asked:** for
  `1 <= s <= G - k` (Theorem D-IND, Sec. 2), not only `s + q <= G - k`.
  The proof decomposes `D_s` over the three runs of `b`
  (`b = b0 + c`, `b0 = f_k` periodic, `c` supported on the first and last
  runs) into pieces that are each manifestly independent of `G`, plus a
  period sum that vanishes by reindexing (Sec. 2.3-2.4). The recorded
  sufficient condition `s + q <= G - k` is the `s >= 1` case of the theorem;
  the previously scanned range is reproduced exactly (`39791` in-range checks
  default, `23048` deep, no failure, Sec. 5). The range `s <= G-k` is sharp
  in the sense that `s = G-k+1` already fails at `(3,3,20,1,2,20)`
  (confirmed definitionally at `p = 011`).
- (2) **`M-IND` is PROVED** as a corollary (Sec. 3): `E_s(m+q) = E_s(m)` for
  every `1 <= s <= m-q-1` with `G >= s+q+k` (the recorded statement and
  range). This supersedes the OPEN status recorded for `M-IND`; it is not
  audited yet.
- (3) **The kernel-lag bridge is closed for `k <= d - q`** (Theorem BRIDGE,
  Sec. 4), not only `k <= d - 2q`: for `D0 >= 2`, `1 <= k <= d-q` and
  `s >= 4d+1`, at the shifted instance `G' = s+d`, the interior identity
  `E_s(m') = -cut_A` holds exactly; and it transfers back to every instance
  `G0 ≡ s+d (mod q)` with `s+q <= G0-k` on the `s ≡ G (mod q)` slice. The
  side conditions are checked exactly in the verifier (`81` shifted
  instances default, `168` deep, each with the transfer).
- (4) `c = 3` is not started; what remains is stated in Sec. 6.
- `E-FORCE` for `rho != 0` stays **OPEN** and `ROT-CLS-(1)` for `q ∤ m`,
  `h >= 2d` stays **OPEN** (M-IND is an independence statement for the
  `E_s`, not a non-vanishing statement; Sec. 6).

**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit repair note (2026-12-19, R-O3DF-1).** Independently audited in
[x10-o3-dindfix-506-review.md](x10-o3-dindfix-506-review.md) with
[verify_506_x10_o3_dindfix_audit.py](verify_506_x10_o3_dindfix_audit.py)
(written from scratch, no code shared with the packet verifier; every finite
count reproduced by a different exact representation, `14.7` MB peak). One
statement is narrowed: verdict row 8 said the `k <= d-q` variant of R-O3S-3
is "now unconditional", but only its `M-IND` input is now proved; the
variant's `d`-step periodicity step is still not available (R-O3S-2), and
Theorem BRIDGE reaches the interior identity by a different route that does
not use it. Everything else is confirmed: Theorem D-IND, Lemma M-IND,
Theorem BRIDGE, Corollary TRANSFER and the sharpness witness.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem D-IND: `D_s(m+q) = D_s(m)` for `1 <= s <= G-k` | **PROVED HERE** (Sec. 2); exact check: `37140` default / `35656` deep in-range comparisons, no failure |
| 2 | The recorded range `s + q <= G-k` (dind packet) | **PROVED** as the `s >= 1` case of Theorem D-IND; reproduced exactly (`39791` default, `23048` deep, no failure) |
| 3 | Sharpness: `s = G-k+1` fails at `(3,3,20,1,2,20)` | **COMPUTED exact** (Sec. 2.5), confirmed definitionally at `p = 011` (`-14` vs `-13`) |
| 4 | Lemma M-IND (`E_s` independent of `m` for `G >= s+q+k`) | **PROVED** (Corollary, Sec. 3); exact check `11527` default / `10526` deep in-range comparisons, no failure. Supersedes the recorded OPEN (unaudited) |
| 5 | Theorem G-DIFF-POS at its audited reading (kernel lag) | **PROVED** (imported audited) |
| 6 | Theorem BRIDGE: `G-DIFF-POS` + `D-IND` imply `E_s(m') = -cut_A` for `k <= d-q` | **PROVED** (Sec. 4); exact check `81` default / `168` deep shifted instances with every side condition |
| 7 | Transfer to the original instance on the `s ≡ G (mod q)` slice | **PROVED** (Sec. 4.2); exact check `81`/`168` |
| 8 | The arithmetic `k <= d-2q` (dind packet Sec. 2.4) | **IMPROVED to `k <= d-q`** (Sec. 4.1); the `M-IND` input of the `k <= d-q` variant of R-O3S-3 is now proved (R-O3DF-1: the variant's `d`-step periodicity step is not, and Theorem BRIDGE does not use it) |
| 9 | `E-FORCE` for `rho != 0` | **OPEN** (unchanged; not addressed here) |
| 10 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` | **OPEN** (unchanged; needs `E-FORCE`, EFORCE-ROTCLS) |
| 11 | `ROT-CLS-(1)`: `q | m`, and `q ∤ m` with `h < 2d` | **PROVED** (imported) |
| 12 | `c = 3` | **NOT STARTED** |
| 13 | O3 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with the reduction
`S = X A`, `T = X X` (Lemma `C2-FORM`, imported audited): `m` with
`5m < 6L`, `d in [1, m)`, `G = m - d`, `r = m mod d`, `u = w[:d] in {0,1}^d`,
`w = u^{floor(m/d)} u[:r]` the length-`m` prefix of the `d`-periodic word
`p = u^infty` (R-RC1-1), `q` the minimal period of `u` (so `q | d`),
`P = w[:G]`, `v = w[G:m]`, `z` a multiset permutation of `P`,
`S = w + v + z`, `T = w + w`, `h := m - L`. In the regime `G >= L` one has
`h >= d` and `m > 6d` for `rho > 0`.

Write `d = q D0`, `G = q T + rho` with `0 <= rho < q`, `K := G - k`,
`Delta_a := p_{a+rho} - p_a`, `f_a(t) := p_{t+a} - p_t`. For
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

indices mod `m`. `E_s := D_{s+q} - D_s` for `1 <= s <= L-q-1` (the E-system
range), `cut_A(p) := sum_c (p_c - p_{c+k})^2`, and `k` is a **non-orbit**
when `q ∤ k` and `q ∤ (G-k)`. `minperiod(p)` is the least period of the
`q`-periodic word `p` (a divisor of `q`).

All forms below are exact quadratic polynomials in `p_0..p_{q-1}` modulo
`p_i^2 - p_i`; "equal as forms" is decided by equality on all `2^q` binary
points (a multilinear form vanishing on the cube is zero). The verifier
additionally checks the fast defect formula against the definitional
`2m`-circular `n_11` difference (Block DEF, `9628` checks default, `43512`
deep).

## 2. Theorem D-IND: `D`-independence for `1 <= s <= G-k` (PROVED)

Throughout this section `q >= 2`, `d = q D0` with `D0 >= 1`, `G >= 1`,
`1 <= k < G`, `rho = G mod q`, `m = G + d`, `K = G - k`, and
`1 <= s <= K`. The statement is about the two instances `m` and `m+q`
(same `q`, `d`, `k`, `rho`, `s`), and `p` is any `q`-periodic word.

### 2.1 The three runs of `b` and the shift algebra

By Lemma E-FIX and `d ≡ 0 (mod q)`, the word `b = Delta ++ e` has three
runs:

```
b_j = Delta_j                        for 0 <= j < d,
b_j = f_k(j-d)                       for d <= j < m-k,
b_j = f_k(j-d) - Delta_{j+k-rho}      for m-k <= j < m.
```

(The third run starts at `j = d+K = m-k`, where `t = j-d = K`.) Since
`m ≡ rho (mod q)` and `w_t = p_t` for `0 <= t < m`, the circular shifts in
`D_s` are

```
w_{(j-s) mod m} = p_{j-s} + [j < s]  Delta_{j-s},
w_{(j+s) mod m} = p_{j+s} - [j >= m-s] Delta_{j+s-rho}.        (2.1)
```

### 2.2 The decomposition

Put `b0_j := f_k(j-d)` (periodic on all of `Z`) and `c := b - b0`, so

```
c_j = Delta_j - f_k(j-d)   for j < d,
c_j = 0                   for d <= j < m-k,
c_j = -Delta_{j+k-rho}     for m-k <= j < m.
```

Inserting `b = b0 + c` and (2.1) into `C2-DEFECT` gives the **exact identity**

```
D_s = P1 + P2 + R,                                                (2.2)

P1   = sum_{j<m} b0_j (p_{j-s} + p_{j+s}),
P2   = sum_{j<m-s} b0_j b0_{j+s},
R    = R_lin + R_t1 + R_t2 + R_cb0 + R_b0c + R_cc,
R_lin  = sum_{j<m}   c_j (p_{j-s} + p_{j+s}),
R_t1   = sum_{j<s}   b_j Delta_{j-s},
R_t2   = -sum_{j>=m-s} b_j Delta_{j+s-rho},
R_cb0  = sum_{j<m-s} c_j b0_{j+s},
R_b0c  = sum_{j<m-s} b0_j c_{j+s},
R_cc   = sum_{j<m-s} c_j c_{j+s}.
```

No term is dropped: (2.2) is the definition of the pieces. The verifier
checks (2.2) as an identity of forms at every scanned pair
(`8051` default, `13813` deep, every binary `p`; Block B).

### 2.3 Every piece is independent of `G`

Replace `G` by `G+q` (`m` by `m+q`); `q`, `d`, `k`, `rho`, `s` are fixed and
`s <= G-k <= G+q-k`. Each sum in (2.2) is over a range that either does not
depend on `G`, or has a fixed length and consists of consecutive values of a
`q`-periodic sequence whose start residue modulo `q` is independent of `G`:

- `R_lin`: the ranges where `c != 0` are `[0,d)` (length `d`, a multiple of
  `q`) and `[m-k, m)` (length `k`, start `m-k ≡ rho-k`); on both, `c_j` and
  `p_{j±s}` are `q`-periodic in `j`.
- `R_t1`: `j < s <= K`, so `j` never reaches the last run; `b_j` is
  `Delta_j` (`j < d`) or `f_k(j-d)` (`d <= j < s`) and does not depend on
  `G`. The range `[0,s)` is fixed. (It also does not depend on `G` for a
  different reason: `s <= K` is what keeps `j < m-k`.)
- `R_t2`: `j >= m-s >= m-K = d+k >= d`, so `j` is never in the first run;
  `b_j` is `f_k(j-d)` or `f_k(j-d) - Delta_{j+k-rho}`, and
  `Delta_{j+s-rho}` is `q`-periodic. The window has length `s`, start
  `m-s ≡ rho-s`.
- `R_cb0`, `R_b0c`, `R_cc`: `c` is supported on `[0,d) ∪ [m-k,m)`; every
  range produced by intersecting with `[0,m-s)` is either fixed (`[0,d)`,
  `[0,d-s)`) or a fixed-length window starting at a residue of `m`
  (`m-k`, `m-k-s`, `m-s`), and every summand is `q`-periodic in `j`.

So every piece of `R` is unchanged, and only `P1 + P2` can change.

### 2.4 The period sum vanishes

Since the summands of `P1`, `P2` are `q`-periodic, going from `m` to `m+q`
adds exactly one period:

```
(P1 + P2)(m+q) - (P1 + P2)(m) = rho_s
  := sum_{c<q} F(c) ( p_{c-s} + p_{c+s} + F(c+s) ),   F(c) := p_{c+k} - p_c.
```

Because `p_{c+s} + F(c+s) = p_{c+s+k}`,

```
rho_s = sum_c (p_{c+k} - p_c)(p_{c-s} + p_{c+s+k})
      = [sum_c p_{c+k} p_{c-s} - sum_c p_c p_{c+s+k}]
        + [sum_c p_{c+k} p_{c+s+k} - sum_c p_c p_{c-s}].
```

The second bracket vanishes after the substitution `c -> c-s` in its second
sum; the first after `c -> c-s-k`. Hence `rho_s = 0` **identically** in `p`,
`q`, `k`, `s` (no range condition, no binary use).

### 2.5 The theorem and its sharpness

**Theorem D-IND (PROVED).** For `q >= 2`, `d = q D0` (`D0 >= 1`), `G >= 1`,
`1 <= k < G`, `rho = G mod q` and `1 <= s <= G-k`, the quadratic forms
`D_s` at `m = G+d` and at `m+q = G+q+d` are equal (for every `q`-periodic
`p`; binary in the finite check, since `C2-DEFECT` is audited there).

*Proof.* Secs. 2.2-2.4 applied repeatedly in steps of `q`. `[]`

The theorem strictly contains the recorded scanned condition
`s + q <= G - k` of [x10-o3-dind-506.md](x10-o3-dind-506.md) Sec. 2.2
(`s >= 1`), and it is what that note's recommended next packet asked for.
It does **not** use the non-orbit condition.

**Sharpness (COMPUTED exact).** At `(q,d,G,k,rho) = (3,3,20,1,2)` one has
`K = 19`; at `s = K = 19` the forms agree, at `s = K+1 = 20` they differ, and
the difference is confirmed definitionally at `p = 011`: `D_20(m) = -14`
while `D_20(m+q) = -13` (Block E). This is the recorded first failure
`(3,3,20,1,2,20)`; it is exactly one step past the proved range. Beyond the
range the identity still holds in many cases (`18534` of `37140` outside
checks default, Block A), so `s <= G-k` is a sufficient condition, sharp at
this instance, not a characterization.

## 3. Corollary: Lemma M-IND (PROVED)

**Lemma M-IND.** For `1 <= s <= m-q-1` and `G >= s+q+k`, the form `E_s` at
`m = G+d` equals `E_s` at `m+q` (same `q`, `d`, `k`, `rho`).

*Proof.* `G >= s+q+k` is `s+q <= G-k`. Since `s <= s+q <= G-k`, Theorem
D-IND applies at both lags `s` and `s+q`:

```
E_s(m+q) - E_s(m) = [D_{s+q}(m+q) - D_{s+q}(m)] - [D_s(m+q) - D_s(m)] = 0.
```

`[]`

The exact scan reproduces the recorded range shape: no failure inside the
condition (`11527` comparisons default over `q <= 4`, `D0 <= 2`,
`G` in `[6d+2, 6d+10)`; `10526` deep over `q <= 5`, `G` in `[6d+2, 6d+6)`),
`5259`/`5714` failures outside, first `(2,2,14,1,0,13)` (Block C). This
supersedes the OPEN status of `M-IND` recorded in earlier notes; it is
**unaudited**.

## 4. The kernel-lag bridge for `k <= d-q` (PROVED)

### 4.1 The bridge

**Theorem BRIDGE.** Let `q >= 2`, `d = q D0` with `D0 >= 2`,
`1 <= k <= d-q`, `s >= 4d+1`. Put `G' := s+d` and `m' := G'+d = s+2d`. Then

```
E_s(m') := D_{s+q}(m') - D_s(m') = -cut_A.
```

*Proof.*
(i) `m' = s+2d > 6d` and `k <= d-q < d < s = G'-d`, so Theorem
G-DIFF-POS (imported audited) applies at `G'` with kernel lag `G'-d = s`:

```
D_{s+q}(m'+q) - D_s(m') = -cut_A.                                (4.1)
```

(ii) The lag `S := s+q` satisfies `S <= G' - k` because
`s+q <= s+d-k` is `k <= d-q`; so Theorem D-IND gives

```
D_{s+q}(m'+q) = D_{s+q}(m').                                      (4.2)
```

(iii) `d >= 2q > q` gives `s <= s+d-q-1 = G'-q-1`, so `E_s` is in the
E-system range at `G'`. Combining (4.1) and (4.2): `E_s(m') = -cut_A`. `[]`

The previous arithmetic ([x10-o3-dind-506.md](x10-o3-dind-506.md) Sec. 2.4,
R-O3S-3) gave `k <= d-2q` for the `s+q <= G-k` range; Theorem D-IND at
`s <= G-k` improves it to `k <= d-q` (for the `M-IND` variant the same
bound). The verifier checks every side condition (`m' > 6d`, `1 <= k`,
`k <= G'-d`, `s+q <= G'-k`, `s <= G'-q-1`) and the identity at `81` shifted
instances default (`q <= 4`, `D0 <= 3`, `k <= d-q`, `s in [4d+1, 4d+4)`) and
`168` deep (`q <= 5`), no failure (Block D).

### 4.2 Transfer back to the original instance

**Corollary TRANSFER (PROVED).** Let `G0` be any instance with
`G0 ≡ G' (mod q)`, `G0 <= G'`, `s+q <= G0-k` and `s <= G0-q-1`. Then
`E_s` at `G0` equals `-cut_A`.

*Proof.* By steps of `q` from `G0` to `G'`, `M-IND` (Sec. 3) applies at each
step because `s+q <= G0-k <= G-k` for every intermediate `G`; hence
`E_s(G0) = E_s(G') = -cut_A`. `[]`

This is the sense in which the interior identity is now reached: on the
slice `s ≡ G (mod q)` with `s+q <= G-k`, for `k <= d-q` and `s > 4d`. The
verifier checks the transfer at every bridge instance (`81`/`168`), no
failure. The witness `(q,d,k,rho,s) = (3,3,2,1,13)` of R-O3S-3 has
`k = 2 > d-q = 0`, so it lies outside the bridged range: the R-O3S-3 gap is
closed on `k <= d-q` only, and no more is claimed.

## 5. Verification

[verify_506_x10_o3_dindfix.py](verify_506_x10_o3_dindfix.py) (standard
library only, exact integers, no randomness,
no floating point in any decision; every count is asserted against a pinned
table, so a silently reduced range fails the run, and every block failure is
fatal -- `main` returns nonzero unless every block result is true). Blocks:

- **DEF** (`9628` default, `43512` deep). The fast defect `C2-DEFECT` against
  the definitional `2m`-circular `n_11` difference, every binary `p`, every
  `k`, every `s`.
- **A** (`37140` in-range, no failure; `18534` outside equal, first outside
  failure `(2,2,15,2,1,14)`; deep `35656`/`14898`, same first). Theorem
  D-IND, over every `k` (not only non-orbit), `q <= 4` (deep `q <= 5`),
  `D0 <= 2`, `G` in `[6d+2, 6d+2+10)` (deep `+6`).
- **A0** (`39791` in the recorded range `s+q <= G-k` with no failure,
  `53123` outside, `28160` equal, `0` failures with `K-q < s <= K`,
  first failure `(3,3,20,1,2,20)`). Reproduction of the dind packet's
  Block B pin on its exact range.
- **B** (`8051` instance-lag pairs default, `13813` deep). The
  decomposition (2.2) as a form identity, every `R` piece invariant from
  `m` to `m+q`, and the period sum `rho_s = 0` as a form.
- **C** (`11527` in-range no failure, `16932` outside, `5259` different,
  first `(2,2,14,1,0,13)`; deep `10526`/`15992`/`5714`). Corollary M-IND.
- **D** (`81` bridge instances with `81` transfers default, `168`/`168`
  deep). Theorem BRIDGE and Corollary TRANSFER, every side condition.
- **E**. Sharpness at `(3,3,20,1,2,20)`: `s = 19` agrees, `s = 20` differs,
  confirmed definitionally at `p = 011` (`-14` vs `-13`).

Mutations (`--mutate`, `11/11` caught): `DEF:delta_sign`, `DEF:drop_auto`,
`DEF:runs_shift`, `DEF:rho_zero`, `DEF:w_shift` (semantic, caught by the
definitional comparison), `B:c_drop`, `B:period_drop_auto`,
`B:t2corr_shift` (semantic, caught by the decomposition/invariance/period
assertions), `D:bridge_lag_s` (semantic, caught by the bridge identity),
`A:cond_plus_q` and `C:mind_cond_plus_q` (range changes, caught by the
in-range failure assertions). Only the last two are range mutations.

Default run with `--mutate`: `OK` in `167` s; `--deep`: `OK` in `246` s;
peak memory `15` MB (measured in-process), far below `1.5 GB`.

## 6. What remains

- **`E-FORCE` for `rho != 0` (OPEN).** Theorem D-IND and M-IND are
  independence statements for the `E_s` as `G` grows; they do not give a
  non-vanishing statement. The route `E-FORCE` -> `ROT-CLS-(1)` for every
  `h` (Theorem EFORCE-ROTCLS) still needs `E-FORCE`.
- **`ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` (OPEN).** PROVED for `q | m`
  (`ROT-CLS-ZERO`) and for `q ∤ m` with `h < 2d` (`ROT-CLS-11`).
- **`c = 3` (NOT STARTED).** Every statement here is specific to the
  `c = 2` normal form `S = X A`, `T = X X`. After a full `c = 2` proof what
  would remain for `c = 3` is the general `c`-arc reduction: the three-arc
  period relations and balance (`C3-PER`, `C3-BAL` in
  [x10-o3-c2-506.md](x10-o3-c2-506.md) Sec. 5) and the analogous forcing
  statement for a multiset of arcs, which is not formulated in this note.
  No claim about `c >= 3` is made.
- O3 stays OPEN: the general `c = 2` implication is not proved.

## 7. Ledger

**Question.** Packet #506/O3, open leaf O3, exactly `eps = 1/20`, `q ∤ m`:
prove `D`-independence for `s+q <= G-k` via a period-sum computation over
the three `q`-periodic runs of `b`, or `M-IND`, repairing the kernel-lag
bridge; state exactly what is proved, on which ranges, and what remains.

**Result.** Theorem D-IND is **PROVED** for the full range `1 <= s <= G-k`:
`D_s(m+q) = D_s(m)` as quadratic forms, by the three-run decomposition
`b = b0 + c` into `G`-independent pieces plus the period sum `rho_s`, which
vanishes identically by reindexing. The recorded condition `s+q <= G-k` is
its `s >= 1` case, and the range is sharp at `(3,3,20,1,2,20)` (`s = G-k+1`
fails, definitionally at `p = 011`). **M-IND is PROVED** as a corollary for
`G >= s+q+k`. The kernel-lag bridge is **CLOSED for `k <= d-q`** (was
`k <= d-2q`): at the shifted instance `G' = s+d`, `G-DIFF-POS` plus
`D`-independence at lag `s+q` give `E_s(m') = -cut_A`, and `M-IND` transfers
it to every instance `G0 ≡ s+d (mod q)` with `s+q <= G0-k` on the
`s ≡ G (mod q)` slice. `E-FORCE` for `rho != 0` and `ROT-CLS-(1)` for
`h >= 2d` stay OPEN; `c = 3` not started. **O3 stays OPEN; no leaf
upgraded; milestone 2 not complete.**

**Epistemic class.** Analytical proofs: Theorem D-IND (Sec. 2), Lemma
M-IND (Sec. 3), Theorem BRIDGE and Corollary TRANSFER (Sec. 4), the sharpness
arithmetic. Exact finite computations, complete for the stated ranges only:
the definitional form check, the in-range scans, the decomposition instances,
the bridge side conditions, the sharpness witness. Imported audited results
at their audited scope: `TWO-ARC-CLASS`, `C2-FORM`, `C2-DEFECT`, `E-SYSTEM`
(R-O3RC2-1), Lemma E-FIX, Theorem G-DIFF-POS, `ROT-CLS-ZERO`, `ROT-CLS-11`,
Lemma POS-CORR, Lemma E-RHO0, Theorem E-FORCE-0, `MID-CLOSED-U`, `BASE-11`,
Theorem E-FORCE-SPAN, Theorem EFORCE-ROTCLS, Lemma CUT-A-KERNEL, with the
repairs R-O3E-1..3, R-O3B11-1..3, R-O3B6-1..5, R-O3B7-1..6, R-O3B8-1..3,
R-O3B9-1..5, R-O3B10-1..3, R-RC1-1..6, R-O3RC2-1..5, R-O3RC3-1..6,
R-O3R4-1..7, R-O3R5-1..6, R-O3R-1..6, R-O3S-1..5, R-O3M-1..3, R-O3D-1..2.
No general lower bound, no Lean, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`; binary
alphabet in the defect and finite sections; `G >= L` (`h >= d`, `m > 6d` for
`rho > 0`) in the two-arc sections; exact arithmetic; `p` ranges over every
binary `q`-periodic word; primitivity only where stated. The bridge assumes
`D0 >= 2`, `1 <= k <= d-q` and `s > 4d`.

**Evidence.** Secs. 2-4 and [verify_506_x10_o3_dindfix.py](verify_506_x10_o3_dindfix.py)
(`9628` definitional checks, `37140` D-IND comparisons in range with no
failure, `39791` recorded-range comparisons reproduced, `8051` decomposition
instances, `11527` M-IND comparisons in range, `81` bridge instances with
side conditions, `11/11` mutations caught; `OK` in `167` s default, `246` s
with `--deep`; `15` MB peak), and the audited statements of the `c = 2`
chain.

**Failed approaches.** Not retried here (recorded obstructions stay in
force): the `b`-form route to `E-ID`, window comparison of `|Delta|` against
`|F|,|H|` in the tail, fixed-`k` monotonicity from FIX-K-GEN, the `q = 14`
exhaustive run, the symmetry `D_s = D_{m-s}` (FALSE, `(2,2,14,1,1)`), the
insertion-structure proof of M-IND, the strong zero-set containment
`Z subset {k-invariant}`, and the plain ideal certificate at
`(4,4,27,25,26)`. The decomposition used here is not the insertion argument:
it keeps the three runs of `b` separate and never compares autocorrelations
across the insertion point.

**Recommended next packet.** (i) An independent audit of this note and
verifier (Theorem D-IND, M-IND, BRIDGE, TRANSFER). (ii) With `D-IND` proved,
attack `E-FORCE` for `rho != 0`: the stratified certificate exists at every
scanned prime-power instance, and `M-IND` removes the `m`-dependence of the
`E_s`; what is missing is a non-vanishing argument on the primitive locus.
(iii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3dindfix-20261219`, based on
`origin/optimal-noisy` (`0cd01d74`); this note, its verifier and the O3
gap-map update are committed there (signed commit, `Co-authored-by` per
AGENTS.md).

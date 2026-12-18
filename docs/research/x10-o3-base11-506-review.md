# Independent audit of `x10-o3-base11-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-18, PASS with repairs R-O3B11-1 to
R-O3B11-3.** The audited packet is
[x10-o3-base11-506.md](x10-o3-base11-506.md) (branch
`research/506-s50-o3base11-20261218`, tip `0f859b10`), with its verifier
[verify_506_x10_o3_base11.py](verify_506_x10_o3_base11.py) and the O3
gap-map update. This review was written on branch
`research/506-s50-o3base11audit-20261218`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope
lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_base11_audit.py](verify_506_x10_o3_base11_audit.py),
written from scratch for this audit with no code shared with the packet
verifier: words are plain integer lists, the defect is the *definitional*
ordered pair count `n_11(S,s) - n_11(T,s)` on `S = w v z`, `T = w w`, and
the cut sums are literal pairwise-difference sums. Standard library only,
exact integers, no randomness, no floating point in any decision. Default
run (`q <= 7`, `D0 <= 2`): `10,389,281` checks, `OK`, about `103` s;
`--wide` (`q <= 7`, `D0 <= 3`): `26,937,555` checks, `OK`, about `87` s;
`--mutate`: `OK`; peak memory `15` MB (measured), far below `1.5 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | Theorem BASE-11: `D <= 0` at `G0 = 5d+rho` for every `k in [1,G0)`, every `q`, `D0`, `rho`, `j` and binary `q`-periodic `p`, with the kernel at non-orbit `k`; every range line and hypothesis; own counterexample search | **PASS with repairs** R-O3B11-1, R-O3B11-2: the theorem and every range proof are correct except the BAND-BOUND proof step (statement true, proof repaired) and the scope wording of R3-RANGE (iii) |
| 2 | MID-CLOSED-U: the middle range closed unconditionally from BASE-11 and the audited MID-CLOSED / descent | **PASS**: follows exactly; the landing range `k0 in [2d,4d+rho]` is inside BASE-11 |
| 3 | ROT-CLS-(1) at lag `G-d` for primitive `p`, non-orbit `k`, `T >= 5D0`, `h < 2d`; what is still open | **PASS with repair** R-O3B11-3: the fixed-`k` monotonicity justification for `k >= 2d` is not what FIX-K-GEN gives; the repaired case split proves the same nonvanishing. `h >= 2d`, `E-ID`, the E-system forcing and `c = 3` stay OPEN |
| 4 | The failed approaches: weight bounds alone on `[q,d)`; `D0`-affinity off `k < d`; `E-ID` via the `b`-form; exact NSD proof of the `D(1)` form matrix | **PASS**: each claim checked as stated; nothing to narrow except the word "vanish" for `w'_a` in the band (see Sec. 5) |
| 5 | Scope: O3 OPEN, no leaf upgraded, milestone 2 not complete, no repaired claim reintroduced, no merged theorem contradicted | **PASS** |
| 6 | The verifier: rerun (default, `--wide`, `--mutate`); checks at the stated strength; non-vacuity by mutations | **PASS with caveats**: all runs `OK`, counts match the note; statement-level mutations that falsify a stated claim are caught, but five one-off assertions can be removed without failing the run |

The note's own 17-row verdict table, row by row:

| # | Note's row | Audit |
|---|---|---|
| 1 | `2D = cut_T - cut_S`, `cut_T = 4D0 Q(rho)`, `cut_S = 3D0 Q + R2+R3+R4` | **confirmed** (independent definitional recomputation) |
| 2 | `E_F = Q(j)`, `E_H = Q(j-rho)`, `E_F + E_H >= Q(rho)` | **confirmed** |
| 3 | Lemma R3-RANGE on its three ranges | **confirmed at `G = G0`**; scope repaired (R-O3B11-2) |
| 4 | Lemma WEIGHTS on its four ranges | **confirmed** |
| 5 | Lemma RESID, `Delta_k <= 3 Q(k) + Hwin` for `k < q` | **confirmed** |
| 6 | Theorem BASE-SHORT, `k in [1,q)` | **confirmed** |
| 7 | Theorem BASE-MID3, `k in [d,2d)` | **confirmed** |
| 8 | Theorem BASE-HIGH, `k in (3d+rho,4d+rho)` | **confirmed** |
| 9 | Theorem BASE-TAIL, `k in [4d+rho,G0)` | **confirmed** (the pointwise step `|Delta_{a+k-rho}| <= |F(a)|+|H(a)|` is correct) |
| 10 | Base on `[2d,3d+rho]` = audited WIN-BASE-EXT | **confirmed** (import at its audited range) |
| 11 | Lemma AFF-D0 for `k < d`, `rho > 0` | **confirmed exactly** (doubled form, wider range) |
| 12 | Lemma BAND-BOUND, `Delta_k <= (C+2)Q(j)+Hwin` | **confirmed as a statement**; the printed proof is invalid and is repaired (R-O3B11-1) |
| 13 | Theorem BASE-BAND, `D <= -(3C-1)Q(j)` on `[q,d)` | **confirmed** from AFF-D0 + repaired BAND-BOUND |
| 14 | Theorem BASE-11, all of `[1,G0)` | **confirmed** |
| 15 | Corollary MID-CLOSED-U | **confirmed** from BASE-11 + audited MID-CLOSED |
| 16 | Corollary ROT-CLS-11 | **confirmed** with the repaired proof (R-O3B11-3) |
| 17 | `E-ID`, E-system forcing, `ROT-CLS-(1)` full, `h >= 2d`, `c = 3`, O3 / leaves | **OPEN / unchanged, O3 OPEN**; correct |

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3B11-1, R-O3B11-2 (every range of Theorem BASE-11 re-derived: [1,q) by Lemma RESID, [d,2d) and (3d+rho,4d+rho) by the weight bounds with E_F+E_H >= Q(rho), [4d+rho,G0) by R3 and the pointwise |Delta_{a+k-rho}| <= |F(a)|+|H(a)|, [2d,3d+rho] the audited WIN-BASE-EXT, and the band [q,d) by AFF-D0 and BAND-BOUND; the BAND-BOUND proof's "at most 2 Q(j)" step is false for k >= q and is repaired by splitting k = (C-1)q+k2 and using E-SUM on the full periods and RESID on the remainder; R3-RANGE is scoped to G = G0, where it is used, since (iii) fails at G > G0; an independent exhaustive search finds no counterexample to BASE-11 (value or kernel) for q <= 11, D0 <= 3 (12,975,876 instances) or q <= 12, D0 <= 2 (15,851,392), with WEIGHTS, R3-RANGE, RESID, AFF-D0, BAND-BOUND and the exact BASE-BAND bound clean in the same runs); item 2 **PASS** (MID-CLOSED-U follows exactly: at T* = 5D0 the descent lands at k0 in [2d,4d+rho], inside BASE-11, at T* > 5D0 it is the audited END-WINDOW; kernel and orbit condition propagate; independently reproduced on the middle range for q <= 8, D0 <= 3); item 3 **PASS with repair** R-O3B11-3 (the fixed-k monotonicity for k >= 2d does not follow from FIX-K-GEN; the repaired case split -- G-DIFF-POS for k <= 4d+rho, the shifted FIX-K-GEN descent for k > G-d, MID-CLOSED-U for the middle range -- proves the same nonvanishing at the lag G-d; h >= 2d, E-ID, the E-system forcing and c = 3 stay OPEN); item 4 **PASS** (each failed-approach claim checked: the crude (7D0-C)Q(j)-E_H arithmetic, the non-affinity pin -9,-16,-24, the b-form route not completed, the exact NSD proof still open); item 5 **PASS** (O3 stays OPEN, no leaf upgraded, milestone 2 not complete, no repaired claim reintroduced, no merged theorem contradicted); item 6 **PASS with caveats** (packet verifier rerun: default 10220492 checks OK, --wide 30967276 OK, --mutate 8/8; statement-level mutations: D <= -1 is caught, but removing the kernel assertion, A-EFIX, A-weights, E-affine or B-Hwin survives, as in earlier audits); `O3` stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the O3 entry of the gap map, the scope
  lock, and the `c = 2` chain at its repaired scope: base10 with its
  [review](x10-o3-base10-506-review.md), base9/base8/base7/base6 with
  theirs, the `ROT-CLS-(1)` packets rotcls..rotcls5 with their reviews, and
  the imported statements at their audited scope (`TWO-ARC-CLASS`,
  `C2-FORM`/`C2-DEFECT`, the zone identity (R-O3RC3-3), `SLIP-ZERO`
  ([x10-o3-rotcls4-506.md](x10-o3-rotcls4-506.md)), `ROT-CLS-ZERO`,
  `E-SYSTEM` (unconditional, R-O3RC2-1), Lemma E-FIX, FIX-K,
  FIX-K-GEN, FIX-MONO-GEN, C-K-STEP-GEN, G-DIFF-POS
  ([x10-o3-rotcls5-506.md](x10-o3-rotcls5-506.md)), CORNER-G, COMP-INV,
  CUT-CRIT, WINDOW-BASE, MID-CLOSED (base8 §4.3), WIN-BASE and
  WIN-BASE-EXT (base10 §4.4)).
- Re-derived every proof line of the note by hand, range by range, keeping
  track of which import is used at which exact hypothesis (in particular
  `G = G0` versus general `G`, and fixed-`k` versus fixed-`K`).
- Wrote the independent verifier from scratch (different primitives and a
  different structure than the packet verifier) and ran it at the default
  and wide bounds and with mutation self-tests.
- Wrote independent Go exhaustive searches (in `/tmp/opencode/audit`, not
  committed: the committed verifier is the Python one) over the
  definitional defect for every binary `p`, with the range going well
  beyond the packet verifier: `q <= 11`, `D0 <= 3` (`12,975,876`
  instances) and `q <= 12`, `D0 <= 2` (`15,851,392`); plus the
  consequence searches for MID-CLOSED-U and ROT-CLS-11 (`q <= 8`,
  `D0 <= 3`, `t <= 2`, and `q <= 7`, `D0 <= 2`, `t <= 8`).
- Reran the packet verifier unchanged (default, `--wide`, `--mutate`) and
  mutation-tested modified copies in `/tmp/opencode/audit/mut11` (the
  committed file was never modified).
- Checked every row of the note's verdict table and the scope statements
  against the earlier audits.

## 2. Item 1: Theorem BASE-11

### 2.1 Setting and hypotheses

The setting is the `c = 2` normal form of Sec. 1 with `G = G0 = 5d+rho`,
`d = qD0`, `m = G+d = 6d+rho`, `s = G-d = 4d+rho`, `K = G-k`,
`j = k mod q`, `P = w[:G]`, `z = rot_k(P)`, `S = w + v + z`,
`T = w + w`, `D = n_11(S,s) - n_11(T,s)`, and `p` binary `q`-periodic with
`q >= 2`, `D0 >= 1`, `0 <= rho < q`. These are exactly the hypotheses of
the statement: `L`, `5m < 6L` and `G >= L` are not used by the combinatorial
statement (they only select realizable instances, `L = G` works for
`rho > 0`); the binary hypothesis is used exactly for
`Q(l) = ||B_l p||_1`. No hypothesis is used silently.

Anagram and cut identity: `|S|_1 = |w|_1+|v|_1+|z|_1 = |w|_1+|P|_1+|w|_1
= 2|w|_1 = |T|_1`, and `n_11 = |X|_1 - cut_X/2` gives `2D = cut_T - cut_S`.
I recomputed this definitionally for every instance of the default range.

### 2.2 The ranges

- `[1,q)` (BASE-SHORT, Sec. 6.1). `k < d`, so WEIGHTS (i) gives `w_a >= 7D0`
  and `[K,G) ⊂ [G-d,G)` has weight `1`, so
  `R2 >= 7D0 E_F` and the `H`-part of `R2+R4` is exactly
  `Hwin = sum_{t<k} h(t)`, `h = |B_{rho-k}p|` (I checked the identity
  `sum_{x=K}^{G-1} |H(x)| = Hwin` exactly). With R3-RANGE (i) and
  Lemma RESID, `cut_S-cut_T >= (7D0-3)Q(k) >= 0`, and a zero forces
  `Q(k) = 0`, i.e. `minperiod(p) | gcd(q,k) < q` at non-orbit `k`. Correct.
- `[d,2d)` (BASE-MID3, Sec. 6.2) and `(3d+rho,4d+rho)` (BASE-HIGH,
  Sec. 6.3). `R3 = 0`, WEIGHTS (ii)/(iii) give
  `R2+R4 >= D0(Q(j)+Q(j-rho)) + 4Q(j)` resp. `+ 4Q(j-rho)`, and
  `E_F+E_H >= Q(rho)` finishes. The kernels give `minperiod | gcd(q,j)`
  resp. `gcd(q,j-rho)`, and `q ∤ (G0-k)` rules out the latter being `q`.
  Correct.
- `[2d,3d+rho]` is Theorem WIN-BASE-EXT of base10 §4.4, audited, at exactly
  this range and this `G = 5d+rho`. Correct import.
- `[4d+rho,G0)` (BASE-TAIL, Sec. 6.4). `K <= d`, WEIGHTS (iv) gives
  `w'_a >= D0+4`, R3-RANGE (iii) gives
  `R3 = D0Q - sum_{a<K}|Delta_{a+k-rho}|`, and the key pointwise bound is
  `|Delta_{a+k-rho}| = |F(a)-H(a)| <= |F(a)|+|H(a)|` (I initially misread
  this as a window-shift comparison and re-derived it carefully: it is
  pointwise at the same index `a`). Then
  `cut_S-cut_T >= (D0+4)E_H - W_{[0,K)}(|H|) >= 4E_H` because
  `W_{[0,K)}(|H|) <= ceil(K/q)E_H <= D0 E_H`. Correct.

### 2.3 The band `[q,d)`

- Lemma AFF-D0 (Sec. 7.1). I re-derived `w_a = 7D0+2[a<rho]+h_a` with
  `h_a = D0-C+[a in W]`, `W = [rho,rho+s0)`, `s0 = Cq-k`, and the exact
  law `D = -4D0Q(j)+c(k,p)`; I checked the doubled form
  `2c = C Q(j) - 2P - (W_W(|F|)+Hwin) + Delta_k` exactly for `rho > 0`
  (the lemma's stated scope) in a wider range than the packet verifier.
  At `rho = 0` the displayed formula is not the right one, but the lemma
  does not claim it there.
- Lemma BAND-BOUND (Sec. 7.2). **The statement is true, the printed proof is
  not** (R-O3B11-1). The step "whose sum over `t<k` is at most `2Q(j)`
  (each is a partial sum of the nonnegative sequence `|B_k p|`)" is false for
  `k >= q`: a length-`k` window of a `q`-periodic sequence is up to `C`
  partial sums. Exact witness: `q = 2`, `D0 = 2`, `rho = 1`, `k = 3`,
  `p = 10`, `l = rho-k ≡ 0`: `|B_k p| = |B_1 p| = (1,1)`,
  `Q(j) = Q(1) = 2`, and both windows of length `3` sum to `3 > 2`. The
  statement survives: splitting `k = (C-1)q + k2`, `1 <= k2 <= q`, gives
  `Delta_k = (C-1)Q(rho) + sum_{a<k2}|Delta_a|` and
  `Hwin = (C-1)E_H + sum_{t<k2}h(t)`; for `k2 < q`, Lemma RESID at `k2`
  (with `k2 ≡ j`, `h = |B_{rho-k2}p|`) gives the remainder bound, for
  `k2 = q` it is `Q(rho) <= Q(j)+E_H`; with `Q(rho) <= Q(j)+E_H` this is
  exactly `(C+2)Q(j)+Hwin`. The repaired proof is in the note.
- Theorem BASE-BAND (Sec. 7.3) then gives `c <= (C+1)Q(j)` and
  `D <= -(4D0-C-1)Q(j) <= -(3C-1)Q(j) <= 0` (as `D0 >= C >= 1`), with the
  kernel `minperiod | gcd(q,j) < q` at non-orbit `k`. Correct.

### 2.4 Assembly and hypotheses

`[1,q) ∪ [q,d) ∪ [d,2d) ∪ [2d,3d+rho] ∪ (3d+rho,4d+rho) ∪ [4d+rho,G0)
= [1,G0)`, with `rho = 0` handled by the audited SLIP-ZERO
(`D = -(T-D0)cut_A`, kernel the `k`-invariants). All premises hold. The
equality case is the kernel clause in each range; the kernel branches are
exercised (`3,478` non-orbit zeros in my default run, all with
`minperiod(p) < q`).

### 2.5 Counterexample search (independent)

Definitional `n_11` search over every binary `q`-periodic `p`, every
`rho`, every `k in [1,G0)`:

| range | instances | result |
|---|---|---|
| `q <= 11`, `D0 <= 3` | `12,975,876` | no `D > 0`, no bad kernel; WEIGHTS, R3-RANGE, RESID, AFF-D0, BAND-BOUND and the exact BASE-BAND bound all clean |
| `q <= 12`, `D0 <= 2` | `15,851,392` | no `D > 0`, no bad kernel; band and tail clean |
| `q <= 10`, `D0 <= 3` | `5,271,300` | no `D > 0`, no bad kernel |

This is evidence only, but it goes well beyond the packet verifier
(`q <= 8`, `D0 <= 2`).

## 3. Item 2: Corollary MID-CLOSED-U

Corollary MID-CLOSED of base8 §4.3 assumes the base statement at
`T = 5D0` (value and kernel) and concludes the middle range at `T > 5D0`.
Its two cases:

- `T* = 5D0` (`K <= 3d+rho`): the descent reaches `(G0,k0)` with
  `k0 = G0-K`, and `K >= d` (as `k <= G-d`) gives `k0 <= 4d+rho`, while
  `K <= 3d+rho` gives `k0 >= 2d`. So `k0 in [2d,4d+rho]`, inside
  Theorem BASE-11. Kernel: `D(G0,k0) = 0` and `k0` non-orbit (`k0 ≡ k`,
  `G0-k0 = K ≡ G-k (mod q)`) force `minperiod(p) < q`.
- `T* > 5D0`: (iv) and (iii) of WINDOW-BASE dominate by
  `(G0+q,k*)` and `D(G0+q,k*) = D(G0,k*) - cut_A <= 0`, i.e. the audited
  Corollary END-WINDOW (base10 §5.1).

So MID-CLOSED-U follows exactly from BASE-11 plus the audited statements,
with no extra hypothesis. Independently reproduced on the middle range
(`4d+rho < k <= G-d`, `T = 5D0+1` and `+2`, every `p`) for `q <= 8`,
`D0 <= 3`: `234,936` forms, no positive defect, every off-orbit zero with
`minperiod(p) < q`; and for `q <= 7`, `D0 <= 2`: `58,320` forms. The
landing range `k0 in [2d,4d+rho]` is reproduced for every middle `k` with
`K <= 3d+rho` in the same scan.

## 4. Item 3: `ROT-CLS-(1)` at the lag `s = G-d`

The exact statement ([x10-o3-lagfib-506.md](x10-o3-lagfib-506.md) §3.4):
for every `G >= L` instance and every `k in [0,G)` with `q ∤ k` and
`q ∤ (G-k)`, some lag `1 <= s < L` has `D_s(rot_k(P)) != 0`. The corollary
takes `s = G-d`, admissible (`1 <= s < L`) when `h < 2d`
(`s = L+h-2d`), and `q ∤ m` (so `rho != 0`).

- **Proof (with R-O3B11-3).** The note's sentence "`D(G,k) <= D(G0,k)` at
  fixed `k` ... FIX-K-GEN when `k >= 2d`" misstates the second import:
  FIX-K-GEN is the step `(G,k) -> (G+q,k+q)` at fixed `K`, not at fixed
  `k`. The repaired case split (now in the note): for `k <= 4d+rho`,
  G-DIFF-POS at fixed `k` from `G0`; for `k > G-d`, the shifted descent at
  fixed `K` from `(G0,k0)` to `(G,k)`, `k0 = G0-K`; for
  `4d+rho < k <= G-d`, MID-CLOSED-U directly. In each case the value is
  `<= 0` and a zero propagates to a zero at a non-orbit `k'` of the base,
  contradicting primitivity.
- **What is still open.** `h >= 2d` (the lag `G-d` is not admissible and
  another lag is needed), `E-ID` and the E-system forcing the `q`-orbit
  (the last input of the full `ROT-CLS-(1)` route), and then `c = 3`.
  `ROT-CLS-(1)` for `q ∤ m` stays OPEN. Correct in the note.
- **Finite check.** `D(G,k) != 0` at every non-orbit `k` for primitive `p`,
  `G in {G0,...,G0+8q}`, `q <= 7`, `D0 <= 2` (`1,393,236` forms) and
  `G in {G0,G0+q,G0+2q}`, `q <= 8`, `D0 <= 3` (`1,876,968` forms): no
  zero. The fixed-`k` monotonicity `D(G,k) <= D(G0,k)` also holds on all
  of these (`1,207,296` and `1,612,296` forms), so the note's sentence is
  numerically true but not derivable from the cited theorems as stated.

## 5. Item 4: the failed approaches

- (i) Weight bounds alone on `[q,d)`. The arithmetic checks: with
  `w_a >= 7D0`, `w'_a >= C-1`, `Delta_k <= C Q(j)+Hwin` and
  `Hwin <= C E_H`, the crude bound is `(7D0-C)Q(j) - E_H`, of indefinite
  sign. One word is wrong: `w'_a` cannot "vanish" on `[q,d)` itself
  (`k >= q` gives `w'_a >= floor(k/q) >= 1`); it can vanish only for
  `k < q`. The conclusion (the crude bound has no definite sign) is
  correct.
- (ii) `D0`-affinity off `k < d`. Reproduced exactly: `q = 3`, `rho = 1`,
  `k = 5`, `p = 100` has `D = -9, -16, -24` at `D0 = 1,2,3` (differences
  `-7, -8`), so the affine law does not extend past `d`. Correct.
- (iii) `E-ID` by the `b`-form: still not completed; the note claims no
  advance, consistent with the earlier packets. Nothing to check.
- (iv) Exact NSD proof of the `D(1)` form matrix: still open (exact only
  for `q <= 8` in the base10 audit). Correct.

## 6. Item 5: scope

O3 stays OPEN (the O3 entry keeps `LABEL: OPEN`), no leaf is upgraded,
milestone 2 is not claimed complete, and the note says so in its status,
item (3), row 17 and ledger. No claim removed by an earlier audit is
reintroduced: the false base10 bounds `w_a <= 3D0+2`, `w'_a >= 5D0-2` do
not occur in the note; `T*` is at the repaired range; the `rho = 0`
boundary is left to SLIP-ZERO; R-O3B10-2's landing range is used as
repaired. No merged theorem is contradicted: WIN-BASE's `D <= -D0Q(rho)` at
the window is compatible with `D <= 0`; the sharpness witness
(`q = 8`, `rho = 1`, `k = 2`, alternating `p`: `D = 0`, `Q = 8`) is a
non-orbit zero with `minperiod(p) = 2 < 8`, exactly the kernel escape;
SLIP-ZERO, E-SYSTEM, MID-CLOSED, G-DIFF-POS and FIX-K-GEN are used at their
audited scope.

## 7. Item 6: the verifier

Rerun of [verify_506_x10_o3_base11.py](verify_506_x10_o3_base11.py)
unchanged:

| run | result |
|---|---|
| default (`q <= 7`, `D0 <= 2`) | `10,220,492` checks, `OK`, `34` s |
| `--wide` (`q <= 8`, `D0 <= 2`) | `30,967,276` checks, `OK`, `2` min `3` s |
| `--mutate` | `8/8` mutations caught, `OK`, `10,232,224` checks |

Every form count asserted in `main` matches the note's Sec. 10
(A `150912`/`406912`, B `150912`/`406912`, C `16368`/`45040`,
D `150912`/`406912`, E `26088`/`71144`, band `9720`/`26104`,
band max `0`). Block D really checks the theorem on every `k in [1,G0)`
for every mask at the stated bounds; Block E checks the `D0`-affinity of
`c` and the bound `c <= (C+1)Q(j)`; the band instances are counted and
their maximum defect asserted `0`.

Statement-level mutations (copies in `/tmp/opencode/audit/mut11`, the
committed file untouched):

| mutation | result |
|---|---|
| `D <= 0` strengthened to `D < 0` in Block D | caught (zeros exist) |
| kernel assertion removed | **not caught** |
| `A-EFIX` assertion removed | **not caught** |
| `A-weights` assertion removed | **not caught** |
| `E-affine` (`c == c2`) assertion removed | **not caught** |
| `B-Hwin` assertion removed | **not caught** |

So the verifier's checks are not vacuous (the value assertion and the
built-in mutations are tight), but several one-off assertions are not
independently tight: removing them does not fail the run. The two
structural limitations: the verifier does not check Lemma BAND-BOUND's
inequality itself, nor the exact BASE-BAND bound `-(3C-1)Q(j)` (only
`band_max = 0`), nor the consequences MID-CLOSED-U and ROT-CLS-11; and
`proved_range` is dead code. These are coverage notes, not wrong
statements: the note's Sec. 10 describes exactly what the verifier does.
My audit verifier covers the missing inequalities and both corollaries.

## 8. Repairs

- **R-O3B11-1** (note Sec. 7.2, Lemma BAND-BOUND). The proof step bounding
  the second window by `2Q(j)` is false for `k >= q` (exact witness in
  Sec. 2.3 above). The statement is true; the proof is replaced by the
  split `k = (C-1)q + k2` with Lemma E-SUM on the full periods and Lemma
  RESID on the remainder. No statement changes.
- **R-O3B11-2** (note Sec. 3, Lemma R3-RANGE). Clause (iii) needs
  `K <= d`; at `G > G0` it is false (`q = 2`, `D0 = 1`, `rho = 1`,
  `p = 10`, `G = 13`, `k = 10`: real `R3 = 0`, formula `-1`). Scoped to
  `G = G0`, its only use.
- **R-O3B11-3** (note Sec. 8.2, Corollary ROT-CLS-11). The fixed-`k`
  monotonicity for `k >= 2d` is not a consequence of FIX-K-GEN as cited;
  the case split is corrected (G-DIFF-POS / shifted descent /
  MID-CLOSED-U). The corollary's statement is unchanged.

No theorem, finite count or earlier repair is weakened.

## 9. Counterexample hunt

Independent Go enumeration of the definitional defect (not committed; the
committed verifier is the Python one): every binary `q`-periodic `p`,
every `rho`, every `k in [1,G0)`, `q <= 12`, `D0 <= 2` and `q <= 11`,
`D0 <= 3`: no positive defect, no off-orbit zero at `minperiod(p) = q`.
The consequence searches (`q <= 8`, `D0 <= 3`, `t <= 2`; `q <= 7`,
`D0 <= 2`, `t <= 8`) find no counterexample to MID-CLOSED-U or to the
ROT-CLS-11 nonvanishing. This is evidence only.

## 10. Ledger

**Question.** Is `x10-o3-base11-506.md` correct: does the cut count really
prove the base at `T = 5D0` for every `k in [1,G0)` (value and kernel), does
MID-CLOSED-U follow unconditionally, and does ROT-CLS-11 give the lag
`G-d` nonvanishing where it claims it?

**Result.** Yes, with three repairs. Theorem BASE-11 is correct: every
range proof is valid (the tail's pointwise step included), the band is
closed by the exact affine law and BAND-BOUND (whose printed proof is
repaired), and `[2d,3d+rho]` is the audited WIN-BASE-EXT. MID-CLOSED-U
follows exactly. ROT-CLS-11 is correct with a repaired proof. `E-ID`, the
E-system forcing, `h >= 2d` and `c = 3` remain OPEN. **O3 stays OPEN; no
leaf upgraded; milestone 2 not complete.**

**Epistemic class.** Independent audit by a different agent with a
from-scratch exact verifier; analytical re-derivation of every proof line;
exact finite computations complete only for the stated ranges.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; binary alphabet;
`5m < 6L` and `G >= L` in the two-arc sections; exact arithmetic; `p`
ranges over every binary `q`-periodic word.

**Evidence.**
[verify_506_x10_o3_base11_audit.py](verify_506_x10_o3_base11_audit.py)
(`10,389,281` checks default, `26,937,555` with `--wide`, `15` MB peak, no
code shared with the packet verifier), the packet verifier rerun
(`10,220,492` default, `30,967,276` wide, `8/8` mutations), the
statement-level mutation table of Sec. 7, and the Go searches of Sec. 9.

**Failed approaches.** (i) Re-deriving the tail step as a window comparison
of `|Delta|` against `|F|`, `|H|`: the correct reading is the pointwise
`|Delta_{a+k-rho}| = |F(a)-H(a)|`; the window version is false and was
abandoned. (ii) Justifying the fixed-`k` monotonicity for `k >= 2d` from
FIX-K-GEN: not possible as stated; replaced by the shifted descent.
(iii) Extending the BAND-BOUND proof as printed to `k >= q`: false step,
replaced. (iv) A `q = 14`, `D0 <= 2` exhaustive run: killed by the host
resource limits; `q <= 12`, `D0 <= 2` and `q <= 11`, `D0 <= 3` were run.

**Recommended next packet.** (i) `E-ID` and the E-system forcing the
`q`-orbit. (ii) `ROT-CLS-(1)` for `q ∤ m` in the regime `h >= 2d`.
(iii) Then `c = 3`.

**Branch and commit.** `research/506-s50-o3base11audit-20261218`, based on
the packet branch `0f859b10` with `origin/optimal-noisy` merged; this
review, the audit verifier, the repaired note and the O3 gap-map
`AUDIT-STATUS` are committed there (signed commit, `Co-authored-by` per
AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3B11-1 to R-O3B11-3 (applied on this audit branch); O3 stays OPEN.**

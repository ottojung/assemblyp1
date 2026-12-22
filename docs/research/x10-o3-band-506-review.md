# Independent audit of `x10-o3-band-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-22, PASS with repairs R-O3BD-1 to
R-O3BD-5.** The audited packet is
[x10-o3-band-506.md](x10-o3-band-506.md) on
`origin/research/506-s50-o3band-20261222` (tip `9b547b14`, the merge of
`origin/optimal-noisy` into the research commit `edb432cf`), with its exact
verifier [verify_506_x10_o3_band.py](verify_506_x10_o3_band.py) and the O3
gap-map update. This audit was written on
`research/506-s50-o3bandaudit-20261222`, based on the packet branch with
`origin/optimal-noisy` (`9a0912b0`) merged in. The independent verifier is
[verify_506_x10_o3_band_audit.py](verify_506_x10_o3_band_audit.py), written
from scratch with **no code shared** with the packet verifier (standard
library only, exact integer arithmetic, no randomness, no floating point in
any decision).

The audit uses the imported results at their audited scopes:
`TWO-ARC-CLASS` (R-TWOARC-1..5), `C2-FORM`/`C2-DEFECT`/`E-SYSTEM`
(R-O3RC2-1), Lemma E-FIX, Theorem D-ZERO as the full `D`-system
(R-O3SY-1), Theorem LOCUS-ZERO, Theorem D-IND (R-O3DF-1) and Theorem
KG-band (R-O3KG-1). `ID-CUT` and `LIMIT-Z` are treated as CONJECTUREs and
are not used. The scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) is
unchanged: exactly `eps = 1/20`, `c = 2`, `5m < 6L`, unknown length
`h >= L >= 2`, branching allowed, the estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`.

Documents read before starting, in their repaired forms: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O3
and E16 entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all their
`AUDIT-STATUS` paragraphs;
[x10-o3-kg-506.md](x10-o3-kg-506.md) with
[x10-o3-kg-506-review.md](x10-o3-kg-506-review.md) (R-O3KG-1..8);
[x10-o3-ed-506.md](x10-o3-ed-506.md) with
[x10-o3-ed-506-review.md](x10-o3-ed-506-review.md) (R-O3ED-1..4);
[x10-o3-period-506.md](x10-o3-period-506.md) with
[x10-o3-period-506-review.md](x10-o3-period-506-review.md) (R-O3PR-1..4);
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) with
[x10-o3-forceshort-506-review.md](x10-o3-forceshort-506-review.md)
(R-O3FS-1..6); [x10-o3-idcut-506.md](x10-o3-idcut-506.md) with
[x10-o3-idcut-506-review.md](x10-o3-idcut-506-review.md) (R-O3IC-1..3);
[x10-o3-sym-506.md](x10-o3-sym-506.md) with
[x10-o3-sym-506-review.md](x10-o3-sym-506-review.md) (R-O3SY-1..2);
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) with
[x10-o3-s0bound-506-review.md](x10-o3-s0bound-506-review.md) (R-O3SB-1..6);
[x10-o3-dindfix-506.md](x10-o3-dindfix-506.md) with
[x10-o3-dindfix-506-review.md](x10-o3-dindfix-506-review.md) (R-O3DF-1);
and the earlier O3 notes and reviews through their repair notes and the
gap-map `AUDIT-STATUS` paragraphs. **All repairs stay in force.**

## 0. Verdicts

| # | Audited item | Verdict |
|---|---|---|
| 1 | The general-`d` band identity: exact statement, proof line by line, every hypothesis; smallest instances | **PASS with repair** R-O3BD-1 |
| 2 | The remaining `K` band at `d = q` (`G < 2k+q-1`) by non-vanishing at `K`, if reached | **PASS** (documented OPEN, exact computation reproduced) |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part with independent code | **PASS** |
| 4 | Imports at audited scope in repaired form; no removed claim reintroduced | **PASS** |
| 5 | Failed approaches recorded, not used | **PASS** |
| 6 | Scope: O3 OPEN, E16 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/`sorry`/`admit` | **PASS** |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing, non-vacuous, at least `10` further mutations | **PASS with repairs** R-O3BD-5 |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS** |

AUDIT-STATUS: <<Independent audit `o3bandaudit-20261222` (2026-12-22), [x10-o3-band-506-review.md](x10-o3-band-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_band_audit.py](verify_506_x10_o3_band_audit.py), no shared code, exact form engine over the Boolean ring, `OK` default/deep/mutate, `13.7` MB peak): item 1 **PASS with repair** R-O3BD-1 (Lemma TOP-WINDOW re-derived line by line -- the slip decomposition, `sum V = 0`, `sum U = 0` on the stratum, the `T`/`Q` cancellation and the stratum substitution giving `-sum_{u<j} Delta_u Delta_j = cut_rho/2` -- and recomputed as an exact polynomial identity at `1839` instances (`2205` deep), including the smallest class `G = 5d + rho` the packet does not scan; one support sentence is corrected: `b` is supported on `[0,d) u [m-k,m)`, not `[0,d) u [K,G)`; Theorem BAND-GEN is re-derived: the band is in the `E`-system range, the telescoping identity, `w1 = cut_rho/2`, `w2(d) = w2(q)` by the audited D-IND at every `s <= G-k`, `w2(q) = 0` by the audited KG-band identity, all four steps also checked as forms at `408` instances; Corollary CLAIM-S-BAND follows); item 2 **PASS** (the remaining `K` band is correctly left OPEN: Conjecture K-EDGE is labelled COMPUTED exact, not proved, and the audit reproduces its exact counts per `q` -- `80, 248, 672, 1696, 4096` at `q <= 6`, `9600` at `q = 7` -- the packet's `2696`/`6792` exactly, as points and as form identities (`210`/`285` instances), plus the off-stratum witness `(2,2,12,3,(0,1))` with `D_K = 9`, `E_K = 2`, `cut_rho = 0`; the one-line implication from K-EDGE to Claim S at `d = q` is correct); item 3 **PASS** (packet verifier rerun: default `OK (59593 checks)` in `8` s, `--deep` `OK (211709 checks)` in `44` s, `--mutate` `OK`, `12.7` MB peak; the independent verifier recomputes every claimed identity in its own families -- `1839` TOP-WINDOW form identities, `408` BAND-GEN, `1326` E-zero words of a different family, the K-EDGE table -- and its own pins are exact); item 4 **PASS** (every import used at its audited scope in repaired form -- `TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, the `E`-system, Lemma E-FIX, Theorem D-ZERO as the full `D`-system (R-O3SY-1), Theorem LOCUS-ZERO, Theorem D-IND (R-O3DF-1), Theorem KG-band (R-O3KG-1) -- and `ID-CUT`/`LIMIT-Z` are not used; no removed claim is reintroduced: `LIMIT-FORCE(1)` false, rotation arguments refuted at `q = 6`, plain reversal and form permutations, the locus-only junction split, the fixed-instance span and the `d`-step periodicity are all recorded as failed and unused); item 5 **PASS**; item 6 **PASS** (`O3` and `E16` stay **OPEN**, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean, axiom, `sorry` or `admit`, `c = 3` not started); item 7 **PASS with repairs** R-O3BD-5 (pins literal and asserted, every block failure fatal through `check`/`main`, arguments parsed by exact list membership, no substring test, non-vacuous; `18` further mutations: `14` caught, `4` survivors all explained -- the shortened `k` range is equivalent because `k = G-1` is skipped, the slip-sign flip survives because every Block B instance has `Delta = 0`, and the two K-EDGE halves are redundant while `D_K = 0` holds on the range); item 8 **PASS** (the O3 paragraph is accurate, labelled `UNAUDITED`, and upgrades no label -- `O3` and `E16` stay OPEN; R-O3BD-2 and R-O3BD-3 are appended here); `O3` stays **OPEN**>>

## 1. Item 1: the general-`d` band identity

**What is claimed.** Lemma TOP-WINDOW: for `q >= 2`, `d = q D0`, `D0 >= 1`,
`G > 5d`, `rho = G mod q`, `k in [q, G-q]` and `p` binary `q`-periodic with
`minperiod(p) | gcd(q, k)`,
`sum_{y=G-q}^{G-1} D_y = cut_rho / 2`. Theorem BAND-GEN: for the same data
with `q | k` and `G >= 2k+q-1`,
`sum_{s=K-q+1}^{G-q-1} E_s = cut_rho / 2`. Corollary CLAIM-S-BAND: under
BAND-GEN's hypotheses an `E`-zero word has `cut_rho = 0`,
`minperiod(p) | g_12` and `b = 0`.

**The setting is exact.** `L = G = m-d` with `5m < 6L` gives
`m > 6d`, i.e. `G > 5d`, and `h = m-L = d` (Sec. 1 of the note). The defect
is the audited `C2-DEFECT` formula, `b = (v z) - w = Delta ++ e` is Lemma
E-FIX, `Delta_a = p_{a+rho} - p_a`, and `cut_rho = sum_c Delta_c^2` since
`sum Delta = 0`.

**Line-by-line check of Lemma TOP-WINDOW (Sec. 2).**

- The slip decomposition `D_s = V_s + T_s + U_s + Q_s` is the one of the
  audited Lemma E-ID-BAND proof: from `m = rho (mod q)`,
  `p_{j-s+m} = p_{j-s} + Delta_{j-s}` and
  `p_{j+s-m} = p_{j+s} - Delta_{j+s-rho}`. Exact.
- (a) `sum V = 0`: `V` is `q`-shift invariant, one period gives
  `2 (sum_j b_j)(sum_c p_c)`, and `sum_j b_j = |v z| - |w| = 0`. Exact.
- (b) `sum U = 0` on the stratum: `U_s = -sum_{u<s} e_{G-s+u} Delta_u`;
  summing over `s = G-a`, `a in [1,q]` and putting `v = a+u` gives, for fixed
  `v`, `a in [1, min(q,v)]`. On the stratum `e_v != 0` forces
  `v >= K >= q`, so the inner sum is a full period of `Delta` and vanishes.
  Exact (the written form implicitly uses `a <= v`; the terms with `a > v`
  are absent, not cancelled).
- (c) `sum T`: the inner `a`-sum is a full period for `j < G-q`; for
  `j = G-u`, `u in [2,q]`, `b_j = e_{G-u-d}` and the sum is
  `sum_{t=1}^{u-1} Delta_{-t}`; with `a = u-1` this is the displayed
  `sum T = sum_{a=1}^{q-1} e_{G-d-1-a} (sum_{t=1}^{a} Delta_{-t})`. Exact.
- (d) `sum Q`: pairs `(j, i = j+s)` with `i < m` and `i-j in [G-q, G-1]`.
  Here `i-j > d` because `G > 5d` and `q <= d`. The support sentence is
  the one wrong step: the note wrote that `b` is supported on
  `[0,d) u [K,G)`, but `[K,G)` is the support of `e` in `x`-coordinates;
  as positions of the length-`m` word `b` the support is
  `[0,d) u [m-k,m)`. The conclusion drawn from it is nevertheless right:
  `j >= m-k` forces `i = j+s >= m-k+G-q >= m`, so only `j in [0,d)`
  survives, and then `b_i = e_{i-d}` on the stratum (for `i < m-k` both
  sides are `0`). The coefficient computation that follows -- `j` ranges
  over `[max(0, x-G+d+1), x-G+d+q] ∩ [0,d-1]` for `x = i-d`, giving
  `sum_{j=0}^{q-1-a} Delta_j` for `x = G-d-1-a` (`a in [0,q-1]`) and
  `sum_{j=c}^{min(d-1, q-1+c)} Delta_j` for `x = G-d-1+c` (`c >= 1`), and
  the reduction of the second to `c in [d-q+1, d-1]` because the rest is a
  full period (`d` is a multiple of `q`) -- is exact. Repair R-O3BD-1
  corrects the sentence; the computation is unchanged.
- Cancellation: for `a in [1,q-1]` the coefficient of `e_{G-d-1-a}` is
  `sum_{j=0}^{q-1-a} Delta_j` from `Q` plus `sum_{j=q-a}^{q-1} Delta_j`
  from `T` (since `sum_{t=1}^{a} Delta_{-t} = sum_{j=q-a}^{q-1} Delta_j`),
  i.e. `sum_{j<q} Delta_j = 0`; for `a = 0` it is `sum_{j<q} Delta_j = 0`.
  Exact.
- Stratum substitution: for `c >= d-q+1`, `x = G-d-1+c` lies in
  `[G-q, G-2]`, inside `[K, G)` because `k >= q`; `e_x = -Delta_{x-rho}`
  and `x-rho = c-1 (mod q)`. With `c = d-t`,
  `sum_{j=d-t}^{d-1} Delta_j = sum_{b=1}^{t} Delta_{-b}`. Then
  `-sum_{t=1}^{q-1} (sum_{b=1}^{t} Delta_{-b}) Delta_{-t-1}`
  `= -sum_{u<j<q} Delta_u Delta_j = cut_rho/2` because
  `(sum Delta)^2 = sum Delta^2 + 2 sum_{u<j} Delta_u Delta_j = 0`. Exact
  (re-derived for every `q` by the cyclic reindexing).

**Line-by-line check of Theorem BAND-GEN (Sec. 3).**

- The band `[K-q+1, G-q-1]` lies in the `E`-system range: `K-q+1 >= 1`
  and `G-q-1 >= K-q+1` since `K >= k+q-1 >= q` and `k >= q >= 2`.
- The telescoping
  `sum_{s=a}^{b} E_s = sum_{y=G-q}^{G-1} D_y - sum_{y=K-q+1}^{K} D_y`
  is exact (checked symbolically, both as the direct `E` sum and as the
  two windows).
- `w1 = cut_rho/2` is TOP-WINDOW at `k in [q, G-q]` (`K >= q`).
- `w2(d) = w2(q)`: Theorem D-IND compares `D_s` at `m = G+d` and
  `m+q = G+d+q` for every `1 <= s <= G-k = K`; every `y in [K-q+1, K]` is
  in that range, and D-IND is applied `D0-1` times.
- At `d = q`, KG-band's proof gives `w1 - w2 = cut_rho/2` for every
  stratum word (the theorem states the `E`-zero consequence, the identity
  is what Sec. 4 of the KG note proves), and `w1 = cut_rho/2` again, so
  `w2(q) = 0`.
- Hence `w2(d) = 0` and the band sum is `cut_rho/2`.

All four steps are also verified as exact form identities in the audit
verifier (Block BANDGEN, `408` instances): `w1 = cut/2`,
`w2(d) = w2(q)`, `w2(q) = 0` and `band = w1 - w2`.

**Corollary CLAIM-S-BAND.** BAND-GEN gives `cut_rho = 0`, so `p` is
`rho`-periodic and `minperiod(p) | gcd(q,rho)`; `q | k` gives
`gcd(q,rho) = gcd(q,G) = gcd(q,k,G) = g_12`; Theorem D-ZERO at its audited
scope (the full `D`-system, R-O3SY-1) gives `b = 0`. Exact. This is
Theorem KG-band with `d` arbitrary in place of `d = q`; it is a genuine
extension of the proved subcase.

**Smallest instances.** The smallest admissible data are `q = 2`, `d = 2`,
`G = 11` (`G = 5d+1`, `rho = 1`), `k = 2`, which the packet verifier's
`T in {5D0+2, 6D0}` family does not scan. The audit verifier's TOPWINDOW
block includes the class `T = 5D0` (skipping `rho = 0`, where `G = 5d` is
not admissible), so it checks the smallest instances, and also
`T = 5D0+1`, `5D0+2`, `6D0` at `q <= 4` and `T in {6,7}` at `q = 5`
(`q = 6` deep).

**Hypothesis strength.** `G > 5d` is used in the proof (steps (c), (d) and
the stratum substitution). A finite exact search over `q <= 4`, `D0 <= 3`,
`d+2 <= G <= 5d`, every `k in [q,G-q]` and every stratum word found no
failure of the identity, so the audit does not show the hypothesis is
necessary for the statement -- only that the proof uses it. It is automatic
in the O3 regime, so nothing depends on this.

## 2. Item 2: the remaining `K` band at `d = q`

**What is claimed.** Conjecture K-EDGE (OPEN, COMPUTED exact): for `q >= 2`,
`d = q`, `G = qT+rho > 5q`, `k` a multiple of `q` with `2q <= k < G`,
`K = G-k` and `p` in the stratum, `D_K = 0` and `D_{K+q} - D_K = -cut_rho`.
The note says this is what a non-vanishing argument at `K` would give and
that it would settle Claim S at `d = q` for `q | k`, `k >= 2q`.

**Audit.** The exact computation is reproduced: the packet verifier's
`2696` default and `6792` deep instances are exactly my per-`q` counts
`80, 248, 672, 1696, 4096` (`q <= 5` sums to `2696`, `q <= 6` to `6792`);
the deep run adds `9600` at `q = 7`. The identity is not merely a point
coincidence: it holds as an exact form identity in `210` instances at
`q <= 6` (`285` at `q <= 7`), so for those instances it holds for every
word of the stratum. The off-stratum witness `(q,d,G,k,p) = (2,2,12,3,(0,1))`
with `D_K = 9`, `D_{K+q}-D_K = 2` and `cut_rho = 0` is exact, so the
stratum hypothesis is needed.

The one-line implication is correct: for `k >= 2q` the lag `K` lies in the
`E`-system range (`1 <= K <= G-q-1`), so an `E`-zero word has
`D_{K+q}-D_K = 0 = -cut_rho`, hence `cut_rho = 0`, `minperiod(p) | g_12`
(as `q | k`) and `b = 0` by D-ZERO. For `k = q` the band identity already
applies since `G > 5q > 3q-1`.

**Verdict.** K-EDGE stays a conjecture, correctly labelled; no proof is
claimed and none is supplied. The note's limitation sentence -- `D_{K+q}`
is one step outside the D-IND range `s <= G-k`, and no limit-form input
reaches `s > G-q-k` -- is exact.

## 3. Item 3: every exact computation

**Packet verifier rerun** (unchanged):

| mode | result | measured time | measured peak |
|---|---|---|---|
| default | `OK (59593 checks)` | 8.0 s | 12.7 MB |
| `--deep` | `OK (211709 checks)` | 44.4 s | 12.7 MB |
| `--mutate` | `OK` (`7/7` caught) | 7.6 s | 12.7 MB |

**Independent recomputation.** The audit verifier uses a different engine:
exact multilinear forms in the Boolean ring, the stratum parameterized by
`gcd(q,k)` free variables, so a check is a polynomial identity for all binary
stratum words at once; the definitional pair count is a separate direct
`O(m^2)` engine. Its pinned counts (default / deep):

| block | default | deep | what it checks |
|---|---|---|---|
| DEF | 408 | 408 | `C2-DEFECT` vs the definitional `n_11(S,s)-n_11(T,s)` |
| SLIP | 244 | 244 | stratum slip structure, and the repaired support of `b` |
| PIECES | 10 | 10 | `sum V = 0` everywhere, `sum U = 0` on the stratum |
| TOPWINDOW | 1839 | 2205 | TOP-WINDOW as a form identity |
| BANDGEN | 408 | 408 | BAND-GEN and its four proof steps as form identities |
| CLAIMS | 291 | 291 | BAND-GEN instances in a different family |
| EZERO | 1326 | 1326 | `E`-zero words, all with `cut_rho = 0` and `b = 0` |
| KEDGE | `(6792, (80,248,672,1696,4096))` | `(16392, (...,9600))` | K-EDGE points, per-`q` |
| KEDGEF | 210 | 285 | K-EDGE as a form identity |
| RANGE | 60 | 60 | band identity outside its range, with `K >= q` |
| IMPORT | 1544 | 1544 | E-ID-BAND, D-IND and D-ZERO spot checks |
| INST | 6 | 6 | sharp instance, off-stratum witness |

All pinned counts are exact and every check passed. The independent K-EDGE
table reproduces the packet's `2696`/`6792` exactly, and the independent
TOPWINDOW family covers the `T = 5D0` class the packet does not.

**The sharp band instance.** At `(q,rho,T,k) = (3,1,6,18)`, `G = 19`,
`K = 1`, `p = (0,0,1)`: the band sum over the `E`-system is `0`,
`cut_rho/2 = 1`, and `2k+q-1 = 38 > 19`. Exact. Two narrowings are needed
and are made in the note (R-O3BD-2, R-O3BD-3): the note wrote `37 > 19`, and
at `K = 1` the lower band end `K-q+1 = -1` is outside the `E`-system, so the
compared sum is the truncated band, not literally the band of Theorem
BAND-GEN. The instance still shows that the band-sum method does not apply
outside the range. My exact search over `q <= 3`, `D0 <= 2`, the same `T`
classes, `K >= q` and `G < 2k+q-1` found no well-defined band sum
different from `cut_rho/2` (`60` instances), so the range is not shown
necessary for the identity itself -- only for the proof.

## 4. Item 4: imports at audited scope

Every imported statement is used at its audited scope, in repaired form:

- `TWO-ARC-CLASS` (R-TWOARC-1..5), `C2-FORM`/`C2-DEFECT`/`E-SYSTEM`
  (R-O3RC2-1): the normal form of Sec. 1 and the defect formula.
- Lemma E-FIX: `b = Delta ++ e`.
- Theorem D-ZERO (R-O3SY-1): **the full `D`-system** `1 <= s <= m`, not the
  restricted `s <= G-1`; the note states it that way.
- Theorem LOCUS-ZERO: `locus(g_12) <= Z_L`.
- Theorem D-IND (R-O3DF-1): `D_s(m+q) = D_s(m)` for `1 <= s <= G-k`,
  applied only at `s <= K`.
- Theorem KG-band (R-O3KG-1): `d = q`, `q | k`, `G >= 2k+q-1`, stratum.

`ID-CUT` and `LIMIT-Z` are not used (they appear only in the "not used"
sentences). **No removed claim is reintroduced.** The note records and does
not retry: `LIMIT-FORCE(1)` (false, R-O3RZ-1), rotation arguments (refuted
at `q = 6`, R-O3SY), plain reversal and form permutations (R-O3S0), the
locus-only `d = q` junction split, `TAIL-CUT` (`d >= q+k` needed), `BRIDGE`
(`k <= d-q` needed), the cross-instance `G-DIFF-POS`, the fixed-instance span
(R-O3S-5), the `d`-step periodicity and the per-piece `d-IND` proof
(R-O3L-4), and the ideal route as a reduction (R-O3ZG). The general-`d`
E-ID is explicitly not claimed.

## 5. Item 5: failed approaches

The ledger's failed-approach paragraph is the chain's list in repaired form,
and none of it appears in the proofs of Secs. 2-4. I checked each entry
against the proofs: the band proof uses only the slip decomposition (as in
the audited E-ID-BAND), the audited D-IND and the audited KG-band identity.
The rejected `d`-step periodicity, the per-piece `d-IND`, the junction
split, plain reversal, the form permutations, the rotation argument, the
fixed-instance span and `LIMIT-FORCE(1)` are all absent. No new failed
approach is introduced.

## 6. Item 6: scope

The note stays inside the scope lock: exactly `eps = 1/20`, `c = 2`,
`5m < 6L`, `L = G`, binary alphabet in the finite sections, exact
arithmetic. It proves no estimator, no lower bound and no milestone
completion. `O3` stays **OPEN**, `E16` stays **OPEN**, no leaf is upgraded,
and milestone 2 is not complete. There is no Lean file, no `axiom`, no
`sorry` and no `admit`; `c = 3` is NOT STARTED.

One provenance remark: the note's status line says the branch is based on
`origin/optimal-noisy` (`f280baf1`); the current branch tip `9b547b14` also
contains the later `origin/optimal-noisy` tip `9a0912b0`. This is a stale
base reference, not a mathematical claim; I did not edit it.

## 7. Item 7: the verifier

**Structure.** Standard library only, exact integers, no randomness, no
floating point in any decision. Arguments are parsed by exact list
membership (`"--deep" in argv`, `"--mutate" in argv`), not by substring;
unknown arguments are ignored. Every count is compared with `==` against
`PINS` or `DEEP_PINS` (blocks A, B, B2, C, D, E, F, G and the total), `main`
returns nonzero on failure, `check` raises `CheckError` and no block catches
it, so every block failure is fatal. The checks are non-vacuous: all pins
are positive and the independent engine reproduces every claimed identity.
The argument handling is a minor gap: an unknown flag such as `--deeep`
is silently ignored rather than rejected.

**Further mutations.** I mutated temporary copies of the packet verifier
(never the committed file) and required detection; `18` mutations were
tried, `14` were caught, `4` survived:

| mutation | level | outcome |
|---|---|---|
| top window shifted by one | statement | caught |
| top window `cut_{rho+1}` | statement | caught |
| bottom window shifted by one | statement | caught |
| direct band sum shortened | statement | caught |
| `E`-zero range narrowed | statement | caught |
| band range one tighter (`G >= 2k+q`) | statement | caught |
| `k` range shortened (`G-1` dropped) | range | survived (equivalent: `K < q` there) |
| stratum filter weakened (`gcd(q,k)` to `q`) | statement | caught |
| rotation `k` to `k+1` in `build` | statement | caught |
| slip sign flipped in Block B | statement | survived (all Block B instances have `Delta = 0`: `rho = 0` or the constant stratum) |
| linear part doubled on the left | statement | caught |
| quadratic part one term short | statement | caught |
| K-EDGE `D_K` half dropped | check removal | survived (`D_K = 0` throughout the scanned range) |
| K-EDGE `E` half dropped | check removal | survived (same reason) |
| `E` pin changed | pin | caught |
| sharp `cut` pin changed | pin | caught |
| off-stratum pin changed | pin | caught |
| mutation counter disabled (run with `--mutate`) | mutation block | caught |

The survivors are explained and do not turn a checked statement into a
false one, but the slip-sign survivor shows that Block B's pinned instances
are degenerate for the sign: the packet verifier does not actually test
`e = -Delta(x-rho)` with a nonzero `Delta`. This is R-O3BD-5. The
independent verifier does test it (its SLIP block includes `(2,4,21,18)`,
`rho = 1`, `g = 2`).

**The audit verifier.** `OK` default (about `5` s), `OK --deep` (about
`6` s), `OK --mutate`; `13.7` MB peak, far below `1.5` GB and the
`20`-minute budget. It has its own mutations: `11` deliberately corrupted
checks, all of which must fail, and all do.

## 8. Item 8: the gap-map update

The O3 paragraph for this packet is accurate: it reproduces the packet's
figures (`59593` checks, `211709` deep, `7/7` mutations, tens of MB), it is
labelled `UNAUDITED`, and it upgrades no label: `O3` stays **OPEN** and
`E16` stays **OPEN**. It correctly describes K-EDGE as `COMPUTED exact` and
open, and the `q | k` case as still open. R-O3BD-2 and R-O3BD-3 are
propagated in the appended `AUDIT-STATUS` (the `37` figure and the truncated
band reading); the paragraph itself needs no correction. My `AUDIT-STATUS`
is appended to the O3 entry.

## 9. Repairs

- **R-O3BD-1** (Sec. 2, TOP-WINDOW proof, step (d)). The support of `b`
  was written `[0,d) u [K,G)`; `[K,G)` is the support of `e` in
  `x`-coordinates. As positions of the length-`m` word `b` the support is
  `[0,d) u [m-k,m)`. The computation is unchanged (`j >= m-k` forces
  `i >= m`), and the corrected sentence is in place. Refuting instance for
  the old sentence: `(q,d,G,k,p) = (2,4,21,18,(0,1))` has `b_4 = b_5 = 0`
  although `4, 5 in [K,G) = [3,21)`, and `b_21 != 0` although
  `21 not in [0,d) u [K,G)`.
- **R-O3BD-2** (Sec. 5.2). `37 > 19` corrected to `38 > 19`
  (`2k+q-1 = 2*18+3-1 = 38`).
- **R-O3BD-3** (Sec. 5.2). At `K = 1` the band `[K-q+1,G-q-1]` starts below
  `1`, outside the `E`-system; the compared sum is the truncated band. The
  text is narrowed accordingly, and an exact audit search
  (`q <= 3`, `D0 <= 2`, `60` instances with `K >= q`) found no well-defined
  failure outside the range, so the range is not shown necessary for the
  identity itself.
- **R-O3BD-4** (Status line). "two new proved lemmas, one new proved
  corollary" corrected to "one new proved lemma, one new proved theorem,
  one new proved corollary" (TOP-WINDOW, BAND-GEN, CLAIM-S-BAND).
- **R-O3BD-5** (Verifier caveat). Block B's four instances all have
  `Delta = 0` (`rho = 0` or the constant stratum), so the slip sign is not
  tested there; a mutation flipping it survives. The audit verifier tests
  it at a nondegenerate instance.

None of the repairs weakens a theorem or a finite count.

## Epistemic summary

**Proved (analytical, in the audited packet).** Lemma TOP-WINDOW, Theorem
BAND-GEN, Corollary CLAIM-S-BAND. The audit re-derives each and finds no
gap beyond R-O3BD-1.

**Imported, audited at stated scope.** `TWO-ARC-CLASS`, `C2-FORM`,
`C2-DEFECT`, the `E`-system, Lemma E-FIX, Theorem D-ZERO (full `D`-system),
Theorem LOCUS-ZERO, Theorem D-IND, Theorem KG-band.

**Computed exact (complete only for stated ranges).** The TOP-WINDOW scan,
the BAND-GEN scan, the `E`-zero scan, the K-EDGE scan (`q <= 6`, deep `7` in
this audit), the sharp band instance, the off-stratum K-EDGE witness. K-EDGE
stays a **CONJECTURE**.

**Open.** The remaining `K` band at `d = q` (`G < 2k+q-1`), Claim S in
general (`d > q` outside the band range, `g_1 < q`), the `q | k` case of
`Z-G-LOCUS` at `L = G`, `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for
`h >= 2d`, and `c = 3`.

## Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'`
on the near-full band `R1`, gap-map entry E16), `c = 2` at `L = G`: the
general-`d` band identity, then the remaining `K` band at `d = q`
(`G < 2k+q-1`) by non-vanishing at `K` if reached.

**Result.** PASS with repairs R-O3BD-1 to R-O3BD-5. The general-`d` band
identity (TOP-WINDOW, BAND-GEN, CLAIM-S-BAND) is correct; the `K`-edge
remainder is correctly left open as a conjecture with reproduced exact
evidence; one proof sentence, one number, one truncated-sum reading, one
status line and one verifier caveat are repaired. `O3` stays **OPEN**,
`E16` stays **OPEN**, no leaf is upgraded, milestone 2 is not complete.

**Epistemic class.** Analytical audit with an independent exact computation
and five text repairs. No new theorem.

**Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the `c = 2`
normal form with `5m < 6L`; `L = G`; the audited imports at their audited
scope; exact arithmetic.

**Evidence.** This file's re-derivations; the packet verifier rerun in all
three modes; the independent verifier
[verify_506_x10_o3_band_audit.py](verify_506_x10_o3_band_audit.py)
(`OK` default, `--deep`, `--mutate`; `13.7` MB peak); the `18` further
mutations of the packet verifier.

**Failed approaches.** None new. The packet's recorded obstructions stay in
force and none is retried.

**Recommended next packet.** (i) Prove or refute Conjecture K-EDGE at
`d = q` (`D_K = 0`, `D_{K+q} = -cut_rho` on the stratum); the audit
confirms it as a form identity at `q <= 7`, so a proof would finish the
`q | k` case at `d = q`. (ii) If K-EDGE is proved, extend it to `d > q`
using D-IND for the `K` window. (iii) The `g_1 < q` part of Claim S and the
`q | k` case of `Z-G-LOCUS` in general. (iv) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3bandaudit-20261222`, based on
`origin/research/506-s50-o3band-20261222` (`9b547b14`) with
`origin/optimal-noisy` (`9a0912b0`) merged in; this review, the audit
verifier, the note repairs and the gap-map `AUDIT-STATUS` are committed
there (signed commit, `Co-authored-by` per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3BD-1 to R-O3BD-5 (`O3` stays OPEN, `E16` stays OPEN, no leaf upgraded, milestone 2 not complete)**

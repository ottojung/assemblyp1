# R2 low-distance band: the repaired `B_gamma2` branch and a push below `8/25` (#506)

Status: **research note, partial result**, session 49, 2026-12-11,
branch `research/506-s49-r2next-20261211`, base `origin/optimal-noisy`
at `b186095`. No Lean formalization, no manuscript change, no milestone
completion. Milestone 2 and full `X8'` remain open. Independent audit
(`r2-low-distance-next-audit-506.md`, `02af1ee`): repaired `B_gamma2`,
tiered `B_gamma3`, `(LOW-ML')` (conditional on `(LOW-D)`), the
algorithmic cost and the remaining-`R2` statement PASS, four with
display-level repairs (two budget constants need
`log2 Kguard = L/25 + log2 L + log2 3`; the tier-endpoint remark is
false as worded; a Holder direction is displayed backwards; the
verifier checks `f10` at the wrong exponent). No theorem was found
false. The four display repairs are applied in this revision
(Secs. 2.1, 3.2, 5.3 and the verifier). `(LOW-D)`, `(LOW-D-FL)`,
`(LOW-D-C1)` and `(LOW-ML'-ALG)` remain open; the final note
`r2-low-distance-final-506.md` proves `(LOW-D-FL)` for all block
alternatives of Lemma 5.5 (`m = 1` included) and records the precise
remaining cases.

This note answers, in order, the packet on the `R2` truths at
`L >= 400` with `dmin < (8/25)L - 1` not covered by the audited branch
`B_gamma2` of [r2-low-distance-506.md](r2-low-distance-506.md):

* **(1) Repaired `B_gamma2` (Sec. 2).** The `B_gamma2` statement and
  proof of the low-distance note are rewritten with every repair of
  [r2-low-distance-audit-506.md](r2-low-distance-audit-506.md) applied
  and no new claim: the first-pass pruning step uses the sharpened
  capture tail `q1 <= 2^{-(343/2000)L + 273/40}` at `gamma = 8/25`
  *and* states the nearest-seed (least-minimizer) assignment, with a
  per-window geometric pre-seed bound in place of the erroneous
  `p_ma` line; the `R_j <= 2jh` concentration is charged as an
  explicit seventh `1/1000` budget (in the form `j >= L`, Sec. 2.1);
  `(gamma - 2theta)L - 1 = 219/5 = 43.8` at `L = 400` (not `>= 44`);
  the `192 B^4/L` line is corrected to `384 B^4/L` at the block level;
  the `3 tau` margin and the `m'L >= 6000 Bcap^3` form are displayed;
  the two mis-transcribed verifier endpoints are replaced by the
  correct integer forms. Constants, home class and conclusion are
  exactly those of the audited note (Theorem 2.3 below = its
  Theorem 4.2 after repairs).
* **(2) New tiers below `8/25` (Sec. 3).** One `O(nL)` branch
  `B_gamma3` (the repaired `B_gamma2` below `L = 1000`, retuned above)
  is promise-certified under Definition P on the union home class
  `{400<=L<1000, dmin>=8L/25-1} ∪ {1000<=L<4000, dmin>=29L/100-1} ∪
  {L>=4000, dmin>=13L/50-1}`, with `C0 = 10^13`,
  `c_q = 1.4·10^13`, piecewise `N_q`. The retuning is: leader
  threshold `ceil(23L/100)` (was `ceil(L/4)`), capture Chernoff at
  `r = 1/9`, gap parameters `theta = 101/1000` with the `s = 5/4`
  mgf (was `theta = 13/125`, `s = 1`), gap `>= delta-bar/200`,
  `Bcap` constant `10^8`, `m'` guard `400000 Bcap^3`. This newly
  covers `{1000<=L<4000, 29/100 <= gamma < 8/25}` and
  `{L>=4000, 13/50 <= gamma < 8/25}` (with the `-1` boundary
  conventions of Sec. 3.5).
* **(3) What remains, and `(LOW-ML)` restated (Secs. 4-6).** The
  remaining `L >= 400` set is exactly
  `{400<=L<1000, dmin<8L/25-1} ⊔ {1000<=L<4000, dmin<29L/100-1} ⊔
  {L>=4000, dmin<13L/50-1}`; it contains `F_L` (`dmin = 2`) and the
  low-separation `(C1)` family (`dmin <= L/5`). `(LOW-ML)` is
  restated in the `B`-free form `(LOW-ML')` of Sec. 5.1 (data-derived
  cap `Bcap(n,L,u)`, uniqueness tie convention, `L >= 400` only). Its
  statistical part is **proved conditional** on the explicit affinity
  bound `(LOW-D)` (Theorem 5.2, union bound), and **unconditionally
  in part** for `F_L`: alternatives whose letter, lag-1, lag-2 or
  trinucleotide frequencies differ from `F_L`'s satisfy a Chernoff
  bound `>= 1/(1000 L^2 h^2)` (Lemma 5.4), and the remaining
  alternatives are classified exactly (Lemma 5.5: `m` blocks
  `CGTA^{a_i}CA^{b_i}`), reducing `(LOW-ML'-STAT)` for `F_L` to the
  stated missing bound `(LOW-D-FL)`. Its algorithmic part is **not
  proved and not refuted**: no `O(nL)` exact-ML algorithm or
  `O(nL)` optimality certificate is known; the fastest proved exact
  ML computation is enumeration at `O(4^{Bcap} n Bcap L)` (Sec. 5.5).
  For the remaining sub-bands the fastest superlinear
  promise-certified method available is that enumeration with the
  trivial verifier, conditional on `(LOW-D)`; unconditionally, the
  `F_L` bounded-defect decoder (complete only, no certificate) and
  the pointwise dense estimator (exponential sample scale) are the
  proved decoders (Sec. 6). No general lower bound is claimed.

Sources read: the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
[r2-low-distance-506.md](r2-low-distance-506.md) with
[r2-low-distance-audit-506.md](r2-low-distance-audit-506.md) (`B_gamma2`,
all repairs of its Secs. 2-3, 5-6 applied below);
[r2-gamma-band-506.md](r2-gamma-band-506.md) with
[r2-gamma-band-audit-506.md](r2-gamma-band-audit-506.md) (`B_gamma`,
`Clust_gamma`, `Bcap = 4000`, the three budget-line repairs: first-pass
`M` uses `q1`, majority needs `M2 = 0`, `R_j` charged);
[r2-residual-band-506.md](r2-residual-band-506.md) with
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md) (`F_L`,
the `theta`-gap lemma, TV exponent `-(19/75)L+2`, `|S| >= 130`,
`61/240`);
[r2-length-composite-506.md](r2-length-composite-506.md) with
[r2-length-composite-audit-506.md](r2-length-composite-audit-506.md)
(`B*`, guards, `VERIFY_u`, Sec. 6 repairs);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P/V,
`X8'`, `X5(2)` `c_B = 1/52500`, `X5(3)`, `X2'(c)`);
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md) (`Clust`,
`t0 = 3`, `nb = u+1`, two-binomial capture law A.2.1, mgf Lemma 5.2);
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with
[middle-band4-audit-506.md](middle-band4-audit-506.md) (`LenCert`,
`(C1)`, Lemma 6.1);
[r2-composite-check-506.md](r2-composite-check-506.md) with
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md)
(two-point oracle bound at `6N*`);
[short-read-branch-506.md](short-read-branch-506.md) with
[short-read-branch-audit-506.md](short-read-branch-audit-506.md)
(finite-`L` branch, `L < 400`, audited with repairs).
Where a note and its audit disagree, the audit's corrected statement
is used.

Companion finite verifier:
[`verify_506_r2_low_distance_next.py`](verify_506_r2_low_distance_next.py)
(standard library only; exact integer/`Fraction` arithmetic for every
proof claim; the final Monte Carlo block is labelled corroboration
only and proves nothing).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Repaired `B_gamma2` on `H_low`, same constants, all audit repairs applied | **PROVED here** (Theorem 2.3), conditional on audited imports |
| 2 | `Clust` at `gamma = 29/100`, `L >= 1000`, threshold `23L/100` (DEC) | **PROVED here** (Theorem 3.1) |
| 3 | `Clust` at `gamma = 13/50`, `L >= 4000`, threshold `23L/100` (DEC) | **PROVED here** (Theorem 3.1) |
| 4 | Gap at `gamma = 29/100`/`13/50`, `theta = 101/1000`, `s = 5/4`, gap `>= delta-bar/200` | **PROVED here** (Theorem 3.2) |
| 5 | Unified branch `B_gamma3` promise-certified on the tier union | **PROVED here** (Theorem 3.3), conditional on audited imports |
| 6 | `(LOW-ML')` restated `B`-free with tie convention; `(LOW-ML'-STAT)` from `(LOW-D)` | **PROVED conditional** (Theorem 5.2); `(LOW-D)` **OPEN** |
| 7 | `(LOW-ML'-STAT)` for `F_L`: unconditional partial bound + classification | **PROVED in part** (Lemmas 5.4-5.5); remaining bound `(LOW-D-FL)` **OPEN** |
| 8 | `(LOW-ML'-ALG)`: `O(nL)` exact ML or certificate | **OPEN** (neither proved nor refuted); enumeration cost proved (Sec. 5.5) |
| 9 | `(C1)`-word at certified length | **OPEN**; conditional ML statement proved (Sec. 5.4) |
| 10 | Remaining `R2` set at `L >= 400`; fastest superlinear methods | **PROVED set algebra** (Sec. 6); no unconditional competitive superlinear certificate proved |

## 1. Setting and imports

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
`eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`; `C_506 = C_506(L)` primitive circular words,
`h = |S| >= L >= 2`, singleton own-length `L`-spectrum fibre;
`q_S` the read law; `n` iid uniform-start oriented reads; the
estimator gets neither `h` nor `B`; integer exponent `u >= 3` in
Definition P. Notation:

```
R2(L)          = {S in C_506 : ceil(6L/5) <= |S| < K},  K = ceil(L sqrt(V^L)), V = 3307/3136
dmin(S)        = min_{x != y} Hamming(W_x, W_y)
W_band^(gamma)= {S in R2 : L >= 400, dmin(S) >= gamma L - 1}
Kguard(L)      = L * 2^{ceil(L/25)} + L     (<= 3L * 2^{L/25} for L >= 25)
H_low          = W_band^(8/25)
```

Definition P/V are those of
[composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2
(audited): a branch is promise-certified with constants `C0, c_q` if
(P-complete) holds on its home class `H_q` at `N_q <= c_q N*` and
(P-sound) holds for every truth `|S| <= B` at `n >= C0 N*`, in
worst-case `O(nL)` work, returning `ABSTAIN` or a `VERIFY_u`-accepted
pair. `X5(2)`: `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`,
`c_B = 1/52500`. `X5(3)`: `N*(L,L,2^-u) >= 10^{-8} L(u + ln L)`.

Log bounds used below (verifier block A, exact): `e` bracketed by
series with geometric tail (`2.718 <= e <= 2.719`, containing
`[27/10, 28/10]`), `ln 2` bracketed by the `atanh(1/3)` series
(`2/3 <= ln 2 <= 7/10`), `e^{5/4} in [349/100, 351/100]` by the series
with tail ratio `<= 1/20`, and for `L >= 400`

```
log2 h <= L/25 + log2 L + 2 =: H(L)   (h < Kguard <= 3L 2^{L/25}),
log2 m <= H(L) + log2(60L) <= H(L) + 6 + log2 L,
ln L <= L/50   (endpoint ln 400 <= 8 via (27/10)^4 >= 20; L/ln L increasing for L > e).
```

Budget monotonicity: every `Clust` budget below has the form
`F(L) = cL - a·log2 L - const >= thr` with `c > 3a/(2L0)`. Since
`log2(1+1/L) <= 3/(2L)` (`ln(1+x) <= x`, `ln 2 >= 2/3`), `F` is
increasing for `L >= L0`; the verifier checks the endpoint at `L0`
(with `log2 L0 <= ceil(log2 L0)`, an integer) and the increment
condition, in exact `Fraction` arithmetic (block C).

Imports at audited scopes (not reproved): the `B*` guard/certificate
architecture with its Sec. 6 repairs (parameters computed once;
length guards `J <= Bcap`, `J <= Kguard`; bounded-time simulation
coins; `VERIFY_u` field checks, plurality-as-max-count, saturated
arithmetic); the `Clust` ceiling/budget facts (`n >= G B^4 t/L` gives
`U >= B`; capped/uncapped route to `E J_x >= 60L` at `t0 = 3`);
`F_L` as a `C_506 ∩ R2` truth with `dmin <= 2` and `sum delta = 1`
([r2-residual-band-506.md](r2-residual-band-506.md) Theorem 4.1,
Proposition 4.2, audited; rechecked in verifier block F);
`LenCert` for `(C1)` at `L >= 2^40`
([middle-band4-c1-length-506.md](middle-band4-c1-length-506.md)
Theorem 2.1, audited); the oracle two-point bound at `6N*`
([r2-composite-check-506.md](r2-composite-check-506.md) Cor. 2.7,
audited); the finite-`L` branch for `L < 400`
([short-read-branch-506.md](short-read-branch-506.md), audited with
repairs: `(P-sound)` at `C0 = 2^4096` for `L < 400`, `(P-complete)`
on `{|S| < K4(L)}` by the audit's repaired proof,
`c_q <= 2^4140`). The last is used only to state the `L < 400`
boundary in Sec. 6; the branches of Secs. 2-3 abstain for `L < 400`.

Per-position laws (Fact 3.3, audited A.2.1): two reads of the same
window mismatch with probability `p_s = 29/300` per position; two
reads of windows at clean distance `d` mismatch with probability
`p_d = 871/900` on the `d` differing positions and `p_s` elsewhere.
Hence the capture distance is `Bin(d,p_d) + Bin(L-d,p_s)` (the
correct two-binomial law, not a single binomial).

## 2. Task 1: the repaired `B_gamma2` branch

This section is the low-distance note's Secs. 3-4 with the audit
repairs applied. No constant, home class or conclusion is changed.

### 2.1 Repaired `Clust` at `gamma = 8/25` (DEC)

Algorithm: `Clust_gamma` of [r2-gamma-band-506.md](r2-gamma-band-506.md)
Sec. 2.1 at base confidence `t0 = 3`, leader threshold
`k_L = ceil(L/4)`, ceiling `Kguard`, seed cap `U`, pruning counter
`< 3L` (the creating read counts), and — stated explicitly, as the
audit requires — **nearest-seed (least-minimizer) assignment in both
passes**: a read whose minimum distance to existing seeds is
`<= k_L` is assigned to a least minimizer (ties: least index); a
read with minimum `> k_L` (or no seeds) creates a seed unless the cap
`U` is reached. Second pass: reassign all `m` reads to the least
minimizer among survivors; per-position plurality majority, ties
keep the seed letter. On `n_b >= 6144 B^4/L` one has `U >= B >= h`
and `E J_x = m/h >= 60L` (audited ceiling route).

**Sharpened capture tail (audit repair 1a).** With `r = 1/13`,
`Ms = 296/325 <= 2^{-1/8}`, `Md = 104/975 <= 2^{-16/5}`,
`13^4 <= 2^{15}` (exact integer checks, verifier block C — the
audited `B_gamma` bounds), Markov on `r^S` at clean distance
`d >= (8/25)L - 1` (worst case minimal `d`, since `Md < Ms < 1`)
gives, for every `L >= 400`,

```
log2 q1 <= -(343/2000)L + 273/40,      q2 <= 2^{-7L/50},
```

the second by `r = 3` exactly as in the audited gamma note
(`179^200 · 2^28 <= 3^50 · 150^200`, verifier block C). In
particular `log2(h q1) <= -(263/2000)L + log2 L + 353/40 <= -1` and
`log2(60L h q1) <= -(263/2000)L + 2 log2 L + 593/40 <= -1` for
`L >= 400` (endpoint `L = 400` plus monotonicity, block C), and the
exact tail at `L = 400` is far smaller still (audit Sec. 2.3:
`2^{-71}`-scale). The lossy `q1 <= 2^{-L/8}` of the low-distance
note is not used anywhere below.

**Seed lemma with the `R_j` budget charged (audit repair 1b).**
For window `x` let `R_j` be the total number of reads processed up
to and including the `j`-th read of `x`. The seventh budget is the
event `R_j <= 2jh` for `L <= j <= 30L`: `R_j > 2jh` iff
`Bin(2jh, 1/h) <= j-1 < j = mu/2` (`mu = 2j`), of probability
`<= exp(-j/4)` by the Chernoff lower tail; summing over `j >= L`
and over `x` (at most `h` windows) gives
`<= h·5·exp(-L/4) <= 5·2^{-100+H(L)} <= 2^{-10}` for `L >= 400`
(`5/(1-e^{-1/4}) <= 5` since `e^{1/4} >= 5/4`, i.e.
`e >= (5/4)^4`, block C; `e^{-L/4} <= 2^{-L/4}` since `e >= 2`).
Conditioned on `J_x >= 30L` and this `R_j` event, the reads
`j = L, ..., 30L` of `x` are each captured with conditional
probability at most `min(1, 2jh q1) <= 2jh q1 <= 60L h q1 <= 1/2`
(existing seeds are reads, hence at most `R_j <= 2jh` of them), so
sequentially (stopping at the first `j` with `R_j > 2jh`, charged
above; the first `L-1` reads are bounded by `1`)

```
P(no seed for x | J_x >= 30L, R-good) <= prod_{j=L}^{30L} (2jh q1)
                                        <= (60L h q1)^{29L} <= 2^{-29L},
```

and the union over `x` is `<= 2^{H(L)-29L} <= 2^{-10}`.
`P(J_x < 30L) <= exp(-mu/8) <= exp(-7.5L)` (`mu >= 60L`), union
`<= 2^{-10}` (block C, budget "A J union"). Expected duplicate
seeds `<= m q2` (a read duplicates only if its window is seeded and
it is `> k_L` from that seed: probability `q2`), and
`log2(m q2) <= -(1/10)L + 2 log2 L + 8 <= -10` for `L >= 400`
(block C); Markov bounds the no-duplicate event `D` at `1/1000`.
The cap interaction is ordered as in audit A.2.7 of the gamma
audit: on `D` (and `U >= h`) the capped and uncapped passes agree
until all `h` seeds exist.

**Pruning survivors (audit repair 1c: nearest-seed + `q1`, not
`p_ma`).** Let a read of `x` be *lost* for `x`'s counter if it is
not assigned to `x`'s seed in the first pass. On `D` the existing
seeds are always first-seeds of distinct windows (`<= h` of them).
Split losses into pre-seed losses (reads of `x` before `x`'s seed
is created, the creating read excluded) and misassignments (reads
of `x` after creation assigned to a least minimizer other than
`x`'s seed). Pre-seed: the `j`-th read of `x` is a pre-seed loss
only if the first `j` reads of `x` are all captured, each with
conditional probability at most `(number of existing seeds)·q1
<= h q1 <= 1/2` on the no-duplicates-so-far path (seeds then are
reads of windows `y != x`, each capture probability `<= q1`); hence
`E[pre_x · 1_D] <= Σ_j (h q1)^j <= 2 h q1`. Misassignment: a
post-seed read assigned elsewhere has a seed `y` with
`dist(R,seed_y) <= dist(R,seed_x)`, probability at most
`h·p_ma` by the union over `y`, where `p_ma` is the second-pass
bound below; summing over reads, `Σ_x E[mis_x] <= m h p_ma`.
Therefore, with `J_x >= 30L`,

```
P(some x has losses_x > 27L) <= P(D^c)
    + [2 h^2 q1 + m h p_ma] / (27L)  <=  1/1000 + 1/2000 + 1/2000,
```

since, with the sharper `log2 Kguard = L/25 + log2 L + log2 3`
(valid for `L >= 25`: `Kguard <= 3L 2^{L/25}`),
`log2(2h^2q1/(27L)) <= -(183/2000)L + log2 L + (273/40 + 1 - log2 3) <= -11`
and `log2(mh·p_ma/(27L)) <= -(29/125)L + 2 log2 L + (6 + 8/5 - log2 3) <= -11`
for `L >= 400` (block C; the endpoint checks are the exact integer
inequalities `(2·400/3)^{40}·2^{273} <= 2^{1024}` and
`400^{10} <= 3^5·2^{371}`). On the complementary event every counter
is `>= J_x - 27L >= 3L`, so no true seed is pruned. (This is
the sharpened-`q1` repair the audit asked for, in nearest-seed
form: the per-window bound uses `q1`, not `p_ma`, and it is also
what tiers B/C need, where the crude total-`M` route through
`mh·q1` is not available at the tier thresholds.)

**Misassignment and majority.** With `s = -3/2` the exact
three-point law of `D = dist(R,seed_y) - dist(R,seed_x)`
(re-enumerated in block C from `q_a(a) = 19/20`, `q_a(b) = 1/60`)
gives `Ue <= 2^{1/5}` (agreeing positions) and `Ud <= 2^{-7/5}`
(differing), hence at `d >= (8/25)L - 1`

```
p_ma <= 2^{-(39/125)L + 8/5},   log2(m h p_ma) <= -(29/125)L + 3 log2 L + 58/5 <= -10.
```

Let `M2` be the total number of second-pass misassignments. On
`M2 = 0` (probability `>= 1 - 1/1000` by Markov, since
`E M2 <= m h p_ma`) every cluster is exactly its `J_x >= 30L` own
reads — this is the event the majority step uses (gamma audit
repair 2). Per position the plurality is wrong with probability
`<= exp(-(81/200)·30L)`; the union over `hL` positions is
`<= 2^{-10}` (block C). The seven budgets (J-union, `R_j`,
no-seed, duplicates, pruning terms, `M2`, majority) are each
`<= 1/1000` (the `R_j` budget is `2^{-10} < 1/1000`), totalling
`7/1000 < 1/48` (block E). This proves:

**Theorem 2.1 (DEC at `8/25`, repaired).** `Clust` above recovers
the exact window multiset of every `S in W_band^(8/25)` from
`n >= 192 B^4/L` reads per block at `t0 = 3` with failure
`<= 7/1000 < 1/48`, and the `nb = u+1` strict-majority aggregation
(at `N_q`-scale `ceil(6144 B^4(u+1)/L)` in the standalone decoder;
the branch of Sec. 2.3 uses its own larger scale) gives error
`<= 2^-u` in `O(nL)` work. Distinct windows follow from
`dmin >= (8/25)L - 1 >= 1` and the Lemma 1.4 argument.

### 2.2 Gap lemma at `gamma = 8/25` (repaired displays)

Fix `L >= 400`, candidate `g` simple spectrum, `J <= Kguard`,
`dmin(g) >= (8/25)L - 1`, rival `S` not a rotation of `g`,
`delta_z, delta-bar` as in `B*` Sec. 5.

**Theorem 2.2 (gap at `8/25`; repaired).**
`E_S[d_g] - E_g[d_g] >= delta-bar/27 >= L/(27|S|)`.

*Proof.* The `B*` Sec. 5 proof with `gamma = 8/25`,
`theta = 13/125`, `M = (6/5)gamma - (53/20)theta - 1/25 = 171/2500`
(block B). Repairs relative to the low-distance note, per its
audit Sec. 3.4:

1. *Uniqueness/increment.* `(gamma - 2theta)L - 1 = 219/5 = 43.8`
   at `L = 400` (**not** `>= 44`), in particular `> 0`; the
   increment needs `2theta L + 1 < gamma L - 1`, i.e.
   `84.2 < 127` at `L = 400`, monotone.
2. *`delta`-sequence.* As in the source; `theta^2 L + theta >= 2`
   at `L = 400` (`4.43`), monotone.
3. *Range.* `e(v_x) >= L/20 - JL·2^{-(6/5)(gamma L-1)}` (Markov-mgf
   at `s = 1`: `f11 <= 2^{-6/5}`, block B) and with
   `J <= 4L·2^{L/25+1}` (source bound)
   `JL·2^{-(6/5)(gamma L-1)} <= 4L^2·2^{-[(6/5)gamma-1/25]L+11/5}`;
   the coefficient is `43/125` (the note's displayed `38/125` was
   the conservative TV coefficient, used in item 5). The endpoint
   `<= 1/100` at `L = 400` is the exact integer inequality
   `(4·400^2)^5·2^{11}·100^5 <= 2^{688}` (block B), with monotone
   ratio `((L+1)/L)^2·2^{-43/125} <= 1`.
4. *Per-window mean.* For `delta < theta L`,
   `e(w) >= L/20 + (14/15)delta - eps_L` with
   `eps_L <= 4L^2·2^{-ML+11/5} <= 1/50`; the endpoint at `L = 400`
   in exact form is `(4·400^2·50)^{25}·2^{55} <= 2^{684}`
   (**replacing** the audited verifier's mis-transcribed fifth-root
   check, audit Sec. 7; block B checks the correct form).
   The `s = 1` factors are `f11 <= 2^{-6/5}`, `f10 <= 2^{29/20}`,
   `f01 <= 2^{1/25}` (block B, from `e in [27/10,28/10]`).
5. *TV term.* `TV·range <= delta-bar·(16L^2/theta)·
   2^{-[(6/5)gamma-2/25]L+16/5} <= delta-bar/1000`
   (coefficient `38/125`; endpoint `(1600·400^2)^5·1000^5·2^{16}
   <= 11^5·2^{608}`, block B). This is the audit-corrected TV
   derivation (exponent from `J^2 <= 16L^2 2^{2L/25+2}` and the
   range term), not the residual note's erroneous display.
6. *Assembly.* Bad indices contribute `>= delta_z/26`
   (`1 - 1/(10theta) = 1/26`); good differing indices contribute
   `>= (14/15)delta_z - eps_L` with the count factorisation
   costing at most `eps_L·delta-bar_good`; since
   `14/15 - 1/50 >= 1/26`, subtracting the TV term gives
   `(1/26 - 1/1000)delta-bar = (487/13000)delta-bar >= delta-bar/27`.
   Lemma 5.1(gamma)(iii) gives `delta-bar >= L/h`. `[]`

### 2.3 The repaired branch

`B_gamma2` is the branch of [r2-low-distance-506.md](r2-low-distance-506.md)
Sec. 4.2 with Sec. 2.1's decoder and Sec. 2.2's gap substituted and
the following displays corrected (audit Secs. 2.3, 3.3):
guards in order (`ABSTAIN` on failure; `L < 400`, `n < L` or
`u > n` abstain); `Bcap = max{L, max{b : 30000 b^4 u <= nL}}`;
`m' = min(floor(n_b/U), n_b - N_A)` fresh B reads with guard
**`m'·L >= 6000·Bcap^3`** (not `6000·Bcap^3` for `m'`); A reads run
the repaired `Clust`; simulated reference reads with the audited
bounded-time biased coins; integer purity test
`S_B - S_sim <= 0` or `(S_B - S_sim)^2 <= 100·L·m'`
(`tau = sqrt(25L/m')`); strict majority over `nb = u+1` blocks;
final check `Sep_{8/25}(g)`: `25·Hamming >= 8L - 25` for all
distinct window pairs; `VERIFY_u` as in `B*` Sec. 3.4 (repaired)
with `Sep_{8/25}` in place of `WinSep`. All other guards
(`ceil(6L/5) <= J <= min(Bcap,Kguard)`, spectrum simplicity) are as
in `B*`/`B_gamma`.

**Theorem 2.3 (`B_gamma2`, repaired; proved here).** `B_gamma2`
with the repaired `VERIFY_u` is promise-certified under
Definition P with home class `H_low = W_band^(8/25)`, constants
`C0 = 10^10`, `c_q = 4200000000`,
`N_q(B,L,u) = ceil(30000 B^4 (u+1)/L)`, worst-case `O(nL)`.

*Proof.* (Scale.) On `H_low`, `B > L`, so by `X5(2)`
`N_q <= 2·30000·(4/3) B^4 u/L <= 80000·52500·N* = 4200000000·N*`
(`(u+1) <= 4u/3` for `u >= 3`; block E). Under `n >= N_q`,
`30000 B^4 u <= nL`, so `B <= Bcap`; also `h < K <= Kguard`.

(P-complete.) Per block (`nb = u+1`, `n_b = floor(n/nb)`,
`N_A = floor(n_b/2)`): at `n >= N_q`,
`n_b >= 30000 B^4/L - 1`, hence **`N_A >= 192 B^4/L`** — the
correction of the note's `192` line is at the block level:
`U >= B` needs `N_A >= 192 B^4/L`, i.e. `n_b >= 384 B^4/L` up to
lower-order terms, and `30000/2 = 15000 >= 384` ample (audit
Sec. 2.3; block E). Theorem 2.1 gives exact majorities with
failure `<= 7/1000`; deterministic guards pass; the `m'` guard
passes by the audited chain
`Bcap^4 <= (202/2250000) N_A L`, `m' >= 6X'`,
`6000·Bcap^3/L <= 6000·(202/2250000)^{3/4} X' <= 6X'`
(integer form `6000^4·202^3 <= 6^4·2250000^3`, block E);
purity fails with probability `<= 3/256` by Bernstein as in
`B_gamma` Lemma 3.1 (range term `<= 1/100` by Theorem 2.2 item 3;
`tau <= 1/40` since `m' >= 6000L^2`). Total per block
`7/1000 + 3/256 < 1/24`; majority over `u+1` blocks with
`D(1/2||1/24) = (1/2)ln(144/23) >= ln 2` (`144 >= 92`) gives
`<= 2^{-(u+1)}`.

(P-sound.) At `n >= C0 N*`, `B <= Bcap` since
`C0·c_B/30000 = 400/63 >= 1` (block E; `B = L` trivial). For
`L >= 400` (else abstain), a returned `Sep_{8/25}` simple `g` not
a rotation of the truth `S` satisfies, by the guard,
**`m'·L >= 6000·Bcap^3 >= 6000·|S|^3`**, i.e.
`m' >= 6000|S|^3/L`. Theorem 2.2 gives gap `>= delta-bar/27`.
The margin the audit asked to display: `3tau <= delta-bar/54`
holds because `tau^2 = 25L/m' <= 25L^2/(6000|S|^3)` and
`(delta-bar/54)^2 >= L^2/(54^2|S|^2)`, so it suffices
`9·25/(6000|S|) <= 1/2916`, i.e. `|S| >= 109.35`; the benchmark
gives `|S| >= L >= 400` (block B: `225·2916 <= 6000·110`). On the
simulation event (`<= 1/256`, Bernstein as in `B_gamma`), a purity
pass needs a `Dbar` deviation `>= delta-bar/54`; Hoeffding gives
`exp(-2m'(delta-bar/54)^2/L^2) <= exp(-m'/(1458|S|^2))
<= exp(-6000/1458) <= 1/60` (last step `e^{6000/1458} >=
(245/243)^{500} >= 60`, block B). Per block `<= 1/60 + 1/256 <
1/20`; majority with `D(1/2||1/20) = (1/2)ln(100/19) >= ln 2`
(`100 >= 76`) gives `<= 2^{-u}`. The gap lemma is candidate-only,
so this covers every truth `|S| <= B` (gamma audit Sec. 4.2).

(Work.) `O(mUL) = O(nL)` for `Clust`; distances `O(m'JL) <= O(n_b L)`
(`J <= U`, `m' <= n_b/U`); final `Sep_{8/25}` check
`O(J^2 L) <= O(nL)` since `J <= Bcap` and
`Bcap^4 <= nL/(30000u) <= n^2` (guards `n >= L`, `u >= 3`), so
`Bcap^2 <= n`. `VERIFY_u` is `O(nL)` by the checked field
inequalities (`m'·J <= n_b` etc.), as audited for `B*`. `[]`

## 3. Task 2a: tiers below `8/25` — the branch `B_gamma3`

### 3.1 Parameters

`B_gamma3` is `B_gamma2` (Sec. 2.3, repaired) with `L`-tiered
parameters. The algorithm reads `L` and selects:

| Tier | `L` range | leader `k_L` | `Bcap` const | `m'` guard (`m'L >=`) | Sep check | gap `(gamma0, theta, s)` |
|---|---|---|---|---|---|---|
| A | `400 <= L < 1000` | `ceil(L/4)` | `30000` | `6000·Bcap^3` | `25d >= 8L-25` | `(8/25, 13/125, 1)`, gap `1/27` |
| B | `1000 <= L < 4000` | `ceil(23L/100)` | `10^8` | `400000·Bcap^3` | `100d >= 29L-100` | `(29/100, 101/1000, 5/4)`, gap `1/200` |
| C | `L >= 4000` | `ceil(23L/100)` | `10^8` | `400000·Bcap^3` | `50d >= 13L-50` | `(13/50, 101/1000, 5/4)`, gap `1/200` |

All other guards, the block architecture, simulation coins,
integer purity test and `VERIFY_u` are those of Sec. 2.3 with the
tier constants substituted and `Sep` per tier. Unified constants:
`C0 = 10^13` (tier A needs only `10^10`; tiers B/C need
`C0·c_B/10^8 = 40/21 >= 1`, block E),
`c_q = 1.4·10^13 = 2·10^8·(4/3)·52500` (tiers B/C dominate;
tier A gives `4.2·10^9`),
`N_q(B,L,u) = ceil(C_tier·B^4(u+1)/L)`, `C_tier = 30000` (A) /
`10^8` (B, C). Home class:

```
H_gamma3 = {S in R2 : (400<=L<1000 and dmin >= 8L/25-1)
                    or (1000<=L<4000 and dmin >= 29L/100-1)
                    or (L>=4000 and dmin >= 13L/50-1)}.
```

### 3.2 DEC at tiers B/C

**Theorem 3.1 (DEC-gamma tiers B/C; proved here).** Let
`(gamma0, L0) = (29/100, 1000)` or `(13/50, 4000)`, `S` with
`dmin(S) >= gamma0·L - 1`, `L >= L0`. The block algorithm of
Sec. 2.1 with threshold `k_L = ceil(23L/100)`, `t0 = 3`, recovers
the exact window multiset with per-block failure `<= 7/1000`,
hence with `nb = u+1` majority aggregation error `<= 2^-u` at
`n >= ceil(192·2·B^4(u+1)/L)`-scale (in particular at the branch
scale `N_q` of Sec. 3.1, where `N_A >= 192B^4/L` holds with wide
margin), in `O(nL)` work.

*Proof.* Same seven budgets as Sec. 2.1; only the three tail
rates change. Capture by Chernoff at `r = 1/9`:
`Ms = 617/675 <= 2^{-129/1000}`, `Md = 283/2025 <= 2^{-283/100}`,
`9^k <= 2^{317k/100}` (exact integer checks, block C). With
`k_L <= 23L/100 + 1` and `d >= gamma0·L - 1`,

```
log2 q1 <= -E1·L + 5871/1000,
E1 = 129/1000 + (2701/1000)·gamma0 - (317/100)(23/100)
   = 18319/100000 (tier B),  1277/12500 (tier C)     (block C).
```

Duplicate tail at `r = 3`: `q2 <= 3^{-k_L}(179/150)^L` with
`3^k >= 2^{158k/100}` and `(179/150)^100 <= 2^26` (block C), so
`log2 q2 <= -(517/5000)L` (`k_L >= 23L/100`). Misassignment at
`s = -3/2` as in Sec. 2.1 (same `Ue, Ud`, block C):
`p_ma <= 2^{-(8gamma0/5-1/5)L + 8/5}` (exponents `33/125` tier B,
`27/125` tier C). The budgets, all by the endpoint-plus-increment
method of Sec. 1 (block C, exact):

| budget | tier B (`L>=1000`) | tier C (`L>=4000`) |
|---|---|---|
| `log2(60L·h·q1) <= -1` (product factor) | `-(14319/10^5)L + 2log2L + 13871/1000` | `-(777/12500)L + 2log2L + 13871/1000` |
| `log2(m q2) <= -10` | `-(317/5000)L + 2log2L + 8` | same |
| `log2(2h^2q1/(27L)) <= -11` | `-(10319/10^5)L + log2L + 5871/1000` | `-(277/12500)L + log2L + 5871/1000` |
| `log2(mh·p_ma/(27L)) <= -11` | `-(23/125)L + 2log2L + 33/5` | `-(17/125)L + 2log2L + 33/5` |
| `log2(mh·p_ma) <= -10` (`M2`) | `-(23/125)L + 3log2L + 58/5` | `-(17/125)L + 3log2L + 58/5` |
| `log2(h q1) <= -1` (geometric sum) | `-(14319/10^5)L + log2L + 7871/1000` | `-(777/12500)L + log2L + 7871/1000` |

plus the `J`-union, `R_j` and majority budgets of Sec. 2.1
(unchanged, strictly easier at `L >= 1000`). The seed, pruning
(nearest-seed geometric bound — this is where the sharpened `q1`
is essential: at tier C the crude total-`M` bound
`mh·q1` has rate `E1 - 2/25 = 277/12500 > 0` only just, and the
per-window bound above is what closes it with margin), majority
and aggregation steps are verbatim Sec. 2.1. `[]`

Remark (why `L0 = 1000/4000`). At `L = 400`, `gamma = 29/100`,
`tau = 23/100` the exact duplicate tail `m q2`, with
`m = 60L·Kguard` and `q2 = P(Bin(L,29/300) > k_L)` (a single
binomial: `q2` concerns two reads of the same window; the
two-binomial law is `q1`), is `2^{-10.174}`, but the Chernoff
bound `3^{-k}(179/150)^L` proves only `log2(m q2) ≈ -0.07`
there — the usual `O(1/sqrt L)` prefactor loss. Closing
`400 <= L < 1000` at `gamma = 29/100` would need exact-tail
checks over that range or a prefactor-sharp tail lemma;
neither is carried out here. The tier thresholds are **not**
exactly where the Chernoff budgets close: the tier-B duplicate
line `-(317/5000)L + 2 log2 L + 8 <= -10` first holds at
`L = 573` (exact integer form `L^{10000}·2^{90000} <= 2^{317L}`),
the tier-B gap endpoint `(6L^2)^{20}·2^{29} <= 2^{20ML}` first
holds at `L = 410`, and the exact duplicate tail
`m q2` is `2^{-10.174}` at `L = 400`, exceeds `2^{-10}` at
`L = 403, 404`, and is below it again at `L = 405`. Thus
`L0 = 1000` (and `4000`) are safe but conservative; the branch
theorem is stated and proved at those `L0`.

### 3.3 Gap at tiers B/C (`s = 5/4`)

**Theorem 3.2 (gap tiers B/C; proved here).** Let
`(gamma0, L0) = (29/100, 1000)` or `(13/50, 4000)`,
`theta = 101/1000`, candidate `g` simple, `J <= Kguard`,
`dmin(g) >= gamma0·L - 1`, `L >= L0`, rival `S` not a rotation.
Then `E_S[d_g] - E_g[d_g] >= delta-bar/200 >= L/(200|S|)`.

*Proof.* The Sec. 2.2 proof with two changes. (i) Lemma 5.2(b)
mgf at **`s = 5/4`** (instead of `s = 1`): with
`e^{5/4} in [349/100, 351/100]` (Sec. 1), the per-position factors
are `f11 <= 2^{-29/20}`, `f10 <= 2^{9/5}`, `f01 <= 2^{1/20}`
(exact `Fraction` power checks, block D; note `f10 <= 2^{9/5}`,
not `2^{7/4}` — the tighter exponent fails with this bracket).
Worst-case allocation `n10 = delta` gives exponent
`-(29/20)(gamma0 L - 1) + (13/4)·theta·L`, i.e.
`Egap = (29/20)gamma0 - (13/4)theta`, margins
`M = Egap - 1/25 = 209/4000` (tier B), `7/800` (tier C). With
`J <= 3L·2^{L/25}` (Sec. 1),
`eps_L <= 3L^2·2^{-ML + 29/20} <= 1/2`: endpoints are the integer
inequalities `(6·1000^2)^{20}·2^{29} <= 2^{1045}` (B) and
`(6·4000^2)^{20}·2^{29} <= 2^{700}` (C) (block D), monotone ratio
`((L+1)/L)^2 <= 2^{1/20}` (B, `1/20 < 209/4000`) resp.
`<= 2^{1/200}` (C, `1/200 < 7/800`), both integer checks
`(1001/1000)^{40} <= 2`, `(4001/4000)^{400} <= 2` (block B).
Only `eps_L <= 1/2` is needed: the good coefficient becomes
`14/15 - 1/2 = 13/30 > 1/101`. (ii) Range/TV at `s = 1` as in
Sec. 2.2 item 3/5 with `J <= 3L2^{L/25}`: range coefficient
`(6/5)gamma0 - 1/25` (`77/250` B, `34/125` C), TV coefficient
`(6/5)gamma0 - 2/25` (`67/250` B, `29/125` C); endpoints
`(300L^2)^5·2^6 <= 2^{5·coef·L}` and
`((9L^2/theta)·1000)^5·2^6 <= 2^{5·coef·L}` (block D: exponents
`1540, 5440` range; `1340, 4640` TV), giving `TV <= delta-bar/1000`.
Uniqueness: `(gamma0 - 2theta)L - 1 >= 87` (B), `>= 231` (C);
`delta`-sequence: `theta^2 L + theta >= 2` at `L0` (`10.3`, `40.9`),
monotone (block D). Assembly: bad coefficient
`1 - 1/(10theta) = 1/101`; total
`>= (1/101 - 1/1000)delta-bar = (899/101000)delta-bar >= delta-bar/200`.
`[]`

### 3.4 The unified branch theorem

**Theorem 3.3 (`B_gamma3`; proved here).** `B_gamma3` of Sec. 3.1
with the tiered `VERIFY_u` is promise-certified under Definition P
with home class `H_gamma3` (Sec. 3.1), `C0 = 10^13`,
`c_q = 1.4·10^13`, piecewise
`N_q(B,L,u) = ceil(C_tier·B^4(u+1)/L)`, worst-case `O(nL)`.

*Proof.* Tier A is Theorem 2.3. For tiers B/C: `N_q <= c_q N*`
by `X5(2)` as in Sec. 2.3 (`10^8`-const: `2·10^8·(4/3)·52500 =
1.4·10^13`, block E); `B <= Bcap` under `n >= N_q` and under
`n >= C0 N*` (`C0·c_B/10^8 = 40/21 >= 1`). (P-complete): per block
`N_A >= 192B^4/L` (scale `10^8/2 >> 384`, block E), Theorem 3.1
gives exact majorities (failure `<= 7/1000`), guards pass, and
the `m'` guard passes by the audited chain with
`Bcap^4 <= (202/(150·10^8)) N_A L` (from `n < nb(n_b+1)`,
`nb <= 4u/3`, `n_b + 1 <= (101/50)N_A` for `N_A >= 100`):
`400000·Bcap^3/L <= 400000·(202/(150·10^8))^{3/4} X' <= 6X' <= m'`
(integer form `400000^4·202^3 <= 6^4·150^3·(10^8)^3`, block E;
the chain `m' >= 6X'` is the audited `B_gamma` Lemma 3.1 chain,
gamma audit Sec. 4.1). Purity failure `<= 3/256` (Bernstein;
range term `<= 1/100` by Theorem 3.2's range endpoint;
`tau <= 1/40` since `m' >= 400000·L^2`). (P-sound): at
`n >= C0 N*`, `m'·L >= 400000·Bcap^3 >= 400000·|S|^3`; margin
`3tau <= delta-bar/400` iff `400000·|S| >= 900·200^2 = 3.6·10^7`,
true since `|S| >= L >= 1000` (block D); Hoeffding deviation
`delta-bar/400` gives `exp(-400000/80000) = exp(-5) <= 1/60`
(`e^5 >= (27/10)^5 >= 60`, block D); per block
`<= 1/60 + 1/256 < 1/20`; majority as before. For `L < 400` the
branch abstains. (Work.) As in Theorem 2.3 with tier constants:
`Bcap^4 <= nL/(C_tier·u) <= n^2` gives `Bcap^2 <= n`, so the
`Sep` check is `O(J^2 L) <= O(nL)`; all other costs are the
audited `O(nL)` accounting. Soundness covers every truth
`|S| <= B` in each tier (candidate-only gap lemma; `Sep` check
is by the tier of the *input* `L`, which the verifier recomputes).
`[]`

### 3.5 Coverage

Set algebra (with `W_band^(gamma)` as in Sec. 1):

```
H_gamma3 ⊃ W_band^(8/25) ⊃ W_band^(7/20) ⊃ W_band^(2/5),
new beyond B_gamma2:  {1000<=L<4000, 29L/100-1 <= dmin < 8L/25-1}
                   ∪   {L>=4000,     13L/50-1 <= dmin < 8L/25-1}.
```

On the new sets `B_gamma3` is (P-complete) and (P-sound) by
Theorem 3.3; the older branches abstain or reject there by their
final separation checks. Full `X8'` on `R2` at `L >= 400` is
reduced to the remaining set of Sec. 6; at `L < 400` it is the
short-read branch's home class (Sec. 1 import), not this branch's.

## 4. Where the tiers stop

The tier parameters are fixed (`tau = 23/100`, `r = 1/9`,
`theta = 101/1000`, `s = 5/4`). Two explicit inequalities bound
how far the same proof skeleton can go as `L -> infinity` at
fixed `gamma`:

* *Gap (`eps_L` decay).* Need `Egap > 1/25`, i.e.
  `(29/20)gamma - (13/4)(101/1000) > 1/25`, i.e.
  `gamma > 1473/5800 = 0.25397...`. (For comparison, the audited
  `s = 1` route needs `gamma > 61/240 = 0.25417...` by
  Proposition 4.3 of the low-distance note; the `s = 5/4` gain
  here is only in the fourth decimal. A numerical optimisation
  over `s` suggests the mgf bound itself improves down to about
  `gamma ≈ 0.248` with `theta ↓ 1/10` — this is a floating-point
  remark, not used and not claimed.)
* *Clust pruning (pre-seed total).* Need `E1 > 2/25`, i.e.
  `(2701/1000)gamma > 2/25 - 129/1000 + (317/100)(23/100)`,
  i.e. `gamma > 6801/27010 = 0.25176...`, at the fixed
  `tau = 23/100`, `r = 1/9`. (The seed-product condition
  `E1 > 1/25` and the misassignment condition
  `8gamma/5 - 1/5 > 2/25` are weaker.)

Hence with these exact parameters, for each fixed
`gamma > 1473/5800` the same arguments give a branch above some
`L0(gamma)` (endpoint checks at `L0(gamma)`; `L0 -> infinity` as
`gamma ↓ 1473/5800`), and below `1473/5800` the `eps_L` bound of
Theorem 3.2 does not decay. Neither extension is carried out:
the proved tiers are `29/100 @ 1000` and `13/50 @ 4000` only.
Below `13/50` the obstruction in this proof is quantitative and
exact, not a lower bound: `F_L` (Sec. 6) shows the
nearest-distance `delta`-sequence itself collapses at
`gamma ≈ 0`, and at `gamma <= 1/5` the mgf mean condition
`gamma > 2theta > 1/5` needed for Lemma 5.2(b)-type decay fails
(Sec. 6). Other statistics are not excluded.

## 5. Task 2b: `(LOW-ML)` restated without `B`, and its two halves

### 5.1 The `B`-free restatement `(LOW-ML')`

The audited `(LOW-ML)` maximised over `C_506(B)`, presuming the
ceiling `B` the estimator does not get, was stated only for
`L >= 400`, and had no tie convention (audit Sec. 6). The
repaired form replaces `B` by a data-derived cap computable from
`(n,L,u)` alone (as in `B*`/`B_gamma2`):

```
Bcap_G(n,L,u) = max{ L, max{ b >= 0 integer : Gamma * b^4 * u <= nL } }
                (Gamma >= 1 an absolute constant fixed in the statement)
C_506(Bcap)   = { T in C_506 : |T| <= Bcap_G(n,L,u) }
ell_n(T)      = sum_i log q_T(Y_i)     (log-likelihood on the reads)
```

**Tie convention.** The ML word is the maximiser of `ell_n` over
`C_506(Bcap)` with rotation classes identified. `(LOW-ML'-STAT)`
below asserts the strong form: with probability `>= 1 - 2^-u`
the truth `S` is the **unique** maximiser up to rotation (so
every tie-breaking rule, in particular any fixed lexicographic
one, returns a rotation of `S`, and ties are charged to the
failure event).

```
(LOW-D)        Exists absolute c_D > 0 such that for all L >= 400,
               all S,T in C_506 with T not a rotation of S, h = |T|:
               C(q_S,q_T) >= c_D / h^2,
               where C(P,Q) = sup_{0<s<1} (-log ∫ P^{1-s} Q^s)
               is the Chernoff information.

(LOW-ML'-STAT) Under (LOW-D), there exist absolute C, Gamma
               (depending only on c_D) such that for all L >= 400,
               all S in R2(L) (so |S| >= ceil(6L/5)), all
               B >= |S|, u >= 3, and n >= C N*(B,L,2^-u):
               P( S is the unique ML maximiser over
                  C_506(Bcap_G(n,L,u)) up to rotation ) >= 1 - 2^-u.

(LOW-ML'-ALG)  There is an O(nL) worst-case word-RAM algorithm
               computing an ML word over C_506(Bcap_G), or an
               O(nL) certificate verifier accepting exactly the
               global maximisers (and no other word), as a
               Definition-V verifier.
```

Scope notes: `(LOW-ML')` is stated for `L >= 400` and `R2`
truths only; it would discharge the `L >= 400` part of `X8'`,
not `X8'` outright (the `L < 400` part is the short-read
branch's). The restriction to `R2` is load-bearing in
Theorem 5.2: for `B = L` truths the cap is `Bcap = L` at the
`N*(L,L)` scale and `C >= c_D/L^2` gives a per-pair exponent
`nC = O((log L)/L)`, far below the `4^L` union cost, so the
union-bound proof cannot reach that case from `(LOW-D)` as
stated (a general-`C_506` form would need a stronger affinity
bound at `h = L`). `(LOW-D)` is a conjecture here (Sec. 5.3);
it is strictly stronger than the audited cross-length `(US)`
bound `KL >= cL/B^4` in the regime `|T| ≈ B >> L` (it asserts
`C >= c_D/h^2` with no `L/B^2` discount), and weaker than it
nowhere that matters for Sec. 5.2's union bound. Its status
is open.

### 5.2 `(LOW-ML'-STAT)` conditional on `(LOW-D)`: proved

**Theorem 5.2.** `(LOW-D)` implies `(LOW-ML'-STAT)`.

*Proof.* Fix `c_D` from `(LOW-D)`. Choose an integer
`Gamma >= max(1, ceil(2/c_D))` and `C = 52500·Gamma` (so
`C·c_B = Gamma`, `c_B = 1/52500`). Let `L >= 400`,
`S ∈ R2(L)`, `B >= |S| >= ceil(6L/5) > L`, `u >= 3`,
`n >= C·N*(B,L,2^-u)`.

*Cap contains the truth.* By `X5(2)` (`B > L`),
`nL >= C·c_B·B^4·u = Gamma·B^4·u`, so `B <= Bcap_G` (the
maximiser in the cap is at least `B`; in particular
`Bc := Bcap_G >= B >= 6L/5 > L`, so the `Bc = L` case does
not arise — this is where `S ∈ R2` is used) and
`S ∈ C_506(Bcap_G)`.

*Per-pair bound.* For `T` not a rotation of `S`, `s ∈ (0,1)`,
Markov on `exp(s·Σ log(q_T/q_S)) = Π (q_T/q_S)^s` gives
`P_S(ell_n(T) >= ell_n(S)) <= [E_S(q_T/q_S)^s]^n`; optimising
over `s`, `<= exp(-n·C(q_S,q_T)) <= exp(-n·c_D/h^2)` by `(LOW-D)`,
`h = |T|`. (This includes exact ties `ell_n(T) = ell_n(S)`.)

*Union bound.* The number of words of length `h` is at most
`4^h`, and the summand `4^h·exp(-n·c_D/h^2)` is increasing in
`h` (ratio `4·exp(n·c_D(1/h^2 - 1/(h+1)^2)) > 1`), so with
`Bc = Bcap_G(n,L,u)`,

```
P(S not unique ML maximiser) <= Σ_{h=L}^{Bc} 4^h e^{-n c_D/h^2}
                             <= Bc · 4^{Bc} · e^{-n c_D/Bc^2}
                             =  exp(Bc·ln4 + ln Bc - n·c_D/Bc^2).
```

It suffices that `n·c_D/Bc^2 >= Bc·ln4 + ln Bc + u·ln 2`.
Since `Bc > L`, `Gamma·Bc^4·u <= nL` by definition of the cap,
and `n >= Gamma·L^3·u` (from
`n >= C·N* >= Gamma·B^4·u/L >= Gamma·L^3·u`, using
`C·c_B = Gamma` and `B >= L`), so
`n/Bc^3 >= n^{1/4}·(Gamma·u/L)^{3/4} >= Gamma·u`
(real-variable algebra:
`(Gamma·L^3·u)^{1/4}·(Gamma·u/L)^{3/4} = Gamma·u`), hence
`n·c_D/Bc^2 = c_D·(n/Bc^3)·Bc >= Gamma·c_D·u·Bc >= 2u·Bc`.
Finally `2u·Bc >= Bc·ln4 + ln Bc + u·ln2`: indeed
`ln4 <= 7/5`, `ln Bc <= Bc/50` (Sec. 1), and
`u·ln2 <= u·Bc·(ln2/400) <= u·Bc/500` (since `Bc >= 400` and
`ln2 <= 7/10 < 400/500`), so it suffices
`2u >= 7/5 + 1/50 + u/500`, true for `u >= 1` (block H checks
the coefficient form). On the complementary event every
non-rotation `T` in the capped class has
`ell_n(T) < ell_n(S)` strictly, i.e. `S` is the unique ML
maximiser up to rotation. `[]`

### 5.3 `F_L`: unconditional partial bounds and classification

Let `S = F_L` (`L >= 27`; `L >= 400` in the packet),
`X = A^{L-1}C`, `X' = GTA^{L-3}C`, `h_S = 2L`, letter counts
`(A,C,G,T) = (2L-4, 2, 1, 1)` (block F). For a pattern `P` of
length `k` let `cnt_P(Y)` count its occurrences at positions
`1..L-k+1` of a read. `K(u,a) = 1/60 + lambda·1{u=a}`, so with
splits into `k` independent subsequences (positions congruent
mod `k`; blocks disjoint) given the start, Hoeffding's lemma
gives, under **any** truth `W`,

```
log E_W exp(s(cnt_P - E_W cnt_P)) <= s^2·(L + L^2)/8 <= s^2·L^2/4
```

(conditional Hoeffding `exp(Ls^2/8)` times the start-mixture
factor for the `[0,L]`-bounded conditional mean, `exp(L^2 s^2/8)`).
By the Chernoff-exponent argument of
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
Lemma 5.2 (audited form: both mgfs `<= exp(As^2)` gives
`C >= Delta^2/(16A)` for the statistic's laws, and Chernoff
information does not increase under coarse-graining by Holder,
`BC_s(fine) <= BC_s(coarse)` — Holder per group: coarse-graining
increases `sum P^{1-s} Q^s`, equivalently `C(coarse) <= C(fine)`;
counterexample to the reverse display in the earlier audit)), with
`A = L^2/4`:

```
C(q_S,q_T) >= Delta^2/(4L^2),   Delta = |E_S cnt_P - E_T cnt_P|.
```

Expanding `Π_j K(W_{...},P_j)` over subsets `J ⊆ [k]`, `E_W cnt_P`
is a linear combination of `W`'s pattern frequencies of sizes
`<= k` (coefficients `(1/60)^{k-|J|} lambda^{|J|}` times positions)
with the size-`k` term `(L-k+1)lambda^k·freq_k^W(P)`.

**Lemma 5.4 (unconditional partial bound for `F_L`; proved here).**
Let `T ∈ C_506`, `h = |T|`, `T` not a rotation of `F_L`. If any
of the following frequencies of `T` differs from `F_L`'s — a
letter frequency, an adjacent-pair (lag-1) frequency, a lag-2
pair frequency, or a trinucleotide frequency — then

```
C(q_{F_L}, q_T) >= 1/(1000·L^2·h^2).
```

*Proof.* Quantisation: `freq_S = c_S/(2L)`, `freq_T = c_T/h`
(counts), difference `|c_S·h - 2L·c_T|/(2Lh)`, either `0` or
`>= 1/(2Lh)`. Case letter: `Delta = L·lambda·|diff| >= lambda/(2h)`;
`C >= lambda^2/(16L^2h^2) = 49/(900L^2h^2)`. Case lag-1 (given
letter frequencies equal, so the `|J| <= 1` terms cancel):
`Delta = (L-1)lambda^2·|diff| >= lambda^2/(4h)` for `L >= 2`;
`C >= lambda^4/(64L^2h^2)`. Case lag-2: identical with lag-2
pair statistic (positions `i, i+2`). Case trinucleotide
(given letter, lag-1 and lag-2 frequencies equal, so all
`|J| <= 2` terms cancel): `Delta = (L-2)lambda^3·|diff| >=
lambda^3/(6h)` for `L >= 6`; `C >= lambda^6/(576L^2h^2)`.
The minimum constant is `lambda^6/576 = (14/15)^6/576 >= 1/1000`
(block H: `1000·14^6 >= 576·15^6`). `[]`

**Lemma 5.5 (classification of the remaining alternatives;
proved here).** If `T` matches `F_L` in letter and lag-1
frequencies, then `2L | h`, say `h = 2Lm`, the letter counts of
`T` are `(2Lm-4m, 2m, m, m)`, and `T` is a cyclic concatenation
of `m` blocks `CGT A^{a_i} C A^{b_i}` with `a_i, b_i >= 1` and
`Σ(a_i + b_i) = 2Lm - 4m`. If moreover lag-2 frequencies match,
then all `a_i, b_i >= 2`. `F_L` itself is `m = 1, a_1 = L-3,
b_1 = L-1`; the word `F_L^m` is imprimitive (excluded from
`C_506`), so every `T` in this class with `T ∈ C_506` and `T`
not a rotation of `F_L` either has `m >= 2` with some block
different from `(L-3, L-1)`, or `m = 1` with `(a_1,b_1) ≠
(L-3,L-1)`.

*Proof.* Letter matching gives `freq_G(T) = 1/(2L)`, so
`|T| = 2L·g_T`; write `m = g_T`. Then counts are forced by the
other frequencies. Lag-1 (dinucleotide) counts of `F_L` times
`m`: `CG = GT = TA = m`, `AC = 2m`, `CA = m`, `AA = 2Lm-6m`,
all other dinucleotides `0`. In `T`'s cyclic sequence every
`C` is followed by `G` (`m` times) or `A` (`m` times), every
`G` by `T`, every `T` by `A`, and `A` is followed by `A` or
`C` (`2m` times). Hence, traversing from a `C→G` transition,
the word is forced into blocks `C G T A^{a_i} C A^{b_i}`
(`a_i >= 1` since `T→A`; `b_i >= 1` since the `C→A` transitions
supply the `A` after the second `C`; the block ends at the next
`C→G`), and every letter lies in exactly one block. Lag-2 pair
`(T,A)` in `F_L` has count `1` (the unique `T` followed by
`AA`, since `a_1 = L-3 >= 2`); in `T` its count is
`#{i : a_i >= 2}`. Matching frequencies (`1/(2L)` of `h = 2Lm`,
i.e. count `m`) forces all `a_i >= 2`. Lag-2 pair `(A,C)`:
count in `F_L` is `2` (one per `A`-run, as the second-to-last
`A` of each run); in `T` it is the number of runs (among the
`2m` runs `a_i, b_i`) of length `>= 2`. Matching forces all
`b_i >= 2` as well. `[]`

Consequently `(LOW-ML'-STAT)` for `F_L` is reduced to the
following explicit missing bound, for the block alternatives of
Lemma 5.5 (and to strengthening Lemma 5.4's `L^2` loss for the
mismatch cases, which the union bound of Theorem 5.2 cannot
absorb — with `C >= 1/(1000L^2h^2)` the per-pair exponent at
`n ≈ L^3` is `O(1/L)`, far below `log(#class) ≈ L`):

```
(LOW-D-FL)  Exists absolute c_D > 0 such that for all L >= 400,
            all block alternatives T of Lemma 5.5 (h = |T|),
            T not a rotation of F_L:
            C(q_{F_L}, q_T) >= c_D / h^2.
```

Population facts (proved/source): `q_{F_L} ≠ q_T` for every
non-rotation `T` in `C_506` (channel invertibility plus
singleton fibre; in particular the oracle pair test separates
`F_L` from any fixed rival at `6N*`, audited source fact), and
`q_{F_L} ≠ q_{A^{L-1}C}` is witnessed exactly at `L = 6`
(block F: differing read `AAAAAA`,`Fraction` masses; `KL` float
evaluation `3.0041`, deterministic evaluation of an exact sum,
as in the low-distance note). The nearest-distance statistic is
**not** a separator here: `sum delta = 1` (Prop. 4.2 of the
residual note, rechecked block F), and every `Sep` check of
Secs. 2-3 rejects `F_L` deterministically (`dmin = 2`).

Monte Carlo corroboration (labelled, block I; deterministic
seed, no proof rests on it): sampling reads from `q_{F_L}` at
`L = 20, 30`, the run-swap alternative (`a ↔ b`) has estimated
`KL ≈ 0.330 (L=20), 0.234 (L=30)` and sample Chernoff estimate
`Chat ≈ 0.0846, 0.0429` (grid maximum over `s`, upward-biased as
an estimate of `C`), i.e. `Chat·L^2 ≈ 34, 39` — consistent with
`C = Theta(1/L^2)` for run variants, and with `KL =
Theta(1/L)`. The run-insert alternative (length `2L+1`, a
letter-frequency mismatch, Lemma 5.4 case (i)) estimates
`Chat·L^2 ≈ 14, 31`; the extra-marker alternative
`Chat·L^2 ≈ 123, 317`. These are finite-`L` estimates only.

### 5.4 `(C1)`-word

Source facts (audited): at `L >= 2^40`, `(C1)` truths with
`ceil(6L/5) <= h <= min(L^2, K-1)` have exact length certified
by `LenCert` at `65536 B^4 t/L` reads in `O(nL)` work; `(C1)`
truths with `dmin <= L/5` exist (Lemma 6.1 family); `(C1)` is
empty at `L = 400` (`24a = 8280 > 400`, block G). `(C1)` truths
with `dmin >= (13/50)L - 1` at `L >= 4000` are already in
`H_gamma3` (tier C recovers the word); the open `(C1)`-word item
is the low-separation family, `gamma <= 1/5 < 13/50`.

Conditional ML at the certified length: assume the analogue of
`(LOW-D)` restricted to length `h`,

```
(LOW-D-C1)  C(q_S,q_T) >= c_D/h^2  for all (C1) truths S of
            length h (6L/5 <= h <= L^2, L >= 2^40) and all
            T in C_506 of length h not a rotation of S.
```

Then ML over length-`h` words, run at `n >= C·N*(B,L,2^{-u})`
with `C` enlarged to absorb both the `LenCert` sample scale
at exponent `u+1` (`65536·B^4(u+1)/L <= (65536/c_B)·
N*(B,L,2^{-(u+1)}) <= 5·(65536/c_B)·N*(B,L,2^{-u})` by `X5(2)`
and the stability factor `X2'(c)`) and its failure probability
`2^{-(u+1)}` (run `LenCert` at exponent `u+1`), returns `S`
uniquely with probability `>= 1 - 2^{-u}`: the union bound is
`4^h·exp(-n·c_D/h^2)` with `n >= C·c_B·h^4·u/L` (`B >= h`),
so the exponent is `>= C·c_B·c_D·h^2·u/L >= C·c_B·c_D·h·u·(6/5)`
(`h >= 6L/5`), dominating `h·ln4 + (u+1)ln2` for `C` large
depending on `c_D`. This is a conditional statement only:
`(LOW-D-C1)` is open, `LenCert` alone recovers no word, and no
competitive decoder for the low-separation `(C1)` family is
known at any runtime except the pointwise dense estimator at
exponential sample scale (Sec. 6). Computation of the ML word
over length-`h` words by enumeration costs `O(4^h·n·h·L)`
(Sec. 5.5), with `h` up to `L^2` at `L >= 2^40` — no polynomial
algorithm is known and none is claimed.

### 5.5 `(LOW-ML'-ALG)`: verdict

**Open — neither proved nor refuted.** What is proved here is
only the cost of the fastest known exact method:

*Enumeration.* The capped class has at most
`Σ_{h<=Bcap} 4^h <= (4/3)·4^{Bcap}` words. Evaluating
`ell_n(T)` naively costs `O(n·h·L)` per word (`q_T(Y)` is a sum
over `h` windows of length-`L` products), for a total of
`O(4^{Bcap}·n·Bcap·L)` word operations. At the promise scale
`Bcap = Theta(B)` (with the cap constant of Sec. 5.1) this is
exponential in `B`. No `O(nL)` algorithm computing an exact ML
word over `C_506(Bcap)`, and no `O(nL)` verifier certifying
global optimality (a universal check over the capped class),
is known; the `VERIFY_u` verifiers of Secs. 2-3 certify only
the purity-statistic test, whose gap lemmas fail below the
tiers (Sec. 4). Packaging enumeration with the trivial
accept-all verifier satisfies the two probability clauses of
Definition P **iff** `(LOW-ML'-STAT)` holds, but violates the
`O(nL)` work clause by an exponential factor; it is therefore
not a Definition-P branch, only a superlinear conditional
method (Sec. 6). No superlinear lower bound for exact ML
computation is proved here, and no claim of one is made.

## 6. Task 3: the remaining band and fastest superlinear methods

Exact remaining set at `L >= 400` after Secs. 2-3 (set algebra
from the definitions of `H_gamma3` and `R2`):

```
R2_open = {400<=L<1000,  dmin < 8L/25-1}
       ⊔  {1000<=L<4000, dmin < 29L/100-1}
       ⊔  {L>=4000,      dmin < 13L/50-1}.
```

(`L < 400` truths in `R2` lie in the short-read branch's home
class at their fixed `L`, Sec. 1; they are outside this packet's
branches, which abstain there.) `R2_open` contains `F_L` for
every `L >= 400` (`dmin = 2`: every tier's `Sep` check rejects
the correct word deterministically, so `B*`, `B_gamma`,
`B_gamma2`, `B_gamma3` are all incomplete on `F_L` with
probability `1` for the correct word — the source argument,
rechecked block F) and the low-separation `(C1)` family at
`L >= 2^40` (`gamma <= 1/5`).

Why the `O(nL)` tier proof stops exactly here (quantitative,
not impossibility): (i) on
`{1000<=L<4000, 29/100<=gamma<8/25}` and
`{400<=L<1000, gamma>=29/100}` the Chernoff duplicate budget
`m·q2` does not close at the tier threshold (Sec. 3.2 remark:
prefactor loss at small `L`); (ii) at fixed `tau = 23/100` the
pre-seed budget needs `gamma > 6801/27010` and the gap `eps_L`
needs `gamma > 1473/5800` asymptotically (Sec. 4); (iii) at
`gamma <= 1/5` the Lemma-5.2(b) mgf argument itself is vacuous:
its mean is `(14/15)(n11 - n10) <= (14/15)(gamma - 2theta)L <= 0`
in the worst allocation whenever `theta > 1/10 >= gamma/2`, so
`P(dist(Y,v') <= dist(Y,v))` is not exponentially small by that
bound (Chebyshev: the complementary event has probability
`O(1/L)`), for every `s > 0` — a statement about the
nearest-distance proof route, with `F_L`'s `sum delta = 1` as
the concrete collapse. No `O(nL)` lower bound is proved or
claimed for any of these sets.

Fastest methods for `R2_open` with proved guarantees:

| method | sample scale | work | status |
|---|---|---|---|
| Exact ML over `C_506(Bcap)`, enumeration, trivial verifier | `C·N*` (competitive), **conditional on `(LOW-D)`** (Thm. 5.2) | `O(4^{Bcap} n Bcap L)` | superlinear; (P-complete)+(P-sound) conditional only |
| Bounded-defect decoder P3 (`Q = 4`) for `F_L` specifically | `O(h^4 t/L)` competitive (source fact) | `O_Q(nL)` | decoder only; **no** certificate / (P-sound) proved |
| Dense-split estimator P1 (all truths) | `C[4^L + t(...)]`, exponential in `L` | `O(nL+L)` | pointwise complete; not competitive, no certificate |
| `(C1)` ML at certified length `h` | competitive, **conditional on `(LOW-D-C1)`** (Sec. 5.4) | `O(4^h n h L)` | superlinear conditional; word otherwise open |

In particular: for `F_L` there is a competitive-scale `O(nL)`
*decoder* (P3) but no proved `O(nL)` promise-certified branch;
for the low-separation `(C1)` family there is not even a known
competitive decoder (length only, by `LenCert`). The single
missing statistical statement in all conditional rows is the
uniform Chernoff bound `(LOW-D)` (resp. `(LOW-D-FL)` /
`(LOW-D-C1)`); the single missing computational statement is
`(LOW-ML'-ALG)`.

## 7. Finite verifier

`python3 docs/research/verify_506_r2_low_distance_next.py`
(171 exact checks + labelled Monte Carlo) checks, with exact
integer/`Fraction` arithmetic:

1. A: `e` and `e^{5/4}` series brackets with tails, `ln 2`
   `atanh` bracket, `ln400 <= 8`, `e^5 >= 60`, increment bound
   `log2(1+1/L) <= 3/(2L)`.
2. B: tier-A gap constants (`M = 171/2500`, `43.8`, `43/125`,
   eps endpoint `(4·400^2·50)^{25}2^{55} <= 2^{684}`, range/TV
   endpoints, `3tau` margin `225·2916 <= 6000·110`,
   Hoeffding `(245/243)^{500} >= 60`, `s = 1` factors).
3. C: all `Clust` budget endpoints and increments for tiers
   A/B/C; Chernoff factor bounds (`Ms, Md` at `r = 1/13`;
   `Ms9, Md9, 9^{100}` at `r = 1/9`; `q2` integer forms);
   misassignment law re-enumerated over all letter triples with
   `Ue <= 2^{1/5}`, `Ud <= 2^{-7/5}`; `R_j` sum bound.
4. D: tier-B/C gap (`s = 5/4` factors with the `e^{5/4}`
   bracket — including that `f10 <= 2^{7/4}` fails and
   `2^{9/5}` is used; eps endpoints `2^{1045}`, `2^{700}`;
   range/TV endpoints; `3tau` margins; `exp(-5) <= 1/60`).
5. E: branch constants (`C0·c_B` ratios `400/63`, `40/21`;
   `c_q` values; `m'` chains; seven budgets `< 1/48`;
   majority integer forms `144 >= 92`, `100 >= 76`).
6. F: `F_L` at `L = 27, 30, 50` (distinct windows/`(L-1)`-mers,
   partner distance `2`, letter counts, `delta` pattern
   `sum = 1`) and at `L = 400` (membership form); `Sep`
   rejection; exact `q_{F_6} ≠ q_{A^5C}` by `Fraction`
   enumeration (KL float `3.0041` printed, deterministic
   evaluation of an exact sum).
7. G: `(C1)` arithmetic (`24a > 400` at `L = 400`; `24a < L`,
   `ceil(6L/5) <= L^2` at `L = 2^40`).
8. H: `(LOW-ML')` constants (`ln4 + 1/50 + ln2/400 <= 2`;
   Lemma 5.4 constants `49/900`, `lambda^4/64`, `lambda^6/576
   >= 1/1000`; quantisation grid; `Gamma` example).
9. I: Monte Carlo (labelled corroboration only, deterministic
   seed `20261211`): `KL` and grid-maximum Chernoff estimates
   for `F_L` run-swap / run-insert / extra-marker alternatives
   at `L = 20, 30`. No proof assertion rests on block I beyond
   loose signs.

Finite checks are evidence for the finite instances and
endpoint inequalities; the universal statements (`L >= L0`, all
`B, u`) are the arguments in the text with the stated
monotonicity.

## Ledger

* **Question.** (1) Rewrite `B_gamma2` with every audit repair
  (sharpened `q1` or nearest-seed assignment; charge `R_j`;
  fix `43.8`/`192`; display `3tau` and `m'L >= 6000Bcap^3`;
  `(LOW-ML)` `B`-presumption noted) so `H_low` is clean, with no
  new claims. (2) Cover as much of `dmin < (8/25)L - 1` as
  possible by an `O(nL)` promise-certified branch: first
  `61/240 < gamma < 8/25`, then `gamma <= 61/240` including
  `F_L` and `(C1)`-word; restate `(LOW-ML)` `B`-free with tie
  convention and prove or refute `(LOW-ML-STAT)` /
  `(LOW-ML-ALG)` starting with `F_L` and `(C1)`. (3) Where
  `O(nL)` fails, say why and give the fastest superlinear
  promise-certified method provable.
* **Result.** (1) Repaired `B_gamma2` (Theorem 2.3): same
  constants/home/scale as audited (`C0 = 10^10`,
  `c_q = 4.2·10^9`, `N_q = ceil(30000B^4(u+1)/L)`), with the
  sharpened `q1 <= 2^{-(343/2000)L+273/40}`, explicit
  nearest-seed assignment and per-window geometric pruning,
  seventh `R_j` budget (`j >= L` form), `43.8`, `384`,
  displayed `3tau` margin (`|S| >= 110` suffices) and
  `m'L >= 6000Bcap^3` guard, corrected eps/range endpoints.
  (2) New unified branch `B_gamma3` (Theorem 3.3) with tiers
  `(8/25 @400)`, `(29/100 @1000)`, `(13/50 @4000)` at
  `tau = 23/100`, `r = 1/9`, `theta = 101/1000`, `s = 5/4`,
  gap `1/200`, `C0 = 10^13`, `c_q = 1.4·10^13`; newly covers
  `{1000<=L<4000, 29/100<=gamma<8/25}` and
  `{L>=4000, 13/50<=gamma<8/25}`. `(LOW-ML')` restated with
  data-derived cap and uniqueness tie convention (Sec. 5.1);
  `(LOW-ML'-STAT)` **proved conditional** on `(LOW-D)`
  (Theorem 5.2, union bound); for `F_L`, unconditional
  `C >= 1/(1000L^2h^2)` under any letter/lag/trinucleotide
  mismatch (Lemma 5.4) and exact classification of the rest
  (Lemma 5.5), leaving `(LOW-D-FL)` as the named missing
  bound; `(C1)`-word ML proved conditional on `(LOW-D-C1)`
  at the `LenCert` length (Sec. 5.4). `(LOW-ML'-ALG)` is
  **open**: no `O(nL)` exact-ML algorithm or optimality
  certificate known (not refuted); enumeration cost
  `O(4^{Bcap}nBcapL)` proved (Sec. 5.5). (3) Remaining set is
  exactly `R2_open` (Sec. 6), containing `F_L` and the
  low-`(C1)` family; the tier proof stops for the stated
  quantitative reasons (`m·q2` prefactor at small `L`;
  `gamma > 1473/5800` gap floor and
  `gamma > 6801/27010` pruning floor at the fixed parameters;
  mgf mean condition at `gamma <= 1/5`), none of which is a
  lower bound. Fastest superlinear certified method:
  enumeration ML conditional on `(LOW-D)`; unconditional
  decoders P3 (for `F_L`, no certificate) and P1
  (exponential scale). Full `X8'` and milestone 2 remain open.
* **Epistemic class.** Proved analytical results in Secs. 2-3
  (conditional on audited imports at repaired scopes) and
  Sec. 5.2/5.3 (conditional resp. partial, as labelled);
  exact finite computations (verifier, 171 exact checks);
  labelled Monte Carlo corroboration (block I only);
  explicit open statements (`(LOW-D)`, `(LOW-D-FL)`,
  `(LOW-D-C1)`, `(LOW-ML'-ALG)`, `(C1)`-word, `R2_open`
  finite-`L` windows). No Lean, no general lower bound, no
  milestone completion.
* **Assumptions.** `#506` scope lock; exactly `eps = 1/20`;
  Definition P/V (audited); `B*`/`B_gamma` architectures at
  audited scopes with Sec. 6 repairs; `Clust` at repaired
  scope (`t0 = 3`, `nb = u+1`, two-binomial law, `M2 = 0`
  majority event); `X5(2)` `c_B = 1/52500`, `X5(3)`;
  `LenCert` at audited scope (`L >= 2^40`, `h <= L^2`);
  short-read branch at `L < 400` (audited with repairs) for
  the boundary statement only.
* **Evidence.** Proofs in Secs. 2-6;
  `verify_506_r2_low_distance_next.py` (171 exact checks +
  labelled Monte Carlo, deterministic seed); audited notes
  cited at section level in the header.
* **Failed approaches.** The low-distance note's `p_ma`
  pruning line at `gamma = 8/25` (replaced by sharpened `q1`
  plus nearest-seed geometric bound, Sec. 2.1); its lossy
  `q1 <= 2^{-L/8}` in the pruning budget (`m·h·q1 = 14649` at
  `L = 400`, audit Sec. 2.3); the uncharged `R_j` budget
  (charged, `j >= L` form); `(gamma-2theta)L-1 >= 44` (false,
  `43.8`); the block-level `192` (needs `384`); `m'` guard
  stated without `/L`; `f10 <= 2^{7/4}` at `s = 5/4` with the
  `[349/100,351/100]` bracket (false; `2^{9/5}` used);
  pushing the tier Chernoff budgets to `L = 400` at
  `gamma = 29/100` (duplicate prefactor loss, Sec. 3.2
  remark); nearest-distance certificate at `gamma <= 1/5`
  (mgf mean condition, Sec. 6(iii)); treating the oracle
  pair test or `LenCert` as an implementable certificate;
  claiming `(LOW-ML)` length-blind while maximising over
  `C_506(B)`.
* **Recommended next packet.** (i) Independent audit of this
  note, especially Sec. 2.1's per-window pruning induction,
  Sec. 3.3's `m'` chain at constant `10^8`, and Theorem 5.2's
  `B = L` constant choice. (ii) `(LOW-D-FL)`: Chernoff bound
  `>= c_D/h^2` for the Lemma 5.5 block alternatives (lag-pair
  Bernoulli statistics are the suggested route; the
  Monte Carlo block suggests `C·L^2 = Theta(1)` at `m = 1`).
  (iii) `(LOW-D)` in general, or a counterexample pair with
  `C(q_S,q_T) << 1/|T|^2`. (iv) The finite windows
  `{400<=L<1000, gamma>=29/100}` via a prefactor-sharp
  duplicate-tail lemma. (v) `(LOW-ML'-ALG)`: subexponential
  exact ML over the capped class, or a hardness result.
* **Branch and commit.** `research/506-s49-r2next-20261211`,
  based on `origin/optimal-noisy` at `b186095`; verifier
  committed at `c355e30`, this note committed on the branch
  (signed commits). Not merged.

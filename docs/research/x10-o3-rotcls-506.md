# O3 `c = 2`, `G >= L`: the period family of lag-valid rotations, and a full-lag non-rotation at `m = 31` (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; independently audited
2026-12-17** ([x10-o3-rotcls-506-review.md](x10-o3-rotcls-506-review.md), PASS
with repairs R-A1 to R-A4 below). No Lean formalization, no milestone
completion, no leaf upgraded. Issue #506, milestone 2, exactly `eps = 1/20`,
under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3rotcls-20261217`, based on `origin/optimal-noisy`
(`1dcd3426`, which contains the audited O3-step packet).

**Audit repair note (2026-12-17, R-A1 to R-A4).** Independently audited in
[x10-o3-rotcls-506-review.md](x10-o3-rotcls-506-review.md) with
[verify_506_x10_o3_rotcls_audit.py](verify_506_x10_o3_rotcls_audit.py)
(written from scratch, no code shared with the packet verifier).
R-A1: the parenthetical in Corollary ROT-PER `(for k = 0, z = P and b = 0)`
is false; for `k = 0` the defect is `b = Delta ++ 0^G`, which is zero only
when `q | r` (counterexample `m = 13`, `d = 2`, `u = 10`, in regime:
`b = [-1, 1, 0^11]`). R-A2: the `Q_s` identity of Lemma ROT-PER-RES is
narrowed to `1 <= s <= m-k`; for `s > m-k` the head-to-tail pairs are not of
the `TOP` form and the identity fails (in-regime counterexample
`m = 13, d = 2, u = 10, k = 2, s = 12`: `Q_12 = 1`, printed right-hand side
`0`). R-A3: Lemma N10-ID as printed is false; the boundary correction must
contain `B` in both factors. It is replaced by the corrected identity below
(proved), with the in-regime counterexample
`m = 13, L = 11, d = 2, u = 01, z = 11111000000, s = 7`: `D_7 = -4`, printed
right-hand side `-3`. The printed identity happens to hold on the packet
verifier's range (`m <= 12`, `d <= 4`), where the correction term is
identically zero, so Block F does not exercise it. R-A4: the Sec. 7
description of Block B says it checks the residue sums of Lemma
ROT-PER-RES; it checks the defect shape and the `Q_s` pieces only (the
residue sums are checked in the audit verifier). All other statements of
the note were re-derived and reproduced; no theorem or finite count
changes.

This packet continues the `c = 2` chain after the classification packet
[x10-o3-twoarc-506.md](x10-o3-twoarc-506.md), the reduction packet
[x10-o3-c2-506.md](x10-o3-c2-506.md), the rotation packet
[x10-o3-rot-506.md](x10-o3-rot-506.md), the general-gap packet
[x10-o3-crot-506.md](x10-o3-crot-506.md) and the reduction-steps packet
[x10-o3-step-506.md](x10-o3-step-506.md). It imports at their audited scope
WORDS-INT/ARC/BAL ([x10-o3-words-506.md](x10-o3-words-506.md)), LAG-TILE and
LAG-FIBRE ([x10-o3-lag-506.md](x10-o3-lag-506.md)), Theorem TWO-ARC-CLASS
with R-TWOARC-1..5, Lemmas C2-FORM and C2-DEFECT with R-O3C2-1..7, Lemma
GEN-LOW with R-O3CROT-A1..A6, Lemmas ROT-BQ, LIN, ROT-SHIFT, SLOT, MATCH,
Theorems END-LAG, END-SPEC, C2-PREF-STRONG with R-O3ROT-1..3, and Lemmas
ZERO-LAG and HIGH-ID. **O3 stays OPEN.**

The goal was: classify the lag-valid rotations beyond the end-swap orbit,
derive their defect shape as in ROT-BQ, prove or refute that these families
exhaust the lag-valid rotations; prove non-rotation exclusion with the full
lag set or give an explicit non-rotation valid for it; decide what the extra
rotations and non-rotations mean for the downstream use of `C2-ROT`; and, only
if that is settled, attack the `K` equations of Lemma HIGH-ID.

What is obtained: the general rotation defect shape (Lemma ROT-GEN) and its
period-family specialisation (Corollary ROT-PER) with exact residue sums and
quadratic pieces, both **proved**; the low-lag vanishing of the period family
(Proposition ROT-PER-LOW, **computed** for general `k`, imported for `k = d`);
exact classification data for the lag-valid rotations (**computed**, `2148`
instances) with the `q`-orbit interval as the surviving structure and two
natural candidate closures **refuted**; and, with the full lag set, an
explicit **non-rotation lag solution at `m = 31`**, which refutes CONJECTURE
C2-ROT in the two-arc normal form (exact witness, `S` primitive, spectrum
proportional, `P` not count-1). The `m = 33` census row is invalid because the
committed Go searcher uses `uint64` masks and `2m = 66 > 64`; this is
documented in Sec. 4.3. `C2-ROT` and the downstream spectrum statement stay
**OPEN**, no leaf is upgraded.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | General rotation defect shape `b = Delta ++ f_{k mod d} ++ f_{(k-r) mod d}` | **PROVED HERE** (Lemma ROT-GEN, Sec. 2.1) |
| 2 | Period-family defect shape: `b = Delta ++ 0 ++ (-Delta)` for `k` in the `q`-orbit | **PROVED HERE** (Corollary ROT-PER, Sec. 2.2) |
| 3 | Residue sums and quadratic pieces of the period family | **PROVED HERE** (Lemma ROT-PER-RES, Sec. 2.3) |
| 4 | Low-lag vanishing `D_s = 0` for `s <= G-k`, `k` in the `q`-orbit | **COMPUTED HERE** for general `k` (Prop. ROT-PER-LOW, Sec. 2.4); `k = d` is Theorem END-LAG (imported); proof for general `k` **OPEN** |
| 5 | Classification of lag-valid rotations | **OPEN** (Sec. 3). `q`-orbit interval: CONJECTURED, computed over `2148` instances with no exception; the threshold closure and the fixed-family closure are REFUTED |
| 6 | Non-rotation exclusion with the full lag set | **REFUTED** in the normal form at `m = 31` (Sec. 4.1, exact witness); **OPEN** with the count-1/fibre hypotheses of the actual class |
| 7 | `LAG-FIBRE` at `c = 2` / `WORDS-LAG` | **OPEN, not refuted**: every lag-valid word computed in `G >= L` (`m <= 32`) is spectrum-proportional, including the non-rotation |
| 8 | Downstream use of `C2-ROT` | **ANALYSIS** (Sec. 5): the step O3 needs is the spectrum conclusion, not rotation membership; the broken links are `lag-valid => rotation` and `rotation => end swap`; `END-SPEC` covers only end swaps |
| 9 | `K` equations of Lemma HIGH-ID (`G < L`, `K = 1`) | **NOT STARTED**: items 1-3 are not settled (Sec. 6) |
| 10 | O3 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

## 1. Setting and notation

Use the `c = 2` normal form of Theorem TWO-ARC-CLASS with the reduction
`S = X A`, `T = X X` of Lemma C2-FORM: `m` with `5m < 6L`, `d in [1, m)`,
`G = m - d`, `r = m mod d`, `u = w[:d] in {0,1}^d`, `w = u^q u[:r]` the
length-`m` prefix of the `d`-periodic word `p = u^infty`, `P = w[:G]`,
`v = w[G:m]`, `z` a multiset permutation of `P` (the gap word),
`S = w + v + z`, `T = w + w`, and `h := m - L`.

The defect is `b := (v z) - w`, a length-`m` word, and

```
D_s := n_11(S,s) - n_11(T,s)
     = sum_j b_j (w_{j-s} + w_{j+s}) + Q_s,   Q_s := sum_{j<m-s} b_j b_{j+s},
```

indices mod `m` (Lemma C2-DEFECT). A gap word is **lag-valid** when
`D_s(z) = 0` for every `1 <= s < L`. In the regime `G >= L` one has
`h >= d` and `m > 6d`.

Write `q` for the minimal period of `u` (equivalently of `p`), so `q | d`.
Write `Delta_t := p_{t+r} - p_t` for `t in [0,d)` (indices mod `d`), the
`v - u` defect; `Delta` is `q`-periodic. The end-swap orbit of `P` is
`{P, rot_{+d}(P), rot_{-d}(P)}` (`rot_{+d} = rot_{-d}` when `r = 0`).

In this note a word is a string with character `t` = letter `t`; the integer
notation of the earlier notes (`u = 0101`, bit `t` = letter `t`) is the
LSB-first reading of that string, so e.g. their `u = 101` is the word
`1010`. Every displayed witness below is given as a word.

## 2. The rotation defect

Throughout this section `z = rot_k(P)` for some `k in [0, G)`.

### 2.1 Lemma ROT-GEN (proved here)

**Statement.** For every rotation `z = rot_k(P)`, `k in [0, G)`,

```
b_j = Delta_j                                    for j in [0, d),
b_{d+t} = f_{k mod d}(t)     if 0 <= t < G-k,
b_{d+t} = f_{(k-r) mod d}(t) if G-k <= t < G,
```

where `f_s(t) := p_{t+s} - p_t`.

**Proof.** `b_j = A_j - X_j` with `A = v z`, `X = w`. For `j < d`:
`A_j = v_j = p_{G+j} = p_{r+j}` and `X_j = p_j`, so `b_j = Delta_j`.
For `j = d+t`, `t < G`: `A_{d+t} = z_t` and `X_{d+t} = w_{d+t} = p_{d+t} = p_t`.
Now `z_t = P[(t+k) mod G] = p[(t+k) mod G]` because `P_s = p_s` for `s < G`.
If `t+k < G` then `(t+k) mod G = t+k` and `b_{d+t} = p_{t+k} - p_t = f_k(t)`;
if `t+k >= G` then `(t+k) mod G = t+k-G` and, since `G = r (mod d)`,
`b_{d+t} = p_{t+k-r} - p_t = f_{k-r}(t)`. Both `f` depend only on the shift
mod `d`. `[]`

Remarks. (i) For `k = d` the middle block is empty (`G-k = G-d`) and the
tail has length `d`, giving `b = Delta ++ 0^{G-d} ++ (-Delta)` (ROT-BQ,
imported; the tail index shift is absorbed by `t = t' + G - d`).
(ii) For `k` not in the `q`-orbit the middle block is a nontrivial shift
difference of the periodic word `p` and spans `G-k` positions.

### 2.2 Corollary ROT-PER (proved here)

**Statement.** Let the rotation class of `z = rot_k(P)` meet the `q`-orbit,
i.e. `q | min(k, G-k)`, and take the representative with `0 < k <= G` and
`q | k` (for `k = 0`, `z = P` and `b = Delta ++ 0^G`, which is zero iff
`q | r`; R-A1). Then

```
b = Delta  on [0, d),   0 on [d, m-k),   -Delta  on [m-k, m),
```

with `Delta` read `d`-periodically on the tail. For the negative
representative `k = -j` (`j > 0`) instead

```
b = Delta  on [0, d+j),   0 on [d+j, m).
```

**Proof.** For `0 < k <= G` and `t < G-k`: `t+k < G`, and `q | k` gives
`p_{t+k} = p_t`, so the middle block vanishes. For `t >= G-k`:
`b_{d+t} = p_{t+k-r} - p_t = p_{t-r} - p_t = -Delta_{t-r}` because `q | k`;
the position is `d+t = d+G-k+t' = m-k+t'` with `t' = t-(G-k)`, and
`Delta_{t-r} = Delta_{t'}` since `Delta` is `q`-periodic and
`t - t' = G-k = (r-k) (mod d)`. For `k = -j`: `z_t = P[(t-j) mod G]`; if
`t >= j` then `(t-j) mod G = t-j` and `p_{t-j} = p_t`, so `b = 0`; if `t < j`
then `(t-j) mod G = t-j+G` and `p_{t-j+r} = p_{t+r}`, so `b = Delta_t`. `[]`

Thus a rotation whose offset is a multiple of the period `q` of `u` has
the same two-block defect shape as the end-swap defect, with tail length `k`
instead of `d`. This is a sufficient structural condition, not a
classification: the converse is Conjecture ROT-CLS in Sec. 3.

### 2.3 Lemma ROT-PER-RES (proved here)

**Statement.** In the setting of Corollary ROT-PER with `0 < k <= G` and
`k = j d` (a full number of periods), the residue sums of the defect are
`B_rho := sum_{j' = rho mod d} b_{j'} = Delta_rho - j Delta_{rho-r}`, and the quadratic
pieces are, for `1 <= s <= m-k` (R-A2; the range is what the proof needs,
`g = m-k-s >= 0`),

```
Q_s = 1_{s<d} T_s + 1_{s<k} sum_{t<k-s} Delta_t Delta_{t+s} - 1_{G-k<s<=m-k} TOP_{m-k-s},
```

where `T_s := sum_{t<d-s} Delta_{t+s} Delta_t` and
`TOP_g := sum_{t<d-g} Delta_{t+g} Delta_t` (`TOP_0 := sum Delta_t^2`).

**Proof.** The residue statement is a direct count: the tail occupies
`[m-k, m)`, whose indices are `r-k+t' = r+t' (mod d)` for `t' in [0,k)`, each
residue `j` times, with value `-Delta_{t'} = -Delta_rho` for `t' = rho-r`.
For `Q_s`, the pairs `(j, j+s)` with `j+s < m` split by block: both in the
head gives `T_s` (only `s < d`); both in the tail gives the truncated tail
autocorrelation (only `s < k`); head-to-tail requires `j < d <= j+s` with
`j+s >= m-k`, i.e. `s > G-k`, and then `j` runs over `[m-k-s, d)` with value
`Delta_j (-Delta_{j-(m-k-s)})`, i.e. `-TOP_{m-k-s}` for
`g = m-k-s in [0, d)`. No tail-to-head pair exists (`j >= m-k` and
`j+s < d` is impossible). `[]`

This is the ROT-BQ shape for the period family: the same `T_s`/`TOP_g`
autocorrelations, with the `TOP` range shifted by `k-d`. For `k = d` it is
exactly Lemma ROT-BQ.

### 2.4 Proposition ROT-PER-LOW (computed here; `k = d` is Theorem END-LAG)

**Statement.** For `k` in the `q`-orbit with `0 < k <= G/2`, `D_s = 0` for
every `1 <= s <= G-k`.

**Status.** For `k = d` this is Theorem END-LAG (imported, proved: the
`TOP` terms start only at `s > G-d`). For general `k` it is **computed
here** and **not proved**: Block C of the verifier checks it on every
`G >= L` instance with `m <= 16`, `d <= 5` and every `k` in range (`222`
cases), and the packet session checked `742` cases with `m <= 21`, `d <= 6`,
all `u`. No exception was found.

**Why the proof does not extend by itself (obstruction).** For `k != d` the
tail has length `k != d`, so the linear part contains partial sums
`sum_{t<k} Delta_t p_{t+s+r}` instead of full-period sums, and the tail
autocorrelation `sum_{t<k-s} Delta_t Delta_{t+s}` is truncated at `k-s`
instead of `d-s`. They cancel in the computed range but not term by term;
no telescoping identity was found. This is recorded as an obstruction, not
as a lower bound.

## 3. Classification of the lag-valid rotations

### 3.1 What the exact scan shows (computed here)

Blocks D and D2 of the verifier scan every `G >= L` instance
(`5m < 6L`) with all `u`, every `L`, every rotation `k`, and record the
lag-valid set `V_rot` of the rotation orbit: `2148` instances with
`m <= 40`, `d <= 8` (block D2, bitmask core), and `m <= 20`, `d <= 5` again
with the independent string core (block D). In every instance:

1. every `k` in `V_rot` satisfies `q | min(k, G-k)` (**`q`-orbit condition**);
2. the set `{min(k, G-k) : k in V_rot}` is exactly `{0, q, 2q, ..., t q}` for
   some `t >= 0` (**balanced-interval form**);
3. every `k` in `V_rot` has proportional spectrum,
   `spectrum_L(S_k) = spectrum_L(T)`.

No exception to 1-3 was found. Examples: `m = 26`, `L = 24`, `d = 2`,
`u = 10` gives `t = 6` (valid `{0, +-2, ..., +-12}`); at the other extreme
`m = 13`, `L = 11`, `d = 2`, `u = 01` has `V_rot = {0}` although eleven
rotations of `P` share `P`'s circular spectrum (the audited `m = 13` fibre
example).

Item 1 is what remains of the end-swap orbit after Sec. 2: the `q`-orbit is
the natural superset, and the exact `t` is determined by the top-lag system
`D_{G-g} = 0`, `g in (h-d, min(k,d))`, which ROT-PER-LOW isolates but does
not solve.

### 3.2 The extra families beyond the end-swap orbit (computed here)

The witnesses of [x10-o3-step-506.md](x10-o3-step-506.md) Sec. 3.1 are
reproduced exactly (Block E); `V_rot` is the whole lag-valid rotation set:

| `m` | `L` | `d` | `u` | `q` | `V_rot` (balanced offsets) |
|---:|---:|---:|---|---:|---|
| 31 | 26 | 4 | `1010` | 2 | `-2, 0, 2` |
| 33 | 28 | 2 | `10` | 2 | `-4, -2, 0, 2, 4` |
| 33 | 28 | 4 | `1010` | 2 | `-2, 0, 2` |
| 35 | 30 | 2 | `10` | 2 | `-4, -2, 0, 2, 4` |
| 41 | 35 | 2 | `10` | 2 | `-4, -2, 0, 2, 4` |
| 41 | 36 | 2 | `10` | 2 | `-4, -2, 0, 2, 4` |

All of them are `q`-orbit rotations, and their spectra are proportional.
`t` grows in the computed range (`t = 6` at `m = 26`), so no fixed finite
family of these rotations exhausts the lag-valid rotations there.

### 3.3 Two candidate closures that are false (refuted here)

- **The threshold closure.** `V_rot = {k : q | min(k,G-k),
  min(k,G-k) <= h-d+1}`. False: `m = 25`, `L = 21`, `d = 3`, `u = 110` has
  `h-d+1 = 2` but `V_rot = {0, +-3}` (the end swaps are valid although the
  `TOP` system is non-vacuous there, `h = 4 < 2d-1 = 5`; the `TOP` equations
  hold at this instance). ROT-PER-LOW only gives `t >= floor((h-d+1)/q)`.
- **The end-swap orbit.** `V_rot = {0, +-d}`. False at `m = 31`, `d = 4`,
  `u = 1010` (`+-2` valid) and at `m = 33`, `d = 2`, `u = 10` (`+-4` valid).

### 3.4 What remains

**Conjecture ROT-CLS (open).** In the regime `G >= L`, the lag-valid rotations
are exactly the `q`-orbit rotations with `min(k, G-k) <= t q` for some
`t = t(m,L,d,u)`; equivalently the balanced-interval form of Sec. 3.1.

Items 1 and 2 of Sec. 3.1 are its computed evidence. A proof would need
either a lag that forces `q | min(k,G-k)` (none is known; at `s = d` only
`r = 0` is rigid, Lemma ZERO-LAG) or an argument that the middle block of
ROT-GEN cannot cancel. Exhaustion is **not proved and not refuted**; what is
refuted is every fixed-family closure tested.

## 4. Non-rotations and the full lag set

### 4.1 A full-lag non-rotation at `m = 31` (computed here, exact)

Take

```
m = 31,  L = 26,  d = 2,  u = 10,  G = 29,  r = 1,  h = 5,
P = 10101010101010101010101010101,
z = 01101010101010101010101010110.
```

Then `5m = 155 < 156 = 6L`, `G >= L`, `z` is a multiset permutation of `P`
(`15` ones each), `z` is **not** a rotation of `P` (`V_rot` is
`{0, +-2, +-4}` at this instance), and `D_s = 0` for **every** `1 <= s < 26`
(full lag set). Its difference from `P` is `e = -1` at `t = 0`, `+1` at
`t = 1`, `+1` at `t = 27`, `-1` at `t = 28` (Hamming distance `4`), a double
swap at both ends. `S = w + v + z` is primitive (minimal period `62`) and its
length-`26` spectrum is proportional to `w`'s.

This is the first non-rotation of the `G >= L` census: the committed census
through `m = 30` has none, the run at `m = 31` has exactly one (Sec. 4.3).
Hence

**CONJECTURE C2-ROT** (*in the regime `G >= L`, a lag-valid gap word is a
rotation of `P`*, [x10-o3-c2-506.md](x10-o3-c2-506.md) Sec. 3.3) is
**REFUTED in the two-arc normal form**.

Two scope caveats, both exact:

1. The witness is **not admissible** in the actual `C_506` class: `P` is not
   a count-1 pattern of the genome `g = w`; it occurs twice in the circular
   `w` (Block E). So it does not refute `WORDS-LAG` for the actual class; it
   refutes the normal-form statement used as the intermediate step.
2. Its spectrum is proportional, so it does not refute `LAG-FIBRE` either.

### 4.2 The `m = 25` double swap (computed here)

The low-valid non-rotation of [x10-o3-step-506.md](x10-o3-step-506.md)
Sec. 2.1 is `m = 25`, `L = 21`, `d = 4`, `u = 1010`,
`z = 011010101010101010110`. The capped low-lag set
(`s <= min(L-1, G-d) = 17`) is exactly

```
{101010101010101011010, 101010101010101010110, 101010101010101010101,
 011010101010101010110, 011010101010101010101, 010110101010101010101},
```

i.e. `P`, `rot_{+-4}(P)`, `rot_{+-2}(P)` and the non-rotation `z`; `z` fails
the full lag set exactly at `s = 18, 19, 20` with `D = 1, -2, 3`, and
`V_full = {P}` for this instance. So the capped-lag witness is excluded by
the top lags, and it does not satisfy the full lag set.

### 4.3 The `G >= L` census to `m = 32` (computed here), and `m = 33`

The committed Go census ([verify_506_x10_o3_crot_census.go](verify_506_x10_o3_crot_census.go),
audited) enumerates every gap word for every `G >= L` instance with
`m <= 30`: `362` valid gap words, `13` multi-solution instances, `0`
non-rotations, `0` bad spectra. Running the same committed searcher one and
two steps further (documented convention: `u` up to rotation, exact bit-mask
lags):

| `m` | valid | multi | non-rotations | bad spectra |
|---:|---:|---:|---:|---:|
| `<= 30` (committed, audited) | 362 | 13 | 0 | 0 |
| 31 | 73 | 8 | **1** | 0 |
| 32 | 60 | 3 | 0 | 0 |

The `m = 31` non-rotation is the witness of Sec. 4.1 (the searcher prints
`z` without its leading zero: `z=b` drops leading zeros, so the printed
`1101010101010101010101010110` is `01101010101010101010101010110`). The
`m = 31, 32` runs are finite evidence only, not proof beyond them; their
exact output is committed as
[verify_506_x10_o3_rotcls_census_ge_l_31_32.txt](verify_506_x10_o3_rotcls_census_ge_l_31_32.txt).

The `m = 33` row of the same searcher is **invalid** and must be discarded:
the searcher stores words in `uint64` masks of width `2m`, and `2m = 66 > 64`
at `m = 33` (Go shifts by `>= 64` give `0`). The run at `m = 33` prints
`BADSPEC` lines including the prefix word `z = P` for `u = 11111`, which is
impossible by the slip-count theorem; this confirms the overflow rather than
a mathematical finding. The exact census range of the tool is therefore
`m <= 32`. (The rotation-level checks in Sec. 3 use arbitrary-precision
integers and are unaffected.)

### 4.4 Lemma N10-ID (corrected here, R-A3)

**Statement.** With `B := v z` (an anagram of `w`), for every `s in [1,m)`,

```
D_s = n_10(w,s) - n_10(B,s) - sum_{i<s} (w_{m-s+i} - B_{m-s+i}) (w_i - B_i),
```

where `n_10(W,s) := #{j : W_j = 1, W_{j+s} = 0}` (circular).

**Proof.** `n_11(W,s) = o - n_10(W,s)` for a word `W` of weight `o`, and `S`,
`T` have the same weight `2 o` (`o = |w|_1`), so
`D_s = n_10(T,s) - n_10(S,s)`. `T = w + w` is `m`-periodic, so
`n_10(T,s) = 2 n_10(w,s)`. For `S = w + B`, splitting the circular pairs
`(j,j+s)` into inside-`w`, inside-`B`, `w`-to-`B` and `B`-to-`w`:
`n_10(S,s) = n_10(w,s) + n_10(B,s) - sum_i w_{m-s+i}(1 - w_i) - sum_i B_{m-s+i}(1 - B_i) + sum_i w_{m-s+i}(1 - B_i) + sum_i B_{m-s+i}(1 - w_i)`,
since the wrap-around pairs of the circular counts of `w` and `B` are not
inside pairs of `S`. Collecting,
`D_s = n_10(w,s) - n_10(B,s) - sum_i (w_{m-s+i} - B_{m-s+i})(w_i - B_i)`. `[]`

The printed form of the previous version, `sum_i w_{m-s+i}(w_i - B_i)`, is
false: `m = 13, L = 11, d = 2, u = 01, z = 11111000000, s = 7` gives
`D_7 = -4` but the printed right-hand side `-3`. The identity is checked for
every `G >= L` instance with `m <= 12`, `d <= 4` and every anagram in Block F
of the packet verifier; on that range the correction term is identically
zero, so Block F checks only the uncorrected part. The corrected identity is
checked in the audit verifier. It shows what a non-rotation proof would have
to use: the boundary correction `sum_i (w_{m-s+i} - B_{m-s+i})(w_i - B_i)`
couples `B` to `w` only through the last and first `s` letters, so the lags
alone constrain `B` only weakly there. That is exactly why a non-rotation
survives at `m = 31`.

### 4.5 Status of `C2-ROT`

- **Normal form (as conjectured in the c2/rot/crot notes):** **REFUTED** at
  `m = 31` (Sec. 4.1), so any proof of `C2-ROT` must use more than the
  arc/balance/lag structure.
- **Actual class (count-1 `P`, fibre, primitivity):** **OPEN**. The witness
  is not admissible (`P` occurs twice), and no admissible non-rotation is
  known. The census to `m = 32` in `G >= L` gives exactly one non-rotation,
  the inadmissible `m = 31` witness.
- **Consequence for `LAG-FIBRE`:** none of the computed lag-valid words,
  rotation or not, has a bad spectrum in `G >= L` up to `m = 32`, so the
  `c = 2` spectrum conclusion is **not refuted**.

## 5. What this means downstream (Q3)

The O3 chain uses `C2-ROT` only as a route to the spectrum conclusion: in
the `c = 2` two-arc case the classification gives `spectrum(g) = spectrum(w)`,
and `LAG-FIBRE` then needs `spectrum_L(S) = 2 spectrum_L(w) = spectrum_L(T)`
([x10-o3-twoarc-506.md](x10-o3-twoarc-506.md) Sec. 1). So:

1. **The downstream need is the spectrum statement, not rotation
   membership.** A corrected `C2-ROT` that is still enough downstream is:
   *every lag-valid gap word `z` in the `c = 2` normal form has
   `spectrum_L(S) = spectrum_L(T)`.* That is exactly the open `c = 2`
   `LAG-FIBRE` conclusion; it is **not proved** here, and it is **not
   refuted** by any computed instance.
2. **Which step breaks.** The chain
   `lag-valid => rotation of P => end swap => TOP => spectrum`
   breaks at the first arrow (the `m = 31` witness of Sec. 4.1) and at the
   second arrow (the `m = 31`, `d = 4` rotation `rot_{+2}(P)` of Sec. 3.2; the
   `m = 33`, `d = 2` rotation `rot_{+4}(P)` is `2d`, not an end swap). The
   last arrow is Theorem END-SPEC, which classifies only the end-swap orbit,
   so it cannot be applied to the extra rotations.
3. **Are the extra rotations and non-rotations harmless?** Every computed
   lag-valid word (all rotations in the `2148` instances of block D2; all
   `73 + 60` words of the `m = 31, 32` census) is spectrum-proportional, and
   the single non-rotation is too. So in the computed range they are harmless for the
   downstream spectrum step. This is finite evidence, not proof: a
   lag-valid word with a bad spectrum would break `LAG-FIBRE`, and none is
   known.
4. **What is proved about the extra rotations downstream:** nothing beyond
   Sec. 2 and the computed spectrum checks. `END-SPEC` does not extend to
   them as stated, since its window census is built from the end-swap
   defect `Delta ++ 0 ++ (-Delta)` with tail length exactly `d`.

## 6. Q4 not started

The packet's item 4 (the `K` equations of Lemma HIGH-ID for the `G < L`
multiset identity, starting with `K = 1`) is conditional on items 1-3 being
settled. They are not: the rotation classification is open (Sec. 3.4), the
non-rotation question is refuted in the normal form and open in the actual
class (Sec. 4.5), and the downstream statement is open (Sec. 5). Lemma HIGH-ID
and its `K` system are unchanged from
[x10-o3-step-506.md](x10-o3-step-506.md) Sec. 5. No `c = 3` work was done.

## 7. Verification

`python3 docs/research/verify_506_x10_o3_rotcls.py` (standard library only,
exact integer arithmetic, no randomness, no floating point; `30729` checks,
about 2 minutes):

- **A** (`294`). Lemma ROT-GEN for every `G >= L` instance with `m <= 14`,
  `d <= 6`, every `u` and every rotation.
- **B** (`1936`). Corollary ROT-PER (defect shape) and Lemma ROT-PER-RES
  (quadratic pieces for `s <= m-k`; the residue sums are not checked here,
  R-A4) for the same range and every `q`-orbit `k`.
- **C** (`222`). Proposition ROT-PER-LOW: `D_s = 0` for `s <= G-k`, every
  `G >= L` instance with `m <= 16`, `d <= 5`, every `q`-orbit `k <= G/2`.
- **D** (`1352`). Rotation classification in range (`m <= 20`, `d <= 5`,
  every `u`, every `L`, string core): the `q`-orbit condition, the
  balanced-interval form, and proportional spectrum of every valid rotation.
- **D2** (`26764`). The same three structural claims over `m <= 40`, `d <= 8`,
  every `u` and every `L` (`2148` instances), with the exact bitmask core
  `n_11(W,s) = popcount(W & rot_s(W))`.
- **E** (`59`). The witness tables of Secs. 3.2 and 4: exact `V_rot` sets and
  spectra at `m = 31, 33, 35, 41`; the `m = 31` non-rotation (anagram, full
  lags, not a rotation, primitive `S`, proportional spectrum, Hamming
  distance `4`, `P` count `2`); the `m = 25` capped-lag set (six words),
  its top failures `(18,1), (19,-2), (20,3)` and `V_full = {P}` (`P` count
  `3`).
- **F** (`102`). Lemma N10-ID for every `G >= L` instance with `m <= 12`,
  `d <= 4`, every anagram and every `s`. On this range the correction term is
  identically zero (R-A3), so the check tests only the uncorrected part; the
  corrected identity is checked in the audit verifier.

The `m = 31, 32` census rows of Sec. 4.3 are the committed Go searcher
([verify_506_x10_o3_crot_census.go](verify_506_x10_o3_crot_census.go)) run
with `-from 31 -m 31 -ge-l` and `-from 32 -m 32 -ge-l`; the `m <= 30` row is
the committed audited log
([verify_506_x10_o3_crot_census_gel_02_30.txt](verify_506_x10_o3_crot_census_gel_02_30.txt)).
Peak memory is far below `2 GB` (strings of at most a few dozen letters,
counters over at most `2^d` input words).

## 8. Ledger

**Question.** Packet #506/O3, gap-map leaf O3, exactly `eps = 1/20`, open
leaf O3, case `c = 2`: classify the lag-valid rotations beyond the end-swap
orbit (witnesses `m = 31`, `d = 4`, `k = +-2`; odd `m`, `d = 2`, `k = +-2d`;
`m = 33, 35, 41`), derive their defect shape as in ROT-BQ, prove or refute
exhaustion; with the full lag set prove non-rotations excluded or give an
explicit non-rotation valid for it; decide what this means for `C2-ROT` as
the downstream O3 argument uses it; and only then the `K` equations of
HIGH-ID.

**Result.** (i) Lemma ROT-GEN and Corollary ROT-PER **proved**: a rotation
`z = rot_k(P)` has defect `b = Delta ++ f_{k mod d} ++ f_{(k-r) mod d}`, and
for `k` in the `q`-orbit (`q` = minimal period of `u`) it is exactly
`Delta ++ 0 ++ (-Delta)`, the ROT-BQ shape with tail length `k`
(residue sums and quadratic pieces in Lemma ROT-PER-RES). (ii) ROT-PER-LOW
(`D_s = 0` for `s <= G-k`) **computed** for general `k` (222 exact cases in
the verifier, 742 in session), imported for `k = d`; not proved in general.
(iii) Classification of lag-valid rotations **OPEN**: over `2148` instances
(`m <= 40`, `d <= 8`) every lag-valid rotation is a `q`-orbit rotation, the
valid offsets form `{0, q, ..., t q}`, and every valid rotation is
spectrum-good; the
`q`-orbit interval is **CONJECTURED**, the threshold closure and the
end-swap closure are **REFUTED**. (iv) With the full lag set a
**non-rotation** is **explicit** at `m = 31`, `L = 26`, `d = 2`, `u = 10`,
`z = 01101010101010101010101010110`: anagram of `P`, all `25` lags vanish,
not a rotation, `S` primitive, spectrum proportional, `P` not count-1. So
`C2-ROT` is **REFUTED in the normal form** and **OPEN in the actual class**,
`WORDS-LAG`/`LAG-FIBRE` at `c = 2` stay **OPEN and not refuted**. (v) Q4
**not started** (items 1-3 unsettled). **O3 stays OPEN; no leaf upgraded;
milestone 2 not complete.**

**Epistemic class.** Analytical proofs for ROT-GEN, ROT-PER and
ROT-PER-RES (binary alphabet, exact); exact finite computation for
ROT-PER-LOW (general `k`), the classification structure, the spectra and
the witnesses (complete for the stated ranges, not proof beyond them); one
exact counterexample (the `m = 31` non-rotation) refuting a normal-form
conjecture; imported at audited scope: END-LAG, END-SPEC, ROT-BQ,
C2-DEFECT, GEN-LOW, C2-PREF-STRONG, ZERO-LAG, HIGH-ID and the census through
`m = 30`. No general lower bound, no Lean, no milestone completion. The
independent audit is [x10-o3-rotcls-506-review.md](x10-o3-rotcls-506-review.md)
(PASS with repairs R-A1 to R-A4, 2026-12-17).

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; the all-words fibre
convention of `C_506`; exact arithmetic; `5m < 6L`; binary alphabet in the
defect and finite sections; `G >= L` (`h >= d`, `m > 6d`) throughout;
`m >= 2d` where C2-PREF-STRONG is quoted; no primitivity or unborderedness
assumed in the classification (the witness `S` happens to be primitive).

**Evidence.** Secs. 2-5 and
[verify_506_x10_o3_rotcls.py](verify_506_x10_o3_rotcls.py) (`30729` exact
checks, `OK`, about 2 minutes, per-block counts in Sec. 7); the committed Go
census at
[verify_506_x10_o3_crot_census.go](verify_506_x10_o3_crot_census.go) run at
`m = 31, 32` (G>=L mode, output committed as
[verify_506_x10_o3_rotcls_census_ge_l_31_32.txt](verify_506_x10_o3_rotcls_census_ge_l_31_32.txt));
the audited census log through `m = 30`.

**Failed approaches.** Proving the threshold closure
`min(k,G-k) <= h-d+1` (refuted at `m = 25`, `L = 21`, `d = 3`, `u = 110`:
end swaps valid with `TOP` non-vacuous); proving that the end-swap orbit is
the whole lag-valid set (refuted at `m = 31`, `d = 4` and `m = 33`, `d = 2`);
proving `D_s = 0` for the period family by the END-LAG term-by-term
cancellation (the tail length `k != d` leaves partial autocorrelation sums
that do not telescope); using the `m = 33` row of the Go census (the tool
overflows `uint64` at `2m > 64`).

**Recommended next packet.** (i) Prove the `q`-orbit necessity of
Conjecture ROT-CLS, or find a lag-valid rotation outside it (a search at
`m >= 27` with `u` of period `q < d` and all `k`). (ii) Determine whether the
`m = 31` non-rotation can be made admissible (count-1 `P`, fibre): search the
normal form with the count-1 constraint, or prove that count-1 excludes it.
(iii) Prove or refute `LAG-FIBRE` at `c = 2` directly (every lag-valid word
spectrum-proportional), which is what O3 actually needs; `END-SPEC` must be
extended beyond the end-swap orbit for that. (iv) Only then the `K = 1`
equation of HIGH-ID. (v) `c = 3` not started, per the packet.

**Branch and commit.** `research/506-s50-o3rotcls-20261217`, based on
`origin/optimal-noisy` (`1dcd3426`); this note, its verifier and the O3
gap-map update are committed on that branch (signed commit;
`Co-authored-by` per AGENTS.md).

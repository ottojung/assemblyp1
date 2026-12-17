# O3 `c = 2`: `q`-orbit necessity in the `q | m` subcase (proved), exact rotation scans to `m = 72`, and the junction census obstruction to `(S-spectrum)` (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; independently audited
2026-12-17** ([x10-o3-rotcls1-506-review.md](x10-o3-rotcls1-506-review.md),
PASS with repairs R-RC1-1 to R-RC1-6 below). No Lean formalization, no
milestone completion, no leaf upgraded.
Issue #506, milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3rotcls1-20261217`, based on `origin/optimal-noisy`.

**Audit repair note (2026-12-17, R-RC1-1 to R-RC1-6).** Independently audited
in [x10-o3-rotcls1-506-review.md](x10-o3-rotcls1-506-review.md) with
[verify_506_x10_o3_rotcls1_audit.py](verify_506_x10_o3_rotcls1_audit.py)
(written from scratch, no code shared with the packet verifier).
R-RC1-1: Sec. 1 wrote `w = u^q u[:r]`, but `q` there is the minimal period of
`u`, not the exponent; the length-`m` prefix is `w = u^{floor(m/d)} u[:r]`
(as the verifier's `normal_form` computes it).
R-RC1-2: the rotation scan enumerates one representative `u` per rotation
class, and the rotation reduction is not a proved symmetry (it is false as an
invariance statement: `m = 25`, `L = 21`, `d = 3` has lag-valid set
`{0, 3, 19}` for `u = 001` and `{0}` for `u = 100`); the "every `G >= L`
instance" wording is narrowed to "(m,L,d), one representative `u` per
rotation class". The audit's independent all-`u` scan (every `u`, `m <= 72`)
does verify the conclusions for every instance: `97200` instances,
`401416` lag-valid rotations, both `q`-orbit forms and proportional spectra,
`3196` rotation classes whose lag-valid set differs between rotations.
R-RC1-3: Sec. 3.2 said `J_4 = 00`; the junction word is `J_4 = 00100`
(length `L-1 = 5`).
R-RC1-4: verdict item 5 said the search to `m = 36` is "exhaustive"; it is
exhaustive only over the capped anagram spaces (`C(G, ones) <= 20000`).
R-RC1-5: Sec. 5's timings are narrowed to the measured ones (`10.2` s
default, `66.6` s with `--max-m 72 --spectrum-m 72` on billy-dev).
R-RC1-6: in the Sec. 3.2 census, `K_o` is the window starting at `m+d-o`
only for `o <= d`; for `o > d` the same word is the window starting at
`m-(o-d)`, crossing `m` (it is not "S's junction at `m+d`"). The multiset
equation itself is unchanged. No theorem or finite count changes.

This packet continues the `c = 2` chain after the lag-fibre packet
[x10-o3-lagfib-506.md](x10-o3-lagfib-506.md) (audited,
[x10-o3-lagfib-506-review.md](x10-o3-lagfib-506-review.md), repairs
R-LF1..R-LF2) and the rotation-classification packet
[x10-o3-rotcls-506.md](x10-o3-rotcls-506.md) (audited,
[x10-o3-rotcls-506-review.md](x10-o3-rotcls-506-review.md), repairs
R-A1..R-A4). It imports at their audited scope `WORDS-INT`/`WORDS-ARC`/
`WORDS-BAL` ([x10-o3-words-506.md](x10-o3-words-506.md), repairs
R-WORDS-1..3), Theorem `TWO-ARC-CLASS` with R-TWOARC-1..5
([x10-o3-twoarc-506.md](x10-o3-twoarc-506.md)), Lemmas `C2-FORM` and
`C2-DEFECT` with R-O3C2-1..7 ([x10-o3-c2-506.md](x10-o3-c2-506.md)), `LAG-TILE`
and `LAG-FIBRE` ([x10-o3-lag-506.md](x10-o3-lag-506.md), repairs
R-LAG-1..4), `ROT-BQ`, `LIN`, `ROT-SHIFT`, `SLOT`, `MATCH`, `END-LAG`,
`END-SPEC` and `C2-PREF-STRONG` narrowed to `m >= 2d` (R-O3ROT-1)
([x10-o3-rot-506.md](x10-o3-rot-506.md)), and `ZERO-LAG`
([x10-o3-step-506.md](x10-o3-step-506.md)). **O3 stays OPEN.**

The packet asked, in order: (1) prove `ROT-CLS-(1)` or find a counterexample
at `m >= 41` (target `q < d`); (2) `(S-spectrum)` / `(BAD-FIBRE)` at `c = 2`
directly (a generalised `END-SPEC` census for tail length `k`, or a
bad-spectrum lag-valid word with singleton fibre); (3) only if 1 and 2 are
settled, `HIGH-ID` at `K = 1`. What is obtained: (1) is **proved when
`q | m`** (Theorem ROT-CLS-ZERO, Sec. 2.2), the general case is **not
settled** and no counterexample is found by an exact scan for every
`G >= L` instance with `m <= 72` (Sec. 2.4); (2) is **not settled**: the
exact census program is set up and two concrete obstructions to it are
exhibited exactly (Sec. 3.2), and the finite searches find no
bad-spectrum lag-valid word (Sec. 3.3); (3) is **not started**, as the
packet requires.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | General lag-`d` defect identity (boundary form) | **PROVED HERE** (Lemma D-D, Sec. 2.1) |
| 2 | `ROT-CLS-(1)` when `q = minperiod(u)` divides `m` | **PROVED HERE** (Theorem ROT-CLS-ZERO, Sec. 2.2): `D_d = -sum e_t^2 + sum_{t<G-d} e_t e_{t+d} <= 0`, equality iff `z = P` |
| 3 | `ROT-CLS-(1)` in general (`q` not dividing `m`) | **OPEN**: the lag-`d` route stops (Sec. 2.3); exact scan over every `(m,L,d)` with `G >= L` and one representative `u` per rotation class, `m <= 72`, finds no counterexample (Sec. 2.4, computed, finite range); the audit's all-`u` scan also finds none |
| 4 | A single lag as a proof of `ROT-CLS-(1)` | **REFUTED** (exact): `m = 37`, `L = 31`, `d = 6`, `u = 010010`, `k = 2` has `D_6 = 0` with `q ∤ k` and `q ∤ (G-k)` (and `D_2 = 1`); imported O3-rotcls/O3-lagfib single-lag counterexamples at `s = L-1` |
| 5 | `(S-spectrum)` / `(BAD-FIBRE)` at `c = 2` | **OPEN**: the junction census is set up, two exact obstructions exhibited (Sec. 3.2); no bad-spectrum lag-valid word found to `m = 36` in the search over the capped anagram spaces (computed, finite range) |
| 6 | Generalised `END-SPEC` census for tail length `k` | **NOT PROVED**: the multiset equation of `(L-1)`-windows is stated (Sec. 3.2); junction-word collisions and junction words that are `p`-windows block the naive matching (exact examples) |
| 7 | Bad-spectrum lag-valid gap word | **NONE FOUND** in the searched range (`m <= 36`, anagram spaces `<= 20000`); the `m <= 32` committed census has `bad = 0` (imported) |
| 8 | `K = 1` equation of `HIGH-ID` | **NOT STARTED** (items 3 and 5 are open) |
| 9 | O3 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with the reduction
`S = X A`, `T = X X`: `m` with `5m < 6L`, `d in [1, m)`, `G = m - d`,
`r = m mod d`, `u = w[:d] in {0,1}^d`, `w = u^{floor(m/d)} u[:r]` the length-`m` prefix of
the `d`-periodic word `p = u^infty` (here `q` is the minimal period of `u`,
equivalently of `p`, so `q | d`), `P = w[:G]`, `v = w[G:m]`, `z` a multiset
permutation of `P` (the gap word), `S = w + v + z`, `T = w + w`. The
overlap parameter is `h := m - L`; in the regime `G >= L` one has
`h >= d` and `m > 6d`.

The defect is `b := (v z) - w`, a length-`m` word, and

```
D_s := n_11(S,s) - n_11(T,s)
     = sum_j b_j (w_{j-s} + w_{j+s}) + Q_s,   Q_s := sum_{j<m-s} b_j b_{j+s},
```

indices mod `m` (Lemma `C2-DEFECT`, binary alphabet). A gap word is
**lag-valid** when `D_s(z) = 0` for every `1 <= s < L`. For a binary circular
word the pair counts at lag `s` are determined by `n_11(W,s)` and the letter
count (see Sec. 3.1), so this `n_11` system is the pairwise part of
`(lag)`.

Write `q` for the minimal period of `u` (so `q | d`) and
`Delta_t := p_{t+r} - p_t` for `t in [0,d)` (indices mod `d`); `Delta` is
`q`-periodic. For `z = rot_k(P)` (`k in [0,G)`) put `e := z - P`, so
`e_t = P_{(t+k) mod G} - P_t` and `sum_t e_t = 0`.

**The actual class.** `C_506 = C_506(L)` is the class of the scope lock:
primitive circular DNA words `S` of length `h >= L` whose own-length
`L`-spectrum fibre is a singleton over **all** circular words. The imported
bordered lag lemma data are `(a)`, `(b)` and `(lag)` for every `0 <= s < L`
and every letter pair (see [x10-o3-words-506.md](x10-o3-words-506.md) Sec. 1),
with `h = c m`.

**Imported at audited scope.** `LAG-FIBRE`
([x10-o3-lag-506.md](x10-o3-lag-506.md) Sec. 4.2): if `h = c m`,
`spectrum_L(S) = c spectrum_L(g)` and `S in C_506`, then `g^c` is a rotation
of `S`; for `c >= 2` and `S` primitive this is impossible. `ZERO-LAG`
([x10-o3-step-506.md](x10-o3-step-506.md) Sec. 4.1): if `r = 0`, `G >= d` and
`z ~ P`, then `D_d(z) = 0` forces `z = P`.

## 2. Q1: `ROT-CLS-(1)`

The exact statement ([x10-o3-lagfib-506.md](x10-o3-lagfib-506.md) Sec. 3.4):

> **ROT-CLS-(1).** For every `G >= L` instance and every `k in [0,G)` with
> `q ∤ k` and `q ∤ (G-k)`, some lag `1 <= s < L` has `D_s(rot_k(P)) != 0`.

Since `q | d` and `G = m - d`, if `q | m` then `q | G`, and the two
exclusions `q ∤ k`, `q ∤ (G-k)` coincide with `q ∤ k`.

### 2.1 Lemma D-D (proved here)

**Statement.** In the normal form of Sec. 1, for every `k in [0,G)`
(`z = rot_k(P)`, `e = z - P`):

```
D_d = - sum_t e_t^2 + sum_{t<G-d} e_t e_{t+d}
      + sum_{j<d} Delta_j e_j + sum_{t=G-d}^{G-1} e_t (p_{t-r} - p_t).
```

*Proof.* We have `b = Delta ++ e`: `b_j = v_j - w_j = p_{r+j} - p_j = Delta_j`
for `j < d`, and `b_{d+t} = z_t - p_t = e_t` for `t < G`. For the linear part
`sum_j b_j (w_{j-d} + w_{j+d})` the bracket is `Delta_j + 2p_j` for `j < d`
(using `w_{j-d+m} = p_{j+r}` and `w_{j+d} = p_j`), `2p_j` for `d <= j < m-d`,
and `2p_j + (p_{j-r} - p_j)` for `j >= m-d` (using `w_{j+d-m} = p_{j-r}` at
`s = d`). Hence the linear part is
`2 sum_j b_j p_j + sum_{j<d} Delta_j^2 + sum_{t=G-d}^{G-1} e_t (p_{t-r} - p_t)`.
The quadratic part splits as
`Q_d = sum_{j<d} Delta_j e_j + sum_{t<G-d} e_t e_{t+d}`. Finally
`sum_{j<d}(Delta_j^2 + 2 Delta_j p_j) = sum_j (p_{j+r}^2 - p_j^2) = 0`
(telescoping over one full period), and
`2 sum_t e_t p_t = 2 sum_t e_t P_t = -sum_t e_t^2` because `z` is an anagram
of `P` (`sum_t z_t P_t = sum_t P_t^2 - (1/2) sum_t e_t^2`). `[]`

### 2.2 Theorem ROT-CLS-ZERO (proved here): `ROT-CLS-(1)` when `q | m`

**Statement.** If `q | m`, then for every `G >= L` instance and every
`k in [0,G)`, `D_d(rot_k(P)) <= 0`, with `D_d = 0` exactly when
`z = rot_k(P) = P`. Consequently `ROT-CLS-(1)` holds: `q ∤ k` implies
`D_d < 0`.

*Proof.* If `q | m` then `q | r` (as `q | d`), so `Delta = 0`, and
`p_{t-r} = p_t`. Lemma D-D gives
`D_d = -sum_t e_t^2 + sum_{t<G-d} e_t e_{t+d}`. Since
`2 e_t e_{t+d} <= e_t^2 + e_{t+d}^2` and `G >= L > d`,

```
sum_{t<G-d} e_t e_{t+d}
  <= (1/2) ( sum_{t<G-d} e_t^2 + sum_{t<G-d} e_{t+d}^2 )
  <= sum_t e_t^2,
```

so `D_d <= 0`. Equality needs `e_t = e_{t+d}` for `t < G-d`, `e_t = 0` for
`t >= G-d` and `t < d`, and then `t -> t-d` propagates `e = 0` (as in
`ZERO-LAG`). Conversely `e = 0` gives `D_d = 0`. So `D_d = 0` iff `z = P`.
If `z = P` then `k` is a period of the circular `P`; since `q | G`, `P`
contains a full period and its minimal period is `q`, and every period of a
circular word is a multiple of its minimal period (extend to the bi-infinite
word: periods `k` and `q` give period `gcd(k,q)` by Fine-Wilf, and minimality
forces `gcd(k,q) = q`), so `q | k`. Contrapositive:
`q ∤ k` implies `D_d < 0`, and `s = d < L` is a witnessing lag. `[]`

This proves `ROT-CLS-(1)` for every `q | m` instance, all `d`, including
`q = 1` (where the statement is vacuous since `q | k` always). For `q = 2`
the statement is complete: `d` is even, so if `G` is odd the hypothesis
`q ∤ k` and `q ∤ (G-k)` is never met, and if `G` is even then `m = G + d`
is even and the theorem applies. The open case is `q >= 3` with `q ∤ m`
and `k mod q` not in `{0, G mod q}`.

### 2.3 Where the argument stops for `q ∤ m`

If `q ∤ r` then `Delta != 0` and the boundary terms of Lemma D-D need not
have a sign. The lag-`d` defect can even vanish outside the `q`-orbit:

- `m = 37`, `L = 31`, `d = 6`, `u = 010010` (`q = 3`, `r = 1`, `G = 31`),
  `k = 2`: `q ∤ k` and `q ∤ (G-k) = 29`, yet `D_6 = 0`. The rotation is not
  lag-valid: `D_2 = 1`.
- `m = 25`, `L = 21`, `d = 4`, `u = 1000` (`q = 4`), `k = 2`: `D_{L-1} = 0`
  (the single-lag counterexample of the O3-lagfib note, reproduced).
- `m = 20`, `L = 17`, `d = 3`, `u = 100`, `k = 16` (`q = 3`, `r = 2`):
  `D_3 = 1 > 0` -- the sign can also be positive, so no inequality on
  `D_d` survives for `q ∤ r`.

So no single fixed lag proves `ROT-CLS-(1)`; the exact witness set depends on
`u`, not only on `q` and `r` (computed, Sec. 2.4).

### 2.4 Exact scan (computed, finite range)

The verifier's Block C scans every `(m, L, d)` with `G >= L` and `5m < 6L`,
every `d <= h`, one representative `u` per rotation class, and every
`k in [0,G)`, with exact Python integers (no `uint64` truncation). For
`m <= 72`:

- `16458` instances and `218734` lag-valid rotations;
- every lag-valid rotation satisfies `q | k` **or** `q | (G-k)` (the
  corrected condition) and the stronger `q | min(k, G-k)`;
- for `m <= 48` in the default run (and `m <= 72` with
  `--max-m 72 --spectrum-m 72`), every lag-valid rotation has
  `spectrum_L(S) = 2 spectrum_L(w)`.

No counterexample to `ROT-CLS-(1)` exists in that range, for the represented
`u`; the independent audit repeats the scan for every `u` (not only a
representative) with `97200` instances and `401416` lag-valid rotations and
finds no counterexample either (R-RC1-2). This is finite
evidence only; it is not a proof beyond `m = 72`, and `ROT-CLS-(1)` stays
open in general. (The `m <= 40` range of the O3-lagfib note is reproduced:
`1024` instances, `18689` lag-valid rotations.)

## 3. Q2: `(S-spectrum)` / `(BAD-FIBRE)` at `c = 2`

### 3.1 The imported dichotomy and the missing forms

**Proposition DICHOTOMY** (imported, audited; O3-lagfib Sec. 4.1). *Let `S`
be primitive and satisfy the `c = 2` normal-form lag hypotheses with
`S in C_506`. Then `spectrum_L(S) != 2 spectrum_L(w)`.* Proof: if the spectra
were equal, `LAG-FIBRE` would make `w^2` a rotation of `S`, so `S` would not
be primitive.

The two sufficient missing forms (O3-lagfib Sec. 4.3) are

> **(S-spectrum).** Every lag-valid gap word `z` (all `m`, `5m < 6L`) has
> `spectrum_L(w + v + z) = 2 spectrum_L(w)`.

> **(BAD-FIBRE).** Every lag-valid `z` with `spectrum_L(w + v + z) !=
> 2 spectrum_L(w)` has a non-singleton `L`-spectrum fibre at
> `S = w + v + z`.

Neither is proved. The downstream O3 need is the spectrum conclusion, not
rotation membership (O3-lagfib Sec. 4.4).

### 3.2 The junction census program and its obstructions

For a binary circular word `W` of length `N`, the pair counts at lag `s` are
determined by `n_11(W,s)` and the number of ones: `n_10(W,s) = ones -
n_11(W,s)` and `n_01 = n_10`, `n_00 = N - n_11 - 2 n_10`. So `(lag)` is
exactly the `n_11` system.

A naive proof of `(S-spectrum)`: from `(lag)` at every `s < L`, read factor
multisets. If the multiset of length-`(L-1)` factors of `S` equalled that of
`T`, then in the `q | m` case every `(L-1)`-window would be a window of the
`q`-periodic `p`, and consecutive windows (overlap `L-2 >= q`) would have
phases differing by `1`, forcing `S` to be `q`-periodic. **This fails at its
first step**: pairwise lag counts do not determine the multiset of
length-`(L-1)` factors (they are only 2-dimensional marginals). Exact
witness: the circular words `00011011` and `00100111` of length `8` have the
same number of ones and the same `n_11` at every lag (hence the same pair
counts at every lag, by Sec. 3.1), but different `3`-mer multisets (verifier
Block E). This is recorded as a failed approach, not as a result.

The intended census would compare the `(L-1)`-window multisets
`{J_o}` twice `(+)` good windows of `T` and
`{K_o} (+) {K'_o} (+)` good `(+)` `z`-internal windows of `S`, where for
offset `o in [1,L-2]`

```
J_o  = p_{r-o..r-1} ++ p_{0..L-2-o}      (T's junction at m and at 2m),
K_o  = p_{r-o..r-1} ++ z_{0..L-2-o}      (o <= d: S's junction at m+d;
                                         o > d: the window crossing m)
K'_o = z_{G-o..G-1} ++ p_{0..L-2-o}      (S's junction at 2m),
```

and the "good" windows are `p`-windows (phase `i`). Two exact phenomena
obstruct the naive matching (computed, verifier Block E; `q ∤ r` assumed):

1. **Junction-word collisions.** `J_o = J_{o'}` can hold with
   `o' - o` not a multiple of `q`; the slip offset of the word is then not
   determined by the word. Explicitly `q = 5`, `u = 00101`, `r = 3`,
   `L-1 = 15`: `J_1 = J_14`.
2. **Junction words that are `p`-windows.** `J_o` can equal a window of
   `p`, merging a junction count with the good-window count. Explicitly
   `q = 3`, `u = 001`, `r = 1`, `L-1 = 5`: `J_4 = 00100` is a `p`-window.

Both have to be resolved (e.g. by a refined slip-position bookkeeping or by
showing that the multiset equality forces the ambiguous cases into
consistent groups) before the census can prove `(S-spectrum)`. What is
proved here about this route is only the negative side: the naive matching
is not valid, because the phase bookkeeping needs the multiset of
`(L-1)`-factors, and `(lag)` supplies only the pairwise marginals.

### 3.3 Finite evidence (computed, finite range)

- **Rotation spectrum scan.** Every lag-valid rotation has a proportional
  spectrum, for `m <= 48` in the default verifier run and `m <= 72` with
  `--max-m 72 --spectrum-m 72` (Sec. 2.4). This is the `q`-orbit part of
  `(S-spectrum)`.
- **Bad-spectrum search.** For every `G >= L` instance with `33 <= m <= 36`
  and gap-anagram space `<= 20000`, every anagram `z` was tested exactly
  (verifier Block G): `120` lag-valid gap words, all with proportional
  spectra; **no lag-valid bad-spectrum word** was found. The imported census
  has `bad = 0` to `m = 32`; this extends the searched range to `m <= 36` on
  the capped anagram spaces. It is finite evidence, not a proof.
- **Full pair-lag census for `q | m`.** For `q | m` instances with `m <= 18`
  and anagram space `<= 2000` (verifier Block D) the unique full pair-lag
  solution found is `q`-periodic. This is consistent with, and independent
  of, the `q | m` part of Sec. 2.2; no converse is claimed.

Whether a lag-valid bad-spectrum word with singleton fibre exists is open;
none is known.

## 4. Q3 not started

The packet's item 3 (`HIGH-ID` at `K = 1`) is conditional on items 1 and 2
being settled. `ROT-CLS-(1)` is open in general and `(S-spectrum)` /
`(BAD-FIBRE)` are open, so it is not started, and no `c = 3` work was done.

## 5. Verification

`python3 docs/research/verify_506_x10_o3_rotcls1.py` (standard library only,
exact integers, no randomness, no floating point in any decision; default
`254011` checks, `OK`, about `10` s; `--quick` for small bounds;
`--max-m 72 --spectrum-m 72` gives `720051` checks, `OK`, about a minute
(`66.6` s measured)).
Blocks:

- **A** (`5404`). Lemma D-D: the identity of Sec. 2.1 for every `m <= 26`,
  every `L`, `d`, `u` and `1 <= k < G`.
- **B** (`58305`). Theorem ROT-CLS-ZERO: for every `q | m` instance with
  `m <= 40`, `D_d < 0` for each of the `8374` non-orbit `(m,L,d,u,k)`, and
  `D_d = 0` exactly when `z = P` (which implies `q | k`).
- **C** (`190163` at `m <= 56`). The rotation scan of Sec. 2.4: both
  `q`-orbit forms for every lag-valid rotation, and spectrum proportionality.
- **D** (`2`). The `q | m` full pair-lag census of Sec. 3.3: every solution
  is `q`-periodic.
- **E** (`6`). The two junction obstructions of Sec. 3.2, and the exact
  pair `00011011`, `00100111` (length `8`) with equal pairwise lag counts but
  different `3`-mer multisets.
- **F** (`10`). Regressions: the `m = 31` full-lag non-rotation (anagram,
  all `25` lags vanish, first failure `s = 26` with `D = 1`, not a rotation,
  `S` primitive of period `62`, spectrum proportional, `w^2` a distinct
  non-primitive rival) and the `m = 13` example (only `P` is lag-valid;
  only `P`'s `S`-spectrum is proportional).
- **G** (`121`). The bad-spectrum search of Sec. 3.3.

Peak memory is far below `2 GB` (words are Python integers of a few hundred
bits, no stored tables beyond small counters).

## 6. Ledger

**Question.** Packet #506/O3, gap-map leaf O3, exactly `eps = 1/20`, case
`c = 2`, in order: (1) prove `ROT-CLS-(1)` or find a counterexample at
`m >= 41` (target `q < d`); (2) `(S-spectrum)` / `(BAD-FIBRE)` at `c = 2`
directly (generalised `END-SPEC` census for tail length `k`, or a
bad-spectrum lag-valid word with singleton fibre); (3) only if 1 and 2 are
settled, `HIGH-ID` at `K = 1`. Stop and write up at the first well-documented
obstruction.

**Result.** (1) **Partly settled.** `ROT-CLS-(1)` is **proved** for every
`q | m` instance (Theorem ROT-CLS-ZERO, from the proved Lemma D-D:
`D_d = -sum e^2 + sum e_t e_{t+d} <= 0`, equality iff `z = P`, hence
`q ∤ k` implies `D_d < 0`). For `q ∤ m` it is **open**: Lemma D-D has
unsigned boundary terms, `D_d` can vanish outside the `q`-orbit
(`m = 37`, `L = 31`, `d = 6`, `u = 010010`, `k = 2`), and the exact scan
over every `(m,L,d)` with `G >= L`, one representative `u` per rotation
class, `m <= 72` (`16458` instances, `218734`
lag-valid rotations) finds no counterexample and confirms both `q`-orbit
forms (the all-`u` scan in the audit: `97200` instances, `401416` rotations,
no counterexample). (2) **Not settled.** The junction census program is set up and two
exact obstructions to its naive matching are exhibited (junction-word
collisions with offsets differing mod `q`; junction words that are
`p`-windows), and the failed step (pairwise lags do not give
`(L-1)`-factor multisets) is recorded. Finite searches: no lag-valid
bad-spectrum word for `m <= 36` on capped anagram spaces; every lag-valid
rotation is spectrum-proportional to `m = 48` by default (`m = 72` with
`--max-m 72 --spectrum-m 72`). (3) **Not started.**
**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Epistemic class.** Analytical proofs for Lemma D-D and Theorem
ROT-CLS-ZERO; exact finite computations for the scan and searches (complete
for the stated ranges, not proof beyond them); the junction obstructions are
exact finite examples; imported audited results at their audited scope
(`LAG-FIBRE`, `LAG-TILE`, `ZERO-LAG`, `END-LAG`, `END-SPEC`, `ROT-BQ`,
`C2-FORM`, `C2-DEFECT`, `TWO-ARC-CLASS`, `WORDS-INT/ARC/BAL`, and the
O3-rotcls/O3-lagfib statements as repaired). No general lower bound, no Lean,
no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; the all-words fibre
convention of `C_506`; exact arithmetic in `(a)`, `(b)`, `(lag)`; `5m < 6L`;
binary alphabet in the defect and finite sections; `G >= L` (`h >= d`,
`m > 6d`) in the two-arc sections; no primitivity assumed in the
combinatorial statements (it is imposed only when passing to `C_506`).

**Evidence.** Secs. 2-3 and
[verify_506_x10_o3_rotcls1.py](verify_506_x10_o3_rotcls1.py) (`254011` exact
checks at default bounds, `OK`; `720051` with `--max-m 72 --spectrum-m 72`,
`OK`); the m <= 32 committed census and the m = 31 witness of
[x10-o3-rotcls-506.md](x10-o3-rotcls-506.md) (regressed in Block F).

**Failed approaches.** (i) A single fixed lag for `ROT-CLS-(1)`: refuted at
`s = d` by `m = 37`, `L = 31`, `d = 6`, `u = 010010`, `k = 2`, and at
`s = L-1` by the O3-lagfib counterexample. (ii) The phase gluing at `c = 2`
from pairwise lags: pairwise counts do not determine the `(L-1)`-factor
multiset. (iii) Naive junction matching: blocked by the two exact
obstructions of Sec. 3.2. (iv) The `D_d` sign argument for general `q ∤ r`:
`D_d` can be positive or zero outside the `q`-orbit.

**Recommended next packet.** (i) Extend `ROT-CLS-ZERO` to `q ∤ m`: a
promising shape is a weighted lag combination whose boundary terms cancel
(`Delta` is `q`-periodic with zero period sum; Lemma D-D is the `s = d`
member of a family). (ii) Resolve the junction census: classify the
`J_o`-collision groups and the `J_o` that are `p`-windows, then run the
matching with slip-position bookkeeping; the finite evidence is consistent
with the conclusion `(S-spectrum)`. (iii) Only then the `K = 1`
equation of `HIGH-ID`. (iv) `c = 3` not started.

**Branch and commit.** `research/506-s50-o3rotcls1-20261217`, based on
`origin/optimal-noisy` (`49d0716b`, merged to `c7b44983` before pushing); this note, its verifier and the O3 gap-map update are committed on
that branch (signed commits; `Co-authored-by` per AGENTS.md).

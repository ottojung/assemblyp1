# Independent audit of `x10-o3-rotcls1-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-17, PASS with repairs R-RC1-1 to
R-RC1-6.** The audited packet is [x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md)
(branch `research/506-s50-o3rotcls1-20261217`, tip `272df8ee`), with its
verifier [verify_506_x10_o3_rotcls1.py](verify_506_x10_o3_rotcls1.py) and the
O3 gap-map entry. This review was written on branch
`research/506-s50-o3rotcls1audit-20261217`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_rotcls1_audit.py](verify_506_x10_o3_rotcls1_audit.py),
written from scratch for this audit with no code shared with the packet
verifier (different word representation, different enumeration order,
different helper functions). Standard library only, exact integer
arithmetic, no randomness, no floating point in any decision. The default
run is `676542` checks in about `112` s; `--all-u-m 72 --all-u-spectrum-m 72`
repeats the rotation scan for **every** `u` (not only one representative per
rotation class), about `4` min. Peak memory is a few tens of MB (well under
`2 GB`).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma D-D (general lag-`d` defect identity, boundary form) | **PASS with repair** R-RC1-1; identity re-derived and checked |
| 2 | Theorem ROT-CLS-ZERO (`q \| m` subcase of ROT-CLS-(1)) | **PASS**: proof and all hypotheses correct, checked independently |
| 3 | `q ∤ m` case: marked open, examples, exact scan | **PASS with repair** R-RC1-2 (the scan enumerates one `u` per rotation class, not every instance; the audit's all-`u` scan verifies the conclusion to `m = 72`) |
| 4 | `(S-spectrum)`/`(BAD-FIBRE)` at `c = 2`: junction census, obstructions, finite searches | **PASS with repairs** R-RC1-3, R-RC1-4, R-RC1-6 |
| 5 | Scope: O3 OPEN, no leaf, no earlier theorem contradicted, failed approaches and next step | **PASS** |
| 6 | The packet verifier (`254011`/`720051` checks, non-vacuous) | **PASS with repair** R-RC1-5 and caveats |

AUDIT-STATUS: <<item 1 **PASS with repair** R-RC1-1 (Lemma D-D re-derived by hand: `b = Delta ++ e`, the index ranges `[0,d)`, `[d,m-d)`, `[m-d,m)` need `G >= d`, which the regime `G >= L > d` gives; the boundary term is `e_t (p_{t-r} - p_t)` on `t in [G-d,G)`; the `Delta^2 + 2 Delta p` telescoping and `2 sum e_t P_t = -sum e_t^2` from the anagram property are exact; independently checked for every `(m,L,d,u,k)` with `m <= 20`, every `u`, every `k` including `0`); item 2 **PASS** (Theorem ROT-CLS-ZERO re-derived: `q | m` gives `q | r` and `Delta = 0`; `2xy <= x^2 + y^2` gives `D_d <= 0`; equality forces `e_t = e_{t+d}`, `e = 0` on `[0,d)` and `[G-d,G)`, and propagation gives `e = 0`, i.e. `z = P`; conversely `z = P` makes `k` a period of the circular `P`, whose minimal period is `q`, so `q | k`; the `q = 1` vacuity and `q = 2` completeness remarks are correct; independently checked for every `q | m` instance with `m <= 26` and every `u`); item 3 **PASS with repair** R-RC1-2 (correctly OPEN; the three examples reproduced exactly: `D_6 = 0` and `D_2 = 1` at `m = 37, L = 31, d = 6, u = 010010, k = 2`, `D_20 = 0` at `m = 25`, `D_3 = 1` at `m = 20`; the scan reproduces `16458` instances and `218734` lag-valid rotations at `m <= 72`, `1024`/`18689` at `m <= 40`, `4328`/`75556` at `m <= 56`, with both `q`-orbit forms and proportional spectra; but it enumerates one representative `u` per rotation class and that reduction is not proved - it is false as an invariance statement at `m = 25`, `L = 21`, `d = 3` (`u = 001` has `{0,3,19}`, `u = 100` has `{0}`) - so the wording is narrowed; the audit's all-`u` scan (`97200` instances, `401416` lag-valid rotations, every `u`, `m <= 72`) finds no counterexample and no bad spectrum, with `3196` differing rotation classes); item 4 **PASS with repairs** R-RC1-3, R-RC1-4, R-RC1-6 (the census setup is exact: the `T` window multiset is `2` copies of the `w`-interior plus `2 {J_o}`, and the `S` multiset splits into good `p`-windows, `{K_o}`, `{K'_o}` and `z`-interior; `K_o` is the window at `m+d-o` only for `o <= d`, for `o > d` the same word crosses `m`; the `w`-`v` junction windows are `p`-windows; `J_1 = J_14` at `q = 5`, `u = 00101`, `r = 3` with offsets differing by `3 mod 5`; `J_4 = 00100` (not `00`) is a `p`-window at `q = 3`, `u = 001`, `r = 1`; `00011011` and `00100111` have equal letter counts and equal `n_11` at every lag but different `3`-mer multisets; the capped search to `m = 36` is `120` tested anagrams, all lag-valid and all spectrum-proportional, and "exhaustive" is narrowed to the cap `20000`); item 5 **PASS** (`O3` stays OPEN, no leaf upgraded, no earlier merged theorem contradicted: ROT-CLS-ZERO generalises the `r = 0` rigidity of ZERO-LAG without contradicting it, and the `m = 31` non-rotation lies outside its `q | m` hypothesis; the failed approaches and the recommended next step are correctly stated, `sum_t Delta_t = 0` verified, and the weighted-lag combination is explicitly a promising shape, not a result); item 6 **PASS with repair** R-RC1-5 and caveats (the packet verifier reruns `254011` checks in `10.2` s and `720051` checks with `--max-m 72 --spectrum-m 72` in `66.6` s; per-block counts `5404/58305/190163/2/6/10/121` reproduced; 9 of 12 meaningful mutations caught, not caught: a reduced `k` range in Block A, since the check count is printed but not asserted, and the `e_zero = (k % q == 0)` mutation, which is equivalent on the range because `z = P` iff `q | k` there); O3 stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the O3 entry of the gap map, the notes it
  builds on ([x10-o3-lagfib-506.md](x10-o3-lagfib-506.md) and its review,
  [x10-o3-rotcls-506.md](x10-o3-rotcls-506.md) and its review) and the
  imported statements at their audited scope (`C2-DEFECT`
  ([x10-o3-c2-506.md](x10-o3-c2-506.md) §1.2), `ZERO-LAG`
  ([x10-o3-step-506.md](x10-o3-step-506.md) §4.1), `LAG-FIBRE`/`LAG-TILE`
  ([x10-o3-lag-506.md](x10-o3-lag-506.md) §4.2), the `TWO-ARC-CLASS` normal
  form).
- Re-derived every proof step by hand (Lemma D-D term by term, the
  ROT-CLS-ZERO equality analysis, the `q | k` consequence).
- Wrote the independent verifier with its own conventions: tuples of `0/1`
  for the exact small-instance blocks, Python-integer bitmasks with an
  explicitly defined cyclic shift for the scan, Gosper enumeration for the
  anagrams, and a position-by-position window classification for the
  junction census.
- Reproduced the packet's scan counts, ran the packet verifier unchanged at
  both bounds, and mutation-tested it on copies in `/tmp` (the committed
  file was never modified).
- Ran the all-`u` scan (every `u`, not only representatives) because the
  packet's rotation reduction is an unproved symmetry.

## 2. Item 1: Lemma D-D (PASS with repair R-RC1-1)

**Re-derivation.** With `S = w + v + z`, `T = w + w`, `b = (v z) - w`, and
`b' = 0^m b` the difference on the circular word of length `2m`,
`D_s = n_11(S,s) - n_11(T,s) = sum_j b_j (w_{j-s} + w_{j+s}) + Q_s` with
`Q_s = sum_{j<m-s} b_j b_{j+s}` is exactly the audited `C2-DEFECT` (binary
alphabet, `S = X A`, `A` an anagram of `X`). At `s = d`:

- `j < d`: `w_{j-d} = w_{j+G} = p_{j+r}` and `w_{j+d} = p_j`, so the bracket is
  `Delta_j + 2 p_j`;
- `d <= j < m-d`: both indices stay in range, bracket `2 p_j`;
- `j >= m-d`: `w_{j+d-m} = p_{j-r}`, bracket `2 p_j + (p_{j-r} - p_j)`.

The middle range is well defined exactly because `d <= G`; in the regime
`G >= L` and `5m < 6L` one has `d <= m-L = h`, `d < L` and `G > 5d`, so
`d <= G` holds. The quadratic part is `sum_{j<d} Delta_j e_j` (from
`j < d`, `j+d < m`) plus `sum_{t<G-d} e_t e_{t+d}`; the tail `j >= m-d` has no
quadratic term. The remaining algebra,
`sum_{j<d}(Delta_j^2 + 2 Delta_j p_j) = sum_j (p_{j+r}^2 - p_j^2) = 0` and
`2 sum_t e_t P_t = -sum_t e_t^2`, is exact for binary words (`z` is a
permutation of `P`, so `sum z_t^2 = sum P_t^2`). No step uses more than
`C2-DEFECT`, `G >= d` and the anagram property.

**Independent check.** Block A tests every `(m,L,d,u,k)` with `m <= 20`,
every `u`, every `k in [0,G)` (including `k = 0`, which the packet verifier
skips) with tuples and direct double sums, not bitmasks. `5404` packet
checks and my block agree.

**Repair R-RC1-1 (notation).** Sec. 1 writes `w = u^q u[:r]` while `q` is
the minimal period of `u`: the length-`m` prefix is
`w = u^{floor(m/d)} u[:r]` (the verifier's `normal_form` computes `p[:m]`).
At `m = 37`, `d = 6`, `u = 010010`, `q = 3`, `r = 1`, `u^q u[:r]` has
length `19`, not `37`. The same typo is inherited from the earlier notes;
it is only notation and no proof uses the wrong reading.

## 3. Item 2: Theorem ROT-CLS-ZERO (PASS)

**Re-derivation.** If `q | m`, then `q | r` (as `q | d`) and `Delta = 0`
(`p` is `q`-periodic), so Lemma D-D gives
`D_d = -sum e_t^2 + sum_{t<G-d} e_t e_{t+d}`. By `2xy <= x^2 + y^2`,

```
sum_{t<G-d} e_t e_{t+d} <= (1/2)(sum_{t<G-d} e_t^2 + sum_{t<G-d} e_{t+d}^2)
                        <= sum_t e_t^2,
```

hence `D_d <= 0`. Equality requires `e_t = e_{t+d}` on `[0,G-d)`, `e = 0` on
`[G-d,G)` and `e = 0` on `[0,d)`; the step `t -> t-d` stays in `[0,G-d)` and
propagates `e_t = e_{t mod d} = 0` to every `t < G`, so `z = P`.

For the converse, `z = P` (i.e. `rot_k(P) = P`) means `k` is a period of the
circular word `P`. `P` is a length-`G` factor of `p`, `G >= L > q`, so `P`'s
minimal period is `q` (a length-`q` factor of `p` is a rotation of the
primitive period block, and any smaller period would extend to `p`). Periods
of the circular word are periods of `P^infty`, whose period set is closed
under gcd, so `q | k`. This is correct (the note's `G >= L` gives `G >= q`;
its phrasing "P contains a full period" is justified).

The `q = 1` vacuity (both exclusions never met) and the `q = 2` completeness
(if `G` is odd the two exclusions cannot both hold; if `G` is even, `m` is
even and the theorem applies) are correct. The stated open case
`q >= 3`, `q ∤ m`, `k mod q not in {0, G mod q}` is exactly the remaining one.

**Independent check.** Block B tests every `q | m` instance with `m <= 26`
and every `u`: `D_d <= 0`, `D_d = 0` iff `z = P`, `D_d < 0` when `q ∤ k`, and
`z = P` implies `q | k`; no failure.

**Hypotheses.** The theorem is stated in the normal form (Sec. 1), so it
carries `5m < 6L` and `G >= L` from the setting; `G >= L` is used (for
`G >= d` and for `G > q`), `5m < 6L` only through `d <= h` and `d < L`.
Binary alphabet: the identity is a binary statement (`C2-DEFECT`); the sign
argument works for any real `e`. The all-words fibre convention is **not**
used by the theorem (it is a purely combinatorial statement); it is used only
in the `C_506` discussion (DICHOTOMY). That is consistent with the note, whose
assumptions paragraph lists the convention globally.

## 4. Item 3: the `q ∤ m` case (PASS with repair R-RC1-2)

**Correctly marked open.** The note explicitly says OPEN in the verdict
table, Sec. 2.3 and the ledger, and does not claim a proof. The obstruction
is right: for `q ∤ r`, `Delta != 0` and the boundary terms of Lemma D-D have
no sign.

**The three examples (reproduced exactly).**

- `m = 37`, `L = 31`, `d = 6`, `u = 010010` (`q = 3`, `r = 1`, `G = 31`),
  `k = 2`: `D_6 = 0` with `q ∤ k` and `q ∤ (G-k)`, and `D_2 = 1` (not
  lag-valid).
- `m = 25`, `L = 21`, `d = 4`, `u = 1000` (`q = 4`), `k = 2`: `D_20 = 0`
  outside the `q`-orbit.
- `m = 20`, `L = 17`, `d = 3`, `u = 100`, `k = 16` (`q = 3`, `r = 2`):
  `D_3 = 1 > 0` - the sign can be positive, as claimed.

**The exact scan.** My independent scan reproduces every count: at `m <= 72`,
`16458` instances and `218734` lag-valid rotations (at `m <= 40`:
`1024`/`18689`, as in the lagfib note; at `m <= 56`: `4328`/`75556`; at
`m <= 48`: `2094`/`39050`), and every lag-valid rotation satisfies both
`q | k or q | (G-k)` and `q | min(k, G-k)`, and has
`spectrum_L(S) = spectrum_L(T) = 2 spectrum_L(w)`. The packet's per-block
count `C = 190163` at the default bounds is the arithmetic
`2*75556 + 39050 + 1`, and `656203` (hence `720051` overall) at `m = 72`.
No counterexample in the range.

**Repair R-RC1-2 (scope of the scan).** The scan enumerates one
representative `u` per rotation class (`u_representatives`), and neither the
note nor any imported note proves that the lag-valid set is invariant under
rotating `u`. It is not: at `m = 25`, `L = 21`, `d = 3`, `u = 001` has
lag-valid set `{0, 3, 19}` and `u = 100` has `{0}` (both are the same
rotation class; all their lag-valid rotations are still in the `q`-orbit and
spectrum-proportional). So `16458`/`218734` count representative instances,
not all instances, and the "every `G >= L` instance" wording is narrowed.

The audit's all-`u` scan (`--all-u-m 72 --all-u-spectrum-m 72`, every `u`,
`m <= 72`) closes the gap computationally: `97200` instances,
`401416` lag-valid rotations, **no** `q`-orbit violation (either form), **no**
bad spectrum, and `3196` rotation classes whose lag-valid set differs between
rotations. This verifies the note's conclusion for every instance up to
`m = 72`, but it is still finite evidence only.

## 5. Item 4: `(S-spectrum)`/`(BAD-FIBRE)` at `c = 2` (PASS with repairs R-RC1-3, R-RC1-4, R-RC1-6)

**Junction census setup.** For `ell = L-1`, the circular windows of
`T = w w` split exactly into `2` copies of the linear `p`-windows
`p_i..p_{i+ell-1}`, `i in [0,m-ell]`, plus `2` copies of
`J_o = p_{r-o..r-1} ++ p_{0..ell-1-o}`, `o = 1..ell-1` (the two junctions).
The windows of `S = w v z` split into good `p`-windows (interior `w`,
interior `v`, and crossing `m` when the window ends inside `v`), the
`K_o` family, the `K'_o` family, and `z`-interior windows. I checked this
position by position on every small instance (`m <= 12`, every `u`, `z = P`
and the reversed anagram): every family word equals the actual window, and
`{K_o}` and `{K'_o}` each have `ell-1` members.

**Repair R-RC1-6 (description of `K_o`).** `K_o` is the window starting at
`m+d-o` only for `o <= d` (the start lies in `v`). For `o > d` the start lies
in `w`; the word `p_{r-o..r-1} ++ z_{0..ell-o-1}` is still an actual window
(it crosses `m`), because `p` is `d`-periodic, but it is not "S's junction at
`m+d`". The multiset equation is unchanged; only the parenthetical is
corrected.

**The two obstructions (reproduced exactly).**

- `q = 5`, `u = 00101`, `r = 3`, `ell = 15`: `J_1 = J_14 =
  100101001010010`, and `14 - 1 = 13` is not a multiple of `5`. The slip
  offset is not determined by the word.
- `q = 3`, `u = 001`, `r = 1`, `ell = 5`: `J_4 = 00100`, which is the
  `p`-window `p_0..p_4`. **Repair R-RC1-3:** the note printed `J_4 = 00`;
  the word has length `ell = 5` and is `00100`.

**The failed naive gluing (reproduced).** `W1 = 00011011` and
`W2 = 00100111` have `4` ones each, equal `n_11` at every lag `s < 8`
(hence equal pair counts at every lag, since for a binary circular word
`n_10 = ones - n_11`, `n_01 = n_10`, `n_00 = N - n_11 - 2 n_10`), but different
`3`-mer multisets. So pairwise lag counts do not determine `(L-1)`-factor
multisets, as claimed.

**Finite searches.** The capped search for `33 <= m <= 36` with
`C(G, ones) <= 20000` reproduces `120` tested anagrams, all lag-valid and all
spectrum-proportional; no lag-valid bad-spectrum word exists in that range.
The spectrum scan of every lag-valid rotation is reproduced at `m <= 48`
(default) and `m <= 72` (extended, and for every `u` in the audit's all-`u`
run). **Repair R-RC1-4:** verdict item 5 called the search "exhaustive"; it
is exhaustive only over the capped anagram spaces. The cap is a real
restriction: at `m = 36`, `G >= 31` and anagram spaces around the middle
exceed `20000` massively, so most instances of `m = 33..36` are not searched.
The note already says "capped anagram spaces" in the verdict table item 7
and in the ledger; after the repair every occurrence is qualified.

## 6. Item 5: scope (PASS)

- **O3 stays OPEN, no leaf upgraded.** The note says so in the status line,
  the verdict table item 9 and the ledger; nothing in it would justify an
  upgrade (ROT-CLS-ZERO settles only the `q | m` subcase of a classification
  that is not itself a leaf closure, and `(S-spectrum)`/`(BAD-FIBRE)` stay
  open).
- **No earlier merged theorem contradicted.** ROT-CLS-ZERO is the
  `q | m` case of the `q`-orbit condition; for `r = 0` it gives the same
  rigidity `D_d = 0 => z = P` as the audited ZERO-LAG (which is stronger:
  it allows every anagram, not only rotations). The `m = 31` full-lag
  non-rotation has `q = 2`, `m = 31` odd, so `q ∤ m` and it lies outside the
  theorem. The lagfib DICHOTOMY, LAG-FIBRE and the rotcls refutations of
  `C2-ROT` in the normal form are untouched.
- **Imports at audited scope.** `C2-DEFECT` is used exactly as stated
  (binary, `S = X A`, `A` anagram of `X`, `0 <= s < m`); `LAG-FIBRE` only
  through DICHOTOMY (imported from the audited lagfib note);
  `TWO-ARC-CLASS`/`C2-FORM` only for the normal form. `ZERO-LAG` is not
  applied as a black box (its `r = 0` hypothesis is not assumed); it is only
  the proof pattern for the propagation, which the note says. `ROT-BQ`,
  `LIN`, `ROT-SHIFT`, `SLOT`, `MATCH`, `END-LAG`, `END-SPEC` and
  `C2-PREF-STRONG` are listed as imported but are not used in any proof of
  this note; that is not a scope violation, but the import list overstates
  what is used.
- **Failed approaches and next step.** (i) single fixed lag: refuted at
  `s = d` by `m = 37` and at `s = L-1` by `m = 25`, both reproduced;
  (ii) phase gluing from pairwise lags: refuted by the `3`-mer witness;
  (iii) naive junction matching: blocked by the two obstructions;
  (iv) `D_d` sign for general `q ∤ r`: refuted by the positive example. All
  four are correctly stated. The recommended next step (a weighted lag
  combination whose boundary terms cancel, `Delta` `q`-periodic with zero
  period sum, Lemma D-D as the `s = d` member of a family) is correctly
  labelled as a promising shape: `sum_{t<d} Delta_t = 0` holds by
  telescoping, and no weighted combination is proved.

## 7. Item 6: the packet verifier (PASS with repair R-RC1-5 and caveats)

**Rerun.** `python3 docs/research/verify_506_x10_o3_rotcls1.py` gives
`254011 checks`, `OK`, `10.2` s; with `--max-m 72 --spectrum-m 72` it gives
`720051 checks`, `OK`, `66.6` s. Per-block counts at the default bounds, read
from an instrumented copy in `/tmp`: `A 5404`, `B 58305`, `C 190163`, `D 2`,
`E 6`, `F 10`, `G 121`, matching the note.

**Do the checks test the stated claims?** Yes in content: Block A checks the
exact identity with independent direct sums; Block B the `q | m` trichotomy;
Block C the `q`-orbit forms and the spectrum; Block E the obstructions; F the
`m = 31`/`m = 13` witnesses; G the capped search. The independent verifier
re-derives the same claims by other means.

**Mutation tests** (edited copies in `/tmp`, never the committed file):

| mutation | caught? |
|---|---|
| Block A: flip the sign of `sum e_t e_{t+d}` | yes |
| Block A: drop the last boundary term | yes |
| Block A: shrink the `k` range to `{1}` | **no** (the check count is printed, not asserted) |
| Block B: `e_zero = (k % q == 0)` | **no** (equivalent on the range: `z = P` iff `q | k` there) |
| Block B: `D_d < 0` changed to `D_d > 0` | yes |
| Block C: lag range `1..L-2` instead of `1..L-1` | yes (via the spectrum check) |
| Block C: spectrum equality changed to inequality | yes |
| Block D: `q`-periodicity changed to `q+1` | yes |
| Block E: `J_1 == J_14` changed to `J_1 == J_13` | yes |
| Block F: `D_26 == 1` changed to `== 2` | yes |
| Block G: spectrum equality changed to inequality | yes |
| Block G: cap `20000` changed to `0` | yes (non-vacuity assertion) |

Two non-catches are explained, not defects of the mathematics: a range
reduction is invisible because the verifier prints but does not assert its
check count, and the `e_zero` mutation is an equivalent condition in the
`q | m` range.

**Repair R-RC1-5 (timings).** The note said "under `10` s" and "under a
minute"; on billy-dev the measured times are `10.2` s and `66.6` s. The
text is narrowed to "about `10` s" and "about a minute (`66.6` s measured)".

## 8. Repairs applied

All repairs are in [x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md), with a
dated repair note at the top:

- **R-RC1-1**: `w = u^q u[:r]` -> `w = u^{floor(m/d)} u[:r]` (`q` is the
  minimal period, not the exponent).
- **R-RC1-2**: the scan's "every `G >= L` instance" is narrowed to
  `(m,L,d)` with one representative `u` per rotation class; the
  non-invariance witness `m = 25`, `L = 21`, `d = 3` and the audit's all-`u`
  counts are recorded.
- **R-RC1-3**: `J_4 = 00` -> `J_4 = 00100`.
- **R-RC1-4**: "exhaustive search" to `m = 36` -> exhaustive over the capped
  anagram spaces.
- **R-RC1-5**: timings narrowed to the measured `10.2` s / `66.6` s.
- **R-RC1-6**: `K_o`'s parenthetical corrected for `o > d`.

No theorem, proof step or finite count is changed by any repair.

## 9. Ledger

**Question.** Packet #506/O3, gap-map leaf O3, exactly `eps = 1/20`, case
`c = 2`: audit [x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md) from scratch -
Lemma D-D, Theorem ROT-CLS-ZERO, the `q ∤ m` case and its exact scan, the
junction census at `c = 2` with its obstructions and finite searches, the
scope, and the packet verifier.

**Result.** All six items pass with repairs R-RC1-1 to R-RC1-6:
Lemma D-D and Theorem ROT-CLS-ZERO are re-derived and confirmed by an
independent exact verifier; the `q ∤ m` case is correctly open and its scan
counts are reproduced (`16458` instances, `218734` lag-valid rotations at
`m <= 72`), with the rotation-representative reduction narrowed (the audit's
all-`u` scan: `97200` instances, `401416` rotations, no counterexample, no
bad spectrum); the junction census setup is exact, both obstructions are
confirmed (`J_1 = J_14`; `J_4 = 00100` is a `p`-window, not `00`), the
pairwise non-determination witness is confirmed, and the capped search
reproduces `120` lag-valid words with no bad spectrum; the scope is correct
(`O3` OPEN, no leaf upgraded, no earlier theorem contradicted); the packet
verifier's `254011`/`720051` checks are reproduced and mostly
mutation-sensitive. **O3 stays OPEN; no leaf upgraded; milestone 2 not
complete.**

**Epistemic class.** Exact re-derivations (proofs) for Lemma D-D and
Theorem ROT-CLS-ZERO; exact finite computations for the scan, the searches
and the obstructions (complete for the stated ranges and caps, not proof
beyond them); no Lean, no general lower bound, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; the all-words fibre
convention only where `C_506` is invoked; `5m < 6L`; `G >= L`; binary
alphabet in the defect and finite sections; exact arithmetic.

**Evidence.** Secs. 2-7 and
[verify_506_x10_o3_rotcls1_audit.py](verify_506_x10_o3_rotcls1_audit.py)
(`676542` checks, `OK`, about `112` s at the default bounds, no code shared
with the packet verifier; `--all-u-m 72 --all-u-spectrum-m 72` for the
every-`u` scan).

**Failed approaches.** None of mine; the audited note's four failed
approaches are correct as recorded (single fixed lag, pairwise gluing,
naive junction matching, unsigned `D_d` for general `q ∤ r`). The
representative-`u` reduction is a failed symmetry assumption, corrected.

**Recommended next packet.** (i) Prove ROT-CLS-(1) for `q ∤ m` with a
weighted lag combination whose boundary terms cancel, or find a
counterexample (the exact scan says none up to `m = 72` for every `u`).
(ii) Resolve the junction census: classify the `J_o`-collision groups and
the `J_o` that are `p`-windows, then run the matching with slip-position
bookkeeping, now with the corrected `K_o` description. (iii) Only then
`HIGH-ID` at `K = 1`. (iv) `c = 3` not started.

**Branch and commit.** `research/506-s50-o3rotcls1audit-20261217`, based on
`origin/research/506-s50-o3rotcls1-20261217` (`272df8ee`) with
`origin/optimal-noisy` (`c7b44983`) merged; this review, the independent
verifier and the gap-map AUDIT-STATUS are committed on it (signed commit,
`Co-authored-by` per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-RC1-1 to R-RC1-6** (applied on this audit branch); every packet item passes after the repairs.

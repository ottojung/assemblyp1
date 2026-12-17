# Independent audit of `x10-o3-rotcls5-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-17, PASS with repairs R-O3R5-1 to
R-O3R5-6.** The audited packet is [x10-o3-rotcls5-506.md](x10-o3-rotcls5-506.md)
(branch `research/506-s50-o3rotcls5-20261217`, packet commit `73eec3c8`, branch
tip `0230a338`), with its verifier
[verify_506_x10_o3_rotcls5.py](verify_506_x10_o3_rotcls5.py) and the O3
gap-map update. This review was written on branch
`research/506-s50-o3rotcls5audit-20261217`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_rotcls5_audit.py](verify_506_x10_o3_rotcls5_audit.py),
written from scratch for this audit with no code shared with the packet
verifier: circular words are Python integers with bit `t` = letter `t`, the
defect is the *definitional* `n_11(S,s) - n_11(T,s)` of the two length-`2m`
circular words computed by bit rotation and popcount (the packet uses lists
and the `C2-DEFECT` formula), and the quadratic coefficients on `{0,1}^q` are
extracted by a subset Mobius inversion (the packet uses polarization
evaluations). Standard library only, exact integers (`Fraction` only for the
weights), no randomness, no floating point in any decision. Default run:
`3001480` checks in about `37` s; `--extended` (base scan to `q = 12`):
`15139391` checks in about `140` s. Peak memory `15` MB (measured), far below
`2 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | Lemma REM-FORM: the exact remainder formula for `D(G+q) - D(G) + cut_A` | **PASS with repair** R-O3R5-1: the transcription is right zone by zone, but the displayed `X_t` has the slip index `Delta_{t+k-rho}` instead of `Delta_{t+k-d} = Delta_{t+k}`; the lemma for `k <= G-d` is unaffected (`I` is empty there) |
| 2 | Theorem G-DIFF-POS: `D(G+q) - D(G) = -cut_A` for every binary `q`-periodic `p` and `k <= G-d` | **PASS**: proof re-derived line by line, no step uses a computed range; independently reproduced on `394560` mask instances including the boundaries `k = G-d`, `2d-1`, `2d`, `2d+1` |
| 3 | The range is exact: `m = 19` counterexample, minimality for `m < 19`, `q = 2` | **PASS with repairs** R-O3R5-2, R-O3R5-3, R-O3R5-4: the pinned counterexample reproduces definitionally; `D(25)` is `D(22)`; the `m < 19` scan is not in Block C but is supplied by the audit and finds none; `q = 2` counterexamples exist from `m = 25`, contrary to the note's sentence |
| 4 | Corollary C-IND (`C = D + (T-D0) cut_A` independent of `T` for `k <= G-d`) and its failure | **PASS with repair** R-O3R5-5: the corollary follows from item 2 and holds for every `p` on the scanned range; the reported failure values `-16`/`-18` are the rotcls4 weight correction, the note's form `C` is `+16`/`+18` |
| 5 | Corollary RED (`D_G = D_{G0} - (T-5D0) cut_A` for `k <= 4d+rho`) and the kernel containment for `T > 5D0` | **PASS with repair** R-O3R5-6: the telescoping and the kernel step are correct, and the result is honestly conditional on the finite base in the heading and the summary, but Sec. 4.3's bullets and verdict row 8 did not restate the base range `q <= 10` (`12`), `D0 <= 2` |
| 6 | The base case items labelled COMPUTED exact | **PASS**: fully reproduced with independent code for `q <= 12`, `D0 <= 2`, every `rho`, `k`, `p`; labelled COMPUTED, not proved, in the verdict table, Sec. 4.2 and the summary |
| 7 | Scope | **PASS**: `ROT-CLS-(1)` for `q ∤ m` stays OPEN, O3 stays OPEN, no leaf upgraded, no claim removed by an earlier audit reintroduced, no merged theorem contradicted, the gap-map update says no more than the note |
| 8 | The verifier: rerun, checks test the stated claims, not vacuous | **PASS with caveats**: rerun `2500096` / `14641846` checks, `OK`, per-block counts exactly as the note; `8` of `13` mutations caught, the `5` misses are reduced scan ranges (the counts are printed but never asserted) and the tautological `minperiod <= q` |

Mapping the note's own 10-row table: rows 1-2 are packet items 1-2 (row 1
PASS with R-O3R5-1, row 2 PASS); row 3 is item 3 (its FALSE verdict is
correct; PASS with R-O3R5-2..4); row 4 is item 4 (PASS with R-O3R5-5); row 5
(the `D0` statement, COMPUTED only) is reproduced in Block 6 and is PASS; row
6 is item 5 (PASS with R-O3R5-6); rows 7-8 are item 6 (row 7 PASS, row 8 PASS
with R-O3R5-6); rows 9-10 are item 7 (PASS).

AUDIT-STATUS: <<item 1 **PASS with repair** R-O3R5-1 (the transcription is re-derived zone by zone; the displayed `X_t` slip index `Delta_{t+k-rho}` is wrong, the correct one is `Delta_{t+k-d} = Delta_{t+k}`; the note-literal formula fails on `3656` of `33640` checked instances, the corrected one holds on all; Theorem G-DIFF-POS is unaffected since `I` is empty for `k <= G-d`); item 2 **PASS** (G-DIFF-POS re-derived line by line, no step uses a computed range; independently reproduced for `q <= 6`, `D0 <= 3`, `T in [5D0,5D0+3]`, every `k <= G-d`, every `p`: `394560` mask checks); item 3 **PASS with repairs** R-O3R5-2, R-O3R5-3, R-O3R5-4 (the pinned `m = 19` instance reproduces definitionally, `D = -8, -9`, `cut_A = 2`; the note's `D(25) = -9` is `D(22) = -9` (`D(25) = -11`); the minimality scan is not in Block C, the audit verifier scans every `m < 19` legal instance (`q = 2`, `d = 2`, `m = 13..18`, every `rho`, `T`, `k`, `p`; `75` forms) and finds no counterexample, so the claim stands; Block C never scans `q = 2`, and the audit finds `q = 2` counterexamples from `m = 25`: `q = 2`, `D0 = 2`, `rho = 1`, `T = 10`, `k = 19`, `p = 10` has `D(G+q)-D(G) = 0 != -2 = -cut_A`); item 4 **PASS with repair** R-O3R5-5 (C-IND follows from item 2 and holds as a form identity for every `p`, `q <= 6`; the reported `-16`/`-18` are the rotcls4 weight correction `w - (T-D0)A_k`, the note's own `C = D + (T-D0)cut_A` is `+16`/`+18`); item 5 **PASS with repair** R-O3R5-6 (RED telescopes correctly for `k <= 4d+rho`, the kernel step `cut_A = 0 => minperiod | gcd(q,k)` is right; Sec. 4.3's bullets do not restate the base scan's `q <= 10/12`, `D0 <= 2` range); item 6 **PASS** (the base scans are labelled COMPUTED exact, not proved, and reproduce in full for `q <= 12` with independent code: no positive value, no off-orbit zero at `minperiod = q`); item 7 **PASS** (`ROT-CLS-(1)` for `q ∤ m` and O3 stay OPEN, no leaf upgraded, no earlier claim reintroduced, no merged theorem contradicted); item 8 **PASS with caveats** (packet verifier rerun: `2500096` checks default, `14641846` with `--extended`, `OK`; `8` of `13` mutations caught, the `5` misses are reduced scan ranges (counts printed but not asserted) and the tautological `minperiod <= q`); O3 stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the scope lock, the O3 entry of the gap
  map, and the `c = 2` chain at its repaired scope:
  [x10-o3-rotcls4-506.md](x10-o3-rotcls4-506.md) and its review (R-O3R4-1..7),
  [x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md) and its review
  (R-O3RC3-1..6), [x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md) and its
  review (R-O3RC2-1..5), and the rotcls/rotcls1/lagfib audits through their
  gap-map AUDIT-STATUS entries. The repairs stay in force: connectivity only
  for non-orbit `k`, thresholds as first occurrences, the zone step holding
  only in sum, the kernel lag `G-d`.
- Re-derived every proof step of Secs. 2.1-2.3 and Secs. 3-4 by hand,
  including every interval boundary (`k = d`, `k = 2d`, `k = G-d`, the
  indicator `t >= d-k`, the empty `I`).
- Wrote the independent verifier with a different representation
  (bit words), a different defect definition (the definitional `n_11`
  count) and a different coefficient extraction (Mobius inversion), then
  ran it at both bounds.
- Reran the packet verifier unchanged at both bounds and mutation-tested
  copies in `/tmp/opencode/mut` (the committed file was never modified).
- Checked every row of the packet's 10-row verdict table against my own
  computations, and the scope statements against the earlier audits.

## 2. Item 1: Lemma REM-FORM (PASS with repair R-O3R5-1)

**The transcription, zone by zone.**

- `R1`, `R5` (`Delta R1 = Delta R5 = 0`): `e'_{x+q} = e_x` for every `x`,
  because both the indicator `[x >= G-k]` and `f_k` shift by `q`. The `R1`
  range `j < d` and the `R5` range (exactly `2d` terms, `[G-2d, G)`) are whole
  numbers of `q`-periods since `q | d`. Correct.
- `R2`: `e'_t - e_t = [t in I] Delta_{t+k-rho}` with
  `I = [G-k, G+q-k) ∩ [0, d)`. Correct (the indicator difference is `+1` on
  `I`).
- `R3`: `e'_{G+q-d+t} = e_{G-d+t}` (the shift by `q` changes neither `f_k`
  nor the indicator `[t >= d-k]`), so
  `Delta R3 = sum_{t in I} Delta_{t+k-rho} e_{G-d+t}`. Correct. Next,
  `e_{G-d+t} = f_k(G-d+t) - [t >= d-k] Delta_{G-d+t+k-rho}`, and
  `f_k(G-d+t) = p_{t+rho+k} - p_{t+rho}` while
  `Delta_{G-d+t+k-rho} = Delta_{t+k}` (since `G-d ≡ rho`). So
  `e_{G-d+t} = p_{t+rho+k} - p_{t+rho} - [t >= d-k] Delta_{t+k}`, and
  `Delta R2 + Delta R3 = sum_I Delta_{t+k-rho} (p_t + p_{t+rho+k} -
  [t >= d-k] Delta_{t+k})`: the note's `X_t` is right in its first two terms
  but has `Delta_{t+k-rho}` in the last. **R-O3R5-1**.
- `R4`: `Delta R4 = 2 sum_{M1} e'_t p_{t+d} - 2 sum_{M0} e_t p_{t+d}` with
  `e'_t = f_k(t) - Delta_{t+k-rho}` on `M1` and `e_t = f_k(t) - Delta_{t+k-rho}`
  on `M0`. For `k <= G-d` (the lemma's range) `M1 = M0 + q` exactly, so the
  `f_k` sums differ by the added block `[G-2d, G+q-2d)`, a whole period, whose
  sum is `2(S_k - |p|) = -cut_A`; the slip terms give
  `-2 sum_{M1} Delta p + 2 sum_{M0} Delta p`. Correct.

**Exact checks.** With the corrected index the formula equals
`D(G+q) - D(G) + cut_A` on all `33640` checked instances (`q <= 5`,
`D0 <= 2`, every `rho`, `T in {5D0, 5D0+1}`, every `k in [1,G)`, every `p`);
with the note's literal `X_t` it fails on `3656` of them, all at `k > G-d`
(e.g. `q = 2`, `D0 = 1`, `rho = 1`, `T = 5`, `k = 10`, `p = 10`). For
`k <= G-d` the `I` sum is empty and the two versions coincide, so the lemma
as stated (and Theorem G-DIFF-POS, which never evaluates `X_t`) is
unaffected. Note the packet verifier's own implementation already uses
`Delta(t+k-d)`, which is why its Block A passes while the displayed formula
would not; the zone identity itself (the imported basis) is reproduced
exactly on `9736` instances.

## 3. Item 2: Theorem G-DIFF-POS (PASS)

**The proof, line by line.**

- `m > 6d` and `k <= G-d` give `G-k >= d`, so `I ⊂ [0,d)` is empty.
- `G+q-k >= q+d > d`, so `M1 = [G+q-k, G+q-2d)` and `M0 = [G-k, G-2d)`.
- If `k < 2d` both `M` ranges are empty and `Rem = 0`.
- If `k >= 2d`, write `t = G+q-k+i` on `M1` and `t = G-k+i` on `M0`,
  `i in [0, k-2d)` (both lengths are `k-2d`). Then `t+k-rho ≡ i-rho` and
  `t+d ≡ i-k` modulo `q` in both sums (using `G ≡ rho`, `d ≡ 0`), and
  `Delta`, `p` are `q`-periodic, so the summands agree term by term and the
  two sums cancel.

Every step is an inequality or a periodicity statement; none uses a computed
range. The hypothesis `k <= G-d` is used exactly once (to make `I` empty and
`M1 = M0 + q`). The theorem is stated for `q >= 2`; `q = 1` is trivial (a
constant `p` has `D = 0` and `cut_A = 0`) and is not claimed. Independently
reproduced for `q <= 6`, `D0 <= 3`, `T in [5D0, 5D0+3]`, every `k <= G-d`
and every `p` (`394560` mask checks), including `k = G-d`, `2d-1`, `2d`,
`2d+1`.

## 4. Item 3: the exactness of the range (PASS with repairs R-O3R5-2..4)

- **The pinned counterexample.** `m = 19`, `d = 3`, `q = 3`, `k = 14`,
  `p = 010`: the definitional count gives `D(19) = -8`, and at `G+q` (i.e.
  `m = 22`) `D(22) = -9`, with `cut_A = 2`. Reproduced exactly. The note's
  `D(25) = -9` is wrong as a label: `m = G+q+d = 22`, and `D(25) = -11`
  (**R-O3R5-2**). The instance is legal: `5m = 95 < 96 = 6L`, `m > 6d`,
  `G = 16 >= L`, `h = 3 = d`.
- **Minimality.** No counterexample exists with `m < 19`. But Block C does
  not contain that scan (it only checks the pinned value and per-instance
  failures), so the note's parenthetical was unsupported (**R-O3R5-3**).
  The audit verifier's Block 5 scans every legal instance with `m < 19` -
  necessarily `q = 2`, `d = 2`, `m in [13,18]`, every `rho`, `T`, every `k`
  and every `p`, `75` forms - and finds none, so the claim itself stands.
- **Per instance.** For every `q in [3,4]`, `D0 in [1,2]`, `rho != 0`,
  `T in {5D0, 5D0+1}` some `k > G-d` and some `p` fail: reproduced for all
  `20` instances.
- **`q = 2`.** Block C never scans `q = 2`, and the audit finds counterexamples
  from `m = 25` on: `q = 2`, `D0 = 2`, `rho = 1`, `T = 10`, `k = 19`,
  `p = 10` has `D(G+q) - D(G) = 0 != -2 = -cut_A` (**R-O3R5-4**; `m = 25` is
  the first).
- **No contradiction with rotcls4.** Its scanned range `k in [1,3q)` lies in
  `[1,G-d]` because `G-d > 4d >= 4q > 3q`. Correct.

## 5. Item 4: Corollary C-IND (PASS with repair R-O3R5-5)

From Theorem G-DIFF-POS, `C(G+q) = D(G+q) + (T+1-D0) cut_A
= D(G) - cut_A + (T+1-D0) cut_A = C(G)`, so the corollary follows. Checked as
a form identity for every `p` on the scanned range (`q <= 6`, `D0 <= 2`,
`T in {5D0, 5D0+1}`, every `k <= G-d`; Block 6, `87588` checks including the
pinned failure and the `D0` regressions). The failure is reproduced:
`q = 2`, `D0 = 2`, `rho = 1`, `k = 19`: the form `C` is `16` at `G = 21`
(`T = 10`, `m = 25`) and `18` at `G = 27` (`T = 13`, `m = 31`), with
`k = 19 > G-d = 17` at the first. The note's `-16`/`-18` are the rotcls4
weight correction `C_w = w - (T-D0) A_k = -C`; the note's own definition
`C := D + (T-D0) cut_A` is the form, so the values and the sentence
`w = (T-D0) A_k + C` are corrected to `w = (T-D0) A_k - C`
(**R-O3R5-5**). The `D0` regressions reproduce: at `q = 3`, `rho = 1`,
`k = 5`, `C_w = (1/2,1/2,-3/2)` at `D0 = 1` (`G = 31`) but
`(-1/2,1/2,-3/2)` at `D0 = 2` (`G = 46`); at `q = 2`, `rho = 1`, `k = 1 < q`
both `D0` give `C_w = 0` on the single edge. At `rho = 0` the form is
identically `0` (SLIP-ZERO).

## 6. Item 5: Corollary RED and the conditional kernel containment (PASS with repair R-O3R5-6)

- **RED.** Summing `D(G+q) - D(G) = -cut_A` from `G0 = 5d + rho` to `G`
  telescopes to `D_G = D_{G0} - (T-5D0) cut_A`; the hypothesis `k <= G-d`
  holds at every intermediate `G >= G0` because `k <= G0 - d`, and
  `m = G+d >= 6d + rho > 6d` at every intermediate instance. Reproduced for
  every `p` at `T = 5D0+1, 5D0+2` (Block 7; the kernel-step checks are in the
  same block). `rho = 0` is the
  SLIP-ZERO case, as the note says.
- **The kernel step.** `cut_A(p) = 0` iff `p_c = p_{c+k}` for all `c` iff `k`
  is a period of the circular word iff `minperiod(p) | gcd(q,k)`. Checked
  exhaustively for `q <= 8`, every `k`, every `p`. For `k mod q != 0`,
  `gcd(q,k) < q`, so `minperiod(p) < q`. Correct.
- **The base range covers what is used.** The base scan runs over `k in
  [1,G0)`, which contains `[1, 4d+rho] = [1, G0-d]`, and over every `p`;
  the same `k` is used at the base and at `G` in RED. So the logical step is
  sound - but only for the scanned `q <= 10` (`q <= 12` extended),
  `D0 <= 2`.
- **Labelling.** The section heading says "Combining Sec. 4.1 with the base
  scan (so: PROVED from a finite computed base)" and the summary says
  "Reduction PROVED, base case NOT proved", which is honest. But the two
  bullets of Sec. 4.3 and verdict row 8 stated the conclusions without the
  base range, and row 8 said "PROVED from 6 and 7" where 7 is COMPUTED.
  Narrowed in place (**R-O3R5-6**).

## 7. Item 6: the base scans (PASS)

The base-family statements (`T = 5 D0`: `D_{G0}(p) <= 0` on the binary cube,
and `D_{G0}(p) = 0` implies `minperiod(p) < q` for non-orbit `k`) are
labelled **COMPUTED exact, not proved** in verdict rows 7 and 8, in Sec. 4.2
("finite evidence, not a proof") and in the summary ("base case NOT proved").
I reproduced them in full with independent code: `q <= 10` (`q <= 12` with
`--extended`), `D0 <= 2`, every `rho in [1,q)`, every `k in [1,G0)`, every
binary `q`-periodic `p` (`5190` forms default, `9020` extended): no positive
value and no zero at `minperiod(p) = q` for a non-orbit `k`. This is finite
evidence only, as labelled.

## 8. Item 7: scope (PASS)

- `ROT-CLS-(1)` for `q ∤ m` is stated OPEN in the verdict table (row 9), the
  ledger and the gap map; O3 stays OPEN; no leaf is upgraded; milestone 2 is
  not claimed.
- The repaired statements of earlier audits are used as repaired: the zone
  identity at its audited scope (R-O3RC3-3), the kernel lag `G-d`
  (R-O3RC3-6), `C`'s `D0`-independence only for `k < q` (R-O3R4-1),
  first-occurrence thresholds (R-O3RC3-2, the minimality claim is an exact
  first occurrence). The note does not use `E-ID`, `Q-BLOCK`, the no-kernel
  elimination, connectivity or the `T`-propagation of rotcls4.
- No merged theorem is contradicted: `ROT-CLS-ZERO` is untouched (`q | m`),
  `SLIP-ZERO` is used consistently, and the rotcls4 COMPUTED identity is
  correctly described as narrowed, not contradicted.
- The O3 gap-map update repeats the note's summary (including the conditional phrasing of the reduction) and adds no claim beyond it.

## 9. Item 8: the packet verifier (PASS with caveats)

- Rerun unchanged: `2500096` checks, `OK`, `30.2` s (default);
  `14641846` checks, `OK`, `227.2` s (`--extended`). Per-block default:
  `A=803 B=2220 C=21 D=1319 E=5190 F=4 G=720`, exactly the note's counts;
  extended `E=9020`. The note's timings (`72` s, `7m41s`) are higher than
  measured here; timings are load-dependent and no claim depends on them.
- The checks are exact and complete for their ranges (every `p` is
  enumerated; exact rationals).
- Mutation tests (copies in `/tmp/opencode/mut`, never the committed file):

| Mutation | Caught? |
|---|---|
| A: sign of the `M1` sum flipped | yes |
| A: `X` first term `t+rho+k` to `t+rho` | yes |
| A: `k` range `[1,G)` to `[1,G-d]` | **no** (count `2498531` printed, not asserted) |
| B: sign of the identity flipped | yes |
| B: `k` range `G-d+1` to `G-d` | **no** (count `2498604` printed, not asserted) |
| C: pinned `D1 = -8` to `-7` | yes |
| D: weight coefficient `T-D0` to `T` | yes |
| E: sign `<= 0` to `< 0` | yes |
| E: kernel period `< q` to `<= q` | **no** (tautological; always true) |
| F: kernel list loses a word | yes |
| G: coefficient `T-D0` to `T-D0+1` | yes |
| main: E `D0` bound `2` to `1` | **no** (count `914314` printed, not asserted) |
| main: B `T` range `2` to `1` | **no** (count `2480000` printed, not asserted) |

`8` of `13` caught. The `4` misses from reduced ranges are the known weakness
`EXPECTED = {}` (the counts are printed but never asserted); the `minperiod
<= q` miss is a one-sided guard that is always true. The remaining checks are
non-vacuous. The note's Block A claim "every `k`" is accurate for the verifier
(the verifier checks `k in [1,G)`) but describes the corrected `X_t` (item 1).

## 10. Repairs applied

- **R-O3R5-1** (Sec. 2.1, `X_t`): the slip index is `Delta_{t+k-d}`
  (`= Delta_{t+k}`), not `Delta_{t+k-rho}`; with it the formula is exact on
  the scanned range for every `k`, without it `3656` of `33640` instances
  fail. The lemma for `k <= G-d` is unaffected.
- **R-O3R5-2** (Sec. 2.4): `D(25) = -9` is corrected to `D(22) = -9`
  (`m = G+q+d = 22`; `D(25) = -11`).
- **R-O3R5-3** (Sec. 2.4): the minimality parenthetical no longer attributes
  the `m < 19` scan to Block C; the complete scan (`75` forms) is in
  [verify_506_x10_o3_rotcls5_audit.py](verify_506_x10_o3_rotcls5_audit.py)
  Block 5 and finds no counterexample.
- **R-O3R5-4** (Sec. 2.4): "no counterexample is known for `q = 2`" is
  replaced by the pinned `q = 2` counterexample at `m = 25` (the first).
- **R-O3R5-5** (Sec. 3.1, verdict row 4): the failure values are given in
  the note's own convention (`C = 16, 18`) with the rotcls4 weight
  correction (`-16, -18`); `w = (T-D0) A_k + C` is corrected to
  `w = (T-D0) A_k - C`.
- **R-O3R5-6** (Sec. 4.3, verdict row 8, summary bullet, ledger): the
  consequences are stated for the base scan's range `q <= 10` (`q <= 12`
  extended), `D0 <= 2`, and the kernel containment is marked conditional on
  the base scan.
- The O3 gap-map entry gains this audit's paragraph and AUDIT-STATUS.

No theorem, proof step or finite count changes otherwise.

## 11. Ledger

**Question.** Is the O3-rotcls5 packet (`x10-o3-rotcls5-506.md`, its verifier,
the O3 gap-map update) correct at its stated scope: the slip transcription
(Lemma REM-FORM), the `G`-difference identity for `k <= G-d`
(Theorem G-DIFF-POS), the exactness of that range, the `T`-independence of
`C`, the reduction to the base family, the base scans, and the scope?

**Result.** All eight packet items pass; six need repairs (R-O3R5-1 to
R-O3R5-6). Theorem G-DIFF-POS is correct with a complete proof and is
reproduced independently; the correction form is `T`-independent in its
range; the range is exact with the pinned `m = 19` counterexample as the
first; the reduction telescopes correctly and the kernel step is right; the
base scans are COMPUTED only and reproduce in full for `q <= 12`. The
repairs are: the `X_t` slip index, the `D(22)` label, the unsupported
minimality parenthetical, the `q = 2` sentence, the sign convention of `C`'s
failure values, and the missing base range on the reduction's consequences.
No mathematical claim is weakened except where the note's wording was
broader than its scan.

**Epistemic class.** Independent audit by a different agent with a
from-scratch exact verifier; analytical re-derivation of the slip
transcription and of Theorem G-DIFF-POS; exact finite computation for the
counterexamples and the base family (complete for the stated ranges, not
proof beyond them). Not Lean-checked.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; binary alphabet in
the defect and finite sections; `5m < 6L`; `G >= L` (`h >= d`, `m > 6d`) in
the two-arc sections; exact arithmetic; `p` ranges over every binary
`q`-periodic word.

**Evidence.** [verify_506_x10_o3_rotcls5_audit.py](verify_506_x10_o3_rotcls5_audit.py)
(`3001480` checks default, `15139391` with `--extended`, `OK`), the packet
verifier rerun (`2500096` / `14641846` checks, `OK`), the mutation table of
Sec. 9, and the repaired notes of the `c = 2` chain.

**Failed approaches.** (i) The note's literal `X_t` slip index: refuted
exactly. (ii) `D(25)` as the second counterexample value: `m = 22` is the
right instance. (iii) `q = 2` as a case with no known counterexample:
refuted at `m = 25`. (iv) The base case as a theorem: still not proved; the
scan supports it only for the stated finite range.

**Recommended next packet.** (i) The base case `T = 5 D0` at `k <= 4d+rho`:
prove `D_{G0}(p) <= 0` on the binary cube, or find a counterexample at
`minperiod(p) = q`. (ii) The range `k > G-d`: normalise differently, e.g. at
fixed `G-k`. (iii) Alternatively `E-ID` for binary anagrams and the E-system
forces the `q`-orbit. (iv) Only then `h >= 2d` and `c = 3`.

**Branch and commit.** `research/506-s50-o3rotcls5audit-20261217`, based on
`research/506-s50-o3rotcls5-20261217` (`0230a338`, packet `73eec3c8`) with
`origin/optimal-noisy` merged; this review, the audit verifier, the repaired
note and the O3 gap-map audit update are committed there (signed commit,
`Co-authored-by` per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3R5-1 to R-O3R5-6 (applied on this review branch); O3 stays OPEN.**

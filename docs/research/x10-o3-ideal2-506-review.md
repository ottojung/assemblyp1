# Independent audit of `x10-o3-ideal2-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-21, PASS with repairs R-O3ID2-1 to
R-O3ID2-4 and verifier caveats R-O3ID2-V1..V2.** The audited packet is
[x10-o3-ideal2-506.md](x10-o3-ideal2-506.md) (branch
`origin/research/506-s50-o3ideal2-20261221`, tip `0e90f391`, packet commits
`e41033e5` and `0e90f391`) with its verifier
[verify_506_x10_o3_ideal2.py](verify_506_x10_o3_ideal2.py) and the O3
gap-map update. This review was written on
`research/506-s50-o3ideal2audit-20261221`, based on the packet branch with
`origin/optimal-noisy` (`86c20c2c`) merged in. Issue #506, milestone 2,
exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The chain this packet builds on was previously audited:
[x10-o3-ideal-506.md](x10-o3-ideal-506.md) (R-O3ID-1..3),
[x10-o3-ed-506.md](x10-o3-ed-506.md) (R-O3ED-1..4, caveats R-O3ED-5..6),
[x10-o3-period-506.md](x10-o3-period-506.md) (R-O3PR-1..4),
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) (R-O3FS-1..6),
[x10-o3-idcut-506.md](x10-o3-idcut-506.md) (R-O3IC-1..3),
[x10-o3-sym-506.md](x10-o3-sym-506.md) (R-O3SY-1..2),
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) (R-O3SB-1..6),
[x10-o3-short-506.md](x10-o3-short-506.md) (R-O3SH-1..3),
[x10-o3-zglocus-506.md](x10-o3-zglocus-506.md) (R-O3ZG-1..4) and the earlier
O3 notes with their reviews. **All repairs stay in force.**

The independent verifier is
[verify_506_x10_o3_ideal2_audit.py](verify_506_x10_o3_ideal2_audit.py),
written **from scratch for this audit with no code shared with the packet
verifier**: explicit list-based words, the ordered 11-pair count as a
pair-difference loop over the lists (the definitional engine), a separate
popcount bit engine, exact `Fraction` certificate evaluation, and exact
rational elimination in the Möbius coefficient space over the complete cube.
Standard library only, exact integers and Fractions, no randomness, no
floating point in any decision. Measured on `billy-dev`: default `OK` in
about `25`-`30` s, `--deep` `OK` in about `2` min, `--mutate` in about `23` s
with `15/15` packet mutations caught, peak RSS `23.5` MB, far below `1.5` GB
and the `20`-minute budget.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The exact certificate or refutation at `(10,2,10,62,57)`; every polynomial identity independently expanded; instance parameters exact | **PASS** (no repair) |
| 2 | The general `K = G-k` argument: does `E`-zero on the `g_1`-periodic stratum force `b = 0`? Statement and proof line by line, or exact refutation | **PASS with repairs** R-O3ID2-1, R-O3ID2-4 (not settled, correctly recorded OPEN; the reformulation is exact after the `g_12` repair, the trivial cases and the `g_1 = q` reduction are correct, the `K`-band paragraph needs the range repair) |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part with own code | **PASS** (all three modes rerun; every pin independently reproduced, including the whole `q <= 9` deep scan) |
| 4 | Imports at audited scope in repaired form; no removed claim reintroduced | **PASS** (the `ID-CUT` conflict is handled conservatively and the proof does not rely on either reading) |
| 5 | Failed approaches recorded, not used | **PASS** |
| 6 | Scope: O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom, `sorry` or `admit` | **PASS** |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing, non-vacuous; at least 10 further mutations | **PASS with caveats** R-O3ID2-V1..V2 (structure sound; `15` further mutations all caught; two coverage remarks) |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS** (with R-O3ID2-2 recorded; this `AUDIT-STATUS` is appended) |

AUDIT-STATUS: <<Independent audit `o3ideal2audit-20261221` (2026-12-21), [x10-o3-ideal2-506-review.md](x10-o3-ideal2-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_ideal2_audit.py](verify_506_x10_o3_ideal2_audit.py), no shared code, `OK` default about `25`-`30` s, `--deep` `OK` about `2` min, `15/15` packet mutations caught, peak `23.5` MB, under `1.5` GB and `20` min): overall **PASS with repairs** (R-O3ID2-1 to R-O3ID2-4, caveats R-O3ID2-V1..V2; `O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete): item 1 **PASS** (the `303`-term certificate `cut_1 = sum_s g_s E_s` is re-expanded exactly at all `1024` binary `p` by an independent engine and again through the definitional `C2-DEFECT` formula; every published statistic is reproduced -- `11` values of `s`, per-`s` counts `56,55,54,53,33,35,6,4,1,5,1`, degrees `10/66/227`, height `27`, digest pinned; the representative `g_7` is exact; degree `0` fails with rank `11` and `cut_5` in the span, degree `<= 1` fails with `561` columns and rank `110`; the instance arithmetic `G = m-d`, `rho = G mod q`, `q | d`, `5m < 6L`, `G > 5d`, `g_1 = 1`, `g_2 = 5`, `g_12 = 1` is exact); item 2 **PASS with repairs** R-O3ID2-1, R-O3ID2-4 (the question is correctly recorded OPEN: the reformulation is `Z_L ∩ locus(g_1) ⊆ locus(g_12)`, not `locus(g_2)`; on the stratum they agree since `minperiod | g_1`; the trivial cases, the `g_1 = q` reduction to the `q | k` case of `Z-G-LOCUS` and the no-limit-form argument are re-derived; the count of constraining forms is `max(0,min(k-1,G-q-1))`, not always `k-1`, and at the instance all `51` forms are in the `K` band); item 3 **PASS** (packet verifier rerun: default `OK` `32.7` s, `--deep` `OK` `138` s, `--mutate` `OK` `8/8` `23.4` s; the independent verifier reproduces every pin: `124928` engine checks, `52224` `C2-DEFECT` checks (all `s`, not `4` probes), `1024` certificate evaluations twice, `303` terms, the `32`-word stratum, ranks `11`/`110`, and the stratum scan `8259/105072/32562/0` default and `16908/514944/100158/0` deep with `0` PERIOD-WINDOW mismatches); item 4 **PASS** (every import is at its audited scope -- `TWO-ARC-CLASS` R-TWOARC-1..5, `C2-FORM`/`C2-DEFECT` R-O3RC2-1, Lemma E-FIX, `D-ZERO` as the full `D`-system R-O3SY-1, `LOCUS-ZERO`, `REFL` bijection only R-O3SH-2, the conditional `SYM-RED`, `IDEAL-EQUIV`/`EQUIV-ROUTE` R-O3ZG-1..4, `PERIOD-WINDOW` R-O3ED, `LIMIT-FORM` R-O3PR-2 -- and `ID-CUT` is treated as a CONJECTURE, used nowhere, with the disagreement between R-O3ID-1 and R-O3PR-2 explicitly not relied on; no removed claim is reintroduced); item 5 **PASS** (the seven recorded failed approaches are in repaired form and none is used or retried); item 6 **PASS** (`O3`/`E16` OPEN, no leaf, milestone 2 not complete, exactly `eps = 1/20`, no Lean, axiom, `sorry` or `admit`, `c = 3` not started); item 7 **PASS with caveats** R-O3ID2-V1..V2 (the packet verifier's pins are literal and asserted, failures are fatal through `check`/`main`, there is no text parsing and the checks are non-vacuous; `15` further mutations of the packet, including statement-level ones, are all caught; but the Block B `D`-system loop is `s = 1..M-1` and omits the decisive `s = M` (the pinned count is nevertheless correct: the audit's full system also gives `{0,1023}`), and `--mutate` only prints the caught count without asserting it); item 8 **PASS** (the O3 paragraph reproduces the figures, is labelled `UNAUDITED`, upgrades no label -- `O3` and `E16` stay OPEN -- and its `g_12` reformulation is the correct one; this `AUDIT-STATUS` is appended); `O3` stays **OPEN**>>

## 1. Method

- Read the scope lock, the O3 and E16 entries of the gap map with all their
  `AUDIT-STATUS` paragraphs, the packet note and verifier, and the `c = 2`
  chain in repaired form: `ideal`, `ed`, `period`, `forceshort`, `idcut`,
  `sym`, `s0bound`, `short`, `s0`, `zglocus`, `limit`, `mind`, `dindfix`,
  `force`, `limitz`, `revz`, `ring`, `span`, `eid`, `c2`, `twoarc`, `words`,
  `rot`, `rotcls` chain and their reviews.
- Re-derived every statement of the note from its definitions: the instance
  arithmetic, `C2-DEFECT`, the certificate identity, the two minimality
  statements, `E_12 = -cut_5`, the `32`-word five-periodic check, the
  `Claim S` reformulation and its trivial cases, the `g_1 = q` reduction and
  the `K`-band paragraph.
- Wrote the independent verifier above and reproduced every finite count,
  default and `--deep`, plus the `k <-> G-k` instance check at `G-k = 5`.
- Reran the packet verifier in all three modes and ran `15` further
  mutations of it.

## 2. Item 1: the instance and the exact certificate (PASS)

### 2.1 Instance parameters

The note's instance line is exact:

```
(q,rho,d,G,k,L) = (10,2,10,62,57,62),  m = G+d = 72,
rho = G mod q = 2,  D0 = d/q = 1,  K = G-k = 5,
g_1 = gcd(10,57) = 1,  g_2 = gcd(10,5) = 5,  g_12 = gcd(1,5) = 1.
```

Also `5m = 360 < 372 = 6L`, `G = 62 > 50 = 5d`, `q | d`, `k = 57` and
`G-k = 5` are both non-orbit for `q = 10`, and `cut_{g_12} = cut_1`. The
instance is a legitimate `c = 2` O3 instance (there are words of minimal
period `10`), and the verifier's quantification over all `1024` binary `p`
is stronger than the minimal-period set.

### 2.2 Two independent engines

My audit engine builds `w`, `v`, `z`, `S = w+v+z`, `T = w+w` as explicit
lists; `z_t = P_{(t+k) mod G}`; `n_11` is counted by enumerating ordered pairs
of `1`-positions and binning `(c-a) mod 2m`. It agrees with a separate
popcount engine `(x & rotate(x,s)).bit_count()` at all `124928` checks
(`1024` words times `61` lags times `S`/`T`), `0` failures.

The definitional `C2-DEFECT` formula

```
D_s = sum_{j<m} b_j (w_{j-s} + w_{j+s}) + sum_{j<m-s} b_j b_{j+s},
b = (v z) - w,
```

with `w` circular and the quadratic sum non-cyclic, agrees with the bit
engine at every `s in [1,51]` and every `p`: `52224` checks, `0` failures
(the packet checks `4` probes only, `4096` checks).

### 2.3 The certificate

The `CERT` table is read as data from the packet verifier (`ast` literal) and
its canonical digest is pinned in the audit verifier
(`22730a06...aad4b5`). Every published statistic is reproduced:

- `303` terms at `11` values `s in {1,...,7,48,49,50,51}`;
- per-`s` counts `56,55,54,53,33,35,6 | 4,1,5,1`;
- multiplier degrees `10/66/227` at degree `0/1/2` (no term has degree `> 2`);
- largest numerator or denominator `27` decimal digits;
- no duplicated monomial within a multiplier, all denominators positive;
- the representative `g_7` is exactly
  `-5/2 p_0 + 5 p_1 + 5 p_2 - 5/2 p_9 + 5 p_0 p_9 - 10 p_1 p_2`.

The identity `cut_1(p) = sum_s g_s(p) E_s(p)` holds at all `1024` words with
exact `Fraction` arithmetic, both with `E` from the bit engine and with `E_s`
from the definitional `C2-DEFECT` formula (the needed `22` defect values per
word). This is a complete check of the polynomial identity on the Boolean
cube, and by uniqueness of the multilinear representation it is an identity
in `R_q`.

One typo is repaired: the degree-`<= 2` multilinear space has dimension
`56 = 1+10+45`, not `66` (R-O3ID2-3). The packet verifier's own `dim` is
`len(masks_upto(2)) = 56`, so only the prose was wrong.

## 3. Item 1 continued: degree 2 is minimal (PASS)

Both eliminations are recomputed exactly over `Q` with `Fraction` arithmetic
on the complete cube (Möbius transform of every form, no sampling):

- degree `0`: the `51` forms `E_s` span rank `11` in the `56`-dimensional
  degree-`<= 2` space, `cut_1` is outside the span, and `cut_5` is inside;
- degree `<= 1`: the `561 = 51 * 11` columns `p^alpha E_s`, `|alpha| <= 1`,
  span rank `110` in the `176`-dimensional degree-`<= 3` space and `cut_1`
  is outside the span.

Hence no certificate of degree `0` or `<= 1` exists, and the degree-2
certificate of Sec. 2.3 is minimal in degree. The note's claim that "the
verifier also checks that `cut_5` is in the span (Sec. 5 uses this)" is
accurate about the check; Sec. 5 in fact uses the direct identity
`E_12 = -cut_5`, so the span fact is not needed there.

## 4. Item 1 continued: the independent `E => D` route (PASS)

`E_12(p) = -cut_5(p)` holds at all `1024` words, and the sign pattern
`E_s = cut_5` at `s in {7,17,27,37,47}` and `E_s = -cut_5` at
`s in {12,22,32,42}` holds at all `9216 = 9 * 1024` word-lag pairs. The
five-periodic stratum has `2^5 = 32` words, of which exactly `2` are
`E`-zero, and they are the two constants (with `Delta = 0`). The `E`-zero set
is `{0,1023}` and so is the full `D`-system zero set (`s = 1..m`,
`m = 72`), hence `Z_L = locus(g_12)` at the instance. This second proof does
not use the certificate, and the two agree.

I also checked the `k <-> G-k` instance claim at `G-k = 5` (see
R-O3ID2-2): `Z_G(5) = {0,1023} = Z_G(57)`, so the symmetry conclusion is
true; the packet verifier checks only `k = 57`.

## 5. Item 2: the `K = G-k` / `g_1`-stratum argument (PASS with repairs)

### 5.1 The question and the reformulation

Claim S is: for `p` in `locus(g_1)`, `E`-zero at `L = G` forces `b = 0`.
By Theorem D-ZERO (full `D`-system, R-O3SY-1), `{b = 0} = locus(g_12)`, so
the exact reformulation is

```
Claim S':  Z_L ∩ locus(g_1) ⊆ locus(g_12).
```

The note wrote `locus(g_2)`. On the stratum `minperiod | g_1`, so
`minperiod | g_2` iff `minperiod | g_12`: the two statements are equivalent
*there*, but the equivalence needs that one step, and the note's
"exactly" is not justified as written. Repaired to `g_12` at every
occurrence (Sec. 6.1, 6.5, the proved list and the next-packet list);
R-O3ID2-1. This is a narrowing, not a weakening of a proved claim.

### 5.2 Trivial cases and the `g_1 = q` reduction

On the stratum, `e_t = -Delta(t-rho)` for `t in [K,G)` (the slip is
supported on the last `k` positions, `minperiod | k`, and `G = rho mod q`).
If `minperiod | gcd(g_1,rho)` then `Delta = 0`, so `e = 0` and `b = 0`; in
particular Claim S holds when `g_1 | rho` and for the constants. At this
instance `g_1 = 1`, so the stratum is the two constants and Claim S is
trivial (and the certificate's conclusion covers it). These arguments are
correct.

If `q | k` then `g_1 = q` and the stratum is the whole cube, so Claim S is
`Z_L ⊆ locus(g_12)`, i.e. the `q | k` case of `Z-G-LOCUS` at `L = G`. The
sym review confirms `Z-G-LOCUS` is proved only for `q = 2` and `rho = 0`, so
this case is OPEN. The reduction is correct and the note correctly derives
that a proof of Claim S in general would prove an open case.

### 5.3 The `K` band

On the stratum `F = 0`, hence `R = 0`, and Theorem LIMIT-FORM (audited
R-O3PR-2) gives `L_s = 0` for every `s >= k`. Since `E_s = L_s` for
`s <= G-q-k` (L-IND, audited), the first `max(0,G-q-k)` forms are automatic.
The constraining forms are `s = max(1,G-q-k+1), ..., G-q-1`, exactly the
ones with `s+q+k > G`, i.e. in the `K` band. The note's count "the `k-1`
forms" is only valid when `k <= G-q`; at this very instance `k = 57 > 52`,
so all `51` forms are in the band. Repaired (R-O3ID2-4); the conclusion,
that no limit-form input reaches the band, is unchanged and correct.

### 5.4 The exact scan

My independent scan reproduces the note exactly:

| range | instances | stratum words | `E`-zero | with `Delta != 0` | PERIOD-WINDOW mismatches |
|---|---|---|---|---|---|
| `q <= 7` | `8259` | `105072` | `32562` | `0` | `0` |
| `q <= 9` (`--deep`) | `16908` | `514944` | `100158` | `0` | `0` |

The family is `d in {q,2q}`, `G in [5d+1,7d]`, `L = G`, every `k` and every
`p in locus(gcd(q,k))`, with the `E`-system `s = 1..G-q-1`. This is finite
evidence only and the note labels it so. The `q = 10` spot check is no
longer claimed (commit `0e90f391`), so there is nothing unreproduced to
audit; my scan deliberately stops at the pinned `q <= 9`.

## 6. Items 4 and 5: imports and failed approaches (PASS)

Every import is used at its audited scope in repaired form:

- `TWO-ARC-CLASS` (R-TWOARC-1..5), `C2-FORM`/`C2-DEFECT` (R-O3RC2-1),
  Lemma E-FIX: the normal form and defect;
- Theorem D-ZERO as the **full** `D`-system (R-O3SY-1);
- Theorem LOCUS-ZERO as the inclusion `locus(g_12) <= Z_L`;
- Theorem REFL as the bijection only (R-O3SH-2);
- Corollary SYM-RED as the conditional implication it is (not a premise);
- Theorem IDEAL-EQUIV/Corollary EQUIV-ROUTE (R-O3ZG-1..4);
- Lemma PERIOD-WINDOW (R-O3ED), Theorem LIMIT-FORM (R-O3PR-2).

`ID-CUT` is the one place where the records disagree: R-O3ID-1 (with
R-O3SB-6/R-O3IC-2) treats it as a CONJECTURE, while the period review
R-O3PR-2 re-derives a proof. The note explicitly does not rely on either
reading and uses `ID-CUT` nowhere; `E_12 = -cut_5` is checked directly. This
is the conservative and correct handling.

No claim removed by an earlier audit is reintroduced. The note records as
failed and does not retry: the linear cut route (only `cut_5` in the span),
the pure cone argument (R-O3ED-3), both cuts from `ID-CUT`
(`TWO-CUT-OBSTRUCTION`), rotation arguments (refuted at `q = 6`, R-O3SY),
plain reversal and form permutations (R-O3S0-3, R-O3S0), the ideal route as a
*reduction* (R-O3ZG), and the direct "`e = 0` on the stratum" argument
(refuted by `e_t = -Delta(t-rho)`, which vanishes only when
`minperiod | rho`, equivalently `minperiod | G` there). None is used in a
proof.

## 7. Item 6: scope (PASS)

`O3` and `E16` stay OPEN, no leaf is upgraded, milestone 2 is not claimed
complete, exactly `eps = 1/20` is used, and there is no Lean file, new
axiom, `sorry` or `admit`. `c = 3` is NOT STARTED. No general lower bound or
milestone completion is claimed.

## 8. Item 7: the verifier (PASS with caveats)

**Rerun** (this branch):

| mode | result | measured time | note |
|---|---|---|---|
| default | `OK` | `32.7` s | note: about `33` s |
| `--deep` | `OK` | `138` s | note: about `90` s (load-dependent) |
| `--mutate` | `OK`, `8/8` | `23.4` s | note: about `24` s |

**Structure.** `PINS` are literal and compared with `==` on integers,
tuples and booleans; `check` raises `CheckError`, no block catches it, and
`main` returns nonzero. Arguments are `argparse` flags; there is no text
parsing at all, hence no substring test. The checks are non-vacuous: my
independent engine reproduces every pin in both modes.

**15 further mutations of the packet verifier**, run by my audit verifier
against the packet's own blocks, are all caught: a certificate coefficient
changed, `s = 51` dropped, the certificate target changed to `cut_2`,
`E_12` sign flipped, the `E` lag shifted, `cut_5 -> cut_4` in Block B,
five-periodic replaced by six-periodic, `mono_val` `all -> any`, `SMAX`
narrowed, the degree space truncated in Block D, the Block F `q` range
narrowed, the rotation direction flipped, `v` taken from the head,
`T = w + v`, and a Block A pin changed. The packet's own `--mutate` set
(`8/8`) is a subset in spirit; I did not reuse its harness.

**Caveats.**

- **R-O3ID2-V1 (Block B, `D`-system range).** The loop is
  `for s in range(1, M)`, i.e. `s = 1..71`, so the decisive form
  `D_M = -sum b_t^2` (D-M) is not checked. The pinned count is nevertheless
  correct: my full system `s = 1..72` also gives exactly `{0,1023}`. No
  conclusion depends on this block (the certificate and Sec. 5 prove
  `E => D` independently), but the check as written is weaker than the
  sentence "the full `D`-system".
- **R-O3ID2-V2 (`--mutate` is not asserted).** `block_M` prints the caught
  count and `main` prints `OK` regardless; a survivor would not fail the
  run. The delivered set has `8/8` caught, and the note's claim is accurate
  today, but the count is not a fatal check.

## 9. Item 8: the gap-map update (PASS)

The new O3 paragraph states the reproduced figures correctly (`303` terms,
`11` values of `s`, height `27`, `1024` words twice, rank `11`, `561`
columns/rank `110`, `E_12 = -cut_5`, the `32`-word stratum, `g_12 = 1`,
`514944` deep stratum words, `0` counterexamples), is explicitly labelled
`UNAUDITED`, and upgrades no label: `O3` stays OPEN, `E16` stays OPEN,
milestone 2 is not claimed complete, and `eps = 1/20` is preserved. Its
reformulation with `g_12` is the correct one (the note text is what needed
R-O3ID2-1). The E16 entry itself is untouched and stays OPEN, as it should.
This `AUDIT-STATUS` is appended to the O3 entry.

## 10. Repairs

- **R-O3ID2-1 (Secs. 6.1, 6.5, proved list, next-packet list).** The exact
  reformulation of Claim S is `Z_L ∩ locus(g_1) ⊆ locus(g_12)`, from D-ZERO.
  On the stratum `locus(g_2)` agrees because `minperiod | g_1`, so the change
  narrows the statement to its exact form; no theorem or count is weakened.
- **R-O3ID2-2 (Sec. 3.2).** The `k <-> G-k` symmetry follows from SYM-RED
  only when its hypothesis is checked at `G-k` as well; the packet verifier
  checks only `k = 57`. The audit verifier computes
  `Z_G(5) = {0,1023} = Z_G(57)`, so the conclusion is true.
- **R-O3ID2-3 (Sec. 4.1).** The degree-`<= 2` multilinear space has
  dimension `56 = 1+10+45`, not `66`.
- **R-O3ID2-4 (Sec. 6.2).** The number of constraining `E`-forms is
  `max(0,min(k-1,G-q-1))`, not always `k-1`; at this instance `k = 57 > 52`,
  so all `51` are in the `K` band.
- **R-O3ID2-V1 (verifier, Block B).** The `D`-system check omits `s = M`;
  recorded, pinned count correct (my full check gives `{0,1023}`).
- **R-O3ID2-V2 (verifier, `--mutate`).** The caught count is printed, not
  asserted.

None of the repairs weakens a theorem or a finite count. R-O3ID2-2 and
R-O3ID2-4 correct a justification and a range; R-O3ID2-1 and R-O3ID2-3
correct the exact form of a statement and a dimension.

## 11. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'`
on the near-full band `R1`, gap-map entry E16), `c = 2`, at
`(q,rho,d,G,k) = (10,2,10,62,57)`: audit the exact certificate or
refutation of `cut_1 in (E_s)`, the degree minimality, `E => D` at the
instance, the general `K = G-k` argument for the `g_1`-periodic stratum, the
exact computations, the imports, the failed approaches, the scope, the
verifier and the gap-map update.

**Result.** PASS with repairs R-O3ID2-1 to R-O3ID2-4 and caveats
R-O3ID2-V1..V2. The degree-2 certificate is exact at all `1024` words
(twice), has `303` terms at `11` values of `s`, height `27`, and is minimal
(rank `11` at degree `0` with `cut_5` in the span; `561` columns, rank `110`
at degree `<= 1`). `E_12 = -cut_5`, the sign pattern, the `32`-word stratum
and the full `D`-system zero set are reproduced, so `E => D` at the instance
holds twice. The stratum claim is correctly left OPEN: the exact
reformulation is `Z_L ∩ locus(g_1) ⊆ locus(g_12)` (R-O3ID2-1), the trivial
cases and the `g_1 = q` reduction are correct, and the `q <= 9` scan
(`16908` instances, `514944` words, `100158` `E`-zero, `0` with `Delta != 0`)
is reproduced independently. `O3` and `E16` stay OPEN.

**Epistemic class.** Analytical audit with an independent exact computation
and four text repairs. No new theorem.

**Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the audited
imports of the `c = 2` chain at their audited scope in repaired form; binary
alphabet; exact arithmetic; `L = G`; non-orbit `k` where the chain states
it.

**Evidence.** This file's re-derivations, the independent verifier
[verify_506_x10_o3_ideal2_audit.py](verify_506_x10_o3_ideal2_audit.py)
(default `OK` about `25`-`30` s, `--deep` `OK` about `2` min, `15/15` packet
mutations caught, `23.5` MB peak), the packet verifier rerun in all three
modes, and the `q <= 9` deep stratum scan reproduced with an independent
engine.

**Failed approaches.** None new. The packet's seven recorded obstructions
stay in force and none is retried; the direct `e = 0` stratum argument is
correctly recorded as refuted, and the cut/cone/rotation/reversal/permutation
routes remain blocked in their audited forms.

**Recommended next packet.** (i) Claim S in the `K` band: prove that
`E`-zero on `locus(g_1)` forces `minperiod | g_12`, or find the first
counterexample. (ii) The same exact ideal search at other span-obstruction
instances. (iii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3ideal2audit-20261221`, based on
`origin/research/506-s50-o3ideal2-20261221` (`0e90f391`) with
`origin/optimal-noisy` (`86c20c2c`) merged in; the review, the audit
verifier, the note repairs and the gap-map `AUDIT-STATUS` are committed
there (signed per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3ID2-1 to R-O3ID2-4 and caveats R-O3ID2-V1..V2**

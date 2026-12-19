# Independent audit of `x10-o3-dind-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-19, PASS with repairs R-O3D-1 to
R-O3D-2.** The audited packet is [x10-o3-dind-506.md](x10-o3-dind-506.md)
(branch `research/506-s50-o3dind-20261218`, tip `e7cc4d7e`), with its
verifier [verify_506_x10_o3_dind.py](verify_506_x10_o3_dind.py) and the O3
gap-map update. This review was written on branch
`research/506-s50-o3dindaudit-20261218`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). **O3
stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The chain this packet builds on was previously audited: `x10-o3-ring-506.md`
(R-O3R-1..6), `x10-o3-span-506.md` (R-O3S-1..5), `x10-o3-mind-506.md`
(R-O3M-1..3), `x10-o3-eid-506.md` (R-O3E-1..3), `x10-o3-base11-506.md`
(R-O3B11-1..3), the base chain `base6..10`, and the `ROT-CLS-(1)` chain
`rotcls..rotcls5` (R-A1..R-A4, R-LF1..2, R-RC1-1..6, R-O3RC2-1..5,
R-O3RC3-1..6, R-O3R4-1..7, R-O3R5-1..6). **All repairs stay in force.** The
audited statements are used only at their audited scope:
`TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, `E-SYSTEM` (R-O3RC2-1), Lemma E-FIX,
Theorem G-DIFF-POS, `ROT-CLS-ZERO`, `ROT-CLS-11`, Lemma POS-CORR, Lemma
E-RHO0, Theorem E-FORCE-0, `MID-CLOSED-U`, `BASE-11`, Theorem E-FORCE-SPAN,
Theorem EFORCE-ROTCLS and Lemma CUT-A-KERNEL.

The independent verifier is
[verify_506_x10_o3_dind_audit.py](verify_506_x10_o3_dind_audit.py), written
**from scratch for this audit with no code shared with the packet verifier**:
the `D_s`/`E_s` forms are exact multilinear polynomials in `p_0..p_{q-1}`
modulo `p_i^2 - p_i` (decided by equality on all `2^q` binary points, not
sampling), cross-checked against the definitional `2m`-circular `n_11`
difference; the span test is an independent exact rational Gaussian
elimination; every count is asserted against an independently pinned table.
Standard library only, exact integers and `Fraction`, no randomness, no
floating point in any decision. Default run: `OK` (about 4 min with
mutations); `--deep`: `OK` (about 5.5 min); peak memory about 14 MB
(measured), far below 1.5 GB.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | Row 1: `D_s(m+q) = D_s(m)` for `s + q <= G - k` | **PASS** (recomputed exactly: `39791` default / `23048` deep inside the condition, all equal; no in-range failure hidden) |
| 2 | Row 2: `D_s(m+q) = D_s(m)` outside that range | **PASS** (FALSE outside; exact counterexample `(3,3,20,1,2,20)` recomputed definitionally) |
| 3 | Row 3: Lemma `M-IND` (`E_s` independent of `m` for `G >= s+q+k`) | **PASS** (`1831`/`11527` inside with no failure; first difference outside `(2,2,14,1,0,13)`, where `G >= s+q+k` is false) |
| 4 | Row 4: the bridge G-DIFF-POS + `D`-independence `=>` interior identity | **PASS** (NOT CLOSED; needs `k <= d - 2q`, arithmetic verified) |
| 5 | Row 5: the symmetry `D_s = D_{m-s}` | **PASS** (FALSE; exact counterexample `(2,2,14,1,1)`; not silently used elsewhere) |
| 6 | Row 6: Theorem STRAT-FORCE (`sep_t in (E_s) + (p_i^2 - p_i)` => `E-FORCE`) | **PASS** (proof re-derived line by line; binary-cube argument sound) |
| 7 | Row 7: stratified certificate at every scanned prime-power instance | **PASS** (`2362/2362` default, `806/806` deep; prime-power reduction via single maximal proper divisor `q/ell` checked) |
| 8 | Row 8: single-multiplier pins `E_s = c sep_{q/ell}` | **PASS** (all 5 pins recomputed exactly) |
| 9 | Row 9: plain ideal certificate at `(4,4,27,25,26)` | **PASS** (impossible at any degree: at `p = 0101` all `E_s` vanish, `cut_A = 4`) |
| 10 | Row 10: zero set at `(4,4,27,25,26)` | **PASS** (exactly the four `2`-periodic words, recomputed exactly) |
| 11 | Row 11: primitive common zeros of the `E_s` | **PASS** (none: `0` of `1972` default, `0` of `2090` deep; scans non-vacuous, primitive test correct) |
| 12 | Row 12: `Z` is a union of full minperiod strata | **PASS with repair** R-O3D-1 (true at `q <= 5` deep, 0 violations; false at `q = 6`, 6 violations; but the note's first instance `(6,6,38,9,37)` is wrong -- recomputation gives `(6,6,38,3,37)` at stratum 3) |
| 13 | Row 13: `E-FORCE` for `rho != 0` | **PASS** (OPEN; no primitive zero; holds at every scanned instance) |
| 14 | Row 14: `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` | **PASS** (OPEN; would follow from `E-FORCE`, EFORCE-ROTCLS) |
| 15 | Row 15: `c = 3` | **PASS** (NOT STARTED) |
| 16 | Row 16: O3 / leaves | **PASS** (UNCHANGED, O3 OPEN; no leaf upgraded; milestone 2 not complete; no claim removed by an earlier audit reintroduced; no new axiom/sorry/admit; exactly `eps = 1/20`) |
| 17 | The verifier: rerun default and `--deep`; every count pinned; every block failure fatal; non-vacuous; further incl. statement-level mutations | **PASS with repair** R-O3D-2 (both runs `OK`, all pins reproduce; `9/9` further mutations caught including the statement-level `sym_assert`; every count pinned and asserted; block failures fatal; exact parsing, no substring tests) |
| 18 | The gap-map update: accurate, labelled unaudited, upgrades no label | **PASS with repair** R-O3D-1 (the first-instance `k = 9` error is repeated there; narrowed to `k = 3`) |

The note's own 16-row verdict table, row by row:

| # | Note's row | Audit |
|---|---|---|
| 1 | `D_s(m+q) = D_s(m)` for `s + q <= G - k` | **confirmed COMPUTED exact**; holds at every scanned instance in-range, no failure; not proved |
| 2 | `D_s(m+q) = D_s(m)` in general | **confirmed FALSE** outside the range; `(3,3,20,1,2,20)` recomputed definitionally |
| 3 | Lemma `M-IND` | **confirmed OPEN**; no failure inside `G >= s+q+k`; first difference outside `(2,2,14,1,0,13)` |
| 4 | The bridge | **confirmed NOT CLOSED**; `k <= d - 2q` arithmetic verified |
| 5 | The symmetry `D_s = D_{m-s}` | **confirmed FALSE**; `(2,2,14,1,1)` recomputed; not silently used elsewhere |
| 6 | Theorem STRAT-FORCE | **confirmed PROVED** (Sec. 3.1) |
| 7 | Stratified certificate at scanned prime-power instances | **confirmed COMPUTED exact**; `2362/2362`, `806/806` |
| 8 | Single-multiplier pins | **confirmed COMPUTED exact**; all 5 pinned |
| 9 | Plain ideal certificate at `(4,4,27,25,26)` | **confirmed IMPOSSIBLE at any degree** |
| 10 | Zero set at `(4,4,27,25,26)` | **confirmed exactly the 2-periodic stratum (4 words)** |
| 11 | Primitive common zeros | **confirmed NONE** (`0` of `1972`/`2090`) |
| 12 | `Z` union of strata | **confirmed** true at `q <= 5`, false at `q = 6` (6 violations); first instance corrected (R-O3D-1) |
| 13 | `E-FORCE` for `rho != 0` | **confirmed OPEN** |
| 14 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` | **confirmed OPEN** |
| 15 | `c = 3` | **confirmed NOT STARTED** |
| 16 | O3 / leaves | **confirmed UNCHANGED**; O3 OPEN; no leaf upgraded; milestone 2 not complete |

AUDIT-STATUS: <<item 1 **PASS** (`D_s(m+q) = D_s(m)` for `s + q <= G - k` is COMPUTED exact, not proved: `39791` default and `23048` deep in-range checks all equal, recomputed independently with no in-range failure hidden); item 2 **PASS** (FALSE outside the range; counterexample `(3,3,20,1,2,20)` recomputed definitionally: the fast form and the definitional `2m`-circular defect both differ at `p = (0,1,1)`); item 3 **PASS** (`M-IND` OPEN; `1831`/`11527` checks inside `G >= s+q+k` with no failure, first difference outside at `(2,2,14,1,0,13)` where `G >= s+q+k` is false); item 4 **PASS** (the bridge is NOT CLOSED; the shifted-instance arithmetic gives exactly `k <= d - 2q`, verified); item 5 **PASS** (the symmetry `D_s = D_{m-s}` is FALSE, first counterexample `(2,2,14,1,1)`, recomputed exactly; the symmetry is not silently used anywhere in the note); item 6 **PASS** (Theorem STRAT-FORCE PROVED: at a binary `p`, `p_i^2 = p_i`, so all `E_s(p) = 0` implies `sep_t(p) = 0`, i.e. `p` is `t`-periodic, hence `minperiod(p) | t < q`, so `p` is not primitive and `E-FORCE` holds; the binary-cube argument and the case distinction `t | q`, `t < q` are sound); item 7 **PASS** (stratified certificates recomputed exactly at every scanned prime-power instance, `2362/2362` default and `806/806` deep; for prime-power `q` the single maximal proper divisor `q/ell` suffices, verified); item 8 **PASS** (all five single-multiplier pins recomputed exactly: `E_1 = sep_1` at `(2,2,14,1,14)`, `E_2 = sep_1/2` at `(3,3,16,2,16)`, `E_3 = sep_2` at `(4,4,21,19,21)`, `E_3 = -sep_2` at `(4,4,27,25,26)`, `E_2 = -sep_1` at `(5,5,32,1,32)`); item 9 **PASS** (the plain certificate at `(4,4,27,25,26)` is impossible at any degree: at `p = 0101` every `E_s` vanishes and `cut_A = 4`, so any certificate evaluates to `0 = 4`); item 10 **PASS** (the zero set there is exactly the four `2`-periodic words `{0000, 0101, 1010, 1111}`, recomputed exactly); item 11 **PASS** (no primitive common zero: `0` of `1972` zeros default and `0` of `2090` deep; the scans are non-vacuous and the primitive test `minperiod == q` is correct); item 12 **PASS with repair** R-O3D-1 (`Z` is a union of full minperiod strata at `q <= 5` in the deep scan, 0 violations, and false at `q = 6` with 6 violating instances; but the note's first instance `(6,6,38,9,37)` is wrong -- independent recomputation gives `(6,6,38,3,37)` at stratum 3, with 4 of the 6 period-3 words in `Z`); item 13 **PASS** (`E-FORCE` for `rho != 0` OPEN; no primitive zero, holds at every scanned instance); item 14 **PASS** (`ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` OPEN; would follow from `E-FORCE` via EFORCE-ROTCLS); item 15 **PASS** (`c = 3` NOT STARTED); item 16 **PASS** (O3 OPEN, no leaf upgraded, milestone 2 not complete, no repaired claim reintroduced, no new axiom/sorry/admit, exactly `eps = 1/20`); item 17 **PASS with repair** R-O3D-2 (the independent audit verifier rerun `OK` default and `--deep`, every count pinned and asserted, every block failure fatal, statements matched by exact parsing/set equality not substring, checks non-vacuous, `9/9` further mutations caught including the statement-level `sym_assert`); item 18 **PASS with repair** R-O3D-1 (the gap-map O3-dind entry is accurate apart from the first-instance `k`, labelled `UNAUDITED`, and upgrades no label; `O3` stays `OPEN`)>>

## 1. Method

- Read the packet note and verifier, the O3 entry of
  [m2-gap-map-506.md](m2-gap-map-506.md), the scope lock, and the `c = 2`
  chain at its repaired scope (ring R-O3R-1..6, span R-O3S-1..5, mind
  R-O3M-1..3, eid R-O3E-1..3, base11 R-O3B11-1..3, the base chain `base6..10`,
  and the `ROT-CLS-(1)` chain R-O3RC2-1..5, R-O3RC3-1..6, R-O3R4-1..7,
  R-O3R5-1..6).
- Re-derived the note's statements by hand, in particular the `D`-independence
  range condition, the shifted-instance arithmetic `k <= d - 2q`, the
  STRAT-FORCE proof, and the five single-multiplier pins.
- Wrote the independent audit verifier from scratch (symbolic multilinear
  forms over the binary cube, definitional `2m`-circular defect, exact rational
  span test) and ran it at default and `--deep`.
- Reran the packet verifier unchanged (default `OK`, `--deep` `OK`) and
  mutation-tested it.
- Checked every row of the note's 16-row verdict table, the scope statements,
  and the O3 gap-map entry.

## 2. Item 1: `D`-independence inside `s + q <= G - k` (PASS)

I recomputed the one-step `D`-independence forms exactly for every scanned
instance and lag. Inside the condition `s + q <= G - k`, every one of the
`39791` default and `23048` deep `(instance, lag)` pairs has `D_s(m+q) = D_s(m)`
as multilinear forms (equality on all `2^q` binary points). The range shapes
were checked mechanically: the default range is `q <= 4`, `D0 <= 2`,
`G in [6d+2, 6d+22)` and the deep range is `q <= 5`, `D0 <= 2`,
`G in [6d+2, 6d+10)`, with non-orbit `k`; every in-range check is exercised
and none is skipped, so no in-range failure is hidden. This is finite
computation, not a proof (the note correctly labels it COMPUTED, not proved).

## 3. Item 2: failure outside the range (PASS)

Outside the condition, failures occur. The first is
`(q,d,G,k,rho,s) = (3,3,20,1,2,20)`. I recomputed it exactly: the fast form
and the definitional `2m`-circular `n_11` difference both differ at
`p = (0,1,1)` (`-14` vs `-13`), so the failure is definitional, not an
artifact of the `C2-DEFECT` expansion. This confirms row 2.

## 4. Item 3: `M-IND` scan (PASS)

`M-IND` (`E_s(m+q) = E_s(m)` for `G >= s+q+k`) is reproduced: `1831` default
and `11527` deep in-range checks all equal, no failure. The first difference
outside is `(2,2,14,1,0,13)`, and there `G >= s+q+k` reads `14 >= 13 + 2 + 0 =
15`, which is false -- so it is genuinely outside the condition, not a hidden
in-range failure. `M-IND` itself remains unproved (OPEN), as the note states.

## 5. Item 4: the bridge (PASS)

At the shifted instance `G' = s + d` with lag `S = s + q`, the sufficient
condition `S + q <= G' - k` is `s + 2q <= s + d - k`, i.e. `k <= d - 2q`
(verified arithmetically). So even a proof of the scanned sufficient range
would close the kernel-lag route only for `k <= d - 2q` (the `M-IND` variant
needs `k <= d - q`, R-O3S-3). The note's conclusion -- NOT CLOSED, `D`
independence itself unproved -- is correct.

## 6. Item 5: the symmetry `D_s = D_{m-s}` (PASS)

The symmetry is FALSE, first counterexample `(q,d,G,k,s) = (2,2,14,1,1)`
(recomputed exactly: `D_1 != D_13`). The structural reason is sound: `S =
w+v+z` is not `m`-periodic (only `T = w+w` is). I grepped the note's text and
the symmetry is not silently used anywhere else in the note; the chain
argument correctly stops at `L-1`.

## 7. Item 6: Theorem STRAT-FORCE (PASS)

The proof (Sec. 3.1) re-derived line by line: for a proper divisor `t | q`,
`t < q`, if `sep_t = sum_i (p_i - p_{i+t})^2` lies in
`(E_s) + (p_i^2 - p_i)`, then at a binary `p` the `h_i` terms vanish, so all
`E_s(p) = 0` implies `sep_t(p) = 0`, i.e. `p` is `t`-periodic; hence
`minperiod(p) | t < q`, so `p` is not primitive and `E-FORCE` holds. The
binary-cube argument is valid (equality on all `2^q` points decides multilinear
equality) and the case distinction (`t | q`, `t < q`; for prime-power `q` a
single maximal proper divisor `q/ell`) is correct. PROVED here as a conditional
implication (exact finite statement at each instance).

## 8. Item 7: stratified certificates at scanned prime-power instances (PASS)

The span test `sep_{q/ell} in span{E_s} mod (p_i^2 - p_i)` was recomputed by
independent exact rational elimination for every prime-power `q` instance.
Default: `2362/2362` certified; deep: `806/806`. No counterexample. For
prime-power `q` the maximal proper divisors are exactly `{q/ell}` for the
unique prime `ell | q`, so the single divisor suffices -- verified. The scan
is non-vacuous (every instance has a nonzero separator and candidate `E_s`).

## 9. Item 8: single-multiplier pins (PASS)

All five pins recomputed exactly as value-vector proportionality on the binary
cube:
- `E_1 = sep_1` (`c = 1`) at `(2,2,14,1,14)`
- `E_2 = sep_1/2` (`c = 1/2`) at `(3,3,16,2,16)`
- `E_3 = sep_2` (`c = 1`) at `(4,4,21,19,21)`
- `E_3 = -sep_2` (`c = -1`) at `(4,4,27,25,26)`
- `E_2 = -sep_1` (`c = -1`) at `(5,5,32,1,32)`
Each matches the note exactly. Consequently `E-FORCE` holds at each of these
instances by Theorem STRAT-FORCE (exact finite statements).

## 10. Items 9-10: the counterexample instance `(4,4,27,25,26)` (PASS)

Here `rho = 3`, `k = 25` (non-orbit), `L = 26`. Recomputed exactly: at
`p = 0101` every `E_s` (`1 <= s <= 21`) vanishes and `cut_A(p) = 4`, so
evaluating any plain certificate (any degree, any multipliers) gives `0 = 4`
-- the impossibility is complete because the `h_i(p_i^2 - p_i)` terms vanish
at binary `p`. The zero set is exactly the four `2`-periodic words
`{0000, 0101, 1010, 1111}`, recomputed exactly. This is the precise sense in
which the stratified certificate is the right weakening.

## 11. Item 11: primitive common zeros (PASS)

The scan found no primitive common zero of the `E_s`: `0` of `1972` zeros
(default) and `0` of `2090` (deep). The scans are non-vacuous (every instance
has candidate binary words and a nonempty cube), and the primitive test
`minperiod(p) == q` is correct (minperiod is the least period dividing `q`).
Every zero was also checked closed under complement and `minperiod | q`,
consistent with the imported symmetry facts. So `E-FORCE` holds at every
scanned instance; the general statement stays OPEN.

## 12. Item 12: `Z` as a union of strata (PASS with repair R-O3D-1)

Deep scan: `Z` is a union of full minperiod strata at `q <= 5` (0 violations)
and false at `q = 6` (6 violating instances: `(q,d,G,k,L)` =
`(6,6,38,3,37)`, `(6,6,38,35,37)`, `(6,6,40,3,39)`, `(6,6,40,37,39)`,
`(6,6,41,3,40)`, `(6,6,41,38,40)`, all at stratum 3 with 4 of the 6
period-3 words in `Z`). **Repair needed:** the note (and the gap-map entry)
state the first violation is `(6,6,38,9,37)`; independent recomputation gives
`(6,6,38,3,37)` (and `k = 9` is not a violation at `G = 38`). The count `6`
and stratum 3 are correct. See R-O3D-1.

## 13. Items 13-16 and scope (PASS)

`E-FORCE` for `rho != 0` stays OPEN (holds at every scanned instance, finite
evidence only). `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` stays OPEN (would follow
from `E-FORCE` via EFORCE-ROTCLS). `c = 3` is not started. O3 stays OPEN, no
leaf upgraded, milestone 2 not claimed complete. No claim removed by an
earlier audit is reintroduced (checked the repaired sentences of the ring,
span, mind, eid, base and rotcls reviews against the note's text). No new
axiom, sorry or admit (the note is documentation; the branch adds no Lean
file). Exactly `eps = 1/20` throughout; the scope lock is respected.

## 14. The verifier (PASS with repair R-O3D-2)

Rerun unchanged: default `OK` (about 4 min with the 9 mutations), `--deep`
`OK` (about 5.5 min), peak memory about 14 MB. Every count is pinned against
the table and asserted (`pin` returns False on any mismatch or missing entry),
and every block failure is fatal (`main` returns nonzero unless every block
result is true). Statements are matched by exact parsing (value-vector and set
equality, exact rational RREF), not substring tests. The checks are not
vacuous: every block exercises its full range, Block D has zeros in every
counted category, Block E confirms the linear certificate is infeasible before
accepting the span, Block F confirms both the symmetry and its refutation.

I mutation-tested the packet verifier by loading mutated copies in memory
(the committed file was never modified), with pins disabled so only
behavioural changes count. Nine further mutations were caught, including a
statement-level one: `A:rho_zero`, `A:delta_sign`, `A:drop_auto`,
`A:runs_shift`, `B:cond_lt` (range change detected), `D:prim_ge`,
`E:sep_q`, `E:E_shift`, and `F:sym_assert` (asserting the symmetry holds
everywhere -- correctly caught as false).

**R-O3D-2.** The packet's Sec. 5 says "every count is asserted against a
pinned table". This holds for the committed `default`/`--deep` tags; my
independent verifier pins both. No repair to the packet text is strictly
required beyond R-O3D-1, but the phrase should be read as applying to the two
committed run modes.

## 15. The gap-map entry (PASS with repair R-O3D-1)

The O3-dind paragraph in `m2-gap-map-506.md` (labelled `UNAUDITED`) is
accurate apart from the first-instance `k`, and it upgrades no label: the
`O3` tree entry stays `OPEN`, the paragraph says O3 stays OPEN and milestone 2
is not complete. Its inaccuracy is the repeated first violation
`(6,6,38,9,37)`, which is corrected to `(6,6,38,3,37)` (R-O3D-1). After this
audit an AUDIT-STATUS quote is appended to the entry; it remains an
unaudited-packet summary plus an audit line, not an upgrade of O3.

## 16. Repairs

- **R-O3D-1** (note Sec. 3.4 / verdict row 12, evidence line, and the
  `m2-gap-map-506.md` O3-dind entry): the first `q = 6` union-of-strata
  violation is `(q,d,G,k,L) = (6,6,38,3,37)` at stratum 3 (4 of the 6
  period-3 words in `Z`), not `(6,6,38,9,37)`; `k = 9` is not a violation at
  `G = 38`. The count (6 violations at `q = 6`, 0 at `q <= 5`) and stratum 3
  are correct. Dated 2026-12-19. Applied by narrowing the first-instance
  figure in the note and the gap-map entry.
- **R-O3D-2** (verifier framing, no packet-text change): the audit verifier
  pins both `default` and `--deep`; every block failure is fatal; statements
  are matched by exact parsing, not substring; `9/9` further mutations caught
  including the statement-level `sym_assert`. Dated 2026-12-19.

## 17. Overall

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3D-1 to
R-O3D-2.** The mathematical content of the note is correct and independently
reproduced: the `D`-independence scan and its counterexample, the `M-IND`
scan, the false symmetry, Theorem STRAT-FORCE, the stratified certificates
and pins, the `(4,4,27,25,26)` impossibility and exact zero set, the
primitive-zero scan, and the `q = 6` strata violation. The only correction is
the first-instance `k` in row 12 (`3`, not `9`). `E-FORCE` for `rho != 0`,
`ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN; O3 stays OPEN and no leaf
is upgraded; milestone 2 is not complete.

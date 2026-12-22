# Independent audit of `x10-o4-range-506.md`: the `L in [400, 2000)` range of the `X10'` slice, the `L >= 2000` gates and the `D_ext` extension of `ADM` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **independent audit; PASS with repairs R-O4RG-1--R-O4RG-6**
(applied on this audit branch; the repaired note is unaudited). O4 stays
**OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf is
upgraded and milestone 2 is not complete. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Session 50, 2026-12-22, branch `research/506-s50-o4rangeaudit-20261222`, based
on `origin/research/506-s50-o4range-20261222` (`253510e7`) with
`origin/optimal-noisy` (`fe45a2b0`) merged first (it is an ancestor of the
target). I did not write the audited note and I did not reuse its verifier
code: my verifier is

[verify_506_x10_o4_range_audit.py](verify_506_x10_o4_range_audit.py)

(standard library only, exact integers and `Fraction`s, written from the
definitions; `173395` exact checks with a pinned total, about `1` min `35` s
and `17264` KB peak RSS, well under `1.5` GB and `20` min; exact full-line
pins of the note with `12` statement mutations, and a `17`-mutation black-box
matrix on the packet verifier).

Audit target: [x10-o4-range-506.md](x10-o4-range-506.md) at
`origin/research/506-s50-o4range-20261222` (`253510e7`), companion verifier
[verify_506_x10_o4_range.py](verify_506_x10_o4_range.py), and the O4/E22
entry of [m2-gap-map-506.md](m2-gap-map-506.md).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
milestone 2; exactly `epsilon = 1/20`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed;
`n` iid uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Every merged anchor/pair branch is gated at `L >= 2000`, traced in the sources | **PASS with repair R-O4RG-4**. Traced one by one: `PAIRWG` is scheduled only at `L >= 2000` ([x10-o4-reg-506.md](x10-o4-reg-506.md) line 335 and [x10-o4-wide-506.md](x10-o4-wide-506.md) Prop. 7.1, `O(1)` at `L < 2000`); `PAIRWG2`'s `check_PW` rejects `L < 2000` and it is scheduled iff `L >= 2000` ([x10-o4-next-506.md](x10-o4-next-506.md) Def. 7.1, line 684); `ADM` abstains at `L < 2000`, `check_ADM` rejects there, `ADMG` is scheduled at `L >= 2000` ([x10-o4-dec-506.md](x10-o4-dec-506.md) Def. 4.2, 8.1, Thm. 8.1); `H_300` and `PAIR300` are `L >= 2000` ([x10-o4-nonloc-506.md](x10-o4-nonloc-506.md) Def. 3.1, Thm. C); `NP1-home` is defined for `L >= 2000` only ([x10-o4-np1-506.md](x10-o4-np1-506.md) Section 2, line 65); `WIDE2` is the union over `L >= 2000` (next Def. 3.1); `H_adm(D)` is defined for `L >= 2000` (dec Def. 4.1). The counts `k = 5` in the range, `k = 6` at `L >= 2000` before tag `21`, `k = 7` with it and `k = 2` below `400` match reg lines 228-229 and R-O4A-4. Two citations were corrected (R-O4RG-4). |
| 2 | The exact failure instances and the exact failing set | **PASS**. Recomputed with my own exact code: at `L = 400` the first lag above `1002/L` is `d = 304`, with `3/(4*96) + (1/4)(304/96)^2 = 2897/1152 > 501/200`; the maximum is `39801` at `d = 399`; the set of `L in [400,1999]` with some `d <= min(1000,L-1)` above target is exactly `400..1640` (`1241` values); the boundaries are `L = 1640`: `3131/5120 > 501/820` and `L = 1641`: `1001923/1643524 < 334/547`; `d = 303` is still below target. |
| 3 | What is concluded for the range, and not overclaimed | **PASS with repair R-O4RG-1**. The conclusion is mixed and stated as such: the anchor decoder is **extended** to the singleton-letter words of `400 <= L < 2000` (Theorem 2.4, proved here from the read law and audited imports); the single-width spectrum route is **obstructed** at `L = 400` by an explicit piece member (Prop. 3.1, computed exact); the no-singleton part, the other two E22 pieces, the general `H_10` clause and the `B > L` half stay **open**. No closure is claimed (O4/E22 OPEN, milestone 2 not complete). The one abbreviation: Status and the ledger dropped the envelope `n >= L` from the `O(nL)` work claim, which Theorem 2.4(3) states; narrowed (R-O4RG-1). |
| 4 | Every exact computation: rerun the verifier; recompute a meaningful part | **PASS**. The packet verifier reruns green: `137888` (default), `306610` (`--long`), `24` (`--mutations`), all totals asserted. My independent verifier reproduces, with no shared code: the whole range scan of item 2; the variance slack (minimal at `L = 1999`, `2003/7996`); the reversal identity on all binary words `L = 4..9` (`28608` instances) and the antipodal symmetry; the mean formula at every lag on binary `L = 3..7` and DNA `L = 4,5` (`82944` instances); the home-class identity on binary `L = 4..12` and DNA `L = 4..7` (`17880` singleton words); the decoder census on binary `L = 2..12` (`8030` primitive, `152` decoded) and DNA `L = 2..6` (`5352`, `4620`); the real-scale instances `A^399 C`, `A^400 C`, `A^1998 C` and `A^200 C^200` at `L = 400, 401, 1999`; and every block-pair datum of Prop. 3.1 (counts `(384,8,8,0)`, primitivity, distinct classes, outside the home class, divisor defects, `25` distinct `9`-mers with minimum multiplicity `2`, `A^8` successors `{A:352,C:2,G:2}`, `C`-`G` vs `G`-`C` at lag `91`, window equality for every width `<= 90`, first separating width `94`). Every pinned value matches. |
| 5 | Imports at their audited scope, in repaired form; no removed claim reintroduced | **PASS with repairs R-O4RG-3, R-O4RG-4, R-O4RG-5**. The substantively imported statements are at their audited scopes: `(I-PAIR-VAR)` only at `L >= 2000` (next Lemma 4.1), the `ADM` theorems only at `L >= 2000` (dec, R-O4D-1--7 in force), `(I-CUR)` at `k = 5`, `L >= 400` (reg, R1), and the `WIDE2`/`H_300`/`NP1-home`/`H_adm(D)` classes at `L >= 2000`. `resid` Theorem 2.1 is a general statement about block words and is applied at `L = 400` as a re-proved instance (its membership argument is adapted, not imported as Theorem 2.2), and the `REFL` reading is labelled an interpretation with R-O4RS-6 named. No removed claim reappears: the note does not claim `(P-complete)` at `E(T_S) <= 1` (R-O4E1-2; the tag-`22` sentence is clarified, R-O4RG-5), no `M = O(1)`, no one-defect rigidity, no growing lag bound and no `Psi_U` guard route. The import sentence omitted repair families that are in force for the notes it cites (R-O4RG-3). |
| 6 | Failed approaches recorded, not used | **PASS**. The ledger records the literal `D = 1000` scan (blocked by `d <= L/2`), the fixed-width spectrum route on the no-singleton part (blind up to width `90` at `L = 400`), and the earlier O4 routes (pair-only, `10`-mer plus fixed lags, order `<= 3`, the whole-read `10`-mer threshold, linear inversion) as not retried. None is used as a premise: the note uses `D_ext`, not `D = 1000`; it reports the fixed-width obstruction as an obstruction, not as a decoder. |
| 7 | Scope: labels, exactly `eps = 1/20`, no axiom/`sorry`/`admit` | **PASS**. Pinned by exact full lines: O4 and E22 **OPEN**, `(Info-Upper)` a **conjecture**, milestone 2 not complete, exactly `eps = 1/20`. No `axiom`, `sorry` or `admit` occurs in the note or either verifier. No general lower bound is claimed and no milestone is completed. |
| 8 | The verifier: counts pinned, failures fatal, exact parsing, non-vacuous, at least 10 further mutations | **PASS with repair R-O4RG-6**. The totals are pinned and asserted in `pin_total`; every `ok`/`eq` raises `SystemExit` with no handler, so every block failure is fatal; the blocks are non-vacuous (every count above is recomputed independently). But `[G]` is normalized-substring counting (`text.count(phrase)`), not exact parsing. My `17`-mutation black-box matrix: all `7` source mutations are caught; of `10` statement-level note mutations `8` are caught and `2` survive (`L = 400..1640` to `400..1641`; `Tag 27 is free` to `Tag 28 is free`), so the pin set leaves statement-level gaps. I supply exact full-line pins in the audit verifier (R-O4RG-6). |
| 9 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS**. The existing O4 paragraph for this note is labelled `(unaudited)`, cites the note and keeps O4/E22 **OPEN**. Its figures are accurate against my recomputation: first failing lag `304` with `2897/1152 > 501/200`, worst `39801`, exactly `L = 400..1640`, the `1640`/`1641` boundaries, `k = 5`, `D_ext = min(1000, floor(L/2))`, `2003/7996`. No label is upgraded. This audit appends its own `AUDIT-STATUS` below it. |

## 1. What I read

The O4 entry (which is the E22 entry) of the gap map with all `AUDIT-STATUS`
paragraphs, the target note and verifier, and the imported notes and their
reviews: `x10-o4-dec` (R-O4D-1--7), `x10-o4-adm` (R-O4A-1--6), `x10-o4-next`
(R1-R4), `x10-o4-reg` (R1), `x10-o4-wide` (R1), `x10-o4-hguard` (R-O4H-1--9),
`x10-o4-np1` (R-O4NP-1--9), `x10-o4-resid` (R-O4RS-1--9), `x10-o4-e1`
(R-O4E1-1--8), `x10-o4-whole` (R-O4WH-1--8), `x10-o4-sep2` (R-O4S2-1--6) and
`x10-o4-k4` (R-O4K-1--11), as well as the scope lock and the earlier O4 notes
with their `AUDIT-STATUS` verdicts.

## 2. Details

**Item 1, the gates.** The claim is that no merged anchor/pair branch runs in
`400 <= L < 2000`. I checked each gate in the source (list in the table
above), including the two that are easy to miss: `PAIRWG2`'s header cap in
`check_PW` and `ADM`'s abstention step. The count `k = 5` in the range is
stated in the reg note and repeated in R-O4A-4; the note's `k = 6` at
`L >= 2000` is the family without tag `21` and `k = 7` with it, as in dec
Theorem 8.1. The note's table cites `D(L)` to Lemma 4.1 instead of
Definition 3.1 and `H_300` to the hguard note instead of nonloc Definition
3.1; both are corrected (R-O4RG-4).

**Items 2-4, the exact values.** The literal-`D` failure is a statement about
the *displayed* proof bound `3/(4(L-d)) + (1/4)(d/(L-d))^2`, not about the
variance itself, and the note says so: at `d = 399` the bound is `39801`,
while the statistic is a mean of one-indicator terms with variance at most
`1/4 <= 1002/400`. My verifier reproduces every numeral and the exact
failing set. `D_ext = floor(L/2)` in the range (`L//2 <= 999`), so
`D_ext <= L/2` and the variance proof goes through: `Var <= 3/(2L) + 1/4`
and `3/(2L) + 1/4 <= 1002/L` iff `L <= 4002`.

**The `ADM` extension.** I re-derived the three load-bearing claims: (i) the
lag cap is genuinely needed, because with `D > L/2` a position at distance
`delta < L/2` is placed twice (once as `d` from `N_d(x,y)` and once as
`L - (L-d)` from `N_{L-d}(y,x) = N_d(x,y)` by reversal), so step 4b would
mark every anchor bad; (ii) the pair variance bound at `d <= L/2`; (iii) the
home class: at `D = floor(L/2)` every position is within `D` of the anchor,
so the background clause is automatic for any `b`, and `H_adm` is exactly
`H_10` with a singleton letter, which is exactly the singleton-letter words
since such a word is primitive. I also checked that `L > 1024` is only a
sufficient route to `ln L > 2` in next Lemma 4.3, so the gate does not
genuinely need `L >= 2000` (`e^2 < 400` is checked exactly in
`[H]`).

**The `L = 400` block pair.** I re-derived the membership exclusions against
the definitions: no multiplicity `1, 2, 3` (so not `SING`, `C2odd`,
`C3neq`); `A^8` has four non-loop out-edges (so `R1mult` and `H_V` fail);
`H_ACAG^bal` needs blocks of length `>= 50` (they are `4`); `NP1-home` is
empty at `L = 400`; every `9`-mer has multiplicity `>= 2` (so `A_dag` fails);
and the `C`-`G`/`G`-`C` asymmetry at lag `91` excludes the `REFL` reading.
The window-equality proof is the general block argument and applies at
`L = 400`. One observation, not a repair: the divisor-defect figures `D_q`
are computed but not used by the `L = 400` argument (since `NP1-home` is
vacuous there), a vestige of the `L = 2000` argument.

## 3. Mutation matrix (block [J] of the audit verifier)

Source mutations of `verify_506_x10_o4_range.py` (full run, all caught):

| Mutation | Exit |
|---|---|
| `[A]` pin `304` to `305` | 1 |
| `[A]` failing count `1241` to `1240` | 1 |
| `[B]` mean formula plus `1/10^6` | 1 |
| `[C]` hypothesis `has_singleton` to `is_primitive` | 1 |
| `[D]` soundness `out <= {truth}` to `out == {truth}` | 1 |
| `[E]` antipodal count `1` to `2` | 1 |
| `[F]` `125*2^205 <= 2^4148` reversed | 1 |

Statement-level note mutations (`--mutations`, `10` tried):

| Mutation | Exit |
|---|---|
| O4 `OPEN` to `CLOSED` | 1 |
| `(Info-Upper)` to `conjecture` to `theorem` | 1 |
| `eps = 1/20` to `1/19` | 1 |
| `D_ext` lag `1000` to `999` | 1 |
| `2897/1152 ... 501/200` to `501/199` | 1 |
| `23977 nL` to `23978 nL` | 1 |
| first separating width `94` to `93` | 1 |
| class multiplicity `1` to `2` | 1 |
| `L = 400..1640` to `400..1641` | 0 (survives) |
| `Tag 27 is free` to `Tag 28 is free` | 0 (survives) |

The two survivors are exactly the pin gap of R-O4RG-6; my audit verifier pins
both lines exactly and catches both mutations.

## 4. Repairs

* **R-O4RG-1 (note, applied).** Status line and ledger: the `O(nL)` work
  claim is narrowed to the envelope `n >= L` that Theorem 2.4(3) states.
  Dated repair note in Section 2.
* **R-O4RG-2 (note, applied).** Theorem 2.5's proof displayed
  `n >= 2^4148 N* >= 2^4140 L(t+lnL)`; the second inequality is false
  (`2^4148/2^4140 = 256 < 10^8`). Corrected to `2^4120` (`2^28 > 10^8`);
  the conclusions are unchanged (`2*10^5 <= 2^18 <= 2^4120`,
  `2^31 <= 2^4120`). Dated repair note in Section 2.
* **R-O4RG-3 (note, applied).** The import sentence now lists the repair
  families in force for the cited notes (R-O4SL, R-O4NP, R-O4H, R-O4H2,
  R-O4PC, R1-R4 of next, R1 of wide) and `N*` monotonicity in `B`, which
  Lemma 2.2 uses.
* **R-O4RG-4 (note, applied).** Section 1 table: `D(L)` cited to next
  Definition 3.1 (not Lemma 4.1); `H_300` cited to nonloc Definition 3.1
  (the hguard note only guards `PAIR300`).
* **R-O4RG-5 (note, applied).** Section 1: tag `22` is described as slice
  `(P-sound)` on `E(T_S) <= 1` and `(P-complete)` on `E <= 1`, so the
  refuted `(P-complete)` at `E(T_S) <= 1` cannot be read in.
* **R-O4RG-6 (verifier, recorded).** The packet verifier's `[G]` pins are
  normalized substrings and two statement-level mutations survive. The audit
  verifier supplies exact full-line pins (12) with a mutation for each.

## 5. Scope

O4 stays **OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**,
milestone 2 is not complete, exactly `eps = 1/20` is used, and no `axiom`,
`sorry` or `admit` is introduced. The note proves an extension of `ADM` and an
obstruction; it does not close the range, the piece, O4 or milestone 2.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4RG-1--R-O4RG-6 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.

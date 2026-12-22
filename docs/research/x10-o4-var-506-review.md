# Independent audit of `x10-o4-var-506.md`: the pair variance at `L >= 400`, the exact `[400, 1640]` display range and the placement obstruction (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **independent audit; PASS with repairs R-O4V-1--R-O4V-5**
(applied on this audit branch; the repaired note is unaudited). O4 stays
**OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf
is upgraded and milestone 2 is not complete. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Session 50, 2026-12-22, branch `research/506-s50-o4varaudit-20261222`, based
on `origin/research/506-s50-o4var-20261222` (`fa9420c`, the merge of
`a873b406`) with `origin/optimal-noisy` (`a873b406`) merged first (it is an
ancestor of the target). I did not write the audited note and I did not reuse
its verifier code: my verifier is

[verify_506_x10_o4_var_audit.py](verify_506_x10_o4_var_audit.py)

(standard library only, exact integers and `Fraction`s, written from the
definitions; `6,439,043` exact checks with a pinned total in about `37` s
default and `16,252,243` with `--mutations` in about `100` s, both under the
`1.5` GB cap (`ulimit -v 1572864` enforced); `14` packet-verifier source
mutations and `13` note-statement mutations tried, all `14` source mutations
caught, `4` of the `13` note mutations caught by the packet verifier's `[E]`
and the other `9` recorded as its pin gap).

Audit target: [x10-o4-var-506.md](x10-o4-var-506.md) at
`origin/research/506-s50-o4var-20261222` (`fa9420c`, packet commit
`0854f4d`), companion verifier
[verify_506_x10_o4_var.py](verify_506_x10_o4_var.py), and the O4/E22 entries
of [m2-gap-map-506.md](m2-gap-map-506.md).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`,
including preprocessing and output). The packet works in the slice `B = L`
(`h = L`) and touches only the `B = L` decoder remainder E22 of leaf O4.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The sharpened variance bound or gate route (or the exact obstruction proof) for `L in [400,1640)`: exact statement, constants, proof line by line | **PASS with repairs R-O4V-1, R-O4V-2**. The two-regime argument is correct: at `d >= L/2` the pairs are disjoint (Lemma 1.2, re-derived), so the indicators are independent given the start and `Var(Z|x) <= 1/(4m)` (Lemma 1.3), while the conditional mean is an arc average with range at most `d/m` (Lemma 1.4, Popoviciu); hence `Var <= 1002/L` for every scanned lag of the merged `D(L)` and for every `D <= 1000` at every `L >= 400`, including `d > L/2` (Theorem 1.5, re-derived in both branches and at `L = 4002`). But the theorem was stated for every `D <= L-1`, and that clause is **false**: at `L = 40000`, `d = 20000`, `S = A^{30000} C^{10000}`, `a = A`, `c = C` the exact variance is `5494775220181/162000000000000 = 0.033918... > 501/20000 = 1002/40000` (recomputed from the read law in my `[A]`). The clause is narrowed to `D <= min(L-1, 1000)` plus the merged `D(L)`; Corollary 1.6 inherits the same narrowing (R-O4V-2), and its union bound `4 + 16(L-1) < 2^16` also failed for `D >= 4096`. The displayed-bound obstruction (`f_L` strictly increasing, exact failing set `[400,1640]`) and the placement obstruction (Lemma 3.1, Theorem 3.2, Corollary 3.3) are re-derived and correct. |
| 2 | The exact values at the boundary instances (`L = 400`, `d = 304`, `d = 399`, `L = 1640/1641`): recompute exactly | **PASS**. Recomputed exactly with my own code: `f_400(304) = 2897/1152 = 2.5147... > 501/200 = 2.505`; `f_400(303) = 23025/9409 = 2.4471... < 501/200`; `f_400(399) = 39801`; `f_1640(1000) = 3131/5120 = 0.61152... > 501/820 = 0.61097...`; `f_1641(1000) = 1001923/1643524 = 0.60962... < 334/547 = 0.61060...`; the exact failing set over `400 <= L <= 1999` with `d <= min(1000, L-1)` is exactly `400..1640` (`1241` values); `d_fail(1641) = 1001` (the note states only `> 1000`); the global worst of the displayed bound is `1000003/4` at `(L,d) = (1001,1000)`. The variance boundary is exact too: `3/(2L) + 1/4 <= 1002/L` at `L = 4002` with equality and fails at `L = 4003`. |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part with your own code | **PASS with repair R-O4V-3**. The packet verifier reruns green at `169980` (default), `393218` (`--long`), `173412` (`--mutations`) and `396650` (both), every total asserted. My independent verifier recomputes: the whole variance scan over `L in [400,4000]` (and `[400,8000]` with `--mutations`) with the exact minimum slack `1/8000` at `(4000,2000)` and the new-branch minimum `501248/1997001` at `(1999,1000)`; the counterexample variance above; the whole displayed-bound scan and every boundary value; the exact variance by full read enumeration at `L = 4,5` against the conditional decomposition `E_x Var + Var_x mean`; the per-start conditional variance from pairwise covariances against the independence identity at `d >= L/2` and against the `3/(4m)` bound; `(I-MEAN)` on every binary word `L = 4..7` at every lag and all `16` pairs; the two branch bounds on the exact variance; the reversal identity; the annulus double count for `L = 4..200` at every `D in (L/2, L-1]`; the `ADM` census at `D = floor(L/2)` on binary words `L = 4..10` (every singleton-letter word decodes); the Bernstein coefficient `2401/25366800` and the `v = 3` comparison. One proof gap: Lemma 2.1's proof restricted `u` to `[2, L-1]`, but the comparison at `d = L-2` (`u = 2` against `u = 1`) is exactly what Proposition 2.2 needs at `L <= 1001`; the derivative is negative at `u = 1` too, so the range is extended (R-O4V-3). |
| 4 | Imports: every imported statement at its audited scope, in repaired form; no claim removed by an earlier audit reintroduced | **PASS**. Checked against the merged sources: `(I-PAIR-VAR)` is imported only at `L >= 2000` (`x10-o4-next` Lemma 4.1, audit PASS with R1-R4; R2 concerns the `PAIRWG2` stage, not Lemma 4.1); the `ADM`/`H_adm` definitions at their `L >= 2000` scope with R-O4D-1--R-O4D-7 (the step 4b once-at-`L/2` rule is the repaired R-O4D-2 form and is used correctly); the conditional-variance bound from `x10-o4-wide` Lemma 2.2 (audit R1) and the range note Lemma 2.1 (R-O4RG in force); the range note's Theorems 2.4-2.5 and Proposition 3.1 at their audited scopes with R-O4RG-1--R-O4RG-6; `(I-MEAN)` from `x10-o4-nonloc` Lemma 2.1 (R1); `(I-PV)`, `(I-SPEC)`, `(I-YARD)`, `(I-LET-VAR)`, `(I-BERN)`, `(I-LN2)`, `(I-CUR)`. No claim removed by an earlier O4 audit is reintroduced: no `(P-complete)` at `E(T_S) <= 1` (R-O4E1-2), no `RIG`/general `10`-mer clause, no `M = O(1)`, no one-defect rigidity, no growing lag bound, no `Psi_U` guard route, no antipodal double count. |
| 5 | The failed approaches are recorded, not used | **PASS**. The ledger records the literal `D = 1000` extension at `L < 2000` (blocked by the placement double count and by the displayed bound), the fixed-width spectrum route on the no-singleton part (blind up to width `90` at `L = 400`), and the earlier O4 routes (pair-only, `10`-mer plus fixed lags, order `<= 3`, the whole-read `10`-mer threshold, linear inversion) as not retried. None is a premise: the note uses `D_ext`, and it reports the `D = 1000` failure as an obstruction, not as a decoder. |
| 6 | Scope: O4 stays OPEN, E22 stays OPEN, `(Info-Upper)` stays a conjecture, milestone 2 not complete, exactly `epsilon = 1/20`, no new axiom, sorry or admit | **PASS**. O4 and E22 stay **OPEN**, no leaf is upgraded, `(Info-Upper)` stays a **conjecture**, milestone 2 is not claimed, every `eps`/`epsilon` occurrence is `1/20`, and no `axiom`, `sorry` or `admit` occurs in the note or the packet verifier. No general lower bound is claimed. |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing (not substring), non-vacuous; try at least 10 further mutations including statement-level ones | **PASS with repair R-O4V-5**. The four totals are pinned in `EXPECTED` and asserted; every `ok`/`eq` raises `SystemExit` with no handler; the blocks are non-vacuous (everything above is recomputed independently). Defects recorded, not applied to the packet verifier: `[A]` contains the float literal `1000.5` (`eq(4 * 1000.5, 4002)`, exact in binary and not a decision, but against the docstring's "no floating point in any decision"); `[C]`'s "at `D = L/2`" check is at `D = floor(L/2)` for odd `L`; `[E]` is full-line substring counting (`text.count(line) == 1`), not a structural parse, with statement-level gaps. My `14` source mutations are all caught (each run exits nonzero); of `13` further note-statement mutations `4` are caught and `9` survive (the Result-bullet range and `1241`, `f_400(399)`, `f_1641(1000)`, `501248/1997001`, the `D <= min(L-1,1000)` clause, `Var <= 1002/L`, `e < 49/18`, `4 + 16D`, `d_fail(1641)`). The note's `[E]` description also claimed source-level mutants of the verifier's own checks, which do not exist (R-O4V-5). |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS**. The O4 paragraph added by the packet is labelled `(unaudited)`, cites the note and the verifier, keeps O4/E22 **OPEN** and upgrades no label. Its figures recompute: the four verifier counts, the variance conclusion for the scanned `D(L)` lags, the minimum slack `1/8000` and `501248/1997001`, the exact failing set `[400,1640]` with `304`/`39801`/`2897/1152 > 501/200` and the `1640`/`1641` boundaries, the placement obstruction and `D_ext`. It does not repeat the refuted general `D <= L-1` clause. This audit appends its own `AUDIT-STATUS` below it. |

## 1. What I read

The scope lock, the O4 and E22 entries of the gap map with all
`AUDIT-STATUS` paragraphs, the target note and its verifier, and the O4 notes
and reviews it builds on: [x10-o4-range-506.md](x10-o4-range-506.md) with
[x10-o4-range-506-review.md](x10-o4-range-506-review.md) (R-O4RG-1--R-O4RG-6),
[x10-o4-e1-506.md](x10-o4-e1-506.md) with
[x10-o4-e1-506-review.md](x10-o4-e1-506-review.md) (R-O4E1-1--R-O4E1-8),
[x10-o4-whole-506.md](x10-o4-whole-506.md) with
[x10-o4-whole-506-review.md](x10-o4-whole-506-review.md) (R-O4WH-1--R-O4WH-8),
[x10-o4-k4-506.md](x10-o4-k4-506.md) with
[x10-o4-k4-506-review.md](x10-o4-k4-506-review.md) (R-O4K-1--R-O4K-11),
[x10-o4-np1-506.md](x10-o4-np1-506.md) with
[x10-o4-np1-506-review.md](x10-o4-np1-506-review.md) (R-O4NP-1--R-O4NP-9),
[x10-o4-dec-506.md](x10-o4-dec-506.md) (R-O4D-1--R-O4D-7),
[x10-o4-wide-506.md](x10-o4-wide-506.md) with its review (R1),
[x10-o4-next-506.md](x10-o4-next-506.md) with its review (R1-R4), and the
earlier O4 line through the gap map's `AUDIT-STATUS` verdicts.

## 2. Details

**The variance (item 1).** I re-derived the two regimes independently.
At `d >= L/2` (equivalently `d >= m = L-d`) the sets `{i, i+d}`,
`0 <= i <= m-1`, lie in `[0, L-1]` and are pairwise disjoint: for `i < j`,
`0 < j-i <= m-1 < d`, so neither `j = i+d` nor `i = j+d` is possible. Given
the read start the read positions are independent, so the indicators are
independent and `Var(Z|x) = (1/m^2) sum p_i(1-p_i) <= 1/(4m)`. The
conditional mean is `(W - c_x)/m` with `c_x` a sum of `d` terms in `[0,1]`,
so its range is at most `min(1, d/m)` and Popoviciu gives at most `1/4`.
Total `Var = E_x Var + Var_x mean`. In the old branch `(d <= L/2)`
`E_x Var <= 3/(2L)` and `Var_x mean <= (1/4)(d/m)^2`; the step
`3/(2L) + 1/4 <= 1002/L` is `L <= 4002`. For `L > 4002` the proof needs
`d <= 2000`, which holds for `D <= 1000` and for the merged `D(L)` (at
`L >= 4000`), not for an arbitrary `D <= L-1`. That last clause is refuted
exactly, at `L = 40000`, `d = 20000` (the boundary `d = L/2`, where the pairs
tile the circle), with `S = A^{30000} C^{10000}`, `a = A`, `c = C`:
`Var = 5494775220181/162000000000000`, decomposed as
`E_x Var = 15479/10368000000` and `Var_x mean = 2747266680403/81000000000000`.
The repaired theorem keeps exactly the instances the note uses. The exact
slack scan over the merged lag bound gives the minimum `1/8000` at
`(4000,2000)` and the new-branch minimum `501248/1997001` at `(1999,1000)`;
extending to `L = 8000` does not lower either.

**The display (item 2).** With `u = L-d`, `f_L = 1/4 + (3-2L)/(4u) + L^2/(4u^2)`
and the derivative `[(2L-3)u - 2L^2]/(4u^3) < 0` for `1 <= u <= L-1`, so `f_L`
is strictly increasing in `d`; I checked the cross-multiplied inequality for
every `d <= L-2`, `L = 400..1999`. The exhaustive scan reproduces the exact
failing set `[400,1640]` (`1241` values), the first failing lag `304` at
`L = 400`, the worst `39801` at `L = 400, d = 399` and the global worst
`1000003/4` at `(1001,1000)`, plus the five boundary fractions of the note.
`d_fail(1641) = 1001`.

**The placement (item 1, Section 3).** Definition 4.2 step 4b adds, for every
`d`, `N_d(x,y)` copies of `d` and `N_d(y,x)` copies of `L-d`, and at
`d = L/2` only once. For a position `a` with `a != L/2`, `a <= D`,
`L-a <= D` and `N_a(x,y) >= 1`, the lag `a` contributes `N_a(x,y)` copies of
`a` and the lag `L-a` contributes `N_{L-a}(y,x) = N_a(x,y)` copies of `a`
(reversal), so `2 N_a(x,y) >= 2` copies and the anchor is bad. I checked the
annulus statement for the witness `A^{L-1} C` at every `L = 4..200` and every
`D in (L/2, L-1]`, and at `D = floor(L/2)` that no position is doubled and
the antipodal one is single. The witness is primitive with a single `C`, so
it is in `H_adm(D)` read at `L >= 4`, and it is the only anchor
(`m_A = L-1 >= 3`); the decoder abstains on exact counts. Hence
`ADM_D` is not `(P-complete)` on `H_adm(D)` for `D > L/2`, and in particular
for every `D >= 1000` at `L < 2000`. This is the range note's recorded reason
for the lag cap, made exact.

**The gate (item 1, Section 4).** `e = sum 1/k! <= 1+1+1/2+2/9 = 49/18`
(the tail majorant `1/k! <= (1/6)(1/4)^{k-3}` is checked for `k <= 59`),
`(49/18)^2 = 2401/324 < 400`, so `ln L > 2` for `L >= 400`. With
`N*(B,L,2^-v) >= N*(L,L,2^-v) >= 10^-8 L(v + ln L)` this gives
`10^5 L(v+2) <= 10^13 N*`. Correct; `L > 1024` was only sufficient.

**The verifier (item 7).** Its four totals reproduce exactly. Its blocks are
fatal and non-vacuous. The statement-level pin gap is the reason the false
general clause escaped: `[E]` pins the lines it pins exactly, but the
Theorem 1.5 statement and most Result-bullet numbers are not pinned. My
verifier pins `128` full lines of the repaired note and rejects `18` exact
mutations of them.

## 3. Mutation matrix (block `[F]` of the audit verifier, `--mutations`)

Packet verifier source mutations (`14`, each run on the affected block only;
all exit nonzero):

| Block | Mutation | Exit |
|---|---|---|
| `[A]` | `d_fail(400) 304 -> 305` | 1 |
| `[A]` | failing count `1241 -> 1240` | 1 |
| `[A]` | `f_400(399) 39801 -> 39802` | 1 |
| `[A]` | `f_1640(1000) 3131/5120 -> 3132/5120` | 1 |
| `[A]` | minimum slack `1/8000 -> 1/8001` | 1 |
| `[A]` | new-branch minimum `501248 -> 501249` / `1997001` | 1 |
| `[A]` | argmin branch `old -> new` | 1 |
| `[A]` | `f_400(303) < 501/200` flipped | 1 |
| `[B]` | `(I-MEAN)` plus `1/10^6` | 1 |
| `[C]` | annulus count `2 -> 1` | 1 |
| `[C]` | antipodal count `1 -> 2` | 1 |
| `[D]` | `e` bound `49/18 -> 49/17` | 1 |
| `[D]` | `e^2 < 400 -> < 7` | 1 |
| `[E]` | a pin `1000.5 -> 1001.5` | 1 |

Note-statement mutations run through the packet verifier's `[E]` (`13`
tried): caught: the Proposition 2.2 range to `[400,1641]`, `1241 -> 1240`,
`O4 OPEN -> CLOSED`, and `2 N_a -> N_a`; survivors (recorded): the Result
range to `[400,1641]`, `f_400(399) 39801 -> 39802`,
`f_1641 1001923 -> 1001924`, `501248 -> 501249`, the theorem clause
`D <= min(L-1,1000) -> D <= L-1`, `Var <= 1002/L -> 1001/L`,
`e < 49/18 -> 49/17`, `4 + 16D 16004 -> 16005`, and `d_fail(1641) > 1000 ->
> 1001`.

## 4. Repairs

* **R-O4V-1 (note, applied).** Theorem 1.5 was stated for every `D <= L-1`;
  that clause is false (exact counterexample above). It is narrowed to
  `D <= min(L-1, 1000)` plus the merged `D(L)`, which the proof covers. A
  dated repair block is in the note.
* **R-O4V-2 (note, applied).** Corollary 1.6 inherited the same clause; its
  union bound also fails for `D >= 4096`. Narrowed to
  `D <= min(L-1, 1000)` (or the merged `D(L)`). Dated repair block.
* **R-O4V-3 (note, applied).** Lemma 2.1's proof restricted `u` to
  `[2, L-1]`; the endpoint `u = 1` is needed by Proposition 2.2 at
  `L <= 1001`. The derivative is negative there too; the proof range is
  extended. Dated repair block.
* **R-O4V-4 (note, applied).** The Status line and the Result bullet said
  step 4b "places every position of the annulus twice"; the correct
  statement (Lemma 3.1) has the hypotheses `N_a(x,y) >= 1` and `a != L/2`.
  Both summaries (and the ledger's annulus sentence) now state them. Dated
  repair block.
* **R-O4V-5 (note description; verifier defects recorded, not applied).**
  Section 6's `[B]`, `[C]` and `[E]` descriptions are narrowed to what the
  verifier does (the brute-force identity is on the displayed words, the
  census starts at `L = 4`, `[E]` has no source-level mutants), and the `[B]`
  bracket typo `Var_x(E[Z|x)]` is corrected. Recorded, not applied to the
  packet verifier: the float literal `1000.5` in `[A]`, the odd-`L` label of
  `[C]`, and the `[E]` pin gaps above. Dated repair block in the note.

## 5. Scope

O4 stays **OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**,
milestone 2 is not complete, exactly `eps = 1/20` is used, and no `axiom`,
`sorry` or `admit` is introduced. This audit closes no leaf and proves no
general lower bound.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4V-1--R-O4V-5 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.

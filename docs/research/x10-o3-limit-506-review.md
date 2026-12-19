# Independent audit of `x10-o3-limit-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-19, PASS with repairs R-O3L-1 to
R-O3L-6.** The audited packet is [x10-o3-limit-506.md](x10-o3-limit-506.md)
(branch `research/506-s50-o3limit-20261219`, tip `417a211d`), with its
verifier [verify_506_x10_o3_limit.py](verify_506_x10_o3_limit.py) and the O3
gap-map update. This review was written on branch
`research/506-s50-o3limitaudit-20261219`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The chain this packet builds on was previously audited: `x10-o3-force-506.md`
(R-O3F-1..4), `x10-o3-dindfix-506.md` (R-O3DF-1), `x10-o3-dind-506.md`
(R-O3D-1..2), `x10-o3-mind-506.md` (R-O3M-1..3), `x10-o3-span-506.md`
(R-O3S-1..5), `x10-o3-ring-506.md` (R-O3R-1..6), `x10-o3-eid-506.md`
(R-O3E-1..3), `x10-o3-base11-506.md` (R-O3B11-1..3), the base chain
`base6..10`, and the `ROT-CLS-(1)` chain `rotcls..rotcls5`. **All repairs stay
in force.**

The independent verifier is
[verify_506_x10_o3_limit_audit.py](verify_506_x10_o3_limit_audit.py), written
**from scratch for this audit with no code shared with the packet verifier**:
it keeps sparse multilinear forms over the integers reduced by `p_i^2 = p_i`,
collapses every C2-DEFECT sum over the length-`m` word to residue classes (the
collapse is itself checked against the direct sum and against the
definitional `2m`-circular pair count), and decides span questions by exact
rational RREF. Default run `OK` (`32937` checks) in about `90` s, `--deep`
`OK` (`33747` checks), `--mutate` `5/5` mutations caught, peak memory about
`15` MB (far below `1.5` GB).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Theorem FULL `d-IND` and the `d`-free LIMIT-REDUCTION (closes R-O3F-2) | **PASS with repairs** R-O3L-1..3, R-O3L-5 |
| 2 | Theorem PARTIAL `d-IND`: range and per-piece proof; no claim of the full range | **PASS with repair** R-O3L-4 (the theorem and range are right; the advertised self-contained proof is not valid) |
| 3 | `L-IND` and the reindexing lemma, and the `L-IND` slices | **PASS** |
| 4 | `LIMIT-Z` stays a conjecture and is used as a premise nowhere | **PASS** |
| 5 | The extended exact evidence and its exact ranges | **PASS** (fully reproduced, including the deep `q = 10` range) |
| 6 | Section 2.2 case bookkeeping: every case exactly once, pins asserted | **PASS with repairs** R-O3L-1..3 |
| 7 | Failed approaches recorded, not used | **PASS with repair** R-O3L-6 |
| 8 | Scope: statuses, no leaf upgraded, milestone 2 not complete, `eps = 1/20`, no new axiom/sorry/admit | **PASS** |
| 9 | The verifier: rerun, counts pinned, fatal failures, exact parsing, non-vacuous, further mutations | **PASS with caveats** |
| 10 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS** |

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3L-1..3, R-O3L-5 (Theorem FULL `d-IND` re-derived line by line: the eight-piece decomposition is exact, `Delta(P1+P2)`, `Delta R_lin`, `Delta R_t2` and `Delta R_cb0` are the stated period sums, `Delta R_t1` is `[d,min(d+q,s))` of `W A`, `Delta R_b0c`/`Delta R_cc` are `[0,q)`, `[0,d+q-s)` or empty, and the total is `sum_c W(c)(p_{c-s+rho}+p_{c+s+k})`, verified as a form identity in all three case classes and in a `q > G-k` slice; the final reindexing vanishes; independently recomputed with `8388` comparisons and the exact case pins `7214/930/244`, plus a broader deterministic scan at `q <= 8` with no failure; LIMIT-REDUCTION is now `d`-free, so R-O3F-2 is closed); item 2 **PASS with repair** R-O3L-4 (the range `k >= q`, `s <= min(d,G-k)` is correct and the theorem is true as a special case of FULL `d-IND`, but the per-piece proof is **not valid as written**: step 2's `S_{j-s} = pb(j-s)` fails for `j < s`, step 3's `b(j+q) = b(j)` needs `k = rho (mod q)`, and step 4's `pb(j+s) = pb(j-s+k)` needs `2s = k (mod q)` -- the audit verifier counts `408` and `604` failures among `992` comparisons -- so the self-contained claim is withdrawn); item 3 **PASS** (`L-IND` is the correct composition of FULL `d-IND` with the audited M-IND at `G >= s+q+k`; `11088` slices at `q <= 8`, `d in {2q,3q,4q}`, `s <= 2q` reproduced); item 4 **PASS** (`LIMIT-Z` is a labelled conjecture and is assumed nowhere; LIMIT-REDUCTION takes LIMIT-FORCE as a hypothesis); item 5 **PASS** (the exact evidence is reproduced in full: `408` cases at `q <= 9` and `570` at `q <= 10`, every rho and non-orbit `k <= 2q`, with locus equality, `cut_g` and `cut_k` in span, `0` primitive zeros and `|locus| = 2^g`; the `S0` maxima `1,1,2,5,4,9,9` and range sets; the extended scan `550` cases, `85` locus inequalities at `S = 2q`, `0` primitive zeros, extra zeros `0101`/`1010`; the ranges are not vacuous); item 6 **PASS with repairs** R-O3L-1..3 (the three case classes partition the possibilities and each occurs, the pins are asserted, and the total identity holds in every class; the prose window description of `R_t1`, the `S(s+rho-k)` display and the `F(c-s)+A(c+s)` parenthetical were wrong and are narrowed); item 7 **PASS with repair** R-O3L-6 (all earlier failed approaches are recorded as failed and none is used; the translation-invariance example was wrong -- corrected to `q=4`, `rho=1`, `k=2`, `L_1`: coefficient `4` on `p_0p_2` vs `3` on `p_1p_3` -- while the `539/1024` non-periodicity count is reproduced); item 8 **PASS** (`E-FORCE` for `rho != 0` OPEN, `ROT-CLS-(1)` for `h >= 2d` OPEN, `c = 3` not started, O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/sorry/admit, no repaired claim reintroduced); item 9 **PASS with caveats** (packet verifier rerun: default `OK` `30793`, `--mutate` `OK` `1541` checks `8/8`, `--deep` `OK` `52507`; counts pinned and asserted, every block failure fatal, exact equality not substring; further mutations: semantic ones are caught, statement weakenings survive by construction, and the mutation-target list is self-referential so a removed target is not detected); item 10 **PASS** (the O3-limit paragraph states the counts I reproduce, is labelled `UNAUDITED`, and upgrades no label -- `E16` stays `OPEN`); `O3` stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the O3 entry of
  [m2-gap-map-506.md](m2-gap-map-506.md), the scope lock, and the `c = 2`
  chain at its repaired scope (`force`, `dindfix`, `dind`, `mind`, `span`,
  `ring`, `eid`, `base11`, `base10`, `rotcls`), plus the imported statements
  they cite.
- Re-derived the `d`-step proof by hand from the C2-DEFECT formula, the three
  runs of `b`, and the slip identities; checked the reindexing.
- Wrote the independent audit verifier from scratch and ran it in default,
  `--deep` and `--mutate` modes, with a hard `ulimit -v` and per-`q` saved
  results during development.
- Reran the packet verifier in all three modes and probed mutated copies with
  further mutations (the committed file was never modified).

## 2. Item 1: Theorem FULL `d-IND` and the `d`-free LIMIT-REDUCTION

**The proof, line by line.** Fix `q >= 2`, `d = q D0`, `G`, `1 <= k < G`,
`rho = G mod q`, `m = G+d`, `1 <= s <= G-k`, and compare `(m,d)` with
`(m+q,d+q)`.

- *Runs.* `b_j = A(j)` on `[0,d)`, `F(j-d)` on `[d,m-k)`, and
  `H(j-d) = F(j-d) - Delta_{j+k-rho}` on `[m-k,m)`. Every run is `q`-periodic
  in `j` because `q | d`. Correct.
- *Slips.* `w_{(j-s) mod m} = p_{j-s} + [j<s] Delta_{j-s}` and
  `w_{(j+s) mod m} = p_{j+s} - [j>=m-s] Delta_{j+s-rho}`; correct because
  `m = rho (mod q)`.
- *Decomposition.* Expanding `b = b0 + c` (`b0_j = F(j-d)`) gives exactly
  the eight pieces, with no dropped term; the audit verifier checks the sum
  against the C2-DEFECT form directly (`908` instances).
- *Piece changes.* `Delta(P1+P2)`, `Delta R_lin`, `Delta R_t2 = 0` and
  `Delta R_cb0` are exactly the displayed period sums. `Delta R_t1` is the
  window sum over `[d,min(d+q,s))` of `W(c) A(c-s)`; `Delta R_b0c` and
  `Delta R_cc` are window sums over `[0,q)` if `d >= s`, `[0,d+q-s)` if
  `d < s < d+q`, and empty if `d+q <= s`. These window identities are
  verified exactly over `1816` instances; the note's original description
  of the `R_t1` window in the case `d >= s` (`q` long) was wrong
  (R-O3L-1).
- *Total.* In every case class the total is
  `sum_c W(c)(p_{c-s}+p_{c+s}+F(c+s)+A(c-s))`, which is
  `sum_c W(c)(p_{c-s+rho}+p_{c+s+k})`; the audit verifier checks this
  identity in all three classes and in a `q > G-k` slice.
- *Vanishing.* `sum_c W(c) p_{c-s+rho} = S(s) - S(s+k-rho)` and
  `sum_c W(c) p_{c+s+k} = S(s+k-rho) - S(s)`, so the total is zero
  identically. The note displayed `S(s+rho-k)` instead of `S(s+k-rho)`
  (R-O3L-2); the cancellation and the conclusion are unaffected.
- *Range.* The proof uses exactly `1 <= s <= G-k`. The statement is for
  every `q`-periodic `p`; it does not use non-orbit or binarity.

The note's Sec. 2.1 also said "In particular `E_s(m+q) = E_s(m)`"; since
`E_s` uses `D_{s+q}`, this needs `s+q <= G-k` (R-O3L-5). The theorem itself
is unaffected.

**Independent recomputation.** My verifier reproduces `8388` comparisons with
the exact case pins `{d>=s: 7214, d<s<d+q: 930, d+q<=s: 244}` and `5514`
partial-regime comparisons. A broader deterministic scan (`q <= 8`, random
`D0`, `G`, `k`, `s` including the boundary `s = G-k`) found no failure.

**LIMIT-REDUCTION.** The statement is now `d`-free: for every `s <= S0`,
`L-IND` gives `E_s(G,d) = E_s(G,q) = L_s(q,rho,k)`, and the M-IND steps to
`G0` are at fixed `d = q` with the smaller endpoint `>= s+q+k`. The proof
therefore no longer rests on a computed fact, and R-O3F-2 is closed.

## 3. Item 2: Theorem PARTIAL `d-IND`

The statement's range (`k >= q`, `1 <= s <= min(d,G-k)`) is correct and the
note does not claim the full range from it. The theorem is true: it is the
special case of Theorem FULL `d-IND`, and the `5514`/`10590` scanned
comparisons of the regime pass.

**The proof is not valid as written (R-O3L-4).**

- Step 2: `S_{j-s} = pb(j-s)` is false for `j < s`. In the `2m`-circular
  word the index lands in the `z` run (`pb((j-s+k) mod G)`) or, in the
  `m`-circular reading, in the `v` run (`pb(j-s+rho)`). The audit verifier
  counts `408` failures among `992` comparisons.
- Step 3: `b(j+q) = b(j)` is claimed from `d = 0 (mod q)` and the
  periodicity of the last run, but the first run meets the middle run at
  `j in [d-q,d)`, where `b(j) = A(j)` and `b(j+q) = F(j-d)`; these agree only
  if `k = rho (mod q)` (examples with `k != rho` fail at `j = 0,1,...`).
- Step 4: `pb(j+s) = pb(j-s+k)` requires `2s = k (mod q)`, and the claimed
  bijection `S'_{j+s} = S_{j-s}` fails: `604` of the `992` comparisons fail.

So the "self-contained" claim is withdrawn; the theorem stays as a special
case of Theorem FULL `d-IND` (and the exact scan).

## 4. Item 3: `L-IND` and the reindexing lemma

`L-IND` is stated with the correct range `G >= s+q+k`: `d`-steps are Theorem
FULL `d-IND` (both lags `s` and `s+q` are `<= G-k`), and `G`-steps at fixed
`d` are the audited M-IND. The definition of `L_s(q,rho,k)` as `E_s` at any
admissible instance is therefore well defined. The reindexing in the
vanishing step is correct after R-O3L-2. My verifier reproduces the `11088`
`L-IND` slices (`q <= 8`, `d in {2q,3q,4q}`, `s <= 2q`) with no difference,
and the deep `24000` count is the packet verifier's own (its `--deep` run
passes).

## 5. Item 4: `LIMIT-Z`

`LIMIT-Z` is introduced as a **Conjecture** (Sec. 4), the verdict row says
CONJECTURE, and the ledger lists it under conjectures. No proof in the note
assumes it: LIMIT-REDUCTION takes LIMIT-FORCE as a hypothesis, and the
sentence "By Theorem LIMIT-REDUCTION it implies E-FORCE" is a conditional.
The `rho = 0` part is correctly attributed to the audited `E-FORCE-0`.
**PASS.**

## 6. Item 5: the extended exact evidence

Reproduced independently (default `q <= 9`, deep `q <= 10`):

| quantity | note | independent |
|---|---|---|
| limit cases at `S = 2q`, `k <= 2q` | `408` / `570` deep | `408` / `570` |
| zero set = shift-`gcd` locus | all | all |
| `cut_gcd(q,k)` in span | all | all |
| `cut_k` in span | all | all |
| primitive zeros | `0` | `0` |
| `|gcd-locus| = 2^g` and constants in it | checked | checked |
| `S0` maxima, `q = 2..8` | `1,1,2,5,4,9,9` | same |
| `S0` range sets | `{1},{1},{1,2},{1,2,3,5},{1,2,3,4},{1,2,3,4,5,7,9},{1,2,3,4,5,6,8,9}` | same |
| extended scan `q <= 6`, `k <= 10q` | `550` cases, `85` locus inequalities, `0` primitive | same |
| extra zeros at `(4,1,15)` | `0101`, `1010` | `{0000,0101,1010,1111}` |

The ranges are not vacuous: the locus is nonempty, the primitive words are
many, and the `85` inequalities are genuine (e.g. `q = 4`, `rho = 1`,
`k = 15`). The `S = 2q` scan is complete for the stated ranges only; it is
evidence for `LIMIT-Z`, not a proof.

## 7. Item 6: Section 2.2 case bookkeeping

The three cases `d >= s`, `d < s < d+q`, `d+q <= s` are exhaustive and
disjoint for each comparison, and the packet verifier's counters are
asserted (`expect(cases, ...)`) and checked for non-emptiness, not printed.
My verifier pins the same totals on its own family (`681/160/67`) and a
`q > G-k` slice (`48` comparisons), and confirms the total identity in every
class. The prose defects in the case discussion are R-O3L-1..3; the case
coverage itself is exact.

## 8. Item 7: failed approaches

They are recorded as failed and used nowhere: the per-piece `d`-step outside
`k >= q`, `s <= d` is not used (the full theorem replaces it), the swap
symmetry is only a recorded failure, and the Fourier/circulant route is
recorded as inapplicable. The recorded numbers I could check reproduce:
`L_{s+q} != L_s` in `539` of `1024` comparisons at `q = 8`. The one wrong
display (`L_2` coefficients `2` vs `-2`) is repaired in R-O3L-6; the true
statement (not translation invariant) is verified at `q = 4`, `rho = 1`,
`k = 2`, `L_1` (`4` on `p_0p_2` vs `3` on `p_1p_3`).

## 9. Item 8: scope

- `E-FORCE` for `rho != 0` stays **OPEN**; `ROT-CLS-(1)` for `q ∤ m`,
  `h >= 2d` stays **OPEN**; `c = 3` is **NOT STARTED**; O3 stays **OPEN**;
  no leaf is upgraded; milestone 2 is not claimed complete.
- Exactly `eps = 1/20`; no other noise rate appears.
- The packet branch changes only `docs/research/` (no Lean), so no `axiom`,
  `sorry` or `admit` is introduced.
- No claim removed by an earlier audit is reintroduced: the note does not
  use the `d`-step periodicity of R-O3S-3, the shifted-instance tally of
  R-O3M-1, the `D_{jq} = -j cut_A` identity, the fixed-`k` monotonicity of
  R-O3B11-3, or the minperiod-strata claim of R-O3D-1; `E-SYSTEM` is used as
  unconditional (R-O3RC2-1), and `EFORCE-ROTCLS` side conditions are cited
  through R-O3R-3.
- The `1080` `k <-> G-k` pairs are the ordered count of R-O3F-4.

## 10. Item 9: the verifier

**Rerun.** `verify_506_x10_o3_limit.py`: default `OK (30793 checks)` in
`66` s, `--mutate` `OK (1541 checks, 8/8 mutations caught)` in `44` s,
`--deep` `OK (52507 checks)` in `171` s. All counts match the note; the
timings are machine-dependent.

- *Counts pinned and asserted.* Every count is an `expect` (A `8968`,
  B `8388`/`5514`/case dict, C `11088`, D `408`+four counters, E
  `550`/`85`/`0`, F the `S0` tables, G the zero pattern, M `8/8`).
- *Failures fatal.* `check` raises, `main` catches `AssertionError` and
  returns `1`; the blocks run sequentially inside the `try`.
- *Exact parsing, not substring.* All comparisons are equality of
  integers, sets, dicts or forms; there is no substring test.
- *Non-vacuous.* My independent verifier reproduces every count and pin
  from a different engine, so the checks are not empty.
- *Further mutations* (on copies, never the committed file): semantic
  changes are caught -- `B` comparing `s+1`, `B` shrinking `smax`, `B` case
  split, `C` without the orbit filter, `C` comparing the wrong slice, `A`
  against `D(s+1)`, `G` a non-primitive witness, `F` dropping `q = 8`,
  `D` cutting `S` to `q` (span target `cut_k` fails at `(4,1,7)`). Statement
  *weakenings* that stay true survive by construction (`D` locus equality
  weakened to containment, `|locus| == 2^g` weakened to `<=`), as in every
  audit of this chain. One harness weakness: the mutation list is
  self-referential (the final pin compares `caught` with the same dict), so
  removing a target is not detected. **PASS with caveats.**

## 11. Item 10: the gap-map update

The O3-limit paragraph in [m2-gap-map-506.md](m2-gap-map-506.md) is
accurate on the figures I recompute (`30793`, `8/8`, `52507`, `408`/`570`,
`S0` maxima, `550`/`85`), is labelled `UNAUDITED`, and upgrades no label:
`E16` stays `OPEN` and the paragraph says O3 stays OPEN and milestone 2 is
not complete. The `45` s / `12.8` MB figures are machine-dependent; my runs
give `66` s and about `15` MB. The audit paragraph and `AUDIT-STATUS` are
appended to the entry. **PASS.**

## 12. Repairs applied to the note

- **R-O3L-1** (Sec. 2.2). The per-piece window description is narrowed to
  the exact windows: `R_t1` over `[d,min(d+q,s))` of `W(c)A(c-s)`;
  `R_b0c`/`R_cc` over `[0,q)` if `d >= s`, `[0,d+q-s)` if `d < s < d+q`,
  empty if `d+q <= s`. The `R_t1` window in the case `d >= s` is empty, not
  `q` long. The verifier range of the case identity is `d in {q,2q,3q}`, not
  `{q,2q}`.
- **R-O3L-2** (Sec. 2.2). In the vanishing display,
  `S(s+rho-k)` is corrected to `S(s+k-rho)` in both lines. The conclusion
  (`total = 0`) is unchanged.
- **R-O3L-3** (Sec. 2.2). The parenthetical that for `d >= s` the middle
  terms are `F(c-s)+A(c+s)` is removed: it is not an identity in general.
  The total identity is checked directly in every case class.
- **R-O3L-4** (Sec. 2.3, verdict row 2, intro bullet (1'), ledger). The
  per-piece proof of Theorem PARTIAL `d-IND` is not valid (steps 2, 3, 4);
  the theorem is kept only as the special case of Theorem FULL `d-IND`
  (and the exact scan), not as a self-contained proof.
- **R-O3L-5** (Sec. 2.1). "In particular `E_s(m+q) = E_s(m)`" is qualified
  by `s+q <= G-k`, the range of Corollary `L-IND`.
- **R-O3L-6** (Sec. 4, obstruction (ii)). The translation-invariance
  counterexample is replaced: at `q = 4`, `rho = 1`, `k = 1`, `L_2` has
  coefficient `-2` on both `p_0p_1` and `p_2p_3` (so the displayed example
  does not show the variance); at `q = 4`, `rho = 1`, `k = 2`, `L_1` has `4`
  on `p_0p_2` and `3` on `p_1p_3`.

No theorem, finite count or earlier repair is weakened. The statement of
Theorem FULL `d-IND`, the `d`-free LIMIT-REDUCTION, the `L-IND` range, the
limit scan pins and the `S0` table are unchanged.

## 13. Ledger

**Question.** Is `x10-o3-limit-506.md` correct: does Theorem FULL `d-IND`
hold and is its proof complete, is `L_s` now `d`-free so that R-O3F-2 is
closed, is the per-piece proof of Theorem PARTIAL `d-IND` valid, does
`LIMIT-Z` stay a conjecture, and are the exact ranges and the verifier as
claimed?

**Result.** Yes for the main theorem (proved and independently recomputed),
yes for the `d`-free reduction, no for the per-piece proof (its step 4 does
not hold; the theorem survives as a special case), and yes for the
conjecture status and the exact evidence (all ranges reproduced, including
the deep `q = 10` scan). Six repairs are applied, all narrowing wrong
statements.

**Epistemic class.** Independent audit by a different agent with a
from-scratch exact verifier; exact finite computations complete only for the
stated ranges; analytical re-derivation of the `d`-step and of the
reindexing identity; no new proof of `LIMIT-Z` and no new leaf.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `5m < 6L`; binary
alphabet in the defect and finite sections; `G >= L` in the two-arc
sections; exact arithmetic; `p` ranges over every binary `q`-periodic word.

**Evidence.** [verify_506_x10_o3_limit_audit.py](verify_506_x10_o3_limit_audit.py)
(default `OK` `32937` checks in about `90` s, `--deep` `OK` `33747`, `--mutate`
`5/5`, about `15` MB peak, no code shared with the packet verifier), the
packet verifier rerun in all three modes, and the mutation probes of Sec. 10.

**Failed approaches.** The per-piece `d`-step proof of Sec. 2.3 (steps 2-4
fail; not used). The note's original `R_t1` window description and
`S(s+rho-k)` display (wrong, repaired). The note's original translation
counterexample (wrong, replaced). Everything else the note records as failed
stays failed and unused.

**Recommended next packet.** Prove `LIMIT-Z` for `rho != 0` (with `L-IND`
the forms are `d`-free; a closed form for `L_s` or an explicit multiplier
family for `cut_g`/`cut_k` is the only missing input), or find a correct
self-contained proof of the partial `d`-step. Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3limitaudit-20261219`, based on
`origin/research/506-s50-o3limit-20261219` with `origin/optimal-noisy`
merged; the audit verifier, this review, the note repairs and the O3
gap-map audit line are committed there (signed commit, `Co-authored-by` per
AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3L-1 to R-O3L-6 (Theorem FULL `d-IND` is correct and closes R-O3F-2, the exact evidence reproduces in full, and the only failed proof is the self-contained partial one, which is narrowed; LIMIT-Z stays a conjecture and O3 stays OPEN).**
